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

public import Papers.arxiv_2309_06836.SpinHalfKirkwoodDirac

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Arbitrary Non-Commuting Spin-1/2 Observables

This module formalizes Subsection 3.5 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano,
*Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for finite-state
quantum systems* (`arXiv:2309.06836v1`), proving that the Kirkwood-Dirac distribution of any pair
of non-commuting Hermitian two-state observables completely distinguishes all density matrices,
under standard Lean axioms.

## Main declarations

- **Distributional trace characterization and symmetries**: `qjpd_eq_qjpd_iff_trace_eq`,
  `qjpd_eq_iff_trace_eq`, `isStateDistinguishable_kirkwoodDiracDist2_smul_left_iff`,
  `isStateDistinguishable_kirkwoodDiracDist2_smul_right_iff`,
  `isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_left_iff`,
  `isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_right_iff`,
  `kirkwoodDiracDist2_conj_unitary`, `isStateDistinguishable_kirkwoodDiracDist2_conj_unitary`.
- **Canonical Pauli pair `(σ₃, cos φ · σ₃ + sin φ · σ₁)`**: `canonicalObsB`,
  `pauliPossibleValues`, `kdCanonicalWeight`, `kdCanonicalCoeff`, `unitaryExp_canonicalObsB`,
  `kirkwoodDiracHashedOp2_pauliMat_two_canonicalObsB`, `kirkwoodDiracDist2_canonical_eq_sum`,
  `kdCanonicalCoeff_pp`, `kdCanonicalCoeff_pm`, `kdCanonicalCoeff_mp`, `kdCanonicalCoeff_mm`,
  `kdCanonicalCoeff_inv_a`, `kdCanonicalCoeff_inv_b`,
  `kdCanonicalCoeff_inv_b_printed_counterexample`, `kdCanonicalCoeff_inv_c`,
  `isStateDistinguishable_kirkwoodDiracDist2_canonical`.
- **General non-commuting observables**: `exists_so3_frame_of_cross_ne_zero`,
  `isStateDistinguishable_kirkwoodDiracDist2_of_not_commute`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Subsection 3.5 (`\label{Other observables in 2D}`, lines 1041–1130): Proposition 3.5 and
Equations (96)–(110).

## Formalization notes

In Subsection 3.5, Equation (109) (line 1122) writes `(K^φ_{++} + K^φ_{-+} - 1) / sin φ -
(K^φ_{++} + K^φ_{+-}) / tan φ` for `b`, replacing the required constant `(1 - cos φ) / 2` in
the first numerator by `1`. The exact identity is proved in `kdCanonicalCoeff_inv_b`, and
`kdCanonicalCoeff_inv_b_printed_counterexample` refutes the printed formula at `φ = π / 3` on
`rhoZMinus` (`-√3 / 2 ≠ 0`, with `sin(π / 3), cos(π / 3), tan(π / 3) ≠ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

private lemma memLp_rescaled_trace {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases isAdmissibleHashedOp_iff.mp hH with ⟨hcont, C, hC⟩
  have hcont_tr : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (H ((2 * Real.pi) • ξ) * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
  refine memLp_top_of_bound hcont_tr.aestronglyMeasurable
    (∑ i : m, ∑ j : m, ‖ρ j i‖ * |C|) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc ‖∑ i : m, ∑ j : m, H ((2 * Real.pi) • ξ) i j * ρ j i‖
      ≤ ∑ i : m, ‖∑ j : m, H ((2 * Real.pi) • ξ) i j * ρ j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : m, ∑ j : m, ‖H ((2 * Real.pi) • ξ) i j * ρ j i‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : m, ∑ j : m, ‖ρ j i‖ * |C| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            ((hC ((2 * Real.pi) • ξ) i j).trans (le_abs_self C)) (norm_nonneg _)

private lemma coeFn_sum_smul_toLp {E ι : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) (c : ι → ℂ) (g : ι → E → ℂ) (hg : ∀ b, MemLp (g b) ⊤ μ) :
    (⇑(∑ b ∈ s, c b • (hg b).toLp (g b)) : E → ℂ) =ᵐ[μ] fun ξ ↦ ∑ b ∈ s, c b * g b ξ := by
  induction s using Finset.cons_induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ ⊤ μ] with ξ hξ
      simpa using hξ
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (c a • (hg a).toLp (g a)) (∑ b ∈ s, c b • (hg b).toLp (g b)),
        Lp.coeFn_smul (c a) ((hg a).toLp (g a)), (hg a).coeFn_toLp, ih]
        with ξ hadd hsm ha hs
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, hs]

private lemma fourierInv_sum_dist_local {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) :
    𝓕⁻ (∑ i ∈ s, g i) = ∑ i ∈ s, 𝓕⁻ (g i) := by
  induction s using Finset.cons_induction with
  | empty => ext φ; simp
  | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      ext φ; simp [TemperedDistribution.fourierInv_apply]

private lemma fourierInv_smul_dist_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : ℂ) (u : 𝓢'(E, ℂ)) : 𝓕⁻ (c • u) = c • 𝓕⁻ u := by
  ext φ; simp [TemperedDistribution.fourierInv_apply]

private lemma qjpd_eq_fourierInv_toLp_trace {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) :
    qjpd H ρ =
      𝓕⁻ ((((memLp_rescaled_trace hH ρ).toLp
        fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) :
        Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let T := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
  rw [qjpd_def, qjpdOfQJSD_def]
  simp_rw [qjsd_apply_of_admissible hH]
  change (∑ i : m, ∑ j : m,
      ρ j i • 𝓕⁻ (T ((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j))) =
    𝓕⁻ (T ((memLp_rescaled_trace hH ρ).toLp fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace))
  rw [← Fintype.sum_prod_type' fun i j ↦
    ρ j i • 𝓕⁻ (T ((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j))]
  have h1 :
      (∑ x : m × m, ρ x.2 x.1 •
        𝓕⁻ (T ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2))) =
        ∑ x : m × m, 𝓕⁻ (ρ x.2 x.1 •
          T ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (fourierInv_smul_dist_local _ _).symm
  rw [h1, ← fourierInv_sum_dist_local]
  have h2 :
      (∑ x : m × m, ρ x.2 x.1 •
          T ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2)) =
        T (∑ x : m × m, ρ x.2 x.1 •
          ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (map_smul T _ _).symm
  rw [h2]
  congr 2
  rw [Lp.ext_iff]
  have hae := coeFn_sum_smul_toLp (Finset.univ : Finset (m × m))
    (fun p ↦ ρ p.2 p.1) (fun p ξ ↦ H ((2 * Real.pi) • ξ) p.1 p.2)
    (fun p ↦ hH.memLp_rescaled p.1 p.2)
  have heq_fn :
      (fun ξ ↦ ∑ p : m × m, ρ p.2 p.1 * H ((2 * Real.pi) • ξ) p.1 p.2) =ᵐ[volume]
        fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace :=
    Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [Fintype.sum_prod_type, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact hae.trans (heq_fn.trans (memLp_rescaled_trace hH ρ).coeFn_toLp.symm)

/-- Two admissible hashed operators `H₁, H₂` generate equal quasi-joint-probability distributions on
`ρ₁, ρ₂` if and only if their expectations `Tr[H₁ p * ρ₁]` and `Tr[H₂ p * ρ₂]` agree at every
phase-space frequency `p ∈ ℝⁿ`. -/
theorem qjpd_eq_qjpd_iff_trace_eq {n : ℕ} {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {H₁ : EuclideanSpace ℝ (Fin n) → Matrix m₁ m₁ ℂ}
    {H₂ : EuclideanSpace ℝ (Fin n) → Matrix m₂ m₂ ℂ}
    (hH₁ : IsAdmissibleHashedOp H₁) (hH₂ : IsAdmissibleHashedOp H₂)
    (ρ₁ : Matrix m₁ m₁ ℂ) (ρ₂ : Matrix m₂ m₂ ℂ) :
    qjpd H₁ ρ₁ = qjpd H₂ ρ₂ ↔ ∀ p, (H₁ p * ρ₁).trace = (H₂ p * ρ₂).trace := by
  rw [qjpd_eq_fourierInv_toLp_trace hH₁ ρ₁, qjpd_eq_fourierInv_toLp_trace hH₂ ρ₂]
  constructor
  · intro heq p
    have hf := congrArg 𝓕 heq
    simp only [FourierTransform.fourier_fourierInv_eq] at hf
    have hclm :
        MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
            ((memLp_rescaled_trace hH₁ ρ₁).toLp fun ξ ↦ (H₁ ((2 * Real.pi) • ξ) * ρ₁).trace) =
          MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
            ((memLp_rescaled_trace hH₂ ρ₂).toLp fun ξ ↦ (H₂ ((2 * Real.pi) • ξ) * ρ₂).trace) := by
      simpa only [MeasureTheory.Lp.toTemperedDistributionCLM_apply] using hf
    have hsub :
        MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
            (((memLp_rescaled_trace hH₁ ρ₁).toLp fun ξ ↦ (H₁ ((2 * Real.pi) • ξ) * ρ₁).trace) -
              ((memLp_rescaled_trace hH₂ ρ₂).toLp
                fun ξ ↦ (H₂ ((2 * Real.pi) • ξ) * ρ₂).trace)) = 0 := by
      rw [map_sub, hclm, sub_self]
    have hker := LinearMap.mem_ker.mpr hsub
    rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
    have hae :
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H₁ ((2 * Real.pi) • ξ) * ρ₁).trace) =ᵐ[volume]
          fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H₂ ((2 * Real.pi) • ξ) * ρ₂).trace := by
      refine (memLp_rescaled_trace hH₁ ρ₁).coeFn_toLp.symm.trans ?_
      rw [sub_eq_zero.mp hker]
      exact (memLp_rescaled_trace hH₂ ρ₂).coeFn_toLp
    rcases isAdmissibleHashedOp_iff.mp hH₁ with ⟨hcont₁, -⟩
    rcases isAdmissibleHashedOp_iff.mp hH₂ with ⟨hcont₂, -⟩
    have hc₁ : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (H₁ ((2 * Real.pi) • ξ) * ρ₁).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    have hc₂ : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (H₂ ((2 * Real.pi) • ξ) * ρ₂).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    have hpt := congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hc₁ hc₂).mp hae)
      ((2 * Real.pi)⁻¹ • p)
    rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at hpt
  · intro hall
    congr 2
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun ξ ↦ hall ((2 * Real.pi) • ξ)

/-- For an admissible hashed operator `H`, two state operators `ρ, ρ'` generate the same
quasi-joint-probability distribution `qjpd H ρ = qjpd H ρ'` if and only if
`Tr[H p * ρ] = Tr[H p * ρ']` for all `p ∈ ℝⁿ`. -/
theorem qjpd_eq_iff_trace_eq {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ ρ' : Matrix m m ℂ) :
    qjpd H ρ = qjpd H ρ' ↔ ∀ p, (H p * ρ).trace = (H p * ρ').trace :=
  qjpd_eq_qjpd_iff_trace_eq hH hH ρ ρ'

private lemma isHermitian_real_smul {m : Type*} {A : Matrix m m ℂ} (hA : A.IsHermitian) (α : ℝ) :
    (((α : ℂ) • A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; simp

private lemma isHermitian_add_real_smul_one {m : Type*} [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    (A + (c : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp

private lemma exp_smul_one {m : Type*} [Fintype m] [DecidableEq m] (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix m m ℂ)) = Complex.exp z • (1 : Matrix m m ℂ) := by
  have hdiag : z • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ : m ↦ z) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  · simp [h]

private lemma unitaryExp_add_real_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (c s : ℝ) :
    unitaryExp (A + (c : ℂ) • (1 : Matrix m m ℂ)) s =
      Complex.exp (-Complex.I * (s : ℂ) * (c : ℂ)) • unitaryExp A s := by
  rw [unitaryExp_def, unitaryExp_def, smul_add, smul_smul]
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • A)
      ((-Complex.I * (s : ℂ) * (c : ℂ)) • (1 : Matrix m m ℂ)) :=
    (Commute.one_right _).smul_right _ |>.smul_left _
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, mul_smul_comm, mul_one]

private lemma unitaryExp_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) (s : ℝ) :
    unitaryExp (U * A * Uᴴ) s = U * unitaryExp A s * Uᴴ := by
  have hmul1 : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  have hmul2 : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  let u : (Matrix m m ℂ)ˣ := ⟨U, Uᴴ, hmul1, hmul2⟩
  have hsmul : (-Complex.I * (s : ℂ)) • (U * A * Uᴴ) =
      (u : Matrix m m ℂ) * ((-Complex.I * (s : ℂ)) • A) * (↑u⁻¹ : Matrix m m ℂ) := by
    dsimp [u]; rw [mul_smul_comm, smul_mul_assoc]
  rw [unitaryExp_def, unitaryExp_def, hsmul, Matrix.exp_units_conj]; rfl

/-- Nonzero real scaling of the first observable preserves state distinguishability of the
two-observable Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_smul_left_iff {m : Type*} [Fintype m]
    [DecidableEq m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α : ℝ} (hα : α ≠ 0) :
    IsStateDistinguishable (kirkwoodDiracDist2 ((α : ℂ) • A) B) ↔
      IsStateDistinguishable (kirkwoodDiracDist2 A B) := by
  have hAdm₁ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 (isHermitian_real_smul hA α) hB
  have hAdm₂ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA hB
  have hH_eq (p : EuclideanSpace ℝ (Fin 2)) :
      kirkwoodDiracHashedOp2 ((α : ℂ) • A) B p =
        kirkwoodDiracHashedOp2 A B (phaseVec2 (α * p.ofLp 0) (p.ofLp 1)) := by
    simp only [kirkwoodDiracHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
      unitaryExp_def, smul_smul]
    congr 3; push_cast; ring
  have hdist_iff (ρ ρ' : Matrix m m ℂ) :
      kirkwoodDiracDist2 ((α : ℂ) • A) B ρ = kirkwoodDiracDist2 ((α : ℂ) • A) B ρ' ↔
        kirkwoodDiracDist2 A B ρ = kirkwoodDiracDist2 A B ρ' := by
    rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₁,
      kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₂]
    refine ⟨fun hall q ↦ ?_, fun hall p ↦ by rw [hH_eq]; exact hall _⟩
    have hq := hall (phaseVec2 (α⁻¹ * q.ofLp 0) (q.ofLp 1))
    rw [hH_eq] at hq; simpa [mul_inv_cancel_left₀ hα] using hq
  simp only [isStateDistinguishable_iff, hdist_iff]

/-- Nonzero real scaling of the second observable preserves state distinguishability of the
two-observable Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_smul_right_iff {m : Type*} [Fintype m]
    [DecidableEq m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {β : ℝ} (hβ : β ≠ 0) :
    IsStateDistinguishable (kirkwoodDiracDist2 A ((β : ℂ) • B)) ↔
      IsStateDistinguishable (kirkwoodDiracDist2 A B) := by
  have hAdm₁ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA (isHermitian_real_smul hB β)
  have hAdm₂ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA hB
  have hH_eq (p : EuclideanSpace ℝ (Fin 2)) :
      kirkwoodDiracHashedOp2 A ((β : ℂ) • B) p =
        kirkwoodDiracHashedOp2 A B (phaseVec2 (p.ofLp 0) (β * p.ofLp 1)) := by
    simp only [kirkwoodDiracHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
      unitaryExp_def, smul_smul]
    congr 3; push_cast; ring
  have hdist_iff (ρ ρ' : Matrix m m ℂ) :
      kirkwoodDiracDist2 A ((β : ℂ) • B) ρ = kirkwoodDiracDist2 A ((β : ℂ) • B) ρ' ↔
        kirkwoodDiracDist2 A B ρ = kirkwoodDiracDist2 A B ρ' := by
    rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₁,
      kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₂]
    refine ⟨fun hall q ↦ ?_, fun hall p ↦ by rw [hH_eq]; exact hall _⟩
    have hq := hall (phaseVec2 (q.ofLp 0) (β⁻¹ * q.ofLp 1))
    rw [hH_eq] at hq; simpa [mul_inv_cancel_left₀ hβ] using hq
  simp only [isStateDistinguishable_iff, hdist_iff]

/-- Real identity shift `A ↦ A + c • 1` preserves state distinguishability of the two-observable
Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_left_iff {m : Type*} [Fintype m]
    [DecidableEq m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    IsStateDistinguishable (kirkwoodDiracDist2 (A + (c : ℂ) • 1) B) ↔
      IsStateDistinguishable (kirkwoodDiracDist2 A B) := by
  have hAdm₁ :=
    isAdmissibleHashedOp_kirkwoodDiracHashedOp2 (isHermitian_add_real_smul_one hA c) hB
  have hAdm₂ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA hB
  have hdist_iff (ρ ρ' : Matrix m m ℂ) :
      kirkwoodDiracDist2 (A + (c : ℂ) • 1) B ρ = kirkwoodDiracDist2 (A + (c : ℂ) • 1) B ρ' ↔
        kirkwoodDiracDist2 A B ρ = kirkwoodDiracDist2 A B ρ' := by
    rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₁,
      kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₂]
    refine forall_congr' fun p ↦ ?_
    simp only [kirkwoodDiracHashedOp2_apply, unitaryExp_add_real_smul_one, smul_mul_assoc,
      Matrix.trace_smul, smul_eq_mul, mul_eq_mul_left_iff, Complex.exp_ne_zero, or_false]
  simp only [isStateDistinguishable_iff, hdist_iff]

/-- Real identity shift `B ↦ B + d • 1` preserves state distinguishability of the two-observable
Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_right_iff {m : Type*} [Fintype m]
    [DecidableEq m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (d : ℝ) :
    IsStateDistinguishable (kirkwoodDiracDist2 A (B + (d : ℂ) • 1)) ↔
      IsStateDistinguishable (kirkwoodDiracDist2 A B) := by
  have hAdm₁ :=
    isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA (isHermitian_add_real_smul_one hB d)
  have hAdm₂ := isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA hB
  have hdist_iff (ρ ρ' : Matrix m m ℂ) :
      kirkwoodDiracDist2 A (B + (d : ℂ) • 1) ρ = kirkwoodDiracDist2 A (B + (d : ℂ) • 1) ρ' ↔
        kirkwoodDiracDist2 A B ρ = kirkwoodDiracDist2 A B ρ' := by
    rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₁,
      kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_eq_iff_trace_eq hAdm₂]
    refine forall_congr' fun p ↦ ?_
    simp only [kirkwoodDiracHashedOp2_apply, unitaryExp_add_real_smul_one, mul_smul_comm,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_eq_mul_left_iff, Complex.exp_ne_zero,
      or_false]
  simp only [isStateDistinguishable_iff, hdist_iff]

/-- Simultaneous unitary conjugation `A ↦ U A Uᴴ`, `B ↦ U B Uᴴ`, `ρ ↦ U ρ Uᴴ` leaves the
two-observable Kirkwood-Dirac distribution invariant. -/
theorem kirkwoodDiracDist2_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist2 (U * A * Uᴴ) (U * B * Uᴴ) (U * ρ * Uᴴ) =
      kirkwoodDiracDist2 A B ρ := by
  have hmul2 : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have hUA : (U * A * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr hA
  have hUB : (U * B * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr hB
  rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def,
    qjpd_eq_qjpd_iff_trace_eq (isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hUA hUB)
      (isAdmissibleHashedOp_kirkwoodDiracHashedOp2 hA hB)]
  intro p
  rw [kirkwoodDiracHashedOp2_apply, kirkwoodDiracHashedOp2_apply, unitaryExp_conj_unitary hU A,
    unitaryExp_conj_unitary hU B]
  have hprod :
      U * unitaryExp A (p.ofLp 0) * Uᴴ * (U * unitaryExp B (p.ofLp 1) * Uᴴ) * (U * ρ * Uᴴ) =
        U * (unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1) * ρ) * Uᴴ := by
    calc U * unitaryExp A (p.ofLp 0) * Uᴴ * (U * unitaryExp B (p.ofLp 1) * Uᴴ) * (U * ρ * Uᴴ)
        = U * unitaryExp A (p.ofLp 0) * (Uᴴ * U) * unitaryExp B (p.ofLp 1) *
            (Uᴴ * U) * ρ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (unitaryExp A (p.ofLp 0) * unitaryExp B (p.ofLp 1) * ρ) * Uᴴ := by
            rw [hmul2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_conj_of_conjTranspose_mul_self hmul2]

/-- Simultaneous unitary conjugation `(U A Uᴴ, U B Uᴴ)` preserves state distinguishability of the
two-observable Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_conj_unitary {m : Type*} [Fintype m]
    [DecidableEq m] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B)) :
    IsStateDistinguishable (kirkwoodDiracDist2 (U * A * Uᴴ) (U * B * Uᴴ)) := by
  have hmul1 : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  rw [isStateDistinguishable_iff] at hdist ⊢
  intro ρ ρ' hρ hρ' heq
  have hUinv_unit : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hmul1
  have hρ_inv : (Uᴴ * ρ * U).IsDensityMatrix := by
    simpa using hρ.conj_of_conjTranspose_mul_self hUinv_unit
  have hρ'_inv : (Uᴴ * ρ' * U).IsDensityMatrix := by
    simpa using hρ'.conj_of_conjTranspose_mul_self hUinv_unit
  have hconj (X : Matrix m m ℂ) : U * (Uᴴ * X * U) * Uᴴ = X := by
    calc U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hmul1, Matrix.one_mul, Matrix.mul_one]
  have heq' : kirkwoodDiracDist2 A B (Uᴴ * ρ * U) = kirkwoodDiracDist2 A B (Uᴴ * ρ' * U) := by
    rw [← kirkwoodDiracDist2_conj_unitary hU hA hB (Uᴴ * ρ * U),
      ← kirkwoodDiracDist2_conj_unitary hU hA hB (Uᴴ * ρ' * U), hconj ρ, hconj ρ', heq]
  rw [← hconj ρ, ← hconj ρ', hdist hρ_inv hρ'_inv heq']

/-- Canonical second Pauli observable `B_φ = cos φ · σ₃ + sin φ · σ₁` in the `xz`-plane. -/
def canonicalObsB (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • pauliMat 2 + (Real.sin φ : ℂ) • pauliMat 0

/-- Definitional formula for `canonicalObsB`. -/
theorem canonicalObsB_def (φ : ℝ) :
    canonicalObsB φ = (Real.cos φ : ℂ) • pauliMat 2 + (Real.sin φ : ℂ) • pauliMat 0 := by rfl

/-- `canonicalObsB φ` equals `TauCeti.pauli ![sin φ, 0, cos φ]`. -/
theorem canonicalObsB_eq_pauli (φ : ℝ) :
    canonicalObsB φ = TauCeti.pauli ![Real.sin φ, 0, Real.cos φ] := by
  rw [canonicalObsB_def, pauliMat_entries.2.2, pauliMat_entries.1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- `canonicalObsB φ` is Hermitian for every angle `φ : ℝ`. -/
theorem isHermitian_canonicalObsB (φ : ℝ) : (canonicalObsB φ).IsHermitian := by
  rw [canonicalObsB_eq_pauli]; exact TauCeti.isHermitian_pauli _

/-- Four-element possible-value set `{(±1, ±1)}` in `ℝ²` for unit-norm Pauli observables. -/
def pauliPossibleValues : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {phaseVec2 1 1, phaseVec2 1 (-1), phaseVec2 (-1) 1, phaseVec2 (-1) (-1)}

/-- Joint spectral weight matrix `(1/4) (I + α₁ σ₃) (I + α₂ B_φ)` for the canonical pair
`(σ₃, B_φ)` at `α ∈ ℝ²`. -/
def kdCanonicalWeight (φ : ℝ) (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    ((1 + (α.ofLp 0 : ℂ) • pauliMat 2) * (1 + (α.ofLp 1 : ℂ) • canonicalObsB φ))

/-- Definitional formula for `kdCanonicalWeight`. -/
theorem kdCanonicalWeight_def (φ : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    kdCanonicalWeight φ α =
      ((1 / 4 : ℝ) : ℂ) •
        ((1 + (α.ofLp 0 : ℂ) • pauliMat 2) * (1 + (α.ofLp 1 : ℂ) • canonicalObsB φ)) := by rfl

/-- Scalar Kirkwood-Dirac delta-weight `K^φ_ρ(α) = Tr[kdCanonicalWeight φ α * ρ]` for the
canonical pair `(σ₃, B_φ)`. -/
def kdCanonicalCoeff (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (α : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (kdCanonicalWeight φ α * ρ).trace

/-- Definitional formula for `kdCanonicalCoeff`. -/
theorem kdCanonicalCoeff_def (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    kdCanonicalCoeff φ ρ α = (kdCanonicalWeight φ α * ρ).trace := by rfl

private lemma sum_pauliPossibleValues {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ pauliPossibleValues, f α =
      f (phaseVec2 1 1) + f (phaseVec2 1 (-1)) +
        f (phaseVec2 (-1) 1) + f (phaseVec2 (-1) (-1)) := by
  have h12 : phaseVec2 1 1 ∉
      ({phaseVec2 1 (-1), phaseVec2 (-1) 1,
        phaseVec2 (-1) (-1)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num
  have h23 : phaseVec2 1 (-1) ∉
      ({phaseVec2 (-1) 1, phaseVec2 (-1) (-1)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num
  have h34 : phaseVec2 (-1) 1 ≠ phaseVec2 (-1) (-1) := by
    simp only [ne_eq, phaseVec2_inj]; norm_num
  unfold pauliPossibleValues
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_pair h34]; abel

private lemma unitaryExp_pauliMat_two (s : ℝ) :
    unitaryExp (pauliMat 2) s =
      Matrix.of ![![Complex.exp (-Complex.I * (s : ℂ)), 0],
        ![0, Complex.exp (Complex.I * (s : ℂ))]] := by
  have hpauli : pauliMat 2 = (2 : ℂ) • spinHalf 2 := by
    rw [spinHalf_def, smul_smul]; norm_num
  have hscale : unitaryExp (pauliMat 2) s = unitaryExp (spinHalf 2) (2 * s) := by
    rw [unitaryExp_def, unitaryExp_def, hpauli, smul_smul]; congr 2; push_cast; ring
  rw [hscale, unitaryExp_spinHalf_two (2 * s)]
  have h2 : (2 * s) / 2 = s := by ring
  rw [h2]

/-- Closed-form matrix exponential `e^{-i t B_φ}` for `B_φ = cos φ · σ₃ + sin φ · σ₁`. -/
theorem unitaryExp_canonicalObsB (φ t : ℝ) :
    unitaryExp (canonicalObsB φ) t =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![(1 + (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) +
                (1 - (Real.cos φ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)),
              (Real.sin φ : ℂ) *
                (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ)))],
            ![(Real.sin φ : ℂ) *
                (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))),
              (1 - (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) +
                (1 + (Real.cos φ : ℂ)) * Complex.exp (Complex.I * (t : ℂ))]] := by
  let W := unitaryExp (spinHalf 1) φ
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    unitaryExp_mem_unitaryGroup (isHermitian_spinHalf 1) φ
  have hcos : Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 = Real.cos φ := by
    have h1 := Real.cos_two_mul (φ / 2)
    have harg : 2 * (φ / 2) = φ := by ring
    rw [harg] at h1; linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  have hcos_plus : 2 * Real.cos (φ / 2) ^ 2 = 1 + Real.cos φ := by
    linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  have hsin_minus : 2 * Real.sin (φ / 2) ^ 2 = 1 - Real.cos φ := by
    linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  have hsin2 : 2 * Real.sin (φ / 2) * Real.cos (φ / 2) = Real.sin φ := by
    have h := Real.sin_two_mul (φ / 2)
    have harg : 2 * (φ / 2) = φ := by ring
    rw [harg] at h; linarith
  have hc2 : ((Real.cos (φ / 2) : ℂ) ^ 2) = ((1 / 2 : ℝ) : ℂ) * (1 + (Real.cos φ : ℂ)) := by
    norm_cast; linarith
  have hs2 : ((Real.sin (φ / 2) : ℂ) ^ 2) = ((1 / 2 : ℝ) : ℂ) * (1 - (Real.cos φ : ℂ)) := by
    norm_cast; linarith
  have hsc : ((Real.cos (φ / 2) : ℂ) * (Real.sin (φ / 2) : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) * (Real.sin φ : ℂ) := by norm_cast; linarith
  have hcosC : ((Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2) =
      (Real.cos φ : ℂ) := by norm_cast
  have hsinC : (2 : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) =
      (Real.sin φ : ℂ) := by norm_cast
  have hconj_B : canonicalObsB φ = W * pauliMat 2 * Wᴴ := by
    rw [canonicalObsB_def, pauliMat_entries.2.2, pauliMat_entries.1]
    simp only [W, unitaryExp_spinHalf_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp [Matrix.mul_apply, Matrix.conjTranspose_apply]
       simp only [Fin.sum_univ_two]
       dsimp
       simp only [map_neg, Complex.conj_ofReal])
    · linear_combination -hcosC
    · linear_combination -hsinC
    · linear_combination -hsinC
    · linear_combination hcosC
  rw [hconj_B, unitaryExp_conj_unitary hW_unit (pauliMat 2) t, unitaryExp_pauliMat_two t]
  simp only [W, unitaryExp_spinHalf_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp [Matrix.mul_apply, Matrix.conjTranspose_apply]
     simp only [Fin.sum_univ_two]
     dsimp
     simp only [map_neg, Complex.conj_ofReal])
  · linear_combination
      Complex.exp (-Complex.I * (t : ℂ)) * hc2 + Complex.exp (Complex.I * (t : ℂ)) * hs2
  · linear_combination
      (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) * hsc
  · linear_combination
      (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) * hsc
  · linear_combination
      Complex.exp (-Complex.I * (t : ℂ)) * hs2 + Complex.exp (Complex.I * (t : ℂ)) * hc2

/-- Closed-form `2 × 2` matrix of the Kirkwood-Dirac hashed operator `e^{-i s σ₃} e^{-i t B_φ}`
for the canonical pair `(σ₃, B_φ)`. -/
theorem kirkwoodDiracHashedOp2_pauliMat_two_canonicalObsB (φ s t : ℝ) :
    kirkwoodDiracHashedOp2 (pauliMat 2) (canonicalObsB φ) (phaseVec2 s t) =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![Complex.exp (-Complex.I * (s : ℂ)) *
                ((1 + (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) +
                  (1 - (Real.cos φ : ℂ)) * Complex.exp (Complex.I * (t : ℂ))),
              Complex.exp (-Complex.I * (s : ℂ)) *
                (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
                (Real.sin φ : ℂ)],
            ![Complex.exp (Complex.I * (s : ℂ)) *
                (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
                (Real.sin φ : ℂ),
              Complex.exp (Complex.I * (s : ℂ)) *
                ((1 - (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) +
                  (1 + (Real.cos φ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))]] := by
  rw [kirkwoodDiracHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    unitaryExp_pauliMat_two, unitaryExp_canonicalObsB]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; dsimp; ring)

private lemma kirkwoodDiracHashedOp2_canonical_eq_planeWave_sum (φ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (pauliMat 2) (canonicalObsB φ) p =
      ∑ α ∈ pauliPossibleValues,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • kdCanonicalWeight φ α := by
  conv_lhs => rw [← phaseVec2_eta p]
  rw [kirkwoodDiracHashedOp2_pauliMat_two_canonicalObsB, sum_pauliPossibleValues]
  have hp (x y : ℝ) :
      Complex.exp (-Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ)) =
        Complex.exp (-Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]
    have hin : ⟪p, phaseVec2 x y⟫_ℝ = p.ofLp 0 * x + p.ofLp 1 * y := by
      conv_lhs => rw [← phaseVec2_eta p]
      exact inner_phaseVec2 _ _ _ _
    rw [hin]; congr 1; push_cast; ring
  have hexp_neg (r : ℝ) : Complex.exp (-Complex.I * (r : ℂ) * (-1 : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ)) := by congr 1; ring
  have hexp_pos (r : ℝ) : Complex.exp (-Complex.I * (r : ℂ) * (1 : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ)) := by congr 1; ring
  simp only [hp, Complex.ofReal_one, Complex.ofReal_neg, hexp_neg, hexp_pos,
    kdCanonicalWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, canonicalObsB_def,
    pauliMat_entries.2.2, pauliMat_entries.1]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [Matrix.mul_apply]
     simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
       one_ne_zero]
     dsimp; push_cast; ring)

/-- Discrete Dirac-delta expansion of the Kirkwood-Dirac distribution for the canonical pair
`(σ₃, B_φ)` over `(±1, ±1)`. -/
theorem kirkwoodDiracDist2_canonical_eq_sum (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kirkwoodDiracDist2 (pauliMat 2) (canonicalObsB φ) ρ =
      ∑ α ∈ pauliPossibleValues, kdCanonicalCoeff φ ρ α • TemperedDistribution.delta α := by
  rw [kirkwoodDiracDist2_def]
  exact qjpd_eq_sum_delta_of_planeWave_sum pauliPossibleValues (kdCanonicalWeight φ)
    (kirkwoodDiracHashedOp2_canonical_eq_planeWave_sum φ) ρ

private lemma kdCanonicalCoeff_formula (φ a b c x y : ℝ) :
    kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 x y) =
      (1 / 4 : ℂ) *
        (((1 + (x : ℂ)) * (1 + (y : ℂ) * (Real.cos φ : ℂ)) * (a : ℂ) +
          (1 - (x : ℂ)) * (1 - (y : ℂ) * (Real.cos φ : ℂ)) * (1 - (a : ℂ))) +
         (y : ℂ) * (Real.sin φ : ℂ) *
           ((1 + (x : ℂ)) * ((b : ℂ) + Complex.I * (c : ℂ)) +
            (1 - (x : ℂ)) * ((b : ℂ) - Complex.I * (c : ℂ)))) := by
  rw [kdCanonicalCoeff_def, kdCanonicalWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    canonicalObsB_def, pauliMat_entries.2.2, pauliMat_entries.1, densityMat2D_def, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring

/-- Explicit `(+, +)` Kirkwood-Dirac coefficient `K^φ_{++}` for `(σ₃, B_φ)` on
`densityMat2D a b c`. -/
theorem kdCanonicalCoeff_pp (φ a b c : ℝ) :
    kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 1) =
      ((1 + (Real.cos φ : ℂ)) / 2) * (a : ℂ) +
        ((Real.sin φ : ℂ) / 2) * ((b : ℂ) + Complex.I * (c : ℂ)) := by
  rw [kdCanonicalCoeff_formula]; push_cast; ring

/-- Explicit `(+, -)` Kirkwood-Dirac coefficient `K^φ_{+-}` for `(σ₃, B_φ)` on
`densityMat2D a b c`. -/
theorem kdCanonicalCoeff_pm (φ a b c : ℝ) :
    kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 (-1)) =
      ((1 - (Real.cos φ : ℂ)) / 2) * (a : ℂ) -
        ((Real.sin φ : ℂ) / 2) * ((b : ℂ) + Complex.I * (c : ℂ)) := by
  rw [kdCanonicalCoeff_formula]; push_cast; ring

/-- Explicit `(-, +)` Kirkwood-Dirac coefficient `K^φ_{-+}` for `(σ₃, B_φ)` on
`densityMat2D a b c`. -/
theorem kdCanonicalCoeff_mp (φ a b c : ℝ) :
    kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 (-1) 1) =
      ((1 - (Real.cos φ : ℂ)) / 2) * (1 - (a : ℂ)) +
        ((Real.sin φ : ℂ) / 2) * ((b : ℂ) - Complex.I * (c : ℂ)) := by
  rw [kdCanonicalCoeff_formula]; push_cast; ring

/-- Explicit `(-, -)` Kirkwood-Dirac coefficient `K^φ_{--}` for `(σ₃, B_φ)` on
`densityMat2D a b c`. -/
theorem kdCanonicalCoeff_mm (φ a b c : ℝ) :
    kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 (-1) (-1)) =
      ((1 + (Real.cos φ : ℂ)) / 2) * (1 - (a : ℂ)) -
        ((Real.sin φ : ℂ) / 2) * ((b : ℂ) - Complex.I * (c : ℂ)) := by
  rw [kdCanonicalCoeff_formula]; push_cast; ring

/-- Linear inversion formula recovering `a` from `K^φ_{++}` and `K^φ_{+-}`. -/
theorem kdCanonicalCoeff_inv_a (φ a b c : ℝ) :
    (a : ℂ) =
      kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 1) +
        kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 (-1)) := by
  rw [kdCanonicalCoeff_pp, kdCanonicalCoeff_pm]; ring

/-- Exact linear inversion formula recovering `b` from `K^φ_{++}`, `K^φ_{+-}`, and `K^φ_{-+}` when
`sin φ ≠ 0`. -/
theorem kdCanonicalCoeff_inv_b {φ : ℝ} (hφ : Real.sin φ ≠ 0) (a b c : ℝ) :
    (b : ℂ) =
      (kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 1) +
          kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 (-1) 1) -
          (1 - (Real.cos φ : ℂ)) / 2 -
          (Real.cos φ : ℂ) *
            (kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 1) +
              kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 (-1)))) /
        (Real.sin φ : ℂ) := by
  have hsin : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  rw [kdCanonicalCoeff_pp, kdCanonicalCoeff_mp, kdCanonicalCoeff_pm]
  field_simp [hsin]; ring

/-- Explicit counterexample at `φ = π / 3` on `rhoZMinus` (`a = 0, b = 0, c = 0`) refuting printed
Equation (109) `(K^φ_{++} + K^φ_{-+} - 1) / sin φ - (K^φ_{++} + K^φ_{+-}) / tan φ`: both
`sin(π / 3)` and `tan(π / 3)` are nonzero, yet the printed expression evaluates to `-√3 / 2 ≠ 0`. -/
theorem kdCanonicalCoeff_inv_b_printed_counterexample :
    let φ : ℝ := Real.pi / 3
    let printedB : ℂ :=
      (kdCanonicalCoeff φ rhoZMinus (phaseVec2 1 1) +
          kdCanonicalCoeff φ rhoZMinus (phaseVec2 (-1) 1) - 1) /
        (Real.sin φ : ℂ) -
      (kdCanonicalCoeff φ rhoZMinus (phaseVec2 1 1) +
          kdCanonicalCoeff φ rhoZMinus (phaseVec2 1 (-1))) /
        (Real.tan φ : ℂ)
    Real.sin φ ≠ 0 ∧ Real.tan φ ≠ 0 ∧ rhoZMinus.IsDensityMatrix ∧ (rhoZMinus 1 0).re = 0 ∧
      printedB = -((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧ printedB ≠ (((rhoZMinus 1 0).re : ℝ) : ℂ) := by
  dsimp only
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have htan : Real.tan (Real.pi / 3) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]; ring
  have hsin_ne : Real.sin (Real.pi / 3) ≠ 0 := by rw [hsin]; positivity
  have htan_ne : Real.tan (Real.pi / 3) ≠ 0 := by rw [htan]; exact hsq3
  have hzm : rhoZMinus = densityMat2D 0 0 0 := by
    rw [rhoZMinus_eq, densityMat2D_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hre0 : (rhoZMinus 1 0).re = 0 := by rw [rhoZMinus_eq]; simp
  have hval :
      (kdCanonicalCoeff (Real.pi / 3) rhoZMinus (phaseVec2 1 1) +
          kdCanonicalCoeff (Real.pi / 3) rhoZMinus (phaseVec2 (-1) 1) - 1) /
        (Real.sin (Real.pi / 3) : ℂ) -
      (kdCanonicalCoeff (Real.pi / 3) rhoZMinus (phaseVec2 1 1) +
          kdCanonicalCoeff (Real.pi / 3) rhoZMinus (phaseVec2 1 (-1))) /
        (Real.tan (Real.pi / 3) : ℂ) = -((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [hzm, kdCanonicalCoeff_pp, kdCanonicalCoeff_mp, kdCanonicalCoeff_pm, hsin, hcos, htan]
    have hsq3C : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq3
    have hsq3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    field_simp [hsq3C]
    rw [hsq3_sq]; norm_num
  refine ⟨hsin_ne, htan_ne, isDensityMatrix_rhoZMinus, hre0, hval, ?_⟩
  rw [hval, hre0, Complex.ofReal_zero]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  linarith

/-- Linear inversion formula recovering `c` from `K^φ_{++}` and `K^φ_{--}` when `sin φ ≠ 0`. -/
theorem kdCanonicalCoeff_inv_c {φ : ℝ} (hφ : Real.sin φ ≠ 0) (a b c : ℝ) :
    (c : ℂ) =
      (kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 1 1) +
          kdCanonicalCoeff φ (densityMat2D a b c) (phaseVec2 (-1) (-1)) -
          (1 + (Real.cos φ : ℂ)) / 2) /
        (Complex.I * (Real.sin φ : ℂ)) := by
  have hsin : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  rw [kdCanonicalCoeff_pp, kdCanonicalCoeff_mm]
  field_simp [hsin, Complex.I_ne_zero]; ring

/-- For any angle `φ : ℝ` with `φ ≠ n π` (`n ∈ ℤ`), the Kirkwood-Dirac distribution of the
canonical pair `(σ₃, cos φ · σ₃ + sin φ · σ₁)` completely distinguishes two-state density
matrices. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_canonical {φ : ℝ}
    (hφ : ∀ n : ℤ, φ ≠ n * Real.pi) :
    IsStateDistinguishable (kirkwoodDiracDist2 (pauliMat 2) (canonicalObsB φ)) := by
  have hsin : Real.sin φ ≠ 0 := fun h0 ↦
    let ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    hφ n hn.symm
  rw [isStateDistinguishable_iff]
  intro ρ ρ' hρ hρ' hdist
  rw [eq_densityMat2D hρ.isHermitian hρ.trace, eq_densityMat2D hρ'.isHermitian hρ'.trace]
    at hdist ⊢
  set a := (ρ 0 0).re; set b := (ρ 1 0).re; set c := (ρ 1 0).im
  set a' := (ρ' 0 0).re; set b' := (ρ' 1 0).re; set c' := (ρ' 1 0).im
  rw [kirkwoodDiracDist2_canonical_eq_sum, kirkwoodDiracDist2_canonical_eq_sum,
    TemperedDistribution.sum_smul_delta_eq_iff] at hdist
  have hpp := hdist (phaseVec2 1 1) (by simp [pauliPossibleValues])
  have hpm := hdist (phaseVec2 1 (-1)) (by simp [pauliPossibleValues])
  have hmp := hdist (phaseVec2 (-1) 1) (by simp [pauliPossibleValues])
  have hmm := hdist (phaseVec2 (-1) (-1)) (by simp [pauliPossibleValues])
  have ha : (a : ℂ) = (a' : ℂ) := by
    rw [kdCanonicalCoeff_inv_a φ a b c, kdCanonicalCoeff_inv_a φ a' b' c', hpp, hpm]
  have hb : (b : ℂ) = (b' : ℂ) := by
    rw [kdCanonicalCoeff_inv_b hsin a b c, kdCanonicalCoeff_inv_b hsin a' b' c', hpp, hmp, hpm]
  have hc : (c : ℂ) = (c' : ℂ) := by
    rw [kdCanonicalCoeff_inv_c hsin a b c, kdCanonicalCoeff_inv_c hsin a' b' c', hpp, hmm]
  rw [densityMat2D_inj]
  exact ⟨Complex.ofReal_injective ha, Complex.ofReal_injective hb, Complex.ofReal_injective hc⟩

private lemma dotProduct_self_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have hnonneg : 0 ≤ u ⬝ᵥ u := by
    simp only [Fin.sum_univ_three, dotProduct]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hu ?_
  have hsq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 0 := by
    simpa [Fin.sum_univ_three, dotProduct] using h0.symm
  have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  ext i; fin_cases i <;> dsimp <;> assumption

/-- Any pair of non-collinear vectors `u, v : Fin 3 → ℝ` (`u ⨯₃ v ≠ 0`) can be simultaneously
rotated by a special orthogonal matrix `R ∈ SO(3)` into `ru • ![0, 0, 1]` and
`rv • ![sin φ, 0, cos φ]` with `ru ≠ 0`, `rv ≠ 0`, and `φ ≠ n π`. -/
theorem exists_so3_frame_of_cross_ne_zero {u v : Fin 3 → ℝ} (hcross : u ⨯₃ v ≠ 0) :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ru rv φ : ℝ),
      ru ≠ 0 ∧ rv ≠ 0 ∧ (∀ n : ℤ, φ ≠ n * Real.pi) ∧
      u = ru • ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ∧
      v = rv • ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![Real.sin φ, 0, Real.cos φ]) := by
  have hu_ne : u ≠ 0 := by rintro rfl; exact hcross (by simp)
  have hv_ne : v ≠ 0 := by rintro rfl; exact hcross (by simp)
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu_ne
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  let ru : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hru_pos : 0 < ru := Real.sqrt_pos.mpr hu_pos
  have hru_ne : ru ≠ 0 := hru_pos.ne'
  have hru_sq : ru ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_pos.le
  let e₃ : Fin 3 → ℝ := ru⁻¹ • u
  have he₃_unit : e₃ ⬝ᵥ e₃ = 1 := by
    simp only [e₃, Fin.sum_univ_three, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, dotProduct] at hru_sq
    field_simp [hru_ne]; linarith
  let α : ℝ := e₃ ⬝ᵥ v
  let w : Fin 3 → ℝ := v - α • e₃
  have he₃_w : e₃ ⬝ᵥ w = 0 := by
    have hsub : e₃ ⬝ᵥ (v - α • e₃) = e₃ ⬝ᵥ v - α * (e₃ ⬝ᵥ e₃) := by
      simp only [Fin.sum_univ_three, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, he₃_unit]; simp [α]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = (α * ru⁻¹) • u := by rw [sub_eq_zero.mp hw0]; simp [e₃, smul_smul]
    apply hcross
    rw [hv_eq, cross_apply]
    ext i; fin_cases i <;> (dsimp; ring)
  have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
  let rw_len : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hrw_pos : 0 < rw_len := Real.sqrt_pos.mpr hw_pos
  have hrw_ne : rw_len ≠ 0 := hrw_pos.ne'
  have hrw_sq : rw_len ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_pos.le
  let e₁ : Fin 3 → ℝ := rw_len⁻¹ • w
  have he₁_unit : e₁ ⬝ᵥ e₁ = 1 := by
    simp only [e₁, Fin.sum_univ_three, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, dotProduct] at hrw_sq
    field_simp [hrw_ne]; linarith
  have he₃_e₁ : e₃ ⬝ᵥ e₁ = 0 := by
    have hsm : e₃ ⬝ᵥ (rw_len⁻¹ • w) = rw_len⁻¹ * (e₃ ⬝ᵥ w) := by
      simp only [Fin.sum_univ_three, dotProduct, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsm, he₃_w, mul_zero]
  let e₂ : Fin 3 → ℝ := e₃ ⨯₃ e₁
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![e₁ 0, e₂ 0, e₃ 0], ![e₁ 1, e₂ 1, e₃ 1], ![e₁ 2, e₂ 2, e₃ 2]]
  have he₁_sq : e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1 := by
    simpa [Fin.sum_univ_three, dotProduct] using he₁_unit
  have he₃_sq : e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2 = 1 := by
    simpa [Fin.sum_univ_three, dotProduct] using he₃_unit
  have he₃_e₁_exp : e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2 = 0 := by
    simpa [Fin.sum_univ_three, dotProduct] using he₃_e₁
  have hlagrange :
      (e₃ 0 * e₃ 0 + e₃ 1 * e₃ 1 + e₃ 2 * e₃ 2) *
          (e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2) -
        (e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2) ^ 2 = 1 := by
    rw [he₃_sq, he₁_sq, he₃_e₁_exp]; norm_num
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp [M, e₂, cross_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
       simp only [Fin.sum_univ_three, Function.swap, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])
    · linear_combination he₁_sq
    · ring
    · linear_combination he₃_e₁_exp
    · ring
    · linear_combination hlagrange
    · ring
    · linear_combination he₃_e₁_exp
    · ring
    · linear_combination he₃_sq
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [M, e₂, cross_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hlagrange
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨M, hM_orth, hM_det⟩
  have hv_decomp : v = rw_len • e₁ + α • e₃ := by
    ext i
    simp only [e₁, w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hrw_ne, sub_add_cancel]
  let rv : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hrv_pos : 0 < rv := Real.sqrt_pos.mpr hv_pos
  have hrv_ne : rv ≠ 0 := hrv_pos.ne'
  have hrv_sq : rv ^ 2 = rw_len ^ 2 + α ^ 2 := by
    have hvv : v ⬝ᵥ v = rw_len ^ 2 * (e₁ ⬝ᵥ e₁) + 2 * rw_len * α * (e₃ ⬝ᵥ e₁) +
        α ^ 2 * (e₃ ⬝ᵥ e₃) := by
      rw [hv_decomp]
      simp only [Fin.sum_univ_three, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [he₁_unit, he₃_e₁, he₃_unit] at hvv
    linarith [Real.sq_sqrt hv_pos.le]
  have hunit : (rw_len / rv) ^ 2 + (α / rv) ^ 2 = 1 := by field_simp [hrv_ne]; linarith
  let φ : ℝ := Real.arccos (α / rv)
  have hcosφ : Real.cos φ = α / rv :=
    Real.cos_arccos (by nlinarith [sq_nonneg (rw_len / rv)])
      (by nlinarith [sq_nonneg (rw_len / rv)])
  have hsinφ : Real.sin φ = rw_len / rv := by
    have hsq' : 1 - (α / rv) ^ 2 = (rw_len / rv) ^ 2 := by linarith
    rw [Real.sin_arccos, hsq', Real.sqrt_sq (div_pos hrw_pos hrv_pos).le]
  have hsin_pos : 0 < Real.sin φ := by rw [hsinφ]; exact div_pos hrw_pos hrv_pos
  have hφ_ne : ∀ n : ℤ, φ ≠ n * Real.pi := fun n hn ↦
    hsin_pos.ne' (Real.sin_eq_zero_iff.mpr ⟨n, hn.symm⟩)
  refine ⟨R, ru, rv, φ, hru_ne, hrv_ne, hφ_ne, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      · dsimp [R, M, e₃, Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hru_ne]; ring
  · rw [hv_decomp]
    ext i
    fin_cases i <;>
      · dsimp [R, M, Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hsinφ, hcosφ]; field_simp [hrv_ne]; ring

private lemma eq_trace_half_add_pauli {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A = (((A.trace).re / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      TauCeti.pauli (TauCeti.pauliCoord (A - (((A.trace).re / 2 : ℝ) : ℂ) • 1)) := by
  let c : ℝ := (A.trace).re / 2
  let M : Matrix (Fin 2) (Fin 2) ℂ := A - (c : ℂ) • 1
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hA.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]; simp [M]
  have hconj : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  have htr_im : (A.trace).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have htr_eq : A.trace = ((A.trace).re : ℂ) := by apply Complex.ext <;> simp [htr_im]
  have hMtr : M.trace = 0 := by
    change (A - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0
    rw [Matrix.trace_sub, htr_eq, Matrix.trace_smul, Matrix.trace_one]
    simp only [c, Fintype.card_fin, smul_eq_mul]; push_cast; ring
  have hpauli := TauCeti.pauli_pauliCoord hMH hMtr
  change A = (c : ℂ) • 1 + TauCeti.pauli (TauCeti.pauliCoord M)
  rw [hpauli]; ext i j; simp [M]

/-- For any pair of non-commuting Hermitian two-state observables `A, B` (`A * B ≠ B * A`), the
Kirkwood-Dirac distribution `kirkwoodDiracDist2 A B` completely distinguishes all two-state density
matrices. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_of_not_commute
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hnc : A * B ≠ B * A) :
    IsStateDistinguishable (kirkwoodDiracDist2 A B) := by
  let cA : ℝ := (A.trace).re / 2
  let cB : ℝ := (B.trace).re / 2
  let u : Fin 3 → ℝ := TauCeti.pauliCoord (A - (cA : ℂ) • 1)
  let v : Fin 3 → ℝ := TauCeti.pauliCoord (B - (cB : ℂ) • 1)
  have hA_eq : A = TauCeti.pauli u + (cA : ℂ) • 1 := by
    rw [add_comm]; exact eq_trace_half_add_pauli hA
  have hB_eq : B = TauCeti.pauli v + (cB : ℂ) • 1 := by
    rw [add_comm]; exact eq_trace_half_add_pauli hB
  have hcross : u ⨯₃ v ≠ 0 := fun h0 ↦ hnc <| by
    have hcomm_pauli : TauCeti.pauli u * TauCeti.pauli v = TauCeti.pauli v * TauCeti.pauli u := by
      have hsub := TauCeti.pauli_mul_sub_mul_pauli u v
      rw [h0, map_zero, smul_zero] at hsub; exact sub_eq_zero.mp hsub
    have hsc : ((cB : ℂ) • ((cA : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        (cA : ℂ) • ((cB : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hA_eq, hB_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      smul_add, hcomm_pauli, hsc]
    abel
  rcases exists_so3_frame_of_cross_ne_zero hcross with
    ⟨R, ru, rv, φ, hru, hrv, hφ, hu_rot, hv_rot⟩
  rcases TauCeti.SU2.toSO3_surjective R with ⟨g, hg⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ := g
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.specialUnitaryGroup_le_unitaryGroup g.2
  have hconj_pauli (x : Fin 3 → ℝ) :
      TauCeti.pauli ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = U * TauCeti.pauli x * Uᴴ := by
    have hcoe : (R : Matrix (Fin 3) (Fin 3) ℝ) = TauCeti.pauliRotation ⟨U, hU⟩ := by
      rw [← hg, TauCeti.SU2.coe_toSO3]; rfl
    rw [hcoe, TauCeti.pauli_pauliRotation_mulVec]; rfl
  have hA0_eq : pauliMat 2 = TauCeti.pauli ![0, 0, 1] := by
    rw [pauliMat_entries.2.2]; ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hpauli_smul (r : ℝ) (x : Fin 3 → ℝ) :
      TauCeti.pauli (r • x) = (r : ℂ) • TauCeti.pauli x := by
    ext i j; simp [TauCeti.pauli.map_smul, Complex.real_smul]
  have hu_mat : TauCeti.pauli u = (ru : ℂ) • (U * pauliMat 2 * Uᴴ) := by
    rw [hu_rot, hpauli_smul, hconj_pauli, ← hA0_eq]
  have hv_mat : TauCeti.pauli v = (rv : ℂ) • (U * canonicalObsB φ * Uᴴ) := by
    rw [hv_rot, hpauli_smul, hconj_pauli, ← canonicalObsB_eq_pauli]
  have hmul2 : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have hUA0_H : (U * pauliMat 2 * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr (isHermitian_pauliMat 2)
  have hUB0_H : (U * canonicalObsB φ * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr (isHermitian_canonicalObsB φ)
  have hstep1 := isStateDistinguishable_kirkwoodDiracDist2_conj_unitary hU
    (isHermitian_pauliMat 2) (isHermitian_canonicalObsB φ)
    (isStateDistinguishable_kirkwoodDiracDist2_canonical hφ)
  have hstep2 :=
    (isStateDistinguishable_kirkwoodDiracDist2_smul_left_iff hUA0_H hUB0_H hru).mpr hstep1
  have hstep3 :
      IsStateDistinguishable (kirkwoodDiracDist2 (TauCeti.pauli u) (TauCeti.pauli v)) := by
    rw [hu_mat, hv_mat]
    exact (isStateDistinguishable_kirkwoodDiracDist2_smul_right_iff
      (isHermitian_real_smul hUA0_H ru) hUB0_H hrv).mpr hstep2
  have hstep4 := (isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_left_iff
    (TauCeti.isHermitian_pauli u) (TauCeti.isHermitian_pauli v) cA).mpr hstep3
  rw [hA_eq, hB_eq]
  exact (isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_right_iff
    (isHermitian_add_real_smul_one (TauCeti.isHermitian_pauli u) cA)
    (TauCeti.isHermitian_pauli v) cB).mpr hstep4

end Papers.arxiv_2309_06836
