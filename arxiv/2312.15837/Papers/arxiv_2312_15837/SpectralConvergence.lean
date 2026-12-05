module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.SpectralOperator.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Spectral and Strong Resolvent Convergence of Koopman Compressions

Formalization of the convergence theory of Section 3.2 of Zlatko Drmač
and Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational Analysis of Nonlinear
Dynamics*, `arXiv:2312.15837` (DOI `10.1137/24m1672584`), stated on canonical complex Hilbert spaces
with sharp operator-class hypotheses. Concrete Hilbert-space counterexamples illustrating the
implicit hypotheses in Section 3.2 are formalized in
`Papers.arxiv_2312_15837.SpectralConvergenceCounterexamples`.

## Main declarations
* `Papers.arxiv_2312_15837.ConvergesStrongly`, `Papers.arxiv_2312_15837.galerkinCompression`:
  strong operator convergence and two-sided Galerkin compressions `P_N U P_N`.
* `Papers.arxiv_2312_15837.opResolvent`, `Papers.arxiv_2312_15837.jointSpectrum`,
  `Papers.arxiv_2312_15837.commonResolventSet`,
  `Papers.arxiv_2312_15837.ConvergesStronglyResolvent`: resolvent `(A - λ I)⁻¹`, joint spectrum
  `Σ`, common resolvent set `Γ = ℂ \ Σ`, and strong resolvent convergence on `Γ`.
* `Papers.arxiv_2312_15837.HasFiniteKatoExpansion`,
  `Papers.arxiv_2312_15837.convergesStrongly_opResolvent_galerkinCompression_of_norm_lt`,
  `Papers.arxiv_2312_15837.convergesStronglyResolvent_galerkinCompression_of_isCompactOperator`,
  `Papers.arxiv_2312_15837.convergesStronglyResolvent_galerkinCompression_of_kato`:
  finite-rank Kato expansions and strong resolvent convergence of Galerkin compressions.
* `Papers.arxiv_2312_15837.norm_galerkinCompression_le_one_and_spectrum_subset_closedBall`,
  `Papers.arxiv_2312_15837.spectrum_galerkinCompression_subset_closedBall_of_isStarNormal`,
  `Papers.arxiv_2312_15837.spectrum_galerkinCompression_subset_closedBall_of_mem_unitary`:
  unit-disk spectrum stability for contractions, normal unit-disk operators, and unitaries.
* `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.cfc_of_isStarNormal_closedBall`,
  `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.cfc_of_contDiff_closedBall`,
  `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.borelCalculus_of_isStarNormal_closedBall`,
  `Papers.arxiv_2312_15837.spectral_inclusivity_of_convergesStronglyResolvent_isStarNormal`,
  `Papers.arxiv_2312_15837.spectral_inclusivity_isolated_of_tendsto_norm`,
  `Papers.arxiv_2312_15837.kato_and_normal_resolvent_convergence_witness`:
  strong functional calculus convergence, spectral inclusivity, and infinite-dimensional `ℓ²(ℕ)`
  non-vacuity witness.

## Source correspondence
* `KSD.tex` (`arXiv:2312.15837`, Section 3.2, lines 349–404):
  Definitions 3.2–3.3 (eq. (4)), Lemma 3.4, Proposition 3.5, Lemma 3.6, and Theorem 3.7.

## Formalization notes
Section 3.2 contains four statement discrepancies / implicit operator-class hypotheses (each
witnessed by a compiling counterexample in `SpectralConvergenceCounterexamples.lean`):
1. Definition 3.3's parenthetical *"for any — and thus every — `λ ∈ Γ`"* requires locally uniform
   resolvent bounds; convergence at a single `λ ∈ Γ` does not imply convergence on all of `Γ`.
2. Lemma 3.4 holds when `U` is compact / finite-rank Kato with `P_N = P_N* → I` strongly, or at
   `‖U‖ < |λ|`; for an infinite-rank diagonalizable unitary on `ℓ²(ℕ)`, convergence fails at `1/2`.
3. Lemma 3.6 requires `‖U‖ ≤ 1` and `‖P_N‖ ≤ 1`; a non-normal scalar-type operator
   on `ℂ²` with `σ(U) = {±1/2} ⊂ D` has `2 ∈ σ(P_0 U P_0)`.
4. Proposition 3.5 and Theorem 3.7 hold for normal unit-disk operators under strong resolvent
   convergence (or at isolated spectral points under norm convergence), whereas box compressions of
   `bilateralShiftOp` on `ℓ²(ℤ)` and of the normal `radialBilateralShiftOp` on `ℓ²(ℕ × ℤ)` (with
   strong resolvent convergence on all of `Γ`) are nilpotent (`σ = {0}`) and miss `1 ∈ σ`.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_15837
open Filter Topology MeasureTheory ContinuousLinearMap TauCeti
open scoped InnerProductSpace ENNReal

/-! ### 1. Strong operator convergence and Galerkin compressions (Definition 3.2) -/

section StrongConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise (strong operator topology) convergence `B_n h → B h` for every `h : H`. -/
def ConvergesStrongly (B_seq : ℕ → (H →L[ℂ] H)) (B : H →L[ℂ] H) : Prop :=
  ∀ h : H, Tendsto (fun n ↦ B_seq n h) atTop (𝓝 (B h))

theorem convergesStrongly_def (B_seq : ℕ → (H →L[ℂ] H)) (B : H →L[ℂ] H) :
    ConvergesStrongly B_seq B ↔ ∀ h : H, Tendsto (fun n ↦ B_seq n h) atTop (𝓝 (B h)) := by rfl

@[simp, grind =] theorem convergesStrongly_iff {B_seq : ℕ → (H →L[ℂ] H)} {B : H →L[ℂ] H} :
    ConvergesStrongly B_seq B ↔ ∀ h : H, Tendsto (fun n ↦ B_seq n h) atTop (𝓝 (B h)) := by rfl

/-- Constant operator sequences converge strongly to their constant value. -/
theorem convergesStrongly_const (B : H →L[ℂ] H) : ConvergesStrongly (fun _ ↦ B) B :=
  fun _ ↦ tendsto_const_nhds

/-- Strong operator convergence is preserved under addition. -/
theorem ConvergesStrongly.add {A_seq B_seq : ℕ → (H →L[ℂ] H)} {A B : H →L[ℂ] H}
    (hA : ConvergesStrongly A_seq A) (hB : ConvergesStrongly B_seq B) :
    ConvergesStrongly (fun n ↦ A_seq n + B_seq n) (A + B) := fun h ↦ (hA h).add (hB h)

/-- Strong operator convergence is preserved under subtraction. -/
theorem ConvergesStrongly.sub {A_seq B_seq : ℕ → (H →L[ℂ] H)} {A B : H →L[ℂ] H}
    (hA : ConvergesStrongly A_seq A) (hB : ConvergesStrongly B_seq B) :
    ConvergesStrongly (fun n ↦ A_seq n - B_seq n) (A - B) := fun h ↦ (hA h).sub (hB h)

/-- Strong operator convergence is preserved under complex scalar multiplication. -/
theorem ConvergesStrongly.smul {B_seq : ℕ → (H →L[ℂ] H)} {B : H →L[ℂ] H} (c : ℂ)
    (hB : ConvergesStrongly B_seq B) :
    ConvergesStrongly (fun n ↦ c • B_seq n) (c • B) := fun h ↦ (hB h).const_smul c

/-- Operator-norm convergence implies strong operator convergence. -/
theorem ConvergesStrongly.of_tendsto_norm {B_seq : ℕ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hnorm : Tendsto (fun n ↦ ‖B_seq n - B‖) atTop (𝓝 0)) : ConvergesStrongly B_seq B := fun h ↦
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [sub_apply] using (B_seq n - B).le_opNorm h)
    (by simpa using hnorm.mul_const ‖h‖)

/-- Composition of strongly convergent operator sequences with uniformly bounded left factor. -/
theorem ConvergesStrongly.mul_of_norm_le {A_seq B_seq : ℕ → (H →L[ℂ] H)} {A B : H →L[ℂ] H}
    {M : ℝ} (hM : ∀ n, ‖A_seq n‖ ≤ M) (hA : ConvergesStrongly A_seq A)
    (hB : ConvergesStrongly B_seq B) : ConvergesStrongly (fun n ↦ A_seq n * B_seq n) (A * B) :=
  fun h ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n ↦ max M 0 * ‖B_seq n h - B h‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hB h)).const_mul (max M 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hA (B h))))
    rw [show (A_seq n * B_seq n) h - (A * B) h = A_seq n (B_seq n h - B h) +
      (A_seq n (B h) - A (B h)) by simp only [mul_apply_eq_comp, map_sub]; abel_nf]
    exact (norm_add_le _ _).trans <| add_le_add ((le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left M 0)) (norm_nonneg _))) le_rfl

/-- Two-sided Galerkin compression `P_N U P_N` of `U` along a projection sequence `P_seq`. -/
def galerkinCompression (P_seq : ℕ → (H →L[ℂ] H)) (U : H →L[ℂ] H) (N : ℕ) : H →L[ℂ] H :=
  P_seq N * U * P_seq N

theorem galerkinCompression_def (P_seq : ℕ → (H →L[ℂ] H)) (U : H →L[ℂ] H) (N : ℕ) :
    galerkinCompression P_seq U N = P_seq N * U * P_seq N := by rfl

@[simp, grind =] theorem galerkinCompression_apply (P_seq : ℕ → (H →L[ℂ] H)) (U : H →L[ℂ] H)
    (N : ℕ) (h : H) : galerkinCompression P_seq U N h = P_seq N (U (P_seq N h)) := by rfl

/-- If `P_seq → 1` strongly with uniform norm bound, `P_N U P_N → U` strongly for every `U`. -/
theorem ConvergesStrongly.galerkinCompression_of_norm_le {P_seq : ℕ → (H →L[ℂ] H)} {M : ℝ}
    (hP : ConvergesStrongly P_seq 1) (hM : ∀ n, ‖P_seq n‖ ≤ M) (U : H →L[ℂ] H) :
    ConvergesStrongly (galerkinCompression P_seq U) U := by
  have hUP : ConvergesStrongly (fun n ↦ U * P_seq n) U := by
    simpa using ConvergesStrongly.mul_of_norm_le (fun _ ↦ le_rfl) (convergesStrongly_const U) hP
  simpa [galerkinCompression, mul_assoc] using ConvergesStrongly.mul_of_norm_le hM hP hUP

section Complete
variable [CompleteSpace H]

/-- Uniform boundedness (Banach–Steinhaus) for strongly convergent operator sequences. -/
theorem ConvergesStrongly.exists_norm_le {B_seq : ℕ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hB : ConvergesStrongly B_seq B) : ∃ M : ℝ, ∀ n, ‖B_seq n‖ ≤ M :=
  banach_steinhaus fun h ↦
    let ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hB h)).exists_norm_le
    ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩

/-- On a complete Hilbert space, strong operator convergence is preserved under multiplication. -/
theorem ConvergesStrongly.mul {A_seq B_seq : ℕ → (H →L[ℂ] H)} {A B : H →L[ℂ] H}
    (hA : ConvergesStrongly A_seq A) (hB : ConvergesStrongly B_seq B) :
    ConvergesStrongly (fun n ↦ A_seq n * B_seq n) (A * B) :=
  let ⟨_, hM⟩ := hA.exists_norm_le; ConvergesStrongly.mul_of_norm_le hM hA hB

/-- On a complete Hilbert space, `P_seq → 1` strongly implies `P_N U P_N → U` strongly. -/
theorem ConvergesStrongly.galerkinCompression {P_seq : ℕ → (H →L[ℂ] H)}
    (hP : ConvergesStrongly P_seq 1) (U : H →L[ℂ] H) :
    ConvergesStrongly (galerkinCompression P_seq U) U :=
  let ⟨_, hM⟩ := hP.exists_norm_le; hP.galerkinCompression_of_norm_le hM U

end Complete
end StrongConvergence

/-! ### 2. Resolvent, joint spectrum, common resolvent set, and strong resolvent convergence -/

section Resolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator resolvent `R_A(λ) = (A - λ I)⁻¹` using the sign convention of Drmač–Mezić. -/
def opResolvent (A : H →L[ℂ] H) (lam : ℂ) : H →L[ℂ] H :=
  Ring.inverse (A - algebraMap ℂ (H →L[ℂ] H) lam)

theorem opResolvent_def (A : H →L[ℂ] H) (lam : ℂ) :
    opResolvent A lam = Ring.inverse (A - algebraMap ℂ (H →L[ℂ] H) lam) := by rfl

private lemma isUnit_sub_algebraMap_of_notMem_spectrum {A : H →L[ℂ] H} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ A) : IsUnit (A - algebraMap ℂ (H →L[ℂ] H) lam) := by
  rw [spectrum.mem_iff, not_not] at hlam; simpa [neg_sub] using hlam.neg

/-- Exhibiting a two-sided inverse to `A - λ I` proves `λ ∉ σ(A)` and identifies `opResolvent`. -/
theorem notMem_spectrum_and_opResolvent_eq_of_mul_eq_one {A inv : H →L[ℂ] H} {lam : ℂ}
    (hL : (A - algebraMap ℂ (H →L[ℂ] H) lam) * inv = 1)
    (hR : inv * (A - algebraMap ℂ (H →L[ℂ] H) lam) = 1) :
    lam ∉ spectrum ℂ A ∧ opResolvent A lam = inv := by
  let u : (H →L[ℂ] H)ˣ := ⟨A - algebraMap ℂ (H →L[ℂ] H) lam, inv, hL, hR⟩
  refine ⟨?_, Ring.inverse_unit u⟩; rw [spectrum.mem_iff, not_not]
  exact (show algebraMap ℂ (H →L[ℂ] H) lam - A = -u.val by simp [u]) ▸ u.isUnit.neg

/-- Bridge to Mathlib's `resolvent`: for `λ ∉ spectrum ℂ A`, `(A - λ I)⁻¹ = -(λ I - A)⁻¹`. -/
theorem opResolvent_eq_neg_resolvent (A : H →L[ℂ] H) {lam : ℂ} (hlam : lam ∉ spectrum ℂ A) :
    opResolvent A lam = -resolvent A lam := by
  rw [spectrum.mem_iff, not_not] at hlam; obtain ⟨u, hu⟩ := hlam
  rw [opResolvent, resolvent, ← hu, show A - algebraMap ℂ _ lam = ↑(-u) by
    rw [Units.val_neg, hu, neg_sub], Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]

/-- Right inverse identity `(A - λ • 1) * opResolvent A λ = 1` outside `spectrum ℂ A`. -/
theorem sub_smul_mul_opResolvent (A : H →L[ℂ] H) {lam : ℂ} (hlam : lam ∉ spectrum ℂ A) :
    (A - lam • 1) * opResolvent A lam = 1 := by
  rw [opResolvent, ← Algebra.algebraMap_eq_smul_one]
  exact Ring.mul_inverse_cancel _ (isUnit_sub_algebraMap_of_notMem_spectrum hlam)

/-- Left inverse identity `opResolvent A λ * (A - λ • 1) = 1` outside `spectrum ℂ A`. -/
theorem opResolvent_mul_sub_smul (A : H →L[ℂ] H) {lam : ℂ} (hlam : lam ∉ spectrum ℂ A) :
    opResolvent A lam * (A - lam • 1) = 1 := by
  rw [opResolvent, ← Algebra.algebraMap_eq_smul_one]
  exact Ring.inverse_mul_cancel _ (isUnit_sub_algebraMap_of_notMem_spectrum hlam)

/-- Joint spectrum `Σ = σ(A) ∪ ⋃_n σ(A_n)` of a limit operator and an approximating sequence. -/
def jointSpectrum (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) : Set ℂ :=
  spectrum ℂ A ∪ ⋃ n, spectrum ℂ (A_seq n)

theorem jointSpectrum_def (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    jointSpectrum A_seq A = spectrum ℂ A ∪ ⋃ n, spectrum ℂ (A_seq n) := by rfl

@[simp, grind =] theorem mem_jointSpectrum_iff {A_seq : ℕ → (H →L[ℂ] H)} {A : H →L[ℂ] H} {lam : ℂ} :
    lam ∈ jointSpectrum A_seq A ↔ lam ∈ spectrum ℂ A ∨ ∃ n, lam ∈ spectrum ℂ (A_seq n) := by
  simp [jointSpectrum]

/-- Common resolvent set `Γ = ℂ \ Σ` of `A` and `(A_seq n)`. -/
def commonResolventSet (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) : Set ℂ :=
  (jointSpectrum A_seq A)ᶜ

theorem commonResolventSet_def (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    commonResolventSet A_seq A = (jointSpectrum A_seq A)ᶜ := by rfl

@[simp, grind =] theorem mem_commonResolventSet_iff {A_seq : ℕ → (H →L[ℂ] H)} {A : H →L[ℂ] H}
    {lam : ℂ} : lam ∈ commonResolventSet A_seq A ↔
      lam ∉ spectrum ℂ A ∧ ∀ n, lam ∉ spectrum ℂ (A_seq n) := by simp [commonResolventSet, not_or]

/-- Strong resolvent convergence: `R_{A_n}(λ) → R_A(λ)` strongly for every `λ ∈ Γ`. -/
def ConvergesStronglyResolvent (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) : Prop :=
  ∀ lam ∈ commonResolventSet A_seq A,
    ConvergesStrongly (fun n ↦ opResolvent (A_seq n) lam) (opResolvent A lam)

theorem convergesStronglyResolvent_def (A_seq : ℕ → (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    ConvergesStronglyResolvent A_seq A ↔ ∀ lam ∈ commonResolventSet A_seq A,
      ConvergesStrongly (fun n ↦ opResolvent (A_seq n) lam) (opResolvent A lam) := by rfl

@[simp, grind =] theorem convergesStronglyResolvent_iff {A_seq : ℕ → (H →L[ℂ] H)} {A : H →L[ℂ] H} :
    ConvergesStronglyResolvent A_seq A ↔ ∀ lam ∈ commonResolventSet A_seq A,
      ConvergesStrongly (fun n ↦ opResolvent (A_seq n) lam) (opResolvent A lam) := by rfl

end Resolvent

/-! ### 3. Kato spectral expansions and Galerkin strong resolvent convergence (Lemma 3.4) -/

section KatoAndGalerkinResolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-rank Kato spectral expansion `U = ∑ j, (λ_j • P_s j + D j)` with idempotent finite-rank
projections `P_s j` and quasinilpotent finite-rank operators `D j`. -/
def HasFiniteKatoExpansion (U : H →L[ℂ] H) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℂ) (P_s D : Fin k → (H →L[ℂ] H)),
    (∀ j, IsIdempotentElem (P_s j)) ∧ (∀ j, (P_s j : H →ₗ[ℂ] H).HasFiniteRange) ∧
    (∀ j, IsQuasinilpotent (D j)) ∧ (∀ j, (D j : H →ₗ[ℂ] H).HasFiniteRange) ∧
    U = ∑ j, (lam j • P_s j + D j)

omit [CompleteSpace H] in theorem hasFiniteKatoExpansion_def (U : H →L[ℂ] H) :
    HasFiniteKatoExpansion U ↔ ∃ (k : ℕ) (lam : Fin k → ℂ) (P_s D : Fin k → (H →L[ℂ] H)),
      (∀ j, IsIdempotentElem (P_s j)) ∧ (∀ j, (P_s j : H →ₗ[ℂ] H).HasFiniteRange) ∧
      (∀ j, IsQuasinilpotent (D j)) ∧ (∀ j, (D j : H →ₗ[ℂ] H).HasFiniteRange) ∧
      U = ∑ j, (lam j • P_s j + D j) := by rfl

omit [CompleteSpace H] in @[simp, grind =] theorem hasFiniteKatoExpansion_iff {U : H →L[ℂ] H} :
    HasFiniteKatoExpansion U ↔ ∃ (k : ℕ) (lam : Fin k → ℂ) (P_s D : Fin k → (H →L[ℂ] H)),
      (∀ j, IsIdempotentElem (P_s j)) ∧ (∀ j, (P_s j : H →ₗ[ℂ] H).HasFiniteRange) ∧
      (∀ j, IsQuasinilpotent (D j)) ∧ (∀ j, (D j : H →ₗ[ℂ] H).HasFiniteRange) ∧
      U = ∑ j, (lam j • P_s j + D j) := by rfl

omit [CompleteSpace H] in
/-- Algebraic compression identity for finite Kato sums:
`P_N (∑ (λ_j P_s j + D_j)) P_N = ∑ (λ_j P_N P_s j P_N + P_N D_j P_N)`. -/
theorem galerkinCompression_sum_kato {ι : Type*} (s : Finset ι) (P_seq : ℕ → (H →L[ℂ] H))
    (lam : ι → ℂ) (P_s D : ι → (H →L[ℂ] H)) (N : ℕ) :
    galerkinCompression P_seq (∑ j ∈ s, (lam j • P_s j + D j)) N =
      ∑ j ∈ s, (lam j • (P_seq N * P_s j * P_seq N) + P_seq N * D j * P_seq N) := by
  rw [galerkinCompression, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc]

omit [CompleteSpace H] in
/-- Every operator admitting a finite-rank Kato spectral expansion is compact. -/
theorem HasFiniteKatoExpansion.isCompactOperator {U : H →L[ℂ] H}
    (hU : HasFiniteKatoExpansion U) : IsCompactOperator U := by
  obtain ⟨k, lam, P_s, D, -, hPf, -, hDf, rfl⟩ := hU
  suffices ∀ s : Finset (Fin k), IsCompactOperator ((∑ j ∈ s, (lam j • P_s j + D j) : H →L[ℂ] H))
    from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change IsCompactOperator (⇑(lam a • P_s a) + ⇑(D a) + ⇑(∑ j ∈ s, (lam j • P_s j + D j)))
    exact (((hPf a).isCompactOperator.smul (lam a)).add (hDf a).isCompactOperator).add ih

private lemma norm_ringInverse_one_sub_le {t : H →L[ℂ] H} (ht : ‖t‖ < 1) :
    IsUnit (1 - t) ∧ ‖Ring.inverse (1 - t)‖ ≤ (1 - ‖t‖)⁻¹ := by
  let u := Units.oneSub t ht; set v : H →L[ℂ] H := ↑u⁻¹
  refine ⟨u.isUnit, ?_⟩; rw [show 1 - t = ↑u from rfl, Ring.inverse_unit u]
  have heq : v = 1 + t * v := by
    calc v = 1 + (v - (1 - t) * v) := by rw [show 1 - t = ↑u from rfl, u.mul_inv]; abel
      _ = 1 + t * v := by rw [sub_mul, one_mul]; abel
  have hnorm : ‖v‖ ≤ 1 + ‖t‖ * ‖v‖ := (congrArg norm heq).trans_le <|
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (opNorm_comp_le _ _))
  have hpos : 0 < 1 - ‖t‖ := sub_pos.mpr ht
  calc ‖v‖ = (‖v‖ * (1 - ‖t‖)) * (1 - ‖t‖)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ 1 * (1 - ‖t‖)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
    _ = (1 - ‖t‖)⁻¹ := one_mul _

private lemma notMem_spectrum_and_norm_opResolvent_le {A : H →L[ℂ] H} {lam : ℂ}
    (hlam : ‖A‖ < ‖lam‖) : lam ∉ spectrum ℂ A ∧ ‖opResolvent A lam‖ ≤ (‖lam‖ - ‖A‖)⁻¹ := by
  have hlam_pos : 0 < ‖lam‖ := (norm_nonneg A).trans_lt hlam
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  set t : H →L[ℂ] H := lam⁻¹ • A; have ht_norm : ‖t‖ = ‖lam‖⁻¹ * ‖A‖ := by rw [norm_smul, norm_inv]
  obtain ⟨hu1, hinv1⟩ := norm_ringInverse_one_sub_le
    (show ‖t‖ < 1 by rw [ht_norm, inv_mul_lt_iff₀ hlam_pos, mul_one]; exact hlam)
  have hfac : A - algebraMap ℂ (H →L[ℂ] H) lam = (-lam) • (1 - t) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul, neg_smul, sub_neg_eq_add,
      smul_smul, mul_inv_cancel₀ hlam_ne, one_smul, add_comm, ← sub_eq_add_neg]
  set inv : H →L[ℂ] H := (-lam)⁻¹ • Ring.inverse (1 - t)
  obtain ⟨hspec, hres⟩ :=
    notMem_spectrum_and_opResolvent_eq_of_mul_eq_one (A := A) (inv := inv) (lam := lam)
      (by rw [hfac, smul_mul_assoc, mul_smul_comm, Ring.mul_inverse_cancel _ hu1, smul_smul,
        mul_inv_cancel₀ (neg_ne_zero.mpr hlam_ne), one_smul])
      (by rw [hfac, smul_mul_assoc, mul_smul_comm, Ring.inverse_mul_cancel _ hu1, smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.mpr hlam_ne), one_smul])
  refine ⟨hspec, ?_⟩; rw [hres, norm_smul, norm_inv, norm_neg]
  calc ‖lam‖⁻¹ * ‖Ring.inverse (1 - t)‖ ≤ ‖lam‖⁻¹ * (1 - ‖t‖)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv1 (by positivity)
    _ = (‖lam‖ * (1 - ‖lam‖⁻¹ * ‖A‖))⁻¹ := by rw [ht_norm, mul_inv]
    _ = (‖lam‖ - ‖A‖)⁻¹ := by
        congr 1; rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]

omit [CompleteSpace H] in
private lemma opResolvent_sub_opResolvent {A B : H →L[ℂ] H} {lam : ℂ}
    (hA : lam ∉ spectrum ℂ A) (hB : lam ∉ spectrum ℂ B) :
    opResolvent B lam - opResolvent A lam = opResolvent B lam * (A - B) * opResolvent A lam := by
  calc opResolvent B lam - opResolvent A lam
      = opResolvent B lam * ((A - lam • 1) * opResolvent A lam) -
          (opResolvent B lam * (B - lam • 1)) * opResolvent A lam := by
            rw [opResolvent_mul_sub_smul B hB, sub_smul_mul_opResolvent A hA, mul_one, one_mul]
    _ = opResolvent B lam * (A - B) * opResolvent A lam := by
          rw [← mul_assoc, ← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]

/-- If `P_seq` converges strongly to `1`, then at every `λ ∈ Γ` where the compressed resolvents
`R_{P_N U P_N}(λ)` are uniformly norm-bounded, `R_{P_N U P_N}(λ)` converges strongly to `R_U(λ)`. -/
theorem convergesStrongly_opResolvent_galerkinCompression_of_norm_le
    {P_seq : ℕ → (H →L[ℂ] H)} (hP : ConvergesStrongly P_seq 1) (U : H →L[ℂ] H)
    {lam : ℂ} (hlam : lam ∈ commonResolventSet (galerkinCompression P_seq U) U)
    (hbdd : ∃ C : ℝ, ∀ N, ‖opResolvent (galerkinCompression P_seq U N) lam‖ ≤ C) :
    ConvergesStrongly (fun N ↦ opResolvent (galerkinCompression P_seq U N) lam)
      (opResolvent U lam) := by
  obtain ⟨C, hC⟩ := hbdd; obtain ⟨hlamU, hlamN⟩ := mem_commonResolventSet_iff.mp hlam
  have hstrong := hP.galerkinCompression U; intro h; set y : H := opResolvent U lam h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa [sub_apply, norm_sub_rev] using
    (tendsto_iff_norm_sub_tendsto_zero.mp (hstrong y)).const_mul (max C 0))
  have hdiff := congrArg (fun T : H →L[ℂ] H ↦ T h) (opResolvent_sub_opResolvent hlamU (hlamN N))
  simp only [sub_apply, mul_apply_eq_comp] at hdiff; rw [hdiff]
  exact (le_opNorm _ _).trans
    (mul_le_mul ((hC N).trans (le_max_left C 0)) le_rfl (norm_nonneg _) (le_max_right C 0))

/-- Unconditional exterior resolvent convergence: for any bounded operator `U` and contractive
projections `P_seq → 1` strongly, at every `λ` with `‖U‖ < ‖λ‖` one has `λ ∈ Γ` and
`R_{P_N U P_N}(λ) → R_U(λ)` strongly. -/
theorem convergesStrongly_opResolvent_galerkinCompression_of_norm_lt
    {P_seq : ℕ → (H →L[ℂ] H)} (hP_norm : ∀ N, ‖P_seq N‖ ≤ 1) (hP : ConvergesStrongly P_seq 1)
    (U : H →L[ℂ] H) {lam : ℂ} (hlam : ‖U‖ < ‖lam‖) :
    lam ∈ commonResolventSet (galerkinCompression P_seq U) U ∧
      ConvergesStrongly (fun N ↦ opResolvent (galerkinCompression P_seq U N) lam)
        (opResolvent U lam) := by
  have hN_le : ∀ N, ‖galerkinCompression P_seq U N‖ ≤ ‖U‖ := fun N ↦
    (opNorm_comp_le _ _).trans <| (mul_le_mul (opNorm_comp_le _ _) (hP_norm N) (norm_nonneg _)
      (by positivity)).trans <| by simpa using mul_le_of_le_one_left (norm_nonneg U) (hP_norm N)
  obtain ⟨hU_spec, _⟩ := notMem_spectrum_and_norm_opResolvent_le hlam
  have hN_spec : ∀ N, lam ∉ spectrum ℂ (galerkinCompression P_seq U N) ∧
      ‖opResolvent (galerkinCompression P_seq U N) lam‖ ≤ (‖lam‖ - ‖U‖)⁻¹ := fun N ↦ by
    obtain ⟨hs, hb⟩ := notMem_spectrum_and_norm_opResolvent_le ((hN_le N).trans_lt hlam)
    exact ⟨hs, hb.trans <| (inv_le_inv₀ (sub_pos.mpr ((hN_le N).trans_lt hlam))
      (sub_pos.mpr hlam)).mpr (sub_le_sub_left (hN_le N) ‖lam‖)⟩
  have hmem : lam ∈ commonResolventSet (galerkinCompression P_seq U) U :=
    mem_commonResolventSet_iff.mpr ⟨hU_spec, fun N ↦ (hN_spec N).1⟩
  exact ⟨hmem, convergesStrongly_opResolvent_galerkinCompression_of_norm_le hP U hmem
    ⟨(‖lam‖ - ‖U‖)⁻¹, fun N ↦ (hN_spec N).2⟩⟩

private lemma opResolvent_perturb_norm_le {A B : H →L[ℂ] H} {lam : ℂ} (hA : lam ∉ spectrum ℂ A)
    (hsmall : ‖B - A‖ * ‖opResolvent A lam‖ < 1 / 2) :
    lam ∉ spectrum ℂ B ∧ ‖opResolvent B lam‖ ≤ 2 * ‖opResolvent A lam‖ := by
  set R := opResolvent A lam; set t := (A - B) * R
  have ht : ‖t‖ < 1 / 2 := (opNorm_comp_le _ _).trans_lt (by simpa [norm_sub_rev] using hsmall)
  obtain ⟨hu1, hinv1⟩ := norm_ringInverse_one_sub_le (ht.trans (by norm_num))
  have hfac : B - algebraMap ℂ (H →L[ℂ] H) lam = (1 - t) * (A - algebraMap ℂ (H →L[ℂ] H) lam) := by
    rw [sub_mul, one_mul, mul_assoc, Algebra.algebraMap_eq_smul_one,
      opResolvent_mul_sub_smul A hA, mul_one]; abel
  have hB : lam ∉ spectrum ℂ B := by
    rw [spectrum.mem_iff, not_not]
    exact (show algebraMap ℂ (H →L[ℂ] H) lam - B = -((1 - t) * (A - algebraMap ℂ _ lam)) by
      rw [← hfac]; abel) ▸ (hu1.mul (isUnit_sub_algebraMap_of_notMem_spectrum hA)).neg
  have heq : opResolvent B lam = R * Ring.inverse (1 - t) := by
    have hmul : opResolvent B lam * (1 - t) = R := by
      calc opResolvent B lam * (1 - t) = opResolvent B lam * (1 - t) * ((A - lam • 1) * R) := by
            rw [sub_smul_mul_opResolvent A hA, mul_one]
        _ = (opResolvent B lam * ((1 - t) * (A - algebraMap ℂ _ lam))) * R := by
            rw [Algebra.algebraMap_eq_smul_one]; simp only [mul_assoc]
        _ = R := by rw [← hfac, Algebra.algebraMap_eq_smul_one, opResolvent_mul_sub_smul B hB,
            one_mul]
    rw [← hmul, mul_assoc, Ring.mul_inverse_cancel _ hu1, mul_one]
  refine ⟨hB, ?_⟩; rw [heq]
  have h2 : ‖Ring.inverse (1 - t)‖ ≤ 2 := hinv1.trans <|
    ((inv_le_inv₀ (by linarith : (0 : ℝ) < 1 - ‖t‖) (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by linarith)).trans (by norm_num)
  exact (opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left h2 (norm_nonneg R)).trans_eq (mul_comm _ _))

/-- Operator-norm convergence `‖A_N - A‖ → 0` implies operator-norm (and hence strong) resolvent
convergence on the entire common resolvent set `Γ`. -/
theorem convergesStronglyResolvent_of_tendsto_norm {A_seq : ℕ → (H →L[ℂ] H)} {A : H →L[ℂ] H}
    (hnorm : Tendsto (fun N ↦ ‖A_seq N - A‖) atTop (𝓝 0)) :
    ConvergesStronglyResolvent A_seq A := by
  intro lam hlam; obtain ⟨hlamA, hlamN⟩ := mem_commonResolventSet_iff.mp hlam
  set R := opResolvent A lam
  have hev : ∀ᶠ N in atTop, ‖A_seq N - A‖ * ‖R‖ < 1 / 2 :=
    (by simpa using hnorm.mul_const ‖R‖ : Tendsto _ atTop (𝓝 (0 : ℝ))).eventually
      (gt_mem_nhds (by norm_num))
  refine ConvergesStrongly.of_tendsto_norm <| squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (hev.mono fun N hN ↦ ?_)
    (by simpa using (hnorm.const_mul (2 * ‖R‖)).mul_const ‖R‖)
  rw [opResolvent_sub_opResolvent hlamA (hlamN N)]
  refine (opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg R)).trans ?_
  rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (opResolvent_perturb_norm_le hlamA hN).2 (norm_nonneg _))
    (norm_nonneg R)

/-- Compact Galerkin convergence: if `U` is a compact operator and `P_seq` is a sequence of
self-adjoint operators converging strongly to `1`, then `‖P_N U P_N - U‖ → 0`. -/
theorem tendsto_norm_galerkinCompression_of_isCompactOperator {P_seq : ℕ → (H →L[ℂ] H)}
    (hP_sa : ∀ N, IsSelfAdjoint (P_seq N)) (hP : ConvergesStrongly P_seq 1)
    {U : H →L[ℂ] H} (hU : IsCompactOperator U) :
    Tendsto (fun N ↦ ‖galerkinCompression P_seq U N - U‖) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hP.exists_norm_le; set Q : ℕ → (H →L[ℂ] H) := fun N ↦ P_seq N - 1
  have hQ_bdd : ∀ N, ‖Q N‖ ≤ M + 1 := fun N ↦
    (norm_sub_le _ _).trans (add_le_add (hM N) ContinuousLinearMap.norm_id_le)
  have hQ_lim : ∀ x : H, Tendsto (fun N ↦ Q N x) atTop (𝓝 0) := fun x ↦ by
    simpa [Q, sub_apply] using (hP x).sub_const x
  have hQU : Tendsto (fun N ↦ ‖Q N * U‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp
    (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hQ_bdd hQ_lim U hU)
  have hQ_starU : Tendsto (fun N ↦ ‖Q N * star U‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hQ_bdd hQ_lim (star U) hU.star)
  have hUQ : Tendsto (fun N ↦ ‖U * Q N‖) atTop (𝓝 0) := hQ_starU.congr fun N ↦ by
    rw [← norm_star (U * Q N), star_mul, show star (Q N) = Q N by simp [Q, (hP_sa N).star_eq]]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (hQU.mul_const (max M 0)).add hUQ)
  rw [show galerkinCompression P_seq U N - U = (Q N * U) * P_seq N + U * Q N by
    simp only [galerkinCompression, Q, sub_mul, mul_sub, one_mul, mul_one]; abel]
  exact (norm_add_le _ _).trans <| add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hM N).trans (le_max_left M 0)) (norm_nonneg _))) le_rfl

/-- Kato–Galerkin resolvent convergence (compact form): if `U` is compact and `P_seq` consists of
self-adjoint operators converging strongly to `1`, then `galerkinCompression P_seq U` converges to
`U` in the strong resolvent sense on the entire common resolvent set `Γ`. -/
theorem convergesStronglyResolvent_galerkinCompression_of_isCompactOperator
    {P_seq : ℕ → (H →L[ℂ] H)} (hP_sa : ∀ N, IsSelfAdjoint (P_seq N))
    (hP : ConvergesStrongly P_seq 1) {U : H →L[ℂ] H} (hU : IsCompactOperator U) :
    ConvergesStronglyResolvent (galerkinCompression P_seq U) U :=
  convergesStronglyResolvent_of_tendsto_norm
    (tendsto_norm_galerkinCompression_of_isCompactOperator hP_sa hP hU)

/-- Kato–Galerkin resolvent convergence (finite-rank Kato form): if `U` admits a finite-rank Kato
spectral expansion and `P_seq` consists of self-adjoint operators converging strongly to `1`, then
`galerkinCompression P_seq U` converges to `U` in the strong resolvent sense on all of `Γ`. -/
theorem convergesStronglyResolvent_galerkinCompression_of_kato
    {P_seq : ℕ → (H →L[ℂ] H)} (hP_sa : ∀ N, IsSelfAdjoint (P_seq N))
    (hP : ConvergesStrongly P_seq 1) {U : H →L[ℂ] H} (hU : HasFiniteKatoExpansion U) :
    ConvergesStronglyResolvent (galerkinCompression P_seq U) U :=
  convergesStronglyResolvent_galerkinCompression_of_isCompactOperator hP_sa hP hU.isCompactOperator

end KatoAndGalerkinResolvent

/-! ### 4. Unit-disk spectrum stability (Lemma 3.6) -/

section UnitDiskStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Contractive unit-disk spectrum stability: for any contraction `‖U‖ ≤ 1` and contractive
projection `‖P_N‖ ≤ 1`, the compression satisfies `‖P_N U P_N‖ ≤ 1` and `σ(P_N U P_N) ⊆ D̄`. -/
theorem norm_galerkinCompression_le_one_and_spectrum_subset_closedBall
    {P_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} {N : ℕ} (hU : ‖U‖ ≤ 1) (hP : ‖P_seq N‖ ≤ 1) :
    ‖galerkinCompression P_seq U N‖ ≤ 1 ∧
      spectrum ℂ (galerkinCompression P_seq U N) ⊆ Metric.closedBall 0 1 := by
  have hnorm : ‖galerkinCompression P_seq U N‖ ≤ 1 := (opNorm_comp_le _ _).trans <|
    (mul_le_mul (opNorm_comp_le _ _) hP (norm_nonneg _) (by positivity)).trans
      (by nlinarith [norm_nonneg (P_seq N), norm_nonneg U])
  refine ⟨hnorm, fun lam hmem ↦ ?_⟩; by_contra hlt
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hlt
  exact (notMem_spectrum_and_norm_opResolvent_le (hnorm.trans_lt hlt)).1 hmem

/-- Every normal operator with spectrum inside the closed unit disk is a contraction (`‖U‖ ≤ 1`). -/
theorem norm_le_one_of_isStarNormal_of_spectrum_subset_closedBall
    (U : H →L[ℂ] H) [IsStarNormal U] (hU : spectrum ℂ U ⊆ Metric.closedBall 0 1) : ‖U‖ ≤ 1 := by
  rw [← U.borelCalculus_restrict_id]; refine U.norm_borelCalculus_le zero_le_one fun z ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using hU z.2

/-- Unit-disk spectrum stability for normal operators compressed by orthogonal projections. -/
theorem spectrum_galerkinCompression_subset_closedBall_of_isStarNormal
    {P_seq : ℕ → (H →L[ℂ] H)} (U : H →L[ℂ] H) [IsStarNormal U]
    (hU : spectrum ℂ U ⊆ Metric.closedBall 0 1)
    (hP_idem : ∀ N, IsIdempotentElem (P_seq N)) (hP_sa : ∀ N, IsSelfAdjoint (P_seq N)) (N : ℕ) :
    spectrum ℂ (galerkinCompression P_seq U N) ⊆ Metric.closedBall 0 1 :=
  (norm_galerkinCompression_le_one_and_spectrum_subset_closedBall
    (norm_le_one_of_isStarNormal_of_spectrum_subset_closedBall U hU)
    (IsStarProjection.norm_le _ ⟨hP_idem N, hP_sa N⟩)).2

/-- Unit-disk spectrum stability for unitary operators compressed by orthogonal projections. -/
theorem spectrum_galerkinCompression_subset_closedBall_of_mem_unitary
    {P_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hP_idem : ∀ N, IsIdempotentElem (P_seq N)) (hP_sa : ∀ N, IsSelfAdjoint (P_seq N)) (N : ℕ) :
    spectrum ℂ (galerkinCompression P_seq U N) ⊆ Metric.closedBall 0 1 :=
  have := isStarNormal_of_mem_unitary hU
  spectrum_galerkinCompression_subset_closedBall_of_isStarNormal U
    ((spectrum.subset_circle_of_unitary hU).trans Metric.sphere_subset_closedBall) hP_idem hP_sa N

end UnitDiskStability

/-! ### 5. Strong functional calculus convergence and spectral inclusivity (Prop. 3.5, Thm. 3.7) -/

section SpectralInclusivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `U_n` are normal operators with spectra inside the closed unit disk and `σ(U) ⊆ D̄`, then
strong resolvent convergence on `Γ` implies strong operator convergence (`U_n → U` strongly) by
evaluating at `λ = 2 ∈ Γ`. -/
theorem ConvergesStronglyResolvent.convergesStrongly_of_spectrum_subset_closedBall
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hUn_norm : ∀ n, IsStarNormal (U_seq n))
    (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1)
    (hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1) (hres : ConvergesStronglyResolvent U_seq U) :
    ConvergesStrongly U_seq U := by
  have h2U : (2 : ℂ) ∉ spectrum ℂ U := fun h ↦ by
    have := hU_spec h; rw [Metric.mem_closedBall, dist_zero_right] at this; norm_num at this
  have h2Un : ∀ n, (2 : ℂ) ∉ spectrum ℂ (U_seq n) := fun n h ↦ by
    have := hUn_spec n h; rw [Metric.mem_closedBall, dist_zero_right] at this; norm_num at this
  have hR2 := hres 2 (mem_commonResolventSet_iff.mpr ⟨h2U, h2Un⟩)
  intro h; set y : H := (U - (2 : ℂ) • 1) h; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa [sub_apply, norm_sub_rev] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hR2 y)).const_mul 3))
  have hid : U_seq n - U = (U_seq n - (2 : ℂ) • 1) *
      (opResolvent U 2 - opResolvent (U_seq n) 2) * (U - (2 : ℂ) • 1) := by
    calc U_seq n - U = (U_seq n - (2 : ℂ) • 1) - (U - (2 : ℂ) • 1) := by abel
      _ = (U_seq n - (2 : ℂ) • 1) * (opResolvent U 2 * (U - (2 : ℂ) • 1)) -
            ((U_seq n - (2 : ℂ) • 1) * opResolvent (U_seq n) 2) * (U - (2 : ℂ) • 1) := by
              rw [opResolvent_mul_sub_smul U h2U, sub_smul_mul_opResolvent (U_seq n) (h2Un n),
                mul_one, one_mul]
      _ = _ := by rw [← mul_assoc (U_seq n - (2 : ℂ) • 1), ← sub_mul, ← mul_sub]
  have h2_norm : ‖(2 : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 2 := by
    rw [norm_smul]; exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (norm_nonneg _)).trans (by norm_num)
  have hleft : ‖U_seq n - (2 : ℂ) • 1‖ ≤ 3 := (norm_sub_le _ _).trans <| (add_le_add
    (norm_le_one_of_isStarNormal_of_spectrum_subset_closedBall (U_seq n) (hUn_spec n))
    h2_norm).trans (by norm_num)
  have happ := congrArg (fun T : H →L[ℂ] H ↦ T h) hid
  simp only [sub_apply, mul_apply_eq_comp] at happ; rw [happ]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hleft (norm_nonneg _))

private lemma norm_star_apply_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] (h : H) :
    ‖star T h‖ = ‖T h‖ := by
  have hsq : ‖star T h‖ ^ 2 = ‖T h‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, IsStarNormal.star_comm_self.symm.eq, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left]
  nlinarith [norm_nonneg (star T h), norm_nonneg (T h)]

/-- For normal operators, strong operator convergence `U_n → U` implies strong convergence of
adjoints `U_n* → U*`. -/
theorem ConvergesStrongly.star_of_isStarNormal {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H}
    (hUn : ∀ n, IsStarNormal (U_seq n)) [IsStarNormal U] (hconv : ConvergesStrongly U_seq U) :
    ConvergesStrongly (fun n ↦ star (U_seq n)) (star U) := by
  intro h; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖star (U_seq n) h - star U h‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖U_seq n h‖ ^ 2) atTop (𝓝 (‖star U h‖ ^ 2)) := by
      rw [norm_star_apply_of_isStarNormal U h]; exact (hconv h).norm.pow 2
    have h2 : Tendsto (fun n ↦ 2 * (⟪h, U_seq n (star U h)⟫_ℂ).re) atTop
        (𝓝 (2 * ‖star U h‖ ^ 2)) := by
      have hinn := ((Complex.continuous_re.tendsto _).comp
        (Filter.Tendsto.inner (tendsto_const_nhds (x := h)) (hconv (star U h)))).const_mul 2
      have heq : 2 * (⟪h, U (star U h)⟫_ℂ).re = 2 * ‖star U h‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        exact congrArg (2 * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (star U h))
      rwa [heq] at hinn
    have hlim : Tendsto (fun n ↦ ‖U_seq n h‖ ^ 2 - 2 * (⟪h, U_seq n (star U h)⟫_ℂ).re +
        ‖star U h‖ ^ 2) atTop (𝓝 0) := by
      convert (h1.sub h2).add (tendsto_const_nhds (x := ‖star U h‖ ^ 2)) using 1; ring_nf
    refine hlim.congr fun n ↦ ?_
    have hconj : ⟪star U h, star (U_seq n) h⟫_ℂ = starRingEnd ℂ ⟪h, U_seq n (star U h)⟫_ℂ := by
      rw [(inner_conj_symm _ _).symm, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (star (U_seq n) h - star U h), inner_sub_left,
      inner_sub_right, inner_sub_right]; simp only [map_sub]
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ),
      norm_star_apply_of_isStarNormal (U_seq n) h, hconj]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      RCLike.re_eq_complex_re, Complex.conj_re]; ring
  simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Stone–Weierstrass functional calculus convergence: if normal operators `U_n → U` strongly with
spectra inside a compact set `K ⊆ ℂ`, then `cfc f (U_n) → cfc f U` strongly for every `f`
continuous on `K`. -/
theorem ConvergesStrongly.cfc_of_isCompact_spectrum_subset
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} {K : Set ℂ} (hK : IsCompact K)
    (hUn_norm : ∀ n, IsStarNormal (U_seq n)) [IsStarNormal U]
    (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ K) (hU_spec : spectrum ℂ U ⊆ K)
    (hconv : ConvergesStrongly U_seq U) {f : ℂ → ℂ} (hf : ContinuousOn f K) :
    ConvergesStrongly (fun n ↦ cfc f (U_seq n)) (cfc f U) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φn (n : ℕ) : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHomSuperset (hUn_norm n) (hUn_spec n)
  let Φ : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHomSuperset ‹IsStarNormal U› hU_spec
  have hble : ∀ {T : H →L[ℂ] H} (hT : IsStarNormal T) (hTK : spectrum ℂ T ⊆ K) (g : C(K, ℂ)),
      ‖cfcHomSuperset hT hTK g‖ ≤ ‖g‖ := fun hT hTK g ↦ by
    dsimp [cfcHomSuperset]; rw [norm_cfcHom _ _ hT]
    exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun z ↦
      ContinuousMap.norm_coe_le_norm g ⟨z.1, hTK z.2⟩
  have hΦn_sa : ∀ n (g : C(K, ℂ)), IsStarNormal (Φn n g) := fun n g ↦
    ⟨by rw [← map_star]; exact Commute.map (Commute.all (star g) g) (Φn n)⟩
  have hΦ_sa : ∀ g : C(K, ℂ), IsStarNormal (Φ g) := fun g ↦
    ⟨by rw [← map_star]; exact Commute.map (Commute.all (star g) g) Φ⟩
  let S : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {g : C(K, ℂ) | ConvergesStrongly (fun n ↦ Φn n g) (Φ g)}
      mul_mem' := fun {a b} ha hb ↦ by
        change ConvergesStrongly _ _; simp only [map_mul]
        exact ConvergesStrongly.mul_of_norm_le (fun n ↦ hble (hUn_norm n) (hUn_spec n) a) ha hb
      one_mem' := by
        change ConvergesStrongly _ _; simp only [map_one]; exact convergesStrongly_const 1
      add_mem' := fun {a b} ha hb ↦ by
        change ConvergesStrongly _ _; simp only [map_add]; exact ha.add hb
      zero_mem' := by
        change ConvergesStrongly _ _; simp only [map_zero]; exact convergesStrongly_const 0
      algebraMap_mem' := fun c ↦ by
        change ConvergesStrongly _ _; simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        exact (convergesStrongly_const (1 : H →L[ℂ] H)).smul c
      star_mem' := fun {a} ha ↦ by
        have := hΦ_sa a; change ConvergesStrongly _ _; simp only [map_star]
        exact ConvergesStrongly.star_of_isStarNormal (fun n ↦ hΦn_sa n a) ha }
  let g₀ : C(K, ℂ) := (ContinuousMap.id ℂ).restrict K
  have hg₀ : g₀ ∈ S := by
    change ConvergesStrongly (fun n ↦ cfcHomSuperset (hUn_norm n) (hUn_spec n) g₀)
      (cfcHomSuperset ‹IsStarNormal U› hU_spec g₀)
    simpa only [g₀, cfcHomSuperset_id] using hconv
  let A := StarAlgebra.adjoin ℂ ({g₀} : Set C(K, ℂ))
  have hAS : A ≤ S := StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hg₀)
  have hcl : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy ↦
      ⟨g₀, ⟨g₀, StarAlgebra.subset_adjoin ℂ {g₀} (Set.mem_singleton g₀), rfl⟩,
        fun h ↦ hxy (Subtype.ext h)⟩
  have hconv_all : ∀ g : C(K, ℂ), ConvergesStrongly (fun n ↦ Φn n g) (Φ g) := fun g h ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε; set δ := ε / (3 * (‖h‖ + 1))
    have hg_mem : g ∈ closure (A : Set C(K, ℂ)) := by
      change g ∈ A.topologicalClosure; rw [hcl]; trivial
    obtain ⟨p, hpA, hgp⟩ := Metric.mem_closure_iff.mp hg_mem δ (by positivity)
    rw [dist_eq_norm] at hgp
    have hdiff_le : ∀ {Ψ : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)},
        (∀ q, ‖Ψ q‖ ≤ ‖q‖) → dist (Ψ g h) (Ψ p h) ≤ ε / 3 := fun {Ψ} hΨ ↦ by
      rw [dist_eq_norm, ← sub_apply, ← map_sub]
      calc ‖Ψ (g - p) h‖ ≤ ‖Ψ (g - p)‖ * ‖h‖ := le_opNorm _ _
        _ ≤ ‖g - p‖ * ‖h‖ := mul_le_mul_of_nonneg_right (hΨ _) (norm_nonneg _)
        _ ≤ δ * (‖h‖ + 1) := mul_le_mul hgp.le (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 3 := by dsimp [δ]; field_simp
    refine (Metric.tendsto_nhds.mp (hAS hpA h) (ε / 3) (by positivity)).mono fun n hn ↦ ?_
    have hd1 := hdiff_le (hble (hUn_norm n) (hUn_spec n))
    have hd2 := dist_comm (Φ g h) (Φ p h) ▸ hdiff_le (hble ‹IsStarNormal U› hU_spec)
    calc dist (Φn n g h) (Φ g h)
        ≤ dist (Φn n g h) (Φn n p h) + dist (Φn n p h) (Φ p h) + dist (Φ p h) (Φ g h) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let g_f : C(K, ℂ) := ⟨K.domRestrict f, hf.domRestrict⟩
  have heqU : cfc f U = Φ g_f := cfc_apply f U ‹IsStarNormal U› (hf.mono hU_spec)
  have heqUn : ∀ n, cfc f (U_seq n) = Φn n g_f := fun n ↦
    cfc_apply f (U_seq n) (hUn_norm n) (hf.mono (hUn_spec n))
  simpa only [heqU, heqUn] using hconv_all g_f

/-- Strong continuous functional calculus convergence on the closed unit disk: for normal operators
with spectra in `Metric.closedBall 0 1` and `ConvergesStronglyResolvent U_seq U`,
`cfc f (U_n) → cfc f U` strongly for every continuous `f : ℂ → ℂ`. -/
theorem ConvergesStronglyResolvent.cfc_of_isStarNormal_closedBall
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hUn_norm : ∀ n, IsStarNormal (U_seq n))
    [IsStarNormal U] (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1)
    (hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1)
    (hres : ConvergesStronglyResolvent U_seq U) {f : ℂ → ℂ} (hf : Continuous f) :
    ConvergesStrongly (fun n ↦ cfc f (U_seq n)) (cfc f U) :=
  (hres.convergesStrongly_of_spectrum_subset_closedBall hUn_norm hUn_spec
    hU_spec).cfc_of_isCompact_spectrum_subset (isCompact_closedBall 0 1) hUn_norm hUn_spec hU_spec
    hf.continuousOn

/-- Strong functional calculus convergence on the closed unit disk for smooth (`ContDiff ℝ ⊤`)
functions `f : ℂ → ℂ`. -/
theorem ConvergesStronglyResolvent.cfc_of_contDiff_closedBall
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hUn_norm : ∀ n, IsStarNormal (U_seq n))
    [IsStarNormal U] (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1)
    (hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1)
    (hres : ConvergesStronglyResolvent U_seq U) {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ConvergesStrongly (fun n ↦ cfc f (U_seq n)) (cfc f U) :=
  hres.cfc_of_isStarNormal_closedBall hUn_norm hUn_spec hU_spec hf.continuous

/-- Equivalent strong Borel functional calculus convergence on continuous symbols for normal
unit-disk operators under strong resolvent convergence. -/
theorem ConvergesStronglyResolvent.borelCalculus_of_isStarNormal_closedBall
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hUn_norm : ∀ n, IsStarNormal (U_seq n))
    [IsStarNormal U] (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1)
    (hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1)
    (hres : ConvergesStronglyResolvent U_seq U) {f : ℂ → ℂ} (hf : Continuous f) :
    ConvergesStrongly
      (fun n ↦ @ContinuousLinearMap.borelCalculus H _ _ _ (U_seq n) (hUn_norm n)
        (BoundedBorelFunction.ofContinuousMap ⟨_, hf.continuousOn.domRestrict⟩))
      (U.borelCalculus
        (BoundedBorelFunction.ofContinuousMap ⟨_, hf.continuousOn.domRestrict⟩)) := by
  have heqU := U.borelCalculus_ofContinuousMap_domRestrict f hf.continuousOn
  have heqUn : ∀ n, @ContinuousLinearMap.borelCalculus H _ _ _ (U_seq n) (hUn_norm n)
      (BoundedBorelFunction.ofContinuousMap ⟨_, hf.continuousOn.domRestrict⟩) =
      cfc f (U_seq n) := fun n ↦
    @ContinuousLinearMap.borelCalculus_ofContinuousMap_domRestrict H _ _ _ (U_seq n) (hUn_norm n)
      f hf.continuousOn
  simpa only [heqU, heqUn] using hres.cfc_of_isStarNormal_closedBall hUn_norm hUn_spec hU_spec hf

/-- Spectral inclusivity for normal unit-disk operators: under `ConvergesStronglyResolvent U_seq U`,
every `λ ∈ σ(U)` is approximated by spectral points of `U_n`
(`∀ ε > 0, ∀ᶠ n, (σ(U_n) ∩ B_ε(λ)).Nonempty`). -/
theorem spectral_inclusivity_of_convergesStronglyResolvent_isStarNormal
    {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H} (hUn_norm : ∀ n, IsStarNormal (U_seq n))
    [IsStarNormal U] (hUn_spec : ∀ n, spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1)
    (hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1) (hres : ConvergesStronglyResolvent U_seq U)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (spectrum ℂ (U_seq n) ∩ Metric.ball lam ε).Nonempty := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, Disjoint (spectrum ℂ (U_seq n)) (Metric.ball lam ε) :=
    (Filter.not_eventually.mp hnot).mono fun n hn ↦ Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hn)
  let ρ : ContDiffBump lam := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let f : ℂ → ℂ := fun z ↦ (ρ z : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp ρ.continuous
  have hconv_f := hres.cfc_of_isStarNormal_closedBall hUn_norm hUn_spec hU_spec hf_cont
  have hfreq_zero : ∃ᶠ n in atTop, cfc f (U_seq n) = 0 := hfreq.mono fun n hdisj ↦ by
    have heq0 : Set.EqOn f 0 (spectrum ℂ (U_seq n)) := fun z hz ↦ by
      have hdist : ρ.rOut ≤ dist z lam := by
        dsimp [ρ]; rw [← not_lt, ← Metric.mem_ball]; exact Set.disjoint_left.mp hdisj hz
      simp [f, ρ.zero_of_le_dist hdist]
    rw [cfc_congr heq0, cfc_zero]
  have hcfc_zero : cfc f U = 0 := ContinuousLinearMap.ext fun x ↦
    tendsto_nhds_unique_of_frequently_eq (hconv_f x) tendsto_const_nhds
      (hfreq_zero.mono fun n hn ↦ by simp [hn])
  let O : Set (spectrum ℂ U) := Subtype.val ⁻¹' Metric.ball lam (ε / 2)
  have hO_open : IsOpen O := Metric.isOpen_ball.preimage continuous_subtype_val
  have hO_ne : O.Nonempty := ⟨⟨lam, hlam⟩, Metric.mem_ball_self (half_pos hε)⟩
  let gc : C(spectrum ℂ U, ℂ) := ⟨_, hf_cont.continuousOn.domRestrict⟩
  have hmul : BoundedBorelFunction.ofContinuousMap gc *
      BoundedBorelFunction.indicator O hO_open.measurableSet 1 =
        BoundedBorelFunction.indicator O hO_open.measurableSet 1 := by
    ext ⟨z, hz⟩; by_cases hmem : (⟨z, hz⟩ : spectrum ℂ U) ∈ O
    · simp [hmem, gc, f, ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hmem)]
    · simp [hmem]
  have hproj_zero : U.spectralPVM.proj O hO_open.measurableSet = 0 := by
    rw [← U.borelCalculus_indicator, ← hmul, map_mul,
      U.borelCalculus_ofContinuousMap_domRestrict f hf_cont.continuousOn, hcfc_zero, zero_mul]
  exact U.spectralPVM_proj_ne_zero hO_open hO_ne hproj_zero

private lemma hasDerivAt_opResolvent {A : H →L[ℂ] H} {z₀ : ℂ} (hz₀ : z₀ ∉ spectrum ℂ A) :
    HasDerivAt (opResolvent A) (opResolvent A z₀ * opResolvent A z₀) z₀ := by
  obtain ⟨c, hc0, hc_eq⟩ : ∃ c ≥ 0, ‖opResolvent A z₀‖ = c := ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨r₀, hr₀, hr₀_eq⟩ : ∃ r₀ > 0, (2 * (c + 1))⁻¹ = r₀ := ⟨_, by positivity, rfl⟩
  have hnear : ∀ z ∈ Metric.ball z₀ r₀, z ∉ spectrum ℂ A ∧ ‖opResolvent A z‖ ≤ 2 * c :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hsub : ‖(A - (z - z₀) • 1) - A‖ * ‖opResolvent A z₀‖ < 1 / 2 := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, hc_eq]
        have h1 : ‖z - z₀‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖z - z₀‖ :=
          mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
        calc (‖z - z₀‖ * ‖(1 : H →L[ℂ] H)‖) * c ≤ ‖z - z₀‖ * c := mul_le_mul_of_nonneg_right h1 hc0
          _ < r₀ * (c + 1) :=
            mul_lt_mul_of_nonneg_of_pos hz (by linarith) (norm_nonneg _) (by positivity)
          _ = 1 / 2 := by rw [← hr₀_eq]; field_simp
      obtain ⟨hspec, hnorm⟩ := opResolvent_perturb_norm_le (B := A - (z - z₀) • 1) hz₀ hsub
      have hBeq : A - (z - z₀) • 1 - algebraMap ℂ (H →L[ℂ] H) z₀ = A - algebraMap ℂ _ z := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
      have hR_eq : opResolvent (A - (z - z₀) • 1) z₀ = opResolvent A z := by
        rw [opResolvent, opResolvent, hBeq]
      refine ⟨fun hmem ↦ hspec ?_, by rwa [hR_eq, hc_eq] at hnorm⟩
      rw [spectrum.mem_iff] at hmem ⊢
      rwa [show algebraMap ℂ (H →L[ℂ] H) z₀ - (A - (z - z₀) • 1) = algebraMap ℂ _ z - A by
        rw [← neg_sub, hBeq, neg_sub]]
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨B, hB, hB_eq⟩ : ∃ B > 0, 2 * (c + 1) ^ 3 + 1 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ r₀ ∧ δ ≤ η / B :=
    ⟨min r₀ (η / B), lt_min hr₀ (div_pos hη hB), min_le_left _ _, min_le_right _ _⟩
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ht0 ↦ ?_⟩)
  rw [dist_zero_right] at ht; rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
  obtain ⟨hzt, hRzt⟩ := hnear (z₀ + t) (by
    rw [Metric.mem_ball, dist_self_add_left]; exact lt_of_lt_of_le ht hδ1)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : H →L[ℂ] H, opResolvent A z₀ = R₀ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : H →L[ℂ] H, opResolvent A (z₀ + t) = R₁ := ⟨_, rfl⟩
  have hBeq_t : A - t • 1 - algebraMap ℂ (H →L[ℂ] H) z₀ = A - algebraMap ℂ _ (z₀ + t) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul]; abel
  have hR₁_t : opResolvent (A - t • 1) z₀ = R₁ := by rw [opResolvent, hBeq_t, ← opResolvent, hR₁]
  have hzt_t : z₀ ∉ spectrum ℂ (A - t • 1) := fun hmem ↦ hzt <| by
    rw [spectrum.mem_iff] at hmem ⊢
    rwa [show algebraMap ℂ (H →L[ℂ] H) (z₀ + t) - A = algebraMap ℂ _ z₀ - (A - t • 1) by
      rw [← neg_sub, ← hBeq_t, neg_sub]]
  have hid1 : R₁ - R₀ = t • (R₁ * R₀) := by
    rw [← hR₁_t, ← hR₀, opResolvent_sub_opResolvent hz₀ hzt_t,
      show A - (A - t • 1) = t • 1 by abel, mul_smul_comm, mul_one, smul_mul_assoc]
  have hid2 : t⁻¹ • (R₁ - R₀) - R₀ * R₀ = t • ((R₁ * R₀) * R₀) := by
    rw [hid1, smul_smul, inv_mul_cancel₀ ht0, one_smul, ← sub_mul, hid1, smul_mul_assoc]
  rw [dist_eq_norm, hR₁, hR₀, hid2, norm_smul]
  obtain ⟨d, hd0, hd_eq⟩ : ∃ d ≥ 0, ‖R₁‖ = d := ⟨_, norm_nonneg _, rfl⟩
  have hbnd : ‖(R₁ * R₀) * R₀‖ ≤ B := by
    have h12 : ‖R₁ * R₀‖ ≤ d * c := (opNorm_comp_le _ _).trans_eq (by rw [hd_eq, ← hR₀, hc_eq])
    have h123 : ‖(R₁ * R₀) * R₀‖ ≤ (d * c) * c := (opNorm_comp_le _ _).trans
      (mul_le_mul h12 (by rw [← hR₀, hc_eq]) (norm_nonneg _) (by positivity))
    have hd_le : d ≤ 2 * c := hd_eq ▸ (hR₁ ▸ hRzt)
    exact h123.trans <| by rw [← hB_eq]; nlinarith
  calc ‖t‖ * ‖(R₁ * R₀) * R₀‖ ≤ ‖t‖ * B := mul_le_mul_of_nonneg_left hbnd (norm_nonneg t)
    _ < δ * B := mul_lt_mul_of_pos_right ht hB
    _ ≤ η := (mul_le_mul_of_nonneg_right hδ2 hB.le).trans_eq (div_mul_cancel₀ η hB.ne')

/-- Spectral inclusivity at isolated spectral points: if `‖U_n - U‖ → 0` in operator norm and
`λ ∈ σ(U)` is isolated in `σ(U)`, then `∀ ε > 0, ∀ᶠ n, (σ(U_n) ∩ B_ε(λ)).Nonempty`. -/
theorem spectral_inclusivity_isolated_of_tendsto_norm {U_seq : ℕ → (H →L[ℂ] H)} {U : H →L[ℂ] H}
    (hnorm : Tendsto (fun n ↦ ‖U_seq n - U‖) atTop (𝓝 0)) {lam : ℂ} (hlam : lam ∈ spectrum ℂ U)
    {δ : ℝ} (hδ : 0 < δ) (hiso : spectrum ℂ U ∩ Metric.closedBall lam δ ⊆ {lam})
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, (spectrum ℂ (U_seq n) ∩ Metric.ball lam ε).Nonempty := by
  set r := min (δ / 2) (ε / 2); have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hsph_out : ∀ z ∈ Metric.sphere lam r, z ∉ spectrum ℂ U := fun z hz hmem ↦ by
    rw [Metric.mem_sphere] at hz
    have hcl : z ∈ Metric.closedBall lam δ := by
      rw [Metric.mem_closedBall]; linarith [min_le_left (δ / 2) (ε / 2)]
    have heq := hiso ⟨hmem, hcl⟩; rw [Set.mem_singleton_iff] at heq; subst heq; simp at hz; linarith
  obtain ⟨w, -, hw⟩ := (isCompact_sphere lam r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    fun z hz ↦ ((hasDerivAt_opResolvent (hsph_out z hz)).continuousAt.norm).continuousWithinAt
  set M := ‖opResolvent U w‖ + 1
  have hM_ge : ∀ z ∈ Metric.sphere lam r, ‖opResolvent U z‖ ≤ M :=
    fun z hz ↦ (hw hz).trans (by linarith)
  have hev : ∀ᶠ n in atTop, ‖U_seq n - U‖ * M < 1 / 2 :=
    (by simpa using hnorm.mul_const M : Tendsto _ atTop (𝓝 (0 : ℝ))).eventually
      (gt_mem_nhds (by norm_num))
  refine hev.mono fun n hn ↦ ?_; by_contra hnot
  have hdisj : Disjoint (spectrum ℂ (U_seq n)) (Metric.ball lam ε) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
  have hcl_out : ∀ z ∈ Metric.closedBall lam r, z ∉ spectrum ℂ (U_seq n) := fun z hz ↦
    Set.disjoint_right.mp hdisj <| by
      rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]
      linarith [min_le_right (δ / 2) (ε / 2)]
  have hdiff : DiffContOnCl ℂ (opResolvent (U_seq n)) (Metric.ball lam r) :=
    ⟨fun z hz ↦ (hasDerivAt_opResolvent
        (hcl_out z (Metric.ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt,
      fun z hz ↦ (hasDerivAt_opResolvent
        (hcl_out z (Metric.closure_ball_subset_closedBall hz))).continuousAt.continuousWithinAt⟩
  have hfr : ∀ z ∈ frontier (Metric.ball lam r), ‖opResolvent (U_seq n) z‖ ≤ 2 * M := fun z hz ↦ by
    have hnot_ball : z ∉ Metric.ball lam r := by
      have := hz.2; rwa [Metric.isOpen_ball.interior_eq] at this
    have hzs : z ∈ Metric.sphere lam r := Metric.mem_sphere.mpr <| le_antisymm
      (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz.1))
      (not_lt.mp (Metric.mem_ball.not.mp hnot_ball))
    have hsm : ‖U_seq n - U‖ * ‖opResolvent U z‖ < 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hM_ge z hzs) (norm_nonneg _)).trans_lt hn
    exact (opResolvent_perturb_norm_le (hsph_out z hzs) hsm).2.trans
      (mul_le_mul_of_nonneg_left (hM_ge z hzs) (by norm_num))
  have hlam_R : ‖opResolvent (U_seq n) lam‖ ≤ 2 * M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfr
      (subset_closure (Metric.mem_ball_self hr))
  have hsmall_lam : ‖(U_seq n - U) * opResolvent (U_seq n) lam‖ < 1 :=
    (opNorm_comp_le _ _).trans_lt <|
      (mul_le_mul_of_nonneg_left hlam_R (norm_nonneg _)).trans_lt (by linarith)
  have hu2 : IsUnit (U_seq n - algebraMap ℂ (H →L[ℂ] H) lam) :=
    isUnit_sub_algebraMap_of_notMem_spectrum (hcl_out lam (Metric.mem_closedBall_self hr.le))
  have hfac : U - algebraMap ℂ (H →L[ℂ] H) lam = (1 - (U_seq n - U) * opResolvent (U_seq n) lam) *
      (U_seq n - algebraMap ℂ (H →L[ℂ] H) lam) := by
    rw [sub_mul, one_mul, mul_assoc, Algebra.algebraMap_eq_smul_one,
      opResolvent_mul_sub_smul (U_seq n) (hcl_out lam (Metric.mem_closedBall_self hr.le)), mul_one]
    abel
  exact (spectrum.mem_iff.mp hlam) <| (show algebraMap ℂ (H →L[ℂ] H) lam - U =
    -(U - algebraMap ℂ _ lam) by abel) ▸ (hfac ▸ (Units.oneSub _ hsmall_lam).isUnit.mul hu2).neg

end SpectralInclusivity

/-! ### 6. Unconditional non-degenerate witness on `ℓ²(ℕ)` -/

section PositiveNonVacuityWitness

private def posRankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight v

@[simp] private lemma posRankOneCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v x : H) : posRankOneCLM u v x = ⟪u, x⟫_ℂ • v := rfl

private lemma hasFiniteRange_posRankOneCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) : (posRankOneCLM u v : H →ₗ[ℂ] H).HasFiniteRange :=
  (LinearMap.HasFiniteRange.of_isNoetherian_rng
    (f := (innerSL ℂ u : H →ₗ[ℂ] ℂ))).comp_left (LinearMap.toSpanSingleton ℂ H v)

private def posStdBasis (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)

@[simp] private lemma posStdBasis_apply (k i : ℕ) :
    (posStdBasis k : ℕ → ℂ) i = if i = k then 1 else 0 := by
  rw [posStdBasis, lp.single_apply, Pi.single_apply]

@[simp] private lemma inner_posStdBasis_left (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪posStdBasis k, x⟫_ℂ = x k := by
  rw [lp.inner_eq_tsum]; have ht : ∀ i : ℕ, ⟪(posStdBasis k : ℕ → ℂ) i, x i⟫_ℂ =
    if i = k then x i else 0 := fun i ↦ by rw [posStdBasis_apply]; split_ifs <;> simp
  simp_rw [ht, tsum_ite_eq]

private lemma isSelfAdjoint_posRankOneCLM (k : ℕ) :
    IsSelfAdjoint (posRankOneCLM (posStdBasis k) (posStdBasis k)) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, posRankOneCLM_apply, posRankOneCLM_apply,
    inner_smul_right, inner_smul_left, inner_posStdBasis_left, inner_posStdBasis_left,
    ← inner_conj_symm x (posStdBasis k), inner_posStdBasis_left]
  ring

private lemma isIdempotentElem_posRankOneCLM (k : ℕ) :
    IsIdempotentElem (posRankOneCLM (posStdBasis k) (posStdBasis k)) := by
  ext x i
  simp only [mul_apply_eq_comp, posRankOneCLM_apply, lp.coeFn_smul, Pi.smul_apply,
    inner_posStdBasis_left, posStdBasis_apply]
  split_ifs <;> simp

private def posFinsetProj (s : Finset ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ k ∈ s, posRankOneCLM (posStdBasis k) (posStdBasis k)

@[simp] private lemma posFinsetProj_apply (s : Finset ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (posFinsetProj s x : ℕ → ℂ) i = if i ∈ s then x i else 0 := by
  have hv : ∀ t : Finset ℕ, posFinsetProj t x = ∑ k ∈ t, x k • posStdBasis k := fun t ↦ by
    simp [posFinsetProj, sum_apply]
  rw [hv s]; induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      posStdBasis_apply, ih]; by_cases hia : i = a <;> simp [hia, ha, Finset.mem_insert]

private def posPrefixProj (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  posFinsetProj (Finset.range (N + 1))

private lemma isIdempotentElem_posPrefixProj (N : ℕ) : IsIdempotentElem (posPrefixProj N) := by
  ext x i; simp only [mul_apply_eq_comp, posPrefixProj, posFinsetProj_apply]; split_ifs <;> rfl

private lemma isSelfAdjoint_posPrefixProj (N : ℕ) : IsSelfAdjoint (posPrefixProj N) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i; simp only [posPrefixProj, posFinsetProj_apply]; split_ifs <;> simp

private lemma convergesStrongly_posPrefixProj : ConvergesStrongly posPrefixProj 1 := by
  rw [convergesStrongly_iff]; intro x
  have hsum : Tendsto (fun s : Finset ℕ ↦ posFinsetProj s x) atTop (𝓝 x) := by
    refine (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).congr fun s ↦ ?_
    ext i; rw [posFinsetProj_apply]; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, ih]
      by_cases hia : i = a <;> simp [hia, ha, Finset.mem_insert]
  have hsub : ∀ t : Finset ℕ, ∀ᶠ N in atTop, t ≤ Finset.range (N + 1) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t _ ih =>
      exact ((eventually_atTop.mpr ⟨a, fun N hN ↦ Finset.mem_range.mpr (by omega)⟩).and ih).mono
        fun N ⟨haN, htN⟩ b hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ haN) (htN ·)
  change Tendsto (fun N ↦ posPrefixProj N x) atTop (𝓝 ((1 : _ →L[ℂ] _) x))
  rw [one_apply_eq_self]
  exact hsum.comp (tendsto_atTop_atTop.mpr fun t ↦ (hsub t).exists_forall_of_atTop)

private lemma norm_diagTwoRankOne_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖posRankOneCLM (posStdBasis 0) (posStdBasis 0) +
      (c : ℂ) • posRankOneCLM (posStdBasis 1) (posStdBasis 1)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set y : lp (fun _ : ℕ ↦ ℂ) 2 :=
    (posRankOneCLM (posStdBasis 0) (posStdBasis 0) +
      (c : ℂ) • posRankOneCLM (posStdBasis 1) (posStdBasis 1)) x
  have hy_apply : ∀ i : ℕ, (y : ℕ → ℂ) i =
      if i = 0 then x 0 else if i = 1 then (c : ℂ) * x 1 else 0 := fun i ↦ by
    simp only [y, add_apply, smul_apply, posRankOneCLM_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, inner_posStdBasis_left, posStdBasis_apply, smul_eq_mul]
    rcases eq_or_ne i 0 with rfl | h0
    · simp
    · rcases eq_or_ne i 1 with rfl | h1
      · simp
      · simp [h0, h1]
  have hy_sq : ‖y‖ ^ 2 = ‖x 0‖ ^ 2 + c ^ 2 * ‖x 1‖ ^ 2 := by
    have hts := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
    rw [hts]
    have hterm : (fun i : ℕ ↦ ‖(y : ℕ → ℂ) i‖ ^ 2) =
        fun i : ℕ ↦ (if i = 0 then ‖x 0‖ ^ 2 else 0) +
          (if i = 1 then c ^ 2 * ‖x 1‖ ^ 2 else 0) := funext fun i ↦ by
      rw [hy_apply i]
      rcases eq_or_ne i 0 with rfl | h0
      · simp
      · rcases eq_or_ne i 1 with rfl | h1
        · simp [h0, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow]
        · simp [h0, h1]
    have hs0 : Summable (fun i : ℕ ↦ if i = 0 then ‖x 0‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
        rw [Finset.mem_singleton] at hi; simp [hi]
    have hs1 : Summable (fun i : ℕ ↦ if i = 1 then c ^ 2 * ‖x 1‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun i hi ↦ by
        rw [Finset.mem_singleton] at hi; simp [hi]
    rw [hterm, hs0.tsum_add hs1, tsum_ite_eq, tsum_ite_eq]
  have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
      ({0, 1} : Finset ℕ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
    rwa [Finset.sum_pair (by decide)] at hsum
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hy_le : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ‖y‖ ^ 2 = ‖x 0‖ ^ 2 + c ^ 2 * ‖x 1‖ ^ 2 := hy_sq
      _ ≤ ‖x 0‖ ^ 2 + 1 * ‖x 1‖ ^ 2 := by gcongr
      _ = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [one_mul]
      _ ≤ ‖x‖ ^ 2 := hx_sq
  nlinarith [norm_nonneg y, norm_nonneg x]

/-- Unconditional non-degenerate joint-hypothesis witness on `ℓ²(ℕ)`:
constructs a nonzero finite-rank self-adjoint operator `U` (`HasFiniteKatoExpansion U`,
`IsCompactOperator U`, `IsStarNormal U`, `‖U‖ ≤ 1`, `1 ∈ σ(U)`), strictly non-constant
orthogonal projections `P_seq` converging strongly to `1`, and a strictly non-constant normal
sequence `U_seq` (`∀ n, U_seq n ≠ U`, `IsStarNormal (U_seq n)`, `σ(U_seq n) ⊆ D̄`) jointly
satisfying `ConvergesStronglyResolvent (galerkinCompression P_seq U) U`,
`ConvergesStronglyResolvent U_seq U`, and spectral inclusivity at `1 ∈ σ(U)`. -/
theorem kato_and_normal_resolvent_convergence_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (1 : ℕ) (1 : ℂ)
    let P₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (innerSL ℂ e₀).smulRight e₀
    let P₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (innerSL ℂ e₁).smulRight e₁
    let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := P₀ + (1 / 2 : ℂ) • P₁
    let P_seq : ℕ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := fun N ↦
      ∑ k ∈ Finset.range (N + 1),
        (innerSL ℂ (lp.single 2 k (1 : ℂ))).smulRight (lp.single 2 k (1 : ℂ))
    let U_seq : ℕ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := fun n ↦
      P₀ + ((1 / 2 - 1 / ((n : ℝ) + 3) : ℝ) : ℂ) • P₁
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      U ≠ 0 ∧
      HasFiniteKatoExpansion U ∧
      IsCompactOperator U ∧
      IsStarNormal U ∧
      ‖U‖ ≤ 1 ∧
      spectrum ℂ U ⊆ Metric.closedBall 0 1 ∧
      (1 : ℂ) ∈ spectrum ℂ U ∧
      (∀ n, IsIdempotentElem (P_seq n) ∧ IsSelfAdjoint (P_seq n) ∧ P_seq (n + 1) ≠ P_seq n) ∧
      ConvergesStrongly P_seq 1 ∧
      ConvergesStronglyResolvent (galerkinCompression P_seq U) U ∧
      (∀ n, U_seq n ≠ U ∧ IsStarNormal (U_seq n) ∧ ‖U_seq n‖ ≤ 1 ∧
        spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1) ∧
      ConvergesStrongly U_seq U ∧
      ConvergesStronglyResolvent U_seq U ∧
      (∀ ε > 0, ∀ᶠ n in atTop, (spectrum ℂ (U_seq n) ∩ Metric.ball (1 : ℂ) ε).Nonempty) := by
  intro e₀ e₁ P₀ P₁ U P_seq U_seq
  have hP₀ : P₀ = posRankOneCLM (posStdBasis 0) (posStdBasis 0) := rfl
  have hP₁ : P₁ = posRankOneCLM (posStdBasis 1) (posStdBasis 1) := rfl
  have hPseq_eq : P_seq = posPrefixProj := rfl
  have hInfDim : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    intro _
    have hli : LinearIndependent ℂ posStdBasis := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
      have hpt := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x i) hg
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, posStdBasis_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, lp.coeFn_zero, Pi.zero_apply] at hpt
      have hsum_eq : (∑ x ∈ s, if i = x then g x else 0) = g i := by
        rw [← Finset.sum_filter]
        have hfilt : s.filter (fun x ↦ i = x) = {i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ h.symm ▸ ⟨hi, rfl⟩⟩
        rw [hfilt, Finset.sum_singleton]
      exact hsum_eq.symm.trans hpt
    exact not_lt_of_ge hli.aleph0_le_rank (Module.rank_lt_aleph0 ℂ _)
  have hUe0 : U (posStdBasis 0) = posStdBasis 0 := by
    ext i
    simp only [U, hP₀, hP₁, add_apply, smul_apply, posRankOneCLM_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, inner_posStdBasis_left, posStdBasis_apply, smul_eq_mul]
    rcases eq_or_ne i 0 with rfl | h0
    · simp
    · simp [h0]
  have hUne0 : U ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      (T (posStdBasis 0) : ℕ → ℂ) 0) h0
    rw [hUe0] at hval; simp [posStdBasis_apply] at hval
  have hKato : HasFiniteKatoExpansion U := by
    refine ⟨2, ![1, 1 / 2], ![P₀, P₁], ![0, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · rw [hP₀]; exact isIdempotentElem_posRankOneCLM 0
      · rw [hP₁]; exact isIdempotentElem_posRankOneCLM 1
    · intro j; fin_cases j
      · rw [hP₀]; exact hasFiniteRange_posRankOneCLM _ _
      · rw [hP₁]; exact hasFiniteRange_posRankOneCLM _ _
    · intro j; fin_cases j <;> exact isQuasinilpotent_zero
    · intro j; fin_cases j; exacts [LinearMap.HasFiniteRange.zero, LinearMap.HasFiniteRange.zero]
    · rw [Fin.sum_univ_two]; simp [U]
  have hComp : IsCompactOperator U := hKato.isCompactOperator
  have hRealSA : ∀ r : ℝ, IsSelfAdjoint ((r : ℂ) : ℂ) := fun r ↦ by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have hU_eq_real : U = posRankOneCLM (posStdBasis 0) (posStdBasis 0) +
      ((1 / 2 : ℝ) : ℂ) • posRankOneCLM (posStdBasis 1) (posStdBasis 1) := by
    ext x i; simp [U, hP₀, hP₁]
  have hU_sa : IsSelfAdjoint U := by
    rw [hU_eq_real]
    exact (isSelfAdjoint_posRankOneCLM 0).add
      ((hRealSA (1 / 2)).smul (isSelfAdjoint_posRankOneCLM 1))
  have hU_norm_op : ‖U‖ ≤ 1 := by
    rw [hU_eq_real]
    exact norm_diagTwoRankOne_le_one (c := 1 / 2) (by norm_num) (by norm_num)
  have hU_spec : spectrum ℂ U ⊆ Metric.closedBall 0 1 := by
    have hmul : ‖U‖ * ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ 1 :=
      (mul_le_mul hU_norm_op ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    exact (spectrum.subset_closedBall_norm_mul U).trans (Metric.closedBall_subset_closedBall hmul)
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ U := by
    rw [spectrum.mem_iff]; rintro ⟨v, hv⟩
    have hsub : (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) 1 - U)
        (posStdBasis 0) = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, hUe0]
    have hv1 : (v⁻¹.val : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) *
        (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) 1 - U) = 1 := by
      rw [← hv]; exact v.inv_mul
    have h0 : posStdBasis 0 = 0 := by
      calc posStdBasis 0
          = ((v⁻¹.val : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) *
              (algebraMap ℂ _ 1 - U)) (posStdBasis 0) := by rw [hv1, one_apply_eq_self]
        _ = (v⁻¹.val : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
              ((algebraMap ℂ _ 1 - U) (posStdBasis 0)) := rfl
        _ = 0 := by rw [hsub, map_zero]
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
    simp [posStdBasis_apply] at hval
  have hP_props : ∀ n, IsIdempotentElem (P_seq n) ∧ IsSelfAdjoint (P_seq n) ∧
      P_seq (n + 1) ≠ P_seq n := fun n ↦ by
    rw [hPseq_eq]
    refine ⟨isIdempotentElem_posPrefixProj n, isSelfAdjoint_posPrefixProj n, fun hEq ↦ ?_⟩
    have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      (T (posStdBasis (n + 1)) : ℕ → ℂ) (n + 1)) hEq
    simp [posPrefixProj, posFinsetProj_apply, posStdBasis_apply] at hval
  have hP_conv : ConvergesStrongly P_seq 1 := hPseq_eq ▸ convergesStrongly_posPrefixProj
  have hGal_res : ConvergesStronglyResolvent (galerkinCompression P_seq U) U :=
    convergesStronglyResolvent_galerkinCompression_of_kato
      (fun n ↦ (hP_props n).2.1) hP_conv hKato
  have hc_bounds : ∀ n : ℕ, 0 ≤ (1 / 2 - 1 / ((n : ℝ) + 3)) ∧
      (1 / 2 - 1 / ((n : ℝ) + 3)) ≤ 1 := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    constructor <;> linarith
  have hUn_diff : ∀ n : ℕ, U_seq n - U = ((-((1 / ((n : ℝ) + 3) : ℝ)) : ℂ)) • P₁ := fun n ↦ by
    dsimp only [U_seq, U]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
  have hUn_props : ∀ n, U_seq n ≠ U ∧ IsStarNormal (U_seq n) ∧ ‖U_seq n‖ ≤ 1 ∧
      spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1 := fun n ↦ by
    have hne : U_seq n ≠ U := fun hEq ↦ by
      have hsub0 : (U_seq n - U) (posStdBasis 1) = 0 := by rw [hEq, sub_self, zero_apply]
      have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) hsub0
      rw [hUn_diff n, hP₁] at hval
      simp only [smul_apply, posRankOneCLM_apply, lp.coeFn_smul, Pi.smul_apply,
        inner_posStdBasis_left, posStdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one,
        lp.coeFn_zero, Pi.zero_apply] at hval
      have hre := congrArg Complex.re hval
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      linarith
    have hsa : IsSelfAdjoint (U_seq n) := by
      rw [show U_seq n = posRankOneCLM (posStdBasis 0) (posStdBasis 0) +
        ((1 / 2 - 1 / ((n : ℝ) + 3) : ℝ) : ℂ) •
          posRankOneCLM (posStdBasis 1) (posStdBasis 1) from rfl]
      exact (isSelfAdjoint_posRankOneCLM 0).add
        ((hRealSA _).smul (isSelfAdjoint_posRankOneCLM 1))
    have hnorm : ‖U_seq n‖ ≤ 1 := by
      rw [show U_seq n = posRankOneCLM (posStdBasis 0) (posStdBasis 0) +
        ((1 / 2 - 1 / ((n : ℝ) + 3) : ℝ) : ℂ) •
          posRankOneCLM (posStdBasis 1) (posStdBasis 1) from rfl]
      exact norm_diagTwoRankOne_le_one (hc_bounds n).1 (hc_bounds n).2
    have hspec : spectrum ℂ (U_seq n) ⊆ Metric.closedBall 0 1 := by
      have hmul : ‖U_seq n‖ * ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ 1 :=
        (mul_le_mul hnorm ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      exact (spectrum.subset_closedBall_norm_mul (U_seq n)).trans
        (Metric.closedBall_subset_closedBall hmul)
    exact ⟨hne, hsa.isStarNormal, hnorm, hspec⟩
  have hUn_tendsto_norm : Tendsto (fun n ↦ ‖U_seq n - U‖) atTop (𝓝 0) := by
    have hdiff : ∀ n : ℕ, ‖U_seq n - U‖ ≤ (1 / ((n : ℝ) + 3)) * ‖P₁‖ := fun n ↦ by
      rw [hUn_diff n, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 3)) * ‖P₁‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.mul_const ‖P₁‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff hlim
  have hUn_conv : ConvergesStrongly U_seq U := ConvergesStrongly.of_tendsto_norm hUn_tendsto_norm
  have hUn_res : ConvergesStronglyResolvent U_seq U :=
    convergesStronglyResolvent_of_tendsto_norm hUn_tendsto_norm
  have hInc : ∀ ε > 0, ∀ᶠ n in atTop, (spectrum ℂ (U_seq n) ∩ Metric.ball (1 : ℂ) ε).Nonempty :=
    fun ε hε ↦ @spectral_inclusivity_of_convergesStronglyResolvent_isStarNormal
      (lp (fun _ : ℕ ↦ ℂ) 2) _ _ _ U_seq U (fun n ↦ (hUn_props n).2.1) hU_sa.isStarNormal
      (fun n ↦ (hUn_props n).2.2.2) hU_spec hUn_res 1 h1_spec ε hε
  exact ⟨hInfDim, hUne0, hKato, hComp, hU_sa.isStarNormal, hU_norm_op, hU_spec, h1_spec,
    hP_props, hP_conv, hGal_res, hUn_props, hUn_conv, hUn_res, hInc⟩

end PositiveNonVacuityWitness

end Papers.arxiv_2312_15837


