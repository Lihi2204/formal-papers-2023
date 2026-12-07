module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2308_02232.WeightedL2
public import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
/-!
# Spectral Theory, Hilbert–Schmidt Operators, and Markov Convergence Rates
Formalizes Section 2.2 (lines 440--538) and Section 3 (lines 543--562) of Xu and Zhu
(*Error term in the Cohen-Lenstra heuristic via random matrix approach*, `arXiv:2308.02232`)
under standard Lean axioms.
## Main declarations
* **Spectrum & spectral theorem**: `opSpectrum`, `pointSpectrum`, `continuousSpectrum`,
  `residualSpectrum`, `opSpectrum_eq_union`, `residualSpectrum_eq_empty`, `eigenvalue_im_eq_zero`,
  `eigenvalue_eq_ofReal_re`, `finiteDimensional_eigenspace_ne_zero`, `finite_eigenvalues_norm_gt`,
  `opSpectrum_eq_zero_union_pointSpectrum`, `norm_or_neg_norm_hasEigenvalue`,
  `iSup_eigenspaces_topologicalClosure_eq_top`, and `exists_hilbertBasis_eigenvectors`.
* **Hilbert–Schmidt & Markov**: `IsHilbertSchmidtOp`, `isCompactOperator_of_isHilbertSchmidt`,
  `sq_hilbertSchmidtNorm_eq_tsum_finrank_mul_sq`, `isAperiodic_iff_exists_finset_gcd`,
  `IsHilbertSchmidtMarkov`, `eigenspace_one_eq_span_piVec`, `not_hasEigenvalue_neg_one`,
  `norm_pow_sub_sum_proj_le`, `tvNorm_pow_sub_sum_proj_le`, two-case asymptotics, and
  `HilbertBasis` interfaces.
## Source correspondence & Formalization Notes
`Error_term.tex` Section 2.2 & 3. Refutes spectral part (5)
at `μ = 0` (`spectralTheorem_part5_zero_counterexample`) and `< ‖μ‖_π` in `thm:main_thm_spec`
(`main_thm_spec_strict_bound_counterexample`).
-/
public section
namespace Papers.arxiv_2308_02232
open Filter Function Module.End
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology
noncomputable section
/-! ### Section 1: Spectrum Partition on a Complex Hilbert Space -/
section SpectrumPartition
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
/-- The spectrum `σ(T)` of a bounded linear operator `T` on a complex Hilbert space. -/
@[expose] def opSpectrum (T : X →L[ℂ] X) : Set ℂ := spectrum ℂ T
theorem opSpectrum_def (T : X →L[ℂ] X) : opSpectrum T = spectrum ℂ T := rfl
@[simp, grind =] theorem mem_opSpectrum_iff_spectrum {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ opSpectrum T ↔ μ ∈ spectrum ℂ T := Iff.rfl
theorem mem_opSpectrum_iff [CompleteSpace X] {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ opSpectrum T ↔ ¬ Function.Bijective (μ • (1 : X →L[ℂ] X) - T) := by
  rw [opSpectrum_def, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.isUnit_iff_bijective]
/-- The point spectrum `σ_p(T)`: spectral scalars `μ` with `ker (μ I - T) ≠ ⊥`. -/
@[expose] def pointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker ≠ ⊥}
theorem pointSpectrum_def (T : X →L[ℂ] X) :
    pointSpectrum T = {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker ≠ ⊥} := rfl
@[simp, grind =] theorem mem_pointSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker ≠ ⊥ := Iff.rfl
/-- The continuous spectrum `σ_c(T)`: `μ ∈ σ(T)` with `ker (μ I - T) = ⊥` and dense range. -/
@[expose] def continuousSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
    (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure = ⊤}
theorem continuousSpectrum_def (T : X →L[ℂ] X) : continuousSpectrum T =
    {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
      (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure = ⊤} := rfl
@[simp, grind =] theorem mem_continuousSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ continuousSpectrum T ↔ μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
      (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure = ⊤ := Iff.rfl
/-- The residual spectrum `σ_r(T)`: `μ ∈ σ(T)` with `ker (μ I - T) = ⊥` and non-dense range. -/
@[expose] def residualSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
    (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure ≠ ⊤}
theorem residualSpectrum_def (T : X →L[ℂ] X) : residualSpectrum T =
    {μ | μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
      (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure ≠ ⊤} := rfl
@[simp, grind =] theorem mem_residualSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ residualSpectrum T ↔ μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
      (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure ≠ ⊤ := Iff.rfl
theorem mem_residualSpectrum_iff_lt_top {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ residualSpectrum T ↔ μ ∈ opSpectrum T ∧ (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ ∧
      (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure < ⊤ := by
  simp [mem_residualSpectrum_iff, lt_top_iff_ne_top]
theorem ker_smul_one_sub_eq_eigenspace (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).ker = eigenspace (T : Module.End ℂ X) μ := by
  ext x; rw [LinearMap.mem_ker, mem_eigenspace_iff]
  change μ • x - T x = 0 ↔ T x = μ • x; rw [sub_eq_zero, eq_comm]
theorem mem_pointSpectrum_iff_hasEigenvalue [CompleteSpace X] {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ HasEigenvalue (T : Module.End ℂ X) μ := by
  rw [mem_pointSpectrum_iff, ker_smul_one_sub_eq_eigenspace, ← hasEigenvalue_iff]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨(by rw [opSpectrum_def, ContinuousLinearMap.spectrum_eq]; exact h.mem_spectrum), h⟩⟩
theorem pointSpectrum_subset_opSpectrum (T : X →L[ℂ] X) :
    pointSpectrum T ⊆ opSpectrum T := fun _ h ↦ h.1
theorem continuousSpectrum_subset_opSpectrum (T : X →L[ℂ] X) :
    continuousSpectrum T ⊆ opSpectrum T := fun _ h ↦ h.1
theorem residualSpectrum_subset_opSpectrum (T : X →L[ℂ] X) :
    residualSpectrum T ⊆ opSpectrum T := fun _ h ↦ h.1
theorem disjoint_pointSpectrum_continuousSpectrum (T : X →L[ℂ] X) :
    Disjoint (pointSpectrum T) (continuousSpectrum T) := Set.disjoint_left.2 fun _ p c ↦ p.2 c.2.1
theorem disjoint_pointSpectrum_residualSpectrum (T : X →L[ℂ] X) :
    Disjoint (pointSpectrum T) (residualSpectrum T) := Set.disjoint_left.2 fun _ p r ↦ p.2 r.2.1
theorem disjoint_continuousSpectrum_residualSpectrum (T : X →L[ℂ] X) :
    Disjoint (continuousSpectrum T) (residualSpectrum T) :=
  Set.disjoint_left.2 fun _ c r ↦ r.2.2 c.2.2
/-- The spectrum of `T` is the union of its point, continuous, and residual spectra. -/
theorem opSpectrum_eq_union (T : X →L[ℂ] X) :
    opSpectrum T = pointSpectrum T ∪ continuousSpectrum T ∪ residualSpectrum T := by
  ext μ; simp only [Set.mem_union, mem_pointSpectrum_iff, mem_continuousSpectrum_iff,
    mem_residualSpectrum_iff]
  refine ⟨fun hμ ↦ ?_, fun h ↦ by rcases h with ((h | h) | h) <;> exact h.1⟩
  by_cases hker : (μ • (1 : X →L[ℂ] X) - T).ker = ⊥
  · exact if hcl : (μ • (1 : X →L[ℂ] X) - T).range.topologicalClosure = ⊤ then
      Or.inl (Or.inr ⟨hμ, hker, hcl⟩) else Or.inr ⟨hμ, hker, hcl⟩
  · exact Or.inl (Or.inl ⟨hμ, hker⟩)
end SpectrumPartition
/-! ### Section 2: Spectral Theorem for Bounded and Compact Self-Adjoint Operators -/
section SpectralTheorem
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
/-- For a compact operator, every eigenspace at `μ ≠ 0` is finite-dimensional. -/
theorem finiteDimensional_eigenspace_ne_zero {T : X →L[ℂ] X} (hc : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) : FiniteDimensional ℂ (eigenspace (T : Module.End ℂ X) μ) :=
  hc.finiteDimensional_eigenspace hμ
/-- A compact operator has only finitely many eigenvalues with norm at least `r > 0`. -/
theorem finite_eigenvalues_norm_ge {T : X →L[ℂ] X} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) : {μ : ℂ | HasEigenvalue (T : Module.End ℂ X) μ ∧ r ≤ ‖μ‖}.Finite :=
  hc.finite_eigenvalues_norm_ge hr
/-- A compact operator has only finitely many eigenvalues with norm strictly exceeding `r > 0`. -/
theorem finite_eigenvalues_norm_gt {T : X →L[ℂ] X} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) : {μ : ℂ | HasEigenvalue (T : Module.End ℂ X) μ ∧ r < ‖μ‖}.Finite :=
  (hc.finite_eigenvalues_norm_ge hr).subset fun _ h ↦ ⟨h.1, h.2.le⟩
theorem zero_mem_opSpectrum_of_isCompactOperator {T : X →L[ℂ] X} (hc : IsCompactOperator T)
    (hinf : ¬ FiniteDimensional ℂ X) : (0 : ℂ) ∈ opSpectrum T := by
  rw [opSpectrum_def, spectrum.zero_mem_iff]; rintro ⟨u, hu⟩
  have hcomp : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ∘L T = ContinuousLinearMap.id ℂ X := by
    change ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) * T = 1; rw [← hu]; exact Units.inv_mul u
  exact hinf (FiniteDimensional.of_isCompactOperator_id (by
    convert hc.clm_comp ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) using 1
    ext x; exact congrArg (fun f : X →L[ℂ] X ↦ f x) hcomp.symm))
variable [CompleteSpace X]
/-- The spectrum of a bounded operator on a Hilbert space is closed. -/
theorem isClosed_opSpectrum (T : X →L[ℂ] X) : IsClosed (opSpectrum T) := spectrum.isClosed T
/-- The spectrum of `T` lies inside `closedBall 0 ‖T‖`. -/
theorem opSpectrum_subset_closedBall (T : X →L[ℂ] X) : opSpectrum T ⊆ Metric.closedBall 0 ‖T‖ := by
  rcases subsingleton_or_nontrivial X with _ | _
  · simp [opSpectrum_def, spectrum.of_subsingleton]
  · exact spectrum.subset_closedBall_norm T
theorem norm_le_norm_of_mem_opSpectrum {T : X →L[ℂ] X} {μ : ℂ} (hμ : μ ∈ opSpectrum T) :
    ‖μ‖ ≤ ‖T‖ := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using opSpectrum_subset_closedBall T hμ
/-- A bounded self-adjoint operator has empty residual spectrum. -/
theorem residualSpectrum_eq_empty {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) :
    residualSpectrum T = ∅ := by
  ext μ; simp only [Set.mem_empty_iff_false, iff_false, mem_residualSpectrum_iff, not_and]
  intro hμ hker hcl
  have hS : IsSelfAdjoint (μ • (1 : X →L[ℂ] X) - T) := by
    change star (μ • (1 : X →L[ℂ] X) - T) = μ • (1 : X →L[ℂ] X) - T
    rw [star_sub, star_smul, star_one, ← starRingEnd_apply,
      Complex.conj_eq_iff_im.2 (hT.im_eq_zero_of_mem_spectrum hμ), hT.star_eq]
  apply hcl; rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]; exact hker
/-- All eigenvalues of a self-adjoint operator are real. -/
theorem eigenvalue_im_eq_zero {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) {μ : ℂ}
    (hμ : HasEigenvalue (T : Module.End ℂ X) μ) : μ.im = 0 :=
  Complex.conj_eq_iff_im.1 (hT.isSymmetric.conj_eigenvalue_eq_self hμ)
theorem eigenvalue_eq_ofReal_re {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) {μ : ℂ}
    (hμ : HasEigenvalue (T : Module.End ℂ X) μ) : (μ.re : ℂ) = μ :=
  Complex.conj_eq_iff_re.1 (hT.isSymmetric.conj_eigenvalue_eq_self hμ)
theorem exists_real_of_hasEigenvalue {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) {μ : ℂ}
    (hμ : HasEigenvalue (T : Module.End ℂ X) μ) : ∃ r : ℝ, (r : ℂ) = μ :=
  ⟨μ.re, eigenvalue_eq_ofReal_re hT hμ⟩
/-- Vectors in eigenspaces of distinct eigenvalues of a self-adjoint operator are orthogonal. -/
theorem inner_eq_zero_of_mem_eigenspace_ne {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) {μ ν : ℂ}
    (hne : μ ≠ ν) {v w : X} (hv : v ∈ eigenspace (T : Module.End ℂ X) μ)
    (hw : w ∈ eigenspace (T : Module.End ℂ X) ν) : ⟪v, w⟫_ℂ = 0 :=
  hT.isSymmetric.orthogonalFamily_eigenspaces hne ⟨v, hv⟩ ⟨w, hw⟩
/-- Eigenvectors associated with distinct eigenvalues of a self-adjoint operator are orthogonal. -/
theorem inner_eq_zero_of_hasEigenvector_ne {T : X →L[ℂ] X} (hT : IsSelfAdjoint T) {μ ν : ℂ}
    (hne : μ ≠ ν) {v w : X} (hv : HasEigenvector (T : Module.End ℂ X) μ v)
    (hw : HasEigenvector (T : Module.End ℂ X) ν w) : ⟪v, w⟫_ℂ = 0 :=
  inner_eq_zero_of_mem_eigenspace_ne hT hne hv.1 hw.1
/-- Counterexample refuting the unguarded claim that all eigenspaces of a compact self-adjoint
operator on an infinite-dimensional separable Hilbert space are finite-dimensional: `T = 0` on
`ℓ²(ℕ, ℂ)` has infinite-dimensional `0`-eigenspace. -/
theorem spectralTheorem_part5_zero_counterexample :
    let E := lp (fun _ : ℕ ↦ ℂ) 2; let T : E →L[ℂ] E := 0
    TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional ℂ E ∧ IsSelfAdjoint T ∧
      IsCompactOperator T ∧ ¬ FiniteDimensional ℂ (eigenspace (T : Module.End ℂ E) 0) := by
  intro E T
  have _ : TopologicalSpace.SeparableSpace ℂ := by
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    rw [← TopologicalSpace.isSeparable_univ_iff, ← (Set.eq_univ_of_forall fun z ↦
      ⟨(z.re, z.im), Complex.re_add_im z⟩ : Set.range φ = Set.univ)]
    exact TopologicalSpace.isSeparable_range ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hnotfin : ¬ FiniteDimensional ℂ E := fun _ ↦ by
    let e : Fin (Module.finrank ℂ E + 1) → E := fun k ↦ lp.single 2 (k : ℕ) (1 : ℂ)
    have horth : Orthonormal ℂ e := orthonormal_iff_ite.2 fun i j ↦ by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij]
    have hcard := horth.linearIndependent.fintype_card_le_finrank; simp at hcard
  have hker : eigenspace (T : Module.End ℂ E) 0 = ⊤ := by rw [eigenspace_zero]; ext x; simp [T]
  refine ⟨lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), hnotfin,
    by simp [T, IsSelfAdjoint], isCompactOperator_zero, fun _ ↦ ?_⟩
  rw [hker] at *; exact hnotfin (Submodule.topEquiv (R := ℂ) (M := E)).finiteDimensional
/-- On an infinite-dimensional Hilbert space, the spectrum of a compact operator is `{0} ∪ σ_p`. -/
theorem opSpectrum_eq_zero_union_pointSpectrum {T : X →L[ℂ] X} (hc : IsCompactOperator T)
    (hinf : ¬ FiniteDimensional ℂ X) : opSpectrum T = {0} ∪ pointSpectrum T := by
  ext μ; simp only [Set.mem_union, Set.mem_singleton_iff, mem_pointSpectrum_iff_hasEigenvalue]
  refine ⟨fun hμ ↦ if h0 : μ = 0 then Or.inl h0 else
    Or.inr ((hc.hasEigenvalue_iff_mem_spectrum h0).2 hμ), fun h ↦ ?_⟩
  rcases h with rfl | hμ
  · exact zero_mem_opSpectrum_of_isCompactOperator hc hinf
  · exact (mem_pointSpectrum_iff_hasEigenvalue.2 hμ).1
/-- For a compact self-adjoint operator on a nontrivial Hilbert space, `‖T‖` or `-‖T‖` is an
eigenvalue. -/
theorem norm_or_neg_norm_hasEigenvalue [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (hc : IsCompactOperator T) :
    HasEigenvalue (T : Module.End ℂ X) (‖T‖ : ℂ) ∨
      HasEigenvalue (T : Module.End ℂ X) (-(‖T‖ : ℂ)) := by
  by_cases h0 : T = 0
  · subst h0; left; rw [norm_zero, Complex.ofReal_zero, hasEigenvalue_iff, eigenspace_zero]; simp
  · have hrad : spectralRadius ℂ T = (‖T‖₊ : ℝ≥0∞) := hT.spectralRadius_eq_nnNorm
    have hne : (spectrum ℂ T).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hs0 : spectralRadius ℂ T = 0 := by simp [spectralRadius_eq_of_unital, hempty]
      rw [hs0, eq_comm, ENNReal.coe_eq_zero, nnNorm_eq_zero] at hrad; exact h0 hrad
    obtain ⟨μ, hμ_spec, hμ_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hne
    rw [hrad, ENNReal.coe_inj] at hμ_norm
    have hnorm_eq : ‖μ‖ = ‖T‖ := congrArg NNReal.toReal hμ_norm
    have hev := (hc.hasEigenvalue_iff_mem_spectrum (by
      rw [← norm_ne_zero_iff, hnorm_eq]; exact norm_ne_zero_iff.2 h0)).2 hμ_spec
    have hre : (μ.re : ℂ) = μ := eigenvalue_eq_ofReal_re hT hev
    rcases (abs_eq (norm_nonneg T)).1 ((Complex.norm_real μ.re).symm.trans
      (by rw [hre, hnorm_eq])) with hpos | hneg
    · left; rw [show (‖T‖ : ℂ) = μ by rw [← hre, hpos]]; exact hev
    · right; rw [show -(‖T‖ : ℂ) = μ by rw [← hre, hneg, Complex.ofReal_neg]]; exact hev
/-- The eigenspaces of a compact self-adjoint operator span a dense subspace. -/
theorem iSup_eigenspaces_topologicalClosure_eq_top {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (hc : IsCompactOperator T) :
    (⨆ μ : ℂ, eigenspace (T : Module.End ℂ X) μ).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.2
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hT.isSymmetric)
/-- A compact self-adjoint operator admits a Hilbert basis of eigenvectors with real eigenvalues. -/
theorem exists_hilbertBasis_eigenvectors {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (hc : IsCompactOperator T) :
    ∃ (s : Set X) (b : HilbertBasis s ℂ X) (ν : s → ℝ),
      ⇑b = ((↑) : s → X) ∧ ∀ x : s, HasEigenvector (T : Module.End ℂ X) (ν x : ℂ) (x : X) := by
  obtain ⟨s, b, νc, hb, hv⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hc hT.isSymmetric
  exact ⟨s, b, fun x ↦ (νc x).re, hb, fun x ↦ by
    simpa only [eigenvalue_eq_ofReal_re hT (hasEigenvalue_of_hasEigenvector (hv x))] using hv x⟩
end SpectralTheorem
/-! ### Section 3: Hilbert–Schmidt Operators and Markov Criterion -/
section HilbertSchmidt
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
/-- A bounded operator `T` on a Hilbert space is Hilbert–Schmidt if `∑' i, ‖T (b i)‖ₑ ^ 2 < ∞`. -/
@[expose] def IsHilbertSchmidtOp (T : X →L[ℂ] X) : Prop :=
  ∃ (s : Set X) (b : HilbertBasis s ℂ X), T.hilbertSchmidtEnergy b ≠ ⊤
theorem isHilbertSchmidtOp_def (T : X →L[ℂ] X) : IsHilbertSchmidtOp T =
    ∃ (s : Set X) (b : HilbertBasis s ℂ X), T.hilbertSchmidtEnergy b ≠ ⊤ := rfl
/-- The Hilbert–Schmidt energy in an orthonormal eigenbasis equals `∑' i, ‖ν i‖ₑ ^ 2`. -/
theorem hilbertSchmidtEnergy_eq_tsum_eigenvectors {ι : Type*} (T : X →L[ℂ] X)
    (b : HilbertBasis ι ℂ X) {ν : ι → ℂ} (hb : ∀ i, T (b i) = ν i • b i) :
    T.hilbertSchmidtEnergy b = ∑' i, ‖ν i‖ₑ ^ 2 := by
  simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  exact tsum_congr fun i ↦ by
    rw [hb i, eNorm_smul, show ‖b i‖ₑ = 1 by simp [← ofReal_norm, b.orthonormal.1 i], mul_one]
variable [CompleteSpace X]
theorem isHilbertSchmidtOp_iff_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ X)
    {T : X →L[ℂ] X} : IsHilbertSchmidtOp T ↔ T.hilbertSchmidtEnergy b ≠ ⊤ :=
  ⟨fun ⟨_, b', hb'⟩ ↦ by rwa [T.hilbertSchmidtEnergy_indep b b'], fun hb ↦ by
    obtain ⟨s, b', -⟩ := exists_hilbertBasis ℂ X
    exact ⟨s, b', by rwa [T.hilbertSchmidtEnergy_indep b' b]⟩⟩
theorem isHilbertSchmidtOp_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ X)
    {T : X →L[ℂ] X} (h : T.hilbertSchmidtEnergy b ≠ ⊤) : IsHilbertSchmidtOp T :=
  (isHilbertSchmidtOp_iff_of_hilbertBasis b).2 h
theorem isHilbertSchmidtOp_iff_summable {ι : Type*} (b : HilbertBasis ι ℂ X)
    {T : X →L[ℂ] X} : IsHilbertSchmidtOp T ↔ Summable fun i ↦ ‖T (b i)‖ ^ 2 := by
  rw [isHilbertSchmidtOp_iff_of_hilbertBasis b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
theorem isHilbertSchmidtOp_iff_exists_nat [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional ℂ X) (T : X →L[ℂ] X) :
    IsHilbertSchmidtOp T ↔ ∃ b : HilbertBasis ℕ ℂ X, T.hilbertSchmidtEnergy b ≠ ⊤ := by
  refine ⟨fun hT ↦ ?_, fun ⟨b, hb⟩ ↦ isHilbertSchmidtOp_of_hilbertBasis b hb⟩
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ X
  have hs_count : Countable s := by
    have horth : Orthonormal ℂ ((↑) : s → X) := by simpa only [hb] using b.orthonormal
    refine Pairwise.countable_of_isOpen_disjoint (fun x y hxy ↦ Set.disjoint_left.2
      fun z hzx hzy ↦ ?_) (fun _ ↦ Metric.isOpen_ball)
      (fun x ↦ ⟨(x : X), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
    have hdist : ‖(x : X) - (y : X)‖ < 1 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle (x : X) z (y : X), Metric.mem_ball'.1 hzx, Metric.mem_ball.1 hzy]
    have hsq : ‖(x : X) - (y : X)‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, horth.1 x, horth.1 y, horth.inner_eq_zero hxy]; norm_num
    nlinarith [norm_nonneg ((x : X) - (y : X))]
  have hs_inf : Set.Infinite s := fun hfin ↦ by
    have _ : Finite s := hfin.to_subtype; have hfd := FiniteDimensional.span_of_finite ℂ hfin
    have hdens : (Submodule.span ℂ s).topologicalClosure = ⊤ := by
      simpa [show Set.range b = s by rw [hb, Subtype.range_coe]] using b.dense_span
    have hspan_top : Submodule.span ℂ s = ⊤ := by
      rwa [(Submodule.span ℂ s).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
        at hdens
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ X) := hspan_top ▸ hfd
    exact hinf (Submodule.topEquiv (R := ℂ) (M := X)).finiteDimensional
  have : Infinite s := hs_inf.to_subtype; obtain ⟨_⟩ := nonempty_denumerable s
  let e : ℕ ≃ s := (Denumerable.eqv s).symm
  have hv_span : (Submodule.span ℂ (Set.range (fun n ↦ b (e n))))ᗮ = ⊥ := by
    rw [show Set.range (fun n ↦ b (e n)) = Set.range b from Set.ext fun x ↦
        ⟨fun ⟨n, h⟩ ↦ ⟨e n, h⟩, fun ⟨y, h⟩ ↦ ⟨e.symm y, by simpa using h⟩⟩,
      ← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot]
  let bNat := HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal.comp _ e.injective) hv_span
  exact ⟨bNat, (isHilbertSchmidtOp_iff_of_hilbertBasis bNat).1 hT⟩
/-- Every Hilbert–Schmidt operator is compact. -/
theorem isCompactOperator_of_isHilbertSchmidt {T : X →L[ℂ] X} (hT : IsHilbertSchmidtOp T) :
    IsCompactOperator T :=
  let ⟨_, _, hb⟩ := hT; ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hb
/-- If `b` is an orthonormal eigenbasis with `∑' i, ‖ν i‖ ^ 2 < ∞`, `T` is Hilbert–Schmidt. -/
theorem isHilbertSchmidtOp_of_eigenvectors {ι : Type*} {T : X →L[ℂ] X}
    (b : HilbertBasis ι ℂ X) {ν : ι → ℂ} (hb : ∀ i, T (b i) = ν i • b i)
    (hs : Summable fun i ↦ ‖ν i‖ ^ 2) : IsHilbertSchmidtOp T :=
  isHilbertSchmidtOp_of_hilbertBasis b <| by
    rw [hilbertSchmidtEnergy_eq_tsum_eigenvectors T b hb,
      show (fun i ↦ ‖ν i‖ₑ ^ 2) = fun i ↦ ENNReal.ofReal (‖ν i‖ ^ 2) from
        funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)],
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]; exact ENNReal.ofReal_ne_top
theorem sq_hilbertSchmidtNorm_eq_tsum_eigenvectors {ι : Type*} {T : X →L[ℂ] X}
    (b : HilbertBasis ι ℂ X) {ν : ι → ℂ} (hb : ∀ i, T (b i) = ν i • b i)
    (hs : Summable fun i ↦ ‖ν i‖ ^ 2) : T.hilbertSchmidtNorm ^ 2 = ∑' i, ‖ν i‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_eq_tsum_eigenvectors T b hb,
    show (fun i ↦ ‖ν i‖ₑ ^ 2) = fun i ↦ ENNReal.ofReal (‖ν i‖ ^ 2) from
      funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
/-- For self-adjoint `T` with real eigenbasis `b`, `‖T‖_HS ^ 2 = ∑' λ, dim(V_λ) * λ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_finrank_mul_sq {ι : Type*} {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ X) {ν : ι → ℝ}
    (hb : ∀ i, T (b i) = (ν i : ℂ) • b i) (hs : Summable fun i ↦ ν i ^ 2) :
    Summable (fun μ : ℝ ↦
        (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) : ℝ) * μ ^ 2) ∧
      T.hilbertSchmidtNorm ^ 2 = ∑' μ : ℝ,
        (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) : ℝ) * μ ^ 2 := by
  classical
  have hhs := isHilbertSchmidtOp_of_eigenvectors b hb (by simpa [Complex.norm_real] using hs)
  have hc := isCompactOperator_of_isHilbertSchmidt hhs
  have henergy_eq : T.hilbertSchmidtEnergy b = ∑' μ : ℝ,
      (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) : ℝ≥0∞) *
        ENNReal.ofReal (μ ^ 2) := by
    rw [hilbertSchmidtEnergy_eq_tsum_eigenvectors T b hb]
    have hfib : ∑' i : ι, ‖(ν i : ℂ)‖ₑ ^ 2 =
        ∑' μ : ℝ, ∑' (_ : {i : ι // ν i = μ}), ENNReal.ofReal (μ ^ 2) := by
      calc ∑' i : ι, ‖(ν i : ℂ)‖ₑ ^ 2
        _ = ∑' p : Σ μ : ℝ, {i : ι // ν i = μ}, ‖(ν p.2.1 : ℂ)‖ₑ ^ 2 :=
              ((Equiv.sigmaFiberEquiv ν).tsum_eq _).symm
        _ = ∑' μ : ℝ, ∑' (i : {i : ι // ν i = μ}), ‖(ν i.1 : ℂ)‖ₑ ^ 2 := tsum_sigma' _
        _ = ∑' μ : ℝ, ∑' (_ : {i : ι // ν i = μ}), ENNReal.ofReal (μ ^ 2) :=
              tsum_congr fun μ ↦ tsum_congr fun i ↦ by
                rw [i.2, ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
                  Real.norm_eq_abs, sq_abs]
    rw [hfib]; refine tsum_congr fun μ ↦ ?_
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · have _ := finiteDimensional_eigenspace_ne_zero hc (Complex.ofReal_ne_zero.2 hμ0)
      let u : {i : ι // ν i = μ} → eigenspace (T : Module.End ℂ X) (μ : ℂ) :=
        fun i ↦ ⟨b i.1, mem_eigenspace_iff.2 (by rw [ContinuousLinearMap.coe_coe, hb i.1, i.2])⟩
      have hu_orth : Orthonormal ℂ u := orthonormal_iff_ite.2 fun i j ↦ by
        change ⟪b i.1, b j.1⟫_ℂ = if i = j then 1 else 0
        by_cases hij : i = j
        · subst hij; simp [b.orthonormal.1]
        · simp [hij, b.orthonormal.inner_eq_zero (fun h ↦ hij (Subtype.ext h))]
      have _ : Finite {i : ι // ν i = μ} := by
        by_contra hinf_sub; have : Infinite {i : ι // ν i = μ} := not_finite_iff_infinite.1 hinf_sub
        let f : Fin (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) + 1) ↪
            {i : ι // ν i = μ} := ⟨fun k ↦ Infinite.natEmbedding _ k.1,
          fun _ _ h ↦ Fin.ext ((Infinite.natEmbedding _).injective h)⟩
        have hcard := (hu_orth.comp _ f.injective).linearIndependent.fintype_card_le_finrank
        simp at hcard
      let _ : Fintype {i : ι // ν i = μ} := Fintype.ofFinite _
      have hu_span : Submodule.span ℂ (Set.range u) = ⊤ := eq_top_iff.2 fun y _ ↦ by
        have hy_zero : ∀ i : ι, ν i ≠ μ → ⟪b i, (y : X)⟫_ℂ = 0 := fun i hi ↦
          inner_eq_zero_of_mem_eigenspace_ne hT (fun hc' ↦ hi (Complex.ofReal_injective hc'))
            (mem_eigenspace_iff.2 (hb i)) y.2
        let s_μ : Finset ι := Finset.univ.image (Subtype.val : {i : ι // ν i = μ} → ι)
        have hvanish : ∀ i ∉ s_μ, b.repr (y : X) i • b i = 0 := fun i hi ↦ by
          rw [b.repr_apply_apply, hy_zero i
            (fun h ↦ hi (Finset.mem_image.2 ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)), zero_smul]
        have hy_eq : (y : X) = ∑ i : {i : ι // ν i = μ}, b.repr (y : X) i.1 • b i.1 := by
          conv_lhs => rw [← (b.hasSum_repr (y : X)).tsum_eq, tsum_eq_sum hvanish]
          exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
        rw [show y = ∑ i : {i : ι // ν i = μ}, b.repr (y : X) i.1 • u i from
          Subtype.ext (by simpa [u] using hy_eq)]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        (Module.finrank_eq_card_basis (Module.Basis.mk hu_orth.linearIndependent
          hu_span.ge)).symm]
  let g : ℝ → ℝ := fun μ ↦
    (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) : ℝ) * μ ^ 2
  have hg_nn : ∀ μ, 0 ≤ g μ := fun μ ↦ by positivity
  have hg_enn : ∀ μ : ℝ, (Module.finrank ℂ (eigenspace (T : Module.End ℂ X) (μ : ℂ)) : ℝ≥0∞) *
      ENNReal.ofReal (μ ^ 2) = ENNReal.ofReal (g μ) := fun μ ↦ by
    dsimp [g]; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hfin_enn : (∑' μ : ℝ, ((g μ).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
    have h1 := (isHilbertSchmidtOp_iff_of_hilbertBasis b).1 hhs
    rw [henergy_eq, tsum_congr hg_enn] at h1; exact h1
  have hsum_g := (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hfin_enn)).congr
    fun μ ↦ Real.coe_toNNReal (g μ) (hg_nn μ)
  exact ⟨hsum_g, by
    rw [T.sq_hilbertSchmidtNorm b, henergy_eq, tsum_congr hg_enn,
      ← ENNReal.ofReal_tsum_of_nonneg hg_nn hsum_g, ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]⟩
/-- `IsAperiodic P` is equivalent to every state `i` admitting a finite set of return times
`S ⊆ {n ≥ 1 | P^n(i, i) > 0}` with `gcd S = 1`. -/
theorem isAperiodic_iff_exists_finset_gcd {I : Type*} (P : I → I → ℝ) :
    IsAperiodic P ↔
      ∀ i : I, ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ 0 < markovPow P n i i) ∧ S.gcd id = 1 := by
  classical
  constructor
  · intro h i
    have hne : ∃ n : ℕ, 0 < n ∧ 0 < markovPow P n i i := by
      by_contra hnone; push Not at hnone
      exact absurd (h i 0 fun n hn hpos ↦ absurd hpos (hnone n hn).not_gt) (by decide)
    obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hne
    let P_g : ℕ → Prop := fun g ↦
      0 < g ∧ ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ 0 < markovPow P n i i) ∧ S.gcd id = g
    have hex : ∃ g, P_g g :=
      ⟨n₀, hn₀_pos, {n₀}, fun n hn ↦ by
        rw [Finset.mem_singleton.1 hn]; exact ⟨hn₀_pos, hn₀_pow⟩, by simp⟩
    let g := Nat.find hex
    have hspec := Nat.find_spec hex
    change 0 < g ∧ ∃ S : Finset ℕ,
      (∀ n ∈ S, 0 < n ∧ 0 < markovPow P n i i) ∧ S.gcd id = g at hspec
    obtain ⟨hg_pos, S, hS, hS_gcd⟩ := hspec
    have hg_dvd : ∀ n : ℕ, 0 < n → 0 < markovPow P n i i → g ∣ n := by
      intro n hn hpos
      let S' := insert n S
      have hS' : ∀ m ∈ S', 0 < m ∧ 0 < markovPow P m i i := fun m hm ↦ by
        rcases Finset.mem_insert.1 hm with rfl | hmS
        · exact ⟨hn, hpos⟩
        · exact hS m hmS
      have hgcd' : S'.gcd id = Nat.gcd n g := by rw [Finset.gcd_insert, id_eq, hS_gcd]; rfl
      have hpos' : 0 < S'.gcd id := by rw [hgcd']; exact Nat.gcd_pos_of_pos_left g hn
      have hle : g ≤ S'.gcd id := Nat.find_min' hex ⟨hpos', S', hS', rfl⟩
      have hdvd : S'.gcd id ∣ g := by rw [hgcd']; exact Nat.gcd_dvd_right n g
      have heq : Nat.gcd n g = g :=
        hgcd'.symm.trans (le_antisymm (Nat.le_of_dvd hg_pos hdvd) hle)
      exact Nat.gcd_eq_right_iff_dvd.1 heq
    exact ⟨S, hS, hS_gcd.trans (h i g hg_dvd)⟩
  · intro h i d hd
    obtain ⟨S, hS, hgcd⟩ := h i
    have hd_dvd : d ∣ S.gcd id := Finset.dvd_gcd fun n hn ↦ hd n (hS n hn).1 (hS n hn).2
    rw [hgcd] at hd_dvd
    exact Nat.dvd_one.mp hd_dvd
/-- A reversible, irreducible, aperiodic Markov chain `P` is Hilbert–Schmidt if `markovOp`
is a Hilbert–Schmidt operator on `WeightedL2 hπ`. -/
@[expose] def IsHilbertSchmidtMarkov {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (P : I → I → ℝ) (hP : IsMarkovMatrix P) (hrev : IsReversible P π) : Prop :=
  IsIrreducible P ∧ IsAperiodic P ∧ IsHilbertSchmidtOp (markovOp hπ hP hrev)
theorem isHilbertSchmidtMarkov_def {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (P : I → I → ℝ) (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    IsHilbertSchmidtMarkov hπ P hP hrev =
      (IsIrreducible P ∧ IsAperiodic P ∧ IsHilbertSchmidtOp (markovOp hπ hP hrev)) := rfl
@[simp, grind =] theorem isHilbertSchmidtMarkov_iff {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (P : I → I → ℝ) (hP : IsMarkovMatrix P) (hrev : IsReversible P π) :
    IsHilbertSchmidtMarkov hπ P hP hrev ↔
      IsIrreducible P ∧ IsAperiodic P ∧ IsHilbertSchmidtOp (markovOp hπ hP hrev) := Iff.rfl
end HilbertSchmidt
/-! ### Section 4: Markov Chain Spectral Expansion and Convergence Rate -/
section MarkovSpectral
section DirichletAndEigenvalues
variable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) {P : I → I → ℝ}
private lemma summable_prod_markov_left (hP : IsMarkovMatrix P) {c : I → ℝ}
    (hc_nn : ∀ i, 0 ≤ c i) (hc : Summable c) :
    Summable (fun p : I × I ↦ P p.1 p.2 * c p.1) ∧
      ∑' p : I × I, P p.1 p.2 * c p.1 = ∑' i, c i := by
  have hs : Summable fun p : I × I ↦ P p.1 p.2 * c p.1 :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hP.nonneg p.1 p.2) (hc_nn p.1)).2
      ⟨fun i ↦ (hP.row_summable i).mul_right (c i), by
        rw [show (fun i ↦ ∑' j, P i j * c i) = c from funext fun i ↦ by
          rw [tsum_mul_right, hP.row_tsum i, one_mul]]; exact hc⟩
  exact ⟨hs, (hs.tsum_prod' fun i ↦ (hP.row_summable i).mul_right (c i)).trans
    (tsum_congr fun i ↦ by dsimp only; rw [tsum_mul_right, hP.row_tsum i, one_mul])⟩
private lemma dirichlet_form_markovOp (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (v : WeightedL2 hπ) (s : ℝ) :
    Summable (fun p : I × I ↦
        π p.1 * P p.1 p.2 * ‖phiEquiv hπ v p.1 + (s : ℂ) * phiEquiv hπ v p.2‖ ^ 2) ∧
      ∑' p : I × I,
        π p.1 * P p.1 p.2 * ‖phiEquiv hπ v p.1 + (s : ℂ) * phiEquiv hπ v p.2‖ ^ 2 =
      (1 + s ^ 2) * ‖v‖ ^ 2 + 2 * s * Complex.re ⟪v, markovOp hπ hP hrev v⟫_ℂ := by
  let g : I → ℂ := fun i ↦ v i / (π i : ℂ)
  have hg : ∀ i, phiEquiv hπ v i = g i := fun i ↦ phiEquiv_apply hπ v i; simp_rw [hg]
  have hc_eq : ∀ i, π i * ‖g i‖ ^ 2 = ‖v i‖ ^ 2 / π i := fun i ↦ by
    dsimp [g]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hπ i).le, div_pow, sq]
    field_simp [(hπ i).ne']
  obtain ⟨hs1_raw, hs1_tsum_raw⟩ := summable_prod_markov_left hP
    (fun i ↦ div_nonneg (sq_nonneg _) (hπ i).le) (WeightedL2.summable_norm_sq_div v)
  have hterm1 : ∀ p : I × I, π p.1 * P p.1 p.2 * ‖g p.1‖ ^ 2 = P p.1 p.2 * (‖v p.1‖ ^ 2 / π p.1) :=
    fun p ↦ by rw [mul_assoc, mul_comm (P p.1 p.2), ← mul_assoc, hc_eq p.1, mul_comm]
  have hs1 := hs1_raw.congr fun p ↦ (hterm1 p).symm
  have hs1_tsum : ∑' p : I × I, π p.1 * P p.1 p.2 * ‖g p.1‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [tsum_congr hterm1, hs1_tsum_raw, ← WeightedL2.norm_sq_eq_tsum v]
  have hrev_term : ∀ p : I × I,
      π p.1 * P p.1 p.2 * ‖g p.2‖ ^ 2 = π p.2 * P p.2 p.1 * ‖g p.2‖ ^ 2 := fun p ↦ by rw [hrev]
  have hs2 := hs1.prod_symm.congr fun p ↦ (hrev_term p).symm
  have hs2_tsum : ∑' p : I × I, π p.1 * P p.1 p.2 * ‖g p.2‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [tsum_congr hrev_term]; exact ((Equiv.prodComm I I).tsum_eq _).trans hs1_tsum
  have hs_cross_c :
      Summable fun p : I × I ↦ ((π p.1 * P p.1 p.2 : ℝ) : ℂ) * (conj (g p.1) * g p.2) := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨i, j⟩ ↦ ?_)
      ((hs1.add hs1.prod_symm).mul_left (1 / 2 : ℝ))).of_norm
    have hij := mul_nonneg (hπ i).le (hP.nonneg i j)
    have hji := mul_nonneg (hπ j).le (hP.nonneg j i)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hij, norm_mul, Complex.norm_conj]
    have hsq := sq_nonneg (Real.sqrt (π i * P i j) * ‖g i‖ - Real.sqrt (π j * P j i) * ‖g j‖)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hij, Real.sq_sqrt hji] at hsq
    calc π i * P i j * (‖g i‖ * ‖g j‖)
      _ = (Real.sqrt (π i * P i j) * ‖g i‖) * (Real.sqrt (π j * P j i) * ‖g j‖) := by
            nth_rw 1 [← Real.mul_self_sqrt hij, hrev i j]; ring
      _ ≤ (1 / 2 : ℝ) * (π i * P i j * ‖g i‖ ^ 2 + π j * P j i * ‖g j‖ ^ 2) := by linarith
      _ = _ := rfl
  have hrow_g : ∀ i, Summable fun j ↦ (P i j : ℂ) * g j := fun i ↦ by
    have hnorm : Summable fun j ↦ π i * P i j * ‖g j‖ := Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (hπ i).le (hP.nonneg i j)) (norm_nonneg _))
      (fun j ↦ by
        have hnn := mul_nonneg (hπ i).le (hP.nonneg i j); nlinarith [sq_nonneg (1 - ‖g j‖)])
      ((((hP.row_summable i).mul_left (π i)).add (hs2.prod_factor i)).mul_left (1 / 2 : ℝ))
    refine Summable.of_norm_bounded ((hnorm.mul_left (π i)⁻¹).congr fun j ↦ by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hπ i).ne', one_mul]) fun j ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.nonneg i j)]
  have hs_cross_c_tsum :
      ∑' p : I × I, ((π p.1 * P p.1 p.2 : ℝ) : ℂ) * (conj (g p.1) * g p.2) =
        ⟪v, markovOp hπ hP hrev v⟫_ℂ := calc
    _ = ∑' i, ∑' j, ((π i * P i j : ℝ) : ℂ) * (conj (g i) * g j) :=
          hs_cross_c.tsum_prod' (fun i ↦ hs_cross_c.prod_factor i)
    _ = ∑' i, conj (g i) * (∑' j, (P i j : ℂ) * g j) * (π i : ℂ) := tsum_congr fun i ↦ by
          rw [show (fun j ↦ ((π i * P i j : ℝ) : ℂ) * (conj (g i) * g j)) = fun j ↦
            (conj (g i) * (π i : ℂ)) * ((P i j : ℂ) * g j) from funext fun j ↦ by push_cast; ring,
            (hrow_g i).tsum_mul_left]; ring
    _ = ∑' i, conj (phiEquiv hπ v i) * phiEquiv hπ (markovOp hπ hP hrev v) i * (π i : ℂ) :=
          tsum_congr fun i ↦ by simp_rw [← hg]; rw [phiEquiv_markovOp]
    _ = ⟪v, markovOp hπ hP hrev v⟫_ℂ := by
          rw [← WeightedL2Old.inner_eq_tsum, (phiEquiv hπ).inner_map_map]
  have hs_cross := (Complex.reCLM.summable hs_cross_c).congr fun p ↦ Complex.re_ofReal_mul _ _
  have hterm : ∀ p : I × I, π p.1 * P p.1 p.2 * ‖g p.1 + (s : ℂ) * g p.2‖ ^ 2 =
      π p.1 * P p.1 p.2 * ‖g p.1‖ ^ 2 + s ^ 2 * (π p.1 * P p.1 p.2 * ‖g p.2‖ ^ 2) +
        2 * s * (π p.1 * P p.1 p.2 * Complex.re (conj (g p.1) * g p.2)) := fun ⟨i, j⟩ ↦ by
    have h := norm_add_sq (𝕜 := ℂ) (g i) ((s : ℂ) * g j)
    rw [RCLike.re_to_complex, show ⟪g i, (s : ℂ) * g j⟫_ℂ = (s : ℂ) * (conj (g i) * g j) from by
      rw [RCLike.inner_apply, starRingEnd_apply]; ring, Complex.re_ofReal_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
    rw [show ‖g i + (s : ℂ) * g j‖ ^ 2 =
      ‖g i‖ ^ 2 + s ^ 2 * ‖g j‖ ^ 2 + 2 * s * Complex.re (conj (g i) * g j) by linarith]; ring
  refine ⟨((hs1.add (hs2.mul_left (s ^ 2))).add (hs_cross.mul_left (2 * s))).congr
    fun p ↦ (hterm p).symm, ?_⟩
  rw [tsum_congr hterm, (hs1.add (hs2.mul_left (s ^ 2))).tsum_add (hs_cross.mul_left (2 * s)),
    hs1.tsum_add (hs2.mul_left (s ^ 2)), tsum_mul_left, tsum_mul_left, hs1_tsum, hs2_tsum,
    show ∑' p : I × I, π p.1 * P p.1 p.2 * Complex.re (conj (g p.1) * g p.2) =
      Complex.re ⟪v, markovOp hπ hP hrev v⟫_ℂ from by
        simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul, hs_cross_c_tsum] using
          (Complex.reCLM.map_tsum hs_cross_c).symm]; ring
private lemma eq_of_harmonic_of_isIrreducible (hP : IsMarkovMatrix P) (hirr : IsIrreducible P)
    {f : I → ℂ} (hstep : ∀ i j, 0 < P i j → f i = f j) (i j : I) : f i = f j := by
  have hpow : ∀ (n : ℕ) (x y : I), 0 < markovPow P n x y → f x = f y := fun n ↦ by
    classical
    induction n with
    | zero => intro x y hxy; by_cases h : x = y <;> simp_all [markovPow_zero]
    | succ n ih =>
      intro x y hxy; rw [markovPow_succ] at hxy
      obtain ⟨k, hk⟩ : ∃ k, 0 < markovPow P n x k * P k y := by
        by_contra hnone; push Not at hnone
        have hz : ∀ k, markovPow P n x k * P k y = 0 := fun k ↦
          le_antisymm (hnone k) (mul_nonneg (markovPow_nonneg hP n x k) (hP.nonneg k y))
        simp [hz] at hxy
      exact (ih x k ((mul_pos_iff.1 hk).elim (·.1) fun h ↦
        (absurd h.1 (markovPow_nonneg hP n x k).not_gt))).trans (hstep k y
          ((mul_pos_iff.1 hk).elim (·.2) fun h ↦ absurd h.2 (hP.nonneg k y).not_gt))
  obtain ⟨n, _, hn⟩ := hirr i j; exact hpow n i j hn
/-- Any eigenvector of `markovOp` with eigenvalue `μ ≠ 1` satisfies `dotOne hπ v = 0`. -/
theorem dotOne_eq_zero_of_mem_eigenspace_ne_one (hπ_one : HasSum π 1)
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) {μ : ℂ} (hμ : μ ≠ 1)
    {v : WeightedL2 hπ}
    (hv : v ∈ eigenspace (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) μ) :
    dotOne hπ v = 0 := by
  rw [← inner_piVec_eq_dotOne hπ hπ_one.summable v]
  exact inner_eq_zero_of_mem_eigenspace_ne (isSelfAdjoint_markovOp hπ hP hrev) hμ.symm
    (mem_eigenspace_iff.2 (by simpa using markovOp_piVec hπ hP hrev hπ_one.summable)) hv
theorem dotOne_eq_zero_of_hasEigenvector_ne_one (hπ_one : HasSum π 1)
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) {μ : ℂ} (hμ : μ ≠ 1)
    {v : WeightedL2 hπ}
    (hv : HasEigenvector (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) μ v) :
    dotOne hπ v = 0 := dotOne_eq_zero_of_mem_eigenspace_ne_one hπ hπ_one hP hrev hμ hv.1
/-- For an irreducible reversible Markov operator, the `1`-eigenspace is spanned by `piVec`. -/
theorem eigenspace_one_eq_span_piVec (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P) :
    eigenspace (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) 1 =
      ℂ ∙ piVec hπ hπ_one.summable := by
  refine le_antisymm (fun v hv ↦ ?_) (by
    rw [Submodule.span_singleton_le_iff_mem, mem_eigenspace_iff]
    simpa using markovOp_piVec hπ hP hrev hπ_one.summable)
  rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, one_smul] at hv
  have hdf := dirichlet_form_markovOp hπ hP hrev v (-1)
  have hre : Complex.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
  rw [show (1 + (-1 : ℝ) ^ 2) * ‖v‖ ^ 2 +
    2 * (-1 : ℝ) * Complex.re ⟪v, markovOp hπ hP hrev v⟫_ℂ = 0 by rw [hv, hre]; ring] at hdf
  have hnn : ∀ q : I × I, 0 ≤ π q.1 * P q.1 q.2 *
      ‖phiEquiv hπ v q.1 + ((-1 : ℝ) : ℂ) * phiEquiv hπ v q.2‖ ^ 2 := fun q ↦
    mul_nonneg (mul_nonneg (hπ q.1).le (hP.nonneg q.1 q.2)) (sq_nonneg _)
  have hstep : ∀ i j, 0 < P i j → phiEquiv hπ v i = phiEquiv hπ v j := fun i j hij ↦ by
    rcases mul_eq_zero.1 (le_antisymm ((hdf.1.le_tsum (i, j) fun q _ ↦ hnn q).trans_eq hdf.2)
        (hnn (i, j))) with h0 | h0
    · exact absurd h0 (mul_pos (hπ i) hij).ne'
    · rw [sq_eq_zero_iff, norm_eq_zero, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [show v = 0 from WeightedL2.ext_apply fun i ↦ (hI.false i).elim]; exact Submodule.zero_mem _
  · let c : ℂ := phiEquiv hπ v i₀
    rw [show v = c • piVec hπ hπ_one.summable from WeightedL2.ext_apply fun i ↦ by
      have hi := eq_of_harmonic_of_isIrreducible hP hirr hstep i i₀
      rw [phiEquiv_apply] at hi; rw [WeightedL2.smul_apply, piVec_apply]
      change v i = phiEquiv hπ v i₀ * (π i : ℂ); rw [← hi]
      field_simp [Complex.ofReal_ne_zero.2 (hπ i).ne']]
    exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
/-- Under general aperiodicity (`IsAperiodic P`), `-1` is not an eigenvalue of `markovOp`. -/
theorem not_hasEigenvalue_neg_one (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (haper : IsAperiodic P) :
    ¬ HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (-1) := by
  intro hev; obtain ⟨v, hv_mem, hv_ne⟩ := hev.exists_hasEigenvector
  rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, neg_one_smul] at hv_mem
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, v i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hv_ne (WeightedL2.ext_apply fun i ↦ by rw [h i, WeightedL2.zero_apply])
  obtain ⟨n, hn_pos, hn_pow, hn_ndvd⟩ :
      ∃ n : ℕ, 0 < n ∧ 0 < markovPow P n i₀ i₀ ∧ ¬ (2 ∣ n) := by
    by_contra h; push Not at h; exact absurd (haper i₀ 2 h) (by decide)
  have hpow_eig : (markovOp hπ hP hrev ^ n) v = -v := by
    have hpow : ∀ m : ℕ, (markovOp hπ hP hrev ^ m) v = ((-1 : ℂ) ^ m) • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']; change markovOp hπ hP hrev ((markovOp hπ hP hrev ^ m) v) = _
        rw [ih, map_smul, hv_mem, smul_neg, ← neg_smul, pow_succ, mul_neg_one]
    have hodd : Odd n := Nat.not_even_iff_odd.1 fun he ↦ hn_ndvd (even_iff_two_dvd.1 he)
    rw [hpow n, hodd.neg_one_pow, neg_one_smul]
  let hPn := markovPow_isMarkovMatrix hP n
  let hrev_n := markovPow_isReversible hP hrev n
  have hpow_op : markovOp hπ hPn hrev_n v = -v := by
    rw [← hpow_eig]
    exact WeightedL2.ext_apply fun j ↦ by
      rw [markovOp_apply hπ hPn hrev_n, markovOp_pow_apply hπ hP hrev]
  have hdf := dirichlet_form_markovOp hπ hPn hrev_n v 1
  have hre : Complex.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
  rw [show (1 + (1 : ℝ) ^ 2) * ‖v‖ ^ 2 +
    2 * (1 : ℝ) * Complex.re ⟪v, markovOp hπ hPn hrev_n v⟫_ℂ = 0 by
      rw [hpow_op, inner_neg_right, Complex.neg_re, hre]; ring] at hdf
  have hnn : ∀ q : I × I, 0 ≤ π q.1 * markovPow P n q.1 q.2 *
      ‖phiEquiv hπ v q.1 + (1 : ℂ) * phiEquiv hπ v q.2‖ ^ 2 := fun q ↦
    mul_nonneg (mul_nonneg (hπ q.1).le (hPn.nonneg q.1 q.2)) (sq_nonneg _)
  apply hi₀
  rcases mul_eq_zero.1 (le_antisymm ((hdf.1.le_tsum (i₀, i₀) fun q _ ↦ hnn q).trans_eq hdf.2)
      (hnn (i₀, i₀))) with h0 | h0
  · exact absurd h0 (mul_pos (hπ i₀) hn_pow).ne'
  · rw [Complex.ofReal_one, one_mul, sq_eq_zero_iff, norm_eq_zero, ← two_smul ℂ,
      smul_eq_zero, or_iff_right two_ne_zero, phiEquiv_apply, div_eq_zero_iff] at h0
    exact h0.resolve_right (Complex.ofReal_ne_zero.2 (hπ i₀).ne')
/-- The orthogonal projection onto the `1`-eigenspace is `μ ↦ (dotOne hπ μ) • piVec`. -/
theorem proj_eigenspace_one_eq (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P) (μ : WeightedL2 hπ) :
    (eigenspace (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) 1).starProjection μ =
      dotOne hπ μ • piVec hπ hπ_one.summable := by
  have hsp := eigenspace_one_eq_span_piVec hπ hπ_one hP hrev hirr
  rw [Submodule.eq_starProjection_of_mem_orthogonal
    (by rw [hsp]; exact Submodule.starProjection_apply_mem _ μ)
    (by rw [hsp]; exact Submodule.sub_starProjection_mem_orthogonal μ),
    Submodule.starProjection_unit_singleton ℂ (piVec_norm_eq_one hπ hπ_one),
    inner_piVec_eq_dotOne]
end DirichletAndEigenvalues
section GeneralTailBound
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
private lemma pow_apply_of_mem_eigenspace (T : X →L[ℂ] X) {μ : ℂ} {v : X}
    (hv : v ∈ eigenspace (T : Module.End ℂ X) μ) (n : ℕ) : (T ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hTv : T v = μ • v := mem_eigenspace_iff.1 hv
    rw [pow_succ']; change T ((T ^ n) v) = _; rw [ih, map_smul, hTv, smul_smul, mul_comm, pow_succ']
variable [CompleteSpace X]
private lemma starProjection_eigenspace_sum_mem_orthogonal {T : X →L[ℂ] X} (hT : IsSelfAdjoint T)
    (S : Finset ℝ) (x : X) {lam : ℝ} (hlam : lam ∈ S) :
    x - ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x ∈
      (eigenspace (T : Module.End ℂ X) (lam : ℂ))ᗮ := by
  rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, map_sum, Finset.sum_eq_single lam]
  · simp [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)]
  · intro μ _ hμ
    simpa [ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe
      (hT.isSymmetric.orthogonalFamily_eigenspaces.isOrtho
        (Complex.ofReal_injective.ne hμ.symm)).starProjection_comp_starProjection) x
  · intro hnot; exact absurd hlam hnot
private lemma sum_starProjection_eigenspace_norm_sq {T : X →L[ℂ] X} (hT : IsSelfAdjoint T)
    (S : Finset ℝ) (x : X) :
    ‖∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2 =
      ∑ μ ∈ S, ‖(eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hinner : ⟪(eigenspace (T : Module.End ℂ X) (a : ℂ)).starProjection x,
        ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun μ hμ ↦ inner_eq_zero_of_mem_eigenspace_ne hT
        (Complex.ofReal_injective.ne (ne_of_mem_of_not_mem hμ ha).symm)
        (Submodule.starProjection_apply_mem _ x) (Submodule.starProjection_apply_mem _ x)
    have h := norm_add_sq (𝕜 := ℂ) ((eigenspace (T : Module.End ℂ X) (a : ℂ)).starProjection x)
      (∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x)
    rw [hinner, map_zero, mul_zero, add_zero] at h; exact h
theorem norm_sq_sub_sum_starProjection_eigenspace {T : X →L[ℂ] X} (hT : IsSelfAdjoint T)
    (S : Finset ℝ) (x : X) :
    ‖x - ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ μ ∈ S, ‖(eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2 := by
  let P_S : X := ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x
  have hinner : ⟪P_S, x - P_S⟫_ℂ = 0 := by
    dsimp [P_S]; rw [sum_inner]; exact Finset.sum_eq_zero fun μ hμ ↦
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ x)
        (starProjection_eigenspace_sum_mem_orthogonal hT S x hμ)
  have hpyth := norm_add_sq (𝕜 := ℂ) P_S (x - P_S)
  rw [hinner, map_zero, mul_zero, add_zero, add_sub_cancel,
    sum_starProjection_eigenspace_norm_sq hT S x] at hpyth; linarith
theorem sum_norm_sq_starProjection_eigenspace_le {T : X →L[ℂ] X} (hT : IsSelfAdjoint T)
    (S : Finset ℝ) (x : X) :
    ∑ μ ∈ S, ‖(eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith [norm_sq_sub_sum_starProjection_eigenspace hT S x,
    sq_nonneg ‖x - ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖]
theorem pow_sub_sum_starProjection_eigenspace (T : X →L[ℂ] X) (S : Finset ℝ) (x : X) (n : ℕ) :
    (T ^ n) x -
        ∑ μ ∈ S, (μ : ℂ) ^ n • (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x =
      (T ^ n) (x - ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x) := by
  rw [map_sub, map_sum]; congr 1
  exact Finset.sum_congr rfl fun μ _ ↦
    (pow_apply_of_mem_eigenspace T (Submodule.starProjection_apply_mem _ x) n).symm
/-- Spectral remainder norm bound for any compact self-adjoint operator on a Hilbert space. -/
theorem norm_pow_sub_sum_starProjection_eigenspace_le {T : X →L[ℂ] X} (hT : IsSelfAdjoint T)
    (hc : IsCompactOperator T) (S : Finset ℝ) {r : ℝ}
    (hbound : ∀ ν : ℝ, HasEigenvalue (T : Module.End ℂ X) (ν : ℂ) → ν ∉ S → |ν| ≤ r)
    (x : X) (n : ℕ) :
    ‖(T ^ n) x -
        ∑ μ ∈ S, (μ : ℂ) ^ n • (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ≤
      Real.sqrt (‖x‖ ^ 2 -
        ∑ μ ∈ S, ‖(eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2) * r ^ n := by
  rw [pow_sub_sum_starProjection_eigenspace]
  let Q_S : X := x - ∑ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x
  rw [show Real.sqrt (‖x‖ ^ 2 - ∑ μ ∈ S,
      ‖(eigenspace (T : Module.End ℂ X) (μ : ℂ)).starProjection x‖ ^ 2) = ‖Q_S‖ by
    rw [← norm_sq_sub_sum_starProjection_eigenspace hT S x, Real.sqrt_sq (norm_nonneg _)]]
  let W : Submodule ℂ X := ⨅ μ ∈ S, (eigenspace (T : Module.End ℂ X) (μ : ℂ))ᗮ
  have hQ_mem : Q_S ∈ W := by
    simp only [W, Submodule.mem_iInf]
    exact fun μ hμ ↦ starProjection_eigenspace_sum_mem_orthogonal hT S x hμ
  have hW_closed : IsClosed (W : Set X) := by
    simp only [W, Submodule.coe_iInf]; exact isClosed_iInter fun μ ↦
      isClosed_iInter fun _ ↦ (eigenspace (T : Module.End ℂ X) (μ : ℂ)).isClosed_orthogonal
  have hW_inv : ∀ y ∈ W, T y ∈ W := fun y hy ↦ by
    simp only [W, Submodule.mem_iInf] at hy ⊢
    exact fun μ hμ ↦ hT.isSymmetric.invariant_orthogonalComplement_eigenspace (μ : ℂ) y (hy μ hμ)
  let T_W : W →L[ℂ] W := T.restrict hW_inv
  have hpow_W : ∀ (m : ℕ) (y : W), ((T_W ^ m) y : X) = (T ^ m) (y : X) := fun m ↦ by
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y; rw [pow_succ', pow_succ']; change T ↑((T_W ^ m) y) = T ((T ^ m) ↑y); rw [ih y]
  rw [show ‖(T ^ n) Q_S‖ = ‖(T_W ^ n) ⟨Q_S, hQ_mem⟩‖ from by
    rw [← hpow_W n ⟨Q_S, hQ_mem⟩]; rfl]
  rcases subsingleton_or_nontrivial W with _ | _
  · have hq0 : (⟨Q_S, hQ_mem⟩ : W) = 0 := Subsingleton.elim _ _
    rw [hq0, map_zero, norm_zero, show ‖Q_S‖ = ‖(⟨Q_S, hQ_mem⟩ : W)‖ from rfl, hq0, norm_zero,
      zero_mul]
  · have : CompleteSpace W := hW_closed.completeSpace_coe
    have hsym : (T_W : W →ₗ[ℂ] W).IsSymmetric := hT.isSymmetric.restrict_invariant hW_inv
    have hT_W := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsym
    have hnorm_W : ‖T_W‖ ≤ r := by
      have h_mem_spec : ∀ σ : ℝ, HasEigenvalue (T_W : Module.End ℂ W) (σ : ℂ) → |σ| ≤ r := by
        intro σ hσ; obtain ⟨y, hy_mem, hy_ne⟩ := hσ.exists_hasEigenvector
        have hy_eig : T (y : X) = (σ : ℂ) • (y : X) :=
          congrArg Subtype.val (mem_eigenspace_iff.1 hy_mem)
        have hy_X_ne : (y : X) ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
        exact hbound σ (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hy_eig, hy_X_ne⟩)
          fun hmem ↦ hy_X_ne (by
            have h1 : (y : X) ∈ eigenspace (T : Module.End ℂ X) (σ : ℂ) :=
              mem_eigenspace_iff.2 hy_eig
            have h2 : (y : X) ∈ (eigenspace (T : Module.End ℂ X) (σ : ℂ))ᗮ := by
              have hyW := y.2; simp only [W, Submodule.mem_iInf] at hyW; exact hyW σ hmem
            have h0 : (y : X) ∈ (⊥ : Submodule ℂ X) :=
              Submodule.inf_orthogonal_eq_bot (eigenspace (T : Module.End ℂ X) (σ : ℂ)) ▸ ⟨h1, h2⟩
            exact h0)
      rcases norm_or_neg_norm_hasEigenvalue hT_W (hc.restrict' hW_inv) with hpos | hneg
      · simpa [abs_of_nonneg (norm_nonneg T_W)] using h_mem_spec ‖T_W‖ hpos
      · simpa [abs_neg, abs_of_nonneg (norm_nonneg T_W)] using
          h_mem_spec (-‖T_W‖) (by simpa only [Complex.ofReal_neg] using hneg)
    calc ‖(T_W ^ n) ⟨Q_S, hQ_mem⟩‖ ≤ ‖T_W ^ n‖ * ‖Q_S‖ := (T_W ^ n).le_opNorm _
      _ ≤ ‖T_W‖ ^ n * ‖Q_S‖ := by
        gcongr; cases n with | zero => simp [pow_zero] | succ m => exact norm_pow_le' T_W m.succ_pos
      _ ≤ r ^ n * ‖Q_S‖ := by gcongr
      _ = ‖Q_S‖ * r ^ n := mul_comm _ _
end GeneralTailBound
section MarkovConvergence
variable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) {P : I → I → ℝ}
private lemma tvNorm_smul_weightedL2 (c : ℂ) (μ : WeightedL2 hπ) :
    tvNorm (c • μ) = ‖c‖ * tvNorm μ := by
  rw [show (⇑(c • μ) : I → ℂ) = fun i ↦ c * μ i from funext (WeightedL2.smul_apply c μ)]
  exact tvNorm_smul c (⇑μ)
private lemma abs_tvNorm_sub_le_tvNorm_sub_weightedL2 (hπ_sum : Summable π)
    (μ ν : WeightedL2 hπ) : |tvNorm μ - tvNorm ν| ≤ tvNorm (μ - ν) := by
  simpa only [show (⇑(μ - ν) : I → ℂ) = ⇑μ - ⇑ν from funext (WeightedL2.sub_apply μ ν)] using
    abs_tvNorm_sub_le_tvNorm_sub (summable_norm_of_weightedL2 hπ_sum μ)
      (summable_norm_of_weightedL2 hπ_sum ν)
/-- **Main spectral convergence theorem (`thm:main_thm_spec`) in `ℓ²(π)` norm**. -/
theorem norm_pow_sub_sum_proj_le (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P)
    (hc : IsCompactOperator (markovOp hπ hP hrev))
    {k : ℕ} (s : Fin (k + 1) → ℝ) (hs_inj : Function.Injective s) (hs0 : s 0 = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ ν : ℝ,
      HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (ν : ℂ) →
      ν ∉ Set.range s → |ν| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let proj := fun c : ℂ ↦ (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) c).starProjection
    ‖(P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ‖ ≤
        Real.sqrt (‖μ‖ ^ 2 - ∑ j : Fin (k + 1), ‖proj (s j : ℂ) μ‖ ^ 2) * r ^ n ∧
      ‖(P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ‖ ≤
        Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n ∧
      ‖(P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ‖ ≤ ‖μ‖ * r ^ n := by
  intro P_op proj; let S : Finset ℝ := Finset.univ.image s
  have hgen := norm_pow_sub_sum_starProjection_eigenspace_le (isSelfAdjoint_markovOp hπ hP hrev) hc
    S (fun ν hν hnot ↦ hbound ν hν (by simpa [S] using hnot)) μ n
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hs_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hs_inj h)] at hgen
  have hdot_le_sum : ‖dotOne hπ μ‖ ^ 2 ≤ ∑ j : Fin (k + 1), ‖proj (s j : ℂ) μ‖ ^ 2 := by
    rw [← show ‖proj (s 0 : ℂ) μ‖ = ‖dotOne hπ μ‖ by
      rw [show proj (s 0 : ℂ) μ = dotOne hπ μ • piVec hπ hπ_one.summable from by
        rw [hs0, Complex.ofReal_one]; exact proj_eigenspace_one_eq hπ hπ_one hP hrev hirr μ,
        norm_smul, piVec_norm_eq_one hπ hπ_one, mul_one]]
    exact Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ ‖proj (s j : ℂ) μ‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hsqrt1 := Real.sqrt_le_sqrt (sub_le_sub_left hdot_le_sum (‖μ‖ ^ 2))
  have hsqrt2 : Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) ≤ ‖μ‖ := by
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg μ)]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
  exact ⟨hgen, hgen.trans (mul_le_mul_of_nonneg_right hsqrt1 (pow_nonneg hr n)),
    hgen.trans (mul_le_mul_of_nonneg_right (hsqrt1.trans hsqrt2) (pow_nonneg hr n))⟩
/-- **Main spectral convergence theorem (`thm:main_thm_spec`) in modified total variation norm**. -/
theorem tvNorm_pow_sub_sum_proj_le (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P)
    (hc : IsCompactOperator (markovOp hπ hP hrev))
    {k : ℕ} (s : Fin (k + 1) → ℝ) (hs_inj : Function.Injective s) (hs0 : s 0 = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ ν : ℝ,
      HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (ν : ℂ) →
      ν ∉ Set.range s → |ν| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let proj := fun c : ℂ ↦ (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) c).starProjection
    tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        Real.sqrt (‖μ‖ ^ 2 - ∑ j : Fin (k + 1), ‖proj (s j : ℂ) μ‖ ^ 2) * r ^ n ∧
      tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n ∧
      tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        ‖μ‖ * r ^ n := by
  intro P_op proj
  have htv := tvNorm_le_norm hπ_one
    ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ)
  have hb := norm_pow_sub_sum_proj_le hπ hπ_one hP hrev hirr hc s hs_inj hs0 hr hbound μ n
  exact ⟨htv.trans hb.1, htv.trans hb.2.1, htv.trans hb.2.2⟩
private lemma abs_tvNorm_pow_sub_pi_aux (hπ_sum : Summable π)
    {a b c : WeightedL2 hπ} {lam : ℝ} {n : ℕ} {B : ℝ}
    (h : tvNorm (a - (lam : ℂ) ^ n • b) ≤ B) (hc : b = c) :
    |tvNorm a - tvNorm c * |lam| ^ n| ≤ B := by
  subst hc
  have htri := abs_tvNorm_sub_le_tvNorm_sub_weightedL2 hπ hπ_sum a ((lam : ℂ) ^ n • b)
  rw [tvNorm_smul_weightedL2, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm] at htri
  exact htri.trans h
/-- Leading-eigenvalue total variation asymptotic (`|λ₁| > |λ₂|` regime). -/
theorem abs_tvNorm_pow_sub_pi_sub_proj_le (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P)
    (hc : IsCompactOperator (markovOp hπ hP hrev))
    {lam₁ r : ℝ} (h1 : lam₁ ≠ 1) (hr : 0 ≤ r)
    (hbound : ∀ ν : ℝ,
      HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (ν : ℂ) →
      ν ≠ 1 → ν ≠ lam₁ → |ν| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let μ₀ := dotOne hπ μ • piVec hπ hπ_one.summable
    let μ₁ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₁ : ℂ)).starProjection μ
    |tvNorm ((P_op ^ n) μ - μ₀) - tvNorm μ₁ * |lam₁| ^ n| ≤
      Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n := by
  intro P_op μ₀ μ₁; let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else lam₁
  have htv := (tvNorm_pow_sub_sum_proj_le hπ hπ_one hP hrev hirr hc s
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [s]) rfl hr
    (fun ν hν hnot ↦ hbound ν hν (fun h ↦ hnot ⟨0, by simp [s, h]⟩)
      (fun h ↦ hnot ⟨1, by simp [s, h]⟩)) μ n).2.1
  rw [show ∑ j : Fin 2, (s j : ℂ) ^ n •
      (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (s j : ℂ)).starProjection μ =
      μ₀ + (lam₁ : ℂ) ^ n • μ₁ from by
    rw [Fin.sum_univ_two]; simp only [s, ↓reduceIte, Fin.one_eq_zero_iff, Complex.ofReal_one,
      one_pow, one_smul]; congr 1; exact proj_eigenspace_one_eq hπ hπ_one hP hrev hirr μ,
    ← sub_sub] at htv
  exact abs_tvNorm_pow_sub_pi_aux hπ hπ_one.summable htv rfl
/-- Paired-eigenvalue total variation asymptotic (`|λ₁| = |λ₂|` with `λ₂ = -λ₁`). -/
theorem abs_tvNorm_pow_sub_pi_sub_pair_proj_le (hπ_one : HasSum π 1) (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (hirr : IsIrreducible P)
    (hc : IsCompactOperator (markovOp hπ hP hrev))
    {lam₁ lam₂ r : ℝ} (h1 : lam₁ ≠ 1) (h2 : lam₂ ≠ 1) (h12 : lam₁ ≠ lam₂)
    (hneg : lam₂ = -lam₁) (hr : 0 ≤ r)
    (hbound : ∀ ν : ℝ,
      HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (ν : ℂ) →
      ν ≠ 1 → ν ≠ lam₁ → ν ≠ lam₂ → |ν| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let μ₀ := dotOne hπ μ • piVec hπ hπ_one.summable
    let μ₁ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₁ : ℂ)).starProjection μ
    let μ₂ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₂ : ℂ)).starProjection μ
    |tvNorm ((P_op ^ n) μ - μ₀) - tvNorm (μ₁ + (-1 : ℂ) ^ n • μ₂) * |lam₁| ^ n| ≤
      Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n := by
  intro P_op μ₀ μ₁ μ₂
  let s : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then lam₁ else lam₂
  have htv := (tvNorm_pow_sub_sum_proj_le hπ hπ_one hP hrev hirr hc s
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [s, h1.symm]) rfl hr
    (fun ν hν hnot ↦ hbound ν hν (fun h ↦ hnot ⟨0, by simp [s, h]⟩)
      (fun h ↦ hnot ⟨1, by simp [s, h]⟩) (fun h ↦ hnot ⟨2, by simp [s, h]⟩)) μ n).2.1
  rw [show ∑ j : Fin 3, (s j : ℂ) ^ n •
      (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (s j : ℂ)).starProjection μ =
      μ₀ + (lam₁ : ℂ) ^ n • (μ₁ + (-1 : ℂ) ^ n • μ₂) from by
    rw [Fin.sum_univ_three]
    simp only [s, ↓reduceIte, Fin.isValue, Fin.reduceEq, Complex.ofReal_one, one_pow, one_smul]
    have hlam2 : (lam₂ : ℂ) ^ n = (lam₁ : ℂ) ^ n * (-1 : ℂ) ^ n := by
      rw [hneg, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow, mul_comm]
    rw [proj_eigenspace_one_eq hπ hπ_one hP hrev hirr μ, hlam2, smul_add, smul_smul, add_assoc],
    ← sub_sub] at htv
  exact abs_tvNorm_pow_sub_pi_aux hπ hπ_one.summable htv rfl
end MarkovConvergence
section HilbertBasisInterface
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
/-- For a self-adjoint operator diagonalized by `b`, eigenvalues are precisely `Set.range ν`. -/
theorem hasEigenvalue_iff_mem_range_of_hilbertBasis {ι : Type*} {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ X) {ν : ι → ℂ}
    (hb : ∀ i, T (b i) = ν i • b i) {μ : ℂ} :
    HasEigenvalue (T : Module.End ℂ X) μ ↔ μ ∈ Set.range ν := by
  refine ⟨fun hμ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hasEigenvalue_of_hasEigenvector
    ⟨mem_eigenspace_iff.2 (hb i), b.orthonormal.ne_zero i⟩⟩
  obtain ⟨x, hx_mem, hx_ne⟩ := hμ.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫_ℂ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hx_ne (b.repr.injective (lp.ext (funext fun i ↦ by simp [b.repr_apply_apply, hnone i])))
  have hnu_re := hT.isSymmetric.conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (hb i), b.orthonormal.ne_zero i⟩)
  have hx_apply : T x = μ • x := mem_eigenspace_iff.1 hx_mem
  have h1 : μ * ⟪b i, x⟫_ℂ = ν i * ⟪b i, x⟫_ℂ := calc
    μ * ⟪b i, x⟫_ℂ = ⟪b i, μ • x⟫_ℂ := (inner_smul_right _ _ _).symm
    _ = ⟪b i, T x⟫_ℂ := by rw [hx_apply]
    _ = ⟪T (b i), x⟫_ℂ := (hT.isSymmetric (b i) x).symm
    _ = ν i * ⟪b i, x⟫_ℂ := by rw [hb i, inner_smul_left, hnu_re]
  exact ⟨i, (mul_right_cancel₀ hi h1).symm⟩
/-- If an eigenvalue `μ` appears at a unique basis index `i₀`, the eigenspace is `ℂ ∙ b i₀`. -/
theorem eigenspace_eq_span_of_hilbertBasis_unique {ι : Type*} {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ X) {ν : ι → ℂ}
    (hb : ∀ i, T (b i) = ν i • b i) {μ : ℂ} {i₀ : ι} (huniq : ∀ i, ν i = μ ↔ i = i₀) :
    eigenspace (T : Module.End ℂ X) μ = ℂ ∙ b i₀ := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (by
    rw [Submodule.span_singleton_le_iff_mem, mem_eigenspace_iff]
    change T (b i₀) = μ • b i₀; rw [hb i₀, (huniq i₀).2 rfl])
  have hzero : ∀ i ≠ i₀, ⟪b i, x⟫_ℂ = 0 := fun i hi ↦
    inner_eq_zero_of_mem_eigenspace_ne hT (fun h ↦ hi ((huniq i).1 h))
      (mem_eigenspace_iff.2 (hb i)) hx
  rw [show x = ⟪b i₀, x⟫_ℂ • b i₀ from by
    conv_lhs => rw [← (by simpa only [b.repr_apply_apply] using b.hasSum_repr x :
      HasSum (fun i : ι ↦ ⟪b i, x⟫_ℂ • b i) x).tsum_eq]
    exact tsum_eq_single i₀ fun i hi ↦ by rw [hzero i hi, zero_smul]]
  exact Submodule.mem_span_singleton.2 ⟨⟪b i₀, x⟫_ℂ, rfl⟩
theorem starProjection_eigenspace_eq_smul_of_span {T : X →L[ℂ] X} {μ : ℂ} {w : X}
    (hspan : eigenspace (T : Module.End ℂ X) μ = ℂ ∙ w) (x : X) :
    (eigenspace (T : Module.End ℂ X) μ).starProjection x =
      (⟪w, x⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ)) • w := by
  rw [Submodule.eq_starProjection_of_mem_orthogonal
    (by rw [hspan]; exact Submodule.starProjection_apply_mem (ℂ ∙ w) x)
    (by rw [hspan]; exact Submodule.sub_starProjection_mem_orthogonal x),
    Submodule.starProjection_singleton]; norm_cast
theorem eigenspace_eq_span_of_mem_unique {ι : Type*} {T : X →L[ℂ] X}
    (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ X) {ν : ι → ℂ}
    (hb : ∀ i, T (b i) = ν i • b i) {μ : ℂ} {i₀ : ι} (huniq : ∀ i, ν i = μ ↔ i = i₀)
    {w : X} (hw_mem : w ∈ eigenspace (T : Module.End ℂ X) μ) (hw_ne : w ≠ 0) :
    eigenspace (T : Module.End ℂ X) μ = ℂ ∙ w := by
  rw [eigenspace_eq_span_of_hilbertBasis_unique hT b hb huniq] at hw_mem ⊢
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw_mem
  have hc0 : c ≠ 0 := fun h ↦ hw_ne (by rw [← hc, h, zero_smul])
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_span_singleton.2 ⟨c⁻¹, by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · rw [← hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
section MarkovHilbertBasis
variable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) {P : I → I → ℝ}
private lemma isCompactOperator_markovOp_of_hilbertBasis (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) {ι : Type*} (b : HilbertBasis ι ℂ (WeightedL2 hπ))
    {ν : ι → ℝ} (hb : ∀ i, markovOp hπ hP hrev (b i) = (ν i : ℂ) • b i)
    (hhs : Summable fun i ↦ ν i ^ 2) : IsCompactOperator (markovOp hπ hP hrev) :=
  isCompactOperator_of_isHilbertSchmidt
    (isHilbertSchmidtOp_of_eigenvectors b hb (by simpa [Complex.norm_real] using hhs))
private lemma hasEigenvalue_ofReal_elim {ι : Type*} (hP : IsMarkovMatrix P)
    (hrev : IsReversible P π) (b : HilbertBasis ι ℂ (WeightedL2 hπ)) {ν : ι → ℝ}
    (hb : ∀ i, markovOp hπ hP hrev (b i) = (ν i : ℂ) • b i) {lam : ℝ}
    (hlam : HasEigenvalue (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ)) (lam : ℂ)) :
    ∃ i, ν i = lam := by
  rw [hasEigenvalue_iff_mem_range_of_hilbertBasis (isSelfAdjoint_markovOp hπ hP hrev) b hb]
    at hlam
  obtain ⟨i, hi⟩ := hlam; exact ⟨i, Complex.ofReal_injective hi⟩
/-- One-call spectral convergence theorem from a Hilbert basis of eigenvectors. -/
theorem tvNorm_pow_sub_sum_proj_le_of_hilbertBasis (hπ_one : HasSum π 1)
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (hirr : IsIrreducible P)
    {ι : Type*} (b : HilbertBasis ι ℂ (WeightedL2 hπ)) {ν : ι → ℝ}
    (hb : ∀ i, markovOp hπ hP hrev (b i) = (ν i : ℂ) • b i) (hhs : Summable fun i ↦ ν i ^ 2)
    {k : ℕ} (s : Fin (k + 1) → ℝ) (hs_inj : Function.Injective s) (hs0 : s 0 = 1)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ i : ι, ν i ∉ Set.range s → |ν i| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let proj := fun c : ℂ ↦ (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) c).starProjection
    tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        Real.sqrt (‖μ‖ ^ 2 - ∑ j : Fin (k + 1), ‖proj (s j : ℂ) μ‖ ^ 2) * r ^ n ∧
      tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n ∧
      tvNorm ((P_op ^ n) μ - ∑ j : Fin (k + 1), (s j : ℂ) ^ n • proj (s j : ℂ) μ) ≤
        ‖μ‖ * r ^ n :=
  tvNorm_pow_sub_sum_proj_le hπ hπ_one hP hrev hirr
    (isCompactOperator_markovOp_of_hilbertBasis hπ hP hrev b hb hhs) s hs_inj hs0 hr
    (fun _lam hlam hnot ↦ let ⟨i, hi⟩ := hasEigenvalue_ofReal_elim hπ hP hrev b hb hlam
      hi ▸ hbound i (hi.symm ▸ hnot)) μ n
/-- One-call leading-eigenvalue asymptotic (`|λ₁| > |λ₂|` regime) from a Hilbert basis. -/
theorem abs_tvNorm_pow_sub_pi_sub_proj_le_of_hilbertBasis (hπ_one : HasSum π 1)
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (hirr : IsIrreducible P)
    {ι : Type*} (b : HilbertBasis ι ℂ (WeightedL2 hπ)) {ν : ι → ℝ}
    (hb : ∀ i, markovOp hπ hP hrev (b i) = (ν i : ℂ) • b i) (hhs : Summable fun i ↦ ν i ^ 2)
    {lam₁ r : ℝ} (h1 : lam₁ ≠ 1) (hr : 0 ≤ r)
    (hbound : ∀ i : ι, ν i ≠ 1 → ν i ≠ lam₁ → |ν i| ≤ r) (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let μ₀ := dotOne hπ μ • piVec hπ hπ_one.summable
    let μ₁ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₁ : ℂ)).starProjection μ
    |tvNorm ((P_op ^ n) μ - μ₀) - tvNorm μ₁ * |lam₁| ^ n| ≤
      Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n :=
  abs_tvNorm_pow_sub_pi_sub_proj_le hπ hπ_one hP hrev hirr
    (isCompactOperator_markovOp_of_hilbertBasis hπ hP hrev b hb hhs) h1 hr
    (fun _lam hlam h1' h2' ↦ let ⟨i, hi⟩ := hasEigenvalue_ofReal_elim hπ hP hrev b hb hlam
      hi ▸ hbound i (hi.symm ▸ h1') (hi.symm ▸ h2')) μ n
/-- One-call paired-eigenvalue asymptotic (`|λ₁| = |λ₂|` with `λ₂ = -λ₁`) from a Hilbert basis. -/
theorem abs_tvNorm_pow_sub_pi_sub_pair_proj_le_of_hilbertBasis (hπ_one : HasSum π 1)
    (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (hirr : IsIrreducible P)
    {ι : Type*} (b : HilbertBasis ι ℂ (WeightedL2 hπ)) {ν : ι → ℝ}
    (hb : ∀ i, markovOp hπ hP hrev (b i) = (ν i : ℂ) • b i) (hhs : Summable fun i ↦ ν i ^ 2)
    {lam₁ lam₂ r : ℝ} (h1 : lam₁ ≠ 1) (h2 : lam₂ ≠ 1) (h12 : lam₁ ≠ lam₂)
    (hneg : lam₂ = -lam₁) (hr : 0 ≤ r)
    (hbound : ∀ i : ι, ν i ≠ 1 → ν i ≠ lam₁ → ν i ≠ lam₂ → |ν i| ≤ r)
    (μ : WeightedL2 hπ) (n : ℕ) :
    let P_op := markovOp hπ hP hrev
    let μ₀ := dotOne hπ μ • piVec hπ hπ_one.summable
    let μ₁ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₁ : ℂ)).starProjection μ
    let μ₂ := (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) (lam₂ : ℂ)).starProjection μ
    |tvNorm ((P_op ^ n) μ - μ₀) - tvNorm (μ₁ + (-1 : ℂ) ^ n • μ₂) * |lam₁| ^ n| ≤
      Real.sqrt (‖μ‖ ^ 2 - ‖dotOne hπ μ‖ ^ 2) * r ^ n :=
  abs_tvNorm_pow_sub_pi_sub_pair_proj_le hπ hπ_one hP hrev hirr
    (isCompactOperator_markovOp_of_hilbertBasis hπ hP hrev b hb hhs) h1 h2 h12 hneg hr
    (fun _lam hlam h1' h2' h3' ↦ let ⟨i, hi⟩ := hasEigenvalue_ofReal_elim hπ hP hrev b hb hlam
      hi ▸ hbound i (hi.symm ▸ h1') (hi.symm ▸ h2') (hi.symm ▸ h3')) μ n
end MarkovHilbertBasis
end HilbertBasisInterface
end MarkovSpectral
/-! ### Section 5: Counterexample to Strict `< ‖μ‖_π` Implicit Constant -/
section Counterexample
private def cePi (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
private lemma cePi_pos (n : ℕ) : 0 < cePi n := by dsimp [cePi]; positivity
private lemma cePi_hasSum : HasSum cePi 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = cePi from
    funext fun n ↦ by dsimp [cePi]; rw [pow_succ']] at h; norm_num at h; exact h
private lemma cePi_succ_hasSum : HasSum (fun k : ℕ ↦ cePi (k + 1)) (1 / 2) := by
  have h := (hasSum_nat_add_iff' 1).2 cePi_hasSum
  rw [Finset.sum_range_one, show cePi 0 = 1 / 2 by norm_num [cePi]] at h; norm_num at h; exact h
private def ceMatrix (x y : ℕ) : ℝ :=
  (if x = 0 ↔ y = 0 then (4 / 3 : ℝ) else (2 / 3 : ℝ)) * cePi y
private lemma ceMatrix_pos (x y : ℕ) : 0 < ceMatrix x y :=
  mul_pos (by split_ifs <;> norm_num) (cePi_pos y)
private lemma ceMatrix_isMarkovMatrix : IsMarkovMatrix ceMatrix := by
  refine ⟨fun x y ↦ (ceMatrix_pos x y).le, fun x ↦ ?_⟩
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  by_cases hx : x = 0
  · subst hx; rw [show ceMatrix 0 0 = 2 / 3 by simp [ceMatrix, cePi]; norm_num,
      show (fun k ↦ ceMatrix 0 (k + 1)) = fun k ↦ (2 / 3 : ℝ) * cePi (k + 1) from
        funext fun k ↦ by simp [ceMatrix]]
    have hs := cePi_succ_hasSum.mul_left (2 / 3 : ℝ); norm_num at hs ⊢; exact hs
  · rw [show ceMatrix x 0 = 1 / 3 by simp [ceMatrix, hx, cePi]; norm_num,
      show (fun k ↦ ceMatrix x (k + 1)) = fun k ↦ (4 / 3 : ℝ) * cePi (k + 1) from
        funext fun k ↦ by simp [ceMatrix, hx]]
    have hs := cePi_succ_hasSum.mul_left (4 / 3 : ℝ); norm_num at hs ⊢; exact hs
private lemma ceMatrix_isReversible : IsReversible ceMatrix cePi := fun x y ↦ by
  simp only [ceMatrix, iff_comm (a := x = 0) (b := y = 0)]; ring
private def ceSignedVec : WeightedL2 cePi_pos :=
  WeightedL2.ofSeq (fun i : ℕ ↦ if i = 0 then (cePi i : ℂ) else -(cePi i : ℂ))
    (cePi_hasSum.summable.congr fun i ↦ by by_cases hi : i = 0 <;> simp [hi, Complex.norm_real, sq])
private lemma ceSignedVec_apply (i : ℕ) :
    ceSignedVec i = if i = 0 then (cePi i : ℂ) else -(cePi i : ℂ) := WeightedL2.ofSeq_apply _ _ i
private lemma ceSignedVec_norm_eq_one : ‖ceSignedVec‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 <| by
    rw [WeightedL2.norm_sq_eq_tsum, show (fun i : ℕ ↦ ‖ceSignedVec i‖ ^ 2 / cePi i) = cePi from
      funext fun i ↦ by rw [ceSignedVec_apply]; split_ifs <;> simp [Complex.norm_real, sq],
      cePi_hasSum.tsum_eq, one_pow]
private lemma ceSignedVec_dotOne : dotOne cePi_pos ceSignedVec = 0 := by
  rw [dotOne_def, (summable_of_weightedL2 cePi_hasSum.summable ceSignedVec).tsum_eq_zero_add,
    show ceSignedVec 0 = ((1 / 2 : ℝ) : ℂ) by simp [ceSignedVec_apply, cePi],
    show (fun k : ℕ ↦ ceSignedVec (k + 1)) = fun k ↦ -((cePi (k + 1) : ℝ) : ℂ) from
      funext fun k ↦ by simp [ceSignedVec_apply], tsum_neg, ← Complex.ofReal_tsum,
    cePi_succ_hasSum.tsum_eq]; norm_num
private lemma ceSignedVec_inner_eq (ν : WeightedL2 cePi_pos) :
    ⟪ceSignedVec, ν⟫_ℂ = ν 0 - ∑' k : ℕ, ν (k + 1) := by
  rw [WeightedL2.inner_eq_tsum, ((WeightedL2.summable_mul_conj_div ν ceSignedVec).congr
      fun i ↦ by rw [mul_comm]).tsum_eq_zero_add,
    show conj (ceSignedVec 0) * ν 0 / (cePi 0 : ℂ) = ν 0 by
      simp only [ceSignedVec_apply, ↓reduceIte, Complex.conj_ofReal]
      rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (cePi_pos 0).ne')],
    show (fun k : ℕ ↦ conj (ceSignedVec (k + 1)) * ν (k + 1) / (cePi (k + 1) : ℂ)) =
      fun k ↦ -ν (k + 1) from funext fun k ↦ by
        simp only [ceSignedVec_apply, Nat.succ_ne_zero, ↓reduceIte, map_neg, Complex.conj_ofReal,
          neg_mul, neg_div]
        rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (cePi_pos _).ne')],
    tsum_neg]; ring
private lemma ceMarkovOp_eq_rankTwo :
    markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible =
      (InnerProductSpace.rankOne ℂ (piVec cePi_pos cePi_hasSum.summable)
          (piVec cePi_pos cePi_hasSum.summable)) +
        (1 / 3 : ℂ) • (InnerProductSpace.rankOne ℂ ceSignedVec ceSignedVec) := by
  ext ν y
  rw [markovOp_apply, add_apply, smul_apply, WeightedL2.add_apply, WeightedL2.smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, WeightedL2.smul_apply,
    WeightedL2.smul_apply, piVec_apply, inner_piVec_eq_dotOne, ceSignedVec_inner_eq,
    (summable_mul_trans cePi_pos ceMatrix_isMarkovMatrix
      ceMatrix_isReversible ν y).tsum_eq_zero_add,
    show dotOne cePi_pos ν = ν 0 + ∑' k : ℕ, ν (k + 1) from by
      rw [dotOne_def, (summable_of_weightedL2 cePi_hasSum.summable ν).tsum_eq_zero_add]]
  by_cases hy : y = 0
  · subst hy; rw [show ν 0 * (ceMatrix 0 0 : ℂ) = ((4 / 3 : ℂ) * ν 0) * (cePi 0 : ℂ) by
      simp [ceMatrix]; ring, show (fun k : ℕ ↦ ν (k + 1) * (ceMatrix (k + 1) 0 : ℂ)) = fun k ↦
      ((2 / 3 : ℂ) * (cePi 0 : ℂ)) * ν (k + 1) from funext fun k ↦ by simp [ceMatrix]; ring,
      tsum_mul_left]; simp [ceSignedVec_apply]; ring
  · rw [show ν 0 * (ceMatrix 0 y : ℂ) = ((2 / 3 : ℂ) * ν 0) * (cePi y : ℂ) by
      simp [ceMatrix, hy]; ring, show (fun k : ℕ ↦ ν (k + 1) * (ceMatrix (k + 1) y : ℂ)) = fun k ↦
      ((4 / 3 : ℂ) * (cePi y : ℂ)) * ν (k + 1) from funext fun k ↦ by simp [ceMatrix, hy]; ring,
      tsum_mul_left]; simp [ceSignedVec_apply, hy]; ring
private lemma ceMarkovOp_ceSignedVec :
    markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible ceSignedVec =
      (1 / 3 : ℂ) • ceSignedVec := by
  rw [ceMarkovOp_eq_rankTwo, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_piVec_eq_dotOne, ceSignedVec_dotOne, zero_smul,
    zero_add, inner_self_eq_norm_sq_to_K, ceSignedVec_norm_eq_one]; simp
private lemma isCompact_rankOne_self {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (u : X) : IsCompactOperator (InnerProductSpace.rankOne ℂ u u) := by
  rw [show (⇑(InnerProductSpace.rankOne ℂ u u)) = fun x : X ↦ (innerSL ℂ u x) • u from
    funext fun x ↦ InnerProductSpace.rankOne_apply u u x]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ u)).continuous_comp
    (continuous_id.smul continuous_const)
private lemma ceMarkovOp_hasEigenvalue_iff (ν : ℂ) :
    HasEigenvalue (markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible :
      Module.End ℂ (WeightedL2 cePi_pos)) ν ↔ ν = 1 ∨ ν = (1 / 3 : ℂ) ∨ ν = 0 := by
  refine ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩
  · by_cases h0 : ν = 0; · exact Or.inr (Or.inr h0)
    obtain ⟨v, hv_mem, hv_ne⟩ := hν.exists_hasEigenvector
    have hv_eq : markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible v = ν • v :=
      mem_eigenspace_iff.1 hv_mem
    rw [ceMarkovOp_eq_rankTwo, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply] at hv_eq
    set α := ⟪piVec cePi_pos cePi_hasSum.summable, v⟫_ℂ; set β := ⟪ceSignedVec, v⟫_ℂ
    have horth : ⟪piVec cePi_pos cePi_hasSum.summable, ceSignedVec⟫_ℂ = 0 :=
      (inner_piVec_eq_dotOne _ _ _).trans ceSignedVec_dotOne
    have horth' : ⟪ceSignedVec, piVec cePi_pos cePi_hasSum.summable⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have h1 : ν * α = α := by simpa [α, inner_smul_right, inner_add_right,
      inner_self_eq_norm_sq_to_K, piVec_norm_eq_one cePi_pos cePi_hasSum, horth] using
        (congrArg (fun x ↦ ⟪piVec cePi_pos cePi_hasSum.summable, x⟫_ℂ) hv_eq).symm
    have h2 : ν * β = (1 / 3 : ℂ) * β := by simpa [β, inner_smul_right, inner_add_right,
      inner_self_eq_norm_sq_to_K, ceSignedVec_norm_eq_one, horth'] using
        (congrArg (fun x ↦ ⟪ceSignedVec, x⟫_ℂ) hv_eq).symm
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · exact False.elim (hv_ne ((smul_eq_zero.1
          (by rw [← hv_eq, hα, hβ]; simp : ν • v = 0)).resolve_left h0))
      · exact Or.inr (Or.inl (mul_right_cancel₀ hβ h2))
    · exact Or.inl (mul_right_cancel₀ hα (by simpa using h1))
  · rcases hν with rfl | rfl | rfl
    · have hpi : markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible
          (piVec cePi_pos cePi_hasSum.summable) =
          (1 : ℂ) • piVec cePi_pos cePi_hasSum.summable := by
        simpa using markovOp_piVec cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible
          cePi_hasSum.summable
      exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hpi, fun h ↦ by
        have := congrArg norm h; rw [piVec_norm_eq_one _ cePi_hasSum, norm_zero] at this
        norm_num at this⟩
    · exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 ceMarkovOp_ceSignedVec, fun h ↦ by
        have := congrArg norm h; rw [ceSignedVec_norm_eq_one, norm_zero] at this; norm_num at this⟩
    · let w : WeightedL2 cePi_pos := delta cePi_pos 1 - delta cePi_pos 2
      have hw_pi : ⟪piVec cePi_pos cePi_hasSum.summable, w⟫_ℂ = 0 := by
        rw [inner_piVec_eq_dotOne]; dsimp only [w]
        rw [sub_eq_add_neg, ← neg_one_smul ℂ, dotOne_add (hπ_sum := cePi_hasSum.summable),
          dotOne_smul, dotOne_delta, dotOne_delta]; ring
      have hw_sig : ⟪ceSignedVec, w⟫_ℂ = 0 := by
        rw [ceSignedVec_inner_eq, show w 0 = 0 by simp [w], show ∑' k : ℕ, w (k + 1) = 0 from by
          rw [tsum_congr (fun k : ℕ ↦ show w (k + 1) =
                if k = 0 then 1 else if k = 1 then -1 else 0 from by
                  rcases k with _ | _ | k <;> simp [w]),
            tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              simp [hk.1, hk.2])]; simp, sub_zero]
      exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (by
        change markovOp cePi_pos ceMatrix_isMarkovMatrix ceMatrix_isReversible w = (0 : ℂ) • w
        rw [ceMarkovOp_eq_rankTwo, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
          InnerProductSpace.rankOne_apply, hw_pi, hw_sig]; simp), fun h ↦ by
        have h1 := congrArg (fun x : WeightedL2 cePi_pos ↦ x 1) h; simp [w] at h1⟩
/-- Counterexample refuting `< ‖μ‖_π` in `thm:main_thm_spec` at `μ = 0` and on a rank-2 chain. -/
theorem main_thm_spec_strict_bound_counterexample :
    (∀ {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i), ¬ ((0 : ℝ) < ‖(0 : WeightedL2 hπ)‖)) ∧
      ∃ (π : ℕ → ℝ) (hπ : ∀ i, 0 < π i) (_ : HasSum π 1) (P : ℕ → ℕ → ℝ)
        (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (μ : WeightedL2 hπ),
        let P_op := markovOp hπ hP hrev
        IsIrreducible P ∧ IsAperiodic P ∧ IsCompactOperator P_op ∧
        (∀ ν : ℂ, HasEigenvalue (P_op : Module.End ℂ (WeightedL2 hπ)) ν ↔
          ν = 1 ∨ ν = (1 / 3 : ℂ) ∨ ν = 0) ∧
        μ ≠ 0 ∧ ‖μ‖ = 1 ∧ dotOne hπ μ = 0 ∧
        (eigenspace (P_op : Module.End ℂ (WeightedL2 hπ)) 1).starProjection μ = 0 ∧
        (∀ n : ℕ, tvNorm (((P_op ^ n) μ - (0 : WeightedL2 hπ) : WeightedL2 hπ)) =
          ‖μ‖ * (1 / 3 : ℝ) ^ n) := by
  refine ⟨fun hπ ↦ by simp, cePi, cePi_pos, cePi_hasSum, ceMatrix, ceMatrix_isMarkovMatrix,
    ceMatrix_isReversible, ceSignedVec,
    (fun x y ↦ ⟨1, Nat.one_pos, by rw [markovPow_one]; exact ceMatrix_pos x y⟩),
    IsAperiodicDiag.isAperiodic (fun x ↦ ceMatrix_pos x x), by
      rw [ceMarkovOp_eq_rankTwo]
      exact (isCompact_rankOne_self _).add ((isCompact_rankOne_self _).smul _),
    ceMarkovOp_hasEigenvalue_iff, fun h ↦ by
      have := congrArg norm h; rw [ceSignedVec_norm_eq_one, norm_zero] at this; norm_num at this,
    ceSignedVec_norm_eq_one, ceSignedVec_dotOne, by
      rw [proj_eigenspace_one_eq cePi_pos cePi_hasSum ceMatrix_isMarkovMatrix ceMatrix_isReversible
        (fun x y ↦ ⟨1, Nat.one_pos, by rw [markovPow_one]; exact ceMatrix_pos x y⟩),
        ceSignedVec_dotOne, zero_smul], fun n ↦ by
      have htv : tvNorm ceSignedVec = 1 := by
        rw [tvNorm_def, show (fun i : ℕ ↦ ‖ceSignedVec i‖) = cePi from funext fun i ↦ by
          rw [ceSignedVec_apply]; split_ifs <;>
            simp [Complex.norm_real, Real.norm_of_nonneg (cePi_pos i).le], cePi_hasSum.tsum_eq]
      rw [pow_apply_of_mem_eigenspace _ (mem_eigenspace_iff.2 ceMarkovOp_ceSignedVec) n, sub_zero,
        tvNorm_smul_weightedL2, htv, ceSignedVec_norm_eq_one, norm_pow, one_mul, mul_one]; norm_num⟩
end Counterexample
end
end Papers.arxiv_2308_02232
