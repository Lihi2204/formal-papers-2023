module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Resolvent H-Infinity Norm on Hurwitz-Stable Matrices

This module defines the `H_∞` norm `resolventHInfNorm` of the resolvent transfer function
`s ↦ (s I - 𝒜)⁻¹` over the open right half-plane `{ s : ℂ | 0 < s.re }`, and proves via the
complex maximum modulus principle that for any Hurwitz-stable real matrix `𝒜` in dimension
`n > 0`, `resolventHInfNorm 𝒜` equals its supremum along the imaginary axis `s = i ω` and is
strictly positive.

## Main declarations

- `Papers.arxiv_2307_16178.resolventHInfNorm`, `Papers.arxiv_2307_16178.resolventHInfNorm_def`:
  `H_∞` norm of the resolvent `s ↦ (s I - 𝒜)⁻¹` on the open right half-plane.
- `Papers.arxiv_2307_16178.resolventHInfNorm_eq_sSup_imag`: imaginary-axis supremum formula
  `sSup { ‖(i ω I - 𝒜)⁻¹‖ | ω : ℝ }` via holomorphic maximum modulus on right half-disks.
- `Papers.arxiv_2307_16178.resolventHInfNorm_pos`: strict positivity `0 < resolventHInfNorm 𝒜`.
- `Papers.arxiv_2307_16178.opNorm_resolvent_imag_eq_inv_minSingularValue`,
  `Papers.arxiv_2307_16178.resolvent_imag_bddAbove`,
  `Papers.arxiv_2307_16178.minSingularValue_pos_of_isUnit_imag`: frequency-domain singular-value
  identities used by `StabilityRadius.lean` to derive Equation `(6)`
  (`inv_resolventHInfNorm_le_mdrp`).

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 3.1.1 (`root.tex:133-136`, Equation `(6)`):
  supports `inv_resolventHInfNorm_le_mdrp` in `StabilityRadius.lean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open Filter Metric Topology
open scoped InnerProductSpace Matrix

/-- The `H_∞` norm of the resolvent transfer function `s ↦ (s I - 𝒜)⁻¹` over the open right
half-plane `{ s : ℂ | 0 < s.re }`, measured in the Euclidean `L²` operator norm. -/
@[expose, nolint defsWithUnderscore]
def resolventHInfNorm {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ s : ℂ, 0 < s.re ∧
    r = ‖((s • (1 : Matrix (Fin n) (Fin n) ℂ) -
      𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ }

/-- Definitional expansion of `resolventHInfNorm`. -/
theorem resolventHInfNorm_def {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) ℝ) :
    resolventHInfNorm 𝒜 =
      sSup { r : ℝ | ∃ s : ℂ, 0 < s.re ∧
        r = ‖((s • (1 : Matrix (Fin n) (Fin n) ℂ) -
          𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ } :=
  rfl

private def matToOp {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' A B := by ext x i; simp [Matrix.toLpLin_apply]
  map_smul' c A := by ext x i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin x = x := by
  ext i; simp

private lemma isUnit_sub_toComplex_of_re_nonneg {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hα := (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero 𝒜).mp h𝒜
  have hnot : s ∉ spectrum ℂ 𝒜.toComplex := fun hm ↦
    not_le.mpr hα (hs.trans (Matrix.re_le_spectralAbscissa hm))
  simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot

private lemma minSingularValue_le_of_eq_norm {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hnorm : ∀ v, ‖A.toEuclideanLin v‖ = ‖B.toEuclideanLin v‖) :
    A.minSingularValue ≤ B.minSingularValue := by
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    Fin.cast finrank_euclideanSpace_fin.symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let v := B.toEuclideanLin.rightSingularBasis idx
  have hv1 : ‖v‖ = 1 := B.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  have hBv : ‖B.toEuclideanLin v‖ = B.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact B.toEuclideanLin.norm_apply_rightSingularBasis idx
  simpa [hv1, hBv, hnorm v] using A.minSingularValue_mul_norm_le v

private lemma minSingularValue_neg {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (-M).minSingularValue = M.minSingularValue := by
  have hn' : ∀ A : Matrix (Fin n) (Fin n) ℂ, ∀ v,
      ‖(-A).toEuclideanLin v‖ = ‖A.toEuclideanLin v‖ := fun A v ↦ by
    have hneg : (-A).toEuclideanLin v = -(A.toEuclideanLin v) := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hneg, norm_neg]
  exact le_antisymm (minSingularValue_le_of_eq_norm hn (-M) M (hn' M))
    (minSingularValue_le_of_eq_norm hn M (-M) fun v ↦ (hn' M v).symm)

private lemma minSingularValue_pos_of_isUnit {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) : 0 < M.minSingularValue := by
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    Fin.cast finrank_euclideanSpace_fin.symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let v := M.toEuclideanLin.rightSingularBasis idx
  have hv1 : ‖v‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  have hTv : ‖M.toEuclideanLin v‖ = M.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact M.toEuclideanLin.norm_apply_rightSingularBasis idx
  refine lt_of_le_of_ne (Matrix.minSingularValue_nonneg M) fun h0 ↦ ?_
  have hv0 : v = 0 := by
    have := toEuclideanLin_mul_apply M⁻¹ M v
    rw [hMM, toEuclideanLin_one_apply, norm_eq_zero.mp (hTv.trans h0.symm), map_zero] at this
    exact this.symm
  have h01 : (0 : ℝ) = 1 := by rw [← hv1, hv0, norm_zero]
  norm_num at h01

private lemma opNorm_inv_eq_inv_minSingularValue {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ = (M.minSingularValue)⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hleft : ∀ x, M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := fun x ↦ by
    rw [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul M hdet, toEuclideanLin_one_apply]
  have hright : ∀ y, M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y := fun y ↦ by
    rw [toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M hdet, toEuclideanLin_one_apply]
  have hpos := minSingularValue_pos_of_isUnit hn hM
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    Fin.cast finrank_euclideanSpace_fin.symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let v := M.toEuclideanLin.rightSingularBasis idx
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_) ?_
  · have hle := M.minSingularValue_mul_norm_le (M⁻¹.toEuclideanLin y)
    rw [hright y] at hle
    exact (le_inv_mul_iff₀ hpos).mpr hle
  · have hb := M⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm (M.toEuclideanLin v)
    have hTv : ‖M.toEuclideanLin v‖ = M.minSingularValue := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin]
      exact M.toEuclideanLin.norm_apply_rightSingularBasis idx
    rw [LinearMap.coe_toContinuousLinearMap', hleft v,
      M.toEuclideanLin.rightSingularBasis.norm_eq_one idx, hTv] at hb
    exact (inv_le_iff_one_le_mul₀ hpos).mpr hb

/-- Along the imaginary axis `s = i ω`, a Hurwitz-stable matrix `𝒜` in dimension `n > 0` has
strictly positive minimum singular value of `𝒜 - i ω I`. -/
theorem minSingularValue_pos_of_isUnit_imag {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) (ω : ℝ) :
    0 < (𝒜.toComplex -
      ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue := by
  let M : Matrix (Fin n) (Fin n) ℂ :=
    ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex
  have hM := isUnit_sub_toComplex_of_re_nonneg hn h𝒜 (s := (ω : ℂ) * Complex.I)
    (by simp [Complex.mul_re])
  have heq : 𝒜.toComplex - ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) = -M := by
    dsimp [M]; abel
  rw [heq, minSingularValue_neg hn]
  exact minSingularValue_pos_of_isUnit hn hM

/-- Operator norm of `(i ω I - 𝒜)⁻¹` equals the reciprocal of the minimum singular value of
`𝒜 - i ω I`. -/
theorem opNorm_resolvent_imag_eq_inv_minSingularValue {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) (ω : ℝ) :
    ‖((((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
      ((𝒜.toComplex -
        ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue)⁻¹ := by
  let M : Matrix (Fin n) (Fin n) ℂ :=
    ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex
  have hM := isUnit_sub_toComplex_of_re_nonneg hn h𝒜 (s := (ω : ℂ) * Complex.I)
    (by simp [Complex.mul_re])
  rw [opNorm_inv_eq_inv_minSingularValue hn hM]
  congr 1
  rw [show 𝒜.toComplex - ((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) = -M by
    dsimp [M]; abel, minSingularValue_neg hn]

private lemma differentiable_det_comp {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ a b, Differentiable ℂ (fun s ↦ M s a b)) :
    Differentiable ℂ (fun s ↦ (M s).det) := by
  have hprod : ∀ s : Finset (Fin n), ∀ σ : Equiv.Perm (Fin n),
      Differentiable ℂ (fun z ↦ ∏ i ∈ s, M z (σ i) i) := fun s σ ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have : (fun z ↦ ∏ i ∈ insert a t, M z (σ i) i) =
          fun z ↦ M z (σ a) a * ∏ i ∈ t, M z (σ i) i := by ext z; exact Finset.prod_insert ha
      rw [this]; exact (hM (σ a) a).mul ih
  have hdet : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ a : Fin n, M s (σ a) a := by
    ext s; exact Matrix.det_apply (M s)
  rw [hdet]
  exact Differentiable.fun_sum fun σ _ ↦ (hprod Finset.univ σ).const_smul _

private lemma resolvent_entry_cont_diff {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) ℝ}
    (hdet : ∀ s : ℂ, 0 ≤ s.re → (s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex).det ≠ 0)
    (i j : Fin n) :
    ContinuousOn (fun s : ℂ ↦ ((s • 1 - 𝒜.toComplex)⁻¹) i j) { s : ℂ | 0 ≤ s.re } ∧
      DifferentiableOn ℂ (fun s : ℂ ↦ ((s • 1 - 𝒜.toComplex)⁻¹) i j) { s : ℂ | 0 < s.re } := by
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ s • 1 - 𝒜.toComplex
  have hM : ∀ a b, Differentiable ℂ (fun s ↦ M s a b) := fun a b ↦ by
    change Differentiable ℂ (fun s : ℂ ↦ s * (1 : Matrix (Fin n) (Fin n) ℂ) a b - 𝒜.toComplex a b)
    fun_prop
  have hd := differentiable_det_comp hM
  have hadj : Differentiable ℂ (fun s ↦ (M s).adjugate i j) := by
    have heq : (fun s ↦ (M s).adjugate i j) =
        fun s ↦ ((M s).updateRow j (Pi.single i 1)).det := by
      ext s; exact Matrix.adjugate_apply (M s) i j
    rw [heq]
    refine differentiable_det_comp fun a b ↦ ?_
    by_cases h : a = j
    · subst h; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne h] using hM a b
  have hinv : (fun s ↦ (M s)⁻¹ i j) = fun s ↦ (M s).adjugate i j / (M s).det := by
    ext s; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      mul_comm, div_eq_mul_inv]
  rw [hinv]
  exact ⟨hadj.continuous.continuousOn.div hd.continuous.continuousOn hdet,
    hadj.differentiableOn.div hd.differentiableOn fun s hs ↦ hdet s hs.le⟩

private lemma resolvent_opNorm_le_of_norm_gt {n : ℕ} {𝒜 : Matrix (Fin n) (Fin n) ℝ} {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex))
    (hgt : ‖𝒜.toComplex.toEuclideanLin.toContinuousLinearMap‖ < ‖s‖) :
    ‖((s • (1 : Matrix (Fin n) (Fin n) ℂ) -
      𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      (‖s‖ - ‖𝒜.toComplex.toEuclideanLin.toContinuousLinearMap‖)⁻¹ := by
  let M := s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex
  let T := 𝒜.toComplex.toEuclideanLin.toContinuousLinearMap
  have hMM := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hs)
  have hpos : 0 < ‖s‖ - ‖T‖ := sub_pos.mpr hgt
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_
  let x := M⁻¹.toEuclideanLin y
  have hx : M.toEuclideanLin x = y := by
    rw [toEuclideanLin_mul_apply, hMM, toEuclideanLin_one_apply]
  have hMx : M.toEuclideanLin x = s • x - T x := by
    ext i; simp [M, T, Matrix.toLpLin_apply]
  have hy : (‖s‖ - ‖T‖) * ‖x‖ ≤ ‖y‖ := calc
    (‖s‖ - ‖T‖) * ‖x‖ = ‖s • x‖ - ‖T‖ * ‖x‖ := by rw [norm_smul, sub_mul]
    _ ≤ ‖s • x‖ - ‖T x‖ := sub_le_sub_left (T.le_opNorm x) _
    _ ≤ ‖s • x - T x‖ := norm_sub_norm_le _ _
    _ = ‖y‖ := by rw [← hMx, hx]
  exact (le_inv_mul_iff₀ hpos).mpr hy

private lemma continuousOn_mat_entries {α : Type*} [TopologicalSpace α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℂ} {S : Set α}
    (h : ∀ i j, ContinuousOn (fun x ↦ M x i j) S) : ContinuousOn M S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j

/-- Boundedness of the resolvent operator norm along the imaginary axis for Hurwitz-stable `𝒜`. -/
theorem resolvent_imag_bddAbove {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) :
    BddAbove { r : ℝ | ∃ ω : ℝ,
      r = ‖((((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ } := by
  let T := 𝒜.toComplex.toEuclideanLin.toContinuousLinearMap
  let R : ℝ := ‖T‖ + 1
  have hdet : ∀ s : ℂ, 0 ≤ s.re →
      (s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex).det ≠ 0 := fun s hs ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_toComplex_of_re_nonneg hn h𝒜 hs)).ne_zero
  let g : ℂ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun s ↦ matToOp (s • 1 - 𝒜.toComplex)⁻¹
  have hg_cont : ContinuousOn (fun ω : ℝ ↦ ‖g ((ω : ℂ) * Complex.I)‖) (Set.Icc (-R) R) :=
    ((LinearMap.continuous_of_finiteDimensional matToOp).continuousOn.comp
      (continuousOn_mat_entries fun i j ↦
        (resolvent_entry_cont_diff hdet i j).1.comp (by fun_prop) fun ω _ ↦
          by simp [Complex.mul_re]) (Set.mapsTo_univ _ _)).norm
  obtain ⟨ω₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by dsimp [R]; linarith [norm_nonneg T])) hg_cont
  refine ⟨max 1 ‖g ((ω₀ : ℂ) * Complex.I)‖, ?_⟩
  rintro r ⟨ω, rfl⟩
  by_cases hω : ω ∈ Set.Icc (-R) R
  · exact (hmax hω).trans (le_max_right _ _)
  · have hnorm_gt : R ≤ ‖(ω : ℂ) * Complex.I‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      simp only [Set.mem_Icc, not_and, not_le] at hω
      by_cases h1 : -R ≤ ω
      · exact (hω h1).le.trans (le_abs_self ω)
      · exact (by linarith : R ≤ -ω).trans (neg_le_abs ω)
    have hgt : ‖T‖ < ‖(ω : ℂ) * Complex.I‖ := by dsimp [R] at hnorm_gt; linarith
    have hle := resolvent_opNorm_le_of_norm_gt
      (isUnit_sub_toComplex_of_re_nonneg hn h𝒜 (s := (ω : ℂ) * Complex.I)
        (by simp [Complex.mul_re]))
      hgt
    exact (hle.trans (inv_le_one_of_one_le₀ (by linarith))).trans (le_max_left _ _)

/-- For a Hurwitz-stable matrix `𝒜` in positive dimension `n > 0`, the `H_∞` norm of the
resolvent `(s I - 𝒜)⁻¹` equals its supremum along the imaginary axis `s = i ω`. -/
theorem resolventHInfNorm_eq_sSup_imag {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) :
    resolventHInfNorm 𝒜 =
      sSup { r : ℝ | ∃ ω : ℝ,
        r = ‖((((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ } := by
  let S_rhp : Set ℝ := { r : ℝ | ∃ s : ℂ, 0 < s.re ∧
    r = ‖((s • (1 : Matrix (Fin n) (Fin n) ℂ) -
      𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ }
  let S_im : Set ℝ := { r : ℝ | ∃ ω : ℝ,
    r = ‖((((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      𝒜.toComplex)⁻¹).toEuclideanLin.toContinuousLinearMap‖ }
  let g : ℂ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun s ↦ matToOp (s • 1 - 𝒜.toComplex)⁻¹
  have hdet : ∀ s : ℂ, 0 ≤ s.re →
      (s • (1 : Matrix (Fin n) (Fin n) ℂ) - 𝒜.toComplex).det ≠ 0 := fun s hs ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_toComplex_of_re_nonneg hn h𝒜 hs)).ne_zero
  have hg_cont : ContinuousOn g { s : ℂ | 0 ≤ s.re } :=
    (LinearMap.continuous_of_finiteDimensional matToOp).continuousOn.comp
      (continuousOn_mat_entries fun i j ↦ (resolvent_entry_cont_diff hdet i j).1)
      (Set.mapsTo_univ _ _)
  have hSim_bdd := resolvent_imag_bddAbove hn h𝒜
  have h0_mem : ‖g 0‖ ∈ S_im := ⟨0, by dsimp [g, matToOp]; simp⟩
  have hSim0 : 0 ≤ sSup S_im := le_trans (norm_nonneg _) (le_csSup hSim_bdd h0_mem)
  have hle_Sim : ∀ s : ℂ, 0 < s.re → ‖g s‖ ≤ sSup S_im := fun s hs ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let T := 𝒜.toComplex.toEuclideanLin.toContinuousLinearMap
    let R : ℝ := max (‖s‖ + 1) (‖T‖ + ε⁻¹ + 1)
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hSim0 hε.le) fun v ↦ ?_
    by_cases hw : g s v = 0
    · rw [hw, norm_zero]; exact mul_nonneg (add_nonneg hSim0 hε.le) (norm_nonneg v)
    · let w := g s v
      let u : EuclideanSpace ℂ (Fin n) := (‖w‖ : ℂ)⁻¹ • w
      have hu1 : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      let f : ℂ → ℂ := fun z ↦ ⟪u, g z v⟫_ℂ
      let U : Set ℂ := { z : ℂ | 0 < z.re ∧ ‖z‖ < R }
      have hU_sub : closure U ⊆ { z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R } :=
        closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le continuous_norm continuous_const))
      have hU_re : U ⊆ { z : ℂ | 0 < z.re } := fun z hz ↦ hz.1
      have hU_ball : U ⊆ Metric.ball (0 : ℂ) R := fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact hz.2
      have hU_diff : DifferentiableOn ℂ f U := by
        have hfeq : f = fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
            ((z • 1 - 𝒜.toComplex)⁻¹ i j) * v.ofLp j * (starRingEnd ℂ) (u.ofLp i) := by
          ext z
          simp only [f, g, matToOp, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
            RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [hfeq]
        exact DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦
          (((resolvent_entry_cont_diff hdet i j).2.mono hU_re).mul
            (differentiableOn_const _)).mul (differentiableOn_const _)
      have hfront : ∀ z ∈ frontier U, ‖f z‖ ≤ (sSup S_im + ε) * ‖v‖ := fun z hz ↦ by
        have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_norm continuous_const)
        rw [hUo.frontier_eq] at hz
        rcases hz with ⟨hz1, hz2⟩
        have hzcl := hU_sub hz1
        have hfz : ‖f z‖ ≤ ‖g z‖ * ‖v‖ :=
          (norm_inner_le_norm u _).trans (by rw [hu1, one_mul]; exact (g z).le_opNorm v)
        have hgz : ‖g z‖ ≤ sSup S_im + ε := by
          by_cases hre0 : z.re = 0
          · have hzim : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hre0]) (by simp)
            exact (le_csSup hSim_bdd ⟨z.im, by rw [← hzim]; rfl⟩).trans (by linarith)
          · have hR : ‖z‖ = R := le_antisymm hzcl.2
              (not_lt.mp fun hlt ↦ hz2 ⟨lt_of_le_of_ne hzcl.1 (Ne.symm hre0), hlt⟩)
            have hleR : ‖T‖ + ε⁻¹ + 1 ≤ R := le_max_right _ _
            have hhop := resolvent_opNorm_le_of_norm_gt
              (isUnit_sub_toComplex_of_re_nonneg hn h𝒜 hzcl.1)
              (by rw [hR]; linarith [inv_pos.mpr hε])
            have hinv : (‖z‖ - ‖T‖)⁻¹ ≤ ε := by
              rw [hR]
              calc (R - ‖T‖)⁻¹ ≤ (ε⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hε) (by linarith)
                _ = ε := inv_inv ε
            exact hhop.trans (hinv.trans (by linarith))
        exact hfz.trans (mul_le_mul_of_nonneg_right hgz (norm_nonneg v))
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball.subset hU_ball)
        ⟨hU_diff, ContinuousOn.inner continuousOn_const
          ((hg_cont.mono (hU_sub.trans fun _ h ↦ h.1)).clm_apply continuousOn_const)⟩
        hfront (subset_closure ⟨hs, by linarith [le_max_left (‖s‖ + 1) (‖T‖ + ε⁻¹ + 1)]⟩)
      have hfs : ‖f s‖ = ‖w‖ := by
        change ‖⟪u, w⟫_ℂ‖ = ‖w‖
        have h1 : ⟪u, w⟫_ℂ = (‖w‖ : ℂ) := by
          dsimp [u]
          rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
          have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
          field_simp [hnw]
          norm_cast
        rw [h1, Complex.norm_real, norm_norm]
      exact hfs ▸ hmax
  have hSrhp_bdd : BddAbove S_rhp := ⟨sSup S_im, fun r ⟨s, hs, hr⟩ ↦ hr ▸ hle_Sim s hs⟩
  refine le_antisymm
    (csSup_le ⟨‖g 1‖, 1, by simp, rfl⟩ fun r ⟨s, hs, hr⟩ ↦ hr ▸ hle_Sim s hs)
    (csSup_le ⟨‖g 0‖, h0_mem⟩ ?_)
  rintro r ⟨ω, rfl⟩
  have hcw := hg_cont.continuousWithinAt (x := ((0 : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
    (by simp [Complex.mul_re])
  have hmap : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) + (ω : ℂ) * Complex.I)
      (𝓝[Set.Ioi 0] 0) (𝓝[{ s : ℂ | 0 ≤ s.re }] (((0 : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Complex.continuous_ofReal.add continuous_const).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ by simp [Complex.mul_re, (Set.mem_Ioi.mp ht).le])
  have hlim := le_of_tendsto (hcw.tendsto.comp hmap).norm
    (eventually_mem_nhdsWithin.mono fun t ht ↦ le_csSup hSrhp_bdd
      ⟨(t : ℂ) + (ω : ℂ) * Complex.I, by simp [Complex.mul_re, Set.mem_Ioi.mp ht], rfl⟩)
  simpa [resolventHInfNorm_def, S_rhp, g, matToOp] using hlim

/-- For a Hurwitz-stable matrix `𝒜` in positive dimension `n > 0`, the resolvent `H_∞` norm
`resolventHInfNorm 𝒜` is strictly positive. -/
theorem resolventHInfNorm_pos {n : ℕ} (hn : 0 < n)
    {𝒜 : Matrix (Fin n) (Fin n) ℝ} (h𝒜 : 𝒜.IsHurwitzStable) :
    0 < resolventHInfNorm 𝒜 := by
  have hhop :
      0 < ‖((((0 : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        𝒜.toComplex)⁻¹.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [opNorm_resolvent_imag_eq_inv_minSingularValue hn h𝒜 0]
    exact inv_pos.mpr (minSingularValue_pos_of_isUnit_imag hn h𝒜 0)
  have hle :
      ‖((((0 : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        𝒜.toComplex)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ resolventHInfNorm 𝒜 := by
    rw [resolventHInfNorm_eq_sSup_imag hn h𝒜]
    exact le_csSup (resolvent_imag_bddAbove hn h𝒜) ⟨0, rfl⟩
  exact hhop.trans_le hle

end Papers.arxiv_2307_16178

end
