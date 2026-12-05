module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.MainTheorems

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Remarks and Corollaries of Theorem 1 (`arXiv:2307.03271` §3, `Weyl`, `Pos`, `Neg`)

This module formalizes Remarks 1–2 and Corollaries 1–5 (`Weyl`, `Pos`, `Neg`) of A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`):

1. **Remark 1** (`remark_1_arithmetic_essential`): essentiality of the arithmetic condition via
   $\mathcal{H}f(x) = f(x) + f(2x)$ on $L^2(\mathbb{R})$, with spectrum $\{|z - 1| = 2^{-1/2}\}$.
2. **Remark 2** (`remark_2_residualSpectrum_empty`): $\sigma_r(\mathcal{H}_{c, A}) = \varnothing$.
3. **Corollary 1** (`corollary_1_subnormal_rotInvariant`): rotational invariance of $\sigma(S)$
   when $\mathcal{H}_{c, A}$ is a minimal normal extension of $S = \mathcal{H}_{c, A}|_X$.
4. **Corollary 2** (`corollary_2_not_isSelfAdjoint`): $\mathcal{H}_{c, A}$ is not self-adjoint
   when $\mathcal{H}_{c, A} \ne 0$ under Theorem 1(i).
5. **Corollary 3** (`corollary_3_weylSpectrum`, `\label{Weyl}`): exact formula for
   $\sigma_{ew}(\mathcal{H}_{c, A})$ and rotational invariance / non-triviality away from `0`.
6. **Corollaries 4 & 5** (`Pos`, `Neg`): annulus/disc formula
   `{ζ : ℂ | inf |φ| ≤ |ζ| ≤ sup |φ|}`, Weyl spectrum invariance, compact-perturbation
   repair `weylSpectrum ℂ (H + K) = spectrum ℂ H`, and rank-1 compact counterexamples
   (`exists_rankOne_compact_spectrum_ne`) to literal `σ(H + K) = σ(H)`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate Pointwise

namespace Papers.arxiv_2307_03271

section RemarksAndFirstCorollaries

/-- Coefficient sequence `(c(0), c(1)) = (1, 1)` for Remark 1 (`H f(x) = f(x) + f(2x)`). -/
@[expose]
def remark1C (k : ℤ) : ℂ :=
  if k = 0 ∨ k = 1 then 1 else 0

/-- 1D dilation matrices `A(0) = 1, A(1) = 2` for Remark 1 (`H f(x) = f(x) + f(2x)`). -/
@[expose]
noncomputable def remark1A (k : ℤ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if k = 1 then (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1

/-- Every matrix in `remark1A` has nonzero determinant. -/
theorem det_remark1A_ne_zero (k : ℤ) : (remark1A k).det ≠ 0 := by
  by_cases hk : k = 1
  · simp [remark1A, hk]
  · simp [remark1A, hk]

/-- Finiteness of `N_2(remark1C, remark1A)`. -/
theorem hasFiniteHausdorffNorm_remark1 : HasFiniteHausdorffNorm 2 remark1C remark1A := by
  rw [hasFiniteHausdorffNorm_iff]
  refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [remark1C, hk.1, hk.2]

/-- Every matrix in `remark1A` is positive definite. -/
theorem posDef_remark1A (k : ℤ) : (remark1A k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by by_cases hk : k = 1 <;> simp [remark1A, hk, Matrix.IsHermitian], fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]; rfl)
  by_cases hk : k = 1
  · have hmul : star x ⬝ᵥ (remark1A k *ᵥ x) = 2 * (x 0 * x 0) := by
      simp [remark1A, hk, dotProduct, Matrix.mulVec]
      ring
    rw [hmul]
    exact mul_pos (by norm_num) (mul_self_pos.mpr hx0)
  · have hmul : star x ⬝ᵥ (remark1A k *ᵥ x) = x 0 * x 0 := by
      simp [remark1A, hk, dotProduct, Matrix.mulVec]
    rw [hmul]
    exact mul_self_pos.mpr hx0

/-- **Remark 1** (essentiality of the arithmetic condition in Theorem 1(i)): the discrete
Hausdorff operator $\mathcal{H} f(x) = f(x) + f(2x)$ in $L^2(\mathbb{R})$ has spectrum
$\{|z - 1| = 2^{-1/2}\}$, which is not rotationally invariant. -/
theorem remark_1_arithmetic_essential :
    let H := discreteHausdorffOp 2 remark1C remark1A
      hasFiniteHausdorffNorm_remark1 det_remark1A_ne_zero
    (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ f x + f ((2 : ℝ) • x)) ∧
      spectrum ℂ H = Metric.sphere (1 : ℂ) (Real.sqrt 2)⁻¹ ∧
      ¬ IsRotationallyInvariant (spectrum ℂ H) := by
  intro H
  let a : ℤ → Fin 1 → ℝ := fun k _ ↦ if k = 1 then 2 else 1
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * remark1A k * 1 =
      Matrix.diagonal (a k) := fun k ↦ by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    by_cases hk : k = 1 <;> simp [remark1A, a, hk]
  have hspec_cl := (spectrum_discreteHausdorffOp_of_posDef remark1C remark1A
    hasFiniteHausdorffNorm_remark1 det_remark1A_ne_zero posDef_remark1A
    1 a (Submonoid.one_mem _) hdiag).1
  have hphi : ∀ s : EuclideanSpace ℝ (Fin 1),
      scalarSymbol remark1C a s =
        1 + ((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
    intro s
    rw [scalarSymbol_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have ht0 : scalarSymbolTerm remark1C a s 0 = 1 := by
        have ha0 : a 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [a]
        have hwt0 : symbolWeight (a 0) = 1 := by simp [symbolWeight_def, ha0]
        have hlog0 : logAbsVec (a 0) = 0 := by
          ext i; simp [logAbsVec_apply, ha0]
        simp [scalarSymbolTerm_def, remark1C, hwt0, hlog0]
      have ht1 : scalarSymbolTerm remark1C a s 1 =
          ((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
        have ha1 : a 1 = fun _ ↦ 2 := funext fun _ ↦ by simp [a]
        have hwt1 : symbolWeight (a 1) = (Real.sqrt 2)⁻¹ := by
          simp [symbolWeight_def, ha1]
        have hinner1 : ⟪s, logAbsVec (a 1)⟫_ℝ = s 0 * Real.log 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, logAbsVec_apply, ha1]
          ring
        rw [scalarSymbolTerm_def, show remark1C 1 = 1 by simp [remark1C], one_mul, hwt1, hinner1]
        simp
      rw [ht0, ht1]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [scalarSymbolTerm_def, remark1C, hk.1, hk.2]
  have hrange : Set.range (scalarSymbol remark1C a) = Metric.sphere (1 : ℂ) (Real.sqrt 2)⁻¹ := by
    ext z
    rw [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hphi s, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · intro hz
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hunit : ‖(Real.sqrt 2 : ℂ) * (z - 1)‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hz,
          mul_inv_cancel₀ hpos.ne']
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hunit
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      let s : EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ -(θ / Real.log 2)
      refine ⟨s, ?_⟩
      rw [hphi s]
      have hs0 : -(s 0 * Real.log 2) = θ := by
        change -(-(θ / Real.log 2) * Real.log 2) = θ
        field_simp [hlog2]
      have hexp : Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_neg, hs0]
      rw [hexp, hθ]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ) * (z - 1)) = z - 1 := by
        have hc : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hc]
      rw [hsq, add_sub_cancel]
  have hspec_eq : spectrum ℂ H = Metric.sphere (1 : ℂ) (Real.sqrt 2)⁻¹ := by
    rw [hspec_cl, hrange, Metric.isClosed_sphere.closure_eq]
  have hae : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ f x + f ((2 : ℝ) • x) := by
    intro f
    filter_upwards [coeFn_discreteHausdorffOp_ae 2 remark1C remark1A
      hasFiniteHausdorffNorm_remark1 det_remark1A_ne_zero f] with x hx
    rw [hx, discreteHausdorffPointwise_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have hA0 : Matrix.toEuclideanLin (remark1A 0) x = x := by
        ext i; simp [remark1A]
      have hA1 : Matrix.toEuclideanLin (remark1A 1) x = (2 : ℝ) • x := by
        ext i; simp [remark1A]
      simp [remark1C, hA0, hA1]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [remark1C, hk.1, hk.2]
  have hnot_rot : ¬ IsRotationallyInvariant (spectrum ℂ H) := by
    intro hrot
    let r : ℝ := (Real.sqrt 2)⁻¹
    let z₀ : ℂ := 1 + (r : ℂ)
    have hz₀ : z₀ ∈ spectrum ℂ H := by
      rw [hspec_eq, Metric.mem_sphere, dist_eq_norm]
      have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
      simp [z₀, r]
    have hneg_z₀ : (-1 : ℂ) * z₀ ∈ spectrum ℂ H :=
      (hrot.mem_iff (by norm_num : ‖(-1 : ℂ)‖ = 1) z₀).mpr hz₀
    rw [hspec_eq, Metric.mem_sphere, dist_eq_norm] at hneg_z₀
    have hval : ‖(-1 : ℂ) * z₀ - 1‖ = 2 + r := by
      have hrw : (-1 : ℂ) * z₀ - 1 = -((2 + r : ℝ) : ℂ) := by
        dsimp only [z₀]; push_cast; ring
      have hnonneg : 0 ≤ 2 + r := by
        have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
        linarith
      rw [hrw, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hval] at hneg_z₀
    linarith
  exact ⟨hae, hspec_eq, hnot_rot⟩

/-- **Remark 2**: since every commuting discrete Hausdorff operator $\mathcal{H}_{c, A}$ on
$L^2(\mathbb{R}^d)$ is normal, its residual spectrum is empty. -/
theorem remark_2_residualSpectrum_empty {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hcomm : ∀ j k : ℤ, Commute (A j) (A k)) :
    residualSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) = ∅ :=
  residualSpectrum_eq_empty_of_isStarNormal (isStarNormal_discreteHausdorffOp c A hc hA hcomm)

/-- **Corollary 1**: if `X` is a closed $\mathcal{H}_{c, A}$-invariant subspace of
$L^2(\mathbb{R}^d)$ and $\mathcal{H}_{c, A}$ is a minimal normal extension of its restriction
`S = \mathcal{H}_{c, A}|_X`, then under the hypotheses of Theorem 1(i) the spectrum $\sigma(S)$ is
rotationally invariant. -/
theorem corollary_1_subnormal_rotInvariant {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (X : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hX_cl : IsClosed (X : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))))
    (hX_inv : ∀ x ∈ X, discreteHausdorffOp 2 c A hc hA x ∈ X)
    (hmin :
      let _ : CompleteSpace X := hX_cl.completeSpace_coe
      ((discreteHausdorffOp 2 c A hc hA).restrict hX_inv).IsMinimalNormalExtension
        X.subtypeₗᵢ (discreteHausdorffOp 2 c A hc hA)) :
    let _ : CompleteSpace X := hX_cl.completeSpace_coe
    IsRotationallyInvariant (spectrum ℂ ((discreteHausdorffOp 2 c A hc hA).restrict hX_inv)) := by
  have : CompleteSpace X := hX_cl.completeSpace_coe
  exact IsMinimalNormalExtension.isRotationallyInvariant_spectrum hmin
    (theorem_1_i c A hc hA Q a hQ hdiag ν hlin)

/-- **Corollary 2**: under the hypotheses of Theorem 1(i), if $\mathcal{H}_{c, A} \ne 0$, then
$\mathcal{H}_{c, A}$ is not self-adjoint. -/
theorem corollary_2_not_isSelfAdjoint {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0) :
    ¬ IsSelfAdjoint (discreteHausdorffOp 2 c A hc hA) := by
  intro hsa
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  let H := discreteHausdorffOp 2 c A hc hA
  have hcomm := (isSymm_and_commute_of_orthogonal_diag hQ hdiag).2
  have hnorm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
  have hsr := norm_discreteHausdorffOp_eq_sSup_norm_spectrum c A hc hA hcomm
  have hex_nz : ∃ z ∈ spectrum ℂ H, z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsup_le : sSup (norm '' spectrum ℂ H) ≤ 0 := by
      refine csSup_le ((spectrum.nonempty H).image norm) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hall z hz, norm_zero]
    change ‖H‖ = sSup (norm '' spectrum ℂ H) at hsr
    linarith
  obtain ⟨z, hz, hz_ne⟩ := hex_nz
  have hIz : Complex.I * z ∈ spectrum ℂ H :=
    ((theorem_1_i c A hc hA Q a hQ hdiag ν hlin).mem_iff
      (by simp : ‖Complex.I‖ = 1) z).mpr hz
  have hz_eq := hsa.mem_spectrum_eq_re hz
  have hIz_eq := hsa.mem_spectrum_eq_re hIz
  have him1 : z.im = 0 := by
    have := congrArg Complex.im hz_eq
    simpa using this
  have him2 : z.re = 0 := by
    have := congrArg Complex.im hIz_eq
    simpa using this
  exact hz_ne (Complex.ext him2 him1)

private lemma exists_nonzero_mem_spectrum_of_ne_zero {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (hcomm : ∀ j k : ℤ, Commute (A j) (A k))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0) :
    ∃ z ∈ spectrum ℂ (discreteHausdorffOp 2 c A hc hA), z ≠ 0 := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  let H := discreteHausdorffOp 2 c A hc hA
  have hnorm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
  have hsr := norm_discreteHausdorffOp_eq_sSup_norm_spectrum c A hc hA hcomm
  by_contra hall
  push Not at hall
  have hsup_le : sSup (norm '' spectrum ℂ H) ≤ 0 := by
    refine csSup_le ((spectrum.nonempty H).image norm) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hall z hz, norm_zero]
  change ‖H‖ = sSup (norm '' spectrum ℂ H) at hsr
  linarith

/-- **Corollary 3** (`\label{Weyl}`): if $\mathcal{H}_{c, A} \ne 0$ and the hypotheses of Theorem
1(i) hold, then $\sigma_{ew}(\mathcal{H}_{c, A}) = \sigma(\mathcal{H}_{c, A})$ when
$0 \notin \pi_{00}(\mathcal{H}_{c, A})$ and $\sigma(\mathcal{H}_{c, A}) \setminus \{0\}$ otherwise;
moreover $\sigma_{ew}(\mathcal{H}_{c, A})$ is rotationally invariant and contains a nonzero
spectral point. -/
theorem corollary_3_weylSpectrum {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0) :
    let H := discreteHausdorffOp 2 c A hc hA
    ((0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ H → weylSpectrum ℂ H = spectrum ℂ H) ∧
      ((0 : ℂ) ∈ isolatedFiniteEigenvalues ℂ H →
        weylSpectrum ℂ H = spectrum ℂ H \ ({0} : Set ℂ)) ∧
      IsRotationallyInvariant (weylSpectrum ℂ H) ∧
      (weylSpectrum ℂ H \ ({0} : Set ℂ)).Nonempty := by
  intro H
  have hcomm := (isSymm_and_commute_of_orthogonal_diag hQ hdiag).2
  have hH_norm : IsStarNormal H := isStarNormal_discreteHausdorffOp c A hc hA hcomm
  have hrot := theorem_1_i c A hc hA Q a hQ hdiag ν hlin
  have hpi := isolatedFiniteEigenvalues_subset_zero_of_isRotationallyInvariant H hrot
  have hweyl := weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal hH_norm
  have hnot : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ H → weylSpectrum ℂ H = spectrum ℂ H := by
    intro h0
    have hempty : isolatedFiniteEigenvalues ℂ H = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ h0 ((Set.mem_singleton_iff.mp (hpi hz)) ▸ hz)
    rw [hweyl, hempty, Set.sdiff_empty]
  have hmem : (0 : ℂ) ∈ isolatedFiniteEigenvalues ℂ H →
      weylSpectrum ℂ H = spectrum ℂ H \ ({0} : Set ℂ) := by
    intro h0
    have hsing : isolatedFiniteEigenvalues ℂ H = ({0} : Set ℂ) :=
      Set.Subset.antisymm hpi (Set.singleton_subset_iff.mpr h0)
    rw [hweyl, hsing]
  have hweyl_rot : IsRotationallyInvariant (weylSpectrum ℂ H) := by
    by_cases h0 : (0 : ℂ) ∈ isolatedFiniteEigenvalues ℂ H
    · rw [hmem h0]
      exact hrot.sdiff_zero
    · rw [hnot h0]
      exact hrot
  have hweyl_nz : (weylSpectrum ℂ H \ ({0} : Set ℂ)).Nonempty := by
    obtain ⟨z, hz_spec, hz0⟩ := exists_nonzero_mem_spectrum_of_ne_zero c A hc hA hcomm hH_ne
    have hz_not_pi : z ∉ isolatedFiniteEigenvalues ℂ H := fun h ↦
      hz0 (Set.mem_singleton_iff.mp (hpi h))
    refine ⟨z, ⟨?_, hz0⟩⟩
    rw [hweyl]
    exact ⟨hz_spec, hz_not_pi⟩
  exact ⟨hnot, hmem, hweyl_rot, hweyl_nz⟩

end RemarksAndFirstCorollaries

section PosAndNegCorollaries

/-- **Rank-1 compact perturbation counterexample**: for any bounded operator `T` on a nontrivial
complex Hilbert space `E`, there exists a rank-1 compact operator `K` such that
`spectrum ℂ (T + K) ≠ spectrum ℂ T` (namely `‖T‖ + 1` becomes an eigenvalue of `T + K`). -/
theorem exists_rankOne_compact_spectrum_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) :
    ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ LinearMap.HasFiniteRange K.toLinearMap ∧
      spectrum ℂ (T + K) ≠ spectrum ℂ T := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let v : E := ((‖x₀‖ : ℂ)⁻¹) • x₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hx_pos.ne']
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  let μ : ℂ := ((‖T‖ + 1 : ℝ) : ℂ)
  let K : E →L[ℂ] E := (innerSL ℂ v).smulRight (μ • v - T v)
  have hK_fin : LinearMap.HasFiniteRange K.toLinearMap := by
    have hle : LinearMap.range K.toLinearMap ≤ Submodule.span ℂ {μ • v - T v} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have : FiniteDimensional ℂ (LinearMap.range K.toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  have hK_cpt : IsCompactOperator K := hK_fin.isCompactOperator
  have hKv : K v = μ • v - T v := by
    change ⟪v, v⟫_ℂ • (μ • v - T v) = μ • v - T v
    rw [inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hTKv : (T + K) v = μ • v := by
    rw [add_apply, hKv, add_sub_cancel]
  have hμ_mem : μ ∈ spectrum ℂ (T + K) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have h0 : (μ • (1 : E →L[ℂ] E) - (T + K)) v = 0 := by
      simp [sub_apply, hTKv]
    exact hv_ne ((isUnit_iff_bijective.mp hu).1 (h0.trans (map_zero _).symm))
  have hμ_not : μ ∉ spectrum ℂ T := by
    intro hmem
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hle := (spectrum.norm_le_norm_mul_of_mem hmem).trans
      (mul_le_of_le_one_right (norm_nonneg T) h1)
    have hnorm_μ : ‖μ‖ = ‖T‖ + 1 := by
      dsimp only [μ]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨K, hK_cpt, hK_fin, fun h ↦ hμ_not (h ▸ hμ_mem)⟩

private lemma annulus_eq_closure_range_of_rotInvariant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    {C : ℝ} (hcont : Continuous φ) (hbdd : ∀ s, ‖φ s‖ ≤ C)
    (hcpt : IsCompact (closure (Set.range φ)))
    (hrot : IsRotationallyInvariant (closure (Set.range φ))) :
    closure (Set.range φ) =
      {ζ : ℂ | (⨅ s : EuclideanSpace ℝ (Fin d), ‖φ s‖) ≤ ‖ζ‖ ∧
        ‖ζ‖ ≤ ⨆ s : EuclideanSpace ℝ (Fin d), ‖φ s‖} := by
  let r : ℝ := ⨅ s : EuclideanSpace ℝ (Fin d), ‖φ s‖
  let R : ℝ := ⨆ s : EuclideanSpace ℝ (Fin d), ‖φ s‖
  let S_n : Set ℝ := Set.range fun s : EuclideanSpace ℝ (Fin d) ↦ ‖φ s‖
  have hS_ne : S_n.Nonempty := ⟨‖φ 0‖, 0, rfl⟩
  have hS_bl : BddBelow S_n := ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩
  have hS_ba : BddAbove S_n := ⟨C, by rintro _ ⟨s, rfl⟩; exact hbdd s⟩
  have hr_le : ∀ s, r ≤ ‖φ s‖ := fun s ↦ ciInf_le hS_bl s
  have hR_ge : ∀ s, ‖φ s‖ ≤ R := fun s ↦ le_ciSup hS_ba s
  refine Set.Subset.antisymm ?_ ?_
  · have hclosed : IsClosed {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine closure_minimal ?_ hclosed
    rintro _ ⟨s, rfl⟩
    exact ⟨hr_le s, hR_ge s⟩
  · intro ζ ⟨hζ_ge, hζ_le⟩
    have hr_mem : r ∈ closure S_n := csInf_mem_closure hS_ne hS_bl
    have hR_mem : R ∈ closure S_n := csSup_mem_closure hS_ne hS_ba
    have hconn : IsPreconnected (closure S_n) :=
      (isPreconnected_range (hcont.norm)).closure
    have hIcc : Set.Icc r R ⊆ closure S_n := hconn.Icc_subset hr_mem hR_mem
    have hnorm_mem : ‖ζ‖ ∈ closure S_n := hIcc ⟨hζ_ge, hζ_le⟩
    have himg_closed : IsClosed (norm '' closure (Set.range φ)) :=
      (hcpt.image continuous_norm).isClosed
    have hsub_img : S_n ⊆ norm '' closure (Set.range φ) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨φ s, subset_closure ⟨s, rfl⟩, rfl⟩
    have hcl_sub : closure S_n ⊆ norm '' closure (Set.range φ) :=
      closure_minimal hsub_img himg_closed
    obtain ⟨w, hw_cl, hw_norm⟩ := hcl_sub hnorm_mem
    by_cases hζ0 : ‖ζ‖ = 0
    · have hw0 : w = 0 := norm_eq_zero.mp (hw_norm.trans hζ0)
      have hζ_zero : ζ = 0 := norm_eq_zero.mp hζ0
      simpa [hζ_zero, hw0] using hw_cl
    · have hw_ne : w ≠ 0 := fun h0 ↦ hζ0 (by rw [← hw_norm, h0, norm_zero])
      let η : ℂ := ζ * w⁻¹
      have hη_norm : ‖η‖ = 1 := by
        rw [norm_mul, norm_inv, hw_norm, mul_inv_cancel₀ hζ0]
      have hηw : η * w = ζ := by
        dsimp only [η]
        rw [mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
      rw [← hηw]
      exact (hrot.mem_iff hη_norm w).mpr hw_cl

/-- **Corollary 4** (`\label{Pos}`, `\eqref{sp:pos}`): under the assumptions of Theorem 1(i), if
every $A(k)$ is positive definite and $\mathcal{H}_{c, A} \ne 0$, then:
1. $\sigma(\mathcal{H}_{c, A})$ is the annulus or disc
   $\{\zeta \in \mathbb{C} : \inf_{\mathbb{R}^d} |\varphi| \le |\zeta| \le
   \sup_{\mathbb{R}^d} |\varphi|\}$,
2. $\|\mathcal{H}_{c, A}\| = \sup_{\mathbb{R}^d} |\varphi|$,
3. $\sigma_{ew}(\mathcal{H}_{c, A}) = \sigma(\mathcal{H}_{c, A})$, and
4. (compact-perturbation repair) $\sigma_{ew}(\mathcal{H}_{c, A} + K) =
   \sigma(\mathcal{H}_{c, A})$ for every compact operator `K`. -/
theorem corollary_4_posDef {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hPos : ∀ k : ℤ, (A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0) :
    let H := discreteHausdorffOp 2 c A hc hA
    let r : ℝ := ⨅ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖
    let R : ℝ := ⨆ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖
    spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} ∧
      ‖H‖ = R ∧
      weylSpectrum ℂ H = spectrum ℂ H ∧
      ∀ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        IsCompactOperator K → weylSpectrum ℂ (H + K) = spectrum ℂ H := by
  intro H r R
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  obtain ⟨hspec_cl, hnorm_eq⟩ :=
    spectrum_discreteHausdorffOp_of_posDef c A hc hA hPos Q a hQ hdiag
  have hrot_H := theorem_1_i c A hc hA Q a hQ hdiag ν hlin
  have hrot_cl : IsRotationallyInvariant (closure (Set.range (scalarSymbol c a))) := by
    rw [← hspec_cl]
    exact hrot_H
  have hspec_ann : spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    rw [hspec_cl]
    exact annulus_eq_closure_range_of_rotInvariant (scalarSymbol c a)
      (continuous_scalarSymbol hc') (norm_scalarSymbol_le hc')
      (hspec_cl ▸ spectrum.isCompact H) hrot_cl
  have h0_not_pi : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ H := by
    intro h0
    have hR_pos : 0 < R := by
      dsimp only [R]
      rw [← hnorm_eq]
      exact norm_pos_iff.mpr hH_ne
    have hr_le_R : r ≤ R := by
      have hbdd_l : BddBelow (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦ ‖scalarSymbol c a s‖) :=
        ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩
      have hbdd_u : BddAbove (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦ ‖scalarSymbol c a s‖) :=
        ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)),
          by rintro _ ⟨s, rfl⟩; exact norm_scalarSymbol_le hc' s⟩
      exact (ciInf_le hbdd_l 0).trans (le_ciSup hbdd_u 0)
    by_cases hr0 : 0 < r
    · have h0_spec := (mem_isolatedFiniteEigenvalues_iff.mp h0).1
      rw [hspec_ann] at h0_spec
      simp only [Set.mem_ofPred_eq, norm_zero] at h0_spec
      linarith
    · have hr_zero : r = 0 := le_antisymm (not_lt.mp hr0) (le_ciInf fun _ ↦ norm_nonneg _)
      rw [mem_isolatedFiniteEigenvalues_iff] at h0
      apply h0.2.1
      rw [accPt_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
      let t : ℝ := min (ε / 2) R
      have ht_pos : 0 < t := lt_min (half_pos hε) hR_pos
      have ht_mem : (t : ℂ) ∈ spectrum ℂ H := by
        rw [hspec_ann, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          hr_zero]
        exact ⟨ht_pos.le, min_le_right _ _⟩
      have ht_dist : dist (t : ℂ) 0 < ε := by
        rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      exact ⟨(t : ℂ), ⟨hUε ht_dist, ht_mem⟩, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
  have hweyl : weylSpectrum ℂ H = spectrum ℂ H :=
    (corollary_3_weylSpectrum c A hc hA Q a hQ hdiag ν hlin hH_ne).1 h0_not_pi
  refine ⟨hspec_ann, hnorm_eq, hweyl, fun K hK ↦ ?_⟩
  rw [weylSpectrum_add_of_isCompactOperator H hK, hweyl]

/-- Rank-1 compact counterexample showing literal `σ(H_{c,A} + K) = σ(H_{c,A})` fails in
Corollary 4 (`Pos`). -/
theorem corollary_4_compact_perturbation_counterexample {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    let H := discreteHausdorffOp 2 c A hc hA
    ∃ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      IsCompactOperator K ∧ spectrum ℂ (H + K) ≠ spectrum ℂ H := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  obtain ⟨K, hK_cpt, _, hne⟩ :=
    exists_rankOne_compact_spectrum_ne (discreteHausdorffOp 2 c A hc hA)
  exact ⟨K, hK_cpt, hne⟩

/-- **Corollary 5** (`\label{Neg}`): under the assumptions of Theorem 1(i) with `d ≥ 1`, if every
$A(k)$ is negative definite and $\mathcal{H}_{c, A} \ne 0$, then:
1. $\sigma(\mathcal{H}_{c, A})$ is the annulus or disc
   $\{\zeta \in \mathbb{C} : \inf_{\mathbb{R}^d} |\varphi| \le |\zeta| \le
   \sup_{\mathbb{R}^d} |\varphi|\}$,
2. $\|\mathcal{H}_{c, A}\| = \sup_{\mathbb{R}^d} |\varphi|$,
3. $\sigma_{ew}(\mathcal{H}_{c, A}) = \sigma(\mathcal{H}_{c, A})$, and
4. (compact-perturbation repair) $\sigma_{ew}(\mathcal{H}_{c, A} + K) =
   \sigma(\mathcal{H}_{c, A})$ for every compact operator `K`. -/
theorem corollary_5_negDef {d : ℕ} [NeZero d] (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hNeg : ∀ k : ℤ, (-A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0) :
    let H := discreteHausdorffOp 2 c A hc hA
    let r : ℝ := ⨅ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖
    let R : ℝ := ⨆ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c a s‖
    spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} ∧
      ‖H‖ = R ∧
      weylSpectrum ℂ H = spectrum ℂ H ∧
      ∀ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        IsCompactOperator K → weylSpectrum ℂ (H + K) = spectrum ℂ H := by
  intro H r R
  let hc_neg := (hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc
  let hA_neg : ∀ k : ℤ, (-A k).det ≠ 0 := fun k ↦ by simp [Matrix.det_neg, hA k]
  let H_neg := discreteHausdorffOp 2 c (fun k ↦ -A k) hc_neg hA_neg
  have hdiag_neg : ∀ k : ℤ, Qᵀ * (-A k) * Q = Matrix.diagonal (-a k) := fun k ↦ by
    rw [Matrix.mul_neg, Matrix.neg_mul, hdiag k, Matrix.diagonal_neg]
    rfl
  have hlin_neg : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |(-a) k ν|) := by
    simpa [abs_neg] using hlin
  have hH_neg_ne : H_neg ≠ 0 := by
    intro h0
    apply hH_ne
    rw [discreteHausdorffOp_eq_neg_matrices_comp_parityOp]
    change H_neg.comp parityOp = 0
    rw [h0, ContinuousLinearMap.zero_comp]
  have hpos_cor := corollary_4_posDef c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a) hQ hdiag_neg
    ν hlin_neg hH_neg_ne
  have hscalar_neg : ∀ s, scalarSymbol c (-a) s = scalarSymbol c a s := fun s ↦ by
    rw [scalarSymbol_def, scalarSymbol_def]
    refine tsum_congr fun k ↦ ?_
    have hwt : symbolWeight ((-a) k) = symbolWeight (a k) := by
      simp [symbolWeight_def, abs_neg]
    have hlog : logAbsVec ((-a) k) = logAbsVec (a k) := by
      ext i; simp [logAbsVec_apply, abs_neg]
    rw [scalarSymbolTerm_def, scalarSymbolTerm_def, hwt, hlog]
  have hr_eq : (⨅ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c (-a) s‖) = r := by
    dsimp only [r]
    simp_rw [hscalar_neg]
  have hR_eq : (⨆ s : EuclideanSpace ℝ (Fin d), ‖scalarSymbol c (-a) s‖) = R := by
    dsimp only [R]
    simp_rw [hscalar_neg]
  obtain ⟨hspec_neg, hnorm_neg, _, _⟩ := hpos_cor
  rw [hr_eq, hR_eq] at hspec_neg
  rw [hR_eq] at hnorm_neg
  have hspec_neg_eq :=
    (spectrum_discreteHausdorffOp_of_negDef c A hc hA hNeg Q a hQ hdiag).1
  have hspec_pos_eq :=
    (spectrum_discreteHausdorffOp_of_posDef c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a) hQ
      hdiag_neg).1
  have hcl_ann : closure (Set.range (scalarSymbol c a)) = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    have heq : scalarSymbol c (-a) = scalarSymbol c a := funext hscalar_neg
    rw [← heq, ← hspec_pos_eq, hspec_neg]
  have hneg_ann : -{ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    ext ζ
    simp [norm_neg]
  have hspec_ann : spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    change spectrum ℂ (discreteHausdorffOp 2 c A hc hA) = _
    rw [hspec_neg_eq, hcl_ann, hneg_ann, Set.union_self]
  have hnorm_H : ‖H‖ = R :=
    (spectrum_discreteHausdorffOp_of_negDef c A hc hA hNeg Q a hQ hdiag).2
  have h0_not_pi : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ H := by
    intro h0
    have hR_pos : 0 < R := by
      rw [← hnorm_H]
      exact norm_pos_iff.mpr hH_ne
    let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
    by_cases hr0 : 0 < r
    · have h0_spec := (mem_isolatedFiniteEigenvalues_iff.mp h0).1
      rw [hspec_ann] at h0_spec
      simp only [Set.mem_ofPred_eq, norm_zero] at h0_spec
      linarith
    · have hr_zero : r = 0 := le_antisymm (not_lt.mp hr0) (le_ciInf fun _ ↦ norm_nonneg _)
      rw [mem_isolatedFiniteEigenvalues_iff] at h0
      apply h0.2.1
      rw [accPt_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
      let t : ℝ := min (ε / 2) R
      have ht_pos : 0 < t := lt_min (half_pos hε) hR_pos
      have ht_mem : (t : ℂ) ∈ spectrum ℂ H := by
        rw [hspec_ann, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          hr_zero]
        exact ⟨ht_pos.le, min_le_right _ _⟩
      have ht_dist : dist (t : ℂ) 0 < ε := by
        rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      exact ⟨(t : ℂ), ⟨hUε ht_dist, ht_mem⟩, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
  have hweyl : weylSpectrum ℂ H = spectrum ℂ H :=
    (corollary_3_weylSpectrum c A hc hA Q a hQ hdiag ν hlin hH_ne).1 h0_not_pi
  refine ⟨hspec_ann, hnorm_H, hweyl, fun K hK ↦ ?_⟩
  rw [weylSpectrum_add_of_isCompactOperator H hK, hweyl]

end PosAndNegCorollaries

end Papers.arxiv_2307_03271
