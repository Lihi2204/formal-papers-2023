module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import Papers.arxiv_2310_08356.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Entropy Dissipation, Chapman–Enskog Expansions, and Collision Matrix Theory

Formalization of Sections 2–3 of Wissocq and Abgrall (`arXiv:2310.08356v1`), establishing the
domain-restricted thermodynamic entropy dissipation structure, kinetic rescaling, two-wave
Maxwellians, BGK and MRT Chapman–Enskog expansions, and real diagonalizability and non-negative
spectrum of the diffusivity and inverse collision-matrix operators (including singular `D`)
under entropy symmetrization and the subcharacteristic condition, under standard Lean axioms.

## Main declarations
- `spatial_dissipation_identity`, `spatial_dissipation_inequality`, `clausius_duhem_inequality`,
  `diffusionMatrix_similarity`, `diffusionMatrix_spectrum_nonneg_and_diagonalizable`.
- `kinetic_pde_retained_iff`, `kinetic_pde_adim_iff`, `twoWaveScalarMaxwellian_conservation`,
  `twoWaveScalarMaxwellian_flux`, `twoWaveScalarMaxwellian_unique`,
  `twoWaveScalarMaxwellian_strictMono_iff`, `twoWaveMaxwellian_conservation`,
  `twoWaveMaxwellian_flux`, `twoWaveMaxwellian_unique`, `twoWaveEulerMaxwellian_conservation`,
  `twoWaveEulerMaxwellian_flux`.
- `bgk_macroscopic_conservation`, `bgk_chapmanEnskog_identity`, `bgk_chapmanEnskog_expansion`,
  `posDef_mul_sub_sq_iff_spectralRadius_lt`, `scalar_subcharacteristic_pos_iff`,
  `scalar_bgk_relaxation_pos`.
- `blockProj_mul_blockCollisionMatrix`, `blockProj_mulVec_blockCollisionMatrix_eq_zero`,
  `mrt_macroscopic_conservation`, `twoWaveEulerMRT_equiv`, `blockCollisionMatrix_inv`,
  `blockProj_mul_kineticVelMatrix_mul_blockCollisionMatrix_inv`, `mrt_chapmanEnskog_identity`,
  `mrt_chapmanEnskog_expansion`, `mrt_conditionT_iff`, `nsDiffMatrix_det_zero`.
- `twoWave_diffusivityMatrix_diagonalization`, `twoWave_diffusivityMatrix_spectrum_and_isUnit`,
  `collision_posDef_of_monotone_subcharacteristic`,
  `collision_posSemidef_of_monotone_subcharacteristic`, `twoWaveMaxwellianBlock_monotone_iff`,
  `remark2_sharpness_asymmetric`, `subcharacteristic_diffusivity_pos_similarity`,
  `subcharacteristic_diffusivity_isUnit_and_spectrum_pos`, `posDef_left_mul_isSymm_iff`,
  `posDef_left_mul_posSemidef_iff`, `posDef_left_mul_posDef_iff`,
  `inv_collisionMatrix_similarity_and_spectrum`, `eps_inv_collisionMatrix_spectrum_nonneg`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, lines 119–611):
  - Section 2 (`Problem statement`): entropy dissipation, domain-restricted Clausius–Duhem
    inequality, and similarity/spectrum of `D`.
  - Section 2.1 (Remark 1, Examples 1–2): dimensionless rescaling and scalar/vector/Euler
    two-wave Maxwellians.
  - Section 2.2 (Example 3): BGK Chapman–Enskog expansion and scalar relaxation time.
  - Sections 3.1–3.2 (Example 4): MRT conservation, Example 4, MRT Chapman–Enskog expansion, and
    singularity of Navier–Stokes diffusion.
  - Section 3.3 (Example 5, Proposition 1, Remark 2, Corollary 1, Corollary 2): positivity of `K`,
    invertibility and positive spectrum of `m₂' - (f')²`, and non-negative real spectrum of
    `ε • Ωinv` (including singular `D`).

## Formalization notes
- `main6.tex:429,442`: Example 4 omits the wave-speed factor `a` before the spatial derivatives
  `∂ₓ (ρ₁, j₁, E₁)ᵀ` and `∂ₓ (ρ₂, j₂, E₂)ᵀ`; `twoWaveEulerMRT_equiv` states the exact component
  PDEs produced by `kineticVelMatrix ![-a, a] 3` with `-a • ∂ₓ F₁` and `+a • ∂ₓ F₂`.
- `main6.tex:526`: Example 5 prints `a² I_p + Q R² Q⁻¹` instead of `a² I_p - Q R² Q⁻¹` in the
  intermediate step; `twoWave_diffusivityMatrix_diagonalization` proves the true minus-sign
  identity matching `Q diag(a² - λ_i²) Q⁻¹`.
- `main6.tex:609`: the proof prose of Corollary 2 writes `P^{-1/2} D A_0 P^{-1/2}` (missing the
  inverse exponent on `A_0`), whereas the displayed equation on `main6.tex:607` has the true
  conjugate `P^{-1/2} (D A_0⁻¹) P^{-1/2}` proved in `inv_collisionMatrix_similarity_and_spectrum`.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Asymptotics Kronecker Matrix MatrixOrder Topology

/-! ### Private Calculus, Asymptotics, and Matrix-Spectrum Helpers -/

section Helpers

private lemma hasDerivAt_dotProduct {p : ℕ} {u v : ℝ → Fin p → ℝ} {du dv : Fin p → ℝ}
    {x : ℝ} (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun y ↦ u y ⬝ᵥ v y) (du ⬝ᵥ v x + u x ⬝ᵥ dv) x := by
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hv) i)

private lemma hasDerivAt_mulVec_const {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {v : ℝ → n → ℝ} {dv : n → ℝ} {x : ℝ} (hv : HasDerivAt v dv x) :
    HasDerivAt (fun y ↦ A *ᵥ v y) (A *ᵥ dv) x := by
  rw [hasDerivAt_pi]; intro i
  simpa [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ((hasDerivAt_pi.mp hv) j).const_mul (A i j)

private lemma deriv_mulVec_const {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) {v : ℝ → n → ℝ} {x : ℝ} (hv : DifferentiableAt ℝ v x) :
    deriv (fun y ↦ A *ᵥ v y) x = A *ᵥ deriv v x := by
  cases nonempty_fintype m; exact (hasDerivAt_mulVec_const A hv.hasDerivAt).deriv

private lemma hasDerivAt_fderiv_mulVec {p q : ℕ} {g : (Fin p → ℝ) → Fin q → ℝ}
    {J : Matrix (Fin q) (Fin p) ℝ} {u : ℝ → Fin p → ℝ} {x : ℝ}
    (hg : HasFDerivAt g J.mulVecLin.toContinuousLinearMap (u x)) (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun y ↦ g (u y)) (J *ᵥ deriv u x) x := by
  rw [hasDerivAt_pi]; intro i
  have hproj : HasFDerivAt (fun w : Fin p → ℝ ↦ g w i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin q) (φ := fun _ ↦ ℝ) i).comp
        J.mulVecLin.toContinuousLinearMap) (u x) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin q) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp (u x) hg
  simpa [Function.comp_def, Matrix.mulVecLin_apply] using hproj.comp_hasDerivAt x hu.hasDerivAt

private lemma norm_mulVec_le_of_entry_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card n : ℝ) * C * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : n, A i j * v j| ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, C * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (abs_nonneg _) hC
    _ = (Fintype.card n : ℝ) * C * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma mulVec_isBigO_id {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {g : ℝ → n → ℝ} (hg : g =O[𝓝 0] id) :
    (fun ε ↦ A *ᵥ g ε) =O[𝓝 0] id := by
  set C : ℝ := ∑ i : m, ∑ j : n, |A i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : ∀ i j, |A i j| ≤ C := fun i j ↦
    (Finset.single_le_sum (f := fun k ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun r ↦ ∑ k : n, |A r k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hg.bound
  refine Asymptotics.IsBigO.of_bound ((Fintype.card n : ℝ) * C * c) ?_
  filter_upwards [hc] with ε hε
  calc ‖A *ᵥ g ε‖ ≤ (Fintype.card n : ℝ) * C * ‖g ε‖ := norm_mulVec_le_of_entry_le hC hA (g ε)
    _ ≤ (Fintype.card n : ℝ) * C * (c * ‖id ε‖) := by gcongr
    _ = _ := by ring

private lemma diagonal_const {n : Type*} [DecidableEq n] (c : ℝ) :
    Matrix.diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℝ) := by
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma sqrt_transpose_and_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A ∧ ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
  have h : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  exact ⟨h, by rw [Matrix.transpose_nonsing_inv, h]⟩

private lemma coe_units_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (u : (Matrix n n R)ˣ) : Units.val u⁻¹ = (Units.val u)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm

private lemma unit_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : IsUnit Q) : ∃ u : (Matrix n n ℝ)ˣ, Units.val u = Q ∧ Units.val u⁻¹ = Q⁻¹ :=
  ⟨hQ.unit, rfl, coe_units_inv hQ.unit⟩

private lemma spectrum_real_conj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : IsUnit S) (B : Matrix n n ℝ) :
    spectrum ℝ (S * B * S⁻¹) = spectrum ℝ B := by
  obtain ⟨u, hu, hu_inv⟩ := unit_of_isUnit hS
  rw [← hu_inv, ← hu]; exact spectrum.units_conjugate (R := ℝ) (a := B) (u := u)

private lemma isHermitian_diag_conj {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∃ U : (Matrix n n ℝ)ˣ,
      B = U * Matrix.diagonal hB.eigenvalues * U⁻¹ ∧ Units.val U⁻¹ = star (Units.val U) := by
  let U0 : Matrix n n ℝ := hB.eigenvectorUnitary
  have hU_mul : U0 * star U0 = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hU_unit : IsUnit U0 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists_inv.mpr
      ⟨(star U0).det, by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]⟩
  have hU_inv : Units.val hU_unit.unit⁻¹ = star U0 :=
    (coe_units_inv hU_unit.unit).trans (Matrix.inv_eq_right_inv hU_mul)
  refine ⟨hU_unit.unit, ?_, hU_inv⟩
  have hspec := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) = Matrix.diagonal hB.eigenvalues :=
    rfl
  rw [hdiag] at hspec
  change B = U0 * Matrix.diagonal hB.eigenvalues * Units.val hU_unit.unit⁻¹
  rw [hU_inv]; exact hspec

private lemma matrixSpectralRadius_eq_of_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : IsUnit Q) (M : Matrix n n ℝ) :
    matrixSpectralRadius (Q * M * Q⁻¹) = matrixSpectralRadius M := by
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix Complex.ofRealHom
  obtain ⟨u, hu, hu_inv⟩ := unit_of_isUnit hQ
  let uℂ : (Matrix n n ℂ)ˣ := Units.map (φ : Matrix n n ℝ →* Matrix n n ℂ) u
  have hconj : (Q * M * Q⁻¹).map Complex.ofReal =
      Units.val uℂ * (M.map Complex.ofReal) * Units.val uℂ⁻¹ := by
    change φ (Q * M * Q⁻¹) = φ (Units.val u) * φ M * φ (Units.val u⁻¹)
    rw [hu, hu_inv, map_mul, map_mul]
  rw [matrixSpectralRadius_def, matrixSpectralRadius_def, hconj,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.units_conjugate]

private lemma matrixSpectralRadius_of_symm_lt_iff {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) {r : ℝ} (hr : 0 < r) :
    matrixSpectralRadius B < r ↔
      ∀ i : n, |(Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues i| < r := by
  have hB' : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  obtain ⟨U, hU, _⟩ := isHermitian_diag_conj hB'
  have hrad : matrixSpectralRadius B = matrixSpectralRadius (Matrix.diagonal hB'.eigenvalues) := by
    (conv_lhs => rw [hU]); rw [coe_units_inv U]; exact matrixSpectralRadius_eq_of_conj U.isUnit _
  have hdiag : (Matrix.diagonal hB'.eigenvalues).map Complex.ofReal =
      Matrix.diagonal (fun i ↦ (hB'.eigenvalues i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec_diag : spectrum ℂ (Matrix.diagonal (fun i : n ↦ (hB'.eigenvalues i : ℂ))) =
      Set.range (fun i : n ↦ (hB'.eigenvalues i : ℂ)) := spectrum_diagonal _
  rw [hrad, matrixSpectralRadius_def, spectralRadius_eq_of_unital, hdiag, hspec_diag]
  have hsup : (⨆ k ∈ Set.range (fun i : n ↦ (hB'.eigenvalues i : ℂ)), (‖k‖₊ : ENNReal)) =
      ⨆ i : n, (‖hB'.eigenvalues i‖₊ : ENNReal) := by
    refine le_antisymm (iSup₂_le fun k ⟨i, hi⟩ ↦ ?_) (iSup_le fun i ↦ ?_)
    · simpa [← hi] using le_iSup (fun j : n ↦ (‖hB'.eigenvalues j‖₊ : ENNReal)) i
    · simpa using le_iSup₂
        (f := fun k (_ : k ∈ Set.range fun i : n ↦ (hB'.eigenvalues i : ℂ)) ↦ (‖k‖₊ : ENNReal))
        (hB'.eigenvalues i : ℂ) ⟨i, rfl⟩
  rw [hsup]
  rcases isEmpty_or_nonempty n with _ | _
  · simp [hr]
  · have hne : (Finset.univ : Finset n).Nonempty := Finset.univ_nonempty
    let m : NNReal := Finset.univ.sup' hne fun i ↦ ‖hB'.eigenvalues i‖₊
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖hB'.eigenvalues i‖₊)
    have hsup' : (⨆ i : n, (‖hB'.eigenvalues i‖₊ : ENNReal)) = (m : ENNReal) := by
      refine le_antisymm (iSup_le fun i ↦ ENNReal.coe_le_coe.mpr
          (Finset.le_sup' (fun j ↦ ‖hB'.eigenvalues j‖₊) (Finset.mem_univ i))) ?_
      dsimp only [m]; rw [hi₀]; exact le_iSup (fun i ↦ (‖hB'.eigenvalues i‖₊ : ENNReal)) i₀
    rw [hsup', ENNReal.coe_toReal]
    constructor
    · intro hm i
      have hi : (‖hB'.eigenvalues i‖₊ : ℝ) ≤ m :=
        NNReal.coe_le_coe.mpr (Finset.le_sup' (fun j ↦ ‖hB'.eigenvalues j‖₊) (Finset.mem_univ i))
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hi hm
    · intro hall
      dsimp only [m]; rw [hi₀]; simpa [Real.norm_eq_abs] using hall i₀

private lemma symm_conj_by_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ J : Matrix n n ℝ} (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm) :
    (CFC.sqrt A₀ * J * (CFC.sqrt A₀)⁻¹).IsSymm := by
  set S := CFC.sqrt A₀
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀)
  have hS_sq : S * S = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  have hJA : Jᵀ * A₀ = A₀ * J := by
    have h := hAJ.eq
    rwa [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq] at h
  change (S * J * S⁻¹)ᵀ = S * J * S⁻¹
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (sqrt_transpose_and_inv A₀).2,
    (sqrt_transpose_and_inv A₀).1, ← Matrix.mul_assoc]
  calc S⁻¹ * Jᵀ * S = S⁻¹ * Jᵀ * (S * S * S⁻¹) := by
          rw [Matrix.mul_assoc S S S⁻¹, Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
    _ = S⁻¹ * (Jᵀ * A₀) * S⁻¹ := by rw [hS_sq]; simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (A₀ * J) * S⁻¹ := by rw [hJA]
    _ = (S⁻¹ * S) * S * J * S⁻¹ := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
    _ = S * J * S⁻¹ := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]

end Helpers

/-! ### Section 2: Clausius–Duhem Inequality and Spectrum of `D` -/

section Section2

/-- Pointwise spatial dissipation identity: for `v = gradη ∘ u` with positive-definite Hessian
`A₀ = v'(u)`, `v ⬝ᵥ ∂ₓ(D ∂ₓ u) = ∂ₓ(v ⬝ᵥ D ∂ₓ u) - (∂ₓ v) ⬝ᵥ (D * A₀⁻¹ *ᵥ ∂ₓ v)`. -/
theorem spatial_dissipation_identity {p : ℕ} {u : ℝ → Fin p → ℝ}
    {gradη : (Fin p → ℝ) → Fin p → ℝ} {D : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {A₀ : Matrix (Fin p) (Fin p) ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hgradη : HasFDerivAt gradη A₀.mulVecLin.toContinuousLinearMap (u x))
    (hq : DifferentiableAt ℝ (fun y ↦ D y *ᵥ deriv u y) x) (hA₀ : A₀.PosDef) :
    gradη (u x) ⬝ᵥ deriv (fun y ↦ D y *ᵥ deriv u y) x =
      deriv (fun y ↦ gradη (u y) ⬝ᵥ (D y *ᵥ deriv u y)) x -
        deriv (fun y ↦ gradη (u y)) x ⬝ᵥ ((D x * A₀⁻¹) *ᵥ deriv (fun y ↦ gradη (u y)) x) := by
  have hv_has := hasDerivAt_fderiv_mulVec hgradη hu
  have hv_eq : deriv (fun y ↦ gradη (u y)) x = A₀ *ᵥ deriv u x := hv_has.deriv
  have hprod := hasDerivAt_dotProduct hv_has hq.hasDerivAt
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have hinv : (D x * A₀⁻¹) *ᵥ deriv (fun y ↦ gradη (u y)) x = D x *ᵥ deriv u x := by
    rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc (D x) A₀⁻¹ A₀,
      Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one]
  rw [hprod.deriv, hinv, hv_eq]; ring

/-- Pointwise spatial dissipation inequality when `D * A₀⁻¹` is positive semidefinite. -/
theorem spatial_dissipation_inequality {p : ℕ} {u : ℝ → Fin p → ℝ}
    {gradη : (Fin p → ℝ) → Fin p → ℝ} {D : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {A₀ : Matrix (Fin p) (Fin p) ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hgradη : HasFDerivAt gradη A₀.mulVecLin.toContinuousLinearMap (u x))
    (hq : DifferentiableAt ℝ (fun y ↦ D y *ᵥ deriv u y) x) (hA₀ : A₀.PosDef)
    (hDA₀ : (D x * A₀⁻¹).PosSemidef) :
    gradη (u x) ⬝ᵥ deriv (fun y ↦ D y *ᵥ deriv u y) x ≤
      deriv (fun y ↦ gradη (u y) ⬝ᵥ (D y *ᵥ deriv u y)) x := by
  rw [spatial_dissipation_identity hu hgradη hq hA₀]
  have hnonneg : 0 ≤ deriv (fun y ↦ gradη (u y)) x ⬝ᵥ
      ((D x * A₀⁻¹) *ᵥ deriv (fun y ↦ gradη (u y)) x) := by
    simpa using hDA₀.dotProduct_mulVec_nonneg (deriv (fun y ↦ gradη (u y)) x)
  linarith

/-- Clausius–Duhem entropy dissipation inequality for time-differentiable and spatially $C^2$
solutions `u` with values in a state-space domain `S`, solving
`∂ₜ u + ∂ₓ (f u) = ∂ₓ (D u *ᵥ ∂ₓ u)` on `I × Ω` (`Ω` open), symmetrized on `S` by an entropy
`η` with positive-definite Hessian `A₀`, `(D w * (A₀ w)⁻¹).PosSemidef`, and entropy flux `g`
satisfying `(∇g)ᵀ = (∇η)ᵀ f'`. -/
theorem clausius_duhem_inequality {p : ℕ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    {S : Set (Fin p → ℝ)} {u : ℝ → ℝ → Fin p → ℝ} {f : (Fin p → ℝ) → Fin p → ℝ}
    {D : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    {η g : (Fin p → ℝ) → ℝ} {gradη : (Fin p → ℝ) → Fin p → ℝ}
    {A₀ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu_mem : ∀ t ∈ I, ∀ x ∈ Ω, u t x ∈ S)
    (hu_t : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_x : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u t y) Ω)
    (hf : ∀ w ∈ S, DifferentiableAt ℝ f w) (hD : ∀ w ∈ S, DifferentiableAt ℝ D w)
    (hη : ∀ w ∈ S, DifferentiableAt ℝ η w)
    (hη_grad : ∀ w ∈ S, ∀ z, fderiv ℝ η w z = gradη w ⬝ᵥ z)
    (hgradη : ∀ w ∈ S, HasFDerivAt gradη (A₀ w).mulVecLin.toContinuousLinearMap w)
    (hg : ∀ w ∈ S, DifferentiableAt ℝ g w)
    (hg_flux : ∀ w ∈ S, ∀ z, fderiv ℝ g w z = gradη w ⬝ᵥ fderiv ℝ f w z)
    (hA₀ : ∀ w ∈ S, (A₀ w).PosDef) (hDA₀ : ∀ w ∈ S, (D w * (A₀ w)⁻¹).PosSemidef)
    (hpde : ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ f (u t y)) x =
        deriv (fun y ↦ D (u t y) *ᵥ deriv (fun z ↦ u t z) y) x) :
    ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ η (u s x)) t + deriv (fun y ↦ g (u t y)) x -
        deriv (fun y ↦ gradη (u t y) ⬝ᵥ (D (u t y) *ᵥ deriv (fun z ↦ u t z) y)) x ≤ 0 := by
  intro t ht x hx
  have hw : u t x ∈ S := hu_mem t ht x hx
  have hu_t_at := hu_t t ht x hx
  have hu_x_at : DifferentiableAt ℝ (fun y ↦ u t y) x :=
    ((hu_x t ht).differentiableOn (by decide)).differentiableAt (hΩ.mem_nhds hx)
  have hdu_at : DifferentiableAt ℝ (deriv (fun y ↦ u t y)) x :=
    (((hu_x t ht).deriv_of_isOpen hΩ (m := 1) (by decide)).differentiableOn
      (by decide)).differentiableAt (hΩ.mem_nhds hx)
  have hq_at : DifferentiableAt ℝ (fun y ↦ D (u t y) *ᵥ deriv (fun z ↦ u t z) y) x := by
    rw [differentiableAt_pi]; intro i
    have hD_comp : DifferentiableAt ℝ (fun y ↦ D (u t y)) x := (hD (u t x) hw).comp x hu_x_at
    simpa [Matrix.mulVec, dotProduct] using DifferentiableAt.fun_sum
      fun j (_ : j ∈ Finset.univ) ↦
        DifferentiableAt.mul ((differentiableAt_pi.mp ((differentiableAt_pi.mp hD_comp) i)) j)
          ((differentiableAt_pi.mp hdu_at) j)
  have hη_deriv : deriv (fun s ↦ η (u s x)) t = gradη (u t x) ⬝ᵥ deriv (fun s ↦ u s x) t := by
    rw [← hη_grad (u t x) hw, ← Function.comp_def η (fun s ↦ u s x),
      fderiv_comp_deriv t (hη (u t x) hw) hu_t_at]
  have hg_deriv :
      deriv (fun y ↦ g (u t y)) x = gradη (u t x) ⬝ᵥ deriv (fun y ↦ f (u t y)) x := by
    rw [← Function.comp_def g (u t), fderiv_comp_deriv x (hg (u t x) hw) hu_x_at,
      hg_flux (u t x) hw, ← Function.comp_def f (u t),
      fderiv_comp_deriv x (hf (u t x) hw) hu_x_at]
  have hineq := spatial_dissipation_inequality hu_x_at (hgradη (u t x) hw) hq_at
    (hA₀ (u t x) hw) (hDA₀ (u t x) hw)
  have hsum : deriv (fun s ↦ η (u s x)) t + deriv (fun y ↦ g (u t y)) x =
      gradη (u t x) ⬝ᵥ deriv (fun y ↦ D (u t y) *ᵥ deriv (fun z ↦ u t z) y) x := by
    rw [hη_deriv, hg_deriv, ← dotProduct_add, hpde t ht x hx]
  linarith

/-- Similarity of `D` to `A₀^(1/2) * (D * A₀⁻¹) * A₀^(1/2)`. -/
theorem diffusionMatrix_similarity {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ D : Matrix n n ℝ} (hA₀ : A₀.PosDef) :
    D = (CFC.sqrt A₀)⁻¹ * (CFC.sqrt A₀ * (D * A₀⁻¹) * CFC.sqrt A₀) * CFC.sqrt A₀ := by
  set S := CFC.sqrt A₀
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀)
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have hS_sq : S * S = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  calc D = D * (A₀⁻¹ * A₀) := by rw [Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one]
    _ = (S⁻¹ * S) * (D * A₀⁻¹) * (S * S) := by
        rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul, hS_sq, Matrix.mul_assoc]
    _ = S⁻¹ * (S * (D * A₀⁻¹) * S) * S := by simp only [Matrix.mul_assoc]

/-- `D` has real non-negative spectrum and is diagonalizable over `ℝ` when `A₀.PosDef` and
`(D * A₀⁻¹).PosSemidef`. -/
theorem diffusionMatrix_spectrum_nonneg_and_diagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ D : Matrix n n ℝ} (hA₀ : A₀.PosDef) (hDA₀ : (D * A₀⁻¹).PosSemidef) :
    (∃ (Q : (Matrix n n ℝ)ˣ) (d : n → ℝ),
        (∀ i, 0 ≤ d i) ∧ D = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ D, 0 ≤ μ) := by
  set S := CFC.sqrt A₀
  have hS_unit : IsUnit S := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
  set B : Matrix n n ℝ := S * (D * A₀⁻¹) * S
  have hB_psd : B.PosSemidef := by
    have h := hDA₀.conjTranspose_mul_mul_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrt_transpose_and_inv A₀).1] at h
  obtain ⟨U, hB_diag, _⟩ := isHermitian_diag_conj hB_psd.isHermitian
  obtain ⟨s, hs, hs_inv⟩ := unit_of_isUnit hS_unit
  let v : (Matrix n n ℝ)ˣ := s⁻¹
  have hv : Units.val v = S⁻¹ := hs_inv
  have hv_inv : Units.val v⁻¹ = S := by simp [v, hs]
  have hD_v : D = Units.val v * B * Units.val v⁻¹ := by
    rw [hv, hv_inv]; exact diffusionMatrix_similarity hA₀
  have hD_diag : D = (v * U) * Matrix.diagonal hB_psd.isHermitian.eigenvalues * (v * U)⁻¹ := by
    rw [hD_v]; (conv_lhs => rw [hB_diag]); simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]
  refine ⟨⟨v * U, hB_psd.isHermitian.eigenvalues, fun i ↦ hB_psd.eigenvalues_nonneg i,
    hD_diag⟩, fun μ hμ ↦ ?_⟩
  have hspec : spectrum ℝ D = spectrum ℝ B := by
    rw [hD_v]; exact spectrum.units_conjugate (R := ℝ) (u := v)
  rw [hspec, hB_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  rcases hμ with ⟨i, rfl⟩; exact hB_psd.eigenvalues_nonneg i

end Section2

/-! ### Section 2.1: Kinetic Rescaling and Two-Wave Maxwellians -/

section Section2_1

/-- Algebraic equivalence between the dimensional relaxation time form and the Knudsen-rescaled
BGK kinetic equation for `ε = amax * τ / ℓ`. -/
theorem kinetic_pde_retained_iff {k p : ℕ} {a : Fin k → ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {F : ℝ → ℝ → Fin k × Fin p → ℝ}
    {amax ℓ τ ε : ℝ} (hamax : amax ≠ 0) (hℓ : ℓ ≠ 0) (hτ : τ ≠ 0)
    (hε : ε = amax * τ / ℓ) (t x : ℝ) :
    (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x =
        τ⁻¹ • (M (blockProj k p *ᵥ F t x) - F t x)) ↔
      (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x =
        ((amax / ℓ) * ε⁻¹) • (M (blockProj k p *ᵥ F t x) - F t x)) := by
  have hcoeff : τ⁻¹ = (amax / ℓ) * ε⁻¹ := by rw [hε]; field_simp
  rw [hcoeff]

/-- Equivalence between the dimensional and dimensionless BGK kinetic equations under
`t = θ * tstar`, `x = ℓ * xstar`, `θ = ℓ / amax`, `ε = amax * τ / ℓ`, and `Λ* = amax⁻¹ • Λ`. -/
theorem kinetic_pde_adim_iff {k p : ℕ} {a : Fin k → ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {F : ℝ → ℝ → Fin k × Fin p → ℝ}
    {amax ℓ τ θ ε tstar xstar : ℝ} (hamax : amax ≠ 0) (hℓ : ℓ ≠ 0) (hτ : τ ≠ 0)
    (hθ : θ = ℓ / amax) (hε : ε = amax * τ / ℓ)
    (hFt : DifferentiableAt ℝ (fun s ↦ F s (ℓ * xstar)) (θ * tstar))
    (hFx : DifferentiableAt ℝ (fun y ↦ F (θ * tstar) y) (ℓ * xstar)) :
    (deriv (fun s ↦ F s (ℓ * xstar)) (θ * tstar) +
        kineticVelMatrix a p *ᵥ deriv (fun y ↦ F (θ * tstar) y) (ℓ * xstar) =
          τ⁻¹ • (M (blockProj k p *ᵥ F (θ * tstar) (ℓ * xstar)) -
            F (θ * tstar) (ℓ * xstar))) ↔
      (deriv (fun s ↦ F (θ * s) (ℓ * xstar)) tstar +
        (amax⁻¹ • kineticVelMatrix a p) *ᵥ deriv (fun y ↦ F (θ * tstar) (ℓ * y)) xstar =
          ε⁻¹ • (M (blockProj k p *ᵥ F (θ * tstar) (ℓ * xstar)) -
            F (θ * tstar) (ℓ * xstar))) := by
  have hθ_ne : θ ≠ 0 := by rw [hθ]; exact div_ne_zero hℓ hamax
  have ht_chain : deriv (fun s ↦ F (θ * s) (ℓ * xstar)) tstar =
      θ • deriv (fun s ↦ F s (ℓ * xstar)) (θ * tstar) := by
    simpa [Function.comp_def, mul_comm] using
      (hFt.hasDerivAt.scomp tstar ((hasDerivAt_id tstar).const_mul θ)).deriv
  have hx_chain : deriv (fun y ↦ F (θ * tstar) (ℓ * y)) xstar =
      ℓ • deriv (fun y ↦ F (θ * tstar) y) (ℓ * xstar) := by
    simpa [Function.comp_def, mul_comm] using
      (hFx.hasDerivAt.scomp xstar ((hasDerivAt_id xstar).const_mul ℓ)).deriv
  rw [ht_chain, hx_chain, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  have hlam : amax⁻¹ * ℓ = θ := by rw [hθ]; ring
  have hrhs : ε⁻¹ = θ * τ⁻¹ := by rw [hε, hθ]; field_simp
  rw [hlam, hrhs, ← smul_add, ← smul_smul]
  exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective _ hθ_ne h⟩

/-- Scalar two-wave Maxwellian conservation: `M₁ + M₂ = u`. -/
theorem twoWaveScalarMaxwellian_conservation (f : ℝ → ℝ) (a u : ℝ) :
    twoWaveScalarMaxwellian f a u 0 + twoWaveScalarMaxwellian f a u 1 = u := by
  simp only [twoWaveScalarMaxwellian_zero, twoWaveScalarMaxwellian_one]; ring

/-- Scalar two-wave Maxwellian flux consistency: `a * (-M₁ + M₂) = f u`. -/
theorem twoWaveScalarMaxwellian_flux (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    a * (-twoWaveScalarMaxwellian f a u 0 + twoWaveScalarMaxwellian f a u 1) = f u := by
  simp only [twoWaveScalarMaxwellian_zero, twoWaveScalarMaxwellian_one]; field_simp; ring

/-- Uniqueness of the scalar two-wave Maxwellian from conservation and flux consistency. -/
theorem twoWaveScalarMaxwellian_unique (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (u : ℝ)
    {M : Fin 2 → ℝ} (hcons : M 0 + M 1 = u) (hflux : a * (-M 0 + M 1) = f u) :
    M = twoWaveScalarMaxwellian f a u := by
  have hsub : -M 0 + M 1 = f u / a := (eq_div_iff ha).mpr (by linarith)
  have h0 : M 0 = twoWaveScalarMaxwellian f a u 0 := by rw [twoWaveScalarMaxwellian_zero]; linarith
  have h1 : M 1 = twoWaveScalarMaxwellian f a u 1 := by rw [twoWaveScalarMaxwellian_one]; linarith
  ext i; fin_cases i <;> assumption

/-- Strict monotonicity of the scalar two-wave Maxwellian holds if and only if `|f'(u)| < a`. -/
theorem twoWaveScalarMaxwellian_strictMono_iff {f : ℝ → ℝ} {a u : ℝ} (ha : 0 < a)
    (hf : DifferentiableAt ℝ f u) :
    (0 < deriv (fun v ↦ twoWaveScalarMaxwellian f a v 0) u ∧
        0 < deriv (fun v ↦ twoWaveScalarMaxwellian f a v 1) u) ↔ |deriv f u| < a := by
  have h0 : HasDerivAt (fun v ↦ (v - f v / a) / 2) ((1 - deriv f u / a) / 2) u :=
    ((hasDerivAt_id u).sub (hf.hasDerivAt.div_const a)).div_const 2
  have h1 : HasDerivAt (fun v ↦ (v + f v / a) / 2) ((1 + deriv f u / a) / 2) u :=
    ((hasDerivAt_id u).add (hf.hasDerivAt.div_const a)).div_const 2
  simp only [twoWaveScalarMaxwellian_zero, twoWaveScalarMaxwellian_one,
    h0.deriv, h1.deriv, abs_lt]
  refine ⟨fun ⟨hm0, hm1⟩ ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · have hlt1 : deriv f u / a < 1 := by linarith
    have hgt1 : -1 < deriv f u / a := by linarith
    exact ⟨by linarith [(lt_div_iff₀ ha).mp hgt1], (div_lt_one ha).mp hlt1⟩
  · have hlt1 : deriv f u / a < 1 := (div_lt_one ha).mpr hr
    have hgt1 : -1 < deriv f u / a := (lt_div_iff₀ ha).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Vector two-wave Maxwellian conservation: `ℙ *ᵥ M(u) = u`. -/
theorem twoWaveMaxwellian_conservation {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ))
    (a : ℝ) (u : Fin p → ℝ) :
    blockProj 2 p *ᵥ twoWaveMaxwellian f a u = u := by
  ext l; simp only [blockProj_mulVec, Fin.sum_univ_two, twoWaveMaxwellian_zero,
    twoWaveMaxwellian_one]; ring

/-- Vector two-wave Maxwellian flux consistency: `ℙ *ᵥ (Λ *ᵥ M(u)) = f(u)`. -/
theorem twoWaveMaxwellian_flux {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ))
    {a : ℝ} (ha : a ≠ 0) (u : Fin p → ℝ) :
    blockProj 2 p *ᵥ (kineticVelMatrix ![-a, a] p *ᵥ twoWaveMaxwellian f a u) = f u := by
  ext l; simp only [blockProj_mulVec, Fin.sum_univ_two, kineticVelMatrix_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoWaveMaxwellian_zero, twoWaveMaxwellian_one]
  field_simp; ring

/-- Uniqueness of the vector two-wave Maxwellian from conservation and flux consistency. -/
theorem twoWaveMaxwellian_unique {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ))
    {a : ℝ} (ha : a ≠ 0) (u : Fin p → ℝ) {M : Fin 2 × Fin p → ℝ}
    (hcons : blockProj 2 p *ᵥ M = u)
    (hflux : blockProj 2 p *ᵥ (kineticVelMatrix ![-a, a] p *ᵥ M) = f u) :
    M = twoWaveMaxwellian f a u := by
  ext ⟨r, l⟩
  have h1 := congrFun hcons l
  have h2 := congrFun hflux l
  simp only [blockProj_mulVec, Fin.sum_univ_two, kineticVelMatrix_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  have hsub : -M (0, l) + M (1, l) = a⁻¹ * f u l := by
    have : a * (-M (0, l) + M (1, l)) = f u l := by linarith
    rw [← this]; field_simp
  have h0 : M (0, l) = twoWaveMaxwellian f a u (0, l) := by rw [twoWaveMaxwellian_zero]; linarith
  have h1' : M (1, l) = twoWaveMaxwellian f a u (1, l) := by rw [twoWaveMaxwellian_one]; linarith
  fin_cases r <;> assumption

/-- Specialization of two-wave Maxwellian conservation to the 1D compressible Euler flux. -/
theorem twoWaveEulerMaxwellian_conservation (γ a : ℝ) (u : Fin 3 → ℝ) :
    blockProj 2 3 *ᵥ twoWaveMaxwellian (eulerFlux γ) a u = u :=
  twoWaveMaxwellian_conservation (eulerFlux γ) a u

/-- Specialization of two-wave Maxwellian flux consistency to the 1D compressible Euler flux,
including mass, momentum, and energy flux components. -/
theorem twoWaveEulerMaxwellian_flux (γ : ℝ) {a : ℝ} (ha : a ≠ 0) (u : Fin 3 → ℝ) :
    blockProj 2 3 *ᵥ (kineticVelMatrix ![-a, a] 3 *ᵥ twoWaveMaxwellian (eulerFlux γ) a u) =
        eulerFlux γ u ∧
      a * (-twoWaveMaxwellian (eulerFlux γ) a u (0, 0) +
          twoWaveMaxwellian (eulerFlux γ) a u (1, 0)) = u 1 ∧
      a * (-twoWaveMaxwellian (eulerFlux γ) a u (0, 1) +
          twoWaveMaxwellian (eulerFlux γ) a u (1, 1)) =
        u 1 ^ 2 / u 0 + eulerPressure γ u ∧
      a * (-twoWaveMaxwellian (eulerFlux γ) a u (0, 2) +
          twoWaveMaxwellian (eulerFlux γ) a u (1, 2)) =
        (u 2 + eulerPressure γ u) * u 1 / u 0 := by
  have hflux := twoWaveMaxwellian_flux (eulerFlux γ) ha u
  have h0 := congrFun hflux 0; have h1 := congrFun hflux 1; have h2 := congrFun hflux 2
  simp only [blockProj_mulVec, Fin.sum_univ_two, kineticVelMatrix_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, eulerFlux_zero, eulerFlux_one, eulerFlux_two] at h0 h1 h2
  exact ⟨hflux, by linarith, by linarith, by linarith⟩

end Section2_1

/-! ### Section 3.1–3.2 (Core MRT Identities) and Section 2.2 (BGK Specialization) -/

section MRTAndBGK

/-- Block-diagonal collision matrix commutation: `ℙ * (I_k ⊗ Ωtilde) = Ωtilde * ℙ`. -/
theorem blockProj_mul_blockCollisionMatrix (k p : ℕ) (Ωtilde : Matrix (Fin p) (Fin p) ℝ) :
    blockProj k p * blockCollisionMatrix k Ωtilde = Ωtilde * blockProj k p := by
  ext i j; simp only [Matrix.mul_apply, blockProj_apply, blockCollisionMatrix_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_comm]; simp [Finset.sum_ite_eq', Finset.mem_univ]

/-- Conservation of the MRT collision term whenever `ℙ M = ℙ F`. -/
theorem blockProj_mulVec_blockCollisionMatrix_eq_zero (k p : ℕ)
    (Ωtilde : Matrix (Fin p) (Fin p) ℝ) {M F : Fin k × Fin p → ℝ}
    (hcons : blockProj k p *ᵥ M = blockProj k p *ᵥ F) :
    blockProj k p *ᵥ (blockCollisionMatrix k Ωtilde *ᵥ (M - F)) = 0 := by
  rw [Matrix.mulVec_mulVec, blockProj_mul_blockCollisionMatrix, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, hcons, sub_self, Matrix.mulVec_zero]

/-- Macroscopic conservation equation `∂ₜ (ℙ F) + ∂ₓ (ℙ Λ F) = 0` for the multiple-relaxation-time
kinetic system. -/
theorem mrt_macroscopic_conservation {k p : ℕ} {a : Fin k → ℝ}
    (Ωtilde : Matrix (Fin p) (Fin p) ℝ) {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    (hM : ∀ w, blockProj k p *ᵥ M w = w) {F : ℝ → ℝ → Fin k × Fin p → ℝ} {amax ℓ ε t x : ℝ}
    (hFt : DifferentiableAt ℝ (fun s ↦ F s x) t) (hFx : DifferentiableAt ℝ (fun y ↦ F t y) x)
    (hpde : deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x =
      ((amax / ℓ) * ε⁻¹) •
        (blockCollisionMatrix k Ωtilde *ᵥ (M (blockProj k p *ᵥ F t x) - F t x))) :
    deriv (fun s ↦ blockProj k p *ᵥ F s x) t +
      deriv (fun y ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t y)) x = 0 := by
  have h1 : deriv (fun s ↦ blockProj k p *ᵥ F s x) t =
      blockProj k p *ᵥ deriv (fun s ↦ F s x) t := deriv_mulVec_const (blockProj k p) hFt
  have h2 : deriv (fun y ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t y)) x =
      blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x) := by
    rw [deriv_mulVec_const (blockProj k p), deriv_mulVec_const (kineticVelMatrix a p) hFx]
    exact (hasDerivAt_mulVec_const (kineticVelMatrix a p) hFx.hasDerivAt).differentiableAt
  rw [h1, h2, ← Matrix.mulVec_add, hpde, Matrix.mulVec_smul,
    blockProj_mulVec_blockCollisionMatrix_eq_zero k p Ωtilde (hM _), smul_zero]

/-- Macroscopic conservation equation `∂ₜ (ℙ F) + ∂ₓ (ℙ Λ F) = 0` for the BGK kinetic model
(`Ωtilde = I_p`). -/
theorem bgk_macroscopic_conservation {k p : ℕ} {a : Fin k → ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : ∀ w, blockProj k p *ᵥ M w = w)
    {F : ℝ → ℝ → Fin k × Fin p → ℝ} {amax ℓ ε t x : ℝ}
    (hFt : DifferentiableAt ℝ (fun s ↦ F s x) t) (hFx : DifferentiableAt ℝ (fun y ↦ F t y) x)
    (hpde : deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x =
      ((amax / ℓ) * ε⁻¹) • (M (blockProj k p *ᵥ F t x) - F t x)) :
    deriv (fun s ↦ blockProj k p *ᵥ F s x) t +
      deriv (fun y ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t y)) x = 0 := by
  refine mrt_macroscopic_conservation (amax := amax) (ℓ := ℓ) (ε := ε) 1 hM hFt hFx ?_
  simpa [blockCollisionMatrix_def, Matrix.one_kronecker_one] using hpde

/-- Componentwise decomposition of the two-wave three-component MRT kinetic PDE with wave speeds
`(-a, a)` in `kineticVelMatrix ![-a, a] 3`. -/
theorem twoWaveEulerMRT_equiv (Ωtilde : Matrix (Fin 3) (Fin 3) ℝ)
    {M : (Fin 3 → ℝ) → (Fin 2 × Fin 3 → ℝ)} {F : ℝ → ℝ → Fin 2 × Fin 3 → ℝ} {a ω ε t x : ℝ}
    (hFt : DifferentiableAt ℝ (fun s ↦ F s x) t) (hFx : DifferentiableAt ℝ (fun y ↦ F t y) x) :
    let F1 : ℝ → ℝ → Fin 3 → ℝ := fun s y l ↦ F s y (0, l)
    let F2 : ℝ → ℝ → Fin 3 → ℝ := fun s y l ↦ F s y (1, l)
    let M1 : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w l ↦ M w (0, l)
    let M2 : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w l ↦ M w (1, l)
    (deriv (fun s ↦ F s x) t + kineticVelMatrix ![-a, a] 3 *ᵥ deriv (fun y ↦ F t y) x =
        (ω * ε)⁻¹ • (blockCollisionMatrix 2 Ωtilde *ᵥ (M (blockProj 2 3 *ᵥ F t x) - F t x))) ↔
      (deriv (fun s ↦ F1 s x) t - a • deriv (fun y ↦ F1 t y) x =
          (ω * ε)⁻¹ • (Ωtilde *ᵥ (M1 (F1 t x + F2 t x) - F1 t x))) ∧
        (deriv (fun s ↦ F2 s x) t + a • deriv (fun y ↦ F2 t y) x =
          (ω * ε)⁻¹ • (Ωtilde *ᵥ (M2 (F1 t x + F2 t x) - F2 t x))) := by
  intro F1 F2 M1 M2
  have hproj_F : blockProj 2 3 *ᵥ F t x = F1 t x + F2 t x := by
    ext l; simp [blockProj_mulVec, Fin.sum_univ_two, F1, F2]
  have hdt1 (l : Fin 3) : deriv (fun s ↦ F1 s x) t l = deriv (fun s ↦ F s x) t (0, l) :=
    congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp hFt.hasDerivAt) (0, j))) l
  have hdt2 (l : Fin 3) : deriv (fun s ↦ F2 s x) t l = deriv (fun s ↦ F s x) t (1, l) :=
    congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp hFt.hasDerivAt) (1, j))) l
  have hdx1 (l : Fin 3) : deriv (fun y ↦ F1 t y) x l = deriv (fun y ↦ F t y) x (0, l) :=
    congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp hFx.hasDerivAt) (0, j))) l
  have hdx2 (l : Fin 3) : deriv (fun y ↦ F2 t y) x l = deriv (fun y ↦ F t y) x (1, l) :=
    congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp hFx.hasDerivAt) (1, j))) l
  have hcoll (r : Fin 2) (v : Fin 2 × Fin 3 → ℝ) (l : Fin 3) :
      (blockCollisionMatrix 2 Ωtilde *ᵥ v) (r, l) = (Ωtilde *ᵥ (fun j ↦ v (r, j))) l := by
    simp [Matrix.mulVec, dotProduct, blockCollisionMatrix_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
  have hsub0 : (fun j ↦ M (F1 t x + F2 t x) (0, j) - F t x (0, j)) =
      M1 (F1 t x + F2 t x) - F1 t x := rfl
  have hsub1 : (fun j ↦ M (F1 t x + F2 t x) (1, j) - F t x (1, j)) =
      M2 (F1 t x + F2 t x) - F2 t x := rfl
  rw [funext_iff]
  simp only [Prod.forall, Fin.forall_fin_two, funext_iff, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, kineticVelMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, hcoll,
    hproj_F, smul_eq_mul, hdt1, hdt2, hdx1, hdx2, hsub0, hsub1]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨fun l ↦ by linarith [h1 l], fun l ↦ by linarith [h2 l]⟩)

/-- Invertibility and explicit inverse of `blockCollisionMatrix k Ωtilde = I_k ⊗ Ωtilde`. -/
theorem blockCollisionMatrix_inv (k : ℕ) {p : ℕ} {Ωtilde : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : IsUnit Ωtilde.det) :
    (blockCollisionMatrix k Ωtilde)⁻¹ = blockCollisionMatrix k Ωtilde⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [blockCollisionMatrix_def, blockCollisionMatrix_def, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hΩ, Matrix.one_kronecker_one]

/-- Commutation `ℙ * Λ * Ω⁻¹ = Ωtilde⁻¹ * (ℙ * Λ)` for invertible `Ωtilde`. -/
theorem blockProj_mul_kineticVelMatrix_mul_blockCollisionMatrix_inv {k p : ℕ}
    (a : Fin k → ℝ) {Ωtilde : Matrix (Fin p) (Fin p) ℝ} (hΩ : IsUnit Ωtilde.det) :
    blockProj k p * kineticVelMatrix a p * (blockCollisionMatrix k Ωtilde)⁻¹ =
      Ωtilde⁻¹ * (blockProj k p * kineticVelMatrix a p) := by
  rw [blockCollisionMatrix_inv k hΩ]; ext i j
  simp only [Matrix.mul_apply, blockProj_apply, kineticVelMatrix_apply,
    blockCollisionMatrix_apply, Fintype.sum_prod_type, Matrix.diagonal_apply, Matrix.one_apply]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ] using mul_comm _ _

/-- Exact multiple-relaxation-time Chapman–Enskog differential identity expressing the difference
between `ℙ Λ F` and `f(u) - ε ω Ωtilde⁻¹ (m₂'(u) - f'(u)²) ∂ₓ u` in terms of non-equilibrium
derivatives `∂ₜ(F - M(u))` and `∂ₓ(F - M(u))`. -/
theorem mrt_chapmanEnskog_identity {k p : ℕ} {a : Fin k → ℝ}
    {Ωtilde : Matrix (Fin p) (Fin p) ℝ} (hΩ : IsUnit Ωtilde.det)
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {f m₂ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hM₀ : ∀ w, blockProj k p *ᵥ M w = w)
    (hM₁ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M w) = f w)
    (hM₂ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ (kineticVelMatrix a p *ᵥ M w)) = m₂ w)
    {F : ℝ → ℝ → Fin k × Fin p → ℝ} {fJac m₂Jac : Matrix (Fin p) (Fin p) ℝ} {ε ω t x : ℝ}
    (hω : ω ≠ 0) (hFt : DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hFx : DifferentiableAt ℝ (fun y ↦ F t y) x)
    (hM_diff : DifferentiableAt ℝ M (blockProj k p *ᵥ F t x))
    (hf_deriv : HasFDerivAt f fJac.mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F t x))
    (hm₂_deriv : HasFDerivAt m₂ m₂Jac.mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F t x))
    (heq : F t x = M (blockProj k p *ᵥ F t x) -
      (ε * ω) • ((blockCollisionMatrix k Ωtilde)⁻¹ *ᵥ
        (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x))) :
    let u : ℝ → ℝ → Fin p → ℝ := fun s y ↦ blockProj k p *ᵥ F s y
    blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t x) -
        (f (u t x) - (ε * ω) • (Ωtilde⁻¹ *ᵥ ((m₂Jac - fJac ^ 2) *ᵥ deriv (fun y ↦ u t y) x))) =
      (ε * ω) • (Ωtilde⁻¹ *ᵥ
        (fJac *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
            (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x))) -
          blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
            ((deriv (fun s ↦ F s x) t - deriv (fun s ↦ M (u s x)) t) +
              kineticVelMatrix a p *ᵥ
                (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x))))) := by
  intro u
  by_cases hε : ε = 0
  · subst hε; have hF0 : F t x = M (u t x) := by simpa [u] using heq
    rw [hF0, hM₁]; simp
  have hu_t := (hasDerivAt_mulVec_const (blockProj k p) hFt.hasDerivAt).differentiableAt
  have hu_x := (hasDerivAt_mulVec_const (blockProj k p) hFx.hasDerivAt).differentiableAt
  have hMu_t : DifferentiableAt ℝ (fun s ↦ M (u s x)) t := hM_diff.comp t hu_t
  have hMu_x : DifferentiableAt ℝ (fun y ↦ M (u t y)) x := hM_diff.comp x hu_x
  have hP_comm : blockProj k p * (blockCollisionMatrix k Ωtilde)⁻¹ = Ωtilde⁻¹ * blockProj k p := by
    rw [blockCollisionMatrix_inv k hΩ, blockProj_mul_blockCollisionMatrix]
  have hcons : deriv (fun s ↦ u s x) t +
      blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x) = 0 := by
    have hP : (ε * ω) • (Ωtilde⁻¹ *ᵥ (blockProj k p *ᵥ
        (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x))) = 0 := by
      have h := congrArg (fun v ↦ blockProj k p *ᵥ v) heq; simp only [u] at *
      rw [Matrix.mulVec_sub, hM₀, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_comm,
        ← Matrix.mulVec_mulVec] at h
      have hsub_eq : (ε * ω) • (Ωtilde⁻¹ *ᵥ (blockProj k p *ᵥ
          (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x))) =
          blockProj k p *ᵥ F t x - (blockProj k p *ᵥ F t x -
            (ε * ω) • (Ωtilde⁻¹ *ᵥ (blockProj k p *ᵥ
              (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x)))) := by
        abel
      rw [← h, sub_self] at hsub_eq; exact hsub_eq
    have hzero := congrArg (fun v ↦ Ωtilde *ᵥ v)
      ((smul_eq_zero.mp hP).resolve_left (mul_ne_zero hε hω))
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΩ, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.mulVec_add, ← deriv_mulVec_const (blockProj k p) hFt] at hzero
  have hdf_t : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun s ↦ M (u s x)) t) =
      fJac *ᵥ deriv (fun s ↦ u s x) t := by
    have hL : deriv (fun s ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M (u s x))) t =
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun s ↦ M (u s x)) t) := by
      rw [deriv_mulVec_const (blockProj k p)
          (hasDerivAt_mulVec_const (kineticVelMatrix a p) hMu_t.hasDerivAt).differentiableAt,
        deriv_mulVec_const (kineticVelMatrix a p) hMu_t]
    rw [← hL, ← (hasDerivAt_fderiv_mulVec hf_deriv hu_t).deriv]; simp_rw [hM₁]; rfl
  have hdf_x : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun y ↦ M (u t y)) x) =
      fJac *ᵥ deriv (fun y ↦ u t y) x := by
    have hL : deriv (fun y ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M (u t y))) x =
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ deriv (fun y ↦ M (u t y)) x) := by
      rw [deriv_mulVec_const (blockProj k p)
          (hasDerivAt_mulVec_const (kineticVelMatrix a p) hMu_x.hasDerivAt).differentiableAt,
        deriv_mulVec_const (kineticVelMatrix a p) hMu_x]
    rw [← hL, ← (hasDerivAt_fderiv_mulVec hf_deriv hu_x).deriv]; simp_rw [hM₁]; rfl
  have hdm₂_x : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
      (kineticVelMatrix a p *ᵥ deriv (fun y ↦ M (u t y)) x)) =
      m₂Jac *ᵥ deriv (fun y ↦ u t y) x := by
    have h1 := (hasDerivAt_mulVec_const (kineticVelMatrix a p) hMu_x.hasDerivAt).differentiableAt
    have hL : deriv (fun y ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
        (kineticVelMatrix a p *ᵥ M (u t y)))) x =
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          (kineticVelMatrix a p *ᵥ deriv (fun y ↦ M (u t y)) x)) := by
      rw [deriv_mulVec_const (blockProj k p)
          (hasDerivAt_mulVec_const (kineticVelMatrix a p) h1.hasDerivAt).differentiableAt,
        deriv_mulVec_const (kineticVelMatrix a p) h1,
        deriv_mulVec_const (kineticVelMatrix a p) hMu_x]
    rw [← hL, ← (hasDerivAt_fderiv_mulVec hm₂_deriv hu_x).deriv]; simp_rw [hM₂]; rfl
  have hut_expr : deriv (fun s ↦ u s x) t = -(fJac *ᵥ deriv (fun y ↦ u t y) x) -
      blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
        (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x)) := by
    have h1 := eq_neg_of_add_eq_zero_left hcons
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hdf_x]; abel_nf at h1 ⊢; exact h1
  have hcomm_v (w : Fin k × Fin p → ℝ) : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
      ((blockCollisionMatrix k Ωtilde)⁻¹ *ᵥ w)) =
      Ωtilde⁻¹ *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ w)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      blockProj_mul_kineticVelMatrix_mul_blockCollisionMatrix_inv a hΩ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hflux : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t x) =
      f (u t x) - (ε * ω) • (Ωtilde⁻¹ *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
        (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x)))) := by
    conv_lhs => rw [heq]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hM₁,
      hcomm_v]
  have hdecomp : blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
      (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x)) =
      (m₂Jac - fJac ^ 2) *ᵥ deriv (fun y ↦ u t y) x -
        fJac *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x))) +
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          ((deriv (fun s ↦ F s x) t - deriv (fun s ↦ M (u s x)) t) +
            kineticVelMatrix a p *ᵥ
              (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x))) := by
    have hsplit : deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x =
        (deriv (fun s ↦ M (u s x)) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ M (u t y)) x) +
          ((deriv (fun s ↦ F s x) t - deriv (fun s ↦ M (u s x)) t) +
            kineticVelMatrix a p *ᵥ
              (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x)) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      hdf_t, hdm₂_x, hut_expr, Matrix.mulVec_sub, Matrix.mulVec_neg, pow_two,
      Matrix.mulVec_mulVec, Matrix.sub_mulVec]; abel
  rw [hflux, hdecomp]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub, smul_add, smul_sub]; abel

/-- Exact BGK Chapman–Enskog differential identity (`Ωtilde = I_p` specialization of MRT). -/
theorem bgk_chapmanEnskog_identity {k p : ℕ} {a : Fin k → ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {f m₂ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hM₀ : ∀ w, blockProj k p *ᵥ M w = w)
    (hM₁ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M w) = f w)
    (hM₂ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ (kineticVelMatrix a p *ᵥ M w)) = m₂ w)
    {F : ℝ → ℝ → Fin k × Fin p → ℝ} {fJac m₂Jac : Matrix (Fin p) (Fin p) ℝ} {ε ω t x : ℝ}
    (hω : ω ≠ 0) (hFt : DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hFx : DifferentiableAt ℝ (fun y ↦ F t y) x)
    (hM_diff : DifferentiableAt ℝ M (blockProj k p *ᵥ F t x))
    (hf_deriv : HasFDerivAt f fJac.mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F t x))
    (hm₂_deriv : HasFDerivAt m₂ m₂Jac.mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F t x))
    (heq : F t x = M (blockProj k p *ᵥ F t x) -
      (ε * ω) • (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x)) :
    let u : ℝ → ℝ → Fin p → ℝ := fun s y ↦ blockProj k p *ᵥ F s y
    blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F t x) -
        (f (u t x) - (ε * ω) • ((m₂Jac - fJac ^ 2) *ᵥ deriv (fun y ↦ u t y) x)) =
      (ε * ω) • (fJac *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x))) -
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          ((deriv (fun s ↦ F s x) t - deriv (fun s ↦ M (u s x)) t) +
            kineticVelMatrix a p *ᵥ
              (deriv (fun y ↦ F t y) x - deriv (fun y ↦ M (u t y)) x)))) := by
  have heq' : F t x = M (blockProj k p *ᵥ F t x) -
      (ε * ω) • ((blockCollisionMatrix k (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ
        (deriv (fun s ↦ F s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F t y) x)) := by
    simpa [blockCollisionMatrix_def, Matrix.one_kronecker_one] using heq
  simpa using mrt_chapmanEnskog_identity (Ωtilde := 1) (by simp) hM₀ hM₁ hM₂ hω hFt hFx
    hM_diff hf_deriv hm₂_deriv heq'

/-- Multiple-relaxation-time Chapman–Enskog $\mathcal{O}(\varepsilon^2)$ asymptotic expansion as
`ε → 0`. -/
theorem mrt_chapmanEnskog_expansion {k p : ℕ} {a : Fin k → ℝ}
    {Ωtilde : Matrix (Fin p) (Fin p) ℝ} (hΩ : IsUnit Ωtilde.det)
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {f m₂ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hM₀ : ∀ w, blockProj k p *ᵥ M w = w)
    (hM₁ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M w) = f w)
    (hM₂ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ (kineticVelMatrix a p *ᵥ M w)) = m₂ w)
    {F : ℝ → ℝ → ℝ → Fin k × Fin p → ℝ} {fJac m₂Jac : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {ω t x : ℝ} (hω : ω ≠ 0)
    (hFt : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun s ↦ F ε s x) t)
    (hFx : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun y ↦ F ε t y) x)
    (hM_diff : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ M (blockProj k p *ᵥ F ε t x))
    (hf_deriv : ∀ᶠ ε in 𝓝 0,
      HasFDerivAt f (fJac ε).mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F ε t x))
    (hm₂_deriv : ∀ᶠ ε in 𝓝 0,
      HasFDerivAt m₂ (m₂Jac ε).mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F ε t x))
    (heq : ∀ᶠ ε in 𝓝 0, F ε t x = M (blockProj k p *ᵥ F ε t x) -
      (ε * ω) • ((blockCollisionMatrix k Ωtilde)⁻¹ *ᵥ
        (deriv (fun s ↦ F ε s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F ε t y) x)))
    (hdt_err : (fun ε ↦ deriv (fun s ↦ F ε s x) t -
        deriv (fun s ↦ M (blockProj k p *ᵥ F ε s x)) t) =O[𝓝 0] id)
    (hdx_err : (fun ε ↦ deriv (fun y ↦ F ε t y) x -
        deriv (fun y ↦ M (blockProj k p *ᵥ F ε t y)) x) =O[𝓝 0] id)
    (hJ_bdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝 0, ∀ i j, |fJac ε i j| ≤ C) :
    (fun ε ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F ε t x) -
        (f (blockProj k p *ᵥ F ε t x) - (ε * ω) • (Ωtilde⁻¹ *ᵥ ((m₂Jac ε - fJac ε ^ 2) *ᵥ
          deriv (fun y ↦ blockProj k p *ᵥ F ε t y) x)))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have hterm1 :=
    mulVec_isBigO_id (blockProj k p) (mulVec_isBigO_id (kineticVelMatrix a p) hdx_err)
  have hterm1_J : (fun ε ↦ fJac ε *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
      (deriv (fun y ↦ F ε t y) x - deriv (fun y ↦ M (blockProj k p *ᵥ F ε t y)) x)))) =O[𝓝 0]
      id := by
    rcases hJ_bdd with ⟨C, hC⟩; obtain ⟨c, hc⟩ := hterm1.bound
    refine Asymptotics.IsBigO.of_bound ((Fintype.card (Fin p) : ℝ) * max C 0 * c) ?_
    filter_upwards [hC, hc] with ε hεC hεc
    calc ‖_‖ ≤ (Fintype.card (Fin p) : ℝ) * max C 0 * ‖_‖ :=
          norm_mulVec_le_of_entry_le (le_max_right C 0)
            (fun i j ↦ (hεC i j).trans (le_max_left C 0)) _
      _ ≤ (Fintype.card (Fin p) : ℝ) * max C 0 * (c * ‖id ε‖) := by gcongr
      _ = _ := by ring
  have hterm2 := mulVec_isBigO_id (blockProj k p) (mulVec_isBigO_id (kineticVelMatrix a p)
    (hdt_err.add (mulVec_isBigO_id (kineticVelMatrix a p) hdx_err)))
  obtain ⟨c, hc⟩ := (mulVec_isBigO_id Ωtilde⁻¹ (hterm1_J.sub hterm2)).bound
  have hpow : (fun ε : ℝ ↦ (ε * ω) • (Ωtilde⁻¹ *ᵥ
      (fJac ε *ᵥ (blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          (deriv (fun y ↦ F ε t y) x - deriv (fun y ↦ M (blockProj k p *ᵥ F ε t y)) x))) -
        blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ
          ((deriv (fun s ↦ F ε s x) t - deriv (fun s ↦ M (blockProj k p *ᵥ F ε s x)) t) +
            kineticVelMatrix a p *ᵥ
              (deriv (fun y ↦ F ε t y) x -
                deriv (fun y ↦ M (blockProj k p *ᵥ F ε t y)) x)))))) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (|ω| * max c 0) ?_
    filter_upwards [hc] with ε hεc
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_sq]
    have hεc' : ‖_‖ ≤ max c 0 * |ε| :=
      hεc.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by simp [Real.norm_eq_abs]))
    calc (|ε| * |ω|) * ‖_‖ ≤ (|ε| * |ω|) * (max c 0 * |ε|) :=
          mul_le_mul_of_nonneg_left hεc' (by positivity)
      _ = |ω| * max c 0 * ε ^ 2 := by rw [← sq_abs]; ring
  refine hpow.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hFt, hFx, hM_diff, hf_deriv, hm₂_deriv, heq] with ε h1 h2 h3 h4 h5 h6
  exact (mrt_chapmanEnskog_identity hΩ hM₀ hM₁ hM₂ hω h1 h2 h3 h4 h5 h6).symm

/-- BGK Chapman–Enskog $\mathcal{O}(\varepsilon^2)$ asymptotic expansion (`Ωtilde = I_p`). -/
theorem bgk_chapmanEnskog_expansion {k p : ℕ} {a : Fin k → ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {f m₂ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hM₀ : ∀ w, blockProj k p *ᵥ M w = w)
    (hM₁ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ M w) = f w)
    (hM₂ : ∀ w, blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ (kineticVelMatrix a p *ᵥ M w)) = m₂ w)
    {F : ℝ → ℝ → ℝ → Fin k × Fin p → ℝ} {fJac m₂Jac : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {ω t x : ℝ} (hω : ω ≠ 0)
    (hFt : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun s ↦ F ε s x) t)
    (hFx : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun y ↦ F ε t y) x)
    (hM_diff : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ M (blockProj k p *ᵥ F ε t x))
    (hf_deriv : ∀ᶠ ε in 𝓝 0,
      HasFDerivAt f (fJac ε).mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F ε t x))
    (hm₂_deriv : ∀ᶠ ε in 𝓝 0,
      HasFDerivAt m₂ (m₂Jac ε).mulVecLin.toContinuousLinearMap (blockProj k p *ᵥ F ε t x))
    (heq : ∀ᶠ ε in 𝓝 0, F ε t x = M (blockProj k p *ᵥ F ε t x) -
      (ε * ω) • (deriv (fun s ↦ F ε s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F ε t y) x))
    (hdt_err : (fun ε ↦ deriv (fun s ↦ F ε s x) t -
        deriv (fun s ↦ M (blockProj k p *ᵥ F ε s x)) t) =O[𝓝 0] id)
    (hdx_err : (fun ε ↦ deriv (fun y ↦ F ε t y) x -
        deriv (fun y ↦ M (blockProj k p *ᵥ F ε t y)) x) =O[𝓝 0] id)
    (hJ_bdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝 0, ∀ i j, |fJac ε i j| ≤ C) :
    (fun ε ↦ blockProj k p *ᵥ (kineticVelMatrix a p *ᵥ F ε t x) -
        (f (blockProj k p *ᵥ F ε t x) - (ε * ω) • ((m₂Jac ε - fJac ε ^ 2) *ᵥ
          deriv (fun y ↦ blockProj k p *ᵥ F ε t y) x))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have heq' : ∀ᶠ ε in 𝓝 0, F ε t x = M (blockProj k p *ᵥ F ε t x) -
      (ε * ω) • ((blockCollisionMatrix k (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ
        (deriv (fun s ↦ F ε s x) t + kineticVelMatrix a p *ᵥ deriv (fun y ↦ F ε t y) x)) := by
    filter_upwards [heq] with ε hε
    simpa [blockCollisionMatrix_def, Matrix.one_kronecker_one] using hε
  simpa using mrt_chapmanEnskog_expansion (Ωtilde := 1) (by simp) hM₀ hM₁ hM₂ hω hFt hFx
    hM_diff hf_deriv hm₂_deriv heq' hdt_err hdx_err hJ_bdd

/-- Equivalence `T * M = D ↔ T = D * M⁻¹` whenever `M` is invertible (applied to
`T = ε ω Ωtilde⁻¹` and `M = m₂' - (f')²`). -/
theorem mrt_conditionT_iff {p : ℕ} {T D M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det) :
    T * M = D ↔ T = D * M⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]⟩
  calc T = T * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = D * M⁻¹ := by rw [← Matrix.mul_assoc, h]

/-- The 1D compressible Navier–Stokes diffusion matrix `nsDiffMatrix γ ν Pr u` has identically
zero first row (mass conservation) and therefore zero determinant. -/
theorem nsDiffMatrix_det_zero (γ ν Pr : ℝ) (u : Fin 3 → ℝ) :
    (nsDiffMatrix γ ν Pr u).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by fin_cases j <;> simp [nsDiffMatrix_apply]

/-- Under entropy symmetrization `A₀.PosDef` and `(A₀ * J).IsSymm` with `a ≠ 0`,
`A₀ * (a^2 • 1 - J^2)` is positive definite if and only if `matrixSpectralRadius J < |a|`. -/
theorem posDef_mul_sub_sq_iff_spectralRadius_lt {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℝ} (ha : a ≠ 0) {A₀ J : Matrix n n ℝ} (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm) :
    (A₀ * (a ^ 2 • (1 : Matrix n n ℝ) - J ^ 2)).PosDef ↔ matrixSpectralRadius J < |a| := by
  set S := CFC.sqrt A₀; set Jtilde := S * J * S⁻¹
  have hS_unit : IsUnit S := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_sq : S * S = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  have hJtilde_symm : Jtilde.IsSymm := symm_conj_by_sqrt hA₀ hAJ
  have hconj : A₀ * (a ^ 2 • (1 : Matrix n n ℝ) - J ^ 2) =
      star S * (a ^ 2 • (1 : Matrix n n ℝ) - Jtilde ^ 2) * S := by
    have hJt_sq : Jtilde ^ 2 = S * J ^ 2 * S⁻¹ := by
      simp only [pow_two, Jtilde, Matrix.mul_assoc]
      calc S * (J * (S⁻¹ * (S * (J * S⁻¹))))
          = S * (J * ((S⁻¹ * S) * (J * S⁻¹))) := by simp only [Matrix.mul_assoc]
        _ = S * (J * (J * S⁻¹)) := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (sqrt_transpose_and_inv A₀).1, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_one,
      hS_sq, hJt_sq]; congr 1
    calc A₀ * J ^ 2 = (S * S) * J ^ 2 * (S⁻¹ * S) := by
            rw [hS_sq, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one]
      _ = S * (S * J ^ 2 * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit]
  have hJt_herm : Jtilde.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJtilde_symm
  obtain ⟨U, hJt_spec, hU_star⟩ := isHermitian_diag_conj hJt_herm
  have hdiag : a ^ 2 • (1 : Matrix n n ℝ) - Jtilde ^ 2 =
      Units.val U * Matrix.diagonal (fun i ↦ a ^ 2 - hJt_herm.eigenvalues i ^ 2) *
        star (Units.val U) := by
    have hJt2 : Jtilde ^ 2 =
        Units.val U * Matrix.diagonal (fun i ↦ hJt_herm.eigenvalues i ^ 2) * Units.val U⁻¹ := by
      rw [pow_two]; conv_lhs => rw [hJt_spec]
      calc (Units.val U * Matrix.diagonal hJt_herm.eigenvalues * Units.val U⁻¹) *
            (Units.val U * Matrix.diagonal hJt_herm.eigenvalues * Units.val U⁻¹)
          = Units.val U * Matrix.diagonal hJt_herm.eigenvalues *
              (Units.val U⁻¹ * Units.val U) *
              Matrix.diagonal hJt_herm.eigenvalues * Units.val U⁻¹ := by
                simp only [Matrix.mul_assoc]
        _ = Units.val U * (Matrix.diagonal hJt_herm.eigenvalues *
              Matrix.diagonal hJt_herm.eigenvalues) * Units.val U⁻¹ := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]; simp only [pow_two]
    have hI : a ^ 2 • (1 : Matrix n n ℝ) =
        Units.val U * Matrix.diagonal (fun _ : n ↦ a ^ 2) * Units.val U⁻¹ := by
      rw [diagonal_const, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [← hU_star, hI, hJt2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiag, Matrix.IsUnit.posDef_star_right_conjugate_iff U.isUnit, Matrix.posDef_diagonal_iff,
    (matrixSpectralRadius_eq_of_conj hS_unit J).symm,
    matrixSpectralRadius_of_symm_lt_iff hJtilde_symm (abs_pos.mpr ha)]
  exact forall_congr' fun i ↦ by rw [sub_pos, sq_lt_sq]

/-- Scalar (`p = 1`) subcharacteristic positivity equivalence: `0 < a^2 - f'^2 ↔ |f'| < |a|`. -/
theorem scalar_subcharacteristic_pos_iff (a f' : ℝ) : 0 < a ^ 2 - f' ^ 2 ↔ |f'| < |a| := by
  rw [sub_pos, sq_lt_sq]

/-- Positivity of the scalar two-wave BGK relaxation time `τ = D / (a^2 - f'^2) > 0` under `D > 0`
and strict subcharacteristic condition `|f'| < a`. -/
theorem scalar_bgk_relaxation_pos {D a f' : ℝ} (hD : 0 < D) (hsub : |f'| < a) :
    let τ := D / (a ^ 2 - f' ^ 2)
    0 < τ ∧ τ * (a ^ 2 - f' ^ 2) = D := by
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg f') hsub
  have hden : 0 < a ^ 2 - f' ^ 2 :=
    (scalar_subcharacteristic_pos_iff a f').mpr (by rwa [abs_of_pos ha])
  exact ⟨div_pos hD hden, div_mul_cancel₀ D hden.ne'⟩

end MRTAndBGK

/-! ### Section 3.3: Justification of the Collision Matrix -/

section Section3_3

/-- Diagonalization of the two-wave diffusivity matrix: for `J = Q * diag(lam) * Q⁻¹` with `Q`
invertible, `a^2 • 1 - J^2 = Q * diag(a^2 - lam_i^2) * Q⁻¹`. -/
theorem twoWave_diffusivityMatrix_diagonalization {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : IsUnit Q.det) (lam : Fin p → ℝ) (a : ℝ) :
    a ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - (Q * Matrix.diagonal lam * Q⁻¹) ^ 2 =
      Q * Matrix.diagonal (fun i ↦ a ^ 2 - lam i ^ 2) * Q⁻¹ := by
  have hJ2 : (Q * Matrix.diagonal lam * Q⁻¹) ^ 2 =
      Q * Matrix.diagonal (fun i ↦ lam i ^ 2) * Q⁻¹ := by
    rw [pow_two]
    calc (Q * Matrix.diagonal lam * Q⁻¹) * (Q * Matrix.diagonal lam * Q⁻¹)
        = Q * Matrix.diagonal lam * (Q⁻¹ * Q) * Matrix.diagonal lam * Q⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal lam * Matrix.diagonal lam) * Q⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ lam i ^ 2) * Q⁻¹ := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [pow_two]
  have hI : a ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) =
      Q * Matrix.diagonal (fun _ : Fin p ↦ a ^ 2) * Q⁻¹ := by
    rw [diagonal_const, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hQ]
  rw [hI, hJ2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

/-- Invertibility and strictly positive real spectrum of the two-wave diffusivity matrix under
the subcharacteristic condition `∀ i, |lam i| < a` (`a > 0`). -/
theorem twoWave_diffusivityMatrix_spectrum_and_isUnit {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : IsUnit Q.det) {lam : Fin p → ℝ} {a : ℝ} (ha : 0 < a) (hsub : ∀ i, |lam i| < a) :
    IsUnit (a ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - (Q * Matrix.diagonal lam * Q⁻¹) ^ 2).det ∧
      ∀ μ ∈ spectrum ℝ
        (a ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - (Q * Matrix.diagonal lam * Q⁻¹) ^ 2),
        0 < μ := by
  rw [twoWave_diffusivityMatrix_diagonalization hQ lam a]
  have hpos : ∀ i, 0 < a ^ 2 - lam i ^ 2 := fun i ↦ by
    rw [sub_pos, sq_lt_sq, abs_of_pos ha]; exact hsub i
  have hQunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  have hQinv_det : IsUnit (Q⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hQ.ringInverse
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    exact (hQ.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (hpos i).ne'))).mul hQinv_det
  · rw [spectrum_real_conj_eq hQunit, spectrum_diagonal] at hμ
    rcases hμ with ⟨i, rfl⟩; exact hpos i

/-- Under entropy symmetrization `A₀.PosDef`, `(A₀ * J).IsSymm`, monotone Maxwellians
`∀ i, (A₀ * M' i).PosDef`, `∑ i, M' i = 1`, and strict subcharacteristic condition
`matrixSpectralRadius J < min_i |a i|`, `K = A₀ * (∑ i, a_i² • M'_i - J²)` is positive definite. -/
theorem collision_posDef_of_monotone_subcharacteristic {k p : ℕ} [NeZero k]
    {A₀ J : Matrix (Fin p) (Fin p) ℝ} {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)) :
    (A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)).PosDef := by
  set α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)
  have hα_pos : 0 < α := lt_of_le_of_lt (matrixSpectralRadius_nonneg J) hsub
  have hbase : (A₀ * (α ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - J ^ 2)).PosDef :=
    (posDef_mul_sub_sq_iff_spectralRadius_lt hα_pos.ne' hA₀ hAJ).mpr (by rwa [abs_of_pos hα_pos])
  have hK_symm : (A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)).IsSymm := by
    change (A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2))ᵀ =
      A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)
    rw [Matrix.mul_sub, Matrix.mul_sum, Matrix.transpose_sub, Matrix.transpose_sum]
    have h1 : ∑ i : Fin k, (A₀ * (a i ^ 2 • M' i))ᵀ = ∑ i : Fin k, A₀ * (a i ^ 2 • M' i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_smul, Matrix.transpose_smul,
          (Matrix.isHermitian_iff_isSymm.mp (hM' i).isHermitian).eq]
    have hA₀T : A₀ᵀ = A₀ := (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq
    have hJA : Jᵀ * A₀ = A₀ * J := by have h := hAJ.eq; rwa [Matrix.transpose_mul, hA₀T] at h
    have h2 : (A₀ * J ^ 2)ᵀ = A₀ * J ^ 2 := by
      calc (A₀ * J ^ 2)ᵀ = Jᵀ * (A₀ * J) := by
              rw [pow_two, Matrix.transpose_mul, Matrix.transpose_mul, hA₀T, Matrix.mul_assoc, hJA]
        _ = (Jᵀ * A₀) * J := (Matrix.mul_assoc _ _ _).symm
        _ = A₀ * J ^ 2 := by rw [hJA, pow_two, Matrix.mul_assoc]
    rw [h1, h2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hK_symm)
    fun x hx ↦ ?_
  have hα_le (i : Fin k) : α ^ 2 ≤ a i ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hα_pos]; exact Finset.inf'_le (fun j ↦ |a j|) (Finset.mem_univ i))
  have hA_eq : A₀ = ∑ i : Fin k, A₀ * M' i := by rw [← Matrix.mul_sum, hsum, Matrix.mul_one]
  have hL : star x ⬝ᵥ ((A₀ * (α ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - J ^ 2)) *ᵥ x) =
      ∑ i : Fin k, α ^ 2 * (star x ⬝ᵥ ((A₀ * M' i) *ᵥ x)) - star x ⬝ᵥ ((A₀ * J ^ 2) *ᵥ x) := by
    rw [Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]; congr 1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    (conv_lhs => rw [hA_eq]); simp only [Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
  have hR : star x ⬝ᵥ ((A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)) *ᵥ x) =
      ∑ i : Fin k, a i ^ 2 * (star x ⬝ᵥ ((A₀ * M' i) *ᵥ x)) - star x ⬝ᵥ ((A₀ * J ^ 2) *ᵥ x) := by
    rw [Matrix.mul_sub, Matrix.mul_sum, Matrix.sub_mulVec, dotProduct_sub]; congr 1
    simp only [Matrix.mul_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  refine lt_of_lt_of_le (hbase.dotProduct_mulVec_pos hx) ?_
  rw [hL, hR]; exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hα_le i) ((hM' i).posSemidef.dotProduct_mulVec_nonneg x)) _

/-- Positive semidefiniteness of `A₀ * (∑ i, a_i² • M'_i - J²)` under entropy symmetrization,
monotone Maxwellians, and the strict subcharacteristic condition. -/
theorem collision_posSemidef_of_monotone_subcharacteristic {k p : ℕ} [NeZero k]
    {A₀ J : Matrix (Fin p) (Fin p) ℝ} {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)) :
    (A₀ * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)).PosSemidef :=
  (collision_posDef_of_monotone_subcharacteristic hA₀ hAJ hM' hsum hsub).posSemidef

/-- For symmetric two-wave Maxwellians (`a > 0`) under entropy symmetrization, monotonicity of
both blocks `A₀ * M'_i` is equivalent to `matrixSpectralRadius J < a`. -/
theorem twoWaveMaxwellianBlock_monotone_iff {p : ℕ} {A₀ J : Matrix (Fin p) (Fin p) ℝ}
    {a : ℝ} (ha : 0 < a) (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm) :
    (∀ i : Fin 2, (A₀ * twoWaveMaxwellianBlock J a i).PosDef) ↔ matrixSpectralRadius J < a := by
  set S := CFC.sqrt A₀; set Jtilde := S * J * S⁻¹
  have hS_unit : IsUnit S := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_sq : S * S = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  have hJtilde_symm : Jtilde.IsSymm := symm_conj_by_sqrt hA₀ hAJ
  have hJt_herm : Jtilde.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJtilde_symm
  have hconj_pm (c : ℝ) :
      A₀ * ((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - c • J)) =
        (1 / 2 : ℝ) • (star S * (1 - c • Jtilde) * S) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (sqrt_transpose_and_inv A₀).1, Matrix.mul_smul]; congr 1
    calc A₀ * (1 - c • J) = A₀ - c • (A₀ * J) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      _ = S * S - c • (S * Jtilde * S) := by
            rw [hS_sq]; congr 2
            calc A₀ * J = (S * S) * J * (S⁻¹ * S) := by
                    rw [hS_sq, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one]
              _ = S * Jtilde * S := by simp only [Jtilde, Matrix.mul_assoc]
      _ = S * (1 - c • Jtilde) * S := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  have hpm (c : ℝ) :
      (A₀ * ((1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - c • J))).PosDef ↔
        ∀ j : Fin p, c * hJt_herm.eigenvalues j < 1 := by
    rw [hconj_pm c]
    refine ⟨fun h ↦ ?_, fun h ↦ ((Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit).mpr
      ((hJt_herm.posDef_one_sub_smul_iff c).mpr h)).smul (by norm_num : (0 : ℝ) < 1 / 2)⟩
    have h' : (star S * (1 - c • Jtilde) * S).PosDef := by
      simpa [smul_smul] using h.smul (by norm_num : (0 : ℝ) < 2)
    exact (hJt_herm.posDef_one_sub_smul_iff c).mp
      ((Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit).mp h')
  have h0 := hpm a⁻¹; have h1 := hpm (-a⁻¹)
  rw [← twoWaveMaxwellianBlock_zero J a] at h0
  have hplus : (1 / 2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) - (-a⁻¹) • J) =
      twoWaveMaxwellianBlock J a 1 := by rw [twoWaveMaxwellianBlock_one, neg_smul, sub_neg_eq_add]
  rw [hplus] at h1
  rw [Fin.forall_fin_two, h0, h1, (matrixSpectralRadius_eq_of_conj hS_unit J).symm,
    matrixSpectralRadius_of_symm_lt_iff hJtilde_symm ha]
  refine ⟨fun ⟨hlt, hgt⟩ j ↦ ?_, fun hall ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [abs_lt]
    have hl : hJt_herm.eigenvalues j < a := by
      have := hlt j; rwa [inv_mul_lt_iff₀ ha, mul_one] at this
    have hr' : a⁻¹ * (-hJt_herm.eigenvalues j) < 1 := by linarith [hgt j]
    have hr : -hJt_herm.eigenvalues j < a := by rwa [inv_mul_lt_iff₀ ha, mul_one] at hr'
    exact ⟨by linarith, hl⟩
  · have := (abs_lt.mp (hall j)).2; rwa [inv_mul_lt_iff₀ ha, mul_one]
  · have hneg : -hJt_herm.eigenvalues j < a := by linarith [(abs_lt.mp (hall j)).1]
    have hr' : a⁻¹ * (-hJt_herm.eigenvalues j) < 1 := by rwa [inv_mul_lt_iff₀ ha, mul_one]
    linarith

/-- Asymmetric sharpness witness: without symmetric kinetic speeds (`a₀ ≠ -a₁`), monotone
Maxwellian blocks satisfying conservation and flux consistency do not imply
`matrixSpectralRadius J < min_i |a_i|` (witnessed on `a = ![-1, 3]` with `J = 2 • 1`). -/
theorem remark2_sharpness_asymmetric :
    let a : Fin 2 → ℝ := ![-1, 3]
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let J : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let M' : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.of fun _ _ ↦ (1 / 4 : ℝ), Matrix.of fun _ _ ↦ (3 / 4 : ℝ)]
    (∀ i, a i ≠ 0) ∧ A₀.PosDef ∧ (A₀ * J).IsSymm ∧
      (∑ i, M' i = 1) ∧ (∑ i, a i • M' i = J) ∧ (∀ i, (A₀ * M' i).PosDef) ∧
      ¬ (matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)) := by
  intro a A₀ J M'
  have hJsymm : J.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [a], Matrix.PosDef.one, by simpa [A₀] using hJsymm,
    ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp only [M', Fin.sum_univ_two, Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.one_apply]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp only [a, M', J, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul]; norm_num
  · intro i
    have hdiag {c : ℝ} (hc : 0 < c) : (A₀ * Matrix.of fun _ _ ↦ c).PosDef := by
      have heq : (A₀ * Matrix.of fun _ _ ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
        ext r s; fin_cases r; fin_cases s; simp [A₀]
      rw [heq, Matrix.posDef_diagonal_iff]; exact fun _ ↦ hc
    fin_cases i <;> exact hdiag (by norm_num)
  · have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|) = 1 :=
      le_antisymm (by simp [a]) (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [a])
    have hJ_diag : J = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [J]
    rw [hinf, matrixSpectralRadius_of_symm_lt_iff hJsymm (by norm_num : (0 : ℝ) < 1)]
    push Not; refine ⟨0, ?_⟩
    have heig := (Matrix.isHermitian_iff_isSymm.mpr hJsymm).eigenvalues_mem_spectrum_real 0
    have hspec : spectrum ℝ J = spectrum ℝ (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ))) :=
      congrArg (spectrum ℝ) hJ_diag
    rw [hspec, spectrum_diagonal] at heig; rcases heig with ⟨_, h⟩; norm_num [← h]

/-- Similarity of `m₂' - J²` to `(CFC.sqrt A₀)⁻¹ * K * (CFC.sqrt A₀)⁻¹` (`PosDef`) under entropy
symmetrization, monotone Maxwellians, and the strict subcharacteristic condition. -/
theorem subcharacteristic_diffusivity_pos_similarity {k p : ℕ} [NeZero k]
    {A₀ J : Matrix (Fin p) (Fin p) ℝ} {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)) :
    let m₂' := ∑ i : Fin k, a i ^ 2 • M' i
    let K := A₀ * (m₂' - J ^ 2)
    let S := CFC.sqrt A₀
    (S⁻¹ * K * S⁻¹).PosDef ∧ m₂' - J ^ 2 = S⁻¹ * (S⁻¹ * K * S⁻¹) * S := by
  intro m₂' K S
  have hK := collision_posDef_of_monotone_subcharacteristic hA₀ hAJ hM' hsum hsub
  have hS_unit : IsUnit S := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
  have hS_sq : S * S = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  have hPos : (S⁻¹ * K * S⁻¹).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hS_inv_unit (x := K)).mpr hK
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (sqrt_transpose_and_inv A₀).2] at h
  have hSS : S⁻¹ * (S⁻¹ * A₀) = 1 := by
    rw [← hS_sq, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hS_det]
  refine ⟨hPos, ?_⟩
  calc m₂' - J ^ 2 = 1 * (m₂' - J ^ 2) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (S⁻¹ * (S⁻¹ * A₀)) * (m₂' - J ^ 2) * (S⁻¹ * S) := by
          rw [hSS, Matrix.nonsing_inv_mul _ hS_det]
    _ = S⁻¹ * (S⁻¹ * K * S⁻¹) * S := by simp only [K, Matrix.mul_assoc]

/-- Invertibility and strictly positive real spectrum of `m₂' - J²` under entropy symmetrization,
monotone Maxwellians, and the strict subcharacteristic condition. -/
theorem subcharacteristic_diffusivity_isUnit_and_spectrum_pos {k p : ℕ} [NeZero k]
    {A₀ J : Matrix (Fin p) (Fin p) ℝ} {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|)) :
    let m₂' := ∑ i : Fin k, a i ^ 2 • M' i
    IsUnit (m₂' - J ^ 2).det ∧ ∀ μ ∈ spectrum ℝ (m₂' - J ^ 2), 0 < μ := by
  intro m₂'
  obtain ⟨hPos, hsim⟩ := subcharacteristic_diffusivity_pos_similarity hA₀ hAJ hM' hsum hsub
  set S := CFC.sqrt A₀
  have hS_unit : IsUnit S := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_det : IsUnit (S⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det S⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr hS_unit)
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · rw [hsim, Matrix.det_mul, Matrix.det_mul]
    exact (hS_inv_det.mul (isUnit_iff_ne_zero.mpr hPos.det_pos.ne')).mul hS_det
  · obtain ⟨s, hs, hs_inv⟩ := unit_of_isUnit hS_unit
    let v : (Matrix (Fin p) (Fin p) ℝ)ˣ := s⁻¹
    have hv : Units.val v = S⁻¹ := hs_inv
    have hv_inv : Units.val v⁻¹ = S := by simp [v, hs]
    have hsim_v : m₂' - J ^ 2 =
        Units.val v * (S⁻¹ * (A₀ * (m₂' - J ^ 2)) * S⁻¹) * Units.val v⁻¹ := by
      rw [hv, hv_inv]; exact hsim
    have hspec : spectrum ℝ (m₂' - J ^ 2) =
        spectrum ℝ (S⁻¹ * (A₀ * (m₂' - J ^ 2)) * S⁻¹) := by
      (conv_lhs => rw [hsim_v]); exact spectrum.units_conjugate (R := ℝ) (u := v)
    rw [hspec, hPos.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
    rcases hμ with ⟨i, rfl⟩; exact hPos.eigenvalues_pos i

/-- Equivalence of symmetry for `A₀ * D` and `D * A₀⁻¹` when `A₀.PosDef`. -/
theorem posDef_left_mul_isSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ D : Matrix n n ℝ} (hA₀ : A₀.PosDef) :
    (A₀ * D).IsSymm ↔ (D * A₀⁻¹).IsSymm := by
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have hA₀T : A₀ᵀ = A₀ := (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq
  have hA₀_inv_T : (A₀⁻¹)ᵀ = A₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA₀T]
  constructor
  · intro h
    have h1 : (A₀⁻¹ * (A₀ * D) * A₀⁻¹).IsSymm := by
      change (A₀⁻¹ * (A₀ * D) * A₀⁻¹)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hA₀_inv_T, h.eq, ← Matrix.mul_assoc]
    rwa [← Matrix.mul_assoc A₀⁻¹ A₀ D, Matrix.nonsing_inv_mul _ hA₀_det, Matrix.one_mul] at h1
  · intro h
    have h1 : (A₀ * (D * A₀⁻¹) * A₀).IsSymm := by
      change (A₀ * (D * A₀⁻¹) * A₀)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hA₀T, h.eq, ← Matrix.mul_assoc]
    rwa [Matrix.mul_assoc A₀ (D * A₀⁻¹) A₀, Matrix.mul_assoc D A₀⁻¹ A₀,
      Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one] at h1

/-- Equivalence of positive semidefiniteness for `A₀ * D` and `D * A₀⁻¹` (`A₀.PosDef`). -/
theorem posDef_left_mul_posSemidef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ D : Matrix n n ℝ} (hA₀ : A₀.PosDef) :
    (A₀ * D).PosSemidef ↔ (D * A₀⁻¹).PosSemidef := by
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have heq : A₀ * D = star A₀ * (D * A₀⁻¹) * A₀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one]
  rw [heq, Matrix.IsUnit.posSemidef_star_left_conjugate_iff hA₀.isUnit]

/-- Equivalence of positive definiteness for `A₀ * D` and `D * A₀⁻¹` (`A₀.PosDef`). -/
theorem posDef_left_mul_posDef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ D : Matrix n n ℝ} (hA₀ : A₀.PosDef) :
    (A₀ * D).PosDef ↔ (D * A₀⁻¹).PosDef := by
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have heq : A₀ * D = star A₀ * (D * A₀⁻¹) * A₀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one]
  rw [heq, Matrix.IsUnit.posDef_star_left_conjugate_iff hA₀.isUnit]

/-- Under entropy symmetrization, monotone Maxwellians, the strict subcharacteristic condition,
and `(D * A₀⁻¹).PosSemidef`, `P = (m₂' - J²) * A₀⁻¹ = A₀⁻¹ * K * A₀⁻¹` is positive definite,
`T = D * (m₂' - J²)⁻¹` is similar to `(CFC.sqrt P)⁻¹ * (D * A₀⁻¹) * (CFC.sqrt P)⁻¹`, and `T` is
diagonalizable over `ℝ` with non-negative eigenvalues (positive when `(D * A₀⁻¹).PosDef`). -/
theorem inv_collisionMatrix_similarity_and_spectrum {k p : ℕ} [NeZero k]
    {A₀ J D : Matrix (Fin p) (Fin p) ℝ} {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|))
    (hDA₀ : (D * A₀⁻¹).PosSemidef) :
    let m₂' := ∑ i : Fin k, a i ^ 2 • M' i
    let K := A₀ * (m₂' - J ^ 2)
    let P := (m₂' - J ^ 2) * A₀⁻¹
    let T := D * (m₂' - J ^ 2)⁻¹
    let R := CFC.sqrt P
    P.PosDef ∧ P = A₀⁻¹ * K * A₀⁻¹ ∧
      R⁻¹ * T * R = R⁻¹ * (D * A₀⁻¹) * R⁻¹ ∧ (R⁻¹ * (D * A₀⁻¹) * R⁻¹).PosSemidef ∧
      (∃ (Q : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ),
        (∀ i, 0 ≤ d i) ∧ T = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ T, 0 ≤ μ) ∧ ((D * A₀⁻¹).PosDef → ∀ μ ∈ spectrum ℝ T, 0 < μ) := by
  intro m₂' K P T R
  have hK := collision_posDef_of_monotone_subcharacteristic hA₀ hAJ hM' hsum hsub
  have hm₂_det := (subcharacteristic_diffusivity_isUnit_and_spectrum_pos hA₀ hAJ hM' hsum hsub).1
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have hA₀_inv_unit : IsUnit A₀⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA₀.isUnit
  have hA₀_inv_T : (A₀⁻¹)ᵀ = A₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian).eq]
  have hP_eq : P = A₀⁻¹ * K * A₀⁻¹ := by
    simp only [P, K, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA₀_det, Matrix.one_mul]
  have hP_pos : P.PosDef := by
    rw [hP_eq]
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hA₀_inv_unit (x := K)).mpr hK
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hA₀_inv_T] at h
  have hR_unit : IsUnit R := hP_pos.isStrictlyPositive.isUnit_cfcSqrt P
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_inv_unit : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR_unit
  have hR_sq : R * R = P := CFC.sqrt_mul_sqrt_self P hP_pos.posSemidef.nonneg
  have hP_inv : P⁻¹ = A₀ * (m₂' - J ^ 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc P * (A₀ * (m₂' - J ^ 2)⁻¹) = (m₂' - J ^ 2) * (A₀⁻¹ * A₀) * (m₂' - J ^ 2)⁻¹ := by
            simp only [P, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hm₂_det]
  have hR_inv_sq : R⁻¹ * R⁻¹ = P⁻¹ := by
    apply (Matrix.inv_eq_right_inv _).symm
    calc P * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [← hR_sq]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hR_det]
  have hsim : R⁻¹ * T * R = R⁻¹ * (D * A₀⁻¹) * R⁻¹ := by
    have hT : T = D * A₀⁻¹ * P⁻¹ := by
      simp only [T, hP_inv, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc D A₀⁻¹ A₀, Matrix.nonsing_inv_mul _ hA₀_det, Matrix.mul_one]
    calc R⁻¹ * T * R = R⁻¹ * (D * A₀⁻¹) * R⁻¹ * (R⁻¹ * R) := by
            rw [hT, ← hR_inv_sq]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (D * A₀⁻¹) * R⁻¹ := by rw [Matrix.nonsing_inv_mul _ hR_det, Matrix.mul_one]
  set M := R⁻¹ * (D * A₀⁻¹) * R⁻¹
  have hM_psd : M.PosSemidef := by
    have h := hDA₀.conjTranspose_mul_mul_same R⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, (sqrt_transpose_and_inv P).2] at h
  obtain ⟨U, hM_diag, _⟩ := isHermitian_diag_conj hM_psd.isHermitian
  obtain ⟨r, hr, hr_inv⟩ := unit_of_isUnit hR_unit
  have hT_r : T = Units.val r * M * Units.val r⁻¹ := by
    rw [hr, hr_inv]
    calc T = (R * R⁻¹) * T * (R * R⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.one_mul, Matrix.mul_one]
      _ = R * (R⁻¹ * T * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R * M * R⁻¹ := by rw [hsim]
  have hT_diag : T = (r * U) * Matrix.diagonal hM_psd.isHermitian.eigenvalues * (r * U)⁻¹ := by
    rw [hT_r]; (conv_lhs => rw [hM_diag]); simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]
  have hspec : spectrum ℝ T = spectrum ℝ M := by
    rw [hT_r]; exact spectrum.units_conjugate (R := ℝ) (u := r)
  refine ⟨hP_pos, hP_eq, hsim, hM_psd, ⟨r * U, hM_psd.isHermitian.eigenvalues,
    fun i ↦ hM_psd.eigenvalues_nonneg i, hT_diag⟩, fun μ hμ ↦ ?_, fun hDA₀_pd μ hμ ↦ ?_⟩
  · rw [hspec, hM_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
    rcases hμ with ⟨i, rfl⟩; exact hM_psd.eigenvalues_nonneg i
  · have hM_pd : M.PosDef := by
      have h :=
        (Matrix.IsUnit.posDef_star_left_conjugate_iff hR_inv_unit (x := D * A₀⁻¹)).mpr hDA₀_pd
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        (sqrt_transpose_and_inv P).2] at h
    rw [hspec, hM_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
    rcases hμ with ⟨i, rfl⟩; exact hM_pd.eigenvalues_pos i

/-- Scaled inverse collision matrix spectrum (without assuming `D` or `Ωinv` invertible): when
`0 < ω` and `(ε * ω) • Ωinv = D * (m₂' - J²)⁻¹`, `ε • Ωinv` is diagonalizable over `ℝ` with
non-negative real eigenvalues; when additionally `0 < ε` and `(D * A₀⁻¹).PosDef`, `ε • Ωinv`
(and any invertible `Ωtilde` with `Ωinv = Ωtilde⁻¹`) has strictly positive real eigenvalues. -/
theorem eps_inv_collisionMatrix_spectrum_nonneg {k p : ℕ} [NeZero k]
    {A₀ J D Ωinv : Matrix (Fin p) (Fin p) ℝ}
    {M' : Fin k → Matrix (Fin p) (Fin p) ℝ} {a : Fin k → ℝ} {ε ω : ℝ}
    (hA₀ : A₀.PosDef) (hAJ : (A₀ * J).IsSymm)
    (hM' : ∀ i : Fin k, (A₀ * M' i).PosDef) (hsum : ∑ i : Fin k, M' i = 1)
    (hsub : matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |a i|))
    (hDA₀ : (D * A₀⁻¹).PosSemidef) (hω : 0 < ω)
    (hT : (ε * ω) • Ωinv = D * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)⁻¹) :
    (∃ (Q : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ),
        (∀ i, 0 ≤ d i) ∧ ε • Ωinv = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ (ε • Ωinv), 0 ≤ μ) ∧
      (0 < ε → (D * A₀⁻¹).PosDef →
        (∀ μ ∈ spectrum ℝ (ε • Ωinv), 0 < μ) ∧
          ∀ {Ωtilde : Matrix (Fin p) (Fin p) ℝ}, IsUnit Ωtilde.det → Ωinv = Ωtilde⁻¹ →
            ∀ lam ∈ spectrum ℝ Ωtilde, 0 < lam) := by
  obtain ⟨_, _, _, _, ⟨Q, d, hd_nonneg, hT_diag⟩, hT_nonneg, hT_pos⟩ :=
    inv_collisionMatrix_similarity_and_spectrum hA₀ hAJ hM' hsum hsub hDA₀
  set T := D * (∑ i : Fin k, a i ^ 2 • M' i - J ^ 2)⁻¹
  have heps : ε • Ωinv = ω⁻¹ • T := by
    calc ε • Ωinv = (ω⁻¹ * (ε * ω)) • Ωinv := by congr 1; field_simp [hω.ne']
      _ = ω⁻¹ • ((ε * ω) • Ωinv) := (smul_smul _ _ _).symm
      _ = ω⁻¹ • T := by rw [hT]
  let w : ℝˣ := Units.mk0 ω hω.ne'
  have hmem_iff : ∀ μ : ℝ, μ ∈ spectrum ℝ (ε • Ωinv) ↔ ω * μ ∈ spectrum ℝ T := fun μ ↦ by
    have h1 : ε • Ωinv = (w⁻¹ : ℝˣ) • T := by
      rw [heps, Units.smul_def, Units.val_inv_eq_inv_val]; rfl
    rw [h1]; (conv_lhs => rw [← inv_smul_smul w μ])
    rw [spectrum.smul_mem_smul_iff]; rfl
  refine ⟨⟨Q, ω⁻¹ • d, fun i ↦ mul_nonneg (inv_nonneg.mpr hω.le) (hd_nonneg i), ?_⟩,
    fun μ hμ ↦ (mul_nonneg_iff_of_pos_left hω).mp (hT_nonneg _ ((hmem_iff μ).mp hμ)),
    fun hε hDA₀_pd ↦ ?_⟩
  · rw [heps, hT_diag, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  · have hpos_eps : ∀ μ ∈ spectrum ℝ (ε • Ωinv), 0 < μ := fun μ hμ ↦
      (mul_pos_iff_of_pos_left hω).mp (hT_pos hDA₀_pd _ ((hmem_iff μ).mp hμ))
    refine ⟨hpos_eps, fun {Ωtilde} hΩ hΩinv lam hlam ↦ ?_⟩
    obtain ⟨u, hu, hu_inv⟩ := unit_of_isUnit ((Matrix.isUnit_iff_isUnit_det Ωtilde).mpr hΩ)
    have hlam_inv : lam⁻¹ ∈ spectrum ℝ Ωinv := by
      rw [hΩinv, ← hu_inv, ← spectrum.map_inv u, Set.inv_mem_inv, hu]; exact hlam
    let e : ℝˣ := Units.mk0 ε hε.ne'
    have hmem : ε * lam⁻¹ ∈ spectrum ℝ (ε • Ωinv) := by
      change e • lam⁻¹ ∈ spectrum ℝ (e • Ωinv)
      exact spectrum.smul_mem_smul_iff.mpr hlam_inv
    exact inv_pos.mp ((mul_pos_iff_of_pos_left hε).mp (hpos_eps _ hmem))

end Section3_3

end Papers.arxiv_2310_08356
