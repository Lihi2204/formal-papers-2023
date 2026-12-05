module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.Complex.ProjectiveSpace
public import Papers.arxiv_2312_14807.QuantumFisher
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Quantum Geometric Tensor, Fubini–Study Kähler Metric, and Pure-State Reduction

This module formalizes Section 3.3 of *The Geometry of Quantum Computing* (`arXiv:2312.14807v1`)
under standard Lean axioms:

1. **Quantum Geometric Tensor (QGT) and Fubini–Study Kähler geometry**: conjugate symmetry,
   Cauchy–Schwarz non-negativity, radial/phase gauge annihilation, projective gauge invariance on
   rays in $\mathbf{P}(\mathcal{H})$, unitary/isometry invariance, Wirtinger partial derivative
   identity $\partial_{z_i}\partial_{\bar z_j} K = g_{i\bar j}$ for `fubiniStudyPotential` via
   `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`, global Kähler and unitary-isometry
   bridges to `TauCeti.fubiniStudyKahlerForm`, `TauCeti.fubiniStudyMetric`, and
   `TauCeti.unitaryRiemannianIsometry`, equivalence of QGT on `affineLift` with
   `fubiniStudyAffineMatrix` and $\frac{1}{2}\mathrm{TauCeti.fsHerm}$, and pure-state identity
   $F_Q = 4\,\mathrm{Re}\,Q_\psi$ (together with its polarized symmetric bilinear version).

## Main declarations

* `Papers.«arxiv-2312.14807».conj_quantumGeometricTensor`
* `Papers.«arxiv-2312.14807».quantumGeometricTensor_gauge_invariant`
* `Papers.«arxiv-2312.14807».quantumGeometricTensor_linearIsometry`
* `Papers.«arxiv-2312.14807».conjWirtingerDeriv_fubiniStudyPotential`
* `Papers.«arxiv-2312.14807».wirtingerDeriv_conjWirtingerDeriv_fubiniStudyPotential`
* `Papers.«arxiv-2312.14807».fubiniStudy_projective_kahler_and_unitary_invariance`
* `Papers.«arxiv-2312.14807».quantumGeometricTensor_affineLift_eq_fubiniStudy`
* `Papers.«arxiv-2312.14807».quantumGeometricTensor_affineLift_eq_half_fsHerm`
* `Papers.«arxiv-2312.14807».quantumFisherReal_pure_eq_four_mul_re_qgt`
* `Papers.«arxiv-2312.14807».qubit_pure_qgt_and_quantumFisher_ket0`
* `Papers.«arxiv-2312.14807».trace_pureDensityOp_deriv_sq_ne_trace_deriv_ket0`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §3.3 (`\label{qgt-sec}`,
  ll. 956–1066): Fubini–Study Kähler discussion (`\label{fs}`, ll. 966–1026), Definition 3.10
  (`\label{khaler}`), Proposition 3.11 (ll. 1049–1051), and Proposition 3.12 (ll. 1057–1065). See
  `README.md#formalization-notes` and `trace_pureDensityOp_deriv_sq_ne_trace_deriv_ket0`.
-/

public section

namespace Papers.arxiv_2312_14807

open Bundle Filter Topology Manifold Projectivization
open scoped BigOperators ContDiff LinearAlgebra.Projectivization MatrixGroups

/-! ### Quantum Geometric Tensor, Fubini–Study Kähler Metric, and Pure-State Reduction -/

/-- Hermitian conjugate symmetry $\overline{Q_\psi(u, v)} = Q_\psi(v, u)$ of the Quantum Geometric
Tensor. -/
theorem conj_quantumGeometricTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ u v : H) :
    starRingEnd ℂ (quantumGeometricTensor ψ u v) = quantumGeometricTensor ψ v u := by
  rw [quantumGeometricTensor_def, quantumGeometricTensor_def, map_sub, map_div₀, map_div₀,
    map_mul, map_pow, inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm,
    mul_comm (inner ℂ ψ u) (inner ℂ v ψ)]

/-- Vanishing imaginary part and Cauchy–Schwarz non-negativity $0 \le \mathrm{Re}\,Q_\psi(u, u)$ of
`quantumGeometricTensor` on diagonal tangent pairs. -/
theorem quantumGeometricTensor_self_im_and_re_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ u : H) :
    (quantumGeometricTensor ψ u u).im = 0 ∧ 0 ≤ (quantumGeometricTensor ψ u u).re := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [quantumGeometricTensor_def]
  · have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    have hψψ : inner ℂ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have huu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have hprod : inner ℂ u ψ * inner ℂ ψ u = ((‖inner ℂ ψ u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm u ψ, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcast :
        quantumGeometricTensor ψ u u =
          (((‖u‖ ^ 2 / ‖ψ‖ ^ 2 - ‖inner ℂ ψ u‖ ^ 2 / (‖ψ‖ ^ 2) ^ 2 : ℝ)) : ℂ) := by
      rw [quantumGeometricTensor_def, hψψ, huu, hprod]
      push_cast
      rfl
    refine ⟨by rw [hcast, Complex.ofReal_im], ?_⟩
    rw [hcast, Complex.ofReal_re]
    have hcs : ‖inner ℂ ψ u‖ ^ 2 ≤ ‖ψ‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) ψ u
      nlinarith [norm_nonneg (inner ℂ ψ u)]
    have hden : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos hnorm_pos
    rw [div_sub_div _ _ hden.ne' (pow_ne_zero 2 hden.ne')]
    refine div_nonneg ?_ (by positivity)
    nlinarith

/-- Radial and phase tangent variations $c \cdot \psi$ lie in the kernel of
`quantumGeometricTensor`. -/
theorem quantumGeometricTensor_smul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ u v : H) (c : ℂ) :
    quantumGeometricTensor ψ (c • ψ) v = 0 ∧ quantumGeometricTensor ψ u (c • ψ) = 0 := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [quantumGeometricTensor_def]
  · have hψψ_ne : inner ℂ ψ ψ ≠ 0 := inner_self_ne_zero.mpr hψ
    refine ⟨?_, ?_⟩
    · rw [quantumGeometricTensor_def, inner_smul_left, inner_smul_left]
      field_simp [hψψ_ne]
      ring
    · rw [quantumGeometricTensor_def, inner_smul_right, inner_smul_right]
      field_simp [hψψ_ne]
      ring

/-- Projective gauge invariance of `quantumGeometricTensor` under arbitrary nonzero rescaling
$\psi \mapsto c\psi$ and radial/phase shifts $d\psi \mapsto c\,d\psi + \alpha\psi$, showing that
`quantumGeometricTensor` descends to complex projective rays in $\mathbf{P}(\mathcal{H})$. -/
theorem quantumGeometricTensor_gauge_invariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ : H} (hψ : ψ ≠ 0) (u v : H) {c : ℂ} (hc : c ≠ 0) (α β : ℂ) :
    quantumGeometricTensor (c • ψ) (c • u + α • ψ) (c • v + β • ψ) =
      quantumGeometricTensor ψ u v := by
  have hshift_left : ∀ x y : H, ∀ γ : ℂ,
      quantumGeometricTensor ψ (x + γ • ψ) y = quantumGeometricTensor ψ x y := by
    intro x y γ
    have h0 := (quantumGeometricTensor_smul_self ψ x y γ).1
    calc
      quantumGeometricTensor ψ (x + γ • ψ) y
        = quantumGeometricTensor ψ x y + quantumGeometricTensor ψ (γ • ψ) y := by
          simp only [quantumGeometricTensor_def, inner_add_left]
          ring
      _ = quantumGeometricTensor ψ x y := by rw [h0, add_zero]
  have hshift_right : ∀ x y : H, ∀ γ : ℂ,
      quantumGeometricTensor ψ x (y + γ • ψ) = quantumGeometricTensor ψ x y := by
    intro x y γ
    rw [← conj_quantumGeometricTensor, hshift_left y x γ, conj_quantumGeometricTensor]
  have hscale : ∀ x y : H,
      quantumGeometricTensor (c • ψ) (c • x) (c • y) = quantumGeometricTensor ψ x y := by
    intro x y
    have hcc : starRingEnd ℂ c * c ≠ 0 := mul_ne_zero (map_ne_zero _ |>.mpr hc) hc
    have hψψ : inner ℂ ψ ψ ≠ 0 := inner_self_ne_zero.mpr hψ
    simp only [quantumGeometricTensor_def, inner_smul_left, inner_smul_right]
    field_simp [hcc, hψψ, hc]
  have hu : c • u + α • ψ = c • (u + (c⁻¹ * α) • ψ) := by
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc]
  have hv : c • v + β • ψ = c • (v + (c⁻¹ * β) • ψ) := by
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc]
  rw [hu, hv, hscale, hshift_left, hshift_right]

/-- Unitary / linear-isometry invariance of `quantumGeometricTensor` under any complex linear
isometry `U : H₁ →ₗᵢ[ℂ] H₂`. -/
theorem quantumGeometricTensor_linearIsometry {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ →ₗᵢ[ℂ] H₂) (ψ dψ₁ dψ₂ : H₁) :
    quantumGeometricTensor (U ψ) (U dψ₁) (U dψ₂) = quantumGeometricTensor ψ dψ₁ dψ₂ := by
  simp only [quantumGeometricTensor_def, U.inner_map_map]

/-- Identification of `fubiniStudyPotential` with $\log(\mathrm{TauCeti.fsR2}\,z)$. -/
theorem fubiniStudyPotential_eq_log_fsR2 {N : ℕ} (z : Fin N → ℂ) :
    fubiniStudyPotential z = Real.log (TauCeti.fsR2 z) := by
  rw [fubiniStudyPotential_def, TauCeti.fsR2_def]

private lemma hasFDerivAt_fsR2 {N : ℕ} (z : Fin N → ℂ) :
    HasFDerivAt TauCeti.fsR2
      (∑ k : Fin N,
        ((2 * (z k).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)) +
          (2 * (z k).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)))) z := by
  have hterm :
      ∀ k : Fin N,
        HasFDerivAt (fun w : Fin N → ℂ ↦ ‖w k‖ ^ 2)
          ((2 * (z k).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)) +
            (2 * (z k).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k))) z := by
    intro k
    let rek : (Fin N → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
    let imk : (Fin N → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
    have hre := rek.hasFDerivAt (x := z)
    have him := imk.hasFDerivAt (x := z)
    have hsq := (hre.mul hre).add (him.mul him)
    have hfn : ((rek * rek) + (imk * imk) : (Fin N → ℂ) → ℝ) = fun w ↦ ‖w k‖ ^ 2 := by
      ext w
      simp only [Pi.add_apply, Pi.mul_apply, rek, imk, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hfn] at hsq
    convert hsq using 1
    ext v
    simp only [rek, imk, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have hconst := hsum.const_add (1 : ℝ)
  have hfn : (fun w : Fin N → ℂ ↦ 1 + (∑ k : Fin N, fun w' : Fin N → ℂ ↦ ‖w' k‖ ^ 2) w) =
      TauCeti.fsR2 := by
    ext w; simp [TauCeti.fsR2_def]
  rwa [hfn] at hconst

/-- First antiholomorphic Wirtinger derivative of the Fubini–Study Kähler potential using
`TauCeti.conjWirtingerDeriv`: $\partial_{\bar z_j} K(z) = z_j / (1 + \sum_k |z_k|^2)$. -/
theorem conjWirtingerDeriv_fubiniStudyPotential {N : ℕ} (j : Fin N) (z : Fin N → ℂ) :
    TauCeti.conjWirtingerDeriv
      (fun w : Fin N → ℂ ↦ (fubiniStudyPotential w : ℂ)) z (Pi.single j 1) =
      z j / (TauCeti.fsR2 z : ℂ) := by
  have hr_pos : 0 < TauCeti.fsR2 z := TauCeti.fsR2_pos z
  have hlog : HasFDerivAt fubiniStudyPotential
      ((TauCeti.fsR2 z)⁻¹ •
        ∑ k : Fin N,
          ((2 * (z k).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)) +
            (2 * (z k).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)))) z := by
    have h := (hasFDerivAt_fsR2 z).log hr_pos.ne'
    simpa [funext fubiniStudyPotential_eq_log_fsR2] using h
  have hC := (Complex.ofRealCLM.hasFDerivAt.comp z hlog).fderiv
  change fderiv ℝ (fun w : Fin N → ℂ ↦ (fubiniStudyPotential w : ℂ)) z = _ at hC
  have hsmul : Complex.I • Pi.single j (1 : ℂ) = Pi.single j Complex.I := by
    ext k; by_cases hk : k = j <;> simp [hk]
  rw [TauCeti.conjWirtingerDeriv_apply, hsmul, hC]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Pi.single_apply]
  have h1 :
      (∑ k : Fin N,
          (2 * (z k).re * (if k = j then (1 : ℂ) else 0).re +
            2 * (z k).im * (if k = j then (1 : ℂ) else 0).im)) =
        2 * (z j).re := by
    have ht :
        ∀ k : Fin N,
          2 * (z k).re * (if k = j then (1 : ℂ) else 0).re +
              2 * (z k).im * (if k = j then (1 : ℂ) else 0).im =
            if k = j then 2 * (z j).re else 0 := by
      intro k; by_cases hkj : k = j <;> simp [hkj]
    simp_rw [ht]; simp
  have hI :
      (∑ k : Fin N,
          (2 * (z k).re * (if k = j then Complex.I else 0).re +
            2 * (z k).im * (if k = j then Complex.I else 0).im)) =
        2 * (z j).im := by
    have ht :
        ∀ k : Fin N,
          2 * (z k).re * (if k = j then Complex.I else 0).re +
              2 * (z k).im * (if k = j then Complex.I else 0).im =
            if k = j then 2 * (z j).im else 0 := by
      intro k; by_cases hkj : k = j <;> simp [hkj]
    simp_rw [ht]; simp
  rw [h1, hI]
  have hre_im : ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hr_ne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  push_cast
  calc
    (2 : ℂ)⁻¹ * ((TauCeti.fsR2 z : ℂ)⁻¹ * (2 * ((z j).re : ℂ)) +
        Complex.I * ((TauCeti.fsR2 z : ℂ)⁻¹ * (2 * ((z j).im : ℂ))))
      = (((z j).re : ℂ) + Complex.I * ((z j).im : ℂ)) / (TauCeti.fsR2 z : ℂ) := by
        field_simp [hr_ne]
    _ = z j / (TauCeti.fsR2 z : ℂ) := by rw [hre_im]

/-- Second mixed Wirtinger derivative identity
$\frac{\partial^2 K}{\partial z_i\,\partial \bar z_j}(z) = g_{i\bar j}(z)$ using
`TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_fubiniStudyPotential {N : ℕ} (i j : Fin N)
    (z : Fin N → ℂ) :
    TauCeti.wirtingerDeriv
      (fun w : Fin N → ℂ ↦
        TauCeti.conjWirtingerDeriv
          (fun w' : Fin N → ℂ ↦ (fubiniStudyPotential w' : ℂ)) w (Pi.single j 1))
      z (Pi.single i 1) = fubiniStudyAffineMatrix z i j := by
  have heq :
      (fun w : Fin N → ℂ ↦
        TauCeti.conjWirtingerDeriv
          (fun w' : Fin N → ℂ ↦ (fubiniStudyPotential w' : ℂ)) w (Pi.single j 1)) =
        fun w : Fin N → ℂ ↦ w j * ((TauCeti.fsR2 w)⁻¹ : ℝ) := by
    ext w
    rw [conjWirtingerDeriv_fubiniStudyPotential, Complex.ofReal_inv, div_eq_mul_inv]
  have hsmul : Complex.I • Pi.single i (1 : ℂ) = Pi.single i Complex.I := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [heq, TauCeti.wirtingerDeriv_apply, hsmul]
  have hr_pos : 0 < TauCeti.fsR2 z := TauCeti.fsR2_pos z
  let dR := ∑ k : Fin N,
    ((2 * (z k).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)) +
      (2 * (z k).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)))
  let proj_j : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) j
  have h1_inv : HasDerivAt Inv.inv (-(TauCeti.fsR2 z ^ 2)⁻¹) (TauCeti.fsR2 z) :=
    hasDerivAt_inv hr_pos.ne'
  have hinvR := h1_inv.comp_hasFDerivAt z (hasFDerivAt_fsR2 z)
  have hinvC := Complex.ofRealCLM.hasFDerivAt.comp z hinvR
  have hprod := (proj_j.hasFDerivAt (x := z) |>.mul hinvC).fderiv
  change fderiv ℝ (fun w : Fin N → ℂ ↦ w j * (((TauCeti.fsR2 w)⁻¹ : ℝ) : ℂ)) z = _ at hprod
  rw [hprod]
  have hdR_1 : dR (Pi.single i (1 : ℂ)) = 2 * (z i).re := by
    simp only [dR, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Pi.single_apply]
    have ht :
        ∀ k : Fin N,
          2 * (z k).re * (if k = i then (1 : ℂ) else 0).re +
              2 * (z k).im * (if k = i then (1 : ℂ) else 0).im =
            if k = i then 2 * (z i).re else 0 := by
      intro k; by_cases hki : k = i <;> simp [hki]
    simp_rw [ht]; simp
  have hdR_I : dR (Pi.single i Complex.I) = 2 * (z i).im := by
    simp only [dR, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Pi.single_apply]
    have ht :
        ∀ k : Fin N,
          2 * (z k).re * (if k = i then Complex.I else 0).re +
              2 * (z k).im * (if k = i then Complex.I else 0).im =
            if k = i then 2 * (z i).im else 0 := by
      intro k; by_cases hki : k = i <;> simp [hki]
    simp_rw [ht]; simp
  change _ = _
  simp only [proj_j, add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    neg_smul, neg_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    show (∑ k : Fin N,
      ((2 * (z k).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)) +
        (2 * (z k).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)))) = dR from rfl,
    hdR_1, hdR_I, Pi.single_apply]
  have hconj_i : ((z i).re : ℂ) - Complex.I * ((z i).im : ℂ) = starRingEnd ℂ (z i) := by
    apply Complex.ext <;> simp
  have hr_ne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [fubiniStudyAffineMatrix_apply, ← TauCeti.fsR2_def, ← hconj_i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, smul_eq_mul]
    push_cast
    field_simp [hr_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    push_cast
    field_simp [hr_ne]
    ring

/-- Global Kähler, closedness, complex-structure involution $J^2 = -I$, Riemannian-symplectic
compatibility $g(u, v) = \omega(u, Jv)$, and unitary $U(N + 1)$-isometry properties of complex
projective space $\mathbf{P}^N(\mathbb{C})$ connected to `TauCeti.fubiniStudyKahlerForm`,
`TauCeti.fubiniStudyMetric`, and `TauCeti.unitaryRiemannianIsometry`. -/
theorem fubiniStudy_projective_kahler_and_unitary_invariance (N : ℕ) :
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
      (ℙ ℂ (Fin (N + 1) → ℂ))
    (TauCeti.fubiniStudyKahlerForm N).IsClosed ∧
      (TauCeti.fubiniStudyKahlerForm N).IsKahler (Fin N → ℂ) ∧
      J.IsKahlerStructure ∧
      (∀ (x : ℙ ℂ (Fin (N + 1) → ℂ)) (u : TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
        J x (J x u) = -u) ∧
      (∀ (x : ℙ ℂ (Fin (N + 1) → ℂ)) (u v : TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
        inner ℝ u v = (TauCeti.fubiniStudyKahlerForm N).eval₂ x u (J x v)) ∧
      (∀ (U : Matrix.unitaryGroup (Fin (N + 1)) ℂ) (x : ℙ ℂ (Fin (N + 1) → ℂ))
          (u v : TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
        inner ℝ
          (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) (TauCeti.unitaryRiemannianIsometry N U) x u)
          (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) (TauCeti.unitaryRiemannianIsometry N U) x v) =
          inner ℝ u v) := by
  intro J
  refine ⟨TauCeti.isClosed_fubiniStudyKahlerForm N,
    TauCeti.isKahler_fubiniStudyKahlerForm N,
    TauCeti.isKahlerStructure_fubiniStudy N,
    fun x u ↦ J.apply_apply x u,
    fun x u v ↦ TauCeti.fubiniStudy_inner_eq_eval₂_J x u v,
    fun U x u v ↦ ?_⟩
  rw [TauCeti.coe_unitaryRiemannianIsometry]
  exact TauCeti.unitaryAction_isRiemannianIsometry U x u v

/-- Inhomogeneous affine chart lift `z ↦ (1, z_0, ..., z_{N-1})` from `Fin N → ℂ` into
`EuclideanSpace ℂ (Fin (N + 1))`. -/
noncomputable def affineLift {N : ℕ} (z : Fin N → ℂ) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℂ) z)

/-- Tangent vector lift `u ↦ (0, u_0, ..., u_{N-1})` on the inhomogeneous affine chart into
`EuclideanSpace ℂ (Fin (N + 1))`. -/
noncomputable def affineTangentLift {N : ℕ} (u : Fin N → ℂ) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons (0 : ℂ) u)

lemma affineLift_def {N : ℕ} (z : Fin N → ℂ) :
    affineLift z = WithLp.toLp 2 (Fin.cons (1 : ℂ) z) := by rfl

lemma affineTangentLift_def {N : ℕ} (u : Fin N → ℂ) :
    affineTangentLift u = WithLp.toLp 2 (Fin.cons (0 : ℂ) u) := by rfl

@[simp]
lemma affineLift_zero_coord {N : ℕ} (z : Fin N → ℂ) : affineLift z 0 = 1 := by
  rfl

@[simp]
lemma affineLift_succ_coord {N : ℕ} (z : Fin N → ℂ) (k : Fin N) :
    affineLift z k.succ = z k := by
  rfl

@[simp]
lemma affineTangentLift_zero_coord {N : ℕ} (u : Fin N → ℂ) : affineTangentLift u 0 = 0 := by
  rfl

@[simp]
lemma affineTangentLift_succ_coord {N : ℕ} (u : Fin N → ℂ) (k : Fin N) :
    affineTangentLift u k.succ = u k := by
  rfl

private lemma inner_affineLift_self {N : ℕ} (z : Fin N → ℂ) :
    inner ℂ (affineLift z) (affineLift z) = (TauCeti.fsR2 z : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, affineLift_zero_coord, TauCeti.fsR2_def]
  simp only [affineLift_succ_coord, RCLike.inner_apply, map_one, mul_one, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma inner_affineTangentLift_affineTangentLift {N : ℕ} (u v : Fin N → ℂ) :
    inner ℂ (affineTangentLift u) (affineTangentLift v) = TauCeti.fsHinner v u := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, TauCeti.fsHinner_def]
  simp only [affineTangentLift_zero_coord, affineTangentLift_succ_coord, RCLike.inner_apply,
    map_zero, zero_mul, zero_add]

private lemma inner_affineTangentLift_affineLift {N : ℕ} (u z : Fin N → ℂ) :
    inner ℂ (affineTangentLift u) (affineLift z) = TauCeti.fsHinner z u := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, TauCeti.fsHinner_def]
  simp only [affineTangentLift_zero_coord, affineLift_zero_coord, affineTangentLift_succ_coord,
    affineLift_succ_coord, RCLike.inner_apply, map_zero, mul_zero, zero_add]

private lemma inner_affineLift_affineTangentLift {N : ℕ} (z v : Fin N → ℂ) :
    inner ℂ (affineLift z) (affineTangentLift v) = TauCeti.fsHinner v z := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, TauCeti.fsHinner_def]
  simp only [affineLift_zero_coord, affineTangentLift_zero_coord, affineLift_succ_coord,
    affineTangentLift_succ_coord, RCLike.inner_apply, zero_mul, zero_add]

/-- Equivalence between `quantumGeometricTensor` on the inhomogeneous affine lift `affineLift z`
and the Fubini–Study Hermitian matrix `fubiniStudyAffineMatrix`:
$Q_{\psi(z)}(u, v) = \sum_{i, j} g_{i\bar j}(z)\, v_i \bar u_j =
\sum_{i, j} \bar u_i\, g_{j\bar i}(z)\, v_j$. -/
theorem quantumGeometricTensor_affineLift_eq_fubiniStudy {N : ℕ} (z u v : Fin N → ℂ) :
    quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v) =
      ∑ i : Fin N, ∑ j : Fin N, fubiniStudyAffineMatrix z i j * v i * starRingEnd ℂ (u j) ∧
    quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v) =
      ∑ i : Fin N, ∑ j : Fin N, starRingEnd ℂ (u i) * fubiniStudyAffineMatrix z j i * v j := by
  have h1 :
      quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v) =
        ∑ i : Fin N, ∑ j : Fin N, fubiniStudyAffineMatrix z i j * v i * starRingEnd ℂ (u j) := by
    rw [quantumGeometricTensor_def, inner_affineTangentLift_affineTangentLift,
      inner_affineTangentLift_affineLift, inner_affineLift_affineTangentLift,
      inner_affineLift_self]
    have hr_ne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
    simp only [fubiniStudyAffineMatrix_apply, ← TauCeti.fsR2_def]
    have hrow :
        ∀ i : Fin N,
          (∑ j : Fin N,
              (((TauCeti.fsR2 z : ℂ) * (if i = j then 1 else 0) -
                  starRingEnd ℂ (z i) * z j) /
                (TauCeti.fsR2 z : ℂ) ^ 2) * v i * starRingEnd ℂ (u j)) =
            ((TauCeti.fsR2 z : ℂ) * (v i * starRingEnd ℂ (u i)) -
              (v i * starRingEnd ℂ (z i)) * ∑ j : Fin N, z j * starRingEnd ℂ (u j)) /
              (TauCeti.fsR2 z : ℂ) ^ 2 := by
      intro i
      have hsplit :
          ∀ j : Fin N,
            (((TauCeti.fsR2 z : ℂ) * (if i = j then 1 else 0) -
                starRingEnd ℂ (z i) * z j) /
              (TauCeti.fsR2 z : ℂ) ^ 2) * v i * starRingEnd ℂ (u j) =
              ((if j = i then (TauCeti.fsR2 z : ℂ) * (v i * starRingEnd ℂ (u i)) else 0) -
                (v i * starRingEnd ℂ (z i)) * (z j * starRingEnd ℂ (u j))) /
                (TauCeti.fsR2 z : ℂ) ^ 2 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [hji, Ne.symm hji]; ring
      simp_rw [hsplit, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hrow, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← TauCeti.fsHinner_def]
    field_simp [hr_ne]
  refine ⟨h1, h1.trans ?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Bridge from `quantumGeometricTensor` on `affineLift` to `TauCeti.fsHerm`, `TauCeti.fsMetric`,
and the pullback of `TauCeti.fubiniStudyKahlerForm`, exhibiting the decomposition $h = g - i\omega$
in inhomogeneous coordinates. -/
theorem quantumGeometricTensor_affineLift_eq_half_fsHerm {N : ℕ} (z u v : Fin N → ℂ) :
    quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v) =
      (1 / 2 : ℂ) * TauCeti.fsHerm z v u ∧
    (quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v)).re =
      (1 / 2 : ℝ) * TauCeti.fsMetric z u v ∧
    TauCeti.fsHerm z u v =
      (TauCeti.fsMetric z u v : ℂ) -
        Complex.I *
          ((TauCeti.SmoothForm.mpullback (affineChart (K := ℂ) 0).symm
            (TauCeti.contMDiff_affineChart_symm_real 0 ∞)
            (TauCeti.fubiniStudyKahlerForm N)).eval₂ z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) : ℂ) := by
  have hqgt :
      quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v) =
        (1 / 2 : ℂ) * TauCeti.fsHerm z v u := by
    rw [quantumGeometricTensor_def, inner_affineTangentLift_affineTangentLift,
      inner_affineTangentLift_affineLift, inner_affineLift_affineTangentLift,
      inner_affineLift_self, TauCeti.fsHerm_def]
    ring
  have hre :
      (quantumGeometricTensor (affineLift z) (affineTangentLift u) (affineTangentLift v)).re =
        (1 / 2 : ℝ) * TauCeti.fsMetric z u v := by
    rw [hqgt, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← TauCeti.fsMetric_def,
      TauCeti.fsMetric_symm]
  refine ⟨hqgt, hre, ?_⟩
  rw [TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂ 0 z]
  simp only [ContinuousLinearEquiv.apply_symm_apply, TauCeti.fsMetric_def, Complex.ofReal_neg,
    mul_neg, sub_neg_eq_add]
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma rankOne_comp_rankOne_linear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c d : H) :
    (InnerProductSpace.rankOne ℂ a b : H →ₗ[ℂ] H) ∘ₗ
        (InnerProductSpace.rankOne ℂ c d : H →ₗ[ℂ] H) =
      inner ℂ b c • (InnerProductSpace.rankOne ℂ a d : H →ₗ[ℂ] H) := by
  rw [← ContinuousLinearMap.toLinearMap_comp, InnerProductSpace.rankOne_comp_rankOne]
  rfl

private lemma adjoint_rankOne_linear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (u v : H) :
    (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H).adjoint =
      (InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) := by
  rw [ContinuousLinearMap.adjoint_toLinearMap, InnerProductSpace.adjoint_rankOne]

/-- For a pure state $\rho = |\psi\rangle\langle\psi|$ with unit vector $\psi$ and tangent vector
$d\psi$ satisfying $\langle d\psi, \psi\rangle + \langle\psi, d\psi\rangle = 0$ (the derivative of
$\|\psi\|^2 = 1$), $L = 2\,d\rho = 2(|d\psi\rangle\langle\psi| + |\psi\rangle\langle d\psi|)$ is a
self-adjoint symmetric logarithmic derivative of $\rho$. -/
theorem isSymmetricLogDeriv_pure_two_smul_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ψ dψ : H} (hψ : ‖ψ‖ = 1)
    (horth : inner ℂ dψ ψ + inner ℂ ψ dψ = 0) :
    let ρ := pureDensityOp ψ
    let dρ :=
      (InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
        (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H)
    IsSelfAdjoint ((2 : ℂ) • dρ) ∧ IsSymmetricLogDeriv ρ dρ ((2 : ℂ) • dρ) := by
  intro ρ dρ
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have hdρ_sa : IsSelfAdjoint dρ := by
    simp only [dρ, IsSelfAdjoint, star_add, LinearMap.star_eq_adjoint, adjoint_rankOne_linear,
      add_comm]
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, hdρ_sa.star_eq]
    simp
  · rw [isSymmetricLogDeriv_iff]
    have hcomp1 :
        dρ ∘ₗ ρ =
          (InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
            inner ℂ dψ ψ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by
      simp only [dρ, ρ, pureDensityOp_def, LinearMap.add_comp, rankOne_comp_rankOne_linear,
        hψψ, one_smul]
    have hcomp2 :
        ρ ∘ₗ dρ =
          inner ℂ ψ dψ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
            (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H) := by
      simp only [dρ, ρ, pureDensityOp_def, LinearMap.comp_add, rankOne_comp_rankOne_linear,
        hψψ, one_smul]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, smul_smul]
    rw [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, hcomp1, hcomp2]
    calc
      dρ =
          (InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
            (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H) +
            (0 : ℂ) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by simp [dρ]
      _ = (InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
            (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H) +
            (inner ℂ dψ ψ + inner ℂ ψ dψ) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by
            rw [horth]
      _ = ((InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
              inner ℂ dψ ψ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) +
            (inner ℂ ψ dψ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
              (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H)) := by
            rw [add_smul]; abel

/-- Exact trace identity $\mathrm{tr}(\rho\, d\rho_1\, d\rho_2) = Q_\psi(d\psi_1, d\psi_2)$ for
pure-state tangent variations on unit vectors. -/
theorem trace_pureDensityOp_mul_deriv_eq_qgt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ψ dψ₁ dψ₂ : H} (hψ : ‖ψ‖ = 1)
    (horth₁ : inner ℂ dψ₁ ψ + inner ℂ ψ dψ₁ = 0) :
    let ρ := pureDensityOp ψ
    let dρ₁ :=
      (InnerProductSpace.rankOne ℂ dψ₁ ψ : H →ₗ[ℂ] H) +
        (InnerProductSpace.rankOne ℂ ψ dψ₁ : H →ₗ[ℂ] H)
    let dρ₂ :=
      (InnerProductSpace.rankOne ℂ dψ₂ ψ : H →ₗ[ℂ] H) +
        (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H)
    LinearMap.trace ℂ H (ρ ∘ₗ dρ₁ ∘ₗ dρ₂) = quantumGeometricTensor ψ dψ₁ dψ₂ := by
  intro ρ dρ₁ dρ₂
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have hswap₁ : inner ℂ ψ dψ₁ = -inner ℂ dψ₁ ψ := eq_neg_of_add_eq_zero_right horth₁
  have h1 :
      ρ ∘ₗ dρ₁ =
        inner ℂ ψ dψ₁ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
          (InnerProductSpace.rankOne ℂ ψ dψ₁ : H →ₗ[ℂ] H) := by
    simp only [ρ, dρ₁, pureDensityOp_def, LinearMap.comp_add, rankOne_comp_rankOne_linear,
      hψψ, one_smul]
  have h2 :
      ρ ∘ₗ dρ₁ ∘ₗ dρ₂ =
        (inner ℂ dψ₁ dψ₂ - inner ℂ dψ₁ ψ * inner ℂ ψ dψ₂) •
          (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by
    rw [← LinearMap.comp_assoc, h1]
    simp only [dρ₂, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
      rankOne_comp_rankOne_linear, smul_smul, hψψ, mul_one]
    have hsplit :
        (inner ℂ ψ dψ₁ * inner ℂ ψ dψ₂) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
            inner ℂ dψ₁ dψ₂ • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
            (inner ℂ ψ dψ₁ • (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H) +
              inner ℂ dψ₁ ψ • (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H)) =
          (inner ℂ dψ₁ dψ₂ + inner ℂ ψ dψ₁ * inner ℂ ψ dψ₂) •
              (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) +
            (inner ℂ dψ₁ ψ + inner ℂ ψ dψ₁) •
              (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H) := by
      module
    rw [hsplit, horth₁, zero_smul, add_zero, hswap₁, neg_mul, sub_eq_add_neg]
  rw [h2, map_smul, InnerProductSpace.trace_rankOne, hψψ, smul_eq_mul, mul_one,
    quantumGeometricTensor_def, hψψ]
  simp

/-- Pure-state equivalence between the quantum Fisher information $F_Q$ and four times the real
part of the Quantum Geometric Tensor on unit-norm rays, together with its polarized symmetric
bilinear identity. -/
theorem quantumFisherReal_pure_eq_four_mul_re_qgt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ψ dψ dψ₁ dψ₂ : H} (hψ : ‖ψ‖ = 1)
    (horth : inner ℂ dψ ψ + inner ℂ ψ dψ = 0)
    (horth₁ : inner ℂ dψ₁ ψ + inner ℂ ψ dψ₁ = 0)
    (horth₂ : inner ℂ dψ₂ ψ + inner ℂ ψ dψ₂ = 0) :
    let ρ := pureDensityOp ψ
    let dρ :=
      (InnerProductSpace.rankOne ℂ dψ ψ : H →ₗ[ℂ] H) +
        (InnerProductSpace.rankOne ℂ ψ dψ : H →ₗ[ℂ] H)
    let L := (2 : ℂ) • dρ
    let L₁ :=
      (2 : ℂ) •
        ((InnerProductSpace.rankOne ℂ dψ₁ ψ : H →ₗ[ℂ] H) +
          (InnerProductSpace.rankOne ℂ ψ dψ₁ : H →ₗ[ℂ] H))
    let L₂ :=
      (2 : ℂ) •
        ((InnerProductSpace.rankOne ℂ dψ₂ ψ : H →ₗ[ℂ] H) +
          (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H))
    quantumFisherScalar ρ L = (4 : ℂ) * LinearMap.trace ℂ H (ρ ∘ₗ dρ ∘ₗ dρ) ∧
      quantumFisherScalar ρ L = (4 : ℂ) * quantumGeometricTensor ψ dψ dψ ∧
      quantumFisherReal ρ L = 4 * (quantumGeometricTensor ψ dψ dψ).re ∧
      ((2 : ℂ)⁻¹ * LinearMap.trace ℂ H (ρ ∘ₗ (L₁ ∘ₗ L₂ + L₂ ∘ₗ L₁))).re =
        4 * (quantumGeometricTensor ψ dψ₁ dψ₂).re := by
  intro ρ dρ L L₁ L₂
  have h1 : quantumFisherScalar ρ L = (4 : ℂ) * LinearMap.trace ℂ H (ρ ∘ₗ dρ ∘ₗ dρ) := by
    rw [quantumFisherScalar_def]
    simp only [L, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, map_smul]
    norm_num
  have h2 : quantumFisherScalar ρ L = (4 : ℂ) * quantumGeometricTensor ψ dψ dψ := by
    rw [h1, trace_pureDensityOp_mul_deriv_eq_qgt hψ horth]
  have h3 : quantumFisherReal ρ L = 4 * (quantumGeometricTensor ψ dψ dψ).re := by
    rw [quantumFisherReal_def, h2, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨h1, h2, h3, ?_⟩
  let dρ₁ :=
    (InnerProductSpace.rankOne ℂ dψ₁ ψ : H →ₗ[ℂ] H) +
      (InnerProductSpace.rankOne ℂ ψ dψ₁ : H →ₗ[ℂ] H)
  let dρ₂ :=
    (InnerProductSpace.rankOne ℂ dψ₂ ψ : H →ₗ[ℂ] H) +
      (InnerProductSpace.rankOne ℂ ψ dψ₂ : H →ₗ[ℂ] H)
  have hL12 :
      ρ ∘ₗ (L₁ ∘ₗ L₂ + L₂ ∘ₗ L₁) =
        (4 : ℂ) • (ρ ∘ₗ dρ₁ ∘ₗ dρ₂ + ρ ∘ₗ dρ₂ ∘ₗ dρ₁) := by
    change ρ ∘ₗ (((2 : ℂ) • dρ₁) ∘ₗ ((2 : ℂ) • dρ₂) + ((2 : ℂ) • dρ₂) ∘ₗ ((2 : ℂ) • dρ₁)) = _
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← smul_add,
      LinearMap.comp_add]
    norm_num
  have hpol :
      LinearMap.trace ℂ H (ρ ∘ₗ (L₁ ∘ₗ L₂ + L₂ ∘ₗ L₁)) =
        (4 : ℂ) * (quantumGeometricTensor ψ dψ₁ dψ₂ + quantumGeometricTensor ψ dψ₂ dψ₁) := by
    rw [hL12, map_smul, map_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    change (4 : ℂ) • (LinearMap.trace ℂ H (ρ ∘ₗ dρ₁ ∘ₗ dρ₂) +
      LinearMap.trace ℂ H (ρ ∘ₗ dρ₂ ∘ₗ dρ₁)) = _
    rw [trace_pureDensityOp_mul_deriv_eq_qgt hψ horth₁,
      trace_pureDensityOp_mul_deriv_eq_qgt hψ horth₂, smul_eq_mul]
  rw [hpol, ← conj_quantumGeometricTensor ψ dψ₁ dψ₂]
  have hre_sum :
      quantumGeometricTensor ψ dψ₁ dψ₂ + starRingEnd ℂ (quantumGeometricTensor ψ dψ₁ dψ₂) =
        ((2 * (quantumGeometricTensor ψ dψ₁ dψ₂).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hre_sum]
  have hnum : (2 : ℂ)⁻¹ * ((4 : ℂ) * ((2 * (quantumGeometricTensor ψ dψ₁ dψ₂).re : ℝ) : ℂ)) =
      ((4 * (quantumGeometricTensor ψ dψ₁ dψ₂).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnum, Complex.ofReal_re]

/-- Concrete 1-qubit witness on `QubitSpace` at `ket0` with tangent vector `(1 / 2 : ℂ) • ket1`
(corresponding to the Bloch-sphere polar velocity at `θ = 0`), attaining
`quantumGeometricTensor = 1 / 4` and `quantumFisherReal = 1 > 0`. -/
theorem qubit_pure_qgt_and_quantumFisher_ket0 :
    let dψ : QubitSpace := (1 / 2 : ℂ) • ket1
    let ρ := pureDensityOp ket0
    let dρ :=
      (InnerProductSpace.rankOne ℂ dψ ket0 : QubitSpace →ₗ[ℂ] QubitSpace) +
        (InnerProductSpace.rankOne ℂ ket0 dψ : QubitSpace →ₗ[ℂ] QubitSpace)
    let L := (2 : ℂ) • dρ
    ‖ket0‖ = 1 ∧
      inner ℂ dψ ket0 + inner ℂ ket0 dψ = 0 ∧
      IsSelfAdjoint L ∧
      IsSymmetricLogDeriv ρ dρ L ∧
      quantumGeometricTensor ket0 dψ dψ = (1 / 4 : ℂ) ∧
      quantumFisherReal ρ L = 1 := by
  intro dψ ρ dρ L
  have h00 : inner ℂ ket0 ket0 = (1 : ℂ) := by simp [ket0_def]
  have h11 : inner ℂ ket1 ket1 = (1 : ℂ) := by simp [ket1_def]
  have h01 : inner ℂ ket0 ket1 = 0 := by
    rw [ket0_def, EuclideanSpace.inner_single_left, ket1_apply_zero, map_one, one_mul]
  have h10 : inner ℂ ket1 ket0 = 0 := by
    rw [ket1_def, EuclideanSpace.inner_single_left, ket0_apply_one, map_one, one_mul]
  have hnorm : ‖ket0‖ = 1 := by
    have hsqC : ((‖ket0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h00]; simp [inner_self_eq_norm_sq_to_K]
    have hsqR : ‖ket0‖ ^ 2 = 1 := by exact_mod_cast hsqC
    nlinarith [norm_nonneg ket0]
  have horth : inner ℂ dψ ket0 + inner ℂ ket0 dψ = 0 := by
    simp [dψ, inner_smul_left, inner_smul_right, h01, h10]
  have hsld := isSymmetricLogDeriv_pure_two_smul_deriv hnorm horth
  have hqgt : quantumGeometricTensor ket0 dψ dψ = (1 / 4 : ℂ) := by
    rw [quantumGeometricTensor_def]
    simp only [dψ, inner_smul_left, inner_smul_right, h00, h11, h01, h10, map_div₀, map_one,
      map_ofNat]
    norm_num
  have hfq := (quantumFisherReal_pure_eq_four_mul_re_qgt hnorm horth horth horth).2.2.1
  refine ⟨hnorm, horth, hsld.1, hsld.2, hqgt, ?_⟩
  rw [hfq, hqgt]
  norm_num

/-- Counterexample on `QubitSpace` at `ket0` with `dψ = (1 / 2 : ℂ) • ket1` refuting the literal
proof identity `4 Tr[ρ(dρ)^2] = 4(|dψ⟩⟨ψ| + |ψ⟩⟨dψ|)` written in `QU-comp.tex` (`l. 1064`),
where `4 Tr[ρ(dρ)^2] = 1` whereas `(4 : ℂ) • dρ` is a traceless operator with off-diagonal entry
`2 ≠ 0`. -/
theorem trace_pureDensityOp_deriv_sq_ne_trace_deriv_ket0 :
    let dψ : QubitSpace := (1 / 2 : ℂ) • ket1
    let ρ := pureDensityOp ket0
    let dρ :=
      (InnerProductSpace.rankOne ℂ dψ ket0 : QubitSpace →ₗ[ℂ] QubitSpace) +
        (InnerProductSpace.rankOne ℂ ket0 dψ : QubitSpace →ₗ[ℂ] QubitSpace)
    (4 : ℂ) * LinearMap.trace ℂ QubitSpace (ρ ∘ₗ dρ ∘ₗ dρ) = 1 ∧
      LinearMap.trace ℂ QubitSpace ((4 : ℂ) • dρ) = 0 ∧
      ((4 : ℂ) • dρ) ket1 0 = 2 ∧
      ((1 : ℂ) • (LinearMap.id : QubitSpace →ₗ[ℂ] QubitSpace)) ket1 0 = 0 := by
  intro dψ ρ dρ
  have h01 : inner ℂ ket0 ket1 = 0 := by
    rw [ket0_def, EuclideanSpace.inner_single_left, ket1_apply_zero, map_one, one_mul]
  have h10 : inner ℂ ket1 ket0 = 0 := by
    rw [ket1_def, EuclideanSpace.inner_single_left, ket0_apply_one, map_one, one_mul]
  have hnorm : ‖ket0‖ = 1 := norm_ket0
  have horth : inner ℂ dψ ket0 + inner ℂ ket0 dψ = 0 := by
    simp [dψ, inner_smul_left, inner_smul_right, h01, h10]
  have htr_sq : (4 : ℂ) * LinearMap.trace ℂ QubitSpace (ρ ∘ₗ dρ ∘ₗ dρ) = 1 := by
    rw [trace_pureDensityOp_mul_deriv_eq_qgt hnorm horth,
      qubit_pure_qgt_and_quantumFisher_ket0.2.2.2.2.1]
    norm_num
  have htr_dρ : LinearMap.trace ℂ QubitSpace ((4 : ℂ) • dρ) = 0 := by
    dsimp only [dρ]
    rw [map_smul, map_add, InnerProductSpace.trace_rankOne, InnerProductSpace.trace_rankOne,
      add_comm (inner ℂ ket0 dψ), horth, smul_zero]
  have hoff : ((4 : ℂ) • dρ) ket1 0 = 2 := by
    simp [dρ, dψ, h01, map_ofNat]
    norm_num
  have hid : ((1 : ℂ) • (LinearMap.id : QubitSpace →ₗ[ℂ] QubitSpace)) ket1 0 = 0 := by simp
  exact ⟨htr_sq, htr_dρ, hoff, hid⟩

end Papers.arxiv_2312_14807

end
