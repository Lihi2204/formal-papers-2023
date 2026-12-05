module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional Donoho-Stark
   Approximate Support Uncertainty Principle", arXiv:2307.01215,
   https://arxiv.org/abs/2307.01215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# `p`-Orthonormal Bases and `ε`-Supported Vectors in `ℓ^p([n])`

This module formalizes the foundational definitions and isometry properties from Section 2 of
K. Mahesh Krishna, *Functional Donoho-Stark Approximate Support Uncertainty Principle*
(`arXiv:2307.01215v1`, Section 2):

- `ellP`: the finite-dimensional Banach space `ℓ^p([n])` over `𝕜` (`ℝ` or `ℂ`) modeled via
  `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)`.
- `POrthonormalBasis`: Definition 2.1, pairing a basis `{τ_j}_{j=1}^n` of a
  finite-dimensional Banach space `𝒳` with its coordinate functionals `{f_j}_{j=1}^n`.
- `POrthonormalBasis.thetaF` and `POrthonormalBasis.thetaTau`: the analysis and synthesis maps
  `θ_f : 𝒳 → ℓ^p([n])` and `θ_τ : ℓ^p([n]) → 𝒳`, bundled as linear isometry equivalences
  `thetaFₗᵢ` and `thetaTauₗᵢ` in Proposition 2.2.
- `IsEpsSupportedLp`: Definition 2.3, characterizing `ε`-supported vectors in `ℓ^p([n])` with
  respect to the `p`-norm.
- `canonicalPOrthonormalBasis`: instantiation of `POrthonormalBasis` on the canonical basis of
  `ℓ^p([n])` for `1 ≤ p < ∞`.

## Source correspondence

- `APPROXIMATE.tex:144`: standing notation (`𝕜`, `𝒳`, `1 < p < ∞`, conjugate index `q`, `ℓ^p([n])`).
- `APPROXIMATE.tex:145-154`: `POrthonormalBasis`.
- `APPROXIMATE.tex:155-168` (Proposition 2.2): `POrthonormalBasis.thetaFₗᵢ`,
  `POrthonormalBasis.thetaTauₗᵢ`, `POrthonormalBasis.thetaTau_comp_thetaF`.
- `APPROXIMATE.tex:170-175` (Definition 2.3): `IsEpsSupportedLp`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_01215

/-- The finite-dimensional `ℓ^p([n])` Banach space over `𝕜` (`ℝ` or `ℂ`) equipped with the
standard `p`-norm. -/
abbrev ellP (n : ℕ) (p : ℝ) (𝕜 : Type*) :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)

/-- A `p`-orthonormal basis (`1 < p < ∞`) for a finite-dimensional Banach space `X` over `𝕜`
(`APPROXIMATE.tex:145-154`, Definition 2.1 `\label{PONB}`), consisting of a basis `{τ_j}_{j=1}^n`
and its associated coordinate functionals `{f_j}_{j=1}^n` such that `‖f_j‖ = ‖τ_j‖ = 1` and
`‖∑ j, a j • τ_j‖ = (∑ j, ‖a j‖ ^ p) ^ (1 / p)` for all `a ∈ 𝕜^n`. -/
structure POrthonormalBasis (n : ℕ) (p : ℝ) (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] where
  /-- The underlying vector space basis `{τ_j}_{j=1}^n` of `X`. -/
  basis : Module.Basis (Fin n) 𝕜 X
  /-- Each coordinate functional `f_j` has operator norm `1`. -/
  norm_coordFunctional : ∀ j : Fin n, ‖(basis.dualBasis j).toContinuousLinearMap‖ = 1
  /-- Each basis vector `τ_j` has norm `1`. -/
  norm_basis : ∀ j : Fin n, ‖basis j‖ = 1
  /-- The synthesis map from `𝕜^n` is isometric for the `ℓ^p` norm. -/
  norm_sum_basis : ∀ a : Fin n → 𝕜,
    ‖∑ j : Fin n, a j • basis j‖ = (∑ j : Fin n, ‖a j‖ ^ p) ^ ((1 : ℝ) / p)

namespace POrthonormalBasis

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {n : ℕ} {p : ℝ} (B : POrthonormalBasis n p 𝕜 X)

/-- The `j`-th continuous coordinate functional `f_j ∈ X^*` associated to `{τ_j}_{j=1}^n`. -/
noncomputable def coordFunctional (j : Fin n) : StrongDual 𝕜 X :=
  (B.basis.dualBasis j).toContinuousLinearMap

theorem coordFunctional_def (j : Fin n) :
    B.coordFunctional j = (B.basis.dualBasis j).toContinuousLinearMap :=
  rfl

@[simp]
theorem coordFunctional_apply (j : Fin n) (x : X) :
    B.coordFunctional j x = B.basis.repr x j := by
  simp [coordFunctional]

theorem coordFunctional_basis (j k : Fin n) :
    B.coordFunctional j (B.basis k) = if j = k then 1 else 0 := by
  simp [coordFunctional_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

@[simp]
theorem norm_coordFunctional_eq (j : Fin n) : ‖B.coordFunctional j‖ = 1 :=
  B.norm_coordFunctional j

/-- The analysis linear map `θ_f : X →ₗ[𝕜] ℓ^p([n])` sending `x ↦ (f_j(x))_{j=1}^n`. -/
noncomputable def thetaFLinear : X →ₗ[𝕜] ellP n p 𝕜 where
  toFun x := WithLp.toLp (ENNReal.ofReal p) (fun j ↦ B.coordFunctional j x)
  map_add' x y := by
    ext j
    simp
  map_smul' c x := by
    ext j
    simp

@[simp]
theorem thetaFLinear_apply (x : X) (j : Fin n) :
    WithLp.ofLp (B.thetaFLinear x) j = B.coordFunctional j x :=
  rfl

/-- The synthesis linear map `θ_τ : ℓ^p([n]) →ₗ[𝕜] X` sending `(a_j)_{j=1}^n ↦ ∑ j, a_j τ_j`. -/
noncomputable def thetaTauLinear : ellP n p 𝕜 →ₗ[𝕜] X where
  toFun a := ∑ j : Fin n, WithLp.ofLp a j • B.basis j
  map_add' a b := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [smul_smul, Finset.smul_sum]

@[simp]
theorem thetaTauLinear_apply (a : ellP n p 𝕜) :
    B.thetaTauLinear a = ∑ j : Fin n, WithLp.ofLp a j • B.basis j :=
  rfl

/-- Proposition 2.2 (iii) (`APPROXIMATE.tex:166`): `θ_τ (θ_f x) = x` for all `x ∈ X`. -/
theorem thetaTauLinear_thetaFLinear (x : X) :
    B.thetaTauLinear (B.thetaFLinear x) = x := by
  simp only [thetaTauLinear_apply, thetaFLinear_apply, coordFunctional_apply]
  exact B.basis.sum_repr x

/-- Left inverse identity `θ_f (θ_τ a) = a` for all `a ∈ ℓ^p([n])`. -/
theorem thetaFLinear_thetaTauLinear (a : ellP n p 𝕜) :
    B.thetaFLinear (B.thetaTauLinear a) = a := by
  ext j
  simp [thetaFLinear_apply, thetaTauLinear_apply, map_sum, map_smul, Finsupp.single_apply]

end Basic

section Isometry

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {n : ℕ} {p : ℝ} (B : POrthonormalBasis n p 𝕜 X)
  [Fact (1 ≤ ENNReal.ofReal p)]

private lemma one_le_p : 1 ≤ p := by
  have h1 : (1 : ℝ≥0∞).toReal ≤ (ENNReal.ofReal p).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top Fact.out
  simp only [ENNReal.toReal_one] at h1
  by_cases hp : 0 ≤ p
  · rwa [ENNReal.toReal_ofReal hp] at h1
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hp)] at h1
    linarith

/-- Norm identity `‖θ_τ a‖ = ‖a‖` for `1 ≤ p` (`APPROXIMATE.tex:151, 165`). -/
theorem norm_thetaTauLinear (a : ellP n p 𝕜) :
    ‖B.thetaTauLinear a‖ = ‖a‖ := by
  have hp : 1 ≤ p := one_le_p (p := p)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [thetaTauLinear_apply, B.norm_sum_basis, PiLp.norm_eq_sum hp_pos]
  simp [ENNReal.toReal_ofReal hp0.le]

/-- Norm identity `‖θ_f x‖ = ‖x‖` for `1 ≤ p` (`APPROXIMATE.tex:164`). -/
theorem norm_thetaFLinear (x : X) :
    ‖B.thetaFLinear x‖ = ‖x‖ := by
  calc
    ‖B.thetaFLinear x‖ = ‖B.thetaTauLinear (B.thetaFLinear x)‖ :=
      (B.norm_thetaTauLinear (B.thetaFLinear x)).symm
    _ = ‖x‖ := by rw [B.thetaTauLinear_thetaFLinear]

/-- Proposition 2.2 (i): `θ_f : X ≃ₗᵢ[𝕜] ℓ^p([n])` as a linear isometry equivalence. -/
noncomputable def thetaFₗᵢ : X ≃ₗᵢ[𝕜] ellP n p 𝕜 where
  toLinearEquiv :=
    { toLinearMap := B.thetaFLinear
      invFun := B.thetaTauLinear
      left_inv := B.thetaTauLinear_thetaFLinear
      right_inv := B.thetaFLinear_thetaTauLinear }
  norm_map' := B.norm_thetaFLinear

/-- Proposition 2.2 (ii): `θ_τ : ℓ^p([n]) ≃ₗᵢ[𝕜] X` as a linear isometry equivalence. -/
noncomputable def thetaTauₗᵢ : ellP n p 𝕜 ≃ₗᵢ[𝕜] X :=
  B.thetaFₗᵢ.symm

/-- Continuous linear map `θ_f : X →L[𝕜] ℓ^p([n])`. -/
noncomputable def thetaF : X →L[𝕜] ellP n p 𝕜 :=
  B.thetaFₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear map `θ_τ : ℓ^p([n]) →L[𝕜] X`. -/
noncomputable def thetaTau : ellP n p 𝕜 →L[𝕜] X :=
  B.thetaTauₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem thetaF_apply (x : X) (j : Fin n) :
    WithLp.ofLp (B.thetaF x) j = B.coordFunctional j x :=
  rfl

@[simp]
theorem thetaTau_apply (a : ellP n p 𝕜) :
    B.thetaTau a = ∑ j : Fin n, WithLp.ofLp a j • B.basis j :=
  rfl

@[simp]
theorem norm_thetaF (x : X) : ‖B.thetaF x‖ = ‖x‖ :=
  B.norm_thetaFLinear x

theorem norm_thetaTau (a : ellP n p 𝕜) : ‖B.thetaTau a‖ = ‖a‖ :=
  B.norm_thetaTauLinear a

/-- Proposition 2.2 (iii) (`APPROXIMATE.tex:166`): `θ_τ ∘L θ_f = ContinuousLinearMap.id 𝕜 X`. -/
@[simp]
theorem thetaTau_comp_thetaF :
    B.thetaTau.comp B.thetaF = ContinuousLinearMap.id 𝕜 X := by
  ext x
  exact B.thetaTauLinear_thetaFLinear x

theorem thetaTau_thetaF (x : X) :
    B.thetaTau (B.thetaF x) = x :=
  B.thetaTauLinear_thetaFLinear x

theorem thetaF_thetaTau (a : ellP n p 𝕜) :
    B.thetaF (B.thetaTau a) = a :=
  B.thetaFLinear_thetaTauLinear a

end Isometry

end POrthonormalBasis

/-- Definition 2.3 (`APPROXIMATE.tex:170-175`): a vector `a ∈ ℓ^p([n])` is `ε`-supported on
`M ⊆ Finset.univ` (`0 ≤ ε < 1`) with respect to the `p`-norm if
`(∑ j ∈ Mᶜ, ‖a j‖ ^ p) ^ (1 / p) ≤ ε * (∑ j, ‖a j‖ ^ p) ^ (1 / p)`. -/
def IsEpsSupportedLp {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (ε : ℝ) (a : ellP n p 𝕜) (M : Finset (Fin n)) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧
    (∑ j ∈ Finset.univ \ M, ‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p) ≤
      ε * (∑ j : Fin n, ‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p)

theorem isEpsSupportedLp_def {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (ε : ℝ) (a : ellP n p 𝕜) (M : Finset (Fin n)) :
    IsEpsSupportedLp ε a M ↔
      0 ≤ ε ∧ ε < 1 ∧
        (∑ j ∈ Finset.univ \ M, ‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p) ≤
          ε * (∑ j : Fin n, ‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p) :=
  Iff.rfl

section CoordProj

/-- Coordinate projection `P_S : ℓ^p([n]) →L[𝕜] ℓ^p([n])` onto `S : Finset (Fin n)`. -/
noncomputable def coordProj (n : ℕ) (p : ℝ) (𝕜 : Type*) [RCLike 𝕜]
    [Fact (1 ≤ ENNReal.ofReal p)] (S : Finset (Fin n)) : ellP n p 𝕜 →L[𝕜] ellP n p 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ WithLp.toLp (ENNReal.ofReal p)
        (fun j ↦ if j ∈ S then WithLp.ofLp a j else 0)
      map_add' := fun a b ↦ by
        ext j
        by_cases hj : j ∈ S <;> simp [hj]
      map_smul' := fun c a ↦ by
        ext j
        by_cases hj : j ∈ S <;> simp [hj] }

@[simp]
theorem coordProj_apply {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Finset (Fin n)) (a : ellP n p 𝕜) [Fact (1 ≤ ENNReal.ofReal p)] (j : Fin n) :
    WithLp.ofLp (coordProj n p 𝕜 S a) j = if j ∈ S then WithLp.ofLp a j else 0 :=
  rfl

/-- Norm of `a - P_M a` in `ℓ^p([n])` for `1 ≤ p`. -/
theorem norm_sub_coordProj {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (a : ellP n p 𝕜) [Fact (1 ≤ ENNReal.ofReal p)] (M : Finset (Fin n)) :
    ‖a - coordProj n p 𝕜 M a‖ =
      (∑ j ∈ Finset.univ \ M, ‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p) := by
  have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [PiLp.norm_eq_sum hp_pos]
  simp only [ENNReal.toReal_ofReal hp0.le]
  congr 1
  rw [← Finset.sum_sdiff (Finset.subset_univ M)]
  have hM : ∑ x ∈ M, ‖WithLp.ofLp (a - coordProj n p 𝕜 M a) x‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [hx, Real.zero_rpow hp0.ne']
  rw [hM, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxM : x ∉ M := (Finset.mem_sdiff.mp hx).2
  simp [hxM]

/-- `IsEpsSupportedLp ε a M` implies `‖a - P_M a‖ ≤ ε * ‖a‖` for `1 ≤ p`. -/
theorem IsEpsSupportedLp.norm_sub_coordProj_le {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    {ε : ℝ} {a : ellP n p 𝕜} {M : Finset (Fin n)} (ha : IsEpsSupportedLp ε a M)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖a - coordProj n p 𝕜 M a‖ ≤ ε * ‖a‖ := by
  have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [norm_sub_coordProj, PiLp.norm_eq_sum hp_pos]
  simpa [ENNReal.toReal_ofReal hp0.le] using ha.2.2

/-- `P_S` is a contraction (`‖P_S a‖ ≤ ‖a‖`) for `1 ≤ p`. -/
theorem norm_coordProj_le {n : ℕ} {p : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Finset (Fin n)) (a : ellP n p 𝕜) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖coordProj n p 𝕜 S a‖ ≤ ‖a‖ := by
  have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
  simp only [ENNReal.toReal_ofReal hp0.le]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [coordProj_apply]
  split_ifs
  · exact le_rfl
  · simp [Real.zero_rpow hp0.ne', Real.rpow_nonneg (norm_nonneg _) _]

end CoordProj

/-- The canonical basis of `ℓ^p([n])` is a `p`-orthonormal basis for any `1 ≤ p`. -/
noncomputable def canonicalPOrthonormalBasis (n : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (𝕜 : Type*) [RCLike 𝕜] : POrthonormalBasis n p 𝕜 (ellP n p 𝕜) where
  basis := (Pi.basisFun 𝕜 (Fin n)).map
    (WithLp.linearEquiv (ENNReal.ofReal p) 𝕜 (Fin n → 𝕜)).symm
  norm_coordFunctional j := by
    have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hp0
    let b := (Pi.basisFun 𝕜 (Fin n)).map
      (WithLp.linearEquiv (ENNReal.ofReal p) 𝕜 (Fin n → 𝕜)).symm
    change ‖(b.dualBasis j).toContinuousLinearMap‖ = 1
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul]
      have hj : ‖WithLp.ofLp a j‖ ^ p ≤ ∑ i : Fin n, ‖WithLp.ofLp a i‖ ^ p :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
      have hpow : (‖WithLp.ofLp a j‖ ^ p) ^ ((1 : ℝ) / p) ≤
          (∑ i : Fin n, ‖WithLp.ofLp a i‖ ^ p) ^ ((1 : ℝ) / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj (by positivity)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
      rw [PiLp.norm_eq_sum hp_pos]
      simpa [b, ENNReal.toReal_ofReal hp0.le, Module.Basis.dualBasis_apply_self] using hpow
    · let ej : ellP n p 𝕜 := WithLp.toLp (ENNReal.ofReal p) (Pi.single j (1 : 𝕜))
      have hej : ‖ej‖ = 1 := by
        rw [PiLp.norm_eq_sum hp_pos]
        simp [ej, ENNReal.toReal_ofReal hp0.le, Pi.single_apply, apply_ite norm,
          Real.zero_rpow hp0.ne']
      have hval : ‖(b.dualBasis j).toContinuousLinearMap ej‖ = 1 := by
        simp [b, ej]
      calc
        1 = ‖(b.dualBasis j).toContinuousLinearMap ej‖ := hval.symm
        _ ≤ ‖(b.dualBasis j).toContinuousLinearMap‖ * ‖ej‖ :=
          ContinuousLinearMap.le_opNorm _ ej
        _ = ‖(b.dualBasis j).toContinuousLinearMap‖ := by rw [hej, mul_one]
  norm_basis j := by
    have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hp0
    rw [PiLp.norm_eq_sum hp_pos]
    simp [ENNReal.toReal_ofReal hp0.le, apply_ite norm, Real.zero_rpow hp0.ne']
  norm_sum_basis a := by
    have hp : 1 ≤ p := POrthonormalBasis.one_le_p (p := p)
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hp0
    rw [PiLp.norm_eq_sum hp_pos]
    simp [ENNReal.toReal_ofReal hp0.le, Pi.single_apply]

@[simp]
theorem canonicalPOrthonormalBasis_basis (n : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (𝕜 : Type*) [RCLike 𝕜] (j : Fin n) :
    (canonicalPOrthonormalBasis n p 𝕜).basis j =
      WithLp.toLp (ENNReal.ofReal p) (Pi.single j (1 : 𝕜)) := by
  simp [canonicalPOrthonormalBasis]

end Papers.arxiv_2307_01215
