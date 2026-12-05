module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
public import Papers.arxiv_2308_05834.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Matrix-Power Jacobians and Toric Monomial Coverings

Holomorphic matrix-power Jacobian determinants (Proposition 3.3), regular toric coverings
induced by nonsingular monomial maps (Proposition 3.4), lattice parametrization and cardinality
$|\Gamma| = |\det A|$, and the $A = 0$ counterexample illustrating why the nonsingularity
hypothesis $\det A \neq 0$ is needed in Section 3.2.

## Main declarations

* `expMatrixPower`, `differentiableOn_expMatrixPower`, `det_fderiv_expMatrixPower`,
  `det_fderiv_monomialMap`: local holomorphic matrix powers $z^A$ and global Jacobian identity
  $\det \phi_A'(z) = \det A \cdot z^{\mathbbm{1} A - \mathbbm{1}}$.
* `not_surjOn_and_not_isCoveringMap_monomialMap_zero`: $A = 0 \in \mathbb{N}^{2 \times 2}$
  counterexample showing failure of surjectivity, covering, and finiteness of $\Gamma$ when
  $\det A = 0$.
* `surjOn_monomialMap_complexTorus`, `monomialMap_eq_one_iff_mem_monomialDeckSet`,
  `monomialMap_eq_iff_exists_deck`, `monomialDeckSet_eq_range_exp`, `finite_monomialDeckSubgroup`,
  `natCard_monomialDeckSubgroup`, `isQuotientCoveringMap_monomialMap_complexTorus`,
  `isCoveringMap_monomialMap_complexTorus`, `monomialDeckMulEquivDeck`: regular toric covering,
  lattice parametrization, $|\Gamma| = |\det A|$, and deck isomorphism ($\det A \neq 0$).

## Source correspondence (`main.tex`)

* Proposition 3.3: `expMatrixPower`, `det_fderiv_expMatrixPower`, `det_fderiv_monomialMap`.
* Proposition 3.4, Eqs. (3.5a)–(3.5b), (3.7): `surjOn_monomialMap_complexTorus`,
  `monomialMap_eq_one_iff_mem_monomialDeckSet`, `monomialMap_eq_iff_exists_deck`,
  `monomialDeckSet_eq_range_exp`, `natCard_monomialDeckSubgroup`,
  `isQuotientCoveringMap_monomialMap_complexTorus`, `monomialDeckMulEquivDeck`.

## Formalization notes

* Proposition 3.4 requires $\det A \neq 0$ (implicit in $A^{-1}$ of Eq. (3.5b)), witnessed by
  `not_surjOn_and_not_isCoveringMap_monomialMap_zero` ($A = 0$) and included as
  `(A.map Nat.cast).det ≠ 0`; see `Papers/arxiv_2308_05834/README.md`.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

/-! ### 1. Matrix powers of vectors and the Jacobian determinant power rule -/
section MatrixPowerJacobian

/-- Local matrix-power map $z \mapsto z^A$ built from coordinate logarithm branches $\ell_k$. -/
noncomputable def expMatrixPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ℓ : Fin n → ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ∏ k, Complex.exp (A j k * ℓ k (z k))
theorem expMatrixPower_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ℓ : Fin n → ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    expMatrixPower A ℓ z = WithLp.toLp 2 fun j ↦ ∏ k, Complex.exp (A j k * ℓ k (z k)) := by rfl
@[simp, grind =]
theorem expMatrixPower_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ℓ : Fin n → ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    expMatrixPower A ℓ z j = ∏ k, Complex.exp (A j k * ℓ k (z k)) := by rfl

/-- Holomorphicity of `expMatrixPower A ℓ` on the product $\{x : \forall k,\; x_k \in U_k\}$. -/
theorem differentiableOn_expMatrixPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {U : Fin n → Set ℂ} {ℓ : Fin n → ℂ → ℂ} (hℓ : ∀ k, DifferentiableOn ℂ (ℓ k) (U k)) :
    DifferentiableOn ℂ (expMatrixPower A ℓ) {x : EuclideanSpace ℂ (Fin n) | ∀ k, x k ∈ U k} := by
  rw [differentiableOn_piLp]; intro j
  simp_rw [expMatrixPower_apply, ← Complex.exp_sum]; intro x hx
  have hsum : DifferentiableWithinAt ℂ
      (fun y : EuclideanSpace ℂ (Fin n) ↦ ∑ k : Fin n, A j k * ℓ k (y k))
      {y : EuclideanSpace ℂ (Fin n) | ∀ i, y i ∈ U i} x := by
    refine DifferentiableWithinAt.fun_sum fun k _ ↦ ?_
    exact ((hℓ k (x k) (hx k)).comp x
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) k).differentiableAt.differentiableWithinAt
        (s := {y : EuclideanSpace ℂ (Fin n) | ∀ i, y i ∈ U i}))
      (fun _ hy ↦ hy k)).const_mul (A j k)
  exact Complex.differentiable_exp.differentiableAt.comp_differentiableWithinAt x hsum

/-- Jacobian determinant power rule for local holomorphic matrix powers:
$\det d(\mathrm{expMatrixPower}\; A\; \ell)_z =
\det A \cdot \prod_k \exp\left(\left(\sum_j A_{j,k} - 1\right) \ell_k(z_k)\right)$. -/
theorem det_fderiv_expMatrixPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {U : Fin n → Set ℂ} {ℓ : Fin n → ℂ → ℂ} (hU : ∀ k, IsOpen (U k))
    (hℓ : ∀ k, DifferentiableOn ℂ (ℓ k) (U k))
    (hexp : ∀ k, ∀ w ∈ U k, Complex.exp (ℓ k w) = w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ k, x k ∈ U k}) :
    LinearMap.det (fderiv ℂ (expMatrixPower A ℓ) z).toLinearMap =
      A.det * ∏ k : Fin n, Complex.exp (((∑ j : Fin n, A j k) - 1) * ℓ k (z k)) := by
  have hℓ_at : ∀ k, DifferentiableAt ℂ (ℓ k) (z k) :=
    fun k ↦ (hℓ k).differentiableAt ((hU k).mem_nhds (hz k))
  have hderiv_ℓ : ∀ k, deriv (ℓ k) (z k) = Complex.exp (-ℓ k (z k)) := fun k ↦ by
    have hmul : Complex.exp (ℓ k (z k)) * deriv (ℓ k) (z k) = 1 :=
      ((Complex.hasDerivAt_exp (ℓ k (z k))).comp (z k) (hℓ_at k).hasDerivAt).unique
        ((hasDerivAt_id (z k)).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((hU k).mem_nhds (hz k)) (hexp k)))
    rw [← one_mul (deriv (ℓ k) (z k)), ← Complex.exp_zero, ← neg_add_cancel (ℓ k (z k)),
      Complex.exp_add, mul_assoc, hmul, mul_one]
  let dRow : Fin n → ℂ := fun j ↦ Complex.exp (∑ m : Fin n, A j m * ℓ m (z m))
  let dCol : Fin n → ℂ := fun k ↦ deriv (ℓ k) (z k)
  let Lrow : Fin n → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fun j ↦
    dRow j • ∑ k : Fin n, (A j k * dCol k) • PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) k
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lrow)
  have hfd_row : ∀ j : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℂ (Fin n) ↦ ∏ k, Complex.exp (A j k * ℓ k (x k)))
        (Lrow j) z := fun j ↦ by
    simp_rw [← Complex.exp_sum]
    have hsum : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin n) ↦ ∑ k, A j k * ℓ k (x k))
        (∑ k : Fin n, (A j k * dCol k) • PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) k) z := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hk : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin n) ↦ ℓ k (x k))
          (dCol k • PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) k) z :=
        (((hℓ_at k).hasDerivAt.hasFDerivAt).comp z
          (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z k)).congr_fderiv (by ext v; simp [dCol, mul_comm])
      exact (hk.const_mul (A j k)).congr_fderiv (by ext v; simp [mul_assoc])
    refine ((Complex.hasDerivAt_exp (∑ k, A j k * ℓ k (z k))).hasFDerivAt.comp z hsum).congr_fderiv
      ?_
    ext v; simp only [Lrow, dRow, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, sum_apply, PiLp.proj_apply, smul_eq_mul, mul_comm]
  have hfd : HasFDerivAt (expMatrixPower A ℓ) L z :=
    e.hasFDerivAt.comp z (hasFDerivAt_pi.mpr hfd_row)
  let b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (Pi.basisFun ℂ (Fin n)).map e.toLinearEquiv
  rw [hfd.fderiv, ← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b L.toLinearMap =
      Matrix.diagonal dRow * A * Matrix.diagonal dCol by
    ext j k
    rw [LinearMap.toMatrix_apply, show b.repr (L.toLinearMap (b k)) j = (L (b k)) j by simp [b, e],
      show (L (b k)) j = dRow j * ∑ x : Fin n,
        A j x * dCol x * (b k : EuclideanSpace ℂ (Fin n)) x by simp [L, e, Lrow]]
    simp_rw [show ∀ m : Fin n, (b k : EuclideanSpace ℂ (Fin n)) m = if m = k then 1 else 0 from
      fun m ↦ by simp [b, e]]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    show (∏ j : Fin n, dRow j) = ∏ k : Fin n, Complex.exp ((∑ j : Fin n, A j k) * ℓ k (z k)) by
      simp only [dRow, ← Complex.exp_sum]; rw [Finset.sum_comm]
      exact congrArg Complex.exp (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm),
    Finset.prod_congr rfl fun k _ ↦ hderiv_ℓ k, mul_comm _ A.det, mul_assoc,
    ← Finset.prod_mul_distrib]
  exact congrArg (A.det * ·) <|
    Finset.prod_congr rfl fun k _ ↦ by rw [← Complex.exp_add]; congr 1; ring

/-- The algebraic torus $(\mathbb{C}^*)^n$ is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_complexTorus (n : ℕ) : IsOpen (complexTorus n) := by
  rw [show complexTorus n = ⋂ k : Fin n, {z : EuclideanSpace ℂ (Fin n) | z k ≠ 0} by ext z; simp]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_ne.preimage (PiLp.continuous_apply 2 _ k)

/-- The algebraic torus $(\mathbb{C}^*)^n$ is dense in `EuclideanSpace ℂ (Fin n)`. -/
theorem dense_complexTorus (n : ℕ) : Dense (complexTorus n) := fun z ↦ by
  rw [mem_closure_iff_seq_limit]
  let v : ℕ → Fin n → ℂ := fun m k ↦ if z k = 0 then (1 / ((m : ℂ) + 1)) else z k
  refine ⟨fun m ↦ WithLp.toLp 2 (v m), fun m ↦ mem_complexTorus_iff.mpr fun k ↦ ?_,
    ((PiLp.continuous_toLp 2 _).continuousAt.tendsto).comp (tendsto_pi_nhds.mpr fun k ↦ ?_)⟩
  · change v m k ≠ 0; dsimp only [v]; split_ifs with h0
    · exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
    · exact h0
  · dsimp only [v]; split_ifs with h0
    · rw [h0]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds

private lemma contDiff_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    ContDiff ℂ 1 (monomialMap A) := by
  refine contDiff_piLp' 2 fun j ↦ ?_; simp_rw [monomialMap_apply]
  exact Finset.cons_induction (by simp [contDiff_const]) (fun k s _ ih ↦ by
    simp_rw [Finset.prod_cons]; exact ((contDiff_piLp_apply 2 (𝕜 := ℂ) (i := k)).pow _).mul ih)
    (Finset.univ : Finset (Fin n))

private lemma det_fderiv_monomialMap_of_mem_complexTorus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexTorus n) :
    LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap =
      (A.map (Nat.cast : ℕ → ℂ)).det * vecZPow z (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) := by
  rw [mem_complexTorus_iff] at hz
  let U : Fin n → Set ℂ := fun k ↦ {w : ℂ | w * (z k)⁻¹ ∈ Complex.slitPlane}
  let ℓ : Fin n → ℂ → ℂ := fun k w ↦ Complex.log (w * (z k)⁻¹) + Complex.log (z k)
  have hU_open : ∀ k, IsOpen (U k) :=
    fun k ↦ Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  have hzU : z ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ k, x k ∈ U k} := fun k ↦ by
    change z k * (z k)⁻¹ ∈ Complex.slitPlane; rw [mul_inv_cancel₀ (hz k)]
    exact Complex.one_mem_slitPlane
  have hℓ_diff : ∀ k, DifferentiableOn ℂ (ℓ k) (U k) := fun k w hw ↦
    (((Complex.differentiableAt_log hw).comp w
      (differentiableAt_id.mul (differentiableAt_const (z k)⁻¹))).add_const
      (Complex.log (z k))).differentiableWithinAt
  have hexp : ∀ k, ∀ w ∈ U k, Complex.exp (ℓ k w) = w := fun k w hw ↦ by
    dsimp only [ℓ]; rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw),
      Complex.exp_log (hz k), inv_mul_cancel_right₀ (hz k)]
  have heq : expMatrixPower (A.map (Nat.cast : ℕ → ℂ)) ℓ =ᶠ[𝓝 z] monomialMap A := by
    refine Filter.eventually_of_mem (IsOpen.mem_nhds ?_ hzU) fun x hx ↦ ?_
    · rw [show {x : EuclideanSpace ℂ (Fin n) | ∀ k, x k ∈ U k} =
        ⋂ k : Fin n, (fun x : EuclideanSpace ℂ (Fin n) ↦ x k) ⁻¹' (U k) by ext x; simp]
      exact isOpen_iInter_of_finite fun k ↦ (hU_open k).preimage (PiLp.continuous_apply 2 _ k)
    · ext j; rw [expMatrixPower_apply, monomialMap_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [Matrix.map_apply, Complex.exp_nat_mul, hexp k (x k) (hx k)]
  rw [← heq.fderiv_eq, det_fderiv_expMatrixPower _ hU_open hℓ_diff hexp hzU, vecZPow_def]
  refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [show ℓ k (z k) = Complex.log (z k) by
      dsimp only [ℓ]; rw [mul_inv_cancel₀ (hz k), Complex.log_one, zero_add],
    show ((∑ j : Fin n, (A.map (Nat.cast : ℕ → ℂ)) j k) - 1) =
      (((∑ j : Fin n, (A j k : ℤ)) - 1 : ℤ) : ℂ) by simp,
    Complex.exp_int_mul, Complex.exp_log (hz k)]

/-- Global Jacobian determinant formula: $\det d(\phi_A)_z = \det A \cdot z^{\mathbbm{1} A -
\mathbbm{1}}$ for every $A \in \mathbb{N}^{n \times n}$ and $z \in \mathbb{C}^n$. -/
theorem det_fderiv_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap =
      (A.map (Nat.cast : ℕ → ℂ)).det * vecZPow z (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) := by
  have hLHS_cont : Continuous
      (fun x : EuclideanSpace ℂ (Fin n) ↦ LinearMap.det (fderiv ℂ (monomialMap A) x).toLinearMap) :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_monomialMap A).continuous_fderiv one_ne_zero)
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (dense_complexTorus n z)
  have hdet_cast : (A.map (Nat.cast : ℕ → ℂ)).det = ((A.map (Nat.cast : ℕ → ℤ)).det : ℂ) := by
    rw [show A.map (Nat.cast : ℕ → ℂ) = (Int.castRingHom ℂ).mapMatrix (A.map (Nat.cast : ℕ → ℤ))
      by ext j k; simp, ← RingHom.map_det]; rfl
  by_cases hdet : (A.map (Nat.cast : ℕ → ℤ)).det = 0
  · have hdetC : (A.map (Nat.cast : ℕ → ℂ)).det = 0 := by rw [hdet_cast, hdet, Int.cast_zero]
    rw [hdetC, zero_mul]
    have hlim0 : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
        (𝓝 (LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap)) := by
      convert hLHS_cont.continuousAt.tendsto.comp hu_lim using 1
      ext m; exact ((det_fderiv_monomialMap_of_mem_complexTorus A (hu_mem m)).trans
        (by rw [hdetC, zero_mul])).symm
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  · have hcol_pos : ∀ k : Fin n, 1 ≤ ∑ j : Fin n, A j k := fun k ↦ by
      by_contra hlt; push Not at hlt
      exact hdet <| Matrix.det_eq_zero_of_column_eq_zero k fun j ↦ by
        have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (A i k)) (Finset.mem_univ j)
        have h0 : A j k = 0 := by omega
        simp [h0]
    let α : Fin n → ℕ := fun k ↦ (∑ j : Fin n, A j k) - 1
    have hvec : ∀ x : EuclideanSpace ℂ (Fin n),
        vecZPow x (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) = vecPow x α := fun x ↦ by
      rw [show (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) = fun k ↦ (α k : ℤ) by
        ext k; dsimp only [α]; rw [← Nat.cast_sum]; have := hcol_pos k; omega, vecZPow_natCast]
    rw [hvec z]
    have hlim1 : Tendsto (fun m ↦ (A.map (Nat.cast : ℕ → ℂ)).det * vecPow (u m) α) atTop
        (𝓝 (LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap)) := by
      convert hLHS_cont.continuousAt.tendsto.comp hu_lim using 1
      ext m; exact ((det_fderiv_monomialMap_of_mem_complexTorus A (hu_mem m)).trans
        (by rw [hvec (u m)])).symm
    exact tendsto_nhds_unique hlim1 ((continuous_const.mul (by
      simp_rw [vecPow_def]; fun_prop : Continuous fun x : EuclideanSpace ℂ (Fin n) ↦
        vecPow x α)).continuousAt.tendsto.comp hu_lim)
end MatrixPowerJacobian
/-! ### 2. Toric regular coverings, deck group parametrization, and the $A = 0$ counterexample -/
section ToricCovering

private lemma nat_add_two_ne_zero (m : ℕ) : (1 : ℂ) + 1 / ((m : ℂ) + 2) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 2) := by positivity
  intro h0; have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre
  have : (1 + 1 / ((m : ℂ) + 2)).re = 1 + 1 / ((m : ℝ) + 2) := by
    rw [show (m : ℂ) + 2 = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl, one_div,
      ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re, one_div]
  linarith

/-- Counterexample when $\det A = 0$: for $A = 0 \in \mathbb{N}^{2 \times 2}$, $\phi_0$ on
$(\mathbb{C}^*)^2$ is neither surjective nor a covering map, and $\Gamma$ is infinite. -/
theorem not_surjOn_and_not_isCoveringMap_monomialMap_zero :
    ¬ SurjOn (monomialMap (0 : Matrix (Fin 2) (Fin 2) ℕ)) (complexTorus 2) (complexTorus 2) ∧
      ¬ IsCoveringMap (mapsTo_monomialMap_complexTorus (0 : Matrix (Fin 2) (Fin 2) ℕ)).restrict ∧
      Infinite (monomialDeckSubgroup (0 : Matrix (Fin 2) (Fin 2) ℕ)) := by
  have hconst : ∀ x : EuclideanSpace ℂ (Fin 2),
      monomialMap (0 : Matrix (Fin 2) (Fin 2) ℕ) x = onesEuclidean 2 := fun x ↦ by ext j; simp
  refine ⟨fun hsurj ↦ ?_, fun hcov ↦ ?_, ?_⟩
  · obtain ⟨z, _, hzw⟩ := hsurj (show WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℂ)) ∈ complexTorus 2 from
      mem_complexTorus_iff.mpr fun _ ↦ two_ne_zero)
    rw [hconst z] at hzw; have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzw
    norm_num at h0
  · let p := (mapsTo_monomialMap_complexTorus (0 : Matrix (Fin 2) (Fin 2) ℕ)).restrict
    let oneT : complexTorus 2 := ⟨onesEuclidean 2, mem_complexTorus_iff.mpr fun _ ↦ by simp⟩
    have hp_const : ∀ x : complexTorus 2, p x = oneT := fun x ↦ Subtype.ext (hconst x.1)
    have hdisc_fib : DiscreteTopology (p ⁻¹' {oneT}) := (hcov oneT).discreteTopology_fiber
    let u_val : ℕ → Fin 2 → ℂ := fun m i ↦ if i = 0 then 1 else 1 + 1 / ((m : ℂ) + 2)
    let u : ℕ → complexTorus 2 := fun m ↦ ⟨WithLp.toLp 2 (u_val m), mem_complexTorus_iff.mpr fun i ↦
      by change u_val m i ≠ 0; dsimp only [u_val]; split_ifs
         · exact one_ne_zero
         · exact nat_add_two_ne_zero m⟩
    let u' : ℕ → p ⁻¹' {oneT} := fun m ↦ ⟨u m, hp_const (u m)⟩
    let oneT' : p ⁻¹' {oneT} := ⟨oneT, hp_const oneT⟩
    have hu_lim : Tendsto u' atTop (𝓝 oneT') := by
      rw [tendsto_subtype_rng, tendsto_subtype_rng]
      refine ((PiLp.continuous_toLp 2 _).continuousAt.tendsto).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
      rw [onesEuclidean_apply 2 i]; fin_cases i
      · exact tendsto_const_nhds
      · change Tendsto (fun m : ℕ ↦ (1 : ℂ) + 1 / ((m : ℂ) + 2)) atTop (𝓝 1)
        rw [show (fun m : ℕ ↦ (1 : ℂ) + 1 / ((m : ℂ) + 2)) =
            fun m : ℕ ↦ (1 : ℂ) + 1 / (((m + 1 : ℕ) : ℂ) + 1) from funext fun m ↦ by
              push_cast; ring]
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1))
    obtain ⟨m, hm⟩ := (hu_lim.eventually
      ((@isOpen_discrete _ _ hdisc_fib {oneT'}).mem_nhds rfl)).exists
    have heq1 : (u m).1 1 = oneT.1 1 := congrArg (fun v : p ⁻¹' {oneT} ↦ v.1.1 1) hm
    rw [show (u m).1 1 = (1 : ℂ) + 1 / ((m : ℂ) + 2) from rfl, onesEuclidean_apply 2 1] at heq1
    exact one_div_ne_zero (by exact_mod_cast (by omega : m + 2 ≠ 0) : ((m : ℂ) + 2) ≠ 0)
      (by linear_combination heq1)
  · refine Infinite.of_injective
      (fun m : ℕ ↦ (⟨fun _ : Fin 2 ↦ Circle.exp (Real.pi / (2 ^ (m + 1) : ℝ)), by
        rw [mem_monomialDeckSubgroup_iff, hconst]⟩ :
        monomialDeckSubgroup (0 : Matrix (Fin 2) (Fin 2) ℕ))) fun a b hab ↦ ?_
    have hcos_eq : Real.cos (Real.pi / (2 ^ (a + 1) : ℝ)) =
        Real.cos (Real.pi / (2 ^ (b + 1) : ℝ)) := by
      simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re <|
        congrArg (fun g : monomialDeckSubgroup (0 : Matrix (Fin 2) (Fin 2) ℕ) ↦ (g.1 0 : ℂ)) hab
    have hmem : ∀ m : ℕ, Real.pi / (2 ^ (m + 1) : ℝ) ∈ Icc 0 Real.pi := fun m ↦
      ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))⟩
    have heq_ang := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hcos_eq
    have hpow_eq : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (b + 1) := by
      have : (0 : ℝ) < 2 ^ (a + 1) := by positivity
      have : (0 : ℝ) < 2 ^ (b + 1) := by positivity
      have := Real.pi_ne_zero; field_simp at heq_ang; linarith
    have := StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hpow_eq; omega

/-- Casting a nonsingular `ℕ`-matrix to any characteristic-zero commutative ring preserves
nonsingularity. -/
theorem det_cast_ne_zero_of_int {n : ℕ} {R : Type*} [CommRing R] [CharZero R]
    {A : Matrix (Fin n) (Fin n) ℕ} (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    (A.map (Nat.cast : ℕ → R)).det ≠ 0 := by
  rw [show A.map (Nat.cast : ℕ → R) = (Int.castRingHom R).mapMatrix (A.map (Nat.cast : ℕ → ℤ))
    by ext j k; simp, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet

/-- Surjectivity of $\phi_A$ on $(\mathbb{C}^*)^n$ when $\det A \neq 0$. -/
theorem surjOn_monomialMap_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    SurjOn (monomialMap A) (complexTorus n) (complexTorus n) := fun w hw ↦ by
  rw [mem_complexTorus_iff] at hw
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (Nat.cast : ℕ → ℂ)
  have hAC_unit : IsUnit AC.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  let u : Fin n → ℂ := AC⁻¹ *ᵥ fun j ↦ Complex.log (w j)
  refine ⟨WithLp.toLp 2 fun k ↦ Complex.exp (u k),
    mem_complexTorus_iff.mpr fun k ↦ Complex.exp_ne_zero (u k), ?_⟩
  ext j; rw [monomialMap_apply]; change (∏ k : Fin n, Complex.exp (u k) ^ A j k) = w j
  rw [show (∏ k : Fin n, Complex.exp (u k) ^ A j k) = Complex.exp ((AC *ᵥ u) j) by
      simp_rw [← Complex.exp_nat_mul, ← Complex.exp_sum]; rfl,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AC hAC_unit, Matrix.one_mulVec]
  exact Complex.exp_log (hw j)

/-- Unit fiber on $(\mathbb{C}^*)^n$: $\phi_A(u) = \mathbbm{1} \iff u \in \Gamma$. -/
theorem monomialMap_eq_one_iff_mem_monomialDeckSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ complexTorus n) : monomialMap A u = onesEuclidean n ↔ u ∈ monomialDeckSet A := by
  rw [mem_monomialDeckSet_iff]; refine ⟨fun h1 ↦ ⟨mem_unitTorus_iff.mpr ?_, h1⟩, fun h ↦ h.2⟩
  rw [mem_complexTorus_iff] at hu
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map (Nat.cast : ℕ → ℝ)
  have hAR_unit : IsUnit AR.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  let x : Fin n → ℝ := fun k ↦ Real.log ‖u k‖
  have hmul0 : AR *ᵥ x = 0 := by
    ext j; have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ Real.log ‖v j‖) h1
    rw [monomialMap_apply, onesEuclidean_apply, norm_one, Real.log_one, Complex.norm_prod] at hj
    simp_rw [norm_pow] at hj
    rw [Real.log_prod (fun k _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hu k)))] at hj
    simp_rw [Real.log_pow] at hj; exact hj
  have hx0 : x = 0 := by
    rw [← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul AR hAR_unit, ← Matrix.mulVec_mulVec,
      hmul0, Matrix.mulVec_zero]
  intro k; rw [← Real.exp_log (norm_pos_iff.mpr (hu k)),
    show Real.log ‖u k‖ = 0 from congr_fun hx0 k, Real.exp_zero]

/-- Fiber characterization on $(\mathbb{C}^*)^n$: $\phi_A(x) = \phi_A(y) \iff \exists \gamma \in
\Gamma,\; y = \gamma \cdot x$. -/
theorem monomialMap_eq_iff_exists_deck {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) {x y : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ complexTorus n) (hy : y ∈ complexTorus n) :
    monomialMap A x = monomialMap A y ↔ ∃ γ : monomialDeckSubgroup A, y = γ • x := by
  refine ⟨fun hxy ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ (monomialMap_smul_deck γ x).symm⟩
  have hx' := mem_complexTorus_iff.mp hx; have hy' := mem_complexTorus_iff.mp hy
  let q : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k ↦ y k * (x k)⁻¹
  have hqx : hadamardProd q x = y := by
    ext k; rw [hadamardProd_apply]; exact inv_mul_cancel_right₀ (hx' k) (y k)
  have hq_map : monomialMap A q = onesEuclidean n := by
    have hprod : hadamardProd (monomialMap A q) (monomialMap A x) = monomialMap A x := by
      rw [← monomialMap_hadamardProd, hqx, hxy]
    ext j; have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j) hprod
    rw [hadamardProd_apply] at hj; rw [onesEuclidean_apply]
    exact mul_right_cancel₀ (mem_complexTorus_iff.mp (mapsTo_monomialMap_complexTorus A hx) j)
      (hj.trans (one_mul _).symm)
  let γ := (monomialDeckSubgroupEquivSet A).symm
    ⟨q, (monomialMap_eq_one_iff_mem_monomialDeckSet hdet
      (mem_complexTorus_iff.mpr fun k ↦ mul_ne_zero (hy' k) (inv_ne_zero (hx' k)))).mp hq_map⟩
  have hγq : circleToEuclidean γ.1 = q := by
    have hcoe := monomialDeckSubgroupEquivSet_coe A γ
    simp only [γ, Equiv.apply_symm_apply] at hcoe; exact hcoe.symm
  exact ⟨γ, by rw [monomialDeckSubgroup_smul_def, hγq, hqx]⟩

/-- Freeness of the deck action on $(\mathbb{C}^*)^n$: $\gamma \cdot x = x \iff \gamma = 1$. -/
theorem smul_eq_self_iff_of_mem_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ complexTorus n) :
    γ • x = x ↔ γ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [monomialDeckSubgroup_smul_def]; simp⟩
  ext k; have hk := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) h
  rw [monomialDeckSubgroup_smul_def, hadamardProd_apply, circleToEuclidean_apply] at hk
  exact mul_right_cancel₀ (mem_complexTorus_iff.mp hx k) (hk.trans (one_mul _).symm)

/-- Exponential lattice element $\exp(2\pi i A^{-1} \nu) \in \Gamma$ for $\nu \in \mathbb{Z}^n$. -/
noncomputable def deckExpElem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) (ν : Fin n → ℤ) : monomialDeckSubgroup A :=
  ⟨fun k ↦ Circle.exp (2 * Real.pi * ∑ m : Fin n,
      (((A.map (Nat.cast : ℕ → ℚ))⁻¹ k m : ℚ) : ℝ) * (ν m : ℝ)), by
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Nat.cast : ℕ → ℚ)
    have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
    rw [mem_monomialDeckSubgroup_iff]; ext j; rw [monomialMap_apply, onesEuclidean_apply]
    simp_rw [circleToEuclidean_apply, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_sum]
    have hrat : ∑ x : Fin n, AQ j x * ∑ m : Fin n, AQ⁻¹ x m * (ν m : ℚ) = (ν j : ℚ) := by
      change (AQ *ᵥ (AQ⁻¹ *ᵥ fun m ↦ (ν m : ℚ))) j = (ν j : ℚ)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AQ hAQ_unit, Matrix.one_mulVec]
    have hreal : (∑ x : Fin n, (A j x : ℝ) * ∑ m : Fin n, ((AQ⁻¹ x m : ℚ) : ℝ) * (ν m : ℝ)) =
        (ν j : ℝ) := by exact_mod_cast hrat
    have hsum : (∑ x : Fin n, (A j x : ℂ) *
        (↑(2 * Real.pi * ∑ m : Fin n, ((AQ⁻¹ x m : ℚ) : ℝ) * (ν m : ℝ)) * Complex.I)) =
        (ν j : ℂ) * (2 * Real.pi * Complex.I) := by
      calc _ = (2 * Real.pi * Complex.I) *
            ↑(∑ x : Fin n, (A j x : ℝ) * ∑ m : Fin n, ((AQ⁻¹ x m : ℚ) : ℝ) * (ν m : ℝ)) := by
            push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (ν j : ℂ) * (2 * Real.pi * Complex.I) := by rw [hreal]; push_cast; ring
    rw [hsum]; exact Complex.exp_eq_one_iff.mpr ⟨ν j, rfl⟩⟩

/-- Coordinate formula for `deckExpElem`. -/
theorem deckExpElem_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) (ν : Fin n → ℤ) (k : Fin n) :
    (deckExpElem hdet ν).1 k = Circle.exp (2 * Real.pi * ∑ m : Fin n,
      (((A.map (Nat.cast : ℕ → ℚ))⁻¹ k m : ℚ) : ℝ) * (ν m : ℝ)) := by rfl

/-- Additive homomorphism $\nu \mapsto \exp(2\pi i A^{-1} \nu)$ onto `monomialDeckSubgroup A`. -/
noncomputable def deckExpAddHom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    (Fin n → ℤ) →+ Additive (monomialDeckSubgroup A) where
  toFun ν := Additive.ofMul (deckExpElem hdet ν)
  map_zero' := Additive.toMul.injective <| by ext k; simp [deckExpElem_apply]
  map_add' ν₁ ν₂ := Additive.toMul.injective <| by
    ext k; simp only [toMul_add, toMul_ofMul, Subgroup.coe_mul, Pi.mul_apply, deckExpElem_apply,
      Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ← Circle.exp_add]

/-- Evaluation lemma for `deckExpAddHom`. -/
@[simp]
theorem deckExpAddHom_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) (ν : Fin n → ℤ) :
    deckExpAddHom hdet ν = Additive.ofMul (deckExpElem hdet ν) := by rfl

/-- Surjectivity of the exponential lattice parametrization `deckExpAddHom`. -/
theorem deckExpAddHom_surjective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    Function.Surjective (deckExpAddHom hdet) := fun g ↦ by
  let γ : monomialDeckSubgroup A := Additive.toMul g
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Nat.cast : ℕ → ℚ)
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map (Nat.cast : ℕ → ℝ)
  have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  have hAR_unit : IsUnit AR.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  let θ : Fin n → ℝ := fun k ↦ Complex.arg (γ.1 k : ℂ) / (2 * Real.pi)
  have hγ_exp : ∀ k : Fin n, (γ.1 k : ℂ) = Complex.exp (↑(2 * Real.pi * θ k) * Complex.I) := by
    intro k; have h1 := Complex.norm_mul_exp_arg_mul_I (γ.1 k : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
    rw [show 2 * Real.pi * θ k = Complex.arg (γ.1 k : ℂ) by
      dsimp only [θ]; field_simp [Real.pi_ne_zero]]; exact h1.symm
  have hex_int : ∀ j : Fin n, ∃ m : ℤ, (AR *ᵥ θ) j = (m : ℝ) := fun j ↦ by
    have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j)
      (mem_monomialDeckSubgroup_iff.mp γ.2)
    rw [monomialMap_apply, onesEuclidean_apply] at hj
    simp_rw [circleToEuclidean_apply, hγ_exp, ← Complex.exp_nat_mul, ← Complex.exp_sum] at hj
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hj
    rw [show (∑ k : Fin n, (A j k : ℂ) * (↑(2 * Real.pi * θ k) * Complex.I)) =
        ((∑ k : Fin n, (A j k : ℝ) * θ k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at hm
    refine ⟨m, ?_⟩; change ∑ k : Fin n, (A j k : ℝ) * θ k = (m : ℝ)
    exact Complex.ofReal_injective (by simpa using mul_right_cancel₀ two_pi_I_ne_zero hm)
  choose ν hν using hex_int
  have hAR_inv : AR⁻¹ = (AQ⁻¹).map (Rat.cast : ℚ → ℝ) := by
    have hmul : AR * (AQ⁻¹).map (Rat.cast : ℚ → ℝ) = 1 := by
      ext i k
      have hcast := congrArg (Rat.cast : ℚ → ℝ)
        (congr_fun (congr_fun (Matrix.mul_nonsing_inv AQ hAQ_unit) i) k)
      simp only [Matrix.mul_apply, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, AR, AQ,
        Rat.cast_natCast] at hcast ⊢
      rw [hcast]; rcases eq_or_ne i k with rfl | hik <;> simp [*]
    rw [← Matrix.mul_one AR⁻¹, ← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul AR hAR_unit,
      Matrix.one_mul]
  have hθ_eq : ∀ k : Fin n, θ k = ∑ m : Fin n, ((AQ⁻¹ k m : ℚ) : ℝ) * (ν m : ℝ) := fun k ↦ by
    have hvec : θ = AR⁻¹ *ᵥ (fun j ↦ (ν j : ℝ)) := by
      rw [← show AR *ᵥ θ = fun j ↦ (ν j : ℝ) from funext hν, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul AR hAR_unit, Matrix.one_mulVec]
    rw [congr_fun hvec k, hAR_inv]; rfl
  refine ⟨ν, Additive.toMul.injective ?_⟩; change deckExpElem hdet ν = γ
  ext k; rw [deckExpElem_apply, Circle.coe_exp, ← hθ_eq k, ← hγ_exp k]

private lemma ker_deckExpAddHom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    (deckExpAddHom hdet).ker =
      (LinearMap.range (Matrix.mulVecLin (A.map (Nat.cast : ℕ → ℤ)))).toAddSubgroup := by
  let AZ : Matrix (Fin n) (Fin n) ℤ := A.map (Nat.cast : ℕ → ℤ)
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Nat.cast : ℕ → ℚ)
  have hAQ_unit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr (det_cast_ne_zero_of_int hdet)
  ext ν; rw [AddMonoidHom.mem_ker]
  change Additive.ofMul (deckExpElem hdet ν) = 0 ↔ ν ∈ LinearMap.range (Matrix.mulVecLin AZ)
  rw [← Additive.toMul.injective.eq_iff, toMul_ofMul, toMul_zero, Subtype.ext_iff, funext_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hex_mu : ∀ k : Fin n, ∃ m : ℤ, ∑ j : Fin n, AQ⁻¹ k j * (ν j : ℚ) = (m : ℚ) := fun k ↦ by
      have hk : ((deckExpElem hdet ν).1 k : ℂ) = 1 := congrArg (fun c : Circle ↦ (c : ℂ)) (h k)
      rw [deckExpElem_apply, Circle.coe_exp] at hk
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hk
      rw [show (↑(2 * Real.pi * ∑ j : Fin n, ((AQ⁻¹ k j : ℚ) : ℝ) * (ν j : ℝ)) * Complex.I) =
          (((∑ j : Fin n, AQ⁻¹ k j * (ν j : ℚ) : ℚ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring] at hm
      exact ⟨m, Rat.cast_injective <| Complex.ofReal_injective (by
        simpa using mul_right_cancel₀ two_pi_I_ne_zero hm)⟩
    choose μ hμ using hex_mu; refine ⟨μ, ?_⟩
    have hQ : AQ *ᵥ (fun k ↦ (μ k : ℚ)) = fun j ↦ (ν j : ℚ) := by
      rw [← show AQ⁻¹ *ᵥ (fun j ↦ (ν j : ℚ)) = fun k ↦ (μ k : ℚ) from funext hμ,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AQ hAQ_unit, Matrix.one_mulVec]
    ext j; have hj := congr_fun hQ j
    simp only [AQ, AZ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hj ⊢
    exact_mod_cast hj
  · rintro ⟨μ, rfl⟩ k; rw [Matrix.mulVecLin_apply]
    have hQ : ∑ m : Fin n, AQ⁻¹ k m * ((AZ *ᵥ μ) m : ℚ) = (μ k : ℚ) := by
      have hvec : (AQ⁻¹ *ᵥ (AQ *ᵥ fun m ↦ (μ m : ℚ))) k = (μ k : ℚ) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AQ hAQ_unit, Matrix.one_mulVec]
      rwa [show (AQ *ᵥ fun m ↦ (μ m : ℚ)) = fun m ↦ ((AZ *ᵥ μ) m : ℚ) by
        ext m; simp [AZ, AQ, Matrix.mulVec, dotProduct]] at hvec
    have hR : ∑ m : Fin n, ((AQ⁻¹ k m : ℚ) : ℝ) * (((AZ *ᵥ μ) m : ℤ) : ℝ) = (μ k : ℝ) := by
      exact_mod_cast hQ
    apply Circle.coe_injective; rw [deckExpElem_apply, Circle.coe_exp, hR]
    simp only [Subgroup.coe_one, Pi.one_apply, Circle.coe_one]
    exact Complex.exp_eq_one_iff.mpr ⟨μ k, by push_cast; ring⟩

/-- Exponential lattice parametrization: $\Gamma = \{\exp(2\pi i A^{-1} \nu) : \nu \in
\mathbb{Z}^n\}$ when $\det A \neq 0$. -/
theorem monomialDeckSet_eq_range_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    monomialDeckSet A = Set.range fun ν : Fin n → ℤ ↦ WithLp.toLp 2 fun k ↦ Complex.exp
      (2 * Real.pi * Complex.I *
        ∑ m : Fin n, (((A.map (Nat.cast : ℕ → ℚ))⁻¹ k m : ℚ) : ℂ) * (ν m : ℂ)) := by
  rw [← image_circleToEuclidean_monomialDeckSubgroup]
  ext z; simp only [mem_image, SetLike.mem_coe, mem_range]
  refine ⟨?_, fun ⟨ν, hν⟩ ↦ ⟨(deckExpElem hdet ν).1, (deckExpElem hdet ν).2, ?_⟩⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨ν, hν⟩ := deckExpAddHom_surjective hdet (Additive.ofMul ⟨γ, hγ⟩)
    have hγ_eq : (deckExpElem hdet ν).1 = γ := congrArg Subtype.val (Additive.ofMul.injective hν)
    refine ⟨ν, ?_⟩; ext k; rw [← hγ_eq, circleToEuclidean_apply, deckExpElem_apply, Circle.coe_exp]
    change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring
  · rw [← hν]; ext k; rw [circleToEuclidean_apply, deckExpElem_apply, Circle.coe_exp]
    change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring

/-- If $\det A \neq 0$, the deck group $\Gamma$ has cardinality $|\det A|$. -/
theorem natCard_monomialDeckSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    Nat.card (monomialDeckSubgroup A) = (A.map (Nat.cast : ℕ → ℤ)).det.natAbs := by
  let AZ : Matrix (Fin n) (Fin n) ℤ := A.map (Nat.cast : ℕ → ℤ)
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := Matrix.mulVecLin AZ
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)
  let N := LinearMap.range f; let e := LinearEquiv.ofInjective f hf_inj
  calc Nat.card (monomialDeckSubgroup A)
      = Nat.card ((Fin n → ℤ) ⧸ (deckExpAddHom hdet).ker) :=
        (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (deckExpAddHom hdet)
          (deckExpAddHom_surjective hdet)).toEquiv).symm
    _ = Nat.card ((Fin n → ℤ) ⧸ N) :=
        Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq (ker_deckExpAddHom hdet)).toEquiv
    _ = AZ.det.natAbs := by
        rw [← Submodule.natAbs_det_equiv N e,
          show N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ N) = f from rfl,
          ← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin n)),
          show LinearMap.toMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) f = AZ by
            ext i j; simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]]

/-- If $\det A \neq 0$, the deck group $\Gamma$ is finite. -/
theorem finite_monomialDeckSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) : Finite (monomialDeckSubgroup A) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_monomialDeckSubgroup hdet]; exact Int.natAbs_ne_zero.mpr hdet
/-- If $\det A \neq 0$, the deck locus `monomialDeckSet A` has cardinality $|\det A|$. -/
theorem natCard_monomialDeckSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    Nat.card (monomialDeckSet A) = (A.map (Nat.cast : ℕ → ℤ)).det.natAbs := by
  rw [← Nat.card_congr (monomialDeckSubgroupEquivSet A), natCard_monomialDeckSubgroup hdet]

/-- Continuity of the Hadamard action of `monomialDeckSubgroup A` on `EuclideanSpace ℂ (Fin n)`. -/
instance instContinuousConstSMulMonomialDeckSubgroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    ContinuousConstSMul (monomialDeckSubgroup A) (EuclideanSpace ℂ (Fin n)) where
  continuous_const_smul γ := by
    simp_rw [monomialDeckSubgroup_smul_def, hadamardProd_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k ↦ continuous_const.mul (PiLp.continuous_apply 2 _ k))

/-- Every element of `monomialDeckSubgroup A` preserves `complexTorus n`. -/
theorem mapsTo_smul_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) : MapsTo (γ • ·) (complexTorus n) (complexTorus n) := fun z hz ↦
  mem_complexTorus_iff.mpr fun k ↦ by
    dsimp only; rw [monomialDeckSubgroup_smul_def, hadamardProd_apply, circleToEuclidean_apply]
    exact mul_ne_zero (Circle.coe_ne_zero (γ.1 k)) (mem_complexTorus_iff.mp hz k)

/-- Induced coordinatewise action of `monomialDeckSubgroup A` on `complexTorus n`. -/
noncomputable instance instMulActionMonomialDeckSubgroupComplexTorus {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) : MulAction (monomialDeckSubgroup A) (complexTorus n) where
  smul γ z := ⟨γ • z.1, mapsTo_smul_complexTorus γ z.2⟩
  one_smul z := Subtype.ext (by
    change (1 : monomialDeckSubgroup A) • z.1 = z.1; rw [monomialDeckSubgroup_smul_def]; simp)
  mul_smul α β z := Subtype.ext (by
    change (α * β) • z.1 = α • (β • z.1)
    simp only [monomialDeckSubgroup_smul_def, Subgroup.coe_mul, circleToEuclidean_mul,
      hadamardProd_assoc])
@[simp, grind =]
theorem coe_smul_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) (z : complexTorus n) :
    ((γ • z : complexTorus n) : EuclideanSpace ℂ (Fin n)) = γ • (z : EuclideanSpace ℂ (Fin n)) :=
  rfl

private lemma isOpen_image_monomialMap_of_subset_complexTorus {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0)
    {W : Set (EuclideanSpace ℂ (Fin n))} (hW_open : IsOpen W) (hW_sub : W ⊆ complexTorus n) :
    IsOpen (monomialMap A '' W) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxW, rfl⟩
  let b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := (Pi.basisFun ℂ (Fin n)).map
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.toLinearEquiv
  have hunit_mat :
      IsUnit (LinearMap.toMatrix b b (fderiv ℂ (monomialMap A) x).toLinearMap).det := by
    rw [LinearMap.det_toMatrix b, isUnit_iff_ne_zero, det_fderiv_monomialMap A x, vecZPow_def]
    exact mul_ne_zero (det_cast_ne_zero_of_int hdet) <|
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (mem_complexTorus_iff.mp (hW_sub hxW) k)
  let eL : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (LinearEquiv.ofIsUnitDet hunit_mat).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (monomialMap A) (eL : _ →L[ℂ] _) x :=
    (contDiff_monomialMap A).hasStrictFDerivAt one_ne_zero
  rw [← hstrict.map_nhds_eq_of_equiv, Filter.mem_map]
  exact Filter.mem_of_superset (hW_open.mem_nhds hxW) (subset_preimage_image (monomialMap A) W)

private lemma norm_smul_deck_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) (x y : EuclideanSpace ℂ (Fin n)) : ‖γ • x - γ • y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (γ • x - γ • y) k = (γ.1 k : ℂ) * x k - (γ.1 k : ℂ) * y k by
      simp [monomialDeckSubgroup_smul_def], ← mul_sub, norm_mul, Circle.norm_coe, one_mul]; rfl

private lemma exists_nhds_smul_disjoint {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) {U' : Set (EuclideanSpace ℂ (Fin n))}
    (hU'_sub : U' ⊆ complexTorus n) [MulAction (monomialDeckSubgroup A) U']
    (hsmul_coe : ∀ (γ : monomialDeckSubgroup A) (x : U'), (γ • x : U').1 = γ • x.1) (e : U') :
    ∃ W ∈ 𝓝 e, ∀ g : monomialDeckSubgroup A, ((g • ·) '' W ∩ W).Nonempty → g = 1 := by
  classical
  have _ : Finite (monomialDeckSubgroup A) := finite_monomialDeckSubgroup hdet
  let Wg : monomialDeckSubgroup A → Set U' := fun g ↦
    if g = 1 then univ else Metric.ball e (dist (g • e) e / 3)
  refine ⟨⋂ g : monomialDeckSubgroup A, Wg g, Filter.iInter_mem.mpr fun g ↦ ?_, fun g hne ↦ ?_⟩
  · dsimp only [Wg]; split_ifs with hg1
    · exact univ_mem
    · exact Metric.ball_mem_nhds e (div_pos (dist_pos.mpr fun heq ↦ hg1 <|
        (smul_eq_self_iff_of_mem_complexTorus g (hU'_sub e.2)).mp
          (by rw [← hsmul_coe g e, heq])) (by norm_num))
  · by_contra hg1; obtain ⟨_, ⟨x, hxW, rfl⟩, hgxW⟩ := hne
    have hx_ball : dist x e < dist (g • e) e / 3 := by simpa [Wg, hg1] using mem_iInter.mp hxW g
    have hgx_ball : dist (g • x) e < dist (g • e) e / 3 := by
      simpa [Wg, hg1] using mem_iInter.mp hgxW g
    have htri := dist_triangle (g • e) (g • x) e
    rw [show dist (g • e) (g • x) = dist e x by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hsmul_coe, hsmul_coe,
        norm_smul_deck_sub], dist_comm e x] at htri
    linarith [dist_nonneg (x := g • e) (y := e)]

private lemma instContinuousConstSMulOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {U' : Set (EuclideanSpace ℂ (Fin n))} [MulAction (monomialDeckSubgroup A) U']
    (hsmul_coe : ∀ (γ : monomialDeckSubgroup A) (x : U'), (γ • x : U').1 = γ • x.1) :
    ContinuousConstSMul (monomialDeckSubgroup A) U' :=
  ⟨fun γ ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr <| by
    rw [show (Subtype.val ∘ fun x : U' ↦ γ • x) = fun x : U' ↦ γ • x.1 from funext (hsmul_coe γ)]
    exact (continuous_const_smul γ).comp continuous_subtype_val⟩

/-- Regular quotient covering property of $\phi_A$ on any $\Gamma$-invariant open subset of
$(\mathbb{C}^*)^n$. -/
theorem isQuotientCoveringMap_monomialMap_on {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU'_open : IsOpen U') (hU'_sub : U' ⊆ complexTorus n)
    (hmaps : MapsTo (monomialMap A) U' V') (hsurj : SurjOn (monomialMap A) U' V')
    [MulAction (monomialDeckSubgroup A) U']
    (hsmul_coe : ∀ (γ : monomialDeckSubgroup A) (x : U'), (γ • x : U').1 = γ • x.1) :
    IsQuotientCoveringMap hmaps.restrict (monomialDeckSubgroup A) := by
  have hf_open : IsOpenMap hmaps.restrict := fun W hW ↦ by
    have himg_open := isOpen_image_monomialMap_of_subset_complexTorus hdet
      (hU'_open.isOpenMap_subtype_val W hW) ((image_subset_iff.mpr fun x _ ↦ x.2).trans hU'_sub)
    have himg_eq : Subtype.val '' (hmaps.restrict '' W) = monomialMap A '' (Subtype.val '' W) := by
      ext z; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, haW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩; exact ⟨(hmaps.restrict) a, ⟨a, haW, rfl⟩, rfl⟩
    rw [← preimage_image_eq (hmaps.restrict '' W) Subtype.val_injective, himg_eq]
    exact himg_open.preimage continuous_subtype_val
  refine
    { toIsQuotientMap := hf_open.isQuotientMap
        (((differentiable_monomialMap A).continuous.continuousOn).mapsToRestrict hmaps)
        (hmaps.restrict_surjective_iff.mpr hsurj)
      toContinuousConstSMul := instContinuousConstSMulOn hsmul_coe
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ?_
      disjoint := exists_nhds_smul_disjoint hdet hU'_sub hsmul_coe }
  rw [Subtype.ext_iff]; change monomialMap A e₁.1 = monomialMap A e₂.1 ↔ _
  rw [eq_comm, monomialMap_eq_iff_exists_deck hdet (hU'_sub e₂.2) (hU'_sub e₁.2)]
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext ((hsmul_coe γ e₂).trans hγ.symm)⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨γ, (congrArg Subtype.val hγ).symm.trans (hsmul_coe γ e₂)⟩⟩

/-- Canonical isomorphism between `monomialDeckSubgroup A` and the topological deck group of
$\phi_A$ on a connected $\Gamma$-invariant subset of $(\mathbb{C}^*)^n$. -/
noncomputable def monomialDeckMulEquivDeckOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU'_conn : IsConnected U') (hU'_sub : U' ⊆ complexTorus n)
    (hmaps : MapsTo (monomialMap A) U' V') [MulAction (monomialDeckSubgroup A) U']
    (hsmul_coe : ∀ (γ : monomialDeckSubgroup A) (x : U'), (γ • x : U').1 = γ • x.1) :
    monomialDeckSubgroup A ≃* deck hmaps.restrict := by
  have _ : ContinuousConstSMul (monomialDeckSubgroup A) U' := instContinuousConstSMulOn hsmul_coe
  let toDeckHom : monomialDeckSubgroup A →* deck hmaps.restrict :=
    { toFun := fun γ ↦ ⟨⟨⟨(γ • ·), (γ⁻¹ • ·), inv_smul_smul γ, smul_inv_smul γ⟩,
          continuous_const_smul γ, continuous_const_smul γ⁻¹⟩, funext fun x ↦
          Subtype.ext ((congrArg (monomialMap A) (hsmul_coe γ x)).trans
            (monomialMap_smul_deck γ x.1))⟩
      map_one' := Subtype.ext (Homeomorph.ext fun x ↦ one_smul _ x)
      map_mul' := fun α β ↦ Subtype.ext (Homeomorph.ext fun x ↦ mul_smul α β x) }
  refine MulEquiv.ofBijective toDeckHom ⟨fun α β hαβ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hU'_conn.nonempty; let e₀ : U' := ⟨x₀, hx₀⟩
    have heq : α • e₀ = β • e₀ := congrArg (fun h : deck hmaps.restrict ↦ h.1 e₀) hαβ
    have hc := congrArg (fun u : U' ↦ (β⁻¹ • u).1) heq
    rw [← mul_smul, hsmul_coe, inv_smul_smul] at hc
    exact (inv_mul_eq_one.mp
      ((smul_eq_self_iff_of_mem_complexTorus (β⁻¹ * α) (hU'_sub hx₀)).mp hc)).symm
  · have hex_γ : ∀ x : U', ∃ γ : monomialDeckSubgroup A, h.1 x = γ • x := fun x ↦ by
      obtain ⟨γ, hγ⟩ := (monomialMap_eq_iff_exists_deck hdet (hU'_sub x.2)
        (hU'_sub (h.1 x).2)).mp (congrArg Subtype.val (deck.proj_smul h x).symm)
      exact ⟨γ, Subtype.ext (hγ.trans (hsmul_coe γ x).symm)⟩
    choose Γ hΓ using hex_γ
    have hloc : IsLocallyConstant Γ := IsLocallyConstant.iff_eventually_eq _ |>.mpr fun x ↦ by
      obtain ⟨W, hW_nhds, hW_disj⟩ := exists_nhds_smul_disjoint hdet hU'_sub hsmul_coe x
      let ψ : U' → U' := fun y ↦ (Γ x)⁻¹ • h.1 y
      have hψx : ψ x = x := by dsimp only [ψ]; rw [hΓ x, inv_smul_smul]
      refine Filter.eventually_of_mem (Filter.inter_mem hW_nhds
        (((continuous_const_smul (Γ x)⁻¹).comp h.1.continuous).continuousAt.preimage_mem_nhds
          (hψx.symm ▸ hW_nhds))) fun y hy ↦ ?_
      have hψy_eq : ψ y = ((Γ x)⁻¹ * Γ y) • y := by dsimp only [ψ]; rw [hΓ y, mul_smul]
      exact (inv_mul_eq_one.mp (hW_disj _ ⟨ψ y, ⟨y, hy.1, hψy_eq.symm⟩, hy.2⟩)).symm
    have _ : PreconnectedSpace U' := isPreconnected_iff_preconnectedSpace.mp hU'_conn.isPreconnected
    obtain ⟨x₀, hx₀⟩ := hU'_conn.nonempty
    refine ⟨Γ ⟨x₀, hx₀⟩, Subtype.ext (Homeomorph.ext fun x ↦ ?_)⟩
    change Γ ⟨x₀, hx₀⟩ • x = h.1 x
    rw [← hloc.apply_eq_of_preconnectedSpace x ⟨x₀, hx₀⟩, ← hΓ x]

/-- Any Cartesian product of connected subsets of $\mathbb{C}$ is connected in
`EuclideanSpace ℂ (Fin n)`. -/
theorem isConnected_piLp_set {n : ℕ} {S : Fin n → Set ℂ} (hS : ∀ k, IsConnected (S k)) :
    IsConnected {z : EuclideanSpace ℂ (Fin n) | ∀ k, z k ∈ S k} := by
  rw [show {z : EuclideanSpace ℂ (Fin n) | ∀ k, z k ∈ S k} = (WithLp.toLp 2) '' (Set.univ.pi S) by
    ext z; exact ⟨fun hz ↦ ⟨z.ofLp, fun k _ ↦ hz k, rfl⟩, fun ⟨v, hv, h⟩ k ↦ h ▸ hv k (mem_univ k)⟩]
  exact IsConnected.image ⟨⟨fun k ↦ (hS k).nonempty.some, fun k _ ↦ (hS k).nonempty.some_mem⟩,
    isPreconnected_univ_pi fun k ↦ (hS k).isPreconnected⟩ _ (PiLp.continuous_toLp 2 _).continuousOn

/-- The algebraic torus $(\mathbb{C}^*)^n$ is connected. -/
theorem isConnected_complexTorus (n : ℕ) : IsConnected (complexTorus n) := by
  let ψ : ℝ × ℝ → ℂ := fun p ↦ (Real.exp p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  rw [complexTorus_def]; refine isConnected_piLp_set (S := fun _ ↦ {w : ℂ | w ≠ 0}) fun _ ↦ ?_
  rw [show {w : ℂ | w ≠ 0} = ψ '' univ by
    ext w; simp only [mem_image, mem_univ, true_and, Prod.exists, mem_ofPred_eq, ψ]
    exact ⟨fun hw ↦ ⟨Real.log ‖w‖, Complex.arg w, by
        rw [Real.exp_log (norm_pos_iff.mpr hw)]; exact Complex.norm_mul_exp_arg_mul_I w⟩,
      fun ⟨r, _, h⟩ ↦ h ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r))
        (Complex.exp_ne_zero _)⟩]
  exact isConnected_univ.image ψ (by fun_prop : Continuous ψ).continuousOn

/-- Regular quotient covering $\phi_A|_{(\mathbb{C}^*)^n}$ under `monomialDeckSubgroup A`. -/
theorem isQuotientCoveringMap_monomialMap_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    IsQuotientCoveringMap (mapsTo_monomialMap_complexTorus A).restrict (monomialDeckSubgroup A) :=
  isQuotientCoveringMap_monomialMap_on hdet (isOpen_complexTorus n) Subset.rfl
    (mapsTo_monomialMap_complexTorus A) (surjOn_monomialMap_complexTorus hdet) coe_smul_complexTorus

/-- Covering map property of $\phi_A|_{(\mathbb{C}^*)^n}$ when $\det A \neq 0$. -/
theorem isCoveringMap_monomialMap_complexTorus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    IsCoveringMap (mapsTo_monomialMap_complexTorus A).restrict :=
  (isQuotientCoveringMap_monomialMap_complexTorus hdet).isCoveringMap

/-- Canonical isomorphism $\Gamma \cong \mathrm{deck}(\phi_A|_{(\mathbb{C}^*)^n})$. -/
noncomputable def monomialDeckMulEquivDeck {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    monomialDeckSubgroup A ≃* deck (mapsTo_monomialMap_complexTorus A).restrict :=
  monomialDeckMulEquivDeckOn hdet (isConnected_complexTorus n) Subset.rfl
    (mapsTo_monomialMap_complexTorus A) coe_smul_complexTorus
end ToricCovering

end Papers.arxiv_2308_05834
