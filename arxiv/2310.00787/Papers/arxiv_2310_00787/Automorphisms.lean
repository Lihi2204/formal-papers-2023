module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00787.Basic
public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
public import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity

/-!
# Automorphisms of the Unit Ball, Unit Disc, and Polydisc

This module formalizes Section 5 (Automorphisms of $\mathbb{B}^N$ and $\mathbb{D}^N$) and the
Poincaré ball-versus-polydisc equivalence remark in Section 3 of Michael R. Pilla, *Linear
Fractional Self-Maps of the Unit Ball in $\mathbb{C}^N$* (`arXiv:2310.00787`).

## Main declarations

* `unitBallMobiusLFM`: smooth case-free `LinearFractionalMap` realization of Rudin's involutive
  Möbius automorphism $\phi_a$ on `EuclideanSpace ℂ (Fin n)` for `a ∈ Metric.ball 0 1`, with
  `unitBallMobiusLFM_def`, `unitBallMobiusLFM_matrix_mul_self`, `isUnit_unitBallMobiusLFM_matrix`,
  `closedBall_subset_domain_unitBallMobiusLFM`, `unitBallMobiusLFM_apply_eq_unitBallMobius`,
  `unitBallMobiusLFM_apply_zero`, `unitBallMobiusLFM_apply_self`, `mapsTo_ball_unitBallMobiusLFM`,
  and `mapsTo_closedBall_unitBallMobiusLFM`.
* `LinearFractionalMap.ofLinearIsometryEquiv`: embeds a unitary linear isometry equivalence
  `U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)` into `LinearFractionalMap n`
  via `Matrix.toEuclideanLin.symm` (whose matrix in `EuclideanSpace.basisFun (Fin n) ℂ` is
  unitary), with `ofLinearIsometryEquiv_def`, `ofLinearIsometryEquiv_apply`,
  `conjTranspose_mul_ofLinearIsometryEquiv_A`, and `isUnit_matrix_ofLinearIsometryEquiv`.
* `unitBall_automorphism_iff`, `unitBall_automorphism_iff_lfm`,
  `unitBall_automorphism_exists_lfm_iff`: complete classification of biholomorphic automorphisms of
  `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` as $U \circ \phi_a$.
* `unitDiscMobius`, `unitDiscMobius_apply_zero`, `unitDiscMobius_apply_self`,
  `unitDisc_automorphism_iff`: classification of biholomorphic automorphisms of the unit disc
  `Metric.ball (0 : ℂ) 1`.
* `pi_linearIsometryEquiv_norm_eq_monomial`, `polydisc_automorphism_iff`: isometry rigidity and
  Rudin's classification of biholomorphic automorphisms of the unit polydisc
  `Metric.ball (0 : Fin n → ℂ) 1`.
* `euclideanBall_biholomorphicEquiv_polydisc_iff`: Poincaré's theorem that
  `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and `Metric.ball (0 : Fin n → ℂ) 1` are
  biholomorphically equivalent if and only if `n ≤ 1`.
* `exampleMobiusCenter`, `exampleMobiusLFM`, `isBiholomorphicOn_exampleMobiusLFM`: concrete
  non-identity two-dimensional `unitBallMobiusLFM` biholomorphism witness on
  `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`):
  * Section 3 (lines 206–208) and Section 5 (line 286), Poincaré ball-vs.-polydisc remark:
    `euclideanBall_biholomorphicEquiv_polydisc_iff`.
  * Section 5 (lines 273–286), equations `(1)` and : `unitDiscMobius`,
    `unitDiscMobius_apply_zero`, `unitDiscMobius_apply_self`, `unitDisc_automorphism_iff`.
  * Section 5 (line 290), Rudin's polydisc automorphism theorem:
    `pi_linearIsometryEquiv_norm_eq_monomial`, `polydisc_automorphism_iff`.
  * Section 5 (lines 292–306), equation  and ball automorphism classification:
    `unitBallMobiusLFM`, `unitBallMobiusLFM_apply_eq_unitBallMobius`,
    `unitBallMobiusLFM_apply_zero`, `unitBallMobiusLFM_apply_self`,
    `LinearFractionalMap.ofLinearIsometryEquiv`, `unitBall_automorphism_iff`,
    `unitBall_automorphism_iff_lfm`, `unitBall_automorphism_exists_lfm_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00787

open Complex
open scoped Matrix

noncomputable section

private lemma isBiholomorphicOn_congr {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f f' : E₁ → E₂} {U : Set E₁} {V : Set E₂}
    (h : Set.EqOn f f' U) (hf' : IsBiholomorphicOn f' U V) :
    IsBiholomorphicOn f U V := by
  rw [isBiholomorphicOn_iff] at hf' ⊢
  obtain ⟨hdiff, hbij, g, hg_diff, hleft, hright⟩ := hf'
  refine ⟨hdiff.congr h, hbij.congr h.symm, g, hg_diff, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [h hx]; exact hleft hx
  · have hy_mem : g y ∈ U := by
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      simpa only [hleft hx] using hx
    rw [h hy_mem]; exact hright hy

private lemma differentiableOn_domain_lfm {n : ℕ} (φ : LinearFractionalMap n) :
    DifferentiableOn ℂ φ.apply φ.domain := by
  have hden : Differentiable ℂ φ.denom := by
    have hfun : φ.denom = fun z ↦ innerSL ℂ φ.C z + φ.D := by
      ext z; rw [LinearFractionalMap.denom_apply, innerSL_apply_apply]
    rw [hfun]
    exact (innerSL ℂ φ.C).differentiable.add (differentiable_const φ.D)
  have hnum : Differentiable ℂ φ.num := by
    let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (Matrix.toEuclideanLin φ.A).toContinuousLinearMap
    have hfun : φ.num = fun z ↦ T z + φ.B := funext fun z ↦ LinearFractionalMap.num_apply φ z
    rw [hfun]
    exact T.differentiable.add (differentiable_const φ.B)
  have happly : φ.apply = fun z ↦ (φ.denom z)⁻¹ • φ.num z :=
    funext fun z ↦ LinearFractionalMap.apply_def φ z
  rw [happly]
  intro z hz
  exact ((hden.differentiableAt.inv hz).smul hnum.differentiableAt).differentiableWithinAt

section UnitBallMobiusLFM

/-- Smooth case-free `LinearFractionalMap` realization of Rudin's involutive Möbius automorphism
$\phi_a$ on `EuclideanSpace ℂ (Fin n)`, given by
$A = -\bigl(s I + (1 + s)^{-1} a a^*\bigr)$, $B = a$, $C = -a$, $D = 1$, where
$s = \sqrt{1 - \|a\|^2}$. -/
def unitBallMobiusLFM {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) : LinearFractionalMap n :=
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  { A := -((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (((1 + s : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec a.ofLp (star a.ofLp))
    B := a
    C := -a
    D := 1 }

/-- Unfolding equation for `unitBallMobiusLFM`. -/
theorem unitBallMobiusLFM_def {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    unitBallMobiusLFM a =
      let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      { A := -((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          (((1 + s : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec a.ofLp (star a.ofLp))
        B := a
        C := -a
        D := 1 } := rfl

/-- The $(n + 1) \times (n + 1)$ matrix of `unitBallMobiusLFM a` squares to
$(1 - \|a\|^2) I_{n+1}$ whenever `a ∈ Metric.ball 0 1`. -/
theorem unitBallMobiusLFM_matrix_mul_self {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (unitBallMobiusLFM a).matrix * (unitBallMobiusLFM a).matrix =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have h1s_ne : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)])
  let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ)
  have hs_sq : (s : ℂ) ^ 2 = 1 - a2 := by
    dsimp only [s, a2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le, Complex.ofReal_sub, Complex.ofReal_one]
  have ha2_eq : a2 = (1 - (s : ℂ)) * (1 + (s : ℂ)) := by linear_combination hs_sq
  have hdot : star a.ofLp ⬝ᵥ a.ofLp = a2 := by
    have h1 : inner ℂ a a = a2 :=
      (inner_self_eq_norm_sq_to_K a).trans (Complex.ofReal_pow ‖a‖ 2).symm
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [← h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec a.ofLp (star a.ofLp)
  let t : ℂ := (((1 + s : ℝ)⁻¹ : ℝ) : ℂ)
  have ht_eq : t = (1 + (s : ℂ))⁻¹ := by
    dsimp only [t]; rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  have hA : (unitBallMobiusLFM a).A = -((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + t • P) :=
    rfl
  have hPP : P * P = a2 • P := by
    dsimp only [P]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, Matrix.vecMulVec_smul]
  have hPa : P *ᵥ a.ofLp = a2 • a.ofLp := by
    dsimp only [P]
    rw [Matrix.vecMulVec_mulVec, hdot, op_smul_eq_smul]
  have haP : star a.ofLp ᵥ* P = a2 • star a.ofLp := by
    dsimp only [P]
    rw [Matrix.vecMul_vecMulVec, hdot]
  have hBC : Matrix.replicateCol Unit (unitBallMobiusLFM a).B.ofLp *
      Matrix.replicateRow Unit (star (unitBallMobiusLFM a).C.ofLp) = -P := by
    ext i j
    simp [unitBallMobiusLFM_def, P, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hAA : (unitBallMobiusLFM a).A * (unitBallMobiusLFM a).A - P =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hA, neg_mul_neg]
    have hexp :
        ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + t • P) *
          ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + t • P) =
          (s : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) +
            (2 * (s : ℂ) * t + t ^ 2 * a2) • P := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, hPP]
      module
    have hcoeff : 2 * (s : ℂ) * t + t ^ 2 * a2 = 1 := by
      rw [ht_eq, ha2_eq]
      field_simp [h1s_ne]
      ring
    rw [hexp, hcoeff, one_smul, add_sub_cancel_right, hs_sq]
    simp [a2]
  have hAB : (unitBallMobiusLFM a).A * Matrix.replicateCol Unit (unitBallMobiusLFM a).B.ofLp +
      Matrix.replicateCol Unit (unitBallMobiusLFM a).B.ofLp *
        Matrix.of (fun (_ _ : Unit) ↦ (unitBallMobiusLFM a).D) = 0 := by
    ext i u
    have hB : (unitBallMobiusLFM a).B = a := rfl
    have hD : (unitBallMobiusLFM a).D = 1 := rfl
    simp only [hB, hD, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one,
      Matrix.zero_apply]
    change ((unitBallMobiusLFM a).A *ᵥ a.ofLp) i + a.ofLp i = 0
    have hmul : (unitBallMobiusLFM a).A *ᵥ a.ofLp =
        -((s : ℂ) • a.ofLp + t • (a2 • a.ofLp)) := by
      rw [hA, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hPa]
    rw [hmul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcoeff : -((s : ℂ) + t * a2) + 1 = 0 := by
      rw [ht_eq, ha2_eq]
      field_simp [h1s_ne]
      ring
    linear_combination a.ofLp i * hcoeff
  have hCA : Matrix.replicateRow Unit (star (unitBallMobiusLFM a).C.ofLp) *
      (unitBallMobiusLFM a).A +
      Matrix.of (fun (_ _ : Unit) ↦ (unitBallMobiusLFM a).D) *
        Matrix.replicateRow Unit (star (unitBallMobiusLFM a).C.ofLp) = 0 := by
    ext u j
    have hC : (unitBallMobiusLFM a).C = -a := rfl
    have hD : (unitBallMobiusLFM a).D = 1 := rfl
    simp only [hC, hD, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul,
      PiLp.neg_apply, Pi.star_apply, star_neg, Matrix.zero_apply]
    have hmul : star a.ofLp ᵥ* (unitBallMobiusLFM a).A =
        -((s : ℂ) • star a.ofLp + t • (a2 • star a.ofLp)) := by
      rw [hA, Matrix.vecMul_neg, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
        Matrix.vecMul_one, haP]
    have hsum_neg : ∑ k : Fin n, -star (a.ofLp k) * (unitBallMobiusLFM a).A k j =
        -(star a.ofLp ᵥ* (unitBallMobiusLFM a).A) j := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      rfl
    rw [hsum_neg, hmul, Pi.neg_apply, neg_neg, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcoeff : (s : ℂ) + t * a2 - 1 = 0 := by
      rw [ht_eq, ha2_eq]
      field_simp [h1s_ne]
      ring
    linear_combination star (a.ofLp j) * hcoeff
  have hCD : Matrix.replicateRow Unit (star (unitBallMobiusLFM a).C.ofLp) *
      Matrix.replicateCol Unit (unitBallMobiusLFM a).B.ofLp +
      Matrix.of (fun (_ _ : Unit) ↦ (unitBallMobiusLFM a).D) *
        Matrix.of (fun (_ _ : Unit) ↦ (unitBallMobiusLFM a).D) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext u v
    have hB : (unitBallMobiusLFM a).B = a := rfl
    have hC : (unitBallMobiusLFM a).C = -a := rfl
    have hD : (unitBallMobiusLFM a).D = 1 := rfl
    simp only [hB, hC, hD, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, mul_one, PiLp.neg_apply, Pi.star_apply, star_neg, neg_mul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    rw [Finset.sum_neg_distrib]
    change -(star a.ofLp ⬝ᵥ a.ofLp) + 1 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
    rw [hdot]
    simp only [a2, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  rw [LinearFractionalMap.matrix_def, Matrix.fromBlocks_multiply,
    show (unitBallMobiusLFM a).A * (unitBallMobiusLFM a).A +
      Matrix.replicateCol Unit (unitBallMobiusLFM a).B.ofLp *
        Matrix.replicateRow Unit (star (unitBallMobiusLFM a).C.ofLp) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) by
      rw [hBC, ← sub_eq_add_neg, hAA],
    hAB, hCA, hCD]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp [Matrix.one_apply]
  · simp
  · simp
  · simp

/-- The associated matrix `(unitBallMobiusLFM a).matrix` is invertible whenever
`a ∈ Metric.ball 0 1`. -/
theorem isUnit_unitBallMobiusLFM_matrix {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    IsUnit (unitBallMobiusLFM a).matrix := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let c : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  refine ⟨⟨(unitBallMobiusLFM a).matrix, c⁻¹ • (unitBallMobiusLFM a).matrix, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, unitBallMobiusLFM_matrix_mul_self a ha, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]
  · rw [Matrix.smul_mul, unitBallMobiusLFM_matrix_mul_self a ha, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]

/-- The closed unit ball is contained in the natural domain of `unitBallMobiusLFM a` whenever
`a ∈ Metric.ball 0 1`. -/
theorem closedBall_subset_domain_unitBallMobiusLFM {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ (unitBallMobiusLFM a).domain := by
  rw [LinearFractionalMap.poleFree_closedBall_iff]
  have hC : (unitBallMobiusLFM a).C = -a := rfl
  have hD : (unitBallMobiusLFM a).D = 1 := rfl
  rw [hC, hD, norm_neg, norm_one]
  exact mem_ball_zero_iff.mp ha

private lemma unitBallMobiusLFM_apply_eq_formula {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    (unitBallMobiusLFM a).apply z =
      (1 - inner ℂ a z)⁻¹ • (a - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • z -
        ((((1 + Real.sqrt (1 - ‖a‖ ^ 2) : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ a z) • a) := by
  rw [LinearFractionalMap.apply_def, LinearFractionalMap.denom_apply,
    LinearFractionalMap.num_apply]
  have hB : (unitBallMobiusLFM a).B = a := rfl
  have hC : (unitBallMobiusLFM a).C = -a := rfl
  have hD : (unitBallMobiusLFM a).D = 1 := rfl
  rw [hC, hD, hB, inner_neg_left, neg_add_eq_sub]
  congr 1
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  let t : ℂ := (((1 + s : ℝ)⁻¹ : ℝ) : ℂ)
  have hA : (unitBallMobiusLFM a).A =
      -((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        t • Matrix.vecMulVec a.ofLp (star a.ofLp)) := rfl
  have hdot : star a.ofLp ⬝ᵥ z.ofLp = inner ℂ a z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hP : Matrix.vecMulVec a.ofLp (star a.ofLp) *ᵥ z.ofLp = inner ℂ a z • a.ofLp := by
    rw [Matrix.vecMulVec_mulVec, hdot, op_smul_eq_smul]
  have hAz : WithLp.toLp 2 ((unitBallMobiusLFM a).A *ᵥ z.ofLp) =
      -((s : ℂ) • z + (t * inner ℂ a z) • a) := by
    rw [hA, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hP]
    ext i
    simp [smul_smul]
  rw [hAz]
  abel

/-- `unitBallMobiusLFM a` agrees with Rudin's Möbius involution `unitBallMobius a` at every
point when `a ∈ Metric.ball 0 1`, handling both `a = 0` and `a ≠ 0`. -/
theorem unitBallMobiusLFM_apply_eq_unitBallMobius {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (z : EuclideanSpace ℂ (Fin n)) :
    (unitBallMobiusLFM a).apply z = unitBallMobius a z := by
  rw [unitBallMobiusLFM_apply_eq_formula]
  by_cases ha0 : a = 0
  · subst ha0
    simp [unitBallMobius_zero_left]
  · rw [unitBallMobius_of_ne_zero ha0]
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have h1s_ne : (1 : ℂ) + (s : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)])
    let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ)
    have ha2_ne : a2 ≠ 0 := by
      dsimp only [a2]
      exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    have hs_sq : (s : ℂ) ^ 2 = 1 - a2 := by
      dsimp only [s, a2]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le, Complex.ofReal_sub, Complex.ofReal_one]
    have ha2_eq : a2 = (1 - (s : ℂ)) * (1 + (s : ℂ)) := by linear_combination hs_sq
    have hcoeff : (((1 + s : ℝ)⁻¹ : ℝ) : ℂ) = (1 - (s : ℂ)) / a2 := by
      rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, eq_div_iff ha2_ne, ha2_eq]
      field_simp [h1s_ne]
    congr 1
    rw [show (‖a‖ : ℂ) ^ 2 = a2 from (Complex.ofReal_pow ‖a‖ 2).symm, hcoeff,
      show (1 - (s : ℂ)) / a2 * inner ℂ a z =
        inner ℂ a z / a2 - (s : ℂ) * (inner ℂ a z / a2) by ring,
      sub_smul, smul_sub, smul_smul]
    abel

/-- `unitBallMobiusLFM a` maps `0` to `a`. -/
theorem unitBallMobiusLFM_apply_zero {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    (unitBallMobiusLFM a).apply 0 = a := by
  rw [unitBallMobiusLFM_apply_eq_formula]
  simp

@[simp]
theorem unitBallMobiusLFM_apply_self {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (unitBallMobiusLFM a).apply a = 0 := by
  rw [unitBallMobiusLFM_apply_eq_unitBallMobius a ha, unitBallMobius_self]

/-- `unitBallMobiusLFM a` maps `Metric.ball 0 1` into itself whenever `a ∈ Metric.ball 0 1`. -/
theorem mapsTo_ball_unitBallMobiusLFM {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Set.MapsTo (unitBallMobiusLFM a).apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro z hz
  rw [unitBallMobiusLFM_apply_eq_unitBallMobius a ha]
  exact mapsTo_unitBallMobius ha hz

/-- `unitBallMobiusLFM a` maps `Metric.closedBall 0 1` into itself whenever
`a ∈ Metric.ball 0 1`. -/
theorem mapsTo_closedBall_unitBallMobiusLFM {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Set.MapsTo (unitBallMobiusLFM a).apply (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro z hz
  rw [unitBallMobiusLFM_apply_eq_unitBallMobius a ha]
  exact PaperLib.Complex.mapsTo_closedBall_unitBallMobius ha hz

end UnitBallMobiusLFM

section UnitBallAutomorphisms

/-- Embeds a unitary linear isometry equivalence
`U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)` into `LinearFractionalMap n` via
`Matrix.toEuclideanLin.symm` (unitary in `EuclideanSpace.basisFun (Fin n) ℂ`), with `B := 0`,
`C := 0`, and `D := 1`. -/
def LinearFractionalMap.ofLinearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    LinearFractionalMap n where
  A := Matrix.toEuclideanLin.symm U.toLinearMap
  B := 0
  C := 0
  D := 1

/-- Unfolding equation for `LinearFractionalMap.ofLinearIsometryEquiv`. -/
theorem LinearFractionalMap.ofLinearIsometryEquiv_def {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    LinearFractionalMap.ofLinearIsometryEquiv U =
      { A := Matrix.toEuclideanLin.symm U.toLinearMap, B := 0, C := 0, D := 1 } := rfl

@[simp]
theorem LinearFractionalMap.ofLinearIsometryEquiv_domain {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (LinearFractionalMap.ofLinearIsometryEquiv U).domain = Set.univ := by
  ext z
  have hC : (LinearFractionalMap.ofLinearIsometryEquiv U).C = 0 := rfl
  have hD : (LinearFractionalMap.ofLinearIsometryEquiv U).D = 1 := rfl
  simp [LinearFractionalMap.mem_domain_iff, LinearFractionalMap.denom_apply, hC, hD]

@[simp]
theorem LinearFractionalMap.ofLinearIsometryEquiv_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    (LinearFractionalMap.ofLinearIsometryEquiv U).apply z = U z := by
  rw [LinearFractionalMap.apply_def, LinearFractionalMap.denom_apply,
    LinearFractionalMap.num_apply]
  have hB : (LinearFractionalMap.ofLinearIsometryEquiv U).B = 0 := rfl
  have hC : (LinearFractionalMap.ofLinearIsometryEquiv U).C = 0 := rfl
  have hD : (LinearFractionalMap.ofLinearIsometryEquiv U).D = 1 := rfl
  rw [hB, hC, hD, inner_zero_left, zero_add, inv_one, one_smul, add_zero]
  change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm U.toLinearMap) z = U z
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The linear matrix component of `ofLinearIsometryEquiv U` belongs to `Matrix.unitaryGroup`. -/
theorem LinearFractionalMap.ofLinearIsometryEquiv_A_mem_unitaryGroup {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (LinearFractionalMap.ofLinearIsometryEquiv U).A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hmem := U.toMatrix_mem_unitaryGroup
    (EuclideanSpace.basisFun (Fin n) ℂ) (EuclideanSpace.basisFun (Fin n) ℂ)
  have heq : (LinearFractionalMap.ofLinearIsometryEquiv U).A =
      U.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis := by
    apply Matrix.toEuclideanLin.injective
    rw [show (LinearFractionalMap.ofLinearIsometryEquiv U).A =
      Matrix.toEuclideanLin.symm U.toLinearMap from rfl, LinearEquiv.apply_symm_apply]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.toLin_toMatrix _ _ U.toLinearMap).symm
  rwa [heq]

@[simp]
theorem LinearFractionalMap.conjTranspose_mul_ofLinearIsometryEquiv_A {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (LinearFractionalMap.ofLinearIsometryEquiv U).Aᴴ *
      (LinearFractionalMap.ofLinearIsometryEquiv U).A = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (LinearFractionalMap.ofLinearIsometryEquiv_A_mem_unitaryGroup U)

/-- The associated $(n + 1) \times (n + 1)$ matrix of `ofLinearIsometryEquiv U` is invertible. -/
theorem LinearFractionalMap.isUnit_matrix_ofLinearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    IsUnit (LinearFractionalMap.ofLinearIsometryEquiv U).matrix := by
  let A := (LinearFractionalMap.ofLinearIsometryEquiv U).A
  have hU := LinearFractionalMap.ofLinearIsometryEquiv_A_mem_unitaryGroup U
  have hleft : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hright : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hM : (LinearFractionalMap.ofLinearIsometryEquiv U).matrix =
      Matrix.fromBlocks A 0 0 1 := by
    rw [LinearFractionalMap.matrix_def]
    have hB : (LinearFractionalMap.ofLinearIsometryEquiv U).B = 0 := rfl
    have hC : (LinearFractionalMap.ofLinearIsometryEquiv U).C = 0 := rfl
    have hD : (LinearFractionalMap.ofLinearIsometryEquiv U).D = 1 := rfl
    rw [hB, hC, hD]
    dsimp only [A]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  refine ⟨⟨(LinearFractionalMap.ofLinearIsometryEquiv U).matrix,
    Matrix.fromBlocks Aᴴ 0 0 1, ?_, ?_⟩, rfl⟩
  · simp [hM, Matrix.fromBlocks_multiply, hright]
  · simp [hM, Matrix.fromBlocks_multiply, hleft]

/-- **Unit Ball Automorphism Classification**: a map `γ` on `EuclideanSpace ℂ (Fin n)` is a
biholomorphic automorphism of the open unit ball `Metric.ball 0 1` if and only if on
`Metric.ball 0 1` it agrees with `U ∘ unitBallMobius a` for some unitary linear isometry
equivalence `U` and center `a ∈ Metric.ball 0 1`. -/
theorem unitBall_automorphism_iff {n : ℕ}
    (γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
        (a : EuclideanSpace ℂ (Fin n)), a ∈ Metric.ball 0 1 ∧
        ∀ z ∈ Metric.ball 0 1, γ z = U (unitBallMobius a z) := by
  constructor
  · intro hγ
    obtain ⟨a, ha, U, -, h_eq⟩ := PaperLib.Complex.unitBallAut_factorization hγ
    exact ⟨U, a, ha, h_eq⟩
  · rintro ⟨U, a, ha, h_eq⟩
    have himg : U.toContinuousLinearEquiv '' Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 =
        Metric.ball 0 1 := by
      ext w
      refine ⟨?_, fun hw ↦ ⟨U.symm w, ?_, U.apply_symm_apply w⟩⟩
      · rintro ⟨z, hz, rfl⟩
        simpa only [mem_ball_zero_iff, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, U.norm_map] using hz
      · simpa only [mem_ball_zero_iff, U.symm.norm_map] using hw
    have hU : IsBiholomorphicOn U (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
        (Metric.ball 0 1) := by
      refine isBiholomorphicOn_congr (f := ⇑U) (f' := ⇑U.toContinuousLinearEquiv)
        (fun _ _ ↦ rfl) ?_
      simpa only [himg] using U.toContinuousLinearEquiv.isBiholomorphicOn (Metric.ball 0 1)
    exact isBiholomorphicOn_congr h_eq (hU.comp (isBiholomorphicOn_unitBallMobius ha))

/-- **Unit Ball Automorphism Classification (LFM form)**: a map `γ` on `EuclideanSpace ℂ (Fin n)`
is a biholomorphic automorphism of `Metric.ball 0 1` if and only if on `Metric.ball 0 1` it agrees
with `(ofLinearIsometryEquiv U).comp (unitBallMobiusLFM a)` for some unitary `U` and center
`a ∈ Metric.ball 0 1`. -/
theorem unitBall_automorphism_iff_lfm {n : ℕ}
    (γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
        (a : EuclideanSpace ℂ (Fin n)), a ∈ Metric.ball 0 1 ∧
        ∀ z ∈ Metric.ball 0 1,
          γ z = ((LinearFractionalMap.ofLinearIsometryEquiv U).comp
            (unitBallMobiusLFM a)).apply z := by
  rw [unitBall_automorphism_iff]
  refine exists_congr fun U ↦ exists_congr fun a ↦ and_congr_right fun ha ↦
    forall₂_congr fun z hz ↦ ?_
  have hz_dom : z ∈ (unitBallMobiusLFM a).domain :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_domain_unitBallMobiusLFM a ha) hz
  have himg_dom :
      (unitBallMobiusLFM a).apply z ∈ (LinearFractionalMap.ofLinearIsometryEquiv U).domain := by
    rw [LinearFractionalMap.ofLinearIsometryEquiv_domain]
    exact Set.mem_univ _
  rw [(LinearFractionalMap.apply_comp hz_dom himg_dom).2,
    LinearFractionalMap.ofLinearIsometryEquiv_apply, unitBallMobiusLFM_apply_eq_unitBallMobius a ha]

/-- Every biholomorphic automorphism of `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` is realized
by an invertible `LinearFractionalMap n` whose domain contains `Metric.closedBall 0 1` and which
maps `Metric.ball 0 1` bijectively onto itself, and conversely. -/
theorem unitBall_automorphism_exists_lfm_iff {n : ℕ}
    (γ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ φ : LinearFractionalMap n, IsUnit φ.matrix ∧ Metric.closedBall 0 1 ⊆ φ.domain ∧
        Set.BijOn φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball 0 1, γ z = φ.apply z := by
  constructor
  · intro hγ
    obtain ⟨U, a, ha, h_eq⟩ := (unitBall_automorphism_iff_lfm γ).mp hγ
    let φ : LinearFractionalMap n :=
      (LinearFractionalMap.ofLinearIsometryEquiv U).comp (unitBallMobiusLFM a)
    refine ⟨φ, ?_, ?_, ?_, h_eq⟩
    · rw [LinearFractionalMap.matrix_comp]
      exact (LinearFractionalMap.isUnit_matrix_ofLinearIsometryEquiv U).mul
        (isUnit_unitBallMobiusLFM_matrix a ha)
    · intro z hz
      have hz_dom : z ∈ (unitBallMobiusLFM a).domain :=
        closedBall_subset_domain_unitBallMobiusLFM a ha hz
      have himg_dom :
          (unitBallMobiusLFM a).apply z ∈
            (LinearFractionalMap.ofLinearIsometryEquiv U).domain := by
        rw [LinearFractionalMap.ofLinearIsometryEquiv_domain]
        exact Set.mem_univ _
      exact (LinearFractionalMap.apply_comp hz_dom himg_dom).1
    · exact (isBiholomorphicOn_iff.mp hγ).2.1.congr h_eq
  · rintro ⟨φ, hφ_unit, hφ_dom, hφ_bij, h_eq⟩
    have hball_dom : Metric.ball 0 1 ⊆ φ.domain := Metric.ball_subset_closedBall.trans hφ_dom
    have hinv_dom : Metric.ball 0 1 ⊆ φ.inv.domain := fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hφ_bij.surjOn hw
      exact (LinearFractionalMap.apply_inv_left hφ_unit (hball_dom hz)).1
    have hinv_maps : Set.MapsTo φ.inv.apply (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hφ_bij.surjOn hw
      rwa [(LinearFractionalMap.apply_inv_left hφ_unit (hball_dom hz)).2]
    have hleft : Set.LeftInvOn φ.inv.apply φ.apply (Metric.ball 0 1) := fun z hz ↦
      (LinearFractionalMap.apply_inv_left hφ_unit (hball_dom hz)).2
    have hright : Set.RightInvOn φ.inv.apply φ.apply (Metric.ball 0 1) := fun w hw ↦
      (LinearFractionalMap.apply_inv_right hφ_unit (hinv_dom hw)).2
    exact isBiholomorphicOn_congr h_eq
      (IsBiholomorphicOn.of_inv ((differentiableOn_domain_lfm φ).mono hball_dom)
        ((differentiableOn_domain_lfm φ.inv).mono hinv_dom) hφ_bij.mapsTo hinv_maps hleft hright)

end UnitBallAutomorphisms

section DiscAutomorphisms

/-- Classical Möbius involution $z \mapsto \frac{\alpha - z}{1 - \overline{\alpha} z}$ on `ℂ`. -/
def unitDiscMobius (α z : ℂ) : ℂ := (α - z) / (1 - starRingEnd ℂ α * z)

/-- Unfolding equation for `unitDiscMobius`. -/
theorem unitDiscMobius_def (α z : ℂ) :
    unitDiscMobius α z = (α - z) / (1 - starRingEnd ℂ α * z) := rfl

@[simp]
theorem unitDiscMobius_apply_zero (α : ℂ) : unitDiscMobius α 0 = α := by
  simp [unitDiscMobius_def]

@[simp]
theorem unitDiscMobius_apply_self (α : ℂ) : unitDiscMobius α α = 0 := by
  simp [unitDiscMobius_def]

/-- `unitDiscMobius α` agrees identically with `unitBallMobius α` on `ℂ`. -/
theorem unitDiscMobius_eq_unitBallMobius (α z : ℂ) :
    unitDiscMobius α z = unitBallMobius α z := by
  by_cases hα : α = 0
  · subst hα
    simp [unitDiscMobius_def, unitBallMobius_zero_left]
  · rw [unitDiscMobius_def, unitBallMobius_of_ne_zero hα]
    have hα2 : (‖α‖ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hα)).ne'
    have hinner : inner ℂ α z = starRingEnd ℂ α * z := by
      rw [RCLike.inner_apply', mul_comm]
    have hconj : starRingEnd ℂ α * α = (‖α‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hproj : (inner ℂ α z / (‖α‖ ^ 2 : ℂ)) • α = z := by
      rw [hinner, smul_eq_mul, div_mul_eq_mul_div,
        show starRingEnd ℂ α * z * α = z * (starRingEnd ℂ α * α) by ring, hconj,
        mul_div_cancel_right₀ _ hα2]
    rw [hproj, sub_self, smul_zero, sub_zero, hinner, smul_eq_mul, inv_mul_eq_div]

/-- **Unit Disc Automorphism Classification**: a map `γ : ℂ → ℂ` is a biholomorphic automorphism
of `Metric.ball (0 : ℂ) 1` if and only if on `Metric.ball 0 1` it has the form
$z \mapsto e^{i\theta} \frac{\alpha - z}{1 - \overline{\alpha} z}$ for some `α ∈ Metric.ball 0 1`
and `θ : ℝ`. -/
theorem unitDisc_automorphism_iff (γ : ℂ → ℂ) :
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ (α : ℂ) (θ : ℝ), α ∈ Metric.ball 0 1 ∧
        ∀ z ∈ Metric.ball 0 1,
          γ z = Complex.exp ((θ : ℂ) * Complex.I) * ((α - z) / (1 - starRingEnd ℂ α * z)) := by
  constructor
  · intro hγ
    obtain ⟨α, hα, U, -, h_eq⟩ := PaperLib.Complex.unitBallAut_factorization hγ
    have hu_norm : ‖U 1‖ = 1 := by rw [U.norm_map, norm_one]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (U 1)).mp hu_norm
    refine ⟨α, θ, hα, fun z hz ↦ ?_⟩
    rw [h_eq z hz, ← unitDiscMobius_eq_unitBallMobius, unitDiscMobius_def, hθ]
    calc
      U ((α - z) / (1 - starRingEnd ℂ α * z)) =
          U (((α - z) / (1 - starRingEnd ℂ α * z)) • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = ((α - z) / (1 - starRingEnd ℂ α * z)) • U 1 := U.map_smul _ _
      _ = U 1 * ((α - z) / (1 - starRingEnd ℂ α * z)) := by rw [smul_eq_mul, mul_comm]
  · rintro ⟨α, θ, hα, h_eq⟩
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    let U : ℂ ≃ₗᵢ[ℂ] ℂ :=
      { toLinearEquiv :=
          { toFun := fun w ↦ u * w
            invFun := fun w ↦ u⁻¹ * w
            left_inv := fun w ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
            right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            map_add' := fun w₁ w₂ ↦ mul_add u w₁ w₂
            map_smul' := fun c w ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring }
        norm_map' := fun w ↦ by change ‖u * w‖ = ‖w‖; rw [norm_mul, hu_norm, one_mul] }
    have himg : U.toContinuousLinearEquiv '' Metric.ball (0 : ℂ) 1 = Metric.ball 0 1 := by
      ext w
      refine ⟨?_, fun hw ↦ ⟨U.symm w, ?_, U.apply_symm_apply w⟩⟩
      · rintro ⟨z, hz, rfl⟩
        simpa only [mem_ball_zero_iff, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, U.norm_map] using hz
      · simpa only [mem_ball_zero_iff, U.symm.norm_map] using hw
    have hU : IsBiholomorphicOn U (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) := by
      refine isBiholomorphicOn_congr (f := ⇑U) (f' := ⇑U.toContinuousLinearEquiv)
        (fun _ _ ↦ rfl) ?_
      simpa only [himg] using U.toContinuousLinearEquiv.isBiholomorphicOn (Metric.ball 0 1)
    have h_eq' : Set.EqOn γ (U ∘ unitBallMobius α) (Metric.ball 0 1) := fun z hz ↦ by
      rw [h_eq z hz, Function.comp_apply, ← unitDiscMobius_eq_unitBallMobius, unitDiscMobius_def]
      rfl
    exact isBiholomorphicOn_congr h_eq' (hU.comp (isBiholomorphicOn_unitBallMobius hα))

end DiscAutomorphisms

section PolydiscAutomorphisms

/-- Every continuous `ℂ`-linear equivalence `L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)` preserving the
sup-norm everywhere is a phased coordinate permutation: there exist `σ : Equiv.Perm (Fin n)` and
unit-modulus weights `u : Fin n → ℂ` (`∀ i, ‖u i‖ = 1`) such that `L z i = u i * z (σ i)` for
all `z` and `i`. -/
theorem pi_linearIsometryEquiv_norm_eq_monomial {n : ℕ}
    (L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (hnorm : ∀ v, ‖L v‖ = ‖v‖) :
    ∃ (σ : Equiv.Perm (Fin n)) (u : Fin n → ℂ),
      (∀ i, ‖u i‖ = 1) ∧ ∀ z i, L z i = u i * z (σ i) := by
  classical
  let A : Fin n → Fin n → ℂ := fun i j ↦ L (Pi.single j 1) i
  have hLz : ∀ z i, L z i = ∑ j, A i j * z j := by
    intro z i
    have hz : z = ∑ j, z j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    simp [A, Finset.sum_apply, mul_comm]
  have hrow_l1 : ∀ i, ∑ j, ‖A i j‖ ≤ 1 := by
    intro i
    let z : Fin n → ℂ := fun j ↦
      if A i j = 0 then 0 else starRingEnd ℂ (A i j) / (‖A i j‖ : ℂ)
    have hz_le : ‖z‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      dsimp only [z]
      split_ifs with h0
      · simp
      · have hpos : (0 : ℝ) < ‖A i j‖ := norm_pos_iff.mpr h0
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          div_self hpos.ne']
    have hAz : ∀ j, A i j * z j = (‖A i j‖ : ℂ) := by
      intro j
      dsimp only [z]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < ‖A i j‖ := norm_pos_iff.mpr h0
        rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    have hLzi : L z i = ((∑ j, ‖A i j‖ : ℝ) : ℂ) := by
      rw [hLz]
      simp_rw [hAz]
      push_cast
      rfl
    have hle := (norm_le_pi_norm (L z) i).trans ((hnorm z).le.trans hz_le)
    rwa [hLzi, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle
  have hcol_att : ∀ j, ∃ i, ‖A i j‖ = 1 := by
    intro j
    have : Nonempty (Fin n) := ⟨j⟩
    let ej : Fin n → ℂ := Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ)
    have hsingle : ‖ej‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_) ?_
      · by_cases hk : k = j <;> simp [ej, hk]
      · have hle := norm_le_pi_norm ej j
        simpa [ej] using hle
    have h1 : ‖L (Pi.single j 1)‖ = 1 := (hnorm _).trans hsingle
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (L (Pi.single j 1))).1
    exact ⟨i, hi.trans h1⟩
  let τ : Fin n → Fin n := fun j ↦ Classical.choose (hcol_att j)
  have hτ : ∀ j, ‖A (τ j) j‖ = 1 := fun j ↦ Classical.choose_spec (hcol_att j)
  have hτ_inj : Function.Injective τ := by
    intro j₁ j₂ hjeq
    by_contra hne
    have hsum2 : 2 ≤ ∑ k, ‖A (τ j₁) k‖ := by
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun k _ _ ↦ norm_nonneg (A (τ j₁) k)
      rw [Finset.sum_pair hne, hτ j₁] at hle
      have h2 : ‖A (τ j₁) j₂‖ = 1 := by rw [hjeq, hτ j₂]
      linarith
    linarith [hrow_l1 (τ j₁)]
  have hτ_bij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective τ hτ_bij
  let σ : Equiv.Perm (Fin n) := e.symm
  refine ⟨σ, fun i ↦ A i (σ i), fun i ↦ ?_, fun z i ↦ ?_⟩
  · have hi_eq : τ (σ i) = i := e.apply_symm_apply i
    simpa only [hi_eq] using hτ (σ i)
  · rw [hLz]
    refine Finset.sum_eq_single (σ i) (fun k _ hk ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
    have hpair : ‖A i (σ i)‖ + ‖A i k‖ ≤ ∑ m, ‖A i m‖ := by
      have hsub : ({σ i, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ norm_nonneg (A i m)
      rwa [Finset.sum_pair hk.symm] at hle
    have hi_eq : τ (σ i) = i := e.apply_symm_apply i
    have h1 : ‖A i (σ i)‖ = 1 := by simpa only [hi_eq] using hτ (σ i)
    have hAk0 : A i k = 0 := norm_le_zero_iff.mp (by linarith [hrow_l1 i])
    simp [hAk0]

/-- **Polydisc Automorphism Classification (Rudin)**: a map `γ : (Fin n → ℂ) → (Fin n → ℂ)` is a
biholomorphic automorphism of the unit polydisc `Metric.ball (0 : Fin n → ℂ) 1` if and only if
on `Metric.ball 0 1` it acts as a permutation `σ` of coordinates composed with coordinatewise
disc automorphisms $z_{\sigma(i)} \mapsto e^{i\theta_i} \frac{\alpha_i - z_{\sigma(i)}}
{1 - \overline{\alpha_i} z_{\sigma(i)}}$ with $\|\alpha_i\| < 1$. -/
theorem polydisc_automorphism_iff {n : ℕ} (γ : (Fin n → ℂ) → (Fin n → ℂ)) :
    IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) (θ : Fin n → ℝ),
        (∀ i, ‖α i‖ < 1) ∧ ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ i,
          γ z i = Complex.exp ((θ i : ℂ) * Complex.I) *
            ((α i - z (σ i)) / (1 - starRingEnd ℂ (α i) * z (σ i))) := by
  constructor
  · intro hγ
    obtain ⟨γinv, hγinv_bih, hleft, hright⟩ := hγ.exists_symm
    have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hγinv_bij := (isBiholomorphicOn_iff.mp hγinv_bih).2.1
    let a : Fin n → ℂ := γinv 0
    have ha : a ∈ Metric.ball (0 : Fin n → ℂ) 1 := hγinv_bij.mapsTo h0
    have hna : -a ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
      simpa only [mem_ball_zero_iff, norm_neg] using ha
    let e₀ : PartialBiholomorphism (Fin n → ℂ) (Fin n → ℂ) :=
      PartialBiholomorphism.mkOfOpen γ γinv (Metric.ball 0 1) (Metric.ball 0 1)
        Metric.isOpen_ball Metric.isOpen_ball (isBiholomorphicOn_iff.mp hγ).2.1.mapsTo
        hγinv_bij.mapsTo hleft hright
        (isBiholomorphicOn_iff.mp hγ).1 (isBiholomorphicOn_iff.mp hγinv_bih).1
    let φ := polydiscMoebiusPartialBiholomorphism (-a) hna
    let e := φ.trans e₀
    have h_match : φ.target = e₀.source := by simp [φ, e₀]
    have he_src : e.source = Metric.ball (0 : Fin n → ℂ) 1 := by
      dsimp only [e]
      rw [PartialBiholomorphism.trans_source_of_eq φ e₀ h_match]
      simp [φ]
    have he_tgt : e.target = Metric.ball (0 : Fin n → ℂ) 1 := by
      dsimp only [e]
      rw [PartialBiholomorphism.trans_target_of_eq φ e₀ h_match]
      simp [e₀]
    have he0 : e 0 = 0 := by
      dsimp only [e]
      rw [PartialBiholomorphism.trans_apply, polydiscMoebiusPartialBiholomorphism_apply,
        polydiscMoebius_zero, neg_neg, PartialBiholomorphism.mkOfOpen_apply]
      exact hright h0
    have hconn : IsConnected (Metric.ball (0 : Fin n → ℂ) 1) :=
      ⟨⟨0, h0⟩, (convex_ball (0 : Fin n → ℂ) 1).isPreconnected⟩
    have hcirc : IsCircular (Metric.ball (0 : Fin n → ℂ) 1) :=
      isCircular_iff.mpr fun _ hw _ hc ↦ by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_smul, hc, one_mul]
    obtain ⟨hlin, hL_bij⟩ := cartan_linearity_of_finiteDimensional e Metric.isBounded_ball hconn
      hcirc hcirc h0 he_src he_tgt he0
    let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := e.fderivEquiv (he_src.symm ▸ h0)
    have hL_norm : ∀ v : Fin n → ℂ, ‖L v‖ = ‖v‖ := norm_eq_of_bijOn_ball L hL_bij
    obtain ⟨σ, u, hu_norm, hu_eq⟩ := pi_linearIsometryEquiv_norm_eq_monomial L hL_norm
    have hθ_ex : ∀ i, ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = -u i := fun i ↦
      (Complex.norm_eq_one_iff (-u i)).mp (by simpa only [norm_neg] using hu_norm i)
    let θ : Fin n → ℝ := fun i ↦ Classical.choose (hθ_ex i)
    have hθ : ∀ i, Complex.exp ((θ i : ℂ) * Complex.I) = -u i := fun i ↦
      Classical.choose_spec (hθ_ex i)
    refine ⟨σ, fun i ↦ a (σ i), θ, fun i ↦ ?_, fun z hz i ↦ ?_⟩
    · exact (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp ha) (σ i)
    · let w : Fin n → ℂ := polydiscMoebius a z
      have hw_mem : w ∈ Metric.ball (0 : Fin n → ℂ) 1 := mapsTo_polydiscMoebius_ball ha hz
      have hew_lin : e w = L w := by
        simpa only [L, PartialBiholomorphism.fderivEquiv_apply] using hlin w hw_mem
      have hew_eq : e w = γ z := by
        dsimp only [e, w]
        rw [PartialBiholomorphism.trans_apply, polydiscMoebiusPartialBiholomorphism_apply,
          polydiscMoebius_neg_apply ha hz, PartialBiholomorphism.mkOfOpen_apply]
      rw [← hew_eq, hew_lin, hu_eq, hθ]
      simp only [w, polydiscMoebius_apply]
      ring
  · rintro ⟨σ, α, θ, hα, h_eq⟩
    let a : Fin n → ℂ := fun j ↦ α (σ.symm j)
    have ha : a ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro j
      exact hα (σ.symm j)
    let u : Fin n → ℂ := fun i ↦ -Complex.exp ((θ i : ℂ) * Complex.I)
    have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
      simp only [u, norm_neg, Complex.norm_exp_ofReal_mul_I]
    have hu_ne : ∀ i, u i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hu_norm i]; exact one_ne_zero)
    let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w i ↦ u i * w (σ i)
        invFun := fun y j ↦ (u (σ.symm j))⁻¹ * y (σ.symm j)
        left_inv := fun w ↦ by
          ext j
          dsimp only
          rw [← mul_assoc, inv_mul_cancel₀ (hu_ne (σ.symm j)), one_mul, σ.apply_symm_apply]
        right_inv := fun y ↦ by
          ext i
          dsimp only
          rw [σ.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ (hu_ne i), one_mul]
        map_add' := fun w₁ w₂ ↦ by ext i; simp [mul_add]
        map_smul' := fun c w ↦ by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have himg : L '' Metric.ball (0 : Fin n → ℂ) 1 = Metric.ball (0 : Fin n → ℂ) 1 := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨L.symm y, ?_, L.apply_symm_apply y⟩⟩
      · rintro ⟨w, hw, rfl⟩
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hw ⊢
        intro i
        change ‖u i * w (σ i)‖ < 1
        rw [norm_mul, hu_norm i, one_mul]
        exact hw (σ i)
      · rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hy ⊢
        intro j
        change ‖(u (σ.symm j))⁻¹ * y (σ.symm j)‖ < 1
        rw [norm_mul, norm_inv, hu_norm (σ.symm j), inv_one, one_mul]
        exact hy (σ.symm j)
    have hL_bih : IsBiholomorphicOn L (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball 0 1) := by
      simpa only [himg] using L.isBiholomorphicOn (Metric.ball 0 1)
    have hmob_bih : IsBiholomorphicOn (polydiscMoebius a)
        (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball 0 1) := by
      have h_pb : IsBiholomorphicOn (polydiscMoebiusPartialBiholomorphism a ha)
          (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball 0 1) := by
        simpa only [polydiscMoebiusPartialBiholomorphism_source,
          polydiscMoebiusPartialBiholomorphism_target] using
          (polydiscMoebiusPartialBiholomorphism a ha).toIsBiholomorphicOn
      exact isBiholomorphicOn_congr
        (fun z _ ↦ (polydiscMoebiusPartialBiholomorphism_apply a ha z).symm) h_pb
    have h_eq' : Set.EqOn γ (L ∘ polydiscMoebius a) (Metric.ball (0 : Fin n → ℂ) 1) := by
      intro z hz
      ext i
      rw [h_eq z hz i, Function.comp_apply]
      change Complex.exp ((θ i : ℂ) * Complex.I) *
          ((α i - z (σ i)) / (1 - starRingEnd ℂ (α i) * z (σ i))) =
        u i * polydiscMoebius a z (σ i)
      rw [polydiscMoebius_apply]
      dsimp only [u, a]
      rw [σ.symm_apply_apply]
      ring
    exact isBiholomorphicOn_congr h_eq' (hL_bih.comp hmob_bih)

end PolydiscAutomorphisms

section PoincareTheorem

/-- **Poincaré's Ball-vs.-Polydisc Theorem**: the open Euclidean unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the open unit polydisc
`Metric.ball (0 : Fin n → ℂ) 1` are biholomorphically equivalent if and only if `n ≤ 1`. -/
theorem euclideanBall_biholomorphicEquiv_polydisc_iff {n : ℕ} :
    IsBiholomorphicEquiv
        (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
        (Metric.ball (0 : Fin n → ℂ) 1) ↔ n ≤ 1 :=
  isBiholomorphicEquiv_euclidean_ball_pi_ball_iff

end PoincareTheorem

section NonVacuityWitness

/-- Nonzero center $(1/2, 0) \in \mathbb{B}^2$ for the concrete `unitBallMobiusLFM` witness. -/
def exampleMobiusCenter : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]

/-- Membership of `exampleMobiusCenter` in the open unit ball of `ℂ^2`. -/
theorem exampleMobiusCenter_mem_ball :
    exampleMobiusCenter ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [exampleMobiusCenter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_zero, zero_pow two_ne_zero, add_zero, one_div, norm_inv,
    Complex.norm_ofNat]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-identity two-dimensional Rudin Möbius automorphism realized as a `LinearFractionalMap 2`. -/
def exampleMobiusLFM : LinearFractionalMap 2 :=
  unitBallMobiusLFM exampleMobiusCenter

/-- Unfolding equation for `exampleMobiusLFM`. -/
theorem exampleMobiusLFM_def :
    exampleMobiusLFM = unitBallMobiusLFM exampleMobiusCenter := rfl

/-- `exampleMobiusLFM.apply` is distinct from the identity map on `ℂ^2`. -/
theorem exampleMobiusLFM_ne_id : exampleMobiusLFM.apply ≠ id := by
  intro h
  have h0 : exampleMobiusLFM.apply 0 = 0 := congr_fun h 0
  rw [exampleMobiusLFM_def, unitBallMobiusLFM_apply_zero] at h0
  have hfst : exampleMobiusCenter 0 = 0 := congr_fun (congrArg WithLp.ofLp h0) 0
  simp only [exampleMobiusCenter, Matrix.cons_val_zero, one_div] at hfst
  norm_num at hfst

/-- `exampleMobiusLFM.apply` is a genuine biholomorphic automorphism of
`Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`. -/
theorem isBiholomorphicOn_exampleMobiusLFM :
    IsBiholomorphicOn exampleMobiusLFM.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  rw [exampleMobiusLFM_def]
  exact isBiholomorphicOn_congr
    (fun z _ ↦ unitBallMobiusLFM_apply_eq_unitBallMobius
      exampleMobiusCenter exampleMobiusCenter_mem_ball z)
    (isBiholomorphicOn_unitBallMobius exampleMobiusCenter_mem_ball)

end NonVacuityWitness

end

end Papers.arxiv_2310_00787
