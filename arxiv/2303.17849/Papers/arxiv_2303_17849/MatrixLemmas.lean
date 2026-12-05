module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Miura, Toshiki Shibahara, Masanobu
   Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida, "On R\'{e}nyi Differential Privacy in
   Statistics-Based Synthetic Data Generation", arXiv:2303.17849 (v1),
   https://arxiv.org/abs/2303.17849v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2303_17849.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Matrix Positivity, Spectral Bounds, and Nonnegativity of RDP Bounds

This module proves the Harville positive-definite symmetric matrix lemmas, inverse quadratic-form
spectral upper bounds, real-exponent Bernoulli inequalities, and nonnegativity/positivity of the
unbounded RDP bounds $\varepsilon_{\alpha 1}$, $\varepsilon_{\alpha 2}$, and $\varepsilon_\alpha$
from `arXiv:2303.17849v1`, under standard Lean axioms.

## Main declarations

- **Harville symmetric positive-definite lemmas**: `posDef_transpose_mul_mul`,
  `posDef_mul_of_isHermitian`, `posDef_mul_mul_of_isHermitian`, `posDef_invAlphaComb_iff`.
- **Quadratic-form and inverse spectral bounds**: `dotProduct_ge_sigma_of_inSigmaClass`,
  `dotProduct_inv_le_of_posDef_bound`.
- **Real-exponent Bernoulli inequalities**: `one_add_mul_le_rpow`,
  `one_sub_mul_le_rpow_one_sub`.
- **Nonnegativity and positivity of RDP bounds**: `epsAlpha1_pos`, `epsAlpha1_nonneg`,
  `epsAlpha2_pos`, `epsAlpha2_nonneg`, `epsUnbounded_pos`, `epsUnbounded_nonneg`.

## Source correspondence

Citing `main.tex` (`arXiv:2303.17849v1`):

- Lemma `\label{lem:a}` (`main.tex:283-286`): `posDef_mul_of_isHermitian`.
- Lemma `\label{lem:b}` (`main.tex:287-290`): `posDef_transpose_mul_mul`.
- Proposition `\label{prop:matrices}` (`main.tex:292-306`): `posDef_mul_mul_of_isHermitian`.
- Lemma `\label{lem:private-pos}` & Lemma `\label{lem:private-l1-max}` helper steps
  (`main.tex:448`, `main.tex:483-496`): `posDef_invAlphaComb_iff`,
  `dotProduct_ge_sigma_of_inSigmaClass`, `dotProduct_inv_le_of_posDef_bound`.
- Theorem `\label{thm:main-private}` (`main.tex:328-347`): `epsAlpha1_nonneg`,
  `epsAlpha2_nonneg`, `epsUnbounded_nonneg` (with strict positivity `epsAlpha1_pos`,
  `epsAlpha2_pos`, `epsUnbounded_pos` under `UnboundedCond`).

## Formalization Notes

None in this matrix and auxiliary bounds module.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2303_17849

/-! ### Harville Positive-Definite Symmetric Matrix Lemmas -/

section MatrixPositivity

/-- Congruence of a real positive-definite matrix by an invertible matrix $S$ preserves
positive definiteness: if $A$ is positive definite and $S$ is a unit, then $S^\top A S$ is
positive definite. -/
theorem posDef_transpose_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} (hA : A.PosDef) (hS : IsUnit S) :
    (Sᵀ * A * S).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS)

/-- Product of two positive-definite real matrices whose product is symmetric (Hermitian) is
positive definite. -/
theorem posDef_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (A * B).IsHermitian) :
    (A * B).PosDef := by
  classical
  rw [hAB.posDef_iff_eigenvalues_pos]
  intro i
  let R : Matrix ι ι ℝ := CFC.sqrt B
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq]
  have hR_det_ne : R.det ≠ 0 := fun h0 ↦ by
    have hpos := hB.det_pos
    rw [← hR_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR_det_ne)
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hRAR : (R * A * R).PosDef := by
    simpa only [hR_tr] using posDef_transpose_mul_mul hA hR_unit
  have hcomm : B * A = A * B := by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hBs : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    have hABs : (A * B)ᵀ = A * B := Matrix.isHermitian_iff_isSymm.mp hAB
    calc B * A = Bᵀ * Aᵀ := by rw [hBs, hAs]
      _ = (A * B)ᵀ := (Matrix.transpose_mul A B).symm
      _ = A * B := hABs
  let v : ι → ℝ := (hAB.eigenvectorBasis i).ofLp
  let w : ι → ℝ := R⁻¹ *ᵥ v
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hn : ‖hAB.eigenvectorBasis i‖ = 1 := hAB.eigenvectorBasis.norm_eq_one i
    have hzero : hAB.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hv0
    rw [hzero, norm_zero] at hn
    exact zero_ne_one hn
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    apply hv_ne
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (R * R⁻¹) *ᵥ v := by rw [hRRinv]
      _ = R *ᵥ w := by simp only [w, Matrix.mulVec_mulVec]
      _ = R *ᵥ 0 := by rw [hw0]
      _ = 0 := Matrix.mulVec_zero R
  have heig : (R * A * R) *ᵥ w = hAB.eigenvalues i • w := by
    calc (R * A * R) *ᵥ (R⁻¹ *ᵥ v)
        = R *ᵥ (A *ᵥ ((R * R⁻¹) *ᵥ v)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (R⁻¹ * R * R) *ᵥ (A *ᵥ v) := by
            rw [hRRinv, Matrix.one_mulVec, hRinvR, Matrix.one_mul]
      _ = R⁻¹ *ᵥ ((B * A) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR_sq]
      _ = R⁻¹ *ᵥ ((A * B) *ᵥ v) := by rw [hcomm]
      _ = R⁻¹ *ᵥ (hAB.eigenvalues i • v) := by rw [hAB.mulVec_eigenvectorBasis i]
      _ = hAB.eigenvalues i • w := Matrix.mulVec_smul R⁻¹ (hAB.eigenvalues i) v
  have hpos_quad : 0 < w ⬝ᵥ ((R * A * R) *ᵥ w) := by
    simpa only [star_trivial] using hRAR.dotProduct_mulVec_pos hw_ne
  rw [heig, dotProduct_smul, smul_eq_mul] at hpos_quad
  have hww : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hw_ne
  exact pos_of_mul_pos_left hpos_quad hww.le

/-- Triple product of positive-definite real symmetric matrices is positive definite whenever the
product $A B C$ is Hermitian (symmetric). -/
theorem posDef_mul_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hABC : (A * B * C).IsHermitian) :
    (A * B * C).PosDef := by
  classical
  let S : Matrix ι ι ℝ := CFC.sqrt C
  have hS_sq : S * S = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hS_tr : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq]
  have hS_det_ne : S.det ≠ 0 := fun h0 ↦ by
    have hpos := hC.det_pos
    rw [← hS_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hS_unit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det_ne)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hSinv_unit : IsUnit S⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hS_unit
  have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_tr]
  have hM₁ : (S⁻¹ * A * S⁻¹).PosDef := by
    simpa only [hSinv_tr] using posDef_transpose_mul_mul hA hSinv_unit
  have hM₂ : (S * B * S).PosDef := by
    simpa only [hS_tr] using posDef_transpose_mul_mul hB hS_unit
  have hprod_eq : (S⁻¹ * A * S⁻¹) * (S * B * S) = S⁻¹ * (A * B * C) * S⁻¹ := by
    calc (S⁻¹ * A * S⁻¹) * (S * B * S)
        = S⁻¹ * A * (S⁻¹ * S) * B * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * A * B * (S * (S * S⁻¹)) := by
            rw [hSinvS, Matrix.mul_one, hSSinv, Matrix.mul_one]
      _ = S⁻¹ * (A * B * (S * S)) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (A * B * C) * S⁻¹ := by rw [hS_sq]
  have hprod_herm : ((S⁻¹ * A * S⁻¹) * (S * B * S)).IsHermitian := by
    rw [hprod_eq]
    have hconj : (S⁻¹)ᴴ * (A * B * C) * S⁻¹ = S⁻¹ * (A * B * C) * S⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_tr]
    rw [← hconj]
    exact Matrix.isHermitian_conjTranspose_mul_mul S⁻¹ hABC
  have hconj_pos : (S⁻¹ * (A * B * C) * S⁻¹).PosDef := by
    rw [← hprod_eq]
    exact posDef_mul_of_isHermitian hM₁ hM₂ hprod_herm
  have hrec : Sᵀ * (S⁻¹ * (A * B * C) * S⁻¹) * S = A * B * C := by
    rw [hS_tr]
    calc S * (S⁻¹ * (A * B * C) * S⁻¹) * S
        = (S * S⁻¹) * (A * B * C) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = A * B * C := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
  rw [← hrec]
  exact posDef_transpose_mul_mul hconj_pos hS_unit

private lemma real_smul_isHermitian {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Positive-definiteness equivalence between $T_\alpha = \alpha \Sigma_1^{-1} + (1 - \alpha)
\Sigma_2^{-1}$ and $\Sigma_\alpha = (1 - \alpha) \Sigma_1 + \alpha \Sigma_2$ for real
positive-definite $\Sigma_1, \Sigma_2$. -/
theorem posDef_invAlphaComb_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (α : ℝ) :
    (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef ↔ ((1 - α) • S₁ + α • S₂).PosDef := by
  have h1 : S₁ * S₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₁ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit)
  have h1' : S₁⁻¹ * S₁ = 1 :=
    Matrix.nonsing_inv_mul S₁ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit)
  have h2 : S₂⁻¹ * S₂ = 1 :=
    Matrix.nonsing_inv_mul S₂ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit)
  have h2' : S₂ * S₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₂ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit)
  have heq₁ : S₁ * (α • S₁⁻¹ + (1 - α) • S₂⁻¹) * S₂ = (1 - α) • S₁ + α • S₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc S₁ S₂⁻¹ S₂, h2, Matrix.mul_one, h1, Matrix.one_mul, add_comm]
  have heq₂ : S₁⁻¹ * ((1 - α) • S₁ + α • S₂) * S₂⁻¹ = α • S₁⁻¹ + (1 - α) • S₂⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc S₁⁻¹ S₂ S₂⁻¹, h2', Matrix.mul_one, h1', Matrix.one_mul, add_comm]
  have hHermS : ((1 - α) • S₁ + α • S₂).IsHermitian :=
    (real_smul_isHermitian hS₁.isHermitian (1 - α)).add
      (real_smul_isHermitian hS₂.isHermitian α)
  have hHermM : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).IsHermitian :=
    (real_smul_isHermitian hS₁.inv.isHermitian α).add
      (real_smul_isHermitian hS₂.inv.isHermitian (1 - α))
  refine ⟨fun hT ↦ ?_, fun hS ↦ ?_⟩
  · rw [← heq₁]
    exact posDef_mul_mul_of_isHermitian hS₁ hT hS₂ (by rwa [heq₁])
  · rw [← heq₂]
    exact posDef_mul_mul_of_isHermitian hS₁.inv hS hS₂.inv (by rwa [heq₂])

end MatrixPositivity

/-! ### Quadratic-Form and Inverse Spectral Bounds -/

section SpectralBounds

/-- Scaling `InSigmaClass` to arbitrary vectors: $\sigma \|z\|^2 \le z^\top \Sigma_D z$ for all
$z \in \mathbb{R}^d$. -/
theorem dotProduct_ge_sigma_of_inSigmaClass {d n : ℕ} {σ : ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D)
    (z : EuclideanSpace ℝ (Fin d)) :
    σ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    let u : EuclideanSpace ℝ (Fin d) := (‖z‖⁻¹) • z
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hz0
    have hquad := hD.norm_eq_one_le hu
    have hscale : u.ofLp ⬝ᵥ (sampleCov D *ᵥ u.ofLp) =
        (‖z‖ ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp)) := by
      have hu_of : u.ofLp = (‖z‖⁻¹) • z.ofLp := rfl
      rw [hu_of, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hscale] at hquad
    have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hzn
    calc σ * ‖z‖ ^ 2 ≤ ((‖z‖ ^ 2)⁻¹ * (z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp))) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hquad hpos.le
      _ = z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) := by field_simp

/-- Inverse quadratic-form upper bound: if $A$ is positive definite and $c \|w\|^2 \le w^\top A w$
for all $w$ with $c > 0$, then $z^\top A^{-1} z \le \|z\|^2 / c$. -/
theorem dotProduct_inv_le_of_posDef_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (A *ᵥ w.ofLp))
    (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (A⁻¹ *ᵥ z.ofLp) ≤ ‖z‖ ^ 2 / c := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A⁻¹ *ᵥ z.ofLp)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAw : A *ᵥ w.ofLp = z.ofLp := by
    change A *ᵥ (A⁻¹ *ᵥ z.ofLp) = z.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  have hinner : z.ofLp ⬝ᵥ w.ofLp = ⟪z, w⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hquad_eq : z.ofLp ⬝ᵥ (A⁻¹ *ᵥ z.ofLp) = w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := by
    change z.ofLp ⬝ᵥ w.ofLp = w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)
    rw [hAw, dotProduct_comm]
  have hcs : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ ‖z‖ * ‖w‖ := by
    rw [← hquad_eq]
    change z.ofLp ⬝ᵥ w.ofLp ≤ ‖z‖ * ‖w‖
    rw [hinner]
    exact real_inner_le_norm z w
  have hw_bound : c * ‖w‖ ^ 2 ≤ ‖z‖ * ‖w‖ := (hbound w).trans hcs
  by_cases hw0 : ‖w‖ = 0
  · rw [hquad_eq]
    calc w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ ‖z‖ * ‖w‖ := hcs
      _ = 0 := by rw [hw0, mul_zero]
      _ ≤ ‖z‖ ^ 2 / c := by positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hnorm_w : ‖w‖ ≤ ‖z‖ / c := by
      rw [le_div_iff₀ hc]
      nlinarith
    rw [hquad_eq]
    calc w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ ‖z‖ * ‖w‖ := hcs
      _ ≤ ‖z‖ * (‖z‖ / c) := mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg z)
      _ = ‖z‖ ^ 2 / c := by ring

end SpectralBounds

/-! ### Bernoulli Inequalities and Nonnegativity of RDP Bounds -/

section BernoulliAndNonnegativity

/-- Real-exponent Bernoulli inequality: for $\alpha \ge 1$ and $u \ge -1$,
$1 + \alpha u \le (1 + u)^\alpha$. -/
theorem one_add_mul_le_rpow {α u : ℝ} (hα : 1 ≤ α) (hu : -1 ≤ u) :
    1 + α * u ≤ (1 + u) ^ α := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hu_nn : 0 ≤ 1 + u := by linarith
  have hw₁ : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
  have hw₂ : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα)
  have hw : α⁻¹ + (1 - α⁻¹) = 1 := by ring
  have hp₁ : 0 ≤ (1 + u) ^ α := Real.rpow_nonneg hu_nn α
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ zero_le_one hw
  have hr₁ : ((1 + u) ^ α) ^ α⁻¹ = 1 + u := by
    rw [← Real.rpow_mul hu_nn, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]
  rw [hr₁, Real.one_rpow, mul_one, mul_one] at hgm
  have hmul : α * (1 + u) ≤ α * (α⁻¹ * (1 + u) ^ α + (1 - α⁻¹)) :=
    mul_le_mul_of_nonneg_left hgm hα_pos.le
  have hsimpl : α * (α⁻¹ * (1 + u) ^ α + (1 - α⁻¹)) = (1 + u) ^ α + (α - 1) := by
    field_simp
  linarith

/-- Real-exponent Bernoulli inequality for subtractions: for $\alpha \ge 1$ and $a \le 1$,
$1 - \alpha a \le (1 - a)^\alpha$. -/
theorem one_sub_mul_le_rpow_one_sub {α a : ℝ} (hα : 1 ≤ α) (ha : a ≤ 1) :
    1 - α * a ≤ (1 - a) ^ α := by
  simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_rpow hα (by linarith : -1 ≤ -a)

private lemma log_min_one_nonpos {q : ℝ} (hq : 0 < q) : Real.log (min 1 q) ≤ 0 := by
  rw [← Real.log_one]
  exact Real.log_le_log (lt_min zero_lt_one hq) (min_le_left 1 q)

/-- Strict positivity $\varepsilon_{\alpha 1}(d, \sigma, \alpha, n) > 0$ under `UnboundedCond`. -/
theorem epsAlpha1_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < epsAlpha1 d σ α n := by
  rw [epsAlpha1_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr h.pos_d
  have hτ_pos : 0 < tauParam d σ := h.tau_pos
  have hα_gt : 1 < α := h.one_lt_alpha
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα_gt
  have hden1 : 0 < (n : ℝ) + 1 - α := h.add_one_sub_alpha_pos
  have h1 : 0 < α / 2 * (tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α))) := by positivity
  have hbern : 1 - α / ((n : ℝ) + 1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ α := by
    have hsub : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp; ring
    have ha : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn1_pos]
      linarith
    have hb := one_sub_mul_le_rpow_one_sub hα_gt.le ha
    rw [hsub] at hb
    have hrew : α / ((n : ℝ) + 1) = α * (1 / ((n : ℝ) + 1)) := by ring
    rw [hrew]
    exact hb
  have hlog_le : Real.log (1 - α / ((n : ℝ) + 1)) ≤ α * Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
    have hlhs_pos : 0 < 1 - α / ((n : ℝ) + 1) := h.one_sub_alpha_div_pos
    have hbase_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) := by positivity
    calc Real.log (1 - α / ((n : ℝ) + 1))
        ≤ Real.log (((n : ℝ) / ((n : ℝ) + 1)) ^ α) := Real.log_le_log hlhs_pos hbern
      _ = α * Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by rw [Real.log_rpow hbase_pos]
  have h2 : 0 ≤ α * (d : ℝ) / (2 * (α - 1)) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) -
      (d : ℝ) / (2 * (α - 1)) * Real.log (1 - α / ((n : ℝ) + 1)) := by
    have hrew : α * (d : ℝ) / (2 * (α - 1)) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) -
        (d : ℝ) / (2 * (α - 1)) * Real.log (1 - α / ((n : ℝ) + 1)) =
        (d : ℝ) / (2 * (α - 1)) *
          (α * Real.log ((n : ℝ) / ((n : ℝ) + 1)) - Real.log (1 - α / ((n : ℝ) + 1))) := by
      ring
    rw [hrew]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog_le)
  have hq_pos : 0 < (1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
      (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α := by
    have hnum : 0 < 1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α))) := by
      positivity
    have hbase : 0 < 1 + tauParam d σ / ((n : ℝ) + 1) := by positivity
    exact div_pos hnum (Real.rpow_pos_of_pos hbase α)
  have h3 : 0 ≤ -(1 / (2 * (α - 1)) * Real.log (min 1
      ((1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α))) := by
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_min_one_nonpos hq_pos)
  dsimp only
  linarith

/-- Nonnegativity $\varepsilon_{\alpha 1}(d, \sigma, \alpha, n) \ge 0$ under `UnboundedCond`. -/
theorem epsAlpha1_nonneg {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 ≤ epsAlpha1 d σ α n :=
  (epsAlpha1_pos h).le

/-- Strict positivity $\varepsilon_{\alpha 2}(d, \sigma, \alpha, n) > 0$ under `UnboundedCond`. -/
theorem epsAlpha2_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < epsAlpha2 d σ α n := by
  rw [epsAlpha2_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr h.pos_d
  have hτ_pos : 0 < tauParam d σ := h.tau_pos
  have hα_gt : 1 < α := h.one_lt_alpha
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα_gt
  have hden2 : 0 < (n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ := h.denom2_pos
  have h1 : 0 < α / 2 * (tauParam d σ /
      ((n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ)) := by positivity
  have hbern : 1 + α / (n : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ α := by
    have hadd : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
      field_simp
    have hge : (-1 : ℝ) ≤ 1 / (n : ℝ) := by
      have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hb := one_add_mul_le_rpow hα_gt.le hge
    rw [hadd] at hb
    have hrew : α / (n : ℝ) = α * (1 / (n : ℝ)) := by ring
    rw [hrew]
    exact hb
  have hlog_le : Real.log (1 + α / (n : ℝ)) ≤ α * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    have hlhs_pos : 0 < 1 + α / (n : ℝ) := by positivity
    have hbase_pos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    calc Real.log (1 + α / (n : ℝ))
        ≤ Real.log ((((n : ℝ) + 1) / (n : ℝ)) ^ α) := Real.log_le_log hlhs_pos hbern
      _ = α * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by rw [Real.log_rpow hbase_pos]
  have h2 : 0 ≤ α * (d : ℝ) / (2 * (α - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
      (d : ℝ) / (2 * (α - 1)) * Real.log (1 + α / (n : ℝ)) := by
    have hrew : α * (d : ℝ) / (2 * (α - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
        (d : ℝ) / (2 * (α - 1)) * Real.log (1 + α / (n : ℝ)) =
        (d : ℝ) / (2 * (α - 1)) *
          (α * Real.log (((n : ℝ) + 1) / (n : ℝ)) - Real.log (1 + α / (n : ℝ))) := by
      ring
    rw [hrew]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog_le)
  have hq_pos : 0 < (1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
      (1 - tauParam d σ / (n : ℝ)) ^ α :=
    div_pos h.one_sub_num2_pos (Real.rpow_pos_of_pos h.one_sub_tau_div_pos α)
  have h3 : 0 ≤ -(1 / (2 * (α - 1)) * Real.log (min 1
      ((1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
        (1 - tauParam d σ / (n : ℝ)) ^ α))) := by
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_min_one_nonpos hq_pos)
  dsimp only
  linarith

/-- Nonnegativity $\varepsilon_{\alpha 2}(d, \sigma, \alpha, n) \ge 0$ under `UnboundedCond`. -/
theorem epsAlpha2_nonneg {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 ≤ epsAlpha2 d σ α n :=
  (epsAlpha2_pos h).le

/-- Strict positivity $\varepsilon_\alpha(d, \sigma, \alpha, n) > 0$ under `UnboundedCond`. -/
theorem epsUnbounded_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < epsUnbounded d σ α n := by
  rw [epsUnbounded_def]
  exact lt_max_of_lt_left (epsAlpha1_pos h)

/-- Nonnegativity $\varepsilon_\alpha(d, \sigma, \alpha, n) \ge 0$ under `UnboundedCond`. -/
theorem epsUnbounded_nonneg {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 ≤ epsUnbounded d σ α n :=
  (epsUnbounded_pos h).le

end BernoulliAndNonnegativity

end Papers.arxiv_2303_17849
