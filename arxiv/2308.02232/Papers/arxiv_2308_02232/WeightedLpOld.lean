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

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Papers.arxiv_2308_02232.WeightedL2

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weighted Old-Convention Spaces $\ell^p_{\mathrm{old}}(\pi)$ and $L^p$ Markov Contractions

This module formalizes the weighted sequence spaces $\ell^p_{\mathrm{old}}(\pi)$ for
$1 \le p \le \infty$ from Section 2.1 (lines 400--422) of Xu and Zhu (*Error term in the
Cohen-Lenstra heuristic via random matrix approach*, `arXiv:2308.02232`), connecting them to
PaperLib's canonical `SequenceSpace.WeightedLp`, establishing the contraction bounds
`‖P‖_{\ell^1} ≤ 1`, `‖P‖_{\ell^\infty} ≤ 1`, and `‖P‖_{\ell^p} ≤ 1` for every reversible
Markov transition matrix `P`, and linking $\ell^2_{\mathrm{old}}(\pi)$ with `WeightedL2Old` and
`WeightedL2`.

## Main declarations

* `WeightedLpOld`: for `p : ℝ≥0∞`, the space `SequenceSpace.WeightedLp p (lpOldWeight π p) _ ℂ`
  with weight `π i ^ (1 / p.toReal)` (which equals `1` at `p = ⊤`), carrying
  `‖f‖ = (∑' i, ‖f i‖ ^ p.toReal * π i) ^ (1 / p.toReal)` for `0 < p < ⊤` and
  `‖f‖ = ⨆ i, ‖f i‖` for `p = ⊤`.
* `WeightedLpOld.norm_eq_tsum_rpow_mul`, `WeightedLpOld.norm_one_eq_tsum`,
  `WeightedLpOld.norm_top_eq_ciSup`: exact norm characterizations matching `Error_term.tex`
  lines 400--408.
* `WeightedLpOld.toWeightedL2OldEquiv`: linear isometric equivalence
  `WeightedLpOld 2 hπ ≃ₗᵢ[ℂ] WeightedL2Old hπ`.
* `markovOpOld`, `markovOpOld_apply`, `norm_markovOpOld_le_one`: the bounded Markov operator
  `f ↦ (i ↦ ∑' j, P i j * f j)` on `WeightedLpOld p hπ` for all `1 ≤ p ≤ ∞` with contraction
  bound `‖markovOpOld hπ hP hrev p‖ ≤ 1`.
* `markovOpOld_two_intertwine`: compatibility of `phiEquiv` with `markovOpOld` and `markovOp`.

## Source correspondence

* `Error_term.tex`, Section 2.1 (lines 400--422):
  `WeightedLpOld`, `markovOpOld`, `norm_markovOpOld_le_one`, `WeightedLpOld.toWeightedL2OldEquiv`,
  `markovOpOld_two_intertwine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open SequenceSpace
open scoped BigOperators ENNReal Topology

noncomputable section

section WeightsAndSpaces

/-- Weight function `i ↦ π(i)^(1 / p.toReal)` (which is identically `1` when `p = ⊤`), so that
`SequenceSpace.WeightedLp p (lpOldWeight π p) _ ℂ` carries the `ℓ^p_old(π)` norm. -/
@[expose]
def lpOldWeight {I : Type*} (π : I → ℝ) (p : ℝ≥0∞) (i : I) : ℝ :=
  π i ^ (1 / p.toReal)

theorem lpOldWeight_def {I : Type*} (π : I → ℝ) (p : ℝ≥0∞) (i : I) :
    lpOldWeight π p i = π i ^ (1 / p.toReal) := rfl

theorem lpOldWeight_pos {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i) (p : ℝ≥0∞) (i : I) :
    0 < lpOldWeight π p i :=
  Real.rpow_pos_of_pos (hπ i) _

@[simp]
theorem lpOldWeight_top {I : Type*} (π : I → ℝ) (i : I) : lpOldWeight π ⊤ i = 1 := by
  simp [lpOldWeight_def]

@[simp]
theorem lpOldWeight_one {I : Type*} (π : I → ℝ) (i : I) : lpOldWeight π 1 i = π i := by
  simp [lpOldWeight_def]

theorem lpOldWeight_two {I : Type*} (π : I → ℝ) (i : I) :
    lpOldWeight π 2 i = Real.sqrt (π i) := by
  rw [lpOldWeight_def, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

theorem lpOldWeight_rpow_toReal {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (i : I) :
    lpOldWeight π p i ^ p.toReal = π i := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [lpOldWeight_def, ← Real.rpow_mul (hπ i).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- The paper's weighted space $\ell^p_{\mathrm{old}}(\pi)$ of complex-valued sequences on `I`,
defined on top of `SequenceSpace.WeightedLp`. -/
abbrev WeightedLpOld {I : Type*} (p : ℝ≥0∞) {π : I → ℝ} (hπ : ∀ i, 0 < π i) : Type _ :=
  SequenceSpace.WeightedLp p (lpOldWeight π p) (lpOldWeight_pos hπ p) ℂ

namespace WeightedLpOld

section Norms

variable {I : Type*} {π : I → ℝ} {hπ : ∀ i, 0 < π i}

theorem summable_norm_rpow_mul {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (f : WeightedLpOld p hπ) :
    Summable fun i ↦ ‖f i‖ ^ p.toReal * π i := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hs := WeightedLp.summable_mul_norm_rpow hp_pos f
  refine hs.congr fun i ↦ ?_
  rw [Real.mul_rpow (lpOldWeight_pos hπ p i).le (norm_nonneg _),
    lpOldWeight_rpow_toReal hπ hp0 hp i, mul_comm]

theorem hasSum_norm_rpow_mul {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (f : WeightedLpOld p hπ) :
    HasSum (fun i ↦ ‖f i‖ ^ p.toReal * π i) (‖f‖ ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hs := WeightedLp.hasSum_mul_norm_rpow hp_pos f
  refine hs.congr_fun fun i ↦ ?_
  rw [Real.mul_rpow (lpOldWeight_pos hπ p i).le (norm_nonneg _),
    lpOldWeight_rpow_toReal hπ hp0 hp i, mul_comm]

theorem norm_eq_tsum_rpow_mul {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (f : WeightedLpOld p hπ) :
    ‖f‖ = (∑' i, ‖f i‖ ^ p.toReal * π i) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [WeightedLp.norm_eq_tsum_rpow_mul hp_pos f]
  congr 1
  exact tsum_congr fun i ↦ by
    rw [Real.mul_rpow (lpOldWeight_pos hπ p i).le (norm_nonneg _),
      lpOldWeight_rpow_toReal hπ hp0 hp i, mul_comm]

theorem norm_rpow_eq_tsum_rpow_mul {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (f : WeightedLpOld p hπ) :
    ‖f‖ ^ p.toReal = ∑' i, ‖f i‖ ^ p.toReal * π i :=
  (hasSum_norm_rpow_mul hp0 hp f).tsum_eq.symm

theorem norm_one_eq_tsum (f : WeightedLpOld 1 hπ) : ‖f‖ = ∑' i, ‖f i‖ * π i := by
  rw [WeightedLp.norm_eq_tsum_mul_norm_one]
  exact tsum_congr fun i ↦ by rw [lpOldWeight_one, mul_comm]

theorem norm_top_eq_ciSup (f : WeightedLpOld ⊤ hπ) : ‖f‖ = ⨆ i, ‖f i‖ := by
  rw [WeightedLp.norm_eq_ciSup_mul]
  exact congrArg iSup (funext fun i ↦ by rw [lpOldWeight_top, one_mul])

theorem norm_apply_le_norm_top (f : WeightedLpOld ⊤ hπ) (i : I) : ‖f i‖ ≤ ‖f‖ := by
  have h := WeightedLp.norm_mul_apply_le_norm (p := ⊤) ENNReal.top_ne_zero f i
  rwa [lpOldWeight_top, one_mul] at h

/-- Construct `f : WeightedLpOld p hπ` (`0 < p < ⊤`) from a sequence satisfying
`Summable fun i ↦ ‖f i‖ ^ p.toReal * π i`. -/
def ofSummableRpowMul {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (f : I → ℂ)
    (hf : Summable fun i ↦ ‖f i‖ ^ p.toReal * π i) : WeightedLpOld p hπ :=
  WeightedLp.ofSummableRpow f (ENNReal.toReal_pos hp0 hp)
    (hf.congr fun i ↦ by
      rw [Real.mul_rpow (lpOldWeight_pos hπ p i).le (norm_nonneg _),
        lpOldWeight_rpow_toReal hπ hp0 hp i, mul_comm])

@[simp]
theorem ofSummableRpowMul_apply {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (f : I → ℂ)
    (hf : Summable fun i ↦ ‖f i‖ ^ p.toReal * π i) (i : I) :
    ofSummableRpowMul (hπ := hπ) hp0 hp f hf i = f i :=
  WeightedLp.ofSummableRpow_apply f (ENNReal.toReal_pos hp0 hp) _ i

/-- Construct `f : WeightedLpOld ⊤ hπ` from a uniform pointwise norm bound `∀ i, ‖f i‖ ≤ C`. -/
def ofForallNormLe (f : I → ℂ) {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) : WeightedLpOld ⊤ hπ :=
  WeightedLp.ofForallMulLe (hw := lpOldWeight_pos hπ ⊤) f (C := C) fun i ↦ by
    rw [lpOldWeight_top, one_mul]; exact hC i

@[simp]
theorem ofForallNormLe_apply (f : I → ℂ) {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) (i : I) :
    ofForallNormLe (hπ := hπ) f hC i = f i :=
  WeightedLp.ofForallMulLe_apply (hw := lpOldWeight_pos hπ ⊤) f
    (fun i ↦ by rw [lpOldWeight_top, one_mul]; exact hC i) i

end Norms

section IsometricEquivTwo

variable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)

private lemma memℓp_two_sqrt_of_weightedLpOld (f : WeightedLpOld 2 hπ) :
    Memℓp (fun i ↦ (Real.sqrt (π i) : ℂ) * f i) 2 := by
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofNat]
  refine (WeightedLpOld.summable_norm_rpow_mul two_ne_zero ENNReal.ofNat_ne_top f).congr
    fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hπ i).le, mul_comm]

private lemma summable_norm_sq_mul_of_weightedL2Old (g : WeightedL2Old hπ) :
    Summable fun i ↦ ‖g i‖ ^ (2 : ℝ≥0∞).toReal * π i := by
  have hs := WeightedL2.summable_norm_sq_div ((phiEquiv hπ).symm g)
  refine hs.congr fun i ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, phiEquiv_symm_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hπ i).le, mul_pow, sq, mul_assoc,
    mul_div_cancel_left₀ _ (hπ i).ne', mul_comm]

private def toWeightedL2OldFun (f : WeightedLpOld 2 hπ) : WeightedL2Old hπ :=
  ⟨⟨fun i ↦ (Real.sqrt (π i) : ℂ) * f i, memℓp_two_sqrt_of_weightedLpOld hπ f⟩⟩

private lemma toWeightedL2OldFun_apply (f : WeightedLpOld 2 hπ) (i : I) :
    toWeightedL2OldFun hπ f i = f i := by
  have hsq_ne : (Real.sqrt (π i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ i)).ne'
  change ((Real.sqrt (π i) : ℂ) * f i) / (Real.sqrt (π i) : ℂ) = f i
  exact mul_div_cancel_left₀ _ hsq_ne

/-- Canonical linear isometric equivalence between `WeightedLpOld 2 hπ` and `WeightedL2Old hπ`. -/
def toWeightedL2OldEquiv : WeightedLpOld 2 hπ ≃ₗᵢ[ℂ] WeightedL2Old hπ where
  toFun := toWeightedL2OldFun hπ
  invFun g := WeightedLpOld.ofSummableRpowMul two_ne_zero ENNReal.ofNat_ne_top (⇑g)
    (summable_norm_sq_mul_of_weightedL2Old hπ g)
  map_add' f₁ f₂ := by
    apply WeightedL2Old.ext_apply; intro i
    rw [toWeightedL2OldFun_apply, WeightedL2Old.add_apply, toWeightedL2OldFun_apply,
      toWeightedL2OldFun_apply, WeightedLp.add_apply]
  map_smul' c f := by
    apply WeightedL2Old.ext_apply; intro i
    rw [toWeightedL2OldFun_apply, RingHom.id_apply, WeightedL2Old.smul_apply,
      toWeightedL2OldFun_apply, WeightedLp.smul_apply, smul_eq_mul]
  left_inv f := by
    apply WeightedLp.ext; intro i
    rw [WeightedLpOld.ofSummableRpowMul_apply, toWeightedL2OldFun_apply]
  right_inv g := by
    apply WeightedL2Old.ext_apply; intro i
    rw [toWeightedL2OldFun_apply, WeightedLpOld.ofSummableRpowMul_apply]
  norm_map' f := by
    have hsq : ‖toWeightedL2OldFun hπ f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [WeightedL2Old.norm_sq_eq_tsum,
        show ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ≥0∞).toReal by simp,
        WeightedLpOld.norm_rpow_eq_tsum_rpow_mul two_ne_zero ENNReal.ofNat_ne_top f]
      refine tsum_congr fun i ↦ ?_
      rw [toWeightedL2OldFun_apply, ENNReal.toReal_ofNat, Real.rpow_two]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

@[simp]
theorem toWeightedL2OldEquiv_apply (f : WeightedLpOld 2 hπ) (i : I) :
    toWeightedL2OldEquiv hπ f i = f i :=
  toWeightedL2OldFun_apply hπ f i

@[simp]
theorem toWeightedL2OldEquiv_symm_apply (g : WeightedL2Old hπ) (i : I) :
    (toWeightedL2OldEquiv hπ).symm g i = g i :=
  WeightedLpOld.ofSummableRpowMul_apply two_ne_zero ENNReal.ofNat_ne_top (⇑g)
    (summable_norm_sq_mul_of_weightedL2Old hπ g) i

end IsometricEquivTwo

end WeightedLpOld

end WeightsAndSpaces

section MarkovAction

private lemma tsum_comm_real' {I : Type*} {F : I → I → ℝ}
    (hF : Summable fun q : I × I ↦ F q.1 q.2) :
    ∑' j, ∑' i, F i j = ∑' i, ∑' j, F i j :=
  hF.tsum_comm' (fun i ↦ hF.prod_factor i) (fun j ↦ hF.prod_symm.prod_factor j)

private lemma norm_mul_tsum_le_top {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (f : WeightedLpOld ⊤ hπ) (i : I) :
    Summable (fun j ↦ (P i j : ℂ) * f j) ∧
      ‖∑' j, (P i j : ℂ) * f j‖ ≤ ‖f‖ := by
  have hbnd : ∀ j, ‖(P i j : ℂ) * f j‖ ≤ P i j * ‖f‖ := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.nonneg i j)]
    exact mul_le_mul_of_nonneg_left (WeightedLpOld.norm_apply_le_norm_top f j) (hP.nonneg i j)
  have hs_dom : Summable fun j ↦ P i j * ‖f‖ := (hP.row_summable i).mul_right ‖f‖
  have hs : Summable fun j ↦ (P i j : ℂ) * f j := Summable.of_norm_bounded hs_dom hbnd
  refine ⟨hs, ?_⟩
  calc
    ‖∑' j, (P i j : ℂ) * f j‖ ≤ ∑' j, ‖(P i j : ℂ) * f j‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' j, P i j * ‖f‖ := hs.norm.tsum_le_tsum hbnd hs_dom
    _ = ‖f‖ := by rw [tsum_mul_right, hP.row_tsum i, one_mul]

private lemma jensen_finite_p_bound {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (f : WeightedLpOld p hπ) :
    (∀ i, Summable fun j ↦ (P i j : ℂ) * f j) ∧
      Summable (fun i ↦ ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal * π i) ∧
      ∑' i, ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal * π i ≤ ‖f‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real_one : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real_one
  have hf_sum : Summable fun j ↦ ‖f j‖ ^ p.toReal * π j :=
    WeightedLpOld.summable_norm_rpow_mul hp0 hp_top f
  have hker : ∀ j, HasSum (fun i ↦ π i * P i j / π j) 1 := fun j ↦ by
    have hfun : (fun i ↦ π i * P i j / π j) = P j := funext fun i ↦ by
      rw [hrev i j, mul_div_cancel_left₀ _ (hπ j).ne']
    rw [hfun]; exact hP.row_hasSum j
  have hprod : Summable fun q : I × I ↦ P q.1 q.2 * ‖f q.2‖ ^ p.toReal * π q.1 := by
    have hprod' : Summable fun q : I × I ↦ P q.2 q.1 * ‖f q.1‖ ^ p.toReal * π q.2 := by
      refine (summable_prod_of_nonneg fun q ↦
        mul_nonneg (mul_nonneg (hP.nonneg q.2 q.1) (Real.rpow_nonneg (norm_nonneg _) _))
          (hπ q.2).le).2 ⟨fun j ↦ ?_, ?_⟩
      · refine ((hker j).summable.mul_left (‖f j‖ ^ p.toReal * π j)).congr fun i ↦ ?_
        field_simp [(hπ j).ne']
      · have hcol : (fun j ↦ ∑' i, P i j * ‖f j‖ ^ p.toReal * π i) =
            fun j ↦ ‖f j‖ ^ p.toReal * π j := funext fun j ↦ by
          simp_rw [show ∀ i, P i j * ‖f j‖ ^ p.toReal * π i =
              (‖f j‖ ^ p.toReal * π j) * (π i * P i j / π j) from fun i ↦ by
                field_simp [(hπ j).ne'], tsum_mul_left, (hker j).tsum_eq, mul_one]
        rw [hcol]; exact hf_sum
    exact hprod'.prod_symm
  have hrow_rpow : ∀ i, Summable fun j ↦ P i j * ‖f j‖ ^ p.toReal := fun i ↦
    ((hprod.prod_factor i).mul_right (π i)⁻¹).congr fun j ↦ by
      rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (hπ i).ne', mul_one]
  have hrow_lin : ∀ i, Summable fun j ↦ P i j * ‖f j‖ := fun i ↦ by
    have h1 : ∀ j, P i j * ‖f j‖ ≤ P i j * 1 + P i j * ‖f j‖ ^ p.toReal := fun j ↦ by
      rcases le_or_gt ‖f j‖ 1 with hle | hgt
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hle (hP.nonneg i j))
          (mul_nonneg (hP.nonneg i j) (Real.rpow_nonneg (norm_nonneg _) _))
      · have hpow : ‖f j‖ ≤ ‖f j‖ ^ p.toReal := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hp_real_one
        exact le_add_of_nonneg_of_le (mul_nonneg (hP.nonneg i j) zero_le_one)
          (mul_le_mul_of_nonneg_left hpow (hP.nonneg i j))
    exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hP.nonneg i j) (norm_nonneg _)) h1
      (((hP.row_summable i).mul_right 1).add (hrow_rpow i))
  have hs_complex : ∀ i, Summable fun j ↦ (P i j : ℂ) * f j := fun i ↦
    Summable.of_norm_bounded (hrow_lin i) fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.nonneg i j)]
  have hjensen : ∀ i, ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal ≤
      ∑' j, P i j * ‖f j‖ ^ p.toReal := fun i ↦ by
    have hnorm : ‖∑' j, (P i j : ℂ) * f j‖ ≤ ∑' j, P i j * ‖f j‖ := by
      refine (norm_tsum_le_tsum_norm (hs_complex i).norm).trans_eq (tsum_congr fun j ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.nonneg i j)]
    have h1 : ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal ≤ (∑' j, P i j * ‖f j‖) ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le
    have h2 : (∑' j, P i j * ‖f j‖) ^ p.toReal ≤ ∑' j, P i j * ‖f j‖ ^ p.toReal := by
      rcases eq_or_lt_of_le hp_real_one with h_eq1 | h_gt1
      · simp [← h_eq1]
      · let q : ℝ := p.toReal / (p.toReal - 1)
        have hq0 : 0 < q := div_pos hp_pos (sub_pos.mpr h_gt1)
        have hpq : p.toReal.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨h_gt1, by
          dsimp [q]; field_simp [hp_pos.ne', (sub_pos.mpr h_gt1).ne']; ring⟩
        have hinv_sum : 1 / p.toReal + 1 / q = 1 := by
          simpa only [one_div] using hpq.inv_add_inv_eq_one
        have hf_part : ∀ j, P i j * ‖f j‖ =
            (P i j ^ (1 / p.toReal) * ‖f j‖) * P i j ^ (1 / q) := fun j ↦ by
          rw [mul_assoc, mul_comm ‖f j‖, ← mul_assoc,
            ← Real.rpow_add' (hP.nonneg i j) (by linarith), hinv_sum, Real.rpow_one]
        have hsA : Summable fun j ↦ (P i j ^ (1 / p.toReal) * ‖f j‖) ^ p.toReal := by
          refine (hrow_rpow i).congr fun j ↦ ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (hP.nonneg i j) _) (norm_nonneg _),
            ← Real.rpow_mul (hP.nonneg i j), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hsB : Summable fun j ↦ (P i j ^ (1 / q)) ^ q := by
          refine (hP.row_summable i).congr fun j ↦ ?_
          rw [← Real.rpow_mul (hP.nonneg i j), one_div_mul_cancel hq0.ne', Real.rpow_one]
        have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
          (fun j ↦ mul_nonneg (Real.rpow_nonneg (hP.nonneg i j) _) (norm_nonneg _))
          (fun j ↦ Real.rpow_nonneg (hP.nonneg i j) _) hsA hsB
        have hinner_le := hholder.2
        have hA_eq : ∑' j, (P i j ^ (1 / p.toReal) * ‖f j‖) ^ p.toReal =
            ∑' j, P i j * ‖f j‖ ^ p.toReal := tsum_congr fun j ↦ by
          rw [Real.mul_rpow (Real.rpow_nonneg (hP.nonneg i j) _) (norm_nonneg _),
            ← Real.rpow_mul (hP.nonneg i j), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hB_eq : ∑' j, (P i j ^ (1 / q)) ^ q = 1 := by
          rw [tsum_congr fun j ↦ by
            rw [← Real.rpow_mul (hP.nonneg i j), one_div_mul_cancel hq0.ne', Real.rpow_one],
            hP.row_tsum i]
        rw [hA_eq, hB_eq, Real.one_rpow, mul_one, ← tsum_congr hf_part] at hinner_le
        have hpow_le := Real.rpow_le_rpow (tsum_nonneg fun j ↦ mul_nonneg (hP.nonneg i j)
          (norm_nonneg _)) hinner_le hp_pos.le
        rwa [← Real.rpow_mul (tsum_nonneg fun j ↦ mul_nonneg (hP.nonneg i j)
          (Real.rpow_nonneg (norm_nonneg _) _)),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow_le
    exact h1.trans h2
  have hs_dom : Summable fun i ↦ ∑' j, P i j * ‖f j‖ ^ p.toReal * π i := hprod.prod
  have hs_lhs : Summable fun i ↦ ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal * π i := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hπ i).le) (fun i ↦ ?_) hs_dom
    exact (mul_le_mul_of_nonneg_right (hjensen i) (hπ i).le).trans_eq
      ((hrow_rpow i).tsum_mul_right (π i)).symm
  refine ⟨hs_complex, hs_lhs, ?_⟩
  calc
    ∑' i, ‖∑' j, (P i j : ℂ) * f j‖ ^ p.toReal * π i
      ≤ ∑' i, ∑' j, P i j * ‖f j‖ ^ p.toReal * π i := by
        refine hs_lhs.tsum_le_tsum (fun i ↦ ?_) hs_dom
        exact (mul_le_mul_of_nonneg_right (hjensen i) (hπ i).le).trans_eq
          ((hrow_rpow i).tsum_mul_right (π i)).symm
    _ = ∑' j, ∑' i, P i j * ‖f j‖ ^ p.toReal * π i := (tsum_comm_real' hprod).symm
    _ = ∑' j, ‖f j‖ ^ p.toReal * π j := tsum_congr fun j ↦ by
        simp_rw [show ∀ i, P i j * ‖f j‖ ^ p.toReal * π i =
          (‖f j‖ ^ p.toReal * π j) * (π i * P i j / π j) from fun i ↦ by
            field_simp [(hπ j).ne'], tsum_mul_left, (hker j).tsum_eq, mul_one]
    _ = ‖f‖ ^ p.toReal := (WeightedLpOld.norm_rpow_eq_tsum_rpow_mul hp0 hp_top f).symm

/-- Summability of the old-space Markov sum `∑' j, P i j * f j` for any `1 ≤ p ≤ ∞`. -/
theorem markovOpOld_summable {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : WeightedLpOld p hπ) (i : I) :
    Summable fun j ↦ (P i j : ℂ) * f j := by
  by_cases hp_top : p = ⊤
  · subst hp_top; exact (norm_mul_tsum_le_top hπ hP f i).1
  · exact (jensen_finite_p_bound hπ hP hrev hp.out hp_top f).1 i

private def markovOpOldFun {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : WeightedLpOld p hπ) : WeightedLpOld p hπ :=
  if hp_top : p = ⊤ then
    hp_top ▸ WeightedLpOld.ofForallNormLe (fun i ↦ ∑' j, (P i j : ℂ) * (hp_top ▸ f) j)
      fun i ↦ (norm_mul_tsum_le_top hπ hP (hp_top ▸ f) i).2
  else
    WeightedLpOld.ofSummableRpowMul (zero_lt_one.trans_le hp.out).ne' hp_top
      (fun i ↦ ∑' j, (P i j : ℂ) * f j)
      (jensen_finite_p_bound hπ hP hrev hp.out hp_top f).2.1

private lemma markovOpOldFun_apply {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : WeightedLpOld p hπ) (i : I) :
    markovOpOldFun hπ hP hrev p f i = ∑' j, (P i j : ℂ) * f j := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [markovOpOldFun]
  · simp [markovOpOldFun, hp_top]

/-- The bounded Markov operator `P` acting on $\ell^p_{\mathrm{old}}(\pi)$ (`1 ≤ p ≤ ∞`) via
`(P • f)(i) = ∑' j, P(i, j) * f(j)` (`Error_term.tex` lines 405--408). -/
def markovOpOld {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    WeightedLpOld p hπ →L[ℂ] WeightedLpOld p hπ :=
  LinearMap.mkContinuous
    { toFun := markovOpOldFun hπ hP hrev p
      map_add' := fun f g ↦ by
        apply WeightedLp.ext; intro i
        rw [WeightedLp.add_apply, markovOpOldFun_apply, markovOpOldFun_apply,
          markovOpOldFun_apply, ← (markovOpOld_summable hπ hP hrev p f i).tsum_add
            (markovOpOld_summable hπ hP hrev p g i)]
        exact tsum_congr fun j ↦ by rw [WeightedLp.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply WeightedLp.ext; intro i
        rw [WeightedLp.smul_apply, RingHom.id_apply, smul_eq_mul, markovOpOldFun_apply,
          markovOpOldFun_apply, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [WeightedLp.smul_apply, smul_eq_mul]; ring }
    1
    fun f ↦ by
      rw [one_mul]
      by_cases hp_top : p = ⊤
      · subst hp_top
        change ‖markovOpOldFun hπ hP hrev ⊤ f‖ ≤ ‖f‖
        refine WeightedLp.norm_le_of_forall_mul_le _ (norm_nonneg f) fun i ↦ ?_
        rw [lpOldWeight_top, one_mul, markovOpOldFun_apply]
        exact (norm_mul_tsum_le_top hπ hP f i).2
      · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        have hb := (jensen_finite_p_bound hπ hP hrev hp.out hp_top f).2.2
        have hnorm : ‖markovOpOldFun hπ hP hrev p f‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
          rw [WeightedLpOld.norm_rpow_eq_tsum_rpow_mul hp0 hp_top]
          refine hb.trans_eq' (tsum_congr fun i ↦ ?_)
          rw [markovOpOldFun_apply]
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).mp hnorm

@[simp]
theorem markovOpOld_apply {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : WeightedLpOld p hπ) (i : I) :
    markovOpOld hπ hP hrev p f i = ∑' j, (P i j : ℂ) * f j :=
  markovOpOldFun_apply hπ hP hrev p f i

/-- Contraction bound `‖P‖_{\ell^p_{\mathrm{old}}(\pi)} ≤ 1` for every `1 ≤ p ≤ ∞`
(`Error_term.tex` line 408: `‖P‖_{\ell^1} ≤ 1`, `‖P‖_{\ell^\infty} ≤ 1`, `‖P‖_{\ell^2} ≤ 1`). -/
theorem norm_markovOpOld_le_one {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : ‖markovOpOld hπ hP hrev p‖ ≤ 1 :=
  (LinearMap.mkContinuous_norm_le _ zero_le_one _ : ‖markovOpOld hπ hP hrev p‖ ≤ 1)

/-- For `p = 2`, the equivalence `phiEquiv ∘ toWeightedL2OldEquiv` intertwines `markovOp` on
`WeightedL2 hπ` with `markovOpOld` on `WeightedLpOld 2 hπ` (`Error_term.tex` lines 413--421). -/
theorem markovOpOld_two_intertwine {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    {P : I → I → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π) (μ : WeightedL2 hπ) :
    markovOpOld hπ hP hrev 2 ((WeightedLpOld.toWeightedL2OldEquiv hπ).symm (phiEquiv hπ μ)) =
      (WeightedLpOld.toWeightedL2OldEquiv hπ).symm (phiEquiv hπ (markovOp hπ hP hrev μ)) := by
  apply WeightedLp.ext; intro i
  rw [markovOpOld_apply hπ hP hrev, WeightedLpOld.toWeightedL2OldEquiv_symm_apply,
    phiEquiv_markovOp hπ hP hrev]
  exact tsum_congr fun j ↦ by rw [WeightedLpOld.toWeightedL2OldEquiv_symm_apply]

end MarkovAction

end
end Papers.arxiv_2308_02232
