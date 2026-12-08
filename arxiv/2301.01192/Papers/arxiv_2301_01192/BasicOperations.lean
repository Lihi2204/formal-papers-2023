module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lantian Liu, Xinxing Wu, Guanrong Chen,
   "Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and
   Applications to Multi-Criteria Decision Making", arXiv:2301.01192 (v1),
   https://arxiv.org/abs/2301.01192, DOI: https://doi.org/10.1109/TFUZZ.2023.3234589. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.StrictTriangularNorm
public import Papers.arxiv_2301_01192.Prerequisites.Logic.ManyValued.PictureFuzzy.Number
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Fold

import Mathlib.Algebra.BigOperators.Fin

/-!
# Crisp Bonferroni Mean and Basic Picture Fuzzy Number Operations

This module formalizes the crisp Bonferroni mean operator, triangular-norm preliminaries, and the
four basic picture fuzzy number (PFN) operational laws induced by a strict triangular norm,
together with their closure, algebraic identities, finite big operators, $n$-ary extensions, and
additive-generator representations. All results are proved under standard Lean axioms.

## Main declarations

- `crispBonferroniMean`, `crispBonferroniMean_nonneg`, `crispBonferroniMean_const`: crisp
  Bonferroni mean, nonnegativity, and constant idempotency.
- `isSNorm_iff_exists_dual_tNorm`, `strict_tNorm_iff_continuous_additiveGenerator`: t-conorm
  duality and continuous additive-generator characterization of strict t-norms.
- `pfnOplus`, `pfnOtimes`, `pfnSmul`, `pfnPow`: basic PFN operations ($\oplus_T$, $\otimes_T$,
  scalar multiplication, and power), coordinate / generator-independence lemmas, and closure
  (`pfnOplus_closed`, `pfnOtimes_closed`, `pfnSmul_closed`, `pfnPow_closed`).
- `pfnOplus_comm`, `pfnOtimes_comm`, `pfnOplus_assoc`, `pfnOtimes_assoc`, `pfnOplus_pfnSmul_add`,
  `pfnOtimes_pfnPow_add`, `pfnSmul_pfnOplus`, `pfnPow_pfnOtimes`, `pfnSmul_pfnSmul`,
  `pfnPow_pfnPow`: the ten algebraic laws, neutral elements, unit scaling, and complement duality.
- `pfnBigOplus`, `pfnBigOtimes`, `pfnBigOplus_fin_formula`, `pfnBigOtimes_fin_formula`,
  `pfnBigOplus_generator_formula`, `pfnBigOtimes_generator_formula`, `pfnBigOplus_fin_const`,
  `pfnBigOtimes_fin_const`, `pfnBigOplus_pfnSmul_const`: finite iterated PFN sums/products,
  $n$-ary formulas, additive-generator formulas, and constant-input reductions.

## Source correspondence

From `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`):

- Section 2: Definition 2.1 (L188–198), Proposition 2.1 (Eq. (2), L296–304), Lemma 2.1
  (L343–351).
- Section 3: Definition 3.1 (L357–390), Theorem 3.1 (L392–398), Theorem 3.2 (L400–422),
  Theorem 3.3 (Eqs. (3)–(4), L424–450), Remark 1 (Eqs. (5)–(6), L452–490).

## Formalization Notes

- Definition 2.1 leaves $n \ge 2$ and $p + q > 0$ implicit to avoid division by
  zero in $\frac{1}{n(n-1)}$ and $\frac{1}{p+q}$; `crispBonferroniMean_const` states both.
- Remark 1 writes $\bigoplus_{i=1}^n \alpha = n \cdot \alpha$ and
  $\bigotimes_{i=1}^n \alpha = \alpha^n$ with $n \ge 1$ implicit (matching $\lambda > 0$ in
  Definition 3.1).
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Crisp Bonferroni mean and triangular-norm preliminaries -/

/-- The crisp Bonferroni mean operator $\mathrm{B}^{p,q}(a_1, \dots, a_n)$ on real data, defined
by $\bigl[\frac{1}{n(n-1)} \sum_{i \ne j} a_i^p a_j^q\bigr]^{1/(p+q)}$. -/
noncomputable def crispBonferroniMean {n : ℕ} (p q : ℝ) (a : Fin n → ℝ) : ℝ :=
  (((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (a i) ^ p * (a j) ^ q) ^ ((1 : ℝ) / (p + q))

/-- Definitional unfolding of `crispBonferroniMean`. -/
lemma crispBonferroniMean_def {n : ℕ} :
    crispBonferroniMean (n := n) = fun p q a ↦
      (((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (a i) ^ p * (a j) ^ q) ^ ((1 : ℝ) / (p + q)) := by
  rfl

/-- Evaluation formula for `crispBonferroniMean`. -/
lemma crispBonferroniMean_apply {n : ℕ} (p q : ℝ) (a : Fin n → ℝ) :
    crispBonferroniMean p q a =
      (((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (a i) ^ p * (a j) ^ q) ^ ((1 : ℝ) / (p + q)) := by
  rfl

/-- The crisp Bonferroni mean of nonnegative inputs is nonnegative. -/
theorem crispBonferroniMean_nonneg {n : ℕ} (p q : ℝ) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ crispBonferroniMean p q a := by
  rw [crispBonferroniMean_apply]
  refine Real.rpow_nonneg (mul_nonneg ?_ ?_) _
  · refine div_nonneg zero_le_one ?_
    rcases n with _ | _ | k
    · norm_num
    · norm_num
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (ha i) p) (Real.rpow_nonneg (ha j) q)

/-- Idempotency of the crisp Bonferroni mean on constant nonnegative inputs when $n \ge 2$ and
$p + q > 0$. -/
theorem crispBonferroniMean_const {n : ℕ} (hn : 2 ≤ n) {p q c : ℝ}
    (hpq : 0 < p + q) (hc : 0 ≤ c) :
    crispBonferroniMean p q (fun _ : Fin n ↦ c) = c := by
  rw [crispBonferroniMean_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hsum : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c ^ p * c ^ q) =
      ((n : ℝ) * ((n : ℝ) - 1)) * (c ^ p * c ^ q) := by
    have hinner : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, c ^ p * c ^ q) = ((n : ℝ) - 1) * (c ^ p * c ^ q) := fun i ↦ by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        nsmul_eq_mul, hsub]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hdenom : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
  rw [hsum, ← mul_assoc, one_div_mul_cancel hdenom, one_mul]
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hp_or_q : p ≠ 0 ∨ q ≠ 0 := by by_contra h; push Not at h; linarith
    have hmul : (0 : ℝ) ^ p * (0 : ℝ) ^ q = 0 := by
      rcases hp_or_q with hp | hq
      · rw [Real.zero_rpow hp, zero_mul]
      · rw [Real.zero_rpow hq, mul_zero]
    rw [hmul, Real.zero_rpow (one_div_ne_zero hpq.ne')]
  · rw [← Real.rpow_add hc_pos, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hpq.ne',
      Real.rpow_one]

/-- Duality between triangular norms and triangular conorms: $S : [0, 1]^2 \to [0, 1]$ is a
t-conorm if and only if $S(x, y) = 1 - T(1 - x, 1 - y)$ for some t-norm $T$. -/
theorem isSNorm_iff_exists_dual_tNorm (S : unitInterval → unitInterval → unitInterval) :
    IsSNorm S ↔ ∃ T : TNorm, ∀ x y : unitInterval,
      (S x y : ℝ) = 1 - (T (unitInterval.symm x) (unitInterval.symm y) : ℝ) := by
  constructor
  · intro hS
    let S' : SNorm := SNorm.ofIsSNorm S hS
    refine ⟨S'.toTNorm, fun x y ↦ ?_⟩
    simp [S', SNorm.ofIsSNorm_apply]
  · rintro ⟨T, hT⟩
    have hdual : IsDualTSNorm T S := isDualTSNorm_iff_coe.mpr hT
    have hEq : S = ⇑T.toSNorm := funext fun x ↦ funext fun y ↦ by
      rw [isDualTSNorm_iff.mp hdual x y, T.toSNorm_apply]
    rw [hEq]; exact T.toSNorm.isSNorm

/-- Characterization of strict triangular norms by continuous additive generators with
$\tau(0) = \infty$. -/
theorem strict_tNorm_iff_continuous_additiveGenerator (T : TNorm) :
    T.IsStrict ↔ ∃ τ : unitInterval → ℝ≥0∞, Continuous τ ∧ τ 0 = ⊤ ∧ T.IsAdditiveGenerator τ :=
  TNorm.isStrict_iff_exists_continuous_additiveGenerator T

/-! ### Four basic picture fuzzy number operations -/

private lemma zero_μUnit : PFN.zero.μUnit = 0 := Subtype.ext (by simp [PFN.coe_μUnit])
private lemma zero_νUnit : PFN.zero.νUnit = 1 := Subtype.ext (by simp [PFN.coe_νUnit])
private lemma zero_ηAddνUnit : PFN.zero.ηAddνUnit = 1 := Subtype.ext (by simp [PFN.coe_ηAddνUnit])
private lemma one_μUnit : PFN.one.μUnit = 1 := Subtype.ext (by simp [PFN.coe_μUnit])
private lemma one_νUnit : PFN.one.νUnit = 0 := Subtype.ext (by simp [PFN.coe_νUnit])
private lemma one_ηAddμUnit : PFN.one.ηAddμUnit = 1 := Subtype.ext (by simp [PFN.coe_ηAddμUnit])
private lemma compl_μUnit (α : PFN) : α.compl.μUnit = α.νUnit :=
  Subtype.ext (by simp [PFN.coe_μUnit, PFN.coe_νUnit])
private lemma compl_νUnit (α : PFN) : α.compl.νUnit = α.μUnit :=
  Subtype.ext (by simp [PFN.coe_νUnit, PFN.coe_μUnit])
private lemma compl_ηAddνUnit (α : PFN) : α.compl.ηAddνUnit = α.ηAddμUnit :=
  Subtype.ext (by simp [PFN.coe_ηAddνUnit, PFN.coe_ηAddμUnit])
private lemma compl_ηAddμUnit (α : PFN) : α.compl.ηAddμUnit = α.ηAddνUnit :=
  Subtype.ext (by simp [PFN.coe_ηAddνUnit, PFN.coe_ηAddμUnit])

private lemma strictGenInv_mul_mono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (c : ℝ≥0∞) {x y : unitInterval} (hxy : x ≤ y) :
    strictGenInv hτ (c * τ x) ≤ strictGenInv hτ (c * τ y) :=
  (strictGenInv_strictAnti hτ).antitone (mul_le_mul_right (hτ.strictAnti.antitone hxy) c)

private lemma tNorm_eq_strictGenInv {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (x y : unitInterval) :
    T x y = strictGenInv hτ (τ x + τ y) := by
  rw [(TNorm.isAdditiveGenerator_iff.mp hg).2.2.2.2, ← strictGenInv_eq_unitPseudoInverse hτ]

private lemma toSNorm_eq_dualStrictGenInv {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (x y : unitInterval) :
    T.toSNorm x y = dualStrictGenInv hτ (dualStrictGen τ x + dualStrictGen τ y) := by
  rw [T.toSNorm_apply, dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def,
    tNorm_eq_strictGenInv hτ hg]

private noncomputable def canonGen {T : TNorm} (hT : T.IsStrict) : unitInterval → ℝ≥0∞ :=
  hT.exists_isStrictGenerator.choose

private lemma canonGen_isStrict {T : TNorm} (hT : T.IsStrict) :
    IsStrictGenerator (canonGen hT) := hT.exists_isStrictGenerator.choose_spec.1

private lemma canonGen_isAdditive {T : TNorm} (hT : T.IsStrict) :
    T.IsAdditiveGenerator (canonGen hT) := hT.exists_isStrictGenerator.choose_spec.2

/-- Interactional addition $\alpha_1 \oplus_T \alpha_2$ of two picture fuzzy numbers induced by a
triangular norm $T$ and its dual t-conorm $T^*$. -/
def pfnOplus (T : TNorm) (α₁ α₂ : PFN) : PFN where
  μ := (T.toSNorm α₁.μUnit α₂.μUnit : ℝ)
  η := (T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) - (T α₁.νUnit α₂.νUnit : ℝ)
  ν := (T α₁.νUnit α₂.νUnit : ℝ)
  μ_nonneg := (T.toSNorm α₁.μUnit α₂.μUnit).2.1
  η_nonneg := sub_nonneg.mpr (T.mono α₁.νUnit_le_ηAddνUnit α₂.νUnit_le_ηAddνUnit)
  ν_nonneg := (T α₁.νUnit α₂.νUnit).2.1
  sum_le_one := by
    have hS : (T.toSNorm α₁.μUnit α₂.μUnit : ℝ) = 1 - (T (σ α₁.μUnit) (σ α₂.μUnit) : ℝ) := by
      rw [T.toSNorm_apply, unitInterval.coe_symm_eq]
    have hle : (T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) ≤ (T (σ α₁.μUnit) (σ α₂.μUnit) : ℝ) :=
      T.mono α₁.ηAddνUnit_le_symm_μUnit α₂.ηAddνUnit_le_symm_μUnit
    linarith

/-- Positive membership degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_μ (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).μ = (T.toSNorm α₁.μUnit α₂.μUnit : ℝ) := by rfl

/-- Neutral membership degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_η (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).η =
      (T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) - (T α₁.νUnit α₂.νUnit : ℝ) := by rfl

/-- Negative membership degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_ν (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).ν = (T α₁.νUnit α₂.νUnit : ℝ) := by rfl

/-- Sum of neutral and negative membership degrees of `pfnOplus T α₁ α₂`. -/
lemma pfnOplus_η_add_ν (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).η + (pfnOplus T α₁ α₂).ν = (T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) := by simp

/-- Unit-interval positive degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_μUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).μUnit = T.toSNorm α₁.μUnit α₂.μUnit :=
  Subtype.ext (by rw [PFN.coe_μUnit, pfnOplus_μ])

/-- Unit-interval negative degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_νUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).νUnit = T α₁.νUnit α₂.νUnit :=
  Subtype.ext (by rw [PFN.coe_νUnit, pfnOplus_ν])

/-- Unit-interval neutral-plus-negative degree of `pfnOplus T α₁ α₂`. -/
@[simp] lemma pfnOplus_ηAddνUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOplus T α₁ α₂).ηAddνUnit = T α₁.ηAddνUnit α₂.ηAddνUnit :=
  Subtype.ext (by rw [PFN.coe_ηAddνUnit, pfnOplus_η_add_ν])

/-- Interactional multiplication $\alpha_1 \otimes_T \alpha_2$ of two picture fuzzy numbers induced
by a triangular norm $T$ and its dual t-conorm $T^*$. -/
def pfnOtimes (T : TNorm) (α₁ α₂ : PFN) : PFN where
  μ := (T α₁.μUnit α₂.μUnit : ℝ)
  η := (T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) - (T α₁.μUnit α₂.μUnit : ℝ)
  ν := (T.toSNorm α₁.νUnit α₂.νUnit : ℝ)
  μ_nonneg := (T α₁.μUnit α₂.μUnit).2.1
  η_nonneg := sub_nonneg.mpr (T.mono α₁.μUnit_le_ηAddμUnit α₂.μUnit_le_ηAddμUnit)
  ν_nonneg := (T.toSNorm α₁.νUnit α₂.νUnit).2.1
  sum_le_one := by
    have hS : (T.toSNorm α₁.νUnit α₂.νUnit : ℝ) = 1 - (T (σ α₁.νUnit) (σ α₂.νUnit) : ℝ) := by
      rw [T.toSNorm_apply, unitInterval.coe_symm_eq]
    have hle : (T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) ≤ (T (σ α₁.νUnit) (σ α₂.νUnit) : ℝ) :=
      T.mono α₁.ηAddμUnit_le_symm_νUnit α₂.ηAddμUnit_le_symm_νUnit
    linarith

/-- Positive membership degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_μ (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).μ = (T α₁.μUnit α₂.μUnit : ℝ) := by rfl

/-- Neutral membership degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_η (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).η =
      (T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) - (T α₁.μUnit α₂.μUnit : ℝ) := by rfl

/-- Negative membership degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_ν (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).ν = (T.toSNorm α₁.νUnit α₂.νUnit : ℝ) := by rfl

/-- Sum of neutral and positive membership degrees of `pfnOtimes T α₁ α₂`. -/
lemma pfnOtimes_η_add_μ (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).η + (pfnOtimes T α₁ α₂).μ = (T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) := by simp

/-- Unit-interval positive degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_μUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).μUnit = T α₁.μUnit α₂.μUnit :=
  Subtype.ext (by rw [PFN.coe_μUnit, pfnOtimes_μ])

/-- Unit-interval negative degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_νUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).νUnit = T.toSNorm α₁.νUnit α₂.νUnit :=
  Subtype.ext (by rw [PFN.coe_νUnit, pfnOtimes_ν])

/-- Unit-interval neutral-plus-positive degree of `pfnOtimes T α₁ α₂`. -/
@[simp] lemma pfnOtimes_ηAddμUnit (T : TNorm) (α₁ α₂ : PFN) :
    (pfnOtimes T α₁ α₂).ηAddμUnit = T α₁.ηAddμUnit α₂.ηAddμUnit :=
  Subtype.ext (by rw [PFN.coe_ηAddμUnit, pfnOtimes_η_add_μ])

private noncomputable def pfnSmulGen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (lam : ℝ) (α : PFN) : PFN where
  μ := (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) : ℝ)
  η := (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) -
    (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ)
  ν := (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ)
  μ_nonneg := (dualStrictGenInv hτ _).2.1
  η_nonneg := sub_nonneg.mpr (strictGenInv_mul_mono hτ _ α.νUnit_le_ηAddνUnit)
  ν_nonneg := (strictGenInv hτ _).2.1
  sum_le_one := by
    have hμ : (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) : ℝ) =
        1 - (strictGenInv hτ (ENNReal.ofReal lam * τ (σ α.μUnit)) : ℝ) := by
      rw [dualStrictGenInv_def, dualStrictGen_def, unitInterval.coe_symm_eq]
    have hle := strictGenInv_mul_mono hτ (ENNReal.ofReal lam) α.ηAddνUnit_le_symm_μUnit
    linarith [show (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) ≤
      (strictGenInv hτ (ENNReal.ofReal lam * τ (σ α.μUnit)) : ℝ) from hle]

private noncomputable def pfnPowGen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (lam : ℝ) (α : PFN) : PFN where
  μ := (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ)
  η := (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) -
    (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ)
  ν := (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) : ℝ)
  μ_nonneg := (strictGenInv hτ _).2.1
  η_nonneg := sub_nonneg.mpr (strictGenInv_mul_mono hτ _ α.μUnit_le_ηAddμUnit)
  ν_nonneg := (dualStrictGenInv hτ _).2.1
  sum_le_one := by
    have hν : (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) : ℝ) =
        1 - (strictGenInv hτ (ENNReal.ofReal lam * τ (σ α.νUnit)) : ℝ) := by
      rw [dualStrictGenInv_def, dualStrictGen_def, unitInterval.coe_symm_eq]
    have hle := strictGenInv_mul_mono hτ (ENNReal.ofReal lam) α.ηAddμUnit_le_symm_νUnit
    linarith [show (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) ≤
      (strictGenInv hτ (ENNReal.ofReal lam * τ (σ α.νUnit)) : ℝ) from hle]

/-- Scalar multiplication $\lambda_T \cdot \alpha$ of a picture fuzzy number induced by a strict
triangular norm $T$. For $\lambda > 0$, this is independent of the choice of strict additive
generator of $T$. -/
noncomputable def pfnSmul (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) : PFN :=
  pfnSmulGen (canonGen_isStrict hT) lam α

/-- Power operation $\alpha^{\lambda_T}$ of a picture fuzzy number induced by a strict triangular
norm $T$. For $\lambda > 0$, this is independent of the choice of strict additive generator
of $T$. -/
noncomputable def pfnPow (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) : PFN :=
  pfnPowGen (canonGen_isStrict hT) lam α

private lemma pfnSmul_μ_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnSmul T hT lam α).μ = (dualStrictGenInv (canonGen_isStrict hT)
      (ENNReal.ofReal lam * dualStrictGen (canonGen hT) α.μUnit) : ℝ) := rfl

private lemma pfnSmul_η_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnSmul T hT lam α).η =
      (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.ηAddνUnit) : ℝ) -
        (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.νUnit) : ℝ) := rfl

private lemma pfnSmul_ν_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnSmul T hT lam α).ν =
      (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.νUnit) : ℝ) := rfl

private lemma pfnPow_μ_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnPow T hT lam α).μ =
      (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.μUnit) : ℝ) := rfl

private lemma pfnPow_η_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnPow T hT lam α).η =
      (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.ηAddμUnit) : ℝ) -
        (strictGenInv (canonGen_isStrict hT) (ENNReal.ofReal lam * canonGen hT α.μUnit) : ℝ) := rfl

private lemma pfnPow_ν_canon (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnPow T hT lam α).ν = (dualStrictGenInv (canonGen_isStrict hT)
      (ENNReal.ofReal lam * dualStrictGen (canonGen hT) α.νUnit) : ℝ) := rfl

/-- De Morgan duality for PFN addition under complement:
$(\alpha \oplus_T \beta)^{\mathrm{c}} = \alpha^{\mathrm{c}} \otimes_T \beta^{\mathrm{c}}$. -/
theorem pfnOplus_compl (T : TNorm) (α β : PFN) :
    (pfnOplus T α β).compl = pfnOtimes T α.compl β.compl := by
  ext <;> simp [compl_μUnit, compl_ηAddμUnit, compl_νUnit]

/-- De Morgan duality for PFN multiplication under complement:
$(\alpha \otimes_T \beta)^{\mathrm{c}} = \alpha^{\mathrm{c}} \oplus_T \beta^{\mathrm{c}}$. -/
theorem pfnOtimes_compl (T : TNorm) (α β : PFN) :
    (pfnOtimes T α β).compl = pfnOplus T α.compl β.compl := by
  ext <;> simp [compl_μUnit, compl_ηAddνUnit, compl_νUnit]

/-- Duality between PFN scalar multiplication and PFN powers under complement:
$(\lambda_T \cdot \alpha)^{\mathrm{c}} = (\alpha^{\mathrm{c}})^{\lambda_T}$. -/
theorem pfnSmul_compl (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnSmul T hT lam α).compl = pfnPow T hT lam α.compl := by
  ext
  · rw [PFN.compl_μ, pfnSmul_ν_canon, pfnPow_μ_canon, compl_μUnit]
  · rw [PFN.compl_η, pfnSmul_η_canon, pfnPow_η_canon, compl_ηAddμUnit, compl_μUnit]
  · rw [PFN.compl_ν, pfnSmul_μ_canon, pfnPow_ν_canon, compl_νUnit]

/-- Duality between PFN powers and PFN scalar multiplication under complement:
$(\alpha^{\lambda_T})^{\mathrm{c}} = \lambda_T \cdot (\alpha^{\mathrm{c}})$. -/
theorem pfnPow_compl (T : TNorm) (hT : T.IsStrict) (lam : ℝ) (α : PFN) :
    (pfnPow T hT lam α).compl = pfnSmul T hT lam α.compl := by
  rw [← PFN.compl_compl (pfnSmul T hT lam α.compl), pfnSmul_compl, PFN.compl_compl]

/-- Positive membership degree of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).μ =
      (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) : ℝ) := by
  rw [pfnSmul_μ_canon, dualStrictGenInv_mul_eq_of_isAdditiveGenerator
    (canonGen_isStrict hT) hτ (canonGen_isAdditive hT) hg hlam]

/-- Negative membership degree of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).ν = (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ) := by
  rw [pfnSmul_ν_canon, strictGenInv_mul_eq_of_isAdditiveGenerator
    (canonGen_isStrict hT) hτ (canonGen_isAdditive hT) hg hlam]

/-- Neutral membership degree of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_η_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).η =
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ) := by
  rw [pfnSmul_η_canon,
    strictGenInv_mul_eq_of_isAdditiveGenerator (canonGen_isStrict hT) hτ
      (canonGen_isAdditive hT) hg hlam α.ηAddνUnit,
    strictGenInv_mul_eq_of_isAdditiveGenerator (canonGen_isStrict hT) hτ
      (canonGen_isAdditive hT) hg hlam α.νUnit]

/-- Sum of neutral and negative degrees of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_η_add_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).η + (pfnSmul T hT lam α).ν =
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) := by
  rw [pfnSmul_η_eq hT hτ hg hlam, pfnSmul_ν_eq hT hτ hg hlam, sub_add_cancel]

/-- Unit-interval positive degree of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_μUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).μUnit =
      dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) :=
  Subtype.ext (by rw [PFN.coe_μUnit, pfnSmul_μ_eq hT hτ hg hlam])

/-- Unit-interval negative degree of `pfnSmul` via any strict additive generator of $T$. -/
theorem pfnSmul_νUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).νUnit = strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) :=
  Subtype.ext (by rw [PFN.coe_νUnit, pfnSmul_ν_eq hT hτ hg hlam])

/-- Unit-interval neutral-plus-negative degree of `pfnSmul` via any strict additive generator. -/
theorem pfnSmul_ηAddνUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnSmul T hT lam α).ηAddνUnit = strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) :=
  Subtype.ext (by rw [PFN.coe_ηAddνUnit, pfnSmul_η_add_ν_eq hT hτ hg hlam])

/-- Positive membership degree of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).μ = (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ) := by
  rw [← PFN.compl_ν, pfnPow_compl, pfnSmul_ν_eq hT hτ hg hlam, compl_νUnit]

/-- Negative membership degree of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) : ℝ) := by
  rw [← PFN.compl_μ, pfnPow_compl, pfnSmul_μ_eq hT hτ hg hlam, compl_μUnit]

/-- Neutral membership degree of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_η_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).η =
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ) := by
  rw [← PFN.compl_η, pfnPow_compl, pfnSmul_η_eq hT hτ hg hlam, compl_ηAddνUnit, compl_νUnit]

/-- Sum of neutral and positive degrees of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_η_add_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).η + (pfnPow T hT lam α).μ =
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) := by
  rw [pfnPow_η_eq hT hτ hg hlam, pfnPow_μ_eq hT hτ hg hlam, sub_add_cancel]

/-- Unit-interval positive degree of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_μUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).μUnit = strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) :=
  Subtype.ext (by rw [PFN.coe_μUnit, pfnPow_μ_eq hT hτ hg hlam])

/-- Unit-interval negative degree of `pfnPow` via any strict additive generator of $T$. -/
theorem pfnPow_νUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).νUnit =
      dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) :=
  Subtype.ext (by rw [PFN.coe_νUnit, pfnPow_ν_eq hT hτ hg hlam])

/-- Unit-interval neutral-plus-positive degree of `pfnPow` via any strict additive generator. -/
theorem pfnPow_ηAddμUnit_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {lam : ℝ} (hlam : 0 < lam)
    (α : PFN) :
    (pfnPow T hT lam α).ηAddμUnit = strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) :=
  Subtype.ext (by rw [PFN.coe_ηAddμUnit, pfnPow_η_add_μ_eq hT hτ hg hlam])

/-- Closure of PFN addition: the coordinate triple defining $\alpha_1 \oplus_T \alpha_2$
satisfies the PFN bounds. -/
theorem pfnOplus_closed (T : TNorm) (α₁ α₂ : PFN) :
    0 ≤ (T.toSNorm α₁.μUnit α₂.μUnit : ℝ) ∧
    0 ≤ (T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) - (T α₁.νUnit α₂.νUnit : ℝ) ∧
    0 ≤ (T α₁.νUnit α₂.νUnit : ℝ) ∧
    (T.toSNorm α₁.μUnit α₂.μUnit : ℝ) +
      ((T α₁.ηAddνUnit α₂.ηAddνUnit : ℝ) - (T α₁.νUnit α₂.νUnit : ℝ)) +
      (T α₁.νUnit α₂.νUnit : ℝ) ≤ 1 :=
  ⟨(pfnOplus T α₁ α₂).μ_nonneg, (pfnOplus T α₁ α₂).η_nonneg,
    (pfnOplus T α₁ α₂).ν_nonneg, (pfnOplus T α₁ α₂).sum_le_one⟩

/-- Closure of PFN multiplication: the coordinate triple defining $\alpha_1 \otimes_T \alpha_2$
satisfies the PFN bounds. -/
theorem pfnOtimes_closed (T : TNorm) (α₁ α₂ : PFN) :
    0 ≤ (T α₁.μUnit α₂.μUnit : ℝ) ∧
    0 ≤ (T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) - (T α₁.μUnit α₂.μUnit : ℝ) ∧
    0 ≤ (T.toSNorm α₁.νUnit α₂.νUnit : ℝ) ∧
    (T α₁.μUnit α₂.μUnit : ℝ) +
      ((T α₁.ηAddμUnit α₂.ηAddμUnit : ℝ) - (T α₁.μUnit α₂.μUnit : ℝ)) +
      (T.toSNorm α₁.νUnit α₂.νUnit : ℝ) ≤ 1 :=
  ⟨(pfnOtimes T α₁ α₂).μ_nonneg, (pfnOtimes T α₁ α₂).η_nonneg,
    (pfnOtimes T α₁ α₂).ν_nonneg, (pfnOtimes T α₁ α₂).sum_le_one⟩

/-- Closure of PFN scalar multiplication: for any strict generator $\tau$, scalar $\lambda$, and
PFN $\alpha$, the coordinate triple defining $\lambda_T \cdot \alpha$ satisfies the PFN bounds. -/
theorem pfnSmul_closed {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (lam : ℝ) (α : PFN) :
    0 ≤ (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) : ℝ) ∧
    0 ≤ (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) -
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ) ∧
    0 ≤ (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ) ∧
    (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.μUnit) : ℝ) +
      ((strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddνUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ)) +
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.νUnit) : ℝ) ≤ 1 :=
  ⟨(pfnSmulGen hτ lam α).μ_nonneg, (pfnSmulGen hτ lam α).η_nonneg,
    (pfnSmulGen hτ lam α).ν_nonneg, (pfnSmulGen hτ lam α).sum_le_one⟩

/-- Closure of PFN powers: for any strict generator $\tau$, exponent $\lambda$, and PFN $\alpha$,
the coordinate triple defining $\alpha^{\lambda_T}$ satisfies the PFN bounds. -/
theorem pfnPow_closed {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (lam : ℝ) (α : PFN) :
    0 ≤ (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ) ∧
    0 ≤ (strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) -
      (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ) ∧
    0 ≤ (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) : ℝ) ∧
    (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ) +
      ((strictGenInv hτ (ENNReal.ofReal lam * τ α.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal lam * τ α.μUnit) : ℝ)) +
      (dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ α.νUnit) : ℝ) ≤ 1 :=
  ⟨(pfnPowGen hτ lam α).μ_nonneg, (pfnPowGen hτ lam α).η_nonneg,
    (pfnPowGen hτ lam α).ν_nonneg, (pfnPowGen hτ lam α).sum_le_one⟩

/-! ### Algebraic laws, neutral elements, and unit scaling -/

/-- Commutativity of PFN addition: $\alpha \oplus_T \beta = \beta \oplus_T \alpha$. -/
theorem pfnOplus_comm (T : TNorm) (α β : PFN) : pfnOplus T α β = pfnOplus T β α := by
  ext <;> simp [T.toSNorm.comm, T.comm]

/-- Commutativity of PFN multiplication: $\alpha \otimes_T \beta = \beta \otimes_T \alpha$. -/
theorem pfnOtimes_comm (T : TNorm) (α β : PFN) : pfnOtimes T α β = pfnOtimes T β α := by
  rw [← PFN.compl_compl (pfnOtimes T α β), pfnOtimes_compl, pfnOplus_comm,
    ← pfnOtimes_compl, PFN.compl_compl]

/-- Associativity of PFN addition:
$(\alpha \oplus_T \beta) \oplus_T \gamma = \alpha \oplus_T (\beta \oplus_T \gamma)$. -/
theorem pfnOplus_assoc (T : TNorm) (α β γ : PFN) :
    pfnOplus T (pfnOplus T α β) γ = pfnOplus T α (pfnOplus T β γ) := by
  ext
  · rw [pfnOplus_μ, pfnOplus_μ, pfnOplus_μUnit, pfnOplus_μUnit, T.toSNorm.assoc]
  · simp [T.assoc]
  · simp [T.assoc]

/-- Associativity of PFN multiplication:
$(\alpha \otimes_T \beta) \otimes_T \gamma = \alpha \otimes_T (\beta \otimes_T \gamma)$. -/
theorem pfnOtimes_assoc (T : TNorm) (α β γ : PFN) :
    pfnOtimes T (pfnOtimes T α β) γ = pfnOtimes T α (pfnOtimes T β γ) := by
  rw [← PFN.compl_compl (pfnOtimes T _ _), pfnOtimes_compl, pfnOtimes_compl, pfnOplus_assoc,
    ← pfnOtimes_compl, ← pfnOtimes_compl, PFN.compl_compl]

/-- Distributivity of PFN scalar multiplication over scalar addition:
$(\xi_T \cdot \alpha) \oplus_T (\lambda_T \cdot \alpha) = (\xi + \lambda)_T \cdot \alpha$. -/
theorem pfnOplus_pfnSmul_add (T : TNorm) (hT : T.IsStrict) {ξ lam : ℝ}
    (hξ : 0 < ξ) (hlam : 0 < lam) (α : PFN) :
    pfnOplus T (pfnSmul T hT ξ α) (pfnSmul T hT lam α) = pfnSmul T hT (ξ + lam) α := by
  have hτ := canonGen_isStrict hT
  have hg := canonGen_isAdditive hT
  have hsum : 0 < ξ + lam := add_pos hξ hlam
  ext
  · rw [pfnOplus_μ, pfnSmul_μUnit_eq hT hτ hg hξ, pfnSmul_μUnit_eq hT hτ hg hlam,
      pfnSmul_μ_eq hT hτ hg hsum, toSNorm_eq_dualStrictGenInv hτ hg,
      apply_dualStrictGenInv hτ, apply_dualStrictGenInv hτ, ← add_mul,
      ENNReal.ofReal_add hξ.le hlam.le]
  · rw [pfnOplus_η, pfnSmul_ηAddνUnit_eq hT hτ hg hξ, pfnSmul_ηAddνUnit_eq hT hτ hg hlam,
      pfnSmul_νUnit_eq hT hτ hg hξ, pfnSmul_νUnit_eq hT hτ hg hlam, pfnSmul_η_eq hT hτ hg hsum,
      tNorm_eq_strictGenInv hτ hg, tNorm_eq_strictGenInv hτ hg]
    simp only [apply_strictGenInv hτ, ← add_mul, ENNReal.ofReal_add hξ.le hlam.le]
  · rw [pfnOplus_ν, pfnSmul_νUnit_eq hT hτ hg hξ, pfnSmul_νUnit_eq hT hτ hg hlam,
      pfnSmul_ν_eq hT hτ hg hsum, tNorm_eq_strictGenInv hτ hg,
      apply_strictGenInv hτ, apply_strictGenInv hτ, ← add_mul, ENNReal.ofReal_add hξ.le hlam.le]

/-- Product-of-powers law for PFNs:
$\alpha^{\xi_T} \otimes_T \alpha^{\lambda_T} = \alpha^{(\xi + \lambda)_T}$. -/
theorem pfnOtimes_pfnPow_add (T : TNorm) (hT : T.IsStrict) {ξ lam : ℝ}
    (hξ : 0 < ξ) (hlam : 0 < lam) (α : PFN) :
    pfnOtimes T (pfnPow T hT ξ α) (pfnPow T hT lam α) = pfnPow T hT (ξ + lam) α := by
  rw [← PFN.compl_compl (pfnOtimes T _ _), pfnOtimes_compl, pfnPow_compl, pfnPow_compl,
    pfnOplus_pfnSmul_add T hT hξ hlam, ← pfnPow_compl, PFN.compl_compl]

/-- Distributivity of scalar multiplication over PFN addition:
$\lambda_T \cdot (\alpha \oplus_T \beta) =
(\lambda_T \cdot \alpha) \oplus_T (\lambda_T \cdot \beta)$. -/
theorem pfnSmul_pfnOplus (T : TNorm) (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam) (α β : PFN) :
    pfnSmul T hT lam (pfnOplus T α β) = pfnOplus T (pfnSmul T hT lam α) (pfnSmul T hT lam β) := by
  have hτ := canonGen_isStrict hT
  have hg := canonGen_isAdditive hT
  ext
  · rw [pfnSmul_μ_eq hT hτ hg hlam, pfnOplus_μUnit, pfnOplus_μ,
      pfnSmul_μUnit_eq hT hτ hg hlam, pfnSmul_μUnit_eq hT hτ hg hlam,
      toSNorm_eq_dualStrictGenInv hτ hg, toSNorm_eq_dualStrictGenInv hτ hg]
    simp only [apply_dualStrictGenInv hτ, mul_add]
  · rw [pfnSmul_η_eq hT hτ hg hlam, pfnOplus_ηAddνUnit, pfnOplus_νUnit, pfnOplus_η,
      pfnSmul_ηAddνUnit_eq hT hτ hg hlam, pfnSmul_ηAddνUnit_eq hT hτ hg hlam,
      pfnSmul_νUnit_eq hT hτ hg hlam, pfnSmul_νUnit_eq hT hτ hg hlam,
      tNorm_eq_strictGenInv hτ hg, tNorm_eq_strictGenInv hτ hg,
      tNorm_eq_strictGenInv hτ hg, tNorm_eq_strictGenInv hτ hg]
    simp only [apply_strictGenInv hτ, mul_add]
  · rw [pfnSmul_ν_eq hT hτ hg hlam, pfnOplus_νUnit, pfnOplus_ν,
      pfnSmul_νUnit_eq hT hτ hg hlam, pfnSmul_νUnit_eq hT hτ hg hlam,
      tNorm_eq_strictGenInv hτ hg, tNorm_eq_strictGenInv hτ hg]
    simp only [apply_strictGenInv hτ, mul_add]

/-- Distributivity of PFN powers over PFN multiplication:
$(\alpha \otimes_T \beta)^{\lambda_T} = \alpha^{\lambda_T} \otimes_T \beta^{\lambda_T}$. -/
theorem pfnPow_pfnOtimes (T : TNorm) (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam) (α β : PFN) :
    pfnPow T hT lam (pfnOtimes T α β) = pfnOtimes T (pfnPow T hT lam α) (pfnPow T hT lam β) := by
  rw [← PFN.compl_compl (pfnPow T hT lam _), pfnPow_compl, pfnOtimes_compl,
    pfnSmul_pfnOplus T hT hlam, ← pfnPow_compl, ← pfnPow_compl, ← pfnOtimes_compl,
    PFN.compl_compl]

/-- Mixed associativity of PFN scalar multiplication:
$\xi_T \cdot (\lambda_T \cdot \alpha) = (\lambda \cdot \xi)_T \cdot \alpha$. -/
theorem pfnSmul_pfnSmul (T : TNorm) (hT : T.IsStrict) {ξ lam : ℝ}
    (hξ : 0 < ξ) (hlam : 0 < lam) (α : PFN) :
    pfnSmul T hT ξ (pfnSmul T hT lam α) = pfnSmul T hT (lam * ξ) α := by
  have hτ := canonGen_isStrict hT
  have hg := canonGen_isAdditive hT
  have hmul : 0 < lam * ξ := mul_pos hlam hξ
  ext
  · rw [pfnSmul_μ_eq hT hτ hg hξ, pfnSmul_μUnit_eq hT hτ hg hlam, pfnSmul_μ_eq hT hτ hg hmul,
      apply_dualStrictGenInv hτ, ← mul_assoc, ← ENNReal.ofReal_mul hξ.le, mul_comm ξ lam]
  · rw [pfnSmul_η_eq hT hτ hg hξ, pfnSmul_ηAddνUnit_eq hT hτ hg hlam,
      pfnSmul_νUnit_eq hT hτ hg hlam, pfnSmul_η_eq hT hτ hg hmul,
      apply_strictGenInv hτ, apply_strictGenInv hτ, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hξ.le, mul_comm ξ lam]
  · rw [pfnSmul_ν_eq hT hτ hg hξ, pfnSmul_νUnit_eq hT hτ hg hlam, pfnSmul_ν_eq hT hτ hg hmul,
      apply_strictGenInv hτ, ← mul_assoc, ← ENNReal.ofReal_mul hξ.le, mul_comm ξ lam]

/-- Iterated power law for PFNs:
$(\alpha^{\lambda_T})^{\xi_T} = \alpha^{(\lambda \cdot \xi)_T}$. -/
theorem pfnPow_pfnPow (T : TNorm) (hT : T.IsStrict) {ξ lam : ℝ}
    (hξ : 0 < ξ) (hlam : 0 < lam) (α : PFN) :
    pfnPow T hT ξ (pfnPow T hT lam α) = pfnPow T hT (lam * ξ) α := by
  rw [← PFN.compl_compl (pfnPow T hT ξ _), pfnPow_compl, pfnPow_compl,
    pfnSmul_pfnSmul T hT hξ hlam, ← pfnPow_compl, PFN.compl_compl]

/-- Right neutrality of `PFN.zero` for `pfnOplus`. -/
@[simp] theorem pfnOplus_zero (T : TNorm) (α : PFN) : pfnOplus T α PFN.zero = α := by
  ext <;> simp [zero_μUnit, zero_ηAddνUnit, zero_νUnit, T.toSNorm.zero_right, T.one_right]

/-- Left neutrality of `PFN.zero` for `pfnOplus`. -/
@[simp] theorem zero_pfnOplus (T : TNorm) (α : PFN) : pfnOplus T PFN.zero α = α := by
  rw [pfnOplus_comm, pfnOplus_zero]

/-- Right neutrality of `PFN.one` for `pfnOtimes`. -/
@[simp] theorem pfnOtimes_one (T : TNorm) (α : PFN) : pfnOtimes T α PFN.one = α := by
  rw [← PFN.compl_compl (pfnOtimes T α PFN.one), pfnOtimes_compl, PFN.compl_one,
    pfnOplus_zero, PFN.compl_compl]

/-- Left neutrality of `PFN.one` for `pfnOtimes`. -/
@[simp] theorem one_pfnOtimes (T : TNorm) (α : PFN) : pfnOtimes T PFN.one α = α := by
  rw [pfnOtimes_comm, pfnOtimes_one]

/-- Unit scalar multiplication preserves every PFN: $1_T \cdot \alpha = \alpha$. -/
@[simp] theorem pfnSmul_one (T : TNorm) (hT : T.IsStrict) (α : PFN) : pfnSmul T hT 1 α = α := by
  have hτ := canonGen_isStrict hT
  have hg := canonGen_isAdditive hT
  ext
  · rw [pfnSmul_μ_eq hT hτ hg zero_lt_one, ENNReal.ofReal_one, one_mul,
      dualStrictGenInv_apply, PFN.coe_μUnit]
  · rw [pfnSmul_η_eq hT hτ hg zero_lt_one, ENNReal.ofReal_one, one_mul, one_mul,
      strictGenInv_apply_gen, strictGenInv_apply_gen, PFN.coe_ηAddνUnit, PFN.coe_νUnit]; ring
  · rw [pfnSmul_ν_eq hT hτ hg zero_lt_one, ENNReal.ofReal_one, one_mul,
      strictGenInv_apply_gen, PFN.coe_νUnit]

/-- Unit power preserves every PFN: $\alpha^{1_T} = \alpha$. -/
@[simp] theorem pfnPow_one (T : TNorm) (hT : T.IsStrict) (α : PFN) : pfnPow T hT 1 α = α := by
  rw [← PFN.compl_compl (pfnPow T hT 1 α), pfnPow_compl, pfnSmul_one, PFN.compl_compl]

/-- Scaling the least PFN `PFN.zero` fixes `PFN.zero`. -/
@[simp] theorem pfnSmul_zero_pfn (T : TNorm) (hT : T.IsStrict) (lam : ℝ) :
    pfnSmul T hT lam PFN.zero = PFN.zero := by
  have hτ := canonGen_isStrict hT
  ext
  · rw [pfnSmul_μ_canon, zero_μUnit, dualStrictGen_zero hτ, mul_zero, dualStrictGenInv_zero]; simp
  · rw [pfnSmul_η_canon, zero_ηAddνUnit, zero_νUnit, hτ.map_one, mul_zero,
      strictGenInv_zero, sub_self, PFN.zero_η]
  · rw [pfnSmul_ν_canon, zero_νUnit, hτ.map_one, mul_zero, strictGenInv_zero]; simp

/-- Raising the greatest PFN `PFN.one` to any power fixes `PFN.one`. -/
@[simp] theorem pfnPow_one_pfn (T : TNorm) (hT : T.IsStrict) (lam : ℝ) :
    pfnPow T hT lam PFN.one = PFN.one := by
  rw [← PFN.compl_compl (pfnPow T hT lam PFN.one), pfnPow_compl, PFN.compl_one,
    pfnSmul_zero_pfn, PFN.compl_zero]

/-! ### Finite big operators, $n$-ary formulas, and additive-generator representations -/

/-- Local commutativity instance for `pfnOplus T`, used for `Finset.fold`. -/
local instance instCommutativePfnOplus (T : TNorm) : Std.Commutative (pfnOplus T) :=
  ⟨pfnOplus_comm T⟩

/-- Local associativity instance for `pfnOplus T`, used for `Finset.fold`. -/
local instance instAssociativePfnOplus (T : TNorm) : Std.Associative (pfnOplus T) :=
  ⟨pfnOplus_assoc T⟩

/-- Local commutativity instance for `pfnOtimes T`, used for `Finset.fold`. -/
local instance instCommutativePfnOtimes (T : TNorm) : Std.Commutative (pfnOtimes T) :=
  ⟨pfnOtimes_comm T⟩

/-- Local associativity instance for `pfnOtimes T`, used for `Finset.fold`. -/
local instance instAssociativePfnOtimes (T : TNorm) : Std.Associative (pfnOtimes T) :=
  ⟨pfnOtimes_assoc T⟩

private lemma fold_bij {ι₁ ι₂ β : Type*} (op : β → β → β) [Std.Commutative op] [Std.Associative op]
    (b : β) {s : Finset ι₁} {t : Finset ι₂} (f : ι₁ → β) (g : ι₂ → β)
    (i : ∀ a ∈ s, ι₂) (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ y ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = y) (h : ∀ a ha, f a = g (i a ha)) :
    s.fold op b f = t.fold op b g := by
  classical
  have hs_img : s.attach.image Subtype.val = s := Finset.attach_image_val
  have hs_inj : Set.InjOn (Subtype.val : {a // a ∈ s} → ι₁) s.attach := fun _ _ _ _ heq ↦
    Subtype.ext heq
  have ht_img : s.attach.image (fun x ↦ i x.1 x.2) = t := by
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ hi a ha, i_surj y⟩
  have ht_inj : Set.InjOn (fun x : {a // a ∈ s} ↦ i x.1 x.2) s.attach := fun x _ y _ heq ↦
    Subtype.ext (i_inj x.1 x.2 y.1 y.2 heq)
  rw [← hs_img, ← ht_img, Finset.fold_image hs_inj, Finset.fold_image ht_inj]
  exact Finset.fold_congr fun x _ ↦ h x.1 x.2

/-- Finite iterated PFN addition $\bigoplus_{i \in s} f(i)$ over a `Finset`, folding `pfnOplus T`
starting from the neutral element `PFN.zero`. -/
def pfnBigOplus {ι : Type*} (T : TNorm) (s : Finset ι) (f : ι → PFN) : PFN :=
  s.fold (pfnOplus T) PFN.zero f

/-- Definitional unfolding of `pfnBigOplus`. -/
lemma pfnBigOplus_def {ι : Type*} (T : TNorm) :
    pfnBigOplus (ι := ι) T = fun s f ↦ s.fold (pfnOplus T) PFN.zero f := by rfl

/-- Finite iterated PFN multiplication $\bigotimes_{i \in s} f(i)$ over a `Finset`, folding
`pfnOtimes T` starting from the neutral element `PFN.one`. -/
def pfnBigOtimes {ι : Type*} (T : TNorm) (s : Finset ι) (f : ι → PFN) : PFN :=
  s.fold (pfnOtimes T) PFN.one f

/-- Definitional unfolding of `pfnBigOtimes`. -/
lemma pfnBigOtimes_def {ι : Type*} (T : TNorm) :
    pfnBigOtimes (ι := ι) T = fun s f ↦ s.fold (pfnOtimes T) PFN.one f := by rfl

/-- Empty finite PFN sum equals `PFN.zero`. -/
@[simp] theorem pfnBigOplus_empty {ι : Type*} (T : TNorm) (f : ι → PFN) :
    pfnBigOplus T ∅ f = PFN.zero := Finset.fold_empty

/-- Insertion formula for `pfnBigOplus`. -/
theorem pfnBigOplus_insert {ι : Type*} [DecidableEq ι] (T : TNorm) {a : ι} {s : Finset ι}
    (ha : a ∉ s) (f : ι → PFN) :
    pfnBigOplus T (insert a s) f = pfnOplus T (f a) (pfnBigOplus T s f) := Finset.fold_insert ha

/-- Singleton finite PFN sum equals the single term. -/
@[simp] theorem pfnBigOplus_singleton {ι : Type*} (T : TNorm) (a : ι) (f : ι → PFN) :
    pfnBigOplus T {a} f = f a := by rw [pfnBigOplus, Finset.fold_singleton, pfnOplus_zero]

/-- Congruence for `pfnBigOplus` under equal index sets and pointwise equal terms. -/
theorem pfnBigOplus_congr {ι : Type*} (T : TNorm) {s₁ s₂ : Finset ι} (hs : s₁ = s₂)
    {f g : ι → PFN} (hfg : ∀ x ∈ s₂, f x = g x) :
    pfnBigOplus T s₁ f = pfnBigOplus T s₂ g := by subst hs; exact Finset.fold_congr hfg

/-- Reindexing invariance of `pfnBigOplus` under a bijection between finite index sets. -/
theorem pfnBigOplus_bijective {ι₁ ι₂ : Type*} (T : TNorm) {s : Finset ι₁} {t : Finset ι₂}
    (f : ι₁ → PFN) (g : ι₂ → PFN) (i : ∀ a ∈ s, ι₂) (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = b) (h : ∀ a ha, f a = g (i a ha)) :
    pfnBigOplus T s f = pfnBigOplus T t g :=
  fold_bij (pfnOplus T) PFN.zero f g i hi i_inj i_surj h

/-- Permutation invariance of `pfnBigOplus` over `Finset.univ` under an equivalence. -/
theorem pfnBigOplus_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (T : TNorm)
    (e : ι₁ ≃ ι₂) (f : ι₂ → PFN) :
    pfnBigOplus T Finset.univ (fun i ↦ f (e i)) = pfnBigOplus T Finset.univ f :=
  pfnBigOplus_bijective T _ _ (fun a _ ↦ e a) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b _ ↦ ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩) (fun _ _ ↦ rfl)

/-- Disjoint union formula for `pfnBigOplus`. -/
theorem pfnBigOplus_union {ι : Type*} [DecidableEq ι] (T : TNorm) {s₁ s₂ : Finset ι}
    (h : Disjoint s₁ s₂) (f : ι → PFN) :
    pfnBigOplus T (s₁ ∪ s₂) f = pfnOplus T (pfnBigOplus T s₁ f) (pfnBigOplus T s₂ f) := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha2 : a ∉ s₂ := Finset.disjoint_left.mp h (Finset.mem_insert_self a s)
    have hdisj : Disjoint s s₂ := Finset.disjoint_of_subset_left (Finset.subset_insert a s) h
    rw [Finset.insert_union, pfnBigOplus_insert T (Finset.notMem_union.mpr ⟨ha, ha2⟩),
      pfnBigOplus_insert T ha, ih hdisj, pfnOplus_assoc]

/-- Empty finite PFN product equals `PFN.one`. -/
@[simp] theorem pfnBigOtimes_empty {ι : Type*} (T : TNorm) (f : ι → PFN) :
    pfnBigOtimes T ∅ f = PFN.one := Finset.fold_empty

/-- Insertion formula for `pfnBigOtimes`. -/
theorem pfnBigOtimes_insert {ι : Type*} [DecidableEq ι] (T : TNorm) {a : ι} {s : Finset ι}
    (ha : a ∉ s) (f : ι → PFN) :
    pfnBigOtimes T (insert a s) f = pfnOtimes T (f a) (pfnBigOtimes T s f) := Finset.fold_insert ha

/-- Singleton finite PFN product equals the single term. -/
@[simp] theorem pfnBigOtimes_singleton {ι : Type*} (T : TNorm) (a : ι) (f : ι → PFN) :
    pfnBigOtimes T {a} f = f a := by rw [pfnBigOtimes, Finset.fold_singleton, pfnOtimes_one]

/-- Congruence for `pfnBigOtimes` under equal index sets and pointwise equal terms. -/
theorem pfnBigOtimes_congr {ι : Type*} (T : TNorm) {s₁ s₂ : Finset ι} (hs : s₁ = s₂)
    {f g : ι → PFN} (hfg : ∀ x ∈ s₂, f x = g x) :
    pfnBigOtimes T s₁ f = pfnBigOtimes T s₂ g := by subst hs; exact Finset.fold_congr hfg

/-- Reindexing invariance of `pfnBigOtimes` under a bijection between finite index sets. -/
theorem pfnBigOtimes_bijective {ι₁ ι₂ : Type*} (T : TNorm) {s : Finset ι₁} {t : Finset ι₂}
    (f : ι₁ → PFN) (g : ι₂ → PFN) (i : ∀ a ∈ s, ι₂) (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = b) (h : ∀ a ha, f a = g (i a ha)) :
    pfnBigOtimes T s f = pfnBigOtimes T t g :=
  fold_bij (pfnOtimes T) PFN.one f g i hi i_inj i_surj h

/-- Permutation invariance of `pfnBigOtimes` over `Finset.univ` under an equivalence. -/
theorem pfnBigOtimes_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (T : TNorm)
    (e : ι₁ ≃ ι₂) (f : ι₂ → PFN) :
    pfnBigOtimes T Finset.univ (fun i ↦ f (e i)) = pfnBigOtimes T Finset.univ f :=
  pfnBigOtimes_bijective T _ _ (fun a _ ↦ e a) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b _ ↦ ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩) (fun _ _ ↦ rfl)

/-- Complement duality for finite iterated PFN sums. -/
theorem pfnBigOplus_compl {ι : Type*} (T : TNorm) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOplus T s f).compl = pfnBigOtimes T s (fun i ↦ (f i).compl) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [pfnBigOplus_insert T ha, pfnBigOtimes_insert T ha, pfnOplus_compl, ih]

/-- Complement duality for finite iterated PFN products. -/
theorem pfnBigOtimes_compl {ι : Type*} (T : TNorm) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOtimes T s f).compl = pfnBigOplus T s (fun i ↦ (f i).compl) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [pfnBigOtimes_insert T ha, pfnBigOplus_insert T ha, pfnOtimes_compl, ih]

/-- Disjoint union formula for `pfnBigOtimes`. -/
theorem pfnBigOtimes_union {ι : Type*} [DecidableEq ι] (T : TNorm) {s₁ s₂ : Finset ι}
    (h : Disjoint s₁ s₂) (f : ι → PFN) :
    pfnBigOtimes T (s₁ ∪ s₂) f = pfnOtimes T (pfnBigOtimes T s₁ f) (pfnBigOtimes T s₂ f) := by
  rw [← PFN.compl_compl (pfnBigOtimes T _ _), pfnBigOtimes_compl, pfnBigOplus_union T h,
    ← pfnBigOtimes_compl, ← pfnBigOtimes_compl, ← pfnOtimes_compl, PFN.compl_compl]

/-- Scalar multiplication distributes over finite iterated PFN sums:
$\lambda_T \cdot \bigoplus_{i \in s} f(i) = \bigoplus_{i \in s} (\lambda_T \cdot f(i))$. -/
theorem pfnSmul_pfnBigOplus {ι : Type*} (T : TNorm) (hT : T.IsStrict) {lam : ℝ}
    (hlam : 0 < lam) (s : Finset ι) (f : ι → PFN) :
    pfnSmul T hT lam (pfnBigOplus T s f) = pfnBigOplus T s (fun i ↦ pfnSmul T hT lam (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [pfnBigOplus_insert T ha, pfnBigOplus_insert T ha, pfnSmul_pfnOplus T hT hlam, ih]

/-- Powers distribute over finite iterated PFN products:
$(\bigotimes_{i \in s} f(i))^{\lambda_T} = \bigotimes_{i \in s} f(i)^{\lambda_T}$. -/
theorem pfnPow_pfnBigOtimes {ι : Type*} (T : TNorm) (hT : T.IsStrict) {lam : ℝ}
    (hlam : 0 < lam) (s : Finset ι) (f : ι → PFN) :
    pfnPow T hT lam (pfnBigOtimes T s f) = pfnBigOtimes T s (fun i ↦ pfnPow T hT lam (f i)) := by
  rw [← PFN.compl_compl (pfnPow T hT lam _), pfnPow_compl, pfnBigOtimes_compl,
    pfnSmul_pfnBigOplus T hT hlam, pfnBigOplus_compl]
  simp only [pfnSmul_compl, PFN.compl_compl]

/-- Weighted sum of a constant PFN over a nonempty finite index set with positive weights:
$\bigoplus_{i \in s} (w_i \cdot \alpha) = (\sum_{i \in s} w_i) \cdot \alpha$. -/
theorem pfnBigOplus_pfnSmul_const {ι : Type*} (T : TNorm) (hT : T.IsStrict) {s : Finset ι}
    (hs : s.Nonempty) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (α : PFN) :
    pfnBigOplus T s (fun i ↦ pfnSmul T hT (w i) α) = pfnSmul T hT (∑ i ∈ s, w i) α := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs' ih =>
    have hw_a : 0 < w a := hw a (Finset.mem_cons_self a s)
    have hw_s : ∀ i ∈ s, 0 < w i := fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    rw [Finset.cons_eq_insert, pfnBigOplus_insert T ha, ih hw_s,
      pfnOplus_pfnSmul_add T hT hw_a (Finset.sum_pos hw_s hs'), Finset.sum_insert ha]

/-- Weighted product of powers of a constant PFN over a nonempty finite index set with positive
exponents: $\bigotimes_{i \in s} \alpha^{w_i} = \alpha^{\sum_{i \in s} w_i}$. -/
theorem pfnBigOtimes_pfnPow_const {ι : Type*} (T : TNorm) (hT : T.IsStrict) {s : Finset ι}
    (hs : s.Nonempty) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (α : PFN) :
    pfnBigOtimes T s (fun i ↦ pfnPow T hT (w i) α) = pfnPow T hT (∑ i ∈ s, w i) α := by
  rw [← PFN.compl_compl (pfnBigOtimes T s _), pfnBigOtimes_compl]
  simp_rw [pfnPow_compl]
  rw [pfnBigOplus_pfnSmul_const T hT hs hw, ← pfnPow_compl, PFN.compl_compl]

/-- Finite iterated PFN sum of a constant over a nonempty index set equals scaling by the
cardinality: $\bigoplus_{i \in s} \alpha = |s|_T \cdot \alpha$. -/
theorem pfnBigOplus_const {ι : Type*} (T : TNorm) (hT : T.IsStrict) {s : Finset ι}
    (hs : s.Nonempty) (α : PFN) :
    pfnBigOplus T s (fun _ ↦ α) = pfnSmul T hT (s.card : ℝ) α := by
  simpa [pfnSmul_one] using
    pfnBigOplus_pfnSmul_const T hT hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one) α

/-- Finite iterated PFN product of a constant over a nonempty index set equals raising to the
cardinality: $\bigotimes_{i \in s} \alpha = \alpha^{|s|_T}$. -/
theorem pfnBigOtimes_const {ι : Type*} (T : TNorm) (hT : T.IsStrict) {s : Finset ι}
    (hs : s.Nonempty) (α : PFN) :
    pfnBigOtimes T s (fun _ ↦ α) = pfnPow T hT (s.card : ℝ) α := by
  simpa [pfnPow_one] using
    pfnBigOtimes_pfnPow_const T hT hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one) α

/-- Splitting step for `pfnBigOplus` on `Fin (n + 1)` into `Fin.castSucc` and `Fin.last n`. -/
theorem pfnBigOplus_univ_succ (T : TNorm) {n : ℕ} (α : Fin (n + 1) → PFN) :
    pfnBigOplus T Finset.univ α =
      pfnOplus T (pfnBigOplus T Finset.univ (α ∘ Fin.castSucc)) (α (Fin.last n)) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.erase (Fin.last n)) :=
    (Finset.insert_erase (Finset.mem_univ (Fin.last n))).symm
  rw [huniv, pfnBigOplus_insert T (Finset.notMem_erase _ _), pfnOplus_comm]
  congr 1; symm
  refine pfnBigOplus_bijective T _ _ (fun i _ ↦ Fin.castSucc i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
  exact ⟨i, Finset.mem_univ _, rfl⟩

/-- Splitting step for `pfnBigOtimes` on `Fin (n + 1)` into `Fin.castSucc` and `Fin.last n`. -/
theorem pfnBigOtimes_univ_succ (T : TNorm) {n : ℕ} (α : Fin (n + 1) → PFN) :
    pfnBigOtimes T Finset.univ α =
      pfnOtimes T (pfnBigOtimes T Finset.univ (α ∘ Fin.castSucc)) (α (Fin.last n)) := by
  rw [← PFN.compl_compl (pfnBigOtimes T _ _), pfnBigOtimes_compl,
    pfnBigOplus_univ_succ T (fun i ↦ (α i).compl), pfnOplus_compl, pfnBigOplus_compl,
    PFN.compl_compl]
  simp only [Function.comp_apply, PFN.compl_compl]; rfl

/-- Unit-interval positive degree of an $n$-ary PFN sum equals the $n$-ary dual t-conorm. -/
theorem pfnBigOplus_fin_μUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOplus T Finset.univ α).μUnit = T.toSNorm.nary (fun i ↦ (α i).μUnit) := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, pfnBigOplus_empty, zero_μUnit, SNorm.nary_zero]
  | succ n ih => rw [pfnBigOplus_univ_succ, pfnOplus_μUnit, ih, SNorm.nary_succ]; rfl

/-- Unit-interval negative degree of an $n$-ary PFN sum equals the $n$-ary t-norm. -/
theorem pfnBigOplus_fin_νUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOplus T Finset.univ α).νUnit = T.nary (fun i ↦ (α i).νUnit) := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, pfnBigOplus_empty, zero_νUnit, TNorm.nary_zero]
  | succ n ih => rw [pfnBigOplus_univ_succ, pfnOplus_νUnit, ih, TNorm.nary_succ]; rfl

/-- Unit-interval neutral-plus-negative degree of an $n$-ary PFN sum equals the $n$-ary t-norm. -/
theorem pfnBigOplus_fin_ηAddνUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOplus T Finset.univ α).ηAddνUnit = T.nary (fun i ↦ (α i).ηAddνUnit) := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, pfnBigOplus_empty, zero_ηAddνUnit, TNorm.nary_zero]
  | succ n ih => rw [pfnBigOplus_univ_succ, pfnOplus_ηAddνUnit, ih, TNorm.nary_succ]; rfl

/-- Closed-form $n$-ary PFN addition formula in terms of $T^{(n)}$ and $(T^*)^{(n)}$. -/
theorem pfnBigOplus_fin_formula (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOplus T Finset.univ α).μ = (T.toSNorm.nary (fun i ↦ (α i).μUnit) : ℝ) ∧
    (pfnBigOplus T Finset.univ α).η =
      (T.nary (fun i ↦ (α i).ηAddνUnit) : ℝ) - (T.nary (fun i ↦ (α i).νUnit) : ℝ) ∧
    (pfnBigOplus T Finset.univ α).ν = (T.nary (fun i ↦ (α i).νUnit) : ℝ) := by
  have hμ : (pfnBigOplus T Finset.univ α).μ = (T.toSNorm.nary (fun i ↦ (α i).μUnit) : ℝ) := by
    rw [← PFN.coe_μUnit, pfnBigOplus_fin_μUnit]
  have hν : (pfnBigOplus T Finset.univ α).ν = (T.nary (fun i ↦ (α i).νUnit) : ℝ) := by
    rw [← PFN.coe_νUnit, pfnBigOplus_fin_νUnit]
  have hην : (pfnBigOplus T Finset.univ α).η + (pfnBigOplus T Finset.univ α).ν =
      (T.nary (fun i ↦ (α i).ηAddνUnit) : ℝ) := by
    rw [← PFN.coe_ηAddνUnit, pfnBigOplus_fin_ηAddνUnit]
  exact ⟨hμ, by linarith, hν⟩

/-- Unit-interval positive degree of an $n$-ary PFN product equals the $n$-ary t-norm. -/
theorem pfnBigOtimes_fin_μUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOtimes T Finset.univ α).μUnit = T.nary (fun i ↦ (α i).μUnit) := by
  rw [← compl_νUnit, pfnBigOtimes_compl, pfnBigOplus_fin_νUnit]; simp only [compl_νUnit]

/-- Unit-interval negative degree of an $n$-ary PFN product equals the $n$-ary dual t-conorm. -/
theorem pfnBigOtimes_fin_νUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOtimes T Finset.univ α).νUnit = T.toSNorm.nary (fun i ↦ (α i).νUnit) := by
  rw [← compl_μUnit, pfnBigOtimes_compl, pfnBigOplus_fin_μUnit]; simp only [compl_μUnit]

/-- Unit-interval neutral-plus-positive degree of an $n$-ary PFN product equals the $n$-ary
t-norm. -/
theorem pfnBigOtimes_fin_ηAddμUnit (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOtimes T Finset.univ α).ηAddμUnit = T.nary (fun i ↦ (α i).ηAddμUnit) := by
  rw [← compl_ηAddνUnit, pfnBigOtimes_compl, pfnBigOplus_fin_ηAddνUnit]
  simp only [compl_ηAddνUnit]

/-- Closed-form $n$-ary PFN multiplication formula in terms of $T^{(n)}$ and $(T^*)^{(n)}$. -/
theorem pfnBigOtimes_fin_formula (T : TNorm) {n : ℕ} (α : Fin n → PFN) :
    (pfnBigOtimes T Finset.univ α).μ = (T.nary (fun i ↦ (α i).μUnit) : ℝ) ∧
    (pfnBigOtimes T Finset.univ α).η =
      (T.nary (fun i ↦ (α i).ηAddμUnit) : ℝ) - (T.nary (fun i ↦ (α i).μUnit) : ℝ) ∧
    (pfnBigOtimes T Finset.univ α).ν = (T.toSNorm.nary (fun i ↦ (α i).νUnit) : ℝ) := by
  have hμ : (pfnBigOtimes T Finset.univ α).μ = (T.nary (fun i ↦ (α i).μUnit) : ℝ) := by
    rw [← PFN.coe_μUnit, pfnBigOtimes_fin_μUnit]
  have hν : (pfnBigOtimes T Finset.univ α).ν = (T.toSNorm.nary (fun i ↦ (α i).νUnit) : ℝ) := by
    rw [← PFN.coe_νUnit, pfnBigOtimes_fin_νUnit]
  have hημ : (pfnBigOtimes T Finset.univ α).η + (pfnBigOtimes T Finset.univ α).μ =
      (T.nary (fun i ↦ (α i).ηAddμUnit) : ℝ) := by
    rw [← PFN.coe_ηAddμUnit, pfnBigOtimes_fin_ηAddμUnit]
  exact ⟨hμ, by linarith, hν⟩

/-- Unit-interval positive degree of `pfnBigOplus` expressed via any strict additive generator. -/
theorem pfnBigOplus_μUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOplus T s f).μUnit = dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).μUnit) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pfnBigOplus_empty, zero_μUnit, Finset.sum_empty, dualStrictGenInv_zero]
  | insert a s ha ih =>
    rw [pfnBigOplus_insert T ha, pfnOplus_μUnit, toSNorm_eq_dualStrictGenInv hτ hg, ih,
      apply_dualStrictGenInv hτ, Finset.sum_insert ha]

/-- Unit-interval negative degree of `pfnBigOplus` expressed via any strict additive generator. -/
theorem pfnBigOplus_νUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOplus T s f).νUnit = strictGenInv hτ (∑ i ∈ s, τ (f i).νUnit) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pfnBigOplus_empty, zero_νUnit, Finset.sum_empty, strictGenInv_zero]
  | insert a s ha ih =>
    rw [pfnBigOplus_insert T ha, pfnOplus_νUnit, tNorm_eq_strictGenInv hτ hg, ih,
      apply_strictGenInv hτ, Finset.sum_insert ha]

/-- Unit-interval neutral-plus-negative degree of `pfnBigOplus` via any strict generator. -/
theorem pfnBigOplus_ηAddνUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOplus T s f).ηAddνUnit = strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddνUnit) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pfnBigOplus_empty, zero_ηAddνUnit, Finset.sum_empty, strictGenInv_zero]
  | insert a s ha ih =>
    rw [pfnBigOplus_insert T ha, pfnOplus_ηAddνUnit, tNorm_eq_strictGenInv hτ hg, ih,
      apply_strictGenInv hτ, Finset.sum_insert ha]

/-- Additive-generator coordinate formulas for finite iterated PFN sums over any `Finset`. -/
theorem pfnBigOplus_generator_formula {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOplus T s f).μ =
      (dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).μUnit) : ℝ) ∧
    (pfnBigOplus T s f).η =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddνUnit) : ℝ) -
        (strictGenInv hτ (∑ i ∈ s, τ (f i).νUnit) : ℝ) ∧
    (pfnBigOplus T s f).ν = (strictGenInv hτ (∑ i ∈ s, τ (f i).νUnit) : ℝ) ∧
    (pfnBigOplus T s f).η + (pfnBigOplus T s f).ν =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddνUnit) : ℝ) := by
  have hμ : (pfnBigOplus T s f).μ =
      (dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).μUnit) : ℝ) := by
    rw [← PFN.coe_μUnit, pfnBigOplus_μUnit_generator hτ hg]
  have hν : (pfnBigOplus T s f).ν = (strictGenInv hτ (∑ i ∈ s, τ (f i).νUnit) : ℝ) := by
    rw [← PFN.coe_νUnit, pfnBigOplus_νUnit_generator hτ hg]
  have hην : (pfnBigOplus T s f).η + (pfnBigOplus T s f).ν =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddνUnit) : ℝ) := by
    rw [← PFN.coe_ηAddνUnit, pfnBigOplus_ηAddνUnit_generator hτ hg]
  exact ⟨hμ, by linarith, hν, hην⟩

/-- Unit-interval positive degree of `pfnBigOtimes` expressed via any strict additive generator. -/
theorem pfnBigOtimes_μUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOtimes T s f).μUnit = strictGenInv hτ (∑ i ∈ s, τ (f i).μUnit) := by
  rw [← compl_νUnit, pfnBigOtimes_compl, pfnBigOplus_νUnit_generator hτ hg]; simp only [compl_νUnit]

/-- Unit-interval negative degree of `pfnBigOtimes` expressed via any strict additive generator. -/
theorem pfnBigOtimes_νUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOtimes T s f).νUnit = dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).νUnit) := by
  rw [← compl_μUnit, pfnBigOtimes_compl, pfnBigOplus_μUnit_generator hτ hg]; simp only [compl_μUnit]

/-- Unit-interval neutral-plus-positive degree of `pfnBigOtimes` via any strict generator. -/
theorem pfnBigOtimes_ηAddμUnit_generator {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOtimes T s f).ηAddμUnit = strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddμUnit) := by
  rw [← compl_ηAddνUnit, pfnBigOtimes_compl, pfnBigOplus_ηAddνUnit_generator hτ hg]
  simp only [compl_ηAddνUnit]

/-- Additive-generator coordinate formulas for finite iterated PFN products over any `Finset`. -/
theorem pfnBigOtimes_generator_formula {ι : Type*} {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (s : Finset ι) (f : ι → PFN) :
    (pfnBigOtimes T s f).μ = (strictGenInv hτ (∑ i ∈ s, τ (f i).μUnit) : ℝ) ∧
    (pfnBigOtimes T s f).η =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (∑ i ∈ s, τ (f i).μUnit) : ℝ) ∧
    (pfnBigOtimes T s f).ν =
      (dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).νUnit) : ℝ) ∧
    (pfnBigOtimes T s f).η + (pfnBigOtimes T s f).μ =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddμUnit) : ℝ) := by
  have hμ : (pfnBigOtimes T s f).μ = (strictGenInv hτ (∑ i ∈ s, τ (f i).μUnit) : ℝ) := by
    rw [← PFN.coe_μUnit, pfnBigOtimes_μUnit_generator hτ hg]
  have hν : (pfnBigOtimes T s f).ν =
      (dualStrictGenInv hτ (∑ i ∈ s, dualStrictGen τ (f i).νUnit) : ℝ) := by
    rw [← PFN.coe_νUnit, pfnBigOtimes_νUnit_generator hτ hg]
  have hημ : (pfnBigOtimes T s f).η + (pfnBigOtimes T s f).μ =
      (strictGenInv hτ (∑ i ∈ s, τ (f i).ηAddμUnit) : ℝ) := by
    rw [← PFN.coe_ηAddμUnit, pfnBigOtimes_ηAddμUnit_generator hτ hg]
  exact ⟨hμ, by linarith, hν, hημ⟩

/-- Constant-input $n$-ary PFN addition reduces to scalar multiplication by $n$ for $n \ge 1$. -/
theorem pfnBigOplus_fin_const (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 1 ≤ n) (α : PFN) :
    pfnBigOplus T Finset.univ (fun _ : Fin n ↦ α) = pfnSmul T hT (n : ℝ) α := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa using pfnBigOplus_const T hT hne α

/-- Constant-input $n$-ary PFN multiplication reduces to the $n$-th power for $n \ge 1$. -/
theorem pfnBigOtimes_fin_const (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 1 ≤ n) (α : PFN) :
    pfnBigOtimes T Finset.univ (fun _ : Fin n ↦ α) = pfnPow T hT (n : ℝ) α := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simpa using pfnBigOtimes_const T hT hne α

end Papers.arxiv_2301_01192

end
