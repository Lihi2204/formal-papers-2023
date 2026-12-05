module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Ovsienko, Emmanuel Pedon,
   "Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
   Somos-Gale-Robinson sequences", arXiv:2312.17009, https://arxiv.org/abs/2312.17009, DOI:
   https://doi.org/10.1016/j.aam.2024.102788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Modular.FreeProduct
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2312_17009.QReal

/-!
# Regular Continued Fractions and $\mathrm{PSL}(2, \mathbb{Z})$-Invariance for $q$-Reals

Formalization of the regular continued-fraction $q$-deformation and projective modular invariance
of $q$-deformed real numbers from Valentin Ovsienko and Emmanuel Pedon, *Continued fractions for
$q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and Somos-Gale-Robinson sequences*
(`main.tex`, Section 2, Subsections 2.1--2.2).

Building on `Papers.arxiv_2312_17009.qRealLaurent` and `Papers.arxiv_2312_17009.qRealSeries`
from `QReal.lean` , this module
establishes:
1. The reciprocal $q$-integers $[n]_{q^{-1}} = q^{1 - n} [n]_q$, unit-fraction evaluation
   $[1 / n]_q = [n]_{q^{-1}}^{-1}$, the two-step regular continued-fraction recurrence, finite
   regular continued-fraction evaluation, and coefficientwise stabilization of finite regular
   $q$-convergents for irrational real numbers.
2. The deformed modular generators $T_q, S_q \in \mathrm{GL}(2, \mathbb{Z}[q, q^{-1}])$, the
   projective relations $S_q^2 = (T_q S_q)^3 = 1$ in $\mathrm{PGL}(2, \mathbb{Z}[q, q^{-1}])$, the
   representation $\rho : \mathrm{PSL}(2, \mathbb{Z}) \to \mathrm{PGL}(2, \mathbb{Z}[q, q^{-1}])$,
   the linear-fractional actions on $\mathbb{R} \cup \{\infty\}$ and
   $\mathbb{Q}((q)) \cup \{\infty\}$, and full $\mathrm{PSL}(2, \mathbb{Z})$-equivariance.

## Main declarations

- `Papers.arxiv_2312_17009.qRecipInt` , `Papers.arxiv_2312_17009.isUnit_qRecipInt` ,
  `Papers.arxiv_2312_17009.qRealLaurent_one_div_nat` :
  reciprocal $q$-integers $[n]_{q^{-1}}$ and evaluation $[1/n]_q = [n]_{q^{-1}}^{-1}$.
- `Papers.arxiv_2312_17009.qRealLaurent_regCF_two_step` ,
  `Papers.arxiv_2312_17009.regCFEvalReal` , `Papers.arxiv_2312_17009.regCFEvalQ` ,
  `Papers.arxiv_2312_17009.regCFEvalQDual` ,
  `Papers.arxiv_2312_17009.qRealLaurent_regCFEvalReal` , `Papers.arxiv_2312_17009.regCFNext` ,
  `Papers.arxiv_2312_17009.regCFIter` , `Papers.arxiv_2312_17009.regCFSeq` ,
  `Papers.arxiv_2312_17009.regCFConvReal` , `Papers.arxiv_2312_17009.regCFConvQ` ,
  `Papers.arxiv_2312_17009.regCFConvQ_eq_qRealLaurent` ,
  `Papers.arxiv_2312_17009.coeff_regCFConvQ_eq_of_lt` : regular
  continued-fraction $q$-deformation and irrational convergent stabilization.
- `Papers.arxiv_2312_17009.TqMat` , `Papers.arxiv_2312_17009.SqMat` ,
  `Papers.arxiv_2312_17009.PGL2LaurentInt` , `Papers.arxiv_2312_17009.TqPGL` ,
  `Papers.arxiv_2312_17009.SqPGL` , `Papers.arxiv_2312_17009.SqPGL_sq` ,
  `Papers.arxiv_2312_17009.TqPGL_mul_SqPGL_pow_three` ,
  `Papers.arxiv_2312_17009.qModularRep` : deformed modular matrices and $\mathrm{PSL}(2,
  \mathbb{Z})$
  representation into $\mathrm{PGL}(2, \mathbb{Z}[q, q^{-1}])$.
- `Papers.arxiv_2312_17009.projLiftVec` , `Papers.arxiv_2312_17009.projOfVec` ,
  `Papers.arxiv_2312_17009.instMulActionGL2Option` ,
  `Papers.arxiv_2312_17009.instMulActionPGL2Option`, `Papers.arxiv_2312_17009.psl2zToPGL2Real`,
  `Papers.arxiv_2312_17009.instMulActionPSL2ZOptionReal` ,
  `Papers.arxiv_2312_17009.intToRatLaurent` ,
  `Papers.arxiv_2312_17009.laurentPolyToRatLaurent` ,
  `Papers.arxiv_2312_17009.pgl2LaurentIntToRat` ,
  `Papers.arxiv_2312_17009.instMulActionPGL2LaurentIntOptionLaurentRat` ,
  `Papers.arxiv_2312_17009.qRealProj` ,
  `Papers.arxiv_2312_17009.qRealProj_smul`: projective linear-fractional actions and full
  $\mathrm{PSL}(2, \mathbb{Z})$-equivariance of $q$-deformed real numbers.

## Source correspondence

- `main.tex`, Section 2:
  - Definition 2.1 & Eq. `(2.2)`:
    `Papers.arxiv_2312_17009.qRecipInt`, `Papers.arxiv_2312_17009.qRealLaurent_one_div_nat`,
    `Papers.arxiv_2312_17009.qRealLaurent_regCF_two_step` ,
    `Papers.arxiv_2312_17009.qRealLaurent_regCFEvalReal` ,
    `Papers.arxiv_2312_17009.coeff_regCFConvQ_eq_of_lt`.
  - Subsection 2.2, Eq. `(2.4)`, Eq. `(2.5)`:
    `Papers.arxiv_2312_17009.TqMat` , `Papers.arxiv_2312_17009.SqMat` ,
    `Papers.arxiv_2312_17009.PGL2LaurentInt` , `Papers.arxiv_2312_17009.TqPGL` ,
    `Papers.arxiv_2312_17009.SqPGL` , `Papers.arxiv_2312_17009.qModularRep` ,
    `Papers.arxiv_2312_17009.qRealProj` ,
    `Papers.arxiv_2312_17009.qRealProj_smul`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial PowerSeries MatrixGroups

namespace Papers.arxiv_2312_17009

/-! ### Regular Continued-Fraction $q$-Deformation and Stabilization -/

/-- Reciprocal $q$-integer $[n]_{q^{-1}} = q^{1 - n} [n]_q$ in `HahnSeries ℤ ℤ`. -/
noncomputable def qRecipInt (n : ℕ) : HahnSeries ℤ ℤ :=
  ((qUnit ^ (1 - (n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
    QAnalogue.signedQInt qUnit (n : ℤ)

/-- Definitional unfolding of `qRecipInt`. -/
theorem qRecipInt_def (n : ℕ) :
    qRecipInt n =
      ((qUnit ^ (1 - (n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        QAnalogue.signedQInt qUnit (n : ℤ) := by rfl

@[simp, grind =]
theorem qRecipInt_zero : qRecipInt 0 = 0 := by simp [qRecipInt_def, QAnalogue.signedQInt_zero]

@[simp, grind =]
theorem qRecipInt_one : qRecipInt 1 = 1 := by simp [qRecipInt_def, QAnalogue.signedQInt_one]

private lemma neg_ringInverse_neg {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    -Ring.inverse (-u) = Ring.inverse u := by
  calc
    -Ring.inverse (-u)
      = (-Ring.inverse (-u)) * (u * Ring.inverse u) := by
        rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = (Ring.inverse (-u) * (-u)) * Ring.inverse u := by ring
    _ = Ring.inverse u := by rw [Ring.inverse_mul_cancel (-u) hu.neg, one_mul]

private lemma ringInverse_sub_ringInverse {R : Type*} [CommRing R] {u v : R}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u - Ring.inverse v = (v - u) * Ring.inverse u * Ring.inverse v := by
  calc
    Ring.inverse u - Ring.inverse v
      = (v * Ring.inverse v) * Ring.inverse u - (u * Ring.inverse u) * Ring.inverse v := by
        rw [Ring.mul_inverse_cancel _ hv, Ring.mul_inverse_cancel _ hu, one_mul, one_mul]
    _ = (v - u) * Ring.inverse u * Ring.inverse v := by ring

private lemma constantCoeff_ringInverse_eq_one {u : ℤ⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have hunit : IsUnit u := by rw [PowerSeries.isUnit_iff_constantCoeff, hu]; exact isUnit_one
  have hm := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hunit)
  rwa [map_mul, hu, one_mul, map_one] at hm

private lemma neg_qUnit_mul_qRealLaurent_neg_nat (n : ℕ) :
    -(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-(n : ℝ)) = qRecipInt n := by
  have hcast : -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hpow : (qUnit : HahnSeries ℤ ℤ) *
      ((qUnit ^ (-(n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
      ((qUnit ^ (1 - (n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
    rw [← Units.val_mul, ← zpow_one_add, sub_eq_add_neg]
  rw [hcast, qRealLaurent_intCast, QAnalogue.signedQInt_neg, qRecipInt_def, ← hpow]; ring

/-- For `1 ≤ n`, `qRecipInt n` is a unit in `HahnSeries ℤ ℤ`. -/
theorem isUnit_qRecipInt {n : ℕ} (hn : 1 ≤ n) : IsUnit (qRecipInt n) := by
  rw [← neg_qUnit_mul_qRealLaurent_neg_nat]
  exact qUnit.isUnit.neg.mul
    (isUnit_qRealLaurent (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))))

/-- Reciprocal unit-fraction formula `[1/n]_q = [n]_{q⁻¹}⁻¹` in `HahnSeries ℤ ℤ` for `1 ≤ n`. -/
theorem qRealLaurent_one_div_nat {n : ℕ} (hn : 1 ≤ n) :
    qRealLaurent (1 / (n : ℝ)) = Ring.inverse (qRecipInt n) := by
  have hne : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hq : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-(n : ℝ)) = -qRecipInt n := by
    linear_combination -(neg_qUnit_mul_qRealLaurent_neg_nat n)
  rw [show (1 : ℝ) / (n : ℝ) = -(-(n : ℝ))⁻¹ by rw [one_div, inv_neg, neg_neg],
    qRealLaurent_neg_inv hne, hq, neg_ringInverse_neg (isUnit_qRecipInt hn)]

private lemma neg_qUnit_mul_qRealLaurent_neg_add (a₂ : ℕ) (y : ℝ) :
    -(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-((a₂ : ℝ) + y)) =
      qRecipInt a₂ +
        ((qUnit ^ (-(a₂ : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          (-(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-y)) := by
  have h0 := neg_qUnit_mul_qRealLaurent_neg_nat a₂
  rw [show -((a₂ : ℝ)) = ((-(a₂ : ℤ) : ℤ) : ℝ) by push_cast; ring, qRealLaurent_intCast] at h0
  rw [show -((a₂ : ℝ) + y) = (-y) + ((-(a₂ : ℤ) : ℤ) : ℝ) by push_cast; ring,
    qRealLaurent_add_int, ← h0]; ring

private lemma qRealLaurent_add_inv (a₁ : ℤ) {w : ℝ} (hw : w ≠ 0) :
    qRealLaurent ((a₁ : ℝ) + w⁻¹) =
      QAnalogue.signedQInt qUnit a₁ +
        ((qUnit ^ a₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (-(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-w)) := by
  have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
  have hu : IsUnit (-(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-w)) :=
    qUnit.isUnit.neg.mul (isUnit_qRealLaurent hnw)
  have hneg : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-w) =
      -(-(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-w)) := by ring
  rw [show (a₁ : ℝ) + w⁻¹ = (-(-w)⁻¹) + (a₁ : ℝ) by rw [inv_neg, neg_neg, add_comm],
    qRealLaurent_add_int, qRealLaurent_neg_inv hnw, hneg, neg_ringInverse_neg hu, add_comm]

private lemma neg_qUnit_mul_qRealLaurent_neg_inv {y : ℝ} (hy : y ≠ 0) :
    -(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-y⁻¹) = Ring.inverse (qRealLaurent y) := by
  rw [qRealLaurent_neg_inv hy, Ring.inverse_mul (Or.inl qUnit.isUnit)]
  calc
    -(qUnit : HahnSeries ℤ ℤ) *
        (-(Ring.inverse (qRealLaurent y) * Ring.inverse (qUnit : HahnSeries ℤ ℤ)))
      = ((qUnit : HahnSeries ℤ ℤ) * Ring.inverse (qUnit : HahnSeries ℤ ℤ)) *
          Ring.inverse (qRealLaurent y) := by ring
    _ = Ring.inverse (qRealLaurent y) := by rw [Ring.mul_inverse_cancel _ qUnit.isUnit, one_mul]

/-- Two-step regular continued-fraction recurrence for `qRealLaurent`: for `a₁ : ℤ`, `1 ≤ a₂`,
and `0 < x''`, `[a₁ + 1 / (a₂ + 1 / x'')]_q = [a₁]_q + q^{a₁} ([a₂]_{q⁻¹} + q^{-a₂} [x'']_q⁻¹)⁻¹`.
-/
theorem qRealLaurent_regCF_two_step (a₁ : ℤ) {a₂ : ℕ} (ha₂ : 1 ≤ a₂) {x'' : ℝ} (hx'' : 0 < x'') :
    qRealLaurent ((a₁ : ℝ) + ((a₂ : ℝ) + x''⁻¹)⁻¹) =
      QAnalogue.signedQInt qUnit a₁ +
        ((qUnit ^ a₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse
            (qRecipInt a₂ +
              ((qUnit ^ (-(a₂ : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
                Ring.inverse (qRealLaurent x'')) := by
  have hw_pos : 0 < (a₂ : ℝ) + x''⁻¹ :=
    add_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr hx'')
  rw [qRealLaurent_add_inv a₁ (ne_of_gt hw_pos), neg_qUnit_mul_qRealLaurent_neg_add,
    neg_qUnit_mul_qRealLaurent_neg_inv (ne_of_gt hx'')]

/-- Finite regular continued-fraction evaluator `[a₁, as₀, as₁, ...]` in `ℝ`. -/
noncomputable def regCFEvalReal : ℤ → List ℕ → ℝ
  | a, [] => (a : ℝ)
  | a, b :: bs => (a : ℝ) + (regCFEvalReal (b : ℤ) bs)⁻¹

@[simp, grind =]
theorem regCFEvalReal_nil (a : ℤ) : regCFEvalReal a [] = (a : ℝ) := by rfl

@[simp, grind =]
theorem regCFEvalReal_cons (a : ℤ) (b : ℕ) (bs : List ℕ) :
    regCFEvalReal a (b :: bs) = (a : ℝ) + (regCFEvalReal (b : ℤ) bs)⁻¹ := by rfl

private lemma one_le_regCFEvalReal {a : ℕ} {as : List ℕ} (ha : 1 ≤ a) (has : ∀ d ∈ as, 1 ≤ d) :
    1 ≤ regCFEvalReal (a : ℤ) as := by
  induction as generalizing a with
  | nil => rw [regCFEvalReal_nil]; exact_mod_cast ha
  | cons b bs ih =>
    have hge := ih (has b List.mem_cons_self) fun d hd ↦ has d (List.mem_cons_of_mem b hd)
    have hinv : 0 ≤ (regCFEvalReal (b : ℤ) bs)⁻¹ := inv_nonneg.mpr (by linarith)
    have ha1 : (1 : ℝ) ≤ ((a : ℤ) : ℝ) := by exact_mod_cast ha
    rw [regCFEvalReal_cons]; linarith

private noncomputable def regCFEvalQAux : Bool → ℤ → List ℕ → HahnSeries ℤ ℤ
  | false, a, [] => QAnalogue.signedQInt qUnit a
  | false, a, b :: bs =>
    QAnalogue.signedQInt qUnit a +
      ((qUnit ^ a : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        Ring.inverse (regCFEvalQAux true (b : ℤ) bs)
  | true, a, [] => qRecipInt a.toNat
  | true, a, b :: bs =>
    qRecipInt a.toNat +
      ((qUnit ^ (-a) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        Ring.inverse (regCFEvalQAux false (b : ℤ) bs)

/-- Finite regular $q$-continued-fraction evaluator `[a₁, as₀, ...]_q` in `HahnSeries ℤ ℤ`. -/
noncomputable def regCFEvalQ (a₁ : ℤ) (as : List ℕ) : HahnSeries ℤ ℤ :=
  regCFEvalQAux false a₁ as

/-- Dual (even-position) finite regular $q$-continued-fraction evaluator in `HahnSeries ℤ ℤ`. -/
noncomputable def regCFEvalQDual (a₂ : ℕ) (as : List ℕ) : HahnSeries ℤ ℤ :=
  regCFEvalQAux true (a₂ : ℤ) as

@[simp, grind =]
theorem regCFEvalQ_nil (a₁ : ℤ) : regCFEvalQ a₁ [] = QAnalogue.signedQInt qUnit a₁ := by rfl

@[simp, grind =]
theorem regCFEvalQ_cons (a₁ : ℤ) (a₂ : ℕ) (as : List ℕ) :
    regCFEvalQ a₁ (a₂ :: as) =
      QAnalogue.signedQInt qUnit a₁ +
        ((qUnit ^ a₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (regCFEvalQDual a₂ as) := by rfl

@[simp, grind =]
theorem regCFEvalQDual_nil (a₂ : ℕ) : regCFEvalQDual a₂ [] = qRecipInt a₂ := by
  simp [regCFEvalQDual, regCFEvalQAux]

@[simp, grind =]
theorem regCFEvalQDual_cons (a₂ a₃ : ℕ) (as : List ℕ) :
    regCFEvalQDual a₂ (a₃ :: as) =
      qRecipInt a₂ +
        ((qUnit ^ (-(a₂ : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (regCFEvalQ (a₃ : ℤ) as) := by
  simp [regCFEvalQDual, regCFEvalQ, regCFEvalQAux]

private lemma regCFEvalQ_mutual {as : List ℕ} (has : ∀ d ∈ as, 1 ≤ d) :
    (∀ a₂ : ℕ, 1 ≤ a₂ →
      regCFEvalQDual a₂ as =
        -(qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-regCFEvalReal (a₂ : ℤ) as)) ∧
    (∀ a₁ : ℤ, qRealLaurent (regCFEvalReal a₁ as) = regCFEvalQ a₁ as) := by
  induction as with
  | nil =>
    refine ⟨fun a₂ _ ↦ by
      rw [regCFEvalQDual_nil, regCFEvalReal_nil, Int.cast_natCast,
        neg_qUnit_mul_qRealLaurent_neg_nat],
      fun a₁ ↦ by rw [regCFEvalReal_nil, regCFEvalQ_nil, qRealLaurent_intCast]⟩
  | cons b bs ih =>
    have hb : 1 ≤ b := has b List.mem_cons_self
    have hbs : ∀ d ∈ bs, 1 ≤ d := fun d hd ↦ has d (List.mem_cons_of_mem b hd)
    obtain ⟨ih_dual, ih_primal⟩ := ih hbs
    have hw_ne : regCFEvalReal (b : ℤ) bs ≠ 0 := by linarith [one_le_regCFEvalReal hb hbs]
    refine ⟨fun a₂ _ ↦ ?_, fun a₁ ↦ ?_⟩
    · rw [regCFEvalQDual_cons, ← ih_primal (b : ℤ), regCFEvalReal_cons, Int.cast_natCast,
        neg_qUnit_mul_qRealLaurent_neg_add, neg_qUnit_mul_qRealLaurent_neg_inv hw_ne]
    · rw [regCFEvalReal_cons, qRealLaurent_add_inv a₁ hw_ne, ← ih_dual b hb, regCFEvalQ_cons]

/-- Any finite regular continued fraction `x = [a₁, as₀, ..., asₘ₋₁]` with positive partial
denominators `1 ≤ d` for all `d ∈ as` evaluates under `qRealLaurent` to `regCFEvalQ a₁ as`. -/
theorem qRealLaurent_regCFEvalReal (a₁ : ℤ) {as : List ℕ} (has : ∀ d ∈ as, 1 ≤ d) :
    qRealLaurent (regCFEvalReal a₁ as) = regCFEvalQ a₁ as :=
  (regCFEvalQ_mutual has).2 a₁

/-- Standard floor continued-fraction remainder `(x - ⌊x⌋)⁻¹` on `ℝ`. -/
noncomputable def regCFNext (x : ℝ) : ℝ := (x - (⌊x⌋ : ℝ))⁻¹

/-- Definitional unfolding of `regCFNext`. -/
theorem regCFNext_def (x : ℝ) : regCFNext x = (x - (⌊x⌋ : ℝ))⁻¹ := by rfl

/-- Iterated floor continued-fraction remainder sequence on `ℝ`. -/
noncomputable def regCFIter : ℝ → ℕ → ℝ
  | x, 0 => x
  | x, k + 1 => regCFIter (regCFNext x) k

@[simp, grind =]
theorem regCFIter_zero (x : ℝ) : regCFIter x 0 = x := by rfl

@[simp, grind =]
theorem regCFIter_succ (x : ℝ) (k : ℕ) : regCFIter x (k + 1) = regCFIter (regCFNext x) k := by rfl

/-- Standard floor continued-fraction digit sequence `a_k(x) = ⌊regCFIter x k⌋` of `x : ℝ`. -/
noncomputable def regCFSeq (x : ℝ) (k : ℕ) : ℤ := ⌊regCFIter x k⌋

/-- Definitional unfolding of `regCFSeq`. -/
theorem regCFSeq_def (x : ℝ) (k : ℕ) : regCFSeq x k = ⌊regCFIter x k⌋ := by rfl

@[simp, grind =]
theorem regCFSeq_zero (x : ℝ) : regCFSeq x 0 = ⌊x⌋ := by rfl

@[simp, grind =]
theorem regCFSeq_succ (x : ℝ) (k : ℕ) : regCFSeq x (k + 1) = regCFSeq (regCFNext x) k := by rfl

/-- The `N`-th real convergent of the standard floor continued fraction of `x : ℝ`. -/
noncomputable def regCFConvReal (x : ℝ) (N : ℕ) : ℝ :=
  regCFEvalReal (regCFSeq x 0) (List.ofFn fun i : Fin N ↦ (regCFSeq x (i.1 + 1)).toNat)

/-- Definitional unfolding of `regCFConvReal`. -/
theorem regCFConvReal_def (x : ℝ) (N : ℕ) :
    regCFConvReal x N =
      regCFEvalReal (regCFSeq x 0) (List.ofFn fun i : Fin N ↦ (regCFSeq x (i.1 + 1)).toNat) := by
  rfl

/-- The `N`-th regular $q$-continued-fraction convergent of `x : ℝ` in `HahnSeries ℤ ℤ`. -/
noncomputable def regCFConvQ (x : ℝ) (N : ℕ) : HahnSeries ℤ ℤ :=
  regCFEvalQ (regCFSeq x 0) (List.ofFn fun i : Fin N ↦ (regCFSeq x (i.1 + 1)).toNat)

/-- Definitional unfolding of `regCFConvQ`. -/
theorem regCFConvQ_def (x : ℝ) (N : ℕ) :
    regCFConvQ x N =
      regCFEvalQ (regCFSeq x 0) (List.ofFn fun i : Fin N ↦ (regCFSeq x (i.1 + 1)).toNat) := by rfl

private lemma one_lt_regCFNext {x : ℝ} (hx : Irrational x) : 1 < regCFNext x := by
  have hlt : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx.ne_int ⌊x⌋ heq.symm
  exact one_lt_inv₀ (sub_pos.mpr hlt) |>.mpr (by linarith [Int.lt_floor_add_one x])

private lemma irrational_regCFNext {x : ℝ} (hx : Irrational x) : Irrational (regCFNext x) :=
  (hx.sub_intCast ⌊x⌋).inv

private lemma eq_floor_add_inv_regCFNext (x : ℝ) :
    x = (regCFSeq x 0 : ℝ) + (regCFNext x)⁻¹ := by
  rw [regCFSeq_zero, regCFNext_def, inv_inv]; ring

private lemma one_lt_regCFIter_succ {x : ℝ} (hx : Irrational x) (k : ℕ) :
    1 < regCFIter x (k + 1) := by
  induction k generalizing x with
  | zero => exact one_lt_regCFNext hx
  | succ k ih => exact ih (irrational_regCFNext hx)

private lemma one_le_regCFSeq_succ_toNat {x : ℝ} (hx : Irrational x) (k : ℕ) :
    1 ≤ (regCFSeq x (k + 1)).toNat := by
  have h1 : (1 : ℤ) ≤ ⌊regCFIter x (k + 1)⌋ := by
    rw [Int.le_floor, Int.cast_one]; exact (one_lt_regCFIter_succ hx k).le
  rw [regCFSeq_def]; omega

/-- For irrational `x`, `regCFConvQ x N` agrees with `qRealLaurent (regCFConvReal x N)`. -/
theorem regCFConvQ_eq_qRealLaurent {x : ℝ} (hx : Irrational x) (N : ℕ) :
    regCFConvQ x N = qRealLaurent (regCFConvReal x N) := by
  symm
  refine qRealLaurent_regCFEvalReal _ fun d hd ↦ ?_
  rw [List.mem_ofFn] at hd; obtain ⟨i, rfl⟩ := hd; exact one_le_regCFSeq_succ_toNat hx i.1

private lemma regCFConvReal_succ {x : ℝ} (hx : Irrational x) (N : ℕ) :
    regCFConvReal x (N + 1) = (regCFSeq x 0 : ℝ) + (regCFConvReal (regCFNext x) N)⁻¹ := by
  have h1 : (1 : ℤ) ≤ regCFSeq x 1 := by
    rw [regCFSeq_def, Int.le_floor, Int.cast_one]; exact (one_lt_regCFIter_succ hx 0).le
  have htoNat : ((regCFSeq x 1).toNat : ℤ) = regCFSeq (regCFNext x) 0 :=
    Int.toNat_of_nonneg (by omega)
  have hcons : (List.ofFn fun i : Fin (N + 1) ↦ (regCFSeq x (i.1 + 1)).toNat) =
      (regCFSeq x 1).toNat ::
        List.ofFn (fun i : Fin N ↦ (regCFSeq (regCFNext x) (i.1 + 1)).toNat) := by
    rw [List.ofFn_succ]; simp only [Fin.val_zero, zero_add, Fin.val_succ, regCFSeq_succ]
  rw [regCFConvReal_def, hcons, regCFEvalReal_cons, htoNat, ← regCFConvReal_def]

private noncomputable def regTwoStepPS (a b : ℕ) (u : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  (QAnalogue.polyQInt ℤ a : ℤ⟦X⟧) +
    (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) *
      Ring.inverse ((PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ b : ℤ⟦X⟧) + Ring.inverse u)

private lemma regTwoStepPS_qRealSeries (a : ℕ) {b : ℕ} (hb : 1 ≤ b) {z : ℝ} (hz : 1 ≤ z) :
    regTwoStepPS a b (qRealSeries z) = qRealSeries ((a : ℝ) + ((b : ℝ) + z⁻¹)⁻¹) := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hx_nonneg : 0 ≤ (a : ℝ) + ((b : ℝ) + z⁻¹)⁻¹ := by positivity
  have hu : IsUnit (qRealSeries z) := isUnit_qRealSeries_of_one_le hz
  let D : ℤ⟦X⟧ :=
    (PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ b : ℤ⟦X⟧) + Ring.inverse (qRealSeries z)
  have hD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D, constantCoeff_ringInverse_eq_one (constantCoeff_qRealSeries_of_one_le hz)]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries hx_nonneg, ← Int.cast_natCast a,
    qRealLaurent_regCF_two_step (a : ℤ) hb hz0]
  change HahnSeries.ofPowerSeries ℤ ℤ
      ((QAnalogue.polyQInt ℤ a : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) * Ring.inverse D) = _
  rw [map_add, map_mul, map_pow, ofPowerSeries_polyQInt, ofPowerSeries_X_eq_qUnit,
    hD.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  congr 1
  have hD_map : HahnSeries.ofPowerSeries ℤ ℤ D =
      ((qUnit ^ (b : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        (qRecipInt b +
          ((qUnit ^ (-(b : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
            Ring.inverse (qRealLaurent z)) := by
    simp only [D, map_add, map_mul, ofPowerSeries_X_eq_qUnit, ofPowerSeries_polyQInt,
      hu.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ),
      ofPowerSeries_qRealSeries (le_trans zero_le_one hz)]
    have hpow1 : ((qUnit ^ (b : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (1 - (b : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
        (qUnit : HahnSeries ℤ ℤ) := by
      rw [← Units.val_mul, ← zpow_add, show (b : ℤ) + (1 - (b : ℤ)) = 1 by omega, zpow_one]
    have hpow2 : ((qUnit ^ (b : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (-(b : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [qRecipInt_def, mul_add, ← mul_assoc, hpow1, ← mul_assoc, hpow2, one_mul]
  have hpow_ab : (qUnit : HahnSeries ℤ ℤ) ^ (a + b) =
      ((qUnit ^ (a : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (b : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Nat.cast_add, zpow_add, Units.val_mul]
  rw [hD_map, Ring.inverse_mul (Or.inl (qUnit ^ (b : ℤ)).isUnit), hpow_ab]
  have hqb := Ring.mul_inverse_cancel _ (qUnit ^ (b : ℤ)).isUnit
  linear_combination
    ((qUnit ^ (a : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
      Ring.inverse (qRecipInt b + ((qUnit ^ (-(b : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        Ring.inverse (qRealLaurent z)) * hqb

private lemma dvd_regTwoStepPS_sub (a b : ℕ) {u v : ℤ⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    {k : ℕ} (hk : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ (u - v)) :
    (PowerSeries.X : ℤ⟦X⟧) ^ (a + b + k) ∣ (regTwoStepPS a b u - regTwoStepPS a b v) := by
  have hu_unit : IsUnit u := by rw [PowerSeries.isUnit_iff_constantCoeff, hu]; exact isUnit_one
  have hv_unit : IsUnit v := by rw [PowerSeries.isUnit_iff_constantCoeff, hv]; exact isUnit_one
  let Du := (PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ b : ℤ⟦X⟧) + Ring.inverse u
  let Dv := (PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ b : ℤ⟦X⟧) + Ring.inverse v
  have hDu : IsUnit Du := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [Du, constantCoeff_ringInverse_eq_one hu]
  have hDv : IsUnit Dv := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [Dv, constantCoeff_ringInverse_eq_one hv]
  obtain ⟨w, hw⟩ := hk
  refine ⟨w * Ring.inverse u * Ring.inverse v * Ring.inverse Du * Ring.inverse Dv, ?_⟩
  change (QAnalogue.polyQInt ℤ a : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) * Ring.inverse Du -
      ((QAnalogue.polyQInt ℤ a : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) * Ring.inverse Dv) = _
  rw [add_sub_add_left_eq_sub, ← mul_sub, ringInverse_sub_ringInverse hDu hDv,
    show Dv - Du = Ring.inverse v - Ring.inverse u by simp [Du, Dv],
    ringInverse_sub_ringInverse hv_unit hu_unit, hw, pow_add]; ring

private lemma one_le_regCFConvReal {z : ℝ} (hz : Irrational z) (hz1 : 1 < z) (M : ℕ) :
    1 ≤ regCFConvReal z M := by
  have hfl : (1 : ℤ) ≤ ⌊z⌋ := by rw [Int.le_floor, Int.cast_one]; exact hz1.le
  have htoNat : ((regCFSeq z 0).toNat : ℤ) = regCFSeq z 0 := by
    rw [regCFSeq_zero]; exact Int.toNat_of_nonneg (by omega)
  rw [regCFConvReal_def, ← htoNat]
  refine one_le_regCFEvalReal (by rw [regCFSeq_zero]; omega) fun d hd ↦ ?_
  rw [List.mem_ofFn] at hd; obtain ⟨i, rfl⟩ := hd; exact one_le_regCFSeq_succ_toNat hz i.1

private lemma pow_dvd_qRealSeries_sub_regCFConvReal :
    ∀ (M : ℕ) {z : ℝ}, Irrational z → 1 < z →
      (PowerSeries.X : ℤ⟦X⟧) ^ (max 1 M) ∣
        (qRealSeries z - qRealSeries (regCFConvReal z M)) := by
  intro M
  induction M using Nat.twoStepInduction with
  | zero =>
    intro z hz hz1
    rw [Nat.max_eq_left (Nat.zero_le 1), pow_one, PowerSeries.X_dvd_iff, map_sub,
      constantCoeff_qRealSeries_of_one_le hz1.le,
      constantCoeff_qRealSeries_of_one_le (one_le_regCFConvReal hz hz1 0), sub_self]
  | one =>
    intro z hz hz1
    rw [max_self, pow_one, PowerSeries.X_dvd_iff, map_sub,
      constantCoeff_qRealSeries_of_one_le hz1.le,
      constantCoeff_qRealSeries_of_one_le (one_le_regCFConvReal hz hz1 1), sub_self]
  | more M ih0 _ =>
    intro z hz hz1
    let z₁ := regCFNext z; let z₂ := regCFNext z₁
    have hz₁ : Irrational z₁ := irrational_regCFNext hz
    have hz₂ : Irrational z₂ := irrational_regCFNext hz₁
    have hz₁_gt : 1 < z₁ := one_lt_regCFNext hz
    have hz₂_gt : 1 < z₂ := one_lt_regCFNext hz₁
    let b₀ : ℕ := (regCFSeq z 0).toNat; let b₁ : ℕ := (regCFSeq z 1).toNat
    have hfl0 : (1 : ℤ) ≤ ⌊z⌋ := by rw [Int.le_floor, Int.cast_one]; exact hz1.le
    have hfl1 : (1 : ℤ) ≤ regCFSeq z 1 := by
      rw [regCFSeq_def, Int.le_floor, Int.cast_one]; exact hz₁_gt.le
    have hb₀ : 1 ≤ b₀ := by dsimp [b₀]; rw [regCFSeq_zero]; omega
    have hb₁ : 1 ≤ b₁ := one_le_regCFSeq_succ_toNat hz 0
    have hb₀_cast : (b₀ : ℝ) = (regCFSeq z 0 : ℝ) := by
      dsimp [b₀]; rw [regCFSeq_zero]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hb₁_cast : (b₁ : ℝ) = (regCFSeq z₁ 0 : ℝ) := by
      dsimp [b₁]; rw [regCFSeq_succ] at hfl1 ⊢; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hz_eq : z = (b₀ : ℝ) + ((b₁ : ℝ) + z₂⁻¹)⁻¹ := by
      rw [hb₀_cast, hb₁_cast, ← eq_floor_add_inv_regCFNext z₁]; exact eq_floor_add_inv_regCFNext z
    have hconv_eq : regCFConvReal z (M + 2) =
        (b₀ : ℝ) + ((b₁ : ℝ) + (regCFConvReal z₂ M)⁻¹)⁻¹ := by
      rw [regCFConvReal_succ hz (M + 1), regCFConvReal_succ hz₁ M, hb₀_cast, hb₁_cast]
    have hsub : qRealSeries z - qRealSeries (regCFConvReal z (M + 2)) =
        regTwoStepPS b₀ b₁ (qRealSeries z₂) -
          regTwoStepPS b₀ b₁ (qRealSeries (regCFConvReal z₂ M)) := by
      rw [regTwoStepPS_qRealSeries b₀ hb₁ hz₂_gt.le,
        regTwoStepPS_qRealSeries b₀ hb₁ (one_le_regCFConvReal hz₂ hz₂_gt M), ← hz_eq, ← hconv_eq]
    rw [hsub]
    exact dvd_trans (pow_dvd_pow _ (by omega : max 1 (M + 2) ≤ b₀ + b₁ + max 1 M))
      (dvd_regTwoStepPS_sub b₀ b₁ (constantCoeff_qRealSeries_of_one_le hz₂_gt.le)
        (constantCoeff_qRealSeries_of_one_le (one_le_regCFConvReal hz₂ hz₂_gt M))
        (ih0 hz₂ hz₂_gt))

/-- Coefficientwise stabilization of finite regular $q$-continued-fraction convergents for any
irrational `x : ℝ`: for every `N ≥ 1` and `d < regCFSeq x 0 + (N - 1)`,
`(regCFConvQ x N).coeff d = (qRealLaurent x).coeff d`. -/
theorem coeff_regCFConvQ_eq_of_lt {x : ℝ} (hx : Irrational x) {N : ℕ} (hN : 1 ≤ N) {d : ℤ}
    (hd : d < regCFSeq x 0 + ((N - 1 : ℕ) : ℤ)) :
    (regCFConvQ x N).coeff d = (qRealLaurent x).coeff d := by
  rw [regCFConvQ_eq_qRealLaurent hx N]
  let a₀ : ℤ := regCFSeq x 0; let x₁ : ℝ := regCFNext x
  have hx₁ : Irrational x₁ := irrational_regCFNext hx
  have hx₁_gt : 1 < x₁ := one_lt_regCFNext hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  cases k with
  | zero =>
    have hx_eq : x = x₁⁻¹ + (a₀ : ℝ) := by rw [add_comm]; exact eq_floor_add_inv_regCFNext x
    have hr_eq : regCFConvReal x 1 = (regCFConvReal x₁ 0)⁻¹ + (a₀ : ℝ) := by
      rw [add_comm]; exact regCFConvReal_succ hx 0
    have hr₁_ge : 1 ≤ regCFConvReal x₁ 0 := one_le_regCFConvReal hx₁ hx₁_gt 0
    change (qRealLaurent (regCFConvReal x 1)).coeff d = (qRealLaurent x).coeff d
    conv_lhs => rw [hr_eq]
    conv_rhs => rw [hx_eq]
    rw [qRealLaurent_add_int, qRealLaurent_add_int,
      ← ofPowerSeries_qRealSeries (inv_nonneg.mpr (by linarith)),
      ← ofPowerSeries_qRealSeries (inv_nonneg.mpr (by linarith)),
      HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_qUnit_zpow_mul, coeff_qUnit_zpow_mul,
      coeff_ofPowerSeries_neg (by omega : d - a₀ < 0),
      coeff_ofPowerSeries_neg (by omega : d - a₀ < 0)]
  | succ M =>
    let x₂ : ℝ := regCFNext x₁
    have hx₂ : Irrational x₂ := irrational_regCFNext hx₁
    have hx₂_gt : 1 < x₂ := one_lt_regCFNext hx₁
    let a₁ : ℕ := (regCFSeq x 1).toNat
    have ha₁ : 1 ≤ a₁ := one_le_regCFSeq_succ_toNat hx 0
    have ha₁_cast : (a₁ : ℝ) = (regCFSeq x₁ 0 : ℝ) := by
      have hfl : (1 : ℤ) ≤ regCFSeq x 1 := by
        rw [regCFSeq_def, Int.le_floor, Int.cast_one]; exact hx₁_gt.le
      dsimp [a₁]; rw [regCFSeq_succ] at hfl ⊢; exact_mod_cast Int.toNat_of_nonneg (by omega)
    let tx : ℝ := ((0 : ℕ) : ℝ) + ((a₁ : ℝ) + x₂⁻¹)⁻¹
    let tr : ℝ := ((0 : ℕ) : ℝ) + ((a₁ : ℝ) + (regCFConvReal x₂ M)⁻¹)⁻¹
    have htx_eq : x = tx + (a₀ : ℝ) := by
      change x = ((0 : ℕ) : ℝ) + ((a₁ : ℝ) + x₂⁻¹)⁻¹ + (a₀ : ℝ)
      rw [Nat.cast_zero, zero_add, ha₁_cast, ← eq_floor_add_inv_regCFNext x₁, add_comm]
      exact eq_floor_add_inv_regCFNext x
    have htr_eq : regCFConvReal x (M + 2) = tr + (a₀ : ℝ) := by
      simp only [tr, Nat.cast_zero, zero_add]
      rw [regCFConvReal_succ hx (M + 1), regCFConvReal_succ hx₁ M, ha₁_cast, add_comm]
    have hr₂_ge : 1 ≤ regCFConvReal x₂ M := one_le_regCFConvReal hx₂ hx₂_gt M
    have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (M + 1) ∣ (qRealSeries tx - qRealSeries tr) := by
      rw [← regTwoStepPS_qRealSeries 0 ha₁ hx₂_gt.le, ← regTwoStepPS_qRealSeries 0 ha₁ hr₂_ge]
      exact dvd_trans (pow_dvd_pow _ (by omega : M + 1 ≤ 0 + a₁ + max 1 M))
        (dvd_regTwoStepPS_sub 0 a₁ (constantCoeff_qRealSeries_of_one_le hx₂_gt.le)
          (constantCoeff_qRealSeries_of_one_le hr₂_ge)
          (pow_dvd_qRealSeries_sub_regCFConvReal M hx₂ hx₂_gt))
    change (qRealLaurent (regCFConvReal x (M + 2))).coeff d = (qRealLaurent x).coeff d
    conv_lhs => rw [htr_eq]
    conv_rhs => rw [htx_eq]
    have htx0 : 0 ≤ tx := by
      change 0 ≤ ((0 : ℕ) : ℝ) + ((a₁ : ℝ) + x₂⁻¹)⁻¹; positivity
    have htr0 : 0 ≤ tr := by
      change 0 ≤ ((0 : ℕ) : ℝ) + ((a₁ : ℝ) + (regCFConvReal x₂ M)⁻¹)⁻¹; positivity
    rw [qRealLaurent_add_int, qRealLaurent_add_int,
      ← ofPowerSeries_qRealSeries htx0, ← ofPowerSeries_qRealSeries htr0,
      HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_qUnit_zpow_mul, coeff_qUnit_zpow_mul]
    congr 1
    by_cases hneg : d - a₀ < 0
    · rw [coeff_ofPowerSeries_neg hneg, coeff_ofPowerSeries_neg hneg]
    · push Not at hneg
      let n : ℕ := (d - a₀).toNat
      have hn_eq : (n : ℤ) = d - a₀ := Int.toNat_of_nonneg hneg
      rw [← hn_eq, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
      have hzero := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (by omega)
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero.symm

/-! ### Deformed Modular Representation and $\mathrm{PSL}(2, \mathbb{Z})$-Equivariance -/

private noncomputable def laurentTUnit : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma laurentT_mul_neg :
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 :=
  laurentTUnit.val_inv

private lemma laurentT_neg_mul :
    (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = 1 :=
  laurentTUnit.inv_val

private noncomputable def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- The deformed translation matrix $T_q = \begin{pmatrix} q & 1 \\ 0 & 1 \end{pmatrix}$ in
`Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)`. -/
noncomputable def TqMat : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) where
  val := mat2 (LaurentPolynomial.T 1) 1 0 1
  inv := mat2 (LaurentPolynomial.T (-1)) (-LaurentPolynomial.T (-1)) 0 1
  val_inv := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, mul_neg, laurentT_mul_neg] <;>
      ring
  inv_val := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, laurentT_neg_mul] <;>
      ring

/-- Explicit matrix entries of `TqMat`. -/
theorem TqMat_apply (i j : Fin 2) :
    (TqMat : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) i j =
      match i, j with | 0, 0 => LaurentPolynomial.T 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by
  rfl

/-- The deformed inversion matrix $S_q = \begin{pmatrix} 0 & -1 \\ q & 0 \end{pmatrix}$ in
`Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)`. -/
noncomputable def SqMat : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) where
  val := mat2 0 (-1) (LaurentPolynomial.T 1) 0
  inv := mat2 0 (LaurentPolynomial.T (-1)) (-1) 0
  val_inv := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, laurentT_mul_neg] <;>
      ring
  inv_val := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, laurentT_neg_mul] <;>
      ring

/-- Explicit matrix entries of `SqMat`. -/
theorem SqMat_apply (i j : Fin 2) :
    (SqMat : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) i j =
      match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => LaurentPolynomial.T 1 | 1, 1 => 0 := by
  rfl

/-- Projective general linear group $\mathrm{PGL}(2, \mathbb{Z}[q, q^{-1}])$ over integer Laurent
polynomials, realized as the quotient of `GL(2, LaurentPolynomial ℤ)` by its center. -/
abbrev PGL2LaurentInt : Type :=
  Matrix.ProjGenLinGroup (Fin 2) (LaurentPolynomial ℤ)

/-- Projective image of `TqMat` in `PGL2LaurentInt`. -/
noncomputable def TqPGL : PGL2LaurentInt := Matrix.ProjGenLinGroup.mk TqMat

/-- Definitional unfolding of `TqPGL`. -/
theorem TqPGL_def : TqPGL = Matrix.ProjGenLinGroup.mk TqMat := by rfl

/-- Projective image of `SqMat` in `PGL2LaurentInt`. -/
noncomputable def SqPGL : PGL2LaurentInt := Matrix.ProjGenLinGroup.mk SqMat

/-- Definitional unfolding of `SqPGL`. -/
theorem SqPGL_def : SqPGL = Matrix.ProjGenLinGroup.mk SqMat := by rfl

/-- Projective involution relation `SqPGL ^ 2 = 1` in `PGL2LaurentInt`. -/
@[simp, grind =]
theorem SqPGL_sq : SqPGL ^ 2 = 1 := by
  have hsq : SqMat ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-laurentTUnit) := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [sq, Units.val_mul, SqMat, mat2, laurentTUnit, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply, Units.val_neg, Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero,
        ↓reduceIte] <;>
      ring
  rw [SqPGL_def, ← map_pow, hsq, Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective order-three relation `(TqPGL * SqPGL) ^ 3 = 1` in `PGL2LaurentInt`. -/
@[simp, grind =]
theorem TqPGL_mul_SqPGL_pow_three : (TqPGL * SqPGL) ^ 3 = 1 := by
  have hcube : (TqMat * SqMat) ^ 3 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (-(laurentTUnit ^ 3)) := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [pow_succ, pow_zero, one_mul, Units.val_mul, TqMat, SqMat, mat2, laurentTUnit,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
        Units.val_neg, Fin.mk_eq_mk, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte] <;>
      ring
  rw [TqPGL_def, SqPGL_def, ← map_mul, ← map_pow, hcube, Matrix.ProjGenLinGroup.mk_scalar]

/-- The deformed modular group representation $\rho : \mathrm{PSL}(2, \mathbb{Z}) \to
\mathrm{PGL}(2, \mathbb{Z}[q, q^{-1}])$ sending `S` to `SqPGL` and `T` to `TqPGL`. -/
noncomputable def qModularRep : PSL(2, ℤ) →* PGL2LaurentInt :=
  ModularGroup.psl2zLift SqPGL (TqPGL * SqPGL) SqPGL_sq TqPGL_mul_SqPGL_pow_three

/-- Definitional unfolding of `qModularRep`. -/
theorem qModularRep_def :
    qModularRep =
      ModularGroup.psl2zLift SqPGL (TqPGL * SqPGL) SqPGL_sq TqPGL_mul_SqPGL_pow_three := by rfl

@[simp, grind =]
theorem qModularRep_coe_S : qModularRep (ModularGroup.S : PSL(2, ℤ)) = SqPGL :=
  ModularGroup.psl2zLift_coe_S _ _ _ _

@[simp, grind =]
theorem qModularRep_coe_T_mul_coe_S :
    qModularRep ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) = TqPGL * SqPGL :=
  ModularGroup.psl2zLift_coe_T_mul_coe_S _ _ _ _

@[simp, grind =]
theorem qModularRep_coe_T : qModularRep (ModularGroup.T : PSL(2, ℤ)) = TqPGL := by
  have hT : (ModularGroup.T : PSL(2, ℤ)) =
      ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
    rw [Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S]
  rw [hT, map_mul, qModularRep_coe_T_mul_coe_S, qModularRep_coe_S, mul_assoc, ← sq, SqPGL_sq,
    mul_one]

section ProjectiveLineAction

/-- Homogeneous coordinate lift `Option K → (Fin 2 → K)` sending `some x` to `(x, 1)` and `none`
(`∞`) to `(1, 0)`. -/
def projLiftVec {K : Type*} [Field K] : Option K → Fin 2 → K
  | some x, 0 => x
  | some _, 1 => 1
  | none, 0 => 1
  | none, 1 => 0

@[simp, grind =]
theorem projLiftVec_some_zero {K : Type*} [Field K] (x : K) :
    projLiftVec (some x) 0 = x := by rfl

@[simp, grind =]
theorem projLiftVec_some_one {K : Type*} [Field K] (x : K) :
    projLiftVec (some x) 1 = 1 := by rfl

@[simp, grind =]
theorem projLiftVec_none_zero {K : Type*} [Field K] :
    projLiftVec (none : Option K) 0 = 1 := by rfl

@[simp, grind =]
theorem projLiftVec_none_one {K : Type*} [Field K] :
    projLiftVec (none : Option K) 1 = 0 := by rfl

/-- Projective projection `(Fin 2 → K) → Option K` sending `(a, b)` to `none` if `b = 0` and
`some (a / b)` otherwise. -/
noncomputable def projOfVec {K : Type*} [Field K] (v : Fin 2 → K) : Option K := by
  classical
  exact if v 1 = 0 then none else some (v 0 / v 1)

/-- Definitional unfolding of `projOfVec`. -/
theorem projOfVec_def {K : Type*} [Field K] (v : Fin 2 → K) [Decidable (v 1 = 0)] :
    projOfVec v = if v 1 = 0 then none else some (v 0 / v 1) := by
  classical
  simp only [projOfVec]
  split_ifs <;> rfl

private lemma projLiftVec_ne_zero {K : Type*} [Field K] (z : Option K) : projLiftVec z ≠ 0 := by
  cases z with
  | none => intro h; exact one_ne_zero (congrFun h 0)
  | some _ => intro h; exact one_ne_zero (congrFun h 1)

private lemma projOfVec_projLiftVec {K : Type*} [Field K] (z : Option K) :
    projOfVec (projLiftVec z) = z := by
  classical
  cases z <;> simp [projOfVec, projLiftVec]

private lemma projOfVec_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (v : Fin 2 → K) :
    projOfVec (c • v) = projOfVec v := by
  classical
  simp only [projOfVec, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with hv1
  · rfl
  · rw [mul_div_mul_left _ _ hc]

private lemma exists_smul_projLiftVec_projOfVec {K : Type*} [Field K] {v : Fin 2 → K}
    (hv : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ v = c • projLiftVec (projOfVec v) := by
  classical
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
    exact ⟨v 0, hv0, by ext i; fin_cases i <;> simp [projOfVec, hv1, projLiftVec]⟩
  · exact ⟨v 1, hv1, by ext i; fin_cases i <;> simp [projOfVec, hv1, projLiftVec,
      mul_div_cancel₀ _ hv1]⟩

/-- Linear-fractional `MulAction` of `Matrix.GeneralLinearGroup (Fin 2) K` on `Option K` over any
field `K`, identifying `none` with the point at infinity. -/
noncomputable scoped instance instMulActionGL2Option {K : Type*} [Field K] :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) K) (Option K) where
  smul g z := projOfVec (g.val.mulVec (projLiftVec z))
  one_smul z := by
    change projOfVec ((1 : Matrix (Fin 2) (Fin 2) K).mulVec (projLiftVec z)) = z
    rw [Matrix.one_mulVec, projOfVec_projLiftVec]
  mul_smul g₁ g₂ z := by
    have hv_ne : g₂.val.mulVec (projLiftVec z) ≠ 0 := by
      intro h0
      have h1 := congrArg (g₂⁻¹.val.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact projLiftVec_ne_zero z h1
    obtain ⟨c, hc, hvc⟩ := exists_smul_projLiftVec_projOfVec hv_ne
    change projOfVec ((g₁.val * g₂.val).mulVec (projLiftVec z)) =
      projOfVec (g₁.val.mulVec (projLiftVec (projOfVec (g₂.val.mulVec (projLiftVec z)))))
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [hvc]
    rw [Matrix.mulVec_smul, projOfVec_smul hc]

/-- Explicit unfolding of the `GL(2, K)` linear-fractional action on `Option K`. -/
theorem gl2_smul_option_eq {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) (z : Option K) :
    g • z = projOfVec (g.val.mulVec (projLiftVec z)) := by rfl

/-- Scalar matrices in `GL(2, K)` act trivially on `Option K`. -/
theorem scalar_smul_option {K : Type*} [Field K] (u : Kˣ) (z : Option K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • z = z := by
  rw [gl2_smul_option_eq]
  have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).val.mulVec (projLiftVec z) =
      (u : K) • projLiftVec z := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hsc, projOfVec_smul u.ne_zero, projOfVec_projLiftVec]

/-- Linear-fractional `MulAction` of `Matrix.ProjGenLinGroup (Fin 2) K` on `Option K` over any
field `K`. -/
noncomputable scoped instance instMulActionPGL2Option {K : Type*} [Field K] :
    MulAction (Matrix.ProjGenLinGroup (Fin 2) K) (Option K) :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul_option

private theorem pgl2_mk_smul_some {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (x : K) [Decidable (g 1 0 * x + g 1 1 = 0)] :
    Matrix.ProjGenLinGroup.mk g • (some x : Option K) =
      if g 1 0 * x + g 1 1 = 0 then none
      else some ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) := by
  classical
  rw [Matrix.ProjGenLinGroup.mk_smul, gl2_smul_option_eq]
  simp [projOfVec, projLiftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem pgl2_mk_smul_none {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 2) K)
    [Decidable (g 1 0 = 0)] :
    Matrix.ProjGenLinGroup.mk g • (none : Option K) =
      if g 1 0 = 0 then none else some (g 0 0 / g 1 0) := by
  classical
  rw [Matrix.ProjGenLinGroup.mk_smul, gl2_smul_option_eq]
  simp [projOfVec, projLiftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end ProjectiveLineAction

/-- Canonical homomorphism `PSL(2, ℤ) →* PGL(2, ℝ)` embedding integral projective matrices into
real projective linear transformations. -/
noncomputable def psl2zToPGL2Real : PSL(2, ℤ) →* Matrix.ProjGenLinGroup (Fin 2) ℝ :=
  (Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ)).comp Matrix.ProjectiveSpecialLinearGroup.toPGL

/-- Linear-fractional `MulAction` of `PSL(2, ℤ)` on `Option ℝ` (`ℝ ∪ {∞}`). -/
noncomputable scoped instance instMulActionPSL2ZOptionReal : MulAction PSL(2, ℤ) (Option ℝ) :=
  MulAction.compHom (Option ℝ) psl2zToPGL2Real

/-- Explicit linear-fractional formula `[M] • (some x) = (r x + v) / (s x + u)` on `Option ℝ`
for any `M : SL(2, ℤ)`. -/
theorem psl2z_mk_smul_some (M : SL(2, ℤ)) (x : ℝ) :
    (M : PSL(2, ℤ)) • (some x : Option ℝ) =
      if (M 1 0 : ℝ) * x + (M 1 1 : ℝ) = 0 then none
      else some (((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * x + (M 1 1 : ℝ))) := by
  change psl2zToPGL2Real (M : PSL(2, ℤ)) • (some x : Option ℝ) = _
  simp only [psl2zToPGL2Real, MonoidHom.comp_apply, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_some]
  rfl

/-- Explicit linear-fractional formula `[M] • none` at infinity on `Option ℝ` for `M : SL(2, ℤ)`. -/
theorem psl2z_mk_smul_none (M : SL(2, ℤ)) :
    (M : PSL(2, ℤ)) • (none : Option ℝ) =
      if (M 1 0 : ℝ) = 0 then none else some ((M 0 0 : ℝ) / (M 1 0 : ℝ)) := by
  change psl2zToPGL2Real (M : PSL(2, ℤ)) • (none : Option ℝ) = _
  simp only [psl2zToPGL2Real, MonoidHom.comp_apply, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_none]
  rfl

/-- Canonical injective ring homomorphism embedding `HahnSeries ℤ ℤ` into `LaurentSeries ℚ`. -/
noncomputable def intToRatLaurent : HahnSeries ℤ ℤ →+* LaurentSeries ℚ where
  toFun f := f.map (Int.castRingHom ℚ)
  map_one' := HahnSeries.map_one (Int.castRingHom ℚ).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (Int.castRingHom ℚ).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (Int.castRingHom ℚ).toZeroHom
  map_add' _ _ := HahnSeries.map_add (Int.castRingHom ℚ).toAddMonoidHom

@[simp, grind =]
theorem coeff_intToRatLaurent (f : HahnSeries ℤ ℤ) (d : ℤ) :
    (intToRatLaurent f).coeff d = (f.coeff d : ℚ) := by rfl

/-- `intToRatLaurent` is injective. -/
theorem intToRatLaurent_injective : Function.Injective intToRatLaurent := by
  intro f g hfg; ext d
  have hc : (f.coeff d : ℚ) = (g.coeff d : ℚ) := congrArg (fun s : LaurentSeries ℚ ↦ s.coeff d) hfg
  exact Int.cast_injective hc

/-- Canonical ring homomorphism `LaurentPolynomial ℤ →+* LaurentSeries ℚ` sending `T k` to `q^k`. -/
noncomputable def laurentPolyToRatLaurent : LaurentPolynomial ℤ →+* LaurentSeries ℚ :=
  intToRatLaurent.comp (LaurentPolynomial.eval₂ (Int.castRingHom (HahnSeries ℤ ℤ)) qUnit)

@[simp, grind =]
theorem laurentPolyToRatLaurent_T (k : ℤ) :
    laurentPolyToRatLaurent (LaurentPolynomial.T k) =
      intToRatLaurent ((qUnit ^ k : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
  simp [laurentPolyToRatLaurent]

/-- Canonical group homomorphism `PGL2LaurentInt →* PGL(2, LaurentSeries ℚ)` induced by
`laurentPolyToRatLaurent`. -/
noncomputable def pgl2LaurentIntToRat :
    PGL2LaurentInt →* Matrix.ProjGenLinGroup (Fin 2) (LaurentSeries ℚ) :=
  Matrix.ProjGenLinGroup.map laurentPolyToRatLaurent

/-- Definitional unfolding of `pgl2LaurentIntToRat`. -/
theorem pgl2LaurentIntToRat_def :
    pgl2LaurentIntToRat = Matrix.ProjGenLinGroup.map laurentPolyToRatLaurent := by rfl

@[simp, grind =]
theorem pgl2LaurentIntToRat_mk (g : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)) :
    pgl2LaurentIntToRat (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent g) := by
  rfl

/-- Linear-fractional `MulAction` of `PGL2LaurentInt` on `Option (LaurentSeries ℚ)`. -/
noncomputable scoped instance instMulActionPGL2LaurentIntOptionLaurentRat :
    MulAction PGL2LaurentInt (Option (LaurentSeries ℚ)) :=
  MulAction.compHom (Option (LaurentSeries ℚ)) pgl2LaurentIntToRat

/-- Projective extension of $x \mapsto [x]_q$ sending `some x` to
`some (intToRatLaurent (qRealLaurent x))` and `none` (`∞`) to `none` (`∞`). -/
noncomputable def qRealProj : Option ℝ → Option (LaurentSeries ℚ)
  | some x => some (intToRatLaurent (qRealLaurent x))
  | none => none

@[simp, grind =]
theorem qRealProj_some (x : ℝ) :
    qRealProj (some x) = some (intToRatLaurent (qRealLaurent x)) := by rfl

@[simp, grind =]
theorem qRealProj_none : qRealProj none = none := by rfl

private lemma intToRatLaurent_qUnit_ne_zero : intToRatLaurent (qUnit : HahnSeries ℤ ℤ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : LaurentSeries ℚ ↦ s.coeff 1) h0
  rw [coeff_intToRatLaurent, coe_qUnit, HahnSeries.coeff_single_same] at hc
  exact one_ne_zero hc

private lemma qRealProj_coe_T_smul (z : Option ℝ) :
    qRealProj ((ModularGroup.T : PSL(2, ℤ)) • z) =
      qModularRep (ModularGroup.T : PSL(2, ℤ)) • qRealProj z := by
  classical
  rw [qModularRep_coe_T]
  have hT00 : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 := by decide
  have hT01 : (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 := by decide
  have hT10 : (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 := by decide
  have hT11 : (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by decide
  have h00 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent TqMat) 0 0 =
      intToRatLaurent (qUnit : HahnSeries ℤ ℤ) := by
    change laurentPolyToRatLaurent (TqMat 0 0) = _
    rw [TqMat_apply, laurentPolyToRatLaurent_T, zpow_one]
  have h01 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent TqMat) 0 1 = 1 := by
    change laurentPolyToRatLaurent (TqMat 0 1) = 1; rw [TqMat_apply, map_one]
  have h10 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent TqMat) 1 0 = 0 := by
    change laurentPolyToRatLaurent (TqMat 1 0) = 0; rw [TqMat_apply, map_zero]
  have h11 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent TqMat) 1 1 = 1 := by
    change laurentPolyToRatLaurent (TqMat 1 1) = 1; rw [TqMat_apply, map_one]
  cases z with
  | none =>
    rw [psl2z_mk_smul_none, hT10]; simp only [Int.cast_zero, ↓reduceIte, qRealProj_none]
    change (none : Option (LaurentSeries ℚ)) = pgl2LaurentIntToRat TqPGL • none
    rw [TqPGL_def, pgl2LaurentIntToRat, Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_none, h10]
    simp
  | some x =>
    rw [psl2z_mk_smul_some, hT00, hT01, hT10, hT11]
    simp only [Int.cast_zero, zero_mul, Int.cast_one, zero_add, one_ne_zero, ↓reduceIte, one_mul,
      div_one, qRealProj_some, qRealLaurent_add_one, map_add, map_mul, map_one]
    change _ = pgl2LaurentIntToRat TqPGL • some (intToRatLaurent (qRealLaurent x))
    rw [TqPGL_def, pgl2LaurentIntToRat, Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_some,
      h00, h01, h10, h11]; simp

private lemma qRealProj_coe_S_smul (z : Option ℝ) :
    qRealProj ((ModularGroup.S : PSL(2, ℤ)) • z) =
      qModularRep (ModularGroup.S : PSL(2, ℤ)) • qRealProj z := by
  classical
  rw [qModularRep_coe_S]
  have hS00 : (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 := by decide
  have hS01 : (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 := by decide
  have hS10 : (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 := by decide
  have hS11 : (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by decide
  have hSq00 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent SqMat) 0 0 = 0 := by
    change laurentPolyToRatLaurent (SqMat 0 0) = 0; rw [SqMat_apply, map_zero]
  have hSq01 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent SqMat) 0 1 = -1 := by
    change laurentPolyToRatLaurent (SqMat 0 1) = -1; rw [SqMat_apply, map_neg, map_one]
  have hSq10 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent SqMat) 1 0 =
      intToRatLaurent (qUnit : HahnSeries ℤ ℤ) := by
    change laurentPolyToRatLaurent (SqMat 1 0) = _
    rw [SqMat_apply, laurentPolyToRatLaurent_T, zpow_one]
  have hSq11 : (Matrix.GeneralLinearGroup.map laurentPolyToRatLaurent SqMat) 1 1 = 0 := by
    change laurentPolyToRatLaurent (SqMat 1 1) = 0; rw [SqMat_apply, map_zero]
  cases z with
  | none =>
    rw [psl2z_mk_smul_none, hS00, hS10]
    simp only [Int.cast_one, one_ne_zero, ↓reduceIte, Int.cast_zero, zero_div, qRealProj_some,
      qRealLaurent_zero, map_zero, qRealProj_none]
    change some 0 = pgl2LaurentIntToRat SqPGL • (none : Option (LaurentSeries ℚ))
    rw [SqPGL_def, pgl2LaurentIntToRat, Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_none,
      hSq00, hSq10, ite_eq_right intToRatLaurent_qUnit_ne_zero, zero_div]
  | some x =>
    rw [psl2z_mk_smul_some, hS00, hS01, hS10, hS11]
    simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero, Int.cast_neg, zero_mul, zero_add]
    change _ = pgl2LaurentIntToRat SqPGL • some (intToRatLaurent (qRealLaurent x))
    rw [SqPGL_def, pgl2LaurentIntToRat, Matrix.ProjGenLinGroup.map_mk, pgl2_mk_smul_some,
      hSq00, hSq01, hSq10, hSq11]
    simp only [zero_mul, zero_add, add_zero]
    by_cases hx : x = 0
    · subst hx; simp [qRealLaurent_zero]
    · simp only [hx, ↓reduceIte, show (-1 : ℝ) / x = -x⁻¹ by ring, qRealProj_some]
      have hprod : (intToRatLaurent (qUnit : HahnSeries ℤ ℤ) *
            intToRatLaurent (qRealLaurent x)) *
          intToRatLaurent (qRealLaurent (-x⁻¹)) = -1 := by
        simpa only [map_mul, map_neg, map_one] using
          congrArg intToRatLaurent (qUnit_mul_qRealLaurent_mul_neg_inv hx)
      have hden_ne : intToRatLaurent (qUnit : HahnSeries ℤ ℤ) *
          intToRatLaurent (qRealLaurent x) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hprod; exact one_ne_zero (neg_eq_zero.mp hprod.symm)
      simp only [hden_ne, ↓reduceIte]
      congr 1; rw [eq_div_iff hden_ne, mul_comm]; exact hprod

/-- Full $\mathrm{PSL}(2, \mathbb{Z})$-equivariance of $q$-deformed real numbers:
for every $\gamma \in \mathrm{PSL}(2, \mathbb{Z})$ and every $z \in \mathbb{R} \cup \{\infty\}$,
`qRealProj (γ • z) = qModularRep γ • qRealProj z`. -/
theorem qRealProj_smul (γ : PSL(2, ℤ)) (z : Option ℝ) :
    qRealProj (γ • z) = qModularRep γ • qRealProj z := by
  have hmem : γ ∈ (⊤ : Subgroup PSL(2, ℤ)) := Subgroup.mem_top γ
  rw [← TauCeti.ModularGroup.closure_coe_S_coe_T] at hmem
  revert z
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ z : Option ℝ, qRealProj (g • z) = qModularRep g • qRealProj z)
    (fun g hg z ↦ ?_) (fun z ↦ by simp)
    (fun g₁ g₂ _ _ ih₁ ih₂ z ↦ by rw [mul_smul, ih₁, ih₂, ← mul_smul, ← map_mul])
    (fun g _ ih z ↦ ?_) hmem
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact qRealProj_coe_S_smul z
    · exact qRealProj_coe_T_smul z
  · have h := ih (g⁻¹ • z); rw [smul_inv_smul] at h
    simpa [inv_smul_smul, map_inv] using (congrArg ((qModularRep g)⁻¹ • ·) h).symm

end Papers.arxiv_2312_17009
