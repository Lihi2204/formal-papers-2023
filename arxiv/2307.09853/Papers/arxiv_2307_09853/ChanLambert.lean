module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.DualLaurent
public import PaperLib.NumberTheory.QSeries.ThetaRelations
public import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Chan's Generalized Lambert Series Identity

Establishes Chan's three-parameter generalized Lambert series identity (`main.tex`
`\eqref{genchan}`, Chan 2005 Eq. (3.2)) via dual-number differentiation of Weierstrass's
three-term theta identity, first when `IsSquare (a * b)` and then unconditionally over any field
`K` with `(2 : K) ≠ 0` by squaring `X ↦ X^2` and adjoining a constant square root.

## Main declarations

* `Papers.arxiv_2307_09853.chan_genchan_of_isSquare`: Chan's identity under `IsSquare (a * b)`.
* `Papers.arxiv_2307_09853.chan_genchan`: Chan's generalized Lambert series identity
  (`\eqref{genchan}`) over any field `K` with `(2 : K) ≠ 0`.

## Source correspondence

`main.tex`: `\eqref{genchan}` (lines 568–576).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Chan's Identity Under a Square Condition -/

section GenChanSquare

private lemma orderTop_dualEmb_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    0 < (dualEmb K q).orderTop := by
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤ q.orderTop := by
    cases h : q.orderTop with
    | top => simp
    | coe a => rw [h, WithTop.coe_pos] at hq; rw [WithTop.coe_le_coe]; omega
  refine lt_of_lt_of_le (WithTop.coe_pos.mpr zero_lt_one) (le_orderTop_iff_forall.mpr ?_)
  intro g hg
  rw [dualEmb_coeff, HahnSeries.coeff_eq_zero_of_lt_orderTop (hg.trans_le h1),
    TrivSqZeroExt.inl_zero]

private lemma units_mk0_emb_val {K : Type*} [Field K] {x : K⸨X⸩} (hx : x ≠ 0) :
    ((Units.map (dualEmb K).toMonoidHom (Units.mk0 x hx) : ((DualNumber K)⸨X⸩)ˣ) :
      (DualNumber K)⸨X⸩) = dualEmb K x := by
  simp

private lemma units_mk0_emb_inv_val {K : Type*} [Field K] {x : K⸨X⸩} (hx : x ≠ 0) :
    (↑(Units.map (dualEmb K).toMonoidHom (Units.mk0 x hx))⁻¹ : (DualNumber K)⸨X⸩) =
      dualEmb K x⁻¹ := by
  rw [← map_inv, Units.coe_map]; simp

private lemma qBracketUnit_emb {K : Type*} [Field K] {q w : K⸨X⸩}
    (hq : 0 < q.orderTop) (hw : w ≠ 0) :
    qBracketUnit (Units.map (dualEmb K).toMonoidHom (Units.mk0 w hw)) (dualEmb K q) =
      dualEmb K (qBracket w q) := by
  have hq_emb : 0 < (HahnSeries.map q (TrivSqZeroExt.inlHom K K)).orderTop := by
    rwa [orderTop_map_of_injective q TrivSqZeroExt.inl_injective]
  have h := map_qBracketUnit (TrivSqZeroExt.inlHom K K) (Units.mk0 w hw) hq hq_emb
  rw [← qBracket_eq_qBracketUnit (Units.mk0 w hw) q, Units.val_mk0,
    ← HahnSeries.mapRingHom_apply, ← HahnSeries.mapRingHom_apply] at h
  exact h.symm

private noncomputable def dualEpsUnit (K : Type*) [CommRing K] : ((DualNumber K)⸨X⸩)ˣ :=
  ⟨1 + HahnSeries.C DualNumber.eps, 1 - HahnSeries.C DualNumber.eps, by
    have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
      rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
    linear_combination -he2, by
    have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
      rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
    linear_combination -he2⟩

private noncomputable def dualUnit {K : Type*} [Field K] {w : K⸨X⸩} (hw : w ≠ 0) :
    ((DualNumber K)⸨X⸩)ˣ :=
  Units.map (dualEmb K).toMonoidHom (Units.mk0 w hw)

private lemma dualUnit_val {K : Type*} [Field K] {w : K⸨X⸩} (hw : w ≠ 0) :
    (dualUnit hw : (DualNumber K)⸨X⸩) = dualEmb K w := by
  simp [dualUnit]

private lemma dualUnit_inv_val {K : Type*} [Field K] {w : K⸨X⸩} (hw : w ≠ 0) :
    (↑(dualUnit hw)⁻¹ : (DualNumber K)⸨X⸩) = dualEmb K w⁻¹ := by
  simp [dualUnit]

private lemma dualUnit_mul {K : Type*} [Field K] {v w : K⸨X⸩} (hv : v ≠ 0) (hw : w ≠ 0) :
    dualUnit hv * dualUnit hw = dualUnit (mul_ne_zero hv hw) := Units.ext (by
  rw [Units.val_mul, dualUnit_val hv, dualUnit_val hw, dualUnit_val (mul_ne_zero hv hw), map_mul])

private lemma dualUnit_div {K : Type*} [Field K] {v w : K⸨X⸩} (hv : v ≠ 0) (hw : w ≠ 0) :
    dualUnit hv / dualUnit hw = dualUnit (div_ne_zero hv hw) := Units.ext (by
  rw [div_eq_mul_inv, Units.val_mul, dualUnit_val hv, dualUnit_inv_val hw,
    dualUnit_val (div_ne_zero hv hw), ← map_mul, div_eq_mul_inv])

private lemma dualUnit_div_mul_eps {K : Type*} [Field K] {v w : K⸨X⸩} (hv : v ≠ 0) (hw : w ≠ 0) :
    dualUnit hv / (dualUnit hw * dualEpsUnit K) =
      dualUnit (div_ne_zero hv hw) * (dualEpsUnit K)⁻¹ :=
  Units.ext (by
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm (dualEpsUnit K)⁻¹, ← mul_assoc]
    change (((dualUnit hv / dualUnit hw : _) : (DualNumber K)⸨X⸩) *
      (↑(dualEpsUnit K)⁻¹ : _)) = _
    rw [dualUnit_div hv hw]; rfl)

private lemma dualUnit_div_self_mul_eps {K : Type*} [Field K] {y : K⸨X⸩} (hy : y ≠ 0) :
    dualUnit hy / (dualUnit hy * dualEpsUnit K) = (dualEpsUnit K)⁻¹ := by
  rw [div_eq_mul_inv, mul_inv_rev, mul_comm (dualEpsUnit K)⁻¹ (dualUnit hy)⁻¹, ← mul_assoc,
    mul_inv_cancel, one_mul]

private lemma qBracketUnit_dualUnit {K : Type*} [Field K] {q w : K⸨X⸩}
    (hq : 0 < q.orderTop) (hw : w ≠ 0) :
    qBracketUnit (dualUnit hw) (dualEmb K q) = dualEmb K (qBracket w q) :=
  qBracketUnit_emb hq hw

private lemma qBracketUnit_mul_dualEpsUnit {K : Type*} [Field K] {q w : K⸨X⸩}
    (hq : 0 < q.orderTop) (hw0 : w ≠ 0) (hqw : ∀ n : ℤ, w ≠ q ^ n) :
    qBracketUnit (dualUnit hw0 * dualEpsUnit K) (dualEmb K q) =
      dualEmb K (qBracket w q) * (1 - HahnSeries.C DualNumber.eps * dualEmb K (Xlam w q)) := by
  have h := dual_qBracketUnit_one_add_eps hq hw0 hqw
  convert h using 2
  exact congrArg (_ * ·) (Units.ext rfl)

private lemma qBracketUnit_dualEpsUnit {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    qBracketUnit (dualEpsUnit K) (dualEmb K q) =
      -HahnSeries.C DualNumber.eps * dualEmb K (jSeries 1 q ^ 2) := by
  have h := dual_qBracketUnit_one_add_eps_at_one hq
  convert h using 2
  exact Units.ext rfl

private lemma dual_qBracketUnit_inv_eps {K : Type*} [Field K] {q w : K⸨X⸩}
    (hq : 0 < q.orderTop) (hw0 : w ≠ 0) (hqw : ∀ n : ℤ, w ≠ q ^ n) :
    qBracketUnit (dualUnit hw0 * (dualEpsUnit K)⁻¹) (dualEmb K q) =
      dualEmb K (qBracket w q) * (1 + HahnSeries.C DualNumber.eps * dualEmb K (Xlam w q)) := by
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hq_emb : 0 < (dualEmb K q).orderTop := orderTop_dualEmb_pos hq
  have hinv_u : dualUnit hw0 = (dualUnit (inv_ne_zero hw0))⁻¹ := Units.ext (by
    rw [dualUnit_val hw0, dualUnit_inv_val (inv_ne_zero hw0), inv_inv])
  have hi : dualUnit hw0 * (dualEpsUnit K)⁻¹ =
      (dualUnit (inv_ne_zero hw0) * dualEpsUnit K)⁻¹ := by
    rw [hinv_u, mul_inv_rev, mul_comm]
  rw [hi, qBracketUnit_symm _ hq_emb, ← hi,
    qBracketUnit_mul_dualEpsUnit hq (inv_ne_zero hw0)
      (fun n hn ↦ hqw (-n) (by rw [zpow_neg, ← hn, inv_inv]))]
  have hinv_qb : qBracket w⁻¹ q = -w⁻¹ * qBracket w q := qBracket_inv hw0 hq
  have h1w : w ≠ 1 := fun h1 ↦ hqw 0 (by simpa using h1)
  have hinv_xl : Xlam w⁻¹ q = -1 - Xlam w q := Xlam_inv hq hw0 h1w
  have hueps_i : (↑(dualUnit hw0 * (dualEpsUnit K)⁻¹) : (DualNumber K)⸨X⸩) =
      dualEmb K w * (1 - HahnSeries.C DualNumber.eps) := by
    rw [Units.val_mul, dualUnit_val hw0]; rfl
  rw [hueps_i, hinv_qb, hinv_xl, map_mul (dualEmb K) (-w⁻¹), map_neg (dualEmb K) w⁻¹,
    map_sub (dualEmb K) (-1), map_neg (dualEmb K) 1, map_one (dualEmb K)]
  have hww : dualEmb K w * dualEmb K w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  calc -(dualEmb K w * (1 - HahnSeries.C DualNumber.eps)) *
        (-dualEmb K w⁻¹ * dualEmb K (qBracket w q) *
          (1 - HahnSeries.C DualNumber.eps * (-1 - dualEmb K (Xlam w q))))
      = (dualEmb K w * dualEmb K w⁻¹) * dualEmb K (qBracket w q) *
          ((1 - HahnSeries.C DualNumber.eps) *
            (1 + HahnSeries.C DualNumber.eps +
              HahnSeries.C DualNumber.eps * dualEmb K (Xlam w q))) := by ring
    _ = dualEmb K (qBracket w q) * (1 + HahnSeries.C DualNumber.eps * dualEmb K (Xlam w q) -
          HahnSeries.C DualNumber.eps ^ 2 * (1 + dualEmb K (Xlam w q))) := by
        rw [hww, one_mul]; ring
    _ = dualEmb K (qBracket w q) * (1 + HahnSeries.C DualNumber.eps * dualEmb K (Xlam w q)) := by
        rw [he2, zero_mul, sub_zero]

private lemma dual_qBracketUnit_sq_eps_mul_inv {K : Type*} [Field K] {q y : K⸨X⸩}
    (hq : 0 < q.orderTop) (hy0 : y ≠ 0) :
    qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K) (dualEmb K q) *
      qBracketUnit (dualEpsUnit K)⁻¹ (dualEmb K q) =
      HahnSeries.C DualNumber.eps * dualEmb K (qBracket (y * y) q * jSeries 1 q ^ 2) := by
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hq_emb : 0 < (dualEmb K q).orderTop := orderTop_dualEmb_pos hq
  have h_ueps_inv_qb : qBracketUnit (dualEpsUnit K)⁻¹ (dualEmb K q) =
      (1 - HahnSeries.C DualNumber.eps) *
        (HahnSeries.C DualNumber.eps * dualEmb K (jSeries 1 q ^ 2)) := by
    rw [qBracketUnit_symm _ hq_emb, qBracketUnit_dualEpsUnit hq]
    have : (↑(dualEpsUnit K)⁻¹ : (DualNumber K)⸨X⸩) = 1 - HahnSeries.C DualNumber.eps := rfl
    rw [this]; ring
  have h_y2_fst : dualFst K (qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K)
        (dualEmb K q)) = qBracket (y * y) q := by
    let fstHom : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K : DualNumber K →+* K)
    have hq_fst : dualFst K (dualEmb K q) = q := dualFst_emb q
    have hqp : 0 < ((dualEmb K q).map fstHom).orderTop := by
      rw [← HahnSeries.mapRingHom_apply]; change 0 < (dualFst K (dualEmb K q)).orderTop
      rwa [hq_fst]
    change HahnSeries.mapRingHom fstHom (qBracketUnit _ (dualEmb K q)) = _
    rw [HahnSeries.mapRingHom_apply, map_qBracketUnit fstHom _ hq_emb hqp,
      ← HahnSeries.mapRingHom_apply, ← qBracket_eq_qBracketUnit]
    have hy2_fst : ((Units.map (HahnSeries.mapRingHom fstHom).toMonoidHom
        (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K) : (K⸨X⸩)ˣ) : K⸨X⸩) = y * y := by
      rw [Units.coe_map]
      change dualFst K _ = y * y
      rw [Units.val_mul, dualUnit_val, map_mul, dualFst_emb]
      have h1 : dualFst K ((dualEpsUnit K : ((DualNumber K)⸨X⸩)ˣ) : (DualNumber K)⸨X⸩) = 1 := by
        refine HahnSeries.ext (funext fun d ↦ ?_)
        change (dualFst K (1 + HahnSeries.C DualNumber.eps)).coeff d = _
        rw [dualFst_coeff, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_one,
          HahnSeries.C_apply, HahnSeries.coeff_single, TrivSqZeroExt.fst_add]
        split_ifs <;> simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero, DualNumber.eps,
          TrivSqZeroExt.fst_inr, add_zero]
      rw [h1, mul_one]
    rw [hy2_fst]; change qBracket (y * y) (dualFst K (dualEmb K q)) = _; rw [hq_fst]
  rw [h_ueps_inv_qb]
  conv_lhs =>
    rw [dual_decomp (qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K)
      (dualEmb K q)), h_y2_fst]
  set R₀ := dualSnd (qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K) (dualEmb K q))
  calc (dualEmb K (qBracket (y * y) q) + HahnSeries.C DualNumber.eps * dualEmb K R₀) *
        ((1 - HahnSeries.C DualNumber.eps) *
          (HahnSeries.C DualNumber.eps * dualEmb K (jSeries 1 q ^ 2)))
      = HahnSeries.C DualNumber.eps *
          (dualEmb K (qBracket (y * y) q) * dualEmb K (jSeries 1 q ^ 2)) +
        HahnSeries.C DualNumber.eps ^ 2 *
          ((dualEmb K R₀ - dualEmb K (qBracket (y * y) q) -
            HahnSeries.C DualNumber.eps * dualEmb K R₀) * dualEmb K (jSeries 1 q ^ 2)) := by ring
    _ = HahnSeries.C DualNumber.eps * dualEmb K (qBracket (y * y) q * jSeries 1 q ^ 2) := by
        rw [he2, zero_mul, add_zero, map_mul]

private lemma weierstrass_dual_lhs_aux {K : Type*} [Field K]
    (a1 a2 a3 a4 a5 p1 p2 : K⸨X⸩) :
    dualEmb K a1 * dualEmb K a2 * dualEmb K a3 *
        (dualEmb K a4 * (1 - HahnSeries.C DualNumber.eps * dualEmb K p1)) *
        (dualEmb K a5 * (1 + HahnSeries.C DualNumber.eps * dualEmb K p2)) =
      dualEmb K (a1 * a2 * a3 * a4 * a5) +
        HahnSeries.C DualNumber.eps * dualEmb K (a1 * a2 * a3 * a4 * a5 * (p2 - p1)) := by
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hp : (1 - HahnSeries.C DualNumber.eps * dualEmb K p1) *
      (1 + HahnSeries.C DualNumber.eps * dualEmb K p2) =
      1 + HahnSeries.C DualNumber.eps * dualEmb K (p2 - p1) := by
    calc _ = 1 + HahnSeries.C DualNumber.eps * (dualEmb K p2 - dualEmb K p1) -
          HahnSeries.C DualNumber.eps ^ 2 * (dualEmb K p1 * dualEmb K p2) := by ring
      _ = _ := by rw [he2, zero_mul, sub_zero, map_sub]
  calc _ = dualEmb K (a1 * a2 * a3 * a4 * a5) *
          ((1 - HahnSeries.C DualNumber.eps * dualEmb K p1) *
            (1 + HahnSeries.C DualNumber.eps * dualEmb K p2)) := by simp only [map_mul]; ring
    _ = _ := by rw [hp]; simp only [map_mul]; ring

private lemma weierstrass_dual_lhs_aux2 {K : Type*} [Field K]
    (a1 a2 a3 a4 a5 p1 p2 : K⸨X⸩) :
    dualEmb K a1 *
        (dualEmb K a2 * (1 - HahnSeries.C DualNumber.eps * dualEmb K p1)) *
        (dualEmb K a3 * (1 + HahnSeries.C DualNumber.eps * dualEmb K p2)) *
        dualEmb K a4 * dualEmb K a5 =
      dualEmb K (a1 * a2 * a3 * a4 * a5) +
        HahnSeries.C DualNumber.eps * dualEmb K (a1 * a2 * a3 * a4 * a5 * (p2 - p1)) := by
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hp : (1 - HahnSeries.C DualNumber.eps * dualEmb K p1) *
      (1 + HahnSeries.C DualNumber.eps * dualEmb K p2) =
      1 + HahnSeries.C DualNumber.eps * dualEmb K (p2 - p1) := by
    calc _ = 1 + HahnSeries.C DualNumber.eps * (dualEmb K p2 - dualEmb K p1) -
          HahnSeries.C DualNumber.eps ^ 2 * (dualEmb K p1 * dualEmb K p2) := by ring
      _ = _ := by rw [he2, zero_mul, sub_zero, map_sub]
  calc _ = dualEmb K (a1 * a2 * a3 * a4 * a5) *
          ((1 - HahnSeries.C DualNumber.eps * dualEmb K p1) *
            (1 + HahnSeries.C DualNumber.eps * dualEmb K p2)) := by simp only [map_mul]; ring
    _ = _ := by rw [hp]; simp only [map_mul]; ring

private lemma weierstrass_dual_step {K : Type*} [Field K] {q x y u : K⸨X⸩}
    (hq : 0 < q.orderTop) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hu0 : u ≠ 0)
    (hqxy : ∀ n : ℤ, x * y ≠ q ^ n) (hqx_div_y : ∀ n : ℤ, x / y ≠ q ^ n)
    (hquy : ∀ n : ℤ, u * y ≠ q ^ n) (hqu_div_y : ∀ n : ℤ, u / y ≠ q ^ n) :
    y * qBracket (x * y) q * qBracket (x / y) q * qBracket (u * y) q * qBracket (u / y) q *
        (Xlam (u / y) q - Xlam (u * y) q) -
      y * qBracket (x * y) q * qBracket (x / y) q * qBracket (u * y) q * qBracket (u / y) q *
        (Xlam (x / y) q - Xlam (x * y) q) =
      u * qBracket (x * u) q * qBracket (x / u) q * qBracket (y * y) q * jSeries 1 q ^ 2 := by
  have hq_emb : 0 < (dualEmb K q).orderTop := orderTop_dualEmb_pos hq
  have hsnd := congrArg dualSnd (weierstrass_three_term_unit hq_emb (dualUnit hx0) (dualUnit hy0)
    (dualUnit hu0) (dualUnit hy0 * dualEpsUnit K))
  rw [dualSnd_sub, dualUnit_val hy0, dualUnit_val hu0,
    dualUnit_mul hx0 hy0, dualUnit_div hx0 hy0, dualUnit_mul hu0 hy0, dualUnit_div hu0 hy0,
    dualUnit_mul hx0 hu0, dualUnit_div hx0 hu0,
    show dualUnit hx0 * (dualUnit hy0 * dualEpsUnit K) =
      dualUnit (mul_ne_zero hx0 hy0) * dualEpsUnit K from by rw [← mul_assoc, dualUnit_mul hx0 hy0],
    show dualUnit hu0 * (dualUnit hy0 * dualEpsUnit K) =
      dualUnit (mul_ne_zero hu0 hy0) * dualEpsUnit K from by rw [← mul_assoc, dualUnit_mul hu0 hy0],
    show dualUnit hy0 * (dualUnit hy0 * dualEpsUnit K) =
      dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K from by rw [← mul_assoc, dualUnit_mul hy0 hy0],
    dualUnit_div_mul_eps hx0 hy0, dualUnit_div_mul_eps hu0 hy0, dualUnit_div_self_mul_eps hy0,
    qBracketUnit_dualUnit hq, qBracketUnit_dualUnit hq, qBracketUnit_dualUnit hq,
    qBracketUnit_dualUnit hq, qBracketUnit_dualUnit hq, qBracketUnit_dualUnit hq,
    qBracketUnit_mul_dualEpsUnit hq (mul_ne_zero hu0 hy0) hquy,
    qBracketUnit_mul_dualEpsUnit hq (mul_ne_zero hx0 hy0) hqxy,
    dual_qBracketUnit_inv_eps hq (div_ne_zero hu0 hy0) hqu_div_y,
    dual_qBracketUnit_inv_eps hq (div_ne_zero hx0 hy0) hqx_div_y] at hsnd
  have hR : dualEmb K u * dualEmb K (qBracket (x * u) q) * dualEmb K (qBracket (x / u) q) *
      qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K) (dualEmb K q) *
      qBracketUnit (dualEpsUnit K)⁻¹ (dualEmb K q) =
      HahnSeries.C DualNumber.eps * dualEmb K (u * qBracket (x * u) q * qBracket (x / u) q *
        qBracket (y * y) q * jSeries 1 q ^ 2) := by
    calc _ = dualEmb K u * dualEmb K (qBracket (x * u) q) * dualEmb K (qBracket (x / u) q) *
          (qBracketUnit (dualUnit (mul_ne_zero hy0 hy0) * dualEpsUnit K) (dualEmb K q) *
            qBracketUnit (dualEpsUnit K)⁻¹ (dualEmb K q)) := by ring
      _ = _ := by rw [dual_qBracketUnit_sq_eps_mul_inv hq hy0]; simp only [map_mul]; ring
  rw [weierstrass_dual_lhs_aux, weierstrass_dual_lhs_aux2, hR] at hsnd
  simpa only [dualSnd_add, dualSnd_emb, zero_add, dualSnd_eps_mul_emb] using hsnd

private lemma chan_genchan_alg {F : Type*} [Field F]
    {y b Qa Qb Qc Qabc Qab Qbc Qca J X1 X2 X3 X4 : F}
    (hy0 : y ≠ 0) (hb0 : b ≠ 0) (hLHS : Qa * Qb * Qc * Qabc ≠ 0)
    (hsnd : y * Qa * (-b⁻¹ * Qb) * Qabc * Qc * (X3 - X4) -
        y * Qa * (-b⁻¹ * Qb) * Qabc * Qc * (-1 - X2 - X1) =
      -(y / b) * Qca * Qbc * Qab * J) :
    Qab * Qbc * Qca * J / (Qa * Qb * Qc * Qabc) = 1 + X1 + X2 + X3 - X4 := by
  have hL : y * Qa * (-b⁻¹ * Qb) * Qabc * Qc * (X3 - X4) -
      y * Qa * (-b⁻¹ * Qb) * Qabc * Qc * (-1 - X2 - X1) =
      -(y / b) * ((Qa * Qb * Qc * Qabc) * (1 + X1 + X2 + X3 - X4)) := by ring
  have hR : -(y / b) * Qca * Qbc * Qab * J =
      -(y / b) * (Qab * Qbc * Qca * J) := by ring
  rw [hL, hR] at hsnd
  have heq := mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hy0 hb0)) hsnd
  rw [div_eq_iff hLHS]; linear_combination -heq

/-- Chan's generalized Lambert series identity (`main.tex` `\eqref{genchan}`)
under `IsSquare (a * b)`. -/
theorem chan_genchan_of_isSquare {K : Type*} [Field K] {q a b c : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab_sq : IsSquare (a * b))
    (hqa : ∀ n : ℤ, a ≠ q ^ n) (hqb : ∀ n : ℤ, b ≠ q ^ n)
    (hqc : ∀ n : ℤ, c ≠ q ^ n) (hqabc : ∀ n : ℤ, a * b * c ≠ q ^ n) :
    qBracket (a * b) q * qBracket (b * c) q * qBracket (c * a) q * jSeries 1 q ^ 2 /
        (qBracket a q * qBracket b q * qBracket c q * qBracket (a * b * c) q) =
      1 + Xlam a q + Xlam b q + Xlam c q - Xlam (a * b * c) q := by
  obtain ⟨y, hy⟩ := hab_sq
  have hy2 : y ^ 2 = a * b := by rw [sq, ← hy]
  have hy0 : y ≠ 0 := fun h ↦ mul_ne_zero ha hb (by rw [← hy2, h, zero_pow (by omega)])
  have hx0 : a / y ≠ 0 := div_ne_zero ha hy0
  have hu0 : y * c ≠ 0 := mul_ne_zero hy0 hc
  have hxy : (a / y) * y = a := div_mul_cancel₀ _ hy0
  have hx_div_y : (a / y) / y = b⁻¹ := by
    rw [show (a / y) / y = a / y ^ 2 by rw [sq]; ring, hy2]; field_simp [ha, hb]
  have huy : (y * c) * y = a * b * c := by
    calc (y * c) * y = y ^ 2 * c := by rw [sq]; ring
      _ = a * b * c := by rw [hy2]
  have hu_div_y : (y * c) / y = c := mul_div_cancel_left₀ _ hy0
  have hxu : (a / y) * (y * c) = c * a := by field_simp [hy0]
  have hx_div_u : (a / y) / (y * c) = (b * c)⁻¹ := by
    rw [show (a / y) / (y * c) = a / (y ^ 2 * c) by rw [sq]; ring, hy2]
    field_simp [ha, hb, hc]
  have hqxy : ∀ n : ℤ, (a / y) * y ≠ q ^ n := fun n ↦ hxy.symm ▸ hqa n
  have hqx_div_y : ∀ n : ℤ, (a / y) / y ≠ q ^ n := fun n hn ↦ by
    rw [hx_div_y] at hn
    exact hqb (-n) (by rw [zpow_neg, ← hn, inv_inv])
  have hquy : ∀ n : ℤ, (y * c) * y ≠ q ^ n := fun n ↦ huy.symm ▸ hqabc n
  have hqu_div_y : ∀ n : ℤ, (y * c) / y ≠ q ^ n := fun n ↦ hu_div_y.symm ▸ hqc n
  have hsnd := weierstrass_dual_step hq hx0 hy0 hu0 hqxy hqx_div_y hquy hqu_div_y
  have hqb_b_inv : qBracket ((a / y) / y) q = -b⁻¹ * qBracket b q := by
    rw [hx_div_y, qBracket_inv hb hq]
  have hqb_bc_inv : qBracket ((a / y) / (y * c)) q = -(b * c)⁻¹ * qBracket (b * c) q := by
    rw [hx_div_u, qBracket_inv (mul_ne_zero hb hc) hq]
  have h1b : b ≠ 1 := fun h ↦ hqb 0 (by simpa using h)
  have hxl_b_inv : Xlam ((a / y) / y) q = -1 - Xlam b q := by
    rw [hx_div_y, Xlam_inv hq hb h1b]
  rw [hxy, huy, hu_div_y, hxu, ← hy, hqb_b_inv, hqb_bc_inv, hxl_b_inv] at hsnd
  have hsnd' : y * qBracket a q * (-b⁻¹ * qBracket b q) * qBracket (a * b * c) q * qBracket c q *
        (Xlam c q - Xlam (a * b * c) q) -
      y * qBracket a q * (-b⁻¹ * qBracket b q) * qBracket (a * b * c) q * qBracket c q *
        (-1 - Xlam b q - Xlam a q) =
      -(y / b) * qBracket (c * a) q * qBracket (b * c) q * qBracket (a * b) q *
        jSeries 1 q ^ 2 := by
    have hcoeff : (y * c) * -(b * c)⁻¹ = -(y / b) := by field_simp [hb, hc]
    calc _ = (y * c) * qBracket (c * a) q * (-(b * c)⁻¹ * qBracket (b * c) q) *
            qBracket (a * b) q * jSeries 1 q ^ 2 := hsnd
      _ = ((y * c) * -(b * c)⁻¹) * qBracket (c * a) q * qBracket (b * c) q * qBracket (a * b) q *
            jSeries 1 q ^ 2 := by ring
      _ = _ := by rw [hcoeff]
  have hLHS_ne : qBracket a q * qBracket b q * qBracket c q * qBracket (a * b * c) q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      ((qBracket_ne_zero_iff ha hq0 hq).mpr hqa)
      ((qBracket_ne_zero_iff hb hq0 hq).mpr hqb))
      ((qBracket_ne_zero_iff hc hq0 hq).mpr hqc))
      ((qBracket_ne_zero_iff (mul_ne_zero (mul_ne_zero ha hb) hc) hq0 hq).mpr hqabc)
  exact chan_genchan_alg hy0 hb hLHS_ne hsnd'

end GenChanSquare

/-! ### Section 2: General `chan_genchan` Over Any Field with `2 ≠ 0` -/

section GenChanGeneral

private noncomputable def sqrtOneAddCoeff {L : Type*} [Field L] (f : L⟦X⟧) : ℕ → L
  | 0 => 1
  | n + 1 =>
      (PowerSeries.coeff n f -
        ∑ i ∈ Finset.Ico 1 (n + 1),
          if _ : 1 ≤ i ∧ i < n + 1 then
            sqrtOneAddCoeff f i * sqrtOneAddCoeff f (n + 1 - i)
          else 0) / 2
termination_by n => n
decreasing_by all_goals omega

private lemma exists_sq_one_add_X_mul {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) (f : L⟦X⟧) :
    ∃ s : L⟦X⟧, s ^ 2 = 1 + PowerSeries.X * f := by
  let s : L⟦X⟧ := PowerSeries.mk (sqrtOneAddCoeff f)
  refine ⟨s, ?_⟩
  rw [sq]; ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [s, sqrtOneAddCoeff]
  | succ m =>
    rw [PowerSeries.coeff_mul, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), zero_add, PowerSeries.coeff_succ_X_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i s * PowerSeries.coeff j s) (m + 1)]
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have hcoeff : ∀ k : ℕ, PowerSeries.coeff k s = sqrtOneAddCoeff f k := fun k ↦
      PowerSeries.coeff_mk k _
    simp only [hcoeff, Nat.sub_zero, Nat.sub_self, zero_add]
    have hs0 : sqrtOneAddCoeff f 0 = 1 := by simp [sqrtOneAddCoeff]
    have hsm : sqrtOneAddCoeff f (m + 1) =
        (PowerSeries.coeff m f -
          ∑ x ∈ Finset.Ico 1 (m + 1), sqrtOneAddCoeff f x * sqrtOneAddCoeff f (m + 1 - x)) / 2 := by
      rw [sqrtOneAddCoeff]
      congr 2
      exact Finset.sum_congr rfl fun x hx ↦ dite_eq_left (Finset.mem_Ico.mp hx)
    rw [hs0, mul_one, one_mul, hsm]; field_simp [h2]; ring

private lemma orderTop_add_self_pos {x : WithTop ℤ} (hx : 0 < x) : 0 < x + x := by
  cases x with
  | top => simp
  | coe a => rw [WithTop.coe_pos] at hx; rw [← WithTop.coe_add, WithTop.coe_pos]; omega

private lemma embDomain_two_orderTop {K : Type*} [CommRing K]
    (e : K⸨X⸩ →+* K⸨X⸩) (he : ∀ x g, (e x).coeff (2 * g) = x.coeff g ∧
      (∀ r : ℤ, ¬ 2 ∣ r → (e x).coeff r = 0)) (x : K⸨X⸩) :
    (e x).orderTop = x.orderTop + x.orderTop := by
  by_cases hx : x = 0
  · subst hx; simp [map_zero]
  have hex : e x ≠ 0 := fun h0 ↦ hx (by
    ext g; have := (he x g).1; rw [h0, HahnSeries.coeff_zero] at this; exact this.symm)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← HahnSeries.order_eq_orderTop_of_ne_zero hex]
  have hord : (e x).order = 2 * x.order := by
    refine le_antisymm ?_ ?_
    · have hc := (he x x.order).1
      exact HahnSeries.order_le_of_coeff_ne_zero (by
        rw [hc]; exact HahnSeries.coeff_order_eq_zero.not.mpr hx)
    · have hne : (e x).coeff (e x).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hex
      have hdvd : 2 ∣ (e x).order := by by_contra hnd; exact hne ((he x 0).2 _ hnd)
      obtain ⟨g, hg⟩ := hdvd
      rw [hg, (he x g).1] at hne
      have := HahnSeries.order_le_of_coeff_ne_zero hne
      omega
  rw [hord, ← WithTop.coe_add, two_mul]

private lemma embDomain_two_qPochInf {K : Type*} [Field K]
    (e : K⸨X⸩ →+* K⸨X⸩) (he_ord : ∀ x : K⸨X⸩, (e x).orderTop = x.orderTop + x.orderTop)
    (a q : K⸨X⸩) (hq : 0 < q.orderTop) :
    e (qPochInf a q) = qPochInf (e a) (e q) := by
  have hq_e : 0 < (e q).orderTop := by rw [he_ord]; exact orderTop_add_self_pos hq
  ext d
  set D : ℤ := d.natAbs + 1
  obtain ⟨B₁, hB₁⟩ := orderTop_sub_prod_range_qPochInf a hq D
  obtain ⟨B₂, hB₂⟩ := orderTop_sub_prod_range_qPochInf (e a) hq_e D
  set M := max B₁ B₂
  have hpoch : e (TauCeti.qPochhammer a q M) = TauCeti.qPochhammer (e a) (e q) M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, map_mul, ih, map_sub, map_one,
        map_mul, map_pow]
  have h1 : (D : WithTop ℤ) ≤
      (e (qPochInf a q) - TauCeti.qPochhammer (e a) (e q) M).orderTop := by
    rw [← hpoch, ← map_sub, he_ord]
    have hb := hB₁ M (le_max_left _ _)
    cases hord : (qPochInf a q - TauCeti.qPochhammer a q M).orderTop with
    | top => simp
    | coe x =>
      rw [hord, WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
  have h2 : (D : WithTop ℤ) ≤
      (qPochInf (e a) (e q) - TauCeti.qPochhammer (e a) (e q) M).orderTop :=
    hB₂ M (le_max_right _ _)
  have hc1 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : d < D)).trans_le h1)
  have hc2 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : d < D)).trans_le h2)
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hc1 hc2
  rw [hc1, ← hc2]

private lemma embDomain_two_qBracket {K : Type*} [Field K]
    (e : K⸨X⸩ →+* K⸨X⸩) (he_ord : ∀ x : K⸨X⸩, (e x).orderTop = x.orderTop + x.orderTop)
    (a q : K⸨X⸩) (hq : 0 < q.orderTop) :
    e (qBracket a q) = qBracket (e a) (e q) := by
  rw [qBracket_def, qBracket_def, map_mul, embDomain_two_qPochInf e he_ord a q hq,
    embDomain_two_qPochInf e he_ord (q / a) q hq, map_div₀]

private lemma mapRingHom_qBracket {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (a q : K⸨X⸩) (hq : 0 < q.orderTop) :
    HahnSeries.mapRingHom φ (qBracket a q) =
      qBracket (HahnSeries.mapRingHom φ a) (HahnSeries.mapRingHom φ q) := by
  have hqφ : 0 < ((q.map φ) : L⸨X⸩).orderTop := by rwa [orderTop_map_of_injective q φ.injective]
  rw [qBracket_def, qBracket_def, map_mul, HahnSeries.mapRingHom_apply,
    HahnSeries.mapRingHom_apply, HahnSeries.mapRingHom_apply,
    map_qPochInf φ a hq hqφ, map_qPochInf φ (q / a) hq hqφ,
    ← HahnSeries.mapRingHom_apply, ← HahnSeries.mapRingHom_apply,
    ← HahnSeries.mapRingHom_apply, map_div₀]

/-- **Chan's generalized Lambert series identity** (`main.tex` `\eqref{genchan}`,
Chan 2005 Eq. (3.2)) over any field `K` with `(2 : K) ≠ 0`. -/
theorem chan_genchan {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q a b c : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hqa : ∀ n : ℤ, a ≠ q ^ n) (hqb : ∀ n : ℤ, b ≠ q ^ n)
    (hqc : ∀ n : ℤ, c ≠ q ^ n) (hqabc : ∀ n : ℤ, a * b * c ≠ q ^ n) :
    qBracket (a * b) q * qBracket (b * c) q * qBracket (c * a) q * jSeries 1 q ^ 2 /
        (qBracket a q * qBracket b q * qBracket c q * qBracket (a * b * c) q) =
      1 + Xlam a q + Xlam b q + Xlam c q - Xlam (a * b * c) q := by
  let f2 : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ
  have hf2_inj : Function.Injective f2 := fun x y h ↦ by dsimp [f2] at h; omega
  have hf2_mono : ∀ g₁ g₂ : ℤ, f2 g₁ ≤ f2 g₂ ↔ g₁ ≤ g₂ := fun g₁ g₂ ↦ by dsimp [f2]; omega
  let eEmb : ℤ ↪o ℤ := ⟨⟨f2, hf2_inj⟩, fun {a b} ↦ hf2_mono a b⟩
  let e : K⸨X⸩ →+* K⸨X⸩ := HahnSeries.embDomainRingHom f2 hf2_inj hf2_mono
  have he_spec : ∀ x g, (e x).coeff (2 * g) = x.coeff g ∧
      (∀ r : ℤ, ¬ 2 ∣ r → (e x).coeff r = 0) := fun x g ↦ by
    have he_eq : e x = HahnSeries.embDomain eEmb x := rfl
    rw [he_eq]
    refine ⟨?_, ?_⟩
    · change (HahnSeries.embDomain eEmb x).coeff (eEmb g) = x.coeff g
      exact HahnSeries.embDomain_coeff
    · intro r hr
      rw [HahnSeries.embDomain_of_notMem_range]
      rintro ⟨k, hk⟩; exact hr ⟨k, by dsimp [eEmb, f2] at hk; omega⟩
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    ext g; have := (he_spec (x - y) g).1
    rw [map_sub, hxy, sub_self, HahnSeries.coeff_zero, HahnSeries.coeff_sub] at this
    exact (sub_eq_zero.mp this.symm)
  have he_ord : ∀ x : K⸨X⸩, (e x).orderTop = x.orderTop + x.orderTop :=
    embDomain_two_orderTop e he_spec
  have hq_e : 0 < (e q).orderTop := by rw [he_ord]; exact orderTop_add_self_pos hq
  let ab := a * b
  have hab0 : ab ≠ 0 := mul_ne_zero ha hb
  let n : ℤ := ab.order
  let u : K := ab.coeff n
  have hu0 : u ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hab0
  let g : K⸨X⸩ := HahnSeries.single (-n) u⁻¹ * ab - 1
  have hg_ord1 : ((1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro k hk
    rw [WithTop.coe_lt_coe] at hk
    rw [show g = HahnSeries.single (-n) u⁻¹ * ab - 1 from rfl, HahnSeries.coeff_sub,
      HahnSeries.coeff_single_mul, sub_neg_eq_add, HahnSeries.coeff_one]
    split_ifs with hkz
    · subst hkz; rw [zero_add, inv_mul_cancel₀ hu0, sub_self]
    · rw [sub_zero]
      have hkn : k + n < n := by omega
      have hlt : ((k + n : ℤ) : WithTop ℤ) < ab.orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hab0, WithTop.coe_lt_coe]; exact hkn
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, mul_zero]
  have hg_ord : 0 < g.orderTop := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr one_pos) hg_ord1
  have hab_fac : ab = HahnSeries.single n u * (1 + g) := by
    have hinv : HahnSeries.single n u * HahnSeries.single (-n) u⁻¹ = (1 : K⸨X⸩) := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hu0,
        HahnSeries.single_zero_one]
    calc ab = (HahnSeries.single n u * HahnSeries.single (-n) u⁻¹) * ab := by rw [hinv, one_mul]
      _ = HahnSeries.single n u * (1 + g) := by dsimp [g]; ring
  let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C u
  let L := P.SplittingField
  let φ : K →+* L := algebraMap K L
  have hP_splits : (P.map φ).Splits := Polynomial.SplittingField.splits P
  have hr_ex : ∃ r : L, r ^ 2 = φ u := by
    have hdeg_eq : (P.map φ).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
      dsimp [P]; rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    have hdeg0 : (P.map φ).degree ≠ 0 :=
      Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg_eq]; decide)
    obtain ⟨r, hr⟩ := hP_splits.exists_eval_eq_zero hdeg0
    refine ⟨r, ?_⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, sub_eq_zero] at hr
    exact hr
  obtain ⟨r, hr⟩ := hr_ex
  have h2L : (2 : L) ≠ 0 := fun h0 ↦ h2 (φ.injective (by simpa only [map_ofNat, map_zero] using h0))
  let eg := e g
  have heg_pos : 0 < eg.orderTop := by dsimp [eg]; rw [he_ord]; exact orderTop_add_self_pos hg_ord
  let fL : L⟦X⟧ := PowerSeries.mk fun k : ℕ ↦ φ (eg.coeff (k + 1))
  obtain ⟨s, hs⟩ := exists_sq_one_add_X_mul h2L fL
  let Φ : K⸨X⸩ →+* L⸨X⸩ := (HahnSeries.mapRingHom φ).comp e
  have hΦ_apply : ∀ z : K⸨X⸩, Φ z = HahnSeries.mapRingHom φ (e z) := fun _ ↦ rfl
  have hΦ_inj : Function.Injective Φ :=
    (HahnSeries.mapRingHom_injective φ.injective).comp he_inj
  have heg_eq : HahnSeries.mapRingHom φ (1 + eg) = ((1 + PowerSeries.X * fL : L⟦X⟧) : L⸨X⸩) := by
    refine HahnSeries.ext (funext fun d ↦ ?_)
    rw [HahnSeries.coeff_mapRingHom, map_add, map_one, HahnSeries.coeff_add, HahnSeries.coeff_one]
    change _ = ((1 : L⸨X⸩) + ((PowerSeries.X * fL : L⟦X⟧) : L⸨X⸩)).coeff d
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, PowerSeries.coeff_coe]
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : eg.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop heg_pos
      simp [h0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X]
    · by_cases hdpos : d < 0
      · have hneg : eg.coeff d = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr hdpos).trans heg_pos)
        simp [hd0, hdpos, hneg]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hdpos)
        rcases k with _ | m
        · exact absurd rfl hd0
        · have hne0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hnlt : ¬ ((m + 1 : ℕ) : ℤ) < 0 := by omega
          simp only [hne0, ↓reduceIte, zero_add, hnlt, Int.natAbs_natCast,
            PowerSeries.coeff_succ_X_mul, fL, PowerSeries.coeff_mk]
          rfl
  have hab_sq : IsSquare (Φ a * Φ b) := by
    have he_s : e (HahnSeries.single n u) = HahnSeries.single (2 * n) u := by
      ext d
      by_cases h2d : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2d
        rw [(he_spec _ k).1, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs with h1 h2 <;> try rfl
        · omega
        · omega
      · rw [(he_spec _ 0).2 d h2d, HahnSeries.coeff_single]
        rw [ite_eq_right]; intro h; apply h2d; exact ⟨n, h⟩
    have hΦ_ab : Φ ab = (HahnSeries.single n r * ((s : L⟦X⟧) : L⸨X⸩)) ^ 2 := by
      rw [hΦ_apply, hab_fac, map_mul, map_mul, he_s, map_add, map_one]
      have hsingle : HahnSeries.mapRingHom φ (HahnSeries.single (2 * n) u) =
          HahnSeries.single n r ^ 2 := by
        ext d
        rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, sq, HahnSeries.single_mul_single,
          HahnSeries.coeff_single]
        split_ifs with h1 h2
        · rw [← sq, hr]
        · omega
        · omega
        · simp
      rw [hsingle, heg_eq, show (1 + PowerSeries.X * fL : L⟦X⟧) = s ^ 2 from hs.symm,
        PowerSeries.coe_pow]
      ring
    refine ⟨HahnSeries.single n r * (s : L⸨X⸩), ?_⟩
    rw [← map_mul Φ a b]; change Φ ab = _; rw [hΦ_ab, sq]
  have hqΦ : 0 < (Φ q).orderTop := by
    rw [hΦ_apply, HahnSeries.mapRingHom_apply]
    rwa [orderTop_map_of_injective _ φ.injective]
  have hq0Φ : Φ q ≠ 0 := fun h ↦ hq0 (hΦ_inj (h.trans (map_zero Φ).symm))
  have haΦ : Φ a ≠ 0 := fun h ↦ ha (hΦ_inj (h.trans (map_zero Φ).symm))
  have hbΦ : Φ b ≠ 0 := fun h ↦ hb (hΦ_inj (h.trans (map_zero Φ).symm))
  have hcΦ : Φ c ≠ 0 := fun h ↦ hc (hΦ_inj (h.trans (map_zero Φ).symm))
  have hqaΦ : ∀ m : ℤ, Φ a ≠ (Φ q) ^ m := fun m hm ↦
    hqa m (hΦ_inj (hm.trans (map_zpow₀ Φ q m).symm))
  have hqbΦ : ∀ m : ℤ, Φ b ≠ (Φ q) ^ m := fun m hm ↦
    hqb m (hΦ_inj (hm.trans (map_zpow₀ Φ q m).symm))
  have hqcΦ : ∀ m : ℤ, Φ c ≠ (Φ q) ^ m := fun m hm ↦
    hqc m (hΦ_inj (hm.trans (map_zpow₀ Φ q m).symm))
  have hqabcΦ : ∀ m : ℤ, Φ a * Φ b * Φ c ≠ (Φ q) ^ m := fun m hm ↦ hqabc m (hΦ_inj (by
    rw [map_mul, map_mul, map_zpow₀]; exact hm))
  have hchanL := chan_genchan_of_isSquare hqΦ hq0Φ haΦ hbΦ hcΦ hab_sq hqaΦ hqbΦ hqcΦ hqabcΦ
  have hΦ_qb : ∀ w : K⸨X⸩, Φ (qBracket w q) = qBracket (Φ w) (Φ q) := fun w ↦ by
    rw [hΦ_apply, hΦ_apply, hΦ_apply, embDomain_two_qBracket e he_ord w q hq,
      mapRingHom_qBracket φ (e w) (e q) hq_e]
  have hΦ_j : Φ (jSeries 1 q) = jSeries 1 (Φ q) := by
    rw [hΦ_apply, hΦ_apply]
    simp only [jSeries_def, pow_one]
    rw [embDomain_two_qPochInf e he_ord q q hq, HahnSeries.mapRingHom_apply,
      HahnSeries.mapRingHom_apply,
      map_qPochInf φ _ hq_e (by rwa [← HahnSeries.mapRingHom_apply, ← hΦ_apply]),
      ← HahnSeries.mapRingHom_apply]
  have hΦ_xl : ∀ {w : K⸨X⸩}, w ≠ 0 → Φ (Xlam w q) = Xlam (Φ w) (Φ q) := fun {w} hw ↦ by
    rw [hΦ_apply, hΦ_apply, hΦ_apply, Xlam_of_embDomain_two e he_spec hq hw,
      Xlam_map φ hq_e (fun h ↦ hw (he_inj (h.trans (map_zero e).symm)))]
  refine hΦ_inj ?_
  simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one,
    hΦ_qb, hΦ_j, hΦ_xl ha, hΦ_xl hb, hΦ_xl hc, hΦ_xl (mul_ne_zero (mul_ne_zero ha hb) hc)]
  simpa only [map_mul] using hchanL

end GenChanGeneral

end Papers.arxiv_2307_09853
