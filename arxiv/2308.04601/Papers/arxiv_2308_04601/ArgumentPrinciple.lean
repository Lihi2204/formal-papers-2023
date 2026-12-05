module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04601.Defs

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Symmetry Lemma, Argument Principle, and Constancy of Root Counts

This module formalizes:
- Lemma 3.1: a counterexample to the literal statement for arbitrary Laurent
  polynomials without symmetry (`lem1_counterexample`) and the sharp repaired statement under
  variable-swap and variable-inversion symmetry (`lem1_symmetric`).
- The polynomial argument principle on circles (`card_roots_lt_eq_logDeriv_circleIntegral`).
- Propositions 7.2 and 3.2: constancy of
  `rootsInsideCount` and `laurentOrder` across the complementary torus and across connected
  components of `(torusImage a P)ᶜ`, together with `prop_allin1_zeroCount_counterexample`
  illustrating why clearing the generic pole order $y^{v_2}$ (rather than counting only nonzero
  zeros) is essential.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Lemma 3.1 (`\label{Lem1}`, L342–350): `lem1_counterexample`, `lem1_symmetric`.
  - Proposition 3.2 (`\label{allin1}`, L362–364) and §3.1 (L433–466): `prop_allin1`,
    `prop_allin1_zeroCount_counterexample`.
  - Proposition 7.2 (`\label{allin1n}`, L975–977): `rootsInsideCount_const_on_torus`,
    `laurentOrder_const_on_torus`, `rootsInsideCount_const_on_connected`,
    `laurentOrder_const_on_connected`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus Complex Polynomial
open scoped ComplexConjugate

/-! ### Lemma 3.1: Counterexample and Sharp Repair -/

/-- Counterexample to the literal statement of Lemma 3.1: for the non-symmetric
Laurent polynomial $Q(x, y) = x$ (which has no constant term), $r = 0$, $a = 2$, $b = 1$,
$\mathrm{m}_{2, 1}(Q_0) = \log 2$, whereas $\mathrm{m}_{1, 2}(Q_0) = 0$ and
$\mathrm{m}_{1/2, 1}(Q_0) = -\log 2$. -/
theorem lem1_counterexample :
    ∃ (Q : LaurentPoly 2) (r : ℂ) (a b : ℝ),
      HasNoConstTerm Q ∧ 0 < a ∧ 0 < b ∧
        generalizedMahlerMeasure2 a b (familyPoly Q r) ≠
          generalizedMahlerMeasure2 b a (familyPoly Q r) ∧
        generalizedMahlerMeasure2 a b (familyPoly Q r) ≠
          generalizedMahlerMeasure2 a⁻¹ b (familyPoly Q r) := by
  refine ⟨varX, 0, 2, 1, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hasNoConstTerm_iff, constTerm_def, varX_def, laurentVarPow_def]
    simp [AddMonoidAlgebra.coeff_single]
  · have hfam : familyPoly varX 0 = laurentMonomial (Pi.single 0 (1 : ℤ)) (-1) := by
      rw [familyPoly_def, laurentC_def, varX_def, laurentVarPow_def, laurentMonomial_def]
      ext m
      simp [AddMonoidAlgebra.coeff_single]
    have h21 : generalizedMahlerMeasure2 2 1 (familyPoly varX 0) = Real.log 2 := by
      rw [generalizedMahlerMeasure2_def, hfam,
        generalizedMahlerMeasure_monomial (fun i ↦ by fin_cases i <;> norm_num) _ (by norm_num)]
      simp [Fin.sum_univ_two]
    have h12 : generalizedMahlerMeasure2 1 2 (familyPoly varX 0) = 0 := by
      rw [generalizedMahlerMeasure2_def, hfam,
        generalizedMahlerMeasure_monomial (fun i ↦ by fin_cases i <;> norm_num) _ (by norm_num)]
      simp [Fin.sum_univ_two]
    rw [h21, h12]
    exact ne_of_gt (Real.log_pos (by norm_num))
  · have hfam : familyPoly varX 0 = laurentMonomial (Pi.single 0 (1 : ℤ)) (-1) := by
      rw [familyPoly_def, laurentC_def, varX_def, laurentVarPow_def, laurentMonomial_def]
      ext m
      simp [AddMonoidAlgebra.coeff_single]
    have h21 : generalizedMahlerMeasure2 2 1 (familyPoly varX 0) = Real.log 2 := by
      rw [generalizedMahlerMeasure2_def, hfam,
        generalizedMahlerMeasure_monomial (fun i ↦ by fin_cases i <;> norm_num) _ (by norm_num)]
      simp [Fin.sum_univ_two]
    have hinv : generalizedMahlerMeasure2 (2 : ℝ)⁻¹ 1 (familyPoly varX 0) = -Real.log 2 := by
      rw [generalizedMahlerMeasure2_def, hfam,
        generalizedMahlerMeasure_monomial (fun i ↦ by fin_cases i <;> norm_num) _ (by norm_num)]
      simp [Fin.sum_univ_two]
    rw [h21, hinv]
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

private lemma fourier_one_neg_eq_inv (t : UnitAddCircle) :
    (fourier 1 (-t) : ℂ) = (fourier 1 t : ℂ)⁻¹ := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    change (fourier 1 ((-x : ℝ) : UnitAddCircle) : ℂ) = (fourier 1 (x : UnitAddCircle) : ℂ)⁻¹
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_neg]
    congr 1
    push_cast
    ring

private lemma measurePreserving_neg_unitAddCircle :
    MeasurePreserving (fun t : UnitAddCircle ↦ -t) volume volume :=
  Measure.measurePreserving_neg volume

private lemma measurePreserving_negCoord_torus2 (b0 b1 : Bool) :
    MeasurePreserving
      (fun θ : UnitAddTorus (Fin 2) ↦ fun i : Fin 2 ↦
        if (if i = 0 then b0 else b1) then -θ i else θ i)
      volume volume := by
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))) =
      Measure.pi fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle) := rfl
  rw [hvol]
  let f : Fin 2 → UnitAddCircle → UnitAddCircle :=
    fun i t ↦ if (if i = 0 then b0 else b1) then -t else t
  have hmp : ∀ i : Fin 2, MeasurePreserving (f i) volume volume := by
    intro i
    dsimp only [f]
    by_cases h : (if i = 0 then b0 else b1) = true
    · simp only [h, ↓reduceIte]
      exact measurePreserving_neg_unitAddCircle
    · simp only [h]
      exact MeasurePreserving.id volume
  exact MeasureTheory.measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) hmp

private lemma torusParam_pairRadii_eq_pairPoint (a b : ℝ) (θ : UnitAddTorus (Fin 2)) :
    torusParam (pairRadii a b) θ =
      pairPoint ((a : ℂ) * fourier 1 (θ 0)) ((b : ℂ) * fourier 1 (θ 1)) := by
  ext i
  fin_cases i <;> simp

/-- Sharp repaired **Lemma 3.1**: if $Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$ is
invariant under $(x, y) \mapsto (y, x)$, $(x, y) \mapsto (x^{-1}, y)$, and
$(x, y) \mapsto (x, y^{-1})$ on $(\mathbb{C}^*)^2$, then for all $a, b > 0$ and $r \in \mathbb{C}$,
$\mathrm{m}_{a, b}(Q_r) = \mathrm{m}_{b, a}(Q_r) = \mathrm{m}_{a^{-1}, b}(Q_r)
= \mathrm{m}_{a^{-1}, b^{-1}}(Q_r)$. -/
theorem lem1_symmetric {Q : LaurentPoly 2}
    (hswap : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent Q (pairPoint y x) = evalLaurent Q (pairPoint x y))
    (hinvX : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent Q (pairPoint x⁻¹ y) = evalLaurent Q (pairPoint x y))
    (hinvY : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent Q (pairPoint x y⁻¹) = evalLaurent Q (pairPoint x y))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℂ) :
    generalizedMahlerMeasure2 a b (familyPoly Q r) =
      generalizedMahlerMeasure2 b a (familyPoly Q r) ∧
    generalizedMahlerMeasure2 a b (familyPoly Q r) =
      generalizedMahlerMeasure2 a⁻¹ b (familyPoly Q r) ∧
    generalizedMahlerMeasure2 a b (familyPoly Q r) =
      generalizedMahlerMeasure2 a⁻¹ b⁻¹ (familyPoly Q r) := by
  have hab : ∀ i : Fin 2, 0 < pairRadii a b i := by
    intro i; fin_cases i <;> simp [ha, hb]
  have hx_ne : ∀ θ : UnitAddTorus (Fin 2), (a : ℂ) * fourier 1 (θ 0) ≠ 0 :=
    fun θ ↦ by simpa using torusParam_ne_zero hab θ 0
  have hy_ne : ∀ θ : UnitAddTorus (Fin 2), (b : ℂ) * fourier 1 (θ 1) ≠ 0 :=
    fun θ ↦ by simpa using torusParam_ne_zero hab θ 1
  refine ⟨?_, ?_, ?_⟩
  · rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure2_def,
      generalizedMahlerMeasure_def, generalizedMahlerMeasure_def]
    let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ UnitAddCircle) (Equiv.swap (0 : Fin 2) 1)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : Fin 2 ↦ UnitAddCircle) (Equiv.swap (0 : Fin 2) 1)
    rw [← hmp.integral_comp' (g := fun θ ↦ Real.log ‖evalLaurent (familyPoly Q r)
      (torusParam (pairRadii b a) θ)‖)]
    congr 1; ext θ
    simp only [evalLaurent_familyPoly, torusParam_pairRadii_eq_pairPoint]
    have he0 : e θ 0 = θ 1 := by
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have he1 : e θ 1 = θ 0 := by
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [he0, he1, hswap ((a : ℂ) * fourier 1 (θ 0)) ((b : ℂ) * fourier 1 (θ 1))
      (hx_ne θ) (hy_ne θ)]
  · rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure2_def,
      generalizedMahlerMeasure_def, generalizedMahlerMeasure_def]
    let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
      MeasurableEquiv.piCongrRight fun i : Fin 2 ↦
        if i = 0 then MeasurableEquiv.neg UnitAddCircle else MeasurableEquiv.refl UnitAddCircle
    have hmp : MeasurePreserving e volume volume := by
      have h := measurePreserving_negCoord_torus2 true false
      have heq : (e : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
          fun θ i ↦ if (if i = 0 then true else false) then -θ i else θ i := by
        ext θ i; fin_cases i <;> rfl
      rw [heq]; exact h
    rw [← hmp.integral_comp' (g := fun θ ↦ Real.log ‖evalLaurent (familyPoly Q r)
      (torusParam (pairRadii a⁻¹ b) θ)‖)]
    congr 1; ext θ
    simp only [evalLaurent_familyPoly, torusParam_pairRadii_eq_pairPoint]
    have he0 : e θ 0 = -θ 0 := rfl
    have he1 : e θ 1 = θ 1 := rfl
    rw [he0, he1, fourier_one_neg_eq_inv]
    have hinv : ((a⁻¹ : ℝ) : ℂ) * (fourier 1 (θ 0) : ℂ)⁻¹ =
        ((a : ℂ) * fourier 1 (θ 0))⁻¹ := by
      rw [Complex.ofReal_inv, mul_inv]
    rw [hinv, hinvX ((a : ℂ) * fourier 1 (θ 0)) ((b : ℂ) * fourier 1 (θ 1))
      (hx_ne θ) (hy_ne θ)]
  · rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure2_def,
      generalizedMahlerMeasure_def, generalizedMahlerMeasure_def]
    let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
      MeasurableEquiv.piCongrRight fun _ : Fin 2 ↦ MeasurableEquiv.neg UnitAddCircle
    have hmp : MeasurePreserving e volume volume := by
      have h := measurePreserving_negCoord_torus2 true true
      have heq : (e : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
          fun θ i ↦ if (if i = 0 then true else true) then -θ i else θ i := by
        ext θ i; fin_cases i <;> rfl
      rw [heq]; exact h
    rw [← hmp.integral_comp' (g := fun θ ↦ Real.log ‖evalLaurent (familyPoly Q r)
      (torusParam (pairRadii a⁻¹ b⁻¹) θ)‖)]
    congr 1; ext θ
    simp only [evalLaurent_familyPoly, torusParam_pairRadii_eq_pairPoint]
    have he0 : e θ 0 = -θ 0 := rfl
    have he1 : e θ 1 = -θ 1 := rfl
    rw [he0, he1, fourier_one_neg_eq_inv, fourier_one_neg_eq_inv]
    have hinv1 : ((a⁻¹ : ℝ) : ℂ) * (fourier 1 (θ 0) : ℂ)⁻¹ =
        ((a : ℂ) * fourier 1 (θ 0))⁻¹ := by
      rw [Complex.ofReal_inv, mul_inv]
    have hinv2 : ((b⁻¹ : ℝ) : ℂ) * (fourier 1 (θ 1) : ℂ)⁻¹ =
        ((b : ℂ) * fourier 1 (θ 1))⁻¹ := by
      rw [Complex.ofReal_inv, mul_inv]
    rw [hinv1, hinv2, hinvY (((a : ℂ) * fourier 1 (θ 0))⁻¹) ((b : ℂ) * fourier 1 (θ 1))
      (inv_ne_zero (hx_ne θ)) (hy_ne θ),
      hinvX ((a : ℂ) * fourier 1 (θ 0)) ((b : ℂ) * fourier 1 (θ 1)) (hx_ne θ) (hy_ne θ)]

/-! ### Polynomial Argument Principle on Circles -/

private lemma logDeriv_prod_linear (c : ℂ) (hc : c ≠ 0) (s : Multiset ℂ) (z : ℂ)
    (hz : z ∉ s) :
    let q : Polynomial ℂ := C c * (s.map (fun r ↦ X - C r)).prod
    q.derivative.eval z / q.eval z = (s.map fun r ↦ (z - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Polynomial.derivative_C]
  | cons r t ih =>
    have hzr : z ≠ r := fun h ↦ hz (h ▸ Multiset.mem_cons_self r t)
    have hzt : z ∉ t := fun h ↦ hz (Multiset.mem_cons_of_mem h)
    have ih' := ih hzt
    dsimp only at ih' ⊢
    set q₀ : Polynomial ℂ := C c * (t.map fun r ↦ X - C r).prod
    have hq₀_ne : q₀.eval z ≠ 0 := by
      simp only [q₀, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def]
      refine mul_ne_zero hc (Multiset.prod_ne_zero fun h0 ↦ ?_)
      rw [Multiset.mem_map] at h0
      obtain ⟨w, hw, hzw⟩ := h0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hzw
      exact hzt (hzw ▸ hw)
    have hprod : C c * ((r ::ₘ t).map fun w ↦ X - C w).prod = (X - C r) * q₀ := by
      rw [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hprod, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    generalize hq_eq : q₀ = q at hq₀_ne ih' ⊢
    rw [eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons,
      Multiset.sum_cons, ← ih']
    have hzr' : z - r ≠ 0 := sub_ne_zero.mpr hzr
    field_simp [hzr', hq₀_ne]

private lemma circleIntegral_sub_inv_of_gt {R : ℝ} (hR : 0 < R) {r : ℂ} (hr : R < ‖r‖) :
    (∮ z in C(0, R), (z - r)⁻¹) = 0 := by
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (z - r)⁻¹) (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 (ne_of_gt hR)]
    intro z hz
    have hne : z - r ≠ 0 := by
      intro h0
      have hzr : z = r := sub_eq_zero.mp h0
      rw [hzr, Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    exact ((differentiableAt_id.sub (differentiableAt_const r)).inv hne).differentiableWithinAt
  exact hdiff.circleIntegral_eq_zero hR.le

private lemma circleIntegrable_sub_inv_of_ne {R : ℝ} (hR : 0 < R) {r : ℂ} (hr : ‖r‖ ≠ R) :
    CircleIntegrable (fun z : ℂ ↦ (z - r)⁻¹) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le ?_
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hne : z - r ≠ 0 := by
    intro h0
    exact hr ((sub_eq_zero.mp h0) ▸ hz)
  exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt

private lemma circleIntegral_multiset_sum {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, ‖r‖ ≠ R) :
    (∮ z in C(0, R), (s.map fun r ↦ (z - r)⁻¹).sum) =
      (2 * Real.pi * Complex.I) * ((s.filter fun r ↦ ‖r‖ < R).card : ℂ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [circleIntegral]
  | cons r t ih =>
    have hr : ‖r‖ ≠ R := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ w ∈ t, ‖w‖ ≠ R := fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
    have hci_r : CircleIntegrable (fun z ↦ (z - r)⁻¹) 0 R :=
      circleIntegrable_sub_inv_of_ne hR hr
    have hci_t : CircleIntegrable (fun z ↦ (t.map fun w ↦ (z - w)⁻¹).sum) 0 R := by
      refine ContinuousOn.circleIntegrable hR.le ?_
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hcont : ∀ (u : Multiset ℂ), (∀ w ∈ u, ‖w‖ ≠ R) →
          ContinuousWithinAt (fun z ↦ (u.map fun w ↦ (z - w)⁻¹).sum) (Metric.sphere 0 R) z := by
        intro u hu
        induction u using Multiset.induction_on with
        | empty => simp [continuousWithinAt_const]
        | cons w u' ihu =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have hne : z - w ≠ 0 := by
            intro h0; exact hu w (Multiset.mem_cons_self w u') ((sub_eq_zero.mp h0) ▸ hz)
          exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt.add
            (ihu fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx))
      exact hcont t ht
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [circleIntegral.integral_add hci_r hci_t, ih ht]
    by_cases hlt : ‖r‖ < R
    · have hmem : r ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right]
      rw [circleIntegral.integral_sub_inv_of_mem_ball hmem,
        Multiset.filter_cons_of_pos t hlt, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      ring
    · have hgt : R < ‖r‖ := lt_of_le_of_ne (not_lt.mp hlt) hr.symm
      rw [circleIntegral_sub_inv_of_gt hR hgt, Multiset.filter_cons_of_neg t hlt, zero_add]

/-- **Polynomial Argument Principle**: if a complex polynomial $p \in \mathbb{C}[X]$ has no zeros
on the circle $|z| = R$ ($R > 0$), then the number of roots of $p$ (counted with multiplicity) in
the open disk $|z| < R$ equals $\frac{1}{2\pi i} \oint_{|z| = R} \frac{p'(z)}{p(z)}\, dz$. -/
theorem card_roots_lt_eq_logDeriv_circleIntegral (p : Polynomial ℂ) {R : ℝ} (hR : 0 < R)
    (hno : ∀ z : ℂ, ‖z‖ = R → p.eval z ≠ 0) :
    ((p.roots.filter fun z ↦ ‖z‖ < R).card : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), p.derivative.eval z / p.eval z := by
  have hp_ne : p ≠ 0 := by
    intro h0
    have hRnorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact hno (R : ℂ) hRnorm (by simp [h0])
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hsplit : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hcongr : (∮ z in C(0, R), p.derivative.eval z / p.eval z) =
      ∮ z in C(0, R), (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hzn : z ∉ p.roots := fun hm ↦ hno z hz ((Polynomial.mem_roots hp_ne).mp hm)
    conv_lhs => rw [hsplit]
    exact logDeriv_prod_linear p.leadingCoeff hlc_ne p.roots z hzn
  have hroots_ne : ∀ r ∈ p.roots, ‖r‖ ≠ R := by
    intro r hr hnorm
    exact hno r hnorm ((Polynomial.mem_roots hp_ne).mp hr)
  rw [hcongr, circleIntegral_multiset_sum hR p.roots hroots_ne]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [h2pi]

/-! ### Propositions 7.2 and 3.2 -/

/-- `poleOrderVar j (familyPoly P k)` is independent of `k` and equals `poleOrderVar j P`. -/
theorem poleOrderVar_familyPoly {n : ℕ} (j : Fin n) (P : LaurentPoly n) (k : ℂ) :
    poleOrderVar j (familyPoly P k) = poleOrderVar j P := by
  classical
  rw [poleOrderVar_def, poleOrderVar_def, familyPoly_def, laurentC_def]
  apply le_antisymm
  · refine Finset.sup_le fun m hm ↦ ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hmem : m ∈ P.coeff.support := by
        rw [Finsupp.mem_support_iff] at hm ⊢
        intro h0
        apply hm
        simp [AddMonoidAlgebra.coeff_single, hm0, h0]
      exact Finset.le_sup (f := fun α : Fin n → ℤ ↦ (-α j).toNat) hmem
  · refine Finset.sup_le fun m hm ↦ ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hmem : m ∈ (AddMonoidAlgebra.single 0 k - P).coeff.support := by
        rw [Finsupp.mem_support_iff] at hm ⊢
        simp [AddMonoidAlgebra.coeff_single, hm0, hm]
      exact Finset.le_sup (f := fun α : Fin n → ℤ ↦ (-α j).toNat) hmem

/-- `slicePoly j u (familyPoly P k)` depends affinely on `k`:
`slicePoly j u (familyPoly P k) = Polynomial.monomial (poleOrderVar j P) k - slicePoly j u P`. -/
theorem slicePoly_familyPoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) (k : ℂ) :
    slicePoly j u (familyPoly P k) =
      Polynomial.monomial (poleOrderVar j P) k - slicePoly j u P := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
  refine hinf.mono fun y hy ↦ ?_
  have hy0 : y ≠ 0 := hy
  simp only [Set.mem_ofPred_eq, eval_slicePoly j u _ hy0, poleOrderVar_familyPoly,
    evalLaurent_familyPoly, eval_sub, Polynomial.eval_monomial]
  ring

/-- `realSlicePoint j a` equals `torusParam (omitRadius j a) 0`. -/
theorem realSlicePoint_eq_torusParam_zero {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) :
    realSlicePoint j a = torusParam (omitRadius j a) 0 := by
  ext i
  simp [realSlicePoint_apply, torusParam_apply, omitRadius_apply]

private lemma eval_slicePoly_torusParam_ne_zero {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ} (hk : k ∉ torusImage a P)
    (θ : UnitAddTorus (Fin m)) {z : ℂ} (hz : ‖z‖ = a j) :
    (slicePoly j (torusParam (omitRadius j a) θ) (familyPoly P k)).eval z ≠ 0 := by
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith [ha j]
  rw [eval_slicePoly j _ _ hz_ne, evalLaurent_familyPoly]
  refine mul_ne_zero (pow_ne_zero _ hz_ne) ?_
  intro hsub
  have heq : evalLaurent P (j.insertNth z (torusParam (omitRadius j a) θ)) = k :=
    (sub_eq_zero.mp hsub).symm
  apply hk
  rw [mem_torusImage_iff]
  have hunit : ‖z / (a j : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg (ha j).le, div_self (ne_of_gt (ha j))]
  let w : Circle := ⟨z / (a j : ℂ), mem_sphere_zero_iff_norm.mpr hunit⟩
  let φ₀ : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm w
  have hφ₀ : (fourier 1 φ₀ : ℂ) = z / (a j : ℂ) := by
    have h1 : AddCircle.toCircle φ₀ = w := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply w
    have h2 : (fourier 1 φ₀ : ℂ) = (AddCircle.toCircle φ₀ : ℂ) := by
      simp [fourier_apply, one_smul]
    rw [h2, h1]
  let ψ : UnitAddTorus (Fin (m + 1)) := j.insertNth φ₀ θ
  refine ⟨ψ, ?_⟩
  have hpar : torusParam a ψ = j.insertNth z (torusParam (omitRadius j a) θ) := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [torusParam_apply, ψ, Fin.insertNth_apply_same, hφ₀]
      exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (ne_of_gt (ha i)))
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [torusParam_apply, ψ, Fin.insertNth_apply_succAbove, omitRadius_apply]
  rw [hpar, heq]

/-- Continuity of `(θ, z) ↦ (slicePoly j (torusParam (omitRadius j a) θ) P).eval z`. -/
private lemma continuous_eval_slicePoly_torusParam {m : ℕ} (j : Fin (m + 1))
    {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) :
    Continuous (fun p : UnitAddTorus (Fin m) × ℂ ↦
      (slicePoly j (torusParam (omitRadius j a) p.1) P).eval p.2) := by
  classical
  have hsum : ∀ (S : Finset (Fin (m + 1) → ℤ)),
      Continuous (fun p : UnitAddTorus (Fin m) × ℂ ↦
        ∑ α ∈ S, (P.coeff α * ∏ i : Fin m,
          (torusParam (omitRadius j a) p.1 i) ^ (α (j.succAbove i))) *
            p.2 ^ (α j + (poleOrderVar j P : ℤ)).toNat) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using continuous_const
    | insert α s hαs ih =>
      simp_rw [Finset.sum_insert hαs]
      refine Continuous.add ?_ ih
      have hprod : ∀ (T : Finset (Fin m)),
          Continuous (fun θ : UnitAddTorus (Fin m) ↦
            ∏ i ∈ T, (torusParam (omitRadius j a) θ i) ^ (α (j.succAbove i))) := by
        intro T
        induction T using Finset.induction with
        | empty => simpa using continuous_const
        | insert i t hit iht =>
          simp_rw [Finset.prod_insert hit]
          have ha' : ∀ l, 0 < omitRadius j a l := fun l ↦ by
            rw [omitRadius_apply]; exact ha (j.succAbove l)
          have hbase : Continuous (fun θ : UnitAddTorus (Fin m) ↦
              torusParam (omitRadius j a) θ i) := by
            simp_rw [torusParam_apply]
            exact continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
          exact (hbase.zpow₀ _ (fun θ ↦ Or.inl (torusParam_ne_zero ha' θ i))).mul iht
      exact (continuous_const.mul ((hprod Finset.univ).comp continuous_fst)).mul
        (continuous_snd.pow _)
  have heq : (fun p : UnitAddTorus (Fin m) × ℂ ↦
      (slicePoly j (torusParam (omitRadius j a) p.1) P).eval p.2) =
      fun p : UnitAddTorus (Fin m) × ℂ ↦
        ∑ α ∈ P.coeff.support, (P.coeff α * ∏ i : Fin m,
          (torusParam (omitRadius j a) p.1 i) ^ (α (j.succAbove i))) *
            p.2 ^ (α j + (poleOrderVar j P : ℤ)).toNat := by
    ext ⟨θ, z⟩
    rw [slicePoly_def, Finsupp.sum]
    change Polynomial.evalRingHom z _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact Polynomial.eval_monomial
  rw [heq]
  exact hsum P.coeff.support

/-- Continuity of `(θ, z) ↦ (slicePoly j (torusParam (omitRadius j a) θ) P).derivative.eval z`. -/
private lemma continuous_deriv_eval_slicePoly_torusParam {m : ℕ} (j : Fin (m + 1))
    {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) :
    Continuous (fun p : UnitAddTorus (Fin m) × ℂ ↦
      (slicePoly j (torusParam (omitRadius j a) p.1) P).derivative.eval p.2) := by
  classical
  have hsum : ∀ (S : Finset (Fin (m + 1) → ℤ)),
      Continuous (fun p : UnitAddTorus (Fin m) × ℂ ↦
        ∑ α ∈ S, (Polynomial.monomial (α j + (poleOrderVar j P : ℤ)).toNat
          (P.coeff α * ∏ i : Fin m,
            (torusParam (omitRadius j a) p.1 i) ^ (α (j.succAbove i)))).derivative.eval p.2) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using continuous_const
    | insert α s hαs ih =>
      simp_rw [Finset.sum_insert hαs]
      refine Continuous.add ?_ ih
      have hprod : ∀ (T : Finset (Fin m)),
          Continuous (fun θ : UnitAddTorus (Fin m) ↦
            ∏ i ∈ T, (torusParam (omitRadius j a) θ i) ^ (α (j.succAbove i))) := by
        intro T
        induction T using Finset.induction with
        | empty => simpa using continuous_const
        | insert i t hit iht =>
          simp_rw [Finset.prod_insert hit]
          have ha' : ∀ l, 0 < omitRadius j a l := fun l ↦ by
            rw [omitRadius_apply]; exact ha (j.succAbove l)
          have hbase : Continuous (fun θ : UnitAddTorus (Fin m) ↦
              torusParam (omitRadius j a) θ i) := by
            simp_rw [torusParam_apply]
            exact continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
          exact (hbase.zpow₀ _ (fun θ ↦ Or.inl (torusParam_ne_zero ha' θ i))).mul iht
      simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      exact ((continuous_const.mul ((hprod Finset.univ).comp continuous_fst)).mul
        continuous_const).mul (continuous_snd.pow _)
  have heq : (fun p : UnitAddTorus (Fin m) × ℂ ↦
      (slicePoly j (torusParam (omitRadius j a) p.1) P).derivative.eval p.2) =
      fun p : UnitAddTorus (Fin m) × ℂ ↦
        ∑ α ∈ P.coeff.support, (Polynomial.monomial (α j + (poleOrderVar j P : ℤ)).toNat
          (P.coeff α * ∏ i : Fin m,
            (torusParam (omitRadius j a) p.1 i) ^ (α (j.succAbove i)))).derivative.eval p.2 := by
    ext ⟨θ, z⟩
    rw [slicePoly_def, Finsupp.sum, map_sum]
    change Polynomial.evalRingHom z _ = _
    rw [map_sum]
    rfl
  rw [heq]
  exact hsum P.coeff.support

private lemma continuousOn_rootsInsideCount_cast {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) :
    ContinuousOn
      (fun p : UnitAddTorus (Fin m) × ℂ ↦
        (rootsInsideCount j a (torusParam (omitRadius j a) p.1) (familyPoly P p.2) : ℂ))
      (Set.univ ×ˢ (torusImage a P)ᶜ) := by
  let S : Set (UnitAddTorus (Fin m) × ℂ) := Set.univ ×ˢ (torusImage a P)ᶜ
  have hEq : Set.EqOn
      (fun p : UnitAddTorus (Fin m) × ℂ ↦
        (rootsInsideCount j a (torusParam (omitRadius j a) p.1) (familyPoly P p.2) : ℂ))
      (fun p : UnitAddTorus (Fin m) × ℂ ↦
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C(0, a j),
            (slicePoly j (torusParam (omitRadius j a) p.1) (familyPoly P p.2)).derivative.eval z /
              (slicePoly j (torusParam (omitRadius j a) p.1) (familyPoly P p.2)).eval z)
      S := by
    intro ⟨θ, k⟩ ⟨_, hk⟩
    dsimp only
    rw [rootsInsideCount_def]
    exact card_roots_lt_eq_logDeriv_circleIntegral _ (ha j) fun z hz ↦
      eval_slicePoly_torusParam_ne_zero j ha P hk θ hz
  refine ContinuousOn.congr ?_ hEq
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_const.mul ?_
  let F : S → ℝ → ℂ := fun p t ↦
    deriv (circleMap 0 (a j)) t •
      ((slicePoly j (torusParam (omitRadius j a) p.1.1) (familyPoly P p.1.2)).derivative.eval
          (circleMap 0 (a j) t) /
        (slicePoly j (torusParam (omitRadius j a) p.1.1) (familyPoly P p.1.2)).eval
          (circleMap 0 (a j) t))
  have hF_cont : Continuous F.uncurry := by
    have hcm : Continuous (fun q : S × ℝ ↦ circleMap 0 (a j) q.2) :=
      (continuous_circleMap 0 (a j)).comp continuous_snd
    have hdcm : Continuous (fun q : S × ℝ ↦ deriv (circleMap 0 (a j)) q.2) := by
      simp_rw [deriv_circleMap]
      exact hcm.mul continuous_const
    have hnum : Continuous (fun q : S × ℝ ↦
        (slicePoly j (torusParam (omitRadius j a) q.1.1.1)
          (familyPoly P q.1.1.2)).derivative.eval (circleMap 0 (a j) q.2)) := by
      simp_rw [slicePoly_familyPoly, derivative_sub, Polynomial.derivative_monomial, eval_sub,
        Polynomial.eval_monomial]
      have h1 : Continuous (fun q : S × ℝ ↦
          q.1.1.2 * (poleOrderVar j P : ℂ) * (circleMap 0 (a j) q.2) ^ (poleOrderVar j P - 1)) :=
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).mul
          continuous_const).mul (hcm.pow _)
      have h2 : Continuous (fun q : S × ℝ ↦
          (slicePoly j (torusParam (omitRadius j a) q.1.1.1) P).derivative.eval
            (circleMap 0 (a j) q.2)) :=
        (continuous_deriv_eval_slicePoly_torusParam j ha P).comp
          (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk hcm)
      exact h1.sub h2
    have hden : Continuous (fun q : S × ℝ ↦
        (slicePoly j (torusParam (omitRadius j a) q.1.1.1)
          (familyPoly P q.1.1.2)).eval (circleMap 0 (a j) q.2)) := by
      simp_rw [slicePoly_familyPoly, eval_sub, Polynomial.eval_monomial]
      have h1 : Continuous (fun q : S × ℝ ↦
          q.1.1.2 * (circleMap 0 (a j) q.2) ^ (poleOrderVar j P)) :=
        ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).mul (hcm.pow _)
      have h2 : Continuous (fun q : S × ℝ ↦
          (slicePoly j (torusParam (omitRadius j a) q.1.1.1) P).eval (circleMap 0 (a j) q.2)) :=
        (continuous_eval_slicePoly_torusParam j ha P).comp
          (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk hcm)
      exact h1.sub h2
    have hden_ne : ∀ q : S × ℝ,
        (slicePoly j (torusParam (omitRadius j a) q.1.1.1)
          (familyPoly P q.1.1.2)).eval (circleMap 0 (a j) q.2) ≠ 0 := by
      intro ⟨⟨⟨θ, k⟩, ⟨_, hk⟩⟩, t⟩
      refine eval_slicePoly_torusParam_ne_zero j ha P hk θ ?_
      simp [norm_circleMap_zero, abs_of_pos (ha j)]
    exact hdcm.smul (hnum.div hden hden_ne)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 (2 * π)

private lemma connectedSpace_unitAddTorus (m : ℕ) : ConnectedSpace (UnitAddTorus (Fin m)) := by
  have : ConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.mk_surjective).connectedSpace continuous_quot_mk
  have h : IsPreconnected (Set.pi Set.univ fun _ : Fin m ↦ (Set.univ : Set UnitAddCircle)) :=
    isPreconnected_univ_pi fun _ ↦ isPreconnected_univ
  have hu : (Set.pi Set.univ fun _ : Fin m ↦ (Set.univ : Set UnitAddCircle)) = Set.univ := by
    ext; simp
  rw [hu] at h
  exact { isPreconnected_univ := h, toNonempty := ⟨fun _ ↦ 0⟩ }

/-- **Constancy of `rootsInsideCount` on `𝕋^{n-1} × V`**: for any connected set
$V \subseteq \mathbb{C} \setminus \mathcal{K}_{\mathfrak{a}}$, $\varrho_{\mathfrak{a}, k}^j(u)$
is constant as $(u, k)$ varies over $\mathbb{T}_{\widehat{\mathfrak{a}}_j}^{n-1} \times V$. -/
theorem rootsInsideCount_const_on_connected {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {V : Set ℂ}
    (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage a P)ᶜ)
    {θ₁ θ₂ : UnitAddTorus (Fin m)} {k₁ k₂ : ℂ} (hk₁ : k₁ ∈ V) (hk₂ : k₂ ∈ V) :
    rootsInsideCount j a (torusParam (omitRadius j a) θ₁) (familyPoly P k₁) =
      rootsInsideCount j a (torusParam (omitRadius j a) θ₂) (familyPoly P k₂) := by
  have := connectedSpace_unitAddTorus m
  have hprod_conn : IsConnected ((Set.univ : Set (UnitAddTorus (Fin m))) ×ˢ V) :=
    isConnected_univ.prod hV_conn
  have hcont : ContinuousOn
      (fun p : UnitAddTorus (Fin m) × ℂ ↦
        (rootsInsideCount j a (torusParam (omitRadius j a) p.1) (familyPoly P p.2) : ℂ))
      (Set.univ ×ˢ V) :=
    (continuousOn_rootsInsideCount_cast j ha P).mono (Set.prod_mono Set.Subset.rfl hV_sub)
  let f : UnitAddTorus (Fin m) × ℂ → ℕ :=
    fun p ↦ rootsInsideCount j a (torusParam (omitRadius j a) p.1) (familyPoly P p.2)
  have hf_cont : ContinuousOn f (Set.univ ×ˢ V) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_discrete_rng]
    intro n
    have hpre : Set.domRestrict (Set.univ ×ˢ V) f ⁻¹' {n} =
        (Set.domRestrict (Set.univ ×ˢ V) (fun p ↦ (f p : ℂ))) ⁻¹'
          Metric.ball (n : ℂ) (1 / 2) := by
      ext ⟨p, hp⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.domRestrict_apply, Metric.mem_ball,
        dist_eq_norm]
      constructor
      · intro h; subst h; simp
      · intro hlt
        by_contra hne
        have hge : (1 : ℝ) ≤ ‖(f p : ℂ) - (n : ℂ)‖ := by
          have hsub : ((f p : ℂ) - (n : ℂ)) = (((f p : ℤ) - (n : ℤ) : ℤ) : ℂ) := by
            push_cast; ring
          rw [hsub, Complex.norm_intCast]
          have hzne : (f p : ℤ) - (n : ℤ) ≠ 0 := by omega
          exact_mod_cast Int.one_le_abs hzne
        linarith
    rw [hpre]
    exact Metric.isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
  have himg := hprod_conn.isPreconnected.image f hf_cont
  have h1 : f (θ₁, k₁) ∈ f '' (Set.univ ×ˢ V) := ⟨(θ₁, k₁), ⟨trivial, hk₁⟩, rfl⟩
  have h2 : f (θ₂, k₂) ∈ f '' (Set.univ ×ˢ V) := ⟨(θ₂, k₂), ⟨trivial, hk₂⟩, rfl⟩
  exact himg.subsingleton h1 h2

/-- **Constancy of `laurentOrder` on `𝕋^{n-1} × V`**: for any connected set
$V \subseteq \mathbb{C} \setminus \mathcal{K}_{\mathfrak{a}}$, $\nu_{\mathfrak{a}, k}^j(u)$
is constant as $(u, k)$ varies over $\mathbb{T}_{\widehat{\mathfrak{a}}_j}^{n-1} \times V$. -/
theorem laurentOrder_const_on_connected {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {V : Set ℂ}
    (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage a P)ᶜ)
    {θ₁ θ₂ : UnitAddTorus (Fin m)} {k₁ k₂ : ℂ} (hk₁ : k₁ ∈ V) (hk₂ : k₂ ∈ V) :
    laurentOrder j a (torusParam (omitRadius j a) θ₁) (familyPoly P k₁) =
      laurentOrder j a (torusParam (omitRadius j a) θ₂) (familyPoly P k₂) := by
  rw [laurentOrder_def, laurentOrder_def, poleOrderVar_familyPoly, poleOrderVar_familyPoly,
    rootsInsideCount_const_on_connected j ha P hV_conn hV_sub hk₁ hk₂]

/-- **Proposition 7.2**: for $k \notin \mathcal{K}_{\mathfrak{a}}$,
$\varrho_{\mathfrak{a}, k}^j(u)$ is constant for all
$u \in \mathbb{T}_{\widehat{\mathfrak{a}}_j}^{n-1}$. -/
theorem rootsInsideCount_const_on_torus {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ} (hk : k ∉ torusImage a P)
    (θ₁ θ₂ : UnitAddTorus (Fin m)) :
    rootsInsideCount j a (torusParam (omitRadius j a) θ₁) (familyPoly P k) =
      rootsInsideCount j a (torusParam (omitRadius j a) θ₂) (familyPoly P k) :=
  rootsInsideCount_const_on_connected j ha P isConnected_singleton
    (Set.singleton_subset_iff.mpr hk) rfl rfl

/-- **Proposition 7.2 for `laurentOrder`**: for
$k \notin \mathcal{K}_{\mathfrak{a}}$, $\nu_{\mathfrak{a}, k}^j(u)$ is constant for all
$u \in \mathbb{T}_{\widehat{\mathfrak{a}}_j}^{n-1}$. -/
theorem laurentOrder_const_on_torus {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ} (hk : k ∉ torusImage a P)
    (θ₁ θ₂ : UnitAddTorus (Fin m)) :
    laurentOrder j a (torusParam (omitRadius j a) θ₁) (familyPoly P k) =
      laurentOrder j a (torusParam (omitRadius j a) θ₂) (familyPoly P k) :=
  laurentOrder_const_on_connected j ha P isConnected_singleton
    (Set.singleton_subset_iff.mpr hk) rfl rfl

/-- **Proposition 3.2**: for $a, b > 0$ and $r \notin \mathcal{R}_{a, b}$,
$\varrho_{a, b, r}^2(w)$ (the number of roots of $y^{v_2} Q_r(w, y)$ inside $|y| < b$) is constant
for all $w \in \mathbb{T}_a^1$. -/
theorem prop_allin1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2) {r : ℂ}
    (hr : r ∉ torusImage (pairRadii a b) Q) (θ₁ θ₂ : UnitAddTorus (Fin 1)) :
    rootsInsideCount 1 (pairRadii a b) (torusParam (omitRadius 1 (pairRadii a b)) θ₁)
        (familyPoly Q r) =
      rootsInsideCount 1 (pairRadii a b) (torusParam (omitRadius 1 (pairRadii a b)) θ₂)
        (familyPoly Q r) :=
  rootsInsideCount_const_on_torus 1 (fun i ↦ by fin_cases i <;> simp [ha, hb]) Q hr θ₁ θ₂

/-! ### Counterexample for nonzero zero counts vs. cleared-pole root counts -/

/-- For $Q(x, y) = (x - 1) y^{-1} + y$, $a = 1$, $b = 10$, and $r = 0$:
$0 \notin \mathcal{R}_{1, 10}$, and both `rootsInsideCount` (equal to $2$) and `laurentOrder`
(equal to $1$) are constant on $\mathbb{T}_1^1$, whereas the count of nonzero zeros of $Q_0(w, y)$
in $0 < |y| < 10$ jumps from $0$ at $w = 1$ to $2$ at $w = -1$ because the pole order at $y = 0$
drops from $1$ to $0$ at $w = 1$. -/
theorem prop_allin1_zeroCount_counterexample :
    ∃ (Q : LaurentPoly 2),
      HasNoConstTerm Q ∧
      (0 : ℂ) ∉ torusImage (pairRadii 1 10) Q ∧
      rootsInsideCount 1 (pairRadii 1 10) ![1] (familyPoly Q 0) = 2 ∧
      rootsInsideCount 1 (pairRadii 1 10) ![-1] (familyPoly Q 0) = 2 ∧
      laurentOrder 1 (pairRadii 1 10) ![1] (familyPoly Q 0) = 1 ∧
      laurentOrder 1 (pairRadii 1 10) ![-1] (familyPoly Q 0) = 1 ∧
      (((slicePoly 1 ![1] (familyPoly Q 0)).roots.filter
          fun z ↦ z ≠ 0 ∧ ‖z‖ < 10).card = 0) ∧
      (((slicePoly 1 ![-1] (familyPoly Q 0)).roots.filter
          fun z ↦ z ≠ 0 ∧ ‖z‖ < 10).card = 2) := by
  let Q : LaurentPoly 2 :=
    (varX - laurentC 1) * laurentVarPow 1 (-1) + varY
  have hQ_eval : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent Q ![x, y] = (x - 1) * y⁻¹ + y := by
    intro x y hx hy
    have hxy : ∀ i : Fin 2, (![x, y] : Fin 2 → ℂ) i ≠ 0 := by
      intro i; fin_cases i <;> assumption
    simp only [Q, evalLaurent_add, evalLaurent_mul _ _ hxy, evalLaurent_sub, evalLaurent_laurentC,
      varX_def, varY_def, laurentVarPow_def, evalLaurent_single]
    simp [Fin.prod_univ_two]
  have hQ_noConst : HasNoConstTerm Q := by
    classical
    rw [hasNoConstTerm_iff, constTerm_def]
    simp only [Q, sub_mul, varX_def, varY_def, laurentC_def, laurentVarPow_def,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_single]
    have h1 : (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
        Pi.single (1 : Fin 2) (-1 : ℤ) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have h3 : (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ 0 := by
      intro h; have := congr_fun h 1; simp at this
    simp [h1, h3]
  have hQ_notMem : (0 : ℂ) ∉ torusImage (pairRadii 1 10) Q := by
    rw [mem_torusImage_iff]
    rintro ⟨θ, hθ⟩
    have hab : ∀ i : Fin 2, 0 < pairRadii 1 10 i := by intro i; fin_cases i <;> norm_num
    have hx_ne : torusParam (pairRadii 1 10) θ 0 ≠ 0 := torusParam_ne_zero hab θ 0
    have hy_ne : torusParam (pairRadii 1 10) θ 1 ≠ 0 := torusParam_ne_zero hab θ 1
    have hvec : torusParam (pairRadii 1 10) θ =
        ![torusParam (pairRadii 1 10) θ 0, torusParam (pairRadii 1 10) θ 1] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, hQ_eval _ _ hx_ne hy_ne] at hθ
    have hx_norm : ‖torusParam (pairRadii 1 10) θ 0‖ = 1 := by simp
    have hy_norm : ‖torusParam (pairRadii 1 10) θ 1‖ = 10 := by simp
    have h1 : ‖torusParam (pairRadii 1 10) θ 1‖ =
        ‖(torusParam (pairRadii 1 10) θ 0 - 1) * (torusParam (pairRadii 1 10) θ 1)⁻¹‖ := by
      have heq : torusParam (pairRadii 1 10) θ 1 =
          -((torusParam (pairRadii 1 10) θ 0 - 1) * (torusParam (pairRadii 1 10) θ 1)⁻¹) :=
        eq_neg_of_add_eq_zero_right hθ
      conv_lhs => rw [heq]
      rw [norm_neg]
    rw [norm_mul, norm_inv, hy_norm] at h1
    have htri : ‖torusParam (pairRadii 1 10) θ 0 - 1‖ ≤ 2 := by
      calc ‖torusParam (pairRadii 1 10) θ 0 - 1‖
          ≤ ‖torusParam (pairRadii 1 10) θ 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hx_norm, norm_one]; norm_num
    have hle : ‖torusParam (pairRadii 1 10) θ 0 - 1‖ * (10 : ℝ)⁻¹ ≤ 2 * (10 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right htri (by norm_num)
    linarith
  have hpole : poleOrderVar 1 (familyPoly Q 0) = 1 := by
    classical
    rw [poleOrderVar_familyPoly, poleOrderVar_def]
    have hQ_exp : Q = AddMonoidAlgebra.single (Pi.single 0 1 + Pi.single 1 (-1)) (1 : ℂ) -
        AddMonoidAlgebra.single (Pi.single 1 (-1)) 1 +
        AddMonoidAlgebra.single (Pi.single 1 1) 1 := by
      simp only [Q, sub_mul, varX_def, varY_def, laurentC_def, laurentVarPow_def,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    apply le_antisymm
    · refine Finset.sup_le fun m hm ↦ ?_
      rw [Finsupp.mem_support_iff, hQ_exp] at hm
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_single] at hm
      by_cases h1 : (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) +
          Pi.single (1 : Fin 2) (-1 : ℤ) = m
      · rw [← h1]; simp
      · by_cases h2 : (Pi.single (1 : Fin 2) (-1 : ℤ) : Fin 2 → ℤ) = m
        · rw [← h2]; simp
        · by_cases h3 : (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) = m
          · rw [← h3]; simp
          · exfalso; exact hm (by simp [h1, h2, h3])
    · have hmem : (Pi.single (1 : Fin 2) (-1 : ℤ) : Fin 2 → ℤ) ∈ Q.coeff.support := by
        rw [Finsupp.mem_support_iff, hQ_exp]
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
          AddMonoidAlgebra.coeff_single]
        simp
      have hle := Finset.le_sup (f := fun m : Fin 2 → ℤ ↦ (-m 1).toNat) hmem
      simpa using hle
  have hslice_eq : ∀ w : ℂ, w ≠ 0 →
      slicePoly 1 ![w] (familyPoly Q 0) = -(X ^ 2 + C (w - 1)) := by
    intro w hw
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy ↦ ?_
    have hy0 : y ≠ 0 := hy
    have hins : (1 : Fin 2).insertNth y ![w] = ![w, y] := by
      ext i; fin_cases i <;> rfl
    simp only [Set.mem_ofPred_eq, eval_slicePoly 1 ![w] _ hy0, hpole, evalLaurent_familyPoly,
      hins, hQ_eval w y hw hy0, eval_neg, eval_add, eval_pow, eval_X, eval_C]
    field_simp [hy0]
    ring
  have hs1 : slicePoly 1 ![1] (familyPoly Q 0) = -(X ^ 2) := by
    simpa using hslice_eq 1 one_ne_zero
  have hsm1 : slicePoly 1 ![-1] (familyPoly Q 0) = -(X ^ 2 - C (2 : ℂ)) := by
    have h := hslice_eq (-1) (by norm_num)
    rw [h]
    congr 1
    have hc : ((-1 : ℂ) - 1) = -(2 : ℂ) := by norm_num
    rw [hc, map_neg, sub_eq_add_neg]
  have hroots1 : (slicePoly 1 ![1] (familyPoly Q 0)).roots = {0, 0} := by
    rw [hs1, Polynomial.roots_neg, Polynomial.roots_pow, Polynomial.roots_X]
    rfl
  have hrootsm1 : (slicePoly 1 ![-1] (familyPoly Q 0)).roots =
      {((Real.sqrt 2 : ℝ) : ℂ), -((Real.sqrt 2 : ℝ) : ℂ)} := by
    have hfac : -(X ^ 2 - C (2 : ℂ)) =
        -( (X - C ((Real.sqrt 2 : ℝ) : ℂ)) * (X - C (-((Real.sqrt 2 : ℝ) : ℂ))) ) := by
      have hsq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hmul : (X - C ((Real.sqrt 2 : ℝ) : ℂ)) * (X - C (-((Real.sqrt 2 : ℝ) : ℂ))) =
          X ^ 2 - C (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by
        simp only [map_neg, map_pow]
        ring
      rw [hmul, hsq]
    rw [hsm1, hfac, Polynomial.roots_neg, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    · rfl
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hsqrt_lt : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ < 10 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h : Real.sqrt 2 < Real.sqrt 100 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h10 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hneg_lt : ‖-((Real.sqrt 2 : ℝ) : ℂ)‖ < 10 := by simpa [norm_neg] using hsqrt_lt
  have hneg_ne : -((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := neg_ne_zero.mpr hsqrt_ne
  have hrc1 : rootsInsideCount 1 (pairRadii 1 10) ![1] (familyPoly Q 0) = 2 := by
    rw [rootsInsideCount_def, hroots1, pairRadii_one]
    change (Multiset.filter (fun z : ℂ ↦ ‖z‖ < 10) (0 ::ₘ (0 ::ₘ 0))).card = 2
    rw [Multiset.filter_cons_of_pos _ (by simp), Multiset.filter_cons_of_pos _ (by simp),
      Multiset.filter_zero]
    rfl
  have hrcm1 : rootsInsideCount 1 (pairRadii 1 10) ![-1] (familyPoly Q 0) = 2 := by
    rw [rootsInsideCount_def, hrootsm1, pairRadii_one, Multiset.filter_eq_self.mpr]
    · rfl
    · intro z hz
      have hz' : z = ((Real.sqrt 2 : ℝ) : ℂ) ∨ z = -((Real.sqrt 2 : ℝ) : ℂ) := by
        simpa using hz
      rcases hz' with rfl | rfl
      · exact hsqrt_lt
      · exact hneg_lt
  refine ⟨Q, hQ_noConst, hQ_notMem, hrc1, hrcm1, ?_, ?_, ?_, ?_⟩
  · rw [laurentOrder_def, hrc1, hpole]; norm_num
  · rw [laurentOrder_def, hrcm1, hpole]; norm_num
  · rw [hroots1]; simp
  · rw [hrootsm1, Multiset.filter_eq_self.mpr]
    · rfl
    · intro z hz
      have hz' : z = ((Real.sqrt 2 : ℝ) : ℂ) ∨ z = -((Real.sqrt 2 : ℝ) : ℂ) := by
        simpa using hz
      rcases hz' with rfl | rfl
      · exact ⟨hsqrt_ne, hsqrt_lt⟩
      · exact ⟨hneg_ne, hneg_lt⟩

end Papers.arxiv_2308_04601
