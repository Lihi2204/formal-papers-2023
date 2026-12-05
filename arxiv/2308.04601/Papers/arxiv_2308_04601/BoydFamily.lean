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

public import Papers.arxiv_2308_04601.ArgumentPrinciple
public import Papers.arxiv_2308_04601.BoundedComponent
public import Papers.arxiv_2308_04601.BoydGeometry
public import Papers.arxiv_2308_04601.Defs
public import Papers.arxiv_2308_04601.ExplicitRegionRefutation
public import Papers.arxiv_2308_04601.UnboundedComponent

import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Mahler Measure of the Boyd Family $Q_r$

This module applies the unbounded-component and bounded-component theorems to the Boyd Laurent
polynomial family $Q_r(x, y) = x + x^{-1} + y + y^{-1} + r$:

- **Unbounded component $U_{a, b}$**: vanishing of the Laurent orders $\nu_{a, b, r}^1$,
  $\nu_{a, b, r}^2$ (together with the explicit quadratic root count at
  $R = a + a^{-1} + b + b^{-1} + 4$), equality $\mathrm{m}_{a, b}(Q_r) = \mathrm{m}(Q_r)$ on
  $U_{a, b}$, and the fixed-$r$ modulus and imaginary-part criteria.
- **Explicit fixed-$r$ families**: complete parameter ranges for $r = 8$ and $r = 2i$ along the
  curves $b = a$ and $b = \sqrt{a}$, including exact algebraic radical bounds for $r = 8$ and
  existence/uniqueness and monotonicity bounds for the positive roots $a_0, a_1$ at $r = 2i$.
- **Bounded component $V_{a, b}$**: exact evaluation
  $\mathrm{m}_{a, b}(Q_r) = \log a$ for $a > b \ge 1$ and $r \in V_{a, b}$, extended by symmetry
  to $\mathrm{m}_{a, b}(Q_r) = \max\{|\log a|, |\log b|\}$ for all $a, b > 0$ with
  $a + a^{-1} \neq b + b^{-1}$.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Section 5.1 (L595–616): `boyd_rootsInsideCount_large_real`, `boyd_laurentOrder_unbounded`,
    `boyd_mahler_eq_standard_on_unbounded`, `boyd_mahler_eq_standard_of_norm_gt`,
    `boyd_mahler_eq_standard_of_abs_gt`, `boyd_mahler_eq_standard_of_abs_im_gt`.
  - Example 5.1 ($r = 8$, L618–626): `example_r8_diag_iff`, `example_r8_diag`,
    `example_r8_sqrt_bounds`, `example_r8_sqrt_iff`, `example_r8_sqrt`, `example_r8_combined`.
  - Example 5.2 ($r = 2i$, L630–636): `example_r2I_diag_iff`, `example_r2I_diag`,
    `example_r2I_sqrt_existsUnique_upper`, `example_r2I_sqrt_existsUnique_lower`,
    `example_r2I_sqrt_iff`, `example_r2I_sqrt`, `example_r2I_combined`.
  - Section 5.2.2 (L722–729): `boyd_boundedComponent_eq_log_of_gt`,
    `boyd_boundedComponent_eq_log`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open Real Complex Set Filter Topology Polynomial

/-! ### Private Algebraic Helpers for `boydCore` and `boydPoly` -/

private lemma pairRadii_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < pairRadii a b i := by
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma insertNth_zero_realSlicePoint (a b : ℝ) (x : ℂ) :
    (0 : Fin 2).insertNth x (realSlicePoint 0 (pairRadii a b)) = ![x, (b : ℂ)] := by
  ext i
  fin_cases i
  · simp [Fin.insertNth_apply_same]
  · simp [realSlicePoint_apply]

private lemma boydCore_coeff (α : Fin 2 → ℤ) :
    boydCore.coeff α =
      (if α = ![1, 0] then (1 : ℂ) else 0) +
      (if α = ![-1, 0] then 1 else 0) +
      (if α = ![0, 1] then 1 else 0) +
      (if α = ![0, -1] then 1 else 0) := by
  have hm0 : Pi.single (0 : Fin 2) (1 : ℤ) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hm1 : Pi.single (0 : Fin 2) (-1 : ℤ) = ![-1, 0] := by ext i; fin_cases i <;> rfl
  have hm2 : Pi.single (1 : Fin 2) (1 : ℤ) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hm3 : Pi.single (1 : Fin 2) (-1 : ℤ) = ![0, -1] := by ext i; fin_cases i <;> rfl
  rw [boydCore_def, varX_def, varY_def, laurentVarPow_def, laurentVarPow_def,
    laurentVarPow_def, laurentVarPow_def, hm0, hm1, hm2, hm3]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply, eq_comm]

private lemma neg_boydCore_support :
    (-boydCore).coeff.support = {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  classical
  let m₁ : Fin 2 → ℤ := ![1, 0]
  let m₂ : Fin 2 → ℤ := ![-1, 0]
  let m₃ : Fin 2 → ℤ := ![0, 1]
  let m₄ : Fin 2 → ℤ := ![0, -1]
  have hne : m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₁ ≠ m₄ ∧ m₂ ≠ m₃ ∧ m₂ ≠ m₄ ∧ m₃ ≠ m₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp [m₁, m₂, m₃, m₄] at h0 h1
  ext α
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero,
    boydCore_coeff, Finset.mem_insert, Finset.mem_singleton]
  change (if α = m₁ then (1 : ℂ) else 0) + (if α = m₂ then 1 else 0) +
      (if α = m₃ then 1 else 0) + (if α = m₄ then 1 else 0) ≠ 0 ↔
    α = m₁ ∨ α = m₂ ∨ α = m₃ ∨ α = m₄
  by_cases h1 : α = m₁
  · subst h1; simp [hne.1, hne.2.1, hne.2.2.1]
  · by_cases h2 : α = m₂
    · subst h2; simp [hne.1.symm, hne.2.2.2.1, hne.2.2.2.2.1]
    · by_cases h3 : α = m₃
      · subst h3; simp [hne.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.2]
      · by_cases h4 : α = m₄
        · subst h4; simp [hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
        · simp [h1, h2, h3, h4]

private lemma poleOrderVar_zero_neg_boydCore : poleOrderVar 0 (-boydCore) = 1 := by
  rw [poleOrderVar_def, neg_boydCore_support]
  simp

private lemma degVar_zero_neg_boydCore : degVar 0 (-boydCore) = 2 := by
  rw [degVar_def, poleOrderVar_zero_neg_boydCore, neg_boydCore_support]
  simp

private lemma poleOrderVar_zero_boydPoly (r : ℂ) : poleOrderVar 0 (boydPoly r) = 1 := by
  rw [boydPoly_def, poleOrderVar_familyPoly, poleOrderVar_zero_neg_boydCore]

private lemma boydPoly_coeff (r : ℂ) (α : Fin 2 → ℤ) :
    (boydPoly r).coeff α =
      (if α = 0 then r else 0) +
      (if α = ![1, 0] then (1 : ℂ) else 0) +
      (if α = ![-1, 0] then 1 else 0) +
      (if α = ![0, 1] then 1 else 0) +
      (if α = ![0, -1] then 1 else 0) := by
  rw [boydPoly_def, familyPoly_def, laurentC_def]
  simp only [sub_neg_eq_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply, boydCore_coeff, eq_comm]
  ring

private lemma degVar_zero_boydPoly (r : ℂ) : degVar 0 (boydPoly r) = 2 := by
  classical
  rw [degVar_def, poleOrderVar_zero_boydPoly]
  have hm₁ : (![1, 0] : Fin 2 → ℤ) ∈ (boydPoly r).coeff.support := by
    rw [Finsupp.mem_support_iff, boydPoly_coeff]
    have h0 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
      have := congr_fun h 0; simp at this
    have h2 : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := fun h ↦ by
      have := congr_fun h 0; simp at this
    have h3 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by
      have := congr_fun h 0; simp at this
    have h4 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := fun h ↦ by
      have := congr_fun h 0; simp at this
    simp [h0, h2, h3, h4]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro α hα
    rw [Finsupp.mem_support_iff, boydPoly_coeff] at hα
    by_cases h0 : α = 0
    · subst h0; simp
    · by_cases h1 : α = ![1, 0]
      · subst h1; simp
      · by_cases h2 : α = ![-1, 0]
        · subst h2; simp
        · by_cases h3 : α = ![0, 1]
          · subst h3; simp
          · by_cases h4 : α = ![0, -1]
            · subst h4; simp
            · exfalso; exact hα (by simp [h0, h1, h2, h3, h4])
  · exact Finset.le_sup (f := fun m : Fin 2 → ℤ ↦ (m 0 + (1 : ℕ)).toNat) hm₁

private lemma leadingCoeffVar_zero_boydPoly (r : ℂ) :
    leadingCoeffVar 0 (boydPoly r) = laurentC 1 := by
  classical
  rw [leadingCoeffVar_def, degVar_zero_boydPoly, poleOrderVar_zero_boydPoly]
  change coeffVar 0 1 (boydPoly r) = laurentC 1
  rw [coeffVar_def, Finsupp.sum]
  let m₁ : Fin 2 → ℤ := ![1, 0]
  have hm₁_mem : m₁ ∈ (boydPoly r).coeff.support := by
    rw [Finsupp.mem_support_iff, boydPoly_coeff]
    have h0 : m₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h2 : m₁ ≠ ![-1, 0] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h3 : m₁ ≠ ![0, 1] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h4 : m₁ ≠ ![0, -1] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    simp [m₁, h0, h2, h3, h4]
  have hm₁_val : (boydPoly r).coeff m₁ = 1 := by
    rw [boydPoly_coeff]
    have h0 : m₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h2 : m₁ ≠ ![-1, 0] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h3 : m₁ ≠ ![0, 1] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    have h4 : m₁ ≠ ![0, -1] := fun h ↦ by have := congr_fun h 0; simp [m₁] at this
    simp [m₁, h0, h2, h3, h4]
  rw [Finset.sum_eq_single m₁]
  · have hcomp : (![1, 0] : Fin 2 → ℤ) ∘ Fin.succ = 0 := by ext i; fin_cases i; rfl
    simp [m₁, hm₁_val, hcomp, laurentC_def]
  · intro α hα hne
    rw [Finsupp.mem_support_iff, boydPoly_coeff] at hα
    by_cases h0 : α = 0
    · subst h0; simp
    · by_cases h1 : α = m₁
      · exact absurd h1 hne
      · by_cases h2 : α = ![-1, 0]
        · subst h2; simp
        · by_cases h3 : α = ![0, 1]
          · subst h3; simp
          · by_cases h4 : α = ![0, -1]
            · subst h4; simp
            · exfalso; exact hα (by simp [m₁] at h1; simp [h0, h1, h2, h3, h4])
  · intro h; exact absurd hm₁_mem h

private lemma slicePoly_zero_boydPoly_eq {a b : ℝ} (r : ℂ) :
    slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (boydPoly r) =
      Polynomial.X ^ 2 + Polynomial.C ((b : ℂ) + (b : ℂ)⁻¹ + r) * Polynomial.X + 1 := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
  refine hinf.mono fun x hx ↦ ?_
  have hx0 : x ≠ 0 := hx
  simp only [Set.mem_ofPred_eq, eval_slicePoly 0 _ _ hx0, poleOrderVar_zero_boydPoly,
    pow_one, insertNth_zero_realSlicePoint, evalLaurent_boydPoly r x (b : ℂ),
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  rw [mul_add, mul_add, mul_add, mul_add, mul_inv_cancel₀ hx0]
  ring

private lemma two_le_add_inv {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have h : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
  have heq : (x - 1) ^ 2 / x = x + x⁻¹ - 2 := by field_simp [hx.ne']; ring
  linarith

/-! ### Section 1: Generalized Mahler Measure of $Q_r$ on $U_{a, b}$ -/

/-- Explicit quadratic root count for $x Q_R(x, b)$ at the large real point
$R = a + a^{-1} + b + b^{-1} + 4$: exactly one root lies inside $|x| < a$. -/
theorem boyd_rootsInsideCount_large_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (boydPoly ((a + a⁻¹ + b + b⁻¹ + 4 : ℝ) : ℂ)) = 1 := by
  let R : ℝ := a + a⁻¹ + b + b⁻¹ + 4
  let s : ℝ := R + b + b⁻¹
  have ha2 : 2 ≤ a + a⁻¹ := two_le_add_inv ha
  have hb2 : 2 ≤ b + b⁻¹ := two_le_add_inv hb
  have hs_ge : a + a⁻¹ + 8 ≤ s := by dsimp only [s, R]; linarith
  have hs2 : 4 < s ^ 2 := by nlinarith
  have hdisc_pos : 0 < s ^ 2 - 4 := by linarith
  let d : ℝ := Real.sqrt (s ^ 2 - 4)
  have hd_sq : d ^ 2 = s ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_gt : s - 2 < d := by
    have hsq : (s - 2) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
    nlinarith
  let xp : ℝ := (-s + d) / 2
  let xm : ℝ := (-s - d) / 2
  have hsum : xp + xm = -s := by dsimp only [xp, xm]; ring
  have hprod : xp * xm = 1 := by
    dsimp only [xp, xm]
    have h1 : (-s + d) * (-s - d) = s ^ 2 - d ^ 2 := by ring
    calc (-s + d) / 2 * ((-s - d) / 2) = ((-s + d) * (-s - d)) / 4 := by ring
      _ = (s ^ 2 - d ^ 2) / 4 := by rw [h1]
      _ = 1 := by rw [hd_sq]; ring
  have hslice : slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (boydPoly (R : ℂ)) =
      (Polynomial.X - Polynomial.C (xp : ℂ)) * (Polynomial.X - Polynomial.C (xm : ℂ)) := by
    rw [slicePoly_zero_boydPoly_eq (R : ℂ)]
    have hcoeff : (b : ℂ) + (b : ℂ)⁻¹ + (R : ℂ) = (s : ℂ) := by
      dsimp only [s]; push_cast; ring
    have hsumC : ((xp : ℂ) + (xm : ℂ)) = -(s : ℂ) := by exact_mod_cast hsum
    have hprodC : (xp : ℂ) * (xm : ℂ) = 1 := by exact_mod_cast hprod
    rw [hcoeff]
    have hexp : (Polynomial.X - Polynomial.C (xp : ℂ)) * (Polynomial.X - Polynomial.C (xm : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((xp : ℂ) + (xm : ℂ)) * Polynomial.X +
          Polynomial.C ((xp : ℂ) * (xm : ℂ)) := by
      rw [map_add, map_mul]; ring
    rw [hexp, hsumC, hprodC, map_neg, map_one]
    ring
  have hroots : (slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (boydPoly (R : ℂ))).roots =
      {(xp : ℂ)} + {(xm : ℂ)} := by
    rw [hslice, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hxm_neg : xm < 0 := by dsimp only [xm]; linarith
  have hxm_abs : a + a⁻¹ < |xm| := by
    rw [abs_of_neg hxm_neg]
    dsimp only [xm]
    linarith
  have hxm_gt_a : a < ‖(xm : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : 0 < a⁻¹ := inv_pos.mpr ha
    linarith
  have hxp_lt_a : ‖(xp : ℂ)‖ < a := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hmul_abs : |xp| * |xm| = 1 := by rw [← abs_mul, hprod, abs_one]
    have hxp_eq : |xp| = |xm|⁻¹ := eq_inv_of_mul_eq_one_left hmul_abs
    rw [hxp_eq]
    have h1 : |xm|⁻¹ < (a + a⁻¹)⁻¹ := inv_strictAnti₀ (by positivity) hxm_abs
    have h2 : (a + a⁻¹)⁻¹ < a := by
      rw [inv_lt_comm₀ (by positivity) ha]
      linarith
    exact lt_trans h1 h2
  rw [rootsInsideCount_def, hroots, pairRadii_zero, Multiset.filter_add, Multiset.card_add]
  simp only [Multiset.filter_singleton, hxp_lt_a, not_lt.mpr hxm_gt_a.le, ↓reduceIte,
    Multiset.card_singleton]
  simp

/-- On the unbounded component $U_{a, b}$, both Laurent orders $\nu_{a, b, r}^1$ and
$\nu_{a, b, r}^2$ of the Boyd polynomial $Q_r$ vanish. -/
theorem boyd_laurentOrder_unbounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℂ}
    (hr : r ∈ unboundedComponent (pairRadii a b) (-boydCore)) :
    laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b)) (boydPoly r) = 0 ∧
    laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b)) (boydPoly r) = 0 := by
  have hab := pairRadii_pos ha hb
  rw [boydPoly_def]
  exact ⟨laurentOrder_eq_zero_of_mem_unboundedComponent 0 hab (-boydCore) hr,
    laurentOrder_eq_zero_of_mem_unboundedComponent 1 hab (-boydCore) hr⟩

/-- For all $a, b > 0$ and every $r \in U_{a, b}$, the generalized Mahler measure of $Q_r$ equals
its standard Mahler measure. -/
theorem boyd_mahler_eq_standard_on_unbounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℂ}
    (hr : r ∈ unboundedComponent (pairRadii a b) (-boydCore)) :
    generalizedMahlerMeasure2 a b (boydPoly r) = standardMahlerMeasure (boydPoly r) := by
  have hr_inter : r ∈ unboundedComponent (pairRadii a b) (-boydCore) ∩
      unboundedComponent (pairRadii 1 1) (-boydCore) :=
    ⟨hr, boyd_unboundedComponent_subset_unit ha hb hr⟩
  have hthm := (theorem_mainthm ha hb (-boydCore)).1 r hr_inter
  have hnu := boyd_laurentOrder_unbounded ha hb hr
  rw [boydPoly_def] at hnu ⊢
  rw [hthm, hnu.1, hnu.2]
  simp

/-- Modulus criterion: if $a + a^{-1} + b + b^{-1} < |r|$, then $r \in U_{a, b}$ and
$\mathrm{m}_{a, b}(Q_r) = \mathrm{m}(Q_r)$. -/
theorem boyd_mahler_eq_standard_of_norm_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℂ}
    (hr : a + a⁻¹ + b + b⁻¹ < ‖r‖) :
    r ∈ unboundedComponent (pairRadii a b) (-boydCore) ∧
    generalizedMahlerMeasure2 a b (boydPoly r) = standardMahlerMeasure (boydPoly r) := by
  have hmem : r ∈ unboundedComponent (pairRadii a b) (-boydCore) := by
    refine exterior_subset_unboundedComponent (pairRadii_pos ha hb) (-boydCore) ?_
    rwa [torusRadius_neg_boydCore ha hb]
  exact ⟨hmem, boyd_mahler_eq_standard_on_unbounded ha hb hmem⟩

/-- Real specialization of the modulus criterion: if $a + a^{-1} + b + b^{-1} < |r_0|$ for
$r_0 \in \mathbb{R}$, then $\mathrm{m}_{a, b}(Q_{r_0}) = \mathrm{m}(Q_{r_0})$. -/
theorem boyd_mahler_eq_standard_of_abs_gt {a b r₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : a + a⁻¹ + b + b⁻¹ < |r₀|) :
    generalizedMahlerMeasure2 a b (boydPoly (r₀ : ℂ)) =
      standardMahlerMeasure (boydPoly (r₀ : ℂ)) :=
  (boyd_mahler_eq_standard_of_norm_gt ha hb (by simpa [Complex.norm_real] using hr₀)).2

/-- Imaginary-part criterion: if $|a - a^{-1}| + |b - b^{-1}| < |\mathrm{Im}(r)|$, then
$r \in U_{a, b}$ and $\mathrm{m}_{a, b}(Q_r) = \mathrm{m}(Q_r)$. -/
theorem boyd_mahler_eq_standard_of_abs_im_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℂ}
    (hr : |a - a⁻¹| + |b - b⁻¹| < |r.im|) :
    r ∈ unboundedComponent (pairRadii a b) (-boydCore) ∧
    generalizedMahlerMeasure2 a b (boydPoly r) = standardMahlerMeasure (boydPoly r) := by
  have hmem : r ∈ unboundedComponent (pairRadii a b) (-boydCore) := by
    rw [unboundedComponent_neg_boydCore_eq_of_pos ha hb]
    intro hmem
    rw [minkowskiFilled_def, Set.mem_ofPred_eq] at hmem
    obtain ⟨z, hz, w, hw, rfl⟩ := hmem
    have hz_im := abs_im_le_of_mem_filledEllipse ha hz
    have hw_im := abs_im_le_of_mem_filledEllipse hb hw
    have htri : |(z + w).im| ≤ |z.im| + |w.im| := by
      rw [Complex.add_im]
      exact abs_add_le z.im w.im
    linarith
  exact ⟨hmem, boyd_mahler_eq_standard_on_unbounded ha hb hmem⟩

/-! ### Section 2: Explicit Parameter Ranges for $r = 8$ -/

/-- Algebraic characterization of $a + a^{-1} < 4$ for $a > 0$. -/
theorem example_r8_diag_iff {a : ℝ} (ha : 0 < a) :
    a + a⁻¹ < 4 ↔ 2 - Real.sqrt 3 < a ∧ a < 2 + Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmul : a + a⁻¹ < 4 ↔ (a - 2) ^ 2 < Real.sqrt 3 ^ 2 := by
    rw [hsq3]
    constructor
    · intro h
      have h1 : a * (a + a⁻¹) < a * 4 := mul_lt_mul_of_pos_left h ha
      have h2 : a * (a + a⁻¹) = a ^ 2 + 1 := by field_simp [ha.ne']
      linarith
    · intro h
      have h1 : a * (a + a⁻¹) = a ^ 2 + 1 := by field_simp [ha.ne']
      have h2 : a * (a + a⁻¹) < a * 4 := by linarith
      exact lt_of_mul_lt_mul_left h2 ha.le
  rw [hmul, sq_lt_sq, abs_of_nonneg hsqrt3_pos, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For $r = 8$ and $b = a \in (2 - \sqrt{3}, 2 + \sqrt{3})$,
$\mathrm{m}_{a, a}(Q_8) = \mathrm{m}(Q_8)$. -/
theorem example_r8_diag {a : ℝ} (hlo : 2 - Real.sqrt 3 < a) (hhi : a < 2 + Real.sqrt 3) :
    generalizedMahlerMeasure2 a a (boydPoly 8) = standardMahlerMeasure (boydPoly 8) := by
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    have h1 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha : 0 < a := by linarith
  have h4 : a + a⁻¹ < 4 := (example_r8_diag_iff ha).mpr ⟨hlo, hhi⟩
  refine (boyd_mahler_eq_standard_of_norm_gt ha ha ?_).2
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  linarith

/-- Ordering and reciprocity of the radical endpoints for $r = 8$, $b = \sqrt{a}$. -/
theorem example_r8_sqrt_bounds :
    let L := (17 - Real.sqrt 41 - Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4
    let U := (17 - Real.sqrt 41 + Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4
    L * U = 1 ∧ 0 < L ∧ L < U ∧ 2 + Real.sqrt 3 < U ∧ L < 2 - Real.sqrt 3 := by
  intro L U
  have hsq41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have h41_lt7 : Real.sqrt 41 < 7 := by nlinarith [Real.sqrt_nonneg 41]
  have hrad_gt76 : 76 < 2 * (157 - 17 * Real.sqrt 41) := by linarith
  have hrad_pos : 0 < 2 * (157 - 17 * Real.sqrt 41) := by linarith
  have hsq_rad : Real.sqrt (2 * (157 - 17 * Real.sqrt 41)) ^ 2 = 2 * (157 - 17 * Real.sqrt 41) :=
    Real.sq_sqrt hrad_pos.le
  have hrad_sqrt_pos : 0 < Real.sqrt (2 * (157 - 17 * Real.sqrt 41)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hrad_sqrt_gt8 : 8 < Real.sqrt (2 * (157 - 17 * Real.sqrt 41)) := by
    nlinarith [Real.sqrt_nonneg (2 * (157 - 17 * Real.sqrt 41))]
  have hLU : L * U = 1 := by
    dsimp only [L, U]
    have hdiff : (17 - Real.sqrt 41) ^ 2 -
        Real.sqrt (2 * (157 - 17 * Real.sqrt 41)) ^ 2 = 16 := by
      rw [hsq_rad]
      nlinarith [hsq41]
    calc ((17 - Real.sqrt 41 - Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4) *
          ((17 - Real.sqrt 41 + Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4)
        = ((17 - Real.sqrt 41) ^ 2 -
            Real.sqrt (2 * (157 - 17 * Real.sqrt 41)) ^ 2) / 16 := by ring
      _ = 16 / 16 := by rw [hdiff]
      _ = 1 := by norm_num
  have hU_gt4 : 4 < U := by dsimp only [U]; linarith
  have hU_pos : 0 < U := by linarith
  have hL_pos : 0 < L := by
    have hL_eq : L = U⁻¹ := eq_inv_of_mul_eq_one_left hLU
    rw [hL_eq]
    exact inv_pos.mpr hU_pos
  have hL_lt_U : L < U := by dsimp only [L, U]; linarith
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hU_gt : 2 + Real.sqrt 3 < U := by linarith
  have hL_lt : L < 2 - Real.sqrt 3 := by
    have hprod3 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have h2p_pos : 0 < 2 + Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
    rw [eq_inv_of_mul_eq_one_left hLU, eq_inv_of_mul_eq_one_left hprod3]
    exact inv_strictAnti₀ h2p_pos hU_gt
  exact ⟨hLU, hL_pos, hL_lt_U, hU_gt, hL_lt⟩

/-- Algebraic characterization of $a + a^{-1} + \sqrt{a} + (\sqrt{a})^{-1} < 8$ for $a > 0$. -/
theorem example_r8_sqrt_iff {a : ℝ} (ha : 0 < a) :
    a + a⁻¹ + Real.sqrt a + (Real.sqrt a)⁻¹ < 8 ↔
      (17 - Real.sqrt 41 - Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4 < a ∧
      a < (17 - Real.sqrt 41 + Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4 := by
  let L := (17 - Real.sqrt 41 - Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4
  let U := (17 - Real.sqrt 41 + Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4
  obtain ⟨hLU, _, hL_lt_U, _, _⟩ := example_r8_sqrt_bounds
  have hsumLU : L + U = (17 - Real.sqrt 41) / 2 := by dsimp only [L, U]; ring
  let s : ℝ := Real.sqrt a
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha
  have hs_sq : s ^ 2 = a := Real.sq_sqrt ha.le
  let t : ℝ := s + s⁻¹
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ha_t : a + a⁻¹ = t ^ 2 - 2 := by
    have h1 : a = s ^ 2 := hs_sq.symm
    rw [h1]
    dsimp only [t]
    field_simp [hs_pos.ne']
    ring
  have hsq41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have h41_gt6 : 6 < Real.sqrt 41 := by nlinarith [Real.sqrt_nonneg 41]
  have hstep1 : a + a⁻¹ + Real.sqrt a + (Real.sqrt a)⁻¹ < 8 ↔ t < (Real.sqrt 41 - 1) / 2 := by
    have heq : a + a⁻¹ + Real.sqrt a + (Real.sqrt a)⁻¹ = t ^ 2 + t - 2 := by
      have : Real.sqrt a + (Real.sqrt a)⁻¹ = t := rfl
      linarith
    rw [heq]
    constructor
    · intro h
      have hsq : (t + 1 / 2) ^ 2 < (Real.sqrt 41 / 2) ^ 2 := by nlinarith [hsq41]
      nlinarith [Real.sqrt_nonneg 41]
    · intro h
      nlinarith [hsq41]
  have hstep2 : t < (Real.sqrt 41 - 1) / 2 ↔ a + a⁻¹ < (17 - Real.sqrt 41) / 2 := by
    have hrhs_pos : 0 < (Real.sqrt 41 - 1) / 2 := by linarith
    have hsq_rhs : ((Real.sqrt 41 - 1) / 2) ^ 2 - 2 = (17 - Real.sqrt 41) / 2 := by
      nlinarith [hsq41]
    rw [ha_t]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hstep3 : a + a⁻¹ < (17 - Real.sqrt 41) / 2 ↔ L < a ∧ a < U := by
    have hfac : (a - L) * (a - U) = a ^ 2 - (17 - Real.sqrt 41) / 2 * a + 1 := by
      calc (a - L) * (a - U) = a ^ 2 - (L + U) * a + L * U := by ring
        _ = a ^ 2 - (17 - Real.sqrt 41) / 2 * a + 1 := by rw [hsumLU, hLU]
    have hquad : a + a⁻¹ < (17 - Real.sqrt 41) / 2 ↔ (a - L) * (a - U) < 0 := by
      rw [hfac]
      constructor
      · intro h
        have h1 := mul_lt_mul_of_pos_left h ha
        have h2 : a * (a + a⁻¹) = a ^ 2 + 1 := by field_simp [ha.ne']
        linarith
      · intro h
        have h1 : a * (a + a⁻¹) = a ^ 2 + 1 := by field_simp [ha.ne']
        have h2 : a * (a + a⁻¹) < a * ((17 - Real.sqrt 41) / 2) := by linarith
        exact lt_of_mul_lt_mul_left h2 ha.le
    rw [hquad]
    have hLU_lt : L < U := hL_lt_U
    constructor
    · intro h
      rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  exact hstep1.trans (hstep2.trans hstep3)

/-- For $r = 8$ and $b = \sqrt{a}$ with $a$ between the exact radical endpoints,
$\mathrm{m}_{a, \sqrt{a}}(Q_8) = \mathrm{m}(Q_8)$. -/
theorem example_r8_sqrt {a : ℝ}
    (hlo : (17 - Real.sqrt 41 - Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4 < a)
    (hhi : a < (17 - Real.sqrt 41 + Real.sqrt (2 * (157 - 17 * Real.sqrt 41))) / 4) :
    generalizedMahlerMeasure2 a (Real.sqrt a) (boydPoly 8) =
      standardMahlerMeasure (boydPoly 8) := by
  obtain ⟨_, hL_pos, _, _, _⟩ := example_r8_sqrt_bounds
  have ha : 0 < a := lt_trans hL_pos hlo
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hlt : a + a⁻¹ + Real.sqrt a + (Real.sqrt a)⁻¹ < 8 :=
    (example_r8_sqrt_iff ha).mpr ⟨hlo, hhi⟩
  refine (boyd_mahler_eq_standard_of_norm_gt ha hsq ?_).2
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  exact hlt

/-- Combined equality for $r = 8$: for all $a \in (2 - \sqrt{3}, 2 + \sqrt{3})$,
$\mathrm{m}_{a, \sqrt{a}}(Q_8) = \mathrm{m}_{a, a}(Q_8) = \mathrm{m}(Q_8)$. -/
theorem example_r8_combined {a : ℝ} (hlo : 2 - Real.sqrt 3 < a) (hhi : a < 2 + Real.sqrt 3) :
    generalizedMahlerMeasure2 a (Real.sqrt a) (boydPoly 8) =
      generalizedMahlerMeasure2 a a (boydPoly 8) ∧
    generalizedMahlerMeasure2 a a (boydPoly 8) = standardMahlerMeasure (boydPoly 8) := by
  obtain ⟨_, _, _, hU_gt, hL_lt⟩ := example_r8_sqrt_bounds
  have hdiag := example_r8_diag hlo hhi
  have hsqrt := example_r8_sqrt (lt_trans hL_lt hlo) (lt_trans hhi hU_gt)
  exact ⟨hsqrt.trans hdiag.symm, hdiag⟩

/-! ### Section 3: Explicit Parameter Ranges for $r = 2i$ -/

/-- Algebraic characterization of $|a - a^{-1}| < 1$ for $a > 0$. -/
theorem example_r2I_diag_iff {a : ℝ} (ha : 0 < a) :
    |a - a⁻¹| < 1 ↔ (Real.sqrt 5 - 1) / 2 < a ∧ a < (Real.sqrt 5 + 1) / 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  rw [abs_lt]
  have h1 : -1 < a - a⁻¹ ↔ (Real.sqrt 5 - 1) / 2 < a := by
    have hmul : -1 < a - a⁻¹ ↔ 0 < (a - (Real.sqrt 5 - 1) / 2) * (a + (Real.sqrt 5 + 1) / 2) := by
      have hfac : (a - (Real.sqrt 5 - 1) / 2) * (a + (Real.sqrt 5 + 1) / 2) =
          a ^ 2 + a - 1 := by nlinarith [hsq5]
      rw [hfac]
      constructor
      · intro h
        have hm := mul_lt_mul_of_pos_left h ha
        have heq : a * (a - a⁻¹) = a ^ 2 - 1 := by field_simp [ha.ne']
        linarith
      · intro h
        have heq : a * (a - a⁻¹) = a ^ 2 - 1 := by field_simp [ha.ne']
        have hm : a * (-1) < a * (a - a⁻¹) := by linarith
        exact lt_of_mul_lt_mul_left hm ha.le
    rw [hmul]
    have hpos : 0 < a + (Real.sqrt 5 + 1) / 2 := by linarith
    constructor
    · intro h
      by_contra hle; push Not at hle
      have : (a - (Real.sqrt 5 - 1) / 2) * (a + (Real.sqrt 5 + 1) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      linarith
    · intro h; exact mul_pos (by linarith) hpos
  have h2 : a - a⁻¹ < 1 ↔ a < (Real.sqrt 5 + 1) / 2 := by
    have hmul : a - a⁻¹ < 1 ↔ (a - (Real.sqrt 5 + 1) / 2) * (a + (Real.sqrt 5 - 1) / 2) < 0 := by
      have hfac : (a - (Real.sqrt 5 + 1) / 2) * (a + (Real.sqrt 5 - 1) / 2) =
          a ^ 2 - a - 1 := by nlinarith [hsq5]
      rw [hfac]
      constructor
      · intro h
        have hm := mul_lt_mul_of_pos_left h ha
        have heq : a * (a - a⁻¹) = a ^ 2 - 1 := by field_simp [ha.ne']
        linarith
      · intro h
        have heq : a * (a - a⁻¹) = a ^ 2 - 1 := by field_simp [ha.ne']
        have hm : a * (a - a⁻¹) < a * 1 := by linarith
        exact lt_of_mul_lt_mul_left hm ha.le
    rw [hmul]
    have hpos : 0 < a + (Real.sqrt 5 - 1) / 2 := by linarith
    constructor
    · intro h
      by_contra hge; push Not at hge
      have : 0 ≤ (a - (Real.sqrt 5 + 1) / 2) * (a + (Real.sqrt 5 - 1) / 2) :=
        mul_nonneg (by linarith) hpos.le
      linarith
    · intro h; exact mul_neg_of_neg_of_pos (by linarith) hpos
  exact and_congr h1 h2

/-- For $r = 2i$ and $b = a \in ((\sqrt{5} - 1)/2, (\sqrt{5} + 1)/2)$,
$\mathrm{m}_{a, a}(Q_{2i}) = \mathrm{m}(Q_{2i})$. -/
theorem example_r2I_diag {a : ℝ} (hlo : (Real.sqrt 5 - 1) / 2 < a)
    (hhi : a < (Real.sqrt 5 + 1) / 2) :
    generalizedMahlerMeasure2 a a (boydPoly (2 * Complex.I)) =
      standardMahlerMeasure (boydPoly (2 * Complex.I)) := by
  have h5_gt1 : 1 < Real.sqrt 5 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  have ha : 0 < a := by linarith
  have hlt : |a - a⁻¹| < 1 := (example_r2I_diag_iff ha).mpr ⟨hlo, hhi⟩
  refine (boyd_mahler_eq_standard_of_abs_im_gt ha ha ?_).2
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
    Complex.I_re, mul_zero, add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private def phiR2I (x : ℝ) : ℝ :=
  x - x⁻¹ + Real.sqrt x - (Real.sqrt x)⁻¹

private lemma strictMonoOn_phiR2I : StrictMonoOn phiR2I (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx0 hxy
  have hsq : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx0.le hxy
  have hsq_inv : (Real.sqrt y)⁻¹ < (Real.sqrt x)⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr hx0) hsq
  dsimp only [phiR2I]
  linarith

private lemma continuousOn_phiR2I : ContinuousOn phiR2I (Set.Ioi 0) := by
  unfold phiR2I
  have h1 : ContinuousOn (fun x : ℝ ↦ x) (Set.Ioi 0) := continuousOn_id
  have h2 : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun x hx ↦ ne_of_gt hx
  have h3 : ContinuousOn Real.sqrt (Set.Ioi 0) := Real.continuous_sqrt.continuousOn
  have h4 : ContinuousOn (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Set.Ioi 0) :=
    h3.inv₀ fun x hx ↦ (Real.sqrt_pos.mpr hx).ne'
  exact ((h1.sub h2).add h3).sub h4

private lemma phiR2I_inv (x : ℝ) : phiR2I x⁻¹ = -phiR2I x := by
  dsimp only [phiR2I]
  rw [inv_inv, Real.sqrt_inv, inv_inv]
  ring

private lemma abs_add_abs_eq_abs_phiR2I {a : ℝ} (ha : 0 < a) :
    |a - a⁻¹| + |Real.sqrt a - (Real.sqrt a)⁻¹| = |phiR2I a| := by
  dsimp only [phiR2I]
  rcases le_or_gt 1 a with hge | hlt
  · have h1 : 0 ≤ a - a⁻¹ := by linarith [inv_le_one_of_one_le₀ hge]
    have hsq1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
    have h2 : 0 ≤ Real.sqrt a - (Real.sqrt a)⁻¹ := by linarith [inv_le_one_of_one_le₀ hsq1]
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
    ring
  · have h1 : a - a⁻¹ ≤ 0 := by linarith [(one_le_inv₀ ha).mpr hlt.le]
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsq1 : Real.sqrt a ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlt.le
    have h2 : Real.sqrt a - (Real.sqrt a)⁻¹ ≤ 0 := by linarith [(one_le_inv₀ hsq_pos).mpr hsq1]
    rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]
    ring

private lemma phiR2I_golden_lt_two : phiR2I ((Real.sqrt 5 + 1) / 2) < 2 := by
  set g : ℝ := (Real.sqrt 5 + 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hg1 : 1 < g := by dsimp only [g]; linarith
  have hg0 : 0 < g := by linarith
  have hginv : g⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    dsimp only [g]; nlinarith [hsq5]
  have hg_sub : g - g⁻¹ = 1 := by rw [hginv]; dsimp only [g]; ring
  have hsq_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
  have hsq_lt : Real.sqrt g < g := by
    have hsq_sq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
    nlinarith
  have hsq_inv : g⁻¹ < (Real.sqrt g)⁻¹ := inv_strictAnti₀ hsq_pos hsq_lt
  dsimp only [phiR2I]
  linarith

private lemma two_lt_phiR2I_four : 2 < phiR2I 4 := by
  dsimp only [phiR2I]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq4]
  norm_num

/-- Existence and uniqueness of the upper positive root $a_1 > 0$ of
$x - x^{-1} + \sqrt{x} - (\sqrt{x})^{-1} = 2$. -/
theorem example_r2I_sqrt_existsUnique_upper :
    ∃! a₁ : ℝ, 0 < a₁ ∧ a₁ - a₁⁻¹ + Real.sqrt a₁ - (Real.sqrt a₁)⁻¹ = 2 := by
  set g : ℝ := (Real.sqrt 5 + 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hg0 : 0 < g := by dsimp only [g]; linarith
  have hg4 : g ≤ 4 := by dsimp only [g]; linarith
  have hcont : ContinuousOn phiR2I (Set.Icc g 4) :=
    continuousOn_phiR2I.mono fun x hx ↦ lt_of_lt_of_le hg0 hx.1
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ :=
    intermediate_value_Icc hg4 hcont ⟨phiR2I_golden_lt_two.le, two_lt_phiR2I_four.le⟩
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le hg0 ha₁_mem.1
  refine ⟨a₁, ⟨ha₁_pos, ha₁_eq⟩, ?_⟩
  rintro x ⟨hx_pos, hx_eq⟩
  exact strictMonoOn_phiR2I.injOn hx_pos ha₁_pos (hx_eq.trans ha₁_eq.symm)

/-- Existence and uniqueness of the lower positive root $a_0 > 0$ of
$x - x^{-1} + \sqrt{x} - (\sqrt{x})^{-1} = -2$. -/
theorem example_r2I_sqrt_existsUnique_lower :
    ∃! a₀ : ℝ, 0 < a₀ ∧ a₀ - a₀⁻¹ + Real.sqrt a₀ - (Real.sqrt a₀)⁻¹ = -2 := by
  obtain ⟨a₁, ⟨ha₁_pos, ha₁_eq⟩, _⟩ := example_r2I_sqrt_existsUnique_upper
  have ha₀_pos : 0 < a₁⁻¹ := inv_pos.mpr ha₁_pos
  have ha₀_eq : phiR2I a₁⁻¹ = -2 := by
    rw [phiR2I_inv]
    dsimp only [phiR2I]
    rw [ha₁_eq]
  refine ⟨a₁⁻¹, ⟨ha₀_pos, ha₀_eq⟩, ?_⟩
  rintro x ⟨hx_pos, hx_eq⟩
  exact strictMonoOn_phiR2I.injOn hx_pos ha₀_pos (hx_eq.trans ha₀_eq.symm)

/-- Properties of the positive roots $a_0, a_1$ and equivalence
$|a - a^{-1}| + |\sqrt{a} - (\sqrt{a})^{-1}| < 2 \iff a_0 < a < a_1$ for $a > 0$. -/
theorem example_r2I_sqrt_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (h₀ : a₀ - a₀⁻¹ + Real.sqrt a₀ - (Real.sqrt a₀)⁻¹ = -2) (ha₁ : 0 < a₁)
    (h₁ : a₁ - a₁⁻¹ + Real.sqrt a₁ - (Real.sqrt a₁)⁻¹ = 2) :
    a₀ = a₁⁻¹ ∧ a₀ < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 + 1) / 2 < a₁ ∧
      ∀ a : ℝ, 0 < a →
        (|a - a⁻¹| + |Real.sqrt a - (Real.sqrt a)⁻¹| < 2 ↔ a₀ < a ∧ a < a₁) := by
  have h₁_phi : phiR2I a₁ = 2 := h₁
  have h₀_phi : phiR2I a₀ = -2 := h₀
  have ha₀_eq : a₀ = a₁⁻¹ := by
    have hinv_eq : phiR2I a₁⁻¹ = -2 := by
      rw [phiR2I_inv, h₁_phi]
    exact strictMonoOn_phiR2I.injOn ha₀ (inv_pos.mpr ha₁) (h₀_phi.trans hinv_eq.symm)
  set g : ℝ := (Real.sqrt 5 + 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hg0 : 0 < g := by dsimp only [g]; linarith
  have hg_lt_a₁ : g < a₁ :=
    (strictMonoOn_phiR2I.lt_iff_lt hg0 ha₁).mp (by rw [h₁_phi]; exact phiR2I_golden_lt_two)
  have ha₀_lt : a₀ < (Real.sqrt 5 - 1) / 2 := by
    have hginv : g⁻¹ = (Real.sqrt 5 - 1) / 2 := by
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      dsimp only [g]; nlinarith [hsq5]
    rw [ha₀_eq, ← hginv]
    exact inv_strictAnti₀ hg0 hg_lt_a₁
  refine ⟨ha₀_eq, ha₀_lt, hg_lt_a₁, fun a ha ↦ ?_⟩
  rw [abs_add_abs_eq_abs_phiR2I ha, abs_lt]
  have hlo : -2 < phiR2I a ↔ a₀ < a := by
    rw [← h₀_phi]
    exact strictMonoOn_phiR2I.lt_iff_lt ha₀ ha
  have hhi : phiR2I a < 2 ↔ a < a₁ := by
    rw [← h₁_phi]
    exact strictMonoOn_phiR2I.lt_iff_lt ha ha₁
  exact and_congr hlo hhi

/-- For $r = 2i$ and $b = \sqrt{a}$ with $a \in (a_0, a_1)$,
$\mathrm{m}_{a, \sqrt{a}}(Q_{2i}) = \mathrm{m}(Q_{2i})$. -/
theorem example_r2I_sqrt {a₀ a₁ a : ℝ} (ha₀ : 0 < a₀)
    (h₀ : a₀ - a₀⁻¹ + Real.sqrt a₀ - (Real.sqrt a₀)⁻¹ = -2) (ha₁ : 0 < a₁)
    (h₁ : a₁ - a₁⁻¹ + Real.sqrt a₁ - (Real.sqrt a₁)⁻¹ = 2)
    (hlo : a₀ < a) (hhi : a < a₁) :
    generalizedMahlerMeasure2 a (Real.sqrt a) (boydPoly (2 * Complex.I)) =
      standardMahlerMeasure (boydPoly (2 * Complex.I)) := by
  have ha : 0 < a := lt_trans ha₀ hlo
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hlt : |a - a⁻¹| + |Real.sqrt a - (Real.sqrt a)⁻¹| < 2 :=
    ((example_r2I_sqrt_iff ha₀ h₀ ha₁ h₁).2.2.2 a ha).mpr ⟨hlo, hhi⟩
  refine (boyd_mahler_eq_standard_of_abs_im_gt ha hsq ?_).2
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
    Complex.I_re, mul_zero, add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hlt

/-- Combined equality for $r = 2i$: for all $a \in ((\sqrt{5} - 1)/2, (\sqrt{5} + 1)/2)$,
$\mathrm{m}_{a, a}(Q_{2i}) = \mathrm{m}_{a, \sqrt{a}}(Q_{2i}) = \mathrm{m}(Q_{2i})$. -/
theorem example_r2I_combined {a : ℝ} (hlo : (Real.sqrt 5 - 1) / 2 < a)
    (hhi : a < (Real.sqrt 5 + 1) / 2) :
    generalizedMahlerMeasure2 a a (boydPoly (2 * Complex.I)) =
      generalizedMahlerMeasure2 a (Real.sqrt a) (boydPoly (2 * Complex.I)) ∧
    generalizedMahlerMeasure2 a (Real.sqrt a) (boydPoly (2 * Complex.I)) =
      standardMahlerMeasure (boydPoly (2 * Complex.I)) := by
  obtain ⟨a₁, ⟨ha₁_pos, ha₁_eq⟩, _⟩ := example_r2I_sqrt_existsUnique_upper
  obtain ⟨a₀, ⟨ha₀_pos, ha₀_eq⟩, _⟩ := example_r2I_sqrt_existsUnique_lower
  obtain ⟨_, ha₀_lt, ha₁_gt, _⟩ := example_r2I_sqrt_iff ha₀_pos ha₀_eq ha₁_pos ha₁_eq
  have hdiag := example_r2I_diag hlo hhi
  have hsqrt := example_r2I_sqrt ha₀_pos ha₀_eq ha₁_pos ha₁_eq
    (lt_trans ha₀_lt hlo) (lt_trans hhi ha₁_gt)
  exact ⟨hdiag.trans hsqrt.symm, hsqrt⟩

/-! ### Section 4: Generalized Mahler Measure on the Bounded Component $V_{a, b}$ -/

/-- Exact evaluation on the bounded component $V_{a, b}$ when $a > b \ge 1$: for every
$r \in V_{a, b}$, $\mathrm{m}_{a, b}(Q_r) = \log a$. -/
theorem boyd_boundedComponent_eq_log_of_gt {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) {r : ℂ}
    (hr : r ∈ boydBoundedComponent a b) :
    generalizedMahlerMeasure2 a b (boydPoly r) = Real.log a := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hab := pairRadii_pos ha0 hb0
  have hV_eq : boydBoundedComponent a b = boydInnerOpen a b :=
    boydBoundedComponent_eq_boydInnerOpen hb hba
  have h0_mem : (0 : ℂ) ∈ boydBoundedComponent a b := by
    rw [hV_eq]
    exact (zero_mem_boydInnerOpen_iff hb hba.le).mp hba
  have hV_conn : IsConnected (boydBoundedComponent a b) := by
    rw [hV_eq]
    exact ⟨⟨0, (zero_mem_boydInnerOpen_iff hb hba.le).mp hba⟩,
      (convex_boydInnerOpen a b).isPreconnected⟩
  have hV_sub : boydBoundedComponent a b ⊆ (torusImage (pairRadii a b) (-boydCore))ᶜ := by
    rw [torusImage_neg_boydCore a b, boydBoundedComponent_def]
    exact connectedComponentIn_subset _ _
  have hslice0 : slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (boydPoly 0) =
      (Polynomial.X - Polynomial.C (-(b : ℂ))) * (Polynomial.X - Polynomial.C (-(b : ℂ)⁻¹)) := by
    rw [slicePoly_zero_boydPoly_eq 0]
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
    have hmul : (-(b : ℂ)) * (-(b : ℂ)⁻¹) = 1 := by field_simp [hbC]
    have h1 : (Polynomial.X - Polynomial.C (-(b : ℂ))) *
        (Polynomial.X - Polynomial.C (-(b : ℂ)⁻¹)) =
        Polynomial.X ^ 2 + Polynomial.C ((b : ℂ) + (b : ℂ)⁻¹) * Polynomial.X +
          Polynomial.C ((-(b : ℂ)) * (-(b : ℂ)⁻¹)) := by
      rw [map_add, map_mul, map_neg, map_neg]; ring
    rw [h1, hmul, map_one, add_zero]
  have hroots0 : (slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (boydPoly 0)).roots =
      {(-(b : ℂ))} + {(-(b : ℂ)⁻¹)} := by
    rw [hslice0, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hnb_lt : ‖(-(b : ℂ))‖ < a := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    exact hba
  have hnbinv_lt : ‖(-(b : ℂ)⁻¹)‖ < a := by
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    have hinv_le : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    linarith
  have hcount0 : rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (boydPoly 0) = 2 := by
    rw [rootsInsideCount_def, hroots0, pairRadii_zero, Multiset.filter_add, Multiset.card_add]
    simp only [Multiset.filter_singleton, hnb_lt, hnbinv_lt, ↓reduceIte, Multiset.card_singleton]
  have hinside : rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (familyPoly (-boydCore) 0) = degVar 0 (familyPoly (-boydCore) 0) := by
    rw [← boydPoly_def, hcount0, degVar_zero_boydPoly]
  have hdeg : poleOrderVar 0 (-boydCore) ≤ degVar 0 (-boydCore) ∨ (0 : ℂ) ≠ 0 :=
    Or.inl (by rw [poleOrderVar_zero_neg_boydCore, degVar_zero_neg_boydCore]; norm_num)
  have hthm := theorem_constant_x_inside ha0 hb0 (-boydCore) hasNoConstTerm_neg_boydCore
    hV_conn hV_sub h0_mem hr hdeg hinside
  have hnu0 : laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (familyPoly (-boydCore) 0) = 1 := by
    rw [← boydPoly_def, laurentOrder_def, hcount0, poleOrderVar_zero_boydPoly]
    norm_num
  have hnur : laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (familyPoly (-boydCore) r) = 1 := by
    rw [realSlicePoint_eq_torusParam_zero]
    rw [laurentOrder_const_on_connected 0 hab (-boydCore) hV_conn hV_sub hr h0_mem (θ₂ := 0),
      ← realSlicePoint_eq_torusParam_zero, hnu0]
  have hlc : leadingCoeffVar 0 (familyPoly (-boydCore) r) = laurentC 1 := by
    rw [← boydPoly_def]; exact leadingCoeffVar_zero_boydPoly r
  have hm_lc :
      generalizedMahlerMeasure ![b] (leadingCoeffVar 0 (familyPoly (-boydCore) r)) = 0 := by
    rw [hlc, generalizedMahlerMeasure_laurentC (fun i ↦ by fin_cases i; simpa using hb0)]
    simp
  rw [boydPoly_def]
  rw [hnur, hm_lc] at hthm
  simp only [Int.cast_one, one_mul] at hthm
  linarith

private lemma abs_log_eq_log_max_inv {x : ℝ} (hx : 0 < x) :
    |Real.log x| = Real.log (max x x⁻¹) := by
  rcases le_or_gt 1 x with hge | hlt
  · have hinv : x⁻¹ ≤ x := le_trans (inv_le_one_of_one_le₀ hge) hge
    rw [max_eq_left hinv, abs_of_nonneg (Real.log_nonneg hge)]
  · have hinv : x ≤ x⁻¹ := le_trans hlt.le ((one_le_inv₀ hx).mpr hlt.le)
    rw [max_eq_right hinv, Real.log_inv, abs_of_neg (Real.log_neg hx hlt)]

/-- Complete evaluation on the bounded component $V_{a, b}$ for all $a, b > 0$ with
$a + a^{-1} \neq b + b^{-1}$: for every $r \in V_{a, b}$,
$\mathrm{m}_{a, b}(Q_r) = \max\{|\log a|, |\log b|\}$. -/
theorem boyd_boundedComponent_eq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hne : a + a⁻¹ ≠ b + b⁻¹) {r : ℂ} (hr : r ∈ boydBoundedComponent a b) :
    generalizedMahlerMeasure2 a b (boydPoly r) = max |Real.log a| |Real.log b| := by
  let A : ℝ := max a a⁻¹
  let B : ℝ := max b b⁻¹
  have hge1 : ∀ {x : ℝ}, 0 < x → 1 ≤ max x x⁻¹ := fun {x} hx ↦ by
    rcases le_or_gt 1 x with h | h
    · exact le_trans h (le_max_left _ _)
    · exact le_trans ((one_le_inv₀ hx).mpr h.le) (le_max_right _ _)
  have hA1 : 1 ≤ A := hge1 ha
  have hB1 : 1 ≤ B := hge1 hb
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hsum : ∀ x : ℝ, x + x⁻¹ = max x x⁻¹ + (max x x⁻¹)⁻¹ := fun x ↦ by
    rcases le_total x x⁻¹ with h | h
    · simp [max_eq_right h, add_comm]
    · simp [max_eq_left h]
  have hAB_ne : A ≠ B := by
    intro hEq
    apply hne
    rw [hsum a, hsum b]
    change A + A⁻¹ = B + B⁻¹
    rw [hEq]
  have hreg_eq : boydRegion a b = boydRegion A B := by
    have h1 : boydRegion a b = boydRegion A b := by
      rcases le_total a a⁻¹ with h | h
      · simp only [A, max_eq_right h]; exact (boydRegion_inv_left a b).symm
      · simp [A, max_eq_left h]
    have h2 : boydRegion A b = boydRegion A B := by
      rcases le_total b b⁻¹ with h | h
      · simp only [B, max_eq_right h]; exact (boydRegion_inv_right A b).symm
      · simp [B, max_eq_left h]
    exact h1.trans h2
  have hm_eq : generalizedMahlerMeasure2 a b (boydPoly r) =
      generalizedMahlerMeasure2 A B (boydPoly r) := by
    have h1 : generalizedMahlerMeasure2 a b (boydPoly r) =
        generalizedMahlerMeasure2 A b (boydPoly r) := by
      rcases le_total a a⁻¹ with h | h
      · simp only [A, max_eq_right h]; exact (boyd_mahler_symm ha hb r).2.1
      · simp [A, max_eq_left h]
    have h2 : generalizedMahlerMeasure2 A b (boydPoly r) =
        generalizedMahlerMeasure2 A B (boydPoly r) := by
      rcases le_total b b⁻¹ with h | h
      · simp only [B, max_eq_right h]; exact (boyd_mahler_symm hA0 hb r).2.2.1
      · simp [B, max_eq_left h]
    exact h1.trans h2
  have hrAB : r ∈ boydBoundedComponent A B := by
    rw [boydBoundedComponent_def, ← hreg_eq, ← boydBoundedComponent_def]
    exact hr
  rw [abs_log_eq_log_max_inv ha, abs_log_eq_log_max_inv hb]
  change generalizedMahlerMeasure2 a b (boydPoly r) = max (Real.log A) (Real.log B)
  rcases lt_or_gt_of_ne hAB_ne with hlt | hgt
  · have hswap_reg : boydRegion B A = boydRegion A B := boydRegion_swap A B
    have hrBA : r ∈ boydBoundedComponent B A := by
      rw [boydBoundedComponent_def, hswap_reg, ← boydBoundedComponent_def]
      exact hrAB
    rw [hm_eq, (boyd_mahler_symm hA0 hB0 r).1, boyd_boundedComponent_eq_log_of_gt hA1 hlt hrBA,
      max_eq_right (Real.log_le_log hA0 hlt.le)]
  · rw [hm_eq, boyd_boundedComponent_eq_log_of_gt hB1 hgt hrAB,
      max_eq_left (Real.log_le_log hB0 hgt.le)]

end Papers.arxiv_2308_04601
