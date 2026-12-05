module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Pell
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic
public import TauCeti.NumberTheory.NumberField.Global.Orders.Picard
public import TauCeti.NumberTheory.QuadraticOrder.Field

import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence

/-!
# Core Definitions and Class-Number Bridges for `arXiv:2301.05431`

This module defines the positive-integer solution predicate `Papers.arxiv_2301_05431.IsSol` for
the Terai-type generalized Ramanujan–Nagell equation $x^2 + (2k-1)^y = k^z$, defines the proper
($\mathrm{SL}_2(\mathbb{Z})$) and wide ($\mathrm{Pic}(\mathbb{Z}[\sqrt{D}])$) class numbers of
primitive binary quadratic forms of discriminant $4D$, relates them via the norm-$-1$ unit
dichotomy, and characterizes `Pell.fundOneSol D` as the least positive solution of
$U^2 - D V^2 = 1$.

## Main declarations

- `Papers.arxiv_2301_05431.IsSol`: positive-integer solution predicate for `x^2 + (2k-1)^y = k^z`.
- `Papers.arxiv_2301_05431.isSol_terai_base`: non-vacuity witness `(k - 1, 1, 2)` for `k > 1`.
- `Papers.arxiv_2301_05431.properClassNumber`: number of $\mathrm{SL}_2(\mathbb{Z})$-proper
  equivalence classes of primitive binary quadratic forms of discriminant `4 * D`.
- `Papers.arxiv_2301_05431.wideClassNumber`: wide ideal class number
  `Nat.card (Pic (QuadraticOrder.numberFieldOrder (4 * D) _))` for nonsquare `D`.
- `Papers.arxiv_2301_05431.properClassNumber_eq_wideClassNumber_or_two_mul`: dichotomy relating
  proper and wide class numbers for positive nonsquare `D`.
- `Papers.arxiv_2301_05431.fundOne_isLeast_pell`: minimality of `Pell.fundOneSol D` with
  respect to `U + V √D` among all positive integer solutions to `U^2 - D V^2 = 1`.

## Source correspondence

- `main.tex` (, ,
  –, Section 4 `main.tex:439`, `arXiv:2301.05431`).

## Formalization Notes

- In `main.tex:108,310`, $h(4D)$ is described as the class number of primitive binary quadratic
  forms of discriminant $4D$, while `main.tex:439` states $h(4 \times 736) = 4$. The proper
  ($\mathrm{SL}_2(\mathbb{Z})$) class number `properClassNumber` satisfies
  `properClassNumber 736 = 8`, while the wide Picard class number `wideClassNumber` satisfies
  `wideClassNumber 736 = 4`.
-/

public section

namespace Pell

/-- Fundamental solution of `x ^ 2 - d * y ^ 2 = 1` when one exists, and `1` otherwise. -/
noncomputable def fundOneSol (d : ℤ) : Pell.Solution₁ d := by
  classical
  exact if h : ∃ a : Pell.Solution₁ d, Pell.IsFundamental a then Classical.choose h else 1

/-- The `x`-coordinate of the fundamental Pell solution `Pell.fundOneSol d`. -/
@[expose] noncomputable def fundOneX (d : ℤ) : ℤ := (fundOneSol d).x

/-- The `y`-coordinate of the fundamental Pell solution `Pell.fundOneSol d`. -/
@[expose] noncomputable def fundOneY (d : ℤ) : ℤ := (fundOneSol d).y

/-- Definitional unfolding of `Pell.fundOneX`. -/
theorem fundOneX_def (d : ℤ) : fundOneX d = (fundOneSol d).x := rfl

/-- Definitional unfolding of `Pell.fundOneY`. -/
theorem fundOneY_def (d : ℤ) : fundOneY d = (fundOneSol d).y := rfl

/-- For nonsquare `d ≥ 2`, `Pell.fundOneSol d` is a fundamental solution. -/
theorem isFundamental_fundOneSol {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    Pell.IsFundamental (fundOneSol d) := by
  classical
  have hex : ∃ a : Pell.Solution₁ d, Pell.IsFundamental a :=
    Pell.IsFundamental.exists_of_not_isSquare (by omega) hns
  dsimp only [fundOneSol]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- For nonsquare `d ≥ 2`, `1 < Pell.fundOneX d`. -/
theorem one_lt_fundOneX {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    1 < fundOneX d := by
  exact (isFundamental_fundOneSol hd hns).1

/-- For nonsquare `d ≥ 2`, `0 < Pell.fundOneY d`. -/
theorem fundOneY_pos {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    0 < fundOneY d := by
  exact (isFundamental_fundOneSol hd hns).2.1

/-- Any fundamental solution of `x ^ 2 - d * y ^ 2 = 1` equals `Pell.fundOneSol d`. -/
theorem eq_fundOneSol_of_isFundamental {d : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) : a = fundOneSol d := by
  classical
  have hex : ∃ b : Pell.Solution₁ d, Pell.IsFundamental b := ⟨a, ha⟩
  have hspec : Pell.IsFundamental (fundOneSol d) := by
    dsimp only [fundOneSol]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  exact ha.subsingleton hspec

private lemma y_dvd_y_pow {d : ℤ} (a : Pell.Solution₁ d) :
    ∀ n : ℕ, a.y ∣ (a ^ n).y
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left a.y _) (dvd_mul_of_dvd_left (y_dvd_y_pow a n) _)

/-- For any integer power `a ^ n` of a Pell solution `a`, `a.y` divides `(a ^ n).y`. -/
theorem y_dvd_y_zpow {d : ℤ} (a : Pell.Solution₁ d) (n : ℤ) :
    a.y ∣ (a ^ n).y := by
  rcases n with n | n
  · change a.y ∣ (a ^ (n : ℤ)).y
    rw [zpow_natCast]
    exact y_dvd_y_pow a n
  · rw [zpow_negSucc, Pell.Solution₁.y_inv]
    exact dvd_neg.mpr (y_dvd_y_pow a (n + 1))

end Pell

open scoped MatrixGroups

namespace Papers.arxiv_2301_05431

section Equation

/-- Positive-integer solution predicate for the generalized Ramanujan–Nagell equation
$x^2 + (2k - 1)^y = k^z$ with $x, y, z \in \mathbb{Z}_{>0}$ (`eq.1.2`). -/
def IsSol (k x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (2 * (k : ℤ) - 1) ^ y = (k : ℤ) ^ z

/-- Definitional equality for `IsSol`. -/
theorem isSol_def (k x y z : ℕ) :
    IsSol k x y z =
      (0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (2 * (k : ℤ) - 1) ^ y = (k : ℤ) ^ z) := by
  rfl

/-- Characterizing equivalence for `IsSol`. -/
@[simp, grind =]
theorem isSol_iff {k x y z : ℕ} :
    IsSol k x y z ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (2 * (k : ℤ) - 1) ^ y = (k : ℤ) ^ z :=
  Iff.rfl

/-- Decidability of `IsSol`. -/
instance instDecidableIsSol (k x y z : ℕ) : Decidable (IsSol k x y z) :=
  inferInstanceAs (Decidable
    (0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (2 * (k : ℤ) - 1) ^ y = (k : ℤ) ^ z))

/-- When `1 < k`, `IsSol k x y z` is equivalent to the natural-number equation
`x ^ 2 + (2 * k - 1) ^ y = k ^ z` with `0 < x`, `0 < y`, `0 < z`. -/
theorem isSol_iff_nat {k x y z : ℕ} (hk : 1 < k) :
    IsSol k x y z ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + (2 * k - 1) ^ y = k ^ z := by
  rw [isSol_iff]
  have hcast : (2 * (k : ℤ) - 1) = ((2 * k - 1 : ℕ) : ℤ) := by omega
  refine ⟨fun ⟨hx, hy, hz, h⟩ ↦ ⟨hx, hy, hz, ?_⟩, fun ⟨hx, hy, hz, h⟩ ↦ ⟨hx, hy, hz, ?_⟩⟩
  · have hz_int : ((x ^ 2 + (2 * k - 1) ^ y : ℕ) : ℤ) = ((k ^ z : ℕ) : ℤ) := by
      push_cast; rw [← hcast]; exact h
    exact_mod_cast hz_int
  · rw [hcast]; exact_mod_cast h

/-- Intended-domain witness: for every `k > 1`, `(k - 1, 1, 2)` solves
`x ^ 2 + (2k - 1) ^ y = k ^ z`. -/
theorem isSol_terai_base {k : ℕ} (hk : 1 < k) : IsSol k (k - 1) 1 2 := by
  rw [isSol_iff]
  refine ⟨by omega, by decide, by decide, ?_⟩
  zify [show 1 ≤ k by omega]
  ring

/-- Negative witness: `(1, 3, 4)` does not solve `x ^ 2 + 3 ^ y = 2 ^ z`. -/
theorem not_isSol_two_one_three_four : ¬ IsSol 2 1 3 4 := by
  decide

end Equation

section ClassNumbers

/-- `4 * D` is a square iff `D` is a square. -/
theorem isSquare_four_mul_iff {D : ℤ} : IsSquare (4 * D) ↔ IsSquare D := by
  constructor
  · rintro ⟨r, hr⟩
    have heven : Even r := by
      have h2 : (2 : ℤ) ∣ r * r := ⟨2 * D, by linarith⟩
      exact Int.even_iff.mpr <| by
        have := Int.Prime.dvd_mul' (by decide : Nat.Prime 2) h2
        rcases this with h | h <;> exact Int.emod_eq_zero_of_dvd h
    rcases heven with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    linarith
  · rintro ⟨s, rfl⟩
    exact ⟨2 * s, by ring⟩

/-- Proper ($\mathrm{SL}_2(\mathbb{Z})$) class number $h^+(4D)$ of primitive binary quadratic forms
of discriminant $4D$. -/
noncomputable def properClassNumber (D : ℤ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
    (TauCeti.BinaryQuadraticForm.primitiveForms (4 * D)))

/-- Definitional formula for `properClassNumber`. -/
theorem properClassNumber_def (D : ℤ) :
    properClassNumber D =
      Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ)
        (TauCeti.BinaryQuadraticForm.primitiveForms (4 * D))) := by
  rfl

/-- Wide ideal class number $h_{\mathrm{wide}}(4D) = |\mathrm{Pic}(\mathcal{O}_{4D})|$ for
nonsquare `D` (`0` when `D` is a square). -/
noncomputable def wideClassNumber (D : ℤ) : ℕ := by
  classical
  exact if h : ¬ IsSquare D then
    let _ : Fact (¬ IsSquare (4 * D)) := ⟨fun h4 ↦ h (isSquare_four_mul_iff.mp h4)⟩
    Nat.card (TauCeti.GlobalNumberFields.Pic
      (TauCeti.QuadraticOrder.numberFieldOrder (4 * D) (Or.inl (Int.mul_emod_right 4 D))))
  else 0

/-- Definitional formula for `wideClassNumber` when `D` is not a square. -/
theorem wideClassNumber_of_not_isSquare (D : ℤ) [Fact (¬ IsSquare (4 * D))] :
    wideClassNumber D =
      Nat.card (TauCeti.GlobalNumberFields.Pic
        (TauCeti.QuadraticOrder.numberFieldOrder (4 * D) (Or.inl (Int.mul_emod_right 4 D)))) := by
  classical
  have hns : ¬ IsSquare D := fun hs ↦
    (Fact.out (p := ¬ IsSquare (4 * D))) (isSquare_four_mul_iff.mpr hs)
  simp only [wideClassNumber, dite_eq_left hns]

/-- When `D > 0` is nonsquare, `properClassNumber D` equals the cardinality of
`NarrowPic (QuadraticOrder.numberFieldOrder (4 * D) _)`. -/
theorem properClassNumber_eq_card_narrowPic {D : ℤ} (hD : 0 < D) [Fact (¬ IsSquare (4 * D))] :
    properClassNumber D =
      Nat.card (TauCeti.GlobalNumberFields.NarrowPic
        (TauCeti.QuadraticOrder.numberFieldOrder (4 * D) (Or.inl (Int.mul_emod_right 4 D)))) := by
  rw [properClassNumber_def]
  exact Nat.card_congr (TauCeti.BinaryQuadraticForm.properClassEquivNarrowPic (4 * D)
    (Or.inl (Int.mul_emod_right 4 D)) (by omega))

/-- For positive nonsquare `D`, `properClassNumber D` equals either `wideClassNumber D` or
`2 * wideClassNumber D`. -/
theorem properClassNumber_eq_wideClassNumber_or_two_mul {D : ℤ} (hD : 0 < D)
    (hns : ¬ IsSquare D) :
    properClassNumber D = wideClassNumber D ∨ properClassNumber D = 2 * wideClassNumber D := by
  have : Fact (¬ IsSquare (4 * D)) := ⟨fun h4 ↦ hns (isSquare_four_mul_iff.mp h4)⟩
  rw [properClassNumber_eq_card_narrowPic hD, wideClassNumber_of_not_isSquare D]
  set K := QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0
  set O := TauCeti.QuadraticOrder.numberFieldOrder (4 * D) (Or.inl (Int.mul_emod_right 4 D))
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hDpos : 0 < NumberField.discr K := by
    have hdisc := O.discr_eq_index_sq_mul
    rw [TauCeti.QuadraticOrder.numberFieldOrder_discr] at hdisc
    have hidx : (0 : ℤ) < (O.index : ℤ) ^ 2 :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero O.index_ne_zero) 2
    nlinarith
  by_cases hneg : O.HasNegOneNormUnit
  · exact Or.inl
      ((TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit
        hK hDpos O).mpr hneg)
  · exact Or.inr
      (TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_eq_two_mul_card_pic
        hK hDpos O hneg)

/-- For positive nonsquare `D`, `wideClassNumber D` divides `properClassNumber D`. -/
theorem wideClassNumber_dvd_properClassNumber {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    wideClassNumber D ∣ properClassNumber D := by
  rcases properClassNumber_eq_wideClassNumber_or_two_mul hD hns with h | h
  · rw [h]
  · rw [h]; exact dvd_mul_left _ 2

/-- For odd `m`, `m` divides `properClassNumber D` iff `m` divides `wideClassNumber D`. -/
theorem odd_dvd_properClassNumber_iff {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {m : ℕ} (hm : Odd m) :
    m ∣ properClassNumber D ↔ m ∣ wideClassNumber D := by
  rcases properClassNumber_eq_wideClassNumber_or_two_mul hD hns with h | h
  · rw [h]
  · rw [h]
    exact ⟨fun hd ↦ hm.coprime_two_right.dvd_of_dvd_mul_left hd, fun hd ↦ hd.mul_left 2⟩

/-- Positivity of `wideClassNumber D` for nonsquare `D`. -/
theorem wideClassNumber_pos {D : ℤ} (hns : ¬ IsSquare D) :
    0 < wideClassNumber D := by
  have : Fact (¬ IsSquare (4 * D)) := ⟨fun h4 ↦ hns (isSquare_four_mul_iff.mp h4)⟩
  rw [wideClassNumber_of_not_isSquare D]
  exact Nat.card_pos

/-- Positivity of `properClassNumber D` for positive nonsquare `D`. -/
theorem properClassNumber_pos {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    0 < properClassNumber D := by
  have hw := wideClassNumber_pos hns
  rcases properClassNumber_eq_wideClassNumber_or_two_mul hD hns with h | h <;> rw [h] <;> omega

end ClassNumbers

section LeastPell

/-- For positive nonsquare `D`, `Pell.fundOneSol D` minimizes `U + V * √D` among all positive
integer solutions `(U, V)` of `U ^ 2 - D * V ^ 2 = 1`. -/
theorem fundOne_isLeast_pell {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {U V : ℤ} (hU : 0 < U) (hV : 0 < V) (hsol : U ^ 2 - D * V ^ 2 = 1) :
    (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ) ≤
      (U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ) := by
  have hD2 : 2 ≤ D := by
    by_contra hlt
    have : D = 1 := by omega
    subst this
    exact hns ⟨1, by ring⟩
  have hfund := Pell.isFundamental_fundOneSol hD2 hns
  have hU1 : 1 < U := by nlinarith [sq_nonneg V]
  let a : Pell.Solution₁ D := Pell.Solution₁.mk U V hsol
  have hx : Pell.fundOneX D ≤ U := by
    simpa [Pell.fundOneX_def, a] using hfund.x_le_x (a := a) (by simpa [a] using hU1)
  have hy : Pell.fundOneY D ≤ V := by
    simpa [Pell.fundOneY_def, a] using
      hfund.y_le_y (a := a) (by simpa [a] using hU1) (by simpa [a] using hV)
  have hxr : (Pell.fundOneX D : ℝ) ≤ (U : ℝ) := by exact_mod_cast hx
  have hyr : (Pell.fundOneY D : ℝ) ≤ (V : ℝ) := by exact_mod_cast hy
  have hsq : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Uniqueness of the least positive solution `(Pell.fundOneX D, Pell.fundOneY D)` minimizing
`U + V * √D` among positive integer solutions of `U ^ 2 - D * V ^ 2 = 1`. -/
theorem eq_fundOne_of_least_pell {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {U V : ℤ} (hU : 0 < U) (hV : 0 < V) (hsol : U ^ 2 - D * V ^ 2 = 1)
    (hmin : ∀ U' V' : ℤ, 0 < U' → 0 < V' → U' ^ 2 - D * V' ^ 2 = 1 →
      (U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ) ≤ (U' : ℝ) + (V' : ℝ) * Real.sqrt (D : ℝ)) :
    U = Pell.fundOneX D ∧ V = Pell.fundOneY D := by
  have hD2 : 2 ≤ D := by
    by_contra hlt
    have : D = 1 := by omega
    subst this
    exact hns ⟨1, by ring⟩
  have h1 := fundOne_isLeast_pell hD hns hU hV hsol
  have h2 := hmin (Pell.fundOneX D) (Pell.fundOneY D)
    (lt_trans zero_lt_one (Pell.one_lt_fundOneX hD2 hns))
    (Pell.fundOneY_pos hD2 hns) (Pell.fundOneSol D).prop
  have heq : ((U - Pell.fundOneX D : ℤ) : ℝ) =
      -((V - Pell.fundOneY D : ℤ) : ℝ) * Real.sqrt (D : ℝ) := by
    push_cast; linarith
  have hV_eq : V = Pell.fundOneY D := by
    by_contra hne
    have hsq_r : ((U - Pell.fundOneX D : ℤ) : ℝ) ^ 2 =
        ((V - Pell.fundOneY D : ℤ) : ℝ) ^ 2 * (D : ℝ) := by
      rw [heq, mul_pow, neg_sq, Real.sq_sqrt (by exact_mod_cast hD.le)]
    have hsq_z : (U - Pell.fundOneX D) ^ 2 = (V - Pell.fundOneY D) ^ 2 * D := by
      exact_mod_cast hsq_r
    have hsq_q : IsSquare (D : ℚ) := by
      refine ⟨((U - Pell.fundOneX D : ℚ) / (V - Pell.fundOneY D : ℚ)), ?_⟩
      have hne_q : ((V - Pell.fundOneY D : ℤ) : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hsq_q' : ((U - Pell.fundOneX D : ℤ) : ℚ) ^ 2 =
          ((V - Pell.fundOneY D : ℤ) : ℚ) ^ 2 * (D : ℚ) := by exact_mod_cast hsq_z
      push_cast at hne_q hsq_q'
      field_simp [hne_q]
      linarith
    exact hns (Rat.isSquare_intCast_iff.mp hsq_q)
  have hU_eq : U = Pell.fundOneX D := by
    rw [hV_eq, sub_self, Int.cast_zero, neg_zero, zero_mul] at heq
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp heq)
  exact ⟨hU_eq, hV_eq⟩

end LeastPell

end Papers.arxiv_2301_05431
