module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Vannucci, "Elastic bounds of the
   coupling tensor of anisotropic composite laminates: a polar approach", arXiv:2309.17312,
   https://arxiv.org/abs/2309.17312, DOI: https://doi.org/10.1098/rspa.2024.0050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17312.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Polar Positivity Conditions on `M2`, `M3`, `M4` and Decoupled Reduction

Formalizes Section 4 (`4.1 Condition on M2`, `4.2 Condition on M3`, `4.3 Condition on M4`) and
the general positive-definiteness inequality system and `B = 0` decoupling reduction opening
Section 5 of P. Vannucci, *Elastic bounds of the coupling tensor of anisotropic composite
laminates: a polar approach* (`arXiv:2309.17312v1`).

## Main declarations

- `Papers.arxiv_2309_17312.forall_cos_sin_lt_iff`: exact trigonometric bound equivalence
  `(∀ x : ℝ, a * cos x + b * sin x < c) ↔ 0 < c ∧ a ^ 2 + b ^ 2 < c ^ 2`.
- `Papers.arxiv_2309_17312.condM2`, `forall_minorM2_pos_iff_three`,
  `condM2_imp_T₀T₁_sub_R₁A_sq_pos`, `forall_minorM2_pos_iff`: Section 4.1 invariant conditions on
  `M2` (`Eqs. (15)–(17)`) and redundancy of `T₀ T₁ - (R₁^A)^2 > 0`.
- `Papers.arxiv_2309_17312.condM2D`, `forall_posDef_imp_condM2D`: dual bending conditions on `D`
  obtained by swapping extension and curvature blocks (`Eqs. (18)–(20)`).
- `Papers.arxiv_2309_17312.exactCondM3_4`, `condM3`, `exactCondM3_4_eq_diff_sq`,
  `forall_minorM3_pos_iff`, `condM3D`, `forall_posDef_imp_condM3D`: Section 4.2 exact frame-
  independent bounds on `M3` (`Eqs. (21)–(33)` with corrected `cos 4(Φ_A - δ_A)` interaction).
- `Papers.arxiv_2309_17312.paperCondM3_4`, `paperCondM3`,
  `exactCondM3_4_eq_paperCondM3_4_of_sin_eq_zero`,
  `exists_laminate_paperCondM3_pos_not_minorM3_pos`,
  `exists_laminate_posDef_not_paperCondM3`: formalization of the printed `cos 4(Φ_A + δ_A)`
  expression, exact agreement in orthotropic/aligned cases, and two genuine-carrier counterexamples
  with all six anisotropic polar moduli strictly positive showing it is neither sufficient nor
  necessary in general.
- `Papers.arxiv_2309_17312.normM4_shifted`, `forall_normM4_pos_iff_shifted`: Section 4.3
  frame-independent `M4` positivity condition evaluated in the `θ = Φ₁^B` frame (`Eqs. (34)–(35)`).
- `Papers.arxiv_2309_17312.condGeneral`, `forall_posDef_iff_condGeneral`,
  `condGeneralDecoupled`, `forall_posDef_iff_condGeneralDecoupled_of_B_zero`: Section 5 general
  system (`Eq. (36)`) and exact decoupling into separate `A` and `D` bounds when `B = 0`
  (`Eq. (37)`).

## Source correspondence

- `article_bounds.tex` (`arXiv:2309.17312v1`), Sections 4.1–4.3 and
  the opening of Section 5: Eqs. (15)–(35) (`\label{eq:condM2_1}`,
  `\label{eq:condM3_1}`–`\label{eq:condM3D}`) and Eqs. (36)–(37).

## Formalization Notes

- **Erratum 1 (`article_bounds.tex`, `arXiv:2309.17312v1`, Section 4.2 L383, L391, L396, L401,
  L413, L422, L436 and Section 5 L510)**:
  Expanding `-6 (R₁^B)^2 cos^2 2(δ_A + α) = -3 (R₁^B)^2 (1 + cos 4δ_A cos 4α - sin 4δ_A sin 4α)`
  and moving the harmonic terms across `>` flips the sign of `3 (R₁^B)^2 sin 4δ_A sin 4α` to
  `(T₁ R₀^A sin 4Φ_A - 3 (R₁^B)^2 sin 4δ_A) sin 4α` rather than `+ 3 (R₁^B)^2 sin 4δ_A`. Squaring
  and simplifying via `cos 4Φ_A cos 4δ_A + sin 4Φ_A sin 4δ_A = cos 4(Φ_A - δ_A)` yields
  `+6 T₁ R₀^A (R₁^B)^2 cos 4(Φ_A - δ_A)` (`exactCondM3_4`) rather than the printed
  `+6 T₁ R₀^A (R₁^B)^2 cos 4(Φ_A + δ_A)` (`paperCondM3_4`). Both expressions coincide whenever
  `sin 4Φ_A = 0` or `sin 4δ_A = 0` (`exactCondM3_4_eq_paperCondM3_4_of_sin_eq_zero`), so Section 5
  orthotropic cases are unaffected; for general anisotropic laminates with all six `R > 0`,
  `exists_laminate_paperCondM3_pos_not_minorM3_pos` and `exists_laminate_posDef_not_paperCondM3`
  exhibit genuine laminates disproving sufficiency and necessity of `paperCondM3`.
-/

public section

namespace Papers.arxiv_2309_17312

open Elasticity Matrix Real

/-! ### 1. Trigonometric Harmonic Bound Helper and Condition on `M2` (`Eqs. (15)–(20)`) -/

/-- Exact uniform upper-bound criterion for a first-order trigonometric polynomial
`a cos x + b sin x < c` over `ℝ`. -/
theorem forall_cos_sin_lt_iff (c a b : ℝ) :
    (∀ x : ℝ, a * Real.cos x + b * Real.sin x < c) ↔ 0 < c ∧ a ^ 2 + b ^ 2 < c ^ 2 := by
  constructor
  · intro h
    have h0 : a < c := by simpa using h 0
    have hpi : -a < c := by simpa using h Real.pi
    have hc : 0 < c := by linarith
    refine ⟨hc, ?_⟩
    let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hzero : R = 0
    · nlinarith [hc, hR2, hzero]
    · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
      have hsq : (a / R) ^ 2 + (b / R) ^ 2 = 1 := by
        field_simp [hRpos.ne']
        linarith [hR2]
      have ha_le : -1 ≤ a / R ∧ a / R ≤ 1 := by
        have hle1 : (a / R) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b / R), hsq]
        exact ⟨by nlinarith, by nlinarith⟩
      let x₀ : ℝ := if 0 ≤ b / R then Real.arccos (a / R) else -Real.arccos (a / R)
      have hcos : Real.cos x₀ = a / R := by
        dsimp [x₀]
        split_ifs
        · exact Real.cos_arccos ha_le.1 ha_le.2
        · rw [Real.cos_neg, Real.cos_arccos ha_le.1 ha_le.2]
      have hsin : Real.sin x₀ = b / R := by
        have hsin_abs : Real.sin (Real.arccos (a / R)) = |b / R| := by
          rw [Real.sin_arccos, show 1 - (a / R) ^ 2 = (b / R) ^ 2 by linarith [hsq],
            Real.sqrt_sq_eq_abs]
        dsimp [x₀]
        split_ifs with hb
        · rw [hsin_abs, abs_of_nonneg hb]
        · push Not at hb
          rw [Real.sin_neg, hsin_abs, abs_of_neg hb, neg_neg]
      have hx₀ : a * Real.cos x₀ + b * Real.sin x₀ = R := by
        rw [hcos, hsin]
        field_simp [hRpos.ne']
        linarith [hR2]
      have hRlt : R < c := by linarith [h x₀, hx₀]
      nlinarith [hR, hRlt, hR2]
  · rintro ⟨hc, hab⟩ x
    have hcs : (a * Real.cos x + b * Real.sin x) ^ 2 +
        (a * Real.sin x - b * Real.cos x) ^ 2 = a ^ 2 + b ^ 2 := by
      calc (a * Real.cos x + b * Real.sin x) ^ 2 + (a * Real.sin x - b * Real.cos x) ^ 2
          = (a ^ 2 + b ^ 2) * (Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
        _ = a ^ 2 + b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hsq_lt : (a * Real.cos x + b * Real.sin x) ^ 2 < c ^ 2 := by
      nlinarith [sq_nonneg (a * Real.sin x - b * Real.cos x), hcs, hab]
    nlinarith [hc, hsq_lt]

private lemma forall_four_mul_sub_iff (P : ℝ → Prop) (φ : ℝ) :
    (∀ fe : ℝ, P (4 * (φ - fe))) ↔ ∀ x : ℝ, P x :=
  ⟨fun h x ↦ by
    have hx := h (φ - x / 4)
    rwa [show 4 * (φ - (φ - x / 4)) = x by ring] at hx,
   fun h fe ↦ h (4 * (φ - fe))⟩

private lemma two_mul_cos_two_mul_sq (y : ℝ) :
    2 * Real.cos (2 * y) ^ 2 = 1 + Real.cos (4 * y) := by
  have h1 := Real.cos_two_mul' (2 * y)
  have h2 := Real.cos_sq_add_sin_sq (2 * y)
  rw [show 4 * y = 2 * (2 * y) by ring]
  linarith

/-- Frame-independent polar positivity condition on the second leading principal minor for the
extension stiffness tensor. -/
def condM2 (L : IdenticalLayerLaminate) : Prop :=
  0 < L.T₀ - L.R₀A ∧
    0 < L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
      2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))

theorem condM2_def (L : IdenticalLayerLaminate) :
    condM2 L =
      (0 < L.T₀ - L.R₀A ∧
        0 < L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
          2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) := by rfl

@[simp, grind =]
theorem condM2_iff {L : IdenticalLayerLaminate} :
    condM2 L ↔
      0 < L.T₀ - L.R₀A ∧
        0 < L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
          2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) := Iff.rfl

/-- Equivalence between uniform positivity of `minorM2` and the three polar inequalities on `A`
when `0 < L.T₁`. -/
theorem forall_minorM2_pos_iff_three (L : IdenticalLayerLaminate) (hT₁ : 0 < L.T₁) :
    (∀ fe : ℝ, 0 < minorM2 L fe) ↔
      0 < L.T₀ - L.R₀A ∧
      0 < L.T₀ * L.T₁ - L.R₁A ^ 2 ∧
      0 < L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
        2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) := by
  let c : ℝ := L.T₀ * L.T₁ - L.R₁A ^ 2
  let a : ℝ := L.R₁A ^ 2 - L.T₁ * L.R₀A * Real.cos (4 * L.phiA)
  let b : ℝ := L.T₁ * L.R₀A * Real.sin (4 * L.phiA)
  have hrew : ∀ fe : ℝ, minorM2 L fe =
      4608 * (c - (a * Real.cos (4 * (L.Φ₁A - fe)) + b * Real.sin (4 * (L.Φ₁A - fe)))) := by
    intro fe
    have hφ : 4 * (L.Φ₀A - fe) = 4 * L.phiA + 4 * (L.Φ₁A - fe) := by
      rw [IdenticalLayerLaminate.phiA_def, polarAngleShift_def]; ring
    have hc2 : 2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2 =
        L.R₁A ^ 2 * (1 + Real.cos (4 * (L.Φ₁A - fe))) := by
      linear_combination L.R₁A ^ 2 * two_mul_cos_two_mul_sq (L.Φ₁A - fe)
    rw [minorM2_def, hφ, Real.cos_add, hc2]
    dsimp [c, a, b]
    ring
  have hsq : c ^ 2 - (a ^ 2 + b ^ 2) =
      L.T₁ * (L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
        2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) := by
    dsimp [c, a, b]
    have hcs := Real.cos_sq_add_sin_sq (4 * L.phiA)
    linear_combination -L.T₁ ^ 2 * L.R₀A ^ 2 * hcs
  have hmain : (∀ fe : ℝ, 0 < minorM2 L fe) ↔
      0 < c ∧ a ^ 2 + b ^ 2 < c ^ 2 := by
    calc (∀ fe : ℝ, 0 < minorM2 L fe)
        ↔ ∀ fe : ℝ, a * Real.cos (4 * (L.Φ₁A - fe)) + b * Real.sin (4 * (L.Φ₁A - fe)) < c := by
          refine forall_congr' fun fe ↦ ?_
          rw [hrew fe]
          constructor <;> intro h <;> linarith
      _ ↔ ∀ x : ℝ, a * Real.cos x + b * Real.sin x < c :=
          forall_four_mul_sub_iff
            (fun x ↦ a * Real.cos x + b * Real.sin x < c) L.Φ₁A
      _ ↔ 0 < c ∧ a ^ 2 + b ^ 2 < c ^ 2 := forall_cos_sin_lt_iff c a b
  constructor
  · intro hpos
    have hpi : 0 < minorM2 L (L.Φ₀A - Real.pi / 4) := hpos (L.Φ₀A - Real.pi / 4)
    rw [minorM2_def, show 4 * (L.Φ₀A - (L.Φ₀A - Real.pi / 4)) = Real.pi by ring,
      Real.cos_pi] at hpi
    have hnonneg : 0 ≤ 2 * L.R₁A ^ 2 *
        Real.cos (2 * (L.Φ₁A - (L.Φ₀A - Real.pi / 4))) ^ 2 := by positivity
    have hT₁_sub : 0 < L.T₁ * (L.T₀ - L.R₀A) := by linarith
    have h1 : 0 < L.T₀ - L.R₀A := pos_of_mul_pos_right hT₁_sub hT₁.le
    rcases hmain.mp hpos with ⟨hc, hab⟩
    have h3 : 0 < L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
        2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) := by
      have hmul : 0 < L.T₁ * (L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
          2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) := by linarith [hab, hsq]
      exact pos_of_mul_pos_right hmul hT₁.le
    exact ⟨h1, hc, h3⟩
  · rintro ⟨_, hc, h3⟩
    refine hmain.mpr ⟨hc, ?_⟩
    have hmul : 0 < L.T₁ * (L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
        2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) := mul_pos hT₁ h3
    linarith [hmul, hsq]

/-- Redundancy of the second `M2` inequality: when `0 ≤ L.R₀A`, `condM2 L` implies
`0 < L.T₀ * L.T₁ - L.R₁A ^ 2`. -/
theorem condM2_imp_T₀T₁_sub_R₁A_sq_pos (L : IdenticalLayerLaminate)
    (hR₀A : 0 ≤ L.R₀A) (hM2 : condM2 L) :
    0 < L.T₀ * L.T₁ - L.R₁A ^ 2 := by
  rcases condM2_iff.mp hM2 with ⟨h1, h3⟩
  have hT₀ : 0 < L.T₀ := by linarith
  have hsum : 0 < L.T₀ + L.R₀A := by linarith
  have hdiff_sq : 0 < L.T₀ ^ 2 - L.R₀A ^ 2 := by
    have : L.T₀ ^ 2 - L.R₀A ^ 2 = (L.T₀ - L.R₀A) * (L.T₀ + L.R₀A) := by ring
    rw [this]; exact mul_pos h1 hsum
  have hid : (L.T₀ ^ 2 - L.R₀A ^ 2) * (L.T₀ * L.T₁ - L.R₁A ^ 2) =
      L.T₀ * (L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
        2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) +
      L.R₁A ^ 2 * ((L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) ^ 2 +
        L.R₀A ^ 2 * Real.sin (4 * L.phiA) ^ 2) := by
    have hcs := Real.cos_sq_add_sin_sq (4 * L.phiA)
    linear_combination -L.R₁A ^ 2 * L.R₀A ^ 2 * hcs
  have hnn : 0 ≤ L.R₁A ^ 2 * ((L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) ^ 2 +
      L.R₀A ^ 2 * Real.sin (4 * L.phiA) ^ 2) := by positivity
  have hmul_pos : 0 < (L.T₀ ^ 2 - L.R₀A ^ 2) * (L.T₀ * L.T₁ - L.R₁A ^ 2) := by
    linarith [mul_pos hT₀ h3, hnn, hid]
  exact pos_of_mul_pos_right hmul_pos hdiff_sq.le

/-- Uniform positivity of `minorM2` is equivalent to the two reduced invariant bounds `condM2 L`. -/
theorem forall_minorM2_pos_iff (L : IdenticalLayerLaminate)
    (hT₁ : 0 < L.T₁) (hR₀A : 0 ≤ L.R₀A) :
    (∀ fe : ℝ, 0 < minorM2 L fe) ↔ condM2 L := by
  rw [forall_minorM2_pos_iff_three L hT₁, condM2_iff]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, condM2_imp_T₀T₁_sub_R₁A_sq_pos L hR₀A ⟨h1, h3⟩, h3⟩

/-- Frame-independent polar positivity condition on the bending stiffness tensor `D`, obtained by
swapping `A` and `D` in `condM2`. -/
def condM2D (L : IdenticalLayerLaminate) : Prop :=
  condM2 L.swapAD

theorem condM2D_def (L : IdenticalLayerLaminate) :
    condM2D L = condM2 L.swapAD := by rfl

@[simp, grind =]
theorem condM2D_iff {L : IdenticalLayerLaminate} :
    condM2D L ↔
      0 < L.T₀ - L.R₀D ∧
        0 < L.T₁ * (L.T₀ ^ 2 - L.R₀D ^ 2) -
          2 * L.R₁D ^ 2 * (L.T₀ - L.R₀D * Real.cos (4 * L.phiD)) := by
  rw [condM2D_def, condM2_iff]
  simp only [IdenticalLayerLaminate.swapAD_T₀, IdenticalLayerLaminate.swapAD_T₁,
    IdenticalLayerLaminate.swapAD_R₀A, IdenticalLayerLaminate.swapAD_R₁A,
    IdenticalLayerLaminate.swapAD_phiA]

/-- Uniform positive definiteness of `[M]` implies uniform positivity of the swapped second minor
for the bending stiffness tensor `D`. -/
theorem forall_posDef_imp_minorM2_swapAD_pos (L : IdenticalLayerLaminate) (hh : 0 < L.h)
    (hPD : ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) :
    ∀ fk : ℝ, 0 < minorM2 L.swapAD fk := by
  have hswap := (posDef_couplingMatrix_swapAD_iff L hh).mpr hPD
  intro fk
  exact ((posDef_couplingMatrix_iff_minors_pos L.swapAD fk 0).mp (hswap 0 fk)).2.1

/-- Uniform positive definiteness of `[M]` implies the dual `M2` bounds `condM2D L` on `D`. -/
theorem forall_posDef_imp_condM2D (L : IdenticalLayerLaminate)
    (hh : 0 < L.h) (hR₀D : 0 ≤ L.R₀D)
    (hPD : ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) :
    condM2D L := by
  have hM1 : 0 < minorM1 L := ((posDef_couplingMatrix_iff_minors_pos L 0 0).mp (hPD 0 0)).1
  rw [minorM1_def] at hM1
  have hT₁ : 0 < L.swapAD.T₁ := by
    rw [IdenticalLayerLaminate.swapAD_T₁]; linarith
  have hR₀A_sw : 0 ≤ L.swapAD.R₀A := by
    rw [IdenticalLayerLaminate.swapAD_R₀A]; exact hR₀D
  rw [condM2D_def]
  exact (forall_minorM2_pos_iff L.swapAD hT₁ hR₀A_sw).mp
    (forall_posDef_imp_minorM2_swapAD_pos L hh hPD)

/-! ### 2. Condition on `M3` (`Eqs. (21)–(33)`) and Compiled Source Erratum 1 -/

/-- Exact fourth-degree frame-independent polynomial governing positivity of `minorM3`, with the
`cos 4(Φ_A - δ_A)` interaction term between `A` and `B`. -/
noncomputable def exactCondM3_4 (L : IdenticalLayerLaminate) : ℝ :=
  L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀A ^ 2) +
    6 * L.T₁ * L.R₀A * L.R₁B ^ 2 * Real.cos (4 * (L.phiA - L.deltaA)) -
    2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
    6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA))

theorem exactCondM3_4_def (L : IdenticalLayerLaminate) :
    exactCondM3_4 L =
      L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀A ^ 2) +
        6 * L.T₁ * L.R₀A * L.R₁B ^ 2 * Real.cos (4 * (L.phiA - L.deltaA)) -
        2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
        6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) := by rfl

/-- Exact frame-independent polar positivity condition on the third leading principal minor `M3`. -/
def condM3 (L : IdenticalLayerLaminate) : Prop :=
  0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < exactCondM3_4 L

theorem condM3_def (L : IdenticalLayerLaminate) :
    condM3 L = (0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < exactCondM3_4 L) := by rfl

@[simp, grind =]
theorem condM3_iff {L : IdenticalLayerLaminate} :
    condM3 L ↔ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < exactCondM3_4 L := Iff.rfl

/-- Algebraic difference-of-squares decomposition of `exactCondM3_4`. -/
theorem exactCondM3_4_eq_diff_sq (L : IdenticalLayerLaminate) :
    exactCondM3_4 L =
      (L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2) ^ 2 -
        ((L.T₁ * L.R₀A * Real.sin (4 * L.phiA) - 3 * L.R₁B ^ 2 * Real.sin (4 * L.deltaA)) ^ 2 +
          (L.T₁ * L.R₀A * Real.cos (4 * L.phiA) -
            3 * L.R₁B ^ 2 * Real.cos (4 * L.deltaA) - L.R₁A ^ 2) ^ 2) := by
  rw [exactCondM3_4_def,
    show 4 * (L.phiA - L.deltaA) = 4 * L.phiA - 4 * L.deltaA by ring, Real.cos_sub]
  have hcsA := Real.cos_sq_add_sin_sq (4 * L.phiA)
  have hcsD := Real.cos_sq_add_sin_sq (4 * L.deltaA)
  linear_combination L.T₁ ^ 2 * L.R₀A ^ 2 * hcsA + 9 * L.R₁B ^ 4 * hcsD

/-- Uniform positivity of `minorM3` across all extension principal directions is equivalent to
`condM3 L` whenever `0 < L.T₁` and `0 < L.h`. -/
theorem forall_minorM3_pos_iff (L : IdenticalLayerLaminate)
    (hT₁ : 0 < L.T₁) (hh : 0 < L.h) :
    (∀ fe : ℝ, 0 < minorM3 L fe) ↔ condM3 L := by
  let c : ℝ := L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2
  let a : ℝ := -(L.T₁ * L.R₀A * Real.cos (4 * L.phiA) -
    3 * L.R₁B ^ 2 * Real.cos (4 * L.deltaA) - L.R₁A ^ 2)
  let b : ℝ := L.T₁ * L.R₀A * Real.sin (4 * L.phiA) - 3 * L.R₁B ^ 2 * Real.sin (4 * L.deltaA)
  have hfac : 0 < 36864 * L.h ^ 2 * L.T₁ := by positivity
  have hrew : ∀ fe : ℝ, minorM3 L fe =
      36864 * L.h ^ 2 * L.T₁ *
        (c - (a * Real.cos (4 * (L.Φ₁A - fe)) + b * Real.sin (4 * (L.Φ₁A - fe)))) := by
    intro fe
    have hφA : 4 * (L.Φ₀A - fe) = 4 * L.phiA + 4 * (L.Φ₁A - fe) := by
      rw [IdenticalLayerLaminate.phiA_def, polarAngleShift_def]; ring
    have hδA : L.Φ₁B - fe = L.deltaA + (L.Φ₁A - fe) := by
      rw [IdenticalLayerLaminate.deltaA_def]; ring
    have hc2A : 2 * L.R₁A ^ 2 * Real.cos (2 * (L.Φ₁A - fe)) ^ 2 =
        L.R₁A ^ 2 * (1 + Real.cos (4 * (L.Φ₁A - fe))) := by
      linear_combination L.R₁A ^ 2 * two_mul_cos_two_mul_sq (L.Φ₁A - fe)
    have hc2B : 6 * L.R₁B ^ 2 * Real.cos (2 * (L.Φ₁B - fe)) ^ 2 =
        3 * L.R₁B ^ 2 *
          (1 + Real.cos (4 * L.deltaA + 4 * (L.Φ₁A - fe))) := by
      rw [hδA, show 4 * L.deltaA + 4 * (L.Φ₁A - fe) = 4 * (L.deltaA + (L.Φ₁A - fe)) by ring]
      linear_combination 3 * L.R₁B ^ 2 * two_mul_cos_two_mul_sq (L.deltaA + (L.Φ₁A - fe))
    rw [minorM3_def, hφA, hc2A, hc2B, Real.cos_add, Real.cos_add]
    dsimp [c, a, b]
    ring
  calc (∀ fe : ℝ, 0 < minorM3 L fe)
      ↔ ∀ fe : ℝ, a * Real.cos (4 * (L.Φ₁A - fe)) + b * Real.sin (4 * (L.Φ₁A - fe)) < c := by
        refine forall_congr' fun fe ↦ ?_
        rw [hrew fe]
        constructor
        · intro h
          have hsub : 0 < c - (a * Real.cos (4 * (L.Φ₁A - fe)) +
              b * Real.sin (4 * (L.Φ₁A - fe))) := pos_of_mul_pos_right h hfac.le
          linarith
        · intro h
          exact mul_pos hfac (by linarith)
    _ ↔ ∀ x : ℝ, a * Real.cos x + b * Real.sin x < c :=
        forall_four_mul_sub_iff (fun x ↦ a * Real.cos x + b * Real.sin x < c) L.Φ₁A
    _ ↔ 0 < c ∧ a ^ 2 + b ^ 2 < c ^ 2 := forall_cos_sin_lt_iff c a b
    _ ↔ condM3 L := by
        rw [condM3_iff, exactCondM3_4_eq_diff_sq]
        dsimp [c, a, b]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith

/-- Dual `M3` positivity condition on `(D, B)`, obtained by swapping `A` and `D` in `condM3`. -/
def condM3D (L : IdenticalLayerLaminate) : Prop :=
  condM3 L.swapAD

theorem condM3D_def (L : IdenticalLayerLaminate) :
    condM3D L = condM3 L.swapAD := by rfl

@[simp, grind =]
theorem condM3D_iff {L : IdenticalLayerLaminate} :
    condM3D L ↔
      0 < L.T₀ * L.T₁ - L.R₁D ^ 2 - 3 * L.R₁B ^ 2 ∧
      0 < L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀D ^ 2) +
        6 * L.T₁ * L.R₀D * L.R₁B ^ 2 * Real.cos (4 * (L.phiD - L.deltaD)) -
        2 * L.R₁D ^ 2 * (L.T₁ * (L.T₀ - L.R₀D * Real.cos (4 * L.phiD)) - 3 * L.R₁B ^ 2) -
        6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁D ^ 2 * Real.cos (4 * L.deltaD)) := by
  rw [condM3D_def, condM3_iff, exactCondM3_4_def]
  simp only [IdenticalLayerLaminate.swapAD_T₀, IdenticalLayerLaminate.swapAD_T₁,
    IdenticalLayerLaminate.swapAD_R₀A, IdenticalLayerLaminate.swapAD_R₁A,
    IdenticalLayerLaminate.swapAD_R₁B, IdenticalLayerLaminate.swapAD_phiA,
    IdenticalLayerLaminate.swapAD_deltaA]

/-- Uniform positive definiteness of `[M]` implies the dual `(D, B)` condition `condM3D L`. -/
theorem forall_posDef_imp_condM3D (L : IdenticalLayerLaminate) (hh : 0 < L.h)
    (hPD : ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) :
    condM3D L := by
  have hM1 : 0 < minorM1 L := ((posDef_couplingMatrix_iff_minors_pos L 0 0).mp (hPD 0 0)).1
  rw [minorM1_def] at hM1
  have hT₁ : 0 < L.swapAD.T₁ := by rw [IdenticalLayerLaminate.swapAD_T₁]; linarith
  have hh_sw : 0 < L.swapAD.h := by rw [IdenticalLayerLaminate.swapAD_h]; exact hh
  have hswap := (posDef_couplingMatrix_swapAD_iff L hh).mpr hPD
  rw [condM3D_def]
  refine (forall_minorM3_pos_iff L.swapAD hT₁ hh_sw).mp fun fk ↦ ?_
  exact ((posDef_couplingMatrix_iff_minors_pos L.swapAD fk 0).mp (hswap 0 fk)).2.2.1

/-- Verbatim printed fourth-degree `M3` expression with `cos 4(Φ_A + δ_A)` in place of
`cos 4(Φ_A - δ_A)`. -/
noncomputable def paperCondM3_4 (L : IdenticalLayerLaminate) : ℝ :=
  L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀A ^ 2) +
    6 * L.T₁ * L.R₀A * L.R₁B ^ 2 * Real.cos (4 * (L.phiA + L.deltaA)) -
    2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
    6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA))

theorem paperCondM3_4_def (L : IdenticalLayerLaminate) :
    paperCondM3_4 L =
      L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀A ^ 2) +
        6 * L.T₁ * L.R₀A * L.R₁B ^ 2 * Real.cos (4 * (L.phiA + L.deltaA)) -
        2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
        6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) := by rfl

/-- Verbatim printed `M3` condition pairing `0 < T₀ T₁ - (R₁^A)^2 - 3 (R₁^B)^2` with
`0 < paperCondM3_4 L`. -/
def paperCondM3 (L : IdenticalLayerLaminate) : Prop :=
  0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < paperCondM3_4 L

theorem paperCondM3_def (L : IdenticalLayerLaminate) :
    paperCondM3 L = (0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < paperCondM3_4 L) := by rfl

@[simp, grind =]
theorem paperCondM3_iff {L : IdenticalLayerLaminate} :
    paperCondM3 L ↔ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧ 0 < paperCondM3_4 L := Iff.rfl

/-- Exact agreement between `exactCondM3_4` and `paperCondM3_4` whenever `sin(4 Φ_A) = 0` or
`sin(4 δ_A) = 0`, covering all aligned orthotropic laminates. -/
theorem exactCondM3_4_eq_paperCondM3_4_of_sin_eq_zero (L : IdenticalLayerLaminate)
    (h : Real.sin (4 * L.phiA) = 0 ∨ Real.sin (4 * L.deltaA) = 0) :
    exactCondM3_4 L = paperCondM3_4 L := by
  have hmul : Real.sin (4 * L.phiA) * Real.sin (4 * L.deltaA) = 0 := by
    rcases h with hA | hD
    · simp [hA]
    · simp [hD]
  have hcos : Real.cos (4 * (L.phiA - L.deltaA)) = Real.cos (4 * (L.phiA + L.deltaA)) := by
    rw [show 4 * (L.phiA - L.deltaA) = 4 * L.phiA - 4 * L.deltaA by ring,
      show 4 * (L.phiA + L.deltaA) = 4 * L.phiA + 4 * L.deltaA by ring,
      Real.cos_sub, Real.cos_add]
    linarith
  rw [exactCondM3_4_def, paperCondM3_4_def, hcos]

/-- Counterexample to sufficiency of `paperCondM3`: a completely anisotropic coupled laminate with
all six anisotropic polar moduli strictly positive (`0 < R₀^A, R₁^A, R₀^B, R₁^B, R₀^D, R₁^D`)
satisfying physical modulus bounds, `condM2`, `condM2D`, and `paperCondM3`
(`paperCondM3_4 L = 7 / 2 > 0`) for which `minorM3 L 0 = -387072 < 0`, so `[M]` fails to be
positive definite. -/
theorem exists_laminate_paperCondM3_pos_not_minorM3_pos :
    ∃ L : IdenticalLayerLaminate,
      0 < L.R₀A ∧ 0 < L.R₁A ∧ 0 < L.R₀B ∧ 0 < L.R₁B ∧ 0 < L.R₀D ∧ 0 < L.R₁D ∧
      L.HasNonnegAnisoModuli ∧ condM2 L ∧ condM2D L ∧
      paperCondM3 L ∧ paperCondM3_4 L = 7 / 2 ∧
      minorM3 L 0 = -387072 ∧
      ¬ (∀ fe : ℝ, 0 < minorM3 L fe) ∧
      ¬ (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 1, h := 1
      R₀A := 6, R₁A := 1, Φ₀A := Real.pi / 4, Φ₁A := Real.pi / 8
      R₀D := 1, R₁D := 1, Φ₀D := 0, Φ₁D := 0
      R₀B := 1, R₁B := 3 / 2, Φ₀B := 0, Φ₁B := 0 }
  have hc4_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    have h1 := two_mul_cos_two_mul_sq (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
      show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1
    linarith
  have hm3_0 : minorM3 L 0 = -387072 := by
    rw [minorM3_def]
    dsimp [L]
    rw [show 4 * (Real.pi / 4 - 0) = Real.pi by ring, Real.cos_pi,
      show 2 * (Real.pi / 8 - 0) = Real.pi / 4 by ring, hc4_sq,
      show 2 * (0 - (0 : ℝ)) = 0 by ring, Real.cos_zero]
    norm_num
  have hp4 : paperCondM3_4 L = 7 / 2 := by
    rw [paperCondM3_4_def, IdenticalLayerLaminate.phiA_def, polarAngleShift_def,
      IdenticalLayerLaminate.deltaA_def]
    dsimp [L]
    rw [show 4 * (Real.pi / 4 - Real.pi / 8 + (0 - Real.pi / 8)) = 0 by ring, Real.cos_zero,
      show 4 * (Real.pi / 4 - Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      show 4 * (0 - Real.pi / 8) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  refine ⟨L, by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num,
    by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num,
    ?_, ?_, ?_, ?_, hp4, hm3_0, ?_, ?_⟩
  · rw [IdenticalLayerLaminate.hasNonnegAnisoModuli_iff]
    dsimp [L]; norm_num
  · rw [condM2_iff, IdenticalLayerLaminate.phiA_def, polarAngleShift_def]
    dsimp [L]
    rw [show 4 * (Real.pi / 4 - Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  · rw [condM2D_iff, IdenticalLayerLaminate.phiD_def, polarAngleShift_def]
    dsimp [L]
    rw [show 4 * ((0 : ℝ) - 0) = 0 by ring, Real.cos_zero]
    norm_num
  · rw [paperCondM3_iff, hp4]
    dsimp [L]; norm_num
  · intro hall
    linarith [hall 0, hm3_0]
  · intro hPD
    linarith [((posDef_couplingMatrix_iff_minors_pos L 0 0).mp (hPD 0 0)).2.2.1, hm3_0]

/-- Counterexample to necessity of `paperCondM3`: a completely anisotropic coupled laminate with all
six anisotropic polar moduli strictly positive (`0 < R₀^A, R₁^A, R₀^B, R₁^B, R₀^D, R₁^D`)
satisfying physical modulus bounds and uniform positive definiteness of `[M]` (hence strict
strain-energy positivity on all nonzero symmetric pairs `(ε, κ)`) for which
`paperCondM3_4 L = -7470071 / 62500 < 0`. -/
theorem exists_laminate_posDef_not_paperCondM3 :
    ∃ L : IdenticalLayerLaminate,
      0 < L.R₀A ∧ 0 < L.R₁A ∧ 0 < L.R₀B ∧ 0 < L.R₁B ∧ 0 < L.R₀D ∧ 0 < L.R₁D ∧
      L.HasNonnegAnisoModuli ∧
      (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ∧
      (∀ ε κ : Matrix (Fin 2) (Fin 2) ℝ, ε.IsSymm → κ.IsSymm → (ε ≠ 0 ∨ κ ≠ 0) →
        0 < laminateEnergyDensity L ε κ) ∧
      paperCondM3_4 L = -7470071 / 62500 ∧
      ¬ paperCondM3 L := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 1, h := 1
      R₀A := 8, R₁A := 1 / 100, Φ₀A := 0, Φ₁A := -Real.pi / 8
      R₀D := 1 / 100, R₁D := 1 / 100, Φ₀D := 0, Φ₁D := 0
      R₀B := 1 / 100, R₁B := 6 / 5, Φ₀B := 0, Φ₁B := 0 }
  have habs_mul : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun {x y} hx hy ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hPD : ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
    intro fe fk
    rw [posDef_couplingMatrix_iff_minors_pos]
    have hc4 : Real.cos (4 * (0 - fe)) = 2 * Real.cos (2 * fe) ^ 2 - 1 := by
      rw [show 4 * (0 - fe) = -(4 * fe) by ring, Real.cos_neg]
      linarith [two_mul_cos_two_mul_sq fe]
    have hc2e : Real.cos (2 * (0 - fe)) = Real.cos (2 * fe) := by
      rw [show 2 * (0 - fe) = -(2 * fe) by ring, Real.cos_neg]
    have hc2k : Real.cos (2 * (0 - fk)) = Real.cos (2 * fk) := by
      rw [show 2 * (0 - fk) = -(2 * fk) by ring, Real.cos_neg]
    have hu : 0 ≤ Real.cos (2 * fe) ^ 2 := sq_nonneg _
    have hu1 : Real.cos (2 * fe) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hv1 : 0 ≤ 1 - Real.cos (2 * fk) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (2 * fk), sq_nonneg (Real.sin (2 * fk))]
    have hcA1 : Real.cos (2 * (-Real.pi / 8 - fe)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [minorM1_def]; dsimp [L]; norm_num
    · rw [minorM2_def]; dsimp [L]
      rw [hc4]; nlinarith [hu, hcA1]
    · rw [minorM3_def]; dsimp [L]
      rw [hc4, hc2e]; nlinarith [hu, hcA1]
    · rw [minorM4_def]
      have hfac4 : 0 < 147456 * L.h ^ 4 := by dsimp [L]; norm_num
      refine mul_pos hfac4 ?_
      rw [normM4_def]; dsimp [L]
      rw [hc4, hc2e, hc2k]
      let u := Real.cos (2 * fe) ^ 2
      let v := Real.cos (2 * fk) ^ 2
      let cA := Real.cos (2 * (-Real.pi / 8 - fe))
      let c4D := Real.cos (4 * (0 - fk))
      let c2B := Real.cos (2 * (2 * 0 - fe - fk))
      let E₀ := (1700 + 10800 * (1 - v) + 6256 * u + 39744 * u * (1 - v)) / 625
      have hE₀ : 68 / 25 ≤ E₀ := by
        dsimp [E₀]
        have huv : 0 ≤ u * (1 - v) := mul_nonneg hu hv1
        linarith
      have hc4Du : c4D * u ≤ 1 :=
        (abs_le.mp (habs_mul (Real.abs_cos_le_one _) (by rw [abs_of_nonneg hu]; exact hu1))).2
      have hp4 : cA * Real.cos (2 * fe) * Real.cos (2 * fk) * Real.cos (2 * fk) ≤ 1 :=
        (abs_le.mp (habs_mul (habs_mul (habs_mul (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)) (Real.abs_cos_le_one _)) (Real.abs_cos_le_one _))).2
      have hp3A : -1 ≤ c2B * (cA * Real.cos (2 * fk)) :=
        (abs_le.mp (habs_mul (Real.abs_cos_le_one _)
          (habs_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)))).1
      have hp3D : -1 ≤ c2B * (Real.cos (2 * fk) * Real.cos (2 * fe)) :=
        (abs_le.mp (habs_mul (Real.abs_cos_le_one _)
          (habs_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)))).1
      have hc2B1 : c2B ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hprod : -(929 / 5000) ≤
          (2 + 16 * u - (1 / 5000) * cA ^ 2) * (10 + (1 / 100) * c4D - (1 / 5000) * v) -
            (2 + 16 * u) * 10 := by
        have hA_lo : 0 ≤ 2 + 16 * u := by linarith
        have hA_hi : 2 + 16 * u ≤ 18 := by linarith
        have hc4D_lo : -1 ≤ c4D := Real.neg_one_le_cos _
        have hc4D_hi : c4D ≤ 1 := Real.cos_le_one _
        have hv0 : 0 ≤ v := sq_nonneg _
        have hv_hi : v ≤ 1 := Real.cos_sq_le_one _
        have hcA0 : 0 ≤ cA ^ 2 := sq_nonneg _
        have hcA_hi : cA ^ 2 ≤ 1 := hcA1
        nlinarith
      have hrew :
          (10 * 1 + 1 * 8 * (2 * Real.cos (2 * fe) ^ 2 - 1) -
              2 * (1 / 100) ^ 2 * Real.cos (2 * (-Real.pi / 8 - fe)) ^ 2) *
            (10 * 1 + 1 * (1 / 100) * Real.cos (4 * (0 - fk)) -
              2 * (1 / 100) ^ 2 * Real.cos (2 * fk) ^ 2) +
          36 * (6 / 5) ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
          6 * 10 * 1 * (6 / 5) ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
          3 * 1 ^ 2 * (1 / 100) ^ 2 * Real.cos (2 * (2 * 0 - fe - fk)) ^ 2 -
          24 * (1 / 100) * (6 / 5) ^ 2 * (1 / 100) * Real.cos (2 * (-Real.pi / 8 - fe)) *
            Real.cos (2 * fe) * Real.cos (2 * fk) * Real.cos (2 * fk) -
          6 * 1 * (6 / 5) ^ 2 *
            (8 * (2 * Real.cos (2 * fe) ^ 2 - 1) * Real.cos (2 * fk) ^ 2 +
              (1 / 100) * Real.cos (4 * (0 - fk)) * Real.cos (2 * fe) ^ 2) +
          12 * 1 * (1 / 100) * (6 / 5) * Real.cos (2 * (2 * 0 - fe - fk)) *
            ((1 / 100) * Real.cos (2 * (-Real.pi / 8 - fe)) * Real.cos (2 * fk) +
              (1 / 100) * Real.cos (2 * fk) * Real.cos (2 * fe)) =
          E₀ + ((2 + 16 * u - (1 / 5000) * cA ^ 2) * (10 + (1 / 100) * c4D - (1 / 5000) * v) -
            (2 + 16 * u) * 10) -
          (3 / 10000) * c2B ^ 2 -
          (216 / 62500) * (cA * Real.cos (2 * fe) * Real.cos (2 * fk) * Real.cos (2 * fk)) -
          (54 / 625) * (c4D * u) +
          (18 / 12500) * (c2B * (cA * Real.cos (2 * fk))) +
          (18 / 12500) * (c2B * (Real.cos (2 * fk) * Real.cos (2 * fe))) := by
        dsimp [E₀, u, v, cA, c4D, c2B]; ring
      rw [hrew]
      linarith
  have hp4_val : paperCondM3_4 L = -7470071 / 62500 := by
    rw [paperCondM3_4_def, IdenticalLayerLaminate.phiA_def, polarAngleShift_def,
      IdenticalLayerLaminate.deltaA_def]
    dsimp [L]
    rw [show 4 * (0 - -Real.pi / 8 + (0 - -Real.pi / 8)) = Real.pi by ring, Real.cos_pi,
      show 4 * (0 - -Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  refine ⟨L, by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num,
    by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num,
    ?_, hPD, (energy_pos_iff_forall_posDef L (by dsimp [L]; norm_num)).mpr hPD, hp4_val, ?_⟩
  · rw [IdenticalLayerLaminate.hasNonnegAnisoModuli_iff]
    dsimp [L]; norm_num
  · rw [paperCondM3_iff, hp4_val]
    norm_num

/-! ### 3. Condition on `M4` (`Eq. (35)`), General System (`Eq. (36)`), and `B = 0` (`Eq. (37)`) -/

/-- Frame-rotation equivariance of `normM4`: shifting `(fe, fk)` by `-θ` evaluates `normM4` in the
frame rotated by `θ`. -/
theorem normM4_rotateFrame (L : IdenticalLayerLaminate) (θ fe fk : ℝ) :
    normM4 (L.rotateFrame θ) (fe - θ) (fk - θ) = normM4 L fe fk := by
  have h1 : ∀ a b : ℝ, a - θ - (b - θ) = a - b := fun a b ↦ by ring
  have h2 : ∀ a b c : ℝ, 2 * (a - θ) - (b - θ) - (c - θ) = 2 * a - b - c := fun a b c ↦ by ring
  rw [normM4_def, normM4_def]
  simp only [IdenticalLayerLaminate.rotateFrame_T₀, IdenticalLayerLaminate.rotateFrame_T₁,
    IdenticalLayerLaminate.rotateFrame_R₀A, IdenticalLayerLaminate.rotateFrame_R₁A,
    IdenticalLayerLaminate.rotateFrame_Φ₀A, IdenticalLayerLaminate.rotateFrame_Φ₁A,
    IdenticalLayerLaminate.rotateFrame_R₀D, IdenticalLayerLaminate.rotateFrame_R₁D,
    IdenticalLayerLaminate.rotateFrame_Φ₀D, IdenticalLayerLaminate.rotateFrame_Φ₁D,
    IdenticalLayerLaminate.rotateFrame_R₀B, IdenticalLayerLaminate.rotateFrame_R₁B,
    IdenticalLayerLaminate.rotateFrame_Φ₀B, IdenticalLayerLaminate.rotateFrame_Φ₁B, h1, h2]

/-- Explicit frame-independent expansion of `normM4` in the coupling reference frame `θ = Φ₁^B`,
expressed solely in terms of polar invariants and the shift angles `δ_A, δ_D`. -/
theorem normM4_shifted (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    normM4 (L.rotateFrame L.Φ₁B) fe fk =
      (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.phiA - L.deltaA - fe)) -
          2 * L.R₁A ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
        (L.T₀ * L.T₁ + L.T₁ * L.R₀D * Real.cos (4 * (L.phiD - L.deltaD - fk)) -
          2 * L.R₁D ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) +
      36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
      6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
      3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 -
      24 * L.R₁A * L.R₁B ^ 2 * L.R₁D * Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fe) *
        Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fk) -
      6 * L.T₁ * L.R₁B ^ 2 *
        (L.R₀A * Real.cos (4 * (L.phiA - L.deltaA - fe)) * Real.cos (2 * fk) ^ 2 +
          L.R₀D * Real.cos (4 * (L.phiD - L.deltaD - fk)) * Real.cos (2 * fe) ^ 2) +
      12 * L.T₁ * L.R₀B * L.R₁B * Real.cos (2 * (2 * L.phiB - fe - fk)) *
        (L.R₁A * Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fk) +
          L.R₁D * Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fe)) := by
  rw [normM4_def]
  simp only [IdenticalLayerLaminate.rotateFrame_T₀, IdenticalLayerLaminate.rotateFrame_T₁,
    IdenticalLayerLaminate.rotateFrame_R₀A, IdenticalLayerLaminate.rotateFrame_R₁A,
    IdenticalLayerLaminate.rotateFrame_Φ₀A, IdenticalLayerLaminate.rotateFrame_Φ₁A,
    IdenticalLayerLaminate.rotateFrame_R₀D, IdenticalLayerLaminate.rotateFrame_R₁D,
    IdenticalLayerLaminate.rotateFrame_Φ₀D, IdenticalLayerLaminate.rotateFrame_Φ₁D,
    IdenticalLayerLaminate.rotateFrame_R₀B, IdenticalLayerLaminate.rotateFrame_R₁B,
    IdenticalLayerLaminate.rotateFrame_Φ₀B, IdenticalLayerLaminate.rotateFrame_Φ₁B]
  have h4A : 4 * (L.Φ₀A - L.Φ₁B - fe) = 4 * (L.phiA - L.deltaA - fe) := by
    rw [IdenticalLayerLaminate.phiA_def, polarAngleShift_def,
      IdenticalLayerLaminate.deltaA_def]; ring
  have h4D : 4 * (L.Φ₀D - L.Φ₁B - fk) = 4 * (L.phiD - L.deltaD - fk) := by
    rw [IdenticalLayerLaminate.phiD_def, polarAngleShift_def,
      IdenticalLayerLaminate.deltaD_def]; ring
  have h2A : Real.cos (2 * (L.Φ₁A - L.Φ₁B - fe)) = Real.cos (2 * (L.deltaA + fe)) := by
    rw [IdenticalLayerLaminate.deltaA_def,
      show 2 * (L.Φ₁A - L.Φ₁B - fe) = -(2 * (L.Φ₁B - L.Φ₁A + fe)) by ring, Real.cos_neg]
  have h2D : Real.cos (2 * (L.Φ₁D - L.Φ₁B - fk)) = Real.cos (2 * (L.deltaD + fk)) := by
    rw [IdenticalLayerLaminate.deltaD_def,
      show 2 * (L.Φ₁D - L.Φ₁B - fk) = -(2 * (L.Φ₁B - L.Φ₁D + fk)) by ring, Real.cos_neg]
  have h2Be : Real.cos (2 * (L.Φ₁B - L.Φ₁B - fe)) = Real.cos (2 * fe) := by
    rw [show 2 * (L.Φ₁B - L.Φ₁B - fe) = -(2 * fe) by ring, Real.cos_neg]
  have h2Bk : Real.cos (2 * (L.Φ₁B - L.Φ₁B - fk)) = Real.cos (2 * fk) := by
    rw [show 2 * (L.Φ₁B - L.Φ₁B - fk) = -(2 * fk) by ring, Real.cos_neg]
  have h2B0 : 2 * (2 * (L.Φ₀B - L.Φ₁B) - fe - fk) = 2 * (2 * L.phiB - fe - fk) := by
    rw [IdenticalLayerLaminate.phiB_def, polarAngleShift_def]
  rw [h4A, h4D, h2A, h2D, h2Be, h2Bk, h2B0]

/-- Uniform positivity of `normM4` is invariant under shifting to the `θ = Φ₁^B` frame. -/
theorem forall_normM4_pos_iff_shifted (L : IdenticalLayerLaminate) :
    (∀ fe fk : ℝ, 0 < normM4 L fe fk) ↔
      ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk := by
  constructor
  · intro h fe fk
    have hrot := normM4_rotateFrame L L.Φ₁B (fe + L.Φ₁B) (fk + L.Φ₁B)
    rw [add_sub_cancel_right, add_sub_cancel_right] at hrot
    rw [hrot]
    exact h (fe + L.Φ₁B) (fk + L.Φ₁B)
  · intro h fe fk
    rw [← normM4_rotateFrame L L.Φ₁B fe fk]
    exact h (fe - L.Φ₁B) (fk - L.Φ₁B)

/-- Complete general polar inequality system characterizing positive definiteness of `[M]` for an
anisotropic coupled laminate. -/
def condGeneral (L : IdenticalLayerLaminate) : Prop :=
  L.HasNonnegAnisoModuli ∧ condM2 L ∧ condM3 L ∧
    ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk

theorem condGeneral_def (L : IdenticalLayerLaminate) :
    condGeneral L =
      (L.HasNonnegAnisoModuli ∧ condM2 L ∧ condM3 L ∧
        ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk) := by rfl

@[simp, grind =]
theorem condGeneral_iff {L : IdenticalLayerLaminate} :
    condGeneral L ↔
      L.HasNonnegAnisoModuli ∧ condM2 L ∧ condM3 L ∧
        ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk := Iff.rfl

/-- Under physical modulus nonnegativity `L.HasNonnegAnisoModuli`, uniform positive definiteness of
`[M(φ_ε, φ_κ)]` is equivalent to the general inequality system `condGeneral L`. -/
theorem forall_posDef_iff_condGeneral (L : IdenticalLayerLaminate)
    (hL : L.HasNonnegAnisoModuli) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condGeneral L := by
  rcases IdenticalLayerLaminate.hasNonnegAnisoModuli_iff.mp hL with
    ⟨_, hT₁, hh, hR₀A, _, _, _, _, _⟩
  have hfac4 : 0 < 147456 * L.h ^ 4 := by positivity
  rw [condGeneral_iff]
  constructor
  · intro hPD
    have hM2 : condM2 L := (forall_minorM2_pos_iff L hT₁ hR₀A).mp fun fe ↦
      ((posDef_couplingMatrix_iff_minors_pos L fe 0).mp (hPD fe 0)).2.1
    have hM3 : condM3 L := (forall_minorM3_pos_iff L hT₁ hh).mp fun fe ↦
      ((posDef_couplingMatrix_iff_minors_pos L fe 0).mp (hPD fe 0)).2.2.1
    have hM4 : ∀ fe fk : ℝ, 0 < normM4 L fe fk := fun fe fk ↦ by
      have hm4 := ((posDef_couplingMatrix_iff_minors_pos L fe fk).mp (hPD fe fk)).2.2.2
      rw [minorM4_def] at hm4
      exact pos_of_mul_pos_right hm4 hfac4.le
    exact ⟨hL, hM2, hM3, (forall_normM4_pos_iff_shifted L).mp hM4⟩
  · rintro ⟨_, hM2, hM3, hM4s⟩ fe fk
    rw [posDef_couplingMatrix_iff_minors_pos]
    refine ⟨?_, (forall_minorM2_pos_iff L hT₁ hR₀A).mpr hM2 fe,
      (forall_minorM3_pos_iff L hT₁ hh).mpr hM3 fe, ?_⟩
    · rw [minorM1_def]; positivity
    · rw [minorM4_def]
      exact mul_pos hfac4 ((forall_normM4_pos_iff_shifted L).mpr hM4s fe fk)

/-- Redundancy of the dual `D`-bounds `condM2D` and `condM3D` once `condGeneral L` holds. -/
theorem condGeneral_imp_condM2D_and_condM3D (L : IdenticalLayerLaminate)
    (hG : condGeneral L) :
    condM2D L ∧ condM3D L := by
  have hL : L.HasNonnegAnisoModuli := (condGeneral_iff.mp hG).1
  rcases IdenticalLayerLaminate.hasNonnegAnisoModuli_iff.mp hL with
    ⟨_, _, hh, _, _, _, _, hR₀D, _⟩
  have hPD := (forall_posDef_iff_condGeneral L hL).mpr hG
  exact ⟨forall_posDef_imp_condM2D L hh hR₀D hPD, forall_posDef_imp_condM3D L hh hPD⟩

/-- When `R₁^B = 0`, `minorM3` factors as `8 h^2 T₁` times `minorM2`. -/
theorem minorM3_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (hR₁B : L.R₁B = 0) (fe : ℝ) :
    minorM3 L fe = 8 * L.h ^ 2 * L.T₁ * minorM2 L fe := by
  rw [minorM3_def, minorM2_def, hR₁B]
  ring

/-- When `R₀^B = 0` and `R₁^B = 0`, `normM4` factors into the product of the `A` and `D` second
principal minors. -/
theorem normM4_of_B_zero (L : IdenticalLayerLaminate)
    (hR₀B : L.R₀B = 0) (hR₁B : L.R₁B = 0) (fe fk : ℝ) :
    4608 ^ 2 * normM4 L fe fk = minorM2 L fe * minorM2 L.swapAD fk := by
  rw [normM4_def, minorM2_def, minorM2_def, hR₀B, hR₁B]
  simp only [IdenticalLayerLaminate.swapAD_T₀, IdenticalLayerLaminate.swapAD_T₁,
    IdenticalLayerLaminate.swapAD_R₀A, IdenticalLayerLaminate.swapAD_R₁A,
    IdenticalLayerLaminate.swapAD_Φ₀A, IdenticalLayerLaminate.swapAD_Φ₁A]
  ring

/-- Decoupled polar inequality system for uncoupled laminates (`B = 0`), separating into
independent positivity bounds on `A` and `D`. -/
def condGeneralDecoupled (L : IdenticalLayerLaminate) : Prop :=
  0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ condM2 L ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ condM2D L

theorem condGeneralDecoupled_def (L : IdenticalLayerLaminate) :
    condGeneralDecoupled L =
      (0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ condM2 L ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ condM2D L) := by rfl

@[simp, grind =]
theorem condGeneralDecoupled_iff {L : IdenticalLayerLaminate} :
    condGeneralDecoupled L ↔
      0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ condM2 L ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ condM2D L := Iff.rfl

/-- Decoupling reduction when `R₀^B = 0` and `R₁^B = 0`: uniform positive definiteness of `[M]`
reduces to the separate `A` and `D` bounds `condGeneralDecoupled L`. -/
theorem forall_posDef_iff_condGeneralDecoupled_of_B_zero (L : IdenticalLayerLaminate)
    (hL : L.HasNonnegAnisoModuli) (hR₀B : L.R₀B = 0) (hR₁B : L.R₁B = 0) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condGeneralDecoupled L := by
  rcases IdenticalLayerLaminate.hasNonnegAnisoModuli_iff.mp hL with
    ⟨_, hT₁, hh, hR₀A, hR₁A, _, _, hR₀D, hR₁D⟩
  rw [condGeneralDecoupled_iff]
  constructor
  · intro hPD
    have hG := (forall_posDef_iff_condGeneral L hL).mp hPD
    exact ⟨hR₀A, hR₁A, (condGeneral_iff.mp hG).2.1, hR₀D, hR₁D,
      forall_posDef_imp_condM2D L hh hR₀D hPD⟩
  · rintro ⟨_, _, hM2, _, _, hM2D⟩ fe fk
    have hm2A : ∀ x : ℝ, 0 < minorM2 L x :=
      (forall_minorM2_pos_iff L hT₁ hR₀A).mpr hM2
    have hT₁_sw : 0 < L.swapAD.T₁ := by rw [IdenticalLayerLaminate.swapAD_T₁]; exact hT₁
    have hR₀A_sw : 0 ≤ L.swapAD.R₀A := by rw [IdenticalLayerLaminate.swapAD_R₀A]; exact hR₀D
    have hm2D : ∀ y : ℝ, 0 < minorM2 L.swapAD y :=
      (forall_minorM2_pos_iff L.swapAD hT₁_sw hR₀A_sw).mpr (condM2D_def L ▸ hM2D)
    rw [posDef_couplingMatrix_iff_minors_pos]
    refine ⟨?_, hm2A fe, ?_, ?_⟩
    · rw [minorM1_def]; positivity
    · rw [minorM3_of_R₁B_eq_zero L hR₁B fe]
      exact mul_pos (by positivity) (hm2A fe)
    · rw [minorM4_def]
      have hprod : 0 < 4608 ^ 2 * normM4 L fe fk := by
        rw [normM4_of_B_zero L hR₀B hR₁B fe fk]
        exact mul_pos (hm2A fe) (hm2D fk)
      have hn4 : 0 < normM4 L fe fk := pos_of_mul_pos_right hprod (by positivity)
      exact mul_pos (by positivity) hn4

/-- Vanishing of the canonical fourth-order coupling tensor `L.tensorB 0 = 0` is equivalent to
`L.R₀B = 0 ∧ L.R₁B = 0`. -/
theorem tensorB_eq_zero_iff (L : IdenticalLayerLaminate) :
    L.tensorB 0 = 0 ↔ L.R₀B = 0 ∧ L.R₁B = 0 := by
  constructor
  · intro h0
    have h0000 := congrFun (congrFun (congrFun (congrFun h0 0) 0) 0) 0
    have h0001 := congrFun (congrFun (congrFun (congrFun h0 0) 0) 0) 1
    have h0011 := congrFun (congrFun (congrFun (congrFun h0 0) 0) 1) 1
    have h0111 := congrFun (congrFun (congrFun (congrFun h0 0) 1) 1) 1
    have h1111 := congrFun (congrFun (congrFun (congrFun h0 1) 1) 1) 1
    rw [IdenticalLayerLaminate.tensorB_def] at h0000 h0001 h0011 h0111 h1111
    simp only [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0111, polarFourthOrder_1111, sub_zero] at h0000 h0001 h0011 h0111 h1111
    change _ = (0 : ℝ) at h0000 h0001 h0011 h0111 h1111
    have hc4 : L.R₀B * Real.cos (4 * L.Φ₀B) = 0 := by linarith
    have hs4 : L.R₀B * Real.sin (4 * L.Φ₀B) = 0 := by linarith
    have hc2 : L.R₁B * Real.cos (2 * L.Φ₁B) = 0 := by linarith
    have hs2 : L.R₁B * Real.sin (2 * L.Φ₁B) = 0 := by linarith
    have hR0sq : L.R₀B ^ 2 = 0 := by
      nlinarith [Real.cos_sq_add_sin_sq (4 * L.Φ₀B),
        show L.R₀B ^ 2 * (Real.cos (4 * L.Φ₀B) ^ 2 + Real.sin (4 * L.Φ₀B) ^ 2) =
          (L.R₀B * Real.cos (4 * L.Φ₀B)) ^ 2 + (L.R₀B * Real.sin (4 * L.Φ₀B)) ^ 2 by ring]
    have hR1sq : L.R₁B ^ 2 = 0 := by
      nlinarith [Real.cos_sq_add_sin_sq (2 * L.Φ₁B),
        show L.R₁B ^ 2 * (Real.cos (2 * L.Φ₁B) ^ 2 + Real.sin (2 * L.Φ₁B) ^ 2) =
          (L.R₁B * Real.cos (2 * L.Φ₁B)) ^ 2 + (L.R₁B * Real.sin (2 * L.Φ₁B)) ^ 2 by ring]
    exact ⟨sq_eq_zero_iff.mp hR0sq, sq_eq_zero_iff.mp hR1sq⟩
  · rintro ⟨hR0, hR1⟩
    rw [IdenticalLayerLaminate.tensorB_def, hR0, hR1]
    have hzero : IsHookeTensor (0 : FourthOrderTensor (Fin 2)) := by
      rw [isHookeTensor_iff]
      exact ⟨hasMinorSymm_iff.mpr fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
        hasMajorSymm_iff.mpr fun _ _ _ _ ↦ rfl⟩
    refine eq_of_isHookeTensor_fin2 (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) hzero
      ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
        polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111]

/-- Canonical tensor-level decoupling reduction: when `L.tensorB 0 = 0`, uniform positive
definiteness of `[M]` is equivalent to `condGeneralDecoupled L`. -/
theorem forall_posDef_iff_condGeneralDecoupled_of_tensorB_eq_zero
    (L : IdenticalLayerLaminate) (hL : L.HasNonnegAnisoModuli) (hB : L.tensorB 0 = 0) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condGeneralDecoupled L := by
  rcases (tensorB_eq_zero_iff L).mp hB with ⟨hR0, hR1⟩
  exact forall_posDef_iff_condGeneralDecoupled_of_B_zero L hL hR0 hR1

/-- Intended-domain non-vacuity witness: a genuinely coupled, completely anisotropic laminate
with all six anisotropic polar moduli strictly positive satisfying `condGeneral L` and uniform
positive definiteness of `[M]`. -/
theorem exists_anisotropic_coupled_condGeneral_witness :
    ∃ L : IdenticalLayerLaminate,
      0 < L.R₀A ∧ 0 < L.R₁A ∧ 0 < L.R₀B ∧ 0 < L.R₁B ∧ 0 < L.R₀D ∧ 0 < L.R₁D ∧
      L.tensorB 0 ≠ 0 ∧ condGeneral L ∧
      ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 10, h := 1
      R₀A := 1, R₁A := 1, Φ₀A := Real.pi / 7, Φ₁A := Real.pi / 11
      R₀D := 1, R₁D := 1, Φ₀D := Real.pi / 5, Φ₁D := Real.pi / 13
      R₀B := 1, R₁B := 1, Φ₀B := Real.pi / 9, Φ₁B := Real.pi / 17 }
  have hL : L.HasNonnegAnisoModuli := by
    rw [IdenticalLayerLaminate.hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hM2 : condM2 L := by
    rw [condM2_iff]; dsimp [L]
    exact ⟨by norm_num, by linarith [Real.neg_one_le_cos (4 * L.phiA)]⟩
  have hM3 : condM3 L := by
    rw [condM3_iff, exactCondM3_4_def]; dsimp [L]
    refine ⟨by norm_num, ?_⟩
    linarith [Real.neg_one_le_cos (4 * (L.phiA - L.deltaA)),
      Real.neg_one_le_cos (4 * L.phiA), Real.cos_le_one (4 * L.deltaA)]
  have habs_mul : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun {x y} hx hy ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hM4s : ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk := by
    intro fe fk
    rw [normM4_shifted]; dsimp [L]
    have hp4 : Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fe) *
        Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fk) ≤ 1 :=
      (abs_le.mp (habs_mul (habs_mul (habs_mul (Real.abs_cos_le_one (2 * (L.deltaA + fe)))
        (Real.abs_cos_le_one (2 * fe))) (Real.abs_cos_le_one (2 * (L.deltaD + fk))))
        (Real.abs_cos_le_one (2 * fk)))).2
    have hp3A : -1 ≤ Real.cos (2 * (2 * L.phiB - fe - fk)) *
        (Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fk)) :=
      (abs_le.mp (habs_mul (Real.abs_cos_le_one (2 * (2 * L.phiB - fe - fk)))
        (habs_mul (Real.abs_cos_le_one (2 * (L.deltaA + fe)))
          (Real.abs_cos_le_one (2 * fk))))).1
    have hp3D : -1 ≤ Real.cos (2 * (2 * L.phiB - fe - fk)) *
        (Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fe)) :=
      (abs_le.mp (habs_mul (Real.abs_cos_le_one (2 * (2 * L.phiB - fe - fk)))
        (habs_mul (Real.abs_cos_le_one (2 * (L.deltaD + fk)))
          (Real.abs_cos_le_one (2 * fe))))).1
    have htA2 : Real.cos (4 * (L.phiA - L.deltaA - fe)) * Real.cos (2 * fk) ^ 2 ≤ 1 :=
      (abs_le.mp (habs_mul (Real.abs_cos_le_one (4 * (L.phiA - L.deltaA - fe)))
        (by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one (2 * fk)))).2
    have htD2 : Real.cos (4 * (L.phiD - L.deltaD - fk)) * Real.cos (2 * fe) ^ 2 ≤ 1 :=
      (abs_le.mp (habs_mul (Real.abs_cos_le_one (4 * (L.phiD - L.deltaD - fk)))
        (by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one (2 * fe)))).2
    have hprodAD : 88 * 88 ≤
        (10 * 10 + 10 * 1 * Real.cos (4 * (L.phiA - L.deltaA - fe)) -
          2 * 1 ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
        (10 * 10 + 10 * 1 * Real.cos (4 * (L.phiD - L.deltaD - fk)) -
          2 * 1 ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) := by
      nlinarith [Real.neg_one_le_cos (4 * (L.phiA - L.deltaA - fe)),
        Real.neg_one_le_cos (4 * (L.phiD - L.deltaD - fk)),
        Real.cos_sq_le_one (2 * (L.deltaA + fe)), Real.cos_sq_le_one (2 * (L.deltaD + fk))]
    have hnn36 : 0 ≤ 36 * (1 : ℝ) ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 := by
      positivity
    linarith [Real.cos_sq_le_one (2 * fe), Real.cos_sq_le_one (2 * fk),
      Real.cos_sq_le_one (2 * (2 * L.phiB - fe - fk)), hnn36, hprodAD, hp4, hp3A, hp3D, htA2, htD2]
  have hG : condGeneral L := condGeneral_iff.mpr ⟨hL, hM2, hM3, hM4s⟩
  have hBne : L.tensorB 0 ≠ 0 := by
    intro hB0
    have hR0 := ((tensorB_eq_zero_iff L).mp hB0).1
    dsimp [L] at hR0; norm_num at hR0
  exact ⟨L, by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num,
    by dsimp [L]; norm_num, by dsimp [L]; norm_num, by dsimp [L]; norm_num, hBne, hG,
    (forall_posDef_iff_condGeneral L hL).mpr hG⟩

end Papers.arxiv_2309_17312
