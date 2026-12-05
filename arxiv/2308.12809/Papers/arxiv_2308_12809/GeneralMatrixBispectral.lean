module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.GTBasis
import Papers.arxiv_2308_12809.KrawtchoukRot
import Papers.arxiv_2308_12809.RacahRot
import Papers.arxiv_2308_12809.RacahRotProps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bispectral Recurrence and Difference Relations for `σ` (`arXiv:2308.12809v2`, Section 6)

Formalizes the recurrence and difference relations of Section 6 of
Crampé–Gaboriaud–Poulain d'Andecy–Vinet (`rotation-su3_v2.tex`,
lines 1032–1094) under standard Lean axioms:

* Abstract recurrence relations `σ · Ψ_S(u) = u · σ` (`eq:fonS`) and eigenvalue equations for
  `g = H, Y, J`,
* Abstract difference relations `σ · u = Ψ_{Sᵀ}(u) · σ` (`eq:fonS2`) and eigenvalue equations for
  `g = H, Y, J`,
* Full explicit 11-pattern recurrence relation `sigmaMat_recurrence_H` (lines 1045–1058) and
  difference relation `sigmaMat_difference_H` (lines 1073–1086) for `g = H`.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset
open Sl3GTPattern (l11_def l21_def l22_def)

public section
noncomputable section

/-! ### Local Helpers -/

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl

private theorem psiR_one : psiR (1 : SO3) = AlgHom.id ℝ (Usl3 ℝ) := by
  refine AlgHom.ext fun u => TauCeti.UniversalEnvelopingAlgebra.induction_ι (R := ℝ) (L := Sl3 ℝ)
    (fun x => by
      rw [sl3_eq_sum_sl3E ℝ x]
      simp only [map_sum, map_smul, ← uE_def, psiR_uE, AlgHom.id_apply, Submonoid.coe_one,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', one_smul])
    (fun r => by simp)
    (fun a b ha hb => by simp only [map_add, AlgHom.id_apply] at ha hb ⊢; rw [ha, hb])
    (fun a b ha hb => by simp only [map_mul, AlgHom.id_apply] at ha hb ⊢; rw [ha, hb]) u

private theorem so3_inv_val (R : SO3) : (R⁻¹).1 = R.1ᵀ := by
  have hL : (R⁻¹).1 * R.1 = 1 := congrArg Subtype.val (inv_mul_cancel R)
  have hR : R.1 * R.1ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  calc (R⁻¹).1 = (R⁻¹).1 * (R.1 * R.1ᵀ) := by rw [hR, Matrix.mul_one]
    _ = ((R⁻¹).1 * R.1) * R.1ᵀ := by rw [Matrix.mul_assoc]
    _ = R.1ᵀ := by rw [hL, Matrix.one_mul]

private theorem sum_gt_single {w : Sl3Weight} (f : Sl3GTPattern w → ℝ) (M₀ : Sl3GTPattern w)
    (h : ∀ M, f M ≠ 0 → M.k21 = M₀.k21 ∧ M.k22 = M₀.k22 ∧ M.k11 = M₀.k11) :
    ∑ M : Sl3GTPattern w, f M = f M₀ :=
  Finset.sum_eq_single M₀ (fun M _ hne => by
    by_contra hf; obtain ⟨h1, h2, h3⟩ := h M hf; exact hne (Sl3GTPattern.ext h1 h2 h3))
    (fun habs => absurd (Finset.mem_univ M₀) habs)

private theorem sum_gt_split {w : Sl3Weight} (f : Sl3GTPattern w → ℝ)
    (p : Sl3GTPattern w → Prop) [DecidablePred p] :
    ∑ M, f M = (∑ M, if p M then f M else 0) + ∑ M, if ¬p M then f M else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ => by split_ifs <;> simp

private theorem ite_t {P : Prop} [Decidable P] (h : P) {x y : ℝ} :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem sigmaMat_isChangeOfBasis_aux (w : Sl3Weight) (χ θ φ : ℝ) :
    IsChangeOfBasis w (eulerRot χ θ φ) (sigmaMat w χ θ φ) := by
  rw [eulerRot_eq_decomp, sigmaMat_def]
  have h1 := isChangeOfBasis_mul (rhoMat_isChangeOfBasis w χ) (tauMat_isChangeOfBasis w)
  have h2 := isChangeOfBasis_mul h1 (rhoMat_isChangeOfBasis w θ)
  have hτi : IsChangeOfBasis w rotT⁻¹ (tauInvMat w) := by
    rw [tauInvMat_eq_weightedStar]
    exact isChangeOfBasis_weightedStar (tauMat_isChangeOfBasis w)
  have h3 := isChangeOfBasis_mul h2 hτi
  have h4 := isChangeOfBasis_mul h3 (rhoMat_isChangeOfBasis w φ)
  simpa only [Matrix.mul_assoc] using h4

/-! ### 3. Recurrence and Difference Relations (`eq:fonS`, `eq:fonS2`, lines 1032–1094) -/

/-- Abstract recurrence relation `σ · Ψ_S(u) = u · σ` for any `u ∈ U(sl₃)` (`eq:fonS`,
line 1039). -/
theorem sigmaMat_recurrence_gen (w : Sl3Weight) (χ θ φ : ℝ) (u : Usl3 ℝ) :
    sigmaMat w χ θ φ * gtUsl3Rep w (psiR (eulerRot χ θ φ) u) =
      gtUsl3Rep w u * sigmaMat w χ θ φ :=
  isChangeOfBasis_gtUsl3Rep (sigmaMat_isChangeOfBasis_aux w χ θ φ) u

/-- Abstract recurrence relation for `g = H` (linear eigenvalue in `Λ'`, lines 1041–1042). -/
theorem sigmaMat_recurrence_uH (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (sigmaMat w χ θ φ * gtUsl3Rep w (psiR (eulerRot χ θ φ) (uH ℝ))) Λ' Λ =
      (2 * Λ'.l11 - Λ'.l21 - Λ'.l22) * sigmaMat w χ θ φ Λ' Λ := by
  rw [sigmaMat_recurrence_gen, gtUsl3Rep_uH, Matrix.diagonal_mul]

/-- Abstract recurrence relation for `g = Y` (linear eigenvalue in `Λ'`, lines 1059–1062). -/
theorem sigmaMat_recurrence_uY (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (sigmaMat w χ θ φ * gtUsl3Rep w (psiR (eulerRot χ θ φ) (uY ℝ))) Λ' Λ =
      (Λ'.l21 + Λ'.l22) * sigmaMat w χ θ φ Λ' Λ := by
  rw [sigmaMat_recurrence_gen, gtUsl3Rep_uY, Matrix.diagonal_mul]

/-- Abstract recurrence relation for `g = J` (quadratic eigenvalue in `Λ'`, lines 1059–1062). -/
theorem sigmaMat_recurrence_uJ (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (sigmaMat w χ θ φ * gtUsl3Rep w (psiR (eulerRot χ θ φ) (uJ ℝ))) Λ' Λ =
      (1 / 4 : ℝ) * (Λ'.l21 - Λ'.l22) * (Λ'.l21 - Λ'.l22 + 2) * sigmaMat w χ θ φ Λ' Λ := by
  rw [sigmaMat_recurrence_gen, gtUsl3Rep_uJ, Matrix.diagonal_mul]

/-- Abstract difference relation `σ · u = Ψ_{Sᵀ}(u) · σ` for any `u ∈ U(sl₃)` (`eq:fonS2`,
line 1068). -/
theorem sigmaMat_difference_gen (w : Sl3Weight) (χ θ φ : ℝ) (u : Usl3 ℝ) :
    sigmaMat w χ θ φ * gtUsl3Rep w u =
      gtUsl3Rep w (psiR (eulerRot χ θ φ)⁻¹ u) * sigmaMat w χ θ φ := by
  have h := sigmaMat_recurrence_gen w χ θ φ (psiR (eulerRot χ θ φ)⁻¹ u)
  rw [← AlgHom.comp_apply (psiR (eulerRot χ θ φ)) (psiR (eulerRot χ θ φ)⁻¹),
    ← psiR_mul, mul_inv_cancel, psiR_one, AlgHom.id_apply] at h
  exact h

/-- Abstract difference relation for `g = H` (linear eigenvalue in `Λ`, lines 1071–1074). -/
theorem sigmaMat_difference_uH (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (2 * Λ.l11 - Λ.l21 - Λ.l22) * sigmaMat w χ θ φ Λ' Λ =
      (gtUsl3Rep w (psiR (eulerRot χ θ φ)⁻¹ (uH ℝ)) * sigmaMat w χ θ φ) Λ' Λ := by
  have h := congrFun (congrFun (sigmaMat_difference_gen w χ θ φ (uH ℝ)) Λ') Λ
  rw [gtUsl3Rep_uH, Matrix.mul_diagonal] at h
  linarith

/-- Abstract difference relation for `g = Y` (linear eigenvalue in `Λ`, lines 1087–1090). -/
theorem sigmaMat_difference_uY (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (Λ.l21 + Λ.l22) * sigmaMat w χ θ φ Λ' Λ =
      (gtUsl3Rep w (psiR (eulerRot χ θ φ)⁻¹ (uY ℝ)) * sigmaMat w χ θ φ) Λ' Λ := by
  have h := congrFun (congrFun (sigmaMat_difference_gen w χ θ φ (uY ℝ)) Λ') Λ
  rw [gtUsl3Rep_uY, Matrix.mul_diagonal] at h
  linarith

/-- Abstract difference relation for `g = J` (quadratic eigenvalue in `Λ`, lines 1087–1090). -/
theorem sigmaMat_difference_uJ (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (1 / 4 : ℝ) * (Λ.l21 - Λ.l22) * (Λ.l21 - Λ.l22 + 2) * sigmaMat w χ θ φ Λ' Λ =
      (gtUsl3Rep w (psiR (eulerRot χ θ φ)⁻¹ (uJ ℝ)) * sigmaMat w χ θ φ) Λ' Λ := by
  have h := congrFun (congrFun (sigmaMat_difference_gen w χ θ φ (uJ ℝ)) Λ') Λ
  rw [gtUsl3Rep_uJ, Matrix.mul_diagonal] at h
  linarith

/-! #### Explicit Matrix-Product Helpers for `A * gtMat w k l` and `gtMat w k l * A` -/

private theorem mul_gtMat_diag {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (i : Fin 3) (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w i i) Λ' Λ = A Λ' Λ * gtMat w i i Λ Λ ∧
    (gtMat w i i * A) Λ' Λ = gtMat w i i Λ' Λ' * A Λ' Λ := by
  constructor <;> rw [Matrix.mul_apply]
  · exact Finset.sum_eq_single Λ (fun M _ hne => by fin_cases i <;> simp [gtMat_def, hne])
      (fun hn => absurd (Finset.mem_univ _) hn)
  · exact Finset.sum_eq_single Λ' (fun M _ hne => by fin_cases i <;> simp [gtMat_def, hne.symm])
      (fun hn => absurd (Finset.mem_univ _) hn)

private theorem mul_gtMat_01_10 {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((A * gtMat w 0 1) Λ' Λ =
      (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) *
        (if h : Λ.k11 + 1 ≤ Λ.d21_22 then
          A Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ else 0)) ∧
    ((A * gtMat w 1 0) Λ' Λ =
      if h : 1 ≤ Λ.k11 then
        A Λ' ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩ else 0) := by
  constructor <;> rw [Matrix.mul_apply]
  · split_ifs with h
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        simp only [gtMat_def] at hM; split_ifs at hM <;> first | omega | simp_all]
      simp [gtMat_def, M₀]; ring
    · rw [mul_zero]
      exact Finset.sum_eq_zero fun M _ => by
        have := M.hk11; simp only [gtMat_def, d21_22_eq] at *; split_ifs <;> first | omega | simp
  · split_ifs with h
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        simp only [gtMat_def] at hM; split_ifs at hM with hc
        · exact ⟨hc.1, hc.2.1, by dsimp [M₀]; omega⟩
        · simp at hM]
      simp only [gtMat_def]; rw [ite_t ⟨rfl, rfl, by dsimp [M₀]; omega⟩, mul_one]
    · exact Finset.sum_eq_zero fun M _ => by
        simp only [gtMat_def]; split_ifs <;> first | omega | simp

private theorem gtMat_12_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 1 2 Λ' Λ = (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem gtMat_12_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 + 1 = Λ.k11) :
    gtMat w 1 2 Λ' Λ = (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]

private theorem gtMat_21_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 2 1 Λ' Λ =
      (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem gtMat_21_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1) :
    gtMat w 2 1 Λ' Λ =
      (Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]

private theorem gtMat_02_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1) :
    gtMat w 0 2 Λ' Λ = (Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem gtMat_02_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 0 2 Λ' Λ = -((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]

private theorem gtMat_20_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11) :
    gtMat w 2 0 Λ' Λ = (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem gtMat_20_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 2 0 Λ' Λ = -((w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33)) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]

private theorem mul_gtMat_12_21 {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((A * gtMat w 1 2) Λ' Λ =
      ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k21 + 1 ≤ w.a then
          A Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11, h, Λ.hk22, by have := Λ.hk11; omega⟩ else 0) +
      ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11 then
          A Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11 - 1, Λ.hk21, h.1, by have := Λ.hk11; omega⟩ else 0)) ∧
    ((A * gtMat w 2 1) Λ' Λ =
      ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k21 ∧ Λ.k11 + 1 ≤ Λ.d21_22 then
          A Λ' ⟨Λ.k21 - 1, Λ.k22, Λ.k11, by have := Λ.hk21; omega, Λ.hk22,
            by simp only [d21_22_eq] at h; omega⟩ else 0) +
      ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k22 then
          A Λ' ⟨Λ.k21, Λ.k22 - 1, Λ.k11 + 1, Λ.hk21, by have := Λ.hk22; omega,
            by have := Λ.hk11; have := Λ.hk22; omega⟩ else 0)) := by
  constructor
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 = Λ.k21 + 1)]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21 + 1, Λ.k22, Λ.k11, h, Λ.hk22, by have := Λ.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 = Λ.k21 + 1
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;> first | exact ⟨hm, c1.2.1, c1.2.2⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show M₀.k21 = Λ.k21 + 1 from rfl),
          gtMat_12_a (Λ' := M₀) (Λ := Λ) ⟨rfl, rfl, rfl⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w :=
          ⟨Λ.k21, Λ.k22 + 1, Λ.k11 - 1, Λ.hk21, h.1, by have := Λ.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 = Λ.k21 + 1
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1, c2.2.1, by dsimp [M₀]; omega⟩ | simp at hM]
        rw [ite_t (show ¬(M₀.k21 = Λ.k21 + 1) by dsimp [M₀]; omega),
          gtMat_12_b (Λ' := M₀) (Λ := Λ) ⟨rfl, rfl, by dsimp [M₀]; omega⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk22; simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 + 1 = Λ.k21)]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21 - 1, Λ.k22, Λ.k11, by have := Λ.hk21; omega, Λ.hk22,
          by simp only [d21_22_eq] at h; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 + 1 = Λ.k21
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨by dsimp [M₀]; omega, c1.2.1, c1.2.2⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show M₀.k21 + 1 = Λ.k21 by dsimp [M₀]; omega),
          gtMat_21_a (Λ' := M₀) (Λ := Λ) ⟨by dsimp [M₀]; omega, rfl, rfl⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
          split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 - 1, Λ.k11 + 1, Λ.hk21,
          by have := Λ.hk22; omega, by have := Λ.hk11; have := Λ.hk22; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 + 1 = Λ.k21
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1, by dsimp [M₀]; omega, c2.2.2⟩ | simp at hM]
        rw [ite_t (show ¬(M₀.k21 + 1 = Λ.k21) by dsimp [M₀]; omega),
          gtMat_21_b (Λ' := M₀) (Λ := Λ) ⟨rfl, by dsimp [M₀]; omega, rfl⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp

private theorem mul_gtMat_02_20 {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((A * gtMat w 0 2) Λ' Λ =
      ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k21 + 1 ≤ w.a then
          A Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h, Λ.hk22, by have := Λ.hk11; omega⟩ else 0) -
      ((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.d21_22 then
          A Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h.1,
            by simp only [d21_22_eq] at h; omega⟩ else 0)) ∧
    ((A * gtMat w 2 0) Λ' Λ =
      ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k21 ∧ 1 ≤ Λ.k11 then
          A Λ' ⟨Λ.k21 - 1, Λ.k22, Λ.k11 - 1, by have := Λ.hk21; omega, Λ.hk22,
            by have := Λ.hk11; omega⟩ else 0) -
      ((w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k22 then
          A Λ' ⟨Λ.k21, Λ.k22 - 1, Λ.k11, Λ.hk21, by have := Λ.hk22; omega,
            by have := Λ.hk11; have := Λ.hk22; omega⟩ else 0)) := by
  constructor
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 = Λ.k21 + 1), sub_eq_add_neg]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w :=
          ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h, Λ.hk22, by have := Λ.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 = Λ.k21 + 1
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;> first | exact ⟨hm, c1.2.1, c1.2.2⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show M₀.k21 = Λ.k21 + 1 from rfl),
          gtMat_02_a (Λ' := M₀) (Λ := Λ) ⟨rfl, rfl, rfl⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h.1,
          by simp only [d21_22_eq] at h; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 = Λ.k21 + 1
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1, c2.2.1, c2.2.2⟩ | simp at hM]
        rw [ite_t (show ¬(M₀.k21 = Λ.k21 + 1) by dsimp [M₀]; omega),
          gtMat_02_b (Λ' := M₀) (Λ := Λ) ⟨rfl, rfl, rfl⟩]; ring
      · rw [mul_zero, neg_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk22; have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
          split_ifs <;> first | omega | simp
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 + 1 = Λ.k21), sub_eq_add_neg]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21 - 1, Λ.k22, Λ.k11 - 1, by have := Λ.hk21; omega, Λ.hk22,
          by have := Λ.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 + 1 = Λ.k21
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨by dsimp [M₀]; omega, c1.2.1, by dsimp [M₀]; omega⟩ | omega |
                simp at hM
          · simp [hm] at hM]
        rw [ite_t (show M₀.k21 + 1 = Λ.k21 by dsimp [M₀]; omega),
          gtMat_20_a (Λ' := M₀) (Λ := Λ) ⟨by dsimp [M₀]; omega, rfl, by dsimp [M₀]; omega⟩]; ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 - 1, Λ.k11, Λ.hk21, by have := Λ.hk22; omega,
          by have := Λ.hk11; have := Λ.hk22; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : M.k21 + 1 = Λ.k21
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1, by dsimp [M₀]; omega, c2.2.2⟩ | simp at hM]
        rw [ite_t (show ¬(M₀.k21 + 1 = Λ.k21) by dsimp [M₀]; omega),
          gtMat_20_b (Λ' := M₀) (Λ := Λ) ⟨rfl, by dsimp [M₀]; omega, rfl⟩]; ring
      · rw [mul_zero, neg_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp

/-- Explicit recurrence relation for `σ_{Λ', Λ}` obtained from `eq:fonS` with `g = H`
(`rotation-su3_v2.tex`, lines 1045–1058). -/
theorem sigmaMat_recurrence_H (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    let S := (eulerRot χ θ φ).1
    ((S 0 0 * S 0 0 - S 0 1 * S 0 1) * Λ.l11 +
      (S 1 0 * S 1 0 - S 1 1 * S 1 1) * (Λ.l21 + Λ.l22 - Λ.l11) -
      (S 2 0 * S 2 0 - S 2 1 * S 2 1) * (Λ.l21 + Λ.l22)) * sigmaMat w χ θ φ Λ' Λ +
    (S 0 0 * S 1 0 - S 0 1 * S 1 1) * (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) *
      (if h : Λ.k11 + 1 ≤ Λ.d21_22 then
        sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ else 0) +
    (S 1 0 * S 0 0 - S 1 1 * S 0 1) *
      (if h : 1 ≤ Λ.k11 then
        sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22,
          by have := Λ.hk11; omega⟩ else 0) +
    (S 1 0 * S 2 0 - S 1 1 * S 2 1) *
      (((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k21 + 1 ≤ w.a then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11, h, Λ.hk22,
            by have := Λ.hk11; omega⟩ else 0) +
      ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11 - 1, Λ.hk21, h.1,
            by have := Λ.hk11; omega⟩ else 0)) +
    (S 2 0 * S 1 0 - S 2 1 * S 1 1) *
      (((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k21 ∧ Λ.k11 + 1 ≤ Λ.d21_22 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21 - 1, Λ.k22, Λ.k11, by have := Λ.hk21; omega, Λ.hk22,
            by simp only [d21_22_eq] at h; omega⟩ else 0) +
      ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k22 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22 - 1, Λ.k11 + 1, Λ.hk21, by have := Λ.hk22; omega,
            by have := Λ.hk11; have := Λ.hk22; omega⟩ else 0)) +
    (S 0 0 * S 2 0 - S 0 1 * S 2 1) *
      (((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k21 + 1 ≤ w.a then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h, Λ.hk22,
            by have := Λ.hk11; omega⟩ else 0) -
      ((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.d21_22 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h.1,
            by simp only [d21_22_eq] at h; omega⟩ else 0)) +
    (S 2 0 * S 0 0 - S 2 1 * S 0 1) *
      (((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k21 ∧ 1 ≤ Λ.k11 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21 - 1, Λ.k22, Λ.k11 - 1, by have := Λ.hk21; omega, Λ.hk22,
            by have := Λ.hk11; omega⟩ else 0) -
      ((w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)) *
        (if h : 1 ≤ Λ.k22 then
          sigmaMat w χ θ φ Λ' ⟨Λ.k21, Λ.k22 - 1, Λ.k11, Λ.hk21, by have := Λ.hk22; omega,
            by have := Λ.hk11; have := Λ.hk22; omega⟩ else 0)) =
    (2 * Λ'.l11 - Λ'.l21 - Λ'.l22) * sigmaMat w χ θ φ Λ' Λ := by
  dsimp only
  have hH := sigmaMat_recurrence_uH w χ θ φ Λ' Λ
  rw [uH_def, map_sub, map_sub, gtUsl3Rep_psiR_uE, gtUsl3Rep_psiR_uE, psiGtMat_def, psiGtMat_def,
    Matrix.mul_sub, Matrix.sub_apply] at hH
  simp only [Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] at hH
  have hd0 := (mul_gtMat_diag (sigmaMat w χ θ φ) 0 Λ' Λ).1
  have hd1 := (mul_gtMat_diag (sigmaMat w χ θ φ) 1 Λ' Λ).1
  have hd2 := (mul_gtMat_diag (sigmaMat w χ θ φ) 2 Λ' Λ).1
  simp only [gtMat_def, ↓reduceIte] at hd0 hd1 hd2
  have h01 := mul_gtMat_01_10 (sigmaMat w χ θ φ) Λ' Λ
  have h12 := mul_gtMat_12_21 (sigmaMat w χ θ φ) Λ' Λ
  have h02 := mul_gtMat_02_20 (sigmaMat w χ θ φ) Λ' Λ
  rw [hd0, hd1, hd2, h01.1, h01.2, h12.1, h12.2, h02.1, h02.2] at hH
  linarith

private theorem gtMat_01_10_mul {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((gtMat w 0 1 * A) Λ' Λ =
      (Λ'.l21 - Λ'.l11 + 1) * (Λ'.l11 - Λ'.l22) *
        (if h : 1 ≤ Λ'.k11 then
          A ⟨Λ'.k21, Λ'.k22, Λ'.k11 - 1, Λ'.hk21, Λ'.hk22,
            by have := Λ'.hk11; omega⟩ Λ else 0)) ∧
    ((gtMat w 1 0 * A) Λ' Λ =
      if h : Λ'.k11 + 1 ≤ Λ'.d21_22 then
        A ⟨Λ'.k21, Λ'.k22, Λ'.k11 + 1, Λ'.hk21, Λ'.hk22, h⟩ Λ else 0) := by
  constructor <;> rw [Matrix.mul_apply]
  · split_ifs with h
    · let M₀ : Sl3GTPattern w :=
        ⟨Λ'.k21, Λ'.k22, Λ'.k11 - 1, Λ'.hk21, Λ'.hk22, by have := Λ'.hk11; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        simp only [gtMat_def] at hM; split_ifs at hM with hc
        · exact ⟨hc.1.symm, hc.2.1.symm, by dsimp [M₀]; omega⟩
        · simp at hM]
      simp only [gtMat_def]; rw [ite_t ⟨rfl, rfl, by dsimp [M₀]; omega⟩]
      have hcast : ((Λ'.k11 - 1 : ℕ) : ℝ) + 1 = (Λ'.k11 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h
      simp only [M₀, l11_def, l21_def, l22_def]; rw [← hcast]; ring
    · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
        simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · split_ifs with h
    · let M₀ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22, Λ'.k11 + 1, Λ'.hk21, Λ'.hk22, h⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        simp only [gtMat_def] at hM; split_ifs at hM with hc
        · exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩
        · simp at hM]
      simp [gtMat_def, M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk11; simp only [gtMat_def, d21_22_eq] at *; split_ifs <;> first | omega | simp

private theorem gtMat_12_21_mul {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((gtMat w 1 2 * A) Λ' Λ =
      ((w.l31 - Λ'.l21 + 1) / (Λ'.l21 - Λ'.l22)) *
        (if h : 1 ≤ Λ'.k21 ∧ Λ'.k11 + 1 ≤ Λ'.d21_22 then
          A ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11, by have := Λ'.hk21; omega, Λ'.hk22,
            by simp only [d21_22_eq] at h; omega⟩ Λ else 0) +
      ((w.l31 - Λ'.l22 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
        (if h : 1 ≤ Λ'.k22 then
          A ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11 + 1, Λ'.hk21, by have := Λ'.hk22; omega,
            by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ else 0)) ∧
    ((gtMat w 2 1 * A) Λ' Λ =
      ((Λ'.l21 - w.l32 + 1) * (Λ'.l21 - w.l33 + 2) * (Λ'.l21 - Λ'.l11 + 1) /
        (Λ'.l21 - Λ'.l22 + 2)) *
        (if h : Λ'.k21 + 1 ≤ w.a then
          A ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11, h, Λ'.hk22, by have := Λ'.hk11; omega⟩ Λ else 0) +
      ((Λ'.l11 - Λ'.l22) * (w.l32 - Λ'.l22) * (Λ'.l22 - w.l33 + 1) / (Λ'.l21 - Λ'.l22)) *
        (if h : Λ'.k22 + 1 ≤ w.b ∧ 1 ≤ Λ'.k11 then
          A ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11 - 1, Λ'.hk21, h.1,
            by have := Λ'.hk11; omega⟩ Λ else 0)) := by
  constructor
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => Λ'.k21 = M.k21 + 1)]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11, by have := Λ'.hk21; omega, Λ'.hk22,
          by simp only [d21_22_eq] at h; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 = M.k21 + 1
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨by dsimp [M₀]; omega, c1.2.1.symm, c1.2.2.symm⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show Λ'.k21 = M₀.k21 + 1 by dsimp [M₀]; omega),
          gtMat_12_a (Λ' := Λ') (Λ := M₀) ⟨by dsimp [M₀]; omega, rfl, rfl⟩]
        have hc : ((Λ'.k21 - 1 : ℕ) : ℝ) + 1 = (Λ'.k21 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h.1
        simp only [M₀, l21_def, l22_def]
        congr 1; congr 1 <;> linarith
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
          split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11 + 1, Λ'.hk21,
          by have := Λ'.hk22; omega, by have := Λ'.hk11; have := Λ'.hk22; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 = M.k21 + 1
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1.symm, by dsimp [M₀]; omega, c2.2.2.symm⟩ |
                simp at hM]
        rw [ite_t (show ¬(Λ'.k21 = M₀.k21 + 1) by dsimp [M₀]; omega),
          gtMat_12_b (Λ' := Λ') (Λ := M₀) ⟨rfl, by dsimp [M₀]; omega, rfl⟩]
        have hc : ((Λ'.k22 - 1 : ℕ) : ℝ) + 1 = (Λ'.k22 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h
        simp only [M₀, l21_def, l22_def]
        congr 1; congr 1 <;> linarith
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => Λ'.k21 + 1 = M.k21)]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11, h, Λ'.hk22,
          by have := Λ'.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 + 1 = M.k21
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨hm.symm, c1.2.1.symm, c1.2.2.symm⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show Λ'.k21 + 1 = M₀.k21 from rfl),
          gtMat_21_a (Λ' := Λ') (Λ := M₀) ⟨rfl, rfl, rfl⟩]
        simp only [M₀, l11_def, l21_def, l22_def]; push_cast
        congr 1; congr 1 <;> ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11 - 1, Λ'.hk21, h.1,
          by have := Λ'.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 + 1 = M.k21
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim |
                exact ⟨c2.1.symm, c2.2.1.symm, by dsimp [M₀]; omega⟩ | simp at hM]
        rw [ite_t (show ¬(Λ'.k21 + 1 = M₀.k21) by dsimp [M₀]; omega),
          gtMat_21_b (Λ' := Λ') (Λ := M₀) ⟨rfl, rfl, by dsimp [M₀]; omega⟩]
        have hc : ((Λ'.k11 - 1 : ℕ) : ℝ) + 1 = (Λ'.k11 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h.2
        simp only [M₀, l11_def, l21_def, l22_def]; push_cast
        rw [← hc]; congr 1; congr 1 <;> ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk22; simp only [gtMat_def]; split_ifs <;> first | omega | simp

private theorem gtMat_02_20_mul {w : Sl3Weight}
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((gtMat w 0 2 * A) Λ' Λ =
      ((Λ'.l11 - Λ'.l22) * (w.l31 - Λ'.l21 + 1) / (Λ'.l21 - Λ'.l22)) *
        (if h : 1 ≤ Λ'.k21 ∧ 1 ≤ Λ'.k11 then
          A ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
            by have := Λ'.hk11; omega⟩ Λ else 0) -
      ((Λ'.l21 - Λ'.l11 + 1) * (w.l31 - Λ'.l22 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
        (if h : 1 ≤ Λ'.k22 then
          A ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
            by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ else 0)) ∧
    ((gtMat w 2 0 * A) Λ' Λ =
      ((Λ'.l21 - w.l32 + 1) * (Λ'.l21 - w.l33 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
        (if h : Λ'.k21 + 1 ≤ w.a then
          A ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11 + 1, h, Λ'.hk22, by have := Λ'.hk11; omega⟩ Λ else 0) -
      ((w.l32 - Λ'.l22) * (Λ'.l22 - w.l33 + 1) / (Λ'.l21 - Λ'.l22)) *
        (if h : Λ'.k22 + 1 ≤ w.b ∧ Λ'.k11 + 1 ≤ Λ'.d21_22 then
          A ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11, Λ'.hk21, h.1,
            by simp only [d21_22_eq] at h; omega⟩ Λ else 0)) := by
  constructor
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => Λ'.k21 = M.k21 + 1), sub_eq_add_neg]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega,
          Λ'.hk22, by have := Λ'.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 = M.k21 + 1
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨by dsimp [M₀]; omega, c1.2.1.symm, by dsimp [M₀]; omega⟩ | omega |
                simp at hM
          · simp [hm] at hM]
        rw [ite_t (show Λ'.k21 = M₀.k21 + 1 by dsimp [M₀]; omega),
          gtMat_02_a (Λ' := Λ') (Λ := M₀) ⟨by dsimp [M₀]; omega, rfl, by dsimp [M₀]; omega⟩]
        have hc1 : ((Λ'.k21 - 1 : ℕ) : ℝ) + 1 = (Λ'.k21 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h.1
        have hc2 : ((Λ'.k11 - 1 : ℕ) : ℝ) + 1 = (Λ'.k11 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h.2
        simp only [M₀, l11_def, l21_def, l22_def]
        rw [← hc1, ← hc2]; congr 1; congr 1 <;> ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21,
          by have := Λ'.hk22; omega, by have := Λ'.hk11; have := Λ'.hk22; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 = M.k21 + 1
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim |
                exact ⟨c2.1.symm, by dsimp [M₀]; omega, c2.2.2.symm⟩ | simp at hM]
        rw [ite_t (show ¬(Λ'.k21 = M₀.k21 + 1) by dsimp [M₀]; omega),
          gtMat_02_b (Λ' := Λ') (Λ := M₀) ⟨rfl, by dsimp [M₀]; omega, rfl⟩]
        have hc : ((Λ'.k22 - 1 : ℕ) : ℝ) + 1 = (Λ'.k22 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel h
        simp only [M₀, l11_def, l21_def, l22_def]
        rw [← hc, neg_div, neg_mul]; congr 1; congr 1; congr 1 <;> ring
      · rw [mul_zero, neg_zero]; exact Finset.sum_eq_zero fun M _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · rw [Matrix.mul_apply, sum_gt_split _ (fun M => Λ'.k21 + 1 = M.k21), sub_eq_add_neg]; congr 1
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11 + 1, h, Λ'.hk22,
          by have := Λ'.hk11; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 + 1 = M.k21
          · simp only [hm, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact ⟨hm.symm, c1.2.1.symm, c1.2.2.symm⟩ | omega | simp at hM
          · simp [hm] at hM]
        rw [ite_t (show Λ'.k21 + 1 = M₀.k21 from rfl),
          gtMat_20_a (Λ' := Λ') (Λ := M₀) ⟨rfl, rfl, rfl⟩]
        simp only [M₀, l21_def, l22_def]; push_cast
        congr 1; congr 1 <;> ring
      · rw [mul_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
    · split_ifs with h
      · let M₀ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11, Λ'.hk21, h.1,
          by simp only [d21_22_eq] at h; omega⟩
        rw [sum_gt_single _ M₀ fun M hM => by
          by_cases hm : Λ'.k21 + 1 = M.k21
          · simp [hm] at hM
          · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
            split_ifs at hM with c1 c2 <;>
              first | exact c1.1.elim | exact ⟨c2.1.symm, c2.2.1.symm, c2.2.2.symm⟩ | simp at hM]
        rw [ite_t (show ¬(Λ'.k21 + 1 = M₀.k21) by dsimp [M₀]; omega),
          gtMat_20_b (Λ' := Λ') (Λ := M₀) ⟨rfl, rfl, rfl⟩]
        simp only [M₀, l21_def, l22_def]; push_cast
        rw [neg_div, neg_mul]; congr 1; congr 1; congr 1 <;> ring
      · rw [mul_zero, neg_zero]; exact Finset.sum_eq_zero fun M _ => by
          have := M.hk22; have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
          split_ifs <;> first | omega | simp

/-- Explicit difference relation for `σ_{Λ', Λ}` obtained from `eq:fonS2` with `g = H`
(`rotation-su3_v2.tex`, lines 1073–1086). -/
theorem sigmaMat_difference_H (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    let S := (eulerRot χ θ φ).1
    (2 * Λ.l11 - Λ.l21 - Λ.l22) * sigmaMat w χ θ φ Λ' Λ =
      ((S 0 0 * S 0 0 - S 1 0 * S 1 0) * Λ'.l11 +
        (S 0 1 * S 0 1 - S 1 1 * S 1 1) * (Λ'.l21 + Λ'.l22 - Λ'.l11) -
        (S 0 2 * S 0 2 - S 1 2 * S 1 2) * (Λ'.l21 + Λ'.l22)) * sigmaMat w χ θ φ Λ' Λ +
      (S 0 0 * S 0 1 - S 1 0 * S 1 1) * (Λ'.l21 - Λ'.l11 + 1) * (Λ'.l11 - Λ'.l22) *
        (if h : 1 ≤ Λ'.k11 then
          sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22, Λ'.k11 - 1, Λ'.hk21, Λ'.hk22,
            by have := Λ'.hk11; omega⟩ Λ else 0) +
      (S 0 1 * S 0 0 - S 1 1 * S 1 0) *
        (if h : Λ'.k11 + 1 ≤ Λ'.d21_22 then
          sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22, Λ'.k11 + 1, Λ'.hk21, Λ'.hk22, h⟩ Λ else 0) +
      (S 0 1 * S 0 2 - S 1 1 * S 1 2) *
        (((w.l31 - Λ'.l21 + 1) / (Λ'.l21 - Λ'.l22)) *
          (if h : 1 ≤ Λ'.k21 ∧ Λ'.k11 + 1 ≤ Λ'.d21_22 then
            sigmaMat w χ θ φ ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11, by have := Λ'.hk21; omega, Λ'.hk22,
              by simp only [d21_22_eq] at h; omega⟩ Λ else 0) +
        ((w.l31 - Λ'.l22 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
          (if h : 1 ≤ Λ'.k22 then
            sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11 + 1, Λ'.hk21,
              by have := Λ'.hk22; omega, by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ else 0)) +
      (S 0 2 * S 0 1 - S 1 2 * S 1 1) *
        (((Λ'.l21 - w.l32 + 1) * (Λ'.l21 - w.l33 + 2) * (Λ'.l21 - Λ'.l11 + 1) /
          (Λ'.l21 - Λ'.l22 + 2)) *
          (if h : Λ'.k21 + 1 ≤ w.a then
            sigmaMat w χ θ φ ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11, h, Λ'.hk22,
              by have := Λ'.hk11; omega⟩ Λ else 0) +
        ((Λ'.l11 - Λ'.l22) * (w.l32 - Λ'.l22) * (Λ'.l22 - w.l33 + 1) / (Λ'.l21 - Λ'.l22)) *
          (if h : Λ'.k22 + 1 ≤ w.b ∧ 1 ≤ Λ'.k11 then
            sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11 - 1, Λ'.hk21, h.1,
              by have := Λ'.hk11; omega⟩ Λ else 0)) +
      (S 0 0 * S 0 2 - S 1 0 * S 1 2) *
        (((Λ'.l11 - Λ'.l22) * (w.l31 - Λ'.l21 + 1) / (Λ'.l21 - Λ'.l22)) *
          (if h : 1 ≤ Λ'.k21 ∧ 1 ≤ Λ'.k11 then
            sigmaMat w χ θ φ ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega,
              Λ'.hk22, by have := Λ'.hk11; omega⟩ Λ else 0) -
        ((Λ'.l21 - Λ'.l11 + 1) * (w.l31 - Λ'.l22 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
          (if h : 1 ≤ Λ'.k22 then
            sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
              by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ else 0)) +
      (S 0 2 * S 0 0 - S 1 2 * S 1 0) *
        (((Λ'.l21 - w.l32 + 1) * (Λ'.l21 - w.l33 + 2) / (Λ'.l21 - Λ'.l22 + 2)) *
          (if h : Λ'.k21 + 1 ≤ w.a then
            sigmaMat w χ θ φ ⟨Λ'.k21 + 1, Λ'.k22, Λ'.k11 + 1, h, Λ'.hk22,
              by have := Λ'.hk11; omega⟩ Λ else 0) -
        ((w.l32 - Λ'.l22) * (Λ'.l22 - w.l33 + 1) / (Λ'.l21 - Λ'.l22)) *
          (if h : Λ'.k22 + 1 ≤ w.b ∧ Λ'.k11 + 1 ≤ Λ'.d21_22 then
            sigmaMat w χ θ φ ⟨Λ'.k21, Λ'.k22 + 1, Λ'.k11, Λ'.hk21, h.1,
              by simp only [d21_22_eq] at h; omega⟩ Λ else 0)) := by
  dsimp only
  have hH := sigmaMat_difference_uH w χ θ φ Λ' Λ
  rw [uH_def, map_sub, map_sub, gtUsl3Rep_psiR_uE, gtUsl3Rep_psiR_uE, psiGtMat_def, psiGtMat_def,
    so3_inv_val, Matrix.sub_mul, Matrix.sub_apply] at hH
  simp only [Fin.sum_univ_three, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] at hH
  have hd0 := (mul_gtMat_diag (sigmaMat w χ θ φ) 0 Λ' Λ).2
  have hd1 := (mul_gtMat_diag (sigmaMat w χ θ φ) 1 Λ' Λ).2
  have hd2 := (mul_gtMat_diag (sigmaMat w χ θ φ) 2 Λ' Λ).2
  simp only [gtMat_def, ↓reduceIte] at hd0 hd1 hd2
  have h01 := gtMat_01_10_mul (sigmaMat w χ θ φ) Λ' Λ
  have h12 := gtMat_12_21_mul (sigmaMat w χ θ φ) Λ' Λ
  have h02 := gtMat_02_20_mul (sigmaMat w χ θ φ) Λ' Λ
  rw [hd0, hd1, hd2, h01.1, h01.2, h12.1, h12.2, h02.1, h02.2] at hH
  linarith

end
end

end Papers.arxiv_2308_12809
