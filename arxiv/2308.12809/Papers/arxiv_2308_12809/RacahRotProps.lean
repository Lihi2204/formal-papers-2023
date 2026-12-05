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
import Papers.arxiv_2308_12809.RacahContiguity
import Papers.arxiv_2308_12809.RacahRot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full `sl₃` Intertwining, Orthogonality, Recurrence, and Symmetric Corollaries for `τ`

Completes Section 5 of Crampé–Gaboriaud–Poulain d'Andecy–Vinet (`rotation-su3_v2.tex`,
lines 665–927): remaining `Ψ_T` generator images, `tauMat_intertwine_21` (`eq:quatre_racah`),
`tauMat_isChangeOfBasis`, `tauMat_isWeightedOrthogonal`, two-sided inverses,
`tauMat_recurrence_J` (`eq:recN`), `prop_tau` (`eq:tau`), and `coro_symmetric_racah` (`1row`,
`2row`).
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset
open Sl3GTPattern (l11_def l21_def l22_def)
open Sl3Weight (l31_def l32_def l33_def)

public section
noncomputable section

/-! ### Local Helpers -/
private theorem d21_22_eq {w} (Λ : Sl3GTPattern w) : Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl
private theorem d21_11_eq {w} (Λ : Sl3GTPattern w) :
    Λ.d21_11 = Λ.k21 + (w.b - Λ.k22) - Λ.k11 := rfl
private theorem d31_21_eq {w} (Λ : Sl3GTPattern w) : Λ.d31_21 = w.a - Λ.k21 := rfl
private theorem d32_22_eq {w} (Λ : Sl3GTPattern w) : Λ.d32_22 = w.b - Λ.k22 := rfl
private theorem w_ctx (w : Sl3Weight) : w.l31 + w.l32 + w.l33 = 0 ∧
    w.l31 - w.l32 = w.a ∧ w.l32 - w.l33 = w.b := by
  simp only [l31_def, l32_def, l33_def]; push_cast; exact ⟨by ring, by ring, by ring⟩
private theorem snz (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
private theorem dp {P : Prop} [Decidable P] (h : P) (f : P → ℝ) :
    (if h' : P then f h' else 0) = f h := by split_ifs; rfl
private theorem dn {P : Prop} [Decidable P] (hn : ¬P) (f : P → ℝ) :
    (if h' : P then f h' else 0) = 0 := by split_ifs; rfl
private theorem if_t {P : Prop} [Decidable P] (h : P) {x y : ℝ} :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun hn => absurd h hn
private theorem if_f {P : Prop} [Decidable P] (hn : ¬P) {x y : ℝ} :
    (if P then x else y) = y := ite_eq_right_iff.mpr fun h => absurd h hn
private theorem dc {P : Prop} [Decidable P] {f g : P → ℝ} (h : ∀ hp, f hp = g hp) :
    (if hp : P then f hp else 0) = if hp : P then g hp else 0 := by by_cases hp : P <;> simp [hp, h]
private theorem dz {P : Prop} [Decidable P] {f : P → ℝ} (h : ∀ hp, f hp = 0) :
    (if hp : P then f hp else 0) = 0 := by by_cases hp : P <;> simp [hp, h]
private theorem cd21_22 {w} (Λ : Sl3GTPattern w) : (Λ.d21_22 : ℝ) = Λ.l21 - Λ.l22 := by
  have := Λ.hk22; simp [d21_22_eq, l21_def, l22_def, l32_def, l33_def, Nat.cast_sub this]; ring
private theorem cd21_11 {w} (Λ : Sl3GTPattern w) : (Λ.d21_11 : ℝ) = Λ.l21 - Λ.l11 := by
  have h : Λ.k11 ≤ Λ.d21_22 := Λ.hk11
  rw [d21_11_eq, ← d21_22_eq, Nat.cast_sub h, cd21_22, l11_def]; ring
private theorem cd31_21 {w} (Λ : Sl3GTPattern w) : (Λ.d31_21 : ℝ) = w.l31 - Λ.l21 := by
  have := Λ.hk21; simp [d31_21_eq, Nat.cast_sub this, l31_def, l32_def, l21_def]; ring
private theorem cd32_22 {w} (Λ : Sl3GTPattern w) : (Λ.d32_22 : ℝ) = w.l32 - Λ.l22 := by
  have := Λ.hk22; simp [d32_22_eq, Nat.cast_sub this, l32_def, l33_def, l22_def]; ring
private theorem ca_d32 {w} (Λ : Sl3GTPattern w) : ((w.a + Λ.d32_22 : ℕ) : ℝ) = w.l31 - Λ.l22 := by
  rw [Nat.cast_add, cd32_22, ← (w_ctx w).2.1]; ring
private theorem ck21 {w} (Λ : Sl3GTPattern w) : (Λ.k21 : ℝ) = Λ.l21 - w.l32 := by simp [l21_def]
private theorem ck22 {w} (Λ : Sl3GTPattern w) : (Λ.k22 : ℝ) = Λ.l22 - w.l33 := by simp [l22_def]
private theorem ck11 {w} (Λ : Sl3GTPattern w) : (Λ.k11 : ℝ) = Λ.l11 - Λ.l22 := by simp [l11_def]
private theorem gt_ctx {w} (P : Sl3GTPattern w) : (P.k21 : ℝ) = P.l21 - w.l32 ∧
    (P.k22 : ℝ) = P.l22 - w.l33 ∧ (P.k11 : ℝ) = P.l11 - P.l22 ∧
    (P.d31_21 : ℝ) = w.l31 - P.l21 := ⟨ck21 P, ck22 P, ck11 P, cd31_21 P⟩
private theorem sum_two_dite {w : Sl3Weight} (f : Sl3GTPattern w → ℝ) {P₁ P₂ : Prop}
    [Decidable P₁] [Decidable P₂] (x₁ : P₁ → Sl3GTPattern w) (x₂ : P₂ → Sl3GTPattern w)
    (hd : ∀ h1 h2, x₁ h1 ≠ x₂ h2) (hz : ∀ x, (∀ h1, x ≠ x₁ h1) → (∀ h2, x ≠ x₂ h2) → f x = 0) :
    ∑ x, f x = (if h1 : P₁ then f (x₁ h1) else 0) + (if h2 : P₂ then f (x₂ h2) else 0) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · rw [dp h1, dp h2, ← add_sum_erase _ f (mem_univ (x₁ h1))]
    exact congrArg _ (sum_eq_single (x₂ h2) (fun x hx hb => hz x (fun _ => ne_of_mem_erase hx)
      (fun _ => hb)) (fun hm => absurd (mem_erase.mpr ⟨(hd h1 h2).symm, mem_univ _⟩) hm))
  · rw [dp h1, dn h2, add_zero]; exact sum_eq_single (x₁ h1)
      (fun x _ hx => hz x (fun _ => hx) (fun h => absurd h h2)) (fun m => absurd (mem_univ _) m)
  · rw [dn h1, dp h2, zero_add]; exact sum_eq_single (x₂ h2)
      (fun x _ hx => hz x (fun h => absurd h h1) (fun _ => hx)) (fun m => absurd (mem_univ _) m)
  · rw [dn h1, dn h2, add_zero]; exact sum_eq_zero fun x _ => hz x (absurd · h1) (absurd · h2)

/-! ### 1. Remaining `Ψ_T` Generator Actions -/
theorem psiGtMat_rotT_00 (w : Sl3Weight) : psiGtMat w rotT 0 0 = gtMat w 0 0 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]
theorem psiGtMat_rotT_11 (w : Sl3Weight) : psiGtMat w rotT 1 1 = gtMat w 2 2 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]
theorem psiGtMat_rotT_22 (w : Sl3Weight) : psiGtMat w rotT 2 2 = gtMat w 1 1 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]
theorem psiGtMat_rotT_01 (w : Sl3Weight) : psiGtMat w rotT 0 1 = -gtMat w 0 2 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]
theorem psiGtMat_rotT_12 (w : Sl3Weight) : psiGtMat w rotT 1 2 = -gtMat w 2 1 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]
theorem psiGtMat_rotT_20 (w : Sl3Weight) : psiGtMat w rotT 2 0 = gtMat w 1 0 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]

/-! ### 2. Intertwining `(2, 1)` via Four-Term Racah Contiguity `eq:quatre_racah` -/
private def sh21 {w} (P : Sl3GTPattern w) (h : P.k21 + 1 ≤ w.a) : Sl3GTPattern w :=
  ⟨P.k21 + 1, P.k22, P.k11, h, P.hk22, by have := P.hk11; omega⟩
private def sh22 {w} (P : Sl3GTPattern w) (h : P.k22 + 1 ≤ w.b ∧ 1 ≤ P.k11) : Sl3GTPattern w :=
  ⟨P.k21, P.k22 + 1, P.k11 - 1, P.hk21, h.1, by have := P.hk11; omega⟩
private abbrev rBase (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) : ℝ :=
  tFactor w Λ'.k21 Λ'.k22 Λ'.k11 * (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ))
private abbrev rA (w : Sl3Weight) : ℝ := w.l32 - w.l31 - 1
private abbrev rB {w} (Λ : Sl3GTPattern w) : ℝ := Λ.l21 + Λ.l22 + w.l33
private abbrev rG {w} (Λ : Sl3GTPattern w) : ℝ := Λ.l11 - w.l31 - 1
private abbrev rD {w} (Λ : Sl3GTPattern w) : ℝ := -(Λ.l21 + Λ.l22) - w.l31 - 2
private theorem sum_sh21_sh22 {w : Sl3Weight} (P : Sl3GTPattern w) (f : Sl3GTPattern w → ℝ)
    (hz : ∀ x, (∀ h1, x ≠ sh21 P h1) → (∀ h2, x ≠ sh22 P h2) → f x = 0) :
    ∑ x, f x = (if h1 : P.k21 + 1 ≤ w.a then f (sh21 P h1) else 0) +
      (if h2 : P.k22 + 1 ≤ w.b ∧ 1 ≤ P.k11 then f (sh22 P h2) else 0) :=
  sum_two_dite f (sh21 P) (sh22 P)
    (fun _ _ h => by have := congrArg Sl3GTPattern.k21 h; simp [sh21, sh22] at this) hz
private theorem tFactor_shift_k21_add (w : Sl3Weight) (Λ' : Sl3GTPattern w)
    (h : Λ'.k21 + 1 ≤ w.a) : tFactor w (Λ'.k21 + 1) Λ'.k22 Λ'.k11 =
      tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        ((((Λ'.d21_22 + 2 : ℕ) : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) * ((Λ'.d31_21 : ℝ) /
          (((Λ'.k21 + 1 : ℕ) : ℝ) * ((Λ'.k21 + w.b + 2 : ℕ) : ℝ) *
            ((Λ'.d21_11 + 1 : ℕ) : ℝ)))) := by
  have := Λ'.hk22; have := Λ'.hk11; rw [tFactor_def, tFactor_def, d21_22_eq, d21_11_eq, d31_21_eq,
    (by omega : Λ'.k21 + 1 + (w.b - Λ'.k22) + 1 = Λ'.k21 + (w.b - Λ'.k22) + 2),
    (by omega : Λ'.k21 + 1 + (w.b - Λ'.k22) - Λ'.k11 = Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 + 1),
    (by omega : Λ'.k21 + 1 + w.b + 1 = (Λ'.k21 + w.b + 1) + 1),
    (by omega : w.a - Λ'.k21 = (w.a - (Λ'.k21 + 1)) + 1), Nat.factorial_succ Λ'.k21,
    Nat.factorial_succ (Λ'.k21 + w.b + 1), Nat.factorial_succ (w.a - (Λ'.k21 + 1)),
    Nat.factorial_succ (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11)]; push_cast; field_simp; ring
private theorem tFactor_shift_k22_add_k11_sub (w : Sl3Weight) (Λ' : Sl3GTPattern w)
    (hk22 : Λ'.k22 + 1 ≤ w.b) (hk11 : 1 ≤ Λ'.k11) :
    tFactor w Λ'.k21 (Λ'.k22 + 1) (Λ'.k11 - 1) = tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
      (((Λ'.d21_22 : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) * (((w.a + Λ'.d32_22 + 1 : ℕ) : ℝ) /
        ((Λ'.d32_22 : ℝ) * (Λ'.k11 : ℝ) * ((Λ'.k22 + 1 : ℕ) : ℝ)))) := by
  have := Λ'.hk21; have := Λ'.hk11
  have fk11 : Λ'.k11.factorial = Λ'.k11 * (Λ'.k11 - 1).factorial := by
    cases h : Λ'.k11 with | zero => omega | succ m => exact Nat.factorial_succ m
  have fb : (w.b - Λ'.k22).factorial = (w.b - Λ'.k22) * (w.b - (Λ'.k22 + 1)).factorial := by
    rw [show w.b - Λ'.k22 = (w.b - (Λ'.k22 + 1)) + 1 by omega, Nat.factorial_succ]
  rw [tFactor_def, tFactor_def, d21_22_eq, d32_22_eq,
    (by omega : Λ'.k21 + (w.b - (Λ'.k22 + 1)) + 1 = Λ'.k21 + (w.b - Λ'.k22)),
    (by omega : Λ'.k22 + 1 + (Λ'.k11 - 1) = Λ'.k22 + Λ'.k11),
    (by omega : Λ'.k21 + (w.b - (Λ'.k22 + 1)) - (Λ'.k11 - 1) = Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11),
    (by omega : w.a + (w.b - (Λ'.k22 + 1)) + 1 = w.a + (w.b - Λ'.k22)), fb, fk11,
    Nat.factorial_succ (w.a + (w.b - Λ'.k22)), Nat.factorial_succ Λ'.k22]; push_cast
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : ((w.b - Λ'.k22 : ℕ) : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (by omega) : (Λ'.k11 : ℝ) ≠ 0)]
private theorem four_term_dn_val (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    2 * (Λ.d31_21 : ℝ) + rA w + rB Λ = -((Λ.d21_22 + 1 : ℕ) : ℝ) := by
  have := cd31_21 Λ; have := cd21_22 Λ; have := (w_ctx w).1; push_cast; linarith
private theorem four_term_dx_val {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a) :
    2 * (Λ'.d31_21 : ℝ) + rG Λ + rD Λ + 1 = -((Λ'.d21_22 + 1 : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _⟩ := gt_ctx Λ; obtain ⟨_, _, _, _⟩ := gt_ctx Λ'; obtain ⟨_, _, _⟩ := w_ctx w
  have := cd21_22 Λ'; have : (Λ'.k22 : ℝ) + Λ'.k11 = Λ.k22 + Λ.k11 := by exact_mod_cast hs1
  have : (Λ.k21 : ℝ) + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a := by exact_mod_cast hs2
  push_cast; linarith
private theorem four_term_min_bounds {w : Sl3Weight} (Λ Λ' : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) :
    (Λ.d31_21 : ℝ) ≤ min (min (-rA w - 1) (-rB Λ - rD Λ - 1)) (-rG Λ - 1) ∧
      (Λ'.d31_21 : ℝ) ≤ min (min (-rA w - 1) (-rB Λ - rD Λ - 1)) (-rG Λ - 1) := by
  obtain ⟨_, _, _⟩ := w_ctx w; have := ck22 Λ; have := ck11 Λ
  have hle : Λ.k22 + Λ.k11 ≤ w.a + w.b := by have := Λ.hk21; have := Λ.hk22; have := Λ.hk11; omega
  have hc : ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) + ((Λ.k22 + Λ.k11 : ℕ) : ℝ) =
      ((w.a + w.b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel hle
  have hb : ∀ P : Sl3GTPattern w, P.k22 + P.k11 = Λ.k22 + Λ.k11 →
      (P.d31_21 : ℝ) ≤ min (min (-rA w - 1) (-rB Λ - rD Λ - 1)) (-rG Λ - 1) := fun P _ => by
    rw [(by linarith : -rA w - 1 = w.a), (by push_cast; linarith :
        -rB Λ - rD Λ - 1 = ((w.a + w.b + 1 : ℕ) : ℝ)), (by push_cast at hc ⊢; linarith :
        -rG Λ - 1 = ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ)), d31_21_eq]
    refine le_min (le_min (by exact_mod_cast Nat.sub_le w.a P.k21)
      (by exact_mod_cast (by omega : w.a - P.k21 ≤ w.a + w.b + 1))) ?_
    exact_mod_cast (by have := P.hk21; have := P.hk22; have := P.hk11; omega :
      w.a - P.k21 ≤ w.a + w.b - (Λ.k22 + Λ.k11))
  exact ⟨hb Λ rfl, hb Λ' hs1⟩
private theorem tauMat_21_lhs1_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a) :
    (if h1 : Λ.k21 + 1 ≤ w.a then tauMat w Λ' (sh21 Λ h1) *
      ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) else 0) = rBase w Λ' Λ *
      (((Λ.d31_21 : ℝ) / (2 * (Λ.d31_21 : ℝ) + rA w + rB Λ)) *
        racahTilde ((Λ.d31_21 : ℤ) - 1) (Λ'.d31_21 : ℤ) (rA w) (rB Λ) (rG Λ) (rD Λ)) := by
  by_cases h1 : Λ.k21 + 1 ≤ w.a
  · have hc : Λ'.k22 + Λ'.k11 = (sh21 Λ h1).k22 + (sh21 Λ h1).k11 ∧
        (sh21 Λ h1).k21 + (sh21 Λ h1).k22 + Λ'.k21 = Λ'.k11 + w.a := by dsimp [sh21]; omega
    rw [dp h1, tauMat_def, if_t hc, (by dsimp [sh21]; omega :
        (Λ'.k22 : ℤ) - ((sh21 Λ h1).k21 : ℤ) - (w.b : ℤ) =
        ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) - 1),
      sub_eq_add_neg, zpow_add₀ (by norm_num), _root_.zpow_neg_one, four_term_dn_val,
      Nat.cast_add, Nat.cast_one, (by simp [sh21, d31_21_eq]; have := Λ.hk21; omega :
        ((sh21 Λ h1).d31_21 : ℤ) = (Λ.d31_21 : ℤ) - 1), ← cd31_21, ← cd21_22,
      (by simp [rB, sh21, l21_def, l22_def]; ring :
        (sh21 Λ h1).l21 + (sh21 Λ h1).l22 + w.l33 - 1 = rB Λ),
      (by simp [rG, sh21, l11_def] : (sh21 Λ h1).l11 - w.l31 - 1 = rG Λ),
      (by simp [rD, sh21, l21_def, l22_def]; ring :
        -((sh21 Λ h1).l21 + (sh21 Λ h1).l22) - w.l31 - 1 = rD Λ), div_neg]; ring
  · rw [dn h1, show Λ.d31_21 = 0 by rw [d31_21_eq]; omega]; simp
private theorem tauMat_21_lhs2_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a) :
    (if h2 : Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11 then tauMat w Λ' (sh22 Λ h2) *
      ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) else 0) = rBase w Λ' Λ *
      ((((Λ.d31_21 : ℝ) + rA w + rB Λ) / (2 * (Λ.d31_21 : ℝ) + rA w + rB Λ)) *
        racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (rA w) (rB Λ) (rG Λ) (rD Λ)) := by
  have hnab : (Λ.d31_21 : ℝ) + rA w + rB Λ = -((w.a + Λ.d32_22 + 1 : ℕ) : ℝ) := by
    have := cd31_21 Λ; have := (w_ctx w).1; rw [Nat.cast_add, Nat.cast_one, ca_d32]; linarith
  by_cases h2 : Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11
  · have hc : Λ'.k22 + Λ'.k11 = (sh22 Λ h2).k22 + (sh22 Λ h2).k11 ∧
        (sh22 Λ h2).k21 + (sh22 Λ h2).k22 + Λ'.k21 = Λ'.k11 + w.a := by dsimp [sh22]; omega
    have h11 : ((Λ.k11 - 1 : ℕ) : ℝ) + 1 = Λ.k11 := by exact_mod_cast Nat.sub_add_cancel h2.2
    rw [dp h2, tauMat_def, if_t hc, show (sh22 Λ h2).k21 = Λ.k21 from rfl,
      show (sh22 Λ h2).d31_21 = Λ.d31_21 from rfl, four_term_dn_val, Nat.cast_add, Nat.cast_one,
      ← cd21_22, hnab, Nat.cast_add, Nat.cast_one, ca_d32,
      (by simp [rG, sh22, l11_def, l22_def]; linarith : (sh22 Λ h2).l11 - w.l31 - 1 = rG Λ),
      (by simp [rB, sh22, l21_def, l22_def]; ring :
        (sh22 Λ h2).l21 + (sh22 Λ h2).l22 + w.l33 - 1 = rB Λ),
      (by simp [rD, sh22, l21_def, l22_def]; ring :
        -((sh22 Λ h2).l21 + (sh22 Λ h2).l22) - w.l31 - 1 = rD Λ), neg_div_neg_eq]; ring
  · rw [dn h2]; obtain ⟨hn, hx⟩ := four_term_min_bounds Λ Λ' hs1
    obtain ⟨_, _, _, _⟩ := gt_ctx Λ; obtain ⟨_, _, _, _⟩ := gt_ctx Λ'; obtain ⟨_, _, _⟩ := w_ctx w
    have : (Λ'.k22 : ℝ) + Λ'.k11 = Λ.k22 + Λ.k11 := by exact_mod_cast hs1
    have : (Λ.k21 : ℝ) + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a := by exact_mod_cast hs2
    suffices h0 : racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (rA w) (rB Λ) (rG Λ) (rD Λ) = 0 by
      rw [h0]; ring
    by_cases hk22 : Λ.k22 = w.b
    · have := Λ.hk11; have := Λ'.hk11; have := Λ'.hk22
      have : ((w.a - (Λ.k21 + Λ'.k22 + 1) : ℕ) : ℝ) + Λ.k21 + Λ'.k22 + 1 = w.a := by
        exact_mod_cast (by omega : w.a - (Λ.k21 + Λ'.k22 + 1) + Λ.k21 + Λ'.k22 + 1 = w.a)
      have : (Λ.k22 : ℝ) = w.b := by exact_mod_cast hk22
      exact racahTilde_eq_zero_of_cancel_alpha (k := w.a - (Λ.k21 + Λ'.k22 + 1)) hn hx
        (by linarith) (by linarith) (by rw [d31_21_eq]; omega)
    · have hk11 : Λ.k11 = 0 := by have := Λ.hk22; omega
      have : (Λ.k11 : ℝ) = 0 := by exact_mod_cast hk11
      exact racahTilde_eq_zero_of_cancel_gamma (k := Λ'.k21) hn hx
        (by linarith) (by linarith) (by rw [d31_21_eq]; have := Λ'.hk22; omega)
private theorem tauMat_21_rhs1_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a) :
    (if h3 : Λ'.k21 + 1 ≤ w.a then gtMat w 2 1 Λ' (sh21 Λ' h3) * tauMat w (sh21 Λ' h3) Λ else 0) =
    -(rBase w Λ' Λ * (((Λ'.d31_21 : ℝ) / (2 * (Λ'.d31_21 : ℝ) + rG Λ + rD Λ + 1)) *
      racahTilde (Λ.d31_21 : ℤ) ((Λ'.d31_21 : ℤ) - 1) (rA w) (rB Λ - 1) (rG Λ) (rD Λ + 1))) := by
  by_cases h3 : Λ'.k21 + 1 ≤ w.a
  · have hg : gtMat w 2 1 Λ' (sh21 Λ' h3) = (((Λ'.k21 + 1 : ℕ) : ℝ) *
        ((Λ'.k21 + w.b + 2 : ℕ) : ℝ) * ((Λ'.d21_11 + 1 : ℕ) : ℝ)) / ((Λ'.d21_22 + 2 : ℕ) : ℝ) := by
      simp only [gtMat_def]; rw [if_t (by dsimp [sh21]; omega)]; push_cast
      rw [ck21 Λ', cd21_11 Λ', cd21_22 Λ']
      simp only [sh21, l11_def, l21_def, l22_def, l32_def, l33_def]; push_cast; ring
    have hc : (sh21 Λ' h3).k22 + (sh21 Λ' h3).k11 = Λ.k22 + Λ.k11 ∧
        Λ.k21 + Λ.k22 + (sh21 Λ' h3).k21 = (sh21 Λ' h3).k11 + w.a := by dsimp [sh21]; omega
    rw [dp h3, tauMat_def, if_t hc, hg, show (sh21 Λ' h3).k21 = Λ'.k21 + 1 from rfl,
      show (sh21 Λ' h3).k22 = Λ'.k22 from rfl, show (sh21 Λ' h3).k11 = Λ'.k11 from rfl,
      tFactor_shift_k21_add w Λ' h3, four_term_dx_val hs1 hs2,
      (by ring : -(Λ.l21 + Λ.l22) - w.l31 - 1 = rD Λ + 1),
      (by simp [sh21, d31_21_eq]; have := Λ'.hk21; omega :
        ((sh21 Λ' h3).d31_21 : ℤ) = (Λ'.d31_21 : ℤ) - 1)]; field_simp
  · rw [dn h3, show Λ'.d31_21 = 0 by rw [d31_21_eq]; omega]; simp
private theorem tauMat_21_rhs2_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a) :
    (if h4 : Λ'.k22 + 1 ≤ w.b ∧ 1 ≤ Λ'.k11 then
      gtMat w 2 1 Λ' (sh22 Λ' h4) * tauMat w (sh22 Λ' h4) Λ else 0) =
    -(rBase w Λ' Λ * ((((Λ'.d31_21 : ℝ) + rG Λ + rD Λ + 1) /
      (2 * (Λ'.d31_21 : ℝ) + rG Λ + rD Λ + 1)) *
        racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (rA w) (rB Λ - 1) (rG Λ) (rD Λ + 1))) := by
  obtain ⟨_, _, _, _⟩ := gt_ctx Λ; obtain ⟨_, _, _, _⟩ := gt_ctx Λ'; obtain ⟨_, _, _⟩ := w_ctx w
  have ha32 := ca_d32 Λ'; have : (Λ'.k22 : ℝ) + Λ'.k11 = Λ.k22 + Λ.k11 := by exact_mod_cast hs1
  have : (Λ.k21 : ℝ) + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a := by exact_mod_cast hs2
  by_cases h4 : Λ'.k22 + 1 ≤ w.b ∧ 1 ≤ Λ'.k11
  · have hg : gtMat w 2 1 Λ' (sh22 Λ' h4) =
        ((Λ'.k11 : ℝ) * (Λ'.d32_22 : ℝ) * ((Λ'.k22 + 1 : ℕ) : ℝ)) / (Λ'.d21_22 : ℝ) := by
      simp only [gtMat_def]; rw [if_f (by dsimp [sh22]; omega), if_t (by dsimp [sh22]; omega)]
      push_cast; rw [ck11 Λ', cd32_22 Λ', ck22 Λ', cd21_22 Λ']
      simp only [sh22, l11_def, l21_def, l22_def, Nat.cast_sub h4.2]; push_cast; ring
    have hc : (sh22 Λ' h4).k22 + (sh22 Λ' h4).k11 = Λ.k22 + Λ.k11 ∧
        Λ.k21 + Λ.k22 + (sh22 Λ' h4).k21 = (sh22 Λ' h4).k11 + w.a := by dsimp [sh22]; omega
    have hxgd : (Λ'.d31_21 : ℝ) + rG Λ + rD Λ + 1 = -((w.a + Λ'.d32_22 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, ha32]; linarith
    rw [dp h4, tauMat_def, if_t hc, (by dsimp [sh22]; omega :
        ((sh22 Λ' h4).k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ) =
        ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) + 1), zpow_add₀ (by norm_num), zpow_one,
      show (sh22 Λ' h4).k21 = Λ'.k21 from rfl, show (sh22 Λ' h4).k22 = Λ'.k22 + 1 from rfl,
      show (sh22 Λ' h4).k11 = Λ'.k11 - 1 from rfl, tFactor_shift_k22_add_k11_sub w Λ' h4.1 h4.2,
      show (sh22 Λ' h4).d31_21 = Λ'.d31_21 from rfl,
      (by ring : -(Λ.l21 + Λ.l22) - w.l31 - 1 = rD Λ + 1), hg, four_term_dx_val hs1 hs2, hxgd]
    field_simp [(by rw [d21_22_eq]; exact Nat.cast_ne_zero.mpr (by omega) : (Λ'.d21_22 : ℝ) ≠ 0),
      (by rw [d32_22_eq]; exact Nat.cast_ne_zero.mpr (by omega) : (Λ'.d32_22 : ℝ) ≠ 0),
      (Nat.cast_ne_zero.mpr (by omega) : (Λ'.k11 : ℝ) ≠ 0)]
  · rw [dn h4]; obtain ⟨hn, hx⟩ := four_term_min_bounds Λ Λ' hs1
    rw [← show -(rG Λ + (rD Λ + 1) - rA w) - (rA w + (rB Λ - 1) - rG Λ) - 1 =
      -rB Λ - rD Λ - 1 by ring] at hn hx
    suffices h0 : racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (rA w) (rB Λ - 1) (rG Λ) (rD Λ + 1) =
        0 by rw [h0]; ring
    rw [racahTilde_swap_nx]; by_cases hk22' : Λ'.k22 = w.b
    · have hle1 : Λ'.k11 ≤ Λ.k21 := by have := Λ.hk11; have := Λ.hk22; omega
      have : ((Λ.k21 - Λ'.k11 : ℕ) : ℝ) + Λ'.k11 = Λ.k21 :=
        by exact_mod_cast Nat.sub_add_cancel hle1
      have : (Λ'.k22 : ℝ) = w.b := by exact_mod_cast hk22'
      exact racahTilde_eq_zero_of_cancel_alpha (k := Λ.k21 - Λ'.k11) hx hn
        (by linarith) (by linarith) (by rw [d31_21_eq]; omega)
    · have hk11' : Λ'.k11 = 0 := by have := Λ'.hk22; omega
      have : (Λ'.k11 : ℝ) = 0 := by exact_mod_cast hk11'
      exact racahTilde_eq_zero_of_cancel_gamma (k := Λ.k21) hx hn
        (by linarith) (by linarith) (by rw [d31_21_eq]; omega)

/-- Intertwining relation `τ Ψ_T(e₃₂) = e₃₂ τ` (0-based `(2, 1)`), proved via the four-term
Racah contiguity relation `eq:quatre_racah` (`racahTilde_four_term_contiguity`). -/
theorem tauMat_intertwine_21 (w : Sl3Weight) :
    tauMat w * psiGtMat w rotT 2 1 = gtMat w 2 1 * tauMat w := by
  rw [psiGtMat_rotT_21, Matrix.mul_neg]; refine neg_eq_iff_eq_neg.mpr ?_
  rw [← sub_eq_zero, sub_neg_eq_add]; ext Λ' Λ
  rw [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply,
    sum_sh21_sh22 Λ _ (fun ν h1 h2 => by simp only [gtMat_def]; split_ifs <;> first
      | exact absurd (by ext <;> dsimp [sh21] <;> omega) (h1 (by have := ν.hk21; omega))
      | exact absurd (by ext <;> dsimp [sh22] <;> omega) (h2 ⟨by have := ν.hk22; omega, by omega⟩)
      | simp),
    dc (P := Λ.k21 + 1 ≤ w.a) (g := fun h1 => tauMat w Λ' (sh21 Λ h1) *
      ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1))) (fun _ => by simp [gtMat_def, sh21]),
    dc (P := Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11) (g := fun h2 => tauMat w Λ' (sh22 Λ h2) *
      ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)))
      (fun h => by simp [gtMat_def, sh22, Nat.sub_add_cancel h.2]),
    sum_sh21_sh22 Λ' _ (fun μ h1 h2 => by simp only [gtMat_def]; split_ifs <;> first
      | exact absurd (by ext <;> dsimp [sh21] <;> omega) (h1 (by have := μ.hk21; omega))
      | exact absurd (by ext <;> dsimp [sh22] <;> omega) (h2 ⟨by have := μ.hk22; omega, by omega⟩)
      | simp)]
  by_cases hsup : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 + 1 = Λ'.k11 + w.a
  · rcases hsup with ⟨hs1, hs2⟩
    rw [tauMat_21_lhs1_eq Λ' Λ hs1 hs2, tauMat_21_lhs2_eq Λ' Λ hs1 hs2,
      tauMat_21_rhs1_eq Λ' Λ hs1 hs2, tauMat_21_rhs2_eq Λ' Λ hs1 hs2]
    obtain ⟨hn, hx⟩ := four_term_min_bounds Λ Λ' hs1
    linear_combination rBase w Λ' Λ * racahTilde_four_term_contiguity Λ.d31_21 Λ'.d31_21 hn hx
      (by rw [four_term_dn_val]; exact neg_ne_zero.mpr (snz _))
      (by rw [four_term_dx_val hs1 hs2]; exact neg_ne_zero.mpr (snz _))
  · repeat rw [dz fun _ => by rw [tauMat_def,
      if_f fun hc => hsup (by dsimp [sh21, sh22] at hc; omega)]; ring]
    ring

/-! ### 3. Full `sl₃` Intertwining `IsChangeOfBasis w rotT (tauMat w)` -/
private theorem tauMat_intertwine_comm {w : Sl3Weight} {a b c d : Fin 3}
    (hab : tauMat w * psiGtMat w rotT a b = gtMat w a b * tauMat w)
    (hcd : tauMat w * psiGtMat w rotT c d = gtMat w c d * tauMat w) :
    tauMat w * (psiGtMat w rotT a b * psiGtMat w rotT c d - psiGtMat w rotT c d *
      psiGtMat w rotT a b) = (gtMat w a b * gtMat w c d - gtMat w c d * gtMat w a b) *
      tauMat w := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hab, hcd]
  simp only [Matrix.mul_assoc, hab, hcd]
private theorem tauMat_diag_intertwine (w : Sl3Weight) (i : Fin 3) :
    tauMat w * psiGtMat w rotT i i = gtMat w i i * tauMat w := by
  fin_cases i <;> dsimp <;>
    (try rw [psiGtMat_rotT_00]) <;> (try rw [psiGtMat_rotT_11]) <;> (try rw [psiGtMat_rotT_22]) <;>
    (ext Λ' Λ; simp only [Matrix.mul_apply, gtMat_def, ite_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte])
  · by_cases h1 : Λ'.l11 = Λ.l11 <;>
      first | (rw [h1]; ring) | simp [tauMat_eq_zero_of_ne_l11 w h1]
  · by_cases h2 : Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 <;>
      first | (rw [h2]; ring) | simp [tauMat_eq_zero_of_ne_sum2 w h2]
  · by_cases h1 : Λ'.l11 = Λ.l11
    · by_cases h2 : Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 <;>
        first | (rw [h2, ← h1]; ring) | simp [tauMat_eq_zero_of_ne_sum2 w h2]
    · simp [tauMat_eq_zero_of_ne_l11 w h1]

/-- The matrix `τ` satisfies the full `sl₃` intertwining relation `τ Ψ_T(e_{ij}) = e_{ij} τ`
for all generators `e_{ij}` (`eq:fond1`, Proposition `eq:tau`). -/
theorem tauMat_isChangeOfBasis (w : Sl3Weight) : IsChangeOfBasis w rotT (tauMat w) := by
  rw [isChangeOfBasis_iff]; intro i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    try first | exact tauMat_diag_intertwine w _ | exact tauMat_intertwine_02 w |
      exact tauMat_intertwine_10 w | exact tauMat_intertwine_21 w
  · have hc := tauMat_intertwine_comm (tauMat_intertwine_02 w) (tauMat_intertwine_21 w)
    rw [psiGtMat_rotT_02, psiGtMat_rotT_21, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub, ← neg_sub, gtMat_comm, gtMat_comm] at hc
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    rwa [← psiGtMat_rotT_01] at hc
  · have hc := tauMat_intertwine_comm (tauMat_intertwine_02 w) (tauMat_intertwine_10 w)
    rw [psiGtMat_rotT_02, psiGtMat_rotT_10, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub, ← neg_sub, gtMat_comm, gtMat_comm] at hc
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub, neg_neg] at hc
    rw [← neg_eq_iff_eq_neg.mpr (psiGtMat_rotT_12 w), Matrix.mul_neg, Matrix.neg_mul] at hc
    exact neg_inj.mp hc
  · have hc := tauMat_intertwine_comm (tauMat_intertwine_21 w) (tauMat_intertwine_10 w)
    simp only [psiGtMat_rotT_21, psiGtMat_rotT_10, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      gtMat_comm, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    rwa [← psiGtMat_rotT_20] at hc

/-! ### 4. Weighted Orthogonality and Two-Sided Inverse Identities -/
/-- Weighted orthogonality of `τ` (`eq:ortho`), derived from `tauMat_isChangeOfBasis` and
Schur's criterion at the highest-weight column `Sl3GTPattern.highest w`. -/
theorem tauMat_isWeightedOrthogonal (w : Sl3Weight) : IsWeightedOrthogonal w (tauMat w) := by
  set H := Sl3GTPattern.highest w; set HT := Sl3GTPattern.highestT w
  refine isWeightedOrthogonal_of_isChangeOfBasis_of_col (tauMat_isChangeOfBasis w) H ?_
  have huniq : ∀ Λ' : Sl3GTPattern w, Λ' ≠ HT → tauMat w Λ' H = 0 := fun Λ' hne => by
    rw [tauMat_def]; refine if_f fun ⟨h1, h2⟩ => hne ?_
    have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11
    simp only [H, Sl3GTPattern.highest_k21, Sl3GTPattern.highest_k22,
      Sl3GTPattern.highest_k11] at h1 h2; ext <;> simp [HT] <;> omega
  rw [sum_eq_single HT (fun Λ' _ hne => by simp [huniq Λ' hne]) (absurd (mem_univ _))]
  have ht_val : tFactor w w.a 0 (w.a + w.b) = (w.b.factorial : ℝ) := by
    rw [tFactor_def, (by omega : w.a + (w.b - 0) + 1 = w.a + w.b + 1), (by omega : w.a + w.b -
      (0 + (w.a + w.b)) = 0), Nat.sub_zero, Nat.sub_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, Nat.factorial_succ]; push_cast; field_simp
  have hnorm_hi : gtNormSq w H = (w.a.factorial : ℝ) ^ 2 * (w.b.factorial : ℝ) ^ 2 *
      ((w.a + w.b + 1).factorial : ℝ) ^ 2 := by
    simp only [H, gtNormSq_def, d21_11_eq, d31_21_eq, d32_22_eq, d21_22_eq,
      Sl3GTPattern.highest_k21, Sl3GTPattern.highest_k22, Sl3GTPattern.highest_k11, Nat.sub_self,
      Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Nat.factorial_succ w.a]
    push_cast; field_simp
  have hprod_ht := gtNormSq_mul_tFactor w HT; simp only [HT, Sl3GTPattern.highestT_k21,
    Sl3GTPattern.highestT_k22, Sl3GTPattern.highestT_k11, zero_add, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, mul_one] at hprod_ht
  have hS : ((-1 : ℝ) ^ ((HT.k22 : ℤ) - (H.k21 : ℤ) - (w.b : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; norm_num
  rw [tauMat_def, if_t (by simp [H, HT]; omega), racahTilde_gt_eq_terminating4F3One w H HT
      (by simp [H, HT, add_comm]), (by simp [H, d31_21_eq] : H.d31_21 = 0),
    Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_zero, mul_one]
  simp only [HT, Sl3GTPattern.highestT_k21, Sl3GTPattern.highestT_k22, Sl3GTPattern.highestT_k11]
  trans (gtNormSq w HT * tFactor w w.a 0 (w.a + w.b)) * tFactor w w.a 0 (w.a + w.b) *
      ((-1 : ℝ) ^ ((HT.k22 : ℤ) - (H.k21 : ℤ) - (w.b : ℤ))) ^ 2
  · simp only [HT, Sl3GTPattern.highestT_k22]; ring
  · rw [hprod_ht, ht_val, hS, hnorm_hi]; ring

/-- Left inverse identity `τ⁻¹ τ = 1`. -/
theorem tauInvMat_mul_tauMat (w : Sl3Weight) : tauInvMat w * tauMat w = 1 := by
  rw [tauInvMat_eq_weightedStar, ← isWeightedOrthogonal_iff_weightedStar_mul]
  exact tauMat_isWeightedOrthogonal w

/-- Right inverse identity `τ τ⁻¹ = 1`. -/
theorem tauMat_mul_tauInvMat (w : Sl3Weight) : tauMat w * tauInvMat w = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (tauInvMat_mul_tauMat w)

/-! ### 5. Three-Term Recurrence `eq:recN`, Proposition `prop_tau`, and Symmetric Corollaries -/
/-- Coefficient `A_Λ` in the three-term Racah recurrence `eq:recN` (line 701). -/
def racahRecA (w : Sl3Weight) (Λ : Sl3GTPattern w) : ℝ :=
  (Λ.l21 - w.l32) * (w.l31 - Λ.l22 + 1) * (Λ.l21 - Λ.l11) * (Λ.l21 - w.l33 + 1) /
    ((Λ.l21 - Λ.l22 + 1) * (Λ.l21 - Λ.l22))
/-- Coefficient `C_Λ` in the three-term Racah recurrence `eq:recN` (line 702). -/
def racahRecC (w : Sl3Weight) (Λ : Sl3GTPattern w) : ℝ :=
  (Λ.l11 - Λ.l22 + 1) * (Λ.l22 - w.l33) * (w.l32 - Λ.l22 + 1) * (w.l31 - Λ.l21) /
    ((Λ.l21 - Λ.l22 + 1) * (Λ.l21 - Λ.l22 + 2))
theorem racahRecA_def (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    racahRecA w Λ = (Λ.l21 - w.l32) * (w.l31 - Λ.l22 + 1) * (Λ.l21 - Λ.l11) *
      (Λ.l21 - w.l33 + 1) / ((Λ.l21 - Λ.l22 + 1) * (Λ.l21 - Λ.l22)) := by rfl
theorem racahRecC_def (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    racahRecC w Λ = (Λ.l11 - Λ.l22 + 1) * (Λ.l22 - w.l33) * (w.l32 - Λ.l22 + 1) *
      (w.l31 - Λ.l21) / ((Λ.l21 - Λ.l22 + 1) * (Λ.l21 - Λ.l22 + 2)) := by rfl
private abbrev tauShiftA (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) : ℝ :=
  if h : 1 ≤ Λ.k21 ∧ Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11 ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
    tauMat w Λ' ⟨Λ.k21 - 1, Λ.k22 + 1, Λ.k11 - 1, (by have := Λ.hk21; omega), h.2.1,
      (by have := Λ.hk22; omega)⟩ else 0
private abbrev tauShiftC (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) : ℝ :=
  if h : Λ.k21 + 1 ≤ w.a ∧ 1 ≤ Λ.k22 then tauMat w Λ' ⟨Λ.k21 + 1, Λ.k22 - 1, Λ.k11 + 1, h.1,
    (by have := Λ.hk22; omega), (by have := Λ.hk11; have := Λ.hk22; omega)⟩ else 0
private def diagJTerm1 (w : Sl3Weight) (Λ : Sl3GTPattern w) : ℝ :=
  if Λ.k21 + 1 ≤ w.a then ((Λ.l21 + 1 - w.l32) * (Λ.l21 + 1 - w.l33 + 1) /
    (Λ.l21 - Λ.l22 + 2)) * ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) else 0
private def diagJTerm2 (w : Sl3Weight) (Λ : Sl3GTPattern w) : ℝ :=
  if Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
    ((w.l32 - Λ.l22) * (Λ.l22 - w.l33 + 1) / (Λ.l21 - Λ.l22)) *
      ((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) else 0
private def sh21_11 {w} (Λ : Sl3GTPattern w) (h : Λ.k21 + 1 ≤ w.a) : Sl3GTPattern w :=
  ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h, Λ.hk22, by have := Λ.hk11; omega⟩
private def sh22_0 {w} (Λ : Sl3GTPattern w)
    (h : Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22)) : Sl3GTPattern w :=
  ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h.1, by omega⟩
private def shM {w} (κ : Sl3GTPattern w) (h : 1 ≤ κ.k21 ∧ 1 ≤ κ.k11) : Sl3GTPattern w :=
  ⟨κ.k21 - 1, κ.k22, κ.k11 - 1, by have := κ.hk21; omega, κ.hk22, by have := κ.hk11; omega⟩
private def shN {w} (κ : Sl3GTPattern w) (h : 1 ≤ κ.k22) : Sl3GTPattern w :=
  ⟨κ.k21, κ.k22 - 1, κ.k11, κ.hk21, by have := κ.hk22; omega,
    by have := κ.hk11; have := κ.hk22; omega⟩
private theorem tauMat_mul_gtMat_20_apply (w : Sl3Weight) (Λ' κ : Sl3GTPattern w) :
    (tauMat w * gtMat w 2 0) Λ' κ =
      (if hA : 1 ≤ κ.k21 ∧ 1 ≤ κ.k11 then tauMat w Λ' (shM κ hA) *
        ((κ.l21 - w.l32) * (κ.l21 - w.l33 + 1) / (κ.l21 - κ.l22 + 1)) else 0) +
      (if hB : 1 ≤ κ.k22 then tauMat w Λ' (shN κ hB) *
        (-((w.l32 - κ.l22 + 1) * (κ.l22 - w.l33)) / (κ.l21 - κ.l22 + 1)) else 0) := by
  rw [Matrix.mul_apply, sum_two_dite _ (shM κ) (shN κ)
    (fun _ _ h => by have := congrArg Sl3GTPattern.k21 h; simp [shM, shN] at this; omega)
    (fun ν h1 h2 => by simp only [gtMat_def]; split_ifs <;> first
      | exact absurd (by ext <;> dsimp [shM] <;> omega) (h1 ⟨by omega, by omega⟩)
      | exact absurd (by ext <;> dsimp [shN] <;> omega) (h2 (by omega)) | simp)]
  exact congrArg₂ (· + ·) (dc fun h => by simp [gtMat_def, shM, Nat.sub_add_cancel h.1,
    Nat.sub_add_cancel h.2]) (dc fun h => by simp [gtMat_def, shN, Nat.sub_add_cancel h])
private theorem tauMat_20_02_term1 (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    (if h1 : Λ.k21 + 1 ≤ w.a then (tauMat w * gtMat w 2 0) Λ' (sh21_11 Λ h1) *
      gtMat w 0 2 (sh21_11 Λ h1) Λ else 0) =
    diagJTerm1 w Λ * tauMat w Λ' Λ - racahRecC w Λ * tauShiftC w Λ' Λ := by
  rw [diagJTerm1]; by_cases h1 : Λ.k21 + 1 ≤ w.a
  · rw [dp h1, if_t h1, tauMat_mul_gtMat_20_apply, dp (by dsimp [sh21_11]; omega),
      show shM (sh21_11 Λ h1) (by dsimp [sh21_11]; omega) = Λ by ext <;> simp [shM, sh21_11],
      (by simp [gtMat_def, sh21_11] : gtMat w 0 2 (sh21_11 Λ h1) Λ = (Λ.l11 - Λ.l22 + 1) *
        (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)),
      (by simp [sh21_11, l21_def]; ring : (sh21_11 Λ h1).l21 = Λ.l21 + 1),
      (by simp [sh21_11, l22_def] : (sh21_11 Λ h1).l22 = Λ.l22),
      (by ring : Λ.l21 + 1 - Λ.l22 + 1 = Λ.l21 - Λ.l22 + 2)]
    by_cases h22 : 1 ≤ Λ.k22 <;> dsimp only [tauShiftC]
    · rw [dp (by dsimp [sh21_11]; exact h22), dp ⟨h1, h22⟩, racahRecC_def,
        show shN (sh21_11 Λ h1) h22 = ⟨Λ.k21 + 1, Λ.k22 - 1, Λ.k11 + 1, h1,
          (by have := Λ.hk22; omega), (by have := Λ.hk11; have := Λ.hk22; omega)⟩ by
          ext <;> rfl]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    · rw [dn (by dsimp [sh21_11]; exact h22), dn (fun h => h22 h.2)]; simp [div_eq_mul_inv]; ring
  · dsimp only [tauShiftC]; rw [dn h1, if_f h1, dn (fun h => h1 h.1), racahRecC_def, (by
      have := Λ.hk21; simp [l31_def, l32_def, l21_def, show Λ.k21 = w.a by omega]; ring :
      w.l31 - Λ.l21 = 0)]; ring
private theorem tauMat_20_02_term2 (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    (if h2 : Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then (tauMat w * gtMat w 2 0)
      Λ' (sh22_0 Λ h2) * gtMat w 0 2 (sh22_0 Λ h2) Λ else 0) =
    -(racahRecA w Λ * tauShiftA w Λ' Λ) + diagJTerm2 w Λ * tauMat w Λ' Λ := by
  rw [diagJTerm2]; by_cases h2 : Λ.k22 + 1 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22)
  · have hg : gtMat w 0 2 (sh22_0 Λ h2) Λ = -((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) /
        (Λ.l21 - Λ.l22 + 1) := by
      have hc1 : ¬((sh22_0 Λ h2).k21 = Λ.k21 + 1 ∧ (sh22_0 Λ h2).k22 = Λ.k22 ∧
          (sh22_0 Λ h2).k11 = Λ.k11 + 1) := by dsimp [sh22_0]; omega
      rw [gtMat_def, if_f hc1]; simp [sh22_0]
    have hk2 : shN (sh22_0 Λ h2) (by dsimp [sh22_0]; omega) = Λ := by ext <;> simp [shN, sh22_0]
    have hsh : (sh22_0 Λ h2).l21 = Λ.l21 ∧ (sh22_0 Λ h2).l22 = Λ.l22 + 1 :=
      ⟨by simp [sh22_0, l21_def], by simp [sh22_0, l22_def]; ring⟩
    rw [dp h2, if_t h2, tauMat_mul_gtMat_20_apply]; by_cases h11 : 1 ≤ Λ.k21 ∧ 1 ≤ Λ.k11 <;>
      dsimp only [tauShiftA]
    · rw [dp (by dsimp [sh22_0]; exact h11), dp (by dsimp [sh22_0]; omega),
        dp ⟨h11.1, h2.1, h11.2, h2.2⟩, hk2, hg, racahRecA_def, hsh.1, hsh.2,
        (by ring : Λ.l21 - (Λ.l22 + 1) + 1 = Λ.l21 - Λ.l22),
        show shM (sh22_0 Λ h2) h11 = ⟨Λ.k21 - 1, Λ.k22 + 1, Λ.k11 - 1, (by have := Λ.hk21; omega),
          h2.1, (by have := h11.1; have := h2.1; have := h2.2; have := Λ.hk22; omega)⟩ by
          ext <;> rfl]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    · rw [dn (by dsimp [sh22_0]; exact h11), dp (by dsimp [sh22_0]; omega),
        dn (fun h => h11 ⟨h.1, h.2.2.1⟩), hk2, hg, hsh.1, hsh.2,
        (by ring : Λ.l21 - (Λ.l22 + 1) + 1 = Λ.l21 - Λ.l22)]; simp [div_eq_mul_inv]; ring
  · dsimp only [tauShiftA]; rw [dn h2, if_f h2, dn (fun h => h2 ⟨h.2.1, h.2.2.2⟩)]; ring
private theorem recN_diag_identity {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11) (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    racahRecA w Λ + racahRecC w Λ + diagJTerm1 w Λ + diagJTerm2 w Λ +
      (1 / 4 : ℝ) * ((Λ.l11 + Λ.l21 + Λ.l22) ^ 2 + 2 * (Λ.l11 + Λ.l21 + Λ.l22)) -
      (1 / 4 : ℝ) * (Λ'.l21 - Λ'.l22) * (Λ'.l21 - Λ'.l22 + 2) =
    (Λ'.l21 - w.l31) * (Λ'.l22 - w.l31 - 1) := by
  obtain ⟨_, _, _, _⟩ := gt_ctx Λ; obtain ⟨_, _, _, _⟩ := gt_ctx Λ'; obtain ⟨_, _, _⟩ := w_ctx w
  have : (Λ'.k22 : ℝ) + Λ'.k11 = Λ.k22 + Λ.k11 := by exact_mod_cast hs1
  have : (Λ.k21 : ℝ) + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := by exact_mod_cast hs2
  have hd_cast := cd21_22 Λ; have hl2' : Λ'.l22 = Λ.l11 - Λ.l21 - Λ.l22 - Λ'.l21 := by linarith
  have hdp : Λ.l21 - Λ.l22 + 1 ≠ 0 := by linarith [hd_cast ▸ Nat.cast_nonneg Λ.d21_22]
  have hd2 : Λ.l21 - Λ.l22 + 2 ≠ 0 := by linarith [hd_cast ▸ Nat.cast_nonneg Λ.d21_22]
  have hk1_eq : diagJTerm1 w Λ = ((Λ.l21 + 1 - w.l32) * (Λ.l21 + 1 - w.l33 + 1) /
      (Λ.l21 - Λ.l22 + 2)) * ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) := by
    rw [diagJTerm1]; split_ifs; · rfl
    · have := Λ.hk21
      rw [(by simp [l31_def, l32_def, show Λ.k21 = w.a by omega]; ring : w.l31 - Λ.l21 = 0)]; ring
  have hl33 : w.l33 = -w.l31 - w.l32 := by linarith
  rw [hk1_eq, racahRecA_def, racahRecC_def, diagJTerm2, hl33, hl2']
  by_cases hd0 : Λ.l21 - Λ.l22 = 0
  · have hdn : Λ.d21_22 = 0 := Nat.cast_eq_zero.mp (hd_cast.trans hd0)
    have h0 : Λ.k21 = 0 ∧ Λ.k22 = w.b ∧ Λ.k11 = 0 := by
      rw [d21_22_eq] at hdn; have := Λ.hk22; have := Λ.hk11; omega
    have hl21 : Λ.l21 = w.l32 := by simp [l21_def, h0.1]
    rw [if_f (fun h => by omega), hd0, mul_zero, div_zero, zero_add, add_zero, hl21,
      (by linarith : Λ.l22 = w.l32),
      (by rw [l11_def, h0.2.2, Nat.cast_zero]; linarith : Λ.l11 = w.l32)]
    field_simp [hdp, hd2]; ring
  · split_ifs with h2
    · field_simp [hd0, hdp, hd2]; ring
    · rcases (by have := Λ.hk22; have := Λ.hk11; omega :
          Λ.k22 = w.b ∨ Λ.k11 = Λ.k21 + (w.b - Λ.k22)) with hk | hk
      · have := cd32_22 Λ; rw [d32_22_eq, hk, Nat.sub_self, Nat.cast_zero] at this
        rw [(by linarith : w.l32 = Λ.l22)]; field_simp [hd0, hdp, hd2]; ring
      · have := cd21_11 Λ; rw [d21_11_eq, (by omega : Λ.k21 + (w.b - Λ.k22) - Λ.k11 = 0),
          Nat.cast_zero] at this
        field_simp [hd0, hdp, hd2]; rw [(by linarith : Λ.l21 = Λ.l11)]; ring

/-- Three-term Racah recurrence `eq:recN` (`rotation-su3_v2.tex`, lines 694–704), derived from
`tauMat_isChangeOfBasis` applied to the `sl₂` Casimir `uJ`. -/
theorem tauMat_recurrence_J (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    racahRecA w Λ * (if h : 1 ≤ Λ.k21 ∧ Λ.k22 + 1 ≤ w.b ∧ 1 ≤ Λ.k11 ∧
            Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
          tauMat w Λ' ⟨Λ.k21 - 1, Λ.k22 + 1, Λ.k11 - 1,
            by have := Λ.hk21; omega, h.2.1, by have := Λ.hk22; omega⟩ else 0) +
      (racahRecA w Λ + racahRecC w Λ) * tauMat w Λ' Λ +
      racahRecC w Λ * (if h : Λ.k21 + 1 ≤ w.a ∧ 1 ≤ Λ.k22 then
          tauMat w Λ' ⟨Λ.k21 + 1, Λ.k22 - 1, Λ.k11 + 1, h.1, by have := Λ.hk22; omega,
            by have := Λ.hk11; have := Λ.hk22; omega⟩ else 0) =
      (Λ'.l21 - w.l31) * (Λ'.l22 - w.l31 - 1) * tauMat w Λ' Λ := by
  change racahRecA w Λ * tauShiftA w Λ' Λ + (racahRecA w Λ + racahRecC w Λ) * tauMat w Λ' Λ +
    racahRecC w Λ * tauShiftC w Λ' Λ = _
  by_cases hsup : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a
  · rcases hsup with ⟨hs1, hs2⟩
    have hJ := isChangeOfBasis_gtUsl3Rep (tauMat_isChangeOfBasis w) (uJ ℝ)
    rw [psiR_rotT_uJ] at hJ; have hJe := congrFun (congrFun hJ Λ') Λ
    set D : Sl3GTPattern w → ℝ := fun P => P.l11 + P.l21 + P.l22
    have hH13 : gtMat w 0 0 - gtMat w 2 2 = diagonal D := by
      ext P Q; by_cases h : P = Q <;> simp [Matrix.sub_apply, gtMat_def, D, h]; ring
    have hd2 : ((4 : ℝ)⁻¹ • ((diagonal D) ^ 2 + (2 : ℝ) • diagonal D)) =
        diagonal fun P => (1 / 4 : ℝ) * (D P ^ 2 + 2 * D P) := by
      ext P Q; by_cases h : P = Q <;> simp [Matrix.smul_apply, Matrix.add_apply, sq,
        diagonal_mul_diagonal, h]
    rw [uJbar_def, map_add, map_smul, map_add, map_pow, map_smul, map_sub, map_mul,
      gtUsl3Rep_uE, gtUsl3Rep_uE, gtUsl3Rep_uE, gtUsl3Rep_uE, hH13, Matrix.mul_add, hd2,
      Matrix.add_apply, Matrix.mul_diagonal, mul_comm (tauMat w Λ' Λ), gtUsl3Rep_uJ,
      Matrix.diagonal_mul, ← Matrix.mul_assoc, Matrix.mul_apply, sum_two_dite _ (sh21_11 Λ)
        (sh22_0 Λ)
        (fun _ _ h => by have := congrArg Sl3GTPattern.k21 h; simp [sh21_11, sh22_0] at this)
        (fun κ h1 h2 => by simp only [gtMat_def]; split_ifs <;> first
          | exact absurd (by ext <;> dsimp [sh21_11] <;> omega) (h1 (by have := κ.hk21; omega))
          | exact absurd (by ext <;> dsimp [sh22_0] <;> omega)
              (h2 ⟨by have := κ.hk22; omega, by have := κ.hk11; have := κ.hk22; omega⟩)
          | simp), tauMat_20_02_term1, tauMat_20_02_term2] at hJe
    have hmul := congrArg (· * tauMat w Λ' Λ) (recN_diag_identity hs1 hs2)
    dsimp only [D] at hJe; simp only [add_mul, sub_mul] at hJe hmul ⊢; linarith [hJe, hmul]
  · dsimp only [tauShiftA, tauShiftC]; rw [tauMat_def, if_f hsup]
    repeat rw [dz fun _ => by rw [tauMat_def, if_f fun hc => hsup (by dsimp at hc; omega)]]
    ring

/-- Proposition `eq:tau` (`rotation-su3_v2.tex`, lines 747–764): `tauMat w` is a weighted
orthogonal change-of-basis matrix for `rotT`, admits the explicit Racah formula `tauMat_def`,
and is unique up to a global sign. -/
theorem prop_tau (w : Sl3Weight) :
    IsChangeOfBasis w rotT (tauMat w) ∧ IsWeightedOrthogonal w (tauMat w) ∧
      (∀ Λ' Λ : Sl3GTPattern w, tauMat w Λ' Λ =
        if Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a then
          tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
            (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
            racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ) (w.l32 - w.l31 - 1)
              (Λ.l21 + Λ.l22 + w.l33 - 1) (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1)
        else 0) ∧
      (∀ M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ,
        IsChangeOfBasis w rotT M → IsWeightedOrthogonal w M → M = tauMat w ∨ M = -tauMat w) :=
  ⟨tauMat_isChangeOfBasis w, tauMat_isWeightedOrthogonal w, tauMat_def w, fun _ hM hO =>
    isChangeOfBasis_eq_or_neg (tauMat_isChangeOfBasis w) (tauMat_isWeightedOrthogonal w) hM hO⟩

/-- Corollary `coro:symmetric_racah` (`eq:1row`, lines 892–898): explicit factorial formula
for `τ` on symmetric (one-row) representations (`w.b = 0`). -/
theorem coro_symmetric_racah_1row (w : Sl3Weight) (hw : w.IsSymmetric) (Λ' Λ : Sl3GTPattern w) :
    tauMat w Λ' Λ =
      if Λ'.l11 = Λ.l11 ∧ Λ.l21 + 2 * w.l32 = Λ'.l11 - Λ'.l21 ∧
          Λ'.l22 = w.l32 ∧ Λ.l22 = w.l32 then
        (-1 : ℝ) ^ (-(Λ.k21 : ℤ)) *
          ((Λ.k21.factorial : ℝ) / ((w.a + Λ.k11 - Λ.k21).factorial : ℝ)) else 0 := by
  have hb0 : w.b = 0 := (Sl3Weight.isSymmetric_iff w).mp hw
  have hk22 : Λ.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ.hk22)
  have hk22' : Λ'.k22 = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ Λ'.hk22)
  have hcond : (Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) ↔
      (Λ'.l11 = Λ.l11 ∧ Λ.l21 + 2 * w.l32 = Λ'.l11 - Λ'.l21 ∧ Λ'.l22 = w.l32 ∧
        Λ.l22 = w.l32) := by
    simp only [l11_def, l21_def, l22_def, l32_def, l33_def, hb0, hk22, hk22']; push_cast
    refine ⟨fun ⟨h1, h2⟩ => ⟨by rw [show Λ'.k11 = Λ.k11 by omega], by linarith
        [(by exact_mod_cast h2 : (Λ.k21 : ℝ) + Λ'.k21 = Λ'.k11 + w.a)], by ring, by ring⟩,
      fun ⟨h1, h2, _, _⟩ => ⟨Nat.cast_injective (R := ℝ) (by push_cast; linarith),
        Nat.cast_injective (R := ℝ) (by push_cast; linarith)⟩⟩
  rw [tauMat_def]; by_cases h1 :
      Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a
  · have := Λ.hk21; have := Λ.hk11
    rw [if_t h1, if_t (hcond.mp h1), racahTilde_symmetric_eval_factorial w hw Λ Λ' h1.1 h1.2,
      tFactor_def, (by omega : ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) = -(Λ.k21 : ℤ)),
      hk22', (by omega : Λ'.k11 = Λ.k11), (by omega : Λ'.k21 = w.a + Λ.k11 - Λ.k21), hb0]
    simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [(by omega : w.a + Λ.k11 - Λ.k21 - Λ.k11 = w.a - Λ.k21),
      (by omega : w.a - (w.a + Λ.k11 - Λ.k21) = Λ.k21 - Λ.k11),
      Nat.factorial_succ (w.a + Λ.k11 - Λ.k21),
      (by omega : w.a - Λ.k21 + Λ.k11 = w.a + Λ.k11 - Λ.k21)]; push_cast; field_simp
  · rw [if_f h1, if_f (mt hcond.mpr h1)]

/-- Corollary `coro:symmetric_racah` (`eq:2row`, lines 901–907): explicit factorial formula
for `τ` on dual-symmetric (two-row) representations (`w.a = 0`). -/
theorem coro_symmetric_racah_2row (w : Sl3Weight) (hw : w.IsDualSymmetric)
    (Λ' Λ : Sl3GTPattern w) :
    tauMat w Λ' Λ =
      if Λ'.l11 = Λ.l11 ∧ Λ.l11 - Λ.l22 - 2 * w.l31 = Λ'.l22 ∧
          Λ'.l21 = w.l31 ∧ Λ.l21 = w.l31 then
        (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (w.b : ℤ)) *
          ((Λ.k22.factorial : ℝ) / (Λ.k11.factorial : ℝ)) else 0 := by
  have ha0 : w.a = 0 := (Sl3Weight.isDualSymmetric_iff w).mp hw
  have hk21 : Λ.k21 = 0 := Nat.eq_zero_of_le_zero (ha0 ▸ Λ.hk21)
  have hk21' : Λ'.k21 = 0 := Nat.eq_zero_of_le_zero (ha0 ▸ Λ'.hk21)
  have hcond : (Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) ↔
      (Λ'.l11 = Λ.l11 ∧ Λ.l11 - Λ.l22 - 2 * w.l31 = Λ'.l22 ∧ Λ'.l21 = w.l31 ∧
        Λ.l21 = w.l31) := by
    simp only [l11_def, l21_def, l22_def, l31_def, l32_def, l33_def, ha0, hk21, hk21']
    push_cast; refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2, _, _⟩ => ?_⟩
    · have hk22 : (Λ.k22 : ℝ) = Λ'.k11 := by exact_mod_cast (by omega : Λ.k22 = Λ'.k11)
      have hk11 : (Λ'.k22 : ℝ) + Λ'.k11 = Λ.k22 + Λ.k11 := by exact_mod_cast h1
      exact ⟨by linarith, by linarith, by ring, by ring⟩
    · have h1n : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 :=
        Nat.cast_injective (R := ℝ) (by push_cast; linarith)
      have h2n : Λ.k11 = Λ'.k22 := Nat.cast_injective (R := ℝ) (by linarith); exact ⟨h1n, by omega⟩
  rw [tauMat_def]; by_cases h1 :
      Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a
  · have := Λ'.hk11
    rw [if_t h1, if_t (hcond.mp h1), racahTilde_gt_eq_terminating4F3One w Λ Λ' h1.1,
      (by rw [d31_21_eq, ha0, hk21] : Λ.d31_21 = 0), Hypergeometric.terminating4F3One_def,
      Hypergeometric.terminatingGeneralized_zero, mul_one, tFactor_def,
      (by omega : ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) = (Λ'.k22 : ℤ) - (w.b : ℤ)),
      hk21', ha0, (by omega : Λ'.k11 = Λ.k22), (by omega : Λ'.k22 = Λ.k11)]
    simp only [Nat.zero_add, Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    rw [(by omega : w.b - Λ.k11 - Λ.k22 = w.b - (Λ.k11 + Λ.k22)),
      Nat.factorial_succ (w.b - Λ.k11)]; push_cast; field_simp
  · rw [if_f h1, if_f (mt hcond.mpr h1)]

end
end
end Papers.arxiv_2308_12809
