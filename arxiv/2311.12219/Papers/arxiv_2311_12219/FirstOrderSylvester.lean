/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.CompanionBasis

import PaperLib.Analysis.Spectral.RiccatiDecoupling.NilpotentSylvester

/-!
# First-Order Sylvester Solutions, Deflated Derivative `\Delta`, and Dual Companion Basis

Formalizes the closed-form solutions of the first-order standard and generalized nilpotent
Sylvester equations for `X_1'(0)` and `X_2'(0)` when `\rho \ge 2` (`0 < ρ.1`), the closed-form
derivative `\Delta = \wh\Theta_\rho'(0)` (`firstOrderDelta` with repaired
`\wh B_{\rho 2}^{(\rho\rho)}`), the left/dual companion basis characterization `\wt\Psi_\rho`
(`jordanCompanionDual`), and the `2 \times 2` block factorization `(\ref{factheta})` of
`\Delta_{11}, \Delta_{12}, \Delta_{21}, \Delta_{22}` for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Section 4, `lines 1795-2001`).

## Formalization Notes

In `line 1951` (`arXiv:2311.12219`), the second summand of `\wh B_{\rho 2}^{(\rho\rho)}` is printed
with an unhatted factor `B_{\rho 1}^{(\rho,\rho-1)} B_{\rho-1,1}^{(\rho-1,\rho)} S_\rho^{-1}`.
Expanding `V_{21} X_1'(0) + V_{23} X_2'(0)` requires the hatted factor
`B_{\rho 1}^{(\rho,\rho-1)} \wh B_{\rho-1,1}^{(\rho-1,\rho)} S_\rho^{-1}` (`jordanHatBRho2`).
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix
open scoped Matrix

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-! ### 1. Right multiplication by `hatV22` and closed-form `firstOrderX1` -/

private lemma mul_hatV22_apply {α : Type*} {ρ : Fin k} (M : Matrix α (HatIdx2 s ρ) ℂ)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (r : α) (q : HatIdx2 s ρ) :
    (M * hatV22 Ξ Ξc D ρ) r q =
      if q.sub.1 = 0 then ∑ v : Fin (s ρ), M r ⟨Fin.last ρ.1, v⟩ * jordanS Ξ Ξc D ρ ρ v q.rep
      else M r ⟨⟨q.sub.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.sub.isLt⟩, q.rep⟩ := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
    M r ⟨x.1, x.2⟩ * hatV22 Ξ Ξc D ρ ⟨x.1, x.2⟩ q) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]; by_cases hq : q.sub.1 = 0
  · simp only [hq, ↓reduceIte]; rw [Finset.sum_eq_single (Fin.last ρ.1)]
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [hatV22_apply, jordanTheta_apply, hq]
    · exact fun l _ hl ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [hatV22_apply, jordanTheta_apply, hq, show l.1 ≠ ρ.1 from fun h ↦ hl (Fin.ext h)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp only [hq, ↓reduceIte]; have hq_pos : 0 < q.sub.1 := Nat.pos_of_ne_zero hq
    let lPrev : Fin (ρ.1 + 1) := ⟨q.sub.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.sub.isLt⟩
    rw [Finset.sum_eq_single lPrev]
    · rw [Finset.sum_eq_single q.rep]
      · simp [hatV22_apply, jordanTheta_apply, lPrev, Nat.sub_add_cancel hq_pos]
      · exact fun v _ hv ↦ by
          simp [hatV22_apply, jordanTheta_apply, lPrev, Nat.sub_add_cancel hq_pos, hv]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact fun l _ hl ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [hatV22_apply, jordanTheta_apply, hq,
          show l.1 + 1 ≠ q.sub.1 from fun h ↦ hl (Fin.ext (by simp [lPrev]; omega))]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Closed-form derivative `X_1'(0)` solving `V_{11} X_1'(0) - X_1'(0) \Theta_\rho + E_{12} = 0`
(`lines 1803-1811`). -/
noncomputable def firstOrderX1 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦ if p.blk.1.1 + 1 = ρ.1 ∧ p.sub.1 + 1 = q.sub.1 then
    (jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.rep q.rep else 0

/-- Definitional unfolding of `firstOrderX1`. -/
theorem firstOrderX1_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : firstOrderX1 Ξ Ξc D ρ = Matrix.of fun p q ↦
      if p.blk.1.1 + 1 = ρ.1 ∧ p.sub.1 + 1 = q.sub.1 then
        (jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.rep q.rep
      else 0 := by rfl

/-- Entrywise formula for `firstOrderX1`. -/
@[simp, grind =]
theorem firstOrderX1_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx1 s ρ) (q : HatIdx2 s ρ) :
    firstOrderX1 Ξ Ξc D ρ p q = if p.blk.1.1 + 1 = ρ.1 ∧ p.sub.1 + 1 = q.sub.1 then
      (jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) p.rep q.rep
    else 0 := by rfl

/-- `firstOrderX1` solves `V_{11} X_1'(0) - X_1'(0) \Theta_\rho + E_{12} = 0` (`line 1798`). -/
theorem sylvester_firstOrderX1 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hW : IsUnit (jordanW Ξ Ξc D ρ))
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    hatV11 s ρ * firstOrderX1 Ξ Ξc D ρ - firstOrderX1 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ +
      hatEV12 Ξ Ξc D ρ = 0 := by
  have hS : IsUnit (jordanS Ξ Ξc D ρ ρ) := (isUnit_jordanS_iff_of_isUnit hWSucc).mpr hW
  ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, mul_hatV22_apply,
    hatEV12_apply]
  by_cases hblk : p.blk.1.1 + 1 = ρ.1
  · by_cases hlast : p.sub.1 + 1 = ρ.1
    · have hp_last : p.sub = Fin.last p.blk.1.1 := Fin.ext (by simp; omega)
      have hlhs1 : (hatV11 s ρ * firstOrderX1 Ξ Ξc D ρ) p q = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hatV11_apply]; split_ifs with hc
        · exfalso; have := r.sub.isLt; have := congrArg Fin.val hc.1; omega
        · simp
      rw [hlhs1]; by_cases hq0 : q.sub.1 = 0
      · simp only [hq0, ↓reduceIte, hblk, hp_last, and_self, zero_sub, firstOrderX1_apply,
          Fin.val_last]
        change -(((jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ *
            (jordanS Ξ Ξc D ρ ρ)⁻¹) * jordanS Ξ Ξc D ρ ρ) p.rep q.rep) + _ = 0
        rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS),
          Matrix.mul_one, neg_add_cancel]
      · simp [hq0, firstOrderX1_apply, show p.sub.1 + 1 ≠ q.sub.1 - 1 by have := q.sub.isLt; omega]
    · have hp_not_last : p.sub ≠ Fin.last p.blk.1.1 := fun h ↦
        hlast (by have := congrArg Fin.val h; simp at this; omega)
      have hlhs1 : (hatV11 s ρ * firstOrderX1 Ξ Ξc D ρ) p q = if p.sub.1 + 2 = q.sub.1 then
          (jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ *
            (jordanS Ξ Ξc D ρ ρ)⁻¹) p.rep q.rep else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single
          ⟨p.blk, ⟨p.sub.1 + 1, by have := p.sub.isLt; omega⟩, p.rep⟩]
        · simp [hatV11_apply, firstOrderX1_apply, hblk, Nat.add_assoc]
        · intro r _ hr; rw [hatV11_apply]; split_ifs with hc
          · exfalso; apply hr; rcases p with ⟨⟨bp, hbp⟩, sp, up⟩; rcases r with ⟨⟨br, hbr⟩, sr, ur⟩
            obtain ⟨hb, hs, hu⟩ := hc; simp only at hb hs hu; subst hb
            exact congrArg₂ (HatIdx1.mk ⟨bp, hbp⟩) (Fin.ext hs.symm) (Fin.ext hu.symm)
          · simp
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [hlhs1]; by_cases hq0 : q.sub.1 = 0
      · simp [hq0, hlast, hp_not_last, firstOrderX1_apply]
      · simp [hq0, hp_not_last, firstOrderX1_apply, hblk,
          show p.sub.1 + 1 = q.sub.1 - 1 ↔ p.sub.1 + 2 = q.sub.1 by omega]
  · have hlhs1 : (hatV11 s ρ * firstOrderX1 Ξ Ξc D ρ) p q = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hatV11_apply]; split_ifs with hc
      · simp [firstOrderX1_apply, show r.blk.1.1 + 1 ≠ ρ.1 by have := congrArg Fin.val hc.1; omega]
      · simp
    rw [hlhs1]; by_cases hq0 : q.sub.1 = 0 <;> simp [hq0, hblk, firstOrderX1_apply]

/-- Nilpotent Sylvester uniqueness identifies `X₁'` with `firstOrderX1`. -/
theorem deriv_deflatingX1_eq_firstOrderX1 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {X₁' : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ}
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hX₁ : hatV11 s ρ * X₁' - X₁' * hatV22 Ξ Ξc D ρ + hatEV12 Ξ Ξc D ρ = 0) :
    X₁' = firstOrderX1 Ξ Ξc D ρ := by
  refine (existsUnique_sylvester_sub_of_isNilpotent_left (isNilpotent_hatV11 s ρ)
    ((isUnit_hatV22_iff Ξ Ξc D ρ).mpr (isUnit_jordanTheta_of_isUnit_W hW hWSucc))
    (-hatEV12 Ξ Ξc D ρ)).unique ?_ ?_ <;> rw [eq_neg_iff_add_eq_zero]
  exacts [hX₁, sylvester_firstOrderX1 hW hWSucc]

/-! ### 2. Closed-form generalized Sylvester solution `firstOrderX2` -/

/-- Right-hand block `\wt C` in `W_{\rho+1} \wh X_\rho = z [0\ \ \wt C\ \ 0\ \dots\ 0]`
(`lines 1880-1888`, valid for `0 < ρ.1`). -/
noncomputable def jordanWtC (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (TailSuccTopIdx s ρ) (Fin (s ρ)) ℂ :=
  Matrix.of fun p v ↦
    (if p.1.1.1 = ρ.1 + 1 then (jordanGBlock Ξ Ξc D ρ p.1 ρ * jordanS Ξ Ξc D ρ ρ) p.2 v else 0) -
      jordanHatB Ξ Ξc D ρ p.1.1
        ⟨p.1.1.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt (lt_trans hρ p.1.2) Nat.one_pos)⟩ ρ p.2 v -
      jordanB Ξ Ξc D p.1.1 ρ (Fin.last p.1.1.1) ⟨1, Nat.succ_lt_succ hρ⟩ p.2 v -
      ((Matrix.of fun p' q' : TailSuccTopIdx s ρ ↦ jordanB Ξ Ξc D p'.1.1 q'.1.1 (Fin.last p'.1.1.1)
        ⟨1, Nat.succ_lt_succ (lt_trans hρ q'.1.2)⟩ p'.2 q'.2) * jordanG Ξ Ξc D ρ ρ) p v

/-- Definitional unfolding of `jordanWtC`. -/
theorem jordanWtC_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : jordanWtC Ξ Ξc D ρ hρ = Matrix.of fun p v ↦
      (if p.1.1.1 = ρ.1 + 1 then (jordanGBlock Ξ Ξc D ρ p.1 ρ * jordanS Ξ Ξc D ρ ρ) p.2 v else 0) -
        jordanHatB Ξ Ξc D ρ p.1.1
          ⟨p.1.1.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt (lt_trans hρ p.1.2) Nat.one_pos)⟩ ρ p.2 v -
        jordanB Ξ Ξc D p.1.1 ρ (Fin.last p.1.1.1) ⟨1, Nat.succ_lt_succ hρ⟩ p.2 v -
        ((Matrix.of fun p' q' : TailSuccTopIdx s ρ ↦
          jordanB Ξ Ξc D p'.1.1 q'.1.1 (Fin.last p'.1.1.1)
            ⟨1, Nat.succ_lt_succ (lt_trans hρ q'.1.2)⟩ p'.2 q'.2) * jordanG Ξ Ξc D ρ ρ) p v := by
  rfl

/-- Entrywise formula for `jordanWtC`. -/
@[simp, grind =]
theorem jordanWtC_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (p : TailSuccTopIdx s ρ) (v : Fin (s ρ)) :
    jordanWtC Ξ Ξc D ρ hρ p v =
      (if p.1.1.1 = ρ.1 + 1 then (jordanGBlock Ξ Ξc D ρ p.1 ρ * jordanS Ξ Ξc D ρ ρ) p.2 v else 0) -
        jordanHatB Ξ Ξc D ρ p.1.1
          ⟨p.1.1.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt (lt_trans hρ p.1.2) Nat.one_pos)⟩ ρ p.2 v -
        jordanB Ξ Ξc D p.1.1 ρ (Fin.last p.1.1.1) ⟨1, Nat.succ_lt_succ hρ⟩ p.2 v -
        ((Matrix.of fun p' q' : TailSuccTopIdx s ρ ↦
          jordanB Ξ Ξc D p'.1.1 q'.1.1 (Fin.last p'.1.1.1)
            ⟨1, Nat.succ_lt_succ (lt_trans hρ q'.1.2)⟩ p'.2 q'.2) * jordanG Ξ Ξc D ρ ρ) p v := by
  rfl

/-- Solved block `\wh C = W_{\rho+1}^{-1} \wt C` (`line 1893`). -/
noncomputable def jordanHatC (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (TailSuccTopIdx s ρ) (Fin (s ρ)) ℂ :=
  (jordanWSucc Ξ Ξc D ρ)⁻¹ * jordanWtC Ξ Ξc D ρ hρ

/-- Definitional unfolding of `jordanHatC`. -/
theorem jordanHatC_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    jordanHatC Ξ Ξc D ρ hρ = (jordanWSucc Ξ Ξc D ρ)⁻¹ * jordanWtC Ξ Ξc D ρ hρ := by rfl

/-- Combined block `C = \wh C + G_{\rho-1}^{(\rho)} \wh B_{\rho-1,1}^{(\rho-1,\rho)} S_\rho^{-1}`
(`(\ref{defr})`, `line 1929`). -/
noncomputable def jordanFirstOrderC (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (TailSuccTopIdx s ρ) (Fin (s ρ)) ℂ :=
  let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
  jordanHatC Ξ Ξc D ρ hρ +
    jordanG Ξ Ξc D ρ ρPrev * jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹

/-- Definitional unfolding of `jordanFirstOrderC`. -/
theorem jordanFirstOrderC_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : jordanFirstOrderC Ξ Ξc D ρ hρ =
      let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
      jordanHatC Ξ Ξc D ρ hρ + jordanG Ξ Ξc D ρ ρPrev *
        jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ := by rfl

/-- Closed-form derivative `X_2'(0)` solving the generalized Sylvester equation for `0 < ρ.1`
(`lines 1843-1893`). -/
noncomputable def firstOrderX2 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p with
  | .inl p' => if q.sub.1 = 1 then jordanHatC Ξ Ξc D ρ hρ p' q.rep else 0
  | .inr ⟨i, l, u⟩ =>
      if i.1.1 = ρ.1 + 1 then
        if l.1 < ρ.1 then if q.sub.1 = l.1 + 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
        else if q.sub.1 = 0 then (jordanGBlock Ξ Ξc D ρ i ρ * jordanS Ξ Ξc D ρ ρ -
          jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ) u q.rep else 0
      else if l.1 = 0 then if q.sub.1 = 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
      else if l.1 + 1 = i.1.1 ∧ q.sub.1 = 0 then -jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
      else 0

/-- Definitional unfolding of `firstOrderX2`. -/
theorem firstOrderX2_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    firstOrderX2 Ξ Ξc D ρ hρ = Matrix.of fun p q ↦ match p with
    | .inl p' => if q.sub.1 = 1 then jordanHatC Ξ Ξc D ρ hρ p' q.rep else 0
    | .inr ⟨i, l, u⟩ =>
        if i.1.1 = ρ.1 + 1 then
          if l.1 < ρ.1 then if q.sub.1 = l.1 + 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
          else if q.sub.1 = 0 then (jordanGBlock Ξ Ξc D ρ i ρ * jordanS Ξ Ξc D ρ ρ -
            jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ) u q.rep else 0
        else if l.1 = 0 then if q.sub.1 = 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
        else if l.1 + 1 = i.1.1 ∧ q.sub.1 = 0 then -jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
        else 0 := by rfl

/-- Evaluation of `firstOrderX2` on top rows `.inl p'`. -/
@[simp, grind =]
theorem firstOrderX2_apply_inl (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (p' : TailSuccTopIdx s ρ) (q : HatIdx2 s ρ) :
    firstOrderX2 Ξ Ξc D ρ hρ (.inl p') q =
      if q.sub.1 = 1 then jordanHatC Ξ Ξc D ρ hρ p' q.rep else 0 := by rfl

/-- Evaluation of `firstOrderX2` on bottom rows `.inr p'`. -/
@[simp, grind =]
theorem firstOrderX2_apply_inr (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1)
    (i : { i : Fin k // ρ < i }) (l : Fin i.1.1) (u : Fin (s i.1)) (q : HatIdx2 s ρ) :
    firstOrderX2 Ξ Ξc D ρ hρ (.inr ⟨i, l, u⟩) q =
      if i.1.1 = ρ.1 + 1 then
        if l.1 < ρ.1 then if q.sub.1 = l.1 + 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
        else if q.sub.1 = 0 then (jordanGBlock Ξ Ξc D ρ i ρ * jordanS Ξ Ξc D ρ ρ -
          jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ) u q.rep else 0
      else if l.1 = 0 then if q.sub.1 = 1 then jordanGBlock Ξ Ξc D ρ i ρ u q.rep else 0
      else if l.1 + 1 = i.1.1 ∧ q.sub.1 = 0 then -jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
      else 0 := by rfl

private lemma firstOrderX2_inr_of_le_diff {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1) {i : { i : Fin k // ρ < i }} {l : Fin i.1.1}
    (hl : l.1 + 1 ≤ i.1.1 - ρ.1) (u : Fin (s i.1)) (q : HatIdx2 s ρ) :
    firstOrderX2 Ξ Ξc D ρ hρ (.inr ⟨i, l, u⟩) q =
      if l.1 = 0 ∧ q.sub.1 = 1 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0 := by
  rw [firstOrderX2_apply_inr]; have hi : ρ.1 < i.1.1 := i.2
  by_cases hi1 : i.1.1 = ρ.1 + 1
  · simp [hi1, show l.1 = 0 by omega, hρ, jordanGBlock_apply]
  · by_cases hl0 : l.1 = 0 <;> simp [hi1, hl0, show l.1 + 1 ≠ i.1.1 by omega, jordanGBlock_apply]

private lemma sum_hatIdx3Bot_firstOrderX2 {α : Type*} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1)
    (M : α → HatIdx3Bot s ρ → ℂ) (F : α → TailSuccTopIdx s ρ → ℂ)
    (hvan : ∀ p (j : { i : Fin k // ρ < i }) (m : Fin j.1.1) (v : Fin (s j.1)),
      ¬ (m.1 + 1 ≤ j.1.1 - ρ.1) → M p ⟨j, m, v⟩ = 0)
    (h0 : ∀ p (j : { i : Fin k // ρ < i }) (v : Fin (s j.1)),
      M p ⟨j, ⟨0, lt_trans hρ j.2⟩, v⟩ = F p ⟨j, v⟩) (p : α) (q : HatIdx2 s ρ) :
    (∑ x : HatIdx3Bot s ρ, M p x * firstOrderX2 Ξ Ξc D ρ hρ (.inr x) q) =
      if q.sub.1 = 1 then (Matrix.of F * jordanG Ξ Ξc D ρ ρ) p q.rep else 0 := by
  refine (Fintype.sum_equiv (hatIdx3BotEquiv s ρ) _ (fun x ↦
    M p ⟨x.1, x.2.1, x.2.2⟩ * firstOrderX2 Ξ Ξc D ρ hρ (.inr ⟨x.1, x.2.1, x.2.2⟩) q)
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma]; by_cases hq1 : q.sub.1 = 1
  · simp only [hq1, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, lt_trans hρ j.2⟩ : Fin j.1.1)]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [firstOrderX2_inr_of_le_diff hρ (Nat.succ_le_of_lt (Nat.sub_pos_of_lt j.2)), h0]
      simp [hq1]
    · intro m _ hm0; refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hle : m.1 + 1 ≤ j.1.1 - ρ.1
      · rw [firstOrderX2_inr_of_le_diff hρ hle]; simp [show m.1 ≠ 0 from fun h ↦ hm0 (Fin.ext h)]
      · simp [hvan p j m v hle]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp only [hq1, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hle : m.1 + 1 ≤ j.1.1 - ρ.1
    · rw [firstOrderX2_inr_of_le_diff hρ hle]; simp [hq1]
    · simp [hvan p j m v hle]

private lemma expScaleL_castSucc_eq_rho_iff {ρ : Fin k} (hρ : 0 < ρ.1)
    (i : { i : Fin k // ρ < i }) (l : Fin i.1.1) :
    expScaleL ρ i.1 l.castSucc = ρ.1 ↔ l.1 + 1 = i.1.1 := by
  rw [expScaleL_def, Fin.val_castSucc]; have := i.2; have := l.isLt; split_ifs <;> omega

private lemma hatV33_mul_inl {α : Type*} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (X : Matrix (HatIdx3 s ρ) α ℂ)
    (p : TailSuccTopIdx s ρ) (q : α) : (hatV33 Ξ Ξc D ρ * X) (.inl p) q =
      (∑ x : TailSuccTopIdx s ρ, jordanWSucc Ξ Ξc D ρ p x * X (.inl x) q) +
        ∑ x : HatIdx3Bot s ρ, hatZRight Ξ Ξc D ρ p x * X (.inr x) q := by
  rw [hatV33_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂]

private lemma hatV33_mul_inr {α : Type*} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (X : Matrix (HatIdx3 s ρ) α ℂ)
    (p : HatIdx3Bot s ρ) (q : α) : (hatV33 Ξ Ξc D ρ * X) (.inr p) q = X (.inr p) q := by
  rw [hatV33_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single p (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp

private lemma hatU33_mul_inl {α : Type*} {ρ : Fin k} (hρ : 0 < ρ.1)
    (X : Matrix (HatIdx3 s ρ) α ℂ) (p : TailSuccTopIdx s ρ) (q : α) :
    (hatU33 s ρ * X) (.inl p) q =
      X (.inr ⟨p.1, ⟨p.1.1.1 - 1, Nat.sub_lt (lt_trans hρ p.1.2) Nat.one_pos⟩, p.2⟩) q := by
  rcases p with ⟨⟨ip, hip⟩, up⟩
  let mLast : Fin ip.1 := ⟨ip.1 - 1, Nat.sub_lt (lt_trans hρ hip) Nat.one_pos⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (.inr ⟨⟨ip, hip⟩, mLast, up⟩)]
  · simp [hatU33_apply, mLast, Nat.sub_add_cancel (lt_trans hρ hip)]
  · intro x _ hx; rcases x with x | ⟨⟨ij, hij⟩, m, v⟩
    · simp [hatU33_apply]
    · rw [hatU33_apply]; dsimp only; split_ifs with hc
      · exfalso; apply hx; obtain ⟨hij_eq, hm_eq, hu_eq⟩ := hc; subst hij_eq
        have hmf : m = mLast := Fin.ext (by simp [mLast]; omega)
        subst hmf
        exact congrArg Sum.inr (congrArg (HatIdx3Bot.mk ⟨ip, hip⟩ _) (Fin.ext hu_eq.symm))
      · simp
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma hatU33_mul_inr {α : Type*} {ρ : Fin k} (X : Matrix (HatIdx3 s ρ) α ℂ)
    (i : { i : Fin k // ρ < i }) (l : Fin i.1.1) (u : Fin (s i.1)) (q : α) :
    (hatU33 s ρ * X) (.inr ⟨i, l, u⟩) q = if i.1.1 - ρ.1 ≤ l.1 then
      X (.inr ⟨i, ⟨l.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩, u⟩) q else 0 := by
  by_cases hge : i.1.1 - ρ.1 ≤ l.1
  · simp only [hge, ↓reduceIte]
    have hl_pos : 0 < l.1 := by have : ρ.1 < i.1.1 := i.2; omega
    let mPrev : Fin i.1.1 := ⟨l.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (.inr ⟨i, mPrev, u⟩)]
    · rw [hatU33_apply]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hge, (Nat.sub_add_cancel hl_pos).symm, rfl⟩ h,
        one_mul]
    · intro x _ hx; rcases x with x | ⟨⟨ij, hij⟩, m, v⟩
      · simp [hatU33_apply]
      · rcases i with ⟨ii, hii⟩; rw [hatU33_apply]; dsimp only; split_ifs with hc
        · exfalso; apply hx; obtain ⟨hij_eq, _, hm_eq, hu_eq⟩ := hc; subst hij_eq
          have hmf : m = mPrev := Fin.ext (by simp [mPrev]; omega)
          subst hmf
          exact congrArg Sum.inr (congrArg (HatIdx3Bot.mk ⟨ii, hii⟩ _) (Fin.ext hu_eq.symm))
        · simp
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp only [hge, ↓reduceIte]; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases x with x | ⟨⟨ij, hij⟩, m, v⟩
    · simp [hatU33_apply]
    · rcases i with ⟨ii, hii⟩; rw [hatU33_apply]; dsimp only; split_ifs with hc
      · exfalso; obtain ⟨rfl, hge', _, _⟩ := hc; exact hge hge'
      · simp

/-- `firstOrderX2` solves the generalized Sylvester equation for `X_2'(0)` when `0 < ρ.1`
(`line 1799`). -/
theorem genSylvester_firstOrderX2 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    hatV33 Ξ Ξc D ρ * firstOrderX2 Ξ Ξc D ρ hρ -
      hatU33 s ρ * firstOrderX2 Ξ Ξc D ρ hρ * hatV22 Ξ Ξc D ρ +
      (hatEV32 Ξ Ξc D 0 ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ) = 0 := by
  ext (p | ⟨i, l, u⟩) q
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, hatV33_mul_inl,
      mul_hatV22_apply, hatEU32_apply, zero_mul, Finset.sum_const_zero]
    have htop : (∑ x : TailSuccTopIdx s ρ,
        jordanWSucc Ξ Ξc D ρ p x * firstOrderX2 Ξ Ξc D ρ hρ (.inl x) q) =
        if q.sub.1 = 1 then jordanWtC Ξ Ξc D ρ hρ p q.rep else 0 := by
      by_cases hq1 : q.sub.1 = 1
      · simp only [hq1, ↓reduceIte, firstOrderX2_apply_inl]
        change (jordanWSucc Ξ Ξc D ρ * jordanHatC Ξ Ξc D ρ hρ) p q.rep = _
        rw [jordanHatC_def, ← Matrix.mul_assoc,
          mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hWSucc), Matrix.one_mul]
      · simp only [hq1, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [firstOrderX2_apply_inl, hq1]
    have hbot := sum_hatIdx3Bot_firstOrderX2 (Ξ := Ξ) (Ξc := Ξc) (D := D) hρ
      (hatZRight Ξ Ξc D ρ) (fun p' q' ↦ jordanB Ξ Ξc D p'.1.1 q'.1.1 (Fin.last p'.1.1.1)
        ⟨1, Nat.succ_lt_succ (lt_trans hρ q'.1.2)⟩ p'.2 q'.2)
      (fun p' j m v hle ↦ by simp [hatZRight_apply, hle])
      (fun p' j v ↦ by simp [hatZRight_apply, show 0 + 1 ≤ j.1.1 - ρ.1 by have := j.2; omega]) p q
    rw [htop, hbot, hatEV32_apply]; have hp_pos : 0 < p.1.1.1 := lt_trans hρ p.1.2
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte, Nat.zero_ne_one, zero_add, jordanSubHatB_apply, sub_zero,
        hatU33_mul_inl hρ]
      suffices ∀ v : Fin (s ρ), firstOrderX2 Ξ Ξc D ρ hρ
          (.inr ⟨p.1, ⟨p.1.1.1 - 1, Nat.sub_lt hp_pos Nat.one_pos⟩, p.2⟩) ⟨Fin.last ρ.1, v⟩ = 0 by
        simp [this]
      intro v; rw [firstOrderX2_apply_inr]; have hne0 : ρ.1 ≠ 0 := hρ.ne'
      by_cases hp1 : p.1.1.1 = ρ.1 + 1
      · simp [hp1, hne0]
      · simp [hp1, show p.1.1.1 - 1 ≠ 0 by have := p.1.2; omega, hne0]
    · simp only [hq0, ↓reduceIte, sub_zero, hatU33_mul_inl hρ]
      by_cases hq1 : q.sub.1 = 1
      · simp only [show q.sub = ⟨1, Nat.succ_lt_succ hρ⟩ from Fin.ext hq1, ↓reduceIte, and_true,
          Nat.sub_self, firstOrderX2_apply_inr, jordanWtC_apply, Fin.castSucc_mk, Matrix.sub_apply]
        have := p.1.2; split_ifs <;> first | omega | ring
      · simp only [hq1, ↓reduceIte, add_zero, zero_sub]; rw [firstOrderX2_apply_inr]
        have hne_prev : q.sub.1 - 1 ≠ 0 := by omega
        by_cases hp1 : p.1.1.1 = ρ.1 + 1
        · simp [hp1, hne_prev]
        · simp [hp1, show p.1.1.1 - 1 ≠ 0 by have := p.1.2; omega, hne_prev]
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, hatV33_mul_inr,
      mul_hatV22_apply, hatEV32_apply, expScaleL_castSucc_eq_rho_iff hρ]
    by_cases hge : i.1.1 - ρ.1 ≤ l.1
    · have hl_ne0 : l.1 ≠ 0 := (show 0 < l.1 by have : ρ.1 < i.1.1 := i.2; omega).ne'
      by_cases hq0 : q.sub.1 = 0
      · simp only [hq0, ↓reduceIte, hatU33_mul_inr, hge, hatEU32_apply, Fin.val_last, hρ.ne',
          and_false, zero_mul, Finset.sum_const_zero, sub_zero, true_and]
        by_cases hi1 : i.1.1 = ρ.1 + 1
        · by_cases hl_lt : l.1 < ρ.1
          · simp [firstOrderX2_apply_inr, hi1, hl_lt, hl_lt.ne, show l.1 - 1 < ρ.1 by omega, hq0,
              show ρ.1 ≠ l.1 - 1 + 1 by omega]
          · simp only [firstOrderX2_apply_inr, hi1, hl_lt, show l.1 - 1 < ρ.1 by
                have := l.isLt; omega, hq0, Fin.val_last, show l.1 - 1 + 1 = ρ.1 by
                have := l.isLt; omega, show l.1 + 1 = i.1.1 by have := l.isLt; omega,
              ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply]; ring
        · by_cases hlast : l.1 + 1 = i.1.1 <;> simp [firstOrderX2_apply_inr, hi1, hl_ne0,
            show l.1 - 1 ≠ 0 by have := i.2; omega, show l.1 - 1 + 1 ≠ i.1.1 by
              have := l.isLt; omega, hlast, hq0, hρ.ne']
      · simp only [hq0, ↓reduceIte, hatU33_mul_inr, hge, hatEU32_apply, hl_ne0, false_and, sub_zero]
        by_cases hi1 : i.1.1 = ρ.1 + 1
        · by_cases hl_lt : l.1 < ρ.1
          · simp [firstOrderX2_apply_inr, hi1, hl_lt, show l.1 - 1 < ρ.1 by omega,
              show q.sub.1 - 1 = l.1 - 1 + 1 ↔ q.sub.1 = l.1 + 1 by omega]
          · simp [firstOrderX2_apply_inr, hi1, hl_lt, show l.1 - 1 < ρ.1 by have := l.isLt; omega,
              hq0, show q.sub.1 - 1 ≠ l.1 - 1 + 1 by have := q.sub.isLt; have := l.isLt; omega]
        · by_cases hlast : l.1 + 1 = i.1.1 <;> simp [firstOrderX2_apply_inr, hi1, hl_ne0,
            show l.1 - 1 ≠ 0 by have := i.2; omega, show l.1 - 1 + 1 ≠ i.1.1 by
              have := l.isLt; omega, hlast, hq0]
    · rw [firstOrderX2_inr_of_le_diff hρ (by omega)]
      have hnot_last : l.1 + 1 ≠ i.1.1 := by omega
      by_cases hq0 : q.sub.1 = 0
      · simp [hq0, hatU33_mul_inr, hge, hnot_last, hatEU32_apply, hρ.ne']
      · simp only [hq0, ↓reduceIte, hatU33_mul_inr, hge, hnot_last, and_false, hatEU32_apply,
          show q.sub.1 - 1 = 0 ↔ q.sub.1 = 1 by omega, zero_sub]
        split_ifs <;> ring

/-- Generalized nilpotent Sylvester uniqueness identifies `X₂'` with `firstOrderX2` when
`0 < ρ.1`. -/
theorem deriv_deflatingX2_eq_firstOrderX2 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1) {X₂' : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hX₂ : hatV33 Ξ Ξc D ρ * X₂' - hatU33 s ρ * X₂' * hatV22 Ξ Ξc D ρ +
      (hatEV32 Ξ Ξc D 0 ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ) = 0) :
    X₂' = firstOrderX2 Ξ Ξc D ρ hρ := by
  have hV33 : IsUnit (hatV33 Ξ Ξc D ρ) := isUnit_hatV33 hWSucc
  have hNil : IsNilpotent (Ring.inverse (hatV33 Ξ Ξc D ρ) * hatU33 s ρ) := by
    rw [ring_inverse_eq_inv_of_isUnit hV33]; exact isNilpotent_hatV33_inv_mul_hatU33 hWSucc
  refine (existsUnique_genSylvester_of_isUnit_isNilpotent (B := hatV22 Ξ Ξc D ρ) hV33 hNil
    (-(hatEV32 Ξ Ξc D 0 ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ))).unique ?_ ?_ <;>
    rw [eq_neg_iff_add_eq_zero]
  exacts [hX₂, genSylvester_firstOrderX2 hρ hWSucc]

/-! ### 3. Closed-form `\Delta = \wh\Theta_\rho'(0)` (`firstOrderDelta`) -/

/-- Repaired bottom-second block `\wh B_{\rho 2}^{(\rho\rho)}` of `\Delta = \wh\Theta_\rho'(0)`
(`line 1951` repaired with hatted `\wh B_{\rho-1,1}^{(\rho-1,\rho)}`). -/
noncomputable def jordanHatBRho2 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ :=
  let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
  jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) ⟨1, Nat.succ_lt_succ hρ⟩ +
    jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 *
      jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ +
    jordanWTopRight Ξ Ξc D ρ * jordanFirstOrderC Ξ Ξc D ρ hρ +
    (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
      ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) * jordanG Ξ Ξc D ρ ρ

/-- Definitional unfolding of `jordanHatBRho2`. -/
theorem jordanHatBRho2_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : jordanHatBRho2 Ξ Ξc D ρ hρ =
      let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
      jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) ⟨1, Nat.succ_lt_succ hρ⟩ +
        jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 *
          jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ +
        jordanWTopRight Ξ Ξc D ρ * jordanFirstOrderC Ξ Ξc D ρ hρ +
        (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p.1.1 (Fin.last ρ.1)
          ⟨1, Nat.succ_lt_succ (lt_trans hρ p.1.2)⟩ u p.2) * jordanG Ξ Ξc D ρ ρ := by rfl

/-- Closed-form derivative `\Delta = \wh\Theta_\rho'(0)` for `0 < ρ.1` (`lines 1943-1947`). -/
noncomputable def firstOrderDelta (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
      jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ p.rep q.rep
    else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then jordanHatBRho2 Ξ Ξc D ρ hρ p.rep q.rep else 0

/-- Definitional unfolding of `firstOrderDelta`. -/
theorem firstOrderDelta_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    firstOrderDelta Ξ Ξc D ρ hρ = Matrix.of fun p q ↦
      if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ p.rep q.rep
      else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then jordanHatBRho2 Ξ Ξc D ρ hρ p.rep q.rep
      else 0 := by rfl

/-- Entrywise formula for `firstOrderDelta`. -/
@[simp, grind =]
theorem firstOrderDelta_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (p q : HatIdx2 s ρ) :
    firstOrderDelta Ξ Ξc D ρ hρ p q =
      if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ p.rep q.rep
      else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then jordanHatBRho2 Ξ Ξc D ρ hρ p.rep q.rep
      else 0 := by rfl

/-- Exact algebraic identity `E_{22}(0) + V_{21} X_1'(0) + V_{23} X_2'(0) = \Delta` for
`0 < ρ.1` (`lines 1943-1952`). -/
theorem hatEV22_add_mul_firstOrder_eq_delta (Ξ : Matrix n (JordanIdx s) ℂ)
    (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) :
    hatEV22 Ξ Ξc D 0 ρ + hatV21 Ξ Ξc D ρ * firstOrderX1 Ξ Ξc D ρ +
      hatV23 Ξ Ξc D ρ * firstOrderX2 Ξ Ξc D ρ hρ = firstOrderDelta Ξ Ξc D ρ hρ := by
  let ρPrev : Fin k := ⟨ρ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le ρ.1 1) ρ.isLt⟩
  ext p q; simp only [Matrix.add_apply, firstOrderDelta_apply]
  have hv21 : (hatV21 Ξ Ξc D ρ * firstOrderX1 Ξ Ξc D ρ) p q =
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then (jordanS Ξ Ξc D ρ ρPrev *
        (jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹)) p.rep q.rep
      else 0 := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (hatIdx1Equiv s ρ) _ (fun x ↦
      hatV21 Ξ Ξc D ρ p ⟨x.1, x.2.1, x.2.2⟩ *
        firstOrderX1 Ξ Ξc D ρ ⟨x.1, x.2.1, x.2.2⟩ q) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨ρPrev, Nat.sub_lt hρ Nat.one_pos⟩]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (ρPrev.1 + 1))]
      · by_cases hc : p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1
        · simp [hc.1, hc.2, hatV21_apply, firstOrderX1_apply,
            show ρPrev.1 + 1 = ρ.1 from Nat.sub_add_cancel hρ, Matrix.mul_apply]
        · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ ↦ ?_
          by_cases hp : p.sub = Fin.last ρ.1
          · simp [hatV21_apply, firstOrderX1_apply, hp,
              show 1 ≠ q.sub.1 from fun h ↦ hc ⟨hp, h.symm⟩]
          · simp [hatV21_apply, hp]
      · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun v _ ↦ by
          simp [hatV21_apply, Fin.val_eq_zero_iff.not.mpr hl0]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · intro j _ hj; rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [firstOrderX1_apply,
          show j.1.1 + 1 ≠ ρ.1 from fun h ↦ hj (Subtype.ext (Fin.ext (by simp [ρPrev]; omega)))]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hv23 : (hatV23 Ξ Ξc D ρ * firstOrderX2 Ξ Ξc D ρ hρ) p q =
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then
        ((jordanWTopRight Ξ Ξc D ρ * jordanHatC Ξ Ξc D ρ hρ) p.rep q.rep +
          ((Matrix.of fun u (p' : TailSuccTopIdx s ρ) ↦ jordanB Ξ Ξc D ρ p'.1.1 (Fin.last ρ.1)
            ⟨1, Nat.succ_lt_succ (lt_trans hρ p'.1.2)⟩ u p'.2) *
            jordanG Ξ Ξc D ρ ρ) p.rep q.rep) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have htop : ∑ x : TailSuccTopIdx s ρ,
        hatV23 Ξ Ξc D ρ p (.inl x) * firstOrderX2 Ξ Ξc D ρ hρ (.inl x) q =
        if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then
          (jordanWTopRight Ξ Ξc D ρ * jordanHatC Ξ Ξc D ρ hρ) p.rep q.rep else 0 := by
      by_cases hc : p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1
      · simp [hc.1, hc.2, hatV23_apply, firstOrderX2_apply_inl, Matrix.mul_apply]
      · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hp : p.sub = Fin.last ρ.1
        · simp [hatV23_apply, firstOrderX2_apply_inl, hp, show q.sub.1 ≠ 1 from fun h ↦ hc ⟨hp, h⟩]
        · simp [hatV23_apply, hp]
    have hbot := sum_hatIdx3Bot_firstOrderX2 (Ξ := Ξ) (Ξc := Ξc) (D := D) hρ
      (fun p' x ↦ hatV23 Ξ Ξc D ρ p' (.inr x))
      (fun p' q' ↦ if p'.sub = Fin.last ρ.1 then jordanB Ξ Ξc D ρ q'.1.1 (Fin.last ρ.1)
        ⟨1, Nat.succ_lt_succ (lt_trans hρ q'.1.2)⟩ p'.rep q'.2 else 0)
      (fun p' j m v hle ↦ by simp [hatV23_apply, hle])
      (fun p' j v ↦ by simp [hatV23_apply, show 0 + 1 ≤ j.1.1 - ρ.1 by have := j.2; omega]) p q
    rw [htop, hbot]; by_cases hp : p.sub = Fin.last ρ.1 <;> by_cases hq1 : q.sub.1 = 1 <;>
      simp [hp, hq1, Matrix.mul_apply]
  rw [hatEV22_apply, hv21, hv23]; by_cases hp_last : p.sub = Fin.last ρ.1
  · by_cases hq0 : q.sub.1 = 0
    · simp [hp_last, hq0, jordanSubHatB_apply]
    · by_cases hq1 : q.sub.1 = 1
      · simp only [hp_last, show q.sub = ⟨1, Nat.succ_lt_succ hρ⟩ from Fin.ext hq1, Fin.val_last,
          Nat.add_eq_left, one_ne_zero, and_false, ↓reduceIte, and_self, jordanHatBRho2_def,
          jordanFirstOrderC_def, Matrix.add_apply]
        have hexp : jordanS Ξ Ξc D ρ ρPrev *
            (jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) =
          jordanB Ξ Ξc D ρ ρPrev (Fin.last ρ.1) 0 *
            jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹ +
          jordanWTopRight Ξ Ξc D ρ * (jordanG Ξ Ξc D ρ ρPrev *
            jordanHatB Ξ Ξc D ρ ρPrev (Fin.last ρPrev.1) ρ * (jordanS Ξ Ξc D ρ ρ)⁻¹) := by
          rw [jordanS_def, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        rw [hexp, Matrix.mul_add]; dsimp only [ρPrev]; simp only [Matrix.add_apply]; ring
      · simp [hp_last, hq0, hq1]
  · by_cases hprev : p.sub.1 + 1 = ρ.1
    · have hps : p.sub = ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ :=
        Fin.ext (by simp; omega)
      have hps_ne : (⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ : Fin (ρ.1 + 1)) ≠
          Fin.last ρ.1 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      by_cases hq0 : q.sub.1 = 0 <;> simp [hps, hps_ne, hq0]
    · simp [hp_last, hprev]

/-- Combining Sylvester uniqueness for `X₁', X₂'` yields `Θhat' = firstOrderDelta` when
`0 < ρ.1`. -/
theorem deriv_deflatingTheta_eq_firstOrderDelta {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} (hρ : 0 < ρ.1)
    {X₁' : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ} {X₂' : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ}
    {Θhat' : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ}
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hX₁ : hatV11 s ρ * X₁' - X₁' * hatV22 Ξ Ξc D ρ + hatEV12 Ξ Ξc D ρ = 0)
    (hX₂ : hatV33 Ξ Ξc D ρ * X₂' - hatU33 s ρ * X₂' * hatV22 Ξ Ξc D ρ +
      (hatEV32 Ξ Ξc D 0 ρ - hatEU32 Ξ Ξc D ρ * hatV22 Ξ Ξc D ρ) = 0)
    (hΘ : Θhat' = hatEV22 Ξ Ξc D 0 ρ + hatV21 Ξ Ξc D ρ * X₁' + hatV23 Ξ Ξc D ρ * X₂') :
    Θhat' = firstOrderDelta Ξ Ξc D ρ hρ := by
  rw [hΘ, deriv_deflatingX1_eq_firstOrderX1 hW hWSucc hX₁,
    deriv_deflatingX2_eq_firstOrderX2 hρ hWSucc hX₂, hatEV22_add_mul_firstOrder_eq_delta]

/-! ### 4. Dual companion basis `(\ref{moq})` and `\Delta_{11}, \Delta_{21}` factorization -/

/-- Dual (left) block-companion basis
`M [\Omega^{\rho-1} \wt Q\ \ \dots\ \ \Omega \wt Q\ \ \wt Q]` (`(\ref{moq})`, `lines 1976-1979`,
where `ρ.1` is `ρ_{\mathrm{paper}} - 1`). -/
def jordanCompanionDual {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (M Ω : Matrix m m ℂ) (wtQ : Matrix m (Fin (s ρ)) ℂ) :
    Matrix m (HatIdx2 s ρ) ℂ :=
  Matrix.of fun r p ↦ (M * Ω ^ (ρ.1 - p.sub.1) * wtQ) r p.rep

/-- Definitional unfolding of `jordanCompanionDual`. -/
theorem jordanCompanionDual_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (M Ω : Matrix m m ℂ) (wtQ : Matrix m (Fin (s ρ)) ℂ) :
    jordanCompanionDual s ρ M Ω wtQ =
      Matrix.of fun r p ↦ (M * Ω ^ (ρ.1 - p.sub.1) * wtQ) r p.rep := by rfl

/-- Entrywise formula for `jordanCompanionDual`. -/
@[simp, grind =]
theorem jordanCompanionDual_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (M Ω : Matrix m m ℂ) (wtQ : Matrix m (Fin (s ρ)) ℂ) (r : m) (p : HatIdx2 s ρ) :
    jordanCompanionDual s ρ M Ω wtQ r p = (M * Ω ^ (ρ.1 - p.sub.1) * wtQ) r p.rep := by rfl

/-- Left-factoring `M` out of `jordanCompanionDual`. -/
theorem jordanCompanionDual_eq_mul {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (M Ω : Matrix m m ℂ) (wtQ : Matrix m (Fin (s ρ)) ℂ) :
    jordanCompanionDual s ρ M Ω wtQ = M * jordanCompanionDual s ρ 1 Ω wtQ := by
  ext r p; rw [jordanCompanionDual_apply, Matrix.mul_assoc]; simp [Matrix.mul_apply]

/-- Dual companion invariant subspace characterization (`(\ref{moq})`, `lines 1976-1984`):
`\Psi \Theta_\rho = \Omega \Psi` holds if and only if
`\Psi = [\Omega^{\rho} \wt Q\ \dots\ \wt Q]` with `\wt Q S_\rho = \Omega^{\rho+1} \wt Q`. -/
theorem mul_hatV22_eq_iff_companionDual {m : Type*} [Fintype m] [DecidableEq m]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (Ψ : Matrix m (HatIdx2 s ρ) ℂ) (Ω : Matrix m m ℂ) :
    Ψ * hatV22 Ξ Ξc D ρ = Ω * Ψ ↔ ∃ wtQ : Matrix m (Fin (s ρ)) ℂ,
      Ψ = jordanCompanionDual s ρ 1 Ω wtQ ∧ wtQ * jordanS Ξ Ξc D ρ ρ = Ω ^ (ρ.1 + 1) * wtQ := by
  constructor
  · intro hΨ
    let wtQ : Matrix m (Fin (s ρ)) ℂ := Matrix.of fun r u ↦ Ψ r ⟨Fin.last ρ.1, u⟩
    have hcol : ∀ (t : ℕ) (ht : t ≤ ρ.1) (r : m) (u : Fin (s ρ)),
        Ψ r ⟨⟨ρ.1 - t, Nat.lt_succ_of_le (Nat.sub_le ρ.1 t)⟩, u⟩ = (Ω ^ t * wtQ) r u := by
      intro t; induction t with
      | zero =>
        intro _ r u
        rw [show (⟨ρ.1 - 0, Nat.lt_succ_of_le (Nat.sub_le ρ.1 0)⟩ : Fin (ρ.1 + 1)) = Fin.last ρ.1
          from Fin.ext (by simp)]; simp [wtQ]
      | succ t ih =>
        intro ht r u
        have heq := congrFun (congrFun hΨ r) ⟨⟨ρ.1 - t, Nat.lt_succ_of_le (Nat.sub_le ρ.1 t)⟩, u⟩
        rw [mul_hatV22_apply] at heq; simp only [show ρ.1 - t ≠ 0 by omega, ↓reduceIte] at heq
        have hidx : (⟨ρ.1 - t - 1, by omega⟩ : Fin (ρ.1 + 1)) =
            ⟨ρ.1 - (t + 1), Nat.lt_succ_of_le (Nat.sub_le ρ.1 (t + 1))⟩ := Fin.ext (by simp; omega)
        rw [hidx, Matrix.mul_apply] at heq; rw [heq, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [ih (Nat.le_of_succ_le ht) x u]
    refine ⟨wtQ, ?_, ?_⟩
    · ext r ⟨⟨d, hd⟩, u⟩
      have hidx : (⟨ρ.1 - (ρ.1 - d), Nat.lt_succ_of_le (Nat.sub_le ρ.1 (ρ.1 - d))⟩ :
          Fin (ρ.1 + 1)) = ⟨d, hd⟩ := Fin.ext (by simp; omega)
      simpa [hidx] using hcol (ρ.1 - d) (Nat.sub_le _ _) r u
    · ext r u
      have h0 := congrFun (congrFun hΨ r) ⟨0, u⟩
      rw [mul_hatV22_apply] at h0; simp only [Fin.val_zero, ↓reduceIte] at h0
      change (wtQ * jordanS Ξ Ξc D ρ ρ) r u = (Ω * Ψ) r ⟨0, u⟩ at h0
      rw [h0, pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htop := hcol ρ.1 le_rfl x u
      rw [show (⟨ρ.1 - ρ.1, Nat.lt_succ_of_le (Nat.sub_le ρ.1 ρ.1)⟩ : Fin (ρ.1 + 1)) = 0 from
        Fin.ext (by simp)] at htop
      exact congrArg (Ω r x * ·) htop
  · rintro ⟨wtQ, rfl, hS⟩; ext r q; rw [mul_hatV22_apply]; by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte, jordanCompanionDual_apply, Fin.val_last, Nat.sub_self, pow_zero,
        Matrix.one_mul]
      change (wtQ * jordanS Ξ Ξc D ρ ρ) r q.rep = _
      rw [hS, pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [show q.sub = 0 from Fin.ext hq0]
    · simp only [hq0, ↓reduceIte, jordanCompanionDual_apply, Matrix.one_mul]
      rw [show ρ.1 - (q.sub.1 - 1) = (ρ.1 - q.sub.1) + 1 by have := q.sub.isLt; omega,
        pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]; simp

/-- Pairing `jordanCompanionDual` with `jordanCompanionBasis` evaluates to
`M * \sum_{j=0}^{\rho} \Omega^{\rho - j} \wt Q Q \Omega^j` (`lines 1987-1988`). -/
theorem jordanCompanionDual_mul_companionBasis {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (M Ω₁ : Matrix m₁ m₁ ℂ) (wtQ : Matrix m₁ (Fin (s ρ)) ℂ)
    (Q : Matrix (Fin (s ρ)) m₂ ℂ) (Ω₂ : Matrix m₂ m₂ ℂ) :
    jordanCompanionDual s ρ M Ω₁ wtQ * jordanCompanionBasis s ρ Q Ω₂ =
      M * ∑ j : Fin (ρ.1 + 1), Ω₁ ^ (ρ.1 - j.1) * wtQ * Q * Ω₂ ^ j.1 := by
  rw [jordanCompanionDual_eq_mul, Matrix.mul_assoc]; congr 1; ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
    jordanCompanionDual s ρ 1 Ω₁ wtQ r ⟨x.1, x.2⟩ *
      jordanCompanionBasis s ρ Q Ω₂ ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [jordanCompanionDual_apply, jordanCompanionBasis_apply, Matrix.one_mul]
  change ((Ω₁ ^ (ρ.1 - j.1) * wtQ) * (Q * Ω₂ ^ j.1)) r c = _; simp only [Matrix.mul_assoc]

/-- Whenever `jordanCompanionDual s ρ M Ω wtQ * jordanCompanionBasis s ρ Q Ω = 1`, the sum
`∑ j, Ω ^ (ρ.1 - j.1) * wtQ * Q * Ω ^ j.1` is a unit and `M` equals its inverse
(`lines 1987-1988`). -/
theorem companionDual_M_eq_inv {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    {m : Type*} [Fintype m] [DecidableEq m] {M Ω : Matrix m m ℂ}
    {wtQ : Matrix m (Fin (s ρ)) ℂ} {Q : Matrix (Fin (s ρ)) m ℂ}
    (h : jordanCompanionDual s ρ M Ω wtQ * jordanCompanionBasis s ρ Q Ω = 1) :
    IsUnit (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ * Q * Ω ^ j.1) ∧
      M = (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ * Q * Ω ^ j.1)⁻¹ := by
  rw [jordanCompanionDual_mul_companionBasis] at h
  exact ⟨isUnit_iff_exists_inv.mpr ⟨M, mul_eq_one_comm.mp h⟩, (Matrix.inv_eq_left_inv h).symm⟩

/-- Biorthogonal invariant splitting `[\wt\Phi_\rho\ \ \wt\Phi_c]^{-1} = [\wt\Psi_\rho; \wt\Psi_c]`
yields companion representations for `\wt\Phi_c, \wt\Psi_\rho, \wt\Psi_c` with normalization
matrices `M, M_c` (`(\ref{q2})`–`(\ref{moq})`, `lines 1958-1989`). -/
theorem exists_companion_dual_splitting {m mc' : Type*} [Fintype m] [DecidableEq m]
    [Fintype mc'] [DecidableEq mc']
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {Q₁ : Matrix (Fin (s ρ)) m ℂ} {Ω : Matrix m m ℂ} {Φc : Matrix (HatIdx2 s ρ) mc' ℂ}
    {Ωc : Matrix mc' mc' ℂ} {Ψ₀ : Matrix m (HatIdx2 s ρ) ℂ} {Ψc : Matrix mc' (HatIdx2 s ρ) ℂ}
    (hΨ₀Φ₀ : Ψ₀ * jordanCompanionBasis s ρ Q₁ Ω = 1) (hΨcΦc : Ψc * Φc = 1)
    (hΨ₀Φc : Ψ₀ * Φc = 0) (hΨcΦ₀ : Ψc * jordanCompanionBasis s ρ Q₁ Ω = 0)
    (hsum : jordanCompanionBasis s ρ Q₁ Ω * Ψ₀ + Φc * Ψc = 1)
    (hΦ₀ : hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω = jordanCompanionBasis s ρ Q₁ Ω * Ω)
    (hΦc : hatV22 Ξ Ξc D ρ * Φc = Φc * Ωc) :
    ∃ (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) (wtQ₁ : Matrix m (Fin (s ρ)) ℂ)
      (wtQ₂ : Matrix mc' (Fin (s ρ)) ℂ) (M : Matrix m m ℂ) (Mc : Matrix mc' mc' ℂ),
      Φc = jordanCompanionBasis s ρ Q₂ Ωc ∧ jordanS Ξ Ξc D ρ ρ * Q₂ = Q₂ * Ωc ^ (ρ.1 + 1) ∧
      Ψ₀ = jordanCompanionDual s ρ M Ω wtQ₁ ∧ Ψc = jordanCompanionDual s ρ Mc Ωc wtQ₂ ∧
      wtQ₁ * jordanS Ξ Ξc D ρ ρ = Ω ^ (ρ.1 + 1) * wtQ₁ ∧
      wtQ₂ * jordanS Ξ Ξc D ρ ρ = Ωc ^ (ρ.1 + 1) * wtQ₂ ∧
      M = (∑ j : Fin (ρ.1 + 1), Ω ^ (ρ.1 - j.1) * wtQ₁ * Q₁ * Ω ^ j.1)⁻¹ ∧
      Mc = (∑ j : Fin (ρ.1 + 1), Ωc ^ (ρ.1 - j.1) * wtQ₂ * Q₂ * Ωc ^ j.1)⁻¹ := by
  have hΨ₀_inv : Ψ₀ * hatV22 Ξ Ξc D ρ = Ω * Ψ₀ := by
    calc Ψ₀ * hatV22 Ξ Ξc D ρ
        = Ψ₀ * hatV22 Ξ Ξc D ρ * (jordanCompanionBasis s ρ Q₁ Ω * Ψ₀ + Φc * Ψc) := by
          rw [hsum, Matrix.mul_one]
      _ = Ψ₀ * (hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω) * Ψ₀ +
          Ψ₀ * (hatV22 Ξ Ξc D ρ * Φc) * Ψc := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = (Ψ₀ * jordanCompanionBasis s ρ Q₁ Ω) * Ω * Ψ₀ + (Ψ₀ * Φc) * Ωc * Ψc := by
          rw [hΦ₀, hΦc]; simp only [Matrix.mul_assoc]
      _ = Ω * Ψ₀ := by rw [hΨ₀Φ₀, hΨ₀Φc]; simp
  have hΨc_inv : Ψc * hatV22 Ξ Ξc D ρ = Ωc * Ψc := by
    calc Ψc * hatV22 Ξ Ξc D ρ
        = Ψc * hatV22 Ξ Ξc D ρ * (jordanCompanionBasis s ρ Q₁ Ω * Ψ₀ + Φc * Ψc) := by
          rw [hsum, Matrix.mul_one]
      _ = Ψc * (hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω) * Ψ₀ +
          Ψc * (hatV22 Ξ Ξc D ρ * Φc) * Ψc := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = (Ψc * jordanCompanionBasis s ρ Q₁ Ω) * Ω * Ψ₀ + (Ψc * Φc) * Ωc * Ψc := by
          rw [hΦ₀, hΦc]; simp only [Matrix.mul_assoc]
      _ = Ωc * Ψc := by rw [hΨcΦ₀, hΨcΦc]; simp
  obtain ⟨Q₂, hΦc_eq, hSQ₂⟩ := (hatV22_mul_eq_iff_companionBasis Ξ Ξc D ρ Φc Ωc).mp hΦc
  obtain ⟨wtQ₁, hΨ₀_eq, hwtQ₁⟩ := (mul_hatV22_eq_iff_companionDual Ξ Ξc D ρ Ψ₀ Ω).mp hΨ₀_inv
  obtain ⟨wtQ₂, hΨc_eq, hwtQ₂⟩ := (mul_hatV22_eq_iff_companionDual Ξ Ξc D ρ Ψc Ωc).mp hΨc_inv
  exact ⟨Q₂, wtQ₁, wtQ₂, 1, 1, hΦc_eq, hSQ₂, hΨ₀_eq, hΨc_eq, hwtQ₁, hwtQ₂,
    (companionDual_M_eq_inv s ρ (hΨ₀_eq ▸ hΨ₀Φ₀)).2,
    (companionDual_M_eq_inv s ρ (by rwa [← hΨc_eq, ← hΦc_eq])).2⟩

/-- General `(i, j)` block formula for `\wt\Psi_i \Delta \wt\Phi_j` (`(\ref{factheta})`,
`lines 1997-2000`). -/
noncomputable def firstOrderDeltaBlock {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (M₁ Ω₁ : Matrix m₁ m₁ ℂ)
    (wtQ₁ : Matrix m₁ (Fin (s ρ)) ℂ) (Q₂ : Matrix (Fin (s ρ)) m₂ ℂ) (Ω₂ : Matrix m₂ m₂ ℂ) :
    Matrix m₁ m₂ ℂ :=
  M₁ * (Ω₁ * wtQ₁ *
      jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ * Q₂ +
    wtQ₁ * jordanHatBRho2 Ξ Ξc D ρ hρ * Q₂ * Ω₂)

/-- Definitional unfolding of `firstOrderDeltaBlock`. -/
theorem firstOrderDeltaBlock_def {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (M₁ Ω₁ : Matrix m₁ m₁ ℂ)
    (wtQ₁ : Matrix m₁ (Fin (s ρ)) ℂ) (Q₂ : Matrix (Fin (s ρ)) m₂ ℂ) (Ω₂ : Matrix m₂ m₂ ℂ) :
    firstOrderDeltaBlock Ξ Ξc D ρ hρ M₁ Ω₁ wtQ₁ Q₂ Ω₂ = M₁ * (Ω₁ * wtQ₁ *
        jordanHatB Ξ Ξc D ρ ρ ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩ ρ * Q₂ +
      wtQ₁ * jordanHatBRho2 Ξ Ξc D ρ hρ * Q₂ * Ω₂) := by rfl

/-- Diagonal block `\Delta_{11}` of `(\ref{factheta})` (`lines 1997-2000`). -/
noncomputable abbrev firstOrderDelta11 {m : Type*} [Fintype m]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1) (M Ω : Matrix m m ℂ) (wtQ₁ : Matrix m (Fin (s ρ)) ℂ)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) : Matrix m m ℂ :=
  firstOrderDeltaBlock Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁ Ω

/-- Off-diagonal coupling block `\Delta_{21}` of `(\ref{factheta})` (`lines 1997-2000`). -/
noncomputable abbrev firstOrderDelta21 {m mc' : Type*} [Fintype m] [Fintype mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hρ : 0 < ρ.1) (Mc Ωc : Matrix mc' mc' ℂ)
    (wtQ₂ : Matrix mc' (Fin (s ρ)) ℂ) (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ) :
    Matrix mc' m ℂ :=
  firstOrderDeltaBlock Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω

/-- Closed-form pairing `jordanCompanionDual * firstOrderDelta * jordanCompanionBasis`
(`(\ref{factheta})`, `lines 1997-2000`). -/
theorem jordanCompanionDual_mul_firstOrderDelta_mul_basis {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1) (M₁ Ω₁ : Matrix m₁ m₁ ℂ) (wtQ₁ : Matrix m₁ (Fin (s ρ)) ℂ)
    (Q₂ : Matrix (Fin (s ρ)) m₂ ℂ) (Ω₂ : Matrix m₂ m₂ ℂ) :
    jordanCompanionDual s ρ M₁ Ω₁ wtQ₁ * firstOrderDelta Ξ Ξc D ρ hρ *
        jordanCompanionBasis s ρ Q₂ Ω₂ =
      firstOrderDeltaBlock Ξ Ξc D ρ hρ M₁ Ω₁ wtQ₁ Q₂ Ω₂ := by
  rw [jordanCompanionDual_eq_mul, Matrix.mul_assoc M₁, Matrix.mul_assoc M₁,
    firstOrderDeltaBlock_def]; congr 1
  let lPrev : Fin (ρ.1 + 1) := ⟨ρ.1 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hρ Nat.one_pos)⟩
  let lOne : Fin (ρ.1 + 1) := ⟨1, Nat.succ_lt_succ hρ⟩
  have hlOne_ne : (0 : Fin (ρ.1 + 1)) ≠ lOne := fun h ↦ by
    have := congrArg Fin.val h; simp [lOne] at this
  have hleft : ∀ (r : m₁) (q : HatIdx2 s ρ),
      (jordanCompanionDual s ρ 1 Ω₁ wtQ₁ * firstOrderDelta Ξ Ξc D ρ hρ) r q =
        if q.sub.1 = 0 then (Ω₁ * wtQ₁ * jordanHatB Ξ Ξc D ρ ρ lPrev ρ) r q.rep
        else if q.sub.1 = 1 then (wtQ₁ * jordanHatBRho2 Ξ Ξc D ρ hρ) r q.rep else 0 := by
    intro r q; rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
      jordanCompanionDual s ρ 1 Ω₁ wtQ₁ r ⟨x.1, x.2⟩ *
        firstOrderDelta Ξ Ξc D ρ hρ ⟨x.1, x.2⟩ q) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type]; by_cases hq0 : q.sub.1 = 0
    · rw [Finset.sum_eq_single lPrev]
      · simp only [hq0, ↓reduceIte, jordanCompanionDual_apply,
          show ρ.1 - lPrev.1 = 1 by simp [lPrev]; omega, pow_one, Matrix.one_mul,
          firstOrderDelta_apply, show lPrev.1 + 1 = ρ.1 by simp [lPrev]; omega, and_self]; rfl
      · exact fun l _ hl ↦ Finset.sum_eq_zero fun v _ ↦ by
          simp [firstOrderDelta_apply,
            show l.1 + 1 ≠ ρ.1 from fun h ↦ hl (Fin.ext (by simp [lPrev]; omega)), hq0]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · by_cases hq1 : q.sub.1 = 1
      · rw [Finset.sum_eq_single (Fin.last ρ.1)]
        · simp only [hq1, one_ne_zero, and_false, ↓reduceIte, jordanCompanionDual_apply,
            Fin.val_last, Nat.sub_self, pow_zero, Matrix.one_mul, firstOrderDelta_apply, and_self]
          rfl
        · exact fun l _ hl ↦ Finset.sum_eq_zero fun v _ ↦ by simp [firstOrderDelta_apply, hq0, hl]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [hq0, hq1, ↓reduceIte]
        exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          simp [firstOrderDelta_apply, hq0, hq1]
  ext r c; rw [Matrix.mul_apply]
  refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
    (jordanCompanionDual s ρ 1 Ω₁ wtQ₁ * firstOrderDelta Ξ Ξc D ρ hρ) r ⟨x.1, x.2⟩ *
      jordanCompanionBasis s ρ Q₂ Ω₂ ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_add (0 : Fin (ρ.1 + 1)) lOne hlOne_ne]
  · have hterm0 : (∑ v : Fin (s ρ),
        (jordanCompanionDual s ρ 1 Ω₁ wtQ₁ * firstOrderDelta Ξ Ξc D ρ hρ) r ⟨0, v⟩ *
          jordanCompanionBasis s ρ Q₂ Ω₂ ⟨0, v⟩ c) =
        (Ω₁ * wtQ₁ * jordanHatB Ξ Ξc D ρ ρ lPrev ρ * Q₂) r c := by
      simp only [hleft, Fin.val_zero, ↓reduceIte, jordanCompanionBasis_apply, pow_zero,
        Matrix.mul_one]; rfl
    have hterm1 : (∑ v : Fin (s ρ),
        (jordanCompanionDual s ρ 1 Ω₁ wtQ₁ * firstOrderDelta Ξ Ξc D ρ hρ) r ⟨lOne, v⟩ *
          jordanCompanionBasis s ρ Q₂ Ω₂ ⟨lOne, v⟩ c) =
        (wtQ₁ * jordanHatBRho2 Ξ Ξc D ρ hρ * Q₂ * Ω₂) r c := by
      simp only [hleft, lOne, one_ne_zero, ↓reduceIte, jordanCompanionBasis_apply, pow_one]
      rw [Matrix.mul_assoc (wtQ₁ * jordanHatBRho2 Ξ Ξc D ρ hρ) Q₂ Ω₂]; rfl
    rw [hterm0, hterm1, Matrix.add_apply]
  · exact fun l _ hl ↦ Finset.sum_eq_zero fun v _ ↦ by
      simp [hleft, Fin.val_eq_zero_iff.not.mpr hl.1, show l.1 ≠ 1 from fun h ↦ hl.2 (Fin.ext h)]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Full `2 × 2` block factorization `(\ref{factheta})` (`lines 1997-2000`). -/
theorem fromRows_mul_firstOrderDelta_mul_fromCols {m mc' : Type*}
    [Fintype m] [DecidableEq m] [Fintype mc'] [DecidableEq mc']
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ)
    (ρ : Fin k) (hρ : 0 < ρ.1)
    (M Ω : Matrix m m ℂ) (wtQ₁ : Matrix m (Fin (s ρ)) ℂ) (Q₁ : Matrix (Fin (s ρ)) m ℂ)
    (Mc Ωc : Matrix mc' mc' ℂ) (wtQ₂ : Matrix mc' (Fin (s ρ)) ℂ) (Q₂ : Matrix (Fin (s ρ)) mc' ℂ) :
    fromRows (jordanCompanionDual s ρ M Ω wtQ₁) (jordanCompanionDual s ρ Mc Ωc wtQ₂) *
      firstOrderDelta Ξ Ξc D ρ hρ *
      fromCols (jordanCompanionBasis s ρ Q₁ Ω) (jordanCompanionBasis s ρ Q₂ Ωc) =
    fromBlocks
      (firstOrderDelta11 Ξ Ξc D ρ hρ M Ω wtQ₁ Q₁)
      (firstOrderDeltaBlock Ξ Ξc D ρ hρ M Ω wtQ₁ Q₂ Ωc)
      (firstOrderDelta21 Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₁ Ω)
      (firstOrderDeltaBlock Ξ Ξc D ρ hρ Mc Ωc wtQ₂ Q₂ Ωc) := by
  rw [fromRows_mul, fromRows_mul_fromCols]
  simp only [jordanCompanionDual_mul_firstOrderDelta_mul_basis]

end Papers.arxiv_2311_12219
