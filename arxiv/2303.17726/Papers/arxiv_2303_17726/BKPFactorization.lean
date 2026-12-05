module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On difference equations
   with `$B$'-type solitons on three dimensional lattice", arXiv:2303.17726 (v1),
   https://arxiv.org/abs/2303.17726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17726.ThetaFunctions

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Factorization of BKP-Paired AKP Theta Functions

Formalization of Statements 3.1 (`\label{factor1}`) and 3.2 (`\label{scenario2,factor2}`) from
Section 3 of Sergey M. Sergeev, *"On difference equations with `$B$'-type solitons on three
dimensional lattice"* (`arXiv:2303.17726v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `det_add_vecMulVec_of_isAlternating`: rank-one symmetric perturbation invariance
  `det (A + v ⊗ v) = det A` for an even-dimensional alternating matrix `A` over a commutative ring.
* `bkpPairAKP`, `bkpPairedModes`, `bkpPairedList`: BKP-to-AKP doubled-mode pairing
  `((2x/(x+y)) f, x, y)` and `((2y/(x+y)) f, -y, -x)`.
* `bkpShiftedPairAKP`, `bkpShiftedPairedModes`, `bkpShiftedPairedList`: shifted BKP-to-AKP
  doubled-mode pairing (`\label{scenario2}`).
* `thetaAFin_bkpPaired_eq_tauBFin_sq`, `thetaA_bkpPaired_eq_tauB_sq`: complete-square
  factorization `Θ_A = τ_B ^ 2` (`\label{factor1}`) for arbitrary soliton genus `g`.
* `thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift`,
  `thetaA_bkpShiftedPaired_eq_tauB_mul_shift`: bilinear shifted factorization `Θ_A = τ_B τ_{B,k}`
  (`\label{factor2}`) for arbitrary soliton genus `g`.

## Source correspondence

* `\label{factor1}` (`main.tex:264-281`): `bkpPairAKP`, `bkpPairedModes`, `bkpPairedList`,
  `thetaAFin_bkpPaired_eq_tauBFin_sq`, `thetaA_bkpPaired_eq_tauB_sq`.
* `\label{scenario2,factor2}` (`main.tex:287-303`): `bkpShiftedPairAKP`, `bkpShiftedPairedModes`,
  `bkpShiftedPairedList`, `thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift`,
  `thetaA_bkpShiftedPaired_eq_tauB_mul_shift`.
-/

public section

namespace Papers.arxiv_2303_17726

/-! ### 1. Rank-one perturbation of even alternating matrices -/

section RankOneAlternating

/-- Adding a rank-one symmetric outer product `v ⊗ v` preserves the determinant of an
even-dimensional alternating matrix `A` over any commutative ring `R`. -/
theorem det_add_vecMulVec_of_isAlternating {R : Type*} [CommRing R] {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) R} (hA : A.IsAlternating)
    (v : Fin (2 * g) → R) :
    (A + Matrix.of (fun i j ↦ v i * v j)).det = A.det := by
  let B : Matrix (Fin 1) (Fin (2 * g)) R := Matrix.of fun _ j ↦ -v j
  let C : Matrix (Fin (2 * g)) (Fin 1) R := Matrix.of fun i _ ↦ v i
  let M : Matrix (Fin 1 ⊕ Fin (2 * g)) (Fin 1 ⊕ Fin (2 * g)) R :=
    Matrix.fromBlocks 1 B C A
  have hCB : A - C * B = A + Matrix.of (fun i j ↦ v i * v j) := by
    ext i j
    simp [C, B, Matrix.mul_apply, sub_eq_add_neg]
  have h1 : M.det = (A + Matrix.of (fun i j ↦ v i * v j)).det := by
    rw [← hCB]
    exact Matrix.det_fromBlocks_one₁₁ B C A
  let u₁ : Fin 1 ⊕ Fin (2 * g) → R := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let u₂ : Fin 1 ⊕ Fin (2 * g) → R := Sum.elim (fun _ ↦ 0) (fun j ↦ -v j)
  have hrow : M (Sum.inl 0) = u₁ + u₂ := by
    ext x
    rcases x with i | j
    · fin_cases i; simp [M, u₁, u₂]
    · simp [M, B, u₁, u₂]
  have hM_upd : M = M.updateRow (Sum.inl 0) (u₁ + u₂) := by
    rw [← hrow, Matrix.updateRow_eq_self]
  have h2 : M.det =
      (M.updateRow (Sum.inl 0) u₁).det + (M.updateRow (Sum.inl 0) u₂).det := by
    conv_lhs => rw [hM_upd]
    exact Matrix.det_updateRow_add M (Sum.inl 0) u₁ u₂
  have hM1 : M.updateRow (Sum.inl 0) u₁ = Matrix.fromBlocks 1 0 C A := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i; fin_cases j; simp [Matrix.updateRow_apply, u₁]
    · fin_cases i; simp [Matrix.updateRow_apply, u₁]
    · simp [Matrix.updateRow_apply, M]
    · simp [Matrix.updateRow_apply, M]
  have hM2 : M.updateRow (Sum.inl 0) u₂ = Matrix.fromBlocks 0 B C A := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i; fin_cases j; simp [Matrix.updateRow_apply, u₂]
    · fin_cases i; simp [Matrix.updateRow_apply, u₂, B]
    · simp [Matrix.updateRow_apply, M]
    · simp [Matrix.updateRow_apply, M]
  have hAlt : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) B C A).IsAlternating := by
    refine Matrix.isAlternating_iff.mpr ⟨?_, ?_⟩
    · ext x y
      rcases x with i | i <;> rcases y with j | j
      · simp
      · simp [B, C]
      · simp [B, C]
      · simp [hA.apply_symm i j]
    · rintro (i | i)
      · simp
      · exact hA.diag_eq_zero i
  have hodd : Odd (Fintype.card (Fin 1 ⊕ Fin (2 * g))) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact ⟨g, by omega⟩
  have hd1 : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 C A).det = A.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hd2 : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) B C A).det = 0 :=
    hAlt.det_eq_zero_of_odd hodd
  rw [← h1, h2, hM1, hM2, hd1, hd2, add_zero]

end RankOneAlternating

/-! ### 2. BKP-paired and shifted-paired AKP soliton modes -/

section PairedModes

variable {K : Type*} [Field K]

/-- Pair of AKP soliton modes `((2x/(x+y)) f, x, y)` and `((2y/(x+y)) f, -y, -x)` associated
to a single BKP soliton mode `(f, x, y)`. -/
def bkpPairAKP (m : BKPMode K) : AKPMode K × AKPMode K :=
  (⟨2 * m.paramX / (m.paramX + m.paramY) * m.amp, m.paramX, m.paramY⟩,
   ⟨2 * m.paramY / (m.paramX + m.paramY) * m.amp, -m.paramY, -m.paramX⟩)

theorem bkpPairAKP_def (m : BKPMode K) :
    bkpPairAKP m =
      (⟨2 * m.paramX / (m.paramX + m.paramY) * m.amp, m.paramX, m.paramY⟩,
       ⟨2 * m.paramY / (m.paramX + m.paramY) * m.amp, -m.paramY, -m.paramX⟩) := by
  delta bkpPairAKP; rfl

@[simp] theorem bkpPairAKP_fst_amp (m : BKPMode K) :
    (bkpPairAKP m).1.amp = 2 * m.paramX / (m.paramX + m.paramY) * m.amp := by
  delta bkpPairAKP; rfl
@[simp] theorem bkpPairAKP_fst_paramX (m : BKPMode K) :
    (bkpPairAKP m).1.paramX = m.paramX := by delta bkpPairAKP; rfl
@[simp] theorem bkpPairAKP_fst_paramY (m : BKPMode K) :
    (bkpPairAKP m).1.paramY = m.paramY := by delta bkpPairAKP; rfl
@[simp] theorem bkpPairAKP_snd_amp (m : BKPMode K) :
    (bkpPairAKP m).2.amp = 2 * m.paramY / (m.paramX + m.paramY) * m.amp := by
  delta bkpPairAKP; rfl
@[simp] theorem bkpPairAKP_snd_paramX (m : BKPMode K) :
    (bkpPairAKP m).2.paramX = -m.paramY := by delta bkpPairAKP; rfl
@[simp] theorem bkpPairAKP_snd_paramY (m : BKPMode K) :
    (bkpPairAKP m).2.paramY = -m.paramX := by delta bkpPairAKP; rfl

/-- The `2 * g` BKP-paired AKP modes associated to `modes : Fin g → BKPMode K`. -/
def bkpPairedModes {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) : AKPMode K :=
  if (i : ℕ) % 2 = 0 then (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).1
  else (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).2

theorem bkpPairedModes_def {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) :
    bkpPairedModes modes i =
      if (i : ℕ) % 2 = 0 then (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).1
      else (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).2 := by delta bkpPairedModes; rfl

@[simp, grind =] theorem bkpPairedModes_apply {g : ℕ} (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) :
    bkpPairedModes modes i =
      if (i : ℕ) % 2 = 0 then (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).1
      else (bkpPairAKP (modes ⟨(i : ℕ) / 2, by omega⟩)).2 := by delta bkpPairedModes; rfl

/-- List of BKP-paired AKP modes associated to `ms : List (BKPMode K)`. -/
def bkpPairedList (ms : List (BKPMode K)) : List (AKPMode K) :=
  ms.flatMap fun m ↦ [(bkpPairAKP m).1, (bkpPairAKP m).2]

theorem bkpPairedList_def (ms : List (BKPMode K)) :
    bkpPairedList ms = ms.flatMap fun m ↦ [(bkpPairAKP m).1, (bkpPairAKP m).2] := by
  delta bkpPairedList; rfl

@[simp] theorem bkpPairedList_nil : bkpPairedList ([] : List (BKPMode K)) = [] := by
  delta bkpPairedList; rfl

@[simp] theorem bkpPairedList_cons (m : BKPMode K) (ms : List (BKPMode K)) :
    bkpPairedList (m :: ms) = (bkpPairAKP m).1 :: (bkpPairAKP m).2 :: bkpPairedList ms := by
  delta bkpPairedList; rfl

theorem bkpPairedList_append (ms₁ ms₂ : List (BKPMode K)) :
    bkpPairedList (ms₁ ++ ms₂) = bkpPairedList ms₁ ++ bkpPairedList ms₂ := by
  delta bkpPairedList; exact List.flatMap_append

/-- Shifted pair of AKP soliton modes (`\label{scenario2}`) associated to parameter `p` and
BKP mode `(f, x, y)`. -/
def bkpShiftedPairAKP (p : K) (m : BKPMode K) : AKPMode K × AKPMode K :=
  (⟨2 * m.paramX / (m.paramX + m.paramY) * ((m.paramY + p) / (m.paramX + p)) * m.amp,
    m.paramX, m.paramY⟩,
   ⟨2 * m.paramY / (m.paramX + m.paramY) * ((m.paramX - p) / (m.paramY - p)) * m.amp,
    -m.paramY, -m.paramX⟩)

theorem bkpShiftedPairAKP_def (p : K) (m : BKPMode K) :
    bkpShiftedPairAKP p m =
      (⟨2 * m.paramX / (m.paramX + m.paramY) * ((m.paramY + p) / (m.paramX + p)) * m.amp,
        m.paramX, m.paramY⟩,
       ⟨2 * m.paramY / (m.paramX + m.paramY) * ((m.paramX - p) / (m.paramY - p)) * m.amp,
        -m.paramY, -m.paramX⟩) := by delta bkpShiftedPairAKP; rfl

@[simp] theorem bkpShiftedPairAKP_fst_amp (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).1.amp =
      2 * m.paramX / (m.paramX + m.paramY) * ((m.paramY + p) / (m.paramX + p)) * m.amp := by
  delta bkpShiftedPairAKP; rfl
@[simp] theorem bkpShiftedPairAKP_fst_paramX (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).1.paramX = m.paramX := by delta bkpShiftedPairAKP; rfl
@[simp] theorem bkpShiftedPairAKP_fst_paramY (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).1.paramY = m.paramY := by delta bkpShiftedPairAKP; rfl
@[simp] theorem bkpShiftedPairAKP_snd_amp (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).2.amp =
      2 * m.paramY / (m.paramX + m.paramY) * ((m.paramX - p) / (m.paramY - p)) * m.amp := by
  delta bkpShiftedPairAKP; rfl
@[simp] theorem bkpShiftedPairAKP_snd_paramX (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).2.paramX = -m.paramY := by delta bkpShiftedPairAKP; rfl
@[simp] theorem bkpShiftedPairAKP_snd_paramY (p : K) (m : BKPMode K) :
    (bkpShiftedPairAKP p m).2.paramY = -m.paramX := by delta bkpShiftedPairAKP; rfl

/-- The `2 * g` shifted BKP-paired AKP modes associated to `p : K` and `modes : Fin g → BKPMode K`.
-/
def bkpShiftedPairedModes {g : ℕ} (p : K) (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) : AKPMode K :=
  if (i : ℕ) % 2 = 0 then (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).1
  else (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).2

theorem bkpShiftedPairedModes_def {g : ℕ} (p : K) (modes : Fin g → BKPMode K)
    (i : Fin (2 * g)) :
    bkpShiftedPairedModes p modes i =
      if (i : ℕ) % 2 = 0 then (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).1
      else (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).2 := by
  delta bkpShiftedPairedModes; rfl

@[simp, grind =] theorem bkpShiftedPairedModes_apply {g : ℕ} (p : K)
    (modes : Fin g → BKPMode K) (i : Fin (2 * g)) :
    bkpShiftedPairedModes p modes i =
      if (i : ℕ) % 2 = 0 then (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).1
      else (bkpShiftedPairAKP p (modes ⟨(i : ℕ) / 2, by omega⟩)).2 := by
  delta bkpShiftedPairedModes; rfl

/-- List of shifted BKP-paired AKP modes associated to `p : K` and `ms : List (BKPMode K)`. -/
def bkpShiftedPairedList (p : K) (ms : List (BKPMode K)) : List (AKPMode K) :=
  ms.flatMap fun m ↦ [(bkpShiftedPairAKP p m).1, (bkpShiftedPairAKP p m).2]

theorem bkpShiftedPairedList_def (p : K) (ms : List (BKPMode K)) :
    bkpShiftedPairedList p ms =
      ms.flatMap fun m ↦ [(bkpShiftedPairAKP p m).1, (bkpShiftedPairAKP p m).2] := by
  delta bkpShiftedPairedList; rfl

@[simp] theorem bkpShiftedPairedList_nil (p : K) :
    bkpShiftedPairedList p ([] : List (BKPMode K)) = [] := by
  delta bkpShiftedPairedList; rfl

@[simp] theorem bkpShiftedPairedList_cons (p : K) (m : BKPMode K) (ms : List (BKPMode K)) :
    bkpShiftedPairedList p (m :: ms) =
      (bkpShiftedPairAKP p m).1 :: (bkpShiftedPairAKP p m).2 :: bkpShiftedPairedList p ms := by
  delta bkpShiftedPairedList; rfl

theorem bkpShiftedPairedList_append (p : K) (ms₁ ms₂ : List (BKPMode K)) :
    bkpShiftedPairedList p (ms₁ ++ ms₂) =
      bkpShiftedPairedList p ms₁ ++ bkpShiftedPairedList p ms₂ := by
  delta bkpShiftedPairedList; exact List.flatMap_append

private theorem flatMap_pair_eq_ofFn {α β : Type*} (f₁ f₂ : α → β) {g : ℕ}
    (modes : Fin g → α) :
    (List.ofFn modes).flatMap (fun m ↦ [f₁ m, f₂ m]) =
      List.ofFn (fun i : Fin (2 * g) ↦
        if (i : ℕ) % 2 = 0 then f₁ (modes ⟨(i : ℕ) / 2, by omega⟩)
        else f₂ (modes ⟨(i : ℕ) / 2, by omega⟩)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.ofFn_succ, List.flatMap_cons, ih (fun i ↦ modes i.succ)]
    refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
    · simp
    · rcases k with _ | _ | k
      · simp
      · simp
      · simp only [List.length_ofFn] at hk₂
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_ofFn]
        have hm : (k + 2) % 2 = k % 2 := by omega
        have hd : (⟨(k + 2) / 2, by omega⟩ : Fin (g + 1)) =
            (⟨k / 2, by omega⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
        simp only [hm, hd]

theorem bkpPairedList_ofFn {g : ℕ} (modes : Fin g → BKPMode K) :
    bkpPairedList (List.ofFn modes) = List.ofFn (bkpPairedModes modes) := by
  rw [bkpPairedList_def, flatMap_pair_eq_ofFn]
  exact congrArg List.ofFn (funext fun i ↦ (bkpPairedModes_def modes i).symm)

theorem thetaA_bkpPairedList_ofFn {g : ℕ} (modes : Fin g → BKPMode K) :
    thetaA (bkpPairedList (List.ofFn modes)) = thetaAFin (bkpPairedModes modes) := by
  rw [bkpPairedList_ofFn, thetaAFin_def]

theorem bkpShiftedPairedList_ofFn {g : ℕ} (p : K) (modes : Fin g → BKPMode K) :
    bkpShiftedPairedList p (List.ofFn modes) = List.ofFn (bkpShiftedPairedModes p modes) := by
  rw [bkpShiftedPairedList_def, flatMap_pair_eq_ofFn]
  exact congrArg List.ofFn (funext fun i ↦ (bkpShiftedPairedModes_def p modes i).symm)

theorem thetaA_bkpShiftedPairedList_ofFn {g : ℕ} (p : K) (modes : Fin g → BKPMode K) :
    thetaA (bkpShiftedPairedList p (List.ofFn modes)) =
      thetaAFin (bkpShiftedPairedModes p modes) := by
  rw [bkpShiftedPairedList_ofFn, thetaAFin_def]

end PairedModes

/-! ### 3. Complete-square factorization `Θ_A = τ_B^2` (`\label{factor1}`) -/

section Factor1

variable {K : Type*} [Field K]

private def bkpColSwap (g : ℕ) : Equiv.Perm (Fin (2 * g)) where
  toFun a :=
    ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) + 1 else (a : ℕ) - 1,
      by have ha := a.isLt; split_ifs <;> omega⟩
  invFun a :=
    ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) + 1 else (a : ℕ) - 1,
      by have ha := a.isLt; split_ifs <;> omega⟩
  left_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)

private theorem bkpColSwap_div {g : ℕ} (a : Fin (2 * g)) :
    (bkpColSwap g a : ℕ) / 2 = (a : ℕ) / 2 := by
  dsimp [bkpColSwap]; split_ifs <;> omega

private theorem bkpColSwap_mod {g : ℕ} (a : Fin (2 * g)) :
    ((bkpColSwap g a : ℕ) % 2 = 0) ↔ ((a : ℕ) % 2 ≠ 0) := by
  dsimp [bkpColSwap]; split_ifs <;> omega

private theorem sign_bkpColSwap (g : ℕ) :
    Equiv.Perm.sign (bkpColSwap g) = (-1 : ℤˣ) ^ g := by
  induction g with
  | zero =>
    have h1 : bkpColSwap 0 = 1 := by ext a; exact absurd a.isLt (by omega)
    simp [h1]
  | succ g ih =>
    let e : Fin 2 ⊕ Fin (2 * g) ≃ Fin (2 * (g + 1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    have heq : bkpColSwap (g + 1) =
        Equiv.permCongr e ((Equiv.swap (0 : Fin 2) 1).sumCongr (bkpColSwap g)) := by
      ext a
      obtain ⟨x, rfl⟩ := e.surjective a
      simp only [Equiv.permCongr_apply, e.symm_apply_apply]
      rcases x with i | k
      · fin_cases i
        · simp [e, bkpColSwap, Nat.mod_eq_of_lt (by omega : 1 < 2 * (g + 1))]
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, bkpColSwap, Equiv.coe_fn_mk, e,
            Equiv.trans_apply, finSumFinEquiv_apply_left, Fin.val_castAdd, finCongr_apply,
            Fin.val_cast]
          simp [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, e, Equiv.trans_apply,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, bkpColSwap,
          Equiv.coe_fn_mk, Fin.val_natAdd]
        have hm : (2 + (k : ℕ)) % 2 = (k : ℕ) % 2 := by omega
        rw [hm]
        split_ifs <;> omega
    rw [heq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), ih, pow_succ']

private theorem det_bkpRowNeg (R : Type*) [CommRing R] (g : ℕ) :
    (Matrix.diagonal (fun a : Fin (2 * g) ↦
      if (a : ℕ) % 2 = 0 then (1 : R) else -1)).det = (-1 : R) ^ g := by
  rw [Matrix.det_diagonal]
  induction g with
  | zero => simp
  | succ g ih =>
    let e : Fin 2 ⊕ Fin (2 * g) ≃ Fin (2 * (g + 1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.prod_equiv e (fun x ↦
        if (e x : ℕ) % 2 = 0 then (1 : R) else -1) _ (fun _ ↦ rfl),
      Fintype.prod_sum_type, Fin.prod_univ_two]
    have h0 : ((e (Sum.inl 0) : Fin (2 * (g + 1))) : ℕ) = 0 := by simp [e]
    have h1 : ((e (Sum.inl 1) : Fin (2 * (g + 1))) : ℕ) = 1 := by simp [e]
    have hk : ∀ k : Fin (2 * g), ((e (Sum.inr k) : Fin (2 * (g + 1))) : ℕ) % 2 =
        (k : ℕ) % 2 := fun k ↦ by simp [e]
    simp only [h0, h1, hk, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero, one_mul]
    rw [ih, pow_succ']

private theorem bkpNodes_add_ne_zero {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0)
    (a b : Fin (2 * g)) :
    bkpNodes modes a + bkpNodes modes b ≠ 0 := by
  rw [bkpNodes_def, bkpNodes_def]
  split_ifs with ha hb hb
  · exact hxx _ _
  · rw [← sub_eq_add_neg]; exact hxy_sub _ _
  · rw [add_comm, ← sub_eq_add_neg]; exact hxy_sub _ _
  · rw [← neg_add]; exact neg_ne_zero.mpr (hyy _ _)

private theorem bkpPairedModes_sub_ne_zero {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0)
    (a b : Fin (2 * g)) :
    (bkpPairedModes modes a).paramX - (bkpPairedModes modes b).paramY ≠ 0 := by
  rw [bkpPairedModes_def, bkpPairedModes_def]
  split_ifs with ha hb hb <;>
    simp only [bkpPairAKP_fst_paramX, bkpPairAKP_fst_paramY,
      bkpPairAKP_snd_paramX, bkpPairAKP_snd_paramY]
  · exact hxy_sub _ _
  · rw [sub_neg_eq_add]; exact hxx _ _
  · exact fun he ↦ hyy ⟨(a : ℕ) / 2, by omega⟩ ⟨(b : ℕ) / 2, by omega⟩
      (by linear_combination -he)
  · exact fun he ↦ hxy_sub ⟨(b : ℕ) / 2, by omega⟩ ⟨(a : ℕ) / 2, by omega⟩
      (by linear_combination he)

/-- **Statement 3.1 (`\label{factor1}`)**: the `2 * g`-soliton AKP `Θ`-function evaluated on
BKP-paired amplitudes equals the square of the `g`-soliton BKP `τ`-function. -/
theorem thetaAFin_bkpPaired_eq_tauBFin_sq {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_add : ∀ i, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0) :
    thetaAFin (bkpPairedModes modes) = (tauBFin modes) ^ 2 := by
  let Z : Fin (2 * g) → K := bkpNodes modes
  let Kmat : Fin (2 * g) → Fin (2 * g) → K := fun a b ↦ (Z a + Z b)⁻¹
  let w : Fin (2 * g) → K := bkpWeights modes
  let u : Fin g → K := fun i ↦
    (modes i).amp * cayleyE (modes i).paramX (modes i).paramY
  have hZadd : ∀ a b, Z a + Z b ≠ 0 :=
    bkpNodes_add_ne_zero modes hxy_sub hxx hyy
  have h2Z : ∀ a, 2 * Z a ≠ 0 := fun a ↦ by
    rw [two_mul]; exact hZadd a a
  have htheta : thetaAFin (bkpPairedModes modes) =
      (akpMatrix (bkpPairedModes modes)).det :=
    thetaAFin_eq_det (bkpPairedModes modes)
      (bkpPairedModes_sub_ne_zero modes hxy_sub hxx hyy)
  have htau : (tauBFin modes) ^ 2 = (bkpMatrix modes).det := by
    rw [tauBFin_eq_pfaffian modes hxy_add hxy_sub (fun i j _ ↦ hxx i j)
      (fun i j _ ↦ hyy i j), (isAlternating_bkpMatrix modes).pfaffian_sq_eq_det]
  let M₁ : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
    Matrix.symplecticBlockDiag g K +
      Matrix.of fun a b : Fin (2 * g) ↦ w a * (2 * Z a) * Kmat a b * w b
  let M₂ : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
    Matrix.symplecticBlockDiag g K +
      Matrix.of fun a b : Fin (2 * g) ↦ u ⟨(a : ℕ) / 2, by omega⟩ * (2 * Z a) * Kmat a b
  have hM₁_eq : M₁ = bkpMatrix modes + Matrix.of (fun a b ↦ w a * w b) := by
    ext a b
    simp only [M₁, Matrix.add_apply, Matrix.of_apply, bkpMatrix_apply]
    by_cases hab : a = b
    · subst hab
      have h2Za : (2 * Z a) * Kmat a a = 1 := by
        dsimp [Kmat]
        rw [← two_mul]
        exact mul_inv_cancel₀ (h2Z a)
      simp only [↓reduceIte, add_zero]
      rw [mul_assoc (w a) (2 * Z a) (Kmat a a), h2Za, mul_one]
    · simp only [hab, ↓reduceIte, cayleyE_def]
      have hza : Z a + Z b ≠ 0 := hZadd a b
      have hE : w a * w b * ((Z a - Z b) / (Z a + Z b)) + w a * w b =
          w a * (2 * Z a) * Kmat a b * w b := by
        dsimp [Kmat]
        field_simp [hza]
        ring
      rw [add_assoc, hE]
  have hdet_M₁ : M₁.det = (bkpMatrix modes).det := by
    rw [hM₁_eq]
    exact det_add_vecMulVec_of_isAlternating (isAlternating_bkpMatrix modes) w
  have hdet_M₁_M₂ : M₁.det = M₂.det := by
    let α : Fin g → Polynomial K := fun i ↦ Polynomial.C (u i) + Polynomial.X
    let wP : Fin (2 * g) → Polynomial K := fun a ↦
      if (a : ℕ) % 2 = 0 then α ⟨(a : ℕ) / 2, by omega⟩ else 1
    let M₁P : Matrix (Fin (2 * g)) (Fin (2 * g)) (Polynomial K) :=
      Matrix.symplecticBlockDiag g (Polynomial K) +
        Matrix.of fun a b : Fin (2 * g) ↦
          wP a * (2 * Polynomial.C (Z a)) * Polynomial.C (Kmat a b) * wP b
    let M₂P : Matrix (Fin (2 * g)) (Fin (2 * g)) (Polynomial K) :=
      Matrix.symplecticBlockDiag g (Polynomial K) +
        Matrix.of fun a b : Fin (2 * g) ↦
          α ⟨(a : ℕ) / 2, by omega⟩ * (2 * Polynomial.C (Z a)) * Polynomial.C (Kmat a b)
    let LP : Matrix (Fin (2 * g)) (Fin (2 * g)) (Polynomial K) :=
      Matrix.diagonal fun a ↦ if (a : ℕ) % 2 = 0 then 1 else α ⟨(a : ℕ) / 2, by omega⟩
    let RP : Matrix (Fin (2 * g)) (Fin (2 * g)) (Polynomial K) :=
      Matrix.diagonal fun a ↦ if (a : ℕ) % 2 = 0 then α ⟨(a : ℕ) / 2, by omega⟩ else 1
    have hLR_mul : LP * M₁P = M₂P * RP := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [LP, RP, Matrix.diagonal_mul, Matrix.mul_diagonal, M₁P, M₂P,
        Matrix.add_apply, Matrix.of_apply, mul_add, add_mul]
      congr 1
      · simp only [Matrix.symplecticBlockDiag_apply]
        by_cases hdiv : (a : ℕ) / 2 = (b : ℕ) / 2
        · simp only [hdiv, ↓reduceIte]
          by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0 <;>
            simp [ha, hb]
        · simp [hdiv]
      · dsimp only [wP]
        by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]; ring
        · simp [ha, hb]; ring
    have hLR_det : LP.det = RP.det := by
      simp only [LP, RP, Matrix.det_diagonal]
      refine Fintype.prod_equiv (bkpColSwap g) _ _ fun a ↦ ?_
      simp only [bkpColSwap_mod, bkpColSwap_div]
      by_cases h : (a : ℕ) % 2 = 0 <;> simp [h]
    have hLP_ne : LP.det ≠ 0 := by
      simp only [LP, Matrix.det_diagonal]
      rw [Finset.prod_ne_zero_iff]
      intro a _
      split_ifs
      · exact one_ne_zero
      · intro h0
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
        simp [α] at hc
    have hdetP : M₁P.det = M₂P.det := by
      have hm := congrArg Matrix.det hLR_mul
      rw [Matrix.det_mul, Matrix.det_mul, ← hLR_det, mul_comm M₂P.det LP.det] at hm
      exact mul_left_cancel₀ hLP_ne hm
    let ev : Polynomial K →+* K := Polynomial.evalRingHom 0
    have hevJ : ∀ a b, ev (Matrix.symplecticBlockDiag g (Polynomial K) a b) =
        Matrix.symplecticBlockDiag g K a b := fun a b ↦ by
      simp only [Matrix.symplecticBlockDiag_apply]
      split_ifs <;> simp [ev]
    have hev₁ : ev.mapMatrix M₁P = M₁ := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M₁P, M₁, Matrix.add_apply,
        Matrix.of_apply, map_add, map_mul, hevJ]
      have hw : ev (wP a) = w a := by
        dsimp [wP, w, α, ev, u]
        rw [bkpWeights_def]
        split_ifs <;> simp
      have hwb : ev (wP b) = w b := by
        dsimp [wP, w, α, ev, u]
        rw [bkpWeights_def]
        split_ifs <;> simp
      simp [ev, hw, hwb]
    have hev₂ : ev.mapMatrix M₂P = M₂ := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M₂P, M₂, Matrix.add_apply,
        Matrix.of_apply, map_add, map_mul, hevJ]
      simp [ev, α]
    have h := congrArg ev hdetP
    rw [ev.map_det, ev.map_det, hev₁, hev₂] at h
    exact h
  have hM₂_akp :
      Matrix.diagonal (fun a : Fin (2 * g) ↦ if (a : ℕ) % 2 = 0 then (1 : K) else -1) *
        (akpMatrix (bkpPairedModes modes)).submatrix id (bkpColSwap g) = M₂ := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq, akpMatrix_apply,
      bkpPairedModes_apply, M₂, Matrix.add_apply, Matrix.of_apply]
    have hσ_eq : (a = bkpColSwap g b) ↔
        ((a : ℕ) / 2 = (b : ℕ) / 2 ∧ (a : ℕ) % 2 ≠ (b : ℕ) % 2) := by
      constructor
      · intro h
        have hv := congrArg Fin.val h
        have hd := bkpColSwap_div b
        have hm := bkpColSwap_mod b
        rw [← hv] at hd hm
        exact ⟨hd, fun he ↦ iff_not_self (by rwa [he] at hm)⟩
      · rintro ⟨hd, hm⟩
        apply Fin.ext
        dsimp [bkpColSwap]
        split_ifs with hb <;> omega
    have hJ : (if (a : ℕ) % 2 = 0 then (1 : K) else -1) *
        (if a = bkpColSwap g b then 1 else 0) = Matrix.symplecticBlockDiag g K a b := by
      rw [Matrix.symplecticBlockDiag_apply]
      by_cases hdiv : (a : ℕ) / 2 = (b : ℕ) / 2
      · have hσ : a = bkpColSwap g b ↔ (a : ℕ) % 2 ≠ (b : ℕ) % 2 := by
          rw [hσ_eq]; exact and_iff_right hdiv
        simp only [hdiv, ↓reduceIte, hσ]
        by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0
        · simp [ha, hb]
        · have hb1 : (b : ℕ) % 2 = 1 := by omega
          simp [ha, hb1]
        · have ha1 : (a : ℕ) % 2 = 1 := by omega
          simp [ha1, hb]
        · have ha1 : (a : ℕ) % 2 = 1 := by omega
          have hb1 : (b : ℕ) % 2 = 1 := by omega
          simp [ha1, hb1]
      · have hne : a ≠ bkpColSwap g b := by rw [ne_eq, hσ_eq]; exact fun h ↦ hdiv h.1
        simp [hdiv, hne]
    have hden : (if (a : ℕ) % 2 = 0 then (modes ⟨(a : ℕ) / 2, by omega⟩).paramX
        else -(modes ⟨(a : ℕ) / 2, by omega⟩).paramY) -
        (if (bkpColSwap g b : ℕ) % 2 = 0 then
          (modes ⟨(bkpColSwap g b : ℕ) / 2, by omega⟩).paramY
        else -(modes ⟨(bkpColSwap g b : ℕ) / 2, by omega⟩).paramX) = Z a + Z b := by
      simp only [bkpColSwap_mod, bkpColSwap_div, Z, bkpNodes_def]
      by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0 <;>
        simp [ha, hb] <;> ring
    have hterm : (if (a : ℕ) % 2 = 0 then (1 : K) else -1) *
        ((if (a : ℕ) % 2 = 0 then
            (bkpPairAKP (modes ⟨(a : ℕ) / 2, by omega⟩)).1.amp *
              ((modes ⟨(a : ℕ) / 2, by omega⟩).paramX -
                (modes ⟨(a : ℕ) / 2, by omega⟩).paramY)
          else
            (bkpPairAKP (modes ⟨(a : ℕ) / 2, by omega⟩)).2.amp *
              (-(modes ⟨(a : ℕ) / 2, by omega⟩).paramY -
                -(modes ⟨(a : ℕ) / 2, by omega⟩).paramX)) / (Z a + Z b)) =
        u ⟨(a : ℕ) / 2, by omega⟩ * (2 * Z a) * Kmat a b := by
      simp only [u, Z, bkpNodes_def, Kmat]
      have ha_add : (modes ⟨(a : ℕ) / 2, by omega⟩).paramX +
          (modes ⟨(a : ℕ) / 2, by omega⟩).paramY ≠ 0 := hxy_add _
      split_ifs with ha hb <;>
        simp only [bkpPairAKP_fst_amp, bkpPairAKP_snd_amp, cayleyE_def] <;>
        field_simp [ha_add] <;> ring
    rw [mul_add, hJ]
    congr 1
    rw [← hterm, ← hden]
    by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0 <;>
      simp [ha, hb, bkpColSwap_mod, bkpColSwap_div]
  have hdet_M₂ : M₂.det = (akpMatrix (bkpPairedModes modes)).det := by
    have hm := congrArg Matrix.det hM₂_akp
    rw [Matrix.det_mul, det_bkpRowNeg, Matrix.det_permute', sign_bkpColSwap] at hm
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at hm
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hm
    exact hm.symm
  rw [htheta, htau, ← hdet_M₁, hdet_M₁_M₂, hdet_M₂]

/-- List version of Statement 3.1 (`\label{factor1}`): `thetaA (bkpPairedList ms) = tauB ms ^ 2`.
-/
theorem thetaA_bkpPaired_eq_tauB_sq (ms : List (BKPMode K))
    (hxy_add : ∀ m ∈ ms, m.paramX + m.paramY ≠ 0)
    (hxy_sub : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramX - m₂.paramY ≠ 0)
    (hxx : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramX + m₂.paramX ≠ 0)
    (hyy : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramY + m₂.paramY ≠ 0) :
    thetaA (bkpPairedList ms) = (tauB ms) ^ 2 := by
  let modes : Fin ms.length → BKPMode K := fun i ↦ ms[i]
  have hms : List.ofFn modes = ms := List.ofFn_getElem
  rw [← hms, thetaA_bkpPairedList_ofFn, ← tauBFin_def]
  exact thetaAFin_bkpPaired_eq_tauBFin_sq modes
    (fun i ↦ hxy_add _ (List.getElem_mem _))
    (fun i j ↦ hxy_sub _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j ↦ hxx _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j ↦ hyy _ (List.getElem_mem _) _ (List.getElem_mem _))

end Factor1

/-! ### 4. Shifted bilinear factorization `Θ_A = τ_B τ_{B,k}` (`\label{scenario2,factor2}`) -/

section Factor2

variable {K : Type*} [Field K]

private def mapBKPMode {L : Type*} [CommRing L] (φ : K →+* L) (m : BKPMode K) :
    BKPMode L :=
  ⟨φ m.amp, φ m.paramX, φ m.paramY⟩

private theorem tauB_map {L : Type*} [Field L] (φ : K →+* L) (ms : List (BKPMode K)) :
    tauB (ms.map (mapBKPMode φ)) = φ (tauB ms) := by
  have haux : ∀ (n : ℕ) (l : List (BKPMode K)), l.length = n →
      tauB (l.map (mapBKPMode φ)) = φ (tauB l) := by
    intro n; induction n with
    | zero =>
      rintro (_ | ⟨_, _⟩) hl
      · simp
      · simp at hl
    | succ n ih =>
      rintro (_ | ⟨m, l⟩) hl
      · simp at hl
      · simp only [List.length_cons, Nat.succ.injEq] at hl
        rw [List.map_cons, tauB_cons, tauB_cons, map_add, map_mul, ih l hl]
        have hmap : (l.map (mapBKPMode φ)).map (bkpContract (mapBKPMode φ m)) =
            (l.map (bkpContract m)).map (mapBKPMode φ) := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun a _ ↦ ?_
          ext <;> simp [mapBKPMode, bkpContract_def, bkpPhase_def, cayleyE_def]
        rw [hmap, ih (l.map (bkpContract m)) (by simpa using hl)]
        rfl
  exact haux ms.length ms rfl

private theorem ofFn_snoc {α : Type*} {g : ℕ} (f : Fin g → α) (x : α) :
    List.ofFn (Fin.snoc f x) = List.ofFn f ++ [x] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_ofFn] at hk₁
  by_cases hk : k < g
  · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hk), List.getElem_ofFn,
      show (⟨k, hk₁⟩ : Fin (g + 1)) = (⟨k, hk⟩ : Fin g).castSucc from rfl, Fin.snoc_castSucc]
  · have hkg : k = g := by omega
    subst hkg
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
    exact Fin.snoc_last (α := fun _ ↦ α) x f

private def HasZeroVal (r : RatFunc K) (a : K) : Prop :=
  ∃ p q : Polynomial K, q.eval 0 ≠ 0 ∧
    r = algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q ∧
    a = p.eval 0 / q.eval 0

private theorem HasZeroVal.unique {r : RatFunc K} {a b : K}
    (ha : HasZeroVal r a) (hb : HasZeroVal r b) : a = b := by
  obtain ⟨p₁, q₁, hq₁0, hr₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂0, hr₂, rfl⟩ := hb
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ hq₁0 (by simp [h])
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ hq₂0 (by simp [h])
  have ha₁ : algebraMap (Polynomial K) (RatFunc K) q₁ ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq₁_ne
  have ha₂ : algebraMap (Polynomial K) (RatFunc K) q₂ ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq₂_ne
  have heq : algebraMap (Polynomial K) (RatFunc K) (p₁ * q₂) =
      algebraMap (Polynomial K) (RatFunc K) (p₂ * q₁) := by
    have hdiv := hr₁.symm.trans hr₂
    rw [div_eq_div_iff ha₁ ha₂, ← map_mul, ← map_mul] at hdiv
    exact hdiv
  have hpoly : p₁ * q₂ = p₂ * q₁ := RatFunc.algebraMap_injective K heq
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_mul] at hev
  exact (div_eq_div_iff hq₁0 hq₂0).mpr hev

private theorem hasZeroVal_C (c : K) : HasZeroVal (RatFunc.C c) c :=
  ⟨Polynomial.C c, 1, by simp, by simp [RatFunc.algebraMap_C], by simp⟩

private theorem hasZeroVal_X : HasZeroVal (RatFunc.X : RatFunc K) 0 :=
  ⟨Polynomial.X, 1, by simp, by simp, by simp⟩

private theorem hasZeroVal_add {r₁ r₂ : RatFunc K} {a₁ a₂ : K}
    (h₁ : HasZeroVal r₁ a₁) (h₂ : HasZeroVal r₂ a₂) :
    HasZeroVal (r₁ + r₂) (a₁ + a₂) := by
  obtain ⟨p₁, q₁, hq₁, rfl, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, rfl, rfl⟩ := h₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · have ha₁ : algebraMap (Polynomial K) (RatFunc K) q₁ ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h ↦ hq₁ (by simp [h])
    have ha₂ : algebraMap (Polynomial K) (RatFunc K) q₂ ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h ↦ hq₂ (by simp [h])
    rw [div_add_div _ _ ha₁ ha₂, map_add, map_mul, map_mul, map_mul]; ring
  · rw [div_add_div _ _ hq₁ hq₂]; simp only [Polynomial.eval_add, Polynomial.eval_mul]; ring

private theorem hasZeroVal_sub {r₁ r₂ : RatFunc K} {a₁ a₂ : K}
    (h₁ : HasZeroVal r₁ a₁) (h₂ : HasZeroVal r₂ a₂) :
    HasZeroVal (r₁ - r₂) (a₁ - a₂) := by
  obtain ⟨p₁, q₁, hq₁, rfl, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, rfl, rfl⟩ := h₂
  refine ⟨p₁ * q₂ - p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · have ha₁ : algebraMap (Polynomial K) (RatFunc K) q₁ ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h ↦ hq₁ (by simp [h])
    have ha₂ : algebraMap (Polynomial K) (RatFunc K) q₂ ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h ↦ hq₂ (by simp [h])
    rw [div_sub_div _ _ ha₁ ha₂, map_sub, map_mul, map_mul, map_mul]; ring
  · rw [div_sub_div _ _ hq₁ hq₂]; simp only [Polynomial.eval_sub, Polynomial.eval_mul]; ring

private theorem hasZeroVal_mul {r₁ r₂ : RatFunc K} {a₁ a₂ : K}
    (h₁ : HasZeroVal r₁ a₁) (h₂ : HasZeroVal r₂ a₂) :
    HasZeroVal (r₁ * r₂) (a₁ * a₂) := by
  obtain ⟨p₁, q₁, hq₁, rfl, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, rfl, rfl⟩ := h₂
  refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · rw [div_mul_div_comm, map_mul, map_mul]
  · simp [div_mul_div_comm]

private theorem hasZeroVal_div {r₁ r₂ : RatFunc K} {a₁ a₂ : K}
    (h₁ : HasZeroVal r₁ a₁) (h₂ : HasZeroVal r₂ a₂) (ha₂ : a₂ ≠ 0) :
    HasZeroVal (r₁ / r₂) (a₁ / a₂) := by
  obtain ⟨p₁, q₁, hq₁, rfl, rfl⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, rfl, h₂eq⟩ := h₂
  have hp₂ : p₂.eval 0 ≠ 0 := fun h ↦ ha₂ (by simp [h₂eq, h])
  have ha₁ : algebraMap (Polynomial K) (RatFunc K) q₁ ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hq₁ (by simp [h])
  have ha₂' : algebraMap (Polynomial K) (RatFunc K) q₂ ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hq₂ (by simp [h])
  have hap₂ : algebraMap (Polynomial K) (RatFunc K) p₂ ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hp₂ (by simp [h])
  refine ⟨p₁ * q₂, q₁ * p₂, by simp [hq₁, hp₂], ?_, ?_⟩
  · rw [map_mul, map_mul]; field_simp [ha₁, ha₂', hap₂]
  · rw [h₂eq]; simp only [Polynomial.eval_mul]; field_simp [hq₁, hq₂, hp₂]

private theorem hasZeroVal_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (g : ι → K)
    (hf : ∀ i ∈ s, HasZeroVal (f i) (g i)) :
    HasZeroVal (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasZeroVal_C (0 : K)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact hasZeroVal_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasZeroVal_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (g : ι → K)
    (hf : ∀ i ∈ s, HasZeroVal (f i) (g i)) :
    HasZeroVal (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasZeroVal_C (1 : K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hasZeroVal_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasZeroVal_thetaAFin {n : ℕ}
    (modesF : Fin n → AKPMode (RatFunc K)) (modesK : Fin n → AKPMode K)
    (hamp : ∀ i, HasZeroVal (modesF i).amp (modesK i).amp)
    (hx : ∀ i, (modesF i).paramX = RatFunc.C (modesK i).paramX)
    (hy : ∀ i, (modesF i).paramY = RatFunc.C (modesK i).paramY) :
    HasZeroVal (thetaAFin modesF) (thetaAFin modesK) := by
  rw [thetaAFin_eq_sum_powerset, thetaAFin_eq_sum_powerset]
  refine hasZeroVal_sum Finset.univ _ _ fun I _ ↦ ?_
  simp only [akpSubsetTerm_def]
  refine hasZeroVal_mul (hasZeroVal_prod I _ _ fun i _ ↦ hamp i) ?_
  refine hasZeroVal_prod I _ _ fun i _ ↦
    hasZeroVal_prod (I.filter fun j ↦ i < j) _ _ fun j _ ↦ ?_
  rw [hx i, hy i, hx j, hy j]
  simpa only [akpPhase_def, map_sub, map_mul, map_div₀] using
    hasZeroVal_C (akpPhase (modesK i).paramX (modesK i).paramY
      (modesK j).paramX (modesK j).paramY)

private theorem hasZeroVal_tauBFin {n : ℕ}
    (modesF : Fin n → BKPMode (RatFunc K)) (modesK : Fin n → BKPMode K)
    (hamp : ∀ i, HasZeroVal (modesF i).amp (modesK i).amp)
    (hx : ∀ i, (modesF i).paramX = RatFunc.C (modesK i).paramX)
    (hy : ∀ i, (modesF i).paramY = RatFunc.C (modesK i).paramY) :
    HasZeroVal (tauBFin modesF) (tauBFin modesK) := by
  rw [tauBFin_eq_sum_powerset, tauBFin_eq_sum_powerset]
  refine hasZeroVal_sum Finset.univ _ _ fun I _ ↦ ?_
  simp only [bkpSubsetTerm_def]
  refine hasZeroVal_mul (hasZeroVal_prod I _ _ fun i _ ↦ hamp i) ?_
  refine hasZeroVal_prod I _ _ fun i _ ↦
    hasZeroVal_prod (I.filter fun j ↦ i < j) _ _ fun j _ ↦ ?_
  rw [hx i, hy i, hx j, hy j]
  simpa only [bkpPhase_def, cayleyE_def, map_sub, map_add, map_mul, map_div₀] using
    hasZeroVal_C (bkpPhase (modesK i).paramX (modesK i).paramY
      (modesK j).paramX (modesK j).paramY)

private theorem c_mul_X_add_one_ne_zero (c : K) :
    RatFunc.C c * (RatFunc.X : RatFunc K) + 1 ≠ 0 := by
  intro h0
  have heq : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c * Polynomial.X + 1) = 0 := by
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
  have hpoly : Polynomial.C c * Polynomial.X + 1 = 0 :=
    RatFunc.algebraMap_injective K (heq.trans (_root_.map_zero _).symm)
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp at hev

private theorem c_mul_X_sub_one_ne_zero (c : K) :
    RatFunc.C c * (RatFunc.X : RatFunc K) - 1 ≠ 0 := by
  intro h0
  have heq : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c * Polynomial.X - 1) = 0 := by
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
  have hpoly : Polynomial.C c * Polynomial.X - 1 = 0 :=
    RatFunc.algebraMap_injective K (heq.trans (_root_.map_zero _).symm)
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp at hev

private theorem c_add_inv_X_ne_zero (c : K) :
    RatFunc.C c + (RatFunc.X : RatFunc K)⁻¹ ≠ 0 := by
  intro h0
  have h := congrArg (· * (RatFunc.X : RatFunc K)) h0
  rw [add_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, zero_mul] at h
  exact c_mul_X_add_one_ne_zero c h

private theorem c_sub_inv_X_ne_zero (c : K) :
    RatFunc.C c - (RatFunc.X : RatFunc K)⁻¹ ≠ 0 := by
  intro h0
  have h := congrArg (· * (RatFunc.X : RatFunc K)) h0
  rw [sub_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, zero_mul] at h
  exact c_mul_X_sub_one_ne_zero c h

/-- Symmetry of the AKP two-soliton scattering phase under `(x, y) ↦ (-y, -x)`. -/
theorem akpPhase_flip (x y x' y' : K) :
    akpPhase (-y) (-x) (-y') (-x') = akpPhase x y x' y' := by
  simp only [akpPhase_def]
  rw [show (-y - -y') * (-x - -x') = (x - x') * (y - y') by ring,
    show (-y - -x') * (-x - -y') = (x - y') * (y - x') by ring]

/-- Invariance of `thetaAFin` under simultaneous mode involution `(F, x, y) ↦ (F, -y, -x)`. -/
theorem thetaAFin_flip {n : ℕ} (modes : Fin n → AKPMode K) :
    thetaAFin (fun i ↦ ⟨(modes i).amp, -(modes i).paramY, -(modes i).paramX⟩) =
      thetaAFin modes := by
  rw [thetaAFin_eq_sum_powerset, thetaAFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [akpSubsetTerm_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact akpPhase_flip _ _ _ _

private theorem bkpShifted_p_zero {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_add : ∀ i, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0)
    (hxp : ∀ i, (modes i).paramX + 0 ≠ 0)
    (hyp_add : ∀ i, (modes i).paramY + 0 ≠ 0)
    (hyp_sub : ∀ i, (modes i).paramY - 0 ≠ 0) :
    thetaAFin (bkpShiftedPairedModes 0 modes) =
      tauBFin modes * tauBFin (shiftBKPModesFin 0 modes) := by
  have hswap : bkpShiftedPairedModes 0 modes =
      fun c ↦ ⟨(bkpPairedModes modes (bkpColSwap g c)).amp,
        -(bkpPairedModes modes (bkpColSwap g c)).paramY,
        -(bkpPairedModes modes (bkpColSwap g c)).paramX⟩ := by
    funext c
    simp only [bkpShiftedPairedModes_apply, bkpPairedModes_apply, bkpColSwap_mod, bkpColSwap_div]
    have hx0 : (modes ⟨(c : ℕ) / 2, by omega⟩).paramX ≠ 0 := by
      simpa using hxp ⟨(c : ℕ) / 2, by omega⟩
    have hy0 : (modes ⟨(c : ℕ) / 2, by omega⟩).paramY ≠ 0 := by
      simpa using hyp_sub ⟨(c : ℕ) / 2, by omega⟩
    have hadd : (modes ⟨(c : ℕ) / 2, by omega⟩).paramX +
        (modes ⟨(c : ℕ) / 2, by omega⟩).paramY ≠ 0 := hxy_add _
    by_cases hc : (c : ℕ) % 2 = 0
    · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false]
      ext <;> simp only [bkpShiftedPairAKP_fst_amp, bkpPairAKP_snd_amp,
        bkpShiftedPairAKP_fst_paramX, bkpPairAKP_snd_paramX,
        bkpShiftedPairAKP_fst_paramY, bkpPairAKP_snd_paramY, neg_neg]
      · field_simp [hx0, hadd]; ring
    · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true]
      ext <;> simp only [bkpShiftedPairAKP_snd_amp, bkpPairAKP_fst_amp,
        bkpShiftedPairAKP_snd_paramX, bkpPairAKP_fst_paramX,
        bkpShiftedPairAKP_snd_paramY, bkpPairAKP_fst_paramY]
      · field_simp [hy0, hadd]; ring
  have hdet : thetaAFin (bkpPairedModes modes ∘ bkpColSwap g) =
      thetaAFin (bkpPairedModes modes) := by
    have hxy := bkpPairedModes_sub_ne_zero modes hxy_sub hxx hyy
    rw [thetaAFin_eq_det (bkpPairedModes modes ∘ bkpColSwap g)
        (fun i j ↦ hxy (bkpColSwap g i) (bkpColSwap g j)),
      thetaAFin_eq_det (bkpPairedModes modes) hxy]
    have hmat : akpMatrix (bkpPairedModes modes ∘ bkpColSwap g) =
        (akpMatrix (bkpPairedModes modes)).submatrix (bkpColSwap g) (bkpColSwap g) := by
      ext i j
      simp only [akpMatrix_apply, Function.comp_apply, Matrix.submatrix_apply,
        (bkpColSwap g).injective.eq_iff]
    rw [hmat, Matrix.det_submatrix_equiv_self]
  have htheta_eq : thetaAFin (bkpShiftedPairedModes 0 modes) =
      thetaAFin (bkpPairedModes modes) := by
    have hflip := thetaAFin_flip (bkpPairedModes modes ∘ bkpColSwap g)
    change thetaAFin (fun c ↦ ⟨(bkpPairedModes modes (bkpColSwap g c)).amp,
      -(bkpPairedModes modes (bkpColSwap g c)).paramY,
      -(bkpPairedModes modes (bkpColSwap g c)).paramX⟩) = _ at hflip
    rw [hswap, hflip, hdet]
  have hsq := thetaAFin_bkpPaired_eq_tauBFin_sq modes hxy_add hxy_sub hxx hyy
  have htau2 : shiftBKPModesFin 0 modes = modes := by
    funext i
    have hx0 : (modes i).paramX ≠ 0 := by simpa using hxp i
    have hy0 : (modes i).paramY ≠ 0 := by simpa using hyp_add i
    ext <;> simp only [shiftBKPModesFin_def, shiftBKPMode_def, solitonShiftOmega_def, cayleyE_def]
    · simp [hx0, hy0]
  rw [htheta_eq, hsq, htau2, sq]

/-- **Statement 3.2 (`\label{scenario2,factor2}`)**: the `2 * g`-soliton AKP `Θ`-function with
shifted paired amplitudes equals `τ_B * τ_{B,k}` for arbitrary soliton genus `g`. -/
theorem thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift {g : ℕ} (p : K)
    (modes : Fin g → BKPMode K) (h2 : (2 : K) ≠ 0)
    (hxy_add : ∀ i, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j, (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j, (modes i).paramY + (modes j).paramY ≠ 0)
    (hxp : ∀ i, (modes i).paramX + p ≠ 0)
    (hyp_add : ∀ i, (modes i).paramY + p ≠ 0)
    (hyp_sub : ∀ i, (modes i).paramY - p ≠ 0) :
    thetaAFin (bkpShiftedPairedModes p modes) =
      tauBFin modes * tauBFin (shiftBKPModesFin p modes) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact bkpShifted_p_zero modes hxy_add hxy_sub hxx hyy hxp hyp_add hyp_sub
  let F := RatFunc K
  let X : F := RatFunc.X
  let C : K →+* F := RatFunc.C
  let modesF : Fin g → BKPMode F := fun i ↦ mapBKPMode C (modes i)
  let ms : F → Fin (g + 1) → BKPMode F := fun f₀ ↦ Fin.snoc modesF ⟨f₀, C p, X⁻¹⟩
  have h2F : (2 : F) ≠ 0 := fun h ↦ by
    have h2C : C 2 = (2 : F) := map_ofNat C 2
    exact h2 (RatFunc.C_injective (h2C.trans h |>.trans (_root_.map_zero C).symm))
  have hC_ne : ∀ {a : K}, a ≠ 0 → C a ≠ 0 := fun ha h ↦
    ha (RatFunc.C_injective (h.trans (_root_.map_zero C).symm))
  have haddF : ∀ f₀ i, (ms f₀ i).paramX + (ms f₀ i).paramY ≠ 0 := fun f₀ i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [ms] using c_add_inv_X_ne_zero p
    | cast i =>
      have h := hC_ne (hxy_add i)
      rw [map_add] at h
      simpa [ms, modesF, mapBKPMode] using h
  have hsubF : ∀ f₀ i j, (ms f₀ i).paramX - (ms f₀ j).paramY ≠ 0 := fun f₀ i j ↦ by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simpa [ms] using c_sub_inv_X_ne_zero p
    · rename_i j
      have h : p - (modes j).paramY ≠ 0 := fun he ↦
        hyp_sub j (by linear_combination -he)
      have h' := hC_ne h
      rw [map_sub] at h'
      simpa [ms, modesF, mapBKPMode] using h'
    · rename_i i
      simpa [ms, modesF, mapBKPMode] using c_sub_inv_X_ne_zero (modes i).paramX
    · rename_i i j
      have h := hC_ne (hxy_sub i j)
      rw [map_sub] at h
      simpa [ms, modesF, mapBKPMode] using h
  have hxxF : ∀ f₀ i j, (ms f₀ i).paramX + (ms f₀ j).paramX ≠ 0 := fun f₀ i j ↦ by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · have h : p + p ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hp0
      have h' := hC_ne h
      rw [map_add] at h'
      simpa [ms] using h'
    · rename_i j
      have h := hC_ne (hxp j)
      rw [map_add, add_comm (C _)] at h
      simpa [ms, modesF, mapBKPMode] using h
    · rename_i i
      have h := hC_ne (hxp i)
      rw [map_add] at h
      simpa [ms, modesF, mapBKPMode] using h
    · rename_i i j
      have h := hC_ne (hxx i j)
      rw [map_add] at h
      simpa [ms, modesF, mapBKPMode] using h
  have hyyF : ∀ f₀ i j, (ms f₀ i).paramY + (ms f₀ j).paramY ≠ 0 := fun f₀ i j ↦ by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · intro h
      dsimp only [ms] at h
      rw [Fin.snoc_last (α := fun _ ↦ BKPMode F)] at h
      have h2x : (2 : F) * X⁻¹ = 0 := by linear_combination h
      exact h2F ((mul_eq_zero.mp h2x).resolve_right (inv_ne_zero RatFunc.X_ne_zero))
    · rename_i j
      simpa [ms, modesF, mapBKPMode, add_comm] using c_add_inv_X_ne_zero (modes j).paramY
    · rename_i i
      simpa [ms, modesF, mapBKPMode] using c_add_inv_X_ne_zero (modes i).paramY
    · rename_i i j
      have h := hC_ne (hyy i j)
      rw [map_add] at h
      simpa [ms, modesF, mapBKPMode] using h
  have hQ1 := thetaAFin_bkpPaired_eq_tauBFin_sq (ms 1)
    (haddF 1) (hsubF 1) (hxxF 1) (hyyF 1)
  have hQ2 := thetaAFin_bkpPaired_eq_tauBFin_sq (ms (-1))
    (haddF (-1)) (hsubF (-1)) (hxxF (-1)) (hyyF (-1))
  have hQdiff : thetaAFin (bkpPairedModes (ms 1)) - thetaAFin (bkpPairedModes (ms (-1))) =
      (tauBFin (ms 1)) ^ 2 - (tauBFin (ms (-1))) ^ 2 := by rw [hQ1, hQ2]
  let mB : BKPMode F := ⟨0, C p, X⁻¹⟩
  let τ₀ : F := tauB (List.ofFn modesF)
  let τ₁ : F := tauB ((List.ofFn modesF).map (bkpContract mB))
  have htau_expand : ∀ f₀ : F, tauBFin (ms f₀) = τ₀ + f₀ * τ₁ := fun f₀ ↦ by
    rw [tauBFin_def, show List.ofFn (ms f₀) = List.ofFn modesF ++ [⟨f₀, C p, X⁻¹⟩] from
      ofFn_snoc modesF ⟨f₀, C p, X⁻¹⟩, tauB_append_singleton]
    have hc : bkpContract (⟨f₀, C p, X⁻¹⟩ : BKPMode F) = bkpContract mB := by
      ext1 m'; ext <;> simp [bkpContract_def, mB]
    rw [hc]
  have hRHS_eq : (tauBFin (ms 1)) ^ 2 - (tauBFin (ms (-1))) ^ 2 = 4 * τ₀ * τ₁ := by
    rw [htau_expand 1, htau_expand (-1)]; ring
  let mA0 : AKPMode F := ⟨0, C p, X⁻¹⟩
  let mA1 : AKPMode F := ⟨0, -X⁻¹, -C p⟩
  let α₀ : F := 2 * C p / (C p + X⁻¹)
  let α₁ : F := 2 * X⁻¹ / (C p + X⁻¹)
  let L_A : List (AKPMode F) := bkpPairedList (List.ofFn modesF)
  let B₀ : F := thetaA (L_A.map (akpContract mA0))
  let B₁ : F := thetaA (L_A.map (akpContract mA1))
  have hLHS_expand : ∀ f₀ : F,
      thetaAFin (bkpPairedModes (ms f₀)) =
        thetaA L_A + f₀ * (α₀ * B₀ + α₁ * B₁) +
          f₀ ^ 2 * (α₀ * akpPhase (C p) X⁻¹ (-X⁻¹) (-C p) * α₁ *
            thetaA ((L_A.map (akpContract mA1)).map
              (akpContract ⟨f₀ * α₀, C p, X⁻¹⟩))) := fun f₀ ↦ by
    rw [← thetaA_bkpPairedList_ofFn,
      show List.ofFn (ms f₀) = List.ofFn modesF ++ [⟨f₀, C p, X⁻¹⟩] from
        ofFn_snoc modesF ⟨f₀, C p, X⁻¹⟩,
      bkpPairedList_append, bkpPairedList_cons, bkpPairedList_nil]
    have hpair1 : (bkpPairAKP (⟨f₀, C p, X⁻¹⟩ : BKPMode F)).1 = ⟨f₀ * α₀, C p, X⁻¹⟩ := by
      ext <;> simp [bkpPairAKP_def, α₀]; ring
    have hpair2 : (bkpPairAKP (⟨f₀, C p, X⁻¹⟩ : BKPMode F)).2 = ⟨f₀ * α₁, -X⁻¹, -C p⟩ := by
      ext <;> simp [bkpPairAKP_def, α₁]; ring
    rw [hpair1, hpair2,
      show L_A ++ [⟨f₀ * α₀, C p, X⁻¹⟩, ⟨f₀ * α₁, -X⁻¹, -C p⟩] =
        (L_A ++ [⟨f₀ * α₀, C p, X⁻¹⟩]) ++ [⟨f₀ * α₁, -X⁻¹, -C p⟩] by simp,
      thetaA_append_singleton, thetaA_append_singleton, List.map_append,
      List.map_cons, List.map_nil, thetaA_append_singleton]
    have hc0 : akpContract (⟨f₀ * α₀, C p, X⁻¹⟩ : AKPMode F) = akpContract mA0 := by
      ext1 m'; ext <;> simp [akpContract_def, mA0]
    have hc1 : akpContract (⟨f₀ * α₁, -X⁻¹, -C p⟩ : AKPMode F) = akpContract mA1 := by
      ext1 m'; ext <;> simp [akpContract_def, mA1]
    have hcomm_map : (L_A.map (akpContract mA1)).map
        (akpContract (akpContract mA1 ⟨f₀ * α₀, C p, X⁻¹⟩)) =
        (L_A.map (akpContract mA1)).map (akpContract ⟨f₀ * α₀, C p, X⁻¹⟩) := by
      refine List.map_congr_left fun a _ ↦ ?_
      ext <;> simp [akpContract_def]
    rw [hc1, hcomm_map, hc0]
    simp only [akpContract_amp]
    dsimp only [B₀, B₁, mA0, mA1]
    ring
  have hLHS_eq : thetaAFin (bkpPairedModes (ms 1)) - thetaAFin (bkpPairedModes (ms (-1))) =
      2 * (α₀ * B₀ + α₁ * B₁) := by
    have h1 := hLHS_expand 1
    have h2 := hLHS_expand (-1)
    have hcm : (L_A.map (akpContract mA1)).map (akpContract ⟨-1 * α₀, C p, X⁻¹⟩) =
        (L_A.map (akpContract mA1)).map (akpContract ⟨1 * α₀, C p, X⁻¹⟩) := by
      refine List.map_congr_left fun a _ ↦ ?_
      ext <;> simp [akpContract_def]
    rw [hcm] at h2
    rw [h1, h2]
    ring
  have hτ₀ : τ₀ = C (tauBFin modes) := by
    rw [tauBFin_def, ← tauB_map C (List.ofFn modes), List.map_ofFn]
    rfl
  have hτ₁ : HasZeroVal τ₁ (tauBFin (shiftBKPModesFin p modes)) := by
    have hτ₁_eq : τ₁ = tauBFin (bkpContract mB ∘ modesF) := by
      dsimp [τ₁]; rw [tauBFin_def, List.map_ofFn]
    rw [hτ₁_eq]
    refine hasZeroVal_tauBFin _ (shiftBKPModesFin p modes) ?_
      (fun i ↦ by simp [modesF, mapBKPMode, shiftBKPModesFin_def, shiftBKPMode_def]; rfl)
      (fun i ↦ by simp [modesF, mapBKPMode, shiftBKPModesFin_def, shiftBKPMode_def]; rfl)
    intro i
    let xi := (modes i).paramX
    let yi := (modes i).paramY
    let fi := (modes i).amp
    have hX : X ≠ 0 := RatFunc.X_ne_zero
    have hyX : C yi * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero yi
    have hxX_add : C xi * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero xi
    have hxX_sub : C xi * X - 1 ≠ 0 := c_mul_X_sub_one_ne_zero xi
    have hxi_p : C xi + C p ≠ 0 := by rw [← map_add]; exact hC_ne (hxp i)
    have hyi_p : C yi + C p ≠ 0 := by rw [← map_add]; exact hC_ne (hyp_add i)
    have hp_yi : C p + C yi ≠ 0 := by rw [add_comm]; exact hyi_p
    have hyi_mp : C yi - C p ≠ 0 := by rw [← map_sub]; exact hC_ne (hyp_sub i)
    have hE_eq : ∀ z : K, cayleyE (C z) X⁻¹ =
        (C z * X - 1) / (C z * X + 1) := fun z ↦ by
      rw [cayleyE_def]
      have hz1 : C z * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero z
      have hz2 : C z + X⁻¹ ≠ 0 := c_add_inv_X_ne_zero z
      field_simp [hX, hz1, hz2]
    have hphase_eq : bkpPhase (C xi) (C yi) (C p) X⁻¹ =
        C (solitonShiftOmega p xi yi) *
          (((C yi * X - 1) / (C yi * X + 1)) / ((C xi * X - 1) / (C xi * X + 1))) := by
      rw [bkpPhase_def, solitonShiftOmega_def, hE_eq yi, hE_eq xi, cayleyE_def, cayleyE_def]
      simp only [map_div₀]
      rw [cayleyE_def, cayleyE_def]
      simp only [map_div₀, map_sub, map_add]
      field_simp [hxi_p, hyi_p, hp_yi, hyi_mp, hxX_sub, hxX_add, hyX]
    have hamp_eq : (bkpContract mB (modesF i)).amp =
        C (fi * solitonShiftOmega p xi yi) *
          (((C yi * X - 1) / (C yi * X + 1)) / ((C xi * X - 1) / (C xi * X + 1))) := by
      simp only [bkpContract_amp, modesF, mapBKPMode, mB, map_mul]
      change C fi * bkpPhase (C xi) (C yi) (C p) X⁻¹ = _
      rw [hphase_eq]
      ring
    dsimp only [Function.comp_apply]
    rw [hamp_eq]
    have hval1 : HasZeroVal ((C yi * X - 1) / (C yi * X + 1)) (-1) := by
      simpa using hasZeroVal_div
        (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C yi) hasZeroVal_X) (hasZeroVal_C 1))
        (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C yi) hasZeroVal_X) (hasZeroVal_C 1))
        (by simp)
    have hval2 : HasZeroVal ((C xi * X - 1) / (C xi * X + 1)) (-1) := by
      simpa using hasZeroVal_div
        (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C xi) hasZeroVal_X) (hasZeroVal_C 1))
        (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C xi) hasZeroVal_X) (hasZeroVal_C 1))
        (by simp)
    have hval_rat : HasZeroVal
        (((C yi * X - 1) / (C yi * X + 1)) / ((C xi * X - 1) / (C xi * X + 1))) 1 := by
      simpa using hasZeroVal_div hval1 hval2 (neg_ne_zero.mpr one_ne_zero)
    simpa [shiftBKPModesFin_def, shiftBKPMode_def] using
      hasZeroVal_mul (hasZeroVal_C (fi * solitonShiftOmega p xi yi)) hval_rat
  have hα₀ : HasZeroVal α₀ 0 := by
    have hα₀_eq : α₀ = (C 2 * C p * X) / (C p * X + 1) := by
      dsimp [α₀]
      have hX : X ≠ 0 := RatFunc.X_ne_zero
      have hpX : C p * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero p
      have hpX' : C p + X⁻¹ ≠ 0 := c_add_inv_X_ne_zero p
      rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
      field_simp [hX, hpX, hpX']
    rw [hα₀_eq]
    simpa using hasZeroVal_div
      (hasZeroVal_mul (hasZeroVal_mul (hasZeroVal_C 2) (hasZeroVal_C p)) hasZeroVal_X)
      (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C p) hasZeroVal_X) (hasZeroVal_C 1))
      (by simp)
  have hα₁ : HasZeroVal α₁ 2 := by
    have hα₁_eq : α₁ = C 2 / (C p * X + 1) := by
      dsimp [α₁]
      have hX : X ≠ 0 := RatFunc.X_ne_zero
      have hpX : C p * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero p
      have hpX' : C p + X⁻¹ ≠ 0 := c_add_inv_X_ne_zero p
      rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
      field_simp [hX, hpX, hpX']
    rw [hα₁_eq]
    simpa using hasZeroVal_div (hasZeroVal_C 2)
      (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C p) hasZeroVal_X) (hasZeroVal_C 1))
      (by simp)
  have hL_A : L_A = List.ofFn (bkpPairedModes modesF) := by
    dsimp [L_A]; exact bkpPairedList_ofFn modesF
  have hB₀ : ∃ b₀ : K, HasZeroVal B₀ b₀ := by
    let modesK0 : Fin (2 * g) → AKPMode K := fun a ↦
      if (a : ℕ) % 2 = 0 then
        let m := modes ⟨(a : ℕ) / 2, by omega⟩
        ⟨2 * m.paramX / (m.paramX + m.paramY) * m.amp * ((m.paramX - p) / (m.paramY - p)),
          m.paramX, m.paramY⟩
      else
        let m := modes ⟨(a : ℕ) / 2, by omega⟩
        ⟨2 * m.paramY / (m.paramX + m.paramY) * m.amp * ((-m.paramY - p) / (-m.paramX - p)),
          -m.paramY, -m.paramX⟩
    refine ⟨thetaAFin modesK0, ?_⟩
    have hB₀_eq : B₀ = thetaAFin (akpContract mA0 ∘ bkpPairedModes modesF) := by
      dsimp [B₀]; rw [hL_A, thetaAFin_def, List.map_ofFn]
    rw [hB₀_eq]
    refine hasZeroVal_thetaAFin _ modesK0 ?_ ?_ ?_
    · intro a
      simp only [Function.comp_apply, akpContract_amp, mA0, bkpPairedModes_apply, modesK0]
      split_ifs with ha
      · set m := modes ⟨(a : ℕ) / 2, by omega⟩
        have hX : X ≠ 0 := RatFunc.X_ne_zero
        have hxX : C m.paramX * X - 1 ≠ 0 := c_mul_X_sub_one_ne_zero m.paramX
        have hxX' : C m.paramX - X⁻¹ ≠ 0 := c_sub_inv_X_ne_zero m.paramX
        have hyp : C m.paramY - C p ≠ 0 := by rw [← map_sub]; exact hC_ne (hyp_sub _)
        have hph : akpPhase (C m.paramX) (C m.paramY) (C p) X⁻¹ =
            C ((m.paramX - p) / (m.paramY - p)) *
              ((C m.paramY * X - 1) / (C m.paramX * X - 1)) := by
          rw [akpPhase_def]
          simp only [map_div₀, map_sub]
          field_simp [hX, hxX, hxX', hyp]
        have hval_rat : HasZeroVal ((C m.paramY * X - 1) / (C m.paramX * X - 1)) 1 := by
          simpa using hasZeroVal_div
            (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C m.paramY) hasZeroVal_X)
              (hasZeroVal_C 1))
            (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C m.paramX) hasZeroVal_X)
              (hasZeroVal_C 1))
            (by simp)
        simp only [modesF, mapBKPMode, bkpPairAKP_fst_amp, bkpPairAKP_fst_paramX,
          bkpPairAKP_fst_paramY]
        rw [hph]
        have hC_amp : (2 : F) * C m.paramX / (C m.paramX + C m.paramY) * C m.amp *
            C ((m.paramX - p) / (m.paramY - p)) =
            C (2 * m.paramX / (m.paramX + m.paramY) * m.amp *
              ((m.paramX - p) / (m.paramY - p))) := by
          rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
          simp only [← map_mul, ← map_add, ← map_div₀]
        rw [← mul_assoc, hC_amp]
        simpa using hasZeroVal_mul
          (hasZeroVal_C (2 * m.paramX / (m.paramX + m.paramY) * m.amp *
            ((m.paramX - p) / (m.paramY - p))))
          hval_rat
      · set m := modes ⟨(a : ℕ) / 2, by omega⟩
        have hX : X ≠ 0 := RatFunc.X_ne_zero
        have hyX : -C m.paramY * X - 1 ≠ 0 := by
          simpa [← map_neg] using c_mul_X_sub_one_ne_zero (-m.paramY)
        have hyX' : -C m.paramY - X⁻¹ ≠ 0 := by
          simpa [← map_neg] using c_sub_inv_X_ne_zero (-m.paramY)
        have hxp' : -C m.paramX - C p ≠ 0 := by
          have h : -m.paramX - p ≠ 0 := fun he ↦ hxp ⟨(a : ℕ) / 2, by omega⟩ (by
            linear_combination -he)
          simpa [← map_neg, ← map_sub] using hC_ne h
        have hph : akpPhase (-C m.paramY) (-C m.paramX) (C p) X⁻¹ =
            C ((-m.paramY - p) / (-m.paramX - p)) *
              ((-C m.paramX * X - 1) / (-C m.paramY * X - 1)) := by
          rw [akpPhase_def]
          simp only [map_div₀, map_sub, map_neg]
          field_simp [hX, hyX, hyX', hxp']
        have hval_rat : HasZeroVal ((-C m.paramX * X - 1) / (-C m.paramY * X - 1)) 1 := by
          simpa using hasZeroVal_div
            (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C (-m.paramX)) hasZeroVal_X)
              (hasZeroVal_C 1))
            (hasZeroVal_sub (hasZeroVal_mul (hasZeroVal_C (-m.paramY)) hasZeroVal_X)
              (hasZeroVal_C 1))
            (by simp)
        simp only [modesF, mapBKPMode, bkpPairAKP_snd_amp, bkpPairAKP_snd_paramX,
          bkpPairAKP_snd_paramY]
        rw [hph]
        have hC_amp : (2 : F) * C m.paramY / (C m.paramX + C m.paramY) * C m.amp *
            C ((-m.paramY - p) / (-m.paramX - p)) =
            C (2 * m.paramY / (m.paramX + m.paramY) * m.amp *
              ((-m.paramY - p) / (-m.paramX - p))) := by
          rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
          simp only [← map_mul, ← map_add, ← map_div₀]
        rw [← mul_assoc, hC_amp]
        simpa using hasZeroVal_mul
          (hasZeroVal_C (2 * m.paramY / (m.paramX + m.paramY) * m.amp *
            ((-m.paramY - p) / (-m.paramX - p))))
          hval_rat
    · intro a
      simp only [Function.comp_apply, akpContract_paramX, bkpPairedModes_apply, modesK0]
      split_ifs <;> simp [modesF, mapBKPMode] <;> rfl
    · intro a
      simp only [Function.comp_apply, akpContract_paramY, bkpPairedModes_apply, modesK0]
      split_ifs <;> simp [modesF, mapBKPMode] <;> rfl
  have hB₁ : HasZeroVal B₁ (thetaAFin (bkpShiftedPairedModes p modes)) := by
    have hB₁_eq : B₁ = thetaAFin (akpContract mA1 ∘ bkpPairedModes modesF) := by
      dsimp [B₁]; rw [hL_A, thetaAFin_def, List.map_ofFn]
    rw [hB₁_eq]
    refine hasZeroVal_thetaAFin _ (bkpShiftedPairedModes p modes) ?_ ?_ ?_
    · intro a
      simp only [Function.comp_apply, akpContract_amp, mA1, bkpPairedModes_apply,
        bkpShiftedPairedModes_apply]
      split_ifs with ha
      · set m := modes ⟨(a : ℕ) / 2, by omega⟩
        have hX : X ≠ 0 := RatFunc.X_ne_zero
        have hyX : C m.paramY * X + 1 ≠ 0 := c_mul_X_add_one_ne_zero m.paramY
        have hyX' : C m.paramY + X⁻¹ ≠ 0 := c_add_inv_X_ne_zero m.paramY
        have hxp' : C m.paramX + C p ≠ 0 := by
          simpa [← map_add] using hC_ne (hxp _)
        have hph : akpPhase (C m.paramX) (C m.paramY) (-X⁻¹) (-C p) =
            C ((m.paramY + p) / (m.paramX + p)) *
              ((C m.paramX * X + 1) / (C m.paramY * X + 1)) := by
          rw [akpPhase_def]
          simp only [map_div₀, map_add]
          field_simp [hX, hyX, hyX', hxp']
          ring
        have hval_rat : HasZeroVal ((C m.paramX * X + 1) / (C m.paramY * X + 1)) 1 := by
          simpa using hasZeroVal_div
            (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C m.paramX) hasZeroVal_X)
              (hasZeroVal_C 1))
            (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C m.paramY) hasZeroVal_X)
              (hasZeroVal_C 1))
            (by simp)
        simp only [modesF, mapBKPMode, bkpPairAKP_fst_amp, bkpPairAKP_fst_paramX,
          bkpPairAKP_fst_paramY, bkpShiftedPairAKP_fst_amp]
        rw [hph]
        have hC_amp : (2 : F) * C m.paramX / (C m.paramX + C m.paramY) * C m.amp *
            C ((m.paramY + p) / (m.paramX + p)) =
            C (2 * m.paramX / (m.paramX + m.paramY) *
              ((m.paramY + p) / (m.paramX + p)) * m.amp) := by
          rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
          simp only [← map_mul, ← map_add, ← map_div₀]
          congr 1; ring
        rw [← mul_assoc, hC_amp]
        simpa using hasZeroVal_mul
          (hasZeroVal_C (2 * m.paramX / (m.paramX + m.paramY) *
            ((m.paramY + p) / (m.paramX + p)) * m.amp))
          hval_rat
      · set m := modes ⟨(a : ℕ) / 2, by omega⟩
        have hX : X ≠ 0 := RatFunc.X_ne_zero
        have hxX : -C m.paramX * X + 1 ≠ 0 := by
          simpa [← map_neg] using c_mul_X_add_one_ne_zero (-m.paramX)
        have hxX' : -C m.paramX + X⁻¹ ≠ 0 := by
          simpa [← map_neg] using c_add_inv_X_ne_zero (-m.paramX)
        have hyp' : -C m.paramY + C p ≠ 0 := by
          have h : -m.paramY + p ≠ 0 := fun he ↦ hyp_sub ⟨(a : ℕ) / 2, by omega⟩ (by
            linear_combination -he)
          simpa [← map_neg, ← map_add] using hC_ne h
        have hyp : C m.paramY - C p ≠ 0 := by rw [← map_sub]; exact hC_ne (hyp_sub _)
        have hph : akpPhase (-C m.paramY) (-C m.paramX) (-X⁻¹) (-C p) =
            C ((m.paramX - p) / (m.paramY - p)) *
              ((-C m.paramY * X + 1) / (-C m.paramX * X + 1)) := by
          rw [akpPhase_def]
          simp only [map_div₀, map_sub, sub_neg_eq_add]
          field_simp [hX, hxX, hxX', hyp', hyp]
          ring
        have hval_rat : HasZeroVal ((-C m.paramY * X + 1) / (-C m.paramX * X + 1)) 1 := by
          simpa using hasZeroVal_div
            (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C (-m.paramY)) hasZeroVal_X)
              (hasZeroVal_C 1))
            (hasZeroVal_add (hasZeroVal_mul (hasZeroVal_C (-m.paramX)) hasZeroVal_X)
              (hasZeroVal_C 1))
            (by simp)
        simp only [modesF, mapBKPMode, bkpPairAKP_snd_amp, bkpPairAKP_snd_paramX,
          bkpPairAKP_snd_paramY, bkpShiftedPairAKP_snd_amp]
        rw [hph]
        have hC_amp : (2 : F) * C m.paramY / (C m.paramX + C m.paramY) * C m.amp *
            C ((m.paramX - p) / (m.paramY - p)) =
            C (2 * m.paramY / (m.paramX + m.paramY) *
              ((m.paramX - p) / (m.paramY - p)) * m.amp) := by
          rw [show (2 : F) = C 2 from (map_ofNat C 2).symm]
          simp only [← map_mul, ← map_add, ← map_div₀]
          congr 1; ring
        rw [← mul_assoc, hC_amp]
        simpa using hasZeroVal_mul
          (hasZeroVal_C (2 * m.paramY / (m.paramX + m.paramY) *
            ((m.paramX - p) / (m.paramY - p)) * m.amp))
          hval_rat
    · intro a
      simp only [Function.comp_apply, akpContract_paramX, bkpPairedModes_apply,
        bkpShiftedPairedModes_apply]
      split_ifs <;> simp [modesF, mapBKPMode] <;> rfl
    · intro a
      simp only [Function.comp_apply, akpContract_paramY, bkpPairedModes_apply,
        bkpShiftedPairedModes_apply]
      split_ifs <;> simp [modesF, mapBKPMode] <;> rfl
  obtain ⟨b₀, hb₀⟩ := hB₀
  have hval_LHS : HasZeroVal
      (thetaAFin (bkpPairedModes (ms 1)) - thetaAFin (bkpPairedModes (ms (-1))))
      (4 * thetaAFin (bkpShiftedPairedModes p modes)) := by
    rw [hLHS_eq]
    have hsum := hasZeroVal_mul (hasZeroVal_C 2)
      (hasZeroVal_add (hasZeroVal_mul hα₀ hb₀) (hasZeroVal_mul hα₁ hB₁))
    have hval2 : (2 : K) * (0 * b₀ + 2 * thetaAFin (bkpShiftedPairedModes p modes)) =
        4 * thetaAFin (bkpShiftedPairedModes p modes) := by ring
    rw [← hval2]
    simpa [map_ofNat] using hsum
  have hval_RHS : HasZeroVal
      (thetaAFin (bkpPairedModes (ms 1)) - thetaAFin (bkpPairedModes (ms (-1))))
      (4 * (tauBFin modes * tauBFin (shiftBKPModesFin p modes))) := by
    rw [hQdiff, hRHS_eq, hτ₀, mul_assoc]
    simpa [map_ofNat, mul_assoc] using hasZeroVal_mul (hasZeroVal_C 4)
      (hasZeroVal_mul (hasZeroVal_C (tauBFin modes)) hτ₁)
  have h4eq := hval_LHS.unique hval_RHS
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  exact mul_left_cancel₀ h4 h4eq

/-- List version of Statement 3.2 (`\label{scenario2,factor2}`):
`thetaA (bkpShiftedPairedList p ms) = tauB ms * tauB (shiftBKPModes p ms)`. -/
theorem thetaA_bkpShiftedPaired_eq_tauB_mul_shift (p : K) (ms : List (BKPMode K))
    (h2 : (2 : K) ≠ 0)
    (hxy_add : ∀ m ∈ ms, m.paramX + m.paramY ≠ 0)
    (hxy_sub : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramX - m₂.paramY ≠ 0)
    (hxx : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramX + m₂.paramX ≠ 0)
    (hyy : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁.paramY + m₂.paramY ≠ 0)
    (hxp : ∀ m ∈ ms, m.paramX + p ≠ 0)
    (hyp_add : ∀ m ∈ ms, m.paramY + p ≠ 0)
    (hyp_sub : ∀ m ∈ ms, m.paramY - p ≠ 0) :
    thetaA (bkpShiftedPairedList p ms) = tauB ms * tauB (shiftBKPModes p ms) := by
  let modes : Fin ms.length → BKPMode K := fun i ↦ ms[i]
  have hms : List.ofFn modes = ms := List.ofFn_getElem
  have hsh : shiftBKPModes p ms = List.ofFn (shiftBKPModesFin p modes) := by
    rw [shiftBKPModes_def]
    conv_lhs => rw [← hms]
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i ↦ (shiftBKPModesFin_def p modes).symm ▸ rfl)
  have htau_ms : tauB ms = tauBFin modes := by rw [tauBFin_def, hms]
  rw [hsh, ← tauBFin_def, htau_ms]
  conv_lhs => rw [← hms, thetaA_bkpShiftedPairedList_ofFn]
  exact thetaAFin_bkpShiftedPaired_eq_tauBFin_mul_shift p modes h2
    (fun i ↦ hxy_add _ (List.getElem_mem _))
    (fun i j ↦ hxy_sub _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j ↦ hxx _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j ↦ hyy _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i ↦ hxp _ (List.getElem_mem _))
    (fun i ↦ hyp_add _ (List.getElem_mem _))
    (fun i ↦ hyp_sub _ (List.getElem_mem _))

end Factor2

end Papers.arxiv_2303_17726
