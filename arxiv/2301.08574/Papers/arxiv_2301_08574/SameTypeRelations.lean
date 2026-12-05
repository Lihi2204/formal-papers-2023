module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.ElementaryBranches

import Mathlib.Tactic

/-!
# Same-Type Commutation Relations, Higher Serre Relations, and Odd Root Squares

This module formalizes Propositions 4.4, 4.5, 4.6, and 4.7 together with the higher Serre
relations `(\ref{eeei})`–`(\ref{eeeii})` from Section 4 of A. V. Razumov, *"On Poincaré-Birkhoff-
Witt basis of quantum general linear superalgebra"* (`arXiv:2301.08574v1`): same-type `E`–`E` and
`F`–`F` `q`-supercommutators on branches `\calC_{II}`, `\calC_I`, `\calC_{III}`, and `\calC_{IV}`,
the generalized cubic Serre relations and their `[2]_q`-expanded forms, and the vanishing of
squares of odd root vectors `E_{ij}^2 = 0` and `F_{ij}^2 = 0`.

## Main declarations

- `prop4_4_e`, `prop4_4_e_explicit`, `prop4_4_f`, `prop4_4_f_explicit`: Proposition 4.4
  (`\calC_{II}` same-type `q`-supercommutation).
- `prop4_5_branchI_e`, `prop4_5_branchI_e_explicit`, `prop4_5_branchI_f`,
  `prop4_5_branchI_f_explicit`, `prop4_5_branchIII_e`, `prop4_5_branchIII_e_explicit`,
  `prop4_5_branchIII_f`, `prop4_5_branchIII_f_explicit`: Proposition 4.5 (`\calC_I` and
  `\calC_{III}` same-type `q`-supercommutation).
- `higher_serre_e_left`, `higher_serre_f_left`, `higher_serre_e_right`, `higher_serre_f_right`,
  `serre_expanded_left_e`, `serre_expanded_left_f`, `serre_expanded_right_e`,
  `serre_expanded_right_f`: higher Serre relations `(\ref{eeei})`–`(\ref{eeeii})` and their
  expanded `[2]_q` forms for even root vectors.
- `prop4_6_e`, `prop4_6_e_qSupercomm`, `prop4_6_f`, `prop4_6_f_qSupercomm`: Proposition 4.6
  (vanishing of squares of odd root vectors `E_{ij}^2 = 0` and `F_{ij}^2 = 0`).
- `prop4_7_e`, `prop4_7_e_explicit`, `prop4_7_f`, `prop4_7_f_explicit`: Proposition 4.7
  (`\calC_{IV}` same-type `q`-supercommutation).

## Source correspondence

- `arXiv.tex`, Section 4 (lines 355–595).

## Formalization Notes

- None in the formalized statements of this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Private induction, sign, and noncommutative algebra helpers -/

private theorem fin_ascend_rec {n : ℕ} {a : Fin n} (P : Fin n → Prop) (hbase : P a)
    (hstep : ∀ b : Fin n, a ≤ b → ∀ hb : b.val + 1 < n, P b → P ⟨b.val + 1, hb⟩)
    {b : Fin n} (hab : a ≤ b) : P b := by
  have h : ∀ d : ℕ, ∀ b : Fin n, a.val + d = b.val → P b := by
    intro d
    induction d with
    | zero => intro b hb; exact (Fin.ext (by omega) : b = a) ▸ hbase
    | succ d ih =>
      intro b hb
      let b0 : Fin n := ⟨b.val - 1, by omega⟩
      have hb0 : b0.val + 1 < n := by dsimp [b0]; omega
      have hEq : (⟨b0.val + 1, hb0⟩ : Fin n) = b := Fin.ext (by dsimp [b0]; omega)
      exact hEq ▸ hstep b0 (by simp [Fin.le_def, b0]; omega) hb0 (ih b0 (by dsimp [b0]; omega))
  exact h (b.val - a.val) b (by have : a.val ≤ b.val := hab; omega)

private theorem fin_descend_rec {n : ℕ} {b : Fin n} (P : Fin n → Prop) (hbase : P b)
    (hstep : ∀ a : Fin n, a < b → ∀ ha : a.val + 1 < n, P ⟨a.val + 1, ha⟩ → P a)
    {a : Fin n} (hab : a ≤ b) : P a := by
  have h : ∀ d : ℕ, ∀ a : Fin n, a.val + d = b.val → P a := by
    intro d
    induction d with
    | zero => intro a ha; exact (Fin.ext (by omega) : a = b) ▸ hbase
    | succ d ih =>
      intro a ha
      have ha1 : a.val + 1 < n := by have := b.isLt; omega
      exact hstep a (Fin.lt_def.mpr (by omega)) ha1 (ih ⟨a.val + 1, ha1⟩ (by dsimp; omega))
  exact h (b.val - a.val) a (by have : a.val ≤ b.val := hab; omega)

private lemma dIdx_sign_mul (M : ℕ) {N : ℕ} (a b c : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * ((dIdx M b * dIdx M c : ℤ) : ℂ) =
      ((dIdx M a * dIdx M c : ℤ) : ℂ) := by
  push_cast
  have hb : (dIdx M b : ℂ) * (dIdx M b : ℂ) = 1 := by exact_mod_cast dIdx_mul_self M b
  calc (dIdx M a : ℂ) * (dIdx M b : ℂ) * ((dIdx M b : ℂ) * (dIdx M c : ℂ))
      = (dIdx M a : ℂ) * ((dIdx M b : ℂ) * (dIdx M b : ℂ)) * (dIdx M c : ℂ) := by ring
    _ = (dIdx M a : ℂ) * (dIdx M c : ℂ) := by rw [hb, mul_one]

private lemma dIdx_sign_sq (M : ℕ) {N : ℕ} (a b : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * ((dIdx M a * dIdx M b : ℤ) : ℂ) = 1 := by
  push_cast
  have ha : (dIdx M a : ℂ) * (dIdx M a : ℂ) = 1 := by exact_mod_cast dIdx_mul_self M a
  have hb : (dIdx M b : ℂ) * (dIdx M b : ℂ) = 1 := by exact_mod_cast dIdx_mul_self M b
  calc (dIdx M a : ℂ) * (dIdx M b : ℂ) * ((dIdx M a : ℂ) * (dIdx M b : ℂ))
      = ((dIdx M a : ℂ) * (dIdx M a : ℂ)) * ((dIdx M b : ℂ) * (dIdx M b : ℂ)) := by ring
    _ = 1 := by rw [ha, hb, mul_one]

private lemma dIdx_eq_of_parity_add_zero {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (heven : parityIdx M a + parityIdx M b = 0) : dIdx M a = dIdx M b := by
  have hlt : a.val < b.val := hab
  by_cases ha : a.val < M <;> by_cases hb : b.val < M
  · rw [dIdx_of_lt ha, dIdx_of_lt hb]
  · rw [parityIdx_of_lt ha, parityIdx_of_le (Nat.not_lt.mp hb)] at heven
    exfalso; revert heven; decide
  · omega
  · rw [dIdx_of_le (Nat.not_lt.mp ha), dIdx_of_le (Nat.not_lt.mp hb)]

private lemma qParam_eq_of_parity_add_zero (ħ : ℂ) {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (heven : parityIdx M a + parityIdx M b = 0) : qParam ħ M a = qParam ħ M b := by
  simp only [qParam_def, dIdx_eq_of_parity_add_zero hab heven]

private lemma dIdx_eq_succ_of_ne' {M N : ℕ} (k : Fin (M + N - 1)) (hk : k.val + 1 ≠ M) :
    dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) = dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) := by
  by_cases h : k.val < M
  · rw [dIdx_of_lt (by dsimp; omega), dIdx_of_lt (by dsimp; omega)]
  · rw [dIdx_of_le (by dsimp; omega), dIdx_of_le (by dsimp; omega)]

private lemma qParam_eq_succ_of_ne' (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) (hk : k.val + 1 ≠ M) :
    qParam ħ M (⟨k.val, by omega⟩ : Fin (M + N)) =
      qParam ħ M (⟨k.val + 1, by omega⟩ : Fin (M + N)) := by
  simp only [qParam_def, dIdx_eq_succ_of_ne' k hk]

private lemma qcomm_mul_of_qcomm {A : Type*} [Ring A] [Algebra ℂ A] {a b x : A} {q ε₁ ε₂ : ℂ}
    (h1 : a * x = ε₁ • (x * a)) (h2 : b * x = ε₂ • (x * b)) :
    (a * b - q • (b * a)) * x = (ε₁ * ε₂) • (x * (a * b - q • (b * a))) := by
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_assoc a b x, h2, mul_smul_comm, ← mul_assoc a x b, h1, smul_mul_assoc, smul_smul,
    mul_assoc b a x, h1, mul_smul_comm, ← mul_assoc b x a, h2, smul_mul_assoc, smul_smul,
    smul_smul, mul_assoc, mul_assoc, mul_assoc x b a, mul_comm ε₂ ε₁, mul_comm q (ε₁ * ε₂)]

private lemma mul_qcomm_of_qcomm {A : Type*} [Ring A] [Algebra ℂ A] {x a b : A} {q ε₁ ε₂ : ℂ}
    (h1 : x * a = ε₁ • (a * x)) (h2 : x * b = ε₂ • (b * x)) :
    x * (a * b - q • (b * a)) = (ε₁ * ε₂) • ((a * b - q • (b * a)) * x) := by
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [← mul_assoc x a b, h1, smul_mul_assoc, mul_assoc a x b, h2, mul_smul_comm, smul_smul,
    ← mul_assoc x b a, h2, smul_mul_assoc, mul_assoc b x a, h1, mul_smul_comm, smul_smul,
    smul_smul, ← mul_assoc, ← mul_assoc, show q * ε₂ * ε₁ = ε₁ * ε₂ * q by ring]

private lemma flip_sign_comm {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} {ε : ℂ}
    (hε : ε * ε = 1) (h : a * b = ε • (b * a)) : b * a = ε • (a * b) := by
  rw [h, smul_smul, hε, one_smul]

private lemma odd_sq_comm_left {A : Type*} [Ring A] [Algebra ℂ A] {x y : A} {c : ℂ}
    (hsq : x * x = 0) :
    x * (x * y - c • (y * x)) = (-c) • ((x * y - c • (y * x)) * x) := by
  rw [mul_sub, ← mul_assoc, hsq, zero_mul, zero_sub, mul_smul_comm, ← mul_assoc, sub_mul,
    smul_mul_assoc, mul_assoc y, hsq, mul_zero, smul_zero, sub_zero, neg_smul]

private lemma odd_sq_comm_right {A : Type*} [Ring A] [Algebra ℂ A] {x y : A} {c : ℂ}
    (hsq : x * x = 0) :
    (y * x - c • (x * y)) * x = (-c) • (x * (y * x - c • (x * y))) := by
  rw [sub_mul, mul_assoc y, hsq, mul_zero, zero_sub, smul_mul_assoc, mul_sub, mul_smul_comm,
    ← mul_assoc x x, hsq, zero_mul, smul_zero, sub_zero, ← mul_assoc, neg_smul]

private lemma quartic_comm_of_cubic {A : Type*} [Ring A] [Algebra ℂ A]
    {q t : ℂ} (ht : t ≠ 0) (hqt : t * q = q * q + 1) {x y z : A}
    (hxz : x * z = z * x)
    (hxy : t • (y * x * y) = x * (y * y) + (y * y) * x)
    (hyz : t • (y * z * y) = (y * y) * z + z * (y * y)) :
    ((x * y - q • (y * x)) * z - q • (z * (x * y - q • (y * x)))) * y =
      y * ((x * y - q • (y * x)) * z - q • (z * (x * y - q • (y * x)))) := by
  set w := (x * y - q • (y * x)) * z - q • (z * (x * y - q • (y * x)))
  have hw : w = x * y * z - q • (y * x * z) - q • (z * x * y) + (q * q) • (z * y * x) := by
    dsimp [w]
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    abel
  have h1 : x * (t • (y * z * y)) = x * y * y * z + z * x * y * y := by
    rw [hyz, mul_add]; simp only [mul_assoc, ← mul_assoc x z, hxz]
  have h2 : (t • (y * x * y)) * z = x * y * y * z + y * y * x * z := by
    rw [hxy, add_mul]; simp only [mul_assoc]
  have h3 : z * (t • (y * x * y)) = z * x * y * y + z * y * y * x := by
    rw [hxy, mul_add]; simp only [mul_assoc]
  have h4 : (t • (y * z * y)) * x = y * y * x * z + z * y * y * x := by
    rw [hyz, add_mul]; simp only [mul_assoc, ← hxz]
  have hmid : y * (x * (z * y)) = y * (z * (x * y)) := by
    rw [← mul_assoc x z y, hxz, mul_assoc z x y]
  have hexp : w * y - y * w =
      x * (y * z * y) - q • (z * x * y * y) + (q * q) • (z * (y * x * y)) -
        (y * x * y) * z + q • (y * y * x * z) - (q * q) • ((y * z * y) * x) := by
    rw [hw]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hmid]; abel
  have hzero : t • (w * y - y * w) = 0 := by
    rw [hexp]; simp only [smul_add, smul_sub]
    rw [← mul_smul_comm t x (y * z * y), h1, ← smul_mul_assoc t (y * x * y) z, h2,
      smul_comm t (q * q) (z * (y * x * y)), ← mul_smul_comm t z (y * x * y), h3,
      smul_comm t (q * q) ((y * z * y) * x), ← smul_mul_assoc t (y * z * y) x, h4,
      smul_smul, smul_smul, hqt]
    simp only [add_smul, smul_add, one_smul]; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht)

private lemma odd_sq_step {A : Type*} [Ring A] [Algebra ℂ A]
    {a b : A} {c t : ℂ} (hc : c ≠ 0) (ht : t ≠ 0) (hct : c + c⁻¹ = t)
    (ha : a * a = 0) (hserre : a * (b * b) - t • (b * a * b) + (b * b) * a = 0) :
    (a * b - c • (b * a)) * (a * b - c • (b * a)) = 0 ∧
      (b * a - c • (a * b)) * (b * a - c • (a * b)) = 0 := by
  have hL : a * b * b * a = t • (a * b * a * b) := by
    have h0 := congrArg (a * ·) hserre
    simp only [mul_add, mul_sub, mul_smul_comm, mul_zero, ← mul_assoc, ha, zero_mul, zero_sub] at h0
    have h1 : a * b * b * a - t • (a * b * a * b) = 0 := by
      simpa [sub_eq_add_neg, add_comm] using h0
    exact sub_eq_zero.mp h1
  have hR : a * b * b * a = t • (b * a * b * a) := by
    have h0 := congrArg (· * a) hserre
    simp only [add_mul, sub_mul, smul_mul_assoc, zero_mul, mul_assoc, ha, mul_zero, add_zero] at h0
    simpa [mul_assoc] using sub_eq_zero.mp h0
  have heq : b * a * b * a = a * b * a * b := (smul_right_injective A ht) (hR.symm.trans hL)
  have hcoef : 1 - c * t + c * c = 0 := by rw [← hct, mul_add, mul_inv_cancel₀ hc]; ring
  constructor
  · calc (a * b - c • (b * a)) * (a * b - c • (b * a))
        = a * b * a * b - c • (a * b * b * a) - c • (b * (a * a) * b) +
            (c * c) • (b * a * b * a) := by
          simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_assoc]; abel
      _ = (1 - c * t + c * c) • (a * b * a * b) := by
          rw [ha, mul_zero, zero_mul, smul_zero, sub_zero, hL, heq, smul_smul]
          simp only [add_smul, sub_smul, one_smul]
      _ = 0 := by rw [hcoef, zero_smul]
  · calc (b * a - c • (a * b)) * (b * a - c • (a * b))
        = b * a * b * a - c • (b * (a * a) * b) - c • (a * b * b * a) +
            (c * c) • (a * b * a * b) := by
          simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_assoc]; abel
      _ = (1 - c * t + c * c) • (a * b * a * b) := by
          rw [ha, mul_zero, zero_mul, smul_zero, sub_zero, hL, heq, smul_smul]
          simp only [add_smul, sub_smul, one_smul]
      _ = 0 := by rw [hcoef, zero_smul]

private lemma rootE_extend_right_mul {ħ : ℂ} {M N : ℕ} {i j₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i < j₀) (hj : j₀ ≤ j) (hbase : rootE ħ i j₀ * x = ε • (x * rootE ħ i j₀))
    (hcomm : ∀ r : Fin (M + N - 1), j₀.val ≤ r.val → r.val < j.val → eGen ħ r * x = x * eGen ħ r) :
    rootE ħ i j * x = ε • (x * rootE ħ i j) := by
  refine fin_ascend_rec (fun b ↦ b ≤ j → rootE ħ i b * x = ε • (x * rootE ħ i b))
    (fun _ ↦ hbase) (fun b hb hb1 ih hbj ↦ ?_) hj le_rfl
  rw [rootE_step_explicit ħ (lt_of_lt_of_le hi hb) hb1]
  have h1 := ih (le_trans (by simp [Fin.le_def]) hbj)
  have h2 : eGen ħ ⟨b.val, by omega⟩ * x = (1 : ℂ) • (x * eGen ħ ⟨b.val, by omega⟩) := by
    have : b.val + 1 ≤ j.val := hbj
    rw [one_smul]; exact hcomm ⟨b.val, by omega⟩ hb (by dsimp; omega)
  simpa only [mul_one] using qcomm_mul_of_qcomm h1 h2

private lemma rootE_extend_right_lmul {ħ : ℂ} {M N : ℕ} {i j₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i < j₀) (hj : j₀ ≤ j) (hbase : x * rootE ħ i j₀ = ε • (rootE ħ i j₀ * x))
    (hcomm : ∀ r : Fin (M + N - 1), j₀.val ≤ r.val → r.val < j.val → x * eGen ħ r = eGen ħ r * x) :
    x * rootE ħ i j = ε • (rootE ħ i j * x) := by
  refine fin_ascend_rec (fun b ↦ b ≤ j → x * rootE ħ i b = ε • (rootE ħ i b * x))
    (fun _ ↦ hbase) (fun b hb hb1 ih hbj ↦ ?_) hj le_rfl
  rw [rootE_step_explicit ħ (lt_of_lt_of_le hi hb) hb1]
  have h1 := ih (le_trans (by simp [Fin.le_def]) hbj)
  have h2 : x * eGen ħ ⟨b.val, by omega⟩ = (1 : ℂ) • (eGen ħ ⟨b.val, by omega⟩ * x) := by
    have : b.val + 1 ≤ j.val := hbj
    rw [one_smul]; exact hcomm ⟨b.val, by omega⟩ hb (by dsimp; omega)
  simpa only [mul_one] using mul_qcomm_of_qcomm h1 h2

private lemma rootE_extend_left_mul {ħ : ℂ} {M N : ℕ} {i i₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i ≤ i₀) (hj : i₀ < j) (hbase : rootE ħ i₀ j * x = ε • (x * rootE ħ i₀ j))
    (hcomm : ∀ r : Fin (M + N - 1), i.val ≤ r.val → r.val < i₀.val → eGen ħ r * x = x * eGen ħ r) :
    rootE ħ i j * x = ε • (x * rootE ħ i j) := by
  refine fin_descend_rec (fun a ↦ i ≤ a → rootE ħ a j * x = ε • (x * rootE ħ a j))
    (fun _ ↦ hbase) (fun a ha ha1 ih hia ↦ ?_) hi le_rfl
  have ha' : a.val < i₀.val := ha
  have hj' : i₀.val < j.val := hj
  let ka : Fin (M + N - 1) := ⟨a.val, by omega⟩
  have haEq : (⟨ka.val, by omega⟩ : Fin (M + N)) = a := Fin.ext rfl
  rw [← haEq, rootE_left_step ħ (i := ka) (j := j) (by dsimp [ka]; omega)]
  have h1 : eGen ħ ka * x = (1 : ℂ) • (x * eGen ħ ka) := by
    rw [one_smul]; exact hcomm ka hia ha'
  have h2 := ih (le_trans hia (by simp [Fin.le_def]))
  simpa only [one_mul] using qcomm_mul_of_qcomm h1 h2

private lemma rootF_extend_right_lmul {ħ : ℂ} {M N : ℕ} {i j₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i < j₀) (hj : j₀ ≤ j) (hbase : x * rootF ħ i j₀ = ε • (rootF ħ i j₀ * x))
    (hcomm : ∀ r : Fin (M + N - 1), j₀.val ≤ r.val → r.val < j.val → x * fGen ħ r = fGen ħ r * x) :
    x * rootF ħ i j = ε • (rootF ħ i j * x) := by
  refine fin_ascend_rec (fun b ↦ b ≤ j → x * rootF ħ i b = ε • (rootF ħ i b * x))
    (fun _ ↦ hbase) (fun b hb hb1 ih hbj ↦ ?_) hj le_rfl
  rw [rootF_step_explicit ħ (lt_of_lt_of_le hi hb) hb1]
  have h1 : x * fGen ħ ⟨b.val, by omega⟩ = (1 : ℂ) • (fGen ħ ⟨b.val, by omega⟩ * x) := by
    have : b.val + 1 ≤ j.val := hbj
    rw [one_smul]; exact hcomm ⟨b.val, by omega⟩ hb (by dsimp; omega)
  have h2 := ih (le_trans (by simp [Fin.le_def]) hbj)
  simpa only [one_mul] using mul_qcomm_of_qcomm h1 h2

private lemma rootF_extend_right_mul {ħ : ℂ} {M N : ℕ} {i j₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i < j₀) (hj : j₀ ≤ j) (hbase : rootF ħ i j₀ * x = ε • (x * rootF ħ i j₀))
    (hcomm : ∀ r : Fin (M + N - 1), j₀.val ≤ r.val → r.val < j.val → fGen ħ r * x = x * fGen ħ r) :
    rootF ħ i j * x = ε • (x * rootF ħ i j) := by
  refine fin_ascend_rec (fun b ↦ b ≤ j → rootF ħ i b * x = ε • (x * rootF ħ i b))
    (fun _ ↦ hbase) (fun b hb hb1 ih hbj ↦ ?_) hj le_rfl
  rw [rootF_step_explicit ħ (lt_of_lt_of_le hi hb) hb1]
  have h1 : fGen ħ ⟨b.val, by omega⟩ * x = (1 : ℂ) • (x * fGen ħ ⟨b.val, by omega⟩) := by
    have : b.val + 1 ≤ j.val := hbj
    rw [one_smul]; exact hcomm ⟨b.val, by omega⟩ hb (by dsimp; omega)
  have h2 := ih (le_trans (by simp [Fin.le_def]) hbj)
  simpa only [one_mul] using qcomm_mul_of_qcomm h1 h2

private lemma rootF_extend_left_lmul {ħ : ℂ} {M N : ℕ} {i i₀ j : Fin (M + N)} {x : UqGlMN ħ M N}
    {ε : ℂ} (hi : i ≤ i₀) (hj : i₀ < j) (hbase : x * rootF ħ i₀ j = ε • (rootF ħ i₀ j * x))
    (hcomm : ∀ r : Fin (M + N - 1), i.val ≤ r.val → r.val < i₀.val → x * fGen ħ r = fGen ħ r * x) :
    x * rootF ħ i j = ε • (rootF ħ i j * x) := by
  refine fin_descend_rec (fun a ↦ i ≤ a → x * rootF ħ a j = ε • (rootF ħ a j * x))
    (fun _ ↦ hbase) (fun a ha ha1 ih hia ↦ ?_) hi le_rfl
  have ha' : a.val < i₀.val := ha
  have hj' : i₀.val < j.val := hj
  let ka : Fin (M + N - 1) := ⟨a.val, by omega⟩
  have haEq : (⟨ka.val, by omega⟩ : Fin (M + N)) = a := Fin.ext rfl
  rw [← haEq, rootF_left_step ħ (i := ka) (j := j) (by dsimp [ka]; omega)]
  have h1 := ih (le_trans hia (by simp [Fin.le_def]))
  have h2 : x * fGen ħ ka = (1 : ℂ) • (fGen ħ ka * x) := by
    rw [one_smul]; exact hcomm ka hia ha'
  simpa only [mul_one] using mul_qcomm_of_qcomm h1 h2

/-- Additivity of positive lattice roots: `α_{ij} + α_{jn} = α_{in}` for `i < j < n`. -/
theorem latticePosRoot_add {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    latticePosRoot i j + latticePosRoot j n = latticePosRoot i n := by
  ext k
  rw [Pi.add_apply, latticePosRoot_def, latticePosRoot_def, latticePosRoot_def]
  have hij' : i.val < j.val := hij
  have hjn' : j.val < n.val := hjn
  split_ifs <;> omega

/-! ### Proposition 4.4 (`\calC_{II}`, `(\ref{e44a})`–`(\ref{e44b})`) -/

private lemma prop4_4_base_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (k : Fin (M + N - 1)) (hk0 : 0 < k.val) (hk2 : k.val + 2 < M + N) :
    rootE ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 2, hk2⟩ * eGen ħ k =
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (eGen ħ k * rootE ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 2, hk2⟩) := by
  let a : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let b : Fin (M + N) := ⟨k.val, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let d : Fin (M + N) := ⟨k.val + 2, hk2⟩
  let km1 : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  let kp1 : Fin (M + N - 1) := ⟨k.val + 1, by omega⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]; omega
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  have hcd : c < d := by simp [Fin.lt_def, c, d]
  have hac : a < c := hab.trans hbc
  have hsucc_ab : rootE ħ a b = eGen ħ km1 := by
    simpa [a, b, km1, Nat.sub_add_cancel hk0] using rootE_succ ħ km1
  by_cases hkM : k.val + 1 = M
  · have hq4 := serre_quartic_eGen ħ (M := M) (N := N) (by omega) (by omega)
    rw [show (⟨M - 2, by omega⟩ : Fin (M + N - 1)) = km1 from Fin.ext (by simp [km1]; omega),
      show (⟨M - 1, by omega⟩ : Fin (M + N - 1)) = k from Fin.ext (by simp; omega),
      show (⟨M, by omega⟩ : Fin (M + N - 1)) = kp1 from Fin.ext (by simp [kp1]; omega)] at hq4
    have hr1 : latticePosRoot a b = simpleLatticeRoot km1 := by
      simpa [a, b, km1, Nat.sub_add_cancel hk0] using latticePosRoot_succ km1
    have hr2 : latticePosRoot a c = simpleLatticeRoot km1 + simpleLatticeRoot k := by
      rw [← latticePosRoot_add hab hbc, hr1, latticePosRoot_succ k]
    have hr3 : latticePosRoot a d =
        simpleLatticeRoot km1 + simpleLatticeRoot k + simpleLatticeRoot kp1 := by
      rw [← latticePosRoot_add hac hcd, hr2, latticePosRoot_succ kp1]
    have hac_eq : rootE ħ a c =
        qSupercommAt ħ M N (simpleLatticeRoot km1) (simpleLatticeRoot k)
          (eGen ħ km1) (eGen ħ k) := by
      simpa [c, hsucc_ab, hr1] using rootE_step ħ hab (by dsimp [b]; omega)
    have had_eq : rootE ħ a d =
        qSupercommAt ħ M N (simpleLatticeRoot km1 + simpleLatticeRoot k) (simpleLatticeRoot kp1)
          (rootE ħ a c) (eGen ħ kp1) := by
      simpa [d, kp1, hr2] using rootE_step ħ hac (by dsimp [c]; omega)
    have hbr := qSupercommAt_branchII_e ħ (⟨hab, hbc, hcd⟩ : BranchII a d b c)
      (rootE ħ a d) (rootE ħ b c)
    conv_lhs at hbr => rw [hr3, latticePosRoot_succ k, rootE_succ ħ k, had_eq, hac_eq, hq4]
    rw [rootE_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm
  · have hsign : ((dIdx M b * dIdx M c : ℤ) : ℂ) = 1 := by
      rw [dIdx_eq_succ_of_ne' k hkM]; exact_mod_cast dIdx_mul_self M c
    rw [hsign, one_smul]
    have hqb : qParam ħ M c = qParam ħ M b := (qParam_eq_succ_of_ne' ħ k hkM).symm
    have hac_eq : rootE ħ a c = eGen ħ km1 * eGen ħ k - qParam ħ M b • (eGen ħ k * eGen ħ km1) := by
      simpa [c, hsucc_ab] using rootE_step_explicit ħ hab (by dsimp [b]; omega)
    have had_eq : rootE ħ a d =
        rootE ħ a c * eGen ħ kp1 - qParam ħ M b • (eGen ħ kp1 * rootE ħ a c) := by
      simpa [d, kp1, hqb] using rootE_step_explicit ħ hac (by dsimp [c]; omega)
    rw [had_eq, hac_eq]
    have hqt : qNum ħ 2 * qParam ħ M b = qParam ħ M b * qParam ħ M b + 1 := by
      rw [← qParam_add_inv hq M b, add_mul, inv_mul_cancel₀ (qParam_ne_zero ħ M b)]
    have hxy : qNum ħ 2 • (eGen ħ k * eGen ħ km1 * eGen ħ k) =
        eGen ħ km1 * (eGen ħ k * eGen ħ k) + (eGen ħ k * eGen ħ k) * eGen ħ km1 :=
      (sub_eq_zero.mp (by rw [← serre_eesm_eGen hq hk0 hkM]; abel)).symm
    have hyz : qNum ħ 2 • (eGen ħ k * eGen ħ kp1 * eGen ħ k) =
        (eGen ħ k * eGen ħ k) * eGen ħ kp1 + eGen ħ kp1 * (eGen ħ k * eGen ħ k) :=
      (sub_eq_zero.mp (by rw [← serre_esep_eGen hq (i := k) (by omega) hkM]; abel)).symm
    exact quartic_comm_of_cubic (qNum_two_ne_zero hq) hqt
      (eGen_comm_of_abs_gt_one ħ (by dsimp [km1, kp1]; omega)) hxy hyz

private lemma prop4_4_base_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (k : Fin (M + N - 1)) (hk0 : 0 < k.val) (hk2 : k.val + 2 < M + N) :
    fGen ħ k * rootF ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 2, hk2⟩ =
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 2, hk2⟩ * fGen ħ k) := by
  let a : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let b : Fin (M + N) := ⟨k.val, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let d : Fin (M + N) := ⟨k.val + 2, hk2⟩
  let km1 : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  let kp1 : Fin (M + N - 1) := ⟨k.val + 1, by omega⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]; omega
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  have hcd : c < d := by simp [Fin.lt_def, c, d]
  have hac : a < c := hab.trans hbc
  have hsucc_ab : rootF ħ a b = fGen ħ km1 := by
    simpa [a, b, km1, Nat.sub_add_cancel hk0] using rootF_succ ħ km1
  by_cases hkM : k.val + 1 = M
  · have hq4 := serre_quartic_fGen ħ (M := M) (N := N) (by omega) (by omega)
    rw [show (⟨M - 2, by omega⟩ : Fin (M + N - 1)) = km1 from Fin.ext (by simp [km1]; omega),
      show (⟨M - 1, by omega⟩ : Fin (M + N - 1)) = k from Fin.ext (by simp; omega),
      show (⟨M, by omega⟩ : Fin (M + N - 1)) = kp1 from Fin.ext (by simp [kp1]; omega)] at hq4
    have hr1 : latticePosRoot a b = simpleLatticeRoot km1 := by
      simpa [a, b, km1, Nat.sub_add_cancel hk0] using latticePosRoot_succ km1
    have hr2 : -latticePosRoot a c = -simpleLatticeRoot k - simpleLatticeRoot km1 := by
      rw [← latticePosRoot_add hab hbc, hr1, latticePosRoot_succ k]; abel
    have hr3 : -latticePosRoot a d =
        -simpleLatticeRoot kp1 - simpleLatticeRoot k - simpleLatticeRoot km1 := by
      rw [← latticePosRoot_add hac hcd, neg_add, hr2, latticePosRoot_succ kp1]; abel
    have hac_eq : rootF ħ a c =
        qSupercommAt ħ M N (-simpleLatticeRoot k) (-simpleLatticeRoot km1)
          (fGen ħ k) (fGen ħ km1) := by
      simpa [c, hsucc_ab, hr1] using rootF_step ħ hab (by dsimp [b]; omega)
    have had_eq : rootF ħ a d =
        qSupercommAt ħ M N (-simpleLatticeRoot kp1) (-simpleLatticeRoot k - simpleLatticeRoot km1)
          (fGen ħ kp1) (rootF ħ a c) := by
      simpa [d, kp1, hr2] using rootF_step ħ hac (by dsimp [c]; omega)
    have hbr := qSupercommAt_branchII_f ħ (⟨hab, hbc, hcd⟩ : BranchII a d b c)
      (rootF ħ b c) (rootF ħ a d)
    conv_lhs at hbr => rw [hr3, latticePosRoot_succ k, rootF_succ ħ k, had_eq, hac_eq, hq4]
    rw [rootF_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm
  · have hsign : ((dIdx M b * dIdx M c : ℤ) : ℂ) = 1 := by
      rw [dIdx_eq_succ_of_ne' k hkM]; exact_mod_cast dIdx_mul_self M c
    rw [hsign, one_smul]
    have hqb : (qParam ħ M c)⁻¹ = (qParam ħ M b)⁻¹ := by rw [qParam_eq_succ_of_ne' ħ k hkM]
    have hac_eq : rootF ħ a c =
        fGen ħ k * fGen ħ km1 - (qParam ħ M b)⁻¹ • (fGen ħ km1 * fGen ħ k) := by
      simpa [c, hsucc_ab] using rootF_step_explicit ħ hab (by dsimp [b]; omega)
    have had_eq : rootF ħ a d =
        fGen ħ kp1 * rootF ħ a c - (qParam ħ M b)⁻¹ • (rootF ħ a c * fGen ħ kp1) := by
      simpa [d, kp1, hqb] using rootF_step_explicit ħ hac (by dsimp [c]; omega)
    have hxz : fGen ħ kp1 * fGen ħ km1 = fGen ħ km1 * fGen ħ kp1 :=
      fGen_comm_of_abs_gt_one ħ (by dsimp [km1, kp1]; omega)
    have hrewrite : rootF ħ a d =
        (fGen ħ kp1 * fGen ħ k - (qParam ħ M b)⁻¹ • (fGen ħ k * fGen ħ kp1)) * fGen ħ km1 -
          (qParam ħ M b)⁻¹ • (fGen ħ km1 *
            (fGen ħ kp1 * fGen ħ k - (qParam ħ M b)⁻¹ • (fGen ħ k * fGen ħ kp1))) := by
      rw [had_eq, hac_eq]
      simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      rw [show fGen ħ kp1 * (fGen ħ km1 * fGen ħ k) = fGen ħ km1 * (fGen ħ kp1 * fGen ħ k) by
        rw [← mul_assoc, hxz, mul_assoc],
        show fGen ħ k * (fGen ħ km1 * fGen ħ kp1) = fGen ħ k * (fGen ħ kp1 * fGen ħ km1) by
          rw [hxz]]
      abel
    rw [hrewrite]
    have hqt : qNum ħ 2 * (qParam ħ M b)⁻¹ = (qParam ħ M b)⁻¹ * (qParam ħ M b)⁻¹ + 1 := by
      rw [← qParam_add_inv hq M b, add_mul, mul_inv_cancel₀ (qParam_ne_zero ħ M b), add_comm]
    have hxy : qNum ħ 2 • (fGen ħ k * fGen ħ kp1 * fGen ħ k) =
        fGen ħ kp1 * (fGen ħ k * fGen ħ k) + (fGen ħ k * fGen ħ k) * fGen ħ kp1 :=
      (sub_eq_zero.mp (by rw [← serre_esep_fGen hq (i := k) (by omega) hkM]; abel)).symm
    have hyz : qNum ħ 2 • (fGen ħ k * fGen ħ km1 * fGen ħ k) =
        (fGen ħ k * fGen ħ k) * fGen ħ km1 + fGen ħ km1 * (fGen ħ k * fGen ħ k) :=
      (sub_eq_zero.mp (by rw [← serre_eesm_fGen hq hk0 hkM]; abel)).symm
    exact (quartic_comm_of_cubic (qNum_two_ne_zero hq) hqt hxz hxy hyz).symm

private lemma prop4_4_gen_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} {k : Fin (M + N - 1)}
    (hik : i.val < k.val) (hkj : k.val + 1 < j.val) :
    rootE ħ i j * eGen ħ k =
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (eGen ħ k * rootE ħ i j) := by
  have hR := rootE_extend_right_mul (i := ⟨k.val - 1, by omega⟩) (j₀ := ⟨k.val + 2, by omega⟩)
    (j := j) (by simp [Fin.lt_def]; omega) (by simp [Fin.le_def]; omega)
    (prop4_4_base_e hq k (by omega) (by omega))
    (fun r hr _ ↦ eGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))
  exact rootE_extend_left_mul (i := i) (i₀ := ⟨k.val - 1, by omega⟩) (j := j)
    (by simp [Fin.le_def]; omega) (by simp [Fin.lt_def]; omega) hR
    (fun r _ hr ↦ eGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))

private lemma prop4_4_gen_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} {k : Fin (M + N - 1)}
    (hik : i.val < k.val) (hkj : k.val + 1 < j.val) :
    fGen ħ k * rootF ħ i j =
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ i j * fGen ħ k) := by
  have hR := rootF_extend_right_lmul (i := ⟨k.val - 1, by omega⟩) (j₀ := ⟨k.val + 2, by omega⟩)
    (j := j) (by simp [Fin.lt_def]; omega) (by simp [Fin.le_def]; omega)
    (prop4_4_base_f hq k (by omega) (by omega))
    (fun r hr _ ↦ fGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))
  exact rootF_extend_left_lmul (i := i) (i₀ := ⟨k.val - 1, by omega⟩) (j := j)
    (by simp [Fin.le_def]; omega) (by simp [Fin.lt_def]; omega) hR
    (fun r _ hr ↦ fGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))

/-- Proposition 4.4 (`\calC_{II}`), raising part (explicit):
`E_{ij} E_{mn} - (-1)^{[m]+[n]} E_{mn} E_{ij} = 0`. -/
theorem prop4_4_e_explicit {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    rootE ħ i j * rootE ħ m n -
      ((dIdx M m * dIdx M n : ℤ) : ℂ) • (rootE ħ m n * rootE ħ i j) = 0 := by
  obtain ⟨him, hmn, hnj⟩ := h
  refine sub_eq_zero.mpr ?_
  refine fin_pair_right_rec (motive := fun a b ↦ i < a → b < j →
    rootE ħ i j * rootE ħ a b =
      ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootE ħ a b * rootE ħ i j))
    (fun k hik hkj ↦ by rw [rootE_succ ħ k]; exact prop4_4_gen_e hq hik hkj)
    (fun a b hab hb ih hia hbj ↦ ?_) hmn him hnj
  rw [rootE_step_explicit ħ hab hb]
  have h1 := ih hia (lt_trans (by simp [Fin.lt_def]) hbj)
  have h2 : rootE ħ i j * eGen ħ ⟨b.val, by omega⟩ =
      ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) •
        (eGen ħ ⟨b.val, by omega⟩ * rootE ħ i j) :=
    prop4_4_gen_e hq (k := ⟨b.val, by omega⟩) (hia.trans hab) hbj
  simpa only [dIdx_sign_mul M a b ⟨b.val + 1, hb⟩] using mul_qcomm_of_qcomm h1 h2

/-- Proposition 4.4 (`\calC_{II}`), raising part: `⟦E_{ij}, E_{mn}⟧ = 0`. -/
theorem prop4_4_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) = 0 := by
  rw [qSupercommAt_branchII_e ħ h]; exact prop4_4_e_explicit hq h

/-- Proposition 4.4 (`\calC_{II}`), lowering part (explicit):
`F_{mn} F_{ij} - (-1)^{[m]+[n]} F_{ij} F_{mn} = 0`. -/
theorem prop4_4_f_explicit {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    rootF ħ m n * rootF ħ i j -
      ((dIdx M m * dIdx M n : ℤ) : ℂ) • (rootF ħ i j * rootF ħ m n) = 0 := by
  obtain ⟨him, hmn, hnj⟩ := h
  refine sub_eq_zero.mpr ?_
  refine fin_pair_right_rec (motive := fun a b ↦ i < a → b < j →
    rootF ħ a b * rootF ħ i j =
      ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootF ħ i j * rootF ħ a b))
    (fun k hik hkj ↦ by rw [rootF_succ ħ k]; exact prop4_4_gen_f hq hik hkj)
    (fun a b hab hb ih hia hbj ↦ ?_) hmn him hnj
  rw [rootF_step_explicit ħ hab hb]
  have h1 : fGen ħ ⟨b.val, by omega⟩ * rootF ħ i j =
      ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) •
        (rootF ħ i j * fGen ħ ⟨b.val, by omega⟩) :=
    prop4_4_gen_f hq (k := ⟨b.val, by omega⟩) (hia.trans hab) hbj
  have h2 := ih hia (lt_trans (by simp [Fin.lt_def]) hbj)
  simpa only [mul_comm ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ),
    dIdx_sign_mul M a b ⟨b.val + 1, hb⟩] using qcomm_mul_of_qcomm h1 h2

/-- Proposition 4.4 (`\calC_{II}`), lowering part: `⟦F_{mn}, F_{ij}⟧ = 0`. -/
theorem prop4_4_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) = 0 := by
  rw [qSupercommAt_branchII_f ħ h]; exact prop4_4_f_explicit hq h

/-! ### Proposition 4.5 (`\calC_I` and `\calC_{III}`, `(\ref{e35a})`–`(\ref{e35d})`) -/

private lemma prop4_5_branchI_base_e (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk : k.val + 1 < M + N - 1) :
    eGen ħ k * rootE ħ (⟨k.val, by omega⟩ : Fin (M + N)) ⟨k.val + 2, by omega⟩ =
      (((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
          dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) *
        (qParam ħ M (⟨k.val, by omega⟩ : Fin (M + N)))⁻¹) •
        (rootE ħ (⟨k.val, by omega⟩ : Fin (M + N)) ⟨k.val + 2, by omega⟩ * eGen ħ k) := by
  let a : Fin (M + N) := ⟨k.val, by omega⟩
  let b : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 2, by omega⟩
  let kp1 : Fin (M + N - 1) := ⟨k.val + 1, hk⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  by_cases hkM : k.val + 1 = M
  · have hqb : qParam ħ M b = (qParam ħ M a)⁻¹ := by
      rw [qParam_of_le (by dsimp [b]; omega), qParam_of_lt (by dsimp [a]; omega), qPow_neg]
    have hac : rootE ħ a c =
        eGen ħ k * eGen ħ kp1 - (qParam ħ M a)⁻¹ • (eGen ħ kp1 * eGen ħ k) := by
      have hs := rootE_step_explicit ħ hab (by dsimp [b]; omega)
      rw [rootE_succ ħ k, hqb] at hs; exact hs
    rw [dIdx_of_lt (by dsimp; omega), dIdx_of_le (by dsimp; omega)]
    change eGen ħ k * rootE ħ a c = (((1 * (-1 : ℤ) : ℤ) : ℂ) * (qParam ħ M a)⁻¹) •
      (rootE ħ a c * eGen ħ k)
    rw [hac]; simpa using odd_sq_comm_left (y := eGen ħ kp1) (c := (qParam ħ M a)⁻¹)
      (eGen_odd_sq ħ hkM)
  · have hserre := serre_cubic_eGen_right ħ k hk ((rootBilin_simple_self_ne_zero_iff M N k).mpr hkM)
    have hac_eq : rootE ħ a c =
        qSupercommAt ħ M N (simpleLatticeRoot k) (simpleLatticeRoot kp1)
          (eGen ħ k) (eGen ħ kp1) := by
      simpa [a, b, c, kp1, rootE_succ ħ k, latticePosRoot_succ k] using
        rootE_step ħ hab (by dsimp [b]; omega)
    have hroot : latticePosRoot a c = simpleLatticeRoot k + simpleLatticeRoot kp1 := by
      rw [← latticePosRoot_add hab hbc, latticePosRoot_succ k, latticePosRoot_succ kp1]
    have hbr := qSupercommAt_branchI_e ħ (⟨rfl, hab, hbc⟩ : BranchI a b a c)
      (rootE ħ a b) (rootE ħ a c)
    conv_lhs at hbr => rw [latticePosRoot_succ k, hroot, rootE_succ ħ k, hac_eq, hserre]
    rw [rootE_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm

private lemma prop4_5_branchI_base_f (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk : k.val + 1 < M + N - 1) :
    rootF ħ (⟨k.val, by omega⟩ : Fin (M + N)) ⟨k.val + 2, by omega⟩ * fGen ħ k =
      (((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
          dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) *
        qParam ħ M (⟨k.val, by omega⟩ : Fin (M + N))) •
        (fGen ħ k * rootF ħ (⟨k.val, by omega⟩ : Fin (M + N)) ⟨k.val + 2, by omega⟩) := by
  let a : Fin (M + N) := ⟨k.val, by omega⟩
  let b : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 2, by omega⟩
  let kp1 : Fin (M + N - 1) := ⟨k.val + 1, hk⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  by_cases hkM : k.val + 1 = M
  · have hqb : (qParam ħ M b)⁻¹ = qParam ħ M a := by
      rw [qParam_of_le (by dsimp [b]; omega), qParam_of_lt (by dsimp [a]; omega), qPow_neg, inv_inv]
    have hac : rootF ħ a c = fGen ħ kp1 * fGen ħ k - qParam ħ M a • (fGen ħ k * fGen ħ kp1) := by
      have hs := rootF_step_explicit ħ hab (by dsimp [b]; omega)
      rw [rootF_succ ħ k, hqb] at hs; exact hs
    rw [dIdx_of_lt (by dsimp; omega), dIdx_of_le (by dsimp; omega)]
    change rootF ħ a c * fGen ħ k = (((1 * (-1 : ℤ) : ℤ) : ℂ) * qParam ħ M a) •
      (fGen ħ k * rootF ħ a c)
    rw [hac]; simpa using odd_sq_comm_right (y := fGen ħ kp1) (c := qParam ħ M a)
      (fGen_odd_sq ħ hkM)
  · have hserre := serre_cubic_fGen_right ħ k hk ((rootBilin_simple_self_ne_zero_iff M N k).mpr hkM)
    have hac_eq : rootF ħ a c =
        qSupercommAt ħ M N (-simpleLatticeRoot kp1) (-simpleLatticeRoot k)
          (fGen ħ kp1) (fGen ħ k) := by
      simpa [a, b, c, kp1, rootF_succ ħ k, latticePosRoot_succ k] using
        rootF_step ħ hab (by dsimp [b]; omega)
    have hroot : -latticePosRoot a c = -simpleLatticeRoot kp1 - simpleLatticeRoot k := by
      rw [← latticePosRoot_add hab hbc, latticePosRoot_succ k, latticePosRoot_succ kp1]; abel
    have hbr := qSupercommAt_branchI_f ħ (⟨rfl, hab, hbc⟩ : BranchI a b a c)
      (rootF ħ a c) (rootF ħ a b)
    conv_lhs at hbr => rw [latticePosRoot_succ k, hroot, rootF_succ ħ k, hac_eq, hserre]
    rw [rootF_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm

/-- Proposition 4.5 (`\calC_I`, `(\ref{e35a})`), raising part (explicit). -/
theorem prop4_5_branchI_e_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    rootE ħ i j * rootE ħ i n -
      (((dIdx M i * dIdx M j : ℤ) : ℂ) * (qParam ħ M i)⁻¹) • (rootE ħ i n * rootE ħ i j) =
      0 := by
  refine sub_eq_zero.mpr ?_
  refine fin_pair_right_rec (motive := fun a b ↦ b < n →
    rootE ħ a b * rootE ħ a n =
      (((dIdx M a * dIdx M b : ℤ) : ℂ) * (qParam ħ M a)⁻¹) • (rootE ħ a n * rootE ħ a b))
    (fun k hkn ↦ ?_) (fun a b hab hb ih hbn ↦ ?_) hij hjn
  · rw [rootE_succ ħ k]
    have hkn' : k.val + 1 < n.val := hkn
    exact rootE_extend_right_lmul (i := ⟨k.val, by omega⟩) (j₀ := ⟨k.val + 2, by omega⟩) (j := n)
      (by simp [Fin.lt_def]) (by simp [Fin.le_def]; omega) (prop4_5_branchI_base_e ħ k (by omega))
      (fun r hr _ ↦ eGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))
  · rw [rootE_step_explicit ħ hab hb]
    have h1 := ih (lt_trans (by simp [Fin.lt_def]) hbn)
    have h44 := sub_eq_zero.mp (prop4_4_e_explicit hq (i := a) (j := n) (m := b)
      (n := ⟨b.val + 1, hb⟩) ⟨hab, by simp [Fin.lt_def], hbn⟩)
    rw [rootE_succ ħ ⟨b.val, by omega⟩] at h44
    have h2 := flip_sign_comm (dIdx_sign_sq M b ⟨b.val + 1, hb⟩) h44
    have hcoef : (((dIdx M a * dIdx M b : ℤ) : ℂ) * (qParam ħ M a)⁻¹) *
        ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) =
        ((dIdx M a * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) * (qParam ħ M a)⁻¹ := by
      rw [mul_right_comm, dIdx_sign_mul M a b ⟨b.val + 1, hb⟩]
    simpa only [hcoef] using qcomm_mul_of_qcomm h1 h2

/-- Proposition 4.5 (`\calC_I`, `(\ref{e35a})`), raising part: `⟦E_{ij}, E_{mn}⟧ = 0`. -/
theorem prop4_5_branchI_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) = 0 := by
  obtain ⟨rfl, hij, hjn⟩ := h
  rw [qSupercommAt_branchI_e ħ ⟨rfl, hij, hjn⟩]; exact prop4_5_branchI_e_explicit hq hij hjn

/-- Proposition 4.5 (`\calC_I`, `(\ref{e35b})`), lowering part (explicit). -/
theorem prop4_5_branchI_f_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    rootF ħ i n * rootF ħ i j -
      (((dIdx M i * dIdx M j : ℤ) : ℂ) * qParam ħ M i) • (rootF ħ i j * rootF ħ i n) = 0 := by
  refine sub_eq_zero.mpr ?_
  refine fin_pair_right_rec (motive := fun a b ↦ b < n →
    rootF ħ a n * rootF ħ a b =
      (((dIdx M a * dIdx M b : ℤ) : ℂ) * qParam ħ M a) • (rootF ħ a b * rootF ħ a n))
    (fun k hkn ↦ ?_) (fun a b hab hb ih hbn ↦ ?_) hij hjn
  · rw [rootF_succ ħ k]
    have hkn' : k.val + 1 < n.val := hkn
    exact rootF_extend_right_mul (i := ⟨k.val, by omega⟩) (j₀ := ⟨k.val + 2, by omega⟩) (j := n)
      (by simp [Fin.lt_def]) (by simp [Fin.le_def]; omega) (prop4_5_branchI_base_f ħ k (by omega))
      (fun r hr _ ↦ fGen_comm_of_abs_gt_one ħ (by dsimp at hr; omega))
  · rw [rootF_step_explicit ħ hab hb]
    have h44 := sub_eq_zero.mp (prop4_4_f_explicit hq (i := a) (j := n) (m := b)
      (n := ⟨b.val + 1, hb⟩) ⟨hab, by simp [Fin.lt_def], hbn⟩)
    rw [rootF_succ ħ ⟨b.val, by omega⟩] at h44
    have h1 := flip_sign_comm (dIdx_sign_sq M b ⟨b.val + 1, hb⟩) h44
    have h2 := ih (lt_trans (by simp [Fin.lt_def]) hbn)
    have hcoef : ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) *
        (((dIdx M a * dIdx M b : ℤ) : ℂ) * qParam ħ M a) =
        ((dIdx M a * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ) * qParam ħ M a := by
      rw [← mul_assoc, mul_comm ((dIdx M b * dIdx M ⟨b.val + 1, hb⟩ : ℤ) : ℂ),
        dIdx_sign_mul M a b ⟨b.val + 1, hb⟩]
    simpa only [hcoef] using mul_qcomm_of_qcomm h1 h2

/-- Proposition 4.5 (`\calC_I`, `(\ref{e35b})`), lowering part: `⟦F_{mn}, F_{ij}⟧ = 0`. -/
theorem prop4_5_branchI_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) = 0 := by
  obtain ⟨rfl, hij, hjn⟩ := h
  rw [qSupercommAt_branchI_f ħ ⟨rfl, hij, hjn⟩]; exact prop4_5_branchI_f_explicit hq hij hjn

private lemma prop4_5_branchIII_base_e (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk0 : 0 < k.val) :
    rootE ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 1, by omega⟩ * eGen ħ k =
      (((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
          dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) *
        (qParam ħ M (⟨k.val + 1, by omega⟩ : Fin (M + N)))⁻¹) •
        (eGen ħ k * rootE ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 1, by omega⟩) := by
  let a : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let b : Fin (M + N) := ⟨k.val, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let km1 : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]; omega
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  have hsucc : rootE ħ a b = eGen ħ km1 := by
    simpa [a, b, km1, Nat.sub_add_cancel hk0] using rootE_succ ħ km1
  by_cases hkM : k.val + 1 = M
  · have hqc : (qParam ħ M c)⁻¹ = qParam ħ M b := by
      rw [qParam_of_le (by dsimp [c]; omega), qParam_of_lt (by dsimp [b]; omega), qPow_neg, inv_inv]
    have hac : rootE ħ a c = eGen ħ km1 * eGen ħ k - qParam ħ M b • (eGen ħ k * eGen ħ km1) := by
      simpa [b, c, hsucc] using rootE_step_explicit ħ hab (by dsimp [b]; omega)
    rw [dIdx_of_lt (by dsimp; omega), dIdx_of_le (by dsimp; omega), hqc]
    change rootE ħ a c * eGen ħ k = (((1 * (-1 : ℤ) : ℤ) : ℂ) * qParam ħ M b) •
      (eGen ħ k * rootE ħ a c)
    rw [hac]; simpa using odd_sq_comm_right (y := eGen ħ km1) (c := qParam ħ M b)
      (eGen_odd_sq ħ hkM)
  · have hserre := serre_cubic_eGen_left ħ k hk0 ((rootBilin_simple_self_ne_zero_iff M N k).mpr hkM)
    have hr1 : latticePosRoot a b = simpleLatticeRoot km1 := by
      simpa [a, b, km1, Nat.sub_add_cancel hk0] using latticePosRoot_succ km1
    have hac_eq : rootE ħ a c =
        qSupercommAt ħ M N (simpleLatticeRoot km1) (simpleLatticeRoot k)
          (eGen ħ km1) (eGen ħ k) := by
      simpa [b, c, hsucc, hr1] using rootE_step ħ hab (by dsimp [b]; omega)
    have hroot : latticePosRoot a c = simpleLatticeRoot km1 + simpleLatticeRoot k := by
      rw [← latticePosRoot_add hab hbc, hr1, latticePosRoot_succ k]
    have hbr := qSupercommAt_branchIII_e ħ (⟨hab, hbc, rfl⟩ : BranchIII a c b c)
      (rootE ħ a c) (rootE ħ b c)
    conv_lhs at hbr => rw [hroot, latticePosRoot_succ k, rootE_succ ħ k, hac_eq, hserre]
    rw [rootE_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm

private lemma prop4_5_branchIII_base_f (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk0 : 0 < k.val) :
    fGen ħ k * rootF ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 1, by omega⟩ =
      (((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
          dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) *
        qParam ħ M (⟨k.val + 1, by omega⟩ : Fin (M + N))) •
        (rootF ħ (⟨k.val - 1, by omega⟩ : Fin (M + N)) ⟨k.val + 1, by omega⟩ * fGen ħ k) := by
  let a : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let b : Fin (M + N) := ⟨k.val, by omega⟩
  let c : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let km1 : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  have hab : a < b := by simp [Fin.lt_def, a, b]; omega
  have hbc : b < c := by simp [Fin.lt_def, b, c]
  have hsucc : rootF ħ a b = fGen ħ km1 := by
    simpa [a, b, km1, Nat.sub_add_cancel hk0] using rootF_succ ħ km1
  by_cases hkM : k.val + 1 = M
  · have hqc : qParam ħ M c = (qParam ħ M b)⁻¹ := by
      rw [qParam_of_le (by dsimp [c]; omega), qParam_of_lt (by dsimp [b]; omega), qPow_neg]
    have hac : rootF ħ a c =
        fGen ħ k * fGen ħ km1 - (qParam ħ M b)⁻¹ • (fGen ħ km1 * fGen ħ k) := by
      simpa [b, c, hsucc] using rootF_step_explicit ħ hab (by dsimp [b]; omega)
    rw [dIdx_of_lt (by dsimp; omega), dIdx_of_le (by dsimp; omega), hqc]
    change fGen ħ k * rootF ħ a c = (((1 * (-1 : ℤ) : ℤ) : ℂ) * (qParam ħ M b)⁻¹) •
      (rootF ħ a c * fGen ħ k)
    rw [hac]; simpa using odd_sq_comm_left (y := fGen ħ km1) (c := (qParam ħ M b)⁻¹)
      (fGen_odd_sq ħ hkM)
  · have hserre := serre_cubic_fGen_left ħ k hk0 ((rootBilin_simple_self_ne_zero_iff M N k).mpr hkM)
    have hr1 : latticePosRoot a b = simpleLatticeRoot km1 := by
      simpa [a, b, km1, Nat.sub_add_cancel hk0] using latticePosRoot_succ km1
    have hac_eq : rootF ħ a c =
        qSupercommAt ħ M N (-simpleLatticeRoot k) (-simpleLatticeRoot km1)
          (fGen ħ k) (fGen ħ km1) := by
      simpa [b, c, hsucc, hr1] using rootF_step ħ hab (by dsimp [b]; omega)
    have hroot : -latticePosRoot a c = -simpleLatticeRoot k - simpleLatticeRoot km1 := by
      rw [← latticePosRoot_add hab hbc, hr1, latticePosRoot_succ k]; abel
    have hbr := qSupercommAt_branchIII_f ħ (⟨hab, hbc, rfl⟩ : BranchIII a c b c)
      (rootF ħ b c) (rootF ħ a c)
    conv_lhs at hbr => rw [hroot, latticePosRoot_succ k, rootF_succ ħ k, hac_eq, hserre]
    rw [rootF_succ ħ k] at hbr; exact sub_eq_zero.mp hbr.symm

/-- Proposition 4.5 (`\calC_{III}`, `(\ref{e35c})`), raising part (explicit). -/
theorem prop4_5_branchIII_e_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i m j : Fin (M + N)} (him : i < m) (hmj : m < j) :
    rootE ħ i j * rootE ħ m j -
      (((dIdx M m * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹) • (rootE ħ m j * rootE ħ i j) =
      0 := by
  have hlt : i.val < m.val ∧ m.val < j.val := ⟨him, hmj⟩
  let km_top : Fin (M + N - 1) := ⟨j.val - 1, by omega⟩
  have hjTop : (⟨km_top.val + 1, by omega⟩ : Fin (M + N)) = j := Fin.ext (by dsimp [km_top]; omega)
  have hbase_top : rootE ħ i j * rootE ħ ⟨j.val - 1, by omega⟩ j =
      (((dIdx M (⟨j.val - 1, by omega⟩ : Fin (M + N)) * dIdx M j : ℤ) : ℂ) *
        (qParam ħ M j)⁻¹) • (rootE ħ ⟨j.val - 1, by omega⟩ j * rootE ħ i j) := by
    have hsucc : rootE ħ ⟨j.val - 1, by omega⟩ j = eGen ħ km_top := by
      simpa [km_top, hjTop] using rootE_succ ħ km_top
    rw [hsucc]
    have hgen := rootE_extend_left_mul (i := i) (i₀ := ⟨km_top.val - 1, by omega⟩)
      (j := ⟨km_top.val + 1, by omega⟩) (by simp [Fin.le_def, km_top]; omega)
      (Fin.lt_def.mpr (by dsimp [km_top]; omega))
      (prop4_5_branchIII_base_e ħ km_top (by dsimp [km_top]; omega))
      (fun r _ hr ↦ eGen_comm_of_abs_gt_one ħ (by dsimp [km_top] at hr ⊢; omega))
    simpa only [hjTop] using hgen
  refine sub_eq_zero.mpr ?_
  refine fin_descend_rec (b := (⟨j.val - 1, by omega⟩ : Fin (M + N)))
    (fun m' ↦ i < m' → rootE ħ i j * rootE ħ m' j =
      (((dIdx M m' * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹) • (rootE ħ m' j * rootE ħ i j))
    (fun _ ↦ hbase_top) (fun m' hm' hm1 ih him' ↦ ?_) (by simp [Fin.le_def]; omega) him
  have hm'' : m'.val < j.val - 1 := hm'
  let km : Fin (M + N - 1) := ⟨m'.val, by omega⟩
  have hmEq : (⟨km.val, by omega⟩ : Fin (M + N)) = m' := Fin.ext rfl
  rw [← hmEq, rootE_left_step ħ (i := km) (j := j) (by dsimp [km]; omega)]
  have h1 : rootE ħ i j * eGen ħ km =
      ((dIdx M m' * dIdx M ⟨m'.val + 1, hm1⟩ : ℤ) : ℂ) • (eGen ħ km * rootE ħ i j) := by
    have hbr : BranchII i j m' ⟨m'.val + 1, hm1⟩ :=
      ⟨him', by simp [Fin.lt_def], by simp [Fin.lt_def]; omega⟩
    simpa [km, rootE_succ ħ km] using sub_eq_zero.mp (prop4_4_e_explicit hq hbr)
  have h2 := ih (lt_trans him' (by simp [Fin.lt_def]))
  have hcoef : ((dIdx M m' * dIdx M ⟨m'.val + 1, hm1⟩ : ℤ) : ℂ) *
      (((dIdx M ⟨m'.val + 1, hm1⟩ * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹) =
      ((dIdx M m' * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹ := by
    rw [← mul_assoc, dIdx_sign_mul M m' ⟨m'.val + 1, hm1⟩ j]
  simpa only [hmEq, hcoef] using mul_qcomm_of_qcomm h1 h2

/-- Proposition 4.5 (`\calC_{III}`, `(\ref{e35c})`), raising part: `⟦E_{ij}, E_{mn}⟧ = 0`. -/
theorem prop4_5_branchIII_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) = 0 := by
  obtain ⟨him, hmj, rfl⟩ := h
  rw [qSupercommAt_branchIII_e ħ ⟨him, hmj, rfl⟩]; exact prop4_5_branchIII_e_explicit hq him hmj

/-- Proposition 4.5 (`\calC_{III}`, `(\ref{e35d})`), lowering part (explicit). -/
theorem prop4_5_branchIII_f_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i m j : Fin (M + N)} (him : i < m) (hmj : m < j) :
    rootF ħ m j * rootF ħ i j -
      (((dIdx M m * dIdx M j : ℤ) : ℂ) * qParam ħ M j) • (rootF ħ i j * rootF ħ m j) = 0 := by
  have hlt : i.val < m.val ∧ m.val < j.val := ⟨him, hmj⟩
  let km_top : Fin (M + N - 1) := ⟨j.val - 1, by omega⟩
  have hjTop : (⟨km_top.val + 1, by omega⟩ : Fin (M + N)) = j := Fin.ext (by dsimp [km_top]; omega)
  have hbase_top : rootF ħ ⟨j.val - 1, by omega⟩ j * rootF ħ i j =
      (((dIdx M (⟨j.val - 1, by omega⟩ : Fin (M + N)) * dIdx M j : ℤ) : ℂ) *
        qParam ħ M j) • (rootF ħ i j * rootF ħ ⟨j.val - 1, by omega⟩ j) := by
    have hsucc : rootF ħ ⟨j.val - 1, by omega⟩ j = fGen ħ km_top := by
      simpa [km_top, hjTop] using rootF_succ ħ km_top
    rw [hsucc]
    have hgen := rootF_extend_left_lmul (i := i) (i₀ := ⟨km_top.val - 1, by omega⟩)
      (j := ⟨km_top.val + 1, by omega⟩) (by simp [Fin.le_def, km_top]; omega)
      (Fin.lt_def.mpr (by dsimp [km_top]; omega))
      (prop4_5_branchIII_base_f ħ km_top (by dsimp [km_top]; omega))
      (fun r _ hr ↦ fGen_comm_of_abs_gt_one ħ (by dsimp [km_top] at hr ⊢; omega))
    simpa only [hjTop] using hgen
  refine sub_eq_zero.mpr ?_
  refine fin_descend_rec (b := (⟨j.val - 1, by omega⟩ : Fin (M + N)))
    (fun m' ↦ i < m' → rootF ħ m' j * rootF ħ i j =
      (((dIdx M m' * dIdx M j : ℤ) : ℂ) * qParam ħ M j) • (rootF ħ i j * rootF ħ m' j))
    (fun _ ↦ hbase_top) (fun m' hm' hm1 ih him' ↦ ?_) (by simp [Fin.le_def]; omega) him
  have hm'' : m'.val < j.val - 1 := hm'
  let km : Fin (M + N - 1) := ⟨m'.val, by omega⟩
  have hmEq : (⟨km.val, by omega⟩ : Fin (M + N)) = m' := Fin.ext rfl
  rw [← hmEq, rootF_left_step ħ (i := km) (j := j) (by dsimp [km]; omega)]
  have h1 := ih (lt_trans him' (by simp [Fin.lt_def]))
  have h2 : fGen ħ km * rootF ħ i j =
      ((dIdx M m' * dIdx M ⟨m'.val + 1, hm1⟩ : ℤ) : ℂ) • (rootF ħ i j * fGen ħ km) := by
    have hbr : BranchII i j m' ⟨m'.val + 1, hm1⟩ :=
      ⟨him', by simp [Fin.lt_def], by simp [Fin.lt_def]; omega⟩
    simpa [km, rootF_succ ħ km] using sub_eq_zero.mp (prop4_4_f_explicit hq hbr)
  have hcoef : (((dIdx M ⟨m'.val + 1, hm1⟩ * dIdx M j : ℤ) : ℂ) * qParam ħ M j) *
      ((dIdx M m' * dIdx M ⟨m'.val + 1, hm1⟩ : ℤ) : ℂ) =
      ((dIdx M m' * dIdx M j : ℤ) : ℂ) * qParam ħ M j := by
    rw [mul_right_comm, mul_comm ((dIdx M ⟨m'.val + 1, hm1⟩ * dIdx M j : ℤ) : ℂ),
      dIdx_sign_mul M m' ⟨m'.val + 1, hm1⟩ j]
  simpa only [hmEq, hcoef] using qcomm_mul_of_qcomm h1 h2

/-- Proposition 4.5 (`\calC_{III}`, `(\ref{e35d})`), lowering part: `⟦F_{mn}, F_{ij}⟧ = 0`. -/
theorem prop4_5_branchIII_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) = 0 := by
  obtain ⟨him, hmj, rfl⟩ := h
  rw [qSupercommAt_branchIII_f ħ ⟨him, hmj, rfl⟩]; exact prop4_5_branchIII_f_explicit hq him hmj

/-! ### Higher Serre relations `(\ref{eeei})`–`(\ref{eeeii})` and `[2]_q` expansions -/

/-- Higher Serre relation `(\ref{eeei})`, raising part: `⟦E_{ij}, ⟦E_{ij}, E_{jn}⟧⟧ = 0`. -/
theorem higher_serre_e_left {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot i j + latticePosRoot j n)
      (rootE ħ i j)
      (qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot j n)
        (rootE ħ i j) (rootE ħ j n)) = 0 := by
  rw [latticePosRoot_add hij hjn, prop4_3_e ħ ⟨hij, rfl, hjn⟩]
  exact prop4_5_branchI_e hq ⟨rfl, hij, hjn⟩

/-- Higher Serre relation `(\ref{eeei})`, lowering part: `⟦⟦F_{jn}, F_{ij}⟧, F_{ij}⟧ = 0`. -/
theorem higher_serre_f_left {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    qSupercommAt ħ M N (-latticePosRoot j n + -latticePosRoot i j) (-latticePosRoot i j)
      (qSupercommAt ħ M N (-latticePosRoot j n) (-latticePosRoot i j)
        (rootF ħ j n) (rootF ħ i j))
      (rootF ħ i j) = 0 := by
  rw [show -latticePosRoot j n + -latticePosRoot i j = -latticePosRoot i n by
    rw [← latticePosRoot_add hij hjn]; abel, prop4_3_f ħ ⟨hij, rfl, hjn⟩]
  exact prop4_5_branchI_f hq ⟨rfl, hij, hjn⟩

/-- Higher Serre relation `(\ref{eeeii})`, raising part: `⟦⟦E_{ij}, E_{jn}⟧, E_{jn}⟧ = 0`. -/
theorem higher_serre_e_right {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    qSupercommAt ħ M N (latticePosRoot i j + latticePosRoot j n) (latticePosRoot j n)
      (qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot j n)
        (rootE ħ i j) (rootE ħ j n))
      (rootE ħ j n) = 0 := by
  rw [latticePosRoot_add hij hjn, prop4_3_e ħ ⟨hij, rfl, hjn⟩]
  exact prop4_5_branchIII_e hq ⟨hij, hjn, rfl⟩

/-- Higher Serre relation `(\ref{eeeii})`, lowering part: `⟦F_{jn}, ⟦F_{jn}, F_{ij}⟧⟧ = 0`. -/
theorem higher_serre_f_right {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    qSupercommAt ħ M N (-latticePosRoot j n) (-latticePosRoot j n + -latticePosRoot i j)
      (rootF ħ j n)
      (qSupercommAt ħ M N (-latticePosRoot j n) (-latticePosRoot i j)
        (rootF ħ j n) (rootF ħ i j)) = 0 := by
  rw [show -latticePosRoot j n + -latticePosRoot i j = -latticePosRoot i n by
    rw [← latticePosRoot_add hij hjn]; abel, prop4_3_f ħ ⟨hij, rfl, hjn⟩]
  exact prop4_5_branchIII_f hq ⟨hij, hjn, rfl⟩

/-- Expanded `[2]_q` left higher Serre relation for even `E_{ij}` (`[i] + [j] = 0`). -/
theorem serre_expanded_left_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n)
    (heven : parityIdx M i + parityIdx M j = 0) :
    (rootE ħ i j * rootE ħ i j) * rootE ħ j n -
      qNum ħ 2 • (rootE ħ i j * rootE ħ j n * rootE ħ i j) +
      rootE ħ j n * (rootE ħ i j * rootE ħ i j) = 0 := by
  have hd : ((dIdx M i * dIdx M j : ℤ) : ℂ) = 1 := by
    rw [dIdx_eq_of_parity_add_zero hij heven]; exact_mod_cast dIdx_mul_self M j
  have h := prop4_5_branchI_e_explicit hq hij hjn
  rw [hd, one_mul, qParam_eq_of_parity_add_zero ħ hij heven, ← prop4_3_e_explicit ħ hij hjn] at h
  rw [← h, ← qParam_add_inv hq M j]
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ (qParam_ne_zero ħ M j), one_smul, add_smul, mul_assoc]; abel

/-- Expanded `[2]_q` left higher Serre relation for even `F_{ij}` (`[i] + [j] = 0`). -/
theorem serre_expanded_left_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n)
    (heven : parityIdx M i + parityIdx M j = 0) :
    rootF ħ j n * (rootF ħ i j * rootF ħ i j) -
      qNum ħ 2 • (rootF ħ i j * rootF ħ j n * rootF ħ i j) +
      (rootF ħ i j * rootF ħ i j) * rootF ħ j n = 0 := by
  have hd : ((dIdx M i * dIdx M j : ℤ) : ℂ) = 1 := by
    rw [dIdx_eq_of_parity_add_zero hij heven]; exact_mod_cast dIdx_mul_self M j
  have h := prop4_5_branchI_f_explicit hq hij hjn
  rw [hd, one_mul, qParam_eq_of_parity_add_zero ħ hij heven, ← prop4_3_f_explicit ħ hij hjn] at h
  rw [← h, ← qParam_add_inv hq M j]
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ (qParam_ne_zero ħ M j), one_smul, add_smul, mul_assoc]; abel

/-- Expanded `[2]_q` right higher Serre relation for even `E_{jn}` (`[j] + [n] = 0`). -/
theorem serre_expanded_right_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n)
    (heven : parityIdx M j + parityIdx M n = 0) :
    rootE ħ i j * (rootE ħ j n * rootE ħ j n) -
      qNum ħ 2 • (rootE ħ j n * rootE ħ i j * rootE ħ j n) +
      (rootE ħ j n * rootE ħ j n) * rootE ħ i j = 0 := by
  have hd : ((dIdx M j * dIdx M n : ℤ) : ℂ) = 1 := by
    rw [dIdx_eq_of_parity_add_zero hjn heven]; exact_mod_cast dIdx_mul_self M n
  have h := prop4_5_branchIII_e_explicit hq hij hjn
  rw [hd, one_mul, ← qParam_eq_of_parity_add_zero ħ hjn heven, ← prop4_3_e_explicit ħ hij hjn] at h
  rw [← h, ← qParam_add_inv hq M j]
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ (qParam_ne_zero ħ M j), one_smul, add_smul, mul_assoc]; abel

/-- Expanded `[2]_q` right higher Serre relation for even `F_{jn}` (`[j] + [n] = 0`). -/
theorem serre_expanded_right_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n)
    (heven : parityIdx M j + parityIdx M n = 0) :
    (rootF ħ j n * rootF ħ j n) * rootF ħ i j -
      qNum ħ 2 • (rootF ħ j n * rootF ħ i j * rootF ħ j n) +
      rootF ħ i j * (rootF ħ j n * rootF ħ j n) = 0 := by
  have hd : ((dIdx M j * dIdx M n : ℤ) : ℂ) = 1 := by
    rw [dIdx_eq_of_parity_add_zero hjn heven]; exact_mod_cast dIdx_mul_self M n
  have h := prop4_5_branchIII_f_explicit hq hij hjn
  rw [hd, one_mul, ← qParam_eq_of_parity_add_zero ħ hjn heven, ← prop4_3_f_explicit ħ hij hjn] at h
  rw [← h, ← qParam_add_inv hq M j]
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (qParam_ne_zero ħ M j), one_smul, add_smul, mul_assoc]; abel

/-! ### Proposition 4.6 (`(\ref{eijs})`: squares of odd root vectors vanish) -/

private lemma rootBilin_odd_self {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hodd : rootParity M N (latticePosRoot i j) = 1) :
    rootBilin M N (latticePosRoot i j) (latticePosRoot i j) = 0 := by
  obtain ⟨hiM, hjM⟩ := (rootParity_latticePosRoot_eq_one_iff M N hij).mp hodd
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [rootBilin_latticePosRoot M N hij hij, bilin_bfb_self M N hij, dIdx_of_lt hiM, dIdx_of_le hjM]
  norm_num

/-- Proposition 4.6 (`(\ref{eijs})`), raising part: `E_{ij}^2 = 0` for odd roots `α_{ij}`. -/
theorem prop4_6_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hodd : rootParity M N (latticePosRoot i j) = 1) :
    rootE ħ i j * rootE ħ i j = 0 := by
  obtain ⟨hiM, hjM⟩ := (rootParity_latticePosRoot_eq_one_iff M N hij).mp hodd
  have hbase : rootE ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j *
      rootE ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j = 0 := by
    refine fin_ascend_rec (a := (⟨M, by omega⟩ : Fin (M + N)))
      (fun j' ↦ rootE ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j' *
        rootE ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j' = 0)
      ?_ (fun j0 hj0 hj1 ih ↦ ?_) (by simp [Fin.le_def, hjM])
    · let kM : Fin (M + N - 1) := ⟨M - 1, by omega⟩
      have hsucc : rootE ħ (⟨M - 1, by omega⟩ : Fin (M + N)) ⟨M, by omega⟩ = eGen ħ kM := by
        simpa [kM, Nat.sub_add_cancel (by omega : 1 ≤ M)] using rootE_succ ħ kM
      rw [hsucc]; exact eGen_odd_sq ħ (by dsimp [kM]; omega)
    · have hj0' : M ≤ j0.val := hj0
      have hMj0 : (⟨M - 1, by omega⟩ : Fin (M + N)) < j0 := by simp [Fin.lt_def]; omega
      have heven : parityIdx M j0 + parityIdx M ⟨j0.val + 1, hj1⟩ = 0 := by
        rw [parityIdx_of_le hj0', parityIdx_of_le (by dsimp; omega)]; decide
      have hserre := serre_expanded_right_e hq hMj0 (by simp [Fin.lt_def]) heven
      rw [rootE_succ ħ ⟨j0.val, by omega⟩] at hserre
      rw [rootE_step_explicit ħ hMj0 hj1]
      exact (odd_sq_step (qParam_ne_zero ħ M j0) (qNum_two_ne_zero hq)
        (qParam_add_inv hq M j0) ih hserre).1
  refine fin_descend_rec (b := (⟨M - 1, by omega⟩ : Fin (M + N)))
    (fun i' ↦ rootE ħ i' j * rootE ħ i' j = 0) hbase
    (fun i0 hi0 hi1 ih ↦ ?_) (by simp [Fin.le_def]; omega)
  have hi0' : i0.val < M - 1 := hi0
  let ki : Fin (M + N - 1) := ⟨i0.val, by omega⟩
  have hiEq : (⟨ki.val, by omega⟩ : Fin (M + N)) = i0 := Fin.ext rfl
  have heven : parityIdx M i0 + parityIdx M ⟨i0.val + 1, hi1⟩ = 0 := by
    rw [parityIdx_of_lt (by omega), parityIdx_of_lt (by dsimp; omega), add_zero]
  have hserre := serre_expanded_left_e hq (i := i0) (j := ⟨i0.val + 1, hi1⟩) (n := j)
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) heven
  have hsucc : rootE ħ i0 ⟨i0.val + 1, hi1⟩ = eGen ħ ki := by simpa [ki] using rootE_succ ħ ki
  rw [hsucc] at hserre
  rw [← hiEq, rootE_left_step ħ (i := ki) (j := j) (by dsimp [ki]; omega)]
  have hserre' : rootE ħ ⟨i0.val + 1, hi1⟩ j * (eGen ħ ki * eGen ħ ki) -
      qNum ħ 2 • (eGen ħ ki * rootE ħ ⟨i0.val + 1, hi1⟩ j * eGen ħ ki) +
      (eGen ħ ki * eGen ħ ki) * rootE ħ ⟨i0.val + 1, hi1⟩ j = 0 := by rw [← hserre]; abel
  exact (odd_sq_step (qParam_ne_zero ħ M ⟨i0.val + 1, hi1⟩) (qNum_two_ne_zero hq)
    (qParam_add_inv hq M ⟨i0.val + 1, hi1⟩) ih hserre').2

/-- Proposition 4.6 (`(\ref{eijs})`), `q`-supercommutator form for `E`:
`(1/2) • ⟦E_{ij}, E_{ij}⟧ = 0` for odd roots `α_{ij}`. -/
theorem prop4_6_e_qSupercomm {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hodd : rootParity M N (latticePosRoot i j) = 1) :
    (1 / 2 : ℂ) • qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot i j)
      (rootE ħ i j) (rootE ħ i j) = 0 := by
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
    (zero_rootLt_latticePosRoot hij), hodd, rootBilin_odd_self hij hodd, prop4_6_e hq hij hodd]
  simp

/-- Proposition 4.6 (`(\ref{eijs})`), lowering part: `F_{ij}^2 = 0` for odd roots `α_{ij}`. -/
theorem prop4_6_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hodd : rootParity M N (latticePosRoot i j) = 1) :
    rootF ħ i j * rootF ħ i j = 0 := by
  obtain ⟨hiM, hjM⟩ := (rootParity_latticePosRoot_eq_one_iff M N hij).mp hodd
  have hbase : rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j *
      rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j = 0 := by
    refine fin_ascend_rec (a := (⟨M, by omega⟩ : Fin (M + N)))
      (fun j' ↦ rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j' *
        rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j' = 0)
      ?_ (fun j0 hj0 hj1 ih ↦ ?_) (by simp [Fin.le_def, hjM])
    · let kM : Fin (M + N - 1) := ⟨M - 1, by omega⟩
      have hsucc : rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) ⟨M, by omega⟩ = fGen ħ kM := by
        simpa [kM, Nat.sub_add_cancel (by omega : 1 ≤ M)] using rootF_succ ħ kM
      rw [hsucc]; exact fGen_odd_sq ħ (by dsimp [kM]; omega)
    · have hj0' : M ≤ j0.val := hj0
      have hMj0 : (⟨M - 1, by omega⟩ : Fin (M + N)) < j0 := by simp [Fin.lt_def]; omega
      have heven : parityIdx M j0 + parityIdx M ⟨j0.val + 1, hj1⟩ = 0 := by
        rw [parityIdx_of_le hj0', parityIdx_of_le (by dsimp; omega)]; decide
      have hserre := serre_expanded_right_f hq hMj0 (by simp [Fin.lt_def]) heven
      rw [rootF_succ ħ ⟨j0.val, by omega⟩] at hserre
      rw [rootF_step_explicit ħ hMj0 hj1]
      have hct : (qParam ħ M j0)⁻¹ + ((qParam ħ M j0)⁻¹)⁻¹ = qNum ħ 2 := by
        rw [inv_inv, add_comm, qParam_add_inv hq M j0]
      have hserre' : rootF ħ (⟨M - 1, by omega⟩ : Fin (M + N)) j0 *
          (fGen ħ ⟨j0.val, by omega⟩ * fGen ħ ⟨j0.val, by omega⟩) -
          qNum ħ 2 • (fGen ħ ⟨j0.val, by omega⟩ * rootF ħ ⟨M - 1, by omega⟩ j0 *
            fGen ħ ⟨j0.val, by omega⟩) +
          (fGen ħ ⟨j0.val, by omega⟩ * fGen ħ ⟨j0.val, by omega⟩) *
            rootF ħ ⟨M - 1, by omega⟩ j0 = 0 := by rw [← hserre]; abel
      exact (odd_sq_step (inv_ne_zero (qParam_ne_zero ħ M j0)) (qNum_two_ne_zero hq)
        hct ih hserre').2
  refine fin_descend_rec (b := (⟨M - 1, by omega⟩ : Fin (M + N)))
    (fun i' ↦ rootF ħ i' j * rootF ħ i' j = 0) hbase
    (fun i0 hi0 hi1 ih ↦ ?_) (by simp [Fin.le_def]; omega)
  have hi0' : i0.val < M - 1 := hi0
  let ki : Fin (M + N - 1) := ⟨i0.val, by omega⟩
  have hiEq : (⟨ki.val, by omega⟩ : Fin (M + N)) = i0 := Fin.ext rfl
  have heven : parityIdx M i0 + parityIdx M ⟨i0.val + 1, hi1⟩ = 0 := by
    rw [parityIdx_of_lt (by omega), parityIdx_of_lt (by dsimp; omega), add_zero]
  have hserre := serre_expanded_left_f hq (i := i0) (j := ⟨i0.val + 1, hi1⟩) (n := j)
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) heven
  have hsucc : rootF ħ i0 ⟨i0.val + 1, hi1⟩ = fGen ħ ki := by simpa [ki] using rootF_succ ħ ki
  rw [hsucc] at hserre
  rw [← hiEq, rootF_left_step ħ (i := ki) (j := j) (by dsimp [ki]; omega)]
  have hct : (qParam ħ M ⟨i0.val + 1, hi1⟩)⁻¹ + ((qParam ħ M ⟨i0.val + 1, hi1⟩)⁻¹)⁻¹ =
      qNum ħ 2 := by rw [inv_inv, add_comm, qParam_add_inv hq M ⟨i0.val + 1, hi1⟩]
  exact (odd_sq_step (inv_ne_zero (qParam_ne_zero ħ M ⟨i0.val + 1, hi1⟩)) (qNum_two_ne_zero hq)
    hct ih hserre).1

/-- Proposition 4.6 (`(\ref{eijs})`), `q`-supercommutator form for `F`:
`(1/2) • ⟦F_{ij}, F_{ij}⟧ = 0` for odd roots `α_{ij}`. -/
theorem prop4_6_f_qSupercomm {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hodd : rootParity M N (latticePosRoot i j) = 1) :
    (1 / 2 : ℂ) • qSupercommAt ħ M N (-latticePosRoot i j) (-latticePosRoot i j)
      (rootF ħ i j) (rootF ħ i j) = 0 := by
  rw [qSupercommAt_def, qSupercommCoeff_neg_neg ħ (neg_latticePosRoot_rootLt_zero hij)
    (neg_latticePosRoot_rootLt_zero hij), rootParity_neg, hodd, rootBilin_neg_neg,
    rootBilin_odd_self hij hodd, prop4_6_f hq hij hodd]
  simp

/-! ### Proposition 4.7 (`\calC_{IV}`, `(\ref{e37a})`–`(\ref{e37b})`) -/

/-- Proposition 4.7 (`\calC_{IV}`, `(\ref{e37a})`), raising part (explicit):
`E_{ij} E_{mn} - (-1)^{[m]+[j]} E_{mn} E_{ij} = -(q_m - q_m⁻¹) E_{mj} E_{in}`. -/
theorem prop4_7_e_explicit {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    rootE ħ i j * rootE ħ m n -
      ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootE ħ m n * rootE ħ i j) =
      -(qParam ħ M m - (qParam ħ M m)⁻¹) • (rootE ħ m j * rootE ħ i n) := by
  obtain ⟨him, hmj, hjn⟩ := h
  set ε : ℂ := ((dIdx M m * dIdx M j : ℤ) : ℂ)
  set q : ℂ := qParam ħ M m
  have hε2 : ε * ε = 1 := dIdx_sign_sq M m j
  have hq0 : q ≠ 0 := qParam_ne_zero ħ M m
  have h43a : rootE ħ i j = rootE ħ i m * rootE ħ m j - q • (rootE ħ m j * rootE ħ i m) :=
    (prop4_3_e_explicit ħ him hmj).symm
  have h43b : rootE ħ i n = rootE ħ i m * rootE ħ m n - q • (rootE ħ m n * rootE ħ i m) :=
    (prop4_3_e_explicit ħ him (hmj.trans hjn)).symm
  have h45a : rootE ħ m j * rootE ħ m n = (ε * q⁻¹) • (rootE ħ m n * rootE ħ m j) :=
    sub_eq_zero.mp (prop4_5_branchI_e_explicit hq hmj hjn)
  have h45b : rootE ħ m n * rootE ħ m j = (ε * q) • (rootE ħ m j * rootE ħ m n) := by
    rw [h45a, smul_smul, show ε * q * (ε * q⁻¹) = (ε * ε) * (q * q⁻¹) by ring, hε2,
      mul_inv_cancel₀ hq0, mul_one, one_smul]
  have h44 : rootE ħ i n * rootE ħ m j = ε • (rootE ħ m j * rootE ħ i n) :=
    sub_eq_zero.mp (prop4_4_e_explicit hq ⟨him, hmj, hjn⟩)
  have ht1 : rootE ħ i m * (rootE ħ m j * rootE ħ m n) =
      (ε * q⁻¹) • (rootE ħ i m * rootE ħ m n * rootE ħ m j) := by
    rw [h45a, mul_smul_comm, mul_assoc]
  have ht4 : (ε * q) • ((rootE ħ m n * rootE ħ m j) * rootE ħ i m) =
      (q * q) • (rootE ħ m j * rootE ħ m n * rootE ħ i m) := by
    rw [h45b, smul_mul_assoc, smul_smul, show ε * q * (ε * q) = (ε * ε) * (q * q) by ring,
      hε2, one_mul]
  calc rootE ħ i j * rootE ħ m n - ε • (rootE ħ m n * rootE ħ i j)
      = rootE ħ i m * (rootE ħ m j * rootE ħ m n) -
          q • (rootE ħ m j * (rootE ħ i m * rootE ħ m n)) -
          ε • ((rootE ħ m n * rootE ħ i m) * rootE ħ m j) +
          (ε * q) • ((rootE ħ m n * rootE ħ m j) * rootE ħ i m) := by
        rw [h43a]
        simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        abel
    _ = (ε * q⁻¹) • (rootE ħ i n * rootE ħ m j) - q • (rootE ħ m j * rootE ħ i n) := by
        rw [ht1, ht4, h43b]
        simp only [sub_mul, mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        rw [inv_mul_cancel₀ hq0, mul_one]; abel
    _ = -(q - q⁻¹) • (rootE ħ m j * rootE ħ i n) := by
        rw [h44, smul_smul, show ε * q⁻¹ * ε = (ε * ε) * q⁻¹ by ring, hε2, one_mul,
          neg_sub, sub_smul]

/-- Proposition 4.7 (`\calC_{IV}`, `(\ref{e37a})`), raising part:
`⟦E_{ij}, E_{mn}⟧ = -(q_m - q_m⁻¹) E_{mj} E_{in}`. -/
theorem prop4_7_e {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (latticePosRoot m n)
      (rootE ħ i j) (rootE ħ m n) =
      -(qParam ħ M m - (qParam ħ M m)⁻¹) • (rootE ħ m j * rootE ħ i n) := by
  rw [qSupercommAt_branchIV_e ħ h]; exact prop4_7_e_explicit hq h

/-- Proposition 4.7 (`\calC_{IV}`, `(\ref{e37b})`), lowering part (explicit):
`F_{mn} F_{ij} - (-1)^{[m]+[j]} F_{ij} F_{mn} = (q_m - q_m⁻¹) F_{in} F_{mj}`. -/
theorem prop4_7_f_explicit {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    rootF ħ m n * rootF ħ i j -
      ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootF ħ m n) =
      (qParam ħ M m - (qParam ħ M m)⁻¹) • (rootF ħ i n * rootF ħ m j) := by
  obtain ⟨him, hmj, hjn⟩ := h
  set ε : ℂ := ((dIdx M m * dIdx M j : ℤ) : ℂ)
  set q : ℂ := qParam ħ M m
  have hε2 : ε * ε = 1 := dIdx_sign_sq M m j
  have hq0 : q ≠ 0 := qParam_ne_zero ħ M m
  have h43a : rootF ħ i j = rootF ħ m j * rootF ħ i m - q⁻¹ • (rootF ħ i m * rootF ħ m j) :=
    (prop4_3_f_explicit ħ him hmj).symm
  have h43b : rootF ħ i n = rootF ħ m n * rootF ħ i m - q⁻¹ • (rootF ħ i m * rootF ħ m n) :=
    (prop4_3_f_explicit ħ him (hmj.trans hjn)).symm
  have h45a : rootF ħ m n * rootF ħ m j = (ε * q) • (rootF ħ m j * rootF ħ m n) :=
    sub_eq_zero.mp (prop4_5_branchI_f_explicit hq hmj hjn)
  have h45b : rootF ħ m j * rootF ħ m n = (ε * q⁻¹) • (rootF ħ m n * rootF ħ m j) := by
    rw [h45a, smul_smul, show ε * q⁻¹ * (ε * q) = (ε * ε) * (q⁻¹ * q) by ring, hε2,
      inv_mul_cancel₀ hq0, mul_one, one_smul]
  have h44 : rootF ħ m j * rootF ħ i n = ε • (rootF ħ i n * rootF ħ m j) :=
    sub_eq_zero.mp (prop4_4_f_explicit hq ⟨him, hmj, hjn⟩)
  have ht1 : (rootF ħ m n * rootF ħ m j) * rootF ħ i m =
      (ε * q) • (rootF ħ m j * (rootF ħ m n * rootF ħ i m)) := by
    rw [h45a, smul_mul_assoc, mul_assoc]
  have ht4 : (ε * q⁻¹) • (rootF ħ i m * (rootF ħ m j * rootF ħ m n)) =
      (q⁻¹ * q⁻¹) • (rootF ħ i m * rootF ħ m n * rootF ħ m j) := by
    rw [h45b, mul_smul_comm, smul_smul, show ε * q⁻¹ * (ε * q⁻¹) = (ε * ε) * (q⁻¹ * q⁻¹) by ring,
      hε2, one_mul, mul_assoc]
  calc rootF ħ m n * rootF ħ i j - ε • (rootF ħ i j * rootF ħ m n)
      = (rootF ħ m n * rootF ħ m j) * rootF ħ i m -
          q⁻¹ • ((rootF ħ m n * rootF ħ i m) * rootF ħ m j) -
          ε • (rootF ħ m j * (rootF ħ i m * rootF ħ m n)) +
          (ε * q⁻¹) • (rootF ħ i m * (rootF ħ m j * rootF ħ m n)) := by
        rw [h43a]
        simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        abel
    _ = (ε * q) • (rootF ħ m j * rootF ħ i n) - q⁻¹ • (rootF ħ i n * rootF ħ m j) := by
        rw [ht1, ht4, h43b]
        simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        rw [mul_inv_cancel₀ hq0, mul_one]; abel
    _ = (q - q⁻¹) • (rootF ħ i n * rootF ħ m j) := by
        rw [h44, smul_smul, show ε * q * ε = (ε * ε) * q by ring, hε2, one_mul, sub_smul]

/-- Proposition 4.7 (`\calC_{IV}`, `(\ref{e37b})`), lowering part:
`⟦F_{mn}, F_{ij}⟧ = (q_m - q_m⁻¹) F_{in} F_{mj}`. -/
theorem prop4_7_f {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    qSupercommAt ħ M N (-latticePosRoot m n) (-latticePosRoot i j)
      (rootF ħ m n) (rootF ħ i j) =
      (qParam ħ M m - (qParam ħ M m)⁻¹) • (rootF ħ i n * rootF ħ m j) := by
  rw [qSupercommAt_branchIV_f ħ h]; exact prop4_7_f_explicit hq h

end Papers.arxiv_2301_08574
