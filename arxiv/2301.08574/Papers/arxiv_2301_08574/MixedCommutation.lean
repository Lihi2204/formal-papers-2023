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
# Mixed Root-Vector Commutation Relations (Propositions 4.9–4.12)

This module formalizes the mixed commutation relations between raising and lowering Cartan–Weyl
root vectors `E_{ij}` and `F_{mn}` in `U_q(gl_{M|N})` from Section 4 of A. V. Razumov,
*"On Poincaré-Birkhoff-Witt basis of quantum general linear superalgebra"* (`arXiv:2301.08574v1`):
Propositions 4.9 (`\calC_{II}`), 4.10 (`\calC_I ∪ \calC_{III}`), 4.11 (`⟦E_{ij}, F_{ij}⟧`), and
4.12 (`\calC_{IV}`, with the sign erratum repair).

## Main declarations

- `cartanDiff`, `cartanDiff_succ`, `cartanDiff_add`, `rootVec_cartanDiff`, and conjugation lemmas
  `kGen_cartanDiff_mul_*`, `*_mul_kGen_cartanDiff` (plus negated variants).
- `prop4_9_ef`, `prop4_9_ef_explicit`, `prop4_9_fe`, `prop4_9_fe_explicit`: Proposition 4.9
  (`\calC_{II}` mixed commutation).
- `prop4_10_e310a`, `prop4_10_e310b`, `prop4_10_e310c`, `prop4_10_e310d` (with explicit versions):
  Proposition 4.10 (`\calC_I ∪ \calC_{III}` mixed commutation).
- `prop4_11`, `prop4_11_explicit`: Proposition 4.11 (`⟦E_{ij}, F_{ij}⟧`).
- `prop4_12_ef`, `prop4_12_fe` (with explicit versions): Proposition 4.12 (`\calC_{IV}` mixed
  commutation, repaired signs).

## Source correspondence

- `arXiv.tex`, Section 4 (lines 616–785).

## Formalization Notes

- In `arXiv.tex` lines 769–770 (`arXiv:2301.08574v1`, Proposition 4.12), the right-hand sides
  print `-(q_j - q_j⁻¹) q^{-d_m K_m + d_j K_j} F_{jn} E_{im}` and
  `+(q_j - q_j⁻¹) F_{im} E_{jn} q^{d_m K_m - d_j K_j}`; the intermediate line 781 together with
  `(\ref{kappaqi})` gives the opposite signs `+(q_j - q_j⁻¹) ...` and `-(q_j - q_j⁻¹) ...`,
  formalized in `prop4_12_ef` and `prop4_12_fe`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Cartan differences `d_i K_i - d_j K_j` and conjugation rules -/

/-- Cartan element `h_{ij} = d_i K_i - d_j K_j` in `k`. -/
noncomputable def cartanDiff (M N : ℕ) (i j : Fin (M + N)) : Cartan M N :=
  (dIdx M i : ℂ) • cartanUnit M N i - (dIdx M j : ℂ) • cartanUnit M N j

theorem cartanDiff_def (M N : ℕ) (i j : Fin (M + N)) :
    cartanDiff M N i j =
      (dIdx M i : ℂ) • cartanUnit M N i - (dIdx M j : ℂ) • cartanUnit M N j := rfl

/-- Adjacent Cartan difference coincides with `cartanCoroot`. -/
@[simp] theorem cartanDiff_succ (M N : ℕ) (i : Fin (M + N - 1)) :
    cartanDiff M N ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = cartanCoroot M N i := by
  rw [cartanDiff_def, cartanCoroot_def]

/-- Telescoping law `(d_i K_i - d_m K_m) + (d_m K_m - d_j K_j) = d_i K_i - d_j K_j`. -/
theorem cartanDiff_add (M N : ℕ) (i m j : Fin (M + N)) :
    cartanDiff M N i m + cartanDiff M N m j = cartanDiff M N i j := by
  simp only [cartanDiff_def]
  abel

/-- Pairing of a root `α_{ab} = Ξ_a - Ξ_b` with `cartanDiff M N i j`. -/
theorem rootVec_cartanDiff (M N : ℕ) (a b i j : Fin (M + N)) :
    rootVec M N a b (cartanDiff M N i j) =
      (if a = i then (dIdx M i : ℂ) else 0) - (if a = j then (dIdx M j : ℂ) else 0) -
        (if b = i then (dIdx M i : ℂ) else 0) + (if b = j then (dIdx M j : ℂ) else 0) := by
  rw [cartanDiff_def, rootVec_eq_sub, LinearMap.sub_apply, map_sub, map_sub, map_smul, map_smul,
    map_smul, map_smul, dualBasis_cartanUnit, dualBasis_cartanUnit, dualBasis_cartanUnit,
    dualBasis_cartanUnit]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  ring

theorem kGen_cartanDiff_mul_eGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) (k : Fin (M + N - 1)) :
    kGen ħ (cartanDiff M N i j) * eGen ħ k =
      qPow ħ (rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (eGen ħ k * kGen ħ (cartanDiff M N i j)) := by
  rw [kGen_mul_eGen, simpleRoot_def]

theorem eGen_mul_kGen_cartanDiff (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) (i j : Fin (M + N)) :
    eGen ħ k * kGen ħ (cartanDiff M N i j) =
      qPow ħ (-rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (kGen ħ (cartanDiff M N i j) * eGen ħ k) := by
  rw [eGen_mul_kGen, simpleRoot_def]

theorem kGen_neg_cartanDiff_mul_eGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) (k : Fin (M + N - 1)) :
    kGen ħ (-cartanDiff M N i j) * eGen ħ k =
      qPow ħ (-rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (eGen ħ k * kGen ħ (-cartanDiff M N i j)) := by
  rw [kGen_mul_eGen, simpleRoot_def, map_neg]

theorem eGen_mul_kGen_neg_cartanDiff (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) (i j : Fin (M + N)) :
    eGen ħ k * kGen ħ (-cartanDiff M N i j) =
      qPow ħ (rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (kGen ħ (-cartanDiff M N i j) * eGen ħ k) := by
  rw [eGen_mul_kGen, simpleRoot_def, map_neg, neg_neg]

theorem kGen_cartanDiff_mul_fGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) (k : Fin (M + N - 1)) :
    kGen ħ (cartanDiff M N i j) * fGen ħ k =
      qPow ħ (-rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (fGen ħ k * kGen ħ (cartanDiff M N i j)) := by
  rw [kGen_mul_fGen, simpleRoot_def]

theorem fGen_mul_kGen_cartanDiff (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) (i j : Fin (M + N)) :
    fGen ħ k * kGen ħ (cartanDiff M N i j) =
      qPow ħ (rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (kGen ħ (cartanDiff M N i j) * fGen ħ k) := by
  rw [fGen_mul_kGen, simpleRoot_def]

theorem kGen_neg_cartanDiff_mul_fGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) (k : Fin (M + N - 1)) :
    kGen ħ (-cartanDiff M N i j) * fGen ħ k =
      qPow ħ (rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (fGen ħ k * kGen ħ (-cartanDiff M N i j)) := by
  rw [kGen_mul_fGen, simpleRoot_def, map_neg, neg_neg]

theorem fGen_mul_kGen_neg_cartanDiff (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) (i j : Fin (M + N)) :
    fGen ħ k * kGen ħ (-cartanDiff M N i j) =
      qPow ħ (-rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (cartanDiff M N i j)) •
        (kGen ħ (-cartanDiff M N i j) * fGen ħ k) := by
  rw [fGen_mul_kGen, simpleRoot_def, map_neg]

theorem kGen_cartanDiff_mul_rootE (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) {a b : Fin (M + N)}
    (hab : a < b) :
    kGen ħ (cartanDiff M N i j) * rootE ħ a b =
      qPow ħ (rootVec M N a b (cartanDiff M N i j)) •
        (rootE ħ a b * kGen ħ (cartanDiff M N i j)) :=
  kGen_mul_rootE ħ (cartanDiff M N i j) hab

theorem rootE_mul_kGen_cartanDiff (ħ : ℂ) {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (i j : Fin (M + N)) :
    rootE ħ a b * kGen ħ (cartanDiff M N i j) =
      qPow ħ (-rootVec M N a b (cartanDiff M N i j)) •
        (kGen ħ (cartanDiff M N i j) * rootE ħ a b) :=
  rootE_mul_kGen ħ hab (cartanDiff M N i j)

theorem kGen_neg_cartanDiff_mul_rootE (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) {a b : Fin (M + N)}
    (hab : a < b) :
    kGen ħ (-cartanDiff M N i j) * rootE ħ a b =
      qPow ħ (-rootVec M N a b (cartanDiff M N i j)) •
        (rootE ħ a b * kGen ħ (-cartanDiff M N i j)) := by
  rw [kGen_mul_rootE ħ (-cartanDiff M N i j) hab, map_neg]

theorem rootE_mul_kGen_neg_cartanDiff (ħ : ℂ) {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (i j : Fin (M + N)) :
    rootE ħ a b * kGen ħ (-cartanDiff M N i j) =
      qPow ħ (rootVec M N a b (cartanDiff M N i j)) •
        (kGen ħ (-cartanDiff M N i j) * rootE ħ a b) := by
  rw [rootE_mul_kGen ħ hab (-cartanDiff M N i j), map_neg, neg_neg]

theorem kGen_cartanDiff_mul_rootF (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) {a b : Fin (M + N)}
    (hab : a < b) :
    kGen ħ (cartanDiff M N i j) * rootF ħ a b =
      qPow ħ (-rootVec M N a b (cartanDiff M N i j)) •
        (rootF ħ a b * kGen ħ (cartanDiff M N i j)) :=
  kGen_mul_rootF ħ (cartanDiff M N i j) hab

theorem rootF_mul_kGen_cartanDiff (ħ : ℂ) {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (i j : Fin (M + N)) :
    rootF ħ a b * kGen ħ (cartanDiff M N i j) =
      qPow ħ (rootVec M N a b (cartanDiff M N i j)) •
        (kGen ħ (cartanDiff M N i j) * rootF ħ a b) :=
  rootF_mul_kGen ħ hab (cartanDiff M N i j)

theorem kGen_neg_cartanDiff_mul_rootF (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) {a b : Fin (M + N)}
    (hab : a < b) :
    kGen ħ (-cartanDiff M N i j) * rootF ħ a b =
      qPow ħ (rootVec M N a b (cartanDiff M N i j)) •
        (rootF ħ a b * kGen ħ (-cartanDiff M N i j)) := by
  rw [kGen_mul_rootF ħ (-cartanDiff M N i j) hab, map_neg, neg_neg]

theorem rootF_mul_kGen_neg_cartanDiff (ħ : ℂ) {M N : ℕ} {a b : Fin (M + N)} (hab : a < b)
    (i j : Fin (M + N)) :
    rootF ħ a b * kGen ħ (-cartanDiff M N i j) =
      qPow ħ (-rootVec M N a b (cartanDiff M N i j)) •
        (kGen ħ (-cartanDiff M N i j) * rootF ħ a b) := by
  rw [rootF_mul_kGen ħ hab (-cartanDiff M N i j), map_neg]

/-! ### Private sign and parameter helpers -/

private lemma dIdx_mul_dIdx_sq (M : ℕ) {N : ℕ} (a b : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * ((dIdx M a * dIdx M b : ℤ) : ℂ) = 1 := by
  norm_cast
  calc (dIdx M a * dIdx M b) * (dIdx M a * dIdx M b)
      = (dIdx M a * dIdx M a) * (dIdx M b * dIdx M b) := by ring
    _ = 1 := by rw [dIdx_mul_self, dIdx_mul_self, mul_one]

private lemma dIdx_chain (M : ℕ) {N : ℕ} (a b c : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * ((dIdx M b * dIdx M c : ℤ) : ℂ) =
      ((dIdx M a * dIdx M c : ℤ) : ℂ) := by
  norm_cast
  calc (dIdx M a * dIdx M b) * (dIdx M b * dIdx M c)
      = dIdx M a * (dIdx M b * dIdx M b) * dIdx M c := by ring
    _ = dIdx M a * dIdx M c := by rw [dIdx_mul_self, mul_one]

private lemma dIdx_mul_qParam_sub_inv (ħ : ℂ) {M N : ℕ} (a b : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * (qParam ħ M a - (qParam ħ M a)⁻¹) =
      qParam ħ M b - (qParam ħ M b)⁻¹ := by
  rw [qParam_sub_inv, qParam_sub_inv, Int.cast_mul]
  have hsq : (dIdx M a : ℂ) * (dIdx M a : ℂ) = 1 := by
    exact_mod_cast dIdx_mul_self M a
  calc (dIdx M a : ℂ) * (dIdx M b : ℂ) * ((dIdx M a : ℂ) * (qPow ħ 1 - qPow ħ (-1)))
      = ((dIdx M a : ℂ) * (dIdx M a : ℂ)) * ((dIdx M b : ℂ) * (qPow ħ 1 - qPow ħ (-1))) := by ring
    _ = (dIdx M b : ℂ) * (qPow ħ 1 - qPow ħ (-1)) := by rw [hsq, one_mul]

private lemma qParam_sub_inv_mul_inv {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (a b : Fin (M + N)) :
    (qParam ħ M a - (qParam ħ M a)⁻¹) * (qParam ħ M b - (qParam ħ M b)⁻¹)⁻¹ =
      ((dIdx M a * dIdx M b : ℤ) : ℂ) := by
  have hb : qParam ħ M b - (qParam ħ M b)⁻¹ ≠ 0 := qParam_sub_inv_ne_zero hq M b
  rw [← dIdx_mul_qParam_sub_inv ħ b a, mul_assoc, mul_inv_cancel₀ hb, mul_one, mul_comm]

private lemma dIdx_mul_qParam_sub_inv_inv {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (a b : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * (qParam ħ M b - (qParam ħ M b)⁻¹)⁻¹ =
      (qParam ħ M a - (qParam ħ M a)⁻¹)⁻¹ := by
  have ha : qParam ħ M a - (qParam ħ M a)⁻¹ ≠ 0 := qParam_sub_inv_ne_zero hq M a
  have hb : qParam ħ M b - (qParam ħ M b)⁻¹ ≠ 0 := qParam_sub_inv_ne_zero hq M b
  apply mul_right_cancel₀ ha
  rw [inv_mul_cancel₀ ha, mul_assoc, mul_comm (qParam ħ M b - (qParam ħ M b)⁻¹)⁻¹,
    ← mul_assoc, dIdx_mul_qParam_sub_inv ħ a b, mul_inv_cancel₀ hb]

private lemma rootVec_cartanDiff_left {M N : ℕ} {a b j : Fin (M + N)}
    (hab : a < b) (hbj : b < j) :
    rootVec M N a b (cartanDiff M N b j) = -(dIdx M b : ℂ) := by
  rw [rootVec_cartanDiff]
  simp [hab.ne, (hab.trans hbj).ne, hbj.ne]

private lemma rootVec_cartanDiff_right {M N : ℕ} {i a b : Fin (M + N)}
    (hia : i < a) (hab : a < b) :
    rootVec M N a b (cartanDiff M N i a) = -(dIdx M a : ℂ) := by
  rw [rootVec_cartanDiff]
  simp [hia.ne', (hia.trans hab).ne', hab.ne']

private lemma koszulSign_self_posRoot {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    ((Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (latticePosRoot i j)) : ℤ) : ℂ) = ((dIdx M i * dIdx M j : ℤ) : ℂ) := by
  rw [rootParity_latticePosRoot_all M N hij, Superalgebra.koszulSign_def, dIdx_mul_dIdx,
    Superalgebra.koszulSign_def]
  have hsq : (parityIdx M i + parityIdx M j) * (parityIdx M i + parityIdx M j) =
      1 * (parityIdx M i + parityIdx M j) := by
    rcases Superalgebra.eq_zero_or_eq_one (parityIdx M i + parityIdx M j) with hp | hp <;>
      simp [hp]
  rw [hsq]

private lemma eGen_fGen_explicit (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1)) :
    eGen ħ k * fGen ħ k -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) • (fGen ħ k * eGen ħ k) =
      (qParam ħ M (⟨k.val, by omega⟩ : Fin (M + N)) -
        (qParam ħ M (⟨k.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
        (kGen ħ (cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) -
          kGen ħ (-cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)) := by
  have h := qSupercomm_eGen_fGen ħ k k
  simp only [↓reduceIte, ← latticePosRoot_succ k, ← cartanDiff_succ] at h
  have hlt : (⟨k.val, by omega⟩ : Fin (M + N)) < ⟨k.val + 1, by omega⟩ := by simp [Fin.lt_def]
  rw [qSupercommAt_mixed_pos_neg ħ hlt hlt, koszulSign_self_posRoot hlt] at h
  exact h

private lemma quad_cartan_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {a b K Ki : A} {p q c : ℂ} (hab : a * b = b * a)
    (hK : a * K = p • (K * a)) (hKi : Ki * b = q • (b * Ki)) :
    a * (c • (K - Ki)) * b - p • ((c • (K - Ki)) * a * b) -
      q • (b * a * (c • (K - Ki))) + (p * q) • (b * (c • (K - Ki)) * a) = 0 := by
  have hpos : a * K * b - p • (K * a * b) - q • (b * a * K) + (p * q) • (b * K * a) = 0 := by
    rw [hK, mul_assoc b a K, hK]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm q p]
    abel
  have hneg : a * Ki * b - p • (Ki * a * b) - q • (b * a * Ki) + (p * q) • (b * Ki * a) = 0 := by
    rw [mul_assoc a Ki b, hKi, mul_smul_comm, ← mul_assoc a b Ki, hab,
      mul_assoc Ki a b, hab, ← mul_assoc Ki b a, hKi]
    simp only [smul_mul_assoc, smul_smul, mul_assoc]
    abel
  have hcomb :
      a * (c • (K - Ki)) * b - p • ((c • (K - Ki)) * a * b) -
        q • (b * a * (c • (K - Ki))) + (p * q) • (b * (c • (K - Ki)) * a) =
      c • ((a * K * b - p • (K * a * b) - q • (b * a * K) + (p * q) • (b * K * a)) -
          (a * Ki * b - p • (Ki * a * b) - q • (b * a * Ki) + (p * q) • (b * Ki * a))) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
    simp only [mul_comm c]
    abel
  rw [hcomb, hpos, hneg, sub_self, smul_zero]

private lemma comm_step_l {A : Type*} [Ring A] [Algebra ℂ A] {a y f : A} {c s : ℂ}
    (ha : a * f = f * a) (hy : y * f = s • (f * y)) :
    (a * y - c • (y * a)) * f - s • (f * (a * y - c • (y * a))) = 0 := by
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  rw [hy, ha, ← mul_assoc y f a, hy, ← mul_assoc f a y, ← ha]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c s, mul_assoc]
  abel

private lemma comm_step_r {A : Type*} [Ring A] [Algebra ℂ A] {a y f : A} {c s : ℂ}
    (ha : a * f = f * a) (hy : y * f = s • (f * y)) :
    (y * a - c • (a * y)) * f - s • (f * (y * a - c • (a * y))) = 0 := by
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  rw [ha, ← mul_assoc y f a, hy, ← mul_assoc f a y, ← ha]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c s, mul_assoc]
  abel

private lemma comm_step_fe_l {A : Type*} [Ring A] [Algebra ℂ A] {a y e : A} {c s : ℂ}
    (ha : e * a = a * e) (hy : e * y = s • (y * e)) :
    e * (y * a - c • (a * y)) - s • ((y * a - c • (a * y)) * e) = 0 := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  rw [← mul_assoc e y a, hy, smul_mul_assoc, mul_assoc y e a, ha,
    ← mul_assoc e a y, ha, mul_assoc a e y, hy]
  simp only [mul_smul_comm, smul_smul, mul_comm c s]
  abel

private lemma comm_step_fe_r {A : Type*} [Ring A] [Algebra ℂ A] {a y e : A} {c s : ℂ}
    (ha : e * a = a * e) (hy : e * y = s • (y * e)) :
    e * (a * y - c • (y * a)) - s • ((a * y - c • (y * a)) * e) = 0 := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  rw [← mul_assoc e a y, ha, mul_assoc a e y, hy,
    ← mul_assoc e y a, hy, smul_mul_assoc, mul_assoc y e a, ha]
  simp only [mul_smul_comm, smul_smul, mul_comm c s]
  abel

/-! ### Proposition 4.9 (`\calC_{II}` mixed commutation) -/

private lemma prop4_9_ef_base (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk0 : 0 < k.val) (hk2 : k.val + 2 < M + N) :
    rootE ħ ⟨k.val - 1, by omega⟩ ⟨k.val + 2, hk2⟩ * fGen ħ k -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (fGen ħ k * rootE ħ ⟨k.val - 1, by omega⟩ ⟨k.val + 2, hk2⟩) = 0 := by
  let km : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  let kp : Fin (M + N - 1) := ⟨k.val + 1, by omega⟩
  let i0 : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let i1 : Fin (M + N) := ⟨k.val, by omega⟩
  let i2 : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let i3 : Fin (M + N) := ⟨k.val + 2, hk2⟩
  have h01 : i0 < i1 := by simp [Fin.lt_def, i0, i1]; omega
  have h12 : i1 < i2 := by simp [Fin.lt_def, i1, i2]
  have h23 : i2 < i3 := by simp [Fin.lt_def, i2, i3]
  have hE1 : rootE ħ i0 i2 = eGen ħ km * eGen ħ k - qParam ħ M i1 • (eGen ħ k * eGen ħ km) := by
    have hsucc : rootE ħ i0 i1 = eGen ħ km := by
      have heq : (⟨km.val + 1, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [km, i1]; omega)
      simpa [i0, km, heq] using rootE_succ ħ km
    simpa [i2, hsucc, show (⟨i1.val, by omega⟩ : Fin (M + N - 1)) = k from Fin.ext rfl] using
      rootE_step_explicit ħ h01 (by dsimp [i1]; omega : i1.val + 1 < M + N)
  have hE2 : rootE ħ i0 i3 =
      rootE ħ i0 i2 * eGen ħ kp - qParam ħ M i2 • (eGen ħ kp * rootE ħ i0 i2) := by
    simpa [i3, show (⟨i2.val, by omega⟩ : Fin (M + N - 1)) = kp from Fin.ext rfl] using
      rootE_step_explicit ħ (h01.trans h12) (by dsimp [i2]; omega : i2.val + 1 < M + N)
  have hcmf : eGen ħ km * fGen ħ k = fGen ħ k * eGen ħ km :=
    eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [km] at this; omega
  have hcpf : eGen ħ kp * fGen ħ k = fGen ħ k * eGen ħ kp :=
    eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [kp] at this; omega
  have hcmp : eGen ħ km * eGen ħ kp = eGen ħ kp * eGen ħ km :=
    eGen_comm_of_abs_gt_one ħ (by dsimp [km, kp]; omega)
  let s : ℂ := ((dIdx M i1 * dIdx M i2 : ℤ) : ℂ)
  let w : UqGlMN ħ M N := eGen ħ k * fGen ħ k - s • (fGen ħ k * eGen ħ k)
  have hexp : rootE ħ i0 i3 * fGen ħ k - s • (fGen ħ k * rootE ħ i0 i3) =
      eGen ħ km * w * eGen ħ kp - qParam ħ M i1 • (w * eGen ħ km * eGen ħ kp) -
        qParam ħ M i2 • (eGen ħ kp * eGen ħ km * w) +
        (qParam ħ M i1 * qParam ħ M i2) • (eGen ħ kp * w * eGen ħ km) := by
    have hc1 : ∀ x, eGen ħ km * (fGen ħ k * x) = fGen ħ k * (eGen ħ km * x) := fun x ↦ by
      rw [← mul_assoc, hcmf, mul_assoc]
    have hc2 : ∀ x, eGen ħ kp * (fGen ħ k * x) = fGen ħ k * (eGen ħ kp * x) := fun x ↦ by
      rw [← mul_assoc, hcpf, mul_assoc]
    rw [hE2, hE1]
    simp only [w, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc,
      hcmf, hcpf, hc1, hc2, mul_comm (qParam ħ M i2) (qParam ħ M i1),
      mul_comm s (qParam ħ M i1), mul_comm s (qParam ħ M i2),
      mul_comm s (qParam ħ M i1 * qParam ħ M i2)]
    abel
  have hrm : rootVec M N ⟨km.val, by omega⟩ ⟨km.val + 1, by omega⟩ (cartanDiff M N i1 i2) =
      -(dIdx M i1 : ℂ) := by
    have heq : (⟨km.val + 1, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [km, i1]; omega)
    simpa only [heq] using rootVec_cartanDiff_left h01 h12
  have hrp : rootVec M N ⟨kp.val, by omega⟩ ⟨kp.val + 1, by omega⟩ (cartanDiff M N i1 i2) =
      -(dIdx M i2 : ℂ) := rootVec_cartanDiff_right h12 h23
  have hK : eGen ħ km * kGen ħ (cartanDiff M N i1 i2) =
      qParam ħ M i1 • (kGen ħ (cartanDiff M N i1 i2) * eGen ħ km) := by
    rw [eGen_mul_kGen_cartanDiff, hrm, neg_neg, qParam_def]
  have hKi : kGen ħ (-cartanDiff M N i1 i2) * eGen ħ kp =
      qParam ħ M i2 • (eGen ħ kp * kGen ħ (-cartanDiff M N i1 i2)) := by
    rw [kGen_neg_cartanDiff_mul_eGen, hrp, neg_neg, qParam_def]
  rw [hexp, show w = (qParam ħ M i1 - (qParam ħ M i1)⁻¹)⁻¹ •
      (kGen ħ (cartanDiff M N i1 i2) - kGen ħ (-cartanDiff M N i1 i2)) from eGen_fGen_explicit ħ k]
  exact quad_cartan_zero hcmp hK hKi

private lemma prop4_9_fe_base (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (hk0 : 0 < k.val) (hk2 : k.val + 2 < M + N) :
    eGen ħ k * rootF ħ ⟨k.val - 1, by omega⟩ ⟨k.val + 2, hk2⟩ -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ ⟨k.val - 1, by omega⟩ ⟨k.val + 2, hk2⟩ * eGen ħ k) = 0 := by
  let km : Fin (M + N - 1) := ⟨k.val - 1, by omega⟩
  let kp : Fin (M + N - 1) := ⟨k.val + 1, by omega⟩
  let i0 : Fin (M + N) := ⟨k.val - 1, by omega⟩
  let i1 : Fin (M + N) := ⟨k.val, by omega⟩
  let i2 : Fin (M + N) := ⟨k.val + 1, by omega⟩
  let i3 : Fin (M + N) := ⟨k.val + 2, hk2⟩
  have h01 : i0 < i1 := by simp [Fin.lt_def, i0, i1]; omega
  have h12 : i1 < i2 := by simp [Fin.lt_def, i1, i2]
  have h23 : i2 < i3 := by simp [Fin.lt_def, i2, i3]
  have hF1 : rootF ħ i0 i2 =
      fGen ħ k * fGen ħ km - (qParam ħ M i1)⁻¹ • (fGen ħ km * fGen ħ k) := by
    have hsucc : rootF ħ i0 i1 = fGen ħ km := by
      have heq : (⟨km.val + 1, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [km, i1]; omega)
      simpa [i0, km, heq] using rootF_succ ħ km
    simpa [i2, hsucc, show (⟨i1.val, by omega⟩ : Fin (M + N - 1)) = k from Fin.ext rfl] using
      rootF_step_explicit ħ h01 (by dsimp [i1]; omega : i1.val + 1 < M + N)
  have hF2 : rootF ħ i0 i3 =
      fGen ħ kp * rootF ħ i0 i2 - (qParam ħ M i2)⁻¹ • (rootF ħ i0 i2 * fGen ħ kp) := by
    simpa [i3, show (⟨i2.val, by omega⟩ : Fin (M + N - 1)) = kp from Fin.ext rfl] using
      rootF_step_explicit ħ (h01.trans h12) (by dsimp [i2]; omega : i2.val + 1 < M + N)
  have hcmf : eGen ħ k * fGen ħ km = fGen ħ km * eGen ħ k :=
    eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [km] at this; omega
  have hcpf : eGen ħ k * fGen ħ kp = fGen ħ kp * eGen ħ k :=
    eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [kp] at this; omega
  have hcmp : fGen ħ kp * fGen ħ km = fGen ħ km * fGen ħ kp :=
    fGen_comm_of_abs_gt_one ħ (by dsimp [km, kp]; omega)
  let s : ℂ := ((dIdx M i1 * dIdx M i2 : ℤ) : ℂ)
  let w : UqGlMN ħ M N := eGen ħ k * fGen ħ k - s • (fGen ħ k * eGen ħ k)
  have hexp : eGen ħ k * rootF ħ i0 i3 - s • (rootF ħ i0 i3 * eGen ħ k) =
      fGen ħ kp * w * fGen ħ km - (qParam ħ M i2)⁻¹ • (w * fGen ħ kp * fGen ħ km) -
        (qParam ħ M i1)⁻¹ • (fGen ħ km * fGen ħ kp * w) +
        ((qParam ħ M i2)⁻¹ * (qParam ħ M i1)⁻¹) • (fGen ħ km * w * fGen ħ kp) := by
    have hc1 : ∀ x, fGen ħ km * (eGen ħ k * x) = eGen ħ k * (fGen ħ km * x) := fun x ↦ by
      rw [← mul_assoc, ← hcmf, mul_assoc]
    have hc2 : ∀ x, fGen ħ kp * (eGen ħ k * x) = eGen ħ k * (fGen ħ kp * x) := fun x ↦ by
      rw [← mul_assoc, ← hcpf, mul_assoc]
    have hc3 : ∀ x, fGen ħ kp * (fGen ħ km * x) = fGen ħ km * (fGen ħ kp * x) := fun x ↦ by
      rw [← mul_assoc, hcmp, mul_assoc]
    rw [hF2, hF1]
    simp only [w, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc,
      ← hcmf, ← hcpf, hcmp, hc1, hc2, hc3, mul_comm s (qParam ħ M i1)⁻¹,
      mul_comm s (qParam ħ M i2)⁻¹, mul_comm s ((qParam ħ M i2)⁻¹ * (qParam ħ M i1)⁻¹)]
    abel
  have hrm : rootVec M N ⟨km.val, by omega⟩ ⟨km.val + 1, by omega⟩ (cartanDiff M N i1 i2) =
      -(dIdx M i1 : ℂ) := by
    have heq : (⟨km.val + 1, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [km, i1]; omega)
    simpa only [heq] using rootVec_cartanDiff_left h01 h12
  have hrp : rootVec M N ⟨kp.val, by omega⟩ ⟨kp.val + 1, by omega⟩ (cartanDiff M N i1 i2) =
      -(dIdx M i2 : ℂ) := rootVec_cartanDiff_right h12 h23
  have hK : fGen ħ kp * kGen ħ (cartanDiff M N i1 i2) =
      (qParam ħ M i2)⁻¹ • (kGen ħ (cartanDiff M N i1 i2) * fGen ħ kp) := by
    rw [fGen_mul_kGen_cartanDiff, hrp, qParam_inv]
  have hKi : kGen ħ (-cartanDiff M N i1 i2) * fGen ħ km =
      (qParam ħ M i1)⁻¹ • (fGen ħ km * kGen ħ (-cartanDiff M N i1 i2)) := by
    rw [kGen_neg_cartanDiff_mul_fGen, hrm, qParam_inv]
  rw [hexp, show w = (qParam ħ M i1 - (qParam ħ M i1)⁻¹)⁻¹ •
      (kGen ħ (cartanDiff M N i1 i2) - kGen ħ (-cartanDiff M N i1 i2)) from eGen_fGen_explicit ħ k]
  exact quad_cartan_zero hcmp hK hKi

private lemma prop4_9_ef_simple (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} {k : Fin (M + N - 1)}
    (hik : i.val < k.val) (hkj : k.val + 1 < j.val) :
    rootE ħ i j * fGen ħ k -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (fGen ħ k * rootE ħ i j) = 0 := by
  let s : ℂ := ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
    dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ)
  have hleft : ∀ d : ℕ, ∀ i : Fin (M + N), i.val < k.val → (k.val - 1) - i.val = d →
      rootE ħ i ⟨k.val + 2, by omega⟩ * fGen ħ k -
        s • (fGen ħ k * rootE ħ i ⟨k.val + 2, by omega⟩) = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hik' hd
      have hiEq : i = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hiEq]; exact prop4_9_ef_base ħ k (by omega) (by omega)
    | succ d ih =>
      intro i hik' hd
      let i' : Fin (M + N - 1) := ⟨i.val, by omega⟩
      let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
      have hih := sub_eq_zero.mp (ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega))
      rw [rootE_left_step ħ (i := i') (j := ⟨k.val + 2, by omega⟩) (by dsimp [i']; omega)]
      exact comm_step_l
        (eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega)
        hih
  have hright : ∀ d : ℕ, ∀ j : Fin (M + N), k.val + 1 < j.val → j.val - (k.val + 2) = d →
      rootE ħ i j * fGen ħ k - s • (fGen ħ k * rootE ħ i j) = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hkj' hd
      have hjEq : j = ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjEq]; exact hleft ((k.val - 1) - i.val) i hik rfl
    | succ d ih =>
      intro j hkj' hd
      let j0 : Fin (M + N) := ⟨j.val - 1, by omega⟩
      have hih := sub_eq_zero.mp (ih j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega))
      have hj01 : j0.val + 1 < M + N := by dsimp [j0]; omega
      have hstep : rootE ħ i j = rootE ħ i j0 * eGen ħ ⟨j0.val, by omega⟩ -
          qParam ħ M j0 • (eGen ħ ⟨j0.val, by omega⟩ * rootE ħ i j0) := by
        simpa only [show (⟨j0.val + 1, hj01⟩ : Fin (M + N)) = j from
          Fin.ext (by dsimp [j0]; omega)] using
            rootE_step_explicit ħ (by simp [Fin.lt_def, j0]; omega : i < j0) hj01
      rw [hstep]
      exact comm_step_r
        (eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega)
        hih
  exact hright (j.val - (k.val + 2)) j hkj rfl

private lemma prop4_9_fe_simple (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} {k : Fin (M + N - 1)}
    (hik : i.val < k.val) (hkj : k.val + 1 < j.val) :
    eGen ħ k * rootF ħ i j -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ i j * eGen ħ k) = 0 := by
  let s : ℂ := ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
    dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ)
  have hleft : ∀ d : ℕ, ∀ i : Fin (M + N), i.val < k.val → (k.val - 1) - i.val = d →
      eGen ħ k * rootF ħ i ⟨k.val + 2, by omega⟩ -
        s • (rootF ħ i ⟨k.val + 2, by omega⟩ * eGen ħ k) = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hik' hd
      have hiEq : i = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hiEq]; exact prop4_9_fe_base ħ k (by omega) (by omega)
    | succ d ih =>
      intro i hik' hd
      let i' : Fin (M + N - 1) := ⟨i.val, by omega⟩
      let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
      have hih := sub_eq_zero.mp (ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega))
      rw [rootF_left_step ħ (i := i') (j := ⟨k.val + 2, by omega⟩) (by dsimp [i']; omega)]
      exact comm_step_fe_l
        (eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega)
        hih
  have hright : ∀ d : ℕ, ∀ j : Fin (M + N), k.val + 1 < j.val → j.val - (k.val + 2) = d →
      eGen ħ k * rootF ħ i j - s • (rootF ħ i j * eGen ħ k) = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hkj' hd
      have hjEq : j = ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjEq]; exact hleft ((k.val - 1) - i.val) i hik rfl
    | succ d ih =>
      intro j hkj' hd
      let j0 : Fin (M + N) := ⟨j.val - 1, by omega⟩
      have hih := sub_eq_zero.mp (ih j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega))
      have hj01 : j0.val + 1 < M + N := by dsimp [j0]; omega
      have hstep : rootF ħ i j = fGen ħ ⟨j0.val, by omega⟩ * rootF ħ i j0 -
          (qParam ħ M j0)⁻¹ • (rootF ħ i j0 * fGen ħ ⟨j0.val, by omega⟩) := by
        simpa only [show (⟨j0.val + 1, hj01⟩ : Fin (M + N)) = j from
          Fin.ext (by dsimp [j0]; omega)] using
            rootF_step_explicit ħ (by simp [Fin.lt_def, j0]; omega : i < j0) hj01
      rw [hstep]
      exact comm_step_fe_r
        (eGen_fGen_comm_of_ne ħ fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega)
        hih
  exact hright (j.val - (k.val + 2)) j hkj rfl

/-- Proposition 4.9 (`(\ref{e39a})`), explicit form:
`E_{ij} F_{mn} - (-1)^{[m]+[n]} F_{mn} E_{ij} = 0` on `\calC_{II}`. -/
theorem prop4_9_ef_explicit (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    rootE ħ i j * rootF ħ m n - ((dIdx M m * dIdx M n : ℤ) : ℂ) • (rootF ħ m n * rootE ħ i j) =
      0 := by
  have hmain : ∀ a b : Fin (M + N), a < b → i < a → b < j →
      rootE ħ i j * rootF ħ a b - ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootF ħ a b * rootE ħ i j) =
        0 := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ i < u → v < j →
      rootE ħ i j * rootF ħ u v - ((dIdx M u * dIdx M v : ℤ) : ℂ) • (rootF ħ u v * rootE ħ i j) =
        0) (fun k hik hkj ↦ ?_) (fun u v huv hv ih hiu hvj ↦ ?_) hab
    · rw [rootF_succ ħ k]; exact prop4_9_ef_simple ħ hik hkj
    · have hih := sub_eq_zero.mp (ih hiu (lt_trans (by simp [Fin.lt_def]) hvj))
      have hf : rootE ħ i j * fGen ħ ⟨v.val, by omega⟩ =
          ((dIdx M v * dIdx M (⟨v.val + 1, hv⟩ : Fin (M + N)) : ℤ) : ℂ) •
            (fGen ħ ⟨v.val, by omega⟩ * rootE ħ i j) := by
        simpa only [Fin.eta] using sub_eq_zero.mp
          (prop4_9_ef_simple ħ (k := ⟨v.val, by omega⟩) (hiu.trans huv) hvj)
      rw [rootF_step_explicit ħ huv hv]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [← mul_assoc (rootE ħ i j) (fGen ħ _), hf, smul_mul_assoc, mul_assoc, hih,
        mul_smul_comm, smul_smul, ← mul_assoc (rootE ħ i j) (rootF ħ u v), hih, smul_mul_assoc,
        mul_assoc, hf, mul_smul_comm, smul_smul, smul_smul, smul_smul,
        mul_comm ((dIdx M v * dIdx M ⟨v.val + 1, hv⟩ : ℤ) : ℂ), dIdx_chain M u v ⟨v.val + 1, hv⟩,
        mul_assoc (qParam ħ M v)⁻¹, dIdx_chain M u v ⟨v.val + 1, hv⟩, mul_comm (qParam ħ M v)⁻¹]
      simp only [mul_assoc]
      abel
  exact hmain m n h.2.1 h.1 h.2.2

/-- Proposition 4.9 (`(\ref{e39a})`): `⟦E_{ij}, F_{mn}⟧ = 0` on `\calC_{II}`. -/
theorem prop4_9_ef (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m n)
      (rootE ħ i j) (rootF ħ m n) = 0 := by
  rw [qSupercommAt_mixed_pos_neg ħ (h.1.trans (h.2.1.trans h.2.2)) h.2.1, koszul_branchII h,
    ← dIdx_mul_dIdx]
  exact prop4_9_ef_explicit ħ h

/-- Proposition 4.9 (`(\ref{e39b})`), explicit form:
`E_{mn} F_{ij} - (-1)^{[m]+[n]} F_{ij} E_{mn} = 0` on `\calC_{II}`. -/
theorem prop4_9_fe_explicit (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    rootE ħ m n * rootF ħ i j - ((dIdx M m * dIdx M n : ℤ) : ℂ) • (rootF ħ i j * rootE ħ m n) =
      0 := by
  have hmain : ∀ a b : Fin (M + N), a < b → i < a → b < j →
      rootE ħ a b * rootF ħ i j - ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootF ħ i j * rootE ħ a b) =
        0 := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ i < u → v < j →
      rootE ħ u v * rootF ħ i j - ((dIdx M u * dIdx M v : ℤ) : ℂ) • (rootF ħ i j * rootE ħ u v) =
        0) (fun k hik hkj ↦ ?_) (fun u v huv hv ih hiu hvj ↦ ?_) hab
    · rw [rootE_succ ħ k]; exact prop4_9_fe_simple ħ hik hkj
    · have hih := sub_eq_zero.mp (ih hiu (lt_trans (by simp [Fin.lt_def]) hvj))
      have he : eGen ħ ⟨v.val, by omega⟩ * rootF ħ i j =
          ((dIdx M v * dIdx M (⟨v.val + 1, hv⟩ : Fin (M + N)) : ℤ) : ℂ) •
            (rootF ħ i j * eGen ħ ⟨v.val, by omega⟩) := by
        simpa only [Fin.eta] using sub_eq_zero.mp
          (prop4_9_fe_simple ħ (k := ⟨v.val, by omega⟩) (hiu.trans huv) hvj)
      rw [rootE_step_explicit ħ huv hv]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [mul_assoc (rootE ħ u v), he, mul_smul_comm, ← mul_assoc, hih, smul_mul_assoc,
        smul_smul, mul_assoc (eGen ħ _), hih, mul_smul_comm, ← mul_assoc, he, smul_mul_assoc,
        smul_smul, smul_smul, smul_smul,
        mul_comm ((dIdx M v * dIdx M ⟨v.val + 1, hv⟩ : ℤ) : ℂ), dIdx_chain M u v ⟨v.val + 1, hv⟩,
        mul_assoc (qParam ħ M v), mul_comm ((dIdx M u * dIdx M v : ℤ) : ℂ),
        mul_comm ((dIdx M v * dIdx M ⟨v.val + 1, hv⟩ : ℤ) : ℂ), dIdx_chain M u v ⟨v.val + 1, hv⟩,
        mul_comm (qParam ħ M v)]
      simp only [mul_assoc]
      abel
  exact hmain m n h.2.1 h.1 h.2.2

/-- Proposition 4.9 (`(\ref{e39b})`): `⟦E_{mn}, F_{ij}⟧ = 0` on `\calC_{II}`. -/
theorem prop4_9_fe (ħ : ℂ) {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchII i j m n) :
    qSupercommAt ħ M N (latticePosRoot m n) (-latticePosRoot i j)
      (rootE ħ m n) (rootF ħ i j) = 0 := by
  rw [qSupercommAt_mixed_pos_neg ħ h.2.1 (h.1.trans (h.2.1.trans h.2.2)),
    Superalgebra.koszulSign_comm, koszul_branchII h, ← dIdx_mul_dIdx]
  exact prop4_9_fe_explicit ħ h

/-! ### Proposition 4.10 (`\calC_I ∪ \calC_{III}` mixed commutation) -/

private lemma base_left_cancel {A : Type*} [Ring A] [Algebra ℂ A] {x K Ki : A} {c r : ℂ}
    (hK : x * K = r • (K * x)) (hKi : x * Ki = r⁻¹ • (Ki * x)) :
    x * (c • (K - Ki)) - r • ((c • (K - Ki)) * x) = (c * (r - r⁻¹)) • (Ki * x) := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hK, hKi, smul_sub, smul_smul]
  rw [sub_smul, mul_comm r c]
  abel

private lemma base_right_cancel {A : Type*} [Ring A] [Algebra ℂ A] {x K Ki : A} {c r : ℂ}
    (hK : K * x = r⁻¹ • (x * K)) (hKi : Ki * x = r • (x * Ki)) :
    (c • (K - Ki)) * x - r • (x * (c • (K - Ki))) = (c * (r⁻¹ - r)) • (x * K) := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hK, hKi, smul_sub, smul_smul]
  rw [sub_smul, mul_comm r c]
  abel

private lemma comm_fac_r_left {A : Type*} [Ring A] [Algebra ℂ A] {a b x : A} {s1 s2 r : ℂ}
    (hx : a * x = s2 • (x * a)) :
    a * (x * b - r • (b * x)) - (s1 * s2) • ((x * b - r • (b * x)) * a) =
      s2 • (x * (a * b - s1 • (b * a))) - r • ((a * b - s1 • (b * a)) * x) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
  rw [← mul_assoc a x b, hx, smul_mul_assoc, mul_assoc x a b, mul_smul_comm, smul_smul,
    show s2 * s1 = s1 * s2 by ring, show (r * s1) * s2 = s1 * (s2 * r) by ring]
  abel

private lemma comm_fac_r_right {A : Type*} [Ring A] [Algebra ℂ A] {a b x : A} {s1 s2 r : ℂ}
    (hx : a * x = s2 • (x * a)) :
    a * (b * x - r • (x * b)) - (s1 * s2) • ((b * x - r • (x * b)) * a) =
      (a * b - s1 • (b * a)) * x - (r * s2) • (x * (a * b - s1 • (b * a))) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
  rw [← mul_assoc a x b, hx, smul_mul_assoc, smul_smul, mul_assoc x a b, mul_smul_comm,
    smul_smul, show r * (s2 * s1) = s1 * (s2 * r) by ring]
  abel

private lemma comm_fac_l_left {A : Type*} [Ring A] [Algebra ℂ A] {a b x : A} {s1 s2 r : ℂ}
    (hx : x * b = s2 • (b * x)) :
    (x * a - r • (a * x)) * b - (s1 * s2) • (b * (x * a - r • (a * x))) =
      x * (a * b - s1 • (b * a)) - (r * s2) • ((a * b - s1 • (b * a)) * x) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
  rw [hx, mul_smul_comm, smul_smul, ← mul_assoc x b a, hx, smul_mul_assoc, smul_smul,
    mul_assoc b x a, show r * (s2 * s1) = s1 * (s2 * r) by ring]
  abel

private lemma comm_fac_l_right {A : Type*} [Ring A] [Algebra ℂ A] {a b x : A} {s1 s2 r : ℂ}
    (hx : x * b = s2 • (b * x)) :
    (a * x - r • (x * a)) * b - (s1 * s2) • (b * (a * x - r • (x * a))) =
      s2 • ((a * b - s1 • (b * a)) * x) - r • (x * (a * b - s1 • (b * a))) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
  rw [hx, mul_smul_comm, ← mul_assoc x b a, hx, smul_mul_assoc, smul_smul, mul_assoc b x a,
    show s2 * s1 = s1 * s2 by ring, show (r * s1) * s2 = s1 * (s2 * r) by ring]
  abel

private lemma prop4_10_e310a_base {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (k : Fin (M + N - 1)) {n : Fin (M + N)} (hkn : k.val + 1 < n.val) :
    eGen ħ k * rootF ħ ⟨k.val, by omega⟩ n -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ ⟨k.val, by omega⟩ n * eGen ħ k) =
      -((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (kGen ħ (-cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) *
          rootF ħ ⟨k.val + 1, by omega⟩ n) := by
  let i : Fin (M + N) := ⟨k.val, by omega⟩
  let i1 : Fin (M + N) := ⟨k.val + 1, by omega⟩
  have hi1n : i1 < n := by simp [Fin.lt_def, i1, hkn]
  have hii1 : i < i1 := by simp [Fin.lt_def, i, i1]
  have hcomm : eGen ħ k * rootF ħ i1 n = (1 : ℂ) • (rootF ħ i1 n * eGen ħ k) := by
    rw [one_smul]; exact rootF_comm_eGen_of_outside ħ hi1n (Or.inl (by dsimp [i1]; omega))
  have hfac := comm_fac_r_left (b := fGen ħ k) (s1 := ((dIdx M i * dIdx M i1 : ℤ) : ℂ))
    (r := (qParam ħ M i1)⁻¹) hcomm
  rw [mul_one, one_smul, ← rootF_left_step ħ (i := k) hkn] at hfac
  have hK : rootF ħ i1 n * kGen ħ (cartanDiff M N i i1) =
      (qParam ħ M i1)⁻¹ • (kGen ħ (cartanDiff M N i i1) * rootF ħ i1 n) := by
    rw [rootF_mul_kGen_cartanDiff ħ hi1n, rootVec_cartanDiff_right hii1 hi1n, qParam_inv]
  have hKi : rootF ħ i1 n * kGen ħ (-cartanDiff M N i i1) =
      ((qParam ħ M i1)⁻¹)⁻¹ • (kGen ħ (-cartanDiff M N i i1) * rootF ħ i1 n) := by
    rw [rootF_mul_kGen_neg_cartanDiff ħ hi1n, rootVec_cartanDiff_right hii1 hi1n, neg_neg,
      qParam_def, inv_inv]
  rw [hfac, eGen_fGen_explicit ħ k, base_left_cancel hK hKi, inv_inv]
  have hcoeff : (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ * ((qParam ħ M i1)⁻¹ - qParam ħ M i1) =
      -((dIdx M i * dIdx M i1 : ℤ) : ℂ) := by
    calc (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ * ((qParam ħ M i1)⁻¹ - qParam ħ M i1)
        = -((qParam ħ M i1 - (qParam ħ M i1)⁻¹) * (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹) := by ring
      _ = -((dIdx M i1 * dIdx M i : ℤ) : ℂ) := by rw [qParam_sub_inv_mul_inv hq]
      _ = -((dIdx M i * dIdx M i1 : ℤ) : ℂ) := by rw [mul_comm (dIdx M i1)]
  rw [hcoeff]

/-- Proposition 4.10 (`(\ref{e310a})`), explicit form on `\calC_I`. -/
theorem prop4_10_e310a_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    rootE ħ i j * rootF ħ i n - ((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootF ħ i n * rootE ħ i j) =
      -((dIdx M i * dIdx M j : ℤ) : ℂ) • (kGen ħ (-cartanDiff M N i j) * rootF ħ j n) := by
  have hmain : ∀ a b : Fin (M + N), a < b → b < n →
      rootE ħ a b * rootF ħ a n -
        ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootF ħ a n * rootE ħ a b) =
        -((dIdx M a * dIdx M b : ℤ) : ℂ) • (kGen ħ (-cartanDiff M N a b) * rootF ħ b n) := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ v < n →
      rootE ħ u v * rootF ħ u n -
        ((dIdx M u * dIdx M v : ℤ) : ℂ) • (rootF ħ u n * rootE ħ u v) =
        -((dIdx M u * dIdx M v : ℤ) : ℂ) • (kGen ħ (-cartanDiff M N u v) * rootF ħ v n))
      (fun k hkn ↦ ?_) (fun u v huv hv ih hvn ↦ ?_) hab
    · rw [rootE_succ ħ k]; exact prop4_10_e310a_base hq k hkn
    · let kv : Fin (M + N - 1) := ⟨v.val, by omega⟩
      let v1 : Fin (M + N) := ⟨v.val + 1, hv⟩
      have hv1 : v < v1 := by simp [Fin.lt_def, v1]
      have hih := ih (hv1.trans hvn)
      have he : eGen ħ kv * rootF ħ u n =
          ((dIdx M v * dIdx M v1 : ℤ) : ℂ) • (rootF ħ u n * eGen ħ kv) := by
        simpa only [Fin.eta] using sub_eq_zero.mp (prop4_9_fe_simple ħ (k := kv) huv hvn)
      have hfac := comm_fac_l_right (a := rootE ħ u v) (s1 := ((dIdx M u * dIdx M v : ℤ) : ℂ))
        (r := qParam ħ M v) he
      rw [dIdx_chain M u v v1, ← rootE_step_explicit ħ huv hv] at hfac
      have hek : eGen ħ kv * kGen ħ (-cartanDiff M N u v) =
          (qParam ħ M v)⁻¹ • (kGen ħ (-cartanDiff M N u v) * eGen ħ kv) := by
        rw [eGen_mul_kGen_neg_cartanDiff]
        have hr : rootVec M N ⟨kv.val, by omega⟩ ⟨kv.val + 1, by omega⟩ (cartanDiff M N u v) =
            -(dIdx M v : ℂ) := by simpa only [Fin.eta] using rootVec_cartanDiff_right huv hv1
        rw [hr, qParam_inv]
      have hbase : eGen ħ kv * rootF ħ v n -
          ((dIdx M v * dIdx M v1 : ℤ) : ℂ) • (rootF ħ v n * eGen ħ kv) =
          -((dIdx M v * dIdx M v1 : ℤ) : ℂ) • (kGen ħ (-cartanDiff M N v v1) * rootF ħ v1 n) := by
        simpa only [Fin.eta] using prop4_10_e310a_base hq kv hvn
      rw [hfac, hih]
      simp only [mul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [← mul_assoc (eGen ħ kv), hek, smul_mul_assoc, smul_smul,
        show -(qParam ħ M v * ((dIdx M u * dIdx M v : ℤ) : ℂ)) * (qParam ħ M v)⁻¹ =
          -((dIdx M u * dIdx M v : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M v],
        neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub,
        mul_comm ((dIdx M v * dIdx M v1 : ℤ) : ℂ), mul_smul,
        mul_assoc (kGen ħ _), mul_assoc (kGen ħ _), ← smul_sub, ← mul_smul_comm, ← mul_sub,
        hbase, mul_smul_comm, smul_smul, mul_neg, dIdx_chain M u v v1,
        ← mul_assoc (kGen ħ _), kGen_add, ← neg_add, cartanDiff_add]
  exact hmain i j h.2.1 h.2.2

/-- Proposition 4.10 (`(\ref{e310a})`) on `\calC_I`. -/
theorem prop4_10_e310a {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot i n) (rootE ħ i j) (rootF ħ i n) =
      -((dIdx M i * dIdx M j : ℤ) : ℂ) • (kGen ħ (-cartanDiff M N i j) * rootF ħ j n) := by
  have hk := koszul_branchI h
  rw [← h.1] at hk
  rw [qSupercommAt_mixed_pos_neg ħ h.2.1 (h.2.1.trans h.2.2), hk, ← dIdx_mul_dIdx]
  exact prop4_10_e310a_explicit hq h

private lemma prop4_10_e310b_base {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (k : Fin (M + N - 1)) {n : Fin (M + N)} (hkn : k.val + 1 < n.val) :
    rootE ħ ⟨k.val, by omega⟩ n * fGen ħ k -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (fGen ħ k * rootE ħ ⟨k.val, by omega⟩ n) =
      -((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootE ħ ⟨k.val + 1, by omega⟩ n *
          kGen ħ (cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)) := by
  let i : Fin (M + N) := ⟨k.val, by omega⟩
  let i1 : Fin (M + N) := ⟨k.val + 1, by omega⟩
  have hi1n : i1 < n := by simp [Fin.lt_def, i1, hkn]
  have hii1 : i < i1 := by simp [Fin.lt_def, i, i1]
  have hcomm : rootE ħ i1 n * fGen ħ k = (1 : ℂ) • (fGen ħ k * rootE ħ i1 n) := by
    rw [one_smul]; exact rootE_comm_fGen_of_outside ħ hi1n (Or.inl (by dsimp [i1]; omega))
  have hfac := comm_fac_l_right (a := eGen ħ k) (s1 := ((dIdx M i * dIdx M i1 : ℤ) : ℂ))
    (r := qParam ħ M i1) hcomm
  rw [mul_one, one_smul, ← rootE_left_step ħ (i := k) hkn] at hfac
  have hK : kGen ħ (cartanDiff M N i i1) * rootE ħ i1 n =
      (qParam ħ M i1)⁻¹ • (rootE ħ i1 n * kGen ħ (cartanDiff M N i i1)) := by
    rw [kGen_cartanDiff_mul_rootE ħ i i1 hi1n, rootVec_cartanDiff_right hii1 hi1n, qParam_inv]
  have hKi : kGen ħ (-cartanDiff M N i i1) * rootE ħ i1 n =
      qParam ħ M i1 • (rootE ħ i1 n * kGen ħ (-cartanDiff M N i i1)) := by
    rw [kGen_neg_cartanDiff_mul_rootE ħ i i1 hi1n, rootVec_cartanDiff_right hii1 hi1n, neg_neg,
      qParam_def]
  rw [hfac, eGen_fGen_explicit ħ k, base_right_cancel hK hKi]
  have hcoeff : (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ * ((qParam ħ M i1)⁻¹ - qParam ħ M i1) =
      -((dIdx M i * dIdx M i1 : ℤ) : ℂ) := by
    calc (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ * ((qParam ħ M i1)⁻¹ - qParam ħ M i1)
        = -((qParam ħ M i1 - (qParam ħ M i1)⁻¹) * (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹) := by ring
      _ = -((dIdx M i1 * dIdx M i : ℤ) : ℂ) := by rw [qParam_sub_inv_mul_inv hq]
      _ = -((dIdx M i * dIdx M i1 : ℤ) : ℂ) := by rw [mul_comm (dIdx M i1)]
  rw [hcoeff]

/-- Proposition 4.10 (`(\ref{e310b})`), explicit form on `\calC_I`. -/
theorem prop4_10_e310b_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    rootE ħ i n * rootF ħ i j - ((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ i n) =
      -((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootE ħ j n * kGen ħ (cartanDiff M N i j)) := by
  have hmain : ∀ a b : Fin (M + N), a < b → b < n →
      rootE ħ a n * rootF ħ a b -
        ((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootF ħ a b * rootE ħ a n) =
        -((dIdx M a * dIdx M b : ℤ) : ℂ) • (rootE ħ b n * kGen ħ (cartanDiff M N a b)) := by
    intro a b hab
    refine fin_pair_right_rec (motive := fun u v ↦ v < n →
      rootE ħ u n * rootF ħ u v -
        ((dIdx M u * dIdx M v : ℤ) : ℂ) • (rootF ħ u v * rootE ħ u n) =
        -((dIdx M u * dIdx M v : ℤ) : ℂ) • (rootE ħ v n * kGen ħ (cartanDiff M N u v)))
      (fun k hkn ↦ ?_) (fun u v huv hv ih hvn ↦ ?_) hab
    · rw [rootF_succ ħ k]; exact prop4_10_e310b_base hq k hkn
    · let kv : Fin (M + N - 1) := ⟨v.val, by omega⟩
      let v1 : Fin (M + N) := ⟨v.val + 1, hv⟩
      have hv1 : v < v1 := by simp [Fin.lt_def, v1]
      have hih := ih (hv1.trans hvn)
      have hf : rootE ħ u n * fGen ħ kv =
          ((dIdx M v * dIdx M v1 : ℤ) : ℂ) • (fGen ħ kv * rootE ħ u n) := by
        simpa only [Fin.eta] using sub_eq_zero.mp (prop4_9_ef_simple ħ (k := kv) huv hvn)
      have hfac := comm_fac_r_left (b := rootF ħ u v) (s1 := ((dIdx M u * dIdx M v : ℤ) : ℂ))
        (r := (qParam ħ M v)⁻¹) hf
      rw [dIdx_chain M u v v1, ← rootF_step_explicit ħ huv hv] at hfac
      have hkf : kGen ħ (cartanDiff M N u v) * fGen ħ kv =
          qParam ħ M v • (fGen ħ kv * kGen ħ (cartanDiff M N u v)) := by
        rw [kGen_cartanDiff_mul_fGen]
        have hr : rootVec M N ⟨kv.val, by omega⟩ ⟨kv.val + 1, by omega⟩ (cartanDiff M N u v) =
            -(dIdx M v : ℂ) := by simpa only [Fin.eta] using rootVec_cartanDiff_right huv hv1
        rw [hr, neg_neg, qParam_def]
      have hbase : rootE ħ v n * fGen ħ kv -
          ((dIdx M v * dIdx M v1 : ℤ) : ℂ) • (fGen ħ kv * rootE ħ v n) =
          -((dIdx M v * dIdx M v1 : ℤ) : ℂ) •
            (rootE ħ v1 n * kGen ħ (cartanDiff M N v v1)) := by
        simpa only [Fin.eta] using prop4_10_e310b_base hq kv hvn
      rw [hfac, hih]
      simp only [mul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [mul_assoc (rootE ħ v n), hkf, mul_smul_comm, smul_smul,
        show -((qParam ħ M v)⁻¹ * ((dIdx M u * dIdx M v : ℤ) : ℂ)) * qParam ħ M v =
          -((dIdx M u * dIdx M v : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M v],
        neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub,
        mul_comm ((dIdx M v * dIdx M v1 : ℤ) : ℂ), mul_smul,
        ← mul_assoc (fGen ħ kv), ← mul_assoc (rootE ħ v n),
        ← smul_sub, ← smul_mul_assoc, ← sub_mul,
        hbase, smul_mul_assoc, smul_smul, mul_neg, dIdx_chain M u v v1,
        mul_assoc (rootE ħ v1 n), kGen_add, add_comm (cartanDiff M N v v1), cartanDiff_add]
  exact hmain i j h.2.1 h.2.2

/-- Proposition 4.10 (`(\ref{e310b})`) on `\calC_I`. -/
theorem prop4_10_e310b {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchI i j m n) :
    qSupercommAt ħ M N (latticePosRoot i n) (-latticePosRoot i j) (rootE ħ i n) (rootF ħ i j) =
      -((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootE ħ j n * kGen ħ (cartanDiff M N i j)) := by
  have hk := koszul_branchI h
  rw [← h.1] at hk
  rw [qSupercommAt_mixed_pos_neg ħ (h.2.1.trans h.2.2) h.2.1, Superalgebra.koszulSign_comm, hk,
    ← dIdx_mul_dIdx]
  exact prop4_10_e310b_explicit hq h

private lemma prop4_10_e310c_base {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i : Fin (M + N)} (k : Fin (M + N - 1)) (hik : i.val < k.val) :
    rootE ħ i ⟨k.val + 1, by omega⟩ * fGen ħ k -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (fGen ħ k * rootE ħ i ⟨k.val + 1, by omega⟩) =
      kGen ħ (-cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) *
        rootE ħ i ⟨k.val, by omega⟩ := by
  let m : Fin (M + N) := ⟨k.val, by omega⟩
  let j : Fin (M + N) := ⟨k.val + 1, by omega⟩
  have him : i < m := by simp [Fin.lt_def, m, hik]
  have hmj : m < j := by simp [Fin.lt_def, m, j]
  have hcomm : rootE ħ i m * fGen ħ k = (1 : ℂ) • (fGen ħ k * rootE ħ i m) := by
    rw [one_smul]; exact rootE_comm_fGen_of_outside ħ him (Or.inr (by dsimp [m]; omega))
  have hfac := comm_fac_l_left (a := eGen ħ k) (s1 := ((dIdx M m * dIdx M j : ℤ) : ℂ))
    (r := qParam ħ M m) hcomm
  rw [mul_one, mul_one, ← rootE_step_explicit ħ him (by dsimp [m]; omega)] at hfac
  have hK : rootE ħ i m * kGen ħ (cartanDiff M N m j) =
      qParam ħ M m • (kGen ħ (cartanDiff M N m j) * rootE ħ i m) := by
    rw [rootE_mul_kGen_cartanDiff ħ him, rootVec_cartanDiff_left him hmj, neg_neg, qParam_def]
  have hKi : rootE ħ i m * kGen ħ (-cartanDiff M N m j) =
      (qParam ħ M m)⁻¹ • (kGen ħ (-cartanDiff M N m j) * rootE ħ i m) := by
    rw [rootE_mul_kGen_neg_cartanDiff ħ him, rootVec_cartanDiff_left him hmj, qParam_inv]
  rw [hfac, eGen_fGen_explicit ħ k, base_left_cancel hK hKi,
    inv_mul_cancel₀ (qParam_sub_inv_ne_zero hq M m), one_smul]

/-- Proposition 4.10 (`(\ref{e310c})`), explicit form on `\calC_{III}`. -/
theorem prop4_10_e310c_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    rootE ħ i j * rootF ħ m j - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ m j * rootE ħ i j) =
      kGen ħ (-cartanDiff M N m j) * rootE ħ i m := by
  have hmain : ∀ d : ℕ, ∀ m : Fin (M + N), i < m → m < j → j.val - 1 - m.val = d →
      rootE ħ i j * rootF ħ m j -
        ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ m j * rootE ħ i j) =
        kGen ħ (-cartanDiff M N m j) * rootE ħ i m := by
    intro d
    induction d with
    | zero =>
      intro m him hmj hd
      let k : Fin (M + N - 1) := ⟨m.val, by omega⟩
      have hjEq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hF : rootF ħ m j = fGen ħ k := by
        simpa only [hjEq, Fin.eta] using rootF_succ ħ k
      rw [hjEq] at *
      simpa only [Fin.eta, ← hF] using prop4_10_e310c_base hq k him
    | succ d ih =>
      intro m him hmj hd
      let km : Fin (M + N - 1) := ⟨m.val, by omega⟩
      let m1 : Fin (M + N) := ⟨m.val + 1, by omega⟩
      have hmm1 : m < m1 := by simp [Fin.lt_def, m1]
      have hm1j : m1 < j := by simp [Fin.lt_def, m1]; omega
      have hih := ih m1 (him.trans hmm1) hm1j (by dsimp [m1]; omega)
      have hf : rootE ħ i j * fGen ħ km =
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) • (fGen ħ km * rootE ħ i j) := by
        simpa only [Fin.eta] using sub_eq_zero.mp (prop4_9_ef_simple ħ (k := km) him hm1j)
      have hfac := comm_fac_r_right (b := rootF ħ m1 j) (s1 := ((dIdx M m1 * dIdx M j : ℤ) : ℂ))
        (r := (qParam ħ M m1)⁻¹) hf
      rw [mul_comm ((dIdx M m1 * dIdx M j : ℤ) : ℂ), dIdx_chain M m m1 j,
        ← rootF_left_step ħ (i := km) (j := j) (by dsimp [km]; omega)] at hfac
      have hfk : fGen ħ km * kGen ħ (-cartanDiff M N m1 j) =
          qParam ħ M m1 • (kGen ħ (-cartanDiff M N m1 j) * fGen ħ km) := by
        rw [fGen_mul_kGen_neg_cartanDiff]
        have hr : rootVec M N ⟨km.val, by omega⟩ ⟨km.val + 1, by omega⟩ (cartanDiff M N m1 j) =
            -(dIdx M m1 : ℂ) := by simpa only [Fin.eta] using rootVec_cartanDiff_left hmm1 hm1j
        rw [hr, neg_neg, qParam_def]
      have hbase : rootE ħ i m1 * fGen ħ km -
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) • (fGen ħ km * rootE ħ i m1) =
          kGen ħ (-cartanDiff M N m m1) * rootE ħ i m := by
        simpa only [Fin.eta] using prop4_10_e310c_base hq km him
      rw [hfac, hih, ← mul_assoc (fGen ħ km), hfk, smul_mul_assoc, smul_smul,
        show ((qParam ħ M m1)⁻¹ * ((dIdx M m * dIdx M m1 : ℤ) : ℂ)) * qParam ħ M m1 =
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M m1],
        mul_assoc (kGen ħ _), mul_assoc (kGen ħ _), ← mul_smul_comm, ← mul_sub, hbase,
        ← mul_assoc, kGen_add, ← neg_add, add_comm (cartanDiff M N m1 j), cartanDiff_add]
  exact hmain (j.val - 1 - m.val) m h.1 h.2.1 rfl

/-- Proposition 4.10 (`(\ref{e310c})`) on `\calC_{III}`. -/
theorem prop4_10_e310c {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m j) (rootE ħ i j) (rootF ħ m j) =
      kGen ħ (-cartanDiff M N m j) * rootE ħ i m := by
  have hk := koszul_branchIII h
  rw [← h.2.2] at hk
  rw [qSupercommAt_mixed_pos_neg ħ (h.1.trans h.2.1) h.2.1, hk, ← dIdx_mul_dIdx]
  exact prop4_10_e310c_explicit hq h

private lemma prop4_10_e310d_base {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i : Fin (M + N)} (k : Fin (M + N - 1)) (hik : i.val < k.val) :
    eGen ħ k * rootF ħ i ⟨k.val + 1, by omega⟩ -
      ((dIdx M (⟨k.val, by omega⟩ : Fin (M + N)) *
        dIdx M (⟨k.val + 1, by omega⟩ : Fin (M + N)) : ℤ) : ℂ) •
        (rootF ħ i ⟨k.val + 1, by omega⟩ * eGen ħ k) =
      rootF ħ i ⟨k.val, by omega⟩ *
        kGen ħ (cartanDiff M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) := by
  let m : Fin (M + N) := ⟨k.val, by omega⟩
  let j : Fin (M + N) := ⟨k.val + 1, by omega⟩
  have him : i < m := by simp [Fin.lt_def, m, hik]
  have hmj : m < j := by simp [Fin.lt_def, m, j]
  have hcomm : eGen ħ k * rootF ħ i m = (1 : ℂ) • (rootF ħ i m * eGen ħ k) := by
    rw [one_smul]; exact rootF_comm_eGen_of_outside ħ him (Or.inr (by dsimp [m]; omega))
  have hfac := comm_fac_r_right (b := fGen ħ k) (s1 := ((dIdx M m * dIdx M j : ℤ) : ℂ))
    (r := (qParam ħ M m)⁻¹) hcomm
  rw [mul_one, mul_one, ← rootF_step_explicit ħ him (by dsimp [m]; omega)] at hfac
  have hK : kGen ħ (cartanDiff M N m j) * rootF ħ i m =
      ((qParam ħ M m)⁻¹)⁻¹ • (rootF ħ i m * kGen ħ (cartanDiff M N m j)) := by
    rw [kGen_cartanDiff_mul_rootF ħ m j him, rootVec_cartanDiff_left him hmj, neg_neg,
      qParam_def, inv_inv]
  have hKi : kGen ħ (-cartanDiff M N m j) * rootF ħ i m =
      (qParam ħ M m)⁻¹ • (rootF ħ i m * kGen ħ (-cartanDiff M N m j)) := by
    rw [kGen_neg_cartanDiff_mul_rootF ħ m j him, rootVec_cartanDiff_left him hmj, qParam_inv]
  rw [hfac, eGen_fGen_explicit ħ k, base_right_cancel hK hKi, inv_inv,
    inv_mul_cancel₀ (qParam_sub_inv_ne_zero hq M m), one_smul]

/-- Proposition 4.10 (`(\ref{e310d})`), explicit form on `\calC_{III}`. -/
theorem prop4_10_e310d_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    rootE ħ m j * rootF ħ i j - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ m j) =
      rootF ħ i m * kGen ħ (cartanDiff M N m j) := by
  have hmain : ∀ d : ℕ, ∀ m : Fin (M + N), i < m → m < j → j.val - 1 - m.val = d →
      rootE ħ m j * rootF ħ i j -
        ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ m j) =
        rootF ħ i m * kGen ħ (cartanDiff M N m j) := by
    intro d
    induction d with
    | zero =>
      intro m him hmj hd
      let k : Fin (M + N - 1) := ⟨m.val, by omega⟩
      have hjEq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hE : rootE ħ m j = eGen ħ k := by
        simpa only [hjEq, Fin.eta] using rootE_succ ħ k
      rw [hjEq] at *
      simpa only [Fin.eta, ← hE] using prop4_10_e310d_base hq k him
    | succ d ih =>
      intro m him hmj hd
      let km : Fin (M + N - 1) := ⟨m.val, by omega⟩
      let m1 : Fin (M + N) := ⟨m.val + 1, by omega⟩
      have hmm1 : m < m1 := by simp [Fin.lt_def, m1]
      have hm1j : m1 < j := by simp [Fin.lt_def, m1]; omega
      have hih := ih m1 (him.trans hmm1) hm1j (by dsimp [m1]; omega)
      have he : eGen ħ km * rootF ħ i j =
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) • (rootF ħ i j * eGen ħ km) := by
        simpa only [Fin.eta] using sub_eq_zero.mp (prop4_9_fe_simple ħ (k := km) him hm1j)
      have hfac := comm_fac_l_left (a := rootE ħ m1 j) (s1 := ((dIdx M m1 * dIdx M j : ℤ) : ℂ))
        (r := qParam ħ M m1) he
      rw [mul_comm ((dIdx M m1 * dIdx M j : ℤ) : ℂ), dIdx_chain M m m1 j,
        ← rootE_left_step ħ (i := km) (j := j) (by dsimp [km]; omega)] at hfac
      have hke : kGen ħ (cartanDiff M N m1 j) * eGen ħ km =
          (qParam ħ M m1)⁻¹ • (eGen ħ km * kGen ħ (cartanDiff M N m1 j)) := by
        rw [kGen_cartanDiff_mul_eGen]
        have hr : rootVec M N ⟨km.val, by omega⟩ ⟨km.val + 1, by omega⟩ (cartanDiff M N m1 j) =
            -(dIdx M m1 : ℂ) := by simpa only [Fin.eta] using rootVec_cartanDiff_left hmm1 hm1j
        rw [hr, qParam_inv]
      have hbase : eGen ħ km * rootF ħ i m1 -
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) • (rootF ħ i m1 * eGen ħ km) =
          rootF ħ i m * kGen ħ (cartanDiff M N m m1) := by
        simpa only [Fin.eta] using prop4_10_e310d_base hq km him
      rw [hfac, hih, mul_assoc (rootF ħ i m1), hke, mul_smul_comm, smul_smul,
        show (qParam ħ M m1 * ((dIdx M m * dIdx M m1 : ℤ) : ℂ)) * (qParam ħ M m1)⁻¹ =
          ((dIdx M m * dIdx M m1 : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M m1],
        ← mul_assoc (eGen ħ km), ← mul_assoc (rootF ħ i m1), ← smul_mul_assoc, ← sub_mul,
        hbase, mul_assoc, kGen_add, cartanDiff_add]
  exact hmain (j.val - 1 - m.val) m h.1 h.2.1 rfl

/-- Proposition 4.10 (`(\ref{e310d})`) on `\calC_{III}`. -/
theorem prop4_10_e310d {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIII i j m n) :
    qSupercommAt ħ M N (latticePosRoot m j) (-latticePosRoot i j) (rootE ħ m j) (rootF ħ i j) =
      rootF ħ i m * kGen ħ (cartanDiff M N m j) := by
  have hk := koszul_branchIII h
  rw [← h.2.2] at hk
  rw [qSupercommAt_mixed_pos_neg ħ h.2.1 (h.1.trans h.2.1), Superalgebra.koszulSign_comm, hk,
    ← dIdx_mul_dIdx]
  exact prop4_10_e310d_explicit hq h

/-! ### Proposition 4.11 (`⟦E_{ij}, F_{ij}⟧`) -/

private lemma prop4_11_step_fac {A : Type*} [Ring A] [Algebra ℂ A]
    {E F f z : A} {s0 s1 r : ℂ} (hs0 : s0 * s0 = 1)
    (hef : E * f = s0 • (f * E) - s0 • z) (hfe : f * E = s0 • (E * f) + z) :
    E * (F * f - r • (f * F)) - (s0 * s1) • ((F * f - r • (f * F)) * E) =
      (E * F - s1 • (F * E)) * f - (r * s0) • (f * (E * F - s1 • (F * E))) +
        (r * s0) • (z * F) - (s0 * s1) • (F * z) := by
  have h1 : E * (f * F) = s0 • (f * (E * F)) - s0 • (z * F) := by
    rw [← mul_assoc, hef, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  have h2 : F * f * E = s0 • (F * E * f) + F * z := by
    rw [mul_assoc, hfe, mul_add, mul_smul_comm, mul_assoc]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
  rw [h1, h2]
  simp only [smul_add, smul_sub, smul_smul, mul_assoc]
  rw [show s0 * (s1 * s0) = s1 by calc s0 * (s1 * s0) = (s0 * s0) * s1 := by ring
      _ = s1 := by rw [hs0, one_mul],
    show s0 * (s1 * r) = r * (s0 * s1) by ring]
  abel

/-- Proposition 4.11, explicit form:
`E_{ij} F_{ij} - (-1)^{[i]+[j]} F_{ij} E_{ij} = (q_i - q_i⁻¹)⁻¹ (q^{h_{ij}} - q^{-h_{ij}})`. -/
theorem prop4_11_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j : Fin (M + N)} (hij : i < j) :
    rootE ħ i j * rootF ħ i j - ((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ i j) =
      (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
        (kGen ħ (cartanDiff M N i j) - kGen ħ (-cartanDiff M N i j)) := by
  have hmain : ∀ d : ℕ, ∀ i : Fin (M + N), i < j → j.val - i.val - 1 = d →
      rootE ħ i j * rootF ħ i j -
        ((dIdx M i * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ i j) =
        (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
          (kGen ħ (cartanDiff M N i j) - kGen ħ (-cartanDiff M N i j)) := by
    intro d
    induction d with
    | zero =>
      intro i hij' hd
      let k : Fin (M + N - 1) := ⟨i.val, by omega⟩
      have hjEq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hE : rootE ħ i j = eGen ħ k := by simpa only [hjEq, Fin.eta] using rootE_succ ħ k
      have hF : rootF ħ i j = fGen ħ k := by simpa only [hjEq, Fin.eta] using rootF_succ ħ k
      rw [hjEq] at *
      simpa only [Fin.eta, ← hE, ← hF] using eGen_fGen_explicit ħ k
    | succ d ih =>
      intro i hij' hd
      let ki : Fin (M + N - 1) := ⟨i.val, by omega⟩
      let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
      have hii1 : i < i1 := by simp [Fin.lt_def, i1]
      have hi1j : i1 < j := by simp [Fin.lt_def, i1]; omega
      have hih := ih i1 hi1j (by dsimp [i1]; omega)
      have hEi : rootE ħ i i1 = eGen ħ ki := by simpa only [Fin.eta] using rootE_succ ħ ki
      have hFi : rootF ħ i i1 = fGen ħ ki := by simpa only [Fin.eta] using rootF_succ ħ ki
      have hb1 : rootE ħ i j * fGen ħ ki -
          ((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (fGen ħ ki * rootE ħ i j) =
          -((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (rootE ħ i1 j * kGen ħ (cartanDiff M N i i1)) := by
        simpa only [hFi] using
          prop4_10_e310b_explicit hq (i := i) (j := i1) (m := i) (n := j) ⟨rfl, hii1, hi1j⟩
      have hef : rootE ħ i j * fGen ħ ki =
          ((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (fGen ħ ki * rootE ħ i j) -
            ((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (rootE ħ i1 j * kGen ħ (cartanDiff M N i i1)) := by
        have h' := hb1
        rw [neg_smul, sub_eq_iff_eq_add] at h'
        rw [h']; abel
      have hfe : fGen ħ ki * rootE ħ i j =
          ((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (rootE ħ i j * fGen ħ ki) +
            rootE ħ i1 j * kGen ħ (cartanDiff M N i i1) := by
        have h := congrArg (((dIdx M i * dIdx M i1 : ℤ) : ℂ) • ·) hb1
        simp only [smul_sub, neg_smul, smul_neg, smul_smul, dIdx_mul_dIdx_sq, one_smul] at h
        rw [← sub_neg_eq_add, ← h]; abel
      have hc : rootE ħ i j * rootF ħ i1 j -
          ((dIdx M i1 * dIdx M j : ℤ) : ℂ) • (rootF ħ i1 j * rootE ħ i j) =
          kGen ħ (-cartanDiff M N i1 j) * eGen ħ ki := by
        simpa only [hEi] using
          prop4_10_e310c_explicit hq (i := i) (j := j) (m := i1) (n := j) ⟨hii1, hi1j, rfl⟩
      have hstep : rootF ħ i j = rootF ħ i1 j * fGen ħ ki -
          (qParam ħ M i1)⁻¹ • (fGen ħ ki * rootF ħ i1 j) := by
        simpa only [Fin.eta] using rootF_left_step ħ (i := ki) (j := j) (by dsimp [ki]; omega)
      have hfac := prop4_11_step_fac (F := rootF ħ i1 j) (s1 := ((dIdx M i1 * dIdx M j : ℤ) : ℂ))
        (r := (qParam ħ M i1)⁻¹) (dIdx_mul_dIdx_sq M i i1) hef hfe
      rw [← hstep, dIdx_chain M i i1 j] at hfac
      have hfk : fGen ħ ki * kGen ħ (-cartanDiff M N i1 j) =
          qParam ħ M i1 • (kGen ħ (-cartanDiff M N i1 j) * fGen ħ ki) := by
        rw [fGen_mul_kGen_neg_cartanDiff]
        have hr : rootVec M N ⟨ki.val, by omega⟩ ⟨ki.val + 1, by omega⟩ (cartanDiff M N i1 j) =
            -(dIdx M i1 : ℂ) := by simpa only [Fin.eta] using rootVec_cartanDiff_left hii1 hi1j
        rw [hr, neg_neg, qParam_def]
      have hkf : kGen ħ (cartanDiff M N i i1) * rootF ħ i1 j =
          qParam ħ M i1 • (rootF ħ i1 j * kGen ħ (cartanDiff M N i i1)) := by
        rw [kGen_cartanDiff_mul_rootF ħ i i1 hi1j, rootVec_cartanDiff_right hii1 hi1j, neg_neg,
          qParam_def]
      have hbase : eGen ħ ki * fGen ħ ki -
          ((dIdx M i * dIdx M i1 : ℤ) : ℂ) • (fGen ħ ki * eGen ħ ki) =
          (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
            (kGen ħ (cartanDiff M N i i1) - kGen ħ (-cartanDiff M N i i1)) := by
        simpa only [Fin.eta] using eGen_fGen_explicit ħ ki
      have hpart1 : (kGen ħ (-cartanDiff M N i1 j) * eGen ħ ki) * fGen ħ ki -
          ((qParam ħ M i1)⁻¹ * ((dIdx M i * dIdx M i1 : ℤ) : ℂ)) •
            (fGen ħ ki * (kGen ħ (-cartanDiff M N i1 j) * eGen ħ ki)) =
          (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
            (kGen ħ (-cartanDiff M N i1 j) *
              (kGen ħ (cartanDiff M N i i1) - kGen ħ (-cartanDiff M N i i1))) := by
        rw [← mul_assoc (fGen ħ ki), hfk, smul_mul_assoc, smul_smul,
          show ((qParam ħ M i1)⁻¹ * ((dIdx M i * dIdx M i1 : ℤ) : ℂ)) * qParam ħ M i1 =
            ((dIdx M i * dIdx M i1 : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M i1],
          mul_assoc (kGen ħ _), mul_assoc (kGen ħ _), ← mul_smul_comm, ← mul_sub, hbase,
          mul_smul_comm]
      have hpart2 : ((qParam ħ M i1)⁻¹ * ((dIdx M i * dIdx M i1 : ℤ) : ℂ)) •
            (rootE ħ i1 j * kGen ħ (cartanDiff M N i i1) * rootF ħ i1 j) -
          ((dIdx M i * dIdx M j : ℤ) : ℂ) •
            (rootF ħ i1 j * (rootE ħ i1 j * kGen ħ (cartanDiff M N i i1))) =
          (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
            ((kGen ħ (cartanDiff M N i1 j) - kGen ħ (-cartanDiff M N i1 j)) *
              kGen ħ (cartanDiff M N i i1)) := by
        rw [mul_assoc (rootE ħ i1 j), hkf, mul_smul_comm, smul_smul,
          show ((qParam ħ M i1)⁻¹ * ((dIdx M i * dIdx M i1 : ℤ) : ℂ)) * qParam ħ M i1 =
            ((dIdx M i * dIdx M i1 : ℤ) : ℂ) by field_simp [qParam_ne_zero ħ M i1],
          ← mul_assoc (rootE ħ i1 j), ← mul_assoc (rootF ħ i1 j),
          ← dIdx_chain M i i1 j, mul_smul, ← smul_sub, ← smul_mul_assoc, ← sub_mul,
          hih, smul_mul_assoc, smul_smul, dIdx_mul_qParam_sub_inv_inv hq i i1]
      rw [hfac, hc, add_sub_assoc, hpart1, hpart2, ← smul_add, mul_sub, sub_mul,
        kGen_add, kGen_add, kGen_add, ← neg_add,
        add_comm (cartanDiff M N i1 j) (cartanDiff M N i i1), cartanDiff_add]
      congr 1
      abel
  exact hmain (j.val - i.val - 1) i hij rfl

/-- Proposition 4.11: `⟦E_{ij}, F_{ij}⟧ = (q_i - q_i⁻¹)⁻¹ (q^{h_{ij}} - q^{-h_{ij}})`. -/
theorem prop4_11 {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j : Fin (M + N)} (hij : i < j) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot i j) (rootE ħ i j) (rootF ħ i j) =
      (qParam ħ M i - (qParam ħ M i)⁻¹)⁻¹ •
        (kGen ħ (cartanDiff M N i j) - kGen ħ (-cartanDiff M N i j)) := by
  rw [qSupercommAt_mixed_pos_neg ħ hij hij, koszulSign_self_posRoot hij]
  exact prop4_11_explicit hq hij

/-! ### Proposition 4.12 (`\calC_{IV}` mixed commutation, repaired signs) -/

/-- Proposition 4.12 (repaired sign), part 1 explicit form:
`E_{ij} F_{mn} - (-1)^{[m]+[j]} F_{mn} E_{ij} = (q_j - q_j⁻¹) q^{-h_{mj}} F_{jn} E_{im}`. -/
theorem prop4_12_ef_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    rootE ħ i j * rootF ħ m n - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ m n * rootE ħ i j) =
      (qParam ħ M j - (qParam ħ M j)⁻¹) •
        (kGen ħ (-cartanDiff M N m j) * rootF ħ j n * rootE ħ i m) := by
  obtain ⟨him, hmj, hjn⟩ := h
  have hcomm1 : rootE ħ i m * rootF ħ m n = (1 : ℂ) • (rootF ħ m n * rootE ħ i m) := by
    rw [one_smul]; exact rootE_comm_rootF_of_le ħ him (hmj.trans hjn) le_rfl
  have hcomm2 : rootE ħ i m * rootF ħ j n = rootF ħ j n * rootE ħ i m :=
    rootE_comm_rootF_of_le ħ him hjn hmj.le
  have hfac := comm_fac_l_left (a := rootE ħ m j) (s1 := ((dIdx M m * dIdx M j : ℤ) : ℂ))
    (r := qParam ħ M m) hcomm1
  rw [mul_one, mul_one, prop4_3_e_explicit ħ him hmj] at hfac
  have h10a := prop4_10_e310a_explicit hq (i := m) (j := j) (m := m) (n := n) ⟨rfl, hmj, hjn⟩
  have hek : rootE ħ i m * kGen ħ (-cartanDiff M N m j) =
      (qParam ħ M m)⁻¹ • (kGen ħ (-cartanDiff M N m j) * rootE ħ i m) := by
    rw [rootE_mul_kGen_neg_cartanDiff ħ him, rootVec_cartanDiff_left him hmj, qParam_inv]
  rw [hfac, h10a]
  simp only [mul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [← mul_assoc (rootE ħ i m), hek, smul_mul_assoc, smul_smul, mul_assoc (kGen ħ _), hcomm2,
    ← mul_assoc (kGen ħ _), ← sub_smul]
  congr 1
  rw [← dIdx_mul_qParam_sub_inv ħ m j]
  ring

/-- Proposition 4.12 (repaired sign), part 1 on `\calC_{IV}`:
`⟦E_{ij}, F_{mn}⟧ = (q_j - q_j⁻¹) q^{-h_{mj}} F_{jn} E_{im}`. -/
theorem prop4_12_ef {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    qSupercommAt ħ M N (latticePosRoot i j) (-latticePosRoot m n) (rootE ħ i j) (rootF ħ m n) =
      (qParam ħ M j - (qParam ħ M j)⁻¹) •
        (kGen ħ (-cartanDiff M N m j) * rootF ħ j n * rootE ħ i m) := by
  rw [qSupercommAt_mixed_pos_neg ħ (h.1.trans h.2.1) (h.2.1.trans h.2.2), koszul_branchIV h,
    ← dIdx_mul_dIdx]
  exact prop4_12_ef_explicit hq h

/-- Proposition 4.12 (repaired sign), part 2 explicit form:
`E_{mn} F_{ij} - (-1)^{[m]+[j]} F_{ij} E_{mn} = -(q_j - q_j⁻¹) F_{im} E_{jn} q^{h_{mj}}`. -/
theorem prop4_12_fe_explicit {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    rootE ħ m n * rootF ħ i j - ((dIdx M m * dIdx M j : ℤ) : ℂ) • (rootF ħ i j * rootE ħ m n) =
      -(qParam ħ M j - (qParam ħ M j)⁻¹) •
        (rootF ħ i m * rootE ħ j n * kGen ħ (cartanDiff M N m j)) := by
  obtain ⟨him, hmj, hjn⟩ := h
  have hcomm1 : rootE ħ m n * rootF ħ i m = (1 : ℂ) • (rootF ħ i m * rootE ħ m n) := by
    rw [one_smul]; exact rootE_comm_rootF_of_le' ħ him (hmj.trans hjn) le_rfl
  have hcomm2 : rootE ħ j n * rootF ħ i m = rootF ħ i m * rootE ħ j n :=
    rootE_comm_rootF_of_le' ħ him hjn hmj.le
  have hfac := comm_fac_r_right (b := rootF ħ m j) (s1 := ((dIdx M m * dIdx M j : ℤ) : ℂ))
    (r := (qParam ħ M m)⁻¹) hcomm1
  rw [mul_one, mul_one, prop4_3_f_explicit ħ him hmj] at hfac
  have h10b := prop4_10_e310b_explicit hq (i := m) (j := j) (m := m) (n := n) ⟨rfl, hmj, hjn⟩
  have hkf : kGen ħ (cartanDiff M N m j) * rootF ħ i m =
      qParam ħ M m • (rootF ħ i m * kGen ħ (cartanDiff M N m j)) := by
    rw [kGen_cartanDiff_mul_rootF ħ m j him, rootVec_cartanDiff_left him hmj, neg_neg, qParam_def]
  rw [hfac, h10b]
  simp only [mul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_assoc (rootE ħ j n), hkf, mul_smul_comm, smul_smul, ← mul_assoc (rootE ħ j n), hcomm2,
    ← mul_assoc (rootF ħ i m), ← sub_smul]
  congr 1
  rw [← dIdx_mul_qParam_sub_inv ħ m j]
  ring

/-- Proposition 4.12 (repaired sign), part 2 on `\calC_{IV}`:
`⟦E_{mn}, F_{ij}⟧ = -(q_j - q_j⁻¹) F_{im} E_{jn} q^{h_{mj}}`. -/
theorem prop4_12_fe {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    qSupercommAt ħ M N (latticePosRoot m n) (-latticePosRoot i j) (rootE ħ m n) (rootF ħ i j) =
      -(qParam ħ M j - (qParam ħ M j)⁻¹) •
        (rootF ħ i m * rootE ħ j n * kGen ħ (cartanDiff M N m j)) := by
  rw [qSupercommAt_mixed_pos_neg ħ (h.2.1.trans h.2.2) (h.1.trans h.2.1),
    Superalgebra.koszulSign_comm, koszul_branchIV h, ← dIdx_mul_dIdx]
  exact prop4_12_fe_explicit hq h

end Papers.arxiv_2301_08574
