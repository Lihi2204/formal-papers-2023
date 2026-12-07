module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v5), https://arxiv.org/abs/2304.03467v5. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.CACLax
public import Papers.arxiv_2304_03467.EvenReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lax Pair of $q\mathrm{P}^{(2N)}(A_6^{(1)})$: Theorem 3 and Sections 4.1–4.2

Formalizes Theorem 3 and its periodic-reduction derivation from
the $(2N + 1)$-dimensional CAC Lax system in Sections 4.1 and 4.2 of Nakazono
(`arXiv:2304.03467v5`, `main.tex`, lines 376–408 and 1759–1925):
- weights $c_i$ (`evenLaxWeight`) and $2 \times 2$ Lax matrices `evenLaxShiftMat`, `evenLaxLRaw`,
  `evenLaxL`, `evenLaxProdLPrefix`, `evenLaxProdL`, `evenLaxA`, `evenLaxB`;
- direct algebraic compatibility `theorem_lax_n_even`, `theorem_lax_n_even_solution`, the $N = 1$
  equivalence `theorem_lax_n_even_N1_iff` / `theorem_lax_n_even_N1_forall_iff`, and birational
  realizations `theorem_lax_n_even_birational`, `theorem_lax_n_even_birational_N1`;
- periodic-reduction gauge transform `evenGaugeMat` / `evenPhi`, spectral variable `evenSpectralX`,
  spectral shift $T_x = T_0 T_{2N} \cdots T_1 = \hat{T}_0^{-1} T_0$ (`evenShiftTxState`,
  `evenShiftTxPhi`), parameter actions (`isPeriodicParam_evenShiftTxState`,
  `isPeriodicParam_stateShiftT_zero`, `isPeriodicParam_stateAct_tHat0Gen`), and derivations
  `\eqref{eqns:TxT0_Phi_n=2}` / `\eqref{eqn:TxT0_Phi_n=even}` (`evenPhi_evenShiftTx`,
  `evenPhi_stateShiftT_zero_periodic`, `evenPhi_evenShiftTx_N1`).
-/

public section

namespace Papers.arxiv_2304_03467

open Matrix

private lemma mat2_ext {K : Type*} {M N : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by ext r s; fin_cases r <;> fin_cases s <;> assumption

section EvenLaxMatrices

/-- Parameter weight $c_i = \bigl(\prod_{k=1}^{2N-i} a_{2N-k}^k\bigr) / \bigl(\prod_{k=1}^{i-1}
a_k^k\bigr)$ (`i : Fin (2 * N)`, 0-indexed) in Theorem 3 (`main.tex:397-398`). -/
def evenLaxWeight {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (i : Fin (2 * N)) : K :=
  (∏ k : Fin (2 * N - (i.1 + 1)), a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) /
    (∏ k : Fin i.1, a ⟨k.1, by omega⟩ ^ (k.1 + 1))
theorem evenLaxWeight_def {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (i : Fin (2 * N)) :
    evenLaxWeight N a i =
      (∏ k : Fin (2 * N - (i.1 + 1)), a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) /
        (∏ k : Fin i.1, a ⟨k.1, by omega⟩ ^ (k.1 + 1)) := by rfl
/-- `evenLaxWeight` is non-zero whenever all parameters `a k` are non-zero. -/
theorem evenLaxWeight_ne_zero {K : Type*} [Field K] (N : ℕ) {a : Fin (2 * N - 1) → K}
    (ha : ∀ k, a k ≠ 0) (i : Fin (2 * N)) : evenLaxWeight N a i ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _))
/-- Step ratio $c_i / c_{i+1} = a_i^{2N}$ for adjacent indices `i` and `i + 1`. -/
theorem evenLaxWeight_div_succ {K : Type*} [Field K] (N : ℕ) {a : Fin (2 * N - 1) → K}
    (ha : ∀ k, a k ≠ 0) (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N) :
    evenLaxWeight N a i / evenLaxWeight N a ⟨i.1 + 1, hi⟩ = a ⟨i.1, by omega⟩ ^ (2 * N) := by
  simp only [evenLaxWeight_def]
  have hnum : (∏ k : Fin (2 * N - (i.1 + 1)), a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) =
      (∏ k : Fin (2 * N - (i.1 + 1 + 1)), a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) *
        a ⟨i.1, by omega⟩ ^ (2 * N - (i.1 + 1)) := by
    rw [prod_fin_split_last (show 2 * N - (i.1 + 1) = (2 * N - (i.1 + 1 + 1)) + 1 by omega)]
    congr 1; exact congrArg₂ (· ^ ·) (congrArg a (Fin.ext (by dsimp; omega))) (by dsimp; omega)
  have hden : (∏ k : Fin (i.1 + 1), a ⟨k.1, by omega⟩ ^ (k.1 + 1)) =
      (∏ k : Fin i.1, a ⟨k.1, by omega⟩ ^ (k.1 + 1)) * a ⟨i.1, by omega⟩ ^ (i.1 + 1) := by
    rw [Fin.prod_univ_castSucc]; rfl
  have hP1 : (∏ k : Fin (2 * N - (i.1 + 1 + 1)),
      a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _)
  have hP2 : (∏ k : Fin i.1, a ⟨k.1, by omega⟩ ^ (k.1 + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _)
  have hpow : a ⟨i.1, by omega⟩ ^ (2 * N) =
      a ⟨i.1, by omega⟩ ^ (2 * N - (i.1 + 1)) * a ⟨i.1, by omega⟩ ^ (i.1 + 1) := by
    rw [← pow_add, show 2 * N - (i.1 + 1) + (i.1 + 1) = 2 * N by omega]
  rw [hnum, hden, hpow]; field_simp [hP1, hP2]
/-- Multiplicative step identity $c_i = a_i^{2N} c_{i+1}$. -/
theorem evenLaxWeight_eq_pow_mul_succ {K : Type*} [Field K] (N : ℕ) {a : Fin (2 * N - 1) → K}
    (ha : ∀ k, a k ≠ 0) (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N) :
    evenLaxWeight N a i = a ⟨i.1, by omega⟩ ^ (2 * N) * evenLaxWeight N a ⟨i.1 + 1, hi⟩ := by
  rw [← evenLaxWeight_div_succ N ha i hi, div_mul_cancel₀ _ (evenLaxWeight_ne_zero N ha _)]
/-- Last weight $c_{2N} = (\prod_{k=1}^{2N-1} a_k^k)^{-1}$. -/
theorem evenLaxWeight_last {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (a : Fin (2 * N - 1) → K) :
    evenLaxWeight N a ⟨2 * N - 1, by omega⟩ = (∏ k : Fin (2 * N - 1), a k ^ (k.1 + 1))⁻¹ := by
  rw [evenLaxWeight_def]
  have hnum : (∏ k : Fin (2 * N - ((⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1)),
      a ⟨2 * N - (k.1 + 1) - 1, by omega⟩ ^ (k.1 + 1)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ False.elim (by have := k.2; dsimp at this; omega)
  rw [hnum, one_div]
/-- Specialization $c_1 = a_1$ at $N = 1$. -/
@[simp] theorem evenLaxWeight_one_zero {K : Type*} [Field K] (a : Fin 1 → K) :
    evenLaxWeight 1 a 0 = a 0 := by simp [evenLaxWeight_def]
/-- Specialization $c_2 = a_1^{-1}$ at $N = 1$. -/
@[simp] theorem evenLaxWeight_one_one {K : Type*} [Field K] (a : Fin 1 → K) :
    evenLaxWeight 1 a 1 = (a 0)⁻¹ := by simp [evenLaxWeight_def]

/-- Companion shift matrix $\begin{pmatrix} u & -1 \\ 1 & 0 \end{pmatrix}$ of Theorem 3. -/
def evenLaxShiftMat {K : Type*} [Ring K] (u : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => u | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
@[simp] theorem evenLaxShiftMat_00 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMat u 0 0 = u := by rfl
@[simp] theorem evenLaxShiftMat_01 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMat u 0 1 = -1 := by rfl
@[simp] theorem evenLaxShiftMat_10 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMat u 1 0 = 1 := by rfl
@[simp] theorem evenLaxShiftMat_11 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMat u 1 1 = 0 := by rfl
/-- The shift matrix `evenLaxShiftMat u` has unit determinant `1`. -/
@[simp] theorem det_evenLaxShiftMat {K : Type*} [CommRing K] (u : K) :
    (evenLaxShiftMat u).det = 1 := by rw [Matrix.det_fin_two]; simp

/-- Explicit inverse of `evenLaxShiftMat u`: $\begin{pmatrix} 0 & 1 \\ -1 & u \end{pmatrix}$. -/
def evenLaxShiftMatInv {K : Type*} [Ring K] (u : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => u
@[simp] theorem evenLaxShiftMatInv_00 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMatInv u 0 0 = 0 := by rfl
@[simp] theorem evenLaxShiftMatInv_01 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMatInv u 0 1 = 1 := by rfl
@[simp] theorem evenLaxShiftMatInv_10 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMatInv u 1 0 = -1 := by rfl
@[simp] theorem evenLaxShiftMatInv_11 {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMatInv u 1 1 = u := by rfl
@[simp] theorem evenLaxShiftMat_mul_inv {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMat u * evenLaxShiftMatInv u = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem evenLaxShiftMat_inv_mul {K : Type*} [Ring K] (u : K) :
    evenLaxShiftMatInv u * evenLaxShiftMat u = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- `evenLaxShiftMat u` is a unit in `Matrix (Fin 2) (Fin 2) K`. -/
theorem evenLaxShiftMat_isUnit {K : Type*} [Ring K] (u : K) : IsUnit (evenLaxShiftMat u) :=
  ⟨⟨evenLaxShiftMat u, evenLaxShiftMatInv u, evenLaxShiftMat_mul_inv u,
    evenLaxShiftMat_inv_mul u⟩, rfl⟩
/-- Left cancellation for `evenLaxShiftMat u`. -/
theorem evenLaxShiftMat_mul_left_cancel {K : Type*} [Ring K] (u : K)
    {M N : Matrix (Fin 2) (Fin 2) K} (h : evenLaxShiftMat u * M = evenLaxShiftMat u * N) :
    M = N := by
  simpa [← Matrix.mul_assoc, evenLaxShiftMat_inv_mul] using congrArg (evenLaxShiftMatInv u * ·) h
/-- Left-multiplication equivalence for `evenLaxShiftMat u`. -/
theorem evenLaxShiftMat_mul_left_iff {K : Type*} [Ring K] (u : K)
    (M N : Matrix (Fin 2) (Fin 2) K) :
    evenLaxShiftMat u * M = evenLaxShiftMat u * N ↔ M = N :=
  ⟨evenLaxShiftMat_mul_left_cancel u, fun h ↦ by rw [h]⟩

/-- Raw single-factor Lax matrix $\begin{pmatrix} c x F & -1 \\ 1 & -c x / F \end{pmatrix}$. -/
def evenLaxLRaw {K : Type*} [Field K] (c F x : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦
    match r, s with | 0, 0 => c * x * F | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -(c * x / F)
@[simp] theorem evenLaxLRaw_00 {K : Type*} [Field K] (c F x : K) :
    evenLaxLRaw c F x 0 0 = c * x * F := by rfl
@[simp] theorem evenLaxLRaw_01 {K : Type*} [Field K] (c F x : K) :
    evenLaxLRaw c F x 0 1 = -1 := by rfl
@[simp] theorem evenLaxLRaw_10 {K : Type*} [Field K] (c F x : K) :
    evenLaxLRaw c F x 1 0 = 1 := by rfl
@[simp] theorem evenLaxLRaw_11 {K : Type*} [Field K] (c F x : K) :
    evenLaxLRaw c F x 1 1 = -(c * x / F) := by rfl
/-- Determinant of `evenLaxLRaw c F x` when `F ≠ 0`. -/
theorem det_evenLaxLRaw {K : Type*} [Field K] (c F x : K) (hF : F ≠ 0) :
    (evenLaxLRaw c F x).det = 1 - (c * x) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [evenLaxLRaw_00, evenLaxLRaw_01, evenLaxLRaw_10, evenLaxLRaw_11]; field_simp; ring

/-- Lax factor matrix $L_i(x, t)$ (`i : Fin (2 * N)`) of Theorem 3 (`main.tex:396-399`). -/
def evenLaxL {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) : Matrix (Fin 2) (Fin 2) K :=
  evenLaxLRaw (evenLaxWeight N a i) (F i) x
theorem evenLaxL_def {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) :
    evenLaxL N a F x i = evenLaxLRaw (evenLaxWeight N a i) (F i) x := by rfl
@[simp] theorem evenLaxL_00 {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) :
    evenLaxL N a F x i 0 0 = evenLaxWeight N a i * x * F i := by rfl
@[simp] theorem evenLaxL_01 {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) :
    evenLaxL N a F x i 0 1 = -1 := by rfl
@[simp] theorem evenLaxL_10 {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) :
    evenLaxL N a F x i 1 0 = 1 := by rfl
@[simp] theorem evenLaxL_11 {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) :
    evenLaxL N a F x i 1 1 = -(evenLaxWeight N a i * x / F i) := by rfl
/-- Determinant $\det L_i = 1 - (c_i x)^2$ when `F i ≠ 0`. -/
theorem det_evenLaxL {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) (i : Fin (2 * N)) (hF : F i ≠ 0) :
    (evenLaxL N a F x i).det = 1 - (evenLaxWeight N a i * x) ^ 2 :=
  det_evenLaxLRaw _ _ _ hF

/-- Left-ordered prefix product $L_m \cdots L_1$ (`m ≤ 2 * N`) of the Lax factors. -/
def evenLaxProdLPrefix {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) : (m : ℕ) → m ≤ 2 * N → Matrix (Fin 2) (Fin 2) K
  | 0, _ => 1
  | m + 1, hm => evenLaxL N a F x ⟨m, hm⟩ * evenLaxProdLPrefix N a F x m (Nat.le_of_succ_le hm)
@[simp] theorem evenLaxProdLPrefix_zero {K : Type*} [Field K] (N : ℕ)
    (a : Fin (2 * N - 1) → K) (F : Fin (2 * N) → K) (x : K) (h0 : 0 ≤ 2 * N) :
    evenLaxProdLPrefix N a F x 0 h0 = 1 := by rfl
@[simp] theorem evenLaxProdLPrefix_succ {K : Type*} [Field K] (N : ℕ)
    (a : Fin (2 * N - 1) → K) (F : Fin (2 * N) → K) (x : K) (m : ℕ) (hm : m + 1 ≤ 2 * N) :
    evenLaxProdLPrefix N a F x (m + 1) hm =
      evenLaxL N a F x ⟨m, hm⟩ * evenLaxProdLPrefix N a F x m (Nat.le_of_succ_le hm) := by rfl

/-- Full Lax factor product $L_{2N} \cdots L_1$ of Theorem 3. -/
def evenLaxProdL {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) : Matrix (Fin 2) (Fin 2) K :=
  evenLaxProdLPrefix N a F x (2 * N) le_rfl
theorem evenLaxProdL_def {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (x : K) :
    evenLaxProdL N a F x = evenLaxProdLPrefix N a F x (2 * N) le_rfl := by rfl
/-- Specialization $L_2 L_1$ at $N = 1$. -/
theorem evenLaxProdL_one {K : Type*} [Field K] (a : Fin 1 → K) (F : Fin 2 → K) (x : K) :
    evenLaxProdL 1 a F x = evenLaxL 1 a F x 1 * evenLaxL 1 a F x 0 := by simp [evenLaxProdL_def]

/-- Spectral-shift Lax matrix $A(x, t)$ of Theorem 3 (`main.tex:380-385`). -/
def evenLaxA {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (t x : K) : Matrix (Fin 2) (Fin 2) K :=
  evenLaxShiftMat (t * x / ∏ k : Fin (2 * N), F k) * evenLaxProdL N a F x
theorem evenLaxA_def {K : Type*} [Field K] (N : ℕ) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K) (t x : K) :
    evenLaxA N a F t x =
      evenLaxShiftMat (t * x / ∏ k : Fin (2 * N), F k) * evenLaxProdL N a F x := by rfl

/-- Time-evolution Lax matrix $B(x, t)$ of Theorem 3 (`main.tex:387-391`). -/
def evenLaxB {K : Type*} [Field K] (N : ℕ) (Fbar : Fin (2 * N) → K) (t x : K) :
    Matrix (Fin 2) (Fin 2) K :=
  evenLaxShiftMat (t * x / ∏ k : Fin (2 * N), Fbar k)
theorem evenLaxB_def {K : Type*} [Field K] (N : ℕ) (Fbar : Fin (2 * N) → K) (t x : K) :
    evenLaxB N Fbar t x = evenLaxShiftMat (t * x / ∏ k : Fin (2 * N), Fbar k) := by rfl

end EvenLaxMatrices

section EvenLaxCompatibility

/-- Fundamental $2 \times 2$ intertwining identity moving a shift matrix across `evenLaxLRaw`. -/
theorem evenLaxShiftMat_mul_evenLaxLRaw {K : Type*} [Field K]
    (c F Fbar x α β : K) (hF : F ≠ 0) (hFbar : Fbar ≠ 0)
    (hα : α = c * (Fbar + F⁻¹)) (hβ : β = c * (F + Fbar⁻¹)) :
    evenLaxShiftMat (α * x) * evenLaxLRaw c F x =
      evenLaxLRaw c Fbar x * evenLaxShiftMat (β * x) := by
  subst hα hβ
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, evenLaxShiftMat_00, evenLaxShiftMat_01,
      evenLaxShiftMat_10, evenLaxShiftMat_11, evenLaxLRaw_00, evenLaxLRaw_01, evenLaxLRaw_10,
      evenLaxLRaw_11] <;> field_simp <;> ring

/-- Prefix-telescoping factorization $A(x, t) = L_{2N}(\overline{F}) \cdots L_1(\overline{F})
B(x, t)$ under `IsQP2NA6Step`. -/
theorem evenLaxA_eq_evenLaxProdL_mul_evenLaxB {K : Type*} [Field K]
    (N : ℕ) (hN : 1 ≤ N) (p t : K) (a : Fin (2 * N - 1) → K)
    (F Fbar : Fin (2 * N) → K) (ha : ∀ k, a k ≠ 0) (hF : ∀ i, F i ≠ 0)
    (hFbar : ∀ i, Fbar i ≠ 0) (hstep : IsQP2NA6Step N p t a F Fbar) (x : K) :
    evenLaxA N a F t x = evenLaxProdL N a Fbar x * evenLaxB N Fbar t x := by
  let u : ℕ → K := fun m ↦
    if hm : m < 2 * N then evenLaxWeight N a ⟨m, hm⟩ * (F ⟨m, hm⟩ + (Fbar ⟨m, hm⟩)⁻¹)
    else t / ∏ k : Fin (2 * N), F k
  have hu_succ (m : ℕ) (hm : m < 2 * N) :
      u (m + 1) = evenLaxWeight N a ⟨m, hm⟩ * (Fbar ⟨m, hm⟩ + (F ⟨m, hm⟩)⁻¹) := by
    have hsi := hstep ⟨m, hm⟩
    by_cases hm1 : m + 1 < 2 * N
    · simp only [u, dite_eq_left hm1]
      simp only [dite_eq_left hm1] at hsi
      have ha_m : a ⟨m, by omega⟩ ^ (2 * N) ≠ 0 := pow_ne_zero _ (ha _)
      rw [hsi, evenLaxWeight_eq_pow_mul_succ N ha ⟨m, hm⟩ hm1]
      field_simp [ha_m]
    · simp only [u, dite_eq_right hm1]
      simp only [dite_eq_right hm1] at hsi
      have hlast : (⟨m, hm⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hP : (∏ k : Fin (2 * N - 1), a k ^ (k.1 + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _)
      rw [hsi, hlast, evenLaxWeight_last N hN a, ← mul_div_assoc, ← mul_assoc,
        inv_mul_cancel₀ hP, one_mul]
  have hu_step (m : ℕ) (hm : m < 2 * N) :
      u (m + 1) * F ⟨m, hm⟩ = u m * Fbar ⟨m, hm⟩ := by
    rw [hu_succ m hm]; simp only [u, dite_eq_left hm]
    have hFm := hF ⟨m, hm⟩; have hFbm := hFbar ⟨m, hm⟩; field_simp
  have hu_prod (m : ℕ) (hm : m ≤ 2 * N) :
      u 0 * (∏ k : Fin m, Fbar ⟨k.1, by omega⟩) = u m * (∏ k : Fin m, F ⟨k.1, by omega⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc
        u 0 * ((∏ k : Fin m, Fbar ⟨k.1, by omega⟩) * Fbar ⟨m, hm⟩)
          = (u 0 * ∏ k : Fin m, Fbar ⟨k.1, by omega⟩) * Fbar ⟨m, hm⟩ := by ring
        _ = (u m * ∏ k : Fin m, F ⟨k.1, by omega⟩) * Fbar ⟨m, hm⟩ := by rw [ih (by omega)]
        _ = (u m * Fbar ⟨m, hm⟩) * ∏ k : Fin m, F ⟨k.1, by omega⟩ := by ring
        _ = (u (m + 1) * F ⟨m, hm⟩) * ∏ k : Fin m, F ⟨k.1, by omega⟩ := by rw [hu_step m hm]
        _ = u (m + 1) * ((∏ k : Fin m, F ⟨k.1, by omega⟩) * F ⟨m, hm⟩) := by ring
  have hu0 : u 0 = t / ∏ k : Fin (2 * N), Fbar k := by
    have hfull := hu_prod (2 * N) le_rfl
    have hPF : (∏ k : Fin (2 * N), F k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hF k
    have hPFb : (∏ k : Fin (2 * N), Fbar k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hFbar k
    have hu2N : u (2 * N) = t / ∏ k : Fin (2 * N), F k := by simp [u]
    rw [hu2N, div_mul_cancel₀ _ hPF] at hfull
    exact eq_div_of_mul_eq hPFb hfull
  have hprefix (m : ℕ) (hm : m ≤ 2 * N) :
      evenLaxShiftMat (u m * x) * evenLaxProdLPrefix N a F x m hm =
        evenLaxProdLPrefix N a Fbar x m hm * evenLaxShiftMat (u 0 * x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hum : u m = evenLaxWeight N a ⟨m, hm⟩ * (F ⟨m, hm⟩ + (Fbar ⟨m, hm⟩)⁻¹) := by
        simp only [u, dite_eq_left (show m < 2 * N by omega)]
      rw [evenLaxProdLPrefix_succ, evenLaxProdLPrefix_succ, ← Matrix.mul_assoc, evenLaxL_def,
        evenLaxShiftMat_mul_evenLaxLRaw (evenLaxWeight N a ⟨m, hm⟩) (F ⟨m, hm⟩) (Fbar ⟨m, hm⟩) x
          (u (m + 1)) (u m) (hF ⟨m, hm⟩) (hFbar ⟨m, hm⟩) (hu_succ m hm) hum,
        ← evenLaxL_def, Matrix.mul_assoc, ih (Nat.le_of_succ_le hm), Matrix.mul_assoc]
  have hfinal := hprefix (2 * N) le_rfl
  have hu2N_x : u (2 * N) * x = t * x / ∏ k : Fin (2 * N), F k := by simp [u, div_mul_eq_mul_div]
  have hu0_x : u 0 * x = t * x / ∏ k : Fin (2 * N), Fbar k := by rw [hu0, div_mul_eq_mul_div]
  rwa [hu2N_x, hu0_x, ← evenLaxProdL_def, ← evenLaxProdL_def, ← evenLaxA_def, ← evenLaxB_def]
    at hfinal

/-- **Theorem 3** (`\label{theorem:lax_n=even}`, `main.tex:376-401`): for every $N \ge 1$, every
field `K`, and every spectral value `x : K`, any solution step of $q\mathrm{P}^{(2N)}(A_6^{(1)})$
satisfies the Lax compatibility equation $B(px, t) A(x, t) = A(x, pt) B(x, t)$. -/
theorem theorem_lax_n_even {K : Type*} [Field K]
    (N : ℕ) (hN : 1 ≤ N) (p t : K) (a : Fin (2 * N - 1) → K)
    (F Fbar : Fin (2 * N) → K) (ha : ∀ k, a k ≠ 0) (hF : ∀ i, F i ≠ 0)
    (hFbar : ∀ i, Fbar i ≠ 0) (hstep : IsQP2NA6Step N p t a F Fbar) (x : K) :
    evenLaxB N Fbar t (p * x) * evenLaxA N a F t x =
      evenLaxA N a Fbar (p * t) x * evenLaxB N Fbar t x := by
  rw [evenLaxA_eq_evenLaxProdL_mul_evenLaxB N hN p t a F Fbar ha hF hFbar hstep x,
    evenLaxA_def, evenLaxB_def, show t * (p * x) = p * t * x by ring, Matrix.mul_assoc]

/-- Global-solution form of Theorem 3 on `IsQP2NA6Solution`. -/
theorem theorem_lax_n_even_solution {K : Type*} [Field K]
    (N : ℕ) (hN : 1 ≤ N) (p : K) (a : Fin (2 * N - 1) → K) (F : Fin (2 * N) → K → K)
    (ha : ∀ k, a k ≠ 0) (hF : ∀ i t, F i t ≠ 0) (hsol : IsQP2NA6Solution N p a F) (t x : K) :
    evenLaxB N (fun i ↦ F i (p * t)) t (p * x) * evenLaxA N a (fun i ↦ F i t) t x =
      evenLaxA N a (fun i ↦ F i (p * t)) (p * t) x *
        evenLaxB N (fun i ↦ F i (p * t)) t x :=
  theorem_lax_n_even N hN p t a (fun i ↦ F i t) (fun i ↦ F i (p * t)) ha (fun i ↦ hF i t)
    (fun i ↦ hF i (p * t)) (hsol t) x

/-- Exact $N = 1$ equivalence (`\label{theorem:lax_n=even}` converse): at any non-zero spectral
value `x ≠ 0` and generic point `F₁ * F₂ ≠ a₁ ^ 2`, Lax compatibility holds if and only if
`IsQP2NA6Step 1 p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂]` holds. -/
theorem theorem_lax_n_even_N1_iff {K : Type*} [Field K]
    (p t a₁ F₁ F₂ Fb₁ Fb₂ x : K) (ha₁ : a₁ ≠ 0) (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0)
    (hFb₁ : Fb₁ ≠ 0) (hFb₂ : Fb₂ ≠ 0) (hgen : F₁ * F₂ ≠ a₁ ^ 2) (hx : x ≠ 0) :
    evenLaxB 1 ![Fb₁, Fb₂] t (p * x) * evenLaxA 1 ![a₁] ![F₁, F₂] t x =
        evenLaxA 1 ![a₁] ![Fb₁, Fb₂] (p * t) x * evenLaxB 1 ![Fb₁, Fb₂] t x ↔
      IsQP2NA6Step 1 p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂] := by
  have ha : ∀ k : Fin (2 * 1 - 1), (![a₁] : Fin 1 → K) k ≠ 0 := fun k ↦ by
    fin_cases k; exact ha₁
  have hF : ∀ i : Fin (2 * 1), (![F₁, F₂] : Fin 2 → K) i ≠ 0 := fun i ↦ by
    fin_cases i <;> assumption
  have hFb : ∀ i : Fin (2 * 1), (![Fb₁, Fb₂] : Fin 2 → K) i ≠ 0 := fun i ↦ by
    fin_cases i <;> assumption
  refine ⟨fun hcompat ↦ ?_, fun hstep ↦
    theorem_lax_n_even 1 le_rfl p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂] ha hF hFb hstep x⟩
  rw [evenLaxB_def 1 ![Fb₁, Fb₂] t (p * x), evenLaxA_def 1 ![a₁] ![Fb₁, Fb₂] (p * t) x,
    show t * (p * x) = p * t * x by ring, Matrix.mul_assoc,
    evenLaxShiftMat_mul_left_iff] at hcompat
  have h11 := congrFun (congrFun hcompat 1) 1
  have h01 := congrFun (congrFun hcompat 0) 1
  have hprodF : (∏ k : Fin (2 * 1), (![F₁, F₂] : Fin 2 → K) k) = F₁ * F₂ := by
    simp [Fin.prod_univ_two]
  simp only [evenLaxA_def, evenLaxB_def, evenLaxProdL_one, hprodF, Matrix.mul_apply,
    Fin.sum_univ_two, evenLaxShiftMat_00, evenLaxShiftMat_01, evenLaxShiftMat_10,
    evenLaxShiftMat_11, evenLaxL_00, evenLaxL_01, evenLaxL_10, evenLaxL_11,
    evenLaxWeight_one_zero, evenLaxWeight_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h11 h01
  have heq1 : Fb₁ + F₁⁻¹ = (a₁ ^ 2)⁻¹ * (F₂ + Fb₂⁻¹) := by
    have h11' : x * (a₁ * (Fb₁ + F₁⁻¹) - a₁⁻¹ * (F₂ + Fb₂⁻¹)) = 0 := by
      have h11s : a₁ * x * Fb₁ + a₁ * x / F₁ = a₁⁻¹ * x * F₂ + a₁⁻¹ * x / Fb₂ := by
        linear_combination h11
      rw [← sub_eq_zero] at h11s; linear_combination h11s
    have h11'' := (mul_eq_zero.mp h11').resolve_left hx
    have h11''' : a₁ * (Fb₁ + F₁⁻¹) = a₁⁻¹ * (F₂ + Fb₂⁻¹) := sub_eq_zero.mp h11''
    have hdiv := congrArg (a₁⁻¹ * ·) h11'''
    rw [inv_mul_cancel_left₀ ha₁, ← mul_assoc, ← mul_inv, ← sq] at hdiv
    exact hdiv
  have hfac_ne : a₁ / F₁ - a₁⁻¹ * F₂ ≠ 0 := by
    intro h0; apply hgen
    have h0' : a₁ ^ 2 - F₁ * F₂ = 0 := by
      field_simp at h0; linear_combination h0
    exact (sub_eq_zero.mp h0').symm
  have heq2 : Fb₂ + F₂⁻¹ = a₁ * t / (F₁ * F₂) := by
    have hFb1_val : Fb₁ = (a₁ ^ 2)⁻¹ * (F₂ + Fb₂⁻¹) - F₁⁻¹ := eq_sub_of_add_eq heq1
    have h01' : x ^ 2 * (a₁ / F₁ - a₁⁻¹ * F₂) *
        (t / (F₁ * F₂) - a₁⁻¹ * (Fb₂ + F₂⁻¹)) = 0 := by
      rw [hFb1_val] at h01
      field_simp at h01 ⊢
      linear_combination h01
    have h01'' := (mul_eq_zero.mp h01').resolve_left (mul_ne_zero (pow_ne_zero 2 hx) hfac_ne)
    have h01''' : t / (F₁ * F₂) = a₁⁻¹ * (Fb₂ + F₂⁻¹) := sub_eq_zero.mp h01''
    have hmul := congrArg (a₁ * ·) h01'''
    rw [mul_inv_cancel_left₀ ha₁, ← mul_div_assoc] at hmul
    exact hmul.symm
  rw [isQP2NA6Step_iff]
  intro i; fin_cases i
  · simpa [Nat.reduceMul, Nat.reduceSub] using heq1
  · simpa [Nat.reduceMul, Nat.reduceSub, Fin.prod_univ_two] using heq2

/-- Universal spectral-parameter form of the $N = 1$ equivalence. -/
theorem theorem_lax_n_even_N1_forall_iff {K : Type*} [Field K]
    (p t a₁ F₁ F₂ Fb₁ Fb₂ : K) (ha₁ : a₁ ≠ 0) (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0)
    (hFb₁ : Fb₁ ≠ 0) (hFb₂ : Fb₂ ≠ 0) (hgen : F₁ * F₂ ≠ a₁ ^ 2) :
    (∀ x : K, evenLaxB 1 ![Fb₁, Fb₂] t (p * x) * evenLaxA 1 ![a₁] ![F₁, F₂] t x =
        evenLaxA 1 ![a₁] ![Fb₁, Fb₂] (p * t) x * evenLaxB 1 ![Fb₁, Fb₂] t x) ↔
      IsQP2NA6Step 1 p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂] :=
  ⟨fun h ↦ (theorem_lax_n_even_N1_iff p t a₁ F₁ F₂ Fb₁ Fb₂ 1 ha₁ hF₁ hF₂ hFb₁ hFb₂ hgen
      one_ne_zero).mp (h 1),
   fun hstep x ↦ theorem_lax_n_even 1 le_rfl p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂]
     (fun k ↦ by fin_cases k; exact ha₁) (fun i ↦ by fin_cases i <;> assumption)
     (fun i ↦ by fin_cases i <;> assumption) hstep x⟩

/-- Birational Lax compatibility on `RatFun K (EvenVar N)` for the shift
$\hat{T}_0 = \pi^{-2N}$ of `evenBiratRep` (`N ≥ 1`). -/
theorem theorem_lax_n_even_birational (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (x : RatFun K (EvenVar N)) :
    let τ := evenBiratRep K N hN (tHat0Gen (2 * N))
    let p := (evenQ K N ^ (2 * N))⁻¹
    let t := -evenB K N
    let a : Fin (2 * N - 1) → RatFun K (EvenVar N) := fun k ↦ evenA K N ⟨k.1 + 1, by omega⟩
    let Fbar : Fin (2 * N) → RatFun K (EvenVar N) := fun i ↦ τ (evenF K N i)
    evenLaxB N Fbar t (p * x) * evenLaxA N a (evenF K N) t x =
      evenLaxA N a Fbar (p * t) x * evenLaxB N Fbar t x := by
  intro τ p t a Fbar
  have hsym := (theorem_symmetry_n_even K N hN).1
  exact theorem_lax_n_even N hN p t a (evenF K N) Fbar
    (fun k ↦ evenA_ne_zero K N _) (fun i ↦ evenF_ne_zero K N i)
    (fun i ↦ EmbeddingLike.map_ne_zero_iff.mpr (evenF_ne_zero K N i)) hsym x

/-- Birational Lax compatibility at $N = 1$ for `evenBiratRepN1` and $\hat{T}_0 = (r w_1)^{-2}$. -/
theorem theorem_lax_n_even_birational_N1 (K : Type*) [Field K] (x : RatFun K (EvenVar 1)) :
    let τ := evenBiratRepN1 K
      (((ExtendedAffineA1ProdA1Group.r * ExtendedAffineA1ProdA1Group.w 1) ^ 2)⁻¹)
    let p := (evenQ K 1 ^ 2)⁻¹
    let t := -evenB K 1
    let a : Fin 1 → RatFun K (EvenVar 1) := fun _ ↦ evenA K 1 1
    let Fbar : Fin 2 → RatFun K (EvenVar 1) := fun i ↦ τ (evenF K 1 i)
    evenLaxB 1 Fbar t (p * x) * evenLaxA 1 a (evenF K 1) t x =
      evenLaxA 1 a Fbar (p * t) x * evenLaxB 1 Fbar t x := by
  intro τ p t a Fbar
  have hsym := (theorem_symmetry_n_even_N1 K).1
  exact theorem_lax_n_even 1 le_rfl p t a (evenF K 1) Fbar
    (fun _ ↦ evenA_ne_zero K 1 1) (fun i ↦ evenF_ne_zero K 1 i)
    (fun i ↦ EmbeddingLike.map_ne_zero_iff.mpr (evenF_ne_zero K 1 i)) hsym x

end EvenLaxCompatibility

section EvenPeriodicLaxDerivation

/-- Diagonal gauge matrix $\mathrm{diag}(\omega_0^{-2}, 1)$
(`main.tex:1764-1766, 1865-1867`). -/
def evenGaugeMat {K : Type*} [Field K] (ω₀ : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => (ω₀ ^ 2)⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
@[simp] theorem evenGaugeMat_00 {K : Type*} [Field K] (ω₀ : K) :
    evenGaugeMat ω₀ 0 0 = (ω₀ ^ 2)⁻¹ := by rfl
@[simp] theorem evenGaugeMat_01 {K : Type*} [Field K] (ω₀ : K) :
    evenGaugeMat ω₀ 0 1 = 0 := by rfl
@[simp] theorem evenGaugeMat_10 {K : Type*} [Field K] (ω₀ : K) :
    evenGaugeMat ω₀ 1 0 = 0 := by rfl
@[simp] theorem evenGaugeMat_11 {K : Type*} [Field K] (ω₀ : K) :
    evenGaugeMat ω₀ 1 1 = 1 := by rfl

/-- Gauged Lax column vector $\Phi = \mathrm{diag}(\omega_0^{-2}, 1) \phi(0, \dots, 0)$
(`main.tex:1763-1767, 1864-1868`). -/
def evenPhi {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (φ : LatticeCoord n → Fin 2 → K) : Fin 2 → K :=
  evenGaugeMat (absOmega S 0) *ᵥ φ (staircaseCoord 0)
theorem evenPhi_def {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (φ : LatticeCoord n → Fin 2 → K) :
    evenPhi S φ = evenGaugeMat (absOmega S 0) *ᵥ φ (staircaseCoord 0) := by rfl

/-- Spectral variable $x = \bigl(\prod_{k=1}^{n} r_k\bigr)^{-1} \mu$
(`main.tex:1768, 1869`). -/
def evenSpectralX {K : Type*} [Field K] {n : ℕ} (r : Fin n → K) (μ : K) : K :=
  (∏ k : Fin n, r k)⁻¹ * μ
theorem evenSpectralX_def {K : Type*} [Field K] {n : ℕ} (r : Fin n → K) (μ : K) :
    evenSpectralX r μ = (∏ k : Fin n, r k)⁻¹ * μ := by rfl
/-- Scaling property of `evenSpectralX` under uniform scaling `r ↦ c • r`. -/
theorem evenSpectralX_scale {K : Type*} [Field K] {n : ℕ} (c : K) (r : Fin n → K) (μ : K) :
    evenSpectralX (fun k ↦ c * r k) μ = (c ^ n)⁻¹ * evenSpectralX r μ := by
  simp only [evenSpectralX_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_inv, mul_assoc]

/-- Gauged spatial-shift matrix of $T_{i+1}(\Phi)$ (`main.tex:1778-1783, 1879-1884`). -/
def evenShiftSpatialMat {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (i : Fin n) : Matrix (Fin 2) (Fin 2) K :=
  evenLaxLRaw (μ / S.alpha i 0) (absOmega S 0 / absOmega (stateShiftT i.succ S) 0) 1
@[simp] theorem evenShiftSpatialMat_00 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (i : Fin n) :
    evenShiftSpatialMat S μ i 0 0 =
      μ / S.alpha i 0 * 1 * (absOmega S 0 / absOmega (stateShiftT i.succ S) 0) := by rfl
@[simp] theorem evenShiftSpatialMat_01 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (i : Fin n) : evenShiftSpatialMat S μ i 0 1 = -1 := by rfl
@[simp] theorem evenShiftSpatialMat_10 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (i : Fin n) : evenShiftSpatialMat S μ i 1 0 = 1 := by rfl
@[simp] theorem evenShiftSpatialMat_11 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (i : Fin n) :
    evenShiftSpatialMat S μ i 1 1 =
      -(μ / S.alpha i 0 * 1 / (absOmega S 0 / absOmega (stateShiftT i.succ S) 0)) := by rfl

/-- Gauged zeroth-shift matrix of $T_0(\Phi)$ (`main.tex:1785-1790, 1886-1890`). -/
def evenShiftZeroMat {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K) :
    Matrix (Fin 2) (Fin 2) K :=
  evenLaxShiftMat (-(μ * S.kappa 0 * absOmega S 0 / absOmega (stateShiftT 0 S) 0))
@[simp] theorem evenShiftZeroMat_00 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K) :
    evenShiftZeroMat S μ 0 0 =
      -(μ * S.kappa 0 * absOmega S 0 / absOmega (stateShiftT 0 S) 0) := by rfl
@[simp] theorem evenShiftZeroMat_01 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K) :
    evenShiftZeroMat S μ 0 1 = -1 := by rfl
@[simp] theorem evenShiftZeroMat_10 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K) :
    evenShiftZeroMat S μ 1 0 = 1 := by rfl
@[simp] theorem evenShiftZeroMat_11 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K) :
    evenShiftZeroMat S μ 1 1 = 0 := by rfl

private lemma coordSum_staircaseCoord_zero {n : ℕ} :
    coordSum (staircaseCoord (0 : Fin (n + 1))) = 0 := by
  simp [coordSum_def, spatialSum_def, staircaseCoord_def]

/-- Single spatial-shift Lax equation for $\Phi$ (`main.tex:1778-1783, 1879-1884`). -/
theorem evenPhi_stateShiftT_succ {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (φ : LatticeCoord n → Fin 2 → K) (hlam : S.lam0 = 1) (hU : ∀ x, S.U x ≠ 0)
    (hLax : IsABSLaxSolution S μ φ) (i : Fin n) :
    evenPhi (stateShiftT i.succ S) (laxShiftT i.succ φ) =
      evenShiftSpatialMat S μ i *ᵥ evenPhi S φ := by
  have hLax1 := (isABSLaxSolution_iff S μ φ).mp hLax |>.1
  rw [evenPhi_def, evenPhi_def, laxShiftT_succ, hLax1 i (staircaseCoord 0),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hU0 : S.U (staircaseCoord 0) ≠ 0 := hU _
  have hUi : S.U (shiftSpatial i (staircaseCoord 0)) ≠ 0 := hU _
  have hlam0 : S.lam (coordSum (staircaseCoord (0 : Fin (n + 1)))) = 1 := by
    rw [coordSum_staircaseCoord_zero, ABSState.lam_zero, hlam]
  have hx0 : (staircaseCoord (0 : Fin (n + 1))).1 i = 0 := by simp [staircaseCoord_def]
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, evenGaugeMat_00, evenGaugeMat_01,
      evenGaugeMat_10, evenGaugeMat_11, absLaxMatSpatial_00, absLaxMatSpatial_01,
      absLaxMatSpatial_10, absLaxMatSpatial_11, evenShiftSpatialMat_00, evenShiftSpatialMat_01,
      evenShiftSpatialMat_10, evenShiftSpatialMat_11, absOmega_def, stateShiftT_succ_U,
      hlam0, hx0] <;> (field_simp [hU0, hUi]; ring)

/-- Single zeroth-shift Lax equation for $\Phi$ (`main.tex:1785-1790, 1886-1890`). -/
theorem evenPhi_stateShiftT_zero {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) (μ : K)
    (φ : LatticeCoord n → Fin 2 → K) (hlam : S.lam0 = 1) (hU : ∀ x, S.U x ≠ 0)
    (hLax : IsABSLaxSolution S μ φ) :
    evenPhi (stateShiftT 0 S) (laxShiftT 0 φ) = evenShiftZeroMat S μ *ᵥ evenPhi S φ := by
  have hLax2 := (isABSLaxSolution_iff S μ φ).mp hLax |>.2
  rw [evenPhi_def, evenPhi_def, laxShiftT_zero, hLax2 (staircaseCoord 0),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hU0 : S.U (staircaseCoord 0) ≠ 0 := hU _
  have hU0' : S.U (shiftZero (staircaseCoord 0)) ≠ 0 := hU _
  have hlam0 : S.lam (coordSum (staircaseCoord (0 : Fin (n + 1)))) = 1 := by
    rw [coordSum_staircaseCoord_zero, ABSState.lam_zero, hlam]
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, evenGaugeMat_00, evenGaugeMat_01,
      evenGaugeMat_10, evenGaugeMat_11, absLaxMatZero_00, absLaxMatZero_01,
      absLaxMatZero_10, absLaxMatZero_11, evenShiftZeroMat_00, evenShiftZeroMat_01,
      evenShiftZeroMat_10, evenShiftZeroMat_11, absOmega_def, stateShiftT_zero_U,
      staircaseCoord_snd, hlam0] <;> (field_simp [hU0, hU0']; ring)

/-- Prefix composition $T_m \cdots T_1$ of spatial shift operators on `ABSState K n`. -/
def evenStaircaseState {K : Type*} [Field K] {n : ℕ} (S : ABSState K n) :
    (m : ℕ) → m ≤ n → ABSState K n
  | 0, _ => S
  | m + 1, hm => stateShiftT (⟨m, hm⟩ : Fin n).succ (evenStaircaseState S m (Nat.le_of_succ_le hm))
/-- Prefix composition $T_m \cdots T_1$ of spatial shift operators on `φ`. -/
def evenStaircasePhi {K : Type*} {n : ℕ} (φ : LatticeCoord n → Fin 2 → K) :
    (m : ℕ) → m ≤ n → LatticeCoord n → Fin 2 → K
  | 0, _ => φ
  | m + 1, hm => laxShiftT (⟨m, hm⟩ : Fin n).succ (evenStaircasePhi φ m (Nat.le_of_succ_le hm))
@[simp] theorem evenStaircaseState_zero {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (h0 : 0 ≤ n) : evenStaircaseState S 0 h0 = S := by rfl
@[simp] theorem evenStaircaseState_succ {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (m : ℕ) (hm : m + 1 ≤ n) :
    evenStaircaseState S (m + 1) hm =
      stateShiftT (⟨m, hm⟩ : Fin n).succ (evenStaircaseState S m (Nat.le_of_succ_le hm)) := by rfl
@[simp] theorem evenStaircasePhi_zero {K : Type*} {n : ℕ} (φ : LatticeCoord n → Fin 2 → K)
    (h0 : 0 ≤ n) : evenStaircasePhi φ 0 h0 = φ := by rfl
@[simp] theorem evenStaircasePhi_succ {K : Type*} {n : ℕ} (φ : LatticeCoord n → Fin 2 → K)
    (m : ℕ) (hm : m + 1 ≤ n) :
    evenStaircasePhi φ (m + 1) hm =
      laxShiftT (⟨m, hm⟩ : Fin n).succ (evenStaircasePhi φ m (Nat.le_of_succ_le hm)) := by rfl

private lemma evenStaircaseState_alpha {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (m : ℕ) (hm : m ≤ n) (j : Fin n) (l : ℤ) :
    (evenStaircaseState S m hm).alpha j l = if j.1 < m then S.alpha j (l + 1) else S.alpha j l := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [evenStaircaseState_succ, stateShiftT_succ_alpha, ih (Nat.le_of_succ_le hm),
      ih (Nat.le_of_succ_le hm)]
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega

private lemma evenStaircaseState_kappa {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (m : ℕ) (hm : m ≤ n) (l : ℤ) :
    (evenStaircaseState S m hm).kappa l = S.kappa l := by
  induction m with
  | zero => rfl
  | succ m ih => rw [evenStaircaseState_succ, stateShiftT_succ_kappa, ih (Nat.le_of_succ_le hm)]

private lemma evenStaircaseState_lam0 {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (m : ℕ) (hm : m ≤ n) :
    (evenStaircaseState S m hm).lam0 = if Even m then S.lam0 else S.lam0⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [evenStaircaseState_succ, stateShiftT_succ_lam0, ih (Nat.le_of_succ_le hm)]
    by_cases he : Even m <;> simp [he, Nat.even_add_one]

private lemma evenStaircaseState_U {K : Type*} [Field K] {n : ℕ} (S : ABSState K n)
    (m : ℕ) (hm : m ≤ n) (x : LatticeCoord n) :
    (evenStaircaseState S m hm).U x =
      S.U (fun j : Fin n ↦ if j.1 < m then x.1 j + 1 else x.1 j, x.2) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [evenStaircaseState_succ, stateShiftT_succ_U, ih (Nat.le_of_succ_le hm)]
    refine congrArg S.U (Prod.ext (funext fun j ↦ ?_) rfl)
    simp only [shiftSpatial_fst, Fin.ext_iff]; split_ifs <;> first | rfl | omega

private lemma evenStaircasePhi_apply {K : Type*} {n : ℕ} (φ : LatticeCoord n → Fin 2 → K)
    (m : ℕ) (hm : m ≤ n) (x : LatticeCoord n) :
    evenStaircasePhi φ m hm x =
      φ (fun j : Fin n ↦ if j.1 < m then x.1 j + 1 else x.1 j, x.2) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [evenStaircasePhi_succ, laxShiftT_succ, ih (Nat.le_of_succ_le hm)]
    refine congrArg φ (Prod.ext (funext fun j ↦ ?_) rfl)
    simp only [shiftSpatial_fst, Fin.ext_iff]; split_ifs <;> first | rfl | omega

private lemma isABSLaxSolution_evenStaircase {K : Type*} [Field K] {n : ℕ}
    (S : ABSState K n) (μ : K) (φ : LatticeCoord n → Fin 2 → K) (hLax : IsABSLaxSolution S μ φ)
    (m : ℕ) (hm : m ≤ n) :
    IsABSLaxSolution (evenStaircaseState S m hm) μ (evenStaircasePhi φ m hm) := by
  induction m with
  | zero => exact hLax
  | succ m ih =>
    rw [evenStaircaseState_succ, evenStaircasePhi_succ, isABSLaxSolution_laxShiftT_iff]
    exact ih (Nat.le_of_succ_le hm)

/-- Spectral shift operator $T_x = T_0 T_{2N} \cdots T_1$ on `ABSState K (2 * N)`
(`main.tex:1769, 1870`). -/
def evenShiftTxState {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N)) :
    ABSState K (2 * N) :=
  stateShiftT 0 (evenStaircaseState S (2 * N) le_rfl)
/-- Spectral shift operator $T_x = T_0 T_{2N} \cdots T_1$ on the Lax vector `φ`. -/
def evenShiftTxPhi {K : Type*} {N : ℕ} (φ : LatticeCoord (2 * N) → Fin 2 → K) :
    LatticeCoord (2 * N) → Fin 2 → K :=
  laxShiftT 0 (evenStaircasePhi φ (2 * N) le_rfl)
theorem evenShiftTxState_def {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N)) :
    evenShiftTxState S = stateShiftT 0 (evenStaircaseState S (2 * N) le_rfl) := by rfl
theorem evenShiftTxPhi_def {K : Type*} {N : ℕ} (φ : LatticeCoord (2 * N) → Fin 2 → K) :
    evenShiftTxPhi φ = laxShiftT 0 (evenStaircasePhi φ (2 * N) le_rfl) := by rfl
@[simp] theorem evenShiftTxState_alpha {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N))
    (j : Fin (2 * N)) (l : ℤ) : (evenShiftTxState S).alpha j l = S.alpha j (l + 1) := by
  rw [evenShiftTxState_def, stateShiftT_zero_alpha, evenStaircaseState_alpha, ite_eq_left j.2]
@[simp] theorem evenShiftTxState_kappa {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N))
    (l : ℤ) : (evenShiftTxState S).kappa l = S.kappa (l + 1) := by
  rw [evenShiftTxState_def, stateShiftT_zero_kappa, evenStaircaseState_kappa]
@[simp] theorem evenShiftTxState_lam0 {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N)) :
    (evenShiftTxState S).lam0 = S.lam0⁻¹ := by
  rw [evenShiftTxState_def, stateShiftT_zero_lam0, evenStaircaseState_lam0,
    ite_eq_left (even_two_mul N)]
@[simp] theorem evenShiftTxState_U {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N))
    (x : LatticeCoord (2 * N)) : (evenShiftTxState S).U x = S.U (shiftAll x) := by
  rw [evenShiftTxState_def, stateShiftT_zero_U, evenStaircaseState_U]
  exact congrArg S.U (Prod.ext (funext fun j ↦ by simp [j.2]) (by simp))
@[simp] theorem evenShiftTxPhi_apply {K : Type*} {N : ℕ} (φ : LatticeCoord (2 * N) → Fin 2 → K)
    (x : LatticeCoord (2 * N)) : evenShiftTxPhi φ x = φ (shiftAll x) := by
  rw [evenShiftTxPhi_def, laxShiftT_zero, evenStaircasePhi_apply]
  exact congrArg φ (Prod.ext (funext fun j ↦ by simp [j.2]) (by simp))
/-- Under $(1, \dots, 1)$-periodicity, $T_x$ fixes $U$ pointwise (`main.tex:1816, 1923`). -/
theorem evenShiftTxState_U_of_periodic {K : Type*} [Field K] {N : ℕ} {S : ABSState K (2 * N)}
    (hP : IsPeriodicABS S) : (evenShiftTxState S).U = S.U :=
  funext fun x ↦ by rw [evenShiftTxState_U, (isPeriodicABS_iff S).mp hP x]

private lemma stateActPi_pow_apply {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (S : ABSState K n) : stateAct hn (piGen n ^ m) S = (stateActPi hn ^ m) S := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ, stateAct_mul, stateAct_piGen, ih, Equiv.Perm.coe_mul,
      Function.comp_apply]

private lemma stateActPi_pow_n_alpha {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (S : ABSState K n) (j : Fin n) (l : ℤ) :
    ((stateActPi hn ^ n) S).alpha j l = S.alpha j (l + 1) := by
  have hpow (m : ℕ) (hm : m ≤ n) : ∀ (j : Fin n) (l : ℤ),
      ((stateActPi hn ^ m) S).alpha j l =
        if hjm : j.1 + m < n then S.alpha ⟨j.1 + m, hjm⟩ l
        else S.alpha ⟨j.1 + m - n, by omega⟩ (l + 1) := by
    induction m with
    | zero => intro j l; simp [j.2]
    | succ m ih =>
      intro j l
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, stateActPi_alpha]
      by_cases hj1 : j.1 + 1 < n
      · rw [dite_eq_left hj1, ih (by omega)]
        by_cases hjm : j.1 + 1 + m < n
        · rw [dite_eq_left hjm, dite_eq_left (by omega)]
          exact congrArg (fun p ↦ S.alpha p l) (Fin.ext (by dsimp; omega))
        · rw [dite_eq_right hjm, dite_eq_right (by omega)]
          exact congrArg (fun p ↦ S.alpha p (l + 1)) (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right hj1, ih (by omega), dite_eq_left (by dsimp; omega),
          dite_eq_right (by omega)]
        exact congrArg (fun p ↦ S.alpha p (l + 1)) (Fin.ext (by dsimp; omega))
  rw [hpow n le_rfl j l, dite_eq_right (by omega)]
  exact congrArg (fun p ↦ S.alpha p (l + 1)) (Fin.ext (by dsimp; omega))

private lemma stateActPi_pow_kappa {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (S : ABSState K n) (l : ℤ) : ((stateActPi hn ^ m) S).kappa l = S.kappa l := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, stateActPi_kappa, ih]

private lemma stateActPi_pow_lam0 {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (S : ABSState K n) :
    ((stateActPi hn ^ m) S).lam0 = if Even m then S.lam0 else S.lam0⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, stateActPi_lam0, ih]
    by_cases he : Even m <;> simp [he, Nat.even_add_one]

private lemma stateActPi_pow_U {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) (S : ABSState K n) (x : LatticeCoord n) :
    ((stateActPi hn ^ m) S).U x = S.U ((latticePi hn ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, stateActPi_U, ih,
      Equiv.Perm.coe_mul, Function.comp_apply]

/-- Remark (`main.tex:1845-1848`): $T_x = \hat{T}_0^{-1} T_0$ on `ABSState K (2 * N)`. -/
theorem evenShiftTxState_eq_stateAct_inv_tHat0Gen_comp_zero {K : Type*} [Field K]
    {N : ℕ} (hN : 1 ≤ N) (S : ABSState K (2 * N)) :
    stateAct (by omega) (tHat0Gen (2 * N))⁻¹ (stateShiftT 0 S) = evenShiftTxState S := by
  rw [tHat0Gen_def, inv_inv, stateActPi_pow_apply]
  refine ABSState.ext (funext fun j ↦ funext fun l ↦ ?_) (funext fun l ↦ ?_) ?_ (funext fun x ↦ ?_)
  · rw [stateActPi_pow_n_alpha, stateShiftT_zero_alpha, evenShiftTxState_alpha]
  · rw [stateActPi_pow_kappa, stateShiftT_zero_kappa, evenShiftTxState_kappa]
  · rw [stateActPi_pow_lam0, ite_eq_left (even_two_mul N), stateShiftT_zero_lam0,
      evenShiftTxState_lam0]
  · rw [stateActPi_pow_U, stateShiftT_zero_U, latticePi_pow_n_apply, evenShiftTxState_U]
    exact congrArg S.U (Prod.ext (funext fun _ ↦ by simp) (by simp))

/-- Remark (`main.tex:1845-1848`): $T_x = \hat{T}_0^{-1} T_0$ on the Lax vector `φ`. -/
theorem evenShiftTxPhi_eq_laxAct_inv_tHat0Gen_comp_zero {K : Type*} [Field K]
    {N : ℕ} (hN : 1 ≤ N) (B : ABSLaxBundle K (2 * N)) :
    (laxAct (by omega) (tHat0Gen (2 * N))⁻¹
      { B with S := stateShiftT 0 B.S, φ := laxShiftT 0 B.φ,
               hU := fun x ↦ by rw [stateShiftT_zero_U]; exact B.hU (shiftZero x) }).φ =
      evenShiftTxPhi B.φ := by
  have hpow (m : ℕ) (C : ABSLaxBundle K (2 * N)) :
      (laxAct (by omega) (piGen (2 * N) ^ m) C).φ = fun x ↦ C.φ ((latticePi (by omega) ^ m) x) := by
    induction m generalizing C with
    | zero => funext x; simp
    | succ m ih =>
      rw [pow_succ', laxAct_mul, laxAct_piGen, ih]
      funext x; simp [pow_succ']
  rw [tHat0Gen_def, inv_inv, hpow]
  funext x; dsimp only; rw [laxShiftT_zero, latticePi_pow_n_apply, evenShiftTxPhi_apply]
  exact congrArg B.φ (Prod.ext (funext fun _ ↦ by simp) (by simp))

/-- Parameter action of $T_x$ (`main.tex:1815-1821, 1919`): $T_x$ fixes $(a, b, q, f)$ and maps
$x \mapsto q^{-2N} x$. -/
theorem isPeriodicParam_evenShiftTxState {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N)} (hP : IsPeriodicABS S) {q κ₀ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hq : q ≠ 0) (μ : K) :
    IsPeriodicParam (by omega) (evenShiftTxState S) q (q ^ (-((2 * N : ℕ) : ℤ)) * κ₀)
        (fun j ↦ q * r j) a ∧
      (∏ j : Fin (2 * N), q * r j) * (q ^ (-((2 * N : ℕ) : ℤ)) * κ₀) =
        (∏ j : Fin (2 * N), r j) * κ₀ ∧
      evenSpectralX (fun j ↦ q * r j) μ = (q ^ (2 * N))⁻¹ * evenSpectralX r μ ∧
      (∀ j : Fin (2 * N + 1), absOmega (evenShiftTxState S) j = absOmega S j) := by
  obtain ⟨hr, hα, hκ, ha0, hai⟩ := (isPeriodicParam_iff (by omega) S q κ₀ r a).mp hp
  rw [isPeriodicParam_iff]
  refine ⟨⟨fun j ↦ mul_ne_zero hq (hr j), fun j l ↦ ?_, fun l ↦ ?_, ?_, fun k ↦ ?_⟩,
    ?_, evenSpectralX_scale q r μ,
    fun j ↦ by rw [absOmega_def, absOmega_def, evenShiftTxState_U, (isPeriodicABS_iff S).mp hP]⟩
  · rw [evenShiftTxState_alpha, hα j (l + 1), mul_pow, ← mul_assoc, ← zpow_natCast q (2 * N),
      ← zpow_add₀ hq]
    congr 2; ring
  · rw [evenShiftTxState_kappa, hκ (l + 1), ← mul_assoc, ← zpow_add₀ hq]
    congr 2; ring
  · rw [ha0, mul_left_comm q q (r _), mul_div_mul_left _ _ hq]
  · rw [hai k, mul_div_mul_left _ _ hq]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      _root_.zpow_neg, zpow_natCast]
    have hqn : q ^ (2 * N) ≠ 0 := pow_ne_zero _ hq
    field_simp

/-- Parameter action of $T_0$ (`main.tex:1823-1825, 1920`): $T_0$ fixes $(a, q, x)$ and maps
$b \mapsto q^{-2N} b$. -/
theorem isPeriodicParam_stateShiftT_zero {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N)} {q κ₀ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hq : q ≠ 0) :
    IsPeriodicParam (by omega) (stateShiftT 0 S) q (q ^ (-((2 * N : ℕ) : ℤ)) * κ₀) r a ∧
      (∏ j : Fin (2 * N), r j) * (q ^ (-((2 * N : ℕ) : ℤ)) * κ₀) =
        (q ^ (2 * N))⁻¹ * ((∏ j : Fin (2 * N), r j) * κ₀) := by
  obtain ⟨hr, hα, hκ, ha0, hai⟩ := (isPeriodicParam_iff (by omega) S q κ₀ r a).mp hp
  rw [isPeriodicParam_iff]
  refine ⟨⟨hr, fun j l ↦ by rw [stateShiftT_zero_alpha, hα], fun l ↦ ?_, ha0, hai⟩, ?_⟩
  · rw [stateShiftT_zero_kappa, hκ (l + 1), ← mul_assoc, ← zpow_add₀ hq]
    congr 2; ring
  · rw [_root_.zpow_neg, zpow_natCast]; ring

/-- Remark (`main.tex:1838-1844`): $\hat{T}_0 = \pi^{-2N}$ maps $r_k \mapsto q^{-1} r_k$, fixes
$(a, q)$, maps $b \mapsto q^{-2N} b$ (matching $T_0$), and maps $x \mapsto q^{2N} x$. -/
theorem isPeriodicParam_stateAct_tHat0Gen {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N)} {q κ₀ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hq : q ≠ 0) (μ : K) :
    IsPeriodicParam (by omega) (stateAct (by omega) (tHat0Gen (2 * N)) S) q κ₀
        (fun j ↦ q⁻¹ * r j) a ∧
      (∏ j : Fin (2 * N), q⁻¹ * r j) * κ₀ =
        (q ^ (2 * N))⁻¹ * ((∏ j : Fin (2 * N), r j) * κ₀) ∧
      evenSpectralX (fun j ↦ q⁻¹ * r j) μ = q ^ (2 * N) * evenSpectralX r μ := by
  have hα_inv (j : Fin (2 * N)) (l : ℤ) :
      (stateAct (by omega) (tHat0Gen (2 * N)) S).alpha j l = S.alpha j (l - 1) := by
    have h := stateActPi_pow_n_alpha (by omega) (stateAct (by omega) (tHat0Gen (2 * N)) S) j (l - 1)
    rw [sub_add_cancel, ← stateActPi_pow_apply (by omega), ← stateAct_mul, tHat0Gen_def,
      inv_mul_cancel, stateAct_one] at h
    exact h.symm
  have hκ_inv (l : ℤ) : (stateAct (by omega) (tHat0Gen (2 * N)) S).kappa l = S.kappa l := by
    have h := stateActPi_pow_kappa (by omega) (2 * N) (stateAct (by omega) (tHat0Gen (2 * N)) S) l
    rw [← stateActPi_pow_apply (by omega), ← stateAct_mul, tHat0Gen_def, inv_mul_cancel,
      stateAct_one] at h
    exact h.symm
  obtain ⟨hr, hα, hκ, ha0, hai⟩ := (isPeriodicParam_iff (by omega) S q κ₀ r a).mp hp
  rw [isPeriodicParam_iff]
  refine ⟨⟨fun j ↦ mul_ne_zero (inv_ne_zero hq) (hr j), fun j l ↦ ?_, fun l ↦ ?_, ?_,
      fun k ↦ ?_⟩, ?_, ?_⟩
  · rw [hα_inv, hα, mul_pow, inv_pow, ← mul_assoc, ← zpow_natCast q (2 * N), ← _root_.zpow_neg,
      ← zpow_add₀ hq]
    congr 2; ring
  · rw [hκ_inv, hκ]
  · rw [ha0, mul_left_comm q q⁻¹ (r _), mul_div_mul_left _ _ (inv_ne_zero hq)]
  · rw [hai k, mul_div_mul_left _ _ (inv_ne_zero hq)]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    ring
  · rw [evenSpectralX_scale q⁻¹ r μ, inv_pow, inv_inv]

private lemma prod_weighted_ratio_asc {K : Type*} [Field K] {n : ℕ}
    (m : ℕ) (hm : m < n) (r : Fin n → K) (hr : ∀ j, r j ≠ 0) :
    (∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (k.1 + 1)) =
      r ⟨m, hm⟩ ^ (m + 1) / (∏ k : Fin (m + 1), r ⟨k.1, by omega⟩) := by
  induction m with
  | zero => simp [div_self (hr ⟨0, hm⟩)]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega),
      Fin.prod_univ_castSucc (n := m + 1) (fun k : Fin (m + 2) ↦ r ⟨k.1, by omega⟩)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hrm := hr ⟨m, by omega⟩; have hrm1 := hr ⟨m + 1, hm⟩
    have hP : (∏ k : Fin (m + 1), r ⟨k.1, by omega⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr _
    rw [pow_succ (r ⟨m + 1, hm⟩) (m + 1), div_pow]; field_simp [hrm, hrm1, hP]

/-- Periodic-parameter identification $\mu / r_i^{2N} = c_i x$ (`main.tex:1794-1805, 1909-1915`). -/
theorem evenLaxWeight_of_periodicParam {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {r a : Fin (2 * N) → K} (hr : ∀ j, r j ≠ 0)
    (hai : ∀ k : Fin (2 * N - 1), a ⟨k.1 + 1, by omega⟩ = r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩)
    (μ : K) (i : Fin (2 * N)) :
    μ / r i ^ (2 * N) =
      evenLaxWeight N (fun k ↦ a ⟨k.1 + 1, by omega⟩) i * evenSpectralX r μ := by
  let a' : Fin (2 * N - 1) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
  have ha' : ∀ k, a' k ≠ 0 := fun k ↦ by
    dsimp only [a']; rw [hai k]; exact div_ne_zero (hr _) (hr _)
  have hw : ∀ (d : ℕ) (hd : d < 2 * N),
      evenLaxWeight N a' ⟨2 * N - 1 - d, by omega⟩ =
        (∏ k : Fin (2 * N), r k) / r ⟨2 * N - 1 - d, by omega⟩ ^ (2 * N) := by
    intro d; induction d with
    | zero =>
      intro _
      have hidx0 : (⟨2 * N - 1 - 0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ :=
        Fin.ext (Nat.sub_zero _)
      rw [hidx0, evenLaxWeight_last N hN a']
      have hpr := prod_weighted_ratio_asc (2 * N - 1) (by omega) r hr
      have hcongr : (∏ k : Fin (2 * N - 1), a' k ^ (k.1 + 1)) =
          ∏ k : Fin (2 * N - 1), (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (k.1 + 1) :=
        Finset.prod_congr rfl fun k _ ↦ by simp only [a', hai k]
      have hprod_eq : (∏ k : Fin (2 * N - 1 + 1), r ⟨k.1, by omega⟩) = ∏ k : Fin (2 * N), r k :=
        Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
      rw [hcongr, hpr, hprod_eq, inv_div, show 2 * N - 1 + 1 = 2 * N by omega]
    | succ d ih =>
      intro hd
      have hlt : 2 * N - 1 - (d + 1) + 1 < 2 * N := by omega
      have hstep := evenLaxWeight_eq_pow_mul_succ N ha' ⟨2 * N - 1 - (d + 1), by omega⟩ hlt
      have hidx : (⟨2 * N - 1 - (d + 1) + 1, hlt⟩ : Fin (2 * N)) = ⟨2 * N - 1 - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hstep, hidx, ih (by omega)]
      simp only [a', hai ⟨2 * N - 1 - (d + 1), by omega⟩]
      have hidx1 : (⟨2 * N - 1 - (d + 1) + 1, by omega⟩ : Fin (2 * N)) =
          ⟨2 * N - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, div_pow]
      have hr1 := hr ⟨2 * N - 1 - d, by omega⟩
      have hr0 := hr ⟨2 * N - 1 - (d + 1), by omega⟩
      field_simp [hr1, hr0]
  have hwi := hw (2 * N - 1 - i.1) (by omega)
  rw [show (⟨2 * N - 1 - (2 * N - 1 - i.1), by omega⟩ : Fin (2 * N)) = i from
    Fin.ext (by dsimp; omega)] at hwi
  have hP : (∏ k : Fin (2 * N), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k
  rw [hwi, evenSpectralX_def]; field_simp [hP, hr i]

private lemma prod_ratio_omega {K : Type*} [Field K] {n : ℕ}
    (S : ABSState K n) (hU : ∀ x, S.U x ≠ 0) :
    (∏ j : Fin n, absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 1, by omega⟩) =
      absOmega S 0 / absOmega S ⟨n, by omega⟩ := by
  have haux (m : ℕ) (hm : m ≤ n) :
      (∏ j : Fin m, absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 1, by omega⟩) =
        absOmega S 0 / absOmega S ⟨m, by omega⟩ := by
    induction m with
    | zero =>
      have h0 : absOmega S 0 ≠ 0 := by rw [absOmega_def]; exact hU _
      simp [div_self h0]
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hm_ne : absOmega S ⟨m, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
      field_simp [hm_ne]
  exact haux n le_rfl

/-- Periodic-reduction derivation of the $T_x$-Lax equation (`\eqref{eqns:TxT0_Phi_n=2}`,
`\eqref{eqn:TxT0_Phi_n=even}`, `main.tex:1794-1805, 1894-1915`):
$T_x(\Phi) = A(x, -b) \Phi$. -/
theorem evenPhi_evenShiftTx {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N)} (hP : IsPeriodicABS S) {q κ₀ μ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam : S.lam0 = 1) (hU : ∀ x, S.U x ≠ 0)
    {φ : LatticeCoord (2 * N) → Fin 2 → K} (hLax : IsABSLaxSolution S μ φ) :
    evenPhi (evenShiftTxState S) (evenShiftTxPhi φ) =
      evenLaxA N (fun k ↦ a ⟨k.1 + 1, by omega⟩)
        (fun j ↦ absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 1, by omega⟩)
        (-((∏ k : Fin (2 * N), r k) * κ₀)) (evenSpectralX r μ) *ᵥ evenPhi S φ := by
  obtain ⟨hr, hα, hκ, _, hai⟩ := (isPeriodicParam_iff (by omega) S q κ₀ r a).mp hp
  have hP' := (isPeriodicABS_iff S).mp hP
  let a' : Fin (2 * N - 1) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
  let f : Fin (2 * N) → K := fun j ↦ absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 1, by omega⟩
  have hOm (m : ℕ) (hm : m ≤ 2 * N) :
      absOmega (evenStaircaseState S m hm) 0 = absOmega S ⟨m, by omega⟩ := by
    rw [absOmega_def, absOmega_def, evenStaircaseState_U]
    exact congrArg S.U (Prod.ext (funext fun j ↦ by simp [staircaseCoord_def]) (by simp))
  have hprefix (m : ℕ) (hm : m ≤ 2 * N) :
      evenPhi (evenStaircaseState S m hm) (evenStaircasePhi φ m hm) =
        evenLaxProdLPrefix N a' f (evenSpectralX r μ) m hm *ᵥ evenPhi S φ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [evenStaircaseState_succ, evenStaircasePhi_succ, evenLaxProdLPrefix_succ,
        ← Matrix.mulVec_mulVec, ← ih (Nat.le_of_succ_le hm)]
      have hlam_m : (evenStaircaseState S m (Nat.le_of_succ_le hm)).lam0 = 1 := by
        rw [evenStaircaseState_lam0, hlam]; split_ifs <;> simp
      have hU_m : ∀ x, (evenStaircaseState S m (Nat.le_of_succ_le hm)).U x ≠ 0 := fun x ↦ by
        rw [evenStaircaseState_U]; exact hU _
      have hLax_m := isABSLaxSolution_evenStaircase S μ φ hLax m (Nat.le_of_succ_le hm)
      rw [evenPhi_stateShiftT_succ _ μ _ hlam_m hU_m hLax_m ⟨m, hm⟩]
      congr 1
      have hα_m : (evenStaircaseState S m (Nat.le_of_succ_le hm)).alpha ⟨m, hm⟩ 0 =
          r ⟨m, hm⟩ ^ (2 * N) := by
        rw [evenStaircaseState_alpha, ite_eq_right (Nat.lt_irrefl m), hα ⟨m, hm⟩ 0]; simp
      have hOm1 : absOmega (stateShiftT (⟨m, hm⟩ : Fin (2 * N)).succ
          (evenStaircaseState S m (Nat.le_of_succ_le hm))) 0 = absOmega S ⟨m + 1, by omega⟩ := by
        simpa only [evenStaircaseState_succ] using hOm (m + 1) hm
      have hwt := evenLaxWeight_of_periodicParam hN hr hai μ ⟨m, hm⟩
      apply mat2_ext <;>
        simp only [evenShiftSpatialMat_00, evenShiftSpatialMat_01, evenShiftSpatialMat_10,
          evenShiftSpatialMat_11, evenLaxL_00, evenLaxL_01, evenLaxL_10, evenLaxL_11,
          hα_m, hOm m (Nat.le_of_succ_le hm), hOm1, hwt, a', f, mul_one]
  have hlam_end : (evenStaircaseState S (2 * N) le_rfl).lam0 = 1 := by
    rw [evenStaircaseState_lam0, hlam]; split_ifs <;> simp
  have hU_end : ∀ x, (evenStaircaseState S (2 * N) le_rfl).U x ≠ 0 := fun x ↦ by
    rw [evenStaircaseState_U]; exact hU _
  have hLax_end := isABSLaxSolution_evenStaircase S μ φ hLax (2 * N) le_rfl
  rw [evenShiftTxState_def, evenShiftTxPhi_def,
    evenPhi_stateShiftT_zero _ μ _ hlam_end hU_end hLax_end, hprefix (2 * N) le_rfl,
    Matrix.mulVec_mulVec, evenLaxA_def, evenLaxProdL_def]
  congr 2
  have hκ0 : (evenStaircaseState S (2 * N) le_rfl).kappa 0 = κ₀ := by
    rw [evenStaircaseState_kappa, hκ 0]; simp
  have hOm2N : absOmega (evenStaircaseState S (2 * N) le_rfl) 0 = absOmega S ⟨2 * N, by omega⟩ :=
    hOm (2 * N) le_rfl
  have hOm0' : absOmega (stateShiftT 0 (evenStaircaseState S (2 * N) le_rfl)) 0 = absOmega S 0 := by
    rw [← evenShiftTxState_def, absOmega_def, absOmega_def, evenShiftTxState_U, hP']
  have hPf : (∏ k : Fin (2 * N), absOmega S ⟨k.1, by omega⟩ / absOmega S ⟨k.1 + 1, by omega⟩) =
      absOmega S 0 / absOmega S ⟨2 * N, by omega⟩ := prod_ratio_omega S hU
  have hPr : (∏ k : Fin (2 * N), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k
  have hU0 : absOmega S 0 ≠ 0 := by rw [absOmega_def]; exact hU _
  have hU2N : absOmega S ⟨2 * N, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
  apply mat2_ext <;>
    simp only [evenShiftZeroMat_00, evenShiftZeroMat_01, evenShiftZeroMat_10, evenShiftZeroMat_11,
      evenLaxShiftMat_00, evenLaxShiftMat_01, evenLaxShiftMat_10, evenLaxShiftMat_11,
      hκ0, hOm2N, hOm0', hPf, evenSpectralX_def]
  field_simp [hPr, hU0, hU2N]

/-- Periodic-reduction derivation of the $T_0$-Lax equation (`\eqref{eqns:TxT0_Phi_n=2}`,
`\eqref{eqn:TxT0_Phi_n=even}`, `main.tex:1807-1811, 1902-1906`):
$T_0(\Phi) = B(x, -b) \Phi$. -/
theorem evenPhi_stateShiftT_zero_periodic {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N)} (hP : IsPeriodicABS S) {q κ₀ μ : K} {r a : Fin (2 * N) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (hlam : S.lam0 = 1) (hU : ∀ x, S.U x ≠ 0)
    {φ : LatticeCoord (2 * N) → Fin 2 → K} (hLax : IsABSLaxSolution S μ φ) :
    evenPhi (stateShiftT 0 S) (laxShiftT 0 φ) =
      evenLaxB N (fun j ↦ absOmega (stateShiftT 0 S) ⟨j.1, by omega⟩ /
          absOmega (stateShiftT 0 S) ⟨j.1 + 1, by omega⟩)
        (-((∏ k : Fin (2 * N), r k) * κ₀)) (evenSpectralX r μ) *ᵥ evenPhi S φ := by
  obtain ⟨hr, _, hκ, _, _⟩ := (isPeriodicParam_iff (by omega) S q κ₀ r a).mp hp
  have hP' := (isPeriodicABS_iff S).mp hP
  rw [evenPhi_stateShiftT_zero S μ φ hlam hU hLax, evenLaxB_def]
  congr 1
  have hU' : ∀ x, (stateShiftT 0 S).U x ≠ 0 := fun x ↦ by rw [stateShiftT_zero_U]; exact hU _
  have hPf : (∏ k : Fin (2 * N), absOmega (stateShiftT 0 S) ⟨k.1, by omega⟩ /
        absOmega (stateShiftT 0 S) ⟨k.1 + 1, by omega⟩) =
      absOmega (stateShiftT 0 S) 0 / absOmega (stateShiftT 0 S) ⟨2 * N, by omega⟩ :=
    prod_ratio_omega (stateShiftT 0 S) hU'
  have hOm_last : absOmega (stateShiftT 0 S) ⟨2 * N, by omega⟩ = absOmega S 0 := by
    rw [absOmega_def, absOmega_def, stateShiftT_zero_U,
      show shiftZero (staircaseCoord ⟨2 * N, by omega⟩) = shiftAll (staircaseCoord 0) from
        Prod.ext (funext fun j ↦ by simp [staircaseCoord_def]) (by simp), hP']
  have hκ0 : S.kappa 0 = κ₀ := by rw [hκ 0]; simp
  have hPr : (∏ k : Fin (2 * N), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k
  have hU0 : absOmega S 0 ≠ 0 := by rw [absOmega_def]; exact hU _
  have hU0' : absOmega (stateShiftT 0 S) 0 ≠ 0 := by rw [absOmega_def]; exact hU' _
  apply mat2_ext <;>
    simp only [evenShiftZeroMat_00, evenShiftZeroMat_01, evenShiftZeroMat_10, evenShiftZeroMat_11,
      evenLaxShiftMat_00, evenLaxShiftMat_01, evenLaxShiftMat_10, evenLaxShiftMat_11,
      hPf, hOm_last, hκ0, evenSpectralX_def]
  field_simp [hPr, hU0, hU0']

/-- Explicit $N = 1$ periodic-reduction Lax pair (`\eqref{eqns:TxT0_Phi_n=2}`,
`main.tex:1794-1812`). -/
theorem evenPhi_evenShiftTx_N1 {K : Type*} [Field K]
    {S : ABSState K (2 * 1)} (hP : IsPeriodicABS S) {q κ₀ μ : K} {r a : Fin (2 * 1) → K}
    (hp : IsPeriodicParam le_rfl S q κ₀ r a) (hlam : S.lam0 = 1) (hU : ∀ x, S.U x ≠ 0)
    {φ : LatticeCoord (2 * 1) → Fin 2 → K} (hLax : IsABSLaxSolution S μ φ) :
    let b := (r 0 * r 1) * κ₀
    let x := evenSpectralX r μ
    let f₁ := absOmega S 0 / absOmega S 1
    let f₂ := absOmega S 1 / absOmega S 2
    let f₁' := absOmega (stateShiftT 0 S) 0 / absOmega (stateShiftT 0 S) 1
    let f₂' := absOmega (stateShiftT 0 S) 1 / absOmega (stateShiftT 0 S) 2
    evenPhi (evenShiftTxState S) (evenShiftTxPhi φ) =
      (evenLaxShiftMat (-(b * x) / (f₁ * f₂)) *
        evenLaxLRaw (a 1)⁻¹ f₂ x * evenLaxLRaw (a 1) f₁ x) *ᵥ evenPhi S φ ∧
    evenPhi (stateShiftT 0 S) (laxShiftT 0 φ) =
      evenLaxShiftMat (-(b * x) / (f₁' * f₂')) *ᵥ evenPhi S φ := by
  intro b x f₁ f₂ f₁' f₂'
  have h1 := evenPhi_evenShiftTx (N := 1) le_rfl hP hp hlam hU hLax
  have h2 := evenPhi_stateShiftT_zero_periodic (N := 1) le_rfl hP hp hlam hU hLax
  rw [evenLaxA_def, evenLaxProdL_one, evenLaxL_def, evenLaxL_def,
    evenLaxWeight_one_zero, evenLaxWeight_one_one, Fin.prod_univ_two, Fin.prod_univ_two,
    ← Matrix.mul_assoc] at h1
  rw [evenLaxB_def, Fin.prod_univ_two, Fin.prod_univ_two] at h2
  have hfin0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
  have hfin1 : (⟨(0 : Fin 2).1 + 1, by omega⟩ : Fin 3) = 1 := rfl
  have hfin1' : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
  have hfin2 : (⟨(1 : Fin 2).1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  have hfinA : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
  exact ⟨by simpa only [b, x, f₁, f₂, neg_mul, hfin0, hfin1, hfin1', hfin2, hfinA] using h1,
    by simpa only [b, x, f₁', f₂', neg_mul, hfin0, hfin1, hfin1', hfin2] using h2⟩

end EvenPeriodicLaxDerivation

end Papers.arxiv_2304_03467
