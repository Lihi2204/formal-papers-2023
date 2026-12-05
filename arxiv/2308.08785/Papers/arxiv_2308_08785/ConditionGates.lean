module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic and Threshold Comparator Quantum Gates (`[+q]_n` and `[> Q]`)

Formalization of the elementary reversible quantum arithmetic gates in Section 3.4 of Xie, Lee,
Cai, Saito, Asai, and Lau (`arXiv:2308.08785`, `main.tex:558-662`), including:

1. The modular adder gate $[+q]_n |d\rangle = |(d + q) \bmod 2^n\rangle$ (`main.tex:567`),
   its binary decomposition $[+q]_n = \prod_{\tilde q_k = 1} [+2^k]_n$ (`main.tex:576`),
   block-matrix form $\begin{bmatrix} 0 & I_{2^k} \\ I_{2^n - 2^k} & 0 \end{bmatrix}$
   (`main.tex:577-580`), tensor factorization $[+1]_{n-k} \otimes I_{2^k}$ (`main.tex:581`),
   and adjoint inverse $[-q]_n = [+q]_n^\dagger$ (`main.tex:660`).
2. The multi-controlled threshold comparator $[> Q]$ (`eqn:dq`, `main.tex:603-630`) formed as
   the product of $MCX_{\tilde Q_{K-1}\dots \tilde Q_{i+1} 1}^{d_{K-1}\dots d_i}$ over zero bits
   $\tilde Q_i = 0$, its exact action on computational basis states, the
   $(y_t = 0)$-controlled double-flip guard (`main.tex:594-614`), and Figure 4's $Q = 9$
   verification (`fig:delta_q`, `main.tex:624-629`).

## Main definitions

- `permUnitary`: unitary matrix in `Matrix.unitaryGroup ι ℂ` sending `ket x ↦ ket (σ x)`.
- `modAddPerm`, `modAddUnitary`, `modAddMatrix`, `modSubUnitary`: modular addition and
  subtraction permutations and unitary matrices $[+q]_n$ and $[-q]_n$.
- `splitPowTwoEquiv`: big-endian splitting `Fin (2 ^ n) ≃ Fin (2 ^ (n - k)) × Fin (2 ^ k)`.
- `natToBits`, `bitsToNat`, `mcxCondition`, `mcxGatePerm`, `gtComparatorIndices`,
  `gtComparatorPerm`, `gtComparatorUnitary`: binary representation and comparator $[> Q]$.

## Main results

- `modSubUnitary_eq_conjTranspose`: $[-q]_n = [+q]_n^\dagger$ (`main.tex:660`).
- `modAddMatrix_binary_decomp`: $[+q]_n = \prod_{k : \tilde q_k = 1} [+2^k]_n$ (`main.tex:576`).
- `modAddPowTwo_eq_blockMatrix`: $[+2^k]_n$ equals the block matrix
  $\begin{bmatrix} 0 & I_{2^k} \\ I_{2^n - 2^k} & 0 \end{bmatrix}$ (`main.tex:577-580`).
- `modAddPowTwo_eq_kronecker`: $[+2^k]_n = [+1]_{n-k} \otimes I_{2^k}$ (`main.tex:581`).
- `gtComparatorUnitary_eval_ket`: $[> Q]|d, a\rangle = |d, a \oplus \mathbf{1}_{d > Q}\rangle$
  (`eqn:dq`, `main.tex:605`).
- `cnot_then_controlled_gtComparator`: double-flip prevention (`main.tex:594-614`).
- `figure4_gtComparator_nine`: concrete verification of Figure 4 (`Q = 9, K = 5`).
-/

public section

namespace Papers.arxiv_2308_08785

open Cslib.Quantum
open scoped Matrix

/-- Unitary permutation matrix in `Matrix.unitaryGroup ι ℂ` sending computational basis vector
`ket x` to `ket (σ x)`. Note that `Equiv.Perm.permMatrix` sends `ket x` to `ket (σ⁻¹ x)`, so
`permUnitary σ` wraps `(σ⁻¹).permMatrix ℂ`. -/
def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨(σ⁻¹).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff']
    change ((σ⁻¹).permMatrix ℂ)ᴴ * (σ⁻¹).permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩

theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (r c : ι) :
    (permUnitary σ : Matrix ι ι ℂ) r c = if r = σ c then 1 else 0 := by
  change ((σ⁻¹).permMatrix ℂ) r c = if r = σ c then 1 else 0
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, Equiv.Perm.inv_def]
  by_cases h : r = σ c
  · subst h
    simp
  · have hne : σ.symm r ≠ c := fun hc ↦ h (by rw [← hc, Equiv.apply_symm_apply])
    simp [h, hne]

theorem permUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permUnitary (1 : Equiv.Perm ι) = 1 := by
  ext r c
  simp only [permUnitary_apply, Equiv.Perm.one_apply]
  change (if r = c then (1 : ℂ) else 0) = (1 : Matrix ι ι ℂ) r c
  rw [Matrix.one_apply]

theorem permUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    permUnitary (σ * τ) = permUnitary σ * permUnitary τ := by
  ext r c
  change ((σ * τ)⁻¹.permMatrix ℂ) r c = ((σ⁻¹).permMatrix ℂ * (τ⁻¹).permMatrix ℂ) r c
  rw [mul_inv_rev, Matrix.permMatrix_mul]

theorem permUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permUnitary σ⁻¹ = (permUnitary σ)⁻¹ := by
  ext r c
  change ((σ⁻¹)⁻¹.permMatrix ℂ) r c = ((σ⁻¹).permMatrix ℂ)ᴴ r c
  rw [Matrix.conjTranspose_permMatrix]

theorem permUnitary_eval_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : ι) :
    unitaryEquiv (permUnitary σ) (ket x) = ket (σ x) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ c : ι, (permUnitary σ : Matrix ι ι ℂ) y c * (ket x).ofLp c =
      (permUnitary σ : Matrix ι ι ℂ) y x := by
    have hcongr : ∑ c : ι, (permUnitary σ : Matrix ι ι ℂ) y c * (ket x).ofLp c =
        ∑ c : ι, if c = x then (permUnitary σ : Matrix ι ι ℂ) y c else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ket_apply]
      by_cases h : c = x <;> simp [h]
    rw [hcongr]
    simp
  rw [hsum, permUnitary_apply, ket_apply]

/-- Modular addition permutation $d \mapsto (d + q) \bmod 2^n$ on `Fin (2 ^ n)`
(`main.tex:567`). -/
def modAddPerm (n q : ℕ) : Equiv.Perm (Fin (2 ^ n)) where
  toFun d := ⟨(d.val + q) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  invFun d :=
    ⟨(d.val + (2 ^ n - q % 2 ^ n)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  left_inv d := by
    ext
    dsimp only
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hqmod : q % 2 ^ n ≤ 2 ^ n := le_of_lt (Nat.mod_lt q hpos)
    have hd : d.val < 2 ^ n := d.isLt
    have hsum : d.val + (q / 2 ^ n * 2 ^ n + q % 2 ^ n) + (2 ^ n - q % 2 ^ n) =
        d.val + (q / 2 ^ n + 1) * 2 ^ n := by
      have h1 : q % 2 ^ n + (2 ^ n - q % 2 ^ n) = 2 ^ n := Nat.add_sub_cancel' hqmod
      linarith
    calc
      ((d.val + q) % 2 ^ n + (2 ^ n - q % 2 ^ n)) % 2 ^ n
          = (d.val + q + (2 ^ n - q % 2 ^ n)) % 2 ^ n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (d.val + (q / 2 ^ n * 2 ^ n + q % 2 ^ n) + (2 ^ n - q % 2 ^ n)) % 2 ^ n := by
              rw [Nat.div_add_mod' q (2 ^ n)]
      _ = (d.val + (q / 2 ^ n + 1) * 2 ^ n) % 2 ^ n := by rw [hsum]
      _ = d.val % 2 ^ n := Nat.add_mul_mod_self_right _ _ _
      _ = d.val := Nat.mod_eq_of_lt hd
  right_inv d := by
    ext
    dsimp only
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hqmod : q % 2 ^ n ≤ 2 ^ n := le_of_lt (Nat.mod_lt q hpos)
    have hd : d.val < 2 ^ n := d.isLt
    have hsum : d.val + (2 ^ n - q % 2 ^ n) + (q / 2 ^ n * 2 ^ n + q % 2 ^ n) =
        d.val + (q / 2 ^ n + 1) * 2 ^ n := by
      have h1 : q % 2 ^ n + (2 ^ n - q % 2 ^ n) = 2 ^ n := Nat.add_sub_cancel' hqmod
      linarith
    calc
      ((d.val + (2 ^ n - q % 2 ^ n)) % 2 ^ n + q) % 2 ^ n
          = (d.val + (2 ^ n - q % 2 ^ n) + q) % 2 ^ n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (d.val + (2 ^ n - q % 2 ^ n) + (q / 2 ^ n * 2 ^ n + q % 2 ^ n)) % 2 ^ n := by
              rw [Nat.div_add_mod' q (2 ^ n)]
      _ = (d.val + (q / 2 ^ n + 1) * 2 ^ n) % 2 ^ n := by rw [hsum]
      _ = d.val % 2 ^ n := Nat.add_mul_mod_self_right _ _ _
      _ = d.val := Nat.mod_eq_of_lt hd

theorem modAddPerm_apply (n q : ℕ) (d : Fin (2 ^ n)) :
    (modAddPerm n q d).val = (d.val + q) % 2 ^ n := by rfl

theorem modAddPerm_zero (n : ℕ) : modAddPerm n 0 = 1 := by
  ext d
  simp [modAddPerm_apply, Nat.mod_eq_of_lt d.isLt]

theorem modAddPerm_add (n a b : ℕ) :
    modAddPerm n (a + b) = modAddPerm n a * modAddPerm n b := by
  ext d
  change (d.val + (a + b)) % 2 ^ n = ((d.val + b) % 2 ^ n + a) % 2 ^ n
  rw [Nat.add_mod ((d.val + b) % 2 ^ n) a, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

theorem modAddPerm_comm (n a b : ℕ) :
    modAddPerm n a * modAddPerm n b = modAddPerm n b * modAddPerm n a := by
  rw [← modAddPerm_add, ← modAddPerm_add, add_comm]

theorem modAddPerm_inv_sub {n a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ n) :
    (modAddPerm n b)⁻¹ ⟨a, ha⟩ = ⟨a - b, by omega⟩ := by
  apply (modAddPerm n b).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  ext
  rw [modAddPerm_apply]
  have hEq : a - b + b = a := Nat.sub_add_cancel hba
  rw [hEq, Nat.mod_eq_of_lt ha]

/-- Unitary modular addition gate $[+q]_n$ acting on `Fin (2 ^ n)` (`main.tex:567`). -/
def modAddUnitary (n q : ℕ) : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  permUnitary (modAddPerm n q)

/-- Matrix representation of $[+q]_n$ (`main.tex:567`). -/
def modAddMatrix (n q : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (modAddUnitary n q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- Inverse (subtraction) gate $[-q]_n = [+q]_n^\dagger$ (`main.tex:658-660`). -/
def modSubUnitary (n q : ℕ) : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  permUnitary (modAddPerm n q)⁻¹

theorem modAddUnitary_eval_ket (n q : ℕ) (d : Fin (2 ^ n)) :
    unitaryEquiv (modAddUnitary n q) (ket d) = ket (modAddPerm n q d) :=
  permUnitary_eval_ket (modAddPerm n q) d

/-- Equation (`main.tex:660`): $[-q]_n = [+q]_n^\dagger$. -/
theorem modSubUnitary_eq_conjTranspose (n q : ℕ) :
    (modSubUnitary n q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = (modAddMatrix n q)ᴴ := by
  change (permUnitary (modAddPerm n q)⁻¹ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
    (permUnitary (modAddPerm n q) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ
  rw [permUnitary_inv]
  rfl

theorem modAddMatrix_zero (n : ℕ) : modAddMatrix n 0 = 1 := by
  unfold modAddMatrix modAddUnitary
  rw [modAddPerm_zero, permUnitary_one]
  rfl

theorem modAddMatrix_mul (n a b : ℕ) :
    modAddMatrix n a * modAddMatrix n b = modAddMatrix n (a + b) := by
  unfold modAddMatrix modAddUnitary
  rw [modAddPerm_add, permUnitary_mul]
  rfl

theorem modAddMatrix_comm (n a b : ℕ) :
    modAddMatrix n a * modAddMatrix n b = modAddMatrix n b * modAddMatrix n a := by
  rw [modAddMatrix_mul, modAddMatrix_mul, add_comm]

private lemma sum_pow_two_filter_testBit (K q : ℕ) (hq : q < 2 ^ K) :
    ∑ k ∈ (Finset.range K).filter (fun k ↦ q.testBit k), 2 ^ k = q := by
  induction K generalizing q with
  | zero =>
    simp only [pow_zero] at hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp
  | succ K ih =>
    have hdiv_lt : q / 2 < 2 ^ K := by
      rw [pow_succ'] at hq
      omega
    have hrec := ih (q / 2) hdiv_lt
    have hsplit : (Finset.range (K + 1)).filter (fun k ↦ q.testBit k) =
        (if q.testBit 0 then {0} else ∅) ∪
          ((Finset.range K).filter (fun k ↦ (q / 2).testBit k)).image Nat.succ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases m with
      | zero =>
        by_cases h0 : q.testBit 0 <;> simp [h0]
      | succ m =>
        have hbit : q.testBit (m + 1) = (q / 2).testBit m := by rw [Nat.testBit_succ]
        by_cases h0 : q.testBit 0 <;> simp [h0, hbit]
    have hdisj : Disjoint (if q.testBit 0 then ({0} : Finset ℕ) else ∅)
        (((Finset.range K).filter (fun k ↦ (q / 2).testBit k)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image] at hb
      obtain ⟨k, _, rfl⟩ := hb
      by_cases h0 : q.testBit 0 <;> simp [h0] at ha
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    have hshift : ∑ x ∈ (Finset.range K).filter (fun k ↦ (q / 2).testBit k), 2 ^ (x + 1) =
        2 * ∑ x ∈ (Finset.range K).filter (fun k ↦ (q / 2).testBit k), 2 ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
    rw [hshift, hrec]
    have hdivmod : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
    have h0_iff : q.testBit 0 = true ↔ q % 2 = 1 := by
      rw [Nat.testBit_zero]
      by_cases hmod : q % 2 = 1
      · simp [hmod]
      · have hmod0 : q % 2 = 0 := by omega
        simp [hmod0]
    by_cases h0 : q.testBit 0 = true
    · have hm := h0_iff.mp h0
      simp only [h0, ↓reduceIte, Finset.sum_singleton, pow_zero]
      omega
    · have hm : q % 2 = 0 := by
        have hne : q % 2 ≠ 1 := fun h ↦ h0 (h0_iff.mpr h)
        omega
      have h0f : q.testBit 0 = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, Finset.sum_empty, zero_add]
      omega

/-- Binary decomposition of $[+q]_n$ (`main.tex:576`):
for $q < 2^K$, $[+q]_n = \prod_{k \in \{0, \dots, K-1\},\, \tilde q_k = 1} [+2^k]_n$. -/
theorem modAddMatrix_binary_decomp (n K q : ℕ) (hq : q < 2 ^ K) :
    modAddMatrix n q =
      (((Finset.range K).filter (fun k ↦ q.testBit k)).toList.map
        (fun k ↦ modAddMatrix n (2 ^ k))).prod := by
  have hprod : ∀ l : List ℕ, (l.map (fun k ↦ modAddMatrix n (2 ^ k))).prod =
      modAddMatrix n (l.map (fun k ↦ 2 ^ k)).sum := by
    intro l
    induction l with
    | nil => simp [modAddMatrix_zero]
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, modAddMatrix_mul]
  rw [hprod]
  congr 1
  have hsum : (((Finset.range K).filter (fun k ↦ q.testBit k)).toList.map (fun k ↦ 2 ^ k)).sum =
      ∑ k ∈ (Finset.range K).filter (fun k ↦ q.testBit k), 2 ^ k := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, sum_pow_two_filter_testBit K q hq]

/-- Block-matrix representation of $[+2^k]_n$ (`main.tex:577-580`):
$\begin{bmatrix} 0 & I_{2^k} \\ I_{2^n - 2^k} & 0 \end{bmatrix}$ for $k \le n$. -/
theorem modAddPowTwo_eq_blockMatrix {n k : ℕ} (hk : k ≤ n) (r c : Fin (2 ^ n)) :
    modAddMatrix n (2 ^ k) r c =
      if r.val < 2 ^ k then
        if c.val = r.val + (2 ^ n - 2 ^ k) then 1 else 0
      else
        if c.val + 2 ^ k = r.val then 1 else 0 := by
  unfold modAddMatrix modAddUnitary
  rw [permUnitary_apply]
  have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hr := r.isLt
  have hc := c.isLt
  by_cases hrl : r.val < 2 ^ k
  · simp only [hrl, ↓reduceIte]
    have hiff : r = modAddPerm n (2 ^ k) c ↔ c.val = r.val + (2 ^ n - 2 ^ k) := by
      rw [Fin.ext_iff, modAddPerm_apply]
      constructor
      · intro h
        by_cases hc_lt : c.val + 2 ^ k < 2 ^ n
        · rw [Nat.mod_eq_of_lt hc_lt] at h
          omega
        · have hmod : (c.val + 2 ^ k) % 2 ^ n = c.val + 2 ^ k - 2 ^ n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h
          omega
      · intro h
        have hsum : c.val + 2 ^ k = r.val + 2 ^ n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    by_cases hEq : c.val = r.val + (2 ^ n - 2 ^ k)
    · simp [hEq, hiff.mpr hEq]
    · have hne : r ≠ modAddPerm n (2 ^ k) c := fun h ↦ hEq (hiff.mp h)
      simp [hEq, hne]
  · simp only [hrl, ↓reduceIte]
    have hiff : r = modAddPerm n (2 ^ k) c ↔ c.val + 2 ^ k = r.val := by
      rw [Fin.ext_iff, modAddPerm_apply]
      constructor
      · intro h
        by_cases hc_lt : c.val + 2 ^ k < 2 ^ n
        · rw [Nat.mod_eq_of_lt hc_lt] at h
          exact h.symm
        · have hmod : (c.val + 2 ^ k) % 2 ^ n = c.val + 2 ^ k - 2 ^ n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h
          omega
      · intro h
        rw [h, Nat.mod_eq_of_lt hr]
    by_cases hEq : c.val + 2 ^ k = r.val
    · simp [hEq, hiff.mpr hEq]
    · have hne : r ≠ modAddPerm n (2 ^ k) c := fun h ↦ hEq (hiff.mp h)
      simp [hEq, hne]

/-- Canonical big-endian splitting `Fin (2 ^ n) ≃ Fin (2 ^ (n - k)) × Fin (2 ^ k)`
for $k \le n$, sending $d \mapsto (\lfloor d / 2^k \rfloor, d \bmod 2^k)$. -/
def splitPowTwoEquiv {n k : ℕ} (hk : k ≤ n) :
    Fin (2 ^ n) ≃ Fin (2 ^ (n - k)) × Fin (2 ^ k) where
  toFun d :=
    (⟨d.val / 2 ^ k, by
      have hpow : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [hpow]; exact d.isLt)⟩,
     ⟨d.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
  invFun p :=
    ⟨p.1.val * 2 ^ k + p.2.val, by
      have hpow : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have h1 : (p.1.val + 1) * 2 ^ k ≤ 2 ^ (n - k) * 2 ^ k :=
        Nat.mul_le_mul_right _ p.1.isLt
      have h2 := p.2.isLt
      rw [add_mul, one_mul] at h1
      omega⟩
  left_inv d := by
    ext
    exact Nat.div_add_mod' d.val (2 ^ k)
  right_inv p := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    ext
    · dsimp only
      rw [mul_comm p.1.val (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [mul_comm p.1.val (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-- Tensor-product factorization (`main.tex:581`):
for $k \le n$, $[+2^k]_n = [+1]_{n-k} \otimes I_{2^k}$ under big-endian splitting. -/
theorem modAddPowTwo_eq_kronecker {n k : ℕ} (hk : k ≤ n) :
    (modAddMatrix n (2 ^ k)).submatrix (splitPowTwoEquiv hk).symm (splitPowTwoEquiv hk).symm =
      Matrix.kroneckerMap (· * ·) (modAddMatrix (n - k) 1) (1 : Matrix (Fin (2 ^ k)) _ ℂ) := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, modAddMatrix, modAddUnitary,
    permUnitary_apply, Matrix.one_apply]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hiff : (splitPowTwoEquiv hk).symm (r₁, r₂) =
      modAddPerm n (2 ^ k) ((splitPowTwoEquiv hk).symm (c₁, c₂)) ↔
      r₁ = modAddPerm (n - k) 1 c₁ ∧ r₂ = c₂ := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, modAddPerm_apply, modAddPerm_apply]
    change r₁.val * 2 ^ k + r₂.val = (c₁.val * 2 ^ k + c₂.val + 2 ^ k) % 2 ^ n ↔
      r₁.val = (c₁.val + 1) % 2 ^ (n - k) ∧ r₂.val = c₂.val
    have hmod_eq : (c₁.val * 2 ^ k + c₂.val + 2 ^ k) % 2 ^ n =
        ((c₁.val + 1) % 2 ^ (n - k)) * 2 ^ k + c₂.val := by
      have hrewrite : c₁.val * 2 ^ k + c₂.val + 2 ^ k = (c₁.val + 1) * 2 ^ k + c₂.val := by ring
      rw [hrewrite]
      by_cases hlt : c₁.val + 1 < 2 ^ (n - k)
      · rw [Nat.mod_eq_of_lt hlt]
        have hlt2 : (c₁.val + 1) * 2 ^ k + c₂.val < 2 ^ n := by
          have h1 : (c₁.val + 2) * 2 ^ k ≤ 2 ^ (n - k) * 2 ^ k := Nat.mul_le_mul_right _ hlt
          have h2 := c₂.isLt
          nlinarith
        exact Nat.mod_eq_of_lt hlt2
      · have hEq : c₁.val + 1 = 2 ^ (n - k) := by have := c₁.isLt; omega
        have hc2_lt : c₂.val < 2 ^ n :=
          lt_of_lt_of_le c₂.isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
        rw [hEq, Nat.mod_self, zero_mul, zero_add, hpow, Nat.add_mod_left,
          Nat.mod_eq_of_lt hc2_lt]
    rw [hmod_eq]
    constructor
    · intro h
      have hdiv := congrArg (· / 2 ^ k) h
      have hrem := congrArg (· % 2 ^ k) h
      rw [mul_comm r₁.val (2 ^ k), mul_comm ((c₁.val + 1) % 2 ^ (n - k)) (2 ^ k)] at hdiv hrem
      rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt r₂.isLt,
        Nat.div_eq_of_lt c₂.isLt, add_zero, add_zero] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.isLt,
        Nat.mod_eq_of_lt c₂.isLt] at hrem
      exact ⟨hdiv, hrem⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  by_cases h1 : r₁ = modAddPerm (n - k) 1 c₁ <;> by_cases h2 : r₂ = c₂
  · have hboth : (splitPowTwoEquiv hk).symm (r₁, r₂) =
        modAddPerm n (2 ^ k) ((splitPowTwoEquiv hk).symm (c₁, c₂)) := hiff.mpr ⟨h1, h2⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hboth).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim), mul_one]
  · have hnot : (splitPowTwoEquiv hk).symm (r₁, r₂) ≠
        modAddPerm n (2 ^ k) ((splitPowTwoEquiv hk).symm (c₁, c₂)) := fun h ↦ h2 (hiff.mp h).2
    rw [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h2 hp).elim), mul_zero]
  · have hnot : (splitPowTwoEquiv hk).symm (r₁, r₂) ≠
        modAddPerm n (2 ^ k) ((splitPowTwoEquiv hk).symm (c₁, c₂)) := fun h ↦ h1 (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h1 hp).elim), zero_mul]
  · have hnot : (splitPowTwoEquiv hk).symm (r₁, r₂) ≠
        modAddPerm n (2 ^ k) ((splitPowTwoEquiv hk).symm (c₁, c₂)) := fun h ↦ h1 (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h1 hp).elim), zero_mul]

/-! ### Binary Threshold Comparator $[> Q]$ (`eqn:dq`, `main.tex:591-630`) -/

/-- Little-endian $K$-bit binary representation of a natural number $d$: bit `i` is
`d.testBit i`. -/
def natToBits (K d : ℕ) : Fin K → Bool :=
  fun i ↦ d.testBit i.val

/-- Natural number decoded from a $K$-bit vector `b : Fin K → Bool`. -/
def bitsToNat {K : ℕ} (b : Fin K → Bool) : ℕ :=
  ∑ i : Fin K, if b i then 2 ^ i.val else 0

theorem bitsToNat_lt {K : ℕ} (b : Fin K → Bool) : bitsToNat b < 2 ^ K := by
  induction K with
  | zero => simp [bitsToNat]
  | succ K ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hrec : (∑ i : Fin K, if b i.castSucc then 2 ^ i.val else 0) < 2 ^ K :=
      ih (fun i ↦ b i.castSucc)
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
    cases b (Fin.last K) <;> simp <;> omega

theorem bitsToNat_natToBits {K d : ℕ} (hd : d < 2 ^ K) :
    bitsToNat (natToBits K d) = d := by
  unfold bitsToNat natToBits
  have h1 : (∑ i : Fin K, if d.testBit i.val = true then 2 ^ i.val else 0) =
      ∑ k ∈ (Finset.range K).filter (fun k ↦ d.testBit k), 2 ^ k := by
    rw [Finset.sum_filter,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ if d.testBit k = true then 2 ^ k else 0) K]
  rw [h1, sum_pow_two_filter_testBit K d hd]

private lemma testBit_bitsToNat {K : ℕ} (b : Fin K → Bool) (j : Fin K) :
    (bitsToNat b).testBit j.val = b j := by
  induction K with
  | zero => exact j.elim0
  | succ K ih =>
    have hdecomp : bitsToNat b =
        bitsToNat (fun i : Fin K ↦ b i.castSucc) +
          if b (Fin.last K) then 2 ^ K else 0 := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    have hlo : bitsToNat (fun i : Fin K ↦ b i.castSucc) < 2 ^ K := bitsToNat_lt _
    rw [hdecomp]
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.val_last]
      cases hv : b (Fin.last K)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlo
      · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (bitsToNat (fun i : Fin K ↦ b i.castSucc) + 2 ^ K) / 2 ^ K = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos K), Nat.div_eq_of_lt hlo, zero_add]
        rw [hdiv]
        decide
    · intro j'
      simp only [Fin.val_castSucc]
      cases hv : b (Fin.last K)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun i ↦ b i.castSucc) j'
      · simp only [↓reduceIte]
        have hpow_mul : 2 ^ K = 2 ^ j'.val * 2 ^ (K - j'.val) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j'.isLt)]
        have hshift : (bitsToNat (fun i : Fin K ↦ b i.castSucc) + 2 ^ K) / 2 ^ j'.val =
            bitsToNat (fun i : Fin K ↦ b i.castSucc) / 2 ^ j'.val + 2 ^ (K - j'.val) := by
          rw [hpow_mul, mul_comm (2 ^ j'.val), Nat.add_mul_div_right _ _ (Nat.two_pow_pos j'.val)]
        have heven : 2 ∣ 2 ^ (K - j'.val) := by
          have hpos : 1 ≤ K - j'.val := by have := j'.isLt; omega
          exact dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := heven
        have hbit_eq : (bitsToNat (fun i : Fin K ↦ b i.castSucc) + 2 ^ K).testBit j'.val =
            (bitsToNat (fun i : Fin K ↦ b i.castSucc)).testBit j'.val := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hshift, hm]
          rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
            Nat.add_mul_mod_self_left]
        rw [hbit_eq]
        exact ih (fun i ↦ b i.castSucc) j'

theorem natToBits_bitsToNat {K : ℕ} (b : Fin K → Bool) :
    natToBits K (bitsToNat b) = b := by
  funext j
  exact testBit_bitsToNat b j

/-- Multi-controlled condition for the $i$-th MCX gate in $[> Q]$ (`eqn:dq`, `main.tex:605`):
requires $d_i = 1$ and $d_j = \tilde Q_j$ for all higher bits $j \in \{i + 1, \dots, K - 1\}$. -/
def mcxCondition (K Q : ℕ) (i : Fin K) (b : Fin K → Bool) : Bool :=
  b i && (List.finRange K).all fun j ↦
    if i.val < j.val then decide (b j = Q.testBit j.val) else true

theorem mcxCondition_eq_true_iff (K Q : ℕ) (i : Fin K) (b : Fin K → Bool) :
    mcxCondition K Q i b = true ↔
      b i = true ∧ ∀ j : Fin K, i.val < j.val → b j = Q.testBit j.val := by
  unfold mcxCondition
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hi, hall⟩
    refine ⟨hi, fun j hj ↦ ?_⟩
    have h := hall j
    simp only [hj, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · rintro ⟨hi, hall⟩
    refine ⟨hi, fun j ↦ ?_⟩
    by_cases hj : i.val < j.val
    · simp [hj, hall j hj]
    · simp [hj]

/-- Pairwise disjointness of the MCX control conditions in $[> Q]$: at most one zero-bit
position `i` of $Q$ activates `mcxCondition K Q i b` on any input bitstring `b`. -/
theorem mcxCondition_pairwise_disjoint {K Q : ℕ} {i₁ i₂ : Fin K} (hne : i₁ ≠ i₂)
    (hQ₁ : Q.testBit i₁.val = false) (hQ₂ : Q.testBit i₂.val = false) (b : Fin K → Bool) :
    ¬(mcxCondition K Q i₁ b = true ∧ mcxCondition K Q i₂ b = true) := by
  rintro ⟨h1, h2⟩
  rw [mcxCondition_eq_true_iff] at h1 h2
  have hval_ne : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hEq := h1.2 i₂ hlt
    rw [h2.1, hQ₂] at hEq
    exact Bool.noConfusion hEq
  · have hEq := h2.2 i₁ hgt
    rw [h1.1, hQ₁] at hEq
    exact Bool.noConfusion hEq

/-- Single MCX gate permutation for bit index `i : Fin K` flipping ancilla `a` when
`mcxCondition K Q i b = true` (`main.tex:605`). -/
def mcxGatePerm (K Q : ℕ) (i : Fin K) : Equiv.Perm ((Fin K → Bool) × Bool) where
  toFun p := (p.1, p.2 ^^ mcxCondition K Q i p.1)
  invFun p := (p.1, p.2 ^^ mcxCondition K Q i p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Zero-bit indices of $Q$ in `{0, …, K - 1}` appearing in the product `eqn:dq`
(`main.tex:605`). -/
def gtComparatorIndices (K Q : ℕ) : List (Fin K) :=
  (List.finRange K).filter fun i ↦ Q.testBit i.val = false

/-- The threshold comparator $[> Q]$ uses at most $K$ multi-controlled X gates
(`main.tex:605, 618`). -/
theorem gtComparator_mcx_count_le (K Q : ℕ) :
    (gtComparatorIndices K Q).length ≤ K := by
  unfold gtComparatorIndices
  calc
    ((List.finRange K).filter fun i ↦ Q.testBit i.val = false).length
        ≤ (List.finRange K).length := List.length_filter_le _ _
    _ = K := List.length_finRange

/-- Full threshold comparator permutation $[> Q] := \prod_{i : \tilde Q_i = 0} MCX_i$
(`eqn:dq`, `main.tex:605`). -/
def gtComparatorPerm (K Q : ℕ) : Equiv.Perm ((Fin K → Bool) × Bool) :=
  ((gtComparatorIndices K Q).map (mcxGatePerm K Q)).prod

/-- Unitary matrix of the threshold comparator $[> Q]$ (`eqn:dq`, `main.tex:605`). -/
def gtComparatorUnitary (K Q : ℕ) : Matrix.unitaryGroup ((Fin K → Bool) × Bool) ℂ :=
  permUnitary (gtComparatorPerm K Q)

private lemma mcxGatePerm_list_prod (K Q : ℕ) (l : List (Fin K)) (b : Fin K → Bool) (a : Bool) :
    (l.map (mcxGatePerm K Q)).prod (b, a) =
      (b, l.foldr (fun i acc ↦ acc ^^ mcxCondition K Q i b) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.foldr_cons]
    rfl

private lemma foldr_xor_eq_xor_foldr_false {α : Type*} (l : List α) (f : α → Bool) (a : Bool) :
    l.foldr (fun i acc ↦ acc ^^ f i) a = (a ^^ l.foldr (fun i acc ↦ acc ^^ f i) false) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, ih, Bool.xor_assoc]

theorem gtComparatorPerm_fst (K Q : ℕ) (p : (Fin K → Bool) × Bool) :
    (gtComparatorPerm K Q p).1 = p.1 := by
  rcases p with ⟨b, a⟩
  unfold gtComparatorPerm
  rw [mcxGatePerm_list_prod]

theorem gtComparatorPerm_involutive (K Q : ℕ) (p : (Fin K → Bool) × Bool) :
    gtComparatorPerm K Q (gtComparatorPerm K Q p) = p := by
  rcases p with ⟨b, a⟩
  unfold gtComparatorPerm
  rw [mcxGatePerm_list_prod, mcxGatePerm_list_prod]
  refine Prod.ext rfl ?_
  dsimp only
  have h1 := foldr_xor_eq_xor_foldr_false (gtComparatorIndices K Q) (fun i ↦ mcxCondition K Q i b)
  rw [h1, h1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private lemma foldr_xor_of_pairwise_disjoint {α : Type*} (l : List α) (f : α → Bool)
    (hdisj : l.Pairwise fun x y ↦ ¬(f x = true ∧ f y = true)) (a : Bool) :
    l.foldr (fun i acc ↦ acc ^^ f i) a = (a ^^ l.any f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.foldr_cons, ih hdisj.2, List.any_cons]
    cases hx : f x
    · simp
    · have hall : xs.any f = false := by
        cases hany : xs.any f with
        | false => rfl
        | true =>
          obtain ⟨y, hy, hfy⟩ := List.any_eq_true.mp hany
          exact (hdisj.1 y hy ⟨hx, hfy⟩).elim
      simp [hall]

private lemma exists_mcxCondition_iff_gt {K Q : ℕ} (hQ : Q < 2 ^ K) (b : Fin K → Bool) :
    (∃ i : Fin K, Q.testBit i.val = false ∧ mcxCondition K Q i b = true) ↔ Q < bitsToNat b := by
  induction K generalizing Q with
  | zero =>
    simp only [pow_zero] at hQ
    have hQ0 : Q = 0 := by omega
    subst hQ0
    simp [bitsToNat]
  | succ K ih =>
    let bLo : Fin K → Bool := fun i ↦ b i.castSucc
    let Qlo : ℕ := Q % 2 ^ K
    have hQlo_lt : Qlo < 2 ^ K := Nat.mod_lt Q (Nat.two_pow_pos K)
    have hQhi_bit : Q.testBit K = decide (2 ^ K ≤ Q) := by
      have hdiv : Q / 2 ^ K = if 2 ^ K ≤ Q then 1 else 0 := by
        by_cases hge : 2 ^ K ≤ Q
        · have hlt2 : Q < 2 * 2 ^ K := by rw [pow_succ'] at hQ; exact hQ
          have h1 : Q / 2 ^ K = 1 := by
            rw [Nat.div_eq_sub_div (Nat.two_pow_pos K) hge, Nat.div_eq_of_lt (by omega)]
          simp [hge, h1]
        · simp [hge, Nat.div_eq_of_lt (by omega : Q < 2 ^ K)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      by_cases hge : 2 ^ K ≤ Q <;> simp [hge]
    have hQ_decomp : Q = Qlo + if Q.testBit K then 2 ^ K else 0 := by
      rw [hQhi_bit]
      by_cases hge : 2 ^ K ≤ Q
      · simp only [hge, decide_true, ↓reduceIte, Qlo]
        have hlt2 : Q < 2 * 2 ^ K := by rw [pow_succ'] at hQ; exact hQ
        have hmod : Q % 2 ^ K = Q - 2 ^ K := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, Qlo]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    have hb_decomp : bitsToNat b = bitsToNat bLo + if b (Fin.last K) then 2 ^ K else 0 := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      simp [bLo, Fin.val_castSucc, Fin.val_last]
    have hbLo_lt : bitsToNat bLo < 2 ^ K := bitsToNat_lt bLo
    have hQlo_bit : ∀ i : Fin K, Qlo.testBit i.val = Q.testBit i.val := fun i ↦ by
      simp only [Qlo, Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]
    have hrec := ih hQlo_lt bLo
    constructor
    · rintro ⟨i, hQi, hm⟩
      rw [mcxCondition_eq_true_iff] at hm
      refine Fin.lastCases ?_ ?_ i hQi hm
      · intro hQK hmK
        simp only [Fin.val_last] at hQK
        rw [hQ_decomp, hb_decomp, hQK, hmK.1]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
      · intro i' hQi' hmi'
        have htop : b (Fin.last K) = Q.testBit K := hmi'.2 (Fin.last K) i'.isLt
        have hsub : ∃ idx : Fin K, Qlo.testBit idx.val = false ∧
            mcxCondition K Qlo idx bLo = true := by
          refine ⟨i', by rw [hQlo_bit]; exact hQi', (mcxCondition_eq_true_iff K Qlo i' bLo).mpr ?_⟩
          refine ⟨hmi'.1, fun j hj ↦ ?_⟩
          rw [hQlo_bit j]
          exact hmi'.2 j.castSucc hj
        have hlt_lo : Qlo < bitsToNat bLo := hrec.mp hsub
        rw [hQ_decomp, hb_decomp, htop]
        omega
    · intro hlt
      rw [hQ_decomp, hb_decomp] at hlt
      cases hQK : Q.testBit K <;> cases hbK : b (Fin.last K)
      · simp only [hQK, hbK, Bool.false_eq_true, ↓reduceIte, add_zero] at hlt
        obtain ⟨i', hQi', hmi'⟩ := hrec.mpr hlt
        rw [mcxCondition_eq_true_iff] at hmi'
        refine ⟨i'.castSucc, by simp only [Fin.val_castSucc]; rw [← hQlo_bit]; exact hQi',
          (mcxCondition_eq_true_iff (K + 1) Q i'.castSucc b).mpr ⟨hmi'.1, fun j hj ↦ ?_⟩⟩
        refine Fin.lastCases ?_ ?_ j hj
        · intro _; simp [hbK, hQK]
        · intro j' hj'
          change b j'.castSucc = Q.testBit j'.val
          rw [← hQlo_bit j']
          exact hmi'.2 j' hj'
      · refine ⟨Fin.last K, by simpa using hQK,
          (mcxCondition_eq_true_iff (K + 1) Q (Fin.last K) b).mpr ⟨hbK, fun j hj ↦ ?_⟩⟩
        have := j.isLt
        simp only [Fin.val_last] at hj
        omega
      · simp only [hQK, hbK, Bool.false_eq_true, ↓reduceIte, add_zero] at hlt
        omega
      · simp only [hQK, hbK, ↓reduceIte] at hlt
        have hlt_lo : Qlo < bitsToNat bLo := by omega
        obtain ⟨i', hQi', hmi'⟩ := hrec.mpr hlt_lo
        rw [mcxCondition_eq_true_iff] at hmi'
        refine ⟨i'.castSucc, by simp only [Fin.val_castSucc]; rw [← hQlo_bit]; exact hQi',
          (mcxCondition_eq_true_iff (K + 1) Q i'.castSucc b).mpr ⟨hmi'.1, fun j hj ↦ ?_⟩⟩
        refine Fin.lastCases ?_ ?_ j hj
        · intro _; simp [hbK, hQK]
        · intro j' hj'
          change b j'.castSucc = Q.testBit j'.val
          rw [← hQlo_bit j']
          exact hmi'.2 j' hj'

/-- Correctness of the threshold comparator permutation $[> Q]$ (`eqn:dq`, `main.tex:605`):
for every $Q < 2^K$, $[> Q]$ XORs $\mathbf{1}_{d > Q}$ into the target ancilla bit `a`. -/
theorem gtComparatorPerm_apply {K Q : ℕ} (hQ : Q < 2 ^ K) (b : Fin K → Bool) (a : Bool) :
    gtComparatorPerm K Q (b, a) = (b, a ^^ decide (Q < bitsToNat b)) := by
  unfold gtComparatorPerm
  rw [mcxGatePerm_list_prod]
  have hnodup : (gtComparatorIndices K Q).Nodup :=
    (List.nodup_finRange K).filter _
  have hdisj : (gtComparatorIndices K Q).Pairwise
      (fun i₁ i₂ ↦ ¬(mcxCondition K Q i₁ b = true ∧ mcxCondition K Q i₂ b = true)) := by
    have hmem : ∀ i ∈ gtComparatorIndices K Q, Q.testBit i.val = false := by
      intro i hi
      simp only [gtComparatorIndices, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hi
      exact hi
    have hpw : (gtComparatorIndices K Q).Pairwise (· ≠ ·) := hnodup
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro i₁ i₂ hi₁ hi₂ hne
    exact mcxCondition_pairwise_disjoint hne (hmem i₁ hi₁) (hmem i₂ hi₂) b
  rw [foldr_xor_of_pairwise_disjoint _ _ hdisj]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq, ← exists_mcxCondition_iff_gt hQ b]
  constructor
  · rintro ⟨i, hi, hm⟩
    simp only [gtComparatorIndices, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hi
    exact ⟨i, hi, hm⟩
  · rintro ⟨i, hi, hm⟩
    refine ⟨i, ?_, hm⟩
    simp [gtComparatorIndices, hi]

/-- Unitary correctness of $[> Q]$ on computational basis states (`eqn:dq`, `main.tex:605`). -/
theorem gtComparatorUnitary_eval_ket {K Q : ℕ} (hQ : Q < 2 ^ K) (b : Fin K → Bool) (a : Bool) :
    unitaryEquiv (gtComparatorUnitary K Q) (ket (b, a)) =
      ket (b, a ^^ decide (Q < bitsToNat b)) := by
  rw [gtComparatorUnitary, permUnitary_eval_ket, gtComparatorPerm_apply hQ]

/-- Double-flip prevention (`main.tex:594-614`): applying CNOT($y_t \to a_t$) followed by
($y_t = 0$)-controlled $[> Q]$ flips `a_t` iff $y_t = 1 \lor d > Q$ (without flipping twice). -/
theorem cnot_then_controlled_gtComparator {K Q : ℕ} (hQ : Q < 2 ^ K) (b : Fin K → Bool)
    (yt at_in : Bool) :
    let a₁ := at_in ^^ yt
    let a₂ := if yt = false then (gtComparatorPerm K Q (b, a₁)).2 else a₁
    a₂ = (at_in ^^ (yt || decide (Q < bitsToNat b))) := by
  dsimp only
  rw [gtComparatorPerm_apply hQ]
  cases yt <;> simp

/-- Concrete verification of Figure 4 (`fig:delta_q`, `main.tex:624-629`):
for $Q = 9$ (`01001` in $K = 5$ bits), $[> 9]$ decomposes into 3 MCX gates at zero-bit indices
`1, 2, 4` (corresponding to control qubits $d_4$, $d_4 d_3 d_2$, $d_4 d_3 d_2 d_1$ and control
states `1`, `011`, `0101`), and computes `decide (9 < d)` on all $32$ five-bit inputs. -/
theorem figure4_gtComparator_nine :
    gtComparatorIndices 5 9 = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩] ∧
    ∀ d : Fin 32,
      gtComparatorPerm 5 9 (natToBits 5 d.val, false) =
        (natToBits 5 d.val, decide (9 < d.val)) := by
  constructor
  · decide
  · intro d
    rw [gtComparatorPerm_apply (by decide : 9 < 2 ^ 5), bitsToNat_natToBits d.isLt, Bool.false_xor]

end Papers.arxiv_2308_08785

end
