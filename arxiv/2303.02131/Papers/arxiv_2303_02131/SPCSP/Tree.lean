module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Subroutines.Flag
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree State Representation, Conditional Splitting, and Linear Error Propagation

This module formalizes the mathematical backbone of Sections 2.2, 3.1--3.3, and Appendix C of
Gui et al. (`arXiv:2303.02131`):
1. Binary-tree subtree norms `subtreeNorm` and complex rotation angles `treeParams` (Eqs. 8, 25--26)
   for arbitrary complex unit states `ψ : Qubits n`, with exact telescoping product
   `prod_treeAmp_eq`.
2. Conditional prefix/suffix decomposition `splitPrefixState` / `splitSuffixState` (Section 3.3,
   Eq. 14) for `n = m + r`.
3. Linear error propagation along binary-tree paths (`tree_error_linear_bound`, Section 3.3 /
   Appendix A.5): per-node 2-qubit synthesis error `δ` accumulates to at most `r * δ` (rather than
   `2^r * δ`) across an `r`-qubit tree.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Real
open scoped Finset

/-! ### 1. Big-Endian Prefix-Value Arithmetic & Subtree Norms -/

/-- Big-endian bitstring decoding of a natural number `p < 2^n` into `Fin n → Bool`. -/
@[expose] def natToBitsBE (n : ℕ) (p : ℕ) : Fin n → Bool :=
  fun i => (p / 2 ^ (n - 1 - i.val)) % 2 = 1

theorem prefixVal_natToBitsBE (n : ℕ) (p : ℕ) (hp : p < 2 ^ n) (k : ℕ) (hk : k ≤ n) :
    prefixVal n (natToBitsBE n p) k hk = p / 2 ^ (n - k) := by
  induction k with
  | zero =>
    simp only [prefixVal_zero, Nat.sub_zero]
    exact (Nat.div_eq_of_lt hp).symm
  | succ k ih =>
    rw [prefixVal_succ, ih (by omega)]
    have hpow : 2 ^ (n - k) = 2 ^ (n - (k + 1)) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hdiv : p / 2 ^ (n - (k + 1)) =
        2 * (p / 2 ^ (n - k)) + (p / 2 ^ (n - (k + 1))) % 2 := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (p / 2 ^ (n - (k + 1))) 2
      omega
    have hbit : (if natToBitsBE n p ⟨k, hk⟩ then 1 else 0) =
        (p / 2 ^ (n - (k + 1))) % 2 := by
      simp only [natToBitsBE, show n - 1 - k = n - (k + 1) by omega]
      have hmod2 : (p / 2 ^ (n - (k + 1))) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : (p / 2 ^ (n - (k + 1))) % 2 = 1
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hbit, ← hdiv]

theorem natToBitsBE_prefixVal (n : ℕ) (x : Fin n → Bool) :
    natToBitsBE n (prefixVal n x n le_rfl) = x := by
  have haux : ∀ (k : ℕ) (hk : k ≤ n),
      prefixVal n x n le_rfl / 2 ^ (n - k) = prefixVal n x k hk := by
    intro k hk
    have hstep : ∀ (j : ℕ) (hj : j ≤ n) (hkj : k ≤ j),
        prefixVal n x j hj / 2 ^ (j - k) = prefixVal n x k (le_trans hkj hj) := by
      intro j hj
      induction j with
      | zero =>
        intro hkj
        have hk0 : k = 0 := by omega
        subst hk0; simp [prefixVal_zero]
      | succ j ih =>
        intro hkj
        by_cases hkj' : k = j + 1
        · subst hkj'; simp
        · have hlt : k ≤ j := by omega
          have hpow : 2 ^ (j + 1 - k) = 2 * 2 ^ (j - k) := by
            rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hdiv2 : prefixVal n x (j + 1) hj / 2 = prefixVal n x j (by omega) := by
            simp only [prefixVal_succ]
            cases x ⟨j, hj⟩ <;> simp
            omega
          rw [hdiv2, ih (by omega) hlt]
    exact hstep n le_rfl hk
  funext i
  have h1 := haux (i.val + 1) i.isLt
  simp only [natToBitsBE, show n - 1 - i.val = n - (i.val + 1) by omega, h1, prefixVal_succ]
  cases x i <;> simp

theorem prefixVal_inj (n : ℕ) {x y : Fin n → Bool}
    (h : prefixVal n x n le_rfl = prefixVal n y n le_rfl) : x = y := by
  rw [← natToBitsBE_prefixVal n x, ← natToBitsBE_prefixVal n y, h]

/-- Squared Euclidean norm of all basis amplitudes in `ψ : Qubits n` whose first `s` bits equal
`p : Fin (2^s)` (square of `S_{s, p}` in Eq. 8). -/
@[expose] noncomputable def subtreeNormSq {n : ℕ} (ψ : Qubits n) (s : ℕ) (hs : s ≤ n)
    (p : Fin (2 ^ s)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVal n x s hs = p.val), ‖ψ.ofLp x‖ ^ 2

/-- Subtree amplitude norm `S_{s, p} = √(∑_{prefix = p} |ψ_x|²)` (Eq. 8). -/
@[expose] noncomputable def subtreeNorm {n : ℕ} (ψ : Qubits n) (s : ℕ) (hs : s ≤ n)
    (p : Fin (2 ^ s)) : ℝ :=
  Real.sqrt (subtreeNormSq ψ s hs p)

theorem subtreeNormSq_nonneg {n : ℕ} (ψ : Qubits n) (s : ℕ) (hs : s ≤ n) (p : Fin (2 ^ s)) :
    0 ≤ subtreeNormSq ψ s hs p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem subtreeNorm_nonneg {n : ℕ} (ψ : Qubits n) (s : ℕ) (hs : s ≤ n) (p : Fin (2 ^ s)) :
    0 ≤ subtreeNorm ψ s hs p :=
  Real.sqrt_nonneg _

theorem subtreeNorm_sq {n : ℕ} (ψ : Qubits n) (s : ℕ) (hs : s ≤ n) (p : Fin (2 ^ s)) :
    subtreeNorm ψ s hs p ^ 2 = subtreeNormSq ψ s hs p :=
  Real.sq_sqrt (subtreeNormSq_nonneg ψ s hs p)

theorem subtreeNormSq_zero {n : ℕ} (ψ : Qubits n) :
    subtreeNormSq ψ 0 (Nat.zero_le n) ⟨0, by simp⟩ = ‖ψ‖ ^ 2 := by
  rw [subtreeNormSq, EuclideanSpace.norm_sq_eq]
  have hf : Finset.univ.filter (fun x : Fin n → Bool =>
      prefixVal n x 0 (Nat.zero_le n) = 0) = Finset.univ := by
    ext x; simp [prefixVal_zero]
  rw [hf]

theorem subtreeNormSq_leaf {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    subtreeNormSq ψ n le_rfl (prefixValFin n x n le_rfl) = ‖ψ.ofLp x‖ ^ 2 := by
  rw [subtreeNormSq]
  have hf : Finset.univ.filter (fun y : Fin n → Bool =>
      prefixVal n y n le_rfl = (prefixValFin n x n le_rfl).val) = {x} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, prefixValFin_eq]
    exact ⟨fun h => prefixVal_inj n h, fun h => by rw [h]⟩
  rw [hf, Finset.sum_singleton]

theorem subtreeNormSq_split {n : ℕ} (ψ : Qubits n) (s : Fin n) (p : Fin (2 ^ s.val)) :
    subtreeNormSq ψ s.val (le_of_lt s.isLt) p =
      subtreeNormSq ψ (s.val + 1) s.isLt ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ +
      subtreeNormSq ψ (s.val + 1) s.isLt
        ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
  simp only [subtreeNormSq]
  let A := Finset.univ.filter
    (fun x : Fin n → Bool => prefixVal n x s.val (le_of_lt s.isLt) = p.val)
  let A0 := Finset.univ.filter
    (fun x : Fin n → Bool => prefixVal n x (s.val + 1) s.isLt = 2 * p.val)
  let A1 := Finset.univ.filter
    (fun x : Fin n → Bool => prefixVal n x (s.val + 1) s.isLt = 2 * p.val + 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have hv0 := (Finset.mem_filter.mp h0).2
    have hv1 := (Finset.mem_filter.mp h1).2
    omega
  have hunion : A = A0 ∪ A1 := by
    ext x
    simp only [A, A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [prefixVal_succ]
    cases x ⟨s.val, s.isLt⟩ <;> simp <;> omega
  rw [show Finset.univ.filter (fun x : Fin n → Bool =>
      prefixVal n x s.val (le_of_lt s.isLt) = p.val) = A from rfl,
    hunion, Finset.sum_union hdisj]

/-! ### 2. Complex Binary-Tree Rotation Parameters (Eqs. 8, 25--26) -/

/-- Exact complex rotation parameters `(θ, φ₀, φ₁)` at node `(s, p)` of the binary tree for
`ψ : Qubits n` (Section 2.2 Eq. 8 and Appendix C Eqs. 25--26):
- For internal levels `s + 1 < n`: `φ₀ = φ₁ = 0`, `θ = 2 arccos(S_{s+1, 2p} / S_{s, p})`.
- For the leaf level `s + 1 = n`: `φ₀ = arg(ψ_{2p})`, `φ₁ = arg(ψ_{2p+1})`,
  `θ = 2 arccos(|ψ_{2p}| / S_{n-1, p})`. -/
@[expose] noncomputable def treeParams {n : ℕ} (ψ : Qubits n) (s : Fin n)
    (p : Fin (2 ^ s.val)) : ℝ × ℝ × ℝ :=
  let S := subtreeNorm ψ s.val (le_of_lt s.isLt) p
  let S0 := subtreeNorm ψ (s.val + 1) s.isLt
    ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
  let θ := if S = 0 then 0 else 2 * Real.arccos (S0 / S)
  if hlast : s.val + 1 = n then
    let x0 := natToBitsBE n (2 * p.val)
    let x1 := natToBitsBE n (2 * p.val + 1)
    (θ, Complex.arg (ψ.ofLp x0), Complex.arg (ψ.ofLp x1))
  else
    (θ, 0, 0)

/-- Single-qubit amplitude prepared from `(θ, φ₀, φ₁)` on outcome `b : Bool`:
`e^{iφ₀} cos(θ/2)` if `b = false`, `e^{iφ₁} sin(θ/2)` if `b = true`. -/
@[expose] noncomputable def treeAmp (par : ℝ × ℝ × ℝ) (b : Bool) : ℂ :=
  if b then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
  else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ)

theorem treeAmp_eq (par : ℝ × ℝ × ℝ) (b : Bool) :
    treeAmp par b =
      if b then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
      else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ) := rfl

theorem treeAmp_unit (par : ℝ × ℝ × ℝ) :
    ‖treeAmp par false‖ ^ 2 + ‖treeAmp par true‖ ^ 2 = 1 := by
  have hexp (φ : ℝ) : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simp only [treeAmp, Bool.false_eq_true, ↓reduceIte, norm_mul, hexp, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (par.1 / 2)

/-- **Exact Binary-Tree Telescoping Product (Eqs. 8, 25--26)**:
For any `n ≥ 1`, any unit state `ψ : Qubits n` (`‖ψ‖ = 1`), and any basis string `x : Fin n → Bool`,
the product of `treeAmp (treeParams ψ s (prefixValFin n x s _)) (x s)` over `s : Fin n` equals
`ψ.ofLp x` identically! -/
theorem prod_treeAmp_eq {n : ℕ} (hn : 1 ≤ n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (x : Fin n → Bool) :
    (∏ s : Fin n, treeAmp (treeParams ψ s (prefixValFin n x s.val (le_of_lt s.isLt))) (x s)) =
      ψ.ofLp x := by
  have hcos_sin (s : Fin n) (p : Fin (2 ^ s.val))
      (hS : subtreeNorm ψ s.val (le_of_lt s.isLt) p ≠ 0) :
      Real.cos ((treeParams ψ s p).1 / 2) =
        subtreeNorm ψ (s.val + 1) s.isLt
          ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ /
        subtreeNorm ψ s.val (le_of_lt s.isLt) p ∧
      Real.sin ((treeParams ψ s p).1 / 2) =
        subtreeNorm ψ (s.val + 1) s.isLt
          ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ /
        subtreeNorm ψ s.val (le_of_lt s.isLt) p := by
    let S := subtreeNorm ψ s.val (le_of_lt s.isLt) p
    let S0 := subtreeNorm ψ (s.val + 1) s.isLt
      ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
    let S1 := subtreeNorm ψ (s.val + 1) s.isLt
      ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
    have hS_pos : 0 < S := lt_of_le_of_ne (subtreeNorm_nonneg ..) (Ne.symm hS)
    have hS0_nn : 0 ≤ S0 := subtreeNorm_nonneg ..
    have hS1_nn : 0 ≤ S1 := subtreeNorm_nonneg ..
    have hpyth : S0 ^ 2 + S1 ^ 2 = S ^ 2 := by
      rw [subtreeNorm_sq, subtreeNorm_sq, subtreeNorm_sq]
      exact (subtreeNormSq_split ψ s p).symm
    have hS0_le : S0 ≤ S := by nlinarith [sq_nonneg S1]
    have hratio_ge : -1 ≤ S0 / S := by
      have : 0 ≤ S0 / S := div_nonneg hS0_nn hS_pos.le; linarith
    have hratio_le : S0 / S ≤ 1 := (div_le_one hS_pos).mpr hS0_le
    have hθ : (treeParams ψ s p).1 / 2 = Real.arccos (S0 / S) := by
      simp only [treeParams]
      split_ifs with h1 <;> simp [S, S0]
    rw [hθ, Real.cos_arccos hratio_ge hratio_le, Real.sin_arccos]
    refine ⟨rfl, ?_⟩
    have h1 : 1 - (S0 / S) ^ 2 = (S1 / S) ^ 2 := by
      field_simp [hS]; linarith
    rw [h1, Real.sqrt_sq (div_nonneg hS1_nn hS_pos.le)]
  -- Induction on prefix length `k < n`: product over `s < k` equals `(S_k : ℂ)`.
  have hpre : ∀ (k : ℕ) (hk : k < n),
      (∏ s : Fin k,
        treeAmp (treeParams ψ ⟨s.val, by omega⟩
          (prefixValFin n x s.val (by omega))) (x ⟨s.val, by omega⟩)) =
      (subtreeNorm ψ k (le_of_lt hk) (prefixValFin n x k (le_of_lt hk)) : ℂ) := by
    intro k; induction k with
    | zero =>
      intro hk
      simp only [Finset.univ_eq_empty, Finset.prod_empty, subtreeNorm]
      have h0 : prefixValFin n x 0 (le_of_lt hk) = ⟨0, by simp⟩ := Fin.ext rfl
      rw [h0, subtreeNormSq_zero, hψ, one_pow, Real.sqrt_one, Complex.ofReal_one]
    | succ k ih =>
      intro hk
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      set s : Fin n := ⟨k, by omega⟩
      set p : Fin (2 ^ k) := prefixValFin n x k (le_of_lt (by omega : k < n))
      have hnotlast : ¬(s.val + 1 = n) := by dsimp [s]; omega
      have hpar2 : (treeParams ψ s p).2.1 = 0 ∧ (treeParams ψ s p).2.2 = 0 := by
        simp [treeParams, hnotlast]
      by_cases hS : subtreeNorm ψ k (le_of_lt (by omega : k < n)) p = 0
      · have hchild0 : subtreeNorm ψ (k + 1) (le_of_lt hk)
            (prefixValFin n x (k + 1) (le_of_lt hk)) = 0 := by
          have hsp := subtreeNormSq_split ψ s p
          rw [← subtreeNorm_sq, hS, zero_pow (by norm_num)] at hsp
          have h0_nn := subtreeNormSq_nonneg ψ (k + 1) (le_of_lt hk)
            ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
          have h1_nn := subtreeNormSq_nonneg ψ (k + 1) (le_of_lt hk)
            ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
          have hsq0 : subtreeNormSq ψ (k + 1) (le_of_lt hk)
              (prefixValFin n x (k + 1) (le_of_lt hk)) = 0 := by
            cases hxk : x s
            · have heq : prefixValFin n x (k + 1) (le_of_lt hk) =
                  ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
                apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
                have hxk' : x ⟨k, le_of_lt hk⟩ = false := hxk
                simp [hxk']
              rw [heq]; linarith
            · have heq : prefixValFin n x (k + 1) (le_of_lt hk) =
                  ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
                apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
                have hxk' : x ⟨k, le_of_lt hk⟩ = true := hxk
                simp [hxk']
              rw [heq]; linarith
          rw [subtreeNorm, hsq0, Real.sqrt_zero]
        rw [hS, hchild0, Complex.ofReal_zero, zero_mul]
      · have ⟨hcos, hsin⟩ := hcos_sin s p hS
        change (subtreeNorm ψ k (le_of_lt (by omega : k < n)) p : ℂ) *
          treeAmp (treeParams ψ s p) (x s) = _
        simp only [treeAmp, hpar2.1, hpar2.2, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          one_mul]
        cases hxk : x s
        · simp only [Bool.false_eq_true, ↓reduceIte, hcos]
          have heq : prefixValFin n x (k + 1) (le_of_lt hk) =
              ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
            apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
            have hxk' : x ⟨k, le_of_lt hk⟩ = false := hxk
            simp [hxk']
          rw [heq, Complex.ofReal_div]
          have hSc : (subtreeNorm ψ k (le_of_lt (by omega : k < n)) p : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hS
          exact mul_div_cancel₀ _ hSc
        · simp only [↓reduceIte, hsin]
          have heq : prefixValFin n x (k + 1) (le_of_lt hk) =
              ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
            apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
            have hxk' : x ⟨k, le_of_lt hk⟩ = true := hxk
            simp [hxk']
          rw [heq, Complex.ofReal_div]
          have hSc : (subtreeNorm ψ k (le_of_lt (by omega : k < n)) p : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hS
          exact mul_div_cancel₀ _ hSc
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_castSucc]
    have hcast_eq :
        (∏ i : Fin m, treeAmp (treeParams ψ i.castSucc
          (prefixValFin (m + 1) x i.castSucc.val (le_of_lt i.castSucc.isLt))) (x i.castSucc)) =
        (subtreeNorm ψ m (Nat.le_succ m) (prefixValFin (m + 1) x m (Nat.le_succ m)) : ℂ) :=
      hpre m (Nat.lt_succ_self m)
    rw [hcast_eq]
    set s : Fin (m + 1) := Fin.last m
    set p : Fin (2 ^ m) := prefixValFin (m + 1) x m (Nat.le_succ m)
    by_cases hS : subtreeNorm ψ m (Nat.le_succ m) p = 0
    · have hx0 : ψ.ofLp x = 0 := by
        have hsp := subtreeNormSq_split ψ s p
        dsimp only [s, Fin.val_last] at hsp
        rw [← subtreeNorm_sq, hS, zero_pow (by norm_num)] at hsp
        have h0_nn := subtreeNormSq_nonneg ψ (m + 1) le_rfl
          ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
        have h1_nn := subtreeNormSq_nonneg ψ (m + 1) le_rfl
          ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩
        have hleaf : ‖ψ.ofLp x‖ ^ 2 = 0 := by
          rw [← subtreeNormSq_leaf ψ x]
          cases hxm : x s
          · have heq : prefixValFin (m + 1) x (m + 1) le_rfl =
                ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
              apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
              have hxm' : x ⟨m, Nat.lt_succ_self m⟩ = false := hxm
              simp [hxm']
            rw [heq]; linarith
          · have heq : prefixValFin (m + 1) x (m + 1) le_rfl =
                ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
              apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
              have hxm' : x ⟨m, Nat.lt_succ_self m⟩ = true := hxm
              simp [hxm']
            rw [heq]; linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hleaf)
      rw [hS, hx0, Complex.ofReal_zero, zero_mul]
    · have ⟨hcos, hsin⟩ := hcos_sin s p hS
      have hSc : (subtreeNorm ψ m (Nat.le_succ m) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
      have hlast : s.val + 1 = m + 1 := rfl
      have hx_eq : natToBitsBE (m + 1) (2 * p.val + if x s then 1 else 0) = x := by
        have hv : 2 * p.val + (if x s then 1 else 0) = prefixVal (m + 1) x (m + 1) le_rfl := rfl
        rw [hv, natToBitsBE_prefixVal]
      change (subtreeNorm ψ m (Nat.le_succ m) p : ℂ) * treeAmp (treeParams ψ s p) (x s) = _
      cases hxm : x s
      · have hx0 : natToBitsBE (m + 1) (2 * p.val) = x := by simpa [hxm] using hx_eq
        have heq : prefixValFin (m + 1) x (m + 1) le_rfl =
            ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
          apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
          have hxm' : x ⟨m, Nat.lt_succ_self m⟩ = false := hxm
          simp [hxm']
        have hnorm : subtreeNorm ψ (m + 1) le_rfl
            ⟨2 * p.val, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ = ‖ψ.ofLp x‖ := by
          rw [← heq, subtreeNorm, subtreeNormSq_leaf, Real.sqrt_sq (norm_nonneg _)]
        simp only [treeAmp, Bool.false_eq_true, ↓reduceIte, hcos]
        dsimp only [s, Fin.val_last]
        rw [hnorm]
        have hφ : (treeParams ψ s p).2.1 = Complex.arg (ψ.ofLp x) := by
          simp only [treeParams, hlast, ↓reduceDIte, hx0]
        rw [hφ, Complex.ofReal_div]
        calc (subtreeNorm ψ m (Nat.le_succ m) p : ℂ) *
              (Complex.exp (Complex.I * (Complex.arg (ψ.ofLp x) : ℂ)) *
                ((‖ψ.ofLp x‖ : ℂ) / (subtreeNorm ψ m (Nat.le_succ m) p : ℂ)))
            = (‖ψ.ofLp x‖ : ℂ) * Complex.exp ((Complex.arg (ψ.ofLp x) : ℂ) * Complex.I) := by
                field_simp [hSc]
          _ = ψ.ofLp x := Complex.norm_mul_exp_arg_mul_I (ψ.ofLp x)
      · have hx1 : natToBitsBE (m + 1) (2 * p.val + 1) = x := by simpa [hxm] using hx_eq
        have heq : prefixValFin (m + 1) x (m + 1) le_rfl =
            ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ := by
          apply Fin.ext; simp only [prefixValFin_val, prefixVal_succ, p]
          have hxm' : x ⟨m, Nat.lt_succ_self m⟩ = true := hxm
          simp [hxm']
        have hnorm : subtreeNorm ψ (m + 1) le_rfl
            ⟨2 * p.val + 1, by rw [Nat.pow_succ]; have := p.isLt; omega⟩ = ‖ψ.ofLp x‖ := by
          rw [← heq, subtreeNorm, subtreeNormSq_leaf, Real.sqrt_sq (norm_nonneg _)]
        simp only [treeAmp, ↓reduceIte, hsin]
        dsimp only [s, Fin.val_last]
        rw [hnorm]
        have hφ : (treeParams ψ s p).2.2 = Complex.arg (ψ.ofLp x) := by
          simp only [treeParams, hlast, ↓reduceDIte, hx1]
        rw [hφ, Complex.ofReal_div]
        calc (subtreeNorm ψ m (Nat.le_succ m) p : ℂ) *
              (Complex.exp (Complex.I * (Complex.arg (ψ.ofLp x) : ℂ)) *
                ((‖ψ.ofLp x‖ : ℂ) / (subtreeNorm ψ m (Nat.le_succ m) p : ℂ)))
            = (‖ψ.ofLp x‖ : ℂ) * Complex.exp ((Complex.arg (ψ.ofLp x) : ℂ) * Complex.I) := by
                field_simp [hSc]
          _ = ψ.ofLp x := Complex.norm_mul_exp_arg_mul_I (ψ.ofLp x)

/-! ### 3. Conditional Prefix/Suffix State Decomposition (`n = m + r`, Eq. 14) -/

/-- Concatenate prefix `d : Fin m → Bool` and suffix `e : Fin r → Bool` into
`Fin (m + r) → Bool`. -/
@[expose] def concatBits {m r : ℕ} (d : Fin m → Bool) (e : Fin r → Bool) : Fin (m + r) → Bool :=
  fun i => if h : i.val < m then d ⟨i.val, h⟩ else e ⟨i.val - m, by omega⟩

theorem concatBits_apply {m r : ℕ} (d : Fin m → Bool) (e : Fin r → Bool) (i : Fin (m + r)) :
    concatBits d e i = if h : i.val < m then d ⟨i.val, h⟩ else e ⟨i.val - m, by omega⟩ := rfl

/-- Equivalence `(Fin (m + r) → Bool) ≃ (Fin m → Bool) × (Fin r → Bool)`. -/
@[expose] def splitBitsEquiv (m r : ℕ) :
    (Fin (m + r) → Bool) ≃ (Fin m → Bool) × (Fin r → Bool) where
  toFun x := (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨m + j.val, by omega⟩)
  invFun p := concatBits p.1 p.2
  left_inv x := by
    funext i; simp only [concatBits]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [concatBits, i.isLt]
    · simp only [concatBits, show ¬(m + i.val < m) by omega, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

theorem prefixVal_concatBits_le {m r : ℕ} (d : Fin m → Bool) (e : Fin r → Bool)
    (k : ℕ) (hk : k ≤ m) :
    prefixVal (m + r) (concatBits d e) k (by omega) = prefixVal m d k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixVal_succ, ih (by omega), concatBits, show k < m by omega, ↓reduceDIte]

/-- Prefix marginal state `|ψ_pre⟩ : Qubits m` of `ψ : Qubits (m + r)` (Section 3.3):
`(splitPrefixState ψ).ofLp d = S_{m, d} ≥ 0`. -/
@[expose] noncomputable def splitPrefixState {m r : ℕ} (ψ : Qubits (m + r)) : Qubits m :=
  WithLp.toLp 2 fun d : Fin m → Bool =>
    (Real.sqrt (∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2) : ℂ)

/-- Conditional suffix state `|ψ^{(d)}⟩ : Qubits r` of `ψ : Qubits (m + r)` conditioned on
prefix `d : Fin m → Bool` (Eq. 14). Equals `|0^r⟩` if the prefix has zero probability. -/
@[expose] noncomputable def splitSuffixState {m r : ℕ} (ψ : Qubits (m + r))
    (d : Fin m → Bool) : Qubits r :=
  let s := Real.sqrt (∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2)
  if s = 0 then ket (fun _ => false)
  else WithLp.toLp 2 fun e : Fin r → Bool => ψ.ofLp (concatBits d e) / (s : ℂ)

theorem norm_splitPrefixState {m r : ℕ} (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) :
    ‖splitPrefixState ψ‖ = 1 := by
  have hsq : ‖splitPrefixState ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ d : Fin m → Bool,
        ‖(splitPrefixState ψ).ofLp d‖ ^ 2 =
          ∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2 := fun d => by
      simp only [splitPrefixState, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    have heq := Fintype.sum_equiv (splitBitsEquiv m r).symm
      (fun p : (Fin m → Bool) × (Fin r → Bool) => ‖ψ.ofLp (concatBits p.1 p.2)‖ ^ 2)
      (fun x : Fin (m + r) → Bool => ‖ψ.ofLp x‖ ^ 2)
      (fun _ => rfl)
    rw [heq, ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  nlinarith [norm_nonneg (splitPrefixState ψ)]

theorem norm_splitSuffixState {m r : ℕ} (ψ : Qubits (m + r)) (d : Fin m → Bool) :
    ‖splitSuffixState ψ d‖ = 1 := by
  simp only [splitSuffixState]
  set s := Real.sqrt (∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2)
  split_ifs with hs
  · exact norm_ket _
  · have hsq : ‖WithLp.toLp 2 (fun e : Fin r → Bool =>
        ψ.ofLp (concatBits d e) / (s : ℂ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
        ← Finset.sum_div]
      have hssq : s ^ 2 = ∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hne : (∑ e : Fin r → Bool, ‖ψ.ofLp (concatBits d e)‖ ^ 2) ≠ 0 := by
        rw [← hssq]; exact pow_ne_zero 2 hs
      rw [hssq]; exact div_self hne
    nlinarith [norm_nonneg (WithLp.toLp 2 fun e : Fin r → Bool =>
      ψ.ofLp (concatBits d e) / (s : ℂ))]

theorem splitPrefix_mul_splitSuffix {m r : ℕ} (ψ : Qubits (m + r))
    (d : Fin m → Bool) (e : Fin r → Bool) :
    (splitPrefixState ψ).ofLp d * (splitSuffixState ψ d).ofLp e =
      ψ.ofLp (concatBits d e) := by
  simp only [splitPrefixState, splitSuffixState]
  set s := Real.sqrt (∑ e' : Fin r → Bool, ‖ψ.ofLp (concatBits d e')‖ ^ 2)
  split_ifs with hs
  · rw [hs, Complex.ofReal_zero, zero_mul]
    have hsum0 : ∑ e' : Fin r → Bool, ‖ψ.ofLp (concatBits d e')‖ ^ 2 = 0 := by
      have h1 : s ^ 2 = ∑ e' : Fin r → Bool, ‖ψ.ofLp (concatBits d e')‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun e' _ => sq_nonneg ‖ψ.ofLp (concatBits d e')‖)
      rw [hs] at h1; linarith
    have he0 : ‖ψ.ofLp (concatBits d e)‖ ^ 2 = 0 :=
      le_antisymm (hsum0 ▸ Finset.single_le_sum (fun e' _ => sq_nonneg ‖ψ.ofLp (concatBits d e')‖)
        (Finset.mem_univ e)) (sq_nonneg _)
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp he0)).symm
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs)

/-! ### 4. Linear Error Propagation Along Binary Trees (Section 3.3 / Appendix A.5) -/

/-- **Linear Binary-Tree Error Propagation (`≤ r * δ`, Appendix A.5)**:
Suppose every node `(s, p)` in a binary tree of height `r` prepares a normalized 2-qubit state
`v s p : Bool × Bool → ℂ` (ancilla × target) within Euclidean distance `δ ≥ 0` of
`|0⟩_anc ⊗ (c s p false |0⟩ + c s p true |1⟩)` (with `|c(0)|² + |c(1)|² = 1`).
Then after `SPF` + `FLAG` + exact adjoint uncomputation of all non-path nodes, the resulting
state has Euclidean distance at most `r * δ` from the ideal state `|target⟩ ⊗ |0^r⟩`! -/
theorem tree_error_linear_bound (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (c : (s : Fin r) → Fin (2 ^ s.val) → Bool → ℂ)
    (hc : ∀ s p, ‖c s p false‖ ^ 2 + ‖c s p true‖ ^ 2 = 1)
    (v : (s : Fin r) → Fin (2 ^ s.val) → Bool → Bool → ℂ)
    (hv : ∀ s p, ∑ a : Bool, ∑ b : Bool, ‖v s p a b‖ ^ 2 = 1)
    (herr : ∀ s p,
      ‖v s p false false - c s p false‖ ^ 2 + ‖v s p false true - c s p true‖ ^ 2 +
      ‖v s p true false‖ ^ 2 + ‖v s p true true‖ ^ 2 ≤ δ ^ 2) :
    Real.sqrt (∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
      ‖(∏ s : Fin r, v s (prefixValFin r e s.val (le_of_lt s.isLt)) (a s) (e s)) -
       (if ∀ s, a s = false then
          ∏ s : Fin r, c s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)
        else 0)‖ ^ 2) ≤ (r : ℝ) * δ := by
  induction r with
  | zero =>
    have hsum0 : ∑ e : Fin 0 → Bool, ∑ a : Fin 0 → Bool,
        ‖(∏ s : Fin 0, v s (prefixValFin 0 e s.val (le_of_lt s.isLt)) (a s) (e s)) -
         (if ∀ s : Fin 0, a s = false then
            ∏ s : Fin 0, c s (prefixValFin 0 e s.val (le_of_lt s.isLt)) (e s)
          else 0)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun a _ => ?_
      simp
    rw [hsum0, Real.sqrt_zero, Nat.cast_zero, zero_mul]
  | succ r ih =>
    have hpre_cons : ∀ (m : ℕ) (b : Bool) (e' : Fin m → Bool) (k : ℕ) (hk : k ≤ m),
        prefixVal (m + 1) (Fin.cons (α := fun _ => Bool) b e') (k + 1) (Nat.succ_le_succ hk) =
          (if b then 2 ^ k else 0) + prefixVal m e' k hk := by
      intro m b e' k; induction k with
      | zero => intro _; cases b <;> simp [prefixVal_succ, prefixVal_zero]
      | succ k ihk =>
        intro hk
        rw [prefixVal_succ, ihk (by omega), prefixVal_succ]
        have hc_succ : Fin.cons (α := fun _ => Bool) b e' ⟨k + 1, Nat.succ_le_succ hk⟩ =
            e' ⟨k, hk⟩ := rfl
        rw [hc_succ]
        cases b <;> simp [Nat.pow_succ]; ring
    let childP (b : Bool) (s : Fin r) (p : Fin (2 ^ s.val)) : Fin (2 ^ (s.val + 1)) :=
      ⟨(if b then 2 ^ s.val else 0) + p.val, by
        rw [Nat.pow_succ]; cases b <;> (have := p.isLt; simp; omega)⟩
    let cSub (b : Bool) (s : Fin r) (p : Fin (2 ^ s.val)) : Bool → ℂ :=
      c s.succ (childP b s p)
    let vSub (b : Bool) (s : Fin r) (p : Fin (2 ^ s.val)) : Bool → Bool → ℂ :=
      v s.succ (childP b s p)
    let A (b : Bool) : EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool)) :=
      WithLp.toLp 2 fun ea =>
        ∏ s : Fin r, vSub b s (prefixValFin r ea.1 s.val (le_of_lt s.isLt)) (ea.2 s) (ea.1 s)
    let B (b : Bool) : EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool)) :=
      WithLp.toLp 2 fun ea =>
        if ∀ s : Fin r, ea.2 s = false then
          ∏ s : Fin r, cSub b s (prefixValFin r ea.1 s.val (le_of_lt s.isLt)) (ea.1 s)
        else 0
    have hIH (b : Bool) : ‖A b - B b‖ ≤ (r : ℝ) * δ := by
      have hsub := ih (cSub b) (fun s p => hc s.succ (childP b s p))
        (vSub b) (fun s p => hv s.succ (childP b s p)) (fun s p => herr s.succ (childP b s p))
      have hnorm : ‖A b - B b‖ = Real.sqrt (∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
          ‖(A b).ofLp (e, a) - (B b).ofLp (e, a)‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
        rfl
      rw [hnorm]; exact hsub
    have hnormB : ∀ (m : ℕ) (cm : (s : Fin m) → Fin (2 ^ s.val) → Bool → ℂ),
        (∀ s p, ‖cm s p false‖ ^ 2 + ‖cm s p true‖ ^ 2 = 1) →
        ∑ e : Fin m → Bool,
          ‖∏ s : Fin m, cm s (prefixValFin m e s.val (le_of_lt s.isLt)) (e s)‖ ^ 2 = 1 := by
      intro m; induction m with
      | zero => intro _ _; simp
      | succ m ihm =>
        intro cm hcm
        let eSplit : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
            invFun := fun f => (f 0, fun i => f i.succ)
            left_inv := fun ⟨_, _⟩ => by ext <;> rfl
            right_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i }
        rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
        have hbranch (b : Bool) :
            ∑ e' : Fin m → Bool,
              ‖∏ s : Fin (m + 1), cm s (prefixValFin (m + 1)
                (Fin.cons (α := fun _ => Bool) b e') s.val (le_of_lt s.isLt))
                (Fin.cons (α := fun _ => Bool) b e' s)‖ ^ 2 =
            ‖cm 0 ⟨0, by simp⟩ b‖ ^ 2 := by
          have hfac (e' : Fin m → Bool) :
              ‖∏ s : Fin (m + 1), cm s (prefixValFin (m + 1)
                (Fin.cons (α := fun _ => Bool) b e') s.val (le_of_lt s.isLt))
                (Fin.cons (α := fun _ => Bool) b e' s)‖ ^ 2 =
              ‖cm 0 ⟨0, by simp⟩ b‖ ^ 2 *
              ‖∏ s : Fin m, cm s.succ ⟨(if b then 2 ^ s.val else 0) +
                (prefixValFin m e' s.val (le_of_lt s.isLt)).val, by
                  rw [Fin.val_succ, Nat.pow_succ]
                  have hlt := (prefixValFin m e' s.val (le_of_lt s.isLt)).isLt
                  cases b <;> (simp; omega)⟩ (e' s)‖ ^ 2 := by
            rw [Fin.prod_univ_succ, norm_mul, mul_pow]
            congr 1; congr 1; congr 1
            refine Finset.prod_congr rfl fun s _ => ?_
            simp only [Fin.cons_succ]
            congr 1; apply Fin.ext
            exact hpre_cons m b e' s.val (le_of_lt s.isLt)
          simp_rw [hfac, ← Finset.mul_sum]
          rw [ihm (fun s p => cm s.succ ⟨(if b then 2 ^ s.val else 0) + p.val, by
            rw [Fin.val_succ, Nat.pow_succ]; cases b <;> (have := p.isLt; simp; omega)⟩)
            (fun s p => hcm s.succ _), mul_one]
        simp only [eSplit, Equiv.coe_fn_mk]
        rw [hbranch true, hbranch false, add_comm]
        exact hcm 0 ⟨0, by simp⟩
    have hB_sq (b : Bool) : ‖B b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h1 : ∀ e : Fin r → Bool,
          ∑ a : Fin r → Bool, ‖(B b).ofLp (e, a)‖ ^ 2 =
            ‖∏ s : Fin r, cSub b s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)‖ ^ 2 := by
        intro e
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [B]
        · intro a _ hne
          have hnot : ¬(∀ s, a s = false) := fun h => hne (funext h)
          simp [B, hnot]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [h1]
      exact hnormB r (cSub b) (fun s p => hc s.succ (childP b s p))
    -- Express the `(r+1)`-level vector difference as `X - Z = (X - Y) + (Y - Z)` in
    -- `EuclideanSpace ℂ (Bool × Bool × ((Fin r → Bool) × (Fin r → Bool)))`!
    let p0 : Fin (2 ^ (0 : Fin (r + 1)).val) := ⟨0, by simp⟩
    let X : EuclideanSpace ℂ (Bool × Bool × ((Fin r → Bool) × (Fin r → Bool))) :=
      WithLp.toLp 2 fun q => v 0 p0 q.2.1 q.1 * (A q.1).ofLp q.2.2
    let Y : EuclideanSpace ℂ (Bool × Bool × ((Fin r → Bool) × (Fin r → Bool))) :=
      WithLp.toLp 2 fun q => v 0 p0 q.2.1 q.1 * (B q.1).ofLp q.2.2
    let Z : EuclideanSpace ℂ (Bool × Bool × ((Fin r → Bool) × (Fin r → Bool))) :=
      WithLp.toLp 2 fun q => (if q.2.1 = false then c 0 p0 q.1 else 0) * (B q.1).ofLp q.2.2
    -- Identify the LHS with `‖X - Z‖`!
    have hLHS : Real.sqrt (∑ e : Fin (r + 1) → Bool, ∑ a : Fin (r + 1) → Bool,
        ‖(∏ s : Fin (r + 1), v s (prefixValFin (r + 1) e s.val (le_of_lt s.isLt)) (a s) (e s)) -
         (if ∀ s, a s = false then
            ∏ s : Fin (r + 1), c s (prefixValFin (r + 1) e s.val (le_of_lt s.isLt)) (e s)
          else 0)‖ ^ 2) = ‖X - Z‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      let eAll : (Bool × Bool × ((Fin r → Bool) × (Fin r → Bool))) ≃
          ((Fin (r + 1) → Bool) × (Fin (r + 1) → Bool)) :=
        { toFun := fun q => (Fin.cons q.1 q.2.2.1, Fin.cons q.2.1 q.2.2.2)
          invFun := fun ea => (ea.1 0, ea.2 0, (fun i => ea.1 i.succ, fun i => ea.2 i.succ))
          left_inv := fun ⟨_, _, _, _⟩ => by rfl
          right_inv := fun ⟨e, a⟩ => by
            ext i
            · exact Fin.cases rfl (fun _ => rfl) i
            · exact Fin.cases rfl (fun _ => rfl) i }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eAll.symm _ _ fun ea => ?_)
      simp only [eAll, Equiv.coe_fn_symm_mk, WithLp.ofLp_sub, Pi.sub_apply, X, Z, A, B,
        vSub, cSub]
      congr 1; congr 1; congr 1
      · rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        congr 1; apply Fin.ext
        have hcons : Fin.cons (ea.1 0) (fun i : Fin r => ea.1 i.succ) = ea.1 := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        have hp := hpre_cons r (ea.1 0) (fun i => ea.1 i.succ) s.val (le_of_lt s.isLt)
        rw [hcons] at hp; exact hp
      · have hall : (∀ s : Fin (r + 1), ea.2 s = false) ↔
            ea.2 0 = false ∧ ∀ s : Fin r, ea.2 s.succ = false :=
          ⟨fun h => ⟨h 0, fun s => h s.succ⟩, fun ⟨h0, hs⟩ s => Fin.cases h0 hs s⟩
        by_cases ha0 : ea.2 0 = false
        · by_cases has : ∀ s : Fin r, ea.2 s.succ = false
          · rw [ite_eq_left (hall.mpr ⟨ha0, has⟩), ite_eq_left ha0, ite_eq_left has,
              Fin.prod_univ_succ]
            congr 1
            refine Finset.prod_congr rfl fun s _ => ?_
            congr 1; apply Fin.ext
            have hcons : Fin.cons (ea.1 0) (fun i : Fin r => ea.1 i.succ) = ea.1 := by
              funext i; exact Fin.cases rfl (fun _ => rfl) i
            have hp := hpre_cons r (ea.1 0) (fun i => ea.1 i.succ) s.val (le_of_lt s.isLt)
            rw [hcons] at hp; exact hp
          · have hn : ¬∀ s : Fin (r + 1), ea.2 s = false := fun h => has (hall.mp h).2
            rw [ite_eq_right hn, ite_eq_right has, mul_zero]
        · have hn : ¬∀ s : Fin (r + 1), ea.2 s = false := fun h => ha0 (hall.mp h).1
          rw [ite_eq_right hn, ite_eq_right ha0, zero_mul]
    -- Bound `‖X - Y‖ ≤ r * δ`!
    have hXY : ‖X - Y‖ ≤ (r : ℝ) * δ := by
      have hsq : ‖X - Y‖ ^ 2 ≤ ((r : ℝ) * δ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hterm (b : Bool) :
            ∑ q2 : Bool × ((Fin r → Bool) × (Fin r → Bool)),
              ‖(X - Y).ofLp (b, q2)‖ ^ 2 =
            (∑ a0 : Bool, ‖v 0 p0 a0 b‖ ^ 2) * ‖A b - B b‖ ^ 2 := by
          rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, X, Y, ← mul_sub, norm_mul, mul_pow,
            ← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [hterm]
        calc ∑ b : Bool, (∑ a0 : Bool, ‖v 0 p0 a0 b‖ ^ 2) * ‖A b - B b‖ ^ 2
            ≤ ∑ b : Bool, (∑ a0 : Bool, ‖v 0 p0 a0 b‖ ^ 2) * ((r : ℝ) * δ) ^ 2 := by
              refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              have h1 := hIH b
              have h2 : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ
              nlinarith [norm_nonneg (A b - B b)]
          _ = (∑ b : Bool, ∑ a0 : Bool, ‖v 0 p0 a0 b‖ ^ 2) * ((r : ℝ) * δ) ^ 2 := by
              rw [← Finset.sum_mul]
          _ = 1 * ((r : ℝ) * δ) ^ 2 := by
              rw [Finset.sum_comm, hv 0 p0]
          _ = ((r : ℝ) * δ) ^ 2 := one_mul _
      have hnn : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ
      nlinarith [norm_nonneg (X - Y)]
    -- Bound `‖Y - Z‖ ≤ δ`!
    have hYZ : ‖Y - Z‖ ≤ δ := by
      have hsq : ‖Y - Z‖ ^ 2 ≤ δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hterm (b : Bool) :
            ∑ q2 : Bool × ((Fin r → Bool) × (Fin r → Bool)),
              ‖(Y - Z).ofLp (b, q2)‖ ^ 2 =
            (∑ a0 : Bool, ‖v 0 p0 a0 b - (if a0 = false then c 0 p0 b else 0)‖ ^ 2) *
              ‖B b‖ ^ 2 := by
          rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, Y, Z, ← sub_mul, norm_mul, mul_pow,
            ← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [hterm, hB_sq, mul_one, Fintype.sum_bool]
        have he := herr 0 p0
        simp only [Bool.true_eq_false, ↓reduceIte, sub_zero] at he ⊢
        linarith
      nlinarith [norm_nonneg (Y - Z)]
    -- Combine via triangle inequality!
    rw [hLHS]
    calc ‖X - Z‖ = ‖(X - Y) + (Y - Z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖X - Y‖ + ‖Y - Z‖ := norm_add_le _ _
      _ ≤ (r : ℝ) * δ + δ := add_le_add hXY hYZ
      _ = ((r + 1 : ℕ) : ℝ) * δ := by push_cast; ring

end Papers.arxiv_2303_02131
