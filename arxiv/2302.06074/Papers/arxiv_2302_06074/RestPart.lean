module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.RestPartBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Decomposition of the Rest Part (Section 4: Lemma 10 and Theorem 3)

This module formalizes Section 4 of arXiv:2302.06074 ("Asymptotically optimal synthesis of
reversible circuits" by Xian Wu Lvzhou Li): the distinct-pair selection lemma (**Lemma 10**),
the improved `2^{n/2 - 1} (4n + 64 log n + O(1))` synthesis algorithm
for the rest part `P_r` with `|S_{P_r}| ≤ 2^{n/2 - 1}` (**Section 4 Theorem**, `main.tex:669-671`),
the exact determinant obstruction explaining why synthesis of odd permutations over
`sec4GateLibrary` on `n ≥ 4` qubits holds up to global phase, and the worked `n = 8, m = 3`
`P_{map}` example (`main.tex:723-725`).

## Main results

* `Papers.arxiv_2302_06074.sec4GateLibrary_det_eq_one`,
  `Papers.arxiv_2302_06074.odd_perm_not_exact_sec4`, and
  `Papers.arxiv_2302_06074.odd_perm_sec4_obstruction_witness`: determinant obstruction on
  `n ≥ 4` qubits showing every circuit over `sec4GateLibrary` has determinant `1`, so odd
  permutations cannot be realized with global phase `1` over `sec4GateLibrary`, with an explicit
  `n = 4` standing-hypothesis non-vacuity witness.
* `Papers.arxiv_2302_06074.rest_part_synthesis_sec4`: **Section 4 Theorem** (`main.tex:669-671`)
  over `sec4GateLibrary` (up to global phase, hence exact deterministic measurement outcomes) with
  gate bound `2^{n/2 - 1} (4n + 64 * Real.log n + C)`.
* `Papers.arxiv_2302_06074.rest_part_synthesis_sec4_log2`: base-2 logarithm (`Real.logb 2 n`)
  companion of the Section 4 Theorem over `sec4GateLibrary`.
* `Papers.arxiv_2302_06074.rest_part_synthesis_main`: exact global-phase-`1` companion of the
  Section 4 Theorem over `mainGateLibrary n`.
* `Papers.arxiv_2302_06074.worked_example_sec4_pmap_n8`: verification of the Section 4
  `n = 8, m = 3` `P_{map}` example on `e_6, e_7, e_8` (`main.tex:723-725`).
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum
open scoped Kronecker

public section

private lemma stdBasisBitVec_apply {n : ℕ} (t i : Fin n) :
    stdBasisBitVec t i = decide (i = t) := by
  have h := congrFun (bitVecEquiv_stdBasisBitVec t) i
  rw [bitVecEquiv_apply] at h
  apply boolEquivZMod2.injective
  by_cases hit : i = t
  · subst hit; simp [h, boolEquivZMod2_true]
  · simp [h, hit, boolEquivZMod2_false]

/-! ### Determinant obstruction for `sec4GateLibrary` (`n ≥ 4`) -/

private lemma place_det {n k : ℕ} (G : Gate k) (w : Fin k ↪ Fin n) :
    (place w G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).det =
      (G : Matrix (Fin k → Bool) (Fin k → Bool) ℂ).det ^ (2 ^ (n - k)) := by
  classical
  let e := splitEquiv w
  have hre : Matrix.reindex e e (place w G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (G : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ⊗ₖ
        (1 : Matrix ({j : Fin n // ¬∃ i, w i = j} → Bool)
          ({j : Fin n // ¬∃ i, w i = j} → Bool) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      place_apply, Matrix.one_apply]
    have hcomp₁ : e.symm (a₁, b₁) ∘ w = a₁ := by
      ext j; exact splitEquiv_symm_apply_wire w a₁ b₁ j
    have hcomp₂ : e.symm (a₂, b₂) ∘ w = a₂ := by
      ext j; exact splitEquiv_symm_apply_wire w a₂ b₂ j
    have hiff : (∀ j, (¬∃ i, w i = j) → e.symm (a₁, b₁) j = e.symm (a₂, b₂) j) ↔ b₁ = b₂ := by
      constructor
      · intro hall
        ext ⟨j, hj⟩
        have h1 := hall j hj
        rw [splitEquiv_symm_apply_of_not w a₁ b₁ j hj,
          splitEquiv_symm_apply_of_not w a₂ b₂ j hj] at h1
        exact h1
      · intro hbeq j hj
        rw [splitEquiv_symm_apply_of_not w a₁ b₁ j hj,
          splitEquiv_symm_apply_of_not w a₂ b₂ j hj, hbeq]
    rw [hcomp₁, hcomp₂]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, mul_one]
      split_ifs with h
      · rfl
      · exact False.elim (h (hiff.mpr rfl))
    · have hnot : ¬∀ j, (¬∃ i, w i = j) → e.symm (a₁, b₁) j = e.symm (a₂, b₂) j := fun h ↦
        hb (hiff.mp h)
      simp only [hnot, hb, ↓reduceIte, mul_zero]
  have hcard_compl : Fintype.card {j : Fin n // ¬∃ i, w i = j} = n - k := by
    have hsum := Fintype.card_subtype_compl (fun j : Fin n ↦ ∃ i, w i = j)
    have hmem : Fintype.card {j : Fin n // ∃ i, w i = j} = k := by
      let eW : Fin k ≃ {j : Fin n // ∃ i, w i = j} := Equiv.ofInjective w w.injective
      rw [← Fintype.card_congr eW, Fintype.card_fin]
    rw [Fintype.card_fin, hmem] at hsum
    exact hsum
  have hcard_fn : Fintype.card ({j : Fin n // ¬∃ i, w i = j} → Bool) = 2 ^ (n - k) := by
    rw [Fintype.card_fun, Fintype.card_bool, hcard_compl]
  rw [← Matrix.det_reindex_self e, hre, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    hcard_fn]

private lemma det_fin1_bool (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    A.det = A (fun _ ↦ false) (fun _ ↦ false) * A (fun _ ↦ true) (fun _ ↦ true) -
      A (fun _ ↦ false) (fun _ ↦ true) * A (fun _ ↦ true) (fun _ ↦ false) := by
  let e1 : (Fin 1 → Bool) ≃ Fin 2 :=
    { toFun := fun b ↦ if b 0 then 1 else 0
      invFun := fun i _ ↦ decide (i = 1)
      left_inv := fun b ↦ by
        ext j; fin_cases j; cases h : b 0 <;> simp [h]
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [← Matrix.det_reindex_self e1 A, Matrix.det_fin_two]
  have h0 : e1.symm 0 = fun _ ↦ false := by ext j; rfl
  have h1 : e1.symm 1 = fun _ ↦ true := by ext j; rfl
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1]

private lemma det_not : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = -1 := by
  rw [det_fin1_bool]
  simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
    Equiv.coe_fn_mk, Bool.not_false, Bool.not_true]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  simp [hne, hne.symm]

private lemma det_hadamard :
    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = -1 := by
  rw [det_fin1_bool]
  simp only [Gate.hadamard_apply, Bool.and_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination -2 * h2

private lemma det_gateRz (θ : ℝ) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = 1 := by
  rw [det_fin1_bool]
  simp only [gateRz_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, sub_zero,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma det_gateRx (θ : ℝ) :
    (gateRx θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = 1 := by
  rw [gateRx_eq]
  simp only [Submonoid.coe_mul, Matrix.det_mul, det_hadamard, det_gateRz]
  ring

private lemma det_gateRy (θ : ℝ) :
    (gateRy θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = 1 := by
  rw [det_fin1_bool]
  simp only [gateRy_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_mul,
    sub_neg_eq_add]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.cos (θ / 2) : ℝ) : ℂ) +
      ((Real.sin (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
  exact hcs

private lemma det_gatePhase (φ : ℝ) :
    (gatePhase φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = Complex.exp (Complex.I * φ) := by
  rw [det_fin1_bool]
  simp [gatePhase_apply]

private lemma det_controlled (U : Gate 1) :
    (Gate.controlled U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det := by
  let e2 : (Fin 2 → Bool) ≃ ((Fin 1 → Bool) ⊕ (Fin 1 → Bool)) :=
    { toFun := fun x ↦ if x 0 then Sum.inr (fun _ ↦ x 1) else Sum.inl (fun _ ↦ x 1)
      invFun := fun s i ↦
        match s with
        | Sum.inl b => if i = 0 then false else b 0
        | Sum.inr b => if i = 0 then true else b 0
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · cases h : x 0 <;> simp [h]
        · cases h : x 0 <;> simp [h]
      right_inv := fun s ↦ by
        cases s with
        | inl b =>
          simp only [↓reduceIte, Bool.false_eq_true, Sum.inl.injEq]
          ext j; fin_cases j; rfl
        | inr b =>
          simp only [↓reduceIte, Sum.inr.injEq]
          ext j; fin_cases j; rfl }
  have hre : Matrix.reindex e2 e2 (Gate.controlled U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Matrix.fromBlocks (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) 0 0
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    ext s₁ s₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Gate.controlled_apply]
    cases s₁ with
    | inl b₁ =>
      cases s₂ with
      | inl b₂ =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, e2, Equiv.coe_fn_symm_mk,
          ↓reduceIte, Bool.false_eq_true]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]
        congr 1
        exact propext ⟨fun h ↦ by ext j; fin_cases j; exact h, fun h ↦ by rw [h]⟩
      | inr b₂ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e2, Equiv.coe_fn_symm_mk,
          ↓reduceIte, Bool.false_eq_true]
    | inr b₁ =>
      cases s₂ with
      | inl b₂ =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e2, Equiv.coe_fn_symm_mk,
          ↓reduceIte, Bool.true_eq_false]
      | inr b₂ =>
        simp only [Matrix.fromBlocks_apply₂₂, e2, Equiv.coe_fn_symm_mk, ↓reduceIte]
        have h1 : (fun _ : Fin 1 ↦ if (1 : Fin 2) = 0 then true else b₁ 0) = b₁ := by
          ext j; fin_cases j; rfl
        have h2 : (fun _ : Fin 1 ↦ if (1 : Fin 2) = 0 then true else b₂ 0) = b₂ := by
          ext j; fin_cases j; rfl
        rw [h1, h2]
  rw [← Matrix.det_reindex_self e2, hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma det_cnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).det = -1 := by
  have heq : Gate.cnot = Gate.controlled Gate.not := by
    apply Subtype.ext
    ext y x
    rw [Gate.controlled_apply]
    simp only [Gate.cnot, Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply,
      Function.Involutive.toPerm, Equiv.coe_fn_mk]
    by_cases hyx0 : y 0 = x 0
    · simp only [hyx0, ↓reduceIte]
      by_cases hx0 : x 0 = true
      · simp only [hx0, ↓reduceIte, Bool.xor_true]
        congr 1
        refine propext ⟨fun h ↦ by ext j; fin_cases j; simpa using congrFun h 1, fun h ↦ ?_⟩
        ext i; fin_cases i
        · simp [hyx0, hx0]
        · have h1 := congrFun h 0; simpa using h1
      · have hx0f : x 0 = false := Bool.eq_false_iff.mpr hx0
        simp only [hx0f, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        congr 1
        refine propext ⟨fun h ↦ by simpa using congrFun h 1, fun h ↦ ?_⟩
        ext i; fin_cases i
        · simp [hyx0, hx0f]
        · simp [h]
    · simp only [hyx0, ↓reduceIte]
      have hne : y ≠ Function.update x 1 (xor (x 1) (x 0)) := fun h ↦ by
        have h0 := congrFun h 0
        rw [Function.update_of_ne (by decide)] at h0
        exact hyx0 h0
      simp [hne]
  rw [heq, det_controlled, det_not]

/-- Every quantum circuit on `n ≥ 4` qubits built from `sec4GateLibrary` has determinant `1`. -/
theorem sec4GateLibrary_det_eq_one {n : ℕ} (hn : 4 ≤ n) {C : Circuit n}
    (hC : C.IsOver sec4GateLibrary) :
    (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).det = 1 := by
  induction C with
  | nil =>
    simp [Circuit.matrix]
  | cons g rest ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ sec4GateLibrary := hC g (List.mem_cons_self ..)
    have hrest : Circuit.IsOver sec4GateLibrary rest := fun u hu ↦ hC u (List.mem_cons_of_mem g hu)
    have hmat : Circuit.matrix (g :: rest) = Circuit.matrix rest * g.matrix := rfl
    rw [hmat, Submonoid.coe_mul, Matrix.det_mul, ih hrest, one_mul]
    rcases g with ⟨k, G, w⟩
    dsimp only at hg
    change (place w G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).det = 1
    rw [place_det]
    rw [mem_sec4GateLibrary_iff] at hg
    have h2even1 : Even (2 ^ (n - 1)) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ']
      exact even_two_mul _
    have h2even2 : Even (2 ^ (n - 2)) := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, pow_succ']
      exact even_two_mul _
    have h4div : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
      have : n - 2 = (n - 4) + 2 := by omega
      rw [this, pow_add]; ring
    rcases hg with h | h | h | h | ⟨θ, _, _, h | h | h⟩
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_not]; exact h2even1.neg_one_pow
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_hadamard]; exact h2even1.neg_one_pow
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_cnot]; exact h2even2.neg_one_pow
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_controlled, gateV_eq]
      simp only [Submonoid.coe_mul, Matrix.det_mul, det_hadamard, det_gatePhase]
      have hexp : Complex.exp (Complex.I * ((Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ)) = Complex.I := by
        have harg : Complex.I * ((Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ) =
            (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_pi_div_two_mul_I]
      rw [hexp]
      have hsimp : (-1 : ℂ) * Complex.I * -1 = Complex.I := by ring
      rw [hsimp, h4div, pow_mul]
      have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by ring
      rw [hI4, one_pow]
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_gateRx, one_pow]
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_gateRy, one_pow]
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hG⟩
      rw [eq_of_heq hG, det_gateRz, one_pow]

/-- Determinant obstruction witness for Section 4 (`main.tex:656-671`): on `n ≥ 4` qubits, no
circuit over `sec4GateLibrary` computes an odd permutation such as a single transposition
`Equiv.swap a b` (`a ≠ b`) with exact global phase `1` (even though `|S_{swap}| = 2 ≤ 2^{n/2 - 1}`).
-/
theorem odd_perm_not_exact_sec4 {n : ℕ} (hn : 4 ≤ n) {a b : Fin n → Bool} (hab : a ≠ b)
    (C : Circuit n) (hC : C.IsOver sec4GateLibrary) :
    ¬ComputesPerm C (Equiv.swap a b) := by
  intro hcomp
  have hdet1 : (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).det = 1 :=
    sec4GateLibrary_det_eq_one hn hC
  have hmat := (computesPerm_iff_matrix_eq C (Equiv.swap a b)).mp hcomp
  rw [hmat] at hdet1
  have hofPerm : (Gate.ofPerm (Equiv.swap a b) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).submatrix (Equiv.swap a b) id := by
    ext y x
    rw [Gate.ofPerm_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    have hiff : (y = Equiv.swap a b x) ↔ Equiv.swap a b y = x := by
      constructor
      · intro h; rw [h, Equiv.swap_apply_self]
      · intro h; rw [← h, Equiv.swap_apply_self]
    simp only [hiff]
  rw [hofPerm, Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_swap hab] at hdet1
  norm_num at hdet1

/-- Concrete standing-hypothesis non-vacuity witness for the Section 4 determinant obstruction
(`n = 4`, `main.tex:656-671`): the transposition swapping `0` and `e_0` on `4` qubits satisfies
`2 ≤ 4` and `|S_f| = 2 ≤ 2^{4/2 - 1}`, yet no circuit over `sec4GateLibrary` computes `f` with
exact global phase `1`. -/
theorem odd_perm_sec4_obstruction_witness :
    ∃ f : Equiv.Perm (Fin 4 → Bool),
      ((changedSet f).card : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 2 - 1) ∧
      ∀ C : Circuit 4, C.IsOver sec4GateLibrary → ¬ComputesPerm C f := by
  let a : Fin 4 → Bool := fun _ ↦ false
  let b : Fin 4 → Bool := stdBasisBitVec 0
  have hab : a ≠ b := fun h ↦ by
    have h0 := congrFun h 0
    simp [a, b, stdBasisBitVec_apply] at h0
  refine ⟨Equiv.swap a b, ?_, fun C hC ↦ odd_perm_not_exact_sec4 (by omega) hab C hC⟩
  have hcs : changedSet (Equiv.swap a b) = {a, b} := by
    ext x
    rw [mem_changedSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr hxb
        · exact False.elim (hne (Equiv.swap_apply_of_ne_of_ne hxa hxb))
    · rintro (rfl | rfl)
      · rw [Equiv.swap_apply_left]; exact hab.symm
      · rw [Equiv.swap_apply_right]; exact hab
  have hcard : (changedSet (Equiv.swap a b)).card = 2 := by
    rw [hcs, Finset.card_pair hab]
  rw [hcard]
  norm_num

private lemma cube_64_le_pow_half {n : ℕ} (hn : 64 ≤ n) :
    64 * n ^ 3 ≤ 2 ^ (n / 2 - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h66 : n < 66
    · interval_cases n <;> norm_num
    · have hih := ih (n - 2) (by omega) (by omega)
      have hdiv : n / 2 - 1 = ((n - 2) / 2 - 1) + 1 := by omega
      conv_rhs => rw [hdiv, pow_succ']
      have hcube : n ^ 3 ≤ 2 * (n - 2) ^ 3 := by
        set k := n - 2
        have hk : 64 ≤ k := by omega
        have heq : n = k + 2 := by omega
        rw [heq]
        nlinarith [sq_nonneg k]
      calc 64 * n ^ 3
          ≤ 64 * (2 * (n - 2) ^ 3) := by omega
        _ = 2 * (64 * (n - 2) ^ 3) := by ring
        _ ≤ 2 * 2 ^ ((n - 2) / 2 - 1) := by omega

private lemma swap_reduce_changedSet_sec4 {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    ∃ (circ : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
      circ.IsOver sec4GateLibrary ∧
      circ.length ≤ (changedSet f).card * (64 * n ^ 2) ∧
      ComputesPermUpToPhase circ p ∧ p * f = 1 := by
  have hrec : ∀ s : ℕ, ∀ f : Equiv.Perm (Fin n → Bool), (changedSet f).card ≤ s →
      ∃ (circ : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
        circ.IsOver sec4GateLibrary ∧
        circ.length ≤ s * (64 * n ^ 2) ∧
        ComputesPermUpToPhase circ p ∧ p * f = 1 := by
    intro s
    induction s with
    | zero =>
      intro f hcard
      have hemp : changedSet f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hf1 : f = 1 := by
        apply Equiv.ext; intro x
        by_contra hne
        have hmem : x ∈ changedSet f := (mem_changedSet_iff f x).mpr hne
        rw [hemp] at hmem; exact Finset.notMem_empty x hmem
      exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, (computesPerm_nil n).toUpToPhase,
        by simp [hf1]⟩
    | succ s ih =>
      intro f hcard
      by_cases h0 : (changedSet f).card = 0
      · rcases ih f (by omega) with ⟨C, p, hL, hlen, hcomp, h1⟩
        exact ⟨C, p, hL, le_trans hlen (Nat.mul_le_mul_right _ (by omega)), hcomp, h1⟩
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨a, ha⟩
        have hfa : f a ≠ a := (mem_changedSet_iff f a).mp ha
        rcases swap_two_states_sec4 a (f a) hfa.symm with ⟨S, hLS, hlenS, hcompS⟩
        let f' : Equiv.Perm (Fin n → Bool) := Equiv.swap a (f a) * f
        have hsub : changedSet f' ⊆ (changedSet f).erase a := by
          intro x hx
          rw [Finset.mem_erase, mem_changedSet_iff]
          have hx' : Equiv.swap a (f a) (f x) ≠ x := (mem_changedSet_iff f' x).mp hx
          refine ⟨?_, ?_⟩
          · intro hxa; subst x; exact hx' (Equiv.swap_apply_right a (f a))
          · intro hfx; apply hx'; rw [hfx]
            have hxa : x ≠ a := fun h ↦ by subst x; exact hfa hfx
            have hxfa : x ≠ f a := fun h ↦ by subst h; exact hfa (f.injective hfx)
            exact Equiv.swap_apply_of_ne_of_ne hxa hxfa
        have hcard' : (changedSet f').card ≤ s := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha] at h1; omega
        rcases ih f' hcard' with ⟨C, p, hL, hlen, hcomp, hp1⟩
        refine ⟨S ++ C, p * Equiv.swap a (f a), isOver_append hLS hL, ?_, hcompS.append hcomp, ?_⟩
        · rw [List.length_append]
          calc S.length + C.length
              ≤ 64 * n ^ 2 + s * (64 * n ^ 2) := by omega
            _ = (s + 1) * (64 * n ^ 2) := by ring
        · rw [mul_assoc]; exact hp1
  exact hrec (changedSet f).card f le_rfl

private lemma sec4_loop_reduce {n : ℕ} {B : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ B)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ B)
    (hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver B ∧ C.length ≤ 7 ∧ ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂))
    (hn : 64 ≤ n) (f : Equiv.Perm (Fin n → Bool))
    (hfix0 : (fun _ ↦ false) ∉ changedSet f) :
    let m := Nat.log 2 n - 1
    ∃ (circ : Circuit n) (pQ : Equiv.Perm (Fin n → Bool)),
      circ.IsOver B ∧
      ComputesPerm circ pQ ∧
      (changedSet (pQ * f)).card ≤ 3 * 2 ^ (m - 1) - 3 ∧
      circ.length ≤ (changedSet f).card * (4 * n + 19 * m + 1699) := by
  intro m
  have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hstep_pos : 0 < 2 ^ (m - 1) := Nat.pos_of_ne_zero (by positivity)
  have hind : ∀ s : ℕ, ∀ g : Equiv.Perm (Fin n → Bool),
      (fun _ ↦ false) ∉ changedSet g → (changedSet g).card ≤ s →
      ∃ (circ : Circuit n) (pQ : Equiv.Perm (Fin n → Bool)),
        circ.IsOver B ∧
        ComputesPerm circ pQ ∧
        (changedSet (pQ * g)).card ≤ 3 * 2 ^ (m - 1) - 3 ∧
        circ.length ≤ s * (4 * n + 19 * m + 1699) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro g hfix0g hgs
      by_cases hdone : (changedSet g).card ≤ 3 * 2 ^ (m - 1) - 3
      · exact ⟨[], 1, by simp [Circuit.IsOver], computesPerm_nil n, by simpa using hdone,
          by simp⟩
      · have hgt : 3 * 2 ^ (Nat.log 2 n - 1 - 1) - 3 < (changedSet g).card := by
          change 3 * 2 ^ (m - 1) - 3 < (changedSet g).card; omega
        rcases sec4_step_blocks hNot hCnot hToff hn g hfix0g hgt with
          ⟨Q, q, hLQ, hcompQ, hfix0', hred, hlenQ⟩
        change (changedSet (q * g)).card + 2 ^ (m - 1) ≤ (changedSet g).card at hred
        change Q.length ≤ 2 ^ (m - 1) * (4 * n + 19 * m + 1699) at hlenQ
        have hlt_s : (changedSet (q * g)).card < s := by omega
        rcases ih (changedSet (q * g)).card hlt_s (q * g) hfix0' le_rfl with
          ⟨C', p', hLC', hcompC', hcard', hlenC'⟩
        refine ⟨Q ++ C', p' * q, isOver_append hLQ hLC', hcompQ.append hcompC',
          by simpa [mul_assoc] using hcard', ?_⟩
        rw [List.length_append]
        have hsum : (changedSet (q * g)).card + 2 ^ (m - 1) ≤ s := by omega
        calc Q.length + C'.length
            ≤ 2 ^ (m - 1) * (4 * n + 19 * m + 1699) +
                (changedSet (q * g)).card * (4 * n + 19 * m + 1699) := by omega
          _ = ((changedSet (q * g)).card + 2 ^ (m - 1)) * (4 * n + 19 * m + 1699) := by ring
          _ ≤ s * (4 * n + 19 * m + 1699) := Nat.mul_le_mul_right _ hsum
  exact hind (changedSet f).card f hfix0 le_rfl

private lemma rpow_half_sub_one_ge_nat {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ (n / 2 - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : 2 * (n / 2 - 1) + 2 ≤ n := by omega
  have h2 : (2 : ℝ) * ((n / 2 - 1 : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
  linarith

private lemma natLog_sub_one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h2m_n : (2 : ℝ) ^ (Nat.log 2 n - 1) ≤ (n : ℝ) := by
    have h1 : 2 ^ (Nat.log 2 n - 1) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast le_trans h1 h2
  have hlog_pow : ((Nat.log 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) h2m_n
    rwa [Real.log_pow] at h
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h2; linarith
    have h3 := Real.log_le_log hexp_pos hexp_le
    rwa [Real.log_exp] at h3
  nlinarith

private lemma changedSet_inv_card {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    (changedSet f⁻¹).card = (changedSet f).card := by
  have heq : changedSet f⁻¹ = changedSet f := by
    ext x
    rw [mem_changedSet_iff, mem_changedSet_iff]
    constructor
    · intro hne hfx
      apply hne
      calc f⁻¹ x = f⁻¹ (f x) := by rw [hfx]
        _ = x := by simp
    · intro hne hfx
      apply hne
      calc f x = f (f⁻¹ x) := by rw [hfx]
        _ = x := by simp
  rw [heq]

/-- **Section 4 Theorem (`main.tex:669-671`)**: there exists a universal constant `C > 0` such that
for all `n ≥ 2` and any rest-part reversible function `f` with `|S_f| ≤ 2^{n/2 - 1}`, there exists
an `n`-qubit circuit over `sec4GateLibrary` computing `f` up to global phase (hence with exact
deterministic measurement outcome `f x` on every basis state `|x⟩`) using at most
`2^{n/2 - 1} * (4 * n + 64 * Real.log n + C)` elementary gates. -/
theorem rest_part_synthesis_sec4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        ((changedSet f).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) →
        ∃ circ : Circuit n,
          circ.IsOver sec4GateLibrary ∧
          ComputesPermUpToPhase circ f ∧
          (circ.length : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + C) := by
  refine ⟨262144, by norm_num, fun n hn f hcard ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by positivity
  by_cases hn64 : 64 ≤ n
  · have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
        ∃ C : Circuit n, C.IsOver sec4GateLibrary ∧ C.length ≤ 7 ∧
          ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂) :=
      fun c₁ c₂ w h₁₂ h₁ h₂ ↦
        let h := toffoli_sec4_synthesis c₁ c₂ w h₁₂ h₁ h₂
        ⟨toffoliCircuitSec4 c₁ c₂ w h₁₂ h₁ h₂, h.1, le_of_eq h.2.1, h.2.2⟩
    let g := f⁻¹
    have hg_card : (changedSet g).card = (changedSet f).card := changedSet_inv_card f
    -- Handle 0 ∈ changedSet g with at most one Lemma-4 swap
    have hstep0 : ∃ (C0 : Circuit n) (p0 : Equiv.Perm (Fin n → Bool)),
        C0.IsOver sec4GateLibrary ∧ C0.length ≤ 64 * n ^ 2 ∧
        ComputesPermUpToPhase C0 p0 ∧
        (fun _ ↦ false) ∉ changedSet (p0 * g) ∧
        (changedSet (p0 * g)).card ≤ (changedSet g).card := by
      by_cases h0 : (fun _ ↦ false) ∈ changedSet g
      · have hg0 : g (fun _ ↦ false) ≠ fun _ ↦ false := (mem_changedSet_iff g _).mp h0
        rcases swap_two_states_sec4 (fun _ ↦ false) (g (fun _ ↦ false)) hg0.symm with
          ⟨S, hLS, hlenS, hcompS⟩
        refine ⟨S, Equiv.swap (fun _ ↦ false) (g (fun _ ↦ false)), hLS, hlenS, hcompS, ?_, ?_⟩
        · intro hmem
          apply (mem_changedSet_iff _ _).mp hmem
          exact Equiv.swap_apply_right (fun _ ↦ false) (g (fun _ ↦ false))
        · apply Finset.card_le_card
          intro x hx
          rw [mem_changedSet_iff] at hx ⊢
          intro hgx
          apply hx
          change Equiv.swap (fun _ ↦ false) (g (fun _ ↦ false)) (g x) = x
          rw [hgx]
          have hx0 : x ≠ fun _ ↦ false := fun h ↦ by subst h; exact hg0 hgx
          have hxg0 : x ≠ g (fun _ ↦ false) := fun h ↦ by
            subst h; exact hg0 (g.injective hgx)
          exact Equiv.swap_apply_of_ne_of_ne hx0 hxg0
      · exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, (computesPerm_nil n).toUpToPhase,
          by simpa using h0, by simp⟩
    rcases hstep0 with ⟨C0, p0, hL0, hlen0, hcomp0, hfix0, hcard0⟩
    rcases sec4_loop_reduce not_mem_sec4GateLibrary cnot_mem_sec4GateLibrary hToff hn64 (p0 * g)
        hfix0 with ⟨C1, p1, hL1, hcomp1, hcard1, hlen1⟩
    rcases swap_reduce_changedSet_sec4 (p1 * (p0 * g)) with ⟨C2, p2, hL2, hlen2, hcomp2, hp2⟩
    have hperm : p2 * p1 * p0 = f := by
      have h1 : (p2 * p1 * p0) * f⁻¹ = 1 := by simpa [g, mul_assoc] using hp2
      calc p2 * p1 * p0 = (p2 * p1 * p0) * f⁻¹ * f := by
            rw [mul_assoc (p2 * p1 * p0), inv_mul_cancel, mul_one]
        _ = 1 * f := by rw [h1]
        _ = f := one_mul f
    refine ⟨C0 ++ C1 ++ C2, isOver_append (isOver_append hL0 hL1) hL2,
      hperm ▸ (hcomp0.append hcomp1.toUpToPhase).append hcomp2, ?_⟩
    set m := Nat.log 2 n - 1
    have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h2m_le : 2 ^ m ≤ n / 2 := by
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
        have : Nat.log 2 n = m + 1 := by omega
        rw [this, pow_succ']
      omega
    have hrem_card : 3 * 2 ^ (m - 1) - 3 ≤ n := by
      have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      omega
    have hC02_nat : C0.length + C2.length ≤ 2 * (64 * n ^ 3) := by
      have h1 : C2.length ≤ n * (64 * n ^ 2) :=
        le_trans hlen2 (Nat.mul_le_mul_right _ (le_trans hcard1 hrem_card))
      have h2 : 64 * n ^ 2 ≤ 64 * n ^ 3 := by nlinarith
      have h3 : n * (64 * n ^ 2) = 64 * n ^ 3 := by ring
      omega
    have hC02_pow : ((C0.length + C2.length : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
      have hnat : C0.length + C2.length ≤ 2 * 2 ^ (n / 2 - 1) :=
        le_trans hC02_nat (Nat.mul_le_mul_left 2 (cube_64_le_pow_half hn64))
      have hR : ((C0.length + C2.length : ℕ) : ℝ) ≤ 2 * ((2 ^ (n / 2 - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith [rpow_half_sub_one_ge_nat hn]
    have hm_le : (m : ℝ) ≤ 2 * Real.log (n : ℝ) := natLog_sub_one_le_two_mul_log hn
    have hC1_nat : C1.length ≤ (changedSet f).card * (4 * n + 19 * m + 1699) :=
      le_trans hlen1 (Nat.mul_le_mul_right _ (by omega))
    have hC1_R : (C1.length : ℝ) ≤
        ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 19 * (m : ℝ) + 1699) := by
      exact_mod_cast hC1_nat
    have hcoeff : 4 * (n : ℝ) + 19 * (m : ℝ) + 1699 ≤
        4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699 := by linarith
    have hC1_bound : (C1.length : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) := by
      have hnn : (0 : ℝ) ≤ 4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699 := by positivity
      calc (C1.length : ℝ)
          ≤ ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 19 * (m : ℝ) + 1699) := hC1_R
        _ ≤ ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) :=
            mul_le_mul_of_nonneg_right hcard hnn
    rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
    have hC02' : (C0.length : ℝ) + (C2.length : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
      simpa [Nat.cast_add] using hC02_pow
    nlinarith
  · rcases swap_reduce_changedSet_sec4 f⁻¹ with ⟨C, p, hL, hlen, hcomp, hp1⟩
    have hperm : p = f := by
      calc p = p * f⁻¹ * f := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = 1 * f := by rw [hp1]
        _ = f := one_mul f
    refine ⟨C, hL, hperm ▸ hcomp, ?_⟩
    rw [changedSet_inv_card] at hlen
    have h64 : 64 * n ^ 2 ≤ 262144 := by nlinarith
    have hC_nat : C.length ≤ (changedSet f).card * 262144 :=
      le_trans hlen (Nat.mul_le_mul_left _ h64)
    have hC_R : (C.length : ℝ) ≤ ((changedSet f).card : ℝ) * 262144 := by exact_mod_cast hC_nat
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith

/-- Base-2 logarithm companion of the Section 4 Theorem (`main.tex:669-671`): over
`sec4GateLibrary`, any rest-part function with `|S_f| ≤ 2^{n/2 - 1}` is synthesized up to global
phase in at most `2^{n/2 - 1} * (4 * n + 64 * Real.logb 2 n + C)` elementary gates. -/
theorem rest_part_synthesis_sec4_log2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        ((changedSet f).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) →
        ∃ circ : Circuit n,
          circ.IsOver sec4GateLibrary ∧
          ComputesPermUpToPhase circ f ∧
          (circ.length : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.logb 2 (n : ℝ) + C) := by
  rcases rest_part_synthesis_sec4 with ⟨C, hC, hthm⟩
  refine ⟨C, hC, fun n hn f hcard ↦ ?_⟩
  rcases hthm n hn f hcard with ⟨circ, hL, hcomp, hlen⟩
  refine ⟨circ, hL, hcomp, ?_⟩
  have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by positivity
  calc (circ.length : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + C) := hlen
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.logb 2 (n : ℝ) + C) :=
        mul_le_mul_of_nonneg_left (by linarith) hpow_nn

/-- Exact global-phase-`1` companion of the Section 4 Theorem over `mainGateLibrary n`: any
rest-part reversible function `f` with `|S_f| ≤ 2^{n/2 - 1}` is implemented with exact global
phase `1` over `mainGateLibrary n` in at most `2^{n/2 - 1} * (4 * n + 64 * Real.log n + C)`
elementary gates. -/
theorem rest_part_synthesis_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        ((changedSet f).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) →
        ∃ circ : Circuit n,
          circ.IsOver (mainGateLibrary n) ∧
          ComputesPerm circ f ∧
          (circ.length : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + C) := by
  refine ⟨262144, by norm_num, fun n hn f hcard ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by positivity
  by_cases hn64 : 64 ≤ n
  · have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
        ∃ C : Circuit n, C.IsOver (mainGateLibrary n) ∧ C.length ≤ 7 ∧
          ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂) :=
      fun c₁ c₂ w h₁₂ h₁ h₂ ↦
        let h := toffoli_main_synthesis c₁ c₂ w h₁₂ h₁ h₂
        ⟨toffoliCircuitMain c₁ c₂ w h₁₂ h₁ h₂, h.1, by omega, h.2.2⟩
    let g := f⁻¹
    have hg_card : (changedSet g).card = (changedSet f).card := changedSet_inv_card f
    have hstep0 : ∃ (C0 : Circuit n) (p0 : Equiv.Perm (Fin n → Bool)),
        C0.IsOver (mainGateLibrary n) ∧ C0.length ≤ 64 * n ^ 2 ∧
        ComputesPerm C0 p0 ∧
        (fun _ ↦ false) ∉ changedSet (p0 * g) ∧
        (changedSet (p0 * g)).card ≤ (changedSet g).card := by
      by_cases h0 : (fun _ ↦ false) ∈ changedSet g
      · have hg0 : g (fun _ ↦ false) ≠ fun _ ↦ false := (mem_changedSet_iff g _).mp h0
        rcases swap_two_states_main (fun _ ↦ false) (g (fun _ ↦ false)) hg0.symm with
          ⟨S, hLS, hlenS, hcompS⟩
        refine ⟨S, Equiv.swap (fun _ ↦ false) (g (fun _ ↦ false)), hLS, by nlinarith, hcompS,
          ?_, ?_⟩
        · intro hmem
          apply (mem_changedSet_iff _ _).mp hmem
          exact Equiv.swap_apply_right (fun _ ↦ false) (g (fun _ ↦ false))
        · apply Finset.card_le_card
          intro x hx
          rw [mem_changedSet_iff] at hx ⊢
          intro hgx
          apply hx
          change Equiv.swap (fun _ ↦ false) (g (fun _ ↦ false)) (g x) = x
          rw [hgx]
          have hx0 : x ≠ fun _ ↦ false := fun h ↦ by subst h; exact hg0 hgx
          have hxg0 : x ≠ g (fun _ ↦ false) := fun h ↦ by
            subst h; exact hg0 (g.injective hgx)
          exact Equiv.swap_apply_of_ne_of_ne hx0 hxg0
      · exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, computesPerm_nil n,
          by simpa using h0, by simp⟩
    rcases hstep0 with ⟨C0, p0, hL0, hlen0, hcomp0, hfix0, hcard0⟩
    rcases sec4_loop_reduce (not_mem_mainGateLibrary n) (cnot_mem_mainGateLibrary n) hToff hn64
        (p0 * g) hfix0 with ⟨C1, p1, hL1, hcomp1, hcard1, hlen1⟩
    have hrem_swap : ∃ (C2 : Circuit n) (p2 : Equiv.Perm (Fin n → Bool)),
        C2.IsOver (mainGateLibrary n) ∧
        C2.length ≤ (changedSet (p1 * (p0 * g))).card * (44 * n ^ 2) ∧
        ComputesPerm C2 p2 ∧ p2 * (p1 * (p0 * g)) = 1 := by
      have hrec : ∀ s : ℕ, ∀ h : Equiv.Perm (Fin n → Bool), (changedSet h).card ≤ s →
          ∃ (C2 : Circuit n) (p2 : Equiv.Perm (Fin n → Bool)),
            C2.IsOver (mainGateLibrary n) ∧
            C2.length ≤ s * (44 * n ^ 2) ∧
            ComputesPerm C2 p2 ∧ p2 * h = 1 := by
        intro s
        induction s with
        | zero =>
          intro h hc
          have hemp : changedSet h = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
          have hh1 : h = 1 := by
            apply Equiv.ext; intro x; by_contra hne
            have hmem : x ∈ changedSet h := (mem_changedSet_iff h x).mpr hne
            rw [hemp] at hmem; exact Finset.notMem_empty x hmem
          exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, computesPerm_nil n, by simp [hh1]⟩
        | succ s ih =>
          intro h hc
          by_cases h0 : (changedSet h).card = 0
          · rcases ih h (by omega) with ⟨C, p, hL, hlen, hcomp, h1⟩
            exact ⟨C, p, hL, le_trans hlen (Nat.mul_le_mul_right _ (by omega)), hcomp, h1⟩
          · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨a, ha⟩
            have hha : h a ≠ a := (mem_changedSet_iff h a).mp ha
            rcases swap_two_states_main a (h a) hha.symm with ⟨S, hLS, hlenS, hcompS⟩
            let h' : Equiv.Perm (Fin n → Bool) := Equiv.swap a (h a) * h
            have hsub : changedSet h' ⊆ (changedSet h).erase a := by
              intro x hx
              rw [Finset.mem_erase, mem_changedSet_iff]
              have hx' : Equiv.swap a (h a) (h x) ≠ x := (mem_changedSet_iff h' x).mp hx
              refine ⟨?_, ?_⟩
              · intro hxa; subst x; exact hx' (Equiv.swap_apply_right a (h a))
              · intro hhx; apply hx'; rw [hhx]
                have hxa : x ≠ a := fun h' ↦ by subst x; exact hha hhx
                have hxha : x ≠ h a := fun h' ↦ by subst h'; exact hha (h.injective hhx)
                exact Equiv.swap_apply_of_ne_of_ne hxa hxha
            have hc' : (changedSet h').card ≤ s := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha] at h1; omega
            rcases ih h' hc' with ⟨C, p, hL, hlen, hcomp, hp1⟩
            refine ⟨S ++ C, p * Equiv.swap a (h a), isOver_append hLS hL, ?_, hcompS.append hcomp,
              by rw [mul_assoc]; exact hp1⟩
            rw [List.length_append]
            calc S.length + C.length
                ≤ 44 * n ^ 2 + s * (44 * n ^ 2) := by omega
              _ = (s + 1) * (44 * n ^ 2) := by ring
      exact hrec _ _ le_rfl
    rcases hrem_swap with ⟨C2, p2, hL2, hlen2, hcomp2, hp2⟩
    have hperm : p2 * p1 * p0 = f := by
      have h1 : (p2 * p1 * p0) * f⁻¹ = 1 := by simpa [g, mul_assoc] using hp2
      calc p2 * p1 * p0 = (p2 * p1 * p0) * f⁻¹ * f := by
            rw [mul_assoc (p2 * p1 * p0), inv_mul_cancel, mul_one]
        _ = 1 * f := by rw [h1]
        _ = f := one_mul f
    refine ⟨C0 ++ C1 ++ C2, isOver_append (isOver_append hL0 hL1) hL2,
      hperm ▸ (hcomp0.append hcomp1).append hcomp2, ?_⟩
    set m := Nat.log 2 n - 1
    have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h2m_le : 2 ^ m ≤ n / 2 := by
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
        have : Nat.log 2 n = m + 1 := by omega
        rw [this, pow_succ']
      omega
    have hrem_card : 3 * 2 ^ (m - 1) - 3 ≤ n := by
      have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      omega
    have hC02_nat : C0.length + C2.length ≤ 2 * (64 * n ^ 3) := by
      have h1 : C2.length ≤ n * (64 * n ^ 2) := by
        calc C2.length
            ≤ (changedSet (p1 * (p0 * g))).card * (44 * n ^ 2) := hlen2
          _ ≤ n * (44 * n ^ 2) := Nat.mul_le_mul_right _ (le_trans hcard1 hrem_card)
          _ ≤ n * (64 * n ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
      have h2 : 64 * n ^ 2 ≤ 64 * n ^ 3 := by nlinarith
      have h3 : n * (64 * n ^ 2) = 64 * n ^ 3 := by ring
      omega
    have hC02_pow : ((C0.length + C2.length : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
      have hnat : C0.length + C2.length ≤ 2 * 2 ^ (n / 2 - 1) :=
        le_trans hC02_nat (Nat.mul_le_mul_left 2 (cube_64_le_pow_half hn64))
      have hR : ((C0.length + C2.length : ℕ) : ℝ) ≤ 2 * ((2 ^ (n / 2 - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith [rpow_half_sub_one_ge_nat hn]
    have hm_le : (m : ℝ) ≤ 2 * Real.log (n : ℝ) := natLog_sub_one_le_two_mul_log hn
    have hC1_nat : C1.length ≤ (changedSet f).card * (4 * n + 19 * m + 1699) :=
      le_trans hlen1 (Nat.mul_le_mul_right _ (by omega))
    have hC1_R : (C1.length : ℝ) ≤
        ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 19 * (m : ℝ) + 1699) := by
      exact_mod_cast hC1_nat
    have hcoeff : 4 * (n : ℝ) + 19 * (m : ℝ) + 1699 ≤
        4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699 := by linarith
    have hC1_bound : (C1.length : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) := by
      have hnn : (0 : ℝ) ≤ 4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699 := by positivity
      calc (C1.length : ℝ)
          ≤ ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 19 * (m : ℝ) + 1699) := hC1_R
        _ ≤ ((changedSet f).card : ℝ) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (4 * (n : ℝ) + 64 * Real.log (n : ℝ) + 1699) :=
            mul_le_mul_of_nonneg_right hcard hnn
    rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
    have hC02' : (C0.length : ℝ) + (C2.length : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
      simpa [Nat.cast_add] using hC02_pow
    nlinarith
  · have hrem : ∃ (C : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
        C.IsOver (mainGateLibrary n) ∧
        C.length ≤ (changedSet f⁻¹).card * (44 * n ^ 2) ∧
        ComputesPerm C p ∧ p * f⁻¹ = 1 := by
      have hrec : ∀ s : ℕ, ∀ h : Equiv.Perm (Fin n → Bool), (changedSet h).card ≤ s →
          ∃ (C : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
            C.IsOver (mainGateLibrary n) ∧
            C.length ≤ s * (44 * n ^ 2) ∧
            ComputesPerm C p ∧ p * h = 1 := by
        intro s
        induction s with
        | zero =>
          intro h hc
          have hemp : changedSet h = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
          have hh1 : h = 1 := by
            apply Equiv.ext; intro x; by_contra hne
            have hmem : x ∈ changedSet h := (mem_changedSet_iff h x).mpr hne
            rw [hemp] at hmem; exact Finset.notMem_empty x hmem
          exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, computesPerm_nil n, by simp [hh1]⟩
        | succ s ih =>
          intro h hc
          by_cases h0 : (changedSet h).card = 0
          · rcases ih h (by omega) with ⟨C, p, hL, hlen, hcomp, h1⟩
            exact ⟨C, p, hL, le_trans hlen (Nat.mul_le_mul_right _ (by omega)), hcomp, h1⟩
          · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨a, ha⟩
            have hha : h a ≠ a := (mem_changedSet_iff h a).mp ha
            rcases swap_two_states_main a (h a) hha.symm with ⟨S, hLS, hlenS, hcompS⟩
            let h' : Equiv.Perm (Fin n → Bool) := Equiv.swap a (h a) * h
            have hsub : changedSet h' ⊆ (changedSet h).erase a := by
              intro x hx
              rw [Finset.mem_erase, mem_changedSet_iff]
              have hx' : Equiv.swap a (h a) (h x) ≠ x := (mem_changedSet_iff h' x).mp hx
              refine ⟨?_, ?_⟩
              · intro hxa; subst x; exact hx' (Equiv.swap_apply_right a (h a))
              · intro hhx; apply hx'; rw [hhx]
                have hxa : x ≠ a := fun h' ↦ by subst x; exact hha hhx
                have hxha : x ≠ h a := fun h' ↦ by subst h'; exact hha (h.injective hhx)
                exact Equiv.swap_apply_of_ne_of_ne hxa hxha
            have hc' : (changedSet h').card ≤ s := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha] at h1; omega
            rcases ih h' hc' with ⟨C, p, hL, hlen, hcomp, hp1⟩
            refine ⟨S ++ C, p * Equiv.swap a (h a), isOver_append hLS hL, ?_, hcompS.append hcomp,
              by rw [mul_assoc]; exact hp1⟩
            rw [List.length_append]
            calc S.length + C.length
                ≤ 44 * n ^ 2 + s * (44 * n ^ 2) := by omega
              _ = (s + 1) * (44 * n ^ 2) := by ring
      exact hrec _ _ le_rfl
    rcases hrem with ⟨C, p, hL, hlen, hcomp, hp1⟩
    have hperm : p = f := by
      calc p = p * f⁻¹ * f := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = 1 * f := by rw [hp1]
        _ = f := one_mul f
    refine ⟨C, hL, hperm ▸ hcomp, ?_⟩
    rw [changedSet_inv_card] at hlen
    have h44 : 44 * n ^ 2 ≤ 262144 := by nlinarith
    have hC_nat : C.length ≤ (changedSet f).card * 262144 :=
      le_trans hlen (Nat.mul_le_mul_left _ h44)
    have hC_R : (C.length : ℝ) ≤ ((changedSet f).card : ℝ) * 262144 := by exact_mod_cast hC_nat
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith

/-! ### Section 4 worked `n = 8, m = 3` `P_{map}` example (`main.tex:723-725`) -/

/-- **Section 4 Worked Example (`main.tex:723-725`)**: on `n = 8, m = 3`, the paper's explicit
`sec4GateLibrary` circuit transforms `e_6, e_7, e_8` (0-indexed `e_5, e_6, e_7`) into
`y_6, y_7, y_8` (`yVec 8 3 5, yVec 8 3 6, yVec 8 3 7`) while leaving `e_1, …, e_5` (0-indexed
`e_0, …, e_4`) fixed. -/
theorem worked_example_sec4_pmap_n8 :
    ∃ (C : Circuit 8) (p : Equiv.Perm (Fin 8 → Bool)),
      C.IsOver sec4GateLibrary ∧
      ComputesPerm C p ∧
      p (stdBasisBitVec 5) = yVec 8 3 5 ∧
      p (stdBasisBitVec 6) = yVec 8 3 6 ∧
      p (stdBasisBitVec 7) = yVec 8 3 7 ∧
      ∀ j : Fin 8, j.val < 5 → p (stdBasisBitVec j) = stdBasisBitVec j := by
  let cs3 : Fin 3 ↪ Fin 8 :=
    ⟨fun r ↦ ⟨5 + r.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have h1_not : (1 : Fin 8) ∉ Set.range cs3 := by
    rintro ⟨r, hr⟩; have h := congrArg Fin.val hr; change 5 + r.val = 1 at h; omega
  have h2_not : (2 : Fin 8) ∉ Set.range cs3 := by
    rintro ⟨r, hr⟩; have h := congrArg Fin.val hr; change 5 + r.val = 2 at h; omega
  have h3_not : (3 : Fin 8) ∉ Set.range cs3 := by
    rintro ⟨r, hr⟩; have h := congrArg Fin.val hr; change 5 + r.val = 3 at h; omega
  let pol5 : Fin 3 → Bool := fun r ↦ decide (r.val = 0 ∨ r.val = 2)
  let pol6 : Fin 3 → Bool := fun r ↦ decide (r.val = 0 ∨ r.val = 1)
  let pol7 : Fin 3 → Bool := fun _ ↦ true
  rcases generalMcnot_cost_half_sec4 cs3 pol5 1 h1_not (by omega) (by omega) with
    ⟨M5, hLM5, _, hcompM5⟩
  rcases generalMcnot_cost_half_sec4 cs3 pol6 2 h2_not (by omega) (by omega) with
    ⟨M6, hLM6, _, hcompM6⟩
  rcases generalMcnot_cost_half_sec4 cs3 pol7 3 h3_not (by omega) (by omega) with
    ⟨M7, hLM7, _, hcompM7⟩
  let hT5 := toffoli_sec4_synthesis (0 : Fin 8) 1 7 (by decide) (by decide) (by decide)
  let hT6 := toffoli_sec4_synthesis (0 : Fin 8) 2 5 (by decide) (by decide) (by decide)
  let hT7a := toffoli_sec4_synthesis (0 : Fin 8) 3 5 (by decide) (by decide) (by decide)
  let hT7b := toffoli_sec4_synthesis (0 : Fin 8) 3 6 (by decide) (by decide) (by decide)
  let C_cnot : Circuit 8 :=
    [ placeCnot 5 0 (by decide), placeCnot 5 1 (by decide),
      placeCnot 6 0 (by decide), placeCnot 6 2 (by decide),
      placeCnot 7 0 (by decide), placeCnot 7 3 (by decide) ]
  let p_cnot : Equiv.Perm (Fin 8 → Bool) :=
    cnotPerm 7 3 (by decide) * cnotPerm 7 0 (by decide) *
    cnotPerm 6 2 (by decide) * cnotPerm 6 0 (by decide) *
    cnotPerm 5 1 (by decide) * cnotPerm 5 0 (by decide)
  have hLcnot : C_cnot.IsOver sec4GateLibrary := by
    intro g hg
    simp only [C_cnot, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [placeCnot_sig] <;> exact cnot_mem_sec4GateLibrary
  have hcomp_cnot : ComputesPerm C_cnot p_cnot := by
    have h1 := computesPerm_singleton (eval_placeCnot_ket (5 : Fin 8) 0 (by decide))
    have h2 := computesPerm_singleton (eval_placeCnot_ket (5 : Fin 8) 1 (by decide))
    have h3 := computesPerm_singleton (eval_placeCnot_ket (6 : Fin 8) 0 (by decide))
    have h4 := computesPerm_singleton (eval_placeCnot_ket (6 : Fin 8) 2 (by decide))
    have h5 := computesPerm_singleton (eval_placeCnot_ket (7 : Fin 8) 0 (by decide))
    have h6 := computesPerm_singleton (eval_placeCnot_ket (7 : Fin 8) 3 (by decide))
    have hall := ((((h1.append h2).append h3).append h4).append h5).append h6
    simpa only [C_cnot, p_cnot, List.cons_append, List.nil_append, mul_assoc] using hall
  let C : Circuit 8 :=
    C_cnot ++ toffoliCircuitSec4 0 1 7 (by decide) (by decide) (by decide) ++ M5 ++
    toffoliCircuitSec4 0 2 5 (by decide) (by decide) (by decide) ++ M6 ++
    toffoliCircuitSec4 0 3 5 (by decide) (by decide) (by decide) ++
    toffoliCircuitSec4 0 3 6 (by decide) (by decide) (by decide) ++ M7
  let p : Equiv.Perm (Fin 8 → Bool) :=
    generalMcnotPerm cs3 pol7 3 h3_not *
    toffoliPerm 0 3 6 (by decide) (by decide) *
    toffoliPerm 0 3 5 (by decide) (by decide) *
    generalMcnotPerm cs3 pol6 2 h2_not *
    toffoliPerm 0 2 5 (by decide) (by decide) *
    generalMcnotPerm cs3 pol5 1 h1_not *
    toffoliPerm 0 1 7 (by decide) (by decide) *
    p_cnot
  have hLC : C.IsOver sec4GateLibrary :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append hLcnot hT5.1) hLM5) hT6.1) hLM6) hT7a.1) hT7b.1) hLM7
  have hcompC : ComputesPerm C p := by
    have hall := ((((((hcomp_cnot.append hT5.2.2).append hcompM5).append hT6.2.2).append
      hcompM6).append hT7a.2.2).append hT7b.2.2).append hcompM7
    simpa only [C, p, mul_assoc] using hall
  have hcnot_false : ∀ {c t : Fin 8} (h : c ≠ t) (x : Fin 8 → Bool),
      x c = false → cnotPerm c t h x = x := by
    intro c t h x hx
    ext i; by_cases hi : i = t
    · subst hi; simp [cnotPerm_apply, hx]
    · simp [cnotPerm_apply, hi]
  have htoff_false : ∀ {c₁ c₂ t : Fin 8} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (x : Fin 8 → Bool),
      x c₁ = false ∨ x c₂ = false → toffoliPerm c₁ c₂ t h₁ h₂ x = x := by
    intro c₁ c₂ t h₁ h₂ x hx
    ext i; by_cases hi : i = t
    · subst hi; rcases hx with h | h <;> simp [toffoliPerm_apply, h]
    · simp [toffoliPerm_apply, hi]
  have hmc_false : ∀ {t : Fin 8} (pol : Fin 3 → Bool) (ht : t ∉ Set.range cs3) (x : Fin 8 → Bool),
      (∃ r : Fin 3, x (cs3 r) ≠ pol r) → generalMcnotPerm cs3 pol t ht x = x := by
    intro t pol ht x ⟨r, hr⟩
    have hnot : ¬∀ k : Fin 3, x (cs3 k) = pol k := fun hall ↦ hr (hall r)
    ext i; by_cases hi : i = t
    · subst hi; simp [generalMcnotPerm_apply, hnot]
    · simp [generalMcnotPerm_apply, hi]
  have hmc_true : ∀ {t : Fin 8} (pol : Fin 3 → Bool) (ht : t ∉ Set.range cs3) (x : Fin 8 → Bool),
      (∀ r : Fin 3, x (cs3 r) = pol r) →
      generalMcnotPerm cs3 pol t ht x = Function.update x t (!(x t)) := by
    intro t pol ht x hall
    ext i; by_cases hi : i = t
    · subst hi; simp [generalMcnotPerm_apply, hall]
    · simp [generalMcnotPerm_apply, hi]
  have hcs3_0 : cs3 0 = 5 := rfl
  have hcs3_1 : cs3 1 = 6 := rfl
  have hcs3_2 : cs3 2 = 7 := rfl
  have htb : ∀ k d : ℕ, Nat.testBit k d = decide ((k / 2 ^ d) % 2 = 1) :=
    fun _ _ ↦ Nat.testBit_eq_decide_div_mod_eq
  refine ⟨C, p, hLC, hcompC, ?_, ?_, ?_, ?_⟩
  · let s1 : Fin 8 → Bool := ![true, true, false, false, false, true, false, false]
    let s2 : Fin 8 → Bool := ![true, true, false, false, false, true, false, true]
    have hpc : p_cnot (stdBasisBitVec 5) = s1 := by
      ext i; fin_cases i <;>
        simp [p_cnot, s1, cnotPerm_apply, stdBasisBitVec_apply]
    have ht5 : toffoliPerm 0 1 7 (by decide) (by decide) s1 = s2 := by
      ext i; fin_cases i <;> simp [s1, s2, toffoliPerm_apply]
    have hm5 : generalMcnotPerm cs3 pol5 1 h1_not s2 = yVec 8 3 5 := by
      rw [hmc_true pol5 h1_not s2 (fun r ↦ by fin_cases r <;> decide)]
      ext i; fin_cases i <;> simp [s2, yVec_apply, htb]
    have ht6 : toffoliPerm 0 2 5 (by decide) (by decide) (yVec 8 3 5) = yVec 8 3 5 :=
      htoff_false _ _ _ (Or.inr (by simp [yVec_apply]))
    have hm6 : generalMcnotPerm cs3 pol6 2 h2_not (yVec 8 3 5) = yVec 8 3 5 :=
      hmc_false pol6 h2_not _ ⟨1, by simp [hcs3_1, pol6, yVec_apply, htb]⟩
    have ht7a : toffoliPerm 0 3 5 (by decide) (by decide) (yVec 8 3 5) = yVec 8 3 5 :=
      htoff_false _ _ _ (Or.inr (by simp [yVec_apply]))
    have ht7b : toffoliPerm 0 3 6 (by decide) (by decide) (yVec 8 3 5) = yVec 8 3 5 :=
      htoff_false _ _ _ (Or.inr (by simp [yVec_apply]))
    have hm7 : generalMcnotPerm cs3 pol7 3 h3_not (yVec 8 3 5) = yVec 8 3 5 :=
      hmc_false pol7 h3_not _ ⟨1, by simp [hcs3_1, pol7, yVec_apply, htb]⟩
    change generalMcnotPerm cs3 pol7 3 h3_not (toffoliPerm 0 3 6 _ _ (toffoliPerm 0 3 5 _ _
      (generalMcnotPerm cs3 pol6 2 h2_not (toffoliPerm 0 2 5 _ _
        (generalMcnotPerm cs3 pol5 1 h1_not (toffoliPerm 0 1 7 _ _
          (p_cnot (stdBasisBitVec 5)))))))) = yVec 8 3 5
    rw [hpc, ht5, hm5, ht6, hm6, ht7a, ht7b, hm7]
  · let s1 : Fin 8 → Bool := ![true, false, true, false, false, false, true, false]
    let s2 : Fin 8 → Bool := ![true, false, true, false, false, true, true, false]
    have hpc : p_cnot (stdBasisBitVec 6) = s1 := by
      ext i; fin_cases i <;>
        simp [p_cnot, s1, cnotPerm_apply, stdBasisBitVec_apply]
    have ht5 : toffoliPerm 0 1 7 (by decide) (by decide) s1 = s1 :=
      htoff_false _ _ _ (Or.inr rfl)
    have hm5 : generalMcnotPerm cs3 pol5 1 h1_not s1 = s1 :=
      hmc_false pol5 h1_not _ ⟨0, by decide⟩
    have ht6 : toffoliPerm 0 2 5 (by decide) (by decide) s1 = s2 := by
      ext i; fin_cases i <;> simp [s1, s2, toffoliPerm_apply]
    have hm6 : generalMcnotPerm cs3 pol6 2 h2_not s2 = yVec 8 3 6 := by
      rw [hmc_true pol6 h2_not s2 (fun r ↦ by fin_cases r <;> decide)]
      ext i; fin_cases i <;> simp [s2, yVec_apply, htb]
    have ht7a : toffoliPerm 0 3 5 (by decide) (by decide) (yVec 8 3 6) = yVec 8 3 6 :=
      htoff_false _ _ _ (Or.inr (by simp [yVec_apply]))
    have ht7b : toffoliPerm 0 3 6 (by decide) (by decide) (yVec 8 3 6) = yVec 8 3 6 :=
      htoff_false _ _ _ (Or.inr (by simp [yVec_apply]))
    have hm7 : generalMcnotPerm cs3 pol7 3 h3_not (yVec 8 3 6) = yVec 8 3 6 :=
      hmc_false pol7 h3_not _ ⟨2, by simp [hcs3_2, pol7, yVec_apply, htb]⟩
    change generalMcnotPerm cs3 pol7 3 h3_not (toffoliPerm 0 3 6 _ _ (toffoliPerm 0 3 5 _ _
      (generalMcnotPerm cs3 pol6 2 h2_not (toffoliPerm 0 2 5 _ _
        (generalMcnotPerm cs3 pol5 1 h1_not (toffoliPerm 0 1 7 _ _
          (p_cnot (stdBasisBitVec 6)))))))) = yVec 8 3 6
    rw [hpc, ht5, hm5, ht6, hm6, ht7a, ht7b, hm7]
  · let s1 : Fin 8 → Bool := ![true, false, false, true, false, false, false, true]
    let s2 : Fin 8 → Bool := ![true, false, false, true, false, true, false, true]
    let s3 : Fin 8 → Bool := ![true, false, false, true, false, true, true, true]
    have hpc : p_cnot (stdBasisBitVec 7) = s1 := by
      ext i; fin_cases i <;>
        simp [p_cnot, s1, cnotPerm_apply, stdBasisBitVec_apply]
    have ht5 : toffoliPerm 0 1 7 (by decide) (by decide) s1 = s1 :=
      htoff_false _ _ _ (Or.inr rfl)
    have hm5 : generalMcnotPerm cs3 pol5 1 h1_not s1 = s1 :=
      hmc_false pol5 h1_not _ ⟨0, by decide⟩
    have ht6 : toffoliPerm 0 2 5 (by decide) (by decide) s1 = s1 :=
      htoff_false _ _ _ (Or.inr rfl)
    have hm6 : generalMcnotPerm cs3 pol6 2 h2_not s1 = s1 :=
      hmc_false pol6 h2_not _ ⟨0, by decide⟩
    have ht7a : toffoliPerm 0 3 5 (by decide) (by decide) s1 = s2 := by
      ext i; fin_cases i <;> simp [s1, s2, toffoliPerm_apply]
    have ht7b : toffoliPerm 0 3 6 (by decide) (by decide) s2 = s3 := by
      ext i; fin_cases i <;> simp [s2, s3, toffoliPerm_apply]
    have hm7 : generalMcnotPerm cs3 pol7 3 h3_not s3 = yVec 8 3 7 := by
      rw [hmc_true pol7 h3_not s3 (fun r ↦ by fin_cases r <;> decide)]
      ext i; fin_cases i <;> simp [s3, yVec_apply, htb]
    change generalMcnotPerm cs3 pol7 3 h3_not (toffoliPerm 0 3 6 _ _ (toffoliPerm 0 3 5 _ _
      (generalMcnotPerm cs3 pol6 2 h2_not (toffoliPerm 0 2 5 _ _
        (generalMcnotPerm cs3 pol5 1 h1_not (toffoliPerm 0 1 7 _ _
          (p_cnot (stdBasisBitVec 7)))))))) = yVec 8 3 7
    rw [hpc, ht5, hm5, ht6, hm6, ht7a, ht7b, hm7]
  · intro j hj
    let x := stdBasisBitVec j
    have hx5 : x 5 = false := by
      have hne : (5 : Fin 8) ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      simp [x, stdBasisBitVec_apply, hne]
    have hx6 : x 6 = false := by
      have hne : (6 : Fin 8) ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      simp [x, stdBasisBitVec_apply, hne]
    have hx7 : x 7 = false := by
      have hne : (7 : Fin 8) ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      simp [x, stdBasisBitVec_apply, hne]
    have hx01 : x 0 = false ∨ x 1 = false := by
      by_cases h0 : j = 0
      · right; subst h0; simp [x, stdBasisBitVec_apply]
      · left; simp [x, stdBasisBitVec_apply, Ne.symm h0]
    have hx02 : x 0 = false ∨ x 2 = false := by
      by_cases h0 : j = 0
      · right; subst h0; simp [x, stdBasisBitVec_apply]
      · left; simp [x, stdBasisBitVec_apply, Ne.symm h0]
    have hx03 : x 0 = false ∨ x 3 = false := by
      by_cases h0 : j = 0
      · right; subst h0; simp [x, stdBasisBitVec_apply]
      · left; simp [x, stdBasisBitVec_apply, Ne.symm h0]
    have hpc : p_cnot x = x := by
      change cnotPerm 7 3 _ (cnotPerm 7 0 _ (cnotPerm 6 2 _ (cnotPerm 6 0 _
        (cnotPerm 5 1 _ (cnotPerm 5 0 _ x))))) = x
      rw [hcnot_false _ x hx5, hcnot_false _ x hx5, hcnot_false _ x hx6, hcnot_false _ x hx6,
        hcnot_false _ x hx7, hcnot_false _ x hx7]
    change generalMcnotPerm cs3 pol7 3 h3_not (toffoliPerm 0 3 6 _ _ (toffoliPerm 0 3 5 _ _
      (generalMcnotPerm cs3 pol6 2 h2_not (toffoliPerm 0 2 5 _ _
        (generalMcnotPerm cs3 pol5 1 h1_not (toffoliPerm 0 1 7 _ _ (p_cnot x))))))) = x
    rw [hpc, htoff_false _ _ x hx01, hmc_false pol5 h1_not x ⟨0, by simp [hcs3_0, pol5, hx5]⟩,
      htoff_false _ _ x hx02, hmc_false pol6 h2_not x ⟨0, by simp [hcs3_0, pol6, hx5]⟩,
      htoff_false _ _ x hx03, htoff_false _ _ x hx03,
      hmc_false pol7 h3_not x ⟨0, by simp [hcs3_0, pol7, hx5]⟩]

end

end Papers.arxiv_2302_06074
