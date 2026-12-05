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

public import Papers.arxiv_2303_02131.DiscreteSynthesis.Ops

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional `O(log(1/δ))` Single-Qubit State Synthesis over `{H, S, T, CNOT}`

Exact 2-qubit Gaussian-integer reduction (`O(k)` ops) combined with Lagrange's four-square theorem
(`Nat.sum_four_squares`) to synthesize arbitrary single-qubit states `α|0⟩ + β|1⟩` to accuracy `δ`
in `O(log(1/δ))` `{H, S, T, CNOT}` gates using 1 ancilla qubit.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Finset Real

/-! ### Exact 2-Qubit Gaussian-Integer State Synthesis (`O(k)` ops) -/

/-- Index `Fin 2 → Bool` into `Fin 4`:
`(false, false) ↦ 0, (false, true) ↦ 1, (true, false) ↦ 2, (true, true) ↦ 3`. -/
def bitsToFin4 (x : Fin 2 → Bool) : Fin 4 :=
  match x 0, x 1 with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- The 2-qubit state `(√2)^{-k} ∑_x g(idx x) |x⟩` defined by 4 Gaussian integers. -/
noncomputable def gaussianState (g : Fin 4 → GaussInt) (k : ℕ) : Qubits 2 :=
  (EuclideanSpace.equiv (Fin 2 → Bool) ℂ).symm fun x =>
    ((Real.sqrt 2)⁻¹ : ℂ) ^ k * (g (bitsToFin4 x)).toComplex

@[simp] private theorem gaussianState_apply (g : Fin 4 → GaussInt) (k : ℕ) (x : Fin 2 → Bool) :
    (gaussianState g k).ofLp x = ((Real.sqrt 2)⁻¹ : ℂ) ^ k * (g (bitsToFin4 x)).toComplex := rfl

/-- Helper: evaluate a single `SynthOp` on a 2-qubit vector `ψ`. -/
private lemma eval_synthOp_2q (op : SynthOp) (ψ : Qubits 2) (y : Fin 2 → Bool) :
    (Circuit.eval (op.toCircuit (0 : Fin 2) (1 : Fin 2) (by decide)) ψ).ofLp y =
      match op with
      | .H1 => ((Real.sqrt 2)⁻¹ : ℂ) *
          (ψ.ofLp (Function.update y 1 false) +
           (if y 1 then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y 1 true))
      | .S1 => (if y 1 then Complex.I else 1) * ψ.ofLp y
      | .X0 => ψ.ofLp (Function.update y 0 (!y 0))
      | .X1 => ψ.ofLp (Function.update y 1 (!y 1))
      | .CNOT01 => ψ.ofLp (Function.update y 1 (y 1 ^^ y 0))
      | .CNOT10 => ψ.ofLp (Function.update y 0 (y 0 ^^ y 1))
      | .CS => (if y 0 && y 1 then Complex.I else 1) * ψ.ofLp y
      | .Omega => Complex.exp (Complex.I * (π / 4)) * ψ.ofLp y := by
  have hX_ket (u : Fin 2) (z : Fin 2 → Bool) :
      Circuit.eval (circuitX u) (ket z) = ket (Function.update z u (!z u)) := by
    have hm : Circuit.eval (circuitX u) (ket z) = (place1 Gate.not u).eval (ket z) := by
      simp [Circuit.eval, PlacedGate.eval, circuitX_matrix]
    rw [hm]
    change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 u)).eval (ket z) = _
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1; funext j
    by_cases hju : j = u
    · subst hju
      exact (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans
        (by rw [Function.update_self]; rfl)
    · have hnot : ¬∃ i, wire1 u i = j := by rintro ⟨i, hi⟩; exact hju hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hju]
  rw [← sum_smul_ket ψ, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  cases op with
  | H1 =>
    simp only [SynthOp.toCircuit_H1, Circuit.eval_cons, Circuit.eval_nil, place1_hadamard_eval_ket,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hup (a b e : Bool) : Function.update (eqv.symm (a, b)) 1 e = eqv.symm (a, e) := by
      funext i; fin_cases i <;> rfl
    have hy : y = eqv.symm (y 0, y 1) := (eqv.symm_apply_apply y).symm
    rw [← Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [hup, eqv.symm.injective.eq_iff, Prod.mk.injEq]
    have h1 (a b : Bool) : eqv.symm (a, b) 1 = b := rfl
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [h1] <;> ring
  | S1 =>
    simp only [SynthOp.toCircuit_S1, Circuit.eval_cons, Circuit.eval_nil]
    have hS (x : Fin 2 → Bool) : (place1 gateS 1).eval (ket x) =
        (if x 1 then Complex.I else 1) • ket x :=
      place1_diag_eval_ket gateS (fun b => if b then Complex.I else 1)
        (fun a b => gateS_apply a b) 1 x
    simp only [hS, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    simp [mul_comm]
  | X0 =>
    simp only [SynthOp.toCircuit_X0, hX_ket, ket_apply]
    have hiff (x : Fin 2 → Bool) :
        (y = Function.update x 0 (!x 0)) ↔ x = Function.update y 0 (!y 0) := by
      constructor <;> intro h <;> rw [h] <;> funext j <;> fin_cases j <;> simp
    simp [hiff]
  | X1 =>
    simp only [SynthOp.toCircuit_X1, hX_ket, ket_apply]
    have hiff (x : Fin 2 → Bool) :
        (y = Function.update x 1 (!x 1)) ↔ x = Function.update y 1 (!y 1) := by
      constructor <;> intro h <;> rw [h] <;> funext j <;> fin_cases j <;> simp
    simp [hiff]
  | CNOT01 =>
    simp only [SynthOp.toCircuit_CNOT01, Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket,
      ket_apply]
    have hiff (x : Fin 2 → Bool) :
        (y = Function.update x 1 (x 1 ^^ x 0)) ↔ x = Function.update y 1 (y 1 ^^ y 0) := by
      constructor <;> intro h <;> rw [h] <;> funext j <;> fin_cases j <;>
        simp [Function.update]
    simp [hiff]
  | CNOT10 =>
    simp only [SynthOp.toCircuit_CNOT10, Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket,
      ket_apply]
    have hiff (x : Fin 2 → Bool) :
        (y = Function.update x 0 (x 0 ^^ x 1)) ↔ x = Function.update y 0 (y 0 ^^ y 1) := by
      constructor <;> intro h <;> rw [h] <;> funext j <;> fin_cases j <;>
        simp [Function.update]
    simp [hiff]
  | CS =>
    simp only [SynthOp.toCircuit_CS, circuitCS_eval_ket, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    simp [mul_comm]
  | Omega =>
    simp only [SynthOp.toCircuit_Omega, circuitOmega_eval, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    simp [mul_comm]

/-- Helper: `(1 + I) / √2 = exp(I * π / 4)`. -/
private theorem one_add_I_div_sqrt2 :
    (1 + Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) = Complex.exp (Complex.I * (π / 4)) := by
  have h := Complex.exp_mul_I ((π / 4 : ℝ) : ℂ)
  rw [show ((π / 4 : ℝ) : ℂ) * Complex.I = Complex.I * ((π : ℂ) / 4) by push_cast; ring] at h
  rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    exact_mod_cast (by
      rw [div_eq_iff (by norm_num), eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] :
        Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹)
  rw [hsq]; ring

/-- Helper: `2 * (√2)⁻¹ * (√2)⁻¹ = 1` in `ℂ`. -/
private theorem two_mul_inv_sqrt2_sq :
    (2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 := by
  have h : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination 2 * h

/-- Helper: given any `g : Fin 4 → GaussInt` whose 4 entries are all odd (`g j` odd for all `j`),
reduce `k` to `k - 1` using at most 4 `SynthOp`s (`≤ 4` ops, zero global phase change). -/
private theorem reduce_four_odd {k : ℕ} (hk : 1 ≤ k) (g : Fin 4 → GaussInt)
    (hnorm : ∑ j : Fin 4, (g j).normSq = 2 ^ k)
    (hodd : ∀ j : Fin 4, (g j).isOdd = true) :
    ∃ (ops : List SynthOp) (g' : Fin 4 → GaussInt),
      ops.length ≤ 4 ∧
      (∑ j : Fin 4, (g' j).normSq = 2 ^ (k - 1)) ∧
      Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
        (gaussianState g k) = gaussianState g' (k - 1) := by
  -- Match `g 0 ≡ g 1 (mod 2)` and `g 2 ≡ g 3 (mod 2)` using `{[], [S1], [CS], [X0, CS, X0]}`
  set m01 : Bool := (g 0).isRealMod2 != (g 1).isRealMod2
  set m23 : Bool := (g 2).isRealMod2 != (g 3).isRealMod2
  let preOps : List SynthOp :=
    match m01, m23 with
    | false, false => []
    | true, true => [.S1]
    | false, true => [.CS]
    | true, false => [.X0, .CS, .X0]
  let g1 : Fin 4 → GaussInt := fun j =>
    match j with
    | 0 => g 0
    | 1 => if m01 then (g 1).mulI else g 1
    | 2 => g 2
    | 3 => if m23 then (g 3).mulI else g 3
  have hpre_len : preOps.length ≤ 3 := by
    dsimp only [preOps]; cases m01 <;> cases m23 <;> decide
  have hpre_eval :
      Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) preOps)
        (gaussianState g k) = gaussianState g1 k := by
    dsimp only [preOps, g1]
    cases hm01 : m01 <;> cases hm23 : m23 <;>
      ext y <;>
      simp only [synthOpsToCircuit_eq, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, Circuit.eval_append, Circuit.eval_nil,
        eval_synthOp_2q] <;>
      (rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;>
        simp [gaussianState_apply, bitsToFin4, hy0, hy1,
          GaussInt.toComplex_mulI, Function.update] <;> ring)
  have hm_eq (a b : ℤ) (h : (a % 2 != 0) = (b % 2 != 0)) : a % 2 = b % 2 := by
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h ⊢
  have hmod01 : (g1 0).1 % 2 = (g1 1).1 % 2 ∧ (g1 0).2 % 2 = (g1 1).2 % 2 := by
    have h0' : ((g 0).1 + (g 0).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using hodd 0
    have h1' : ((g 1).1 + (g 1).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using hodd 1
    dsimp only [g1]
    cases hm : m01
    · have hne : ((g 0).1 % 2 != 0) = ((g 1).1 % 2 != 0) := by
        simpa [m01, GaussInt.isRealMod2_eq, bne_eq_false_iff_eq] using hm
      have hmod1 := hm_eq _ _ hne
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : ((g 0).1 % 2 != 0) ≠ ((g 1).1 % 2 != 0) := by
        simpa [m01, GaussInt.isRealMod2_eq] using hm
      have hmod1 : (g 0).1 % 2 ≠ (g 1).1 % 2 := fun h => hne (by simp [h])
      simp only [↓reduceIte, GaussInt.mulI_eq]; omega
  have hmod23 : (g1 2).1 % 2 = (g1 3).1 % 2 ∧ (g1 2).2 % 2 = (g1 3).2 % 2 := by
    have h2' : ((g 2).1 + (g 2).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using hodd 2
    have h3' : ((g 3).1 + (g 3).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using hodd 3
    dsimp only [g1]
    cases hm : m23
    · have hne : ((g 2).1 % 2 != 0) = ((g 3).1 % 2 != 0) := by
        simpa [m23, GaussInt.isRealMod2_eq, bne_eq_false_iff_eq] using hm
      have hmod2 := hm_eq _ _ hne
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : ((g 2).1 % 2 != 0) ≠ ((g 3).1 % 2 != 0) := by
        simpa [m23, GaussInt.isRealMod2_eq] using hm
      have hmod2 : (g 2).1 % 2 ≠ (g 3).1 % 2 := fun h => hne (by simp [h])
      simp only [↓reduceIte, GaussInt.mulI_eq]; omega
  let g' : Fin 4 → GaussInt := fun j =>
    match j with
    | 0 => GaussInt.divTwo ((g1 0).1 + (g1 1).1, (g1 0).2 + (g1 1).2)
    | 1 => GaussInt.divTwo ((g1 0).1 - (g1 1).1, (g1 0).2 - (g1 1).2)
    | 2 => GaussInt.divTwo ((g1 2).1 + (g1 3).1, (g1 2).2 + (g1 3).2)
    | 3 => GaussInt.divTwo ((g1 2).1 - (g1 3).1, (g1 2).2 - (g1 3).2)
  have hnorm1 : ∑ j : Fin 4, (g1 j).normSq = 2 ^ k := by
    rw [Fin.sum_univ_four] at hnorm ⊢
    have hn1 : (g1 1).normSq = (g 1).normSq := by
      simp only [g1]; split_ifs <;> simp [GaussInt.normSq_mulI]
    have hn3 : (g1 3).normSq = (g 3).normSq := by
      simp only [g1]; split_ifs <;> simp [GaussInt.normSq_mulI]
    simp only [g1] at *
    omega
  have hnorm' : ∑ j : Fin 4, (g' j).normSq = 2 ^ (k - 1) := by
    rw [Fin.sum_univ_four] at hnorm1 ⊢
    have h01 := GaussInt.normSq_add_sub_divTwo hmod01.1 hmod01.2
    have h23 := GaussInt.normSq_add_sub_divTwo hmod23.1 hmod23.2
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    simp only [g']
    omega
  refine ⟨preOps ++ [.H1], g', by simp; omega, hnorm', ?_⟩
  rw [show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (preOps ++ [.H1]) =
    synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) preOps ++
    (SynthOp.H1).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) by
      simp [synthOpsToCircuit_append, synthOpsToCircuit_cons, synthOpsToCircuit_nil]]
  rw [Circuit.eval_append, hpre_eval]
  ext y
  rw [eval_synthOp_2q]
  have hpowk : ((Real.sqrt 2)⁻¹ : ℂ) ^ k =
      ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ, mul_comm]
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _
  · simp only [gaussianState_apply, bitsToFin4, Function.update_self,
      Function.update_of_ne hne01, hy0, hy1, ↓reduceIte, Bool.false_eq_true, one_mul, g']
    rw [← mul_add, GaussInt.toComplex_add_divTwo hmod01.1 hmod01.2, hpowk]
    have h2 := two_mul_inv_sqrt2_sq
    linear_combination ((Real.sqrt 2)⁻¹ : ℂ) ^ (k - 1) *
      (GaussInt.divTwo ((g1 0).1 + (g1 1).1, (g1 0).2 + (g1 1).2)).toComplex * h2
  · simp only [gaussianState_apply, bitsToFin4, Function.update_self,
      Function.update_of_ne hne01, hy0, hy1, ↓reduceIte, neg_mul, one_mul, g']
    rw [← sub_eq_add_neg, ← mul_sub, GaussInt.toComplex_sub_divTwo hmod01.1 hmod01.2, hpowk]
    have h2 := two_mul_inv_sqrt2_sq
    linear_combination ((Real.sqrt 2)⁻¹ : ℂ) ^ (k - 1) *
      (GaussInt.divTwo ((g1 0).1 - (g1 1).1, (g1 0).2 - (g1 1).2)).toComplex * h2
  · simp only [gaussianState_apply, bitsToFin4, Function.update_self,
      Function.update_of_ne hne01, hy0, hy1, ↓reduceIte, Bool.false_eq_true, one_mul, g']
    rw [← mul_add, GaussInt.toComplex_add_divTwo hmod23.1 hmod23.2, hpowk]
    have h2 := two_mul_inv_sqrt2_sq
    linear_combination ((Real.sqrt 2)⁻¹ : ℂ) ^ (k - 1) *
      (GaussInt.divTwo ((g1 2).1 + (g1 3).1, (g1 2).2 + (g1 3).2)).toComplex * h2
  · simp only [gaussianState_apply, bitsToFin4, Function.update_self,
      Function.update_of_ne hne01, hy0, hy1, ↓reduceIte, neg_mul, one_mul, g']
    rw [← sub_eq_add_neg, ← mul_sub, GaussInt.toComplex_sub_divTwo hmod23.1 hmod23.2, hpowk]
    have h2 := two_mul_inv_sqrt2_sq
    linear_combination ((Real.sqrt 2)⁻¹ : ℂ) ^ (k - 1) *
      (GaussInt.divTwo ((g1 2).1 - (g1 3).1, (g1 2).2 - (g1 3).2)).toComplex * h2

/-- Permuting a Gaussian vector by a single Clifford op from `{X0, X1, CNOT01, CNOT10}`. -/
private def permStep (op : SynthOp) (g : Fin 4 → GaussInt) : Fin 4 → GaussInt :=
  match op with
  | .X0 => fun j => match j with | 0 => g 2 | 1 => g 3 | 2 => g 0 | 3 => g 1
  | .X1 => fun j => match j with | 0 => g 1 | 1 => g 0 | 2 => g 3 | 3 => g 2
  | .CNOT01 => fun j => match j with | 0 => g 0 | 1 => g 1 | 2 => g 3 | 3 => g 2
  | .CNOT10 => fun j => match j with | 0 => g 0 | 1 => g 3 | 2 => g 2 | 3 => g 1
  | _ => g

private def permList (ops : List SynthOp) (g : Fin 4 → GaussInt) : Fin 4 → GaussInt :=
  ops.foldl (fun acc op => permStep op acc) g

/-- Move any pair of distinct indices in `Fin 4` to `{0, 1}` using at most 3 Clifford ops. -/
private theorem exists_perm_pair_to_01 (g : Fin 4 → GaussInt)
    (hcnt : (if (g 0).isOdd then 1 else 0) + (if (g 1).isOdd then 1 else 0) +
            (if (g 2).isOdd then 1 else 0) + (if (g 3).isOdd then 1 else 0) = 2) :
    ∃ p : List SynthOp, p.length ≤ 3 ∧
      (∀ op ∈ p, op = .X0 ∨ op = .X1 ∨ op = .CNOT01 ∨ op = .CNOT10) ∧
      (permList p g 0).isOdd = true ∧ (permList p g 1).isOdd = true ∧
      (permList p g 2).isOdd = false ∧ (permList p g 3).isOdd = false := by
  cases h0 : (g 0).isOdd <;> cases h1 : (g 1).isOdd <;>
    cases h2 : (g 2).isOdd <;> cases h3 : (g 3).isOdd <;>
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hcnt
  all_goals try omega
  · exact ⟨[.X0], by simp, by simp, by simp [permList, permStep, h2],
      by simp [permList, permStep, h3], by simp [permList, permStep, h0],
      by simp [permList, permStep, h1]⟩
  · exact ⟨[.X1, .CNOT01, .CNOT10], by simp, by simp, by simp [permList, permStep, h1],
      by simp [permList, permStep, h3], by simp [permList, permStep, h2],
      by simp [permList, permStep, h0]⟩
  · exact ⟨[.X1, .CNOT10], by simp, by simp, by simp [permList, permStep, h1],
      by simp [permList, permStep, h2], by simp [permList, permStep, h3],
      by simp [permList, permStep, h0]⟩
  · exact ⟨[.CNOT10], by simp, by simp, by simp [permList, permStep, h0],
      by simp [permList, permStep, h3], by simp [permList, permStep, h2],
      by simp [permList, permStep, h1]⟩
  · exact ⟨[.CNOT01, .CNOT10], by simp, by simp, by simp [permList, permStep, h0],
      by simp [permList, permStep, h2], by simp [permList, permStep, h3],
      by simp [permList, permStep, h1]⟩
  · exact ⟨[], by simp, by simp, by simp [permList, h0], by simp [permList, h1],
      by simp [permList, h2], by simp [permList, h3]⟩

private theorem eval_permStep (op : SynthOp)
    (hop : op = .X0 ∨ op = .X1 ∨ op = .CNOT01 ∨ op = .CNOT10)
    (g : Fin 4 → GaussInt) (k : ℕ) :
    Circuit.eval (op.toCircuit (0 : Fin 2) (1 : Fin 2) (by decide)) (gaussianState g k) =
      gaussianState (permStep op g) k := by
  ext y
  rw [eval_synthOp_2q]
  rcases hop with rfl | rfl | rfl | rfl <;>
    (rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;>
      simp [gaussianState, bitsToFin4, permStep, Function.update, hy0, hy1])

private theorem eval_permList (ops : List SynthOp)
    (hops : ∀ op ∈ ops, op = .X0 ∨ op = .X1 ∨ op = .CNOT01 ∨ op = .CNOT10)
    (g : Fin 4 → GaussInt) (k : ℕ) :
    Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
      (gaussianState g k) = gaussianState (permList ops g) k := by
  induction ops generalizing g with
  | nil => simp [synthOpsToCircuit_nil, permList]
  | cons op ops ih =>
    have h1 : synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (op :: ops) =
        op.toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ++
        synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops := rfl
    rw [h1, Circuit.eval_append, eval_permStep op (hops op (List.mem_cons_self ..)),
      ih (fun o ho => hops o (List.mem_cons_of_mem _ ho))]
    rfl

private theorem normSq_permStep (op : SynthOp) (g : Fin 4 → GaussInt) :
    ∑ j : Fin 4, (permStep op g j).normSq = ∑ j : Fin 4, (g j).normSq := by
  simp only [Fin.sum_univ_four]
  cases op <;> simp [permStep] <;> ring

private theorem normSq_permList (ops : List SynthOp) (g : Fin 4 → GaussInt) :
    ∑ j : Fin 4, (permList ops g j).normSq = ∑ j : Fin 4, (g j).normSq := by
  induction ops generalizing g with
  | nil => rfl
  | cons op ops ih =>
    simp only [permList, List.foldl_cons]
    exact (ih _).trans (normSq_permStep op g)

/-- Inductive core: reduce `gaussianState g k` to `ω^r • |00⟩` using at most `10 * k + 7` ops
(without any `Omega` ops inside the induction). -/
private theorem exists_synthOps_reduce_phase (k : ℕ) :
    ∀ g : Fin 4 → GaussInt, (∑ j : Fin 4, (g j).normSq = 2 ^ k) →
      ∃ (ops : List SynthOp) (r : Fin 8), ops.length ≤ 10 * k + 7 ∧
        Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
          (gaussianState g k) =
          (Complex.exp (Complex.I * (π / 4))) ^ r.val • ket (fun _ => false) := by
  have hS_pow2 : Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ 2 = Complex.I := by
    rw [sq, ← Complex.exp_add]
    have harg : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) =
        ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp
  have hunit_phase : ∀ z : GaussInt, z.normSq = 1 →
      ∃ r : Fin 8, z.toComplex = (Complex.exp (Complex.I * (π / 4))) ^ r.val := by
    intro z hz
    rcases z with ⟨a, b⟩
    simp only [GaussInt.normSq_eq] at hz
    have ha : a.natAbs ≤ 1 := by nlinarith
    have hb : b.natAbs ≤ 1 := by nlinarith
    have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    have hcases : (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨ (a, b) = (0, 1) ∨ (a, b) = (0, -1) := by
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> simp at hz <;> simp
    rcases hcases with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact ⟨0, by simp [GaussInt.toComplex_eq]⟩
    · refine ⟨4, ?_⟩
      rw [GaussInt.toComplex_eq]; push_cast
      rw [zero_mul, add_zero, show ((4 : Fin 8) : ℕ) = 2 * 2 by rfl, pow_mul, hS_pow2, Complex.I_sq]
    · exact ⟨2, by simp [GaussInt.toComplex_eq, hS_pow2]⟩
    · refine ⟨6, ?_⟩
      rw [GaussInt.toComplex_eq]; push_cast
      rw [zero_add, neg_mul, one_mul, show ((6 : Fin 8) : ℕ) = 2 * 3 by rfl, pow_mul, hS_pow2,
        pow_succ, Complex.I_sq]
      ring
  have homega8 : Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hS_pow2, show (4 : ℕ) = 2 * 2 by rfl,
      pow_mul, Complex.I_sq]; norm_num
  have homega_mod (a : ℕ) :
      Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ a =
      Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ (a % 8) := by
    conv_lhs => rw [← Nat.div_add_mod a 8]
    rw [pow_add, pow_mul, homega8, one_pow, one_mul]
  have hnorm0 (z : GaussInt) (hz : z.normSq = 0) : z = (0, 0) := by
    rcases z with ⟨a, b⟩
    simp only [GaussInt.normSq_eq] at hz
    have ha : a.natAbs = 0 := by nlinarith
    have hb : b.natAbs = 0 := by nlinarith
    exact Prod.ext (by omega) (by omega)
  induction k with
  | zero =>
    intro g hnorm
    rw [Fin.sum_univ_four, pow_zero] at hnorm
    have hmove : ∃ p : List SynthOp, p.length ≤ 2 ∧
        (∀ op ∈ p, op = .X0 ∨ op = .X1 ∨ op = .CNOT01 ∨ op = .CNOT10) ∧
        (permList p g 0).normSq = 1 := by
      by_cases h0 : (g 0).normSq = 1
      · exact ⟨[], by simp, by simp, h0⟩
      · by_cases h1 : (g 1).normSq = 1
        · exact ⟨[.X1], by simp, by simp, by simp [permList, permStep, h1]⟩
        · by_cases h2 : (g 2).normSq = 1
          · exact ⟨[.X0], by simp, by simp, by simp [permList, permStep, h2]⟩
          · have h3 : (g 3).normSq = 1 := by omega
            exact ⟨[.X0, .X1], by simp, by simp, by simp [permList, permStep, h3]⟩
    rcases hmove with ⟨p, hplen, hpcl, hp0⟩
    set g1 := permList p g with hg1
    have hnorm1 : ∑ j : Fin 4, (g1 j).normSq = 1 := by
      rw [normSq_permList, Fin.sum_univ_four]; exact hnorm
    rw [Fin.sum_univ_four] at hnorm1
    have hz1 : g1 1 = (0, 0) := hnorm0 _ (by omega)
    have hz2 : g1 2 = (0, 0) := hnorm0 _ (by omega)
    have hz3 : g1 3 = (0, 0) := hnorm0 _ (by omega)
    rcases hunit_phase (g1 0) hp0 with ⟨r, hr⟩
    refine ⟨p, r, by omega, ?_⟩
    rw [eval_permList p hpcl g 0, ← hg1]
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, gaussianState_apply,
      pow_zero, one_mul, ket_apply]
    rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _
    · have hyf : y = fun _ => false := by funext i; fin_cases i <;> assumption
      have hb0 : bitsToFin4 y = 0 := by simp [bitsToFin4, hy0, hy1]
      rw [hb0, hr, ite_eq_left hyf, mul_one]
    · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 1; simp [hy1] at this
      have hb1 : bitsToFin4 y = 1 := by simp [bitsToFin4, hy0, hy1]
      rw [hb1, hz1, ite_eq_right hyf, mul_zero]; simp [GaussInt.toComplex_eq]
    · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 0; simp [hy0] at this
      have hb2 : bitsToFin4 y = 2 := by simp [bitsToFin4, hy0, hy1]
      rw [hb2, hz2, ite_eq_right hyf, mul_zero]; simp [GaussInt.toComplex_eq]
    · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 0; simp [hy0] at this
      have hb3 : bitsToFin4 y = 3 := by simp [bitsToFin4, hy0, hy1]
      rw [hb3, hz3, ite_eq_right hyf, mul_zero]; simp [GaussInt.toComplex_eq]
  | succ k ih =>
    intro g hnorm
    -- Count how many of the 4 entries are odd; since `2^{k+1}` is even, the count is 0, 2, or 4.
    let cnt : ℕ :=
      (if (g 0).isOdd then 1 else 0) + (if (g 1).isOdd then 1 else 0) +
      (if (g 2).isOdd then 1 else 0) + (if (g 3).isOdd then 1 else 0)
    have hcnt_even : cnt % 2 = 0 := by
      have hsum_mod : (∑ j : Fin 4, (g j).normSq) % 2 = 0 := by
        rw [hnorm, pow_succ]; omega
      rw [Fin.sum_univ_four] at hsum_mod
      have hm0 := GaussInt.normSq_mod_two (g 0)
      have hm1 := GaussInt.normSq_mod_two (g 1)
      have hm2 := GaussInt.normSq_mod_two (g 2)
      have hm3 := GaussInt.normSq_mod_two (g 3)
      dsimp only [cnt]
      omega
    have hcnt_cases : cnt = 0 ∨ cnt = 2 ∨ cnt = 4 := by
      dsimp only [cnt] at hcnt_even ⊢; split_ifs at hcnt_even ⊢ <;> omega
    rcases hcnt_cases with hcnt0 | hcnt2 | hcnt4
    · -- Case 0: all 4 entries are even (divisible by `1 + i = √2 · ω`)
      have hev : ∀ j : Fin 4, (g j).isOdd = false := by
        intro j; fin_cases j <;> (dsimp only [cnt] at hcnt0; split_ifs at hcnt0 <;> simp_all)
      let g' : Fin 4 → GaussInt := fun j => (g j).divOneAddI
      have hnorm' : ∑ j : Fin 4, (g' j).normSq = 2 ^ k := by
        have h2 : 2 * ∑ j : Fin 4, (g' j).normSq = 2 * 2 ^ k := by
          rw [Finset.mul_sum]
          calc ∑ j : Fin 4, 2 * (g' j).normSq
              = ∑ j : Fin 4, (g j).normSq :=
                Finset.sum_congr rfl fun j _ => GaussInt.normSq_divOneAddI (hev j)
            _ = 2 ^ (k + 1) := hnorm
            _ = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      have hvec : gaussianState g (k + 1) =
          Complex.exp (Complex.I * (π / 4)) • gaussianState g' k := by
        ext y
        simp only [gaussianState_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, g']
        rw [GaussInt.toComplex_divOneAddI (hev (bitsToFin4 y)), pow_succ]
        rw [← one_add_I_div_sqrt2]
        ring
      rcases ih g' hnorm' with ⟨ops, r, hops, heval⟩
      refine ⟨ops, ⟨(r.val + 1) % 8, Nat.mod_lt _ (by omega)⟩, by omega, ?_⟩
      rw [hvec, map_smul, heval, smul_smul, ← pow_succ', homega_mod]
    · -- Case 2: exactly 2 entries are odd
      rcases exists_perm_pair_to_01 g hcnt2 with ⟨p, hplen, hpcl, ho0, ho1, he2, he3⟩
      set g1 := permList p g with hg1
      have hnorm1 : ∑ j : Fin 4, (g1 j).normSq = 2 ^ (k + 1) := by
        rw [normSq_permList]; exact hnorm
      -- Subcase `k = 0` (`2^1 = 2`): two entries have norm 1, the other two are 0!
      cases k with
      | zero =>
        rw [Fin.sum_univ_four, pow_one] at hnorm1
        have hpos0 : 1 ≤ (g1 0).normSq := by
          have hm := GaussInt.normSq_mod_two (g1 0); rw [ho0] at hm; simp at hm; omega
        have hpos1 : 1 ≤ (g1 1).normSq := by
          have hm := GaussInt.normSq_mod_two (g1 1); rw [ho1] at hm; simp at hm; omega
        have hn0 : (g1 0).normSq = 1 := by omega
        have hn1 : (g1 1).normSq = 1 := by omega
        have hz2 : g1 2 = (0, 0) := hnorm0 _ (by omega)
        have hz3 : g1 3 = (0, 0) := hnorm0 _ (by omega)
        -- Find `s ≤ 3` copies of `S1` so `i^s * g1 1 = g1 0`
        have hs_match : ∃ s : ℕ, s ≤ 3 ∧ Complex.I ^ s * (g1 1).toComplex = (g1 0).toComplex := by
          have hu (z : GaussInt) (hz : z.normSq = 1) :
              z.toComplex = 1 ∨ z.toComplex = -1 ∨ z.toComplex = Complex.I ∨
              z.toComplex = -Complex.I := by
            rcases z with ⟨a, b⟩
            simp only [GaussInt.normSq_eq] at hz
            have ha : a.natAbs ≤ 1 := by nlinarith
            have hb : b.natAbs ≤ 1 := by nlinarith
            have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
            have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
            have hc : (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨ (a, b) = (0, 1) ∨ (a, b) = (0, -1) := by
              rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
                simp at hz <;> simp
            rcases hc with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
              simp [GaussInt.toComplex_eq]
          have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
          rcases hu (g1 0) hn0 with h0c | h0c | h0c | h0c <;>
          rcases hu (g1 1) hn1 with h1c | h1c | h1c | h1c
          · exact ⟨0, by omega, by simp [h0c, h1c]⟩
          · exact ⟨2, by omega, by simp [h0c, h1c, Complex.I_sq]⟩
          · exact ⟨3, by omega, by rw [h0c, h1c, hI3, neg_mul, ← sq, Complex.I_sq, neg_neg]⟩
          · exact ⟨1, by omega, by rw [h0c, h1c]; simp⟩
          · exact ⟨2, by omega, by simp [h0c, h1c, Complex.I_sq]⟩
          · exact ⟨0, by omega, by simp [h0c, h1c]⟩
          · exact ⟨1, by omega, by rw [h0c, h1c]; simp⟩
          · exact ⟨3, by omega, by rw [h0c, h1c, hI3]; simp⟩
          · exact ⟨1, by omega, by simp [h0c, h1c]⟩
          · exact ⟨3, by omega, by rw [h0c, h1c, hI3]; simp⟩
          · exact ⟨0, by omega, by simp [h0c, h1c]⟩
          · exact ⟨2, by omega, by simp [h0c, h1c, Complex.I_sq]⟩
          · exact ⟨3, by omega, by rw [h0c, h1c, hI3]; simp⟩
          · exact ⟨1, by omega, by simp [h0c, h1c]⟩
          · exact ⟨2, by omega, by simp [h0c, h1c, Complex.I_sq]⟩
          · exact ⟨0, by omega, by simp [h0c, h1c]⟩
        rcases hs_match with ⟨s, hsle, hseq⟩
        rcases hunit_phase (g1 0) hn0 with ⟨r, hr⟩
        refine ⟨p ++ List.replicate s .S1 ++ [.H1], r, by simp; omega, ?_⟩
        rw [show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
          (p ++ List.replicate s .S1 ++ [.H1]) =
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) p ++
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (List.replicate s .S1) ++
          (SynthOp.H1).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) by
            simp [synthOpsToCircuit_append, synthOpsToCircuit_cons, synthOpsToCircuit_nil,
              List.append_assoc]]
        rw [Circuit.eval_append, Circuit.eval_append, eval_permList p hpcl g 1, ← hg1]
        have hSrep (m : ℕ) (ψ : Qubits 2) (y : Fin 2 → Bool) :
            (Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
              (List.replicate m .S1)) ψ).ofLp y =
            (if y 1 then Complex.I ^ m else 1) * ψ.ofLp y := by
          induction m generalizing ψ with
          | zero => simp [synthOpsToCircuit_nil]
          | succ m ihm =>
            rw [List.replicate_succ, show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
              (.S1 :: List.replicate m .S1) =
              (SynthOp.S1).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ++
              synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (List.replicate m .S1) from rfl,
              Circuit.eval_append, ihm, eval_synthOp_2q]
            cases y 1 <;> simp [pow_succ, mul_assoc]
        ext y
        rw [eval_synthOp_2q, hSrep, hSrep]
        simp only [gaussianState_apply, pow_one, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, ket_apply]
        have h2 := two_mul_inv_sqrt2_sq
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _
        · have hyf : y = fun _ => false := by funext i; fin_cases i <;> assumption
          simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01,
            hyf, ↓reduceIte, Bool.false_eq_true, one_mul]
          rw [mul_left_comm (Complex.I ^ s), hseq, hr]
          linear_combination Complex.exp (Complex.I * (π / 4)) ^ r.val * h2
        · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 1; simp [hy1] at this
          simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01,
            hy0, hyf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_zero]
          rw [mul_left_comm (Complex.I ^ s), hseq]; ring
        · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 0; simp [hy0] at this
          have hb0 : bitsToFin4 (Function.update y 1 false) = 2 := by
            simp [bitsToFin4, hy0]
          have hb1 : bitsToFin4 (Function.update y 1 true) = 3 := by
            simp [bitsToFin4, hy0]
          rw [hb0, hb1, hz2, hz3, ite_eq_right hyf, mul_zero]; simp [GaussInt.toComplex_eq]
        · have hyf : y ≠ fun _ => false := by intro h; have := congrFun h 0; simp [hy0] at this
          have hb0 : bitsToFin4 (Function.update y 1 false) = 2 := by
            simp [bitsToFin4, hy0]
          have hb1 : bitsToFin4 (Function.update y 1 true) = 3 := by
            simp [bitsToFin4, hy0]
          rw [hb0, hb1, hz2, hz3, ite_eq_right hyf, mul_zero]; simp [GaussInt.toComplex_eq]
      | succ k' =>
        -- Subcase `k + 1 = k' + 2 ≥ 2`: `2^{k'+2} ≡ 0 (mod 4)`!
        set needS : Bool := (g1 0).isRealMod2 == (g1 1).isRealMod2
        let sOp : List SynthOp := if needS then [.S1] else []
        let g2 : Fin 4 → GaussInt := fun j =>
          match j with
          | 0 => g1 0
          | 1 => if needS then (g1 1).mulI else g1 1
          | 2 => g1 2
          | 3 => if needS then (g1 3).mulI else g1 3
        have hs_eval :
            Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) sOp)
              (gaussianState g1 (k' + 2)) = gaussianState g2 (k' + 2) := by
          dsimp only [sOp, g2]
          cases hns : needS <;> ext y <;>
            simp only [Bool.false_eq_true, ↓reduceIte, synthOpsToCircuit_eq,
              List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
              Circuit.eval_nil, eval_synthOp_2q] <;>
            (rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;>
              simp [gaussianState_apply, bitsToFin4, hy0, hy1, GaussInt.toComplex_mulI] <;> ring)
        have hnorm2 : ∑ j : Fin 4, (g2 j).normSq = 2 ^ (k' + 2) := by
          rw [Fin.sum_univ_four] at hnorm1 ⊢
          have hn0 : (g2 0).normSq = (g1 0).normSq := rfl
          have hn2 : (g2 2).normSq = (g1 2).normSq := rfl
          have hn1 : (g2 1).normSq = (g1 1).normSq := by
            simp only [g2]; split_ifs <;> simp [GaussInt.normSq_mulI]
          have hn3 : (g2 3).normSq = (g1 3).normSq := by
            simp only [g2]; split_ifs <;> simp [GaussInt.normSq_mulI]
          rw [hn0, hn1, hn2, hn3]
          exact hnorm1
        have ho0' : (g2 0).isOdd = true := ho0
        have ho1' : (g2 1).isOdd = true := by
          have ho1z : ((g1 1).1 + (g1 1).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using ho1
          simp only [g2]; split_ifs
          · rw [GaussInt.isOdd_eq, GaussInt.mulI_eq]; simp only [bne_iff_ne, ne_eq]; omega
          · exact ho1
        have he2' : (g2 2).isOdd = false := he2
        have he3' : (g2 3).isOdd = false := by
          have he3z : ((g1 3).1 + (g1 3).2) % 2 = 0 := by simpa [GaussInt.isOdd_eq] using he3
          simp only [g2]; split_ifs
          · rw [GaussInt.isOdd_eq, GaussInt.mulI_eq]; simp only [bne_eq_false_iff_eq]; omega
          · exact he3
        have hne01 : (g2 0).isRealMod2 ≠ (g2 1).isRealMod2 := by
          have ho0z : ((g1 0).1 + (g1 0).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using ho0
          have ho1z : ((g1 1).1 + (g1 1).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using ho1
          dsimp only [g2]
          cases hns : needS
          · have hneq : (g1 0).isRealMod2 ≠ (g1 1).isRealMod2 := by
              simpa [needS, beq_eq_false_iff_ne] using hns
            simpa using hneq
          · have heq : (g1 0).isRealMod2 = (g1 1).isRealMod2 := by
              simpa [needS, beq_iff_eq] using hns
            simp only [↓reduceIte, GaussInt.isRealMod2_eq, GaussInt.mulI_eq] at heq ⊢
            intro h
            have h1 : ((g1 0).1 % 2 != 0) = ((g1 1).1 % 2 != 0) := heq
            have h2 : ((g1 0).1 % 2 != 0) = ((-(g1 1).2) % 2 != 0) := h
            have ha : (g1 0).1 % 2 = 0 ∨ (g1 0).1 % 2 = 1 := by omega
            have hb : (g1 1).1 % 2 = 0 ∨ (g1 1).1 % 2 = 1 := by omega
            have hc : (-(g1 1).2) % 2 = 0 ∨ (-(g1 1).2) % 2 = 1 := by omega
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
              simp [ha, hb, hc] at h1 h2 <;> omega
        have hsum23 : ((g2 2).normSq + (g2 3).normSq) % 4 = 2 := by
          have hm4 : (∑ j : Fin 4, (g2 j).normSq) % 4 = 0 := by
            rw [hnorm2, pow_succ, pow_succ]; omega
          rw [Fin.sum_univ_four] at hm4
          have h04 := GaussInt.normSq_mod_four_of_odd ho0'
          have h14 := GaussInt.normSq_mod_four_of_odd ho1'
          omega
        -- Apply `H1`: all 4 sums/diffs are even (divisible by `1 + i`), giving `ω • gaussianState
        -- g3 (k' + 2)` with ALL FOUR entries of `g3` ODD!
        have ho0z' : ((g2 0).1 + (g2 0).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using ho0'
        have ho1z' : ((g2 1).1 + (g2 1).2) % 2 ≠ 0 := by simpa [GaussInt.isOdd_eq] using ho1'
        have he2z' : ((g2 2).1 + (g2 2).2) % 2 = 0 := by simpa [GaussInt.isOdd_eq] using he2'
        have he3z' : ((g2 3).1 + (g2 3).2) % 2 = 0 := by simpa [GaussInt.isOdd_eq] using he3'
        have hev01_p : GaussInt.isOdd ((g2 0).1 + (g2 1).1, (g2 0).2 + (g2 1).2) = false := by
          rw [GaussInt.isOdd_eq]; simp only [bne_eq_false_iff_eq]; omega
        have hev01_m : GaussInt.isOdd ((g2 0).1 - (g2 1).1, (g2 0).2 - (g2 1).2) = false := by
          rw [GaussInt.isOdd_eq]; simp only [bne_eq_false_iff_eq]; omega
        have hev23_p : GaussInt.isOdd ((g2 2).1 + (g2 3).1, (g2 2).2 + (g2 3).2) = false := by
          rw [GaussInt.isOdd_eq]; simp only [bne_eq_false_iff_eq]; omega
        have hev23_m : GaussInt.isOdd ((g2 2).1 - (g2 3).1, (g2 2).2 - (g2 3).2) = false := by
          rw [GaussInt.isOdd_eq]; simp only [bne_eq_false_iff_eq]; omega
        let g3 : Fin 4 → GaussInt := fun j =>
          match j with
          | 0 => GaussInt.divOneAddI ((g2 0).1 + (g2 1).1, (g2 0).2 + (g2 1).2)
          | 1 => GaussInt.divOneAddI ((g2 0).1 - (g2 1).1, (g2 0).2 - (g2 1).2)
          | 2 => GaussInt.divOneAddI ((g2 2).1 + (g2 3).1, (g2 2).2 + (g2 3).2)
          | 3 => GaussInt.divOneAddI ((g2 2).1 - (g2 3).1, (g2 2).2 - (g2 3).2)
        have hH1_eval :
            Circuit.eval ((SynthOp.H1).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide))
              (gaussianState g2 (k' + 2)) =
              Complex.exp (Complex.I * (π / 4)) • gaussianState g3 (k' + 2) := by
          ext y
          rw [eval_synthOp_2q]
          simp only [gaussianState_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, g3]
          have hne01' : (0 : Fin 2) ≠ 1 := by decide
          rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _
          · simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01',
              hy0, hy1, ↓reduceIte, Bool.false_eq_true, one_mul]
            have hdiv := GaussInt.toComplex_divOneAddI hev01_p
            have hadd : GaussInt.toComplex ((g2 0).1 + (g2 1).1, (g2 0).2 + (g2 1).2) =
                (g2 0).toComplex + (g2 1).toComplex := by simp [GaussInt.toComplex_eq]; ring
            rw [← mul_add, ← hadd, hdiv, ← one_add_I_div_sqrt2]; ring
          · simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01',
              hy0, hy1, ↓reduceIte, neg_mul, one_mul]
            have hdiv := GaussInt.toComplex_divOneAddI hev01_m
            have hsub : GaussInt.toComplex ((g2 0).1 - (g2 1).1, (g2 0).2 - (g2 1).2) =
                (g2 0).toComplex - (g2 1).toComplex := by simp [GaussInt.toComplex_eq]; ring
            rw [← sub_eq_add_neg, ← mul_sub, ← hsub, hdiv, ← one_add_I_div_sqrt2]; ring
          · simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01',
              hy0, hy1, ↓reduceIte, Bool.false_eq_true, one_mul]
            have hdiv := GaussInt.toComplex_divOneAddI hev23_p
            have hadd : GaussInt.toComplex ((g2 2).1 + (g2 3).1, (g2 2).2 + (g2 3).2) =
                (g2 2).toComplex + (g2 3).toComplex := by simp [GaussInt.toComplex_eq]; ring
            rw [← mul_add, ← hadd, hdiv, ← one_add_I_div_sqrt2]; ring
          · simp only [bitsToFin4, Function.update_self, Function.update_of_ne hne01',
              hy0, hy1, ↓reduceIte, neg_mul, one_mul]
            have hdiv := GaussInt.toComplex_divOneAddI hev23_m
            have hsub : GaussInt.toComplex ((g2 2).1 - (g2 3).1, (g2 2).2 - (g2 3).2) =
                (g2 2).toComplex - (g2 3).toComplex := by simp [GaussInt.toComplex_eq]; ring
            rw [← sub_eq_add_neg, ← mul_sub, ← hsub, hdiv, ← one_add_I_div_sqrt2]; ring
        have hnorm3 : ∑ j : Fin 4, (g3 j).normSq = 2 ^ (k' + 2) := by
          rw [Fin.sum_univ_four] at hnorm2 ⊢
          have h0 := GaussInt.normSq_divOneAddI hev01_p
          have h1 := GaussInt.normSq_divOneAddI hev01_m
          have h2 := GaussInt.normSq_divOneAddI hev23_p
          have h3 := GaussInt.normSq_divOneAddI hev23_m
          have hpar (u v : GaussInt) :
              ((GaussInt.normSq (u.1 + v.1, u.2 + v.2) +
                GaussInt.normSq (u.1 - v.1, u.2 - v.2) : ℕ) : ℤ) =
              2 * ((u.normSq : ℤ) + (v.normSq : ℤ)) := by
            rw [Nat.cast_add, GaussInt.normSq_cast, GaussInt.normSq_cast, GaussInt.normSq_cast,
              GaussInt.normSq_cast]; ring
          have hp01 := hpar (g2 0) (g2 1)
          have hp23 := hpar (g2 2) (g2 3)
          simp only [g3]; omega
        have hall_odd : ∀ j : Fin 4, (g3 j).isOdd = true := by
          have h01 := GaussInt.isOdd_divOneAddI_of_add_sub ho0' ho1' hne01
          have h23 := GaussInt.isOdd_divOneAddI_of_even_pair he2' he3' hsum23
          intro j; fin_cases j
          · exact h01.1
          · exact h01.2
          · exact h23.1
          · exact h23.2
        rcases reduce_four_odd (by omega : 1 ≤ k' + 2) g3 hnorm3 hall_odd with
          ⟨ops4, g4, hops4, hnorm4, heval4⟩
        rcases ih g4 (by simpa using hnorm4) with ⟨rest, r, hrest, hrest_eval⟩
        have hslen : sOp.length ≤ 1 := by dsimp only [sOp]; cases needS <;> decide
        refine ⟨p ++ sOp ++ [.H1] ++ ops4 ++ rest,
          ⟨(r.val + 1) % 8, Nat.mod_lt _ (by omega)⟩, by simp; omega, ?_⟩
        rw [show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
          (p ++ sOp ++ [.H1] ++ ops4 ++ rest) =
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) p ++
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) sOp ++
          (SynthOp.H1).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ++
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops4 ++
          synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) rest by
            simp [synthOpsToCircuit_append, synthOpsToCircuit_cons, List.append_assoc]]
        rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
          eval_permList p hpcl g (k' + 2), ← hg1, hs_eval, hH1_eval, map_smul, heval4, map_smul,
          show k' + 2 - 1 = k' + 1 by omega, hrest_eval, smul_smul, ← pow_succ', homega_mod]
    · -- Case 4: all 4 entries are odd
      have hall_odd : ∀ j : Fin 4, (g j).isOdd = true := by
        have h0 : (g 0).isOdd = true := by
          by_contra h
          have hf : (g 0).isOdd = false := Bool.eq_false_iff.mpr h
          dsimp only [cnt] at hcnt4; rw [hf] at hcnt4; split_ifs at hcnt4 <;> omega
        have h1 : (g 1).isOdd = true := by
          by_contra h
          have hf : (g 1).isOdd = false := Bool.eq_false_iff.mpr h
          dsimp only [cnt] at hcnt4; rw [hf] at hcnt4; split_ifs at hcnt4 <;> omega
        have h2 : (g 2).isOdd = true := by
          by_contra h
          have hf : (g 2).isOdd = false := Bool.eq_false_iff.mpr h
          dsimp only [cnt] at hcnt4; rw [hf] at hcnt4; split_ifs at hcnt4 <;> omega
        have h3 : (g 3).isOdd = true := by
          by_contra h
          have hf : (g 3).isOdd = false := Bool.eq_false_iff.mpr h
          dsimp only [cnt] at hcnt4; rw [hf] at hcnt4; split_ifs at hcnt4 <;> omega
        intro j; fin_cases j <;> assumption
      rcases reduce_four_odd (by omega : 1 ≤ k + 1) g hnorm hall_odd with
        ⟨ops4, g', hops4, hnorm', heval4⟩
      rcases ih g' (by simpa using hnorm') with ⟨rest, r, hrest, hrest_eval⟩
      refine ⟨ops4 ++ rest, r, by simp; omega, ?_⟩
      rw [show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (ops4 ++ rest) =
        synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops4 ++
        synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) rest by
          simp [synthOpsToCircuit_append]]
      rw [Circuit.eval_append, heval4, show k + 1 - 1 = k by omega, hrest_eval]

/-- **Exact 2-Qubit Gaussian State Preparation Theorem**:
For every `k : ℕ` and `g : Fin 4 → GaussInt` with `∑ j, (g j).normSq = 2^k`, there is a list
`ops : List SynthOp` of length `≤ 70 * k + 56` preparing `gaussianState g k` from `|00⟩` with
exact global phase `1`! -/
theorem exists_synthOps_prepare_gaussianState (k : ℕ) (g : Fin 4 → GaussInt)
    (hnorm : ∑ j : Fin 4, (g j).normSq = 2 ^ k) :
    ∃ ops : List SynthOp, ops.length ≤ 70 * k + 56 ∧
      Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
        (ket (fun _ => false)) = gaussianState g k := by
  rcases exists_synthOps_reduce_phase k g hnorm with ⟨red, r, hred, hred_eval⟩
  let ops : List SynthOp := List.replicate r.val .Omega ++ synthOpsAdjoint red
  have hlen : ops.length ≤ 70 * k + 56 := by
    have h1 := synthOpsAdjoint_length_le red
    have hr := r.isLt
    simp only [ops, List.length_append, List.length_replicate]
    omega
  refine ⟨ops, hlen, ?_⟩
  have hrep (m : ℕ) (ψ : Qubits 2) :
      Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
        (List.replicate m .Omega)) ψ =
        (Complex.exp (Complex.I * (π / 4))) ^ m • ψ := by
    induction m generalizing ψ with
    | zero => simp [synthOpsToCircuit_nil]
    | succ m ihm =>
      rw [List.replicate_succ, show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
        (.Omega :: List.replicate m .Omega) =
        (SynthOp.Omega).toCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ++
        synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (List.replicate m .Omega) from rfl,
        Circuit.eval_append, ihm]
      simp only [SynthOp.toCircuit_Omega, circuitOmega_eval, smul_smul, pow_succ]
  rw [show synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops =
    synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (List.replicate r.val .Omega) ++
    synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) (synthOpsAdjoint red) by
      simp [ops, synthOpsToCircuit_append]]
  rw [Circuit.eval_append, hrep, ← hred_eval, synthOpsAdjoint_eval_cancel]

/-! ### Lagrange Four-Squares Dyadic Approximation of Any Single-Qubit State -/

/-- Truncation of a real number toward zero: `|truncTowardZero r| ≤ |r|` and
`|r - truncTowardZero r| < 1`. -/
noncomputable def truncTowardZero (r : ℝ) : ℤ :=
  if 0 ≤ r then ⌊r⌋ else ⌈r⌉

theorem abs_truncTowardZero_le (r : ℝ) : |(truncTowardZero r : ℝ)| ≤ |r| := by
  unfold truncTowardZero
  split_ifs with hr
  · have h1 : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hr
    have h2 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    rw [abs_of_nonneg h1, abs_of_nonneg hr]; exact h2
  · push Not at hr
    have h1 : (⌈r⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast le_of_lt hr)
    have h2 : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
    rw [abs_of_nonpos h1, abs_of_neg hr]; linarith

theorem abs_sub_truncTowardZero_le_one (r : ℝ) : |r - (truncTowardZero r : ℝ)| ≤ 1 := by
  unfold truncTowardZero
  split_ifs with hr
  · have h1 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    have h2 : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
    have h2 : (⌈r⌉ : ℝ) < r + 1 := Int.ceil_lt_add_one r
    rw [abs_of_nonpos (by linarith)]; linarith

/-- **Unconditional `O(log(1/δ))` Single-Qubit State Synthesis over `{H, S, T, CNOT}`**:
Given any target single-qubit state `α|0⟩ + β|1⟩` (`|α|² + |β|² = 1`) and precision parameter
`m : ℕ`, there exists a `SynthOp` list `ops` of length `≤ 140 * m + 56` (hence `{H, S, T, CNOT}`
circuit of length `≤ 1400 * m + 560`) preparing a 2-qubit state `ψ = eval ops |00⟩` such that:
1. `‖ψ - (|0⟩_anc ⊗ (α|0⟩ + β|1⟩))‖² ≤ 12 / 2^m`, and
2. `‖ψ.ofLp (false, false) - α‖ ≤ √2 / 2^m`, `‖ψ.ofLp (false, true) - β‖ ≤ √2 / 2^m`. -/
theorem exists_synthOps_approx_qubitState (α β : ℂ)
    (hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (m : ℕ) :
    ∃ ops : List SynthOp, ops.length ≤ 140 * m + 56 ∧
      let ψ := Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
        (ket (fun _ => false))
      ‖ψ.ofLp (fun _ => false) - α‖ ^ 2 ≤ 2 / ((2 : ℝ) ^ m) ^ 2 ∧
      ‖ψ.ofLp (fun i => if i = 0 then false else true) - β‖ ^ 2 ≤ 2 / ((2 : ℝ) ^ m) ^ 2 ∧
      ‖ψ - (α • ket (fun _ => false) +
            β • ket (fun i => if i = 0 then false else true))‖ ^ 2 ≤ 12 / (2 : ℝ) ^ m := by
  set S : ℝ := (2 : ℝ) ^ m with hS_def
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  set a1 : ℤ := truncTowardZero (S * α.re) with ha1_def
  set a2 : ℤ := truncTowardZero (S * α.im) with ha2_def
  set b1 : ℤ := truncTowardZero (S * β.re) with hb1_def
  set b2 : ℤ := truncTowardZero (S * β.im) with hb2_def
  have hsq_le (r : ℝ) : ((truncTowardZero r : ℝ)) ^ 2 ≤ r ^ 2 := by
    have h := abs_truncTowardZero_le r
    nlinarith [sq_abs (truncTowardZero r : ℝ), sq_abs r,
      abs_nonneg (truncTowardZero r : ℝ), abs_nonneg r]
  have hnorm_sum : α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 = 1 := by
    have h1 : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith
  have hsum_le_R : (a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2 ≤ S ^ 2 := by
    calc (a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2
        ≤ (S * α.re) ^ 2 + (S * α.im) ^ 2 + (S * β.re) ^ 2 + (S * β.im) ^ 2 := by
          linarith [hsq_le (S * α.re), hsq_le (S * α.im), hsq_le (S * β.re), hsq_le (S * β.im)]
      _ = S ^ 2 * (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) := by ring
      _ = S ^ 2 := by rw [hnorm_sum, mul_one]
  have hnatAbs_sq (z : ℤ) : ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hpow2m : ((2 ^ (2 * m) : ℕ) : ℝ) = S ^ 2 := by
    rw [hS_def, Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 m, pow_mul]
  have hsum_le_nat : a1.natAbs ^ 2 + a2.natAbs ^ 2 + b1.natAbs ^ 2 + b2.natAbs ^ 2 ≤
    2 ^ (2 * m) := by
    have hcast : ((a1.natAbs ^ 2 + a2.natAbs ^ 2 + b1.natAbs ^ 2 + b2.natAbs ^ 2 : ℕ) : ℝ) ≤
        ((2 ^ (2 * m) : ℕ) : ℝ) := by
      rw [hpow2m]
      push_cast
      rw [hnatAbs_sq, hnatAbs_sq, hnatAbs_sq, hnatAbs_sq]
      exact hsum_le_R
    exact_mod_cast hcast
  set R : ℕ := 2 ^ (2 * m) - (a1.natAbs ^ 2 + a2.natAbs ^ 2 + b1.natAbs ^ 2 + b2.natAbs ^ 2)
    with hR_def
  rcases Nat.sum_four_squares R with ⟨x1, x2, x3, x4, hx4⟩
  let g : Fin 4 → GaussInt := fun j =>
    match j with
    | 0 => (a1, a2)
    | 1 => (b1, b2)
    | 2 => ((x1 : ℤ), (x2 : ℤ))
    | 3 => ((x3 : ℤ), (x4 : ℤ))
  have hgnorm : ∑ j : Fin 4, (g j).normSq = 2 ^ (2 * m) := by
    rw [Fin.sum_univ_four]
    simp only [g, GaussInt.normSq_eq, Int.natAbs_natCast]
    have hx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = R := by linarith
    omega
  rcases exists_synthOps_prepare_gaussianState (2 * m) g hgnorm with ⟨ops, hops_len, hops_eval⟩
  refine ⟨ops, by omega, ?_⟩
  dsimp only
  rw [hops_eval]
  have hpow_sqrt : ((Real.sqrt 2)⁻¹ : ℂ) ^ (2 * m) = (S⁻¹ : ℂ) := by
    rw [pow_mul]
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [h2, inv_pow, hS_def]; simp
  have herr_re (r : ℝ) : (r - (truncTowardZero r : ℝ)) ^ 2 ≤ 1 := by
    have h := abs_sub_truncTowardZero_le_one r
    nlinarith [sq_abs (r - (truncTowardZero r : ℝ)), abs_nonneg (r - (truncTowardZero r : ℝ))]
  have ha_err : ‖(gaussianState g (2 * m)).ofLp (fun _ => false) - α‖ ^ 2 ≤ 2 / S ^ 2 := by
    simp only [gaussianState_apply, bitsToFin4, g, hpow_sqrt, GaussInt.toComplex_eq]
    have hsub : (S⁻¹ : ℂ) * ((a1 : ℂ) + (a2 : ℂ) * Complex.I) - α =
        ((S⁻¹ * (a1 : ℝ) - α.re : ℝ) : ℂ) + ((S⁻¹ * (a2 : ℝ) - α.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : (S⁻¹ * (a1 : ℝ) - α.re) ^ 2 = (S * α.re - (a1 : ℝ)) ^ 2 / S ^ 2 := by
      field_simp; ring
    have h2 : (S⁻¹ * (a2 : ℝ) - α.im) ^ 2 = (S * α.im - (a2 : ℝ)) ^ 2 / S ^ 2 := by
      field_simp; ring
    have hsq1 : (S * α.re - (a1 : ℝ)) ^ 2 ≤ 1 := herr_re (S * α.re)
    have hsq2 : (S * α.im - (a2 : ℝ)) ^ 2 ≤ 1 := herr_re (S * α.im)
    rw [← sq, ← sq, h1, h2, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hb_err : ‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then false else true) - β‖ ^ 2 ≤
      2 / S ^ 2 := by
    simp only [gaussianState_apply, bitsToFin4, g, hpow_sqrt,
      GaussInt.toComplex_eq, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    have hsub : (S⁻¹ : ℂ) * ((b1 : ℂ) + (b2 : ℂ) * Complex.I) - β =
        ((S⁻¹ * (b1 : ℝ) - β.re : ℝ) : ℂ) + ((S⁻¹ * (b2 : ℝ) - β.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : (S⁻¹ * (b1 : ℝ) - β.re) ^ 2 = (S * β.re - (b1 : ℝ)) ^ 2 / S ^ 2 := by
      field_simp; ring
    have h2 : (S⁻¹ * (b2 : ℝ) - β.im) ^ 2 = (S * β.im - (b2 : ℝ)) ^ 2 / S ^ 2 := by
      field_simp; ring
    have hsq1 : (S * β.re - (b1 : ℝ)) ^ 2 ≤ 1 := herr_re (S * β.re)
    have hsq2 : (S * β.im - (b2 : ℝ)) ^ 2 ≤ 1 := herr_re (S * β.im)
    rw [← sq, ← sq, h1, h2, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Bound `R ≤ 8 * S`
  have hdiff_le (r : ℝ) (hr : |r| ≤ S) : r ^ 2 - (truncTowardZero r : ℝ) ^ 2 ≤ 2 * S := by
    have h1 := abs_truncTowardZero_le r
    have h2 := abs_sub_truncTowardZero_le_one r
    have habs : |r| - |(truncTowardZero r : ℝ)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub r (truncTowardZero r : ℝ); linarith
    have hnonneg : 0 ≤ |r| + |(truncTowardZero r : ℝ)| := by positivity
    calc r ^ 2 - (truncTowardZero r : ℝ) ^ 2
        = |r| ^ 2 - |(truncTowardZero r : ℝ)| ^ 2 := by rw [sq_abs, sq_abs]
      _ = (|r| - |(truncTowardZero r : ℝ)|) * (|r| + |(truncTowardZero r : ℝ)|) := by ring
      _ ≤ 1 * (2 * S) := by nlinarith
      _ = 2 * S := one_mul _
  have hR_le : (R : ℝ) ≤ 8 * S := by
    have hRcast : (R : ℝ) =
      S ^ 2 - ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) := by
      rw [hR_def, Nat.cast_sub hsum_le_nat, hpow2m]
      push_cast; rw [hnatAbs_sq, hnatAbs_sq, hnatAbs_sq, hnatAbs_sq]
    have hαre : |α.re| ≤ 1 := by
      have hsq : |α.re| ^ 2 ≤ 1 := by
        rw [sq_abs]; linarith [sq_nonneg α.im, sq_nonneg β.re, sq_nonneg β.im]
      nlinarith [abs_nonneg α.re]
    have hαim : |α.im| ≤ 1 := by
      have hsq : |α.im| ^ 2 ≤ 1 := by
        rw [sq_abs]; linarith [sq_nonneg α.re, sq_nonneg β.re, sq_nonneg β.im]
      nlinarith [abs_nonneg α.im]
    have hβre : |β.re| ≤ 1 := by
      have hsq : |β.re| ^ 2 ≤ 1 := by
        rw [sq_abs]; linarith [sq_nonneg α.re, sq_nonneg α.im, sq_nonneg β.im]
      nlinarith [abs_nonneg β.re]
    have hβim : |β.im| ≤ 1 := by
      have hsq : |β.im| ^ 2 ≤ 1 := by
        rw [sq_abs]; linarith [sq_nonneg α.re, sq_nonneg α.im, sq_nonneg β.re]
      nlinarith [abs_nonneg β.im]
    have hS1 : |S * α.re| ≤ S := by
      rw [abs_mul, abs_of_pos hS_pos]; exact mul_le_of_le_one_right (le_of_lt hS_pos) hαre
    have hS2 : |S * α.im| ≤ S := by
      rw [abs_mul, abs_of_pos hS_pos]; exact mul_le_of_le_one_right (le_of_lt hS_pos) hαim
    have hS3 : |S * β.re| ≤ S := by
      rw [abs_mul, abs_of_pos hS_pos]; exact mul_le_of_le_one_right (le_of_lt hS_pos) hβre
    have hS4 : |S * β.im| ≤ S := by
      rw [abs_mul, abs_of_pos hS_pos]; exact mul_le_of_le_one_right (le_of_lt hS_pos) hβim
    have hSsq : S ^ 2 = (S * α.re) ^ 2 + (S * α.im) ^ 2 + (S * β.re) ^ 2 + (S * β.im) ^ 2 := by
      calc S ^ 2 = S ^ 2 * (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) := by rw [hnorm_sum, mul_one]
        _ = _ := by ring
    rw [hRcast, hSsq, ha1_def, ha2_def, hb1_def, hb2_def]
    linarith [hdiff_le (S * α.re) hS1, hdiff_le (S * α.im) hS2,
      hdiff_le (S * β.re) hS3, hdiff_le (S * β.im) hS4]
  refine ⟨ha_err, hb_err, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  rw [← Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, eqv, Equiv.coe_fn_symm_mk]
  have hf0 : (fun i : Fin 2 => if i = 0 then false else false) = fun _ => false := by
    funext i; fin_cases i <;> rfl
  have hne20 : (fun i : Fin 2 => if i = 0 then true else false) ≠ fun _ => false := by
    intro h; have := congrFun h 0; simp at this
  have hne21 : (fun i : Fin 2 => if i = 0 then true else false) ≠
      fun i : Fin 2 => if i = 0 then false else true := by
    intro h; have := congrFun h 0; simp at this
  have hne30 : (fun i : Fin 2 => if i = 0 then true else true) ≠ fun _ => false := by
    intro h; have := congrFun h 0; simp at this
  have hne31 : (fun i : Fin 2 => if i = 0 then true else true) ≠
      fun i : Fin 2 => if i = 0 then false else true := by
    intro h; have := congrFun h 0; simp at this
  have hne01 : (fun _ : Fin 2 => false) ≠ fun i : Fin 2 => if i = 0 then false else true := by
    intro h; have := congrFun h 1; simp at this
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply, hf0, ↓reduceIte, hne01, hne01.symm, hne20, hne21,
    hne30, hne31, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  have h23 : ‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then true else true)‖ ^ 2 +
      ‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then true else false)‖ ^ 2 =
      (R : ℝ) / S ^ 2 := by
    simp only [gaussianState_apply, bitsToFin4, g, hpow_sqrt,
      GaussInt.toComplex_eq, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, norm_mul, mul_pow,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
    have hn (u v : ℕ) : ‖((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    simp only [Int.cast_natCast, hn]
    have hxR : ((x1 : ℝ) ^ 2 + (x2 : ℝ) ^ 2) + ((x3 : ℝ) ^ 2 + (x4 : ℝ) ^ 2) = (R : ℝ) := by
      exact_mod_cast (by omega : x1 ^ 2 + x2 ^ 2 + (x3 ^ 2 + x4 ^ 2) = R)
    calc (S⁻¹) ^ 2 * ((x3 : ℝ) ^ 2 + (x4 : ℝ) ^ 2) + (S⁻¹) ^ 2 * ((x1 : ℝ) ^ 2 + (x2 : ℝ) ^ 2)
        = (S⁻¹) ^ 2 * (((x1 : ℝ) ^ 2 + (x2 : ℝ) ^ 2) + ((x3 : ℝ) ^ 2 + (x4 : ℝ) ^ 2)) := by ring
      _ = (S⁻¹) ^ 2 * (R : ℝ) := by rw [hxR]
      _ = (R : ℝ) / S ^ 2 := by rw [inv_pow, div_eq_inv_mul]
  have hS_ge1 : (1 : ℝ) ≤ S := by
    rw [hS_def]
    have : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    exact_mod_cast this
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
  have hS_le_S2 : S ≤ S ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right hS_pos.le hS_ge1
  have h4div : 4 / S ^ 2 ≤ 4 / S := by
    rw [div_le_div_iff₀ hS2_pos hS_pos]
    exact mul_le_mul_of_nonneg_left hS_le_S2 (by norm_num)
  have hRdiv : (R : ℝ) / S ^ 2 ≤ 8 / S := by
    rw [div_le_div_iff₀ hS2_pos hS_pos]
    calc (R : ℝ) * S ≤ (8 * S) * S := mul_le_mul_of_nonneg_right hR_le hS_pos.le
      _ = 8 * S ^ 2 := by ring
  calc (‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then true else true)‖ ^ 2 +
        ‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then true else false)‖ ^ 2) +
       (‖(gaussianState g (2 * m)).ofLp (fun i => if i = 0 then false else true) - β‖ ^ 2 +
        ‖(gaussianState g (2 * m)).ofLp (fun _ => false) - α‖ ^ 2)
      ≤ (R : ℝ) / S ^ 2 + (2 / S ^ 2 + 2 / S ^ 2) := by
        rw [h23]; exact add_le_add le_rfl (add_le_add hb_err ha_err)
    _ = (R : ℝ) / S ^ 2 + 4 / S ^ 2 := by ring
    _ ≤ 8 / S + 4 / S := add_le_add hRdiv h4div
    _ = 12 / S := by ring

end Papers.arxiv_2303_02131

