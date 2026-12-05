module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Witnesses (`arXiv:2308.07014`)

This module constructs the explicit 2-qubit 1-doped entangled non-stabilizer state
$|\psi_{\mathrm{Bell},T}\rangle = T_0\,\mathrm{CNOT}_{0,1}\,H_0 |00\rangle =
\frac{1}{\sqrt{2}}|00\rangle + \frac{1 + i}{2}|11\rangle$ (`bellTState`), proves
`stabilizerDim bellTState = 1` (strictly between `0` and `n = 2`), and instantiates the main
results of `arXiv:2308.07014` (`theorem_final_learn`, `theorem_learn_cs`, `lemma_tomography`,
`lemma_doped`, `lemma_decoding`, and `lemma_dn`) unconditionally on this concrete witness.

## Main definitions

* `Papers.arxiv_2308_07014.tGateMat`: single-qubit non-Clifford $T$ gate.
* `Papers.arxiv_2308_07014.bellTCircuit`, `bellTState`: explicit 2-qubit 1-doped entangled
  non-stabilizer circuit and state.

## Main results

* `Papers.arxiv_2308_07014.stabilizerDim_bellTState_eq_one`: proves
  `stabilizerDim bellTState = 1`.
* `Papers.arxiv_2308_07014.witness_theorem_final_learn`: unconditional witness for **Theorem 10**
  and **Lemma 3**.
* `Papers.arxiv_2308_07014.witness_learn_cs_and_tomography`: unconditional witness for
  **Theorem 8** and **Lemma 9**.
* `Papers.arxiv_2308_07014.witness_decoding_and_dn`: unconditional witness for **Lemma 1** and
  **Lemma 7**.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace

public section

/-- Single-qubit non-Clifford $T$-gate matrix $\mathrm{diag}(1, e^{i\pi/4}) =
\mathrm{diag}(1, (1 + i)/\sqrt{2})$. -/
noncomputable def tGateMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun b ↦ if b = 0 then 1 else ((Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I)

/-- `tGateMat` is unitary. -/
theorem tGateMat_mem_unitaryGroup : tGateMat ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  have hsum_z2 : ∀ f : ZMod 2 → ℂ, (∑ j : ZMod 2, f j) = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [Matrix.mul_apply, hsum_z2, Matrix.one_apply]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by revert x; decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
  · simp [tGateMat]
  · simp [tGateMat]
  · simp [tGateMat]
  · simp only [tGateMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, h1ne0, ↓reduceIte, star_zero, mul_zero, zero_add, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
    field_simp [hsqrt2_ne]
    rw [hsqrt2]
    ring_nf
    simp only [Complex.I_sq]
    norm_num

/-- Explicit 2-qubit 1-doped circuit: $H_0$, then $\mathrm{CNOT}_{0,1}$, then $T_0$. -/
noncomputable def bellTCircuit : DopedCircuit 2 :=
  [ .clifford (.hadamard 0),
    .clifford (.cnot 0 1 (by decide)),
    .singleQubit 0 ⟨tGateMat, tGateMat_mem_unitaryGroup⟩ ]

/-- Explicit 2-qubit 1-doped entangled non-stabilizer witness state
$|\psi_{\mathrm{Bell},T}\rangle = T_0\,\mathrm{CNOT}_{0,1}\,H_0 |00\rangle =
\frac{1}{\sqrt{2}}|00\rangle + \frac{1 + i}{2}|11\rangle$. -/
noncomputable def bellTState : QubitHilbert (Fin 2) :=
  DopedCircuit.eval bellTCircuit (Cslib.Quantum.ket (0 : Fin 2 → ZMod 2))

/-- `bellTState` is a unit vector. -/
theorem norm_bellTState : ‖bellTState‖ = 1 := by
  simp [bellTState, Cslib.Quantum.norm_ket]

/-- `bellTState` is a 1-doped stabilizer state (`IsTDopedStabilizerState 2 1 bellTState`). -/
theorem isTDoped_bellTState : IsTDopedStabilizerState 2 1 bellTState :=
  isTDopedStabilizerState_iff.mpr
    ⟨bellTCircuit, (0 : Fin 2 → ZMod 2), by
      simp [bellTCircuit, DopedCircuit.nonCliffordCount_cons_clifford,
        DopedCircuit.nonCliffordCount_cons_singleQubit, DopedCircuit.nonCliffordCount_nil], rfl⟩

/-- Exact amplitude formula for `bellTState`. -/
theorem bellTState_apply (x : Fin 2 → ZMod 2) :
    bellTState.ofLp x =
      if x = 0 then (Real.sqrt 2 : ℂ)⁻¹
      else if x = fun _ ↦ 1 then (2 : ℂ)⁻¹ * (1 + Complex.I)
      else 0 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by revert a; decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsum_z2 : ∀ f : ZMod 2 → ℂ, (∑ a : ZMod 2, f a) = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hsum2 : ∀ f : (Fin 2 → ZMod 2) → ℂ,
      (∑ y : Fin 2 → ZMod 2, f y) =
        f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := fun f ↦ by
    let e : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦ f ![p.1, p.2]) (fun v ↦ by
      congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
    simp_rw [hsum_z2]
    ring
  have hstep1 : ∀ y : Fin 2 → ZMod 2,
      ((CliffordGate.hadamard (0 : Fin 2)).eval (Cslib.Quantum.ket (0 : Fin 2 → ZMod 2))).ofLp y =
        if y 1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := fun y ↦ by
    rw [CliffordGate.eval_apply, Matrix.mulVec, dotProduct, hsum2]
    have hket : ∀ w : Fin 2 → ZMod 2,
        (Cslib.Quantum.ket (0 : Fin 2 → ZMod 2)).ofLp w = if w = 0 then 1 else 0 := fun w ↦ by
      simp [Cslib.Quantum.ket, EuclideanSpace.single]
    simp only [hket, CliffordGate.toMatrix_hadamard_apply]
    have h00 : (![0, 0] : Fin 2 → ZMod 2) = 0 := by ext i; fin_cases i <;> rfl
    have h01 : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 := by intro h; exact h10 (congrFun h 1)
    have h10' : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by intro h; exact h10 (congrFun h 0)
    have h11 : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := by intro h; exact h10 (congrFun h 0)
    simp only [h00, h01, h10', h11, ↓reduceIte, mul_one, mul_zero, add_zero]
    have hcond : (∀ j : Fin 2, j ≠ 0 → y j = (0 : Fin 2 → ZMod 2) j) ↔ y 1 = 0 := by
      constructor
      · intro h; simpa using h 1 (by decide)
      · intro h j hj; fin_cases j
        · exact (hj rfl).elim
        · simpa using h
    split_ifs with hL hR₁ hR₂
    · simp
    · exact (hR₁ (hcond.mp hL)).elim
    · exact (hL (hcond.mpr hR₂)).elim
    · rfl
  have hstep2 : ∀ y : Fin 2 → ZMod 2,
      ((CliffordGate.cnot (0 : Fin 2) 1 (by decide)).eval
        ((CliffordGate.hadamard (0 : Fin 2)).eval
          (Cslib.Quantum.ket (0 : Fin 2 → ZMod 2)))).ofLp y =
        if y 0 = y 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := fun y ↦ by
    rw [CliffordGate.eval_apply, Matrix.mulVec, dotProduct, hsum2]
    simp only [hstep1, CliffordGate.toMatrix_cnot_apply]
    have hy01 : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    rcases hz2 (y 0) with h0 | h0 <;> rcases hz2 (y 1) with h1 | h1 <;>
      rw [hy01, h0, h1] <;> simp [h10, funext_iff, Fin.forall_fin_two]
  dsimp only [bellTState, bellTCircuit]
  simp only [DopedCircuit.eval_cons, DopedCircuit.eval_nil, DopedGate.eval_clifford]
  rw [DopedGate.eval_singleQubit_ofLp, Matrix.mulVec, dotProduct, hsum2]
  simp only [hstep2, DopedGate.placeSingleQubit_apply, tGateMat, Matrix.diagonal_apply]
  have hsqrt2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx01 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rcases hz2 (x 0) with h0 | h0 <;> rcases hz2 (x 1) with h1 | h1
  · rw [hx01, h0, h1]
    simp [h10, funext_iff, Fin.forall_fin_two]
  · rw [hx01, h0, h1]
    simp [h10, funext_iff, Fin.forall_fin_two]
  · rw [hx01, h0, h1]
    simp [h10, funext_iff, Fin.forall_fin_two]
  · rw [hx01, h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h10, ↓reduceIte,
      show (![1, 1] : Fin 2 → ZMod 2) = fun _ ↦ 1 by ext i; fin_cases i <;> rfl,
      zero_mul, mul_zero, zero_add, add_zero, Fin.forall_fin_two, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, true_and, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      forall_const]
    have hcalc : (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ =
        (2 : ℂ)⁻¹ * (1 + Complex.I) := by
      calc (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) * (Real.sqrt 2 : ℂ)⁻¹
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by ring
        _ = (2 : ℂ)⁻¹ * (1 + Complex.I) := by rw [hsqrt2]
    exact hcalc

/-- `bellTState` is genuinely a non-stabilizer entangled state: `stabilizerDim bellTState = 1`
(strictly below `n = 2`, and strictly positive so it has nontrivial stabilizer group `{I, Z₀Z₁}`).
-/
theorem stabilizerDim_bellTState_eq_one : stabilizerDim bellTState = 1 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by revert a; decide
  have h11_ne_0 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0 := by
    intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun h 0)
  have hge1 : 1 ≤ stabilizerDim bellTState := by
    rw [stabilizerDim_eq_rank_stateStabilizer bellTState norm_bellTState]
    let ZZ : PauliOp (Fin 2) := ⟨0, 0, fun _ ↦ 1⟩
    have hZZ_mem : ZZ ∈ (stateStabilizer bellTState norm_bellTState).stabilizer := by
      rw [mem_stateStabilizer_iff]
      ext x
      rw [PauliOp.toLin_def]
      change (ZZ.toMatrix *ᵥ bellTState.ofLp) x = bellTState.ofLp x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · simp only [ZZ, PauliOp.toMatrix_apply, add_zero, ↓reduceIte, ZMod.val_zero, pow_zero,
          one_mul, Fin.prod_univ_two, bellTState_apply]
        split_ifs with hx0 hx11
        · subst hx0; simp [ZMod.val_zero]
        · subst hx11; norm_num [ZMod.val_one]
        · simp
      · intro y _ hy; simp [ZZ, PauliOp.toMatrix_apply, Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hvec_mem : ZZ.symplecticVec ∈
        (stateStabilizer bellTState norm_bellTState).symplecticSubspace :=
      (stateStabilizer bellTState norm_bellTState).mem_symplecticSubspace_iff.mpr
        ⟨ZZ, hZZ_mem, rfl⟩
    have hvec_ne : ZZ.symplecticVec ≠ 0 := by
      intro h
      have h0 := congrArg Prod.snd (congrFun h 0)
      simp only [ZZ, PauliOp.symplecticVec_apply, Pi.zero_apply, Prod.snd_zero] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hne_bot : (stateStabilizer bellTState norm_bellTState).symplecticSubspace ≠ ⊥ := by
      intro hbot
      rw [hbot] at hvec_mem
      exact hvec_ne hvec_mem
    exact Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hno_x : ∀ P ∈ (stateStabilizer bellTState norm_bellTState).stabilizer, P.xVec = 0 := by
    intro P hP
    have hfix : P.toLin bellTState = bellTState :=
      (mem_stateStabilizer_iff norm_bellTState).mp hP
    by_contra hxne
    have hval0 := congrFun (congrArg WithLp.ofLp hfix) (0 : Fin 2 → ZMod 2)
    rw [PauliOp.toLin_def] at hval0
    change (P.toMatrix *ᵥ bellTState.ofLp) 0 = bellTState.ofLp 0 at hval0
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single P.xVec] at hval0
    · have hxx : P.xVec + P.xVec = 0 := by
        ext q
        rcases hz2 (P.xVec q) with h | h <;> simp only [Pi.add_apply, Pi.zero_apply, h] <;> decide
      rw [PauliOp.toMatrix_apply, hxx] at hval0
      simp only [↓reduceIte] at hval0
      have hnorm_lhs : ‖(Complex.I ^ P.phase.val *
          ∏ j : Fin 2, (-1 : ℂ) ^ (P.zVec j * P.xVec j).val) * bellTState.ofLp P.xVec‖ =
          ‖bellTState.ofLp P.xVec‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_prod]
        have hprod1 : (∏ j : Fin 2, ‖(-1 : ℂ) ^ (P.zVec j * P.xVec j).val‖) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]
        rw [hprod1, one_mul]
      have hnorm_eq : ‖bellTState.ofLp P.xVec‖ = ‖bellTState.ofLp 0‖ := by
        rw [← hnorm_lhs, hval0]
      have hnorm0 : ‖bellTState.ofLp 0‖ = (Real.sqrt 2)⁻¹ := by
        rw [bellTState_apply]; simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
      rw [bellTState_apply, hnorm0] at hnorm_eq
      simp only [hxne, ↓reduceIte] at hnorm_eq
      split_ifs at hnorm_eq with hx11
      · have hre := congrArg Complex.re hval0
        rw [bellTState_apply, bellTState_apply] at hre
        simp only [↓reduceIte, hx11, h11_ne_0, mul_one] at hre
        have hphase_cases : Complex.I ^ P.phase.val = 1 ∨ Complex.I ^ P.phase.val = Complex.I ∨
            Complex.I ^ P.phase.val = -1 ∨ Complex.I ^ P.phase.val = -Complex.I := by
          generalize P.phase = p
          have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
          rcases hp with rfl | rfl | rfl | rfl
          · left; rw [show (0 : ZMod 4).val = 0 by decide, pow_zero]
          · right; left; rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
          · right; right; left
            rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
          · right; right; right
            rw [show (3 : ZMod 4).val = 3 by decide, pow_succ, Complex.I_sq]; ring
        have hsign_cases : (∏ j : Fin 2, (-1 : ℂ) ^ (P.zVec j).val) = 1 ∨
            (∏ j : Fin 2, (-1 : ℂ) ^ (P.zVec j).val) = -1 := by
          rw [Fin.prod_univ_two]
          rcases hz2 (P.zVec 0) with h0 | h0 <;> rcases hz2 (P.zVec 1) with h1 | h1 <;>
            rw [h0, h1] <;> norm_num [ZMod.val_zero, ZMod.val_one]
        have hsqrt_re : ((Real.sqrt 2 : ℂ)⁻¹).re = (Real.sqrt 2)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.ofReal_re]
        rw [hsqrt_re] at hre
        have hneq_half : (Real.sqrt 2)⁻¹ ≠ 1 / 2 := by
          intro h
          have hsq := congrArg (· ^ 2) h
          rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq
          norm_num at hsq
        have hneq_nhalf : (Real.sqrt 2)⁻¹ ≠ -(1 / 2) := by
          have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
          linarith
        rcases hphase_cases with hp | hp | hp | hp <;>
          rcases hsign_cases with hs | hs <;>
          rw [hp, hs] at hre <;>
          norm_num [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im] at hre <;>
          first | exact hneq_half hre.symm | exact hneq_nhalf hre.symm
      · rw [norm_zero] at hnorm_eq
        have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
        linarith
    · intro y _ hy
      have hne : (0 : Fin 2 → ZMod 2) ≠ y + P.xVec := fun heq ↦ hy (by
        ext j
        have hj := congrFun heq j
        simp only [Pi.zero_apply, Pi.add_apply] at hj
        have hadd : ∀ a b : ZMod 2, 0 = a + b → a = b := fun a b ↦ by revert a b; decide
        exact hadd (y j) (P.xVec j) hj)
      simp [PauliOp.toMatrix_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hno_Z0 : ∀ P ∈ (stateStabilizer bellTState norm_bellTState).stabilizer,
      P.zVec 0 = P.zVec 1 := by
    intro P hP
    have hx0 : P.xVec = 0 := hno_x P hP
    have hfix : P.toLin bellTState = bellTState :=
      (mem_stateStabilizer_iff norm_bellTState).mp hP
    have hval0 := congrFun (congrArg WithLp.ofLp hfix) (0 : Fin 2 → ZMod 2)
    have hval1 := congrFun (congrArg WithLp.ofLp hfix) (fun _ ↦ (1 : ZMod 2))
    rw [PauliOp.toLin_def] at hval0 hval1
    change (P.toMatrix *ᵥ bellTState.ofLp) 0 = bellTState.ofLp 0 at hval0
    change (P.toMatrix *ᵥ bellTState.ofLp) (fun _ ↦ 1) = bellTState.ofLp (fun _ ↦ 1) at hval1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin 2 → ZMod 2)] at hval0
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ (1 : ZMod 2))] at hval1
      · simp only [PauliOp.toMatrix_apply, hx0, add_zero, ↓reduceIte, Pi.zero_apply, mul_zero,
          ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one, mul_one] at hval0 hval1
        have hne0 : bellTState.ofLp 0 ≠ 0 := by
          rw [bellTState_apply]
          simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        have hne1 : bellTState.ofLp (fun _ ↦ 1) ≠ 0 := by
          rw [bellTState_apply]
          simp only [h11_ne_0, ↓reduceIte]
          intro h
          have hre := congrArg Complex.re h
          norm_num [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im] at hre
        have hph1 : Complex.I ^ P.phase.val = 1 :=
          mul_right_cancel₀ hne0 (by simpa using hval0)
        rw [hph1, one_mul] at hval1
        have hprod1 : (∏ j : Fin 2, (-1 : ℂ) ^ (P.zVec j).val) = 1 :=
          mul_right_cancel₀ hne1 (by simpa using hval1)
        rw [Fin.prod_univ_two] at hprod1
        rcases hz2 (P.zVec 0) with h0 | h0 <;> rcases hz2 (P.zVec 1) with h1 | h1
        · rw [h0, h1]
        · rw [h0, h1] at hprod1; norm_num [ZMod.val_zero, ZMod.val_one] at hprod1
        · rw [h0, h1] at hprod1; norm_num [ZMod.val_zero, ZMod.val_one] at hprod1
        · rw [h0, h1]
      · intro y _ hy; simp [PauliOp.toMatrix_apply, hx0, Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; simp [PauliOp.toMatrix_apply, hx0, Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hle1 : stabilizerDim bellTState ≤ 1 := by
    rw [stabilizerDim_eq_rank_stateStabilizer bellTState norm_bellTState]
    let L : Submodule (ZMod 2) (Fin 2 → ZMod 2 × ZMod 2) :=
      Submodule.span (ZMod 2) {fun _ : Fin 2 ↦ ((0 : ZMod 2), (1 : ZMod 2))}
    have hsub : (stateStabilizer bellTState norm_bellTState).symplecticSubspace ≤ L := by
      intro v hv
      rcases (stateStabilizer bellTState norm_bellTState).mem_symplecticSubspace_iff.mp hv with
        ⟨P, hP, rfl⟩
      have hx0 : P.xVec = 0 := hno_x P hP
      have hz : P.zVec 0 = P.zVec 1 := hno_Z0 P hP
      have heq : P.symplecticVec = P.zVec 0 • fun _ : Fin 2 ↦ ((0 : ZMod 2), (1 : ZMod 2)) := by
        funext q
        simp only [PauliOp.symplecticVec_apply, Pi.smul_apply, Prod.smul_mk, smul_eq_mul,
          mul_zero, mul_one, hx0, Pi.zero_apply]
        fin_cases q
        · rfl
        · exact Prod.ext rfl hz.symm
      rw [heq]
      exact Submodule.smul_mem L (P.zVec 0) (Submodule.subset_span (Set.mem_singleton _))
    have hL_le : Module.finrank (ZMod 2) L ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    exact (Submodule.finrank_mono hsub).trans hL_le
  omega

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 10** (`theorem_final_learn`)
and **Lemma 3** (`lemma_doped`): on `n = 2`, `t = 1`, `ε = 1/2`, the genuine 1-doped entangled
non-stabilizer state `bellTState` (`stabilizerDim = 1 < 2`) satisfies every hypothesis of
`theorem_final_learn` and yields explicit finite sample, runtime, and failure-probability bounds. -/
theorem witness_theorem_final_learn :
    ‖bellTState‖ = 1 ∧
      IsTDopedStabilizerState 2 1 bellTState ∧
      stabilizerDim bellTState = 1 ∧
      ((learnTDopedAlgo 2 1 (1 / 2)).sampleCount : ℝ) ≤
        2000000 * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * 1) +
          (2 : ℝ) ^ (4 * 1) * (2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 8) ∧
      ((learnTDopedAlgo 2 1 (1 / 2)).timeCost : ℝ) ≤
        1000000000 * ((2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * 1) +
          (2 : ℝ) ^ (4 * 1) * (2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 8) ∧
      (((learnTDopedAlgo 2 1 (1 / 2)).run bellTState isTDoped_bellTState.norm_eq_one).toOuterMeasure
        {φ : QubitHilbert (Fin 2) |
          ‖φ‖ ≠ 1 ∨ (1 / 2 : ℝ) ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState bellTState)
            (Cslib.Quantum.pureState φ)}).toReal ≤
        (2 : ℝ)⁻¹ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := theorem_final_learn (n := 2) (by norm_num) 1 (ε := 1 / 2)
    (by norm_num) isTDoped_bellTState
  exact ⟨norm_bellTState, isTDoped_bellTState, stabilizerDim_bellTState_eq_one, h1, h2, h3⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 8** (`theorem_learn_cs`)
and **Lemma 9** (`lemma_tomography`) instantiated on `bellTState` (`n = 2`, `ε = 1/2`, `δ = 1/4`).
-/
theorem witness_learn_cs_and_tomography :
    (((learnStabilizerAlgo 2 1 (1 / 2)).run bellTState norm_bellTState).toOuterMeasure
        {out : StabilizerGeneratorOutput 2 |
          ¬ (2 - 1 ≤ stabilizerRank out.toStabilizerCode ∧
            stateGroupDist bellTState out.toStabilizerCode < 1 / 2)}).toReal ≤
      (2 : ℝ)⁻¹ ^ 2 ∧
    ((tomographyAlgo 2 (1 / 2) (1 / 4)).run bellTState norm_bellTState).toOuterMeasure
        {φ : QubitHilbert (Fin 2) |
          ‖φ‖ ≠ 1 ∨ (1 / 2 : ℝ) < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState bellTState)
            (Cslib.Quantum.pureState φ)} ≤
      ENNReal.ofReal (1 / 4) := by
  have hdim : 2 - 1 ≤ stabilizerDim bellTState := by rw [stabilizerDim_bellTState_eq_one]
  exact ⟨(theorem_learn_cs 2 1 (by norm_num) norm_bellTState hdim).2.2,
    (lemma_tomography (n := 2) (by norm_num) (ε := 1 / 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_bellTState).2.2⟩

/-- Unconditional non-degenerate witness for **Lemma 1** (`lemma_decoding`) and **Lemma 7**
(`lemma_dn`) instantiated on the rank-1 stabilizer group `S = stateStabilizer bellTState`
(strictly intermediate rank `0 < 1 < 2`). -/
theorem witness_decoding_and_dn :
    let S := stateStabilizer bellTState norm_bellTState
    stabilizerRank S = 1 ∧
      (1 : ℝ) / ((2 : ℝ) ^ (2 - 1 + 1) + 1) ≤
        ((uniformMaxStabilizer 2).toOuterMeasure
          {T : MaxStabilizer 2 | stabilizerInter S T.1 ≠ {1}}).toReal ∧
      ∃ (g : Fin 1 → PauliOp (Fin 2)),
        (∀ i, g i ∈ S.stabilizer) ∧
        LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec) ∧
        ∃ φ : QubitHilbert (Fin (2 - 1)), ‖φ‖ = 1 ∧
          bellTState = CliffordCircuit.eval
            (encodingCircuitOfGenerators (by omega : 1 ≤ 2) g).val
            (padZeroKet 1 (by omega : 1 ≤ 2) φ) := by
  let S := stateStabilizer bellTState norm_bellTState
  have hr : stabilizerRank S = 1 := by
    rw [← stabilizerDim_eq_rank_stateStabilizer bellTState norm_bellTState,
      stabilizerDim_bellTState_eq_one]
  have hdn := lemma_dn S hr (by norm_num)
  obtain ⟨g, hg_mem, hg_ind, _⟩ := exists_independent_generators S
  let g1 : Fin 1 → PauliOp (Fin 2) := fun i ↦ g (Fin.cast hr.symm i)
  have hg1_mem : ∀ i, g1 i ∈ S.stabilizer := fun i ↦ hg_mem _
  have hg1_ind : LinearIndependent (ZMod 2) (fun i ↦ (g1 i).symplecticVec) :=
    hg_ind.comp (Fin.cast hr.symm) (Fin.cast_injective _)
  have hdec := lemma_decoding S hr g1 hg1_mem hg1_ind
  have hmem : bellTState ∈ S.codeSubspace :=
    StabilizerCode.mem_codeSubspace_iff.mpr fun P hP ↦
      (mem_stateStabilizer_iff norm_bellTState).mp hP
  obtain ⟨φ, hφ1, hφeq⟩ := hdec.2.2 bellTState norm_bellTState hmem
  exact ⟨hr, hdn, g1, hg1_mem, hg1_ind, φ, hφ1, hφeq⟩

end

end Papers.arxiv_2308_07014
