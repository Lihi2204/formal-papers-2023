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

public import Papers.arxiv_2301_08574.TensorRep

import Mathlib.Tactic

/-!
# Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

This module establishes intended-domain non-vacuity of the main quantum superalgebra
formalization (`M = 2, N = 3` and `M = 3, N = 2` with generic parameter `ħ = 1`, `q = exp 1`)
together with explicit counterexamples on genuine carriers disproving the seven mathematical
errata present in the compiled source of A. V. Razumov, *"On Poincaré-Birkhoff-Witt basis of
quantum general linear superalgebra"* (`arXiv:2301.08574v1`).

## Main declarations

- `isGenericQuantumParameter_exp_one`: non-vacuity witness showing `exp 1` is generic (`ħ = 1`).
- `nonvacuity_uqGlMN_2_3`, `nonvacuity_uqGlMN_3_2`: concrete nontriviality, PBW spanning,
  nonvanishing root vectors, and nonvanishing even root square on `U_q(gl_{2|3})` and
  `U_q(gl_{3|2})`.
- `erratum_line96_upper_bound`: counterexample (`M = 3, N = 2`, 1-based index `i = 4 = M + 1`)
  showing the odd-parity index range `i = M + 1, ..., N` (`arXiv.tex` line 96) is empty when
  `N ≤ M`, whereas the genuine odd-parity range extends to `M + N`.
- `erratum_line137_root_sum`: counterexample (`M = 2, N = 3`, `α_{2,3}`) disproving the printed
  summation lower bound `k = 1` (`arXiv.tex` line 137) in `α_{ij} = ∑_{k=1}^{j-1} α_k`.
- `erratum_line186_neg_comm`: counterexample (`M = 2, N = 3`, `F_1, F_2`) showing the final
  display of `arXiv.tex` line 186 (`X Y - (-1)^{[α][β]} q^{(α|β)} X Y`) vanishes identically on
  non-commuting generators and disagrees with the true `q`-supercommutator `⟦F_1, F_2⟧`.
- `erratum_line255_even_parity`: counterexample (`M = 2, N = 3`, `(i, j) = (1, 2)` in 1-based
  indexing, i.e., `0 < 1` in 0-based `Fin 5`) showing `[E_{12}] = 0` holds at `j = M` despite
  `¬(j < M ∨ i > M)` (`arXiv.tex` line 255).
- `erratum_prop4_1_rhs`: counterexample (`M = 2, N = 3`, `ν = 1`, `i = j = 0`, `n = 1`) in
  `fundRep` disproving the printed Proposition 4.1 (`(\ref{e41a})`, `arXiv.tex` line 272) RHS
  `(q^ν δ_{ij} + q^{-ν} δ_{in}) E_{jn}` and the second-equation typo
  `(q^{-ν} δ_{ij} + q^ν δ_{ik}) E_{jn}`.
- `erratum_line477_odd_sq`: counterexample (`M = 2, N = 3`, `(i, j) = (0, 2)`, odd root)
  disproving the sentence "if `[i] + [j] = 1` then `E_{ij}^2 ≠ 0`" (`arXiv.tex` line 477).
- `erratum_prop4_12_signs`: counterexamples (`M = 2, N = 3`, `(i, j, m, n) = (0, 2, 1, 3)`) in
  `rhoSqRep` disproving the negated signs printed on the right-hand sides of Proposition 4.12
  (`arXiv.tex` lines 769–770).

## Source correspondence

- `arXiv.tex`, lines 96, 137, 186, 255, 272 (`\ref{e41a}`), 477,
  and 769–770 (Proposition 4.12).

## Formalization Notes

- Every counterexample below satisfies all standing assumptions of `arXiv:2301.08574v1`
  (`M, N ≥ 1`, `M ≠ N`, and generic `q = exp ħ` with `ħ = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Non-vacuity witnesses (`M = 2, N = 3` and `M = 3, N = 2`, `ħ = 1`) -/

/-- The deformation parameter `q = exp 1` is generic (`(exp 1)^n ≠ 1` for all `n > 0`). -/
theorem isGenericQuantumParameter_exp_one :
    TauCeti.IsGenericQuantumParameter (Complex.exp 1) := by
  rw [isGenericQuantumParameter_exp_iff]
  intro n hn hpow
  have h1 : Real.exp (n : ℝ) = 1 := by
    have hre := congrArg Complex.re hpow
    have hc : Complex.exp (1 : ℂ) ^ n = ((Real.exp (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_exp]
    rw [hc, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hgt : (1 : ℝ) < Real.exp (n : ℝ) :=
    Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr hn)
  exact hgt.ne' h1

/-- Joint intended-domain witness for `U_q(gl_{2|3})` at generic `ħ = 1` (`M = 2, N = 3`). -/
theorem nonvacuity_uqGlMN_2_3 :
    Nontrivial (UqGlMN 1 2 3) ∧
      orderedSubmodule (1 : ℂ) 2 3 = ⊤ ∧
      oddSquareFreeOrderedSubmodule (1 : ℂ) 2 3 = ⊤ ∧
      rootE (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ *
        rootE (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0 ∧
      rootE (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨2, by decide⟩ *
        rootE (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 ∧
      rootE (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨4, by decide⟩ ≠ 0 ∧
      rootF (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨4, by decide⟩ ≠ 0 ∧
      qSupercommAt (1 : ℂ) 2 3
        (simpleLatticeRoot ⟨0, by decide⟩ + simpleLatticeRoot ⟨1, by decide⟩ +
          simpleLatticeRoot ⟨2, by decide⟩)
        (simpleLatticeRoot ⟨1, by decide⟩)
        (qSupercommAt (1 : ℂ) 2 3
          (simpleLatticeRoot ⟨0, by decide⟩ + simpleLatticeRoot ⟨1, by decide⟩)
          (simpleLatticeRoot ⟨2, by decide⟩)
          (qSupercommAt (1 : ℂ) 2 3
            (simpleLatticeRoot ⟨0, by decide⟩) (simpleLatticeRoot ⟨1, by decide⟩)
            (eGen (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩)
            (eGen (1 : ℂ) (M := 2) (N := 3) ⟨1, by decide⟩))
          (eGen (1 : ℂ) (M := 2) (N := 3) ⟨2, by decide⟩))
        (eGen (1 : ℂ) (M := 2) (N := 3) ⟨1, by decide⟩) = 0 := by
  have hq := isGenericQuantumParameter_exp_one
  refine ⟨nontrivial_uqGlMN hq (by decide), pbw_span_eq_top hq 2 3,
    pbw_oddSquareFree_span_eq_top hq 2 3, ?_, ?_,
    rootE_ne_zero hq (M := 2) (N := 3) (by decide),
    rootF_ne_zero hq (M := 2) (N := 3) (by decide),
    serre_quartic_eGen 1 (M := 2) (N := 3) (by decide) (by decide)⟩
  · exact rootE_even_sq_ne_zero hq (M := 2) (N := 3) (i := (⟨0, by decide⟩ : Fin 5))
      (j := (⟨1, by decide⟩ : Fin 5)) (by decide) (by decide)
  · exact prop4_6_e hq (M := 2) (N := 3) (i := (⟨0, by decide⟩ : Fin 5))
      (j := (⟨2, by decide⟩ : Fin 5)) (by decide)
      (by rw [rootParity_latticePosRoot_all 2 3 (by decide)]; decide)

/-- Joint intended-domain witness for `U_q(gl_{3|2})` at generic `ħ = 1` (`M = 3, N = 2`). -/
theorem nonvacuity_uqGlMN_3_2 :
    Nontrivial (UqGlMN 1 3 2) ∧
      orderedSubmodule (1 : ℂ) 3 2 = ⊤ ∧
      rootE (1 : ℂ) (M := 3) (N := 2) ⟨0, by decide⟩ ⟨2, by decide⟩ *
        rootE (1 : ℂ) (M := 3) (N := 2) ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ 0 := by
  have hq := isGenericQuantumParameter_exp_one
  exact ⟨nontrivial_uqGlMN hq (by decide), pbw_span_eq_top hq 3 2,
    rootE_even_sq_ne_zero hq (M := 3) (N := 2) (i := (⟨0, by decide⟩ : Fin 5))
      (j := (⟨2, by decide⟩ : Fin 5)) (by decide) (by decide)⟩

/-! ### Compiling counterexamples for `arXiv:2301.08574v1` errata -/

/-- Counterexample to `arXiv.tex` line 96 (`[v_i] = \oo, i = M + 1, ..., N`): when `M = 3, N = 2`,
`M + 1 = 4 > N = 2` so the printed interval `[M + 1, N]` is empty, yet the 1-based basis index
`i = 4` (0-based `3 : Fin 5`) genuinely has odd parity `1` and `v_4 ∈ ℂ_{3|2}[\oo]`. -/
theorem erratum_line96_upper_bound :
    (∀ i : ℕ, 3 + 1 ≤ i → i ≤ 2 → False) ∧
      parityIdx 3 (N := 2) ⟨3, by decide⟩ = 1 ∧
      stdBasisVec 3 2 ⟨3, by decide⟩ ∈ superspaceGrading 3 2 1 := by
  refine ⟨fun i h1 h2 ↦ by omega, parityIdx_of_le (by decide), ?_⟩
  have hmem := stdBasisVec_mem_parityIdx 3 2 ⟨3, by decide⟩
  rwa [parityIdx_of_le (M := 3) (N := 2) (i := ⟨3, by decide⟩) (by decide)] at hmem

/-- Counterexample to `arXiv.tex` line 137 (`α_{ij} = ∑_{k=1}^{j-1} α_k` for
`1 ≤ i < j ≤ M+N`): for `M = 2, N = 3`, `i = 1`, `j = 2` (1-based `2 < 3`),
`α_{2,3} = α_2 ≠ α_1 + α_2 = ∑_{k=1}^2 α_k`. -/
theorem erratum_line137_root_sum :
    let i : Fin 5 := ⟨1, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    rootVec 2 3 i j ≠ ∑ k : Fin 4, if k.val < j.val then simpleRoot 2 3 k else 0 := by
  intro i j hEq
  have h0 := LinearMap.congr_fun hEq (cartanUnit 2 3 ⟨0, by decide⟩)
  rw [LinearMap.sum_apply] at h0
  simp only [rootVec_apply, coe_cartanUnit, matUnit_apply, Fin.ext_iff, Fin.sum_univ_four] at h0
  norm_num [i, j, simpleRoot_apply] at h0

/-- Counterexample to `arXiv.tex` line 186 (`⟦X, Y⟧ = X Y - (-1)^{[X][Y]} q^{(α|β)} X Y`):
taking `X = F_1` (`-α_1`) and `Y = F_0` (`-α_0`) in `U_q(gl_{2|3})` at `ħ = 1`,
`fundRep` evaluates `⟦F_1, F_0⟧ = F_{0,2}` to `E_{2,0} ≠ 0`, whereas the printed expression
`F_1 F_0 - q^{(α_1|α_0)} F_1 F_0` evaluates to `(1 - q⁻¹) E_{2,0} ≠ E_{2,0}` at entry `(2, 0)`. -/
theorem erratum_line186_neg_comm :
    let a : Fin 4 := ⟨1, by decide⟩
    let b : Fin 4 := ⟨0, by decide⟩
    qSupercommAt (1 : ℂ) 2 3 (-simpleLatticeRoot a) (-simpleLatticeRoot b)
        (fGen (1 : ℂ) (M := 2) (N := 3) a) (fGen (1 : ℂ) (M := 2) (N := 3) b) ≠
      fGen (1 : ℂ) (M := 2) (N := 3) a * fGen (1 : ℂ) (M := 2) (N := 3) b -
        (((Superalgebra.koszulSign (rootParity 2 3 (-simpleLatticeRoot a))
              (rootParity 2 3 (-simpleLatticeRoot b)) : ℤ) : ℂ) *
            qPow (1 : ℂ) (rootBilin 2 3 (-simpleLatticeRoot a) (-simpleLatticeRoot b) : ℂ)) •
          (fGen (1 : ℂ) (M := 2) (N := 3) a * fGen (1 : ℂ) (M := 2) (N := 3) b) := by
  intro a b hEq
  have hq := isGenericQuantumParameter_exp_one
  have hval := congrArg (fun x ↦ fundRep hq 2 3 x ⟨2, by decide⟩ ⟨0, by decide⟩) hEq
  have hroot : qSupercommAt (1 : ℂ) 2 3 (-simpleLatticeRoot a) (-simpleLatticeRoot b)
      (fGen (1 : ℂ) (M := 2) (N := 3) a) (fGen (1 : ℂ) (M := 2) (N := 3) b) =
      rootF (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    have h01 : (⟨0, by decide⟩ : Fin 5) < ⟨1, by decide⟩ := by decide
    have hstep := rootF_step (1 : ℂ) (M := 2) (N := 3) h01 (by decide : (1 : ℕ) + 1 < 5)
    have hfa : fGen (1 : ℂ) (M := 2) (N := 3) ⟨1, by decide⟩ =
        fGen (1 : ℂ) (M := 2) (N := 3) a := rfl
    have hfb : rootF (1 : ℂ) (M := 2) (N := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ =
        fGen (1 : ℂ) (M := 2) (N := 3) b := by
      simpa only [b] using rootF_succ (1 : ℂ) (M := 2) (N := 3) b
    have hla : simpleLatticeRoot (M := 2) (N := 3) ⟨1, by decide⟩ = simpleLatticeRoot a := rfl
    have hlb : latticePosRoot (M := 2) (N := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ =
        simpleLatticeRoot b := by
      simpa only [b] using latticePosRoot_succ (M := 2) (N := 3) b
    rw [hfa, hfb, hla, hlb] at hstep
    exact hstep.symm
  rw [hroot, fundRep_rootF hq (M := 2) (N := 3) (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩)
    (by decide)] at hval
  simp only [map_sub, map_mul, AlgHom.map_smul_of_tower, fundRep_fGen, fundF_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply, rootParity_neg,
    rootBilin_neg_neg] at hval
  have hbil : rootBilin 2 3 (simpleLatticeRoot a) (simpleLatticeRoot b) = -1 := by
    rw [rootBilin_simple]
    have hne : a ≠ b := by decide
    have h1 : a.val + 1 ≠ b.val := by decide
    have h2 : b.val + 1 = a.val := by decide
    have hd : dIdx 2 (N := 3) ⟨a.val, by omega⟩ = 1 := dIdx_of_lt (by simp [a])
    simp [hne, h1, h2, hd]
  have hp : Superalgebra.koszulSign (rootParity 2 3 (simpleLatticeRoot a))
      (rootParity 2 3 (simpleLatticeRoot b)) = 1 := by
    simp [a, b]
  rw [hbil, hp] at hval
  have hprod_val : (if b.val + 1 = a.val then matUnit 2 3 ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩
      else 0) ⟨2, by decide⟩ ⟨0, by decide⟩ = (1 : ℂ) := by
    have h2 : b.val + 1 = a.val := by decide
    have ha2 : (⟨a.val + 1, by omega⟩ : Fin 5) = ⟨2, by decide⟩ := Fin.ext (by simp [a])
    have hb0 : (⟨b.val, by omega⟩ : Fin 5) = ⟨0, by decide⟩ := Fin.ext (by simp [b])
    simp [h2, ha2, hb0, matUnit_apply]
  rw [hprod_val] at hval
  simp only [↓reduceIte, and_self, Units.val_one, Int.cast_one, Int.cast_neg, one_mul,
    qPow_neg_one] at hval
  have hexp0 : (Complex.exp 1)⁻¹ = 0 := by linear_combination hval
  exact (inv_ne_zero (Complex.exp_ne_zero 1)) hexp0

/-- Counterexample to `arXiv.tex` line 255 (`[E_{ij}] = \oz` iff `j < M` or `i > M`):
for `M = 2, N = 3` and `(i, j) = (0, 1)` in 0-based indexing (`(1, 2)` in 1-based indexing),
`j = M = 2`, so `[E_{12}] = 0` holds even though `¬(j < M ∨ i > M)` (`j.val = 1 < 2 = M` fails the
1-based strict inequality `j < M`, i.e. `j.val + 1 < M`). -/
theorem erratum_line255_even_parity :
    let i : Fin 5 := ⟨0, by decide⟩
    let j : Fin 5 := ⟨1, by decide⟩
    rootE (1 : ℂ) (M := 2) (N := 3) i j ∈ uqSuperGrade (1 : ℂ) 2 3 0 ∧
      parityIdx 2 (N := 3) i + parityIdx 2 (N := 3) j = 0 ∧
      ¬ (j.val + 1 < 2 ∨ 2 < i.val + 1) := by
  intro i j
  have hij : i < j := by decide
  refine ⟨?_, by decide, by decide⟩
  have hmem := rootE_mem_superGrade (1 : ℂ) (M := 2) (N := 3) hij
  rwa [show parityIdx 2 (N := 3) i + parityIdx 2 (N := 3) j = 0 by decide] at hmem

/-- Counterexample to `arXiv.tex` line 272 (`\ref{e41a}`, Proposition 4.1):
for `M = 2, N = 3`, `ħ = 1`, `ν = 1`, `j = 0`, `n = 1`:
1. At `i = 2`, `q^{K_2} E_{01} q^{-K_2} = E_{01} ≠ 0 = (q δ_{20} + q^{-1} δ_{21}) E_{01}`.
2. At `k_0 = 0`, `q^{K_0} F_{01} q^{-K_0} = q^{-1} F_{01} ≠ q^{-1} E_{01} =
   (q^{-1} δ_{00} + q δ_{01}) E_{01}`. -/
theorem erratum_prop4_1_rhs :
    let i : Fin 5 := ⟨2, by decide⟩
    let j : Fin 5 := ⟨0, by decide⟩
    let n : Fin 5 := ⟨1, by decide⟩
    let k0 : Fin 5 := ⟨0, by decide⟩
    kGen (1 : ℂ) (cartanUnit 2 3 i) * rootE (1 : ℂ) (M := 2) (N := 3) j n *
        kGen (1 : ℂ) (-cartanUnit 2 3 i) ≠
      ((if i = j then qPow 1 1 else 0) + (if i = n then qPow 1 (-1) else 0)) •
        rootE (1 : ℂ) (M := 2) (N := 3) j n ∧
    kGen (1 : ℂ) (cartanUnit 2 3 k0) * rootF (1 : ℂ) (M := 2) (N := 3) j n *
        kGen (1 : ℂ) (-cartanUnit 2 3 k0) ≠
      ((if k0 = j then qPow 1 (-1) else 0) + (if k0 = n then qPow 1 1 else 0)) •
        rootE (1 : ℂ) (M := 2) (N := 3) j n := by
  intro i j n k0
  have hq := isGenericQuantumParameter_exp_one
  have hij : j < n := by decide
  constructor
  · intro hEq
    have hval := congrArg (fun x ↦ fundRep hq 2 3 x j n) hEq
    have hprop := congrArg (fun x ↦ fundRep hq 2 3 x j n) (prop4_1_e 1 1 i (M := 2) (N := 3) hij)
    simp only [one_smul] at hprop
    rw [hprop] at hval
    have hne0 : i ≠ j := by decide
    have hne1 : i ≠ n := by decide
    simp only [hne0, hne1, ↓reduceIte, sub_self, mul_zero, qPow_zero, one_mul, add_zero,
      zero_smul, map_zero, AlgHom.map_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, fundRep_rootE hq (M := 2) (N := 3) hij] at hval
    have hentry : matUnit 2 3 j n j n = (1 : ℂ) := by simp [matUnit_apply]
    rw [hentry] at hval
    exact one_ne_zero hval
  · intro hEq
    have hval := congrArg (fun x ↦ fundRep hq 2 3 x n j) hEq
    have hprop := congrArg (fun x ↦ fundRep hq 2 3 x n j) (prop4_1_f 1 1 k0 (M := 2) (N := 3) hij)
    simp only [one_smul] at hprop
    rw [hprop] at hval
    have heqk : k0 = j := rfl
    have hne1 : k0 ≠ n := by decide
    have hne_nj : n ≠ j := by decide
    simp only [heqk, ↓reduceIte, AlgHom.map_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
      fundRep_rootF hq (M := 2) (N := 3) hij, fundRep_rootE hq (M := 2) (N := 3) hij] at hval
    have hfnj : matUnit 2 3 n j n j = (1 : ℂ) := by simp [matUnit_apply]
    have henj : matUnit 2 3 j n n j = (0 : ℂ) := by simp [matUnit_apply, hne_nj.symm]
    have hjn : j ≠ n := hij.ne
    simp only [hjn, ↓reduceIte, sub_zero, mul_one, add_zero, hfnj, henj, mul_zero] at hval
    exact qPow_ne_zero 1 (-1) hval

/-- Counterexample to `arXiv.tex` line 477 ("if `[i] + [j] = \oo` then `E_{ij}^2 ≠ 0`"):
for `M = 2, N = 3`, `(i, j) = (0, 2)` (`i < M ≤ j`), `[0] + [2] = 1`, yet `E_{0,2}^2 = 0`. -/
theorem erratum_line477_odd_sq :
    let i : Fin 5 := ⟨0, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    parityIdx 2 (N := 3) i + parityIdx 2 (N := 3) j = 1 ∧
      rootE (1 : ℂ) (M := 2) (N := 3) i j * rootE (1 : ℂ) (M := 2) (N := 3) i j = 0 := by
  intro i j
  have hij : i < j := by decide
  refine ⟨by decide, prop4_6_e isGenericQuantumParameter_exp_one (M := 2) (N := 3) hij ?_⟩
  rw [rootParity_latticePosRoot_all 2 3 hij]
  decide

private lemma rhoSq_P_entry (hq : TauCeti.IsGenericQuantumParameter (Complex.exp 1)) :
    let i : Fin 5 := ⟨0, by decide⟩
    let m : Fin 5 := ⟨1, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    let n : Fin 5 := ⟨3, by decide⟩
    rhoSqRep hq 2 3
      (kGen (1 : ℂ) (-cartanDiff 2 3 m j) *
        rootF (1 : ℂ) (M := 2) (N := 3) j n * rootE (1 : ℂ) (M := 2) (N := 3) i m)
      (i, n) (m, j) = 1 := by
  intro i m j n
  let k0 : Fin 4 := ⟨0, by decide⟩
  let k2 : Fin 4 := ⟨2, by decide⟩
  have him_e : rootE (1 : ℂ) (M := 2) (N := 3) i m = eGen 1 k0 := by
    simpa only [i, m, k0] using rootE_succ (1 : ℂ) (M := 2) (N := 3) k0
  have hjn_f : rootF (1 : ℂ) (M := 2) (N := 3) j n = fGen 1 k2 := by
    simpa only [j, n, k2] using rootF_succ (1 : ℂ) (M := 2) (N := 3) k2
  rw [him_e, hjn_f, map_mul, map_mul, rhoSqRep_kGen, rhoSqRep_fGen, rhoSqRep_eGen]
  have hdiag_n : ((cartanDiff 2 3 m j : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) n n = 0 := by
    rw [cartanDiff_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    simp [show m ≠ n by decide, show j ≠ n by decide]
  have hdiag_i : ((cartanDiff 2 3 m j : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) i i = 0 := by
    rw [cartanDiff_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    simp [show m ≠ i by decide, show j ≠ i by decide]
  have hcor2_i :
      ((cartanCoroot 2 3 k2 : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) i i = 0 := by
    rw [cartanCoroot_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    have h1 : (⟨k2.val, by omega⟩ : Fin 5) ≠ i := by decide
    have h2 : (⟨k2.val + 1, by omega⟩ : Fin 5) ≠ i := by decide
    simp [h1, h2]
  have hcor0_j :
      ((cartanCoroot 2 3 k0 : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) j j = 0 := by
    rw [cartanCoroot_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    have h1 : (⟨k0.val, by omega⟩ : Fin 5) ≠ j := by decide
    have h2 : (⟨k0.val + 1, by omega⟩ : Fin 5) ≠ j := by decide
    simp [h1, h2]
  have hp2 : rootParity 2 3 (simpleLatticeRoot k2) = 0 := by
    rw [rootParity_simple]; simp [k2]
  have he0_val : rhoSqE 1 (M := 2) (N := 3) k0 (i, j) (m, j) = 1 := by
    rw [rhoSqE_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundE_def, matUnit_apply,
      fundK_def, Matrix.diagonal_apply, Matrix.one_apply, Superalgebra.koszulSign_zero_left]
    have h0i : (⟨k0.val, by have := k0.isLt; omega⟩ : Fin 5) = i := rfl
    have h1m : (⟨k0.val + 1, by have := k0.isLt; omega⟩ : Fin 5) = m := rfl
    have him : i ≠ m := by decide
    simp [h0i, h1m, him, hcor0_j]
  have hf2_val : rhoSqF 1 (M := 2) (N := 3) k2 (i, n) (i, j) = 1 := by
    rw [rhoSqF_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundF_def, matUnit_apply,
      matUnit_apply, fundK_def, Matrix.diagonal_apply, Matrix.one_apply, hp2,
      Superalgebra.koszulSign_zero_left]
    have h3n : (⟨k2.val + 1, by have := k2.isLt; omega⟩ : Fin 5) = n := rfl
    have h2j : (⟨k2.val, by have := k2.isLt; omega⟩ : Fin 5) = j := rfl
    have hni : n ≠ i := by decide
    have hnj : n ≠ j := by decide
    simp only [h3n, h2j, hni, hnj, false_and, ↓reduceIte, mul_zero, zero_add,
      and_self, one_mul, Units.val_one, Int.cast_one]
    rw [mul_one, NegMemClass.coe_neg, Matrix.neg_apply, hcor2_i, neg_zero, qPow_zero]
  have hf2_col : ∀ u v : Fin 5, (u, v) ≠ (i, j) →
      rhoSqF 1 (M := 2) (N := 3) k2 (i, n) (u, v) = 0 := by
    intro u v huv
    rw [rhoSqF_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundF_def, matUnit_apply,
      fundK_def, Matrix.diagonal_apply, Matrix.one_apply]
    have h3n : (⟨k2.val + 1, by have := k2.isLt; omega⟩ : Fin 5) = n := rfl
    have h2j : (⟨k2.val, by have := k2.isLt; omega⟩ : Fin 5) = j := rfl
    have hni : n ≠ i := by decide
    have hnot : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ huv (Prod.ext h1.symm h2.symm)
    rw [h3n, h2j]
    by_cases hiu : i = u
    · subst hiu
      have hjv : j ≠ v := fun h ↦ hnot ⟨rfl, h⟩
      simp [hni, hjv]
    · simp [hni, hiu]
  have hk_diag : rhoSqK 1 (M := 2) (N := 3) (-cartanDiff 2 3 m j) (i, n) (i, n) = 1 := by
    rw [rhoSqK_def, gradedKron_apply, fundK_def, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_mul]
    dsimp only
    change (if i = i then qPow 1 (-(cartanDiff 2 3 m j : Matrix (Fin 5) (Fin 5) ℂ) i i) else 0) *
      (if n = n then qPow 1 (-(cartanDiff 2 3 m j : Matrix (Fin 5) (Fin 5) ℂ) n n) else 0) = 1
    simp [hdiag_i, hdiag_n]
  have hk_col : ∀ u v : Fin 5, (u, v) ≠ (i, n) →
      rhoSqK 1 (M := 2) (N := 3) (-cartanDiff 2 3 m j) (i, n) (u, v) = 0 := by
    intro u v huv
    rw [rhoSqK_def, gradedKron_apply, fundK_def, Matrix.diagonal_apply, Matrix.diagonal_apply]
    dsimp only
    by_cases hi : i = u
    · have hnv : n ≠ v := fun h ↦ huv (Prod.ext hi.symm h.symm)
      simp [hnv]
    · simp [hi]
  rw [mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (i, n)]
  · rw [hk_diag, one_mul, Matrix.mul_apply, Finset.sum_eq_single (i, j)]
    · rw [hf2_val, he0_val, mul_one]
    · rintro ⟨u, v⟩ _ huv; rw [hf2_col u v huv, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨u, v⟩ _ huv; rw [hk_col u v huv, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rhoSq_Q_entry (hq : TauCeti.IsGenericQuantumParameter (Complex.exp 1)) :
    let i : Fin 5 := ⟨0, by decide⟩
    let m : Fin 5 := ⟨1, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    let n : Fin 5 := ⟨3, by decide⟩
    rhoSqRep hq 2 3
      (rootF (1 : ℂ) (M := 2) (N := 3) i m *
        rootE (1 : ℂ) (M := 2) (N := 3) j n * kGen (1 : ℂ) (cartanDiff 2 3 m j))
      (m, j) (i, n) = 1 := by
  intro i m j n
  let k0 : Fin 4 := ⟨0, by decide⟩
  let k2 : Fin 4 := ⟨2, by decide⟩
  have him_f : rootF (1 : ℂ) (M := 2) (N := 3) i m = fGen 1 k0 := by
    simpa only [i, m, k0] using rootF_succ (1 : ℂ) (M := 2) (N := 3) k0
  have hjn_e : rootE (1 : ℂ) (M := 2) (N := 3) j n = eGen 1 k2 := by
    simpa only [j, n, k2] using rootE_succ (1 : ℂ) (M := 2) (N := 3) k2
  rw [him_f, hjn_e, map_mul, map_mul, rhoSqRep_kGen, rhoSqRep_fGen, rhoSqRep_eGen]
  have hdiag_n : ((cartanDiff 2 3 m j : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) n n = 0 := by
    rw [cartanDiff_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    simp [show m ≠ n by decide, show j ≠ n by decide]
  have hdiag_i : ((cartanDiff 2 3 m j : Cartan 2 3) : Matrix (Fin 5) (Fin 5) ℂ) i i = 0 := by
    rw [cartanDiff_def, AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, coe_cartanUnit, coe_cartanUnit,
      matUnit_apply, matUnit_apply]
    simp [show m ≠ i by decide, show j ≠ i by decide]
  have hp2 : rootParity 2 3 (simpleLatticeRoot k2) = 0 := by
    rw [rootParity_simple]; simp [k2]
  have he2_val : rhoSqE 1 (M := 2) (N := 3) k2 (i, j) (i, n) = 1 := by
    rw [rhoSqE_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundE_def, matUnit_apply,
      fundK_def, Matrix.diagonal_apply, Matrix.one_apply, hp2, Superalgebra.koszulSign_zero_left]
    have h2j : (⟨k2.val, by have := k2.isLt; omega⟩ : Fin 5) = j := rfl
    have h3n : (⟨k2.val + 1, by have := k2.isLt; omega⟩ : Fin 5) = n := rfl
    have hji : j ≠ i := by decide
    have hjn : j ≠ n := by decide
    simp [h2j, h3n, hji, hjn]
  have hf0_val : rhoSqF 1 (M := 2) (N := 3) k0 (m, j) (i, j) = 1 := by
    rw [rhoSqF_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundF_def, matUnit_apply,
      fundK_def, Matrix.diagonal_apply, Matrix.one_apply, Superalgebra.koszulSign_zero_left]
    have h1m : (⟨k0.val + 1, by have := k0.isLt; omega⟩ : Fin 5) = m := rfl
    have h0i : (⟨k0.val, by have := k0.isLt; omega⟩ : Fin 5) = i := rfl
    have hmj : m ≠ j := by decide
    simp [h1m, h0i, hmj]
  have hf0_col : ∀ u v : Fin 5, (u, v) ≠ (i, j) →
      rhoSqF 1 (M := 2) (N := 3) k0 (m, j) (u, v) = 0 := by
    intro u v huv
    rw [rhoSqF_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundF_def, matUnit_apply,
      fundK_def, Matrix.diagonal_apply, Matrix.one_apply]
    have h1m : (⟨k0.val + 1, by have := k0.isLt; omega⟩ : Fin 5) = m := rfl
    have h0i : (⟨k0.val, by have := k0.isLt; omega⟩ : Fin 5) = i := rfl
    have hmj : m ≠ j := by decide
    have hnot : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ huv (Prod.ext h1.symm h2.symm)
    rw [h1m, h0i]
    by_cases hiu : i = u
    · subst hiu
      have hjv : j ≠ v := fun h ↦ hnot ⟨rfl, h⟩
      simp [hmj, hjv]
    · simp [hmj, hiu]
  have hk_diag : rhoSqK 1 (M := 2) (N := 3) (cartanDiff 2 3 m j) (i, n) (i, n) = 1 := by
    rw [rhoSqK_def, gradedKron_apply, fundK_def, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_mul]
    dsimp only
    simp [hdiag_i, hdiag_n]
  have hk_row : ∀ u v : Fin 5, (u, v) ≠ (i, n) →
      rhoSqK 1 (M := 2) (N := 3) (cartanDiff 2 3 m j) (u, v) (i, n) = 0 := by
    intro u v huv
    rw [rhoSqK_def, gradedKron_apply, fundK_def, Matrix.diagonal_apply, Matrix.diagonal_apply]
    dsimp only
    by_cases hi : u = i
    · have hvn : v ≠ n := fun h ↦ huv (Prod.ext hi h)
      simp [hvn]
    · simp [hi]
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, n)]
  · rw [hk_diag, mul_one, Matrix.mul_apply, Finset.sum_eq_single (i, j)]
    · rw [hf0_val, he2_val, mul_one]
    · rintro ⟨u, v⟩ _ huv; rw [hf0_col u v huv, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨u, v⟩ _ huv; rw [hk_row u v huv, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma complex_two_mul_eq_zero_imp {z : ℂ} (h : z = -z) : z = 0 := by
  have : 2 * z = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h2 | hz
  · norm_num at h2
  · exact hz

private lemma matrix_entry_smul_ne_neg_smul {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] [Algebra ℂ R] (φ : R →ₐ[ℂ] Matrix ι ι ℂ) (a b : ι) {c : ℂ} (hc : c ≠ 0)
    {x y : R} (hxy : x = c • y) (hx : x = -(c • y)) (hy : φ y a b = 1) : False := by
  have h1 := congrArg (fun r ↦ φ r a b) (hxy.symm.trans hx)
  simp only [map_neg, AlgHom.map_smul_of_tower, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    hy, mul_one] at h1
  exact hc (complex_two_mul_eq_zero_imp h1)

private lemma erratum_prop4_12_part1 (hq : TauCeti.IsGenericQuantumParameter (Complex.exp 1))
    (i m j n : Fin 5) (hi : i = ⟨0, by decide⟩) (hm : m = ⟨1, by decide⟩)
    (hj : j = ⟨2, by decide⟩) (hn : n = ⟨3, by decide⟩) :
    qSupercommAt (1 : ℂ) 2 3 (latticePosRoot i j) (-latticePosRoot m n)
        (rootE (1 : ℂ) (M := 2) (N := 3) i j) (rootF (1 : ℂ) (M := 2) (N := 3) m n) ≠
      -(qParam 1 2 (N := 3) j - (qParam 1 2 (N := 3) j)⁻¹) •
        (kGen (1 : ℂ) (-cartanDiff 2 3 m j) *
          rootF (1 : ℂ) (M := 2) (N := 3) j n * rootE (1 : ℂ) (M := 2) (N := 3) i m) := by
  subst hi hm hj hn
  intro hEq
  have hbr : BranchIV (M := 2) (N := 3) ⟨0, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨3, by decide⟩ := ⟨by decide, by decide, by decide⟩
  exact matrix_entry_smul_ne_neg_smul (rhoSqRep hq 2 3)
    (⟨0, by decide⟩, ⟨3, by decide⟩) (⟨1, by decide⟩, ⟨2, by decide⟩)
    (qParam_sub_inv_ne_zero hq 2 ⟨2, by decide⟩)
    (prop4_12_ef hq hbr) (by simpa only [neg_smul] using hEq) (rhoSq_P_entry hq)

private lemma erratum_prop4_12_part2 (hq : TauCeti.IsGenericQuantumParameter (Complex.exp 1))
    (i m j n : Fin 5) (hi : i = ⟨0, by decide⟩) (hm : m = ⟨1, by decide⟩)
    (hj : j = ⟨2, by decide⟩) (hn : n = ⟨3, by decide⟩) :
    qSupercommAt (1 : ℂ) 2 3 (latticePosRoot m n) (-latticePosRoot i j)
        (rootE (1 : ℂ) (M := 2) (N := 3) m n) (rootF (1 : ℂ) (M := 2) (N := 3) i j) ≠
      (qParam 1 2 (N := 3) j - (qParam 1 2 (N := 3) j)⁻¹) •
        (rootF (1 : ℂ) (M := 2) (N := 3) i m *
          rootE (1 : ℂ) (M := 2) (N := 3) j n * kGen (1 : ℂ) (cartanDiff 2 3 m j)) := by
  subst hi hm hj hn
  intro hEq
  have hbr : BranchIV (M := 2) (N := 3) ⟨0, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨3, by decide⟩ := ⟨by decide, by decide, by decide⟩
  exact matrix_entry_smul_ne_neg_smul (rhoSqRep hq 2 3)
    (⟨1, by decide⟩, ⟨2, by decide⟩) (⟨0, by decide⟩, ⟨3, by decide⟩)
    (qParam_sub_inv_ne_zero hq 2 ⟨2, by decide⟩)
    hEq (by simpa only [neg_smul] using prop4_12_fe hq hbr) (rhoSq_Q_entry hq)

/-- Counterexample to `arXiv.tex` lines 769–770 (Proposition 4.12):
for `M = 2, N = 3`, `ħ = 1`, and `(i, j, m, n) = (0, 2, 1, 3) ∈ \calC_{IV}` (`0 < 1 < 2 < 3`), the
printed RHS `-(q_2 - q_2⁻¹) q^{-h_{12}} F_{23} E_{01}` in the first equation and
`+(q_2 - q_2⁻¹) F_{01} E_{23} q^{h_{12}}` in the second equation both differ by a sign `-1` from
`⟦E_{02}, F_{13}⟧` and `⟦E_{13}, F_{02}⟧`, verified at nonzero matrix entries in `rhoSqRep`. -/
theorem erratum_prop4_12_signs :
    let i : Fin 5 := ⟨0, by decide⟩
    let m : Fin 5 := ⟨1, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    let n : Fin 5 := ⟨3, by decide⟩
    qSupercommAt (1 : ℂ) 2 3 (latticePosRoot i j) (-latticePosRoot m n)
        (rootE (1 : ℂ) (M := 2) (N := 3) i j) (rootF (1 : ℂ) (M := 2) (N := 3) m n) ≠
      -(qParam 1 2 (N := 3) j - (qParam 1 2 (N := 3) j)⁻¹) •
        (kGen (1 : ℂ) (-cartanDiff 2 3 m j) *
          rootF (1 : ℂ) (M := 2) (N := 3) j n * rootE (1 : ℂ) (M := 2) (N := 3) i m) ∧
    qSupercommAt (1 : ℂ) 2 3 (latticePosRoot m n) (-latticePosRoot i j)
        (rootE (1 : ℂ) (M := 2) (N := 3) m n) (rootF (1 : ℂ) (M := 2) (N := 3) i j) ≠
      (qParam 1 2 (N := 3) j - (qParam 1 2 (N := 3) j)⁻¹) •
        (rootF (1 : ℂ) (M := 2) (N := 3) i m *
          rootE (1 : ℂ) (M := 2) (N := 3) j n * kGen (1 : ℂ) (cartanDiff 2 3 m j)) :=
  ⟨erratum_prop4_12_part1 isGenericQuantumParameter_exp_one _ _ _ _ rfl rfl rfl rfl,
   erratum_prop4_12_part2 isGenericQuantumParameter_exp_one _ _ _ _ rfl rfl rfl rfl⟩

end Papers.arxiv_2301_08574
