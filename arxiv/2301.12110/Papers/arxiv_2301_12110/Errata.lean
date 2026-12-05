module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.Cauchy
public import Papers.arxiv_2301_12110.WeylBox

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Verified Counterexamples to Source Statement Discrepancies

This module provides compiling rational counterexamples for the typographical and algebraic
discrepancies identified in `ffschur.tex` and documented in
`README.md#formalization-notes`. All proofs depend only on standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-- **Erratum (§3.4, L1033, `lem:boxvalue`)**: the printed formula omits the diagonal factor
$\prod_{i=1}^n (1 - a'_i b'_i)$. At $n = 1$, $a_0 = 2$, $b_0 = 3$, $x_0 = 1$, $y_0 = 0$, the true
value is $(1 - 6)(1 + 0) = -5 \neq 1$. -/
theorem erratum_boxvalue_omits_diagonal_factor :
    let a : ℤ → ℚ := fun _ ↦ 2
    let b : ℤ → ℚ := fun _ ↦ 3
    let x : Fin 1 → ℚ := fun _ ↦ 1
    let y : Fin 1 → ℚ := fun _ ↦ 0
    bereleRegevPartitionFn (n := 1) (M₁ := 1) (M₂ := 1)
        (fun k : Fin 1 ↦ a ((k : ℤ) - 1 + 1)) (fun k : Fin 1 ↦ b ((k : ℤ) - 1 + 1))
        (fun k : Fin 1 ↦ a ((k : ℤ) + 1)) (fun k : Fin 1 ↦ b ((k : ℤ) + 1))
        x y (rhoAnti 1) (rhoAnti 1) ≠
        (∏ i : Fin 1, ∏ j : Fin 1, (x i + y j)) *
          (∏ i : Fin 1, ∏ j : Fin 1, if i < j then
            (1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) *
              (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((j : ℤ) + 1)) else 1) := by
  dsimp only
  rw [boxValue_partitionFn (a := fun _ ↦ (2 : ℚ)) (b := fun _ ↦ 3)]
  simp [dualSeq_apply, Finset.filter_singleton]

/-- **Erratum (§3.4, L1190, `eq:geomprog`)**: the printed RHS denominator writes $(z; b)^{m+1}$
instead of $(z; a)^{m+1}$. At $m = 0$, $a_1 = 2$, $b_1 = 0$, $x = 0$, $z = 1/4$, LHS $= 2$,
while the printed RHS evaluates to $1 \neq 2$. -/
theorem erratum_geomprog_printed_rhs_ne :
    let a : ℤ → ℚ := fun _ ↦ 2
    let b : ℤ → ℚ := fun _ ↦ 0
    let x : ℚ := 0
    let z : ℚ := 1 / 4
    (∑ k ∈ Finset.range 1,
      (1 - a ((k : ℤ) + 1) * b ((k : ℤ) + 1)) *
        (shiftedPowNat x a k / dualShiftedPowNat x b (k + 1)) *
        (shiftedPowNat z b k / dualShiftedPowNat z a (k + 1))) ≠
      (1 - (shiftedPowNat x a 1 / dualShiftedPowNat x b 1) *
        (shiftedPowNat z b 1 / dualShiftedPowNat z b 1)) / (1 - x * z) := by
  simp only [Finset.sum_range_one, zero_add, shiftedPowNat_zero,
    shiftedPowNat_one, dualShiftedPowNat_one]
  norm_num

/-- **Erratum (§5.1, L1668, Example `(4,2,2)/(1,1)`)**: the printed diagonal weight
$s_{(1,1)/(1,1);a,b}(x, y)$ writes denominator $1 + b_1 y$ instead of $1 - b_1 x$. At $b_1 = 1/2$,
$b_{-1} = b_0 = 0$, $x = 1$, $y = 0$, the true value is $2 \neq 1$. -/
theorem erratum_example_422_11_diag_ne :
    let a : ℤ → ℚ := fun _ ↦ 0
    let b : ℤ → ℚ := fun k ↦ if k = 1 then 1 / 2 else 0
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    ffSchur a b ![1] ![0] μ μ ≠
      ((1 - b (-1) * 1) / (1 + b (-1) * 0)) * ((1 + b 1 * 0) / (1 + b 1 * 0)) := by
  dsimp only
  rw [ffSchur_example_self (a := fun _ ↦ (0 : ℚ)) (b := fun k ↦ if k = 1 then 1 / 2 else 0)
    (x := 1) (y := 0)]
  · norm_num
  · intro k hk; rcases k with _ | _ | _ | k <;> (try omega) <;> norm_num
  · intro k hk; rcases k with _ | _ | _ | k <;> (try omega) <;> norm_num

/-- **Erratum (§5.1, L1685, Hook example)**: the printed formula writes $(y \mid a, b)^q$ instead
of $(y \mid a', b')^q$. For $(0 \mid 1)$, $a_0 = 2$, $a_1 = 0$, $b = 0$, $x = 0$, $y = 1$, the true
value is $(0 + 1)(1 + 2) = 3$, whereas using $(y \mid a, b)^1 = 1 - 0 = 1$ gives $1 \neq 3$. -/
theorem erratum_hook_example_uses_dual_seq :
    let a : ℤ → ℚ := fun k ↦ if k = 0 then 2 else 0
    let b : ℤ → ℚ := fun _ ↦ 0
    ffSchur a b ![0] ![1] ⊥ (hookDiagram 0 1) ≠
      ((1 - dualSeq a 2 * dualSeq b 2) / (1 - dualSeq b 2 * 1)) *
        ((0 + 1) / (1 - b 1 * 0)) * doubleShiftedPow 0 a b 0 * doubleShiftedPow 1 a b 1 := by
  dsimp only
  rw [ffSchur_one_hook (a := fun k ↦ if k = 0 then (2 : ℚ) else 0) (b := fun _ ↦ 0)
    (x := 0) (y := 1) 0 1 (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)]
  simp only [Nat.cast_zero, doubleShiftedPow_def, shiftedPow_ofNat,
    dualShiftedPow_ofNat, shiftedPowNat_one, dualShiftedPowNat_one, dualSeq_apply]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, shiftedPow_ofNat, dualShiftedPow_ofNat,
    shiftedPowNat_one, dualShiftedPowNat_one]
  norm_num

/-- **Erratum (§4, L1359, `finNormOpBHat`)**: the printed normalization denominator for
$\widehat{\mathcal{B}}(x, y)$ writes $(x; b)^m = \prod_{k=1}^m (1 - b_k x)$ instead of
$(x \mid b)^m = \prod_{k=1}^m (x - b_k)$. At $a = 0$, $b = 1$, $x = 2$, $y = 0$, $n = 1$,
$c_1 = 0$, $c_2 = 1$, $\lambda = \mu = \emptyset$, the printed ratio fails to stabilize: it
evaluates to $+2$ at $m = 2$ and $-2$ at $m = 3$, whereas the corrected `finNormOpBHat` stabilizes
at $+2$. -/
theorem erratum_finNormOpBHat_fails_stabilize :
    let a : ℤ → ℚ := fun _ ↦ 0
    let b : ℤ → ℚ := fun _ ↦ 1
    let printed (m : ℕ) : ℚ :=
      dualOpB (windowSeq 1 m a) (windowSeq 1 m b) 2 0
          (windowState 1 m 0 ⊥) (windowState 1 m 1 ⊥) /
        (dualShiftedPowNat (0 : ℚ) (dualSeq a) 1 * dualShiftedPowNat (2 : ℚ) b m)
    printed 2 ≠ printed 3 := by
  dsimp only
  have h2 : dualOpB (windowSeq 1 2 (fun _ ↦ (0 : ℚ))) (windowSeq 1 2 (fun _ ↦ 1)) 2 0
      (windowState 1 2 0 ⊥) (windowState 1 2 1 ⊥) = 2 := by
    have hws0 : windowState 1 2 0 ⊥ = ![true, false, false] := by
      ext k; fin_cases k <;> simp
    have hws1 : windowState 1 2 1 ⊥ = ![true, true, false] := by
      ext k; fin_cases k <;> simp
    rw [dualOpB_def, dualOpM_def, hws0, hws1]
    simp only [rowTransferOp_succ, rowTransferOp_zero, Fintype.sum_bool, windowSeq_apply,
      Function.comp_apply, Fin.last]
    simp [dualVertexWeight_eq_zero_of_ne_sum]
    norm_num
  have h3 : dualOpB (windowSeq 1 3 (fun _ ↦ (0 : ℚ))) (windowSeq 1 3 (fun _ ↦ 1)) 2 0
      (windowState 1 3 0 ⊥) (windowState 1 3 1 ⊥) = 2 := by
    have hws0 : windowState 1 3 0 ⊥ = ![true, false, false, false] := by
      ext k; fin_cases k <;> simp
    have hws1 : windowState 1 3 1 ⊥ = ![true, true, false, false] := by
      ext k; fin_cases k <;> simp
    rw [dualOpB_def, dualOpM_def, hws0, hws1]
    simp only [rowTransferOp_succ, rowTransferOp_zero, Fintype.sum_bool, windowSeq_apply,
      Function.comp_apply, Fin.last]
    simp [dualVertexWeight_eq_zero_of_ne_sum]
    norm_num
  rw [h2, h3]
  simp only [dualShiftedPowNat_def, Finset.prod_range_succ, Finset.prod_range_zero, dualSeq_apply]
  norm_num

/-- **Erratum (§5.2, L1778 & L1786, inverted normalization factor breaks Jacobi–Trudi)**:
the paper writes $\widetilde{s}^{(d)}_{\lambda/\mu} = \prod_{i=1}^n \prod_{j=1}^d
\frac{1 - b_{-j+1} x_i}{1 + b_{-j+1} y_i} s_{\lambda/\mu}$. For $n = d = 1$,
$\lambda = \mu = (1)$, $a = 0$, $b_0 = 1/2$, $b_1 = 1/3$, $b_k = 0$ ($k \notin \{0, 1\}$),
$x_0 = 1$, $y_0 = 0$, the paper's printed normalization gives LHS $= 3/8$, whereas the
$1 \times 1$ Jacobi–Trudi RHS $\det[\tau^{1} \widetilde{s}^{(1)}_{(0)}] = 2/3 \neq 3/8$. -/
theorem erratum_normFactor_inverted :
    let a : ℤ → ℚ := fun _ ↦ 0
    let b : ℤ → ℚ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 0
    let x : Fin 1 → ℚ := ![1]
    let y : Fin 1 → ℚ := ![0]
    let paperNorm (a' b' : ℤ → ℚ) (μ lam : YoungDiagram) : ℚ :=
      (∏ i : Fin 1, ∏ j ∈ Finset.range 1,
        (1 - b' (-(j : ℤ)) * x i) / (1 + b' (-(j : ℤ)) * y i)) * ffSchur a' b' x y μ lam
    paperNorm a b (rowDiagram 1) (rowDiagram 1) ≠
      Matrix.det (Matrix.of fun _ _ : Fin 1 ↦
        paperNorm (shiftSeq 1 a) (shiftSeq 1 b) ⊥ (rowDiagram 0)) := by
  dsimp only
  have hjt := jacobi_trudi (a := fun _ ↦ (0 : ℚ))
    (b := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 0)
    (x := ![1]) (y := ![0]) (d := 1) (μ := rowDiagram 1) (lam := rowDiagram 1)
    (by simp [colLen_rowDiagram])
    (fun i q ↦ by
      fin_cases i; dsimp only [Matrix.cons_val_zero]; by_cases h0 : q = 0 <;>
        by_cases h1' : q = 1 <;> simp [h0, h1'])
    (fun i q ↦ by
      fin_cases i; dsimp only [Matrix.cons_val_zero]; by_cases h0 : q = 0 <;>
        by_cases h1' : q = 1 <;> simp [h0, h1'] <;> norm_num)
  have hbot : ffSchur (shiftSeq 1 fun _ ↦ (0 : ℚ))
      (shiftSeq 1 fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 0)
      ![1] ![0] ⊥ ⊥ = 1 :=
    ffSchur_bot_bot _ _ _ _ (fun i ↦ by fin_cases i; norm_num [shiftSeq_apply])
      (fun i ↦ by fin_cases i; norm_num [shiftSeq_apply])
  have hself : ffSchur (fun _ ↦ (0 : ℚ))
      (fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 0)
      ![1] ![0] (rowDiagram 1) (rowDiagram 1) = 3 / 4 := by
    simp only [normFFSchur_def, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero,
      rowLen_rowDiagram, ↓reduceIte, sub_self, Int.toNat_zero, rowDiagram_zero,
      Nat.cast_one, Nat.cast_zero, add_zero, sub_zero, normFactor_one, colRatio_def,
      Fin.prod_univ_one, Matrix.cons_val_zero, shiftSeq_apply, hbot, mul_one] at hjt
    norm_num at hjt
    rw [ffSchur_one, ite_eq_left le_rfl]
    dsimp only [Matrix.cons_val_zero]
    linarith
  rw [rowDiagram_zero, hbot, hself]
  simp only [Matrix.det_fin_one, Matrix.of_apply, Fin.prod_univ_one, Finset.prod_range_one,
    Nat.cast_zero, neg_zero, Matrix.cons_val_zero, shiftSeq_apply, zero_add]
  norm_num

/-- **Erratum (§5.2, L1874, box specialization)**: the printed formula for $[n^n]$ omits the
positive-column denominator $\prod_{i,j}(1 - b_j x_i)$. At $n = 1$, $a = 0$, $b_1 = 1/2$,
$b_k = 0$ ($k \neq 1$), $x_0 = 1$, $y_0 = 0$, `normFFSchur` is $2$, whereas the printed RHS
$(x_0 + y_0)(1 - a'_1 b'_1) = 1 \neq 2$. -/
theorem erratum_box_omits_pos_denominator :
    let a : ℤ → ℚ := fun _ ↦ 0
    let b : ℤ → ℚ := fun k ↦ if k = 1 then 1 / 2 else 0
    let x : Fin 1 → ℚ := ![1]
    let y : Fin 1 → ℚ := ![0]
    normFFSchur a b x y 1 ⊥ (boxDiagram 1 1) ≠
      (x 0 + y 0) * (1 - dualSeq a 1 * dualSeq b 1) := by
  dsimp only
  rw [normFFSchur_boxDiagram]
  · simp only [Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero, zero_add, neg_zero,
      dualSeq_apply, Matrix.cons_val_zero]
    norm_num
  · intro _ q; by_cases h : q = 1 <;> simp [h]
  · intro _ q; by_cases h : q = 1 <;> simp [h]; norm_num

/-- **Erratum (§5.3, L1971, `ex:p0q0`)**: the displayed formula for $s_{(1)}$ flips the signs of
$x_i b_1$ and $y_i b_1$ relative to L1967. At $n = 1$, $a = 0$, $b_0 = 0$, $b_1 = 1$, $x_0 = 0$,
$y_0 = 1$, true $s_{(1)} = 1$, while L1971 gives $-1 \neq 1$. -/
theorem erratum_ex_p0q0_flipped_signs :
    let a : ℤ → ℚ := fun _ ↦ 0
    let b : ℤ → ℚ := fun k ↦ if k = 1 then 1 else 0
    let x : Fin 1 → ℚ := ![0]
    let y : Fin 1 → ℚ := ![1]
    ffSchur a b x y ⊥ (hook 0 0) ≠
      ((1 - a 0 * b 0) / (b 1 - b 0)) *
        ((((1 - y 0 * b 1) / (1 + x 0 * b 1)) * ((1 - x 0 * b 0) / (1 + y 0 * b 0))) - 1) := by
  dsimp only
  have h1 : hook 0 0 = hookDiagram 0 0 := by
    ext ⟨i, j⟩
    change (i, j) ∈ hook 0 0 ↔ (i, j) ∈ hookDiagram 0 0
    rw [mem_hook_iff, mem_hookDiagram_iff]
  rw [h1, ffSchur_one_hook _ _ _ _ 0 0
    (fun k hk ↦ by rcases k with _ | _ | k <;> (try omega) <;> norm_num)
    (fun k hk ↦ by rcases k with _ | _ | k <;> (try omega) <;> norm_num)]
  simp only [Nat.cast_zero, doubleShiftedPow_zero, dualSeq_apply, Matrix.cons_val_zero]
  norm_num

/-- **Erratum (§5.3, L1986, `lem:genseriesforhande`)**: the printed elementary generating series
includes a spurious factor $(1 - a_k b_k)/(1 - a_1 b_1)$ (which should be $1$). At $n = 1$,
$a_2 = 2$, $b_2 = 1/4$, $b_{-1} = 1/2$ (all other $a_k, b_k = 0$), $x = (0)$, $y = (1)$,
$w = b'_2 = -1/2$, the series terminates after $k = 2$ (with $e_1 = 1$, $e_2 = 2/3$); the true
identity (`genseries_ffElem`) gives $1 - 1/2 + 1/6 = 2/3 = \mathrm{RHS}$, whereas multiplying by
the printed factor $(1 - a_k b_k)/(1 - a_1 b_1)$ gives $7/12 \neq 2/3$. -/
theorem erratum_genseries_elem_spurious_factor :
    let a : ℤ → ℚ := fun k ↦ if k = 2 then 2 else 0
    let b : ℤ → ℚ := fun k ↦ if k = 2 then 1 / 4 else if k = -1 then 1 / 2 else 0
    let x : Fin 1 → ℚ := ![0]
    let y : Fin 1 → ℚ := ![1]
    let w : ℚ := -1 / 2
    1 + (∑ k ∈ Finset.range 2,
      ffElem a b x y (k + 1) *
        ((1 - a ((k : ℤ) + 1) * b ((k : ℤ) + 1)) / (1 - a 1 * b 1)) *
        (shiftedPowNat w (shiftSeq (-1) (dualSeq b)) (k + 1) /
          dualShiftedPowNat w (dualSeq a) (k + 1))) ≠
      ∏ i : Fin 1, ((1 + x i * w) / (1 - y i * w)) * ((1 + y i * b 1) / (1 - x i * b 1)) := by
  dsimp only
  have he1 : ffElem (fun k ↦ if k = 2 then (2 : ℚ) else 0)
      (fun k ↦ if k = 2 then 1 / 4 else if k = -1 then 1 / 2 else 0) ![0] ![1] 1 = 1 := by
    rw [ffElem_succ]
    have h1 : hook 0 0 = hookDiagram 0 0 := by
      ext ⟨i, j⟩; change (i, j) ∈ hook 0 0 ↔ (i, j) ∈ hookDiagram 0 0
      rw [mem_hook_iff, mem_hookDiagram_iff]
    rw [h1, ffSchur_one_hook _ _ _ _ 0 0
      (fun k hk ↦ by rcases k with _ | _ | k <;> (try omega) <;> norm_num)
      (fun k hk ↦ by rcases k with _ | _ | k <;> (try omega) <;> norm_num)]
    simp only [Nat.cast_zero, doubleShiftedPow_zero, dualSeq_apply]
    norm_num
  have he2 : ffElem (fun k ↦ if k = 2 then (2 : ℚ) else 0)
      (fun k ↦ if k = 2 then 1 / 4 else if k = -1 then 1 / 2 else 0) ![0] ![1] 2 = 2 / 3 := by
    rw [ffElem_succ]
    have h2 : hook 0 1 = hookDiagram 0 1 := by
      ext ⟨i, j⟩; change (i, j) ∈ hook 0 1 ↔ (i, j) ∈ hookDiagram 0 1
      rw [mem_hook_iff, mem_hookDiagram_iff]
    rw [h2, ffSchur_one_hook _ _ _ _ 0 1
      (fun k hk ↦ by rcases k with _ | _ | _ | k <;> (try omega) <;> norm_num)
      (fun k hk ↦ by rcases k with _ | _ | k <;> (try omega) <;> norm_num)]
    simp only [Nat.cast_zero, doubleShiftedPow_def, shiftedPow_zero, dualShiftedPow_zero,
      shiftedPow_ofNat, dualShiftedPow_ofNat, shiftedPowNat_one, dualShiftedPowNat_one,
      dualSeq_apply]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he1, he2,
    shiftedPowNat_def, dualShiftedPowNat_def, Finset.prod_range_succ, Finset.prod_range_zero,
    Fin.prod_univ_one, Matrix.cons_val_zero, shiftSeq_apply, dualSeq_apply]
  norm_num

end Papers.arxiv_2301_12110
