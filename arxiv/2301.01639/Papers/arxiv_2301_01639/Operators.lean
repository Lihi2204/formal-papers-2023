module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin

/-!
# Discrete Random Field Operators and Lamperti Bijection

This module develops the pathwise operator calculus on $\mathbb{Z}^N$-indexed random fields
(`(Fin N → ℤ) → Ω → ℝ`) underlying the autoregressive difference-equation characterization of
stationary discrete random fields:

1. **Discrete Lamperti Transformation**: forward exponential tilting `discreteLamperti`, inverse
   tilting `discreteLampertiInv`, and bundled bijection `discreteLampertiEquiv`.
2. **Square and Rectangular Increments & Previous Value**: unit-hypercube backward difference
   `squareIncrement`, arbitrary discrete rectangular increment `discreteRectInc`, $N$-dimensional
   box-telescoping and signed box decomposition into `squareIncrement` sums, and multi-parameter
   previous value `prevValue`.
3. **Weighted Previous-Value Inner Product & Box Sums**: nonzero binary multi-index type
   `NonzeroBinaryIndex`, parameter vector `thetaHat`, lagged field vector `prevVec`, inner product
   `weightedPrev`, key Lamperti–recursion identity `squareIncrement_discreteLamperti`, and finite
   box/lag summation operators `weightedBoxSum` and `lagBoxSum`.

## Main declarations

* `Papers.arxiv_2301_01639.discreteLamperti`,
  `Papers.arxiv_2301_01639.discreteLampertiInv`,
  `Papers.arxiv_2301_01639.discreteLampertiEquiv`,
  `Papers.arxiv_2301_01639.discreteLampertiInv_discreteLamperti`,
  `Papers.arxiv_2301_01639.discreteLamperti_discreteLampertiInv`
* `Papers.arxiv_2301_01639.squareIncrement`,
  `Papers.arxiv_2301_01639.squareIncrement_zero_dim`,
  `Papers.arxiv_2301_01639.squareIncrement_two`, `Papers.arxiv_2301_01639.discreteRectInc`,
  `Papers.arxiv_2301_01639.discreteRectInc_sub_one_eq_squareIncrement`,
  `Papers.arxiv_2301_01639.sum_piFinset_Icc_squareIncrement`,
  `Papers.arxiv_2301_01639.discreteRectInc_shift_eq_sum_squareIncrement`,
  `Papers.arxiv_2301_01639.discreteRectInc_eq_sum_squareIncrement`,
  `Papers.arxiv_2301_01639.prevValue`, `Papers.arxiv_2301_01639.prevValue_eq_sum_nonzero`,
  `Papers.arxiv_2301_01639.prevValue_two`
* `Papers.arxiv_2301_01639.NonzeroBinaryIndex`,
  `Papers.arxiv_2301_01639.card_nonzeroBinaryIndex`,
  `Papers.arxiv_2301_01639.thetaHat`, `Papers.arxiv_2301_01639.prevVec`,
  `Papers.arxiv_2301_01639.weightedPrev`,
  `Papers.arxiv_2301_01639.weightedPrev_eq_sum`, `Papers.arxiv_2301_01639.weightedPrev_two`,
  `Papers.arxiv_2301_01639.squareIncrement_discreteLamperti`,
  `Papers.arxiv_2301_01639.weightedBoxSum`,
  `Papers.arxiv_2301_01639.weightedBoxSum_eq_discreteRectInc_discreteLamperti`,
  `Papers.arxiv_2301_01639.lagBoxSum`,
  `Papers.arxiv_2301_01639.exp_neg_mul_weightedBoxSum_eq_lagBoxSum`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{defi:lamperti}` (discrete Lamperti transformation $\mathcal{L}_\Theta$ and inverse
    $\mathcal{L}_\Theta^{-1}$): `Papers.arxiv_2301_01639.discreteLamperti`,
    `Papers.arxiv_2301_01639.discreteLampertiInv`,
    `Papers.arxiv_2301_01639.discreteLampertiEquiv`.
  * `\label{eq:increments}`, `\label{rem:connection}` (square increment $\Delta_t X$, discrete
    rectangular increments, box telescoping, and previous value $X_t^-$):
    `Papers.arxiv_2301_01639.squareIncrement`, `Papers.arxiv_2301_01639.squareIncrement_two`,
    `Papers.arxiv_2301_01639.discreteRectInc`,
    `Papers.arxiv_2301_01639.sum_piFinset_Icc_squareIncrement`,
    `Papers.arxiv_2301_01639.discreteRectInc_shift_eq_sum_squareIncrement`,
    `Papers.arxiv_2301_01639.prevValue`, `Papers.arxiv_2301_01639.prevValue_eq_sum_nonzero`,
    `Papers.arxiv_2301_01639.prevValue_two`.
  * `\label{defi:inner2}`, `\label{eq:innerproduct-2d}` (weighted previous-value inner product
    $\langle \hat{\Theta}, \hat{X}_t^- \rangle$, Lamperti–recursion identity, and truncated box/lag
    sums): `Papers.arxiv_2301_01639.NonzeroBinaryIndex`,
    `Papers.arxiv_2301_01639.card_nonzeroBinaryIndex`,
    `Papers.arxiv_2301_01639.thetaHat`, `Papers.arxiv_2301_01639.prevVec`,
    `Papers.arxiv_2301_01639.weightedPrev`,
    `Papers.arxiv_2301_01639.weightedPrev_eq_sum`, `Papers.arxiv_2301_01639.weightedPrev_two`,
    `Papers.arxiv_2301_01639.squareIncrement_discreteLamperti`,
    `Papers.arxiv_2301_01639.weightedBoxSum`,
    `Papers.arxiv_2301_01639.weightedBoxSum_eq_discreteRectInc_discreteLamperti`,
    `Papers.arxiv_2301_01639.lagBoxSum`,
    `Papers.arxiv_2301_01639.exp_neg_mul_weightedBoxSum_eq_lagBoxSum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter Matrix

/-! ### 1. Discrete Lamperti transformation -/

section DiscreteLamperti

variable {N : ℕ} {Ω : Type*}

/-- The **discrete Lamperti transformation** $\mathcal{L}_\Theta$ on $\mathbb{Z}^N$-indexed fields,
mapping $X$ to $(t, \omega) \mapsto \exp(\sum_l t_l \Theta_l)\, X_t(\omega)$. -/
noncomputable def discreteLamperti (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  Real.exp (∑ l, (t l : ℝ) * Θ l) * X t ω

/-- Definitional expansion of `discreteLamperti`. -/
theorem discreteLamperti_def (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ) :
    discreteLamperti Θ X = fun t ω ↦ Real.exp (∑ l, (t l : ℝ) * Θ l) * X t ω := rfl

/-- Pointwise evaluation formula for `discreteLamperti`. -/
@[simp, grind =]
theorem discreteLamperti_apply (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    discreteLamperti Θ X t ω = Real.exp (∑ l, (t l : ℝ) * Θ l) * X t ω := rfl

/-- The **inverse discrete Lamperti transformation** $\mathcal{L}_\Theta^{-1}$ on
$\mathbb{Z}^N$-indexed fields, mapping $Y$ to
$(t, \omega) \mapsto \exp(-\sum_l t_l \Theta_l)\, Y_t(\omega)$. -/
noncomputable def discreteLampertiInv (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * Y t ω

/-- Definitional expansion of `discreteLampertiInv`. -/
theorem discreteLampertiInv_def (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ) :
    discreteLampertiInv Θ Y = fun t ω ↦ Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * Y t ω := rfl

/-- Pointwise evaluation formula for `discreteLampertiInv`. -/
@[simp, grind =]
theorem discreteLampertiInv_apply (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    discreteLampertiInv Θ Y t ω = Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * Y t ω := rfl

/-- Left-inverse identity $\mathcal{L}_\Theta^{-1}(\mathcal{L}_\Theta X) = X$. -/
@[simp]
theorem discreteLampertiInv_discreteLamperti (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ) :
    discreteLampertiInv Θ (discreteLamperti Θ X) = X := by
  ext t ω
  rw [discreteLampertiInv_apply, discreteLamperti_apply, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- Right-inverse identity $\mathcal{L}_\Theta(\mathcal{L}_\Theta^{-1} Y) = Y$. -/
@[simp]
theorem discreteLamperti_discreteLampertiInv (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ) :
    discreteLamperti Θ (discreteLampertiInv Θ Y) = Y := by
  ext t ω
  rw [discreteLamperti_apply, discreteLampertiInv_apply, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

/-- Bundled bijection on $\mathbb{Z}^N$-indexed fields induced by `discreteLamperti` and
`discreteLampertiInv`. -/
noncomputable def discreteLampertiEquiv (Θ : Fin N → ℝ) :
    ((Fin N → ℤ) → Ω → ℝ) ≃ ((Fin N → ℤ) → Ω → ℝ) where
  toFun := discreteLamperti Θ
  invFun := discreteLampertiInv Θ
  left_inv := discreteLampertiInv_discreteLamperti Θ
  right_inv := discreteLamperti_discreteLampertiInv Θ

/-- Forward evaluation of `discreteLampertiEquiv`. -/
@[simp]
theorem discreteLampertiEquiv_apply (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ) :
    discreteLampertiEquiv Θ X = discreteLamperti Θ X := rfl

/-- Inverse evaluation of `discreteLampertiEquiv`. -/
@[simp]
theorem discreteLampertiEquiv_symm_apply (Θ : Fin N → ℝ) (Y : (Fin N → ℤ) → Ω → ℝ) :
    (discreteLampertiEquiv Θ).symm Y = discreteLampertiInv Θ Y := rfl

end DiscreteLamperti

/-! ### 2. Square increment, discrete rectangular increment, box telescoping & previous value -/

section Increments

variable {N : ℕ} {Ω : Type*}

/-- The **square increment** $\Delta_t X = \sum_{i \in \{0,1\}^N} (-1)^{\sum_l i_l} X_{t - i}$ of a
$\mathbb{Z}^N$-indexed field $X$ at $t$. -/
def squareIncrement (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * X (fun l ↦ t l - (i l : ℤ)) ω

/-- Definitional expansion of `squareIncrement`. -/
theorem squareIncrement_def (X : (Fin N → ℤ) → Ω → ℝ) :
    squareIncrement X = fun t ω ↦
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * X (fun l ↦ t l - (i l : ℤ)) ω := rfl

/-- Pointwise evaluation formula for `squareIncrement`. -/
@[grind =]
theorem squareIncrement_apply (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    squareIncrement X t ω =
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * X (fun l ↦ t l - (i l : ℤ)) ω := rfl

/-- In dimension $N = 0$, the square increment reduces to evaluation at $t$. -/
@[simp]
theorem squareIncrement_zero_dim (X : (Fin 0 → ℤ) → Ω → ℝ) (t : Fin 0 → ℤ) (ω : Ω) :
    squareIncrement X t ω = X t ω := by
  rw [squareIncrement_apply, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul]
  congr 1
  ext l
  exact Fin.elim0 l

private lemma sum_fin_two_pi {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ i : Fin 2 → Fin 2, f i = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← (Fin.consEquiv fun _ : Fin 1 ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← (Fin.consEquiv fun _ : Fin 1 ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_unique, Fin.consEquiv_apply]
  have hc (a b : Fin 2) (u : Fin 0 → Fin 2) :
      Fin.cons (α := fun _ ↦ Fin 2) a (Fin.cons (α := fun _ ↦ Fin 2) b u) = ![a, b] := by
    ext l; exact Fin.cases rfl (fun l' ↦ Fin.cases rfl (fun i ↦ Fin.elim0 i) l') l
  simp only [hc, add_assoc]

private lemma vecTwo_sub_binary (t₁ t₂ : ℤ) (a b : Fin 2) :
    (fun l : Fin 2 ↦ (![t₁, t₂] l : ℤ) - ((![a, b] : Fin 2 → Fin 2) l : ℤ)) =
      ![t₁ - (a : ℤ), t₂ - (b : ℤ)] := by
  ext l
  match l with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Explicit two-dimensional expansion of `squareIncrement`:
$\Delta_{(t_1, t_2)} X = X_{t_1, t_2} + X_{t_1 - 1, t_2 - 1} - X_{t_1 - 1, t_2} -
X_{t_1, t_2 - 1}$. -/
theorem squareIncrement_two (X : (Fin 2 → ℤ) → Ω → ℝ) (t₁ t₂ : ℤ) (ω : Ω) :
    squareIncrement X ![t₁, t₂] ω =
      X ![t₁, t₂] ω + X ![t₁ - 1, t₂ - 1] ω - X ![t₁ - 1, t₂] ω - X ![t₁, t₂ - 1] ω := by
  rw [squareIncrement_apply, sum_fin_two_pi]
  simp only [vecTwo_sub_binary, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero]
  ring

/-- The **discrete rectangular increment** of a $\mathbb{Z}^N$-indexed field $X$ over the corners
determined by $a, b \in \mathbb{Z}^N$:
$\sum_{i \in \{0,1\}^N} (-1)^{\sum_l i_l} X_{\mathrm{ite}(i = 0, b, a)}$. -/
def discreteRectInc (X : (Fin N → ℤ) → Ω → ℝ) (a b : Fin N → ℤ) (ω : Ω) : ℝ :=
  ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
    X (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω

/-- Definitional expansion of `discreteRectInc`. -/
theorem discreteRectInc_def (X : (Fin N → ℤ) → Ω → ℝ) (a b : Fin N → ℤ) :
    discreteRectInc X a b = fun ω ↦
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        X (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω := rfl

/-- Pointwise evaluation formula for `discreteRectInc`. -/
@[grind =]
theorem discreteRectInc_apply (X : (Fin N → ℤ) → Ω → ℝ) (a b : Fin N → ℤ) (ω : Ω) :
    discreteRectInc X a b ω =
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        X (fun l ↦ if (i l : ℕ) = 0 then b l else a l) ω := rfl

/-- Over the unit box $[t - 1, t]$, `discreteRectInc` coincides with `squareIncrement`. -/
theorem discreteRectInc_sub_one_eq_squareIncrement (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    discreteRectInc X (fun l ↦ t l - 1) t ω = squareIncrement X t ω := by
  rw [discreteRectInc_apply, squareIncrement_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ext l
  match i l with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp

private lemma sum_Icc_sub_one_telescope (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (g k - g (k - 1)) = g b - g a := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hle : a ≤ a + (n : ℤ) := by omega
    have hmem : a + ↑(n + 1) ∉ Finset.Icc (a + 1) (a + (n : ℤ)) := by
      simp only [Finset.mem_Icc]
      omega
    have hins : Finset.Icc (a + 1) (a + ↑(n + 1)) =
        insert (a + ↑(n + 1)) (Finset.Icc (a + 1) (a + (n : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem, ih hle]
    have hpred : a + ↑(n + 1) - 1 = a + (n : ℤ) := by omega
    rw [hpred]
    ring

private lemma discreteRectInc_succ (X : (Fin (N + 1) → ℤ) → Ω → ℝ)
    (a b : Fin (N + 1) → ℤ) (ω : Ω) :
    discreteRectInc X a b ω =
      discreteRectInc (fun u ω' ↦ X (Fin.cons (b 0) u) ω') (Fin.tail a) (Fin.tail b) ω -
        discreteRectInc (fun u ω' ↦ X (Fin.cons (a 0) u) ω') (Fin.tail a) (Fin.tail b) ω := by
  rw [discreteRectInc_apply, ← (Fin.consEquiv fun _ : Fin (N + 1) ↦ Fin 2).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, discreteRectInc_apply, discreteRectInc_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hexp : (∑ l : Fin (N + 1), (Fin.cons (α := fun _ ↦ Fin 2) 0 i' l : ℕ)) =
        ∑ l : Fin N, (i' l : ℕ) := by rw [Fin.sum_univ_succ]; simp
    have harg : (fun l : Fin (N + 1) ↦
        if (Fin.cons (α := fun _ ↦ Fin 2) 0 i' l : ℕ) = 0 then b l else a l) =
        Fin.cons (b 0) (fun l : Fin N ↦ if (i' l : ℕ) = 0 then Fin.tail b l else Fin.tail a l) := by
      ext l; refine Fin.cases ?_ ?_ l <;> simp [Fin.tail]
    rw [Fin.consEquiv_apply, hexp, harg]
  · refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hexp : (∑ l : Fin (N + 1), (Fin.cons (α := fun _ ↦ Fin 2) 1 i' l : ℕ)) =
        1 + ∑ l : Fin N, (i' l : ℕ) := by rw [Fin.sum_univ_succ]; simp
    have harg : (fun l : Fin (N + 1) ↦
        if (Fin.cons (α := fun _ ↦ Fin 2) 1 i' l : ℕ) = 0 then b l else a l) =
        Fin.cons (a 0) (fun l : Fin N ↦ if (i' l : ℕ) = 0 then Fin.tail b l else Fin.tail a l) := by
      ext l; refine Fin.cases ?_ ?_ l <;> simp [Fin.tail]
    rw [Fin.consEquiv_apply, hexp, harg, pow_add, pow_one, neg_one_mul, neg_mul]

private lemma squareIncrement_succ (X : (Fin (N + 1) → ℤ) → Ω → ℝ)
    (j : Fin (N + 1) → ℤ) (ω : Ω) :
    squareIncrement X j ω =
      squareIncrement (fun u ω' ↦ X (Fin.cons (j 0) u) ω') (Fin.tail j) ω -
        squareIncrement (fun u ω' ↦ X (Fin.cons (j 0 - 1) u) ω') (Fin.tail j) ω := by
  rw [← discreteRectInc_sub_one_eq_squareIncrement, discreteRectInc_succ]
  exact congrArg₂ (· - ·)
    (discreteRectInc_sub_one_eq_squareIncrement _ (Fin.tail j) ω)
    (discreteRectInc_sub_one_eq_squareIncrement _ (Fin.tail j) ω)

/-- **$N$-dimensional discrete box-telescoping identity**: for $a, b \in \mathbb{Z}^N$ with
$a_l \le b_l$ in every coordinate, summing `squareIncrement X` over the integer box
$\prod_l [a_l + 1, b_l]$ recovers `discreteRectInc X a b`. -/
theorem sum_piFinset_Icc_squareIncrement (X : (Fin N → ℤ) → Ω → ℝ) {a b : Fin N → ℤ}
    (ha : ∀ l, a l ≤ b l) (ω : Ω) :
    ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (a l + 1) (b l)), squareIncrement X j ω =
      discreteRectInc X a b ω := by
  induction N with
  | zero =>
    rw [discreteRectInc_apply, Fintype.sum_unique]
    have huniq : Fintype.piFinset (fun l : Fin 0 ↦ Finset.Icc (a l + 1) (b l)) = {default} := by
      ext j
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ by ext l; exact Fin.elim0 l, fun _ l ↦ Fin.elim0 l⟩
    rw [huniq, Finset.sum_singleton, squareIncrement_zero_dim]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul]
    congr 1; ext l; exact Fin.elim0 l
  | succ N ih =>
    let S₀ : Finset ℤ := Finset.Icc (a 0 + 1) (b 0)
    let S' : Finset (Fin N → ℤ) :=
      Fintype.piFinset fun l : Fin N ↦ Finset.Icc (Fin.tail a l + 1) (Fin.tail b l)
    have hbij :
        ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (a l + 1) (b l)), squareIncrement X j ω =
          ∑ k ∈ S₀, ∑ j' ∈ S', squareIncrement X (Fin.cons k j') ω := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun j _ ↦ (j 0, Fin.tail j)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Fintype.mem_piFinset] at hj
        exact Finset.mem_product.mpr ⟨hj 0, Fintype.mem_piFinset.mpr fun l ↦ hj l.succ⟩
      · intro j₁ _ j₂ _ heq
        rw [Prod.mk.injEq] at heq
        ext l; exact Fin.cases heq.1 (fun l' ↦ congrFun heq.2 l') l
      · intro p hp
        rw [Finset.mem_product] at hp
        refine ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun l ↦ ?_, by simp⟩
        refine Fin.cases ?_ ?_ l
        · simpa [S₀] using hp.1
        · intro l'; simpa [Fin.tail] using Fintype.mem_piFinset.mp hp.2 l'
      · intro j _; rw [Fin.cons_self_tail]
    rw [hbij]
    have hstep (k : ℤ) :
        ∑ j' ∈ S', squareIncrement X (Fin.cons k j') ω =
          discreteRectInc (fun u ω' ↦ X (Fin.cons k u) ω') (Fin.tail a) (Fin.tail b) ω -
            discreteRectInc (fun u ω' ↦ X (Fin.cons (k - 1) u) ω') (Fin.tail a) (Fin.tail b) ω := by
      have hcongr : ∀ j' ∈ S', squareIncrement X (Fin.cons k j') ω =
          squareIncrement (fun u ω' ↦ X (Fin.cons k u) ω') j' ω -
            squareIncrement (fun u ω' ↦ X (Fin.cons (k - 1) u) ω') j' ω := by
        intro j' _; simpa using squareIncrement_succ X (Fin.cons k j') ω
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib]
      dsimp only [S']
      rw [ih (fun u ω' ↦ X (Fin.cons k u) ω') (a := Fin.tail a) (b := Fin.tail b)
          (fun l ↦ ha l.succ),
        ih (fun u ω' ↦ X (Fin.cons (k - 1) u) ω') (a := Fin.tail a) (b := Fin.tail b)
          (fun l ↦ ha l.succ)]
    simp_rw [hstep]
    rw [sum_Icc_sub_one_telescope
      (fun k ↦ discreteRectInc (fun u ω' ↦ X (Fin.cons k u) ω') (Fin.tail a) (Fin.tail b) ω)
      (ha 0), ← discreteRectInc_succ]

private def finTwoFlip : Fin 2 ≃ Fin 2 where
  toFun c := ⟨1 - c.1, by omega⟩
  invFun c := ⟨1 - c.1, by omega⟩
  left_inv c := by ext; simp; omega
  right_inv c := by ext; simp; omega

/-- **Signed shifted-box decomposition of `discreteRectInc`**: for arbitrary corners
$a, b \in \mathbb{Z}^N$ and any shift $s \in \mathbb{Z}^N$ (without assuming $a_l \le b_l$), the
shifted rectangular increment `discreteRectInc X (a + s) (b + s)` equals the orientation-signed sum
of shifted unit-cube increments `squareIncrement X (j + s)` over
$\prod_l [\min(a_l, b_l) + 1, \max(a_l, b_l)]$. -/
theorem discreteRectInc_shift_eq_sum_squareIncrement (X : (Fin N → ℤ) → Ω → ℝ)
    (a b s : Fin N → ℤ) (ω : Ω) :
    discreteRectInc X (a + s) (b + s) ω =
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (min (a l) (b l) + 1) (max (a l) (b l))),
        (∏ l : Fin N, if a l ≤ b l then (1 : ℝ) else -1) * squareIncrement X (j + s) ω := by
  let a' : Fin N → ℤ := fun l ↦ min (a l) (b l)
  let b' : Fin N → ℤ := fun l ↦ max (a l) (b l)
  let sgn : ℝ := ∏ l : Fin N, if a l ≤ b l then (1 : ℝ) else -1
  let φ : (Fin N → Fin 2) ≃ (Fin N → Fin 2) :=
    Equiv.piCongrRight fun l ↦ if a l ≤ b l then Equiv.refl (Fin 2) else finTwoFlip
  have hrect : discreteRectInc X (a + s) (b + s) ω =
      sgn * discreteRectInc X (a' + s) (b' + s) ω := by
    rw [discreteRectInc_apply, discreteRectInc_apply, ← φ.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (fun l ↦ if ((φ i l : ℕ) = 0) then (b + s) l else (a + s) l) =
        fun l ↦ if ((i l : ℕ) = 0) then (b' + s) l else (a' + s) l := by
      ext l
      simp only [φ, Equiv.piCongrRight_apply, Pi.map_apply, Pi.add_apply, a', b']
      by_cases hle : a l ≤ b l
      · rw [ite_eq_left hle, Equiv.refl_apply, min_eq_left hle, max_eq_right hle]
      · have hlt : b l ≤ a l := le_of_not_ge hle
        rw [ite_eq_right hle, min_eq_right hlt, max_eq_left hlt]
        change (if 1 - (i l : ℕ) = 0 then b l + s l else a l + s l) =
          if (i l : ℕ) = 0 then a l + s l else b l + s l
        have hlt2 := (i l).isLt
        rcases (by omega : (i l : ℕ) = 0 ∨ (i l : ℕ) = 1) with hi | hi <;> simp [hi]
    have hsign : (-1 : ℝ) ^ (∑ l, (φ i l : ℕ)) = sgn * (-1 : ℝ) ^ (∑ l, (i l : ℕ)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      simp only [φ, Equiv.piCongrRight_apply, Pi.map_apply]
      by_cases hle : a l ≤ b l
      · simp [hle]
      · rw [ite_eq_right hle, ite_eq_right hle]
        change (-1 : ℝ) ^ (1 - (i l : ℕ)) = -1 * (-1 : ℝ) ^ (i l : ℕ)
        have hlt2 := (i l).isLt
        rcases (by omega : (i l : ℕ) = 0 ∨ (i l : ℕ) = 1) with hi | hi <;>
          · rw [hi]; norm_num
    rw [hcoord, hsign, mul_assoc]
  rw [hrect, ← sum_piFinset_Icc_squareIncrement X
    (a := a' + s) (b := b' + s) (fun l ↦ by simp [a', b']) ω, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - s) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk ⊢
    intro l
    have hkl := hk l
    simp only [Finset.mem_Icc, Pi.add_apply, Pi.sub_apply, a', b'] at hkl ⊢
    omega
  · intro k₁ _ k₂ _ heq
    exact sub_left_inj.mp heq
  · intro j hj
    refine ⟨j + s, ?_, add_sub_cancel_right j s⟩
    rw [Fintype.mem_piFinset] at hj ⊢
    intro l
    have hjl := hj l
    simp only [Finset.mem_Icc, Pi.add_apply, a', b'] at hjl ⊢
    omega
  · intro k _
    rw [sub_add_cancel]

/-- **Signed box decomposition of `discreteRectInc`**: for any $a, b \in \mathbb{Z}^N$,
`discreteRectInc X a b` equals the orientation-signed sum of `squareIncrement X` over
$\prod_l [\min(a_l, b_l) + 1, \max(a_l, b_l)]$. -/
theorem discreteRectInc_eq_sum_squareIncrement (X : (Fin N → ℤ) → Ω → ℝ)
    (a b : Fin N → ℤ) (ω : Ω) :
    discreteRectInc X a b ω =
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (min (a l) (b l) + 1) (max (a l) (b l))),
        (∏ l : Fin N, if a l ≤ b l then (1 : ℝ) else -1) * squareIncrement X j ω := by
  simpa only [add_zero] using discreteRectInc_shift_eq_sum_squareIncrement X a b 0 ω

/-- The **previous value** $X_t^- = X_t - \Delta_t X$ of a $\mathbb{Z}^N$-indexed field $X$ at
$t$. -/
def prevValue (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  X t ω - squareIncrement X t ω

/-- Definitional expansion of `prevValue`. -/
theorem prevValue_def (X : (Fin N → ℤ) → Ω → ℝ) :
    prevValue X = fun t ω ↦ X t ω - squareIncrement X t ω := rfl

/-- Pointwise evaluation formula for `prevValue`. -/
@[grind =]
theorem prevValue_apply (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    prevValue X t ω = X t ω - squareIncrement X t ω := rfl

/-- Summation expansion of `prevValue` over nonzero binary multi-indices $i \in \{0,1\}^N \setminus
\{\mathbf{0}\}$. -/
theorem prevValue_eq_sum_nonzero (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    prevValue X t ω =
      ∑ i ∈ Finset.univ.erase (0 : Fin N → Fin 2),
        (-1 : ℝ) ^ (1 + ∑ l, (i l : ℕ)) * X (fun l ↦ t l - (i l : ℤ)) ω := by
  rw [prevValue_apply, squareIncrement_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2))]
  have hzero : (-1 : ℝ) ^ (∑ l, ((0 : Fin N → Fin 2) l : ℕ)) *
      X (fun l ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) ω = X t ω := by simp
  rw [hzero, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, pow_one, neg_one_mul, neg_mul]

/-- Explicit two-dimensional formula for `prevValue`:
$X_{t_1, t_2}^- = X_{t_1 - 1, t_2} + X_{t_1, t_2 - 1} - X_{t_1 - 1, t_2 - 1}$. -/
theorem prevValue_two (X : (Fin 2 → ℤ) → Ω → ℝ) (t₁ t₂ : ℤ) (ω : Ω) :
    prevValue X ![t₁, t₂] ω =
      X ![t₁ - 1, t₂] ω + X ![t₁, t₂ - 1] ω - X ![t₁ - 1, t₂ - 1] ω := by
  rw [prevValue_apply, squareIncrement_two]; ring

end Increments

/-! ### 3. Weighted previous-value inner product and weighted box sums -/

section WeightedPrev

variable {N : ℕ} {Ω : Type*}

/-- The subtype $\{i \in \{0, 1\}^N \mid i \neq 0\}$ of nonzero binary multi-indices of length
$N$. -/
abbrev NonzeroBinaryIndex (N : ℕ) : Type := {i : Fin N → Fin 2 // i ≠ 0}

/-- The number of nonzero binary multi-indices in $\{0,1\}^N \setminus \{0\}$ is $2^N - 1$. -/
theorem card_nonzeroBinaryIndex (N : ℕ) :
    Fintype.card (NonzeroBinaryIndex N) = 2 ^ N - 1 := by
  rw [Fintype.card_subtype_compl]; simp

/-- Parameter vector $\hat{\Theta}$ indexed by `NonzeroBinaryIndex N` with entries
$(-1)^{1 + \sum_l i_l} \exp(-\sum_l i_l \Theta_l)$. -/
noncomputable def thetaHat (Θ : Fin N → ℝ) (i : NonzeroBinaryIndex N) : ℝ :=
  (-1 : ℝ) ^ (1 + ∑ l, (i.1 l : ℕ)) * Real.exp (-(∑ l, (i.1 l : ℝ) * Θ l))

/-- Definitional expansion of `thetaHat`. -/
theorem thetaHat_def (Θ : Fin N → ℝ) :
    thetaHat Θ = fun i : NonzeroBinaryIndex N ↦
      (-1 : ℝ) ^ (1 + ∑ l, (i.1 l : ℕ)) * Real.exp (-(∑ l, (i.1 l : ℝ) * Θ l)) := rfl

/-- Pointwise evaluation formula for `thetaHat`. -/
@[simp, grind =]
theorem thetaHat_apply (Θ : Fin N → ℝ) (i : NonzeroBinaryIndex N) :
    thetaHat Θ i =
      (-1 : ℝ) ^ (1 + ∑ l, (i.1 l : ℕ)) * Real.exp (-(∑ l, (i.1 l : ℝ) * Θ l)) := rfl

/-- Lagged field vector $\hat{X}_t^-(\omega)$ indexed by `NonzeroBinaryIndex N` with entries
$X_{t - i}(\omega)$. -/
def prevVec (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) (i : NonzeroBinaryIndex N) : ℝ :=
  X (fun l ↦ t l - (i.1 l : ℤ)) ω

/-- Definitional expansion of `prevVec`. -/
theorem prevVec_def (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    prevVec X t ω = fun i : NonzeroBinaryIndex N ↦ X (fun l ↦ t l - (i.1 l : ℤ)) ω := rfl

/-- Pointwise evaluation formula for `prevVec`. -/
@[simp, grind =]
theorem prevVec_apply (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω)
    (i : NonzeroBinaryIndex N) :
    prevVec X t ω i = X (fun l ↦ t l - (i.1 l : ℤ)) ω := rfl

/-- Weighted previous-value inner product $\langle \hat{\Theta}, \hat{X}_t^- \rangle =
\mathrm{thetaHat}\,\Theta \bullet \mathrm{prevVec}\,X\,t\,\omega$. -/
noncomputable def weightedPrev (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  thetaHat Θ ⬝ᵥ prevVec X t ω

/-- Definitional expansion of `weightedPrev`. -/
theorem weightedPrev_def (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ) :
    weightedPrev Θ X = fun t ω ↦ thetaHat Θ ⬝ᵥ prevVec X t ω := rfl

/-- Pointwise evaluation formula for `weightedPrev`. -/
@[grind =]
theorem weightedPrev_apply (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    weightedPrev Θ X t ω = thetaHat Θ ⬝ᵥ prevVec X t ω := rfl

/-- Summation expansion of `weightedPrev` over `Finset.univ.erase 0`. -/
theorem weightedPrev_eq_sum (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    weightedPrev Θ X t ω =
      ∑ i ∈ Finset.univ.erase (0 : Fin N → Fin 2),
        (-1 : ℝ) ^ (1 + ∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l)) *
          X (fun l ↦ t l - (i l : ℤ)) ω := by
  rw [weightedPrev_apply, dotProduct]
  refine Finset.sum_bij (fun (i : NonzeroBinaryIndex N) _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ heq
    exact Subtype.ext heq
  · intro i hi
    exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    rw [thetaHat_apply, prevVec_apply]

/-- Explicit two-dimensional formula for `weightedPrev`:
$\langle \hat{\Theta}, \hat{X}_{t_1, t_2}^- \rangle = e^{-\Theta_0} X_{t_1 - 1, t_2} +
e^{-\Theta_1} X_{t_1, t_2 - 1} - e^{-\Theta_0 - \Theta_1} X_{t_1 - 1, t_2 - 1}$. -/
theorem weightedPrev_two (Θ : Fin 2 → ℝ) (X : (Fin 2 → ℤ) → Ω → ℝ) (t₁ t₂ : ℤ) (ω : Ω) :
    weightedPrev Θ X ![t₁, t₂] ω =
      Real.exp (-Θ 0) * X ![t₁ - 1, t₂] ω + Real.exp (-Θ 1) * X ![t₁, t₂ - 1] ω -
        Real.exp (-Θ 0 - Θ 1) * X ![t₁ - 1, t₂ - 1] ω := by
  let f (i : Fin 2 → Fin 2) : ℝ :=
    (-1 : ℝ) ^ (1 + ∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l)) *
      X (fun l ↦ ![t₁, t₂] l - (i l : ℤ)) ω
  have hsum : weightedPrev Θ X ![t₁, t₂] ω = (∑ i : Fin 2 → Fin 2, f i) - f 0 := by
    rw [weightedPrev_eq_sum,
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 2 → Fin 2)),
      add_sub_cancel_left]
  have hzero_eq : (0 : Fin 2 → Fin 2) = ![0, 0] := by
    ext l
    match l with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hsum, sum_fin_two_pi, hzero_eq]
  simp only [f, vecTwo_sub_binary, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, zero_mul, one_mul,
    zero_add, add_zero]
  have hexp11 : -(Θ 0 + Θ 1) = -Θ 0 - Θ 1 := by ring
  rw [hexp11]
  ring

/-- **Lamperti–recursion identity**: the square increment of `discreteLamperti Θ X` at $t$ factors
as $\exp(\sum_l t_l \Theta_l)\, (X_t - \langle \hat{\Theta}, \hat{X}_t^- \rangle)$. -/
theorem squareIncrement_discreteLamperti (Θ : Fin N → ℝ) (X : (Fin N → ℤ) → Ω → ℝ)
    (t : Fin N → ℤ) (ω : Ω) :
    squareIncrement (discreteLamperti Θ X) t ω =
      Real.exp (∑ l, (t l : ℝ) * Θ l) * (X t ω - weightedPrev Θ X t ω) := by
  rw [squareIncrement_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2)),
    weightedPrev_eq_sum, mul_sub, Finset.mul_sum]
  have h0 : (-1 : ℝ) ^ (∑ l, ((0 : Fin N → Fin 2) l : ℕ)) *
      discreteLamperti Θ X (fun l ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) ω =
        Real.exp (∑ l, (t l : ℝ) * Θ l) * X t ω := by
    simp
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [discreteLamperti_apply]
  have hexp : ∑ l : Fin N, (((t l - (i l : ℤ) : ℤ) : ℝ) * Θ l) =
      (∑ l, (t l : ℝ) * Θ l) + -(∑ l, (i l : ℝ) * Θ l) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    ring
  rw [hexp, Real.exp_add, pow_add (-1 : ℝ) 1, pow_one]
  ring

/-- Exponentially weighted finite box sum
$\sum_{j \in \prod_l [-M_l, t_l]} \exp(\sum_l j_l \Theta_l)\, Z_j(\omega)$. -/
noncomputable def weightedBoxSum (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ)
    (M : Fin N → ℕ) (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (-(M l : ℤ)) (t l)),
    Real.exp (∑ l, (j l : ℝ) * Θ l) * Z j ω

/-- Definitional expansion of `weightedBoxSum`. -/
theorem weightedBoxSum_def (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ) (M : Fin N → ℕ) :
    weightedBoxSum Θ Z M = fun t ω ↦
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (-(M l : ℤ)) (t l)),
        Real.exp (∑ l, (j l : ℝ) * Θ l) * Z j ω := rfl

/-- Pointwise evaluation formula for `weightedBoxSum`. -/
@[grind =]
theorem weightedBoxSum_apply (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ)
    (M : Fin N → ℕ) (t : Fin N → ℤ) (ω : Ω) :
    weightedBoxSum Θ Z M t ω =
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.Icc (-(M l : ℤ)) (t l)),
        Real.exp (∑ l, (j l : ℝ) * Θ l) * Z j ω := rfl

/-- Under the autoregressive difference equation $X_j(\omega) = \langle \hat{\Theta},
\hat{X}_j^-(\omega) \rangle + Z_j(\omega)$ and box bound $-M_l - 1 \le t_l$, `weightedBoxSum`
telescopes to `discreteRectInc (discreteLamperti Θ X) (fun l ↦ -M l - 1) t`. -/
theorem weightedBoxSum_eq_discreteRectInc_discreteLamperti
    (Θ : Fin N → ℝ) {X Z : (Fin N → ℤ) → Ω → ℝ} {M : Fin N → ℕ} {t : Fin N → ℤ} {ω : Ω}
    (hrec : ∀ j, X j ω = weightedPrev Θ X j ω + Z j ω)
    (hM : ∀ l, -(M l : ℤ) - 1 ≤ t l) :
    weightedBoxSum Θ Z M t ω =
      discreteRectInc (discreteLamperti Θ X) (fun l ↦ -(M l : ℤ) - 1) t ω := by
  rw [weightedBoxSum_apply, ← sum_piFinset_Icc_squareIncrement (discreteLamperti Θ X) hM ω]
  have hset : Fintype.piFinset (fun l ↦ Finset.Icc (-(M l : ℤ)) (t l)) =
      Fintype.piFinset (fun l ↦ Finset.Icc (-(M l : ℤ) - 1 + 1) (t l)) := by
    congr 1
    ext l
    rw [sub_add_cancel]
  rw [hset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hZ : Z j ω = X j ω - weightedPrev Θ X j ω := by linarith [hrec j]
  rw [hZ, ← squareIncrement_discreteLamperti]

/-- Lag-indexed finite box sum
$\sum_{m \in \prod_l \{0, \dots, K_l\}} \exp(-\sum_l m_l \Theta_l)\, Z_{t - m}(\omega)$. -/
noncomputable def lagBoxSum (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ)
    (K : Fin N → ℕ) (t : Fin N → ℤ) (ω : Ω) : ℝ :=
  ∑ m ∈ Fintype.piFinset (fun l ↦ Finset.range (K l + 1)),
    Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * Z (fun l ↦ t l - (m l : ℤ)) ω

/-- Definitional expansion of `lagBoxSum`. -/
theorem lagBoxSum_def (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ) (K : Fin N → ℕ) :
    lagBoxSum Θ Z K = fun t ω ↦
      ∑ m ∈ Fintype.piFinset (fun l ↦ Finset.range (K l + 1)),
        Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * Z (fun l ↦ t l - (m l : ℤ)) ω := rfl

/-- Pointwise evaluation formula for `lagBoxSum`. -/
@[grind =]
theorem lagBoxSum_apply (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ)
    (K : Fin N → ℕ) (t : Fin N → ℤ) (ω : Ω) :
    lagBoxSum Θ Z K t ω =
      ∑ m ∈ Fintype.piFinset (fun l ↦ Finset.range (K l + 1)),
        Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * Z (fun l ↦ t l - (m l : ℤ)) ω := rfl

/-- Change-of-variables identity $\exp(-\sum_l t_l \Theta_l)\, \mathrm{weightedBoxSum}\,\Theta\,Z\,
M\,t = \mathrm{lagBoxSum}\,\Theta\,Z\,K\,t$ when $K_l = t_l + M_l$ for all $l$. -/
theorem exp_neg_mul_weightedBoxSum_eq_lagBoxSum
    (Θ : Fin N → ℝ) (Z : (Fin N → ℤ) → Ω → ℝ) {M K : Fin N → ℕ} {t : Fin N → ℤ}
    (hK : ∀ l, (K l : ℤ) = t l + (M l : ℤ)) (ω : Ω) :
    Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * weightedBoxSum Θ Z M t ω =
      lagBoxSum Θ Z K t ω := by
  rw [weightedBoxSum_apply, lagBoxSum_apply, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ l ↦ t l - (m l : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Fintype.mem_piFinset] at hm ⊢
    intro l
    have hml := Finset.mem_range.mp (hm l)
    have hKl := hK l
    simp only [Finset.mem_Icc]
    omega
  · intro m₁ _ m₂ _ heq
    ext l
    have hl := congrFun heq l
    omega
  · intro j hj
    rw [Fintype.mem_piFinset] at hj
    refine ⟨fun l ↦ (t l - j l).toNat, Fintype.mem_piFinset.mpr fun l ↦ ?_, ?_⟩
    · have hjl := Finset.mem_Icc.mp (hj l)
      have hKl := hK l
      rw [Finset.mem_range]
      omega
    · ext l
      have hjl := Finset.mem_Icc.mp (hj l)
      dsimp only
      omega
  · intro m _
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    rw [neg_add_eq_sub, ← neg_sub, neg_inj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    ring

end WeightedPrev

end Papers.arxiv_2301_01639
