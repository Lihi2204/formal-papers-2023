module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.TrigonometricIdentity
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rational Hypergeometric Identity

Formalization of the rational hypergeometric identity `\label{I2}` (`main.tex:212-217`) and its
derivation as the `q = exp ε → 1` scaling limit of the trigonometric hypergeometric identity
`\label{I5}` (`main.tex:250`) in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.ascPochhammer_eval_eq_prod_range`: product expansion
  `(z)_m = ∏_{r=0}^{m-1} (z + r)`.
- `Papers.arxiv_2303_07350.ratTermLHS`, `Papers.arxiv_2303_07350.ratTermRHS`,
  `Papers.arxiv_2303_07350.ratSumLHS`, `Papers.arxiv_2303_07350.ratSumRHS`: rational
  hypergeometric summands and sums `\label{I2}`.
- `Papers.arxiv_2303_07350.RatDenNeZero`, `Papers.arxiv_2303_07350.exists_ratDenNeZero`:
  minimal denominator non-vanishing hypothesis and explicit parameter existence.
- `Papers.arxiv_2303_07350.tendsto_trigSumLHS_ratLimit`,
  `Papers.arxiv_2303_07350.tendsto_trigSumRHS_ratLimit`: `q → 1` scaling limits of `\label{I5}`.
- `Papers.arxiv_2303_07350.rationalHypergeometricIdentity`: the rational hypergeometric identity
  `\label{I2}`.
-/

@[expose] public section

open scoped Finset Polynomial Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

/-! ### Rising Pochhammer evaluation and rational hypergeometric sums `\label{I2}` -/

/-- Product expansion `(z)_m = ∏_{r=0}^{m-1} (z + r)` of `ascPochhammer`. -/
theorem ascPochhammer_eval_eq_prod_range {K : Type*} [CommRing K] (m : ℕ) (z : K) :
    (ascPochhammer K m).eval z = ∏ r ∈ Finset.range m, (z + (r : K)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

/-- Individual summand on the left-hand side of the rational hypergeometric identity `\label{I2}`
(`main.tex:212-213`). -/
noncomputable def ratTermLHS {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K)
    (k : Fin n → ℕ) : K :=
  (∏ i : Fin n, (ascPochhammer K (k i)).eval (1 + α) / ((k i).factorial : K)) *
  (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
    (ascPochhammer K (k i)).eval (x i - x j - (k j : K) - α) /
      (ascPochhammer K (k i)).eval (x i - x j - (k j : K))) *
  (∏ a : Fin n, ∏ j : Fin n,
    (ascPochhammer K (k j)).eval (x j - y a + α) /
      (ascPochhammer K (k j)).eval (x j - y a))

/-- Definitional unfolding of `ratTermLHS`. -/
theorem ratTermLHS_def {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K)
    (k : Fin n → ℕ) :
    ratTermLHS α x y k =
      (∏ i : Fin n, (ascPochhammer K (k i)).eval (1 + α) / ((k i).factorial : K)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (ascPochhammer K (k i)).eval (x i - x j - (k j : K) - α) /
          (ascPochhammer K (k i)).eval (x i - x j - (k j : K))) *
      (∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer K (k j)).eval (x j - y a + α) /
          (ascPochhammer K (k j)).eval (x j - y a)) := rfl

/-- Individual summand on the right-hand side of the rational hypergeometric identity `\label{I2}`
(`main.tex:214-216`). -/
noncomputable def ratTermRHS {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K)
    (k : Fin n → ℕ) : K :=
  (∏ a : Fin n, (ascPochhammer K (k a)).eval (1 + α) / ((k a).factorial : K)) *
  (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
    (ascPochhammer K (k b)).eval (y a - y b - (k a : K) - α) /
      (ascPochhammer K (k b)).eval (y a - y b - (k a : K))) *
  (∏ a : Fin n, ∏ j : Fin n,
    (ascPochhammer K (k a)).eval (x j - y a + α) /
      (ascPochhammer K (k a)).eval (x j - y a))

/-- Definitional unfolding of `ratTermRHS`. -/
theorem ratTermRHS_def {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K)
    (k : Fin n → ℕ) :
    ratTermRHS α x y k =
      (∏ a : Fin n, (ascPochhammer K (k a)).eval (1 + α) / ((k a).factorial : K)) *
      (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        (ascPochhammer K (k b)).eval (y a - y b - (k a : K) - α) /
          (ascPochhammer K (k b)).eval (y a - y b - (k a : K))) *
      (∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer K (k a)).eval (x j - y a + α) /
          (ascPochhammer K (k a)).eval (x j - y a)) := rfl

/-- Left-hand side sum of the rational hypergeometric identity `\label{I2}` over
`weakCompositions n M`. -/
noncomputable def ratSumLHS {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, ratTermLHS α x y k

/-- Definitional unfolding of `ratSumLHS`. -/
theorem ratSumLHS_def {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) :
    ratSumLHS α M x y = ∑ k ∈ weakCompositions n M, ratTermLHS α x y k := rfl

/-- Right-hand side sum of the rational hypergeometric identity `\label{I2}` over
`weakCompositions n M`. -/
noncomputable def ratSumRHS {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, ratTermRHS α x y k

/-- Definitional unfolding of `ratSumRHS`. -/
theorem ratSumRHS_def {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) :
    ratSumRHS α M x y = ∑ k ∈ weakCompositions n M, ratTermRHS α x y k := rfl

/-- Minimal denominator non-vanishing condition for the rational hypergeometric identity
`\label{I2}`. -/
@[ext]
structure RatDenNeZero {n : ℕ} (M : ℕ) {K : Type*} [Field K] (x y : Fin n → K) : Prop where
  /-- No integer shifts `-M < p < M` between distinct `x`-coordinates. -/
  hxx : ∀ i j, i ≠ j → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) → x i - x j ≠ (p : K)
  /-- No integer shifts `-M < p < M` between distinct `y`-coordinates. -/
  hyy : ∀ a b, a ≠ b → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) → y a - y b ≠ (p : K)
  /-- No mixed collisions `x j - y a = -r` for `0 ≤ r < M`. -/
  hxy : ∀ j a, ∀ r : ℕ, r < M → x j - y a ≠ -(r : K)

/-- Explicit parameter non-vacuity for `RatDenNeZero` for every dimension `n` and degree `M`. -/
theorem exists_ratDenNeZero (n M : ℕ) : ∃ x y : Fin n → ℂ, RatDenNeZero M x y := by
  refine ⟨fun i ↦ ((M + 1 : ℂ) * (i.1 : ℂ)),
    fun a ↦ ((M + 1 : ℂ) * (a.1 : ℂ) + (2⁻¹ : ℂ)), ?_⟩
  have hdiff : ∀ (i j : Fin n), i ≠ j → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) →
      ((M + 1 : ℂ) * (i.1 : ℂ)) - ((M + 1 : ℂ) * (j.1 : ℂ)) ≠ (p : ℂ) :=
    fun i j hij p hlo hhi heq ↦ by
      have hz : ((M + 1 : ℤ) * (i.1 : ℤ) - (M + 1 : ℤ) * (j.1 : ℤ)) = p := by
        have hc : ((((M + 1 : ℤ) * (i.1 : ℤ) - (M + 1 : ℤ) * (j.1 : ℤ) : ℤ) : ℂ)) = (p : ℂ) := by
          push_cast; linear_combination heq
        exact Int.cast_injective hc
      have hij_ne : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt <;> nlinarith
  refine
    { hxx := hdiff
      hyy := fun a b hab p hlo hhi heq ↦ hdiff a b hab p hlo hhi (by linear_combination heq)
      hxy := fun j a r _ heq ↦ by
        have h2 : (2 : ℂ) * (((M + 1 : ℂ) * (j.1 : ℂ)) -
            ((M + 1 : ℂ) * (a.1 : ℂ) + (2⁻¹ : ℂ))) = (2 : ℂ) * (-(r : ℂ)) :=
          congrArg ((2 : ℂ) * ·) heq
        have hz : (2 : ℤ) * ((M + 1 : ℤ) * (j.1 : ℤ) - (M + 1 : ℤ) * (a.1 : ℤ)) - 1 =
            -(2 * (r : ℤ)) := by
          have hc :
              (((2 : ℤ) * ((M + 1 : ℤ) * (j.1 : ℤ) - (M + 1 : ℤ) * (a.1 : ℤ)) - 1 : ℤ) : ℂ) =
              ((-(2 * (r : ℤ)) : ℤ) : ℂ) := by
            push_cast; linear_combination h2
          exact Int.cast_injective hc
        omega }

/-! ### Scaling limit `q = exp ε → 1` from `\label{I5}` to `\label{I2}` -/

section ScalingFromTrig

private theorem tendsto_finset_prod_rat {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_finset_sum_rat {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_one_sub_exp_div (w : ℂ) :
    Tendsto (fun ε : ℝ ↦ (1 - Complex.exp ((ε : ℂ) * w)) / (ε : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-w)) := by
  have hderiv : HasDerivAt (fun s : ℂ ↦ Complex.exp (s * w)) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const w).cexp
  have hslope := hderiv.tendsto_slope_zero
  have hmap : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
          Complex.ofReal_ne_zero.mpr hε.ne'⟩
  have hcomp := (hslope.comp hmap).neg
  refine hcomp.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
  simp only [Function.comp_apply, zero_add, Complex.exp_zero, zero_mul, smul_eq_mul,
    div_eq_inv_mul]
  ring

private theorem eventually_exp_mul_ne_one {w : ℂ} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Complex.exp ((ε : ℂ) * w) ≠ 1 := by
  refine ((tendsto_one_sub_exp_div w).eventually_ne (neg_ne_zero.mpr hw)).mono fun ε hne heq ↦ ?_
  apply hne
  simp [heq]

private theorem tendsto_qPochhammer_exp_div (w z : ℂ) (m : ℕ)
    (hz : ∀ r < m, z + (r : ℂ) ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * w)) (Complex.exp (ε : ℂ)) m /
          TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * z)) (Complex.exp (ε : ℂ)) m)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((ascPochhammer ℂ m).eval w / (ascPochhammer ℂ m).eval z)) := by
  rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
    ← Finset.prod_div_distrib]
  have heq_fn : ∀ ε : ℝ,
      TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * w)) (Complex.exp (ε : ℂ)) m /
        TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * z)) (Complex.exp (ε : ℂ)) m =
      ∏ r ∈ Finset.range m,
        (1 - Complex.exp ((ε : ℂ) * (w + (r : ℂ)))) /
          (1 - Complex.exp ((ε : ℂ) * (z + (r : ℂ)))) := fun ε ↦ by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> ring
  simp_rw [heq_fn]
  refine tendsto_finset_prod_rat (Finset.range m) fun r hr ↦ ?_
  have hzr : z + (r : ℂ) ≠ 0 := hz r (Finset.mem_range.mp hr)
  have hlim := (tendsto_one_sub_exp_div (w + (r : ℂ))).div
    (tendsto_one_sub_exp_div (z + (r : ℂ))) (neg_ne_zero.mpr hzr)
  rw [neg_div_neg_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hε0 _ _

/-- Under `q = exp ε`, `t = exp (ε α)`, `u_i = exp (ε x_i)`, `v_a = exp (ε y_a)`, the left-hand
side of `\label{I5}` converges as `ε → 0⁺` to `ratSumLHS α M x y` (`main.tex:250`). -/
theorem tendsto_trigSumLHS_ratLimit {n M : ℕ} (α : ℂ) {x y : Fin n → ℂ}
    (hden : RatDenNeZero M x y) :
    Tendsto (fun ε : ℝ ↦
        trigSumLHS (Complex.exp (ε : ℂ)) (Complex.exp ((ε : ℂ) * α)) M
          (fun i ↦ Complex.exp ((ε : ℂ) * x i)) (fun a ↦ Complex.exp ((ε : ℂ) * y a)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ratSumLHS α M x y)) := by
  have hk_le : ∀ k ∈ weakCompositions n M, ∀ i : Fin n, k i ≤ M := fun k hk i ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hk_pair_le : ∀ k ∈ weakCompositions n M, ∀ i j : Fin n, i ≠ j → k i + k j ≤ M :=
    fun k hk i j hij ↦ by
      rw [mem_weakCompositions] at hk
      rw [← hk, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) k
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      omega
  simp_rw [trigSumLHS_def, trigTermLHS_def, ratSumLHS, ratTermLHS]
  refine tendsto_finset_sum_rat (weakCompositions n M) fun k hk ↦ ?_
  have h1 : Tendsto (fun ε : ℝ ↦ ∏ i : Fin n,
      TauCeti.qPochhammer (Complex.exp (ε : ℂ) * Complex.exp ((ε : ℂ) * α))
        (Complex.exp (ε : ℂ)) (k i) /
        TauCeti.qPochhammer (Complex.exp (ε : ℂ)) (Complex.exp (ε : ℂ)) (k i))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin n, (ascPochhammer ℂ (k i)).eval (1 + α) / ((k i).factorial : ℂ))) := by
    refine tendsto_finset_prod_rat Finset.univ fun i _ ↦ ?_
    have hrew : ∀ ε : ℝ,
        Complex.exp (ε : ℂ) * Complex.exp ((ε : ℂ) * α) = Complex.exp ((ε : ℂ) * (1 + α)) :=
      fun ε ↦ by rw [← Complex.exp_add]; congr 1; ring
    simp_rw [hrew]
    simpa only [mul_one, ascPochhammer_eval_one] using
      tendsto_qPochhammer_exp_div (1 + α) 1 (k i) fun r _ ↦ by
        exact_mod_cast (by omega : 1 + r ≠ 0)
  have h2 : Tendsto (fun ε : ℝ ↦ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      TauCeti.qPochhammer ((Complex.exp ((ε : ℂ) * α))⁻¹ * (Complex.exp (ε : ℂ)) ^ (-(k j : ℤ)) *
        (Complex.exp ((ε : ℂ) * x i) / Complex.exp ((ε : ℂ) * x j))) (Complex.exp (ε : ℂ)) (k i) /
        TauCeti.qPochhammer ((Complex.exp (ε : ℂ)) ^ (-(k j : ℤ)) *
          (Complex.exp ((ε : ℂ) * x i) / Complex.exp ((ε : ℂ) * x j)))
          (Complex.exp (ε : ℂ)) (k i))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (ascPochhammer ℂ (k i)).eval (x i - x j - (k j : ℂ) - α) /
          (ascPochhammer ℂ (k i)).eval (x i - x j - (k j : ℂ)))) := by
    refine tendsto_finset_prod_rat Finset.univ fun i _ ↦
      tendsto_finset_prod_rat (Finset.univ.erase i) fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hkij := hk_pair_le k hk i j hij
    have harg1 : ∀ ε : ℝ,
        (Complex.exp ((ε : ℂ) * α))⁻¹ * (Complex.exp (ε : ℂ)) ^ (-(k j : ℤ)) *
          (Complex.exp ((ε : ℂ) * x i) / Complex.exp ((ε : ℂ) * x j)) =
          Complex.exp ((ε : ℂ) * (x i - x j - (k j : ℂ) - α)) := fun ε ↦ by
      rw [← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_sub, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have harg2 : ∀ ε : ℝ,
        (Complex.exp (ε : ℂ)) ^ (-(k j : ℤ)) *
          (Complex.exp ((ε : ℂ) * x i) / Complex.exp ((ε : ℂ) * x j)) =
          Complex.exp ((ε : ℂ) * (x i - x j - (k j : ℂ))) := fun ε ↦ by
      rw [← Complex.exp_int_mul, ← Complex.exp_sub, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [harg1, harg2]
    refine tendsto_qPochhammer_exp_div _ _ (k i) fun r hr ↦ fun h0 ↦ ?_
    refine hden.hxx i j hij ((k j : ℤ) - (r : ℤ)) (by omega) (by omega) ?_
    push_cast; linear_combination h0
  have h3 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ j : Fin n,
      TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * α) *
        (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a))) (Complex.exp (ε : ℂ)) (k j) /
        TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a))
          (Complex.exp (ε : ℂ)) (k j))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer ℂ (k j)).eval (x j - y a + α) /
          (ascPochhammer ℂ (k j)).eval (x j - y a))) := by
    refine tendsto_finset_prod_rat Finset.univ fun a _ ↦
      tendsto_finset_prod_rat Finset.univ fun j _ ↦ ?_
    have harg1 : ∀ ε : ℝ,
        Complex.exp ((ε : ℂ) * α) * (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a)) =
          Complex.exp ((ε : ℂ) * (x j - y a + α)) := fun ε ↦ by
      rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have harg2 : ∀ ε : ℝ,
        Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a) =
          Complex.exp ((ε : ℂ) * (x j - y a)) := fun ε ↦ by
      rw [← Complex.exp_sub]; congr 1; ring
    simp_rw [harg1, harg2]
    refine tendsto_qPochhammer_exp_div _ _ (k j) fun r hr ↦ fun h0 ↦ ?_
    exact hden.hxy j a r (lt_of_lt_of_le hr (hk_le k hk j)) (by linear_combination h0)
  exact (h1.mul h2).mul h3

/-- Under `q = exp ε`, `t = exp (ε α)`, `u_i = exp (ε x_i)`, `v_a = exp (ε y_a)`, the right-hand
side of `\label{I5}` converges as `ε → 0⁺` to `ratSumRHS α M x y` (`main.tex:250`). -/
theorem tendsto_trigSumRHS_ratLimit {n M : ℕ} (α : ℂ) {x y : Fin n → ℂ}
    (hden : RatDenNeZero M x y) :
    Tendsto (fun ε : ℝ ↦
        trigSumRHS (Complex.exp (ε : ℂ)) (Complex.exp ((ε : ℂ) * α)) M
          (fun i ↦ Complex.exp ((ε : ℂ) * x i)) (fun a ↦ Complex.exp ((ε : ℂ) * y a)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ratSumRHS α M x y)) := by
  have hk_le : ∀ k ∈ weakCompositions n M, ∀ a : Fin n, k a ≤ M := fun k hk a ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ a)
  have hk_pair_le : ∀ k ∈ weakCompositions n M, ∀ a b : Fin n, a ≠ b → k a + k b ≤ M :=
    fun k hk a b hab ↦ by
      rw [mem_weakCompositions] at hk
      rw [← hk, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) k
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      omega
  simp_rw [trigSumRHS_def, trigTermRHS_def, ratSumRHS, ratTermRHS]
  refine tendsto_finset_sum_rat (weakCompositions n M) fun k hk ↦ ?_
  have h1 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n,
      TauCeti.qPochhammer (Complex.exp (ε : ℂ) * Complex.exp ((ε : ℂ) * α))
        (Complex.exp (ε : ℂ)) (k a) /
        TauCeti.qPochhammer (Complex.exp (ε : ℂ)) (Complex.exp (ε : ℂ)) (k a))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ a : Fin n, (ascPochhammer ℂ (k a)).eval (1 + α) / ((k a).factorial : ℂ))) := by
    refine tendsto_finset_prod_rat Finset.univ fun a _ ↦ ?_
    have hrew : ∀ ε : ℝ,
        Complex.exp (ε : ℂ) * Complex.exp ((ε : ℂ) * α) = Complex.exp ((ε : ℂ) * (1 + α)) :=
      fun ε ↦ by rw [← Complex.exp_add]; congr 1; ring
    simp_rw [hrew]
    simpa only [mul_one, ascPochhammer_eval_one] using
      tendsto_qPochhammer_exp_div (1 + α) 1 (k a) fun r _ ↦ by
        exact_mod_cast (by omega : 1 + r ≠ 0)
  have h2 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      TauCeti.qPochhammer ((Complex.exp ((ε : ℂ) * α))⁻¹ * (Complex.exp (ε : ℂ)) ^ (-(k a : ℤ)) *
        (Complex.exp ((ε : ℂ) * y a) / Complex.exp ((ε : ℂ) * y b))) (Complex.exp (ε : ℂ)) (k b) /
        TauCeti.qPochhammer ((Complex.exp (ε : ℂ)) ^ (-(k a : ℤ)) *
          (Complex.exp ((ε : ℂ) * y a) / Complex.exp ((ε : ℂ) * y b)))
          (Complex.exp (ε : ℂ)) (k b))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        (ascPochhammer ℂ (k b)).eval (y a - y b - (k a : ℂ) - α) /
          (ascPochhammer ℂ (k b)).eval (y a - y b - (k a : ℂ)))) := by
    refine tendsto_finset_prod_rat Finset.univ fun a _ ↦
      tendsto_finset_prod_rat (Finset.univ.erase a) fun b hb ↦ ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hkab := hk_pair_le k hk a b hab
    have harg1 : ∀ ε : ℝ,
        (Complex.exp ((ε : ℂ) * α))⁻¹ * (Complex.exp (ε : ℂ)) ^ (-(k a : ℤ)) *
          (Complex.exp ((ε : ℂ) * y a) / Complex.exp ((ε : ℂ) * y b)) =
          Complex.exp ((ε : ℂ) * (y a - y b - (k a : ℂ) - α)) := fun ε ↦ by
      rw [← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_sub, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have harg2 : ∀ ε : ℝ,
        (Complex.exp (ε : ℂ)) ^ (-(k a : ℤ)) *
          (Complex.exp ((ε : ℂ) * y a) / Complex.exp ((ε : ℂ) * y b)) =
          Complex.exp ((ε : ℂ) * (y a - y b - (k a : ℂ))) := fun ε ↦ by
      rw [← Complex.exp_int_mul, ← Complex.exp_sub, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [harg1, harg2]
    refine tendsto_qPochhammer_exp_div _ _ (k b) fun r hr ↦ fun h0 ↦ ?_
    refine hden.hyy a b hab ((k a : ℤ) - (r : ℤ)) (by omega) (by omega) ?_
    push_cast; linear_combination h0
  have h3 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ j : Fin n,
      TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * α) *
        (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a))) (Complex.exp (ε : ℂ)) (k a) /
        TauCeti.qPochhammer (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a))
          (Complex.exp (ε : ℂ)) (k a))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer ℂ (k a)).eval (x j - y a + α) /
          (ascPochhammer ℂ (k a)).eval (x j - y a))) := by
    refine tendsto_finset_prod_rat Finset.univ fun a _ ↦
      tendsto_finset_prod_rat Finset.univ fun j _ ↦ ?_
    have harg1 : ∀ ε : ℝ,
        Complex.exp ((ε : ℂ) * α) * (Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a)) =
          Complex.exp ((ε : ℂ) * (x j - y a + α)) := fun ε ↦ by
      rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have harg2 : ∀ ε : ℝ,
        Complex.exp ((ε : ℂ) * x j) / Complex.exp ((ε : ℂ) * y a) =
          Complex.exp ((ε : ℂ) * (x j - y a)) := fun ε ↦ by
      rw [← Complex.exp_sub]; congr 1; ring
    simp_rw [harg1, harg2]
    refine tendsto_qPochhammer_exp_div _ _ (k a) fun r hr ↦ fun h0 ↦ ?_
    exact hden.hxy j a r (lt_of_lt_of_le hr (hk_le k hk a)) (by linear_combination h0)
  exact (h1.mul h2).mul h3

private theorem eventually_trigDenNeZero_ratLimit {n M : ℕ} (α : ℂ) {x y : Fin n → ℂ}
    (hden : RatDenNeZero M x y) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      TrigDenNeZero M (Complex.exp (ε : ℂ)) (Complex.exp ((ε : ℂ) * α))
        (fun i ↦ Complex.exp ((ε : ℂ) * x i)) (fun a ↦ Complex.exp ((ε : ℂ) * y a)) := by
  have hev_hq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ r ∈ Finset.Icc 1 M,
      (Complex.exp (ε : ℂ)) ^ r ≠ 1 :=
    Filter.eventually_all_finset (Finset.Icc 1 M) |>.mpr fun r hr ↦ by
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by
        have := (Finset.mem_Icc.mp hr).1; omega)).ne'
      refine (eventually_exp_mul_ne_one hr0).mono fun ε hne heq ↦ hne ?_
      rw [mul_comm, Complex.exp_nat_mul]; exact heq
  have hev_uu : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ∀ p ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        Complex.exp ((ε : ℂ) * x i) ≠
          (Complex.exp (ε : ℂ)) ^ p * Complex.exp ((ε : ℂ) * x j) :=
    Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
        Filter.eventually_all_finset (Finset.Ioo (-(M : ℤ)) (M : ℤ)) |>.mpr fun p hp ↦ by
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hw : x i - x j - (p : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (hden.hxx i j hij p (Finset.mem_Ioo.mp hp).1 (Finset.mem_Ioo.mp hp).2)
          refine (eventually_exp_mul_ne_one hw).mono fun ε hne heq ↦ hne ?_
          have hdiv : Complex.exp ((ε : ℂ) * x i) /
              ((Complex.exp (ε : ℂ)) ^ p * Complex.exp ((ε : ℂ) * x j)) = 1 :=
            div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _))
              (Complex.exp_ne_zero _)) |>.mpr heq
          rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_sub] at hdiv
          convert hdiv using 2; ring
  have hev_vv : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      ∀ p ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        Complex.exp ((ε : ℂ) * y a) ≠
          (Complex.exp (ε : ℂ)) ^ p * Complex.exp ((ε : ℂ) * y b) :=
    Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.univ.erase a) |>.mpr fun b hb ↦
        Filter.eventually_all_finset (Finset.Ioo (-(M : ℤ)) (M : ℤ)) |>.mpr fun p hp ↦ by
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          have hw : y a - y b - (p : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (hden.hyy a b hab p (Finset.mem_Ioo.mp hp).1 (Finset.mem_Ioo.mp hp).2)
          refine (eventually_exp_mul_ne_one hw).mono fun ε hne heq ↦ hne ?_
          have hdiv : Complex.exp ((ε : ℂ) * y a) /
              ((Complex.exp (ε : ℂ)) ^ p * Complex.exp ((ε : ℂ) * y b)) = 1 :=
            div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _))
              (Complex.exp_ne_zero _)) |>.mpr heq
          rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_sub] at hdiv
          convert hdiv using 2; ring
  have hev_uv : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin n, ∀ a : Fin n,
      ∀ r ∈ Finset.range M,
        (Complex.exp (ε : ℂ)) ^ r * Complex.exp ((ε : ℂ) * x j) ≠
          Complex.exp ((ε : ℂ) * y a) :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.range M) |>.mpr fun r hr ↦ by
        have hw : x j - y a + (r : ℂ) ≠ 0 := fun h0 ↦
          hden.hxy j a r (Finset.mem_range.mp hr) (by linear_combination h0)
        refine (eventually_exp_mul_ne_one hw).mono fun ε hne heq ↦ hne ?_
        have hdiv : ((Complex.exp (ε : ℂ)) ^ r * Complex.exp ((ε : ℂ) * x j)) /
            Complex.exp ((ε : ℂ) * y a) = 1 :=
          (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr heq
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub] at hdiv
        convert hdiv using 2; ring
  filter_upwards [hev_hq, hev_uu, hev_vv, hev_uv] with ε hq huu hvv huv
  exact
    { hq0 := Complex.exp_ne_zero _
      ht0 := Complex.exp_ne_zero _
      hu0 := fun _ ↦ Complex.exp_ne_zero _
      hv0 := fun _ ↦ Complex.exp_ne_zero _
      hq := fun r hr1 hrM ↦ hq r (Finset.mem_Icc.mpr ⟨hr1, hrM⟩)
      huu := fun i j hij p hlo hhi ↦
        huu i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) p
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
      hvv := fun a b hab p hlo hhi ↦
        hvv a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) p
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
      huv := fun j a r hr ↦ huv j a r (Finset.mem_range.mpr hr) }

/-- **Rational hypergeometric identity**: for any `n, M : ℕ`, any `α : ℂ`, and any
`x, y : Fin n → ℂ` satisfying `RatDenNeZero M x y`, `ratSumLHS α M x y = ratSumRHS α M x y`. -/
theorem rationalHypergeometricIdentity {n M : ℕ} (α : ℂ) {x y : Fin n → ℂ}
    (hden : RatDenNeZero M x y) :
    ratSumLHS α M x y = ratSumRHS α M x y := by
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have heq : (fun ε : ℝ ↦
      trigSumLHS (Complex.exp (ε : ℂ)) (Complex.exp ((ε : ℂ) * α)) M
        (fun i ↦ Complex.exp ((ε : ℂ) * x i)) (fun a ↦ Complex.exp ((ε : ℂ) * y a))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
      trigSumRHS (Complex.exp (ε : ℂ)) (Complex.exp ((ε : ℂ) * α)) M
        (fun i ↦ Complex.exp ((ε : ℂ) * x i)) (fun a ↦ Complex.exp ((ε : ℂ) * y a)) :=
    (eventually_trigDenNeZero_ratLimit α hden).mono fun _ h ↦ trigHypergeometricIdentity h
  exact tendsto_nhds_unique ((tendsto_trigSumLHS_ratLimit α hden).congr' heq)
    (tendsto_trigSumRHS_ratLimit α hden)

end ScalingFromTrig

end Papers.arxiv_2303_07350

end
