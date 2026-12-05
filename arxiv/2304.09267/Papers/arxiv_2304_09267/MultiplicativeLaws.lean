/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders, existence of
   almost linear increments of the Hardy-Littlewood integral and new types of multiplicative
   laws", arXiv:2304.09267, https://arxiv.org/abs/2304.09267. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Papers.arxiv_2304_09267.Increments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multiplicative, Additive, Mixed, and Multiple-Integral Laws for Hardy–Littlewood Increments

This module formalizes Sections 1.2 and 5 (including Remarks 2, 3, 4, 17, and 18 and Corollary 5)
of Jan Moser's paper *"Jacob's ladders, existence of almost linear increments of the
Hardy-Littlewood integral and new types of multiplicative laws"* (`arXiv:2304.09267`). All general
theorems (including `jacobsLadderIncrement_prod_div_prod_isBigO`), Ingham ($a = 1/2$)
specializations, asymptotic laws, multiple-integral results, discrepancy refutations, and segment
separation bounds use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via
the unconditional theorems in `PaperLib.NumberTheory.CriticalLineMoments.Moments`
(`RiemannZeta.hardyLittlewood_ingham_secondMoment` and
`RiemannZeta.kober_atkinson_laplaceSecondMoment`), while the $a = 1/3$ Balasubramanian
specializations use the allowlisted megatheorem
`RiemannZeta.riemannZeta_balasubramanian_secondMoment`
(`PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian`) via
`hliRemainder_isBigO_balasubramanian`.

## Main declarations

- `Papers.«arxiv-2304.09267».jacobsLadderRevIterProd`,
  `Papers.«arxiv-2304.09267».jacobsLadderRevIterSum`: finite products and sums of reverse
  Jacob's ladder iterates $\prod_{r=0}^{k-1} \overset{r}{T}$ and $\sum_{r=0}^{k-1} \overset{r}{T}$.
- `Papers.«arxiv-2304.09267».multiplicative_law`, `Papers.«arxiv-2304.09267».corollary_5`:
  multiplicative law (eq. `(1.7)` and Corollary 5 eq. `(5.6)`) and quantitative estimates
  `(5.1)`–`(5.5)`, including the general, Ingham ($a = 1/2$), and Balasubramanian ($a = 1/3$)
  uncancelled product forms `Papers.«arxiv-2304.09267».jacobsLadderIncrement_prod_div_prod_isBigO`,
  `Papers.«arxiv-2304.09267».jacobsLadderIncrement_prod_div_prod_isBigO_ingham`, and
  `Papers.«arxiv-2304.09267».jacobsLadderIncrement_prod_div_prod_isBigO_balasubramanian`, together
  with `jacobsLadderIncrement_div_isBigO_balasubramanian`,
  `prod_jacobsLadderIncrement_div_isBigO_balasubramanian`,
  `jacobsLadderIncrement_one_div_isBigO_balasubramanian`, and
  `jacobsLadderIncrement_prod_div_isBigO_balasubramanian`.
- `Papers.«arxiv-2304.09267».additive_law`,
  `Papers.«arxiv-2304.09267».remark_18_additive_law_isBigO`,
  `Papers.«arxiv-2304.09267».remark_18_additive_law_isBigO_ingham`,
  `Papers.«arxiv-2304.09267».remark_18_additive_law_isBigO_balasubramanian`,
  `Papers.«arxiv-2304.09267».mixed_law`,
  `Papers.«arxiv-2304.09267».remark_17_pow_law`: additive, mixed, and power-law formulas
  (eqs. `(1.9)`, `(1.10)`, Remark 17 eq. `(5.7)`, and Remark 18 eq. `(5.8)`).
- `Papers.«arxiv-2304.09267».jacobsLadderBox`,
  `Papers.«arxiv-2304.09267».boxIntegral_jacobsLadderIncrement_eq_prod`,
  `Papers.«arxiv-2304.09267».not_printed_eq_1_11`,
  `Papers.«arxiv-2304.09267».boxIntegral_jacobsLadderIncrement_isEquivalent`,
  `Papers.«arxiv-2304.09267».remark_3_multiplicative_dependence`,
  `Papers.«arxiv-2304.09267».remark_3_additive_dependence`: Fubini identity on
  $\square_k \subset \mathbb{R}^k$ (eq. `(1.12)`), refutation of the missing $(1 - c)^{-(k-1)}$
  factor in printed eq. `(1.11)`, proof of the corrected multiple-integral formula, and the
  nonlinear/linear asymptotic dependence formulas of Remark 3 (eqs. `(1.13)`–`(1.14)`).
- `Papers.«arxiv-2304.09267».remark_4_segment_dist`,
  `Papers.«arxiv-2304.09267».remark_4_segment_dist_257`: segment separation bounds in terms of
  canonical `Metric.setDist` (Remark 4, eqs. `(1.15)`–`(1.16)`).

## Source correspondence

- `main.tex` (`arXiv:2304.09267`, Sections 1.2 and 5).

## Printed-Formula Notes

- Remark 2 eq. `(1.11)` (`main.tex:287-299`, `arXiv:2304.09267v1`)
  omits the factor $(1 - c)^{-(k-1)}$ from eq. `(1.7)` on the multiple integral over $\square_k$;
  see `not_printed_eq_1_11` and `boxIntegral_jacobsLadderIncrement_isEquivalent`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09267

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open PaperLib RiemannZeta

/-! ### 1. Products, Sums, and Asymptotic Helpers -/

/-- The $k$-fold product $T \cdot \overset{1}{T} \cdots \overset{k-1}{T}$ of reverse Jacob's
ladder iterates. -/
noncomputable def jacobsLadderRevIterProd (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) : ℝ :=
  ∏ r ∈ Finset.range k, jacobsLadderRevIter μ r T

/-- Definitional expansion of `jacobsLadderRevIterProd`. -/
theorem jacobsLadderRevIterProd_def (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    jacobsLadderRevIterProd μ k T = ∏ r ∈ Finset.range k, jacobsLadderRevIter μ r T :=
  rfl

/-- At $k = 1$, `jacobsLadderRevIterProd μ 1 T = T`. -/
@[simp]
theorem jacobsLadderRevIterProd_one (μ : ℝ → ℝ) (T : ℝ) :
    jacobsLadderRevIterProd μ 1 T = T := by
  simp [jacobsLadderRevIterProd_def]

/-- Successor recurrence for `jacobsLadderRevIterProd`. -/
theorem jacobsLadderRevIterProd_succ (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    jacobsLadderRevIterProd μ (k + 1) T =
      jacobsLadderRevIterProd μ k T * jacobsLadderRevIter μ k T := by
  simp [jacobsLadderRevIterProd_def, Finset.prod_range_succ]

/-- The $k$-fold sum $T + \overset{1}{T} + \cdots + \overset{k-1}{T}$ of reverse Jacob's
ladder iterates. -/
noncomputable def jacobsLadderRevIterSum (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) : ℝ :=
  ∑ r ∈ Finset.range k, jacobsLadderRevIter μ r T

/-- Definitional expansion of `jacobsLadderRevIterSum`. -/
theorem jacobsLadderRevIterSum_def (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    jacobsLadderRevIterSum μ k T = ∑ r ∈ Finset.range k, jacobsLadderRevIter μ r T :=
  rfl

/-- At $k = 1$, `jacobsLadderRevIterSum μ 1 T = T`. -/
@[simp]
theorem jacobsLadderRevIterSum_one (μ : ℝ → ℝ) (T : ℝ) :
    jacobsLadderRevIterSum μ 1 T = T := by
  simp [jacobsLadderRevIterSum_def]

/-- Successor recurrence for `jacobsLadderRevIterSum`. -/
theorem jacobsLadderRevIterSum_succ (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    jacobsLadderRevIterSum μ (k + 1) T =
      jacobsLadderRevIterSum μ k T + jacobsLadderRevIter μ k T := by
  simp [jacobsLadderRevIterSum_def, Finset.sum_range_succ]

private lemma isEquivalent_add_of_eventually_nonneg {α : Type*} {l : Filter α}
    {u v t w : α → ℝ} (hv : ∀ᶠ x in l, 0 ≤ v x) (hw : ∀ᶠ x in l, 0 ≤ w x)
    (huv : u ~[l] v) (htw : t ~[l] w) :
    (fun x ↦ u x + t x) ~[l] fun x ↦ v x + w x := by
  have hsum := IsEquivalent.add_add_of_nonneg (u := u) (v := fun x ↦ max (v x) 0)
    (t := t) (w := fun x ↦ max (w x) 0) (fun x ↦ le_max_right (v x) 0)
    (fun x ↦ le_max_right (w x) 0)
    (huv.congr_right (hv.mono fun x hx ↦ (max_eq_left hx).symm))
    (htw.congr_right (hw.mono fun x hx ↦ (max_eq_left hx).symm))
  refine hsum.congr_right ?_
  filter_upwards [hv, hw] with x hx1 hx2
  simp [max_eq_left hx1, max_eq_left hx2]

private lemma eventually_all_mem_finset {α ι : Type*} {l : Filter α}
    (s : Finset ι) {P : ι → α → Prop} (hP : ∀ i ∈ s, ∀ᶠ x in l, P i x) :
    ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a s _ ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hP ⊢
      exact hP.1.and (ih hP.2)

private lemma isEquivalent_finsetSum_of_eventually_nonneg {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f g : ι → α → ℝ}
    (hg_nn : ∀ i ∈ s, ∀ᶠ x in l, 0 ≤ g i x)
    (hfg : ∀ i ∈ s, f i ~[l] g i) :
    (fun x ↦ ∑ i ∈ s, f i x) ~[l] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact IsEquivalent.refl
  | @insert a s has ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hg_nn hfg
      have hsum_nn : ∀ᶠ x in l, 0 ≤ ∑ i ∈ s, g i x := by
        filter_upwards [eventually_all_mem_finset s hg_nn.2] with x hx
        exact Finset.sum_nonneg hx
      have h_add := isEquivalent_add_of_eventually_nonneg hg_nn.1 hsum_nn hfg.1
        (ih hg_nn.2 hfg.2)
      refine (h_add.congr_left (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Finset.sum_insert has])).congr_right
        (Eventually.of_forall fun x ↦ by dsimp only; rw [Finset.sum_insert has])

private lemma isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun T : ℝ ↦ T ^ a) =O[atTop] fun T : ℝ ↦ T ^ b := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hT0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hT hab

private lemma finsetProd_sub_one_isBigO {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {e : ℝ}
    (he : e ≤ 0) (hf : ∀ r ∈ s, (fun T : ℝ ↦ f r T - 1) =O[atTop] fun T : ℝ ↦ T ^ e) :
    (fun T : ℝ ↦ ∏ r ∈ s, f r T - 1) =O[atTop] fun T : ℝ ↦ T ^ e := by
  classical
  have h_le_one : (fun T : ℝ ↦ T ^ e) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    (isBigO_rpow_of_le he).congr_right fun T ↦ Real.rpow_zero T
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, sub_self]
      exact isBigO_zero _ _
  | @insert a s has ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hf
      have hP := ih hf.2
      have hmul : (fun T : ℝ ↦ (∏ r ∈ s, f r T - 1) * (f a T - 1)) =O[atTop]
          fun T : ℝ ↦ T ^ e :=
        (hP.mul (hf.1.trans h_le_one)).congr_right fun T ↦ mul_one (T ^ e)
      refine ((hmul.add hP).add hf.1).congr_left fun T ↦ ?_
      rw [Finset.prod_insert has]
      ring

private lemma prod_Icc_eq_prod_range {α : Type*} [CommMonoid α] (g : ℕ → α) (k : ℕ) :
    ∏ r ∈ Finset.Icc 1 k, g r = ∏ r ∈ Finset.range k, g (r + 1) := by
  refine Finset.prod_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Nat.sub_add_cancel hr.1]

private lemma sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, g r = ∑ r ∈ Finset.range k, g (r + 1) := by
  refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Nat.sub_add_cancel hr.1]

/-- Asymptotic equivalence `jacobsLadderRevIterProd μ k ~[atTop] fun T ↦ T ^ k` and divergence to
$+\infty$ for $k \ge 1$. -/
theorem jacobsLadderRevIterProd_isEquivalent_pow {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 1 ≤ k) :
    jacobsLadderRevIterProd μ k ~[atTop] (fun T : ℝ ↦ T ^ k) ∧
      Tendsto (jacobsLadderRevIterProd μ k) atTop atTop := by
  have heq : jacobsLadderRevIterProd μ k ~[atTop] fun T : ℝ ↦ T ^ k := by
    have hp := IsEquivalent.finsetProd (s := Finset.range k)
      (f := fun r T ↦ jacobsLadderRevIter μ r T) (g := fun _ T ↦ T)
      fun r _ ↦ jacobsLadderRevIter_isEquivalent_id hμ r
    exact hp.congr_right (Eventually.of_forall fun T ↦ by simp [Finset.prod_const])
  have htend : Tendsto (fun T : ℝ ↦ T ^ k) atTop atTop :=
    tendsto_pow_atTop (by omega)
  exact ⟨heq, heq.symm.tendsto_atTop htend⟩

/-- Asymptotic equivalence `jacobsLadderRevIterSum μ k ~[atTop] fun T ↦ k * T` and divergence to
$+\infty$ for $k \ge 1$. -/
theorem jacobsLadderRevIterSum_isEquivalent_mul {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 1 ≤ k) :
    jacobsLadderRevIterSum μ k ~[atTop] (fun T : ℝ ↦ (k : ℝ) * T) ∧
      Tendsto (jacobsLadderRevIterSum μ k) atTop atTop := by
  have heq : jacobsLadderRevIterSum μ k ~[atTop] fun T : ℝ ↦ (k : ℝ) * T := by
    have hs := isEquivalent_finsetSum_of_eventually_nonneg (Finset.range k)
      (f := fun r T ↦ jacobsLadderRevIter μ r T) (g := fun _ T ↦ T)
      (fun _ _ ↦ eventually_ge_atTop 0)
      fun r _ ↦ jacobsLadderRevIter_isEquivalent_id hμ r
    exact hs.congr_right (Eventually.of_forall fun T ↦ by simp [Finset.sum_const, nsmul_eq_mul])
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have htend : Tendsto (fun T : ℝ ↦ (k : ℝ) * T) atTop atTop :=
    tendsto_id.const_mul_atTop hk_pos
  exact ⟨heq, heq.symm.tendsto_atTop htend⟩

/-! ### 2. Multiplicative, Additive, and Mixed Laws (Sections 1.2 & 5) -/

/-- Relative error form of Theorem 1 for any exponent $a \ge 0$ (eq. `(5.1)`):
$\frac{1}{(1 - \gamma)\overset{r-1}{T}} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt - 1 = O(T^{-1 + a + \delta})$ for all $\delta > 0$. -/
theorem jacobsLadderIncrement_div_isBigO {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ r T - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  have h1 := corollary_1 hμ ha0 ha hr1 hrk hδ
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  refine (h1.const_mul_left (1 - Real.eulerMascheroniConstant)⁻¹).congr_left fun T ↦ ?_
  field_simp [h1γ]

/-- Specialization of eq. `(5.1)` to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta})$. -/
theorem jacobsLadderIncrement_div_isBigO_ingham {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ r T - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_div_isBigO hμ (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of eq. `(5.1)` to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{-2/3 + \delta})$. -/
theorem jacobsLadderIncrement_div_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ r T - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_div_isBigO hμ (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- Product relative-error identity for any exponent $0 \le a < 1$ (eq. `(5.2)`):
$\frac{1}{\prod_{r=1}^k (1 - \gamma)\overset{r-1}{T}} \prod_{r=1}^k
\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt - 1 =
O(T^{-1 + a + \delta})$ for all $\delta > 0$. -/
theorem prod_jacobsLadderIncrement_div_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∏ r ∈ Finset.Icc 1 k,
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        (∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  let δ' : ℝ := min δ (1 - a)
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have he_le : -1 + a + δ' ≤ 0 := by
    have : δ' ≤ 1 - a := min_le_right _ _
    linarith
  have hprod := finsetProd_sub_one_isBigO (s := Finset.Icc 1 k)
    (f := fun r T ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ r T)
    he_le fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      exact jacobsLadderIncrement_div_isBigO hμ ha0 ha hr.1 hr.2 hδ'_pos
  refine (hprod.trans (isBigO_rpow_of_le (by linarith))).congr_left fun T ↦ ?_
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

/-- Specialization of eq. `(5.2)` to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta})$. -/
theorem prod_jacobsLadderIncrement_div_isBigO_ingham {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∏ r ∈ Finset.Icc 1 k,
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        (∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) := by
  have h := prod_jacobsLadderIncrement_div_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') k hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of eq. `(5.2)` to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{-2/3 + \delta})$. -/
theorem prod_jacobsLadderIncrement_div_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∏ r ∈ Finset.Icc 1 k,
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        (∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := prod_jacobsLadderIncrement_div_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') k hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- First-increment relative-error identity (eq. `(5.3)`):
$\frac{1}{(1 - \gamma) T} \int_T^{\overset{1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt - 1 =
O(T^{-1 + a + \delta})$ for all $\delta > 0$. -/
theorem jacobsLadderIncrement_one_div_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * T)⁻¹ * jacobsLadderIncrement μ 1 T - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  simpa using jacobsLadderIncrement_div_isBigO hμ ha0 ha (k := 1) (r := 1) le_rfl le_rfl hδ

/-- Specialization of eq. `(5.3)` to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{-2/3 + \delta})$. -/
theorem jacobsLadderIncrement_one_div_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * T)⁻¹ * jacobsLadderIncrement μ 1 T - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_one_div_isBigO hμ (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- Quantitative multiplicative relative-error estimate (eqs. `(5.4)`–`(5.5)`):
for $X(T) = \prod_{r=0}^{k-1} \overset{r}{T}$ ($k \ge 1$) and $0 \le a < 1$,
$\frac{1}{(1 - \gamma) X(T)} \int_{X(T)}^{[X(T)]^1} \lvert \zeta(1/2 + it) \rvert^2\,dt - 1 =
O(T^{-1 + a + \delta})$ for all $\delta > 0$. -/
theorem jacobsLadderIncrement_prod_div_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  let δ' : ℝ := min δ (1 - a)
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have he_le : -1 + a + δ' ≤ 0 := by
    have : δ' ≤ 1 - a := min_le_right _ _
    linarith
  obtain ⟨hX_eq, hX_tend⟩ := jacobsLadderRevIterProd_isEquivalent_pow hμ hk
  have hcomp := (jacobsLadderIncrement_one_div_isBigO hμ ha0 ha hδ'_pos).comp_tendsto hX_tend
  have hX_rpow : (fun T : ℝ ↦ (jacobsLadderRevIterProd μ k T) ^ (-1 + a + δ')) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
    have hbd := hX_eq.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨(1 / 2 : ℝ) ^ (-1 + a + δ'), ?_⟩
    filter_upwards [hbd, eventually_ge_atTop (1 : ℝ)] with T hT hT1
    have hT0 : 0 < T := by linarith
    have hTk0 : 0 < T ^ k := pow_pos hT0 k
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hTk0.le] at hT
    dsimp only [Pi.sub_apply] at hT
    have hX_lo : (1 / 2 : ℝ) * T ^ k ≤ jacobsLadderRevIterProd μ k T := by
      linarith [(abs_le.mp hT).1]
    have hX_pos : 0 < jacobsLadderRevIterProd μ k T := lt_of_lt_of_le (by positivity) hX_lo
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _)]
    have hrpow1 : (jacobsLadderRevIterProd μ k T) ^ (-1 + a + δ') ≤
        ((1 / 2 : ℝ) * T ^ k) ^ (-1 + a + δ') :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX_lo he_le
    rw [Real.mul_rpow (by norm_num) hTk0.le, ← Real.rpow_natCast T k,
      ← Real.rpow_mul hT0.le] at hrpow1
    have hk_exp : (k : ℝ) * (-1 + a + δ') ≤ -1 + a + δ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hrpow2 : T ^ ((k : ℝ) * (-1 + a + δ')) ≤ T ^ (-1 + a + δ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 hk_exp
    exact hrpow1.trans (mul_le_mul_of_nonneg_left hrpow2 (Real.rpow_nonneg (by norm_num) _))
  exact hcomp.trans hX_rpow

/-- Specialization of eqs. `(5.4)`–`(5.5)` to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta})$. -/
theorem jacobsLadderIncrement_prod_div_isBigO_ingham {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_prod_div_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of eqs. `(5.4)`–`(5.5)` to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{-2/3 + \delta})$. -/
theorem jacobsLadderIncrement_prod_div_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_prod_div_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

private lemma prod_Icc_const_mul_jacobsLadderRevIter (μ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    ∏ r ∈ Finset.Icc 1 k, (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T =
      (1 - Real.eulerMascheroniConstant) ^ (k - 1) *
        ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T) := by
  rw [prod_Icc_eq_prod_range, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp only [Nat.add_sub_cancel]
  rw [← jacobsLadderRevIterProd_def,
    show (1 - Real.eulerMascheroniConstant) ^ k =
      (1 - Real.eulerMascheroniConstant) ^ (k - 1) * (1 - Real.eulerMascheroniConstant) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
  ring

/-- Literal uncancelled product form of eq. `(5.5)` for any exponent $0 \le a < 1$:
$$
  \left(\frac{1}{(1 - \gamma)^{k-1}} \prod_{r=1}^k (1 - \gamma)\overset{r-1}{T}\right)^{-1}
  \int_{X(T)}^{[X(T)]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt - 1 =
  O(T^{-1 + a + \delta})
$$
where $X(T) = \prod_{r=0}^{k-1} \overset{r}{T}$ ($k \ge 1$) and $\delta > 0$. -/
theorem jacobsLadderIncrement_prod_div_prod_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
        ∏ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  refine (jacobsLadderIncrement_prod_div_isBigO hμ ha0 ha1 ha hk hδ).congr_left fun T ↦ ?_
  rw [prod_Icc_const_mul_jacobsLadderRevIter μ hk T]
  have hpow : (1 - Real.eulerMascheroniConstant) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ complementaryEulerConst_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

/-- Specialization of the uncancelled product form of eq. `(5.5)` to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta})$. -/
theorem jacobsLadderIncrement_prod_div_prod_isBigO_ingham {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
        ∏ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_prod_div_prod_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of the uncancelled product form of eq. `(5.5)` to Balasubramanian's exponent
$a = 1/3$: remainder $O(T^{-2/3 + \delta})$. -/
theorem jacobsLadderIncrement_prod_div_prod_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
        ∏ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)⁻¹ *
        jacobsLadderIncrement μ 1 (jacobsLadderRevIterProd μ k T) - 1) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := jacobsLadderIncrement_prod_div_prod_isBigO hμ (by norm_num) (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- **Multiplicative Law** and **Corollary 5** (`arXiv:2304.09267`, eqs. `(1.7)`–`(1.8)` and
`(5.6)`): for every fixed $k \ge 1$,
$$
  \int_{T \cdot \overset{1}{T} \cdots \overset{k-1}{T}}^{[T \cdot \overset{1}{T} \cdots
  \overset{k-1}{T}]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \sim \frac{1}{(1 - \gamma)^{k-1}} \prod_{r=1}^k
  \int_{\overset{r-1}{T}}^{\overset{r}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right)
  \right\rvert^2 dt \qquad (T \to \infty).
$$ -/
theorem multiplicative_law {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterProd μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
          ∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T := by
  obtain ⟨_, hX_tend⟩ := jacobsLadderRevIterProd_isEquivalent_pow hμ hk
  have h1 := (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).comp_tendsto
    hX_tend
  have h_lhs : (fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterProd μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T :=
    h1.congr_left (Eventually.of_forall fun T ↦ by
      dsimp only [Function.comp_apply]
      rw [jacobsLadderIncrement_one])
  have hprod := IsEquivalent.finsetProd (s := Finset.Icc 1 k)
    (f := fun r T ↦ jacobsLadderIncrement μ r T)
    (g := fun r T ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)
    fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      exact jacobsLadderIncrement_isEquivalent hμ hr.1 hr.2
  have h_rhs_raw : (fun T : ℝ ↦ ∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) ~[atTop]
      fun T : ℝ ↦
        (1 - Real.eulerMascheroniConstant) ^ (k - 1) *
          ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T) :=
    hprod.congr_right (Eventually.of_forall fun T ↦ prod_Icc_const_mul_jacobsLadderRevIter μ hk T)
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  have hconst : (fun _ : ℝ ↦ ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹) ~[atTop]
      fun _ : ℝ ↦ ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ := IsEquivalent.refl
  have h_rhs : (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
        ∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T := by
    refine (hconst.mul h_rhs_raw).congr_right (Eventually.of_forall fun T ↦ ?_)
    dsimp only [Pi.mul_apply]
    have hpow : (1 - Real.eulerMascheroniConstant) ^ (k - 1) ≠ 0 := pow_ne_zero _ h1γ
    calc
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
          ((1 - Real.eulerMascheroniConstant) ^ (k - 1) *
            ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T))
          = (((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
              (1 - Real.eulerMascheroniConstant) ^ (k - 1)) *
              ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T) := by ring
      _ = (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIterProd μ k T := by
            rw [inv_mul_cancel₀ hpow, one_mul]
  exact h_lhs.trans h_rhs.symm

/-- **Corollary 5** (`arXiv:2304.09267`, eq. `(5.6)`): alias for `multiplicative_law`. -/
theorem corollary_5 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) :
    (fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterProd μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
          ∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T :=
  multiplicative_law hμ hk

/-- **Remark 17** (`arXiv:2304.09267`, eq. `(5.7)`): power-law asymptotic
$$
  \int_{T^k}^{[T^k]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \sim \frac{1}{(1 - \gamma)^{k-1}} \left(
    \int_T^{\overset{1}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \right)^k \qquad (T \to \infty)
$$
for every fixed $k \ge 1$. -/
theorem remark_17_pow_law {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun T : ℝ ↦
      ∫ t in (T ^ k)..(jacobsLadderRevStep μ (T ^ k)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ * (jacobsLadderIncrement μ 1 T) ^ k := by
  have htend : Tendsto (fun T : ℝ ↦ T ^ k) atTop atTop := tendsto_pow_atTop (by omega)
  have h1 := (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).comp_tendsto
    htend
  have h_lhs : (fun T : ℝ ↦
      ∫ t in (T ^ k)..(jacobsLadderRevStep μ (T ^ k)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T ^ k :=
    h1.congr_left (Eventually.of_forall fun T ↦ by
      dsimp only [Function.comp_apply]
      rw [jacobsLadderIncrement_one])
  have h_inc1 : jacobsLadderIncrement μ 1 ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
    (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).congr_right
      (Eventually.of_forall fun T ↦ by simp)
  have h_pow : (fun T : ℝ ↦ (jacobsLadderIncrement μ 1 T) ^ k) ~[atTop]
      fun T : ℝ ↦
        (1 - Real.eulerMascheroniConstant) ^ (k - 1) *
          ((1 - Real.eulerMascheroniConstant) * T ^ k) := by
    refine (h_inc1.pow k).congr_right (Eventually.of_forall fun T ↦ ?_)
    dsimp only [Pi.pow_apply]
    rw [mul_pow,
      show (1 - Real.eulerMascheroniConstant) ^ k =
        (1 - Real.eulerMascheroniConstant) ^ (k - 1) * (1 - Real.eulerMascheroniConstant) by
        rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  have hconst : (fun _ : ℝ ↦ ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹) ~[atTop]
      fun _ : ℝ ↦ ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ := IsEquivalent.refl
  have h_rhs : (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ * (jacobsLadderIncrement μ 1 T) ^ k) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T ^ k := by
    refine (hconst.mul h_pow).congr_right (Eventually.of_forall fun T ↦ ?_)
    dsimp only [Pi.mul_apply]
    have hpow : (1 - Real.eulerMascheroniConstant) ^ (k - 1) ≠ 0 := pow_ne_zero _ h1γ
    calc
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
          ((1 - Real.eulerMascheroniConstant) ^ (k - 1) *
            ((1 - Real.eulerMascheroniConstant) * T ^ k))
          = (((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
              (1 - Real.eulerMascheroniConstant) ^ (k - 1)) *
              ((1 - Real.eulerMascheroniConstant) * T ^ k) := by ring
      _ = (1 - Real.eulerMascheroniConstant) * T ^ k := by
            rw [inv_mul_cancel₀ hpow, one_mul]
  exact h_lhs.trans h_rhs.symm

/-- **Remark 18** (`arXiv:2304.09267`, eq. `(5.8)`): quantitative additive formula
$$
  \int_{T + \overset{1}{T} + \cdots + \overset{k-1}{T}}^{[T + \overset{1}{T} + \cdots +
  \overset{k-1}{T}]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt =
  \sum_{r=1}^k (1 - \gamma)\overset{r-1}{T} + O(T^{a + \delta}) \qquad (T \to \infty)
$$
for every $k \ge 1$, $a \ge 0$, and $\delta > 0$. -/
theorem remark_18_additive_law_isBigO {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        ∑ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  obtain ⟨hS_eq, hS_tend⟩ := jacobsLadderRevIterSum_isEquivalent_mul hμ hk
  have h1 := (theorem_1 hμ ha0 ha (k := 1) (r := 1) le_rfl le_rfl hδ).comp_tendsto hS_tend
  have had_pos : 0 < a + δ := by linarith
  have hS_rpow : (fun T : ℝ ↦ (jacobsLadderRevIterSum μ k T) ^ (a + δ)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
    have hbd := hS_eq.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨((3 / 2 : ℝ) * (k : ℝ)) ^ (a + δ), ?_⟩
    filter_upwards [hbd, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    have hkT0 : 0 ≤ (k : ℝ) * T := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hkT0] at hT
    dsimp only [Pi.sub_apply] at hT
    have hS_nn : 0 ≤ jacobsLadderRevIterSum μ k T := by linarith [(abs_le.mp hT).1]
    have hS_le : jacobsLadderRevIterSum μ k T ≤ ((3 / 2 : ℝ) * (k : ℝ)) * T := by
      linarith [(abs_le.mp hT).2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hS_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0 _)]
    calc
      (jacobsLadderRevIterSum μ k T) ^ (a + δ)
          ≤ (((3 / 2 : ℝ) * (k : ℝ)) * T) ^ (a + δ) :=
            Real.rpow_le_rpow hS_nn hS_le had_pos.le
      _ = ((3 / 2 : ℝ) * (k : ℝ)) ^ (a + δ) * T ^ (a + δ) :=
            Real.mul_rpow (by positivity) hT0
  refine (h1.trans hS_rpow).congr_left fun T ↦ ?_
  dsimp only [Function.comp_apply]
  rw [jacobsLadderIncrement_one, jacobsLadderRevIter_zero,
    sum_Icc_eq_sum_range (g := fun r ↦
      (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T)]
  simp [jacobsLadderRevIterSum_def, Finset.mul_sum]

/-- Specialization of **Remark 18** (`arXiv:2304.09267`, eq. `(5.8)`) to Ingham's exponent
$a = 1/2$: remainder $O(T^{1/2 + \delta})$. -/
theorem remark_18_additive_law_isBigO_ingham {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        ∑ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) :=
  remark_18_additive_law_isBigO hμ (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hk hδ

/-- Specialization of **Remark 18** (`arXiv:2304.09267`, eq. `(5.8)`) to Balasubramanian's
exponent $a = 1/3$: remainder $O(T^{1/3 + \delta})$. -/
theorem remark_18_additive_law_isBigO_balasubramanian {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        ∑ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) :=
  remark_18_additive_law_isBigO hμ (by norm_num)
    (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hk hδ

/-- **Additive Law** (`arXiv:2304.09267`, eq. `(1.9)`): for every fixed $k \ge 1$,
$$
  \int_{T + \overset{1}{T} + \cdots + \overset{k-1}{T}}^{[T + \overset{1}{T} + \cdots +
  \overset{k-1}{T}]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \sim \sum_{r=1}^k \int_{\overset{r-1}{T}}^{\overset{r}{T}}
  \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \qquad (T \to \infty).
$$ -/
theorem additive_law {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) :
    (fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ ∑ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T := by
  obtain ⟨_, hS_tend⟩ := jacobsLadderRevIterSum_isEquivalent_mul hμ hk
  have h1 := (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).comp_tendsto
    hS_tend
  have h_lhs : (fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ∑ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T := by
    refine (h1.congr_left (Eventually.of_forall fun T ↦ ?_)).congr_right
      (Eventually.of_forall fun T ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [jacobsLadderIncrement_one]
    · dsimp only [Function.comp_apply]
      rw [jacobsLadderRevIter_zero, jacobsLadderRevIterSum_def, Finset.mul_sum,
        sum_Icc_eq_sum_range]
      simp
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have h_rhs : (fun T : ℝ ↦ ∑ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) ~[atTop]
      fun T : ℝ ↦
        ∑ r ∈ Finset.Icc 1 k,
          (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T := by
    refine isEquivalent_finsetSum_of_eventually_nonneg (Finset.Icc 1 k) ?_ ?_
    · intro r _
      have hr_nn := (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).eventually_nonneg
        (eventually_ge_atTop (0 : ℝ))
      filter_upwards [hr_nn] with T hT0
      exact mul_nonneg h1γ.le hT0
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact jacobsLadderIncrement_isEquivalent hμ hr.1 hr.2
  exact h_lhs.trans h_rhs.symm

/-- **Mixed Law** (`arXiv:2304.09267`, eq. `(1.10)`):
$$
  \int_{T + \overset{1}{T}\overset{2}{T}}^{[T + \overset{1}{T}\overset{2}{T}]^1}
  \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \sim
  \int_T^{\overset{1}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt +
  \frac{1}{1 - \gamma}
  \int_{\overset{1}{T}}^{[\overset{1}{T}]^1}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \cdot
  \int_{\overset{2}{T}}^{[\overset{2}{T}]^1}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \qquad (T \to \infty).
$$ -/
theorem mixed_law {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∫ t in (T + jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T)..
          (jacobsLadderRevStep μ (T + jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        (∫ t in T..(jacobsLadderRevStep μ T),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
        (1 - Real.eulerMascheroniConstant)⁻¹ *
          (∫ t in (jacobsLadderRevIter μ 1 T)..(jacobsLadderRevStep μ (jacobsLadderRevIter μ 1 T)),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
          (∫ t in (jacobsLadderRevIter μ 2 T)..(jacobsLadderRevStep μ (jacobsLadderRevIter μ 2 T)),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  let M : ℝ → ℝ := fun T ↦ T + jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T
  have h12 : (fun T : ℝ ↦ jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T) ~[atTop]
      fun T : ℝ ↦ T ^ 2 :=
    ((jacobsLadderRevIter_isEquivalent_id hμ 1).mul
      (jacobsLadderRevIter_isEquivalent_id hμ 2)).congr_right
      (Eventually.of_forall fun T ↦ by simp [sq])
  have hM_tend : Tendsto M atTop atTop := by
    have h12_tend : Tendsto (fun T : ℝ ↦ jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T)
        atTop atTop :=
      h12.symm.tendsto_atTop (tendsto_pow_atTop (by norm_num))
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨T₁, hT₁⟩ := tendsto_atTop_atTop.mp h12_tend (max b 0)
    refine ⟨max T₁ (max b 0), fun T hT ↦ ?_⟩
    have h1 : max b 0 ≤ jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T :=
      hT₁ T ((le_max_left _ _).trans hT)
    have h2 : max b 0 ≤ T := (le_max_right _ _).trans hT
    dsimp only [M]
    linarith [le_max_left b 0, le_max_right b 0]
  have h_lhs : (fun T : ℝ ↦
      ∫ t in (M T)..(jacobsLadderRevStep μ (M T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        (1 - Real.eulerMascheroniConstant) * T +
          (1 - Real.eulerMascheroniConstant) *
            (jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T) := by
    have h := (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).comp_tendsto
      hM_tend
    refine (h.congr_left (Eventually.of_forall fun T ↦ ?_)).congr_right
      (Eventually.of_forall fun T ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [jacobsLadderIncrement_one]
    · dsimp only [Function.comp_apply, M]
      rw [jacobsLadderRevIter_zero]
      ring
  have h1γ_pos : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have h1γ_ne : 1 - Real.eulerMascheroniConstant ≠ 0 := h1γ_pos.ne'
  have h_term1 : (fun T : ℝ ↦
      ∫ t in T..(jacobsLadderRevStep μ T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    refine ((jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).congr_left
      (Eventually.of_forall fun T ↦ ?_)).congr_right (Eventually.of_forall fun T ↦ ?_)
    · rw [jacobsLadderIncrement_one]
    · dsimp only
      rw [Nat.sub_self, jacobsLadderRevIter_zero]
  have h_term2_raw : (fun T : ℝ ↦
      (∫ t in (jacobsLadderRevIter μ 1 T)..(jacobsLadderRevStep μ (jacobsLadderRevIter μ 1 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
      (∫ t in (jacobsLadderRevIter μ 2 T)..(jacobsLadderRevStep μ (jacobsLadderRevIter μ 2 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ 1 T) *
          ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ 2 T) := by
    have h2 := jacobsLadderIncrement_isEquivalent hμ (k := 3) (r := 2) (by norm_num) (by norm_num)
    have h3 := jacobsLadderIncrement_isEquivalent hμ (k := 3) (r := 3) (by norm_num) (by norm_num)
    refine (h2.mul h3).congr_left (Eventually.of_forall fun T ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [jacobsLadderIncrement_def, jacobsLadderIncrement_def]
    simp only [Nat.reduceSub, jacobsLadderRevIter_succ]
  have hconst_inv : (fun _ : ℝ ↦ (1 - Real.eulerMascheroniConstant)⁻¹) ~[atTop]
      fun _ : ℝ ↦ (1 - Real.eulerMascheroniConstant)⁻¹ := IsEquivalent.refl
  have h_term2 : (fun T : ℝ ↦
      (1 - Real.eulerMascheroniConstant)⁻¹ *
        (∫ t in (jacobsLadderRevIter μ 1 T)..
            (jacobsLadderRevStep μ (jacobsLadderRevIter μ 1 T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
        (∫ t in (jacobsLadderRevIter μ 2 T)..
            (jacobsLadderRevStep μ (jacobsLadderRevIter μ 2 T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ~[atTop]
      fun T : ℝ ↦
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T) := by
    refine ((hconst_inv.mul h_term2_raw).congr_left
      (Eventually.of_forall fun T ↦ by dsimp only [Pi.mul_apply]; ring)).congr_right
      (Eventually.of_forall fun T ↦ ?_)
    have hinv : (1 - Real.eulerMascheroniConstant)⁻¹ *
        (1 - Real.eulerMascheroniConstant) = 1 := inv_mul_cancel₀ h1γ_ne
    calc
      (1 - Real.eulerMascheroniConstant)⁻¹ *
          ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ 1 T *
            ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ 2 T))
          = ((1 - Real.eulerMascheroniConstant)⁻¹ * (1 - Real.eulerMascheroniConstant)) *
              ((1 - Real.eulerMascheroniConstant) *
                (jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T)) := by ring
      _ = (1 - Real.eulerMascheroniConstant) *
            (jacobsLadderRevIter μ 1 T * jacobsLadderRevIter μ 2 T) := by rw [hinv, one_mul]
  have h1_nn := (jacobsLadderRevIter_isEquivalent_id hμ 1).eventually_nonneg
    (eventually_ge_atTop (0 : ℝ))
  have h2_nn := (jacobsLadderRevIter_isEquivalent_id hμ 2).eventually_nonneg
    (eventually_ge_atTop (0 : ℝ))
  have h_rhs := isEquivalent_add_of_eventually_nonneg
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; positivity)
    (by
      filter_upwards [h1_nn, h2_nn] with T hT1 hT2
      exact mul_nonneg h1γ_pos.le (mul_nonneg hT1 hT2))
    h_term1 h_term2
  exact h_lhs.trans h_rhs.symm

/-! ### 3. Multiple Integral over $\square_k \subset \mathbb{R}^k$ and Remark 2 Printed-Formula Note
    (eqs. `(1.11)`–`(1.12)`) -/

/-- The $k$-dimensional coordinate box $\square_k \subset \mathbb{R}^k$ of Remark 2 (eq. `(1.12)`):
$\square_k = \{ x \in \mathbb{R}^k \mid 0 \le x_{r-1} \le \overset{r}{T} - \overset{r-1}{T},\
r = 1, \dots, k \}$. -/
noncomputable def jacobsLadderBox (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun r : Fin k ↦
    Set.Icc 0 (jacobsLadderRevIter μ (r.1 + 1) T - jacobsLadderRevIter μ r.1 T)

/-- Definitional expansion of `jacobsLadderBox`. -/
theorem jacobsLadderBox_def (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    jacobsLadderBox μ k T =
      Set.pi Set.univ fun r : Fin k ↦
        Set.Icc 0 (jacobsLadderRevIter μ (r.1 + 1) T - jacobsLadderRevIter μ r.1 T) :=
  rfl

/-- Exact Fubini product identity over $\square_k \subset \mathbb{R}^k$: whenever
$\overset{r-1}{T} \le \overset{r}{T}$ for all $1 \le r \le k$,
$$
  \int_{\square_k} \prod_{r=1}^k \left\lvert \zeta\!\left(\tfrac{1}{2} +
    i(x_{r-1} + \overset{r-1}{T})\right) \right\rvert^2 dx_0 \cdots dx_{k-1}
  = \prod_{r=1}^k \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt.
$$ -/
theorem boxIntegral_jacobsLadderIncrement_eq_prod {μ : ℝ → ℝ} {k : ℕ} {T : ℝ}
    (hmono : ∀ r : Fin k, jacobsLadderRevIter μ r.1 T ≤ jacobsLadderRevIter μ (r.1 + 1) T) :
    (∫ x in jacobsLadderBox μ k T,
      ∏ r : Fin k,
        ‖riemannZeta ((1 / 2 : ℂ) + ((x r + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
          Complex.I)‖ ^ 2) =
      ∏ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T := by
  rw [jacobsLadderBox_def, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (f := fun (r : Fin k) (x : ℝ) ↦
        ‖riemannZeta ((1 / 2 : ℂ) + ((x + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
          Complex.I)‖ ^ 2)]
  have hcoord : ∀ r : Fin k,
      (∫ x : ℝ in Set.Icc 0 (jacobsLadderRevIter μ (r.1 + 1) T - jacobsLadderRevIter μ r.1 T),
        ‖riemannZeta ((1 / 2 : ℂ) + ((x + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
          Complex.I)‖ ^ 2) =
      jacobsLadderIncrement μ (r.1 + 1) T := by
    intro r
    have hgap_nn : 0 ≤ jacobsLadderRevIter μ (r.1 + 1) T - jacobsLadderRevIter μ r.1 T :=
      sub_nonneg.mpr (hmono r)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hgap_nn,
      intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        (jacobsLadderRevIter μ r.1 T),
      zero_add, sub_add_cancel, jacobsLadderIncrement_succ]
  simp_rw [hcoord]
  rw [Fin.prod_univ_eq_prod_range (fun r ↦ jacobsLadderIncrement μ (r + 1) T) k]
  exact (prod_Icc_eq_prod_range (fun r ↦ jacobsLadderIncrement μ r T) k).symm

/-- Repaired Remark 2 formula (`arXiv:2304.09267`, eq. `(1.11)` with $(1 - c)^{-(k-1)}$ restored):
$$
  \frac{1}{(1 - \gamma)^{k-1}} \int_{\square_k} \prod_{r=1}^k \left\lvert \zeta\!\left(
    \tfrac{1}{2} + i(x_{r-1} + \overset{r-1}{T})\right) \right\rvert^2 dx_0 \cdots dx_{k-1}
  \sim \int_{T \cdot \overset{1}{T} \cdots \overset{k-1}{T}}^{[T \cdot \overset{1}{T} \cdots
  \overset{k-1}{T}]^1} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \qquad (T \to \infty).
$$ -/
theorem boxIntegral_jacobsLadderIncrement_isEquivalent {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) :
    (fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ *
        ∫ x in jacobsLadderBox μ k T,
          ∏ r : Fin k,
            ‖riemannZeta ((1 / 2 : ℂ) + ((x r + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
              Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
            (jacobsLadderRevIterProd μ k T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hmult := (multiplicative_law hμ hk).symm
  refine hmult.congr_left ?_
  filter_upwards [jacobsLadderRevIter_strictChain hμ k] with T ⟨hchain, _⟩
  have hmono : ∀ r : Fin k, jacobsLadderRevIter μ r.1 T ≤ jacobsLadderRevIter μ (r.1 + 1) T :=
    fun r ↦ (hchain (r.1 + 1) (Nat.succ_pos r.1) r.2).2.le
  rw [boxIntegral_jacobsLadderIncrement_eq_prod hmono]

/-- Counterexample refuting printed eq. `(1.11)` in Remark 2
(`main.tex:287-299`, `arXiv:2304.09267v1`): for every admissible
cutoff $\mu$ and every $k \ge 2$, omitting the factor $\frac{1}{(1 - c)^{k-1}}$ makes the
asymptotic equivalence false because $(1 - \gamma)^{k-1} < 1$. -/
theorem not_printed_eq_1_11 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((fun T : ℝ ↦
        ∫ x in jacobsLadderBox μ k T,
          ∏ r : Fin k,
            ‖riemannZeta ((1 / 2 : ℂ) + ((x r + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
              Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
            (jacobsLadderRevIterProd μ k T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  intro hBad
  have hk1 : 1 ≤ k := by omega
  have hGood := boxIntegral_jacobsLadderIncrement_isEquivalent hμ hk1
  obtain ⟨_, hX_tend⟩ := jacobsLadderRevIterProd_isEquivalent_pow hμ hk1
  have h1γ_pos : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have h1γ_lt : 1 - Real.eulerMascheroniConstant < 1 := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have h_mult_pos : ∀ᶠ T : ℝ in atTop,
      0 < ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterProd μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    have h1 := (jacobsLadderIncrement_isEquivalent hμ (k := 1) (r := 1) le_rfl le_rfl).comp_tendsto
      hX_tend
    refine h1.eventually_pos ?_
    filter_upwards [hX_tend.eventually_gt_atTop 0] with T hXT
    dsimp only [Function.comp_apply]
    rw [jacobsLadderRevIter_zero]
    exact mul_pos h1γ_pos hXT
  have h_box_pos : ∀ᶠ T : ℝ in atTop,
      0 < ∫ x in jacobsLadderBox μ k T,
        ∏ r : Fin k,
          ‖riemannZeta ((1 / 2 : ℂ) + ((x r + jacobsLadderRevIter μ r.1 T : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 :=
    hBad.eventually_pos h_mult_pos
  have h_div : (fun _ : ℝ ↦ ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹) ~[atTop]
      Function.const ℝ (1 : ℝ) := by
    refine ((hGood.div hBad).congr_left ?_).congr_right ?_
    · filter_upwards [h_box_pos] with T hBT
      exact mul_div_cancel_right₀ _ hBT.ne'
    · filter_upwards [h_mult_pos] with T hMT
      exact div_self hMT.ne'
  have h_const_eq : ((1 - Real.eulerMascheroniConstant) ^ (k - 1))⁻¹ = 1 :=
    tendsto_const_nhds_iff.mp h_div.tendsto_const
  have h_pow_eq : (1 - Real.eulerMascheroniConstant) ^ (k - 1) = 1 := inv_eq_one.mp h_const_eq
  have h_pow_lt : (1 - Real.eulerMascheroniConstant) ^ (k - 1) < 1 :=
    pow_lt_one₀ h1γ_pos.le h1γ_lt (by omega)
  linarith

/-- Concrete witness refuting printed eq. `(1.11)` on `standardLadderCutoff` ($8 y \log y$) at
$k = 2$. -/
theorem not_printed_eq_1_11_standard :
    ¬ ((fun T : ℝ ↦
        ∫ x in jacobsLadderBox standardLadderCutoff 2 T,
          ∏ r : Fin 2,
            ‖riemannZeta ((1 / 2 : ℂ) +
              ((x r + jacobsLadderRevIter standardLadderCutoff r.1 T : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ~[atTop]
      fun T : ℝ ↦
        ∫ t in (jacobsLadderRevIterProd standardLadderCutoff 2 T)..(jacobsLadderRevStep
            standardLadderCutoff (jacobsLadderRevIterProd standardLadderCutoff 2 T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
  not_printed_eq_1_11 isAdmissibleLadderCutoff_standard le_rfl

/-- **Remark 3 (multiplicative dependence)** (`arXiv:2304.09267`, eqs. `(1.13)` and `(1.7)`):
each increment $\int_{\overset{j-1}{T}}^{\overset{j}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$
($1 \le j \le k$) depends nonlinearly (asymptotically) on the remaining elements in eq. `(1.13)`. -/
theorem remark_3_multiplicative_dependence {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    jacobsLadderIncrement μ j ~[atTop] fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) ^ (k - 1) *
        ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
            (jacobsLadderRevIterProd μ k T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) /
        ∏ r ∈ (Finset.Icc 1 k).erase j, jacobsLadderIncrement μ r T := by
  have hk : 1 ≤ k := hj1.trans hjk
  have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have hpow : (1 - Real.eulerMascheroniConstant) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ h1γ.ne'
  have hmult := (multiplicative_law hμ hk).symm
  have hconst : (fun _ : ℝ ↦ (1 - Real.eulerMascheroniConstant) ^ (k - 1)) ~[atTop]
      fun _ : ℝ ↦ (1 - Real.eulerMascheroniConstant) ^ (k - 1) := IsEquivalent.refl
  have hmul : (fun T : ℝ ↦ jacobsLadderIncrement μ j T *
        ∏ r ∈ (Finset.Icc 1 k).erase j, jacobsLadderIncrement μ r T) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) ^ (k - 1) *
        ∫ t in (jacobsLadderRevIterProd μ k T)..(jacobsLadderRevStep μ
            (jacobsLadderRevIterProd μ k T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    refine (hconst.mul hmult).congr_left (Eventually.of_forall fun T ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
    exact (Finset.mul_prod_erase (Finset.Icc 1 k) (fun r ↦ jacobsLadderIncrement μ r T)
      hj_mem).symm
  have h_pos_each : ∀ r ∈ (Finset.Icc 1 k).erase j,
      ∀ᶠ T : ℝ in atTop, 0 < jacobsLadderIncrement μ r T := by
    intro r hr
    have hr_icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)
    refine (jacobsLadderIncrement_isEquivalent hμ hr_icc.1 hr_icc.2).eventually_pos ?_
    filter_upwards [(tendsto_jacobsLadderRevIter_atTop hμ (r - 1)).eventually_gt_atTop 0]
      with T hT0
    exact mul_pos h1γ hT0
  have h_prod_pos : ∀ᶠ T : ℝ in atTop,
      0 < ∏ r ∈ (Finset.Icc 1 k).erase j, jacobsLadderIncrement μ r T := by
    filter_upwards [eventually_all_mem_finset ((Finset.Icc 1 k).erase j) h_pos_each]
      with T hT
    exact Finset.prod_pos hT
  refine (hmul.div IsEquivalent.refl).congr_left ?_
  filter_upwards [h_prod_pos] with T hQ
  dsimp only [Pi.div_apply]
  exact mul_div_cancel_right₀ _ hQ.ne'

/-- **Remark 3 (additive dependence)** (`arXiv:2304.09267`, eqs. `(1.14)` and `(1.9)`):
each increment $\int_{\overset{j-1}{T}}^{\overset{j}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$
($1 \le j \le k$) depends linearly (asymptotically) on the remaining elements in eq. `(1.14)`. -/
theorem remark_3_additive_dependence {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    jacobsLadderIncrement μ j ~[atTop] fun T : ℝ ↦
      (∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        ∑ r ∈ (Finset.Icc 1 k).erase j, jacobsLadderIncrement μ r T := by
  have hk : 1 ≤ k := hj1.trans hjk
  have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
  have hadd := additive_law hμ hk
  have hconst : (fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant) ~[atTop]
      fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant := IsEquivalent.refl
  have hIr_eq : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      jacobsLadderIncrement μ r ~[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
    fun r hr1 hrk ↦
      (jacobsLadderIncrement_isEquivalent hμ hr1 hrk).trans
        (hconst.mul (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)))
  have h_sum_O : (fun T : ℝ ↦ ∑ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) =O[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have hs : (∑ r ∈ Finset.Icc 1 k, fun T : ℝ ↦ jacobsLadderIncrement μ r T) =O[atTop]
        fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
      IsBigO.sum fun r hr ↦ by
        have hr_icc := Finset.mem_Icc.mp hr
        exact (hIr_eq r hr_icc.1 hr_icc.2).isBigO
    exact hs.congr_left fun T ↦ by simp
  have h_sum_Oj : (fun T : ℝ ↦ ∑ r ∈ Finset.Icc 1 k, jacobsLadderIncrement μ r T) =O[atTop]
      jacobsLadderIncrement μ j :=
    h_sum_O.trans (hIr_eq j hj1 hjk).symm.isBigO
  have hlo : (fun T : ℝ ↦
      ((∫ t in (jacobsLadderRevIterSum μ k T)..(jacobsLadderRevStep μ
          (jacobsLadderRevIterSum μ k T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        ∑ r ∈ (Finset.Icc 1 k).erase j, jacobsLadderIncrement μ r T) -
        jacobsLadderIncrement μ j T) =o[atTop] jacobsLadderIncrement μ j := by
    refine (hadd.isLittleO.trans_isBigO h_sum_Oj).congr_left fun T ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun r ↦ jacobsLadderIncrement μ r T) hj_mem]
    ring
  exact IsEquivalent.symm hlo

/-! ### 4. Distance Between Integration Segments (Remark 4, eqs. `(1.15)`–`(1.16)`) -/

private lemma setDist_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hgap : b₂ ≤ a₁) :
    Metric.setDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) = a₁ - b₂ := by
  have ha₁ : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, h₁⟩
  have hb₂ : b₂ ∈ Set.Icc a₂ b₂ := ⟨h₂, le_rfl⟩
  apply le_antisymm
  · refine (Metric.setDist_le_dist_of_mem ha₁ hb₂).trans_eq ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgap)]
  · refine (Metric.le_setDist_iff ⟨a₁, ha₁⟩ ⟨b₂, hb₂⟩).mpr fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    exact (by linarith [hx.1, hy.2] : a₁ - b₂ ≤ x - y).trans (le_abs_self _)

/-- **Remark 4** (`arXiv:2304.09267`, eq. `(1.15)`): for every $k \ge 2$ and $\varepsilon > 0$,
eventually as $T \to \infty$ the distance between the integration segments
$[T \cdot \overset{1}{T} \cdots \overset{k-1}{T}, [T \cdot \overset{1}{T} \cdots
\overset{k-1}{T}]^1]$ and $[\overset{k-1}{T}, \overset{k}{T}]$ satisfies
$$
  \rho_k = T \cdot \overset{1}{T} \cdots \overset{k-1}{T} - \overset{k}{T}
  > T^k - (1 + \varepsilon) T > 0.9 \cdot T^k.
$$ -/
theorem remark_4_segment_dist {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      Metric.setDist
          (Set.Icc (jacobsLadderRevIterProd μ k T)
            (jacobsLadderRevStep μ (jacobsLadderRevIterProd μ k T)))
          (Set.Icc (jacobsLadderRevIter μ (k - 1) T) (jacobsLadderRevIter μ k T)) =
        jacobsLadderRevIterProd μ k T - jacobsLadderRevIter μ k T ∧
      jacobsLadderRevIterProd μ k T - jacobsLadderRevIter μ k T > T ^ k - (1 + ε) * T ∧
      T ^ k - (1 + ε) * T > (9 / 10 : ℝ) * T ^ k := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, hX_tend⟩ := jacobsLadderRevIterProd_isEquivalent_pow hμ hk1
  have hstep_gt : ∀ᶠ T : ℝ in atTop,
      jacobsLadderRevIterProd μ k T < jacobsLadderRevStep μ (jacobsLadderRevIterProd μ k T) :=
    hX_tend.eventually (id_lt_jacobsLadderRevStep hμ)
  have hk_bd := (jacobsLadderRevIter_isEquivalent_id hμ k).isLittleO.bound (half_pos hε0)
  filter_upwards [jacobsLadderRevIter_strictChain hμ k, hstep_gt, hk_bd,
    eventually_ge_atTop (max 20 (20 * (1 + ε)))] with T ⟨hchain, hord⟩ hstep hkbd hTmax
  have hT20 : (20 : ℝ) ≤ T := (le_max_left _ _).trans hTmax
  have hTε : 20 * (1 + ε) ≤ T := (le_max_right _ _).trans hTmax
  have hT0 : 0 < T := by linarith
  have hprod_gt : T ^ k < jacobsLadderRevIterProd μ k T := by
    have h1_mem : (1 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hcard : ((Finset.range k).erase 1).card = k - 1 := by
      rw [Finset.card_erase_of_mem h1_mem, Finset.card_range]
    have h_rest_ge : T ^ (k - 1) ≤ ∏ r ∈ (Finset.range k).erase 1, jacobsLadderRevIter μ r T := by
      have hpow_rest : T ^ (k - 1) = ∏ _r ∈ (Finset.range k).erase 1, T := by
        simp [Finset.prod_const, hcard]
      rw [hpow_rest]
      suffices hgen : ∀ s : Finset ℕ,
          (∀ r ∈ s, T ≤ jacobsLadderRevIter μ r T) →
          ∏ _r ∈ s, T ≤ ∏ r ∈ s, jacobsLadderRevIter μ r T by
        refine hgen ((Finset.range k).erase 1) fun r hr ↦ ?_
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
        · simp
        · exact (hord 0 r (Nat.zero_le k)
            (Finset.mem_range.mp (Finset.mem_of_mem_erase hr)).le hr0).le
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have ha_le : T ≤ jacobsLadderRevIter μ a T := hs a (Finset.mem_insert_self a s)
          have hs_le : ∏ _r ∈ s, T ≤ ∏ r ∈ s, jacobsLadderRevIter μ r T :=
            ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
          have hprod_nn : 0 ≤ ∏ _r ∈ s, T := Finset.prod_nonneg fun _ _ ↦ hT0.le
          exact mul_le_mul ha_le hs_le hprod_nn (by linarith)
    have h1_lt : T < jacobsLadderRevIter μ 1 T := by
      simpa using hord 0 1 (Nat.zero_le k) (by omega) one_pos
    have hpow_eq : T ^ k = T * T ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [jacobsLadderRevIterProd_def, ← Finset.mul_prod_erase (Finset.range k) _ h1_mem, hpow_eq]
    calc
      T * T ^ (k - 1)
          < jacobsLadderRevIter μ 1 T * T ^ (k - 1) :=
            mul_lt_mul_of_pos_right h1_lt (pow_pos hT0 _)
      _ ≤ jacobsLadderRevIter μ 1 T *
            ∏ r ∈ (Finset.range k).erase 1, jacobsLadderRevIter μ r T :=
            mul_le_mul_of_nonneg_left h_rest_ge (by linarith)
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hkbd
  dsimp only [Pi.sub_apply, id_eq] at hkbd
  have hk_lt : jacobsLadderRevIter μ k T < (1 + ε) * T := by
    have h1 : jacobsLadderRevIter μ k T ≤ (1 + ε / 2) * T := by linarith [(abs_le.mp hkbd).2]
    have h2 : (1 + ε / 2) * T < (1 + ε) * T := by nlinarith
    exact h1.trans_lt h2
  have hineq1 :
      jacobsLadderRevIterProd μ k T - jacobsLadderRevIter μ k T > T ^ k - (1 + ε) * T := by
    linarith
  have hT2_le_Tk : T ^ 2 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have hineq2 : T ^ k - (1 + ε) * T > (9 / 10 : ℝ) * T ^ k := by
    have h1 : (1 + ε) * T ≤ (1 / 20 : ℝ) * T ^ 2 := by nlinarith
    have h2 : (1 / 20 : ℝ) * T ^ 2 < (1 / 10 : ℝ) * T ^ 2 := by nlinarith
    linarith
  have hgap : jacobsLadderRevIter μ k T ≤ jacobsLadderRevIterProd μ k T := by
    have h9 : (0 : ℝ) < (9 / 10 : ℝ) * T ^ k := by positivity
    linarith
  have hk_step : jacobsLadderRevIter μ (k - 1) T ≤ jacobsLadderRevIter μ k T :=
    (hchain k hk1 le_rfl).2.le
  exact ⟨setDist_Icc hstep.le hk_step hgap, hineq1, hineq2⟩

/-- Explicit $k = 257$ specialization from Remark 4 (eq. `(1.16)`):
$\rho_{257} > 0.9 \cdot T^{257}$ eventually as $T \to \infty$. -/
theorem remark_4_segment_dist_257 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    ∀ᶠ T : ℝ in atTop,
      Metric.setDist
          (Set.Icc (jacobsLadderRevIterProd μ 257 T)
            (jacobsLadderRevStep μ (jacobsLadderRevIterProd μ 257 T)))
          (Set.Icc (jacobsLadderRevIter μ 256 T) (jacobsLadderRevIter μ 257 T)) >
        (9 / 10 : ℝ) * T ^ 257 := by
  filter_upwards [remark_4_segment_dist hμ (k := 257) (by norm_num)
    (ε := 1 / 4) (by norm_num)] with T ⟨_, _, h3⟩
  linarith

end Papers.arxiv_2304_09267
