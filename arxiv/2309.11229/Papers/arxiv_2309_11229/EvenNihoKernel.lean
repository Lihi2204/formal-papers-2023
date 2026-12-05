module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.EvenNihoDefs

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Even-Degree Niho-Type Trace Monomial: Linear-Kernel Dimensions (`Theorem \ref{dim_E_ga}`)

This module proves `Theorem \ref{dim_E_ga}` (`main.tex:891-911`, `main.tex:955-1013`) of
`arXiv:2309.11229v1`, completely classifying the linear kernel $\mathcal{E}_{D_a f}$ and its
$\mathbb{F}_2$-dimension for $f(x) = \mathrm{tr}_n(x^{2^r + 3})$ over $\mathbb{F}_{2^n}$ with
$n = 2r$ (valid for every $r \ge 1$, including $r = 1$).

## Main results

- `linearKernel_deriv_evenNihoFunc_of_notMem`, `finrank_linearKernel_deriv_evenNihoFunc_of_notMem`:
  Case 1 ($a \notin \mathbb{F}_{2^r}$), showing
  $\mathcal{E}_{D_a f} = \{0, (a+b)^{-3}, a, (a+b)^{-3}+a\}$ has dimension $2$.
- `finrank_linearKernel_deriv_evenNihoFunc_of_odd`: Case 2 (odd $r$,
  $a \in \mathbb{F}_{2^r}^\times$), showing $\dim(\mathcal{E}_{D_a f}) = r + 1$.
- `finrank_linearKernel_deriv_evenNihoFunc_of_even_mem_cubes`,
  `finrank_linearKernel_deriv_evenNihoFunc_of_even_notMem_cubes`: Case 2 (even $r$), showing
  $\dim(\mathcal{E}_{D_a f}) = r + 2$ for $a \in G$ and $r$ for
  $a \in \mathbb{F}_{2^r}^\times \setminus G$.
- `finrank_linearKernel_deriv_evenNihoFunc`: full statement of `Theorem \ref{dim_E_ga}`.

## Source correspondence

- `main.tex:891-911` (`Theorem \ref{dim_E_ga}`) and `main.tex:955-1013`.
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

section KernelDimensions

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private lemma add_pow_four_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] (u v : F) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using evenNiho_add_pow_two_pow u v 2

/-- Case 1 (`main.tex:955-984`): for `a ∉ Fr`, the linear kernel of `D_a f` consists of the
four distinct elements `{0, ((a + a ^ (2 ^ r)) ^ 3)⁻¹, a, ((a + a ^ (2 ^ r)) ^ 3)⁻¹ + a}`. -/
theorem linearKernel_deriv_evenNihoFunc_of_notMem {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) {a : F}
    (ha : a ∉ IntermediateField.frobeniusPow (ZMod 2) F r) :
    linearKernel F (deriv a (evenNihoFunc F r)) =
      ({0, ((a + a ^ (2 ^ r)) ^ 3)⁻¹, a, ((a + a ^ (2 ^ r)) ^ 3)⁻¹ + a} : Set F) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set b : F := a ^ (2 ^ r)
  have hab : a + b ≠ 0 := fun h0 ↦
    ha (evenNiho_mem_frobeniusPow_two_iff.mpr (CharTwo.add_eq_zero.mp h0).symm)
  have hab3 : (a + b) ^ 3 ≠ 0 := pow_ne_zero 3 hab
  set c : F := ((a + b) ^ 3)⁻¹
  have hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) F r := by
    rw [evenNiho_mem_frobeniusPow_two_iff]
    have hab_fix : (a + b) ^ (2 ^ r) = a + b := by
      rw [evenNiho_add_pow_two_pow,
        show b ^ (2 ^ r) = a from evenNiho_pow_two_pow_mul_self hr a, add_comm]
    rw [inv_pow, ← pow_mul, mul_comm 3, pow_mul, hab_fix]
  have hc_mul : (a + b) ^ 3 * c = 1 := mul_inv_cancel₀ hab3
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [mem_linearKernel_deriv_evenNihoFunc_iff_E1 hr]
  change b ^ 2 * (x + x ^ (2 ^ r)) ^ 4 +
    (x ^ (2 ^ r)) ^ 2 * (a ^ 4 + b ^ 4) + b * x + a * x ^ (2 ^ r) = 0 ↔ _
  set y : F := x ^ (2 ^ r)
  have hyr : y ^ (2 ^ r) = x := evenNiho_pow_two_pow_mul_self hr x
  have hbr : b ^ (2 ^ r) = a := evenNiho_pow_two_pow_mul_self hr a
  by_cases hxFr : x ∈ IntermediateField.frobeniusPow (ZMod 2) F r
  · have hxy : y = x := evenNiho_mem_frobeniusPow_two_iff.mp hxFr
    have hfac : b ^ 2 * (x + y) ^ 4 + y ^ 2 * (a ^ 4 + b ^ 4) + b * x + a * y =
        (a + b) * x * ((a + b) ^ 3 * x + 1) := by
      rw [hxy, CharTwo.add_self_eq_zero, zero_pow (by norm_num), mul_zero, zero_add,
        ← add_pow_four_eq a b]
      ring
    rw [hfac]
    have hsol : (a + b) * x * ((a + b) ^ 3 * x + 1) = 0 ↔ x = 0 ∨ x = c := by
      rw [mul_eq_zero, mul_eq_zero, or_iff_right hab]
      refine or_congr Iff.rfl ?_
      rw [CharTwo.add_eq_zero, ← hc_mul]
      exact ⟨fun h ↦ mul_left_cancel₀ hab3 h, fun h ↦ by rw [h]⟩
    rw [hsol]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (ha hxFr).elim
      · exfalso
        apply ha
        have hsub := (IntermediateField.frobeniusPow (ZMod 2) F r).sub_mem hxFr hc_mem
        rw [CharTwo.sub_eq_add, add_comm c a, add_assoc, CharTwo.add_self_eq_zero,
          add_zero] at hsub
        exact hsub
  · have hxy_ne : x + y ≠ 0 := by
      intro h0
      apply hxFr
      rw [evenNiho_mem_frobeniusPow_two_iff]
      exact (CharTwo.add_eq_zero.mp h0).symm
    have hsub12 : ∀ u : F, u = x + a + b →
        b ^ 2 * (x + u) ^ 4 + u ^ 2 * (a ^ 4 + b ^ 4) + b * x + a * u =
          (a + b) * (x + a) * ((a + b) ^ 3 * (x + a) + 1) := by
      intro u hu
      subst hu
      have hid1 : x + (x + a + b) = a + b := by
        rw [← add_assoc x (x + a) b, ← add_assoc x x a, CharTwo.add_self_eq_zero, zero_add]
      have hid2 : (x + a + b) ^ 2 = (x + a) ^ 2 + b ^ 2 := by
        rw [add_sq, h2, zero_mul, zero_mul, add_zero]
      have hquad : b ^ 2 * (a + b) ^ 4 + ((x + a) ^ 2 + b ^ 2) * (a + b) ^ 4 =
          (x + a) ^ 2 * (a + b) ^ 4 := by
        rw [add_mul, add_comm ((x + a) ^ 2 * (a + b) ^ 4), ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
      have hlin : b * x + a * (x + a + b) = (a + b) * (x + a) := by ring
      rw [hid1, hid2, ← add_pow_four_eq a b]
      calc
        b ^ 2 * (a + b) ^ 4 + ((x + a) ^ 2 + b ^ 2) * (a + b) ^ 4 + b * x + a * (x + a + b)
            = (b ^ 2 * (a + b) ^ 4 + ((x + a) ^ 2 + b ^ 2) * (a + b) ^ 4) +
                (b * x + a * (x + a + b)) := by ring
        _ = (x + a) ^ 2 * (a + b) ^ 4 + (a + b) * (x + a) := by rw [hquad, hlin]
        _ = (a + b) * (x + a) * ((a + b) ^ 3 * (x + a) + 1) := by ring
    constructor
    · intro hE1
      set L : F := b ^ 2 * (x + y) ^ 4 + y ^ 2 * (a ^ 4 + b ^ 4)
      set R : F := b * x + a * y
      have hLR : L = R := by
        apply CharTwo.add_eq_zero.mp
        simpa [L, R, add_assoc] using hE1
      have hR_fix : R ^ (2 ^ r) = R := by
        simp only [R, evenNiho_add_pow_two_pow, mul_pow, hbr, hyr]
        ring
      have hL_fix : L ^ (2 ^ r) = L := by rw [hLR, hR_fix]
      set A : F := (a + b) ^ 2
      set X : F := (x + y) ^ 2
      have hA_fix : A ^ (2 ^ r) = A := by
        have hab_fix : (a + b) ^ (2 ^ r) = a + b := by
          rw [evenNiho_add_pow_two_pow, hbr, add_comm]
        rw [show A = (a + b) ^ 2 from rfl, ← pow_mul, mul_comm 2, pow_mul, hab_fix]
      have hX_fix : X ^ (2 ^ r) = X := by
        have hxy_fix : (x + y) ^ (2 ^ r) = x + y := by
          rw [evenNiho_add_pow_two_pow, hyr, add_comm]
        rw [show X = (x + y) ^ 2 from rfl, ← pow_mul, mul_comm 2, pow_mul, hxy_fix]
      have hX2 : X ^ 2 = (x + y) ^ 4 := by dsimp [X]; rw [← pow_mul]
      have hA2 : A ^ 2 = a ^ 4 + b ^ 4 := by
        dsimp [A]; rw [← pow_mul, add_pow_four_eq]
      have hL_expr : L = b ^ 2 * X ^ 2 + y ^ 2 * A ^ 2 := by
        dsimp [L]; rw [hX2, hA2]
      have hLr_expr : L ^ (2 ^ r) = a ^ 2 * X ^ 2 + x ^ 2 * A ^ 2 := by
        rw [hL_expr, evenNiho_add_pow_two_pow, mul_pow, mul_pow,
          show (b ^ 2) ^ (2 ^ r) = a ^ 2 by rw [← pow_mul, mul_comm 2, pow_mul, hbr],
          show (y ^ 2) ^ (2 ^ r) = x ^ 2 by rw [← pow_mul, mul_comm 2, pow_mul, hyr],
          show (X ^ 2) ^ (2 ^ r) = X ^ 2 by rw [← pow_mul, mul_comm 2, pow_mul, hX_fix],
          show (A ^ 2) ^ (2 ^ r) = A ^ 2 by rw [← pow_mul, mul_comm 2, pow_mul, hA_fix]]
      have hdiff0 : A * X * (A + X) = 0 := by
        have hAX : A * X * (A + X) = L ^ (2 ^ r) + L := by
          rw [hLr_expr, hL_expr]
          have hA_eq : A = a ^ 2 + b ^ 2 := by
            rw [show A = (a + b) ^ 2 from rfl, add_sq, h2, zero_mul, zero_mul, add_zero]
          have hX_eq : X = x ^ 2 + y ^ 2 := by
            rw [show X = (x + y) ^ 2 from rfl, add_sq, h2, zero_mul, zero_mul, add_zero]
          rw [hA_eq, hX_eq]
          ring
        rw [hAX, hL_fix, CharTwo.add_self_eq_zero]
      have hA0 : A ≠ 0 := pow_ne_zero 2 hab
      have hX0 : X ≠ 0 := pow_ne_zero 2 hxy_ne
      have hAX0 : A + X = 0 := (mul_eq_zero.mp hdiff0).resolve_left (mul_ne_zero hA0 hX0)
      have hy_eq : y = x + a + b := by
        have hsq : ((a + b) + (x + y)) ^ 2 = 0 := by
          rw [add_sq, h2, zero_mul, zero_mul, add_zero]
          exact hAX0
        have hsum0 : a + b + (x + y) = 0 := eq_zero_of_pow_eq_zero hsq
        refine CharTwo.add_eq_zero.mp ?_
        rw [show y + (x + a + b) = a + b + (x + y) by ring]
        exact hsum0
      rw [hsub12 y hy_eq, mul_eq_zero, mul_eq_zero, or_iff_right hab] at hE1
      rcases hE1 with hxa | hxa
      · exact Or.inr (Or.inr (Or.inl (CharTwo.add_eq_zero.mp hxa)))
      · refine Or.inr (Or.inr (Or.inr (CharTwo.add_eq_zero.mp ?_)))
        rw [CharTwo.add_eq_zero, ← hc_mul] at hxa
        have hxac : x + a = c := mul_left_cancel₀ hab3 hxa
        rw [← hxac, add_assoc x a a, CharTwo.add_self_eq_zero, add_zero,
          CharTwo.add_self_eq_zero]
    · rintro (rfl | rfl | hxa | hxc)
      · exact (hxFr ((IntermediateField.frobeniusPow (ZMod 2) F r).zero_mem)).elim
      · exact (hxFr hc_mem).elim
      · have hy_eq : y = x + a + b := by
          change x ^ (2 ^ r) = x + a + b
          rw [hxa, CharTwo.add_self_eq_zero, zero_add]
        rw [hsub12 y hy_eq, hxa, CharTwo.add_self_eq_zero, mul_zero, zero_mul]
      · have hy_eq : y = x + a + b := by
          change x ^ (2 ^ r) = x + a + b
          rw [hxc, evenNiho_add_pow_two_pow, evenNiho_mem_frobeniusPow_two_iff.mp hc_mem,
            add_assoc c a a, CharTwo.add_self_eq_zero, add_zero]
        rw [hsub12 y hy_eq, hxc, add_assoc c a a, CharTwo.add_self_eq_zero, add_zero, hc_mul,
          CharTwo.add_self_eq_zero, mul_zero]

/-- Case 1 of `Theorem \ref{dim_E_ga}` (`main.tex:897, 907, 983`): when `a ∉ Fr`,
`Module.finrank (ZMod 2) (linearKernelSubmodule hq) = 2` (for all `r ≥ 1`, including `r = 1`). -/
theorem finrank_linearKernel_deriv_evenNihoFunc_of_notMem {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) {a : F}
    (ha : a ∉ IntermediateField.frobeniusPow (ZMod 2) F r) :
    Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = 2 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  set hq := isQuadraticFunction_deriv_evenNihoFunc F r a
  set b : F := a ^ (2 ^ r)
  have hab : a + b ≠ 0 := fun h0 ↦
    ha (evenNiho_mem_frobeniusPow_two_iff.mpr (CharTwo.add_eq_zero.mp h0).symm)
  set c : F := ((a + b) ^ 3)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero 3 hab)
  have hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) F r := by
    rw [evenNiho_mem_frobeniusPow_two_iff, inv_pow, ← pow_mul, mul_comm 3, pow_mul,
      evenNiho_add_pow_two_pow, evenNiho_pow_two_pow_mul_self hr a, add_comm b a]
  have hca_notMem : c + a ∉ IntermediateField.frobeniusPow (ZMod 2) F r := by
    intro hmem
    apply ha
    have hsub := (IntermediateField.frobeniusPow (ZMod 2) F r).sub_mem hmem hc_mem
    rw [CharTwo.sub_eq_add, add_comm c a, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
    exact hsub
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ (IntermediateField.frobeniusPow (ZMod 2) F r).zero_mem)
  have hca0 : c + a ≠ 0 :=
    fun h ↦ hca_notMem (h ▸ (IntermediateField.frobeniusPow (ZMod 2) F r).zero_mem)
  have hac : a ≠ c := fun h ↦ ha (h ▸ hc_mem)
  have hcac : c + a ≠ c := fun h ↦ ha0 (by linear_combination h)
  have haca : a ≠ c + a := fun h ↦ hc0 (by linear_combination -h)
  set S : Finset F := {0, c, a, c + a}
  have hS_card : #S = 4 := by
    have h1 : (0 : F) ∉ ({c, a, c + a} : Finset F) := by
      simp [hc0.symm, ha0.symm, hca0.symm]
    have h2 : c ∉ ({a, c + a} : Finset F) := by simp [hac.symm, hcac.symm]
    have h3 : a ∉ ({c + a} : Finset F) := by simp [haca]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hset : (linearKernelSubmodule hq : Set F) = (S : Set F) := by
    rw [coe_linearKernelSubmodule, linearKernel_deriv_evenNihoFunc_of_notMem hr ha]
    simp only [Finset.coe_insert, Finset.coe_singleton, S, c, b]
  have hcard : Nat.card (linearKernelSubmodule hq) = 2 ^ 2 := by
    let heq : (linearKernelSubmodule hq) ≃ S :=
      { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hset x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hset x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
    norm_num
  rw [card_linearKernelSubmodule hq] at hcard
  exact Nat.pow_right_injective (by norm_num) hcard

private lemma mem_linearKernel_deriv_evenNihoFunc_of_mem {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    {a : F} (ha : a ∈ IntermediateField.frobeniusPow (ZMod 2) F r) (ha0 : a ≠ 0) (x : F) :
    x ∈ linearKernel F (deriv a (evenNihoFunc F r)) ↔
      x ^ (2 ^ r) + x = 0 ∨ (x ^ (2 ^ r) + x) ^ 3 = a⁻¹ := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rw [mem_linearKernel_deriv_evenNihoFunc_iff_E1 hr]
  have hb : a ^ (2 ^ r) = a := evenNiho_mem_frobeniusPow_two_iff.mp ha
  rw [hb, CharTwo.add_self_eq_zero, mul_zero, add_zero]
  have hfac : a ^ 2 * (x + x ^ (2 ^ r)) ^ 4 + (a * x + a * x ^ (2 ^ r)) =
      a * (x ^ (2 ^ r) + x) * (a * (x ^ (2 ^ r) + x) ^ 3 + 1) := by
    rw [add_comm x (x ^ (2 ^ r))]
    ring
  have hadd : a ^ 2 * (x + x ^ (2 ^ r)) ^ 4 + a * x + a * x ^ (2 ^ r) =
      a ^ 2 * (x + x ^ (2 ^ r)) ^ 4 + (a * x + a * x ^ (2 ^ r)) := by ring
  rw [hadd, hfac, mul_eq_zero, mul_eq_zero, or_iff_right ha0]
  refine or_congr Iff.rfl ?_
  rw [CharTwo.add_eq_zero, mul_comm a _]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel₀ ha0]⟩

/-- Case 2 (odd `r`) of `Theorem \ref{dim_E_ga}` (`main.tex:896, 998-1004`): when `Odd r`,
`a ∈ Fr`, and `a ≠ 0`, `Module.finrank (ZMod 2) (linearKernelSubmodule hq) = r + 1`
(including `r = 1`). -/
theorem finrank_linearKernel_deriv_evenNihoFunc_of_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    (hodd : Odd r) {a : F} (ha : a ∈ IntermediateField.frobeniusPow (ZMod 2) F r)
    (ha0 : a ≠ 0) :
    Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r + 1 := by
  classical
  set hq := isQuadraticFunction_deriv_evenNihoFunc F r a
  set Fr := IntermediateField.frobeniusPow (ZMod 2) F r
  have hfin_Fr : Module.finrank (ZMod 2) Fr = r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := F) (d := r)
      ⟨2, hr.trans (mul_comm 2 r)⟩
  have hbij := pow_three_bijective_of_odd_finrank (F := Fr) (hfin_Fr ▸ hodd)
  obtain ⟨c₀, hc₀⟩ := hbij.2 ⟨a⁻¹, Fr.inv_mem ha⟩
  have hc₀0 : (c₀ : F) ≠ 0 := by
    intro h0
    have h0' : c₀ = 0 := Subtype.ext h0
    dsimp only at hc₀
    rw [h0', zero_pow (by decide)] at hc₀
    exact inv_ne_zero ha0 (congrArg Subtype.val hc₀).symm
  have hker_iff : ∀ x : F, x ∈ linearKernelSubmodule hq ↔
      x ^ (2 ^ r) + x = 0 ∨ x ^ (2 ^ r) + x = (c₀ : F) := fun x ↦ by
    rw [mem_linearKernelSubmodule_iff, mem_linearKernel_deriv_evenNihoFunc_of_mem hr ha ha0]
    refine or_congr Iff.rfl ?_
    set t : Fr := ⟨x ^ (2 ^ r) + x, pow_two_pow_add_self_mem hr x⟩
    constructor
    · intro ht
      have hteq : t ^ 3 = c₀ ^ 3 := by
        apply Subtype.ext
        simpa [t, hc₀] using ht
      exact congrArg Subtype.val (hbij.1 hteq)
    · intro ht
      have hteq : (t : F) = (c₀ : F) := ht
      have hc₀3 : (c₀ : F) ^ 3 = a⁻¹ := by
        simpa using congrArg Subtype.val hc₀
      change (t : F) ^ 3 = a⁻¹
      rw [hteq, hc₀3]
  let e : linearKernelSubmodule hq ≃
      {x : F // x ^ (2 ^ r) + x = 0} ⊕ {x : F // x ^ (2 ^ r) + x = (c₀ : F)} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx0 : x ^ (2 ^ r) + x = 0 then Sum.inl ⟨x, hx0⟩
        else Sum.inr ⟨x, ((hker_iff x).mp hx).resolve_left hx0⟩
      invFun := Sum.elim
        (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inl hx)⟩)
        (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inr hx)⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · dsimp only [Sum.elim]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
        · have h0 : ¬ x ^ (2 ^ r) + x = 0 := fun h ↦ absurd (hx ▸ h) hc₀0
          dsimp only [Sum.elim]
          rw [dite_eq_right_of_eq_false (eq_false h0)] }
  have hcard : Nat.card (linearKernelSubmodule hq) = 2 ^ (r + 1) := by
    rw [Nat.card_congr e, Nat.card_sum, natCard_pow_two_pow_add_self hr Fr.zero_mem,
      natCard_pow_two_pow_add_self hr c₀.2, pow_succ, mul_two]
  rw [card_linearKernelSubmodule hq] at hcard
  exact Nat.pow_right_injective (by norm_num) hcard

/-- Case 2 (even `r`, `a ∈ G`) of `Theorem \ref{dim_E_ga}` (`main.tex:905, 1006-1009`):
when `Even r` and `a ∈ evenNihoCubes F r`,
`Module.finrank (ZMod 2) (linearKernelSubmodule hq) = r + 2`. -/
theorem finrank_linearKernel_deriv_evenNihoFunc_of_even_mem_cubes {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    (heven : Even r) {a : F} (ha : a ∈ evenNihoCubes F r) :
    Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r + 2 := by
  classical
  set hq := isQuadraticFunction_deriv_evenNihoFunc F r a
  set Fr := IntermediateField.frobeniusPow (ZMod 2) F r
  obtain ⟨haFr, ha0, u, hu⟩ := (mem_evenNihoCubes_iff).mp ha
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [ha0.symm] at hu
  set v : Fr := u⁻¹
  have hv0 : v ≠ 0 := inv_ne_zero hu0
  have hv3 : v ^ 3 = ⟨a⁻¹, Fr.inv_mem haFr⟩ := by
    apply Subtype.ext
    change ((u⁻¹ : Fr) : F) ^ 3 = a⁻¹
    rw [IntermediateField.coe_inv, inv_pow, hu]
  have hv3' : (v : F) ^ 3 = a⁻¹ := by simpa using congrArg Subtype.val hv3
  obtain ⟨ω, _, hω0, hω1, hω21, hω2ω, _, hroots⟩ := exists_cube_roots_of_even hr heven
  have hker_iff : ∀ x : F, x ∈ linearKernelSubmodule hq ↔
      x ^ (2 ^ r) + x = 0 ∨ x ^ (2 ^ r) + x = (v : F) ∨
        x ^ (2 ^ r) + x = ((v * ω : Fr) : F) ∨
        x ^ (2 ^ r) + x = ((v * ω ^ 2 : Fr) : F) := fun x ↦ by
    rw [mem_linearKernelSubmodule_iff, mem_linearKernel_deriv_evenNihoFunc_of_mem hr haFr ha0]
    refine or_congr Iff.rfl ?_
    set t : Fr := ⟨x ^ (2 ^ r) + x, pow_two_pow_add_self_mem hr x⟩
    constructor
    · intro ht
      have hdiv3 : (t / v) ^ 3 = 1 := by
        have htFr : t ^ 3 = v ^ 3 := Subtype.ext (ht.trans hv3'.symm)
        rw [div_pow, htFr, div_self (pow_ne_zero 3 hv0)]
      rcases (hroots (t / v)).mp hdiv3 with h1 | h2 | h3
      · left; exact congrArg Subtype.val ((div_eq_one_iff_eq hv0).mp h1)
      · right; left
        rw [div_eq_iff hv0, mul_comm] at h2
        exact congrArg Subtype.val h2
      · right; right
        rw [div_eq_iff hv0, mul_comm] at h3
        exact congrArg Subtype.val h3
    · rintro (ht | ht | ht)
      · rw [ht, hv3']
      · have h3 : (v * ω) ^ 3 = v ^ 3 := by
          rw [mul_pow, (hroots ω).mpr (Or.inr (Or.inl rfl)), mul_one]
        rw [ht]
        simpa using (congrArg Subtype.val h3).trans hv3'
      · have h3 : (v * ω ^ 2) ^ 3 = v ^ 3 := by
          rw [mul_pow, (hroots (ω ^ 2)).mpr (Or.inr (Or.inr rfl)), mul_one]
        rw [ht]
        simpa using (congrArg Subtype.val h3).trans hv3'
  have hv_ne0 : (v : F) ≠ 0 := Subtype.coe_ne_coe.mpr hv0
  have hvw_ne0 : ((v * ω : Fr) : F) ≠ 0 := Subtype.coe_ne_coe.mpr (mul_ne_zero hv0 hω0)
  have hvw2_ne0 : ((v * ω ^ 2 : Fr) : F) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (mul_ne_zero hv0 (pow_ne_zero 2 hω0))
  have hv_ne_vw : (v : F) ≠ ((v * ω : Fr) : F) := fun h ↦ hω1 (by
    have h' : v * 1 = v * ω := by rw [mul_one]; exact Subtype.ext h
    exact (mul_left_cancel₀ hv0 h').symm)
  have hv_ne_vw2 : (v : F) ≠ ((v * ω ^ 2 : Fr) : F) := fun h ↦ hω21 (by
    have h' : v * 1 = v * ω ^ 2 := by rw [mul_one]; exact Subtype.ext h
    exact (mul_left_cancel₀ hv0 h').symm)
  have hvw_ne_vw2 : ((v * ω : Fr) : F) ≠ ((v * ω ^ 2 : Fr) : F) := fun h ↦ hω2ω (by
    exact (mul_left_cancel₀ hv0 (Subtype.ext h)).symm)
  let e : linearKernelSubmodule hq ≃
      ({x : F // x ^ (2 ^ r) + x = 0} ⊕ {x : F // x ^ (2 ^ r) + x = (v : F)}) ⊕
      ({x : F // x ^ (2 ^ r) + x = ((v * ω : Fr) : F)} ⊕
        {x : F // x ^ (2 ^ r) + x = ((v * ω ^ 2 : Fr) : F)}) :=
    { toFun := fun ⟨x, hx⟩ ↦
        if h0 : x ^ (2 ^ r) + x = 0 then Sum.inl (Sum.inl ⟨x, h0⟩)
        else if h1 : x ^ (2 ^ r) + x = (v : F) then Sum.inl (Sum.inr ⟨x, h1⟩)
        else if h2 : x ^ (2 ^ r) + x = ((v * ω : Fr) : F) then Sum.inr (Sum.inl ⟨x, h2⟩)
        else Sum.inr (Sum.inr ⟨x, by
          rcases (hker_iff x).mp hx with c0 | c1 | c2 | c3
          · exact (h0 c0).elim
          · exact (h1 c1).elim
          · exact (h2 c2).elim
          · exact c3⟩)
      invFun := Sum.elim
        (Sum.elim (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inl hx)⟩)
          (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inr (Or.inl hx))⟩))
        (Sum.elim (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inr (Or.inr (Or.inl hx)))⟩)
          (fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr (Or.inr (Or.inr (Or.inr hx)))⟩))
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩))
        · dsimp only [Sum.elim]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
        · have h0 : ¬ x ^ (2 ^ r) + x = 0 := fun h ↦ absurd (hx ▸ h) hv_ne0
          dsimp only [Sum.elim]
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hx)]
        · have h0 : ¬ x ^ (2 ^ r) + x = 0 := fun h ↦ absurd (hx ▸ h) hvw_ne0
          have h1 : ¬ x ^ (2 ^ r) + x = (v : F) := fun h ↦ absurd (hx ▸ h) hv_ne_vw.symm
          dsimp only [Sum.elim]
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_left_of_eq_true (eq_true hx)]
        · have h0 : ¬ x ^ (2 ^ r) + x = 0 := fun h ↦ absurd (hx ▸ h) hvw2_ne0
          have h1 : ¬ x ^ (2 ^ r) + x = (v : F) := fun h ↦ absurd (hx ▸ h) hv_ne_vw2.symm
          have h2 : ¬ x ^ (2 ^ r) + x = ((v * ω : Fr) : F) :=
            fun h ↦ absurd (hx ▸ h) hvw_ne_vw2.symm
          dsimp only [Sum.elim]
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2)] }
  have hcard : Nat.card (linearKernelSubmodule hq) = 2 ^ (r + 2) := by
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum,
      natCard_pow_two_pow_add_self hr Fr.zero_mem,
      natCard_pow_two_pow_add_self hr v.2,
      natCard_pow_two_pow_add_self hr (v * ω).2,
      natCard_pow_two_pow_add_self hr (v * ω ^ 2).2]
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    ring
  rw [card_linearKernelSubmodule hq] at hcard
  exact Nat.pow_right_injective (by norm_num) hcard

/-- Case 2 (even `r`, `a ∈ Fr* \ G`) of `Theorem \ref{dim_E_ga}` (`main.tex:906, 1005-1006`):
when `Even r`, `a ∈ Fr`, `a ≠ 0`, and `a ∉ evenNihoCubes F r`,
`Module.finrank (ZMod 2) (linearKernelSubmodule hq) = r`. -/
theorem finrank_linearKernel_deriv_evenNihoFunc_of_even_notMem_cubes {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    {a : F} (hna : a ∉ evenNihoCubes F r)
    (ha : a ∈ IntermediateField.frobeniusPow (ZMod 2) F r) (ha0 : a ≠ 0) :
    Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r := by
  set hq := isQuadraticFunction_deriv_evenNihoFunc F r a
  set Fr := IntermediateField.frobeniusPow (ZMod 2) F r
  have hker_iff : ∀ x : F, x ∈ linearKernelSubmodule hq ↔ x ^ (2 ^ r) + x = 0 := fun x ↦ by
    rw [mem_linearKernelSubmodule_iff, mem_linearKernel_deriv_evenNihoFunc_of_mem hr ha ha0]
    refine ⟨fun h ↦ h.elim id fun hcube ↦ ?_, Or.inl⟩
    exfalso
    apply hna
    have ht0 : x ^ (2 ^ r) + x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hcube
      exact inv_ne_zero ha0 hcube.symm
    set t : Fr := ⟨x ^ (2 ^ r) + x, pow_two_pow_add_self_mem hr x⟩
    refine (mem_evenNihoCubes_iff).mpr ⟨ha, ha0, t⁻¹, ?_⟩
    rw [IntermediateField.coe_inv, inv_pow]
    have ht3 : (x ^ (2 ^ r) + x) ^ 3 = a⁻¹ := hcube
    rw [show (t : F) = x ^ (2 ^ r) + x from rfl, ht3, inv_inv]
  let e : linearKernelSubmodule hq ≃ {x : F // x ^ (2 ^ r) + x = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hker_iff x).mpr hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Nat.card (linearKernelSubmodule hq) = 2 ^ r := by
    rw [Nat.card_congr e, natCard_pow_two_pow_add_self hr Fr.zero_mem]
  rw [card_linearKernelSubmodule hq] at hcard
  exact Nat.pow_right_injective (by norm_num) hcard

/-- `Theorem \ref{dim_E_ga}` (`main.tex:891-911`): full classification of the linear-kernel
dimension $\dim(\mathcal{E}_{D_a f})$ for $f(x) = \mathrm{tr}_n(x^{2^r + 3})$ with $n = 2r$
(covering all $r \ge 1$, including $r = 1$). -/
theorem finrank_linearKernel_deriv_evenNihoFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (a : F) :
    (Odd r →
      ((a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 →
          Module.finrank (ZMod 2)
            (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r + 1) ∧
       (a ∉ IntermediateField.frobeniusPow (ZMod 2) F r →
          Module.finrank (ZMod 2)
            (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = 2))) ∧
    (Even r →
      ((a ∈ evenNihoCubes F r →
          Module.finrank (ZMod 2)
            (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r + 2) ∧
       (a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 ∧ a ∉ evenNihoCubes F r →
          Module.finrank (ZMod 2)
            (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = r) ∧
       (a ∉ IntermediateField.frobeniusPow (ZMod 2) F r →
          Module.finrank (ZMod 2)
            (linearKernelSubmodule (isQuadraticFunction_deriv_evenNihoFunc F r a)) = 2))) :=
  ⟨fun hodd ↦
    ⟨fun ⟨ha, ha0⟩ ↦ finrank_linearKernel_deriv_evenNihoFunc_of_odd hr hodd ha ha0,
     fun ha ↦ finrank_linearKernel_deriv_evenNihoFunc_of_notMem hr ha⟩,
   fun heven ↦
    ⟨fun ha ↦ finrank_linearKernel_deriv_evenNihoFunc_of_even_mem_cubes hr heven ha,
     fun ⟨ha, ha0, hna⟩ ↦
       finrank_linearKernel_deriv_evenNihoFunc_of_even_notMem_cubes hr hna ha ha0,
     fun ha ↦ finrank_linearKernel_deriv_evenNihoFunc_of_notMem hr ha⟩⟩

end KernelDimensions

end Papers.arxiv_2309_11229
