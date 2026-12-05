module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Elisa Fernandes, Claudio Alexandre
   Piedade, "The degrees of the orientation-preserving automorphism groups of toroidal maps and
   hypermaps", arXiv:2308.16841, https://arxiv.org/abs/2308.16841, DOI:
   https://doi.org/10.1007/s10801-025-01418-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2308_16841.CoreFreeImprimitivity
public import Papers.arxiv_2308_16841.TranslationLattices

import Mathlib.GroupTheory.Perm.Fin

/-!
# Faithful Transitive Permutation Degrees for `{4,4}_{(s₁,s₂)}` Toroidal Maps

This module formalizes Section 4 of Maria Elisa Fernandes and Claudio Alexandre Piedade,
*The degrees of the orientation-preserving automorphism groups of toroidal maps and hypermaps*
(`arXiv:2308.16841`), determining all faithful transitive permutation degrees of the rotational
group `G = Model44 s₁ s₂` of a toroidal map `{4,4}_{(s₁,s₂)}`.

## Main declarations

* **Dihedral-type core-free subgroups (Proposition 4.1, `\label{44degdih}`)**:
  `normalCore_zpowers_model44A_eq_bot`, `index_zpowers_model44A`,
  `normalCore_zpowers_model44B_eq_bot`, `index_zpowers_model44B`,
  `normalCore_zpowers_model44AB_eq_bot`, `index_zpowers_model44AB`.
* **Divisor-indexed core-free subgroups (Proposition 4.2, `\label{44deggcd}`)**:
  `model44DivElem`, `subgroup44Div`, `subgroup44Semidirect`,
  `orderOf_model44DivElem`, `normalCore_subgroup44Div_eq_bot`, `index_subgroup44Div`,
  `normalCore_subgroup44Semidirect_eq_bot`, `index_subgroup44Semidirect`.
* **Classification of faithful transitive degrees (Theorem 4.3)**:
  `faithfulTransitiveDegrees_model44` (for `2 < s₁ + s₂`),
  `faithfulTransitiveDegrees_model44_special` (for `(s₁, s₂) ∈ {(0, 2), (2, 0)}`).

## Source correspondence

* `ChiralToroidalMaps.tex` (`arXiv:2308.16841`), Section 4:
  * Proposition 4.1 (`\label{44degdih}`, lines 317–326)
  * Proposition 4.2 (`\label{44deggcd}`, lines 328–356)
  * Theorem 4.3 (lines 358–371)
-/

public section

namespace Papers.arxiv_2308_16841

open scoped Pointwise

/-! ### Private arithmetic, semidirect-product, and cyclic-subgroup helpers -/

private lemma pos_of_dvd_gcd_of_two_lt_add {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) : 0 < d := by
  have hg_pos : 0 < Nat.gcd s₁ s₂ := by
    by_cases hs₁ : s₁ ≠ 0
    · exact Nat.gcd_pos_of_pos_left s₂ (Nat.pos_of_ne_zero hs₁)
    · exact Nat.gcd_pos_of_pos_right s₁ (by omega)
  exact Nat.pos_of_dvd_of_pos hd hg_pos

private lemma inv_pow_mul_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    g⁻¹ ^ n * g ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc g⁻¹ ^ (n + 1) * g ^ (n + 1)
        = g⁻¹ ^ n * (g⁻¹ * g) * g ^ n := by
          rw [pow_succ, pow_succ']
          simp only [mul_assoc]
      _ = g⁻¹ ^ n * g ^ n := by rw [inv_mul_cancel, mul_one]
      _ = 1 := ih

private lemma pow_mul_inv_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    g ^ n * g⁻¹ ^ n = 1 := by
  have h := inv_pow_mul_pow g⁻¹ n
  rwa [inv_inv] at h

private lemma group_pow_inv {G : Type*} [Group G] (g : G) (n : ℕ) :
    (g ^ n)⁻¹ = g⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_inv_rev, ih, pow_succ]

private lemma toMultiplicative_sqRot_pow_ofAdd (s₁ s₂ m : ℕ) (y : SquareQuot s₁ s₂) :
    ((AddEquiv.toMultiplicative (sqRot s₁ s₂) :
        MulAut (Multiplicative (SquareQuot s₁ s₂))) ^ m) (Multiplicative.ofAdd y) =
      Multiplicative.ofAdd ((sqRot s₁ s₂)^[m] y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [pow_succ, MulAut.mul_apply]; exact ih (sqRot s₁ s₂ y)

private lemma sqRot_iterate_symm_iterate (s₁ s₂ m : ℕ) (y : SquareQuot s₁ s₂) :
    (sqRot s₁ s₂)^[m] ((sqRot s₁ s₂).symm^[m] y) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, AddEquiv.apply_symm_apply]

private lemma model44_mk_mul (s₁ s₂ : ℕ) (x y : SquareQuot s₁ s₂) (a b : ZMod 4) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ : Model44 s₁ s₂) *
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ =
      ⟨Multiplicative.ofAdd (x + (sqRot s₁ s₂)^[a.val] y), Multiplicative.ofAdd (a + b)⟩ := by
  ext <;> simp [SemidirectProduct.mul_left, sqPhi_ofAdd, toMultiplicative_sqRot_pow_ofAdd]

private lemma model44_conj_mk (s₁ s₂ : ℕ) (x y : SquareQuot s₁ s₂) (a b : ZMod 4) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ : Model44 s₁ s₂)⁻¹ *
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ *
      ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ =
      ⟨Multiplicative.ofAdd ((sqRot s₁ s₂).symm^[a.val] (y - x + (sqRot s₁ s₂)^[b.val] x)),
        Multiplicative.ofAdd b⟩ := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, model44_mk_mul, model44_mk_mul]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [sqRot_iterate_symm_iterate, ← add_assoc, add_sub_cancel]
  · simp only [add_comm]

private lemma model44A_eq_mk (s₁ s₂ : ℕ) :
    model44A s₁ s₂ = ⟨Multiplicative.ofAdd (sqU s₁ s₂), Multiplicative.ofAdd 1⟩ := by
  change SemidirectProduct.inl (Multiplicative.ofAdd (sqU s₁ s₂)) *
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) = _
  ext <;> simp

private lemma model44A_sq_eq_mk (s₁ s₂ : ℕ) :
    model44A s₁ s₂ ^ 2 =
      ⟨Multiplicative.ofAdd (sqU s₁ s₂ + sqV s₁ s₂), Multiplicative.ofAdd 2⟩ := by
  rw [sq, model44A_eq_mk, model44_mk_mul]
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  rw [hv1]
  ext
  · simp only [Function.iterate_one, sqRot_sqU]
  · rfl

private lemma model44A_pow_three_eq_mk (s₁ s₂ : ℕ) :
    model44A s₁ s₂ ^ 3 = ⟨Multiplicative.ofAdd (sqV s₁ s₂), Multiplicative.ofAdd 3⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, model44A_sq_eq_mk, model44A_eq_mk,
    model44_mk_mul]
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  rw [hv2]
  ext
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sqRot_sqU, sqRot_sqV,
      toAdd_ofAdd]
    rw [add_right_comm, add_neg_cancel, zero_add]
  · rfl

private lemma model44B_eq_mk (s₁ s₂ : ℕ) :
    model44B s₁ s₂ = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩ := rfl

private lemma model44B_pow_eq_mk (s₁ s₂ k : ℕ) :
    model44B s₁ s₂ ^ k = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd (k : ZMod 4)⟩ := by
  change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))) ^ k = _
  rw [← SemidirectProduct.inr.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rfl

private lemma model44AB_eq_mk (s₁ s₂ : ℕ) :
    model44A s₁ s₂ * model44B s₁ s₂ =
      ⟨Multiplicative.ofAdd (sqU s₁ s₂), Multiplicative.ofAdd 2⟩ := by
  rw [model44A_eq_mk, model44B_eq_mk, model44_mk_mul]
  ext
  · simp
  · simp only [toAdd_ofAdd]
    decide

private lemma model44A_conj_mk (s₁ s₂ : ℕ) (y : SquareQuot s₁ s₂) (b : ZMod 4) :
    (model44A s₁ s₂)⁻¹ * ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ * model44A s₁ s₂ =
      ⟨Multiplicative.ofAdd
          ((sqRot s₁ s₂).symm (y - sqU s₁ s₂ + (sqRot s₁ s₂)^[b.val] (sqU s₁ s₂))),
        Multiplicative.ofAdd b⟩ := by
  rw [model44A_eq_mk, model44_conj_mk, show (1 : ZMod 4).val = 1 from rfl, Function.iterate_one]

private lemma model44B_conj_mk (s₁ s₂ : ℕ) (y : SquareQuot s₁ s₂) (b : ZMod 4) :
    (model44B s₁ s₂)⁻¹ * ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ * model44B s₁ s₂ =
      ⟨Multiplicative.ofAdd ((sqRot s₁ s₂).symm y), Multiplicative.ofAdd b⟩ := by
  rw [model44B_eq_mk, model44_conj_mk, show (1 : ZMod 4).val = 1 from rfl, Function.iterate_one,
    sub_zero, Function.iterate_fixed (map_zero _), add_zero]

private lemma exists_pow_lt_of_mem_zpowers {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = 1) {x : G} (hx : x ∈ Subgroup.zpowers g) :
    ∃ i < n, g ^ i = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨(k % (n : ℤ)).toNat, ?_, ?_⟩
  · have hlt := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
    have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
    omega
  · have hmod := Int.emod_add_mul_ediv k (n : ℤ)
    have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
    calc g ^ (k % (n : ℤ)).toNat
        = g ^ ((k % (n : ℤ)).toNat : ℤ) := (zpow_natCast g _).symm
      _ = g ^ (k % (n : ℤ)) := by rw [Int.toNat_of_nonneg hnn]
      _ = g ^ (k % (n : ℤ)) * (g ^ n) ^ (k / (n : ℤ)) := by rw [hg, one_zpow, mul_one]
      _ = g ^ (k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ))) := by rw [zpow_add, zpow_mul, zpow_natCast]
      _ = g ^ k := by rw [hmod]

private lemma orderOf_eq_of_pow_eq_one_of_lt {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = 1) (hlt : ∀ k : ℕ, 0 < k → k < n → g ^ k ≠ 1) : orderOf g = n := by
  rw [orderOf_eq_iff hn]
  exact ⟨hg, fun k hk hpos ↦ hlt k hpos hk⟩

private lemma orderOf_model44A (s₁ s₂ : ℕ) : orderOf (model44A s₁ s₂) = 4 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model44A_pow_four s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  interval_cases k
  · rw [pow_one, model44A_eq_mk] at hr
    change (1 : ZMod 4) = 0 at hr
    exact absurd hr (by decide)
  · rw [model44A_sq_eq_mk] at hr
    change (2 : ZMod 4) = 0 at hr
    exact absurd hr (by decide)
  · rw [model44A_pow_three_eq_mk] at hr
    change (3 : ZMod 4) = 0 at hr
    exact absurd hr (by decide)

private lemma orderOf_model44B (s₁ s₂ : ℕ) : orderOf (model44B s₁ s₂) = 4 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model44B_pow_four s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  rw [model44B_pow_eq_mk] at hr
  change (k : ZMod 4) = 0 at hr
  interval_cases k <;> exact absurd hr (by decide)

private lemma orderOf_model44AB (s₁ s₂ : ℕ) :
    orderOf (model44A s₁ s₂ * model44B s₁ s₂) = 2 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model44A_mul_model44B_sq s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  interval_cases k
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  rw [pow_one, model44AB_eq_mk] at hr
  change (2 : ZMod 4) = 0 at hr
  exact absurd hr (by decide)

private lemma mk_ne_zero_of_sqNorm_lt_five {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) {w : ℤ × ℤ}
    (hne : w ≠ 0) (hlt : sqNorm w < 5) :
    (QuotientAddGroup.mk w : SquareQuot s₁ s₂) ≠ 0 := by
  rw [ne_eq, QuotientAddGroup.eq_zero_iff]
  exact not_mem_squareLattice_of_sqNorm_lt hne
    (lt_of_lt_of_le hlt (five_le_sq_sum_of_two_lt_add h))

private lemma model44A_pow_right (s₁ s₂ k : ℕ) :
    Multiplicative.toAdd ((model44A s₁ s₂ ^ k).right) = (k : ZMod 4) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, SemidirectProduct.mul_right, toAdd_mul, ih, model44A_eq_mk]
    change (k : ZMod 4) + 1 = ((k + 1 : ℕ) : ZMod 4)
    push_cast
    rfl

private lemma conj_pow_inv_left {G : Type*} [Group G] (g x : G) (n : ℕ) :
    g⁻¹ * x ^ n * g = (g⁻¹ * x * g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc g⁻¹ * x ^ (n + 1) * g = (g⁻¹ * x ^ n * g) * (g⁻¹ * x * g) := by
          rw [pow_succ]
          simp only [mul_assoc, mul_inv_cancel_left]
      _ = (g⁻¹ * x * g) ^ (n + 1) := by rw [ih, pow_succ]

/-! ### Proposition 4.1: Core-free dihedral-type subgroups of `{4,4}_{(s₁,s₂)}` -/

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a⟩` of `Model44 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model44A_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44A s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model44B s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) (model44A_pow_four s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model44A_pow_four s₁ s₂) hx_conj
  have hconj_eq :
      (model44B s₁ s₂)⁻¹ * model44A s₁ s₂ ^ i * model44B s₁ s₂ = model44A s₁ s₂ ^ j := hj_eq.symm
  have hij_mod : (i : ZMod 4) = (j : ZMod 4) := by
    have hr := congrArg (fun g : Model44 s₁ s₂ ↦ Multiplicative.toAdd g.right) hconj_eq
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, toAdd_mul, toAdd_inv,
      model44A_pow_right] at hr
    calc (i : ZMod 4) = -(Multiplicative.toAdd (model44B s₁ s₂).right) + (i : ZMod 4) +
          Multiplicative.toAdd (model44B s₁ s₂).right := by
          rw [add_comm _ (i : ZMod 4), add_assoc, neg_add_cancel, add_zero]
      _ = (j : ZMod 4) := hr
  have hij : i = j := by
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd hij_mod (by decide)
  subst hij
  interval_cases i
  · rfl
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [pow_one, model44A_eq_mk, model44B_conj_mk] at hl
    change (sqRot s₁ s₂).symm (sqU s₁ s₂) = sqU s₁ s₂ at hl
    rw [sqRot_symm_sqU] at hl
    have hzero : (QuotientAddGroup.mk (1, 1) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((1 : ℤ), (1 : ℤ)) = (1, 0) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add]
      change sqU s₁ s₂ + sqV s₁ s₂ = 0
      rw [← hl, neg_add_cancel]
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model44A_sq_eq_mk, model44B_conj_mk] at hl
    change (sqRot s₁ s₂).symm (sqU s₁ s₂ + sqV s₁ s₂) = sqU s₁ s₂ + sqV s₁ s₂ at hl
    rw [map_add, sqRot_symm_sqU, sqRot_symm_sqV] at hl
    have hzero : (QuotientAddGroup.mk (0, 2) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((0 : ℤ), (2 : ℤ)) = (0, 1) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add]
      change sqV s₁ s₂ + sqV s₁ s₂ = 0
      have hsub : sqV s₁ s₂ + sqV s₁ s₂ =
          (sqU s₁ s₂ + sqV s₁ s₂) - (-sqV s₁ s₂ + sqU s₁ s₂) := by
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm (sqV s₁ s₂),
          ← add_assoc (sqU s₁ s₂), add_neg_cancel, zero_add]
      rw [hsub, hl, sub_self]
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model44A_pow_three_eq_mk, model44B_conj_mk] at hl
    change (sqRot s₁ s₂).symm (sqV s₁ s₂) = sqV s₁ s₂ at hl
    rw [sqRot_symm_sqV] at hl
    have hzero : (QuotientAddGroup.mk (-1, 1) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((-1 : ℤ), (1 : ℤ)) = (0, 1) - (1, 0) by ext <;> simp, QuotientAddGroup.mk_sub]
      change sqV s₁ s₂ - sqU s₁ s₂ = 0
      rw [hl, sub_self]
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a⟩` of `Model44 s₁ s₂` has index `s₁² + s₂²`. -/
theorem index_zpowers_model44A {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44A s₁ s₂)).index = s₁ ^ 2 + s₂ ^ 2 := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model44A s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model44A, card_model44 hs] at hmul
  omega

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨b⟩` of `Model44 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model44B_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44B s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model44A s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) (model44B_pow_four s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model44B_pow_four s₁ s₂) hx_conj
  have hconj_eq :
      (model44A s₁ s₂)⁻¹ * model44B s₁ s₂ ^ i * model44A s₁ s₂ = model44B s₁ s₂ ^ j := hj_eq.symm
  have hij_mod : (i : ZMod 4) = (j : ZMod 4) := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hconj_eq
    rw [model44B_pow_eq_mk, model44B_pow_eq_mk, model44A_conj_mk] at hr
    exact hr
  have hij : i = j := by
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd hij_mod (by decide)
  subst hij
  interval_cases i
  · rfl
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model44B_pow_eq_mk, model44A_conj_mk, show ((1 : ℕ) : ZMod 4).val = 1 from rfl] at hl
    change (sqRot s₁ s₂).symm (0 - sqU s₁ s₂ + sqRot s₁ s₂ (sqU s₁ s₂)) = 0 at hl
    rw [zero_sub, sqRot_sqU, map_add, map_neg, sqRot_symm_sqU, sqRot_symm_sqV, neg_neg] at hl
    have hzero : (QuotientAddGroup.mk (1, 1) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((1 : ℤ), (1 : ℤ)) = (0, 1) + (1, 0) by ext <;> simp, QuotientAddGroup.mk_add]
      exact hl
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model44B_pow_eq_mk, model44A_conj_mk, show ((2 : ℕ) : ZMod 4).val = 2 from rfl] at hl
    change (sqRot s₁ s₂).symm (0 - sqU s₁ s₂ + sqRot s₁ s₂ (sqRot s₁ s₂ (sqU s₁ s₂))) = 0 at hl
    rw [zero_sub, sqRot_sqU, sqRot_sqV, map_add, map_neg, sqRot_symm_sqU, neg_neg] at hl
    have hzero : (QuotientAddGroup.mk (0, 2) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((0 : ℤ), (2 : ℤ)) = (0, 1) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add]
      exact hl
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model44B_pow_eq_mk, model44A_conj_mk, show ((3 : ℕ) : ZMod 4).val = 3 from rfl] at hl
    change (sqRot s₁ s₂).symm
      (0 - sqU s₁ s₂ + sqRot s₁ s₂ (sqRot s₁ s₂ (sqRot s₁ s₂ (sqU s₁ s₂)))) = 0 at hl
    rw [zero_sub, sqRot_sqU, sqRot_sqV, map_neg, sqRot_sqU, map_add, map_neg, sqRot_symm_sqU,
      map_neg, sqRot_symm_sqV, neg_neg, ← sub_eq_add_neg] at hl
    have hzero : (QuotientAddGroup.mk (-1, 1) : SquareQuot s₁ s₂) = 0 := by
      rw [show ((-1 : ℤ), (1 : ℤ)) = (0, 1) + -(1, 0) by ext <;> simp, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨b⟩` of `Model44 s₁ s₂` has index `s₁² + s₂²`. -/
theorem index_zpowers_model44B {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44B s₁ s₂)).index = s₁ ^ 2 + s₂ ^ 2 := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model44B s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model44B, card_model44 hs] at hmul
  omega

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a b⟩` of `Model44 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model44AB_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44A s₁ s₂ * model44B s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model44B s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model44A_mul_model44B_sq s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model44A_mul_model44B_sq s₁ s₂) hx_conj
  interval_cases i
  · rfl
  · interval_cases j
    · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hj_eq
      rw [pow_zero, pow_one, model44AB_eq_mk, model44B_conj_mk] at hr
      change (0 : ZMod 4) = 2 at hr
      exact absurd hr (by decide)
    · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hj_eq
      rw [pow_one, model44AB_eq_mk, model44B_conj_mk] at hl
      change sqU s₁ s₂ = (sqRot s₁ s₂).symm (sqU s₁ s₂) at hl
      rw [sqRot_symm_sqU] at hl
      have hzero : (QuotientAddGroup.mk (1, 1) : SquareQuot s₁ s₂) = 0 := by
        rw [show ((1 : ℤ), (1 : ℤ)) = (1, 0) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add]
        change sqU s₁ s₂ + sqV s₁ s₂ = 0
        rw [hl, neg_add_cancel]
      exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a b⟩` of `Model44 s₁ s₂` has index
`2 * (s₁² + s₂²)`. -/
theorem index_zpowers_model44AB {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model44A s₁ s₂ * model44B s₁ s₂)).index = 2 * (s₁ ^ 2 + s₂ ^ 2) := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model44A s₁ s₂ * model44B s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model44AB, card_model44 hs] at hmul
  omega

/-! ### Proposition 4.2: Divisor-indexed core-free subgroups of `{4,4}_{(s₁,s₂)}` -/

/-- The order-`d` translation element `u^(s₁/d) v^(s₂/d)` in `Model44 s₁ s₂`. -/
@[expose] def model44DivElem (s₁ s₂ d : ℕ) : Model44 s₁ s₂ :=
  model44U s₁ s₂ ^ (s₁ / d) * model44V s₁ s₂ ^ (s₂ / d)

/-- The cyclic translation subgroup `⟨u^(s₁/d) v^(s₂/d)⟩` of `Model44 s₁ s₂`. -/
@[expose] def subgroup44Div (s₁ s₂ d : ℕ) : Subgroup (Model44 s₁ s₂) :=
  Subgroup.zpowers (model44DivElem s₁ s₂ d)

/-- The dihedral-type subgroup `⟨a², u^(s₁/d) v^(s₂/d)⟩` of `Model44 s₁ s₂`. -/
@[expose] def subgroup44Semidirect (s₁ s₂ d : ℕ) : Subgroup (Model44 s₁ s₂) :=
  Subgroup.closure ({model44A s₁ s₂ ^ 2, model44DivElem s₁ s₂ d} : Set (Model44 s₁ s₂))

private lemma model44DivElem_eq_inl (s₁ s₂ d : ℕ) :
    model44DivElem s₁ s₂ d =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((↑(s₁ / d) : ℤ), (↑(s₂ / d) : ℤ)) : SquareQuot s₁ s₂)) := by
  change SemidirectProduct.inl (Multiplicative.ofAdd (sqU s₁ s₂)) ^ (s₁ / d) *
      SemidirectProduct.inl (Multiplicative.ofAdd (sqV s₁ s₂)) ^ (s₂ / d) = _
  rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inl.map_pow,
    ← SemidirectProduct.inl.map_mul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
  congr 2
  change (s₁ / d) • (QuotientAddGroup.mk (1, 0) : SquareQuot s₁ s₂) +
      (s₂ / d) • (QuotientAddGroup.mk (0, 1) : SquareQuot s₁ s₂) = _
  rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
  congr 1
  ext <;> simp

private lemma model44DivElem_pow_eq_inl (s₁ s₂ d k : ℕ) :
    model44DivElem s₁ s₂ d ^ k =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((k : ℤ) * ↑(s₁ / d), (k : ℤ) * ↑(s₂ / d)) : SquareQuot s₁ s₂)) := by
  rw [model44DivElem_eq_inl, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul,
    ← QuotientAddGroup.mk_nsmul]
  congr 3

private lemma model44DivElem_conj_model44A (s₁ s₂ d : ℕ) :
    (model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d * model44A s₁ s₂ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((↑(s₂ / d) : ℤ), -(↑(s₁ / d) : ℤ)) : SquareQuot s₁ s₂)) := by
  rw [model44DivElem_eq_inl]
  change (model44A s₁ s₂)⁻¹ *
    ⟨Multiplicative.ofAdd (QuotientAddGroup.mk ((↑(s₁ / d) : ℤ), (↑(s₂ / d) : ℤ))),
      Multiplicative.ofAdd 0⟩ *
    model44A s₁ s₂ = _
  rw [model44A_conj_mk, show (0 : ZMod 4).val = 0 from rfl]
  ext <;> simp [Function.iterate_zero_apply, sub_add_cancel, sqRot_symm_mk]

private lemma model44DivElem_conj_model44A_sq (s₁ s₂ d : ℕ) :
    (model44A s₁ s₂ ^ 2)⁻¹ * model44DivElem s₁ s₂ d * (model44A s₁ s₂ ^ 2) =
      (model44DivElem s₁ s₂ d)⁻¹ := by
  rw [model44A_sq_eq_mk, model44DivElem_eq_inl, ← SemidirectProduct.inl.map_inv, ← ofAdd_neg,
    ← QuotientAddGroup.mk_neg]
  change
    (⟨Multiplicative.ofAdd (sqU s₁ s₂ + sqV s₁ s₂), Multiplicative.ofAdd 2⟩ : Model44 s₁ s₂)⁻¹ *
    ⟨Multiplicative.ofAdd (QuotientAddGroup.mk ((↑(s₁ / d) : ℤ), (↑(s₂ / d) : ℤ))),
      Multiplicative.ofAdd 0⟩ *
    ⟨Multiplicative.ofAdd (sqU s₁ s₂ + sqV s₁ s₂), Multiplicative.ofAdd 2⟩ = _
  rw [model44_conj_mk, show (0 : ZMod 4).val = 0 from rfl, show (2 : ZMod 4).val = 2 from rfl]
  ext
  · simp only [Function.iterate_zero_apply, sub_add_cancel, Function.iterate_succ_apply',
      sqRot_symm_mk, toAdd_ofAdd]
    rfl
  · rfl

private lemma model44A_sq_inv (s₁ s₂ : ℕ) : (model44A s₁ s₂ ^ 2)⁻¹ = model44A s₁ s₂ ^ 2 := by
  have h4 : (model44A s₁ s₂ ^ 2) * (model44A s₁ s₂ ^ 2) = 1 := by
    rw [← pow_add, model44A_pow_four]
  exact inv_eq_of_mul_eq_one_right h4

private lemma model44A_sq_mul_divElem_pow (s₁ s₂ d k : ℕ) :
    (model44A s₁ s₂ ^ 2) * model44DivElem s₁ s₂ d ^ k =
      (model44DivElem s₁ s₂ d)⁻¹ ^ k * (model44A s₁ s₂ ^ 2) := by
  have h1 : (model44A s₁ s₂ ^ 2) * model44DivElem s₁ s₂ d * (model44A s₁ s₂ ^ 2)⁻¹ =
      (model44DivElem s₁ s₂ d)⁻¹ := by
    rw [model44A_sq_inv]
    exact model44DivElem_conj_model44A_sq s₁ s₂ d
  calc (model44A s₁ s₂ ^ 2) * model44DivElem s₁ s₂ d ^ k
      = ((model44A s₁ s₂ ^ 2) * model44DivElem s₁ s₂ d * (model44A s₁ s₂ ^ 2)⁻¹) ^ k *
          (model44A s₁ s₂ ^ 2) := by
          rw [conj_pow, mul_assoc, inv_mul_cancel, mul_one]
    _ = (model44DivElem s₁ s₂ d)⁻¹ ^ k * (model44A s₁ s₂ ^ 2) := by rw [h1]

private lemma eq_zero_of_divElem_conj_eq_pow {s₁ s₂ d i j : ℕ} (hs : s₁ ≠ 0 ∨ s₂ ≠ 0)
    (hd : d ∣ Nat.gcd s₁ s₂) (hi : i < d) (hj : j < d)
    (hEq : ((model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d * model44A s₁ s₂) ^ i =
      model44DivElem s₁ s₂ d ^ j) : i = 0 := by
  rw [model44DivElem_conj_model44A, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul,
    ← QuotientAddGroup.mk_nsmul, model44DivElem_pow_eq_inl] at hEq
  have hq_eq :
      (QuotientAddGroup.mk ((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) : SquareQuot s₁ s₂) =
        QuotientAddGroup.mk ((i : ℤ) * ↑(s₂ / d), -(i : ℤ) * ↑(s₁ / d)) := by
    have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hEq.symm
    change (QuotientAddGroup.mk ((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) : SquareQuot s₁ s₂) =
      i • QuotientAddGroup.mk ((↑(s₂ / d) : ℤ), -(↑(s₁ / d) : ℤ)) at hl
    rw [← QuotientAddGroup.mk_nsmul] at hl
    rw [hl]
    congr 1
    ext <;> simp
  rw [QuotientAddGroup.eq] at hq_eq
  have hpair :
      ((j : ℤ) * ↑(s₁ / d) - (i : ℤ) * ↑(s₂ / d), (j : ℤ) * ↑(s₂ / d) + (i : ℤ) * ↑(s₁ / d)) =
        -(-((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) +
          ((i : ℤ) * ↑(s₂ / d), -(i : ℤ) * ↑(s₁ / d))) := by
    ext <;> simp <;> ring
  have hmem :
      ((j : ℤ) * ↑(s₁ / d) - (i : ℤ) * ↑(s₂ / d), (j : ℤ) * ↑(s₂ / d) + (i : ℤ) * ↑(s₁ / d)) ∈
        squareLattice s₁ s₂ := by
    rw [hpair]
    exact (squareLattice s₁ s₂).neg_mem hq_eq
  obtain ⟨_, hi0⟩ := eq_zero_of_div_combination_mem_squareLattice hs hd
    (Int.natCast_nonneg j) (Int.ofNat_lt.mpr hj) (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi) hmem
  exact Int.ofNat_eq_zero.mp hi0

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `model44DivElem s₁ s₂ d` has order `d`. -/
theorem orderOf_model44DivElem {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    orderOf (model44DivElem s₁ s₂ d) = d := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  rw [model44DivElem_eq_inl, orderOf_injective _ SemidirectProduct.inl_injective,
    orderOf_ofAdd_eq_addOrderOf, addOrderOf_div_mk_squareQuot hs hd]

private lemma model44DivElem_pow_dvd_eq_one {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) :
    model44DivElem s₁ s₂ d ^ d = 1 := by
  nth_rw 2 [← orderOf_model44DivElem h hd]
  exact pow_orderOf_eq_one (model44DivElem s₁ s₂ d)

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup44Div s₁ s₂ d` is core-free. -/
theorem normalCore_subgroup44Div_eq_bot {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup44Div s₁ s₂ d).normalCore = ⊥ := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hpow_d := model44DivElem_pow_dvd_eq_one h hd
  refine normalCore_eq_bot_of_conj_inter_trivial (model44A s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers hd_pos hpow_d hx
  obtain ⟨j, hj, hj_eq⟩ := exists_pow_lt_of_mem_zpowers hd_pos hpow_d hx_conj
  rw [conj_pow_inv_left] at hj_eq
  have hi_nat := eq_zero_of_divElem_conj_eq_pow hs hd hi hj hj_eq.symm
  rw [hi_nat, pow_zero]

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup44Div s₁ s₂ d` has index
`4 * (s₁² + s₂²) / d`. -/
theorem index_subgroup44Div {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup44Div s₁ s₂ d).index = 4 * (s₁ ^ 2 + s₂ ^ 2) / d := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hord := orderOf_model44DivElem h hd
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hmul := (subgroup44Div s₁ s₂ d).card_mul_index
  rw [subgroup44Div, Nat.card_zpowers, hord, card_model44 hs] at hmul
  exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul

private lemma exists_normal_form_subgroup44Semidirect {s₁ s₂ d : ℕ} (hd_pos : 0 < d)
    (hpow_d : model44DivElem s₁ s₂ d ^ d = 1) {x : Model44 s₁ s₂}
    (hx : x ∈ subgroup44Semidirect s₁ s₂ d) :
    ∃ i l : ℕ, i < d ∧ l < 2 ∧ x = model44DivElem s₁ s₂ d ^ i * (model44A s₁ s₂ ^ 2) ^ l := by
  set w := model44DivElem s₁ s₂ d
  set a2 := model44A s₁ s₂ ^ 2
  have ha2_sq : a2 ^ 2 = 1 := by
    dsimp only [a2]
    rw [← pow_mul, model44A_pow_four]
  have hw_mod (k : ℕ) : w ^ k = w ^ (k % d) := by
    calc w ^ k = w ^ (d * (k / d) + k % d) := by rw [Nat.div_add_mod]
      _ = (w ^ d) ^ (k / d) * w ^ (k % d) := by rw [pow_add, pow_mul]
      _ = w ^ (k % d) := by rw [hpow_d, one_pow, one_mul]
  have ha2_mod (k : ℕ) : a2 ^ k = a2 ^ (k % 2) := by
    calc a2 ^ k = a2 ^ (2 * (k / 2) + k % 2) := by rw [Nat.div_add_mod]
      _ = (a2 ^ 2) ^ (k / 2) * a2 ^ (k % 2) := by rw [pow_add, pow_mul]
      _ = a2 ^ (k % 2) := by rw [ha2_sq, one_pow, one_mul]
  have hw_inv_pow {k : ℕ} (hk : k ≤ d) : w⁻¹ ^ k = w ^ (d - k) := by
    calc w⁻¹ ^ k = w⁻¹ ^ k * (w ^ d) := by rw [hpow_d, mul_one]
      _ = w⁻¹ ^ k * (w ^ k * w ^ (d - k)) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ = (w⁻¹ ^ k * w ^ k) * w ^ (d - k) := by rw [mul_assoc]
      _ = w ^ (d - k) := by rw [inv_pow_mul_pow, one_mul]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with hza | hzw
    · refine ⟨0, 1, hd_pos, by decide, ?_⟩
      simp [hza, a2]
    · rw [Set.mem_singleton_iff.mp hzw]
      refine ⟨1 % d, 0, Nat.mod_lt 1 hd_pos, by decide, ?_⟩
      rw [← hw_mod 1, pow_one, pow_zero, mul_one]
  | one => exact ⟨0, 0, hd_pos, by decide, by simp⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨i₁, l₁, hi₁, hl₁, rfl⟩ := ihu
    obtain ⟨i₂, l₂, hi₂, hl₂, rfl⟩ := ihv
    interval_cases l₁
    · refine ⟨(i₁ + i₂) % d, l₂, Nat.mod_lt _ hd_pos, hl₂, ?_⟩
      rw [← hw_mod, pow_zero, mul_one, ← mul_assoc, ← pow_add]
    · refine ⟨(i₁ + (d - i₂)) % d, (1 + l₂) % 2, Nat.mod_lt _ hd_pos, Nat.mod_lt _ (by decide), ?_⟩
      calc (w ^ i₁ * a2 ^ 1) * (w ^ i₂ * a2 ^ l₂)
          = w ^ i₁ * (a2 * w ^ i₂) * a2 ^ l₂ := by simp only [pow_one, mul_assoc]
        _ = w ^ i₁ * (w⁻¹ ^ i₂ * a2) * a2 ^ l₂ := by rw [model44A_sq_mul_divElem_pow]
        _ = (w ^ i₁ * w ^ (d - i₂)) * (a2 ^ 1 * a2 ^ l₂) := by
            rw [hw_inv_pow (le_of_lt hi₂), pow_one]
            simp only [mul_assoc]
        _ = w ^ ((i₁ + (d - i₂)) % d) * a2 ^ ((1 + l₂) % 2) := by
            rw [← pow_add, ← pow_add, hw_mod, ha2_mod]
  | inv u _ ihu =>
    obtain ⟨i, l, hi, hl, rfl⟩ := ihu
    interval_cases l
    · refine ⟨(d - i) % d, 0, Nat.mod_lt _ hd_pos, by decide, ?_⟩
      rw [pow_zero, mul_one, mul_one, group_pow_inv]
      exact (hw_inv_pow (le_of_lt hi)).trans (hw_mod _)
    · refine ⟨i, 1, hi, by decide, ?_⟩
      rw [pow_one, mul_inv_rev]
      have ha2_inv : a2⁻¹ = a2 := model44A_sq_inv s₁ s₂
      rw [ha2_inv, group_pow_inv]
      have hcomm : a2 * w ^ i = w⁻¹ ^ i * a2 := model44A_sq_mul_divElem_pow s₁ s₂ d i
      calc a2 * w⁻¹ ^ i = a2 * (w⁻¹ ^ i * (a2 * a2)) := by
            rw [← sq, ha2_sq, mul_one]
        _ = a2 * ((w⁻¹ ^ i * a2) * a2) := by rw [mul_assoc]
        _ = a2 * ((a2 * w ^ i) * a2) := by rw [← hcomm]
        _ = (a2 ^ 2 * w ^ i) * a2 := by rw [sq]; simp only [mul_assoc]
        _ = w ^ i * a2 := by rw [ha2_sq, one_mul]

private lemma normal_form_subgroup44Semidirect_inj {s₁ s₂ d : ℕ}
    (hord : orderOf (model44DivElem s₁ s₂ d) = d)
    {i₁ l₁ i₂ l₂ : ℕ} (hi₁ : i₁ < d) (hl₁ : l₁ < 2) (hi₂ : i₂ < d) (hl₂ : l₂ < 2)
    (hEq : model44DivElem s₁ s₂ d ^ i₁ * (model44A s₁ s₂ ^ 2) ^ l₁ =
      model44DivElem s₁ s₂ d ^ i₂ * (model44A s₁ s₂ ^ 2) ^ l₂) :
    i₁ = i₂ ∧ l₁ = l₂ := by
  have hl_eq : l₁ = l₂ := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
    interval_cases l₁ <;> interval_cases l₂
    · rfl
    · rw [pow_zero, pow_one, model44DivElem_pow_eq_inl, model44DivElem_pow_eq_inl,
        model44A_sq_eq_mk] at hr
      change (0 : ZMod 4) = 0 + 2 at hr
      exact absurd hr (by decide)
    · rw [pow_zero, pow_one, model44DivElem_pow_eq_inl, model44DivElem_pow_eq_inl,
        model44A_sq_eq_mk] at hr
      change (0 + 2 : ZMod 4) = 0 at hr
      exact absurd hr (by decide)
    · rfl
  subst hl_eq
  have hw_eq : model44DivElem s₁ s₂ d ^ i₁ = model44DivElem s₁ s₂ d ^ i₂ :=
    mul_right_cancel hEq
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hpow1 : model44DivElem s₁ s₂ d ^ (i₂ - i₁) = 1 := by
      have hmul : model44DivElem s₁ s₂ d ^ i₁ * model44DivElem s₁ s₂ d ^ (i₂ - i₁) =
          model44DivElem s₁ s₂ d ^ i₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hw_eq]
      exact mul_left_cancel hmul
    have hdvd : d ∣ i₂ - i₁ := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · rfl
  · have hpow1 : model44DivElem s₁ s₂ d ^ (i₁ - i₂) = 1 := by
      have hmul : model44DivElem s₁ s₂ d ^ i₂ * model44DivElem s₁ s₂ d ^ (i₁ - i₂) =
          model44DivElem s₁ s₂ d ^ i₂ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hw_eq]
      exact mul_left_cancel hmul
    have hdvd : d ∣ i₁ - i₂ := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup44Semidirect s₁ s₂ d` has index
`2 * (s₁² + s₂²) / d`. -/
theorem index_subgroup44Semidirect {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup44Semidirect s₁ s₂ d).index = 2 * (s₁ ^ 2 + s₂ ^ 2) / d := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hpow_d := model44DivElem_pow_dvd_eq_one h hd
  let f : Fin d × Fin 2 → subgroup44Semidirect s₁ s₂ d := fun p ↦
    ⟨model44DivElem s₁ s₂ d ^ p.1.1 * (model44A s₁ s₂ ^ 2) ^ p.2.1,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨hi, hl⟩ := normal_form_subgroup44Semidirect_inj (orderOf_model44DivElem h hd)
        p.1.2 p.2.2 q.1.2 q.2.2 (congrArg Subtype.val hpq)
      exact Prod.ext (Fin.ext hi) (Fin.ext hl)
    · obtain ⟨i, l, hi, hl, rfl⟩ := exists_normal_form_subgroup44Semidirect hd_pos hpow_d hx
      exact ⟨(⟨i, hi⟩, ⟨l, hl⟩), rfl⟩
  have hcard_H : Nat.card (subgroup44Semidirect s₁ s₂ d) = 2 * d := by
    rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_prod, Nat.card_fin,
      Nat.card_fin, mul_comm]
  have hmul := (subgroup44Semidirect s₁ s₂ d).card_mul_index
  rw [hcard_H, card_model44 hs] at hmul
  have hmul' : d * (subgroup44Semidirect s₁ s₂ d).index = 2 * (s₁ ^ 2 + s₂ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
    calc 2 * (d * (subgroup44Semidirect s₁ s₂ d).index)
        = 2 * d * (subgroup44Semidirect s₁ s₂ d).index := by ring
      _ = 4 * (s₁ ^ 2 + s₂ ^ 2) := hmul
      _ = 2 * (2 * (s₁ ^ 2 + s₂ ^ 2)) := by ring
  exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul'

private lemma mem_zpowers_a2_of_mem_semidirect_inter_conj_a {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) {x : Model44 s₁ s₂} (hx : x ∈ subgroup44Semidirect s₁ s₂ d)
    (hx_conj : (model44A s₁ s₂)⁻¹ * x * model44A s₁ s₂ ∈ subgroup44Semidirect s₁ s₂ d) :
    x ∈ Subgroup.zpowers (model44A s₁ s₂ ^ 2) := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hpow_d := model44DivElem_pow_dvd_eq_one h hd
  obtain ⟨i, l, hi, hl, rfl⟩ := exists_normal_form_subgroup44Semidirect hd_pos hpow_d hx
  obtain ⟨j, q, hj, hq, hj_eq⟩ := exists_normal_form_subgroup44Semidirect hd_pos hpow_d hx_conj
  have ha_comm :
      (model44A s₁ s₂)⁻¹ * (model44A s₁ s₂ ^ 2) ^ l * model44A s₁ s₂ =
        (model44A s₁ s₂ ^ 2) ^ l := by
    calc (model44A s₁ s₂)⁻¹ * (model44A s₁ s₂ ^ 2) ^ l * model44A s₁ s₂
        = (model44A s₁ s₂)⁻¹ * (model44A s₁ s₂ ^ (2 * l) * model44A s₁ s₂) := by
          rw [← pow_mul, mul_assoc]
      _ = ((model44A s₁ s₂)⁻¹ * model44A s₁ s₂) * model44A s₁ s₂ ^ (2 * l) := by
          rw [← pow_succ, pow_succ', ← mul_assoc]
      _ = (model44A s₁ s₂ ^ 2) ^ l := by rw [inv_mul_cancel, one_mul, pow_mul]
  have hconj_decomp :
      (model44A s₁ s₂)⁻¹ * (model44DivElem s₁ s₂ d ^ i * (model44A s₁ s₂ ^ 2) ^ l) *
          model44A s₁ s₂ =
        ((model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d * model44A s₁ s₂) ^ i *
          (model44A s₁ s₂ ^ 2) ^ l := by
    calc (model44A s₁ s₂)⁻¹ * (model44DivElem s₁ s₂ d ^ i * (model44A s₁ s₂ ^ 2) ^ l) *
            model44A s₁ s₂
        = ((model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d ^ i * model44A s₁ s₂) *
            ((model44A s₁ s₂)⁻¹ * (model44A s₁ s₂ ^ 2) ^ l * model44A s₁ s₂) := by
            simp only [mul_assoc, mul_inv_cancel_left]
      _ = ((model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d * model44A s₁ s₂) ^ i *
            (model44A s₁ s₂ ^ 2) ^ l := by rw [conj_pow_inv_left, ha_comm]
  rw [hconj_decomp] at hj_eq
  have hlq : l = q := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hj_eq
    rw [model44DivElem_conj_model44A, ← SemidirectProduct.inl.map_pow,
      model44DivElem_pow_eq_inl] at hr
    interval_cases l <;> interval_cases q
    · rfl
    · rw [pow_zero, pow_one, model44A_sq_eq_mk] at hr
      change (0 : ZMod 4) = 0 + 2 at hr
      exact absurd hr (by decide)
    · rw [pow_zero, pow_one, model44A_sq_eq_mk] at hr
      change (0 + 2 : ZMod 4) = 0 at hr
      exact absurd hr (by decide)
    · rfl
  subst hlq
  have hw_eq :
      ((model44A s₁ s₂)⁻¹ * model44DivElem s₁ s₂ d * model44A s₁ s₂) ^ i =
        model44DivElem s₁ s₂ d ^ j := mul_right_cancel hj_eq
  have hi_nat := eq_zero_of_divElem_conj_eq_pow hs hd hi hj hw_eq
  rw [hi_nat, pow_zero, one_mul]
  exact Subgroup.npow_mem_zpowers (model44A s₁ s₂ ^ 2) l

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup44Semidirect s₁ s₂ d` is core-free. -/
theorem normalCore_subgroup44Semidirect_eq_bot {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup44Semidirect s₁ s₂ d).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_four_conj_inter_trivial
    (model44A s₁ s₂) (model44B s₁ s₂) (model44B s₁ s₂ * model44A s₁ s₂)
    (fun x hx hx_a hx_b hx_ba ↦ ?_)
  have hx_a2 : x ∈ Subgroup.zpowers (model44A s₁ s₂ ^ 2) :=
    mem_zpowers_a2_of_mem_semidirect_inter_conj_a h hd hx hx_a
  have hba_eq :
      (model44A s₁ s₂)⁻¹ * ((model44B s₁ s₂)⁻¹ * x * model44B s₁ s₂) * model44A s₁ s₂ =
        (model44B s₁ s₂ * model44A s₁ s₂)⁻¹ * x * (model44B s₁ s₂ * model44A s₁ s₂) := by
    simp only [mul_inv_rev, mul_assoc]
  have hy_a2 : (model44B s₁ s₂)⁻¹ * x * model44B s₁ s₂ ∈ Subgroup.zpowers (model44A s₁ s₂ ^ 2) :=
    mem_zpowers_a2_of_mem_semidirect_inter_conj_a h hd hx_b (hba_eq ▸ hx_ba)
  have ha2_sq : (model44A s₁ s₂ ^ 2) ^ 2 = 1 := by rw [← pow_mul, model44A_pow_four]
  obtain ⟨l, hl, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) ha2_sq hx_a2
  obtain ⟨r, hr, hr_eq⟩ := exists_pow_lt_of_mem_zpowers (by decide) ha2_sq hy_a2
  interval_cases l
  · rfl
  · interval_cases r
    · have hr' := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hr_eq
      rw [pow_zero, pow_one, model44A_sq_eq_mk, model44B_conj_mk] at hr'
      change (0 : ZMod 4) = 2 at hr'
      exact absurd hr' (by decide)
    · have hl' := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hr_eq
      rw [pow_one, model44A_sq_eq_mk, model44B_conj_mk] at hl'
      change sqU s₁ s₂ + sqV s₁ s₂ = (sqRot s₁ s₂).symm (sqU s₁ s₂ + sqV s₁ s₂) at hl'
      rw [map_add, sqRot_symm_sqU, sqRot_symm_sqV] at hl'
      have hzero : (QuotientAddGroup.mk (0, 2) : SquareQuot s₁ s₂) = 0 := by
        rw [show ((0 : ℤ), (2 : ℤ)) = (0, 1) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add]
        change sqV s₁ s₂ + sqV s₁ s₂ = 0
        have hsub : sqV s₁ s₂ + sqV s₁ s₂ =
            (sqU s₁ s₂ + sqV s₁ s₂) - (-sqV s₁ s₂ + sqU s₁ s₂) := by
          rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm (sqV s₁ s₂),
            ← add_assoc (sqU s₁ s₂), add_neg_cancel, zero_add]
        rw [hsub, ← hl', sub_self]
      exact absurd hzero (mk_ne_zero_of_sqNorm_lt_five h (by decide) (by decide))

/-! ### Theorem 4.3: Faithful transitive permutation degrees of `{4,4}_{(s₁,s₂)}` -/

private lemma model44U_comm_model44V (s₁ s₂ : ℕ) :
    Commute (model44U s₁ s₂) (model44V s₁ s₂) := by
  change SemidirectProduct.inl (Multiplicative.ofAdd (sqU s₁ s₂)) *
      SemidirectProduct.inl (Multiplicative.ofAdd (sqV s₁ s₂)) =
    SemidirectProduct.inl (Multiplicative.ofAdd (sqV s₁ s₂)) *
      SemidirectProduct.inl (Multiplicative.ofAdd (sqU s₁ s₂))
  rw [← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul]
  congr 1

private lemma model44V_pow_s1_eq_model44U_pow_s2 (s₁ s₂ : ℕ) :
    model44V s₁ s₂ ^ s₁ = model44U s₁ s₂ ^ s₂ := by
  have hconj := model44U_pow_mul_model44V_pow s₁ s₂
  have ha :
      (model44A s₁ s₂)⁻¹ * (model44U s₁ s₂ ^ s₁ * model44V s₁ s₂ ^ s₂) * model44A s₁ s₂ =
        (model44V s₁ s₂)⁻¹ ^ s₁ * model44U s₁ s₂ ^ s₂ := by
    calc (model44A s₁ s₂)⁻¹ * (model44U s₁ s₂ ^ s₁ * model44V s₁ s₂ ^ s₂) * model44A s₁ s₂
        = ((model44A s₁ s₂)⁻¹ * model44U s₁ s₂ ^ s₁ * model44A s₁ s₂) *
            ((model44A s₁ s₂)⁻¹ * model44V s₁ s₂ ^ s₂ * model44A s₁ s₂) := by
            simp only [mul_assoc, mul_inv_cancel_left]
      _ = ((model44A s₁ s₂)⁻¹ * model44U s₁ s₂ * model44A s₁ s₂) ^ s₁ *
            ((model44A s₁ s₂)⁻¹ * model44V s₁ s₂ * model44A s₁ s₂) ^ s₂ := by
            rw [conj_pow_inv_left, conj_pow_inv_left]
      _ = (model44V s₁ s₂)⁻¹ ^ s₁ * model44U s₁ s₂ ^ s₂ := by
          rw [model44U_conj_model44A, model44V_conj_model44A]
  rw [hconj, mul_one, inv_mul_cancel] at ha
  calc model44V s₁ s₂ ^ s₁ = model44V s₁ s₂ ^ s₁ * 1 := (mul_one _).symm
    _ = model44V s₁ s₂ ^ s₁ * ((model44V s₁ s₂)⁻¹ ^ s₁ * model44U s₁ s₂ ^ s₂) := by rw [ha]
    _ = (model44V s₁ s₂ ^ s₁ * (model44V s₁ s₂)⁻¹ ^ s₁) * model44U s₁ s₂ ^ s₂ := by rw [mul_assoc]
    _ = model44U s₁ s₂ ^ s₂ := by rw [pow_mul_inv_pow, one_mul]

private lemma model44U_pow_s2_mem_zpowers_v (s₁ s₂ : ℕ) :
    model44U s₁ s₂ ^ s₂ ∈ Subgroup.zpowers (model44V s₁ s₂) :=
  Subgroup.mem_zpowers_iff.mpr
    ⟨(s₁ : ℤ), by rw [zpow_natCast, model44V_pow_s1_eq_model44U_pow_s2]⟩

private lemma model44V_pow_s1_mem_zpowers_u (s₁ s₂ : ℕ) :
    model44V s₁ s₂ ^ s₁ ∈ Subgroup.zpowers (model44U s₁ s₂) :=
  Subgroup.mem_zpowers_iff.mpr
    ⟨(s₂ : ℤ), by rw [zpow_natCast, model44V_pow_s1_eq_model44U_pow_s2]⟩

/-- **Theorem 4.3 (general case)**: When `s₁ + s₂ > 2`, the set of faithful transitive
permutation degrees of `Model44 s₁ s₂` is
`{s₁² + s₂²} ∪ {2(s₁² + s₂²)/d | d ∣ gcd(s₁, s₂)} ∪ {4(s₁² + s₂²)/d | d ∣ gcd(s₁, s₂)}`. -/
theorem faithfulTransitiveDegrees_model44 {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    faithfulTransitiveDegrees (Model44 s₁ s₂) =
      {s₁ ^ 2 + s₂ ^ 2} ∪
        {2 * (s₁ ^ 2 + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} ∪
        {4 * (s₁ ^ 2 + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hfin : Finite (Model44 s₁ s₂) := finite_model44 hs
  have hg_pos : 0 < Nat.gcd s₁ s₂ := by
    rcases hs with h1 | h2
    · exact Nat.gcd_pos_of_pos_left s₂ (Nat.pos_of_ne_zero h1)
    · exact Nat.gcd_pos_of_pos_right s₁ (Nat.pos_of_ne_zero h2)
  ext n
  constructor
  · intro hn
    obtain ⟨X, _, _, hFT, rfl⟩ := hn
    obtain ⟨x₀⟩ := hFT.nonempty
    by_cases hcard_eq : Nat.card X = Nat.card (model44T s₁ s₂)
    · left; left
      rw [Set.mem_singleton_iff, hcard_eq, card_model44T hs]
    · have hu₁ : model44U s₁ s₂ ^ s₁ ∈ Subgroup.zpowers (model44V s₁ s₂) := by
        refine Subgroup.mem_zpowers_iff.mpr ⟨-(s₂ : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast]
        exact (eq_inv_of_mul_eq_one_left (model44U_pow_mul_model44V_pow s₁ s₂)).symm
      have hv₂ : model44V s₁ s₂ ^ s₂ ∈ Subgroup.zpowers (model44U s₁ s₂) := by
        refine Subgroup.mem_zpowers_iff.mpr ⟨-(s₁ : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast]
        exact (eq_inv_of_mul_eq_one_right (model44U_pow_mul_model44V_pow s₁ s₂)).symm
      have hcardT_eq :
          Nat.card (model44T s₁ s₂) = orderOf (model44U s₁ s₂) * Nat.gcd s₁ s₂ := by
        rw [card_model44T hs, orderOf_model44U hs]
        have hg_dvd : Nat.gcd s₁ s₂ ∣ s₁ ^ 2 + s₂ ^ 2 := by
          have hd1 := dvd_pow (Nat.gcd_dvd_left s₁ s₂) (by decide : 2 ≠ 0)
          have hd2 := dvd_pow (Nat.gcd_dvd_right s₁ s₂) (by decide : 2 ≠ 0)
          exact Nat.dvd_add hd1 hd2
        exact (Nat.div_mul_cancel hg_dvd).symm
      set k := Nat.card (MulAction.orbit (model44T s₁ s₂) x₀)
      set m := Nat.card (MulAction.orbit (Model44 s₁ s₂) (MulAction.orbit (model44T s₁ s₂) x₀))
      obtain ⟨hXk, _, hm_dvd, ⟨d, hd_dvd, _, hkd⟩, hm_gt⟩ :=
        imprimitive_wreath_and_block_divisibility (T := model44T s₁ s₂) hFT
          (model44U_comm_model44V s₁ s₂) rfl hs
          (by rw [orderOf_model44U hs, orderOf_model44V hs]) hcardT_eq
          hu₁ (model44U_pow_s2_mem_zpowers_v s₁ s₂)
          (model44V_pow_s1_mem_zpowers_u s₁ s₂) hv₂ x₀
      change Nat.card X = m * k at hXk
      change m ∣ Nat.card (Model44 s₁ s₂) / Nat.card (model44T s₁ s₂) at hm_dvd
      have hm_gt' : 1 < m := hm_gt hcard_eq
      have hdiv_four : Nat.card (Model44 s₁ s₂) / Nat.card (model44T s₁ s₂) = 4 := by
        rw [card_model44 hs, card_model44T hs]
        have hpos : 0 < s₁ ^ 2 + s₂ ^ 2 := by rcases hs with h1 | h2 <;> positivity
        exact Nat.mul_div_left 4 hpos
      have hm_dvd4 : m ∣ 4 := hdiv_four ▸ hm_dvd
      have hm_le : m ≤ 4 := Nat.le_of_dvd (by decide) hm_dvd4
      have hd_mem : d ∈ (Nat.gcd s₁ s₂).divisors :=
        Nat.mem_divisors.mpr ⟨hd_dvd, hg_pos.ne'⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
      rw [card_model44T hs] at hkd
      interval_cases m
      · left; right
        refine ⟨d, hd_mem, ?_⟩
        have hmul2 : Nat.card X * d = 2 * (s₁ ^ 2 + s₂ ^ 2) := by
          calc Nat.card X * d = (2 * k) * d := by rw [hXk]
            _ = 2 * (k * d) := by ring
            _ = 2 * (s₁ ^ 2 + s₂ ^ 2) := by rw [hkd]
        exact (Nat.eq_div_of_mul_eq_left hd_pos.ne' hmul2).symm
      · exact absurd hm_dvd4 (by decide)
      · right
        refine ⟨d, hd_mem, ?_⟩
        have hmul4 : Nat.card X * d = 4 * (s₁ ^ 2 + s₂ ^ 2) := by
          calc Nat.card X * d = (4 * k) * d := by rw [hXk]
            _ = 4 * (k * d) := by ring
            _ = 4 * (s₁ ^ 2 + s₂ ^ 2) := by rw [hkd]
        exact (Nat.eq_div_of_mul_eq_left hd_pos.ne' hmul4).symm
  · rintro ((hn1 | ⟨d, hd_mem, rfl⟩) | ⟨d, hd_mem, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hn1]
      exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨Subgroup.zpowers (model44B s₁ s₂), normalCore_zpowers_model44B_eq_bot h,
          index_zpowers_model44B h⟩
    · have hd : d ∣ Nat.gcd s₁ s₂ := (Nat.mem_divisors.mp hd_mem).1
      exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨subgroup44Semidirect s₁ s₂ d, normalCore_subgroup44Semidirect_eq_bot h hd,
          index_subgroup44Semidirect h hd⟩
    · have hd : d ∣ Nat.gcd s₁ s₂ := (Nat.mem_divisors.mp hd_mem).1
      exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨subgroup44Div s₁ s₂ d, normalCore_subgroup44Div_eq_bot h hd,
          index_subgroup44Div h hd⟩

/-- **Theorem 4.3 (special cases)**: When `(s₁, s₂) ∈ {(0, 2), (2, 0)}`, the set of faithful
transitive permutation degrees of `Model44 s₁ s₂` is `{8, 16}`. -/
theorem faithfulTransitiveDegrees_model44_special {s₁ s₂ : ℕ}
    (hsp : (s₁, s₂) ∈ ({(0, 2), (2, 0)} : Set (ℕ × ℕ))) :
    faithfulTransitiveDegrees (Model44 s₁ s₂) = {8, 16} := by
  have hcases : (s₁ = 0 ∧ s₂ = 2) ∨ (s₁ = 2 ∧ s₂ = 0) := by
    rcases hsp with h1 | h2
    · exact Or.inl (Prod.mk.inj h1)
    · exact Or.inr (Prod.mk.inj (Set.mem_singleton_iff.mp h2))
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hsq_sum : s₁ ^ 2 + s₂ ^ 2 = 4 := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcardG : Nat.card (Model44 s₁ s₂) = 16 := by
    rw [card_model44 hs, hsq_sum]
  have _ : Finite (Model44 s₁ s₂) := finite_model44 hs
  have h11_not_mem : ((1 : ℤ), (1 : ℤ)) ∉ squareLattice s₁ s₂ := by
    refine not_mem_squareLattice_of_sqNorm_lt (by decide) ?_
    have hsq_int : (s₁ : ℤ) ^ 2 + (s₂ : ℤ) ^ 2 = 4 := by exact_mod_cast hsq_sum
    rw [hsq_int]
    decide
  ext n
  constructor
  · intro hn
    have hdvd : n ∣ 16 := hcardG ▸ dvd_natCard_of_mem_faithfulTransitiveDegrees hn
    have hn_le : n ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    interval_cases n
    all_goals try omega
    all_goals try exact Or.inl rfl
    all_goals try exact Or.inr rfl
    all_goals
      obtain ⟨_, φ, hinj, _⟩ := mem_faithfulTransitiveDegrees_iff_perm.mp hn
      have hcard_range : Nat.card φ.range = 16 := by
        rw [← hcardG]
        exact Nat.card_congr (Equiv.ofInjective φ hinj).symm
      have hdvd_perm : 16 ∣ Nat.card (Equiv.Perm (Fin _)) :=
        hcard_range ▸ Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hdvd_perm
      exact absurd hdvd_perm (by decide)
  · rintro (rfl | h16)
    · refine mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨Subgroup.zpowers (model44A s₁ s₂ * model44B s₁ s₂), ?_, ?_⟩
      · refine normalCore_eq_bot_of_conj_inter_trivial (model44B s₁ s₂) (fun x hx hx_conj ↦ ?_)
        obtain ⟨i, hi, rfl⟩ :=
          exists_pow_lt_of_mem_zpowers (by decide) (model44A_mul_model44B_sq s₁ s₂) hx
        obtain ⟨j, hj, hj_eq⟩ :=
          exists_pow_lt_of_mem_zpowers (by decide) (model44A_mul_model44B_sq s₁ s₂) hx_conj
        interval_cases i
        · rfl
        · interval_cases j
          · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hj_eq
            rw [pow_zero, pow_one, model44AB_eq_mk, model44B_conj_mk] at hr
            change (0 : ZMod 4) = 2 at hr
            exact absurd hr (by decide)
          · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hj_eq
            rw [pow_one, model44AB_eq_mk, model44B_conj_mk] at hl
            change sqU s₁ s₂ = (sqRot s₁ s₂).symm (sqU s₁ s₂) at hl
            rw [sqRot_symm_sqU] at hl
            have hzero : (QuotientAddGroup.mk (1, 1) : SquareQuot s₁ s₂) = 0 := by
              rw [show ((1 : ℤ), (1 : ℤ)) = (1, 0) + (0, 1) by ext <;> simp,
                QuotientAddGroup.mk_add]
              change sqU s₁ s₂ + sqV s₁ s₂ = 0
              rw [hl, neg_add_cancel]
            exact absurd ((QuotientAddGroup.eq_zero_iff _).mp hzero) h11_not_mem
      · have hmul := (Subgroup.zpowers (model44A s₁ s₂ * model44B s₁ s₂)).card_mul_index
        rw [Nat.card_zpowers, orderOf_model44AB, hcardG] at hmul
        omega
    · rw [Set.mem_singleton_iff.mp h16, ← hcardG]
      exact natCard_mem_faithfulTransitiveDegrees

end Papers.arxiv_2308_16841
