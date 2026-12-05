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
public import Papers.arxiv_2308_16841.Presentations
public import Papers.arxiv_2308_16841.TranslationLattices

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group

/-!
# Faithful Transitive Permutation Degrees for `{3,6}` and `{6,3}` Toroidal Maps

This module formalizes Section 5 (together with the `{6,3}` duality observation from Section 2) of
Maria Elisa Fernandes and Claudio Alexandre Piedade, *The degrees of the orientation-preserving
automorphism groups of toroidal maps and hypermaps* (`arXiv:2308.16841`), determining the faithful
transitive permutation degrees of the rotational groups `Model36 s₁ s₂` of toroidal maps
`{3,6}_{(s₁,s₂)}` and `PresentedGroup (relators63 s₁ s₂)` of dual toroidal maps `{6,3}_{(s₁,s₂)}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Orders and dihedral-type core-free subgroups (Proposition 5.1, `\label{36degdih}`)**:
  `orderOf_model36A`, `orderOf_model36B`, `orderOf_model36AB`,
  `normalCore_zpowers_model36A_eq_bot`, `index_zpowers_model36A`,
  `normalCore_zpowers_model36B_eq_bot`, `index_zpowers_model36B`,
  `normalCore_zpowers_model36AB_eq_bot`, `index_zpowers_model36AB`.
* **Divisor-indexed core-free subgroups (Proposition 5.2, `\label{36deggcd}`)**:
  `model36DivElem`, `subgroup36Div`, `subgroup36Semidirect`,
  `orderOf_model36DivElem`, `normalCore_subgroup36Div_eq_bot`, `index_subgroup36Div`,
  `normalCore_subgroup36Semidirect_eq_bot`, `index_subgroup36Semidirect`.
* **Two-orbit rigidity (Proposition 5.3, `\label{36m2}`)**:
  `card_orbit_eq_card_model36T_of_two_orbits`.
* **Classification of faithful transitive degrees (Theorem 5.4 and `{6,3}` duality)**:
  `faithfulTransitiveDegrees_model36` (for `2 < s₁ + s₂`),
  `faithfulTransitiveDegrees_presentedGroup63_of_two_lt_add` (for `2 < s₁ + s₂`),
  `twentyFour_mem_faithfulTransitiveDegrees_model36_two_zero`,
  `twentyFour_mem_faithfulTransitiveDegrees_model36_zero_two`,
  `faithfulTransitiveDegrees_model36_special` (repaired classification for
  `(s₁, s₂) ∈ {(0, 2), (2, 0)}`).

## Source correspondence

* `ChiralToroidalMaps.tex` (`arXiv:2308.16841`):
  * Section 2 (lines 213–214): duality between `{3,6}_{(s₁,s₂)}` and `{6,3}_{(s₁,s₂)}`.
  * Section 5, Proposition 5.1 (`\label{36degdih}`, lines 382–388).
  * Section 5, Proposition 5.2 (`\label{36deggcd}`, lines 390–417).
  * Section 5, Proposition 5.3 (`\label{36m2}`, lines 422–440).
  * Section 5, Theorem 5.4 (lines 444–458).

## Formalization notes

* **Theorem 5.4 (`ChiralToroidalMaps.tex`, line 451)**: For `(s₁, s₂) ∈ {(0, 2), (2, 0)}`, the
  rotational group `G` of `{3,6}_{(s₁,s₂)}` has order `|G| = 6(s₁² + s₁ s₂ + s₂²) = 24`, so its
  regular left action on itself (corresponding to the trivial core-free subgroup `⊥`) realizes
  degree `24`. The source states the degree set as `{6, 8, 12}`, omitting `24`. The actual set of
  faithful transitive permutation degrees is `{6, 8, 12, 24}`, established in
  `twentyFour_mem_faithfulTransitiveDegrees_model36_two_zero`,
  `twentyFour_mem_faithfulTransitiveDegrees_model36_zero_two`, and
  `faithfulTransitiveDegrees_model36_special`.
-/

public section

namespace Papers.arxiv_2308_16841

open scoped Pointwise

/-! ### Private arithmetic, semidirect-product, and cyclic-subgroup helpers -/

private lemma mk_pair_one_zero_eq_hexU (s₁ s₂ : ℕ) :
    (QuotientAddGroup.mk (1, 0) : HexQuot s₁ s₂) = hexU s₁ s₂ := rfl
private lemma mk_pair_zero_one_eq_hexV (s₁ s₂ : ℕ) :
    (QuotientAddGroup.mk (0, 1) : HexQuot s₁ s₂) = hexV s₁ s₂ := rfl
private lemma inl_ofAdd_hexU_eq_model36U (s₁ s₂ : ℕ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd (hexU s₁ s₂)) : Model36 s₁ s₂) =
      model36U s₁ s₂ := rfl
private lemma inl_ofAdd_hexV_eq_model36V (s₁ s₂ : ℕ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd (hexV s₁ s₂)) : Model36 s₁ s₂) =
      model36V s₁ s₂ := rfl
private lemma inr_ofAdd_one_eq_model36B (s₁ s₂ : ℕ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : Model36 s₁ s₂) = model36B s₁ s₂ := rfl
private lemma mul_pow_two_eq_model36A (s₁ s₂ : ℕ) :
    model36U s₁ s₂ * model36B s₁ s₂ ^ 2 = model36A s₁ s₂ := rfl
private lemma closure_pair_uv_eq_model36T (s₁ s₂ : ℕ) :
    Subgroup.closure ({model36U s₁ s₂, model36V s₁ s₂} : Set (Model36 s₁ s₂)) = model36T s₁ s₂ :=
  rfl

private lemma pos_of_dvd_gcd_of_two_lt_add {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) : 0 < d := by
  have hg_pos : 0 < Nat.gcd s₁ s₂ := by
    by_cases hs₁ : s₁ ≠ 0
    · exact Nat.gcd_pos_of_pos_left s₂ (Nat.pos_of_ne_zero hs₁)
    · exact Nat.gcd_pos_of_pos_right s₁ (by omega)
  exact Nat.pos_of_dvd_of_pos hd hg_pos

private lemma conj_pow_inv_left {G : Type*} [Group G] (g x : G) (n : ℕ) :
    g⁻¹ * x ^ n * g = (g⁻¹ * x * g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc g⁻¹ * x ^ (n + 1) * g = (g⁻¹ * x ^ n * g) * (g⁻¹ * x * g) := by
          rw [pow_succ]; simp only [mul_assoc, mul_inv_cancel_left]
      _ = (g⁻¹ * x * g) ^ (n + 1) := by rw [ih, pow_succ]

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

private lemma toMultiplicative_hexRot6_pow_ofAdd (s₁ s₂ m : ℕ) (y : HexQuot s₁ s₂) :
    ((AddEquiv.toMultiplicative (hexRot6 s₁ s₂) :
        MulAut (Multiplicative (HexQuot s₁ s₂))) ^ m) (Multiplicative.ofAdd y) =
      Multiplicative.ofAdd ((hexRot6 s₁ s₂)^[m] y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [pow_succ, MulAut.mul_apply]; exact ih (hexRot6 s₁ s₂ y)

private lemma hexRot6_iterate_symm_iterate (s₁ s₂ m : ℕ) (y : HexQuot s₁ s₂) :
    (hexRot6 s₁ s₂)^[m] ((hexRot6 s₁ s₂).symm^[m] y) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, AddEquiv.apply_symm_apply]

private lemma hexRot6_symm_sq_eq_zero_iff {s₁ s₂ : ℕ} (y : HexQuot s₁ s₂) :
    (hexRot6 s₁ s₂).symm^[2] y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h2 := congrArg ((hexRot6 s₁ s₂)^[2]) h
  rw [hexRot6_iterate_symm_iterate] at h2
  simpa using h2

private lemma model36_mk_mul (s₁ s₂ : ℕ) (x y : HexQuot s₁ s₂) (a b : ZMod 6) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ : Model36 s₁ s₂) *
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ =
      ⟨Multiplicative.ofAdd (x + (hexRot6 s₁ s₂)^[a.val] y), Multiplicative.ofAdd (a + b)⟩ := by
  ext <;> simp [SemidirectProduct.mul_left, hexPhi6_ofAdd, toMultiplicative_hexRot6_pow_ofAdd]

private lemma model36_conj_mk (s₁ s₂ : ℕ) (x y : HexQuot s₁ s₂) (a b : ZMod 6) :
    (⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ : Model36 s₁ s₂)⁻¹ *
      ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ *
      ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd a⟩ =
      ⟨Multiplicative.ofAdd ((hexRot6 s₁ s₂).symm^[a.val] (y - x + (hexRot6 s₁ s₂)^[b.val] x)),
        Multiplicative.ofAdd b⟩ := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, model36_mk_mul, model36_mk_mul]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [hexRot6_iterate_symm_iterate, ← add_assoc, add_sub_cancel]
  · simp only [add_comm]

private lemma model36A_eq_mk (s₁ s₂ : ℕ) :
    model36A s₁ s₂ = ⟨Multiplicative.ofAdd (hexU s₁ s₂), Multiplicative.ofAdd 2⟩ := by
  rw [← mul_pow_two_eq_model36A, ← inl_ofAdd_hexU_eq_model36U, ← inr_ofAdd_one_eq_model36B]
  ext
  · simp [sq]
  · simp only [sq, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul, ← ofAdd_add]
    rfl

private lemma model36A_sq_eq_mk (s₁ s₂ : ℕ) :
    model36A s₁ s₂ ^ 2 = ⟨Multiplicative.ofAdd (hexV s₁ s₂), Multiplicative.ofAdd 4⟩ := by
  rw [sq, model36A_eq_mk, model36_mk_mul, show (2 : ZMod 6).val = 2 from rfl]
  ext
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hexRot6_hexU,
      hexRot6_hexV, toAdd_ofAdd]
    abel
  · rfl

private lemma model36B_eq_mk (s₁ s₂ : ℕ) :
    model36B s₁ s₂ = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩ := by
  rw [← inr_ofAdd_one_eq_model36B]; ext <;> simp

private lemma model36B_pow_eq_mk (s₁ s₂ k : ℕ) :
    model36B s₁ s₂ ^ k = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd (k : ZMod 6)⟩ := by
  rw [← inr_ofAdd_one_eq_model36B, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]; rfl

private lemma model36AB_eq_mk (s₁ s₂ : ℕ) :
    model36A s₁ s₂ * model36B s₁ s₂ =
      ⟨Multiplicative.ofAdd (hexU s₁ s₂), Multiplicative.ofAdd 3⟩ := by
  rw [model36A_eq_mk, model36B_eq_mk, model36_mk_mul]
  ext
  · simp
  · simp only [toAdd_ofAdd]; decide

private lemma model36BA_eq_mk (s₁ s₂ : ℕ) :
    model36B s₁ s₂ * model36A s₁ s₂ =
      ⟨Multiplicative.ofAdd (hexV s₁ s₂), Multiplicative.ofAdd 3⟩ := by
  rw [model36B_eq_mk, model36A_eq_mk, model36_mk_mul, show (1 : ZMod 6).val = 1 from rfl]
  ext
  · simp
  · simp only [toAdd_ofAdd]; decide

private lemma model36B_conj_mk (s₁ s₂ : ℕ) (y : HexQuot s₁ s₂) (b : ZMod 6) :
    (model36B s₁ s₂)⁻¹ * ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ * model36B s₁ s₂ =
      ⟨Multiplicative.ofAdd ((hexRot6 s₁ s₂).symm y), Multiplicative.ofAdd b⟩ := by
  rw [model36B_eq_mk, model36_conj_mk, show (1 : ZMod 6).val = 1 from rfl, Function.iterate_one,
    sub_zero, Function.iterate_fixed (map_zero _), add_zero]

private lemma model36A_conj_mk (s₁ s₂ : ℕ) (y : HexQuot s₁ s₂) (b : ZMod 6) :
    (model36A s₁ s₂)⁻¹ * ⟨Multiplicative.ofAdd y, Multiplicative.ofAdd b⟩ * model36A s₁ s₂ =
      ⟨Multiplicative.ofAdd
          ((hexRot6 s₁ s₂).symm^[2] (y - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[b.val] (hexU s₁ s₂))),
        Multiplicative.ofAdd b⟩ := by
  rw [model36A_eq_mk, model36_conj_mk, show (2 : ZMod 6).val = 2 from rfl]

private lemma model36A_pow_right (s₁ s₂ k : ℕ) :
    Multiplicative.toAdd ((model36A s₁ s₂ ^ k).right) = (k : ZMod 6) * 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, SemidirectProduct.mul_right, toAdd_mul, ih, model36A_eq_mk]
    change (k : ZMod 6) * 2 + 2 = ((k + 1 : ℕ) : ZMod 6) * 2
    push_cast; ring

private lemma mk_ne_zero_of_hexNorm_lt_seven {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) {w : ℤ × ℤ}
    (hne : w ≠ 0) (hlt : hexNorm w < 7) :
    (QuotientAddGroup.mk w : HexQuot s₁ s₂) ≠ 0 := by
  rw [ne_eq, QuotientAddGroup.eq_zero_iff]
  exact not_mem_hexLattice_of_hexNorm_lt hne
    (lt_of_lt_of_le hlt (seven_le_hex_sum_of_two_lt_add h))

private lemma normalCore_zpowers_model36A_eq_bot_of_ne {s₁ s₂ : ℕ}
    (h01 : (QuotientAddGroup.mk (0, 1) : HexQuot s₁ s₂) ≠ 0)
    (h1m1 : (QuotientAddGroup.mk (1, -1) : HexQuot s₁ s₂) ≠ 0) :
    (Subgroup.zpowers (model36A s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model36B s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) (model36A_pow_three s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model36A_pow_three s₁ s₂) hx_conj
  have hconj_eq :
      (model36B s₁ s₂)⁻¹ * model36A s₁ s₂ ^ i * model36B s₁ s₂ = model36A s₁ s₂ ^ j := hj_eq.symm
  have hij_mod : (i : ZMod 6) * 2 = (j : ZMod 6) * 2 := by
    have hr := congrArg (fun g : Model36 s₁ s₂ ↦ Multiplicative.toAdd g.right) hconj_eq
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, toAdd_mul, toAdd_inv,
      model36A_pow_right] at hr
    calc (i : ZMod 6) * 2
        = -(Multiplicative.toAdd (model36B s₁ s₂).right) + (i : ZMod 6) * 2 +
            Multiplicative.toAdd (model36B s₁ s₂).right := by
          rw [add_comm _ ((i : ZMod 6) * 2), add_assoc, neg_add_cancel, add_zero]
      _ = (j : ZMod 6) * 2 := hr
  have hij : i = j := by
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd hij_mod (by decide)
  subst hij
  interval_cases i
  · rfl
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [pow_one, model36A_eq_mk, model36B_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm (hexU s₁ s₂) = hexU s₁ s₂ at hl
    rw [hexRot6_symm_hexU] at hl
    exact absurd (sub_eq_zero.mp (sub_eq_self.mp hl)) h01
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36A_sq_eq_mk, model36B_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm (hexV s₁ s₂) = hexV s₁ s₂ at hl
    rw [hexRot6_symm_hexV] at hl
    have hzero : (QuotientAddGroup.mk (1, -1) : HexQuot s₁ s₂) = 0 := by
      rw [show ((1 : ℤ), (-1 : ℤ)) = (1, 0) - (0, 1) by ext <;> simp, QuotientAddGroup.mk_sub]
      exact sub_eq_zero.mpr hl
    exact absurd hzero h1m1

private lemma normalCore_zpowers_model36AB_eq_bot_of_ne {s₁ s₂ : ℕ}
    (h01 : (QuotientAddGroup.mk (0, 1) : HexQuot s₁ s₂) ≠ 0) :
    (Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model36B s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model36A_mul_model36B_sq s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model36A_mul_model36B_sq s₁ s₂) hx_conj
  interval_cases i
  · rfl
  · interval_cases j
    · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hj_eq
      rw [pow_zero, pow_one, model36AB_eq_mk, model36B_conj_mk] at hr
      change (0 : ZMod 6) = 3 at hr
      exact absurd hr (by decide)
    · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hj_eq
      rw [pow_one, model36AB_eq_mk, model36B_conj_mk] at hl
      change hexU s₁ s₂ = (hexRot6 s₁ s₂).symm (hexU s₁ s₂) at hl
      rw [hexRot6_symm_hexU] at hl
      exact absurd (sub_eq_zero.mp (sub_eq_self.mp hl.symm)) h01

/-! ### Proposition 5.1: Orders and dihedral-type core-free subgroups of `{3,6}_{(s₁,s₂)}` -/

/-- The face-rotation generator `a` in `Model36 s₁ s₂` has order `3`. -/
theorem orderOf_model36A (s₁ s₂ : ℕ) : orderOf (model36A s₁ s₂) = 3 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model36A_pow_three s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  change Multiplicative.toAdd (model36A s₁ s₂ ^ k).right = 0 at hr
  rw [model36A_pow_right] at hr
  change (k : ZMod 6) * 2 = 0 at hr
  interval_cases k <;> exact absurd hr (by decide)

/-- The vertex-rotation generator `b` in `Model36 s₁ s₂` has order `6`. -/
theorem orderOf_model36B (s₁ s₂ : ℕ) : orderOf (model36B s₁ s₂) = 6 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model36B_pow_six s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  rw [model36B_pow_eq_mk] at hr
  change (k : ZMod 6) = 0 at hr
  interval_cases k <;> exact absurd hr (by decide)

/-- The edge-rotation generator `a * b` in `Model36 s₁ s₂` has order `2`. -/
theorem orderOf_model36AB (s₁ s₂ : ℕ) :
    orderOf (model36A s₁ s₂ * model36B s₁ s₂) = 2 := by
  refine orderOf_eq_of_pow_eq_one_of_lt (by decide) (model36A_mul_model36B_sq s₁ s₂)
    (fun k hpos hk h1 ↦ ?_)
  interval_cases k
  have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
  rw [pow_one, model36AB_eq_mk] at hr
  change (3 : ZMod 6) = 0 at hr
  exact absurd hr (by decide)

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a⟩` of `Model36 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model36A_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36A s₁ s₂)).normalCore = ⊥ :=
  normalCore_zpowers_model36A_eq_bot_of_ne
    (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))
    (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a⟩` of `Model36 s₁ s₂` has index
`2 * (s₁² + s₁ s₂ + s₂²)`. -/
theorem index_zpowers_model36A {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36A s₁ s₂)).index = 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model36A s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model36A, card_model36 hs] at hmul
  omega

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨b⟩` of `Model36 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model36B_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36B s₁ s₂)).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_conj_inter_trivial (model36A s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) (model36B_pow_six s₁ s₂) hx
  obtain ⟨j, hj, hj_eq⟩ :=
    exists_pow_lt_of_mem_zpowers (by decide) (model36B_pow_six s₁ s₂) hx_conj
  have hconj_eq :
      (model36A s₁ s₂)⁻¹ * model36B s₁ s₂ ^ i * model36A s₁ s₂ = model36B s₁ s₂ ^ j := hj_eq.symm
  have hij_mod : (i : ZMod 6) = (j : ZMod 6) := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hconj_eq
    rw [model36B_pow_eq_mk, model36B_pow_eq_mk, model36A_conj_mk] at hr
    exact hr
  have hij : i = j := by
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd hij_mod (by decide)
  subst hij
  interval_cases i
  · rfl
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36B_pow_eq_mk, model36A_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm^[2]
      (0 - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[1] (hexU s₁ s₂)) = 0 at hl
    rw [hexRot6_symm_sq_eq_zero_iff] at hl
    simp only [Function.iterate_one, zero_sub, hexRot6_hexU] at hl
    have hzero : (QuotientAddGroup.mk (-1, 1) : HexQuot s₁ s₂) = 0 := by
      rw [show ((-1 : ℤ), (1 : ℤ)) = -(1, 0) + (0, 1) by ext <;> simp, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36B_pow_eq_mk, model36A_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm^[2]
      (0 - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[2] (hexU s₁ s₂)) = 0 at hl
    rw [hexRot6_symm_sq_eq_zero_iff] at hl
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zero_sub,
      hexRot6_hexU, hexRot6_hexV] at hl
    have hzero : (QuotientAddGroup.mk (-2, 1) : HexQuot s₁ s₂) = 0 := by
      rw [show ((-2 : ℤ), (1 : ℤ)) = -(1, 0) + (-(1, 0) + (0, 1)) by ext <;> simp,
        QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36B_pow_eq_mk, model36A_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm^[2]
      (0 - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[3] (hexU s₁ s₂)) = 0 at hl
    rw [hexRot6_symm_sq_eq_zero_iff] at hl
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zero_sub,
      hexRot6_hexU, hexRot6_hexV, map_add, map_neg] at hl
    have hzero : (QuotientAddGroup.mk (-2, 0) : HexQuot s₁ s₂) = 0 := by
      rw [show ((-2 : ℤ), (0 : ℤ)) = -(1, 0) + -(1, 0) by ext <;> simp, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36B_pow_eq_mk, model36A_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm^[2]
      (0 - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[4] (hexU s₁ s₂)) = 0 at hl
    rw [hexRot6_symm_sq_eq_zero_iff] at hl
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zero_sub,
      hexRot6_hexU, hexRot6_hexV, map_add, map_neg] at hl
    have hzero : (QuotientAddGroup.mk (-1, -1) : HexQuot s₁ s₂) = 0 := by
      rw [show ((-1 : ℤ), (-1 : ℤ)) = -(1, 0) + -(0, 1) by ext <;> simp, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))
  · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hconj_eq
    rw [model36B_pow_eq_mk, model36A_conj_mk] at hl
    change (hexRot6 s₁ s₂).symm^[2]
      (0 - hexU s₁ s₂ + (hexRot6 s₁ s₂)^[5] (hexU s₁ s₂)) = 0 at hl
    rw [hexRot6_symm_sq_eq_zero_iff] at hl
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zero_sub,
      hexRot6_hexU, hexRot6_hexV, map_add, map_neg, neg_add_cancel_comm, neg_add_rev, neg_neg,
      ← add_assoc] at hl
    have hzero : (QuotientAddGroup.mk (0, -1) : HexQuot s₁ s₂) = 0 := by
      rw [show ((0 : ℤ), (-1 : ℤ)) = -(0, 1) by ext <;> simp, QuotientAddGroup.mk_neg]
      exact hl
    exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨b⟩` of `Model36 s₁ s₂` has index
`s₁² + s₁ s₂ + s₂²`. -/
theorem index_zpowers_model36B {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36B s₁ s₂)).index = s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model36B s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model36B, card_model36 hs] at hmul
  omega

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a b⟩` of `Model36 s₁ s₂` is core-free. -/
theorem normalCore_zpowers_model36AB_eq_bot {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂)).normalCore = ⊥ :=
  normalCore_zpowers_model36AB_eq_bot_of_ne
    (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))

/-- When `s₁ + s₂ > 2`, the cyclic subgroup `⟨a b⟩` of `Model36 s₁ s₂` has index
`3 * (s₁² + s₁ s₂ + s₂²)`. -/
theorem index_zpowers_model36AB {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    (Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂)).index =
      3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hmul := (Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂)).card_mul_index
  rw [Nat.card_zpowers, orderOf_model36AB, card_model36 hs] at hmul
  omega

/-! ### Proposition 5.2: Divisor-indexed core-free subgroups of `{3,6}_{(s₁,s₂)}` -/

/-- The order-`d` translation element `u^(s₁/d) v^(s₂/d)` in `Model36 s₁ s₂`. -/
@[expose] def model36DivElem (s₁ s₂ d : ℕ) : Model36 s₁ s₂ :=
  model36U s₁ s₂ ^ (s₁ / d) * model36V s₁ s₂ ^ (s₂ / d)

/-- The cyclic translation subgroup `⟨u^(s₁/d) v^(s₂/d)⟩` of `Model36 s₁ s₂`. -/
@[expose] def subgroup36Div (s₁ s₂ d : ℕ) : Subgroup (Model36 s₁ s₂) :=
  Subgroup.zpowers (model36DivElem s₁ s₂ d)

/-- The dihedral-type subgroup `⟨b³, u^(s₁/d) v^(s₂/d)⟩` of `Model36 s₁ s₂`. -/
@[expose] def subgroup36Semidirect (s₁ s₂ d : ℕ) : Subgroup (Model36 s₁ s₂) :=
  Subgroup.closure ({model36B s₁ s₂ ^ 3, model36DivElem s₁ s₂ d} : Set (Model36 s₁ s₂))

private lemma model36DivElem_eq_inl (s₁ s₂ d : ℕ) :
    model36DivElem s₁ s₂ d =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((↑(s₁ / d) : ℤ), (↑(s₂ / d) : ℤ)) : HexQuot s₁ s₂)) := by
  rw [model36DivElem, ← inl_ofAdd_hexU_eq_model36U, ← inl_ofAdd_hexV_eq_model36V,
    ← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inl.map_pow, ← map_mul,
    ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
  congr 2
  rw [← mk_pair_one_zero_eq_hexU, ← mk_pair_zero_one_eq_hexV, ← QuotientAddGroup.mk_nsmul,
    ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
  congr 1; ext <;> simp

private lemma model36DivElem_pow_eq_inl (s₁ s₂ d k : ℕ) :
    model36DivElem s₁ s₂ d ^ k =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((k : ℤ) * ↑(s₁ / d), (k : ℤ) * ↑(s₂ / d)) : HexQuot s₁ s₂)) := by
  rw [model36DivElem_eq_inl, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul,
    ← QuotientAddGroup.mk_nsmul]
  congr 3

private lemma model36DivElem_conj_model36A (s₁ s₂ d : ℕ) :
    (model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (QuotientAddGroup.mk ((↑(s₂ / d) : ℤ), -(↑(s₁ / d) : ℤ) - (↑(s₂ / d) : ℤ)) :
            HexQuot s₁ s₂)) := by
  rw [model36DivElem_eq_inl]
  change (model36A s₁ s₂)⁻¹ *
    ⟨Multiplicative.ofAdd (QuotientAddGroup.mk ((↑(s₁ / d) : ℤ), (↑(s₂ / d) : ℤ))),
      Multiplicative.ofAdd 0⟩ *
    model36A s₁ s₂ = _
  rw [model36A_conj_mk, show (0 : ZMod 6).val = 0 from rfl]
  ext
  · simp only [Function.iterate_zero_apply, sub_add_cancel, Function.iterate_succ_apply',
      hexRot6_symm_mk, toAdd_ofAdd]
    apply congrArg QuotientAddGroup.mk; ext <;> ring
  · rfl

private lemma model36DivElem_conj_model36B_sq (s₁ s₂ d : ℕ) :
    (model36B s₁ s₂ ^ 2)⁻¹ * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 2) =
      (model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂ := by
  have hcomm : model36U s₁ s₂ * model36DivElem s₁ s₂ d =
      model36DivElem s₁ s₂ d * model36U s₁ s₂ := by
    rw [model36DivElem_eq_inl, ← inl_ofAdd_hexU_eq_model36U, ← SemidirectProduct.inl.map_mul,
      ← SemidirectProduct.inl.map_mul, ← ofAdd_add, ← ofAdd_add, add_comm]
  calc (model36B s₁ s₂ ^ 2)⁻¹ * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 2)
      = (model36B s₁ s₂ ^ 2)⁻¹ * ((model36U s₁ s₂)⁻¹ * (model36U s₁ s₂ *
          model36DivElem s₁ s₂ d)) * (model36B s₁ s₂ ^ 2) := by rw [inv_mul_cancel_left]
    _ = (model36B s₁ s₂ ^ 2)⁻¹ * ((model36U s₁ s₂)⁻¹ * (model36DivElem s₁ s₂ d *
          model36U s₁ s₂)) * (model36B s₁ s₂ ^ 2) := by rw [hcomm]
    _ = (model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂ := by
        rw [← mul_pow_two_eq_model36A]; group

private lemma model36B_pow_three_eq_mk (s₁ s₂ : ℕ) :
    model36B s₁ s₂ ^ 3 = ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 3⟩ := by
  rw [model36B_pow_eq_mk]; rfl

private lemma model36B_pow_three_inv (s₁ s₂ : ℕ) :
    (model36B s₁ s₂ ^ 3)⁻¹ = model36B s₁ s₂ ^ 3 := by
  have h6 : (model36B s₁ s₂ ^ 3) * (model36B s₁ s₂ ^ 3) = 1 := by
    rw [← pow_add, model36B_pow_six]
  exact inv_eq_of_mul_eq_one_right h6

private lemma model36U_comm_model36V (s₁ s₂ : ℕ) :
    Commute (model36U s₁ s₂) (model36V s₁ s₂) := by
  rw [Commute, SemiconjBy, ← inl_ofAdd_hexU_eq_model36U, ← inl_ofAdd_hexV_eq_model36V,
    ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul]
  congr 1

private lemma model36DivElem_conj_model36B_pow_three (s₁ s₂ d : ℕ) :
    (model36B s₁ s₂ ^ 3)⁻¹ * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 3) =
      (model36DivElem s₁ s₂ d)⁻¹ := by
  have hb3 : model36B s₁ s₂ ^ 3 = model36B s₁ s₂ * model36B s₁ s₂ * model36B s₁ s₂ := by
    rw [pow_succ, pow_succ, pow_one]
  have hb3_v : (model36B s₁ s₂ ^ 3)⁻¹ * model36V s₁ s₂ * (model36B s₁ s₂ ^ 3) =
      (model36V s₁ s₂)⁻¹ := by
    calc (model36B s₁ s₂ ^ 3)⁻¹ * model36V s₁ s₂ * (model36B s₁ s₂ ^ 3)
        = (model36B s₁ s₂)⁻¹ * ((model36B s₁ s₂)⁻¹ *
            ((model36B s₁ s₂)⁻¹ * model36V s₁ s₂ * model36B s₁ s₂) * model36B s₁ s₂) *
            model36B s₁ s₂ := by rw [hb3]; group
      _ = (model36B s₁ s₂)⁻¹ * ((model36B s₁ s₂)⁻¹ * model36U s₁ s₂ * model36B s₁ s₂) *
            model36B s₁ s₂ := by rw [model36V_conj_model36B]
      _ = (model36B s₁ s₂)⁻¹ * ((model36U s₁ s₂)⁻¹ * model36V s₁ s₂)⁻¹ *
            model36B s₁ s₂ := by rw [model36U_conj_model36B]
      _ = (((model36B s₁ s₂)⁻¹ * model36U s₁ s₂ * model36B s₁ s₂)⁻¹ *
            ((model36B s₁ s₂)⁻¹ * model36V s₁ s₂ * model36B s₁ s₂))⁻¹ := by group
      _ = (((model36U s₁ s₂)⁻¹ * model36V s₁ s₂)⁻¹⁻¹ * model36U s₁ s₂)⁻¹ := by
          rw [model36U_conj_model36B, model36V_conj_model36B]
      _ = ((model36U s₁ s₂)⁻¹ * (model36U s₁ s₂ * model36V s₁ s₂))⁻¹ := by
          rw [inv_inv, mul_assoc, (model36U_comm_model36V s₁ s₂).eq]
      _ = (model36V s₁ s₂)⁻¹ := by rw [inv_mul_cancel_left]
  have hb3_u : (model36B s₁ s₂ ^ 3)⁻¹ * model36U s₁ s₂ * (model36B s₁ s₂ ^ 3) =
      (model36U s₁ s₂)⁻¹ := by
    calc (model36B s₁ s₂ ^ 3)⁻¹ * model36U s₁ s₂ * (model36B s₁ s₂ ^ 3)
        = (model36B s₁ s₂)⁻¹ * ((model36B s₁ s₂ ^ 3)⁻¹ * model36V s₁ s₂ *
            (model36B s₁ s₂ ^ 3)) * model36B s₁ s₂ := by
          rw [← model36V_conj_model36B]; group
      _ = ((model36B s₁ s₂)⁻¹ * model36V s₁ s₂ * model36B s₁ s₂)⁻¹ := by
          rw [hb3_v]; group
      _ = (model36U s₁ s₂)⁻¹ := by rw [model36V_conj_model36B]
  calc (model36B s₁ s₂ ^ 3)⁻¹ * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 3)
      = ((model36B s₁ s₂ ^ 3)⁻¹ * model36U s₁ s₂ * (model36B s₁ s₂ ^ 3)) ^ (s₁ / d) *
          ((model36B s₁ s₂ ^ 3)⁻¹ * model36V s₁ s₂ * (model36B s₁ s₂ ^ 3)) ^ (s₂ / d) := by
        rw [model36DivElem, ← conj_pow_inv_left, ← conj_pow_inv_left]; group
    _ = (model36U s₁ s₂)⁻¹ ^ (s₁ / d) * (model36V s₁ s₂)⁻¹ ^ (s₂ / d) := by
        rw [hb3_u, hb3_v]
    _ = (model36DivElem s₁ s₂ d)⁻¹ := by
        rw [model36DivElem, mul_inv_rev, inv_pow, inv_pow]
        exact ((model36U_comm_model36V s₁ s₂).pow_pow (s₁ / d) (s₂ / d)).inv_inv.eq

private lemma model36B_pow_three_mul_divElem_pow (s₁ s₂ d k : ℕ) :
    (model36B s₁ s₂ ^ 3) * model36DivElem s₁ s₂ d ^ k =
      (model36DivElem s₁ s₂ d)⁻¹ ^ k * (model36B s₁ s₂ ^ 3) := by
  have h1 : (model36B s₁ s₂ ^ 3) * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 3)⁻¹ =
      (model36DivElem s₁ s₂ d)⁻¹ := by
    rw [model36B_pow_three_inv]
    exact model36DivElem_conj_model36B_pow_three s₁ s₂ d
  calc (model36B s₁ s₂ ^ 3) * model36DivElem s₁ s₂ d ^ k
      = ((model36B s₁ s₂ ^ 3) * model36DivElem s₁ s₂ d * (model36B s₁ s₂ ^ 3)⁻¹) ^ k *
          (model36B s₁ s₂ ^ 3) := by rw [conj_pow, mul_assoc, inv_mul_cancel, mul_one]
    _ = (model36DivElem s₁ s₂ d)⁻¹ ^ k * (model36B s₁ s₂ ^ 3) := by rw [h1]

private lemma eq_zero_of_divElem_conj_eq_pow {s₁ s₂ d i j : ℕ} (hs : s₁ ≠ 0 ∨ s₂ ≠ 0)
    (hd : d ∣ Nat.gcd s₁ s₂) (hi : i < d) (hj : j < d)
    (hEq : ((model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂) ^ i =
      model36DivElem s₁ s₂ d ^ j) : i = 0 := by
  rw [model36DivElem_conj_model36A, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul,
    ← QuotientAddGroup.mk_nsmul, model36DivElem_pow_eq_inl] at hEq
  have hq_eq :
      (QuotientAddGroup.mk ((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) : HexQuot s₁ s₂) =
        QuotientAddGroup.mk ((i : ℤ) * ↑(s₂ / d), (i : ℤ) * (-(↑(s₁ / d) : ℤ) - ↑(s₂ / d))) := by
    have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hEq.symm
    change (QuotientAddGroup.mk ((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) : HexQuot s₁ s₂) =
      i • QuotientAddGroup.mk ((↑(s₂ / d) : ℤ), -(↑(s₁ / d) : ℤ) - (↑(s₂ / d) : ℤ)) at hl
    rw [← QuotientAddGroup.mk_nsmul] at hl
    exact hl
  rw [QuotientAddGroup.eq] at hq_eq
  have hpair :
      ((j : ℤ) * ↑(s₁ / d) - (i : ℤ) * ↑(s₂ / d),
        (j : ℤ) * ↑(s₂ / d) + (i : ℤ) * (↑(s₁ / d) + ↑(s₂ / d))) =
        -(-((j : ℤ) * ↑(s₁ / d), (j : ℤ) * ↑(s₂ / d)) +
          ((i : ℤ) * ↑(s₂ / d), (i : ℤ) * (-(↑(s₁ / d) : ℤ) - ↑(s₂ / d)))) := by
    ext <;> simp <;> ring
  have hmem :
      ((j : ℤ) * ↑(s₁ / d) - (i : ℤ) * ↑(s₂ / d),
        (j : ℤ) * ↑(s₂ / d) + (i : ℤ) * (↑(s₁ / d) + ↑(s₂ / d))) ∈ hexLattice s₁ s₂ := by
    rw [hpair]; exact (hexLattice s₁ s₂).neg_mem hq_eq
  obtain ⟨_, hi0⟩ := eq_zero_of_div_combination_mem_hexLattice hs hd
    (Int.natCast_nonneg j) (Int.ofNat_lt.mpr hj) (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi) hmem
  exact Int.ofNat_eq_zero.mp hi0

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `model36DivElem s₁ s₂ d` has order `d`. -/
theorem orderOf_model36DivElem {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    orderOf (model36DivElem s₁ s₂ d) = d := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  rw [model36DivElem_eq_inl, orderOf_injective _ SemidirectProduct.inl_injective,
    orderOf_ofAdd_eq_addOrderOf, addOrderOf_div_mk_hexQuot hs hd]

private lemma divElem_order_and_pow_eq_one {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) :
    (s₁ ≠ 0 ∨ s₂ ≠ 0) ∧ 0 < d ∧ orderOf (model36DivElem s₁ s₂ d) = d ∧
      model36DivElem s₁ s₂ d ^ d = 1 := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hord := orderOf_model36DivElem h hd
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hpow_d : model36DivElem s₁ s₂ d ^ d = 1 := by
    nth_rw 2 [← hord]; exact pow_orderOf_eq_one (model36DivElem s₁ s₂ d)
  exact ⟨hs, hd_pos, hord, hpow_d⟩

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup36Div s₁ s₂ d` is core-free. -/
theorem normalCore_subgroup36Div_eq_bot {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup36Div s₁ s₂ d).normalCore = ⊥ := by
  obtain ⟨hs, hd_pos, _, hpow_d⟩ := divElem_order_and_pow_eq_one h hd
  refine normalCore_eq_bot_of_conj_inter_trivial (model36A s₁ s₂) (fun x hx hx_conj ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers hd_pos hpow_d hx
  obtain ⟨j, hj, hj_eq⟩ := exists_pow_lt_of_mem_zpowers hd_pos hpow_d hx_conj
  rw [conj_pow_inv_left] at hj_eq
  have hi_nat := eq_zero_of_divElem_conj_eq_pow hs hd hi hj hj_eq.symm
  rw [hi_nat, pow_zero]

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup36Div s₁ s₂ d` has index
`6 * (s₁² + s₁ s₂ + s₂²) / d`. -/
theorem index_subgroup36Div {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup36Div s₁ s₂ d).index = 6 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hord := orderOf_model36DivElem h hd
  have hd_pos : 0 < d := pos_of_dvd_gcd_of_two_lt_add h hd
  have hmul := (subgroup36Div s₁ s₂ d).card_mul_index
  rw [subgroup36Div, Nat.card_zpowers, hord, card_model36 hs] at hmul
  exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul

private lemma exists_normal_form_subgroup36Semidirect {s₁ s₂ d : ℕ} (hd_pos : 0 < d)
    (hpow_d : model36DivElem s₁ s₂ d ^ d = 1) {x : Model36 s₁ s₂}
    (hx : x ∈ subgroup36Semidirect s₁ s₂ d) :
    ∃ i l : ℕ, i < d ∧ l < 2 ∧ x = model36DivElem s₁ s₂ d ^ i * (model36B s₁ s₂ ^ 3) ^ l := by
  set w := model36DivElem s₁ s₂ d
  set b3 := model36B s₁ s₂ ^ 3
  have hb3_sq : b3 ^ 2 = 1 := by dsimp only [b3]; rw [← pow_mul, model36B_pow_six]
  have hw_mod (k : ℕ) : w ^ k = w ^ (k % d) := by
    calc w ^ k = w ^ (d * (k / d) + k % d) := by rw [Nat.div_add_mod]
      _ = (w ^ d) ^ (k / d) * w ^ (k % d) := by rw [pow_add, pow_mul]
      _ = w ^ (k % d) := by rw [hpow_d, one_pow, one_mul]
  have hb3_mod (k : ℕ) : b3 ^ k = b3 ^ (k % 2) := by
    calc b3 ^ k = b3 ^ (2 * (k / 2) + k % 2) := by rw [Nat.div_add_mod]
      _ = (b3 ^ 2) ^ (k / 2) * b3 ^ (k % 2) := by rw [pow_add, pow_mul]
      _ = b3 ^ (k % 2) := by rw [hb3_sq, one_pow, one_mul]
  have hw_inv_pow {k : ℕ} (hk : k ≤ d) : w⁻¹ ^ k = w ^ (d - k) := by
    calc w⁻¹ ^ k = w⁻¹ ^ k * (w ^ d) := by rw [hpow_d, mul_one]
      _ = w⁻¹ ^ k * (w ^ k * w ^ (d - k)) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ = (w⁻¹ ^ k * w ^ k) * w ^ (d - k) := by rw [mul_assoc]
      _ = w ^ (d - k) := by rw [inv_pow w k, inv_mul_cancel, one_mul]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with hzb | hzw
    · refine ⟨0, 1, hd_pos, by decide, ?_⟩; simp [hzb, b3]
    · rw [Set.mem_singleton_iff.mp hzw]
      exact ⟨1 % d, 0, Nat.mod_lt 1 hd_pos, by decide,
        by rw [← hw_mod 1, pow_one, pow_zero, mul_one]⟩
  | one => exact ⟨0, 0, hd_pos, by decide, by simp⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨i₁, l₁, hi₁, hl₁, rfl⟩ := ihu
    obtain ⟨i₂, l₂, hi₂, hl₂, rfl⟩ := ihv
    interval_cases l₁
    · refine ⟨(i₁ + i₂) % d, l₂, Nat.mod_lt _ hd_pos, hl₂, ?_⟩
      rw [← hw_mod, pow_zero, mul_one, ← mul_assoc, ← pow_add]
    · refine ⟨(i₁ + (d - i₂)) % d, (1 + l₂) % 2, Nat.mod_lt _ hd_pos, Nat.mod_lt _ (by decide), ?_⟩
      calc (w ^ i₁ * b3 ^ 1) * (w ^ i₂ * b3 ^ l₂)
          = w ^ i₁ * (b3 * w ^ i₂) * b3 ^ l₂ := by simp only [pow_one, mul_assoc]
        _ = w ^ i₁ * (w⁻¹ ^ i₂ * b3) * b3 ^ l₂ := by rw [model36B_pow_three_mul_divElem_pow]
        _ = (w ^ i₁ * w ^ (d - i₂)) * (b3 ^ 1 * b3 ^ l₂) := by
            rw [hw_inv_pow (le_of_lt hi₂), pow_one]; simp only [mul_assoc]
        _ = w ^ ((i₁ + (d - i₂)) % d) * b3 ^ ((1 + l₂) % 2) := by
            rw [← pow_add, ← pow_add, hw_mod, hb3_mod]
  | inv u _ ihu =>
    obtain ⟨i, l, hi, hl, rfl⟩ := ihu
    interval_cases l
    · refine ⟨(d - i) % d, 0, Nat.mod_lt _ hd_pos, by decide, ?_⟩
      rw [pow_zero, mul_one, mul_one, ← inv_pow w i]
      exact (hw_inv_pow (le_of_lt hi)).trans (hw_mod _)
    · refine ⟨i, 1, hi, by decide, ?_⟩
      have h1 : b3 * w ^ i = w⁻¹ ^ i * b3 := model36B_pow_three_mul_divElem_pow s₁ s₂ d i
      rw [pow_one, mul_inv_rev, model36B_pow_three_inv s₁ s₂, ← inv_pow w i]
      calc b3 * w⁻¹ ^ i
          = b3 * (w⁻¹ ^ i * b3) * b3 := by
              rw [mul_assoc, mul_assoc (w⁻¹ ^ i), ← sq, hb3_sq, mul_one]
        _ = b3 * (b3 * w ^ i) * b3 := by rw [← h1]
        _ = w ^ i * b3 := by rw [← mul_assoc b3 b3, ← sq, hb3_sq, one_mul]

private lemma normal_form_subgroup36Semidirect_inj {s₁ s₂ d : ℕ}
    (hord : orderOf (model36DivElem s₁ s₂ d) = d)
    {i₁ l₁ i₂ l₂ : ℕ} (hi₁ : i₁ < d) (hl₁ : l₁ < 2) (hi₂ : i₂ < d) (hl₂ : l₂ < 2)
    (hEq : model36DivElem s₁ s₂ d ^ i₁ * (model36B s₁ s₂ ^ 3) ^ l₁ =
      model36DivElem s₁ s₂ d ^ i₂ * (model36B s₁ s₂ ^ 3) ^ l₂) :
    i₁ = i₂ ∧ l₁ = l₂ := by
  have hl_eq : l₁ = l₂ := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
    interval_cases l₁ <;> interval_cases l₂
    · rfl
    · rw [pow_zero, pow_one, model36DivElem_pow_eq_inl, model36DivElem_pow_eq_inl,
        model36B_pow_three_eq_mk] at hr
      change (0 : ZMod 6) = 0 + 3 at hr; exact absurd hr (by decide)
    · rw [pow_zero, pow_one, model36DivElem_pow_eq_inl, model36DivElem_pow_eq_inl,
        model36B_pow_three_eq_mk] at hr
      change (0 + 3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
    · rfl
  subst hl_eq
  have hw_eq : model36DivElem s₁ s₂ d ^ i₁ = model36DivElem s₁ s₂ d ^ i₂ :=
    mul_right_cancel hEq
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hpow1 : model36DivElem s₁ s₂ d ^ (i₂ - i₁) = 1 := by
      have hmul : model36DivElem s₁ s₂ d ^ i₁ * model36DivElem s₁ s₂ d ^ (i₂ - i₁) =
          model36DivElem s₁ s₂ d ^ i₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hw_eq]
      exact mul_left_cancel hmul
    have hdvd : d ∣ i₂ - i₁ := by rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · rfl
  · have hpow1 : model36DivElem s₁ s₂ d ^ (i₁ - i₂) = 1 := by
      have hmul : model36DivElem s₁ s₂ d ^ i₂ * model36DivElem s₁ s₂ d ^ (i₁ - i₂) =
          model36DivElem s₁ s₂ d ^ i₂ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hw_eq]
      exact mul_left_cancel hmul
    have hdvd : d ∣ i₁ - i₂ := by rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup36Semidirect s₁ s₂ d` has index
`3 * (s₁² + s₁ s₂ + s₂²) / d`. -/
theorem index_subgroup36Semidirect {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂) (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup36Semidirect s₁ s₂ d).index = 3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d := by
  obtain ⟨hs, hd_pos, hord, hpow_d⟩ := divElem_order_and_pow_eq_one h hd
  let f : Fin d × Fin 2 → subgroup36Semidirect s₁ s₂ d := fun p ↦
    ⟨model36DivElem s₁ s₂ d ^ p.1.1 * (model36B s₁ s₂ ^ 3) ^ p.2.1,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨hi, hl⟩ := normal_form_subgroup36Semidirect_inj hord p.1.2 p.2.2 q.1.2 q.2.2
        (congrArg Subtype.val hpq)
      exact Prod.ext (Fin.ext hi) (Fin.ext hl)
    · obtain ⟨i, l, hi, hl, rfl⟩ := exists_normal_form_subgroup36Semidirect hd_pos hpow_d hx
      exact ⟨(⟨i, hi⟩, ⟨l, hl⟩), rfl⟩
  have hcard_H : Nat.card (subgroup36Semidirect s₁ s₂ d) = 2 * d := by
    rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_prod, Nat.card_fin,
      Nat.card_fin, mul_comm]
  have hmul := (subgroup36Semidirect s₁ s₂ d).card_mul_index
  rw [hcard_H, card_model36 hs] at hmul
  have hmul' : d * (subgroup36Semidirect s₁ s₂ d).index = 3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
    calc 2 * (d * (subgroup36Semidirect s₁ s₂ d).index)
        = 2 * d * (subgroup36Semidirect s₁ s₂ d).index := by ring
      _ = 6 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := hmul
      _ = 2 * (3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by ring
  exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hmul'

private lemma mem_zpowers_b3_of_mem_semidirect_inter_conj_b2 {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) {x : Model36 s₁ s₂} (hx : x ∈ subgroup36Semidirect s₁ s₂ d)
    (hx_conj : (model36B s₁ s₂ ^ 2)⁻¹ * x * (model36B s₁ s₂ ^ 2) ∈
      subgroup36Semidirect s₁ s₂ d) :
    x ∈ Subgroup.zpowers (model36B s₁ s₂ ^ 3) := by
  obtain ⟨hs, hd_pos, _, hpow_d⟩ := divElem_order_and_pow_eq_one h hd
  obtain ⟨i, l, hi, hl, rfl⟩ := exists_normal_form_subgroup36Semidirect hd_pos hpow_d hx
  obtain ⟨j, q, hj, hq, hj_eq⟩ := exists_normal_form_subgroup36Semidirect hd_pos hpow_d hx_conj
  have hb2_comm :
      (model36B s₁ s₂ ^ 2)⁻¹ * (model36B s₁ s₂ ^ 3) ^ l * (model36B s₁ s₂ ^ 2) =
        (model36B s₁ s₂ ^ 3) ^ l := by
    calc (model36B s₁ s₂ ^ 2)⁻¹ * (model36B s₁ s₂ ^ 3) ^ l * (model36B s₁ s₂ ^ 2)
        = (model36B s₁ s₂ ^ 2)⁻¹ * (model36B s₁ s₂ ^ (3 * l) * model36B s₁ s₂ ^ 2) := by
          rw [← pow_mul, mul_assoc]
      _ = (model36B s₁ s₂ ^ 2)⁻¹ * (model36B s₁ s₂ ^ 2 * model36B s₁ s₂ ^ (3 * l)) := by
          rw [← pow_add, ← pow_add, add_comm (3 * l) 2]
      _ = (model36B s₁ s₂ ^ 3) ^ l := by rw [inv_mul_cancel_left, pow_mul]
  have hconj_decomp :
      (model36B s₁ s₂ ^ 2)⁻¹ * (model36DivElem s₁ s₂ d ^ i * (model36B s₁ s₂ ^ 3) ^ l) *
          (model36B s₁ s₂ ^ 2) =
        ((model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂) ^ i *
          (model36B s₁ s₂ ^ 3) ^ l := by
    calc (model36B s₁ s₂ ^ 2)⁻¹ * (model36DivElem s₁ s₂ d ^ i * (model36B s₁ s₂ ^ 3) ^ l) *
            (model36B s₁ s₂ ^ 2)
        = ((model36B s₁ s₂ ^ 2)⁻¹ * model36DivElem s₁ s₂ d ^ i * (model36B s₁ s₂ ^ 2)) *
            ((model36B s₁ s₂ ^ 2)⁻¹ * (model36B s₁ s₂ ^ 3) ^ l * (model36B s₁ s₂ ^ 2)) := by
            simp only [mul_assoc, mul_inv_cancel_left]
      _ = ((model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂) ^ i *
            (model36B s₁ s₂ ^ 3) ^ l := by
            rw [conj_pow_inv_left, model36DivElem_conj_model36B_sq, hb2_comm]
  rw [hconj_decomp] at hj_eq
  have hlq : l = q := by
    have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hj_eq
    rw [model36DivElem_conj_model36A, ← SemidirectProduct.inl.map_pow,
      model36DivElem_pow_eq_inl] at hr
    interval_cases l <;> interval_cases q
    · rfl
    · rw [pow_zero, pow_one, model36B_pow_three_eq_mk] at hr
      change (0 : ZMod 6) = 0 + 3 at hr; exact absurd hr (by decide)
    · rw [pow_zero, pow_one, model36B_pow_three_eq_mk] at hr
      change (0 + 3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
    · rfl
  subst hlq
  have hw_eq :
      ((model36A s₁ s₂)⁻¹ * model36DivElem s₁ s₂ d * model36A s₁ s₂) ^ i =
        model36DivElem s₁ s₂ d ^ j := mul_right_cancel hj_eq
  have hi_nat := eq_zero_of_divElem_conj_eq_pow hs hd hi hj hw_eq
  rw [hi_nat, pow_zero, one_mul]
  exact Subgroup.npow_mem_zpowers (model36B s₁ s₂ ^ 3) l

/-- For `s₁ + s₂ > 2` and `d ∣ gcd(s₁, s₂)`, `subgroup36Semidirect s₁ s₂ d` is core-free. -/
theorem normalCore_subgroup36Semidirect_eq_bot {s₁ s₂ d : ℕ} (h : 2 < s₁ + s₂)
    (hd : d ∣ Nat.gcd s₁ s₂) :
    (subgroup36Semidirect s₁ s₂ d).normalCore = ⊥ := by
  refine normalCore_eq_bot_of_four_conj_inter_trivial
    (model36B s₁ s₂ ^ 2) (model36A s₁ s₂)⁻¹ ((model36A s₁ s₂)⁻¹ * model36B s₁ s₂ ^ 2)
    (fun x hx hx_b2 hx_a hx_ab2 ↦ ?_)
  have hx_b3 : x ∈ Subgroup.zpowers (model36B s₁ s₂ ^ 3) :=
    mem_zpowers_b3_of_mem_semidirect_inter_conj_b2 h hd hx hx_b2
  have hab2_eq :
      (model36B s₁ s₂ ^ 2)⁻¹ * (((model36A s₁ s₂)⁻¹)⁻¹ * x * (model36A s₁ s₂)⁻¹) *
          (model36B s₁ s₂ ^ 2) =
        ((model36A s₁ s₂)⁻¹ * model36B s₁ s₂ ^ 2)⁻¹ * x *
          ((model36A s₁ s₂)⁻¹ * model36B s₁ s₂ ^ 2) := by group
  have hy_b3 : ((model36A s₁ s₂)⁻¹)⁻¹ * x * (model36A s₁ s₂)⁻¹ ∈
      Subgroup.zpowers (model36B s₁ s₂ ^ 3) :=
    mem_zpowers_b3_of_mem_semidirect_inter_conj_b2 h hd hx_a (hab2_eq ▸ hx_ab2)
  have hb3_sq : (model36B s₁ s₂ ^ 3) ^ 2 = 1 := by rw [← pow_mul, model36B_pow_six]
  obtain ⟨l, hl, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) hb3_sq hx_b3
  obtain ⟨r, hr, hr_eq⟩ := exists_pow_lt_of_mem_zpowers (by decide) hb3_sq hy_b3
  rw [inv_inv] at hr_eq
  interval_cases l
  · rfl
  · interval_cases r
    · rw [pow_zero, pow_one] at hr_eq
      have hb3_one : model36B s₁ s₂ ^ 3 = 1 := by
        calc model36B s₁ s₂ ^ 3
            = (model36A s₁ s₂)⁻¹ * (model36A s₁ s₂ * model36B s₁ s₂ ^ 3 * (model36A s₁ s₂)⁻¹) *
                model36A s₁ s₂ := by group
          _ = (model36A s₁ s₂)⁻¹ * 1 * model36A s₁ s₂ := by rw [← hr_eq]
          _ = 1 := by group
      have hr' := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hb3_one
      rw [model36B_pow_three_eq_mk] at hr'
      change (3 : ZMod 6) = 0 at hr'; exact absurd hr' (by decide)
    · rw [pow_one] at hr_eq
      have hcomm_ab3 : model36A s₁ s₂ * model36B s₁ s₂ ^ 3 = model36B s₁ s₂ ^ 3 * model36A s₁ s₂ :=
        mul_inv_eq_iff_eq_mul.mp hr_eq.symm
      have hl' := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hcomm_ab3
      rw [model36A_eq_mk, model36B_pow_three_eq_mk, model36_mk_mul, model36_mk_mul,
        show (2 : ZMod 6).val = 2 from rfl, show (3 : ZMod 6).val = 3 from rfl] at hl'
      change hexU s₁ s₂ + (hexRot6 s₁ s₂)^[2] 0 = 0 + (hexRot6 s₁ s₂)^[3] (hexU s₁ s₂) at hl'
      rw [Function.iterate_fixed (map_zero _), add_zero, zero_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_one, hexRot6_hexU, hexRot6_hexV, map_add,
        map_neg, hexRot6_hexU, hexRot6_hexV] at hl'
      have hu_neg : hexU s₁ s₂ = -hexU s₁ s₂ := by
        calc hexU s₁ s₂ = -hexV s₁ s₂ + (-hexU s₁ s₂ + hexV s₁ s₂) := hl'
          _ = -hexU s₁ s₂ := by abel
      have hzero : (QuotientAddGroup.mk (2, 0) : HexQuot s₁ s₂) = 0 := by
        rw [show ((2 : ℤ), (0 : ℤ)) = (1, 0) + (1, 0) by ext <;> simp, QuotientAddGroup.mk_add]
        change hexU s₁ s₂ + hexU s₁ s₂ = 0
        nth_rw 1 [hu_neg]
        rw [neg_add_cancel]
      exact absurd hzero (mk_ne_zero_of_hexNorm_lt_seven h (by decide) (by decide))

/-! ### Proposition 5.3: Two-orbit rigidity (`\label{36m2}`) -/

private lemma model36AB_conj_inv_mem_model36T (s₁ s₂ : ℕ) :
    ∀ t ∈ model36T s₁ s₂,
      (model36A s₁ s₂ * model36B s₁ s₂)⁻¹ * t * (model36A s₁ s₂ * model36B s₁ s₂) = t⁻¹ := by
  set w := model36A s₁ s₂ * model36B s₁ s₂
  have hwU : w⁻¹ * model36U s₁ s₂ * w = (model36U s₁ s₂)⁻¹ := by
    calc w⁻¹ * model36U s₁ s₂ * w
        = (model36B s₁ s₂)⁻¹ * ((model36A s₁ s₂)⁻¹ * model36U s₁ s₂ * model36A s₁ s₂) *
            model36B s₁ s₂ := by dsimp only [w]; group
      _ = (model36B s₁ s₂)⁻¹ * (model36V s₁ s₂)⁻¹ * model36B s₁ s₂ := by
          rw [model36U_conj_model36A]
      _ = ((model36B s₁ s₂)⁻¹ * model36V s₁ s₂ * model36B s₁ s₂)⁻¹ := by group
      _ = (model36U s₁ s₂)⁻¹ := by rw [model36V_conj_model36B]
  have hwV : w⁻¹ * model36V s₁ s₂ * w = (model36V s₁ s₂)⁻¹ := by
    calc w⁻¹ * model36V s₁ s₂ * w
        = (model36B s₁ s₂)⁻¹ * ((model36A s₁ s₂)⁻¹ * model36V s₁ s₂ * model36A s₁ s₂) *
            model36B s₁ s₂ := by dsimp only [w]; group
      _ = (model36B s₁ s₂)⁻¹ * ((model36U s₁ s₂)⁻¹ * model36V s₁ s₂)⁻¹ * model36B s₁ s₂ := by
          rw [model36V_conj_model36A]
      _ = (((model36B s₁ s₂)⁻¹ * model36U s₁ s₂ * model36B s₁ s₂)⁻¹ *
            ((model36B s₁ s₂)⁻¹ * model36V s₁ s₂ * model36B s₁ s₂))⁻¹ := by group
      _ = (((model36U s₁ s₂)⁻¹ * model36V s₁ s₂)⁻¹⁻¹ * model36U s₁ s₂)⁻¹ := by
          rw [model36U_conj_model36B, model36V_conj_model36B]
      _ = ((model36U s₁ s₂)⁻¹ * (model36U s₁ s₂ * model36V s₁ s₂))⁻¹ := by
          rw [inv_inv, mul_assoc, (model36U_comm_model36V s₁ s₂).eq]
      _ = (model36V s₁ s₂)⁻¹ := by rw [inv_mul_cancel_left]
  intro t ht
  rw [← closure_pair_uv_eq_model36T] at ht
  induction ht using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hzv
    · exact hwU
    · rw [Set.mem_singleton_iff.mp hzv]; exact hwV
  | one => simp
  | mul x y hxT hyT ihx ihy =>
    have hxy_comm : x * y = y * x := by
      have hx' : x ∈ model36T s₁ s₂ := hxT
      have hy' : y ∈ model36T s₁ s₂ := hyT
      rw [model36T_eq_range] at hx' hy'
      obtain ⟨qx, rfl⟩ := hx'; obtain ⟨qy, rfl⟩ := hy'
      rw [← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul, mul_comm]
    calc w⁻¹ * (x * y) * w = (w⁻¹ * x * w) * (w⁻¹ * y * w) := by
          simp only [mul_assoc, mul_inv_cancel_left]
      _ = x⁻¹ * y⁻¹ := by rw [ihx, ihy]
      _ = (x * y)⁻¹ := by rw [hxy_comm, mul_inv_rev]
  | inv x _ ihx =>
    calc w⁻¹ * x⁻¹ * w = (w⁻¹ * x * w)⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = (x⁻¹)⁻¹ := by rw [ihx]

/-- **Proposition 5.3 (`\label{36m2}`)**: If `Model36 s₁ s₂` (`(s₁, s₂) ≠ (0, 0)`) acts faithfully
and transitively on `X` with `m = 2` orbits for the translation subgroup `model36T s₁ s₂`, then
each `model36T s₁ s₂`-orbit has size `Nat.card (model36T s₁ s₂)` and
`Nat.card X = 2 * Nat.card (model36T s₁ s₂)`. -/
theorem card_orbit_eq_card_model36T_of_two_orbits {s₁ s₂ : ℕ} (_hs : s₁ ≠ 0 ∨ s₂ ≠ 0)
    {X : Type*} [MulAction (Model36 s₁ s₂) X]
    (hFT : IsFaithfulTransitive (Model36 s₁ s₂) X) (x₀ : X)
    (hm : Nat.card (MulAction.orbit (Model36 s₁ s₂)
      (MulAction.orbit (model36T s₁ s₂) x₀)) = 2) :
    Nat.card (MulAction.orbit (model36T s₁ s₂) x₀) = Nat.card (model36T s₁ s₂) ∧
      Nat.card X = 2 * Nat.card (model36T s₁ s₂) := by
  have hcomm : ∀ x ∈ model36T s₁ s₂, ∀ y ∈ model36T s₁ s₂, x * y = y * x := by
    intro x hx y hy
    rw [model36T_eq_range] at hx hy
    obtain ⟨qx, rfl⟩ := hx; obtain ⟨qy, rfl⟩ := hy
    rw [← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul, mul_comm]
  set B : Set X := MulAction.orbit (model36T s₁ s₂) x₀
  set O := MulAction.orbit (Model36 s₁ s₂) B
  have hfinO : Finite O := Nat.finite_of_card_ne_zero (by omega)
  have ha_fix_B : model36A s₁ s₂ • B = B := by
    let p : Equiv.Perm O := MulAction.toPermHom (Model36 s₁ s₂) O (model36A s₁ s₂)
    have hp3 : p ^ 3 = 1 := by
      dsimp only [p]
      rw [← map_pow, model36A_pow_three, map_one]
    let e : O ≃ Fin 2 := Finite.equivFinOfCardEq hm
    let σ : Equiv.Perm (Fin 2) := e.permCongr p
    have hσ3 : σ ^ 3 = 1 := by
      refine Equiv.ext fun i ↦ ?_
      have h3 : p (p (p (e.symm i))) = e.symm i := by
        have h3' : (p * (p * p)) (e.symm i) = e.symm i := by rw [← pow_three, hp3]; rfl
        simpa [Equiv.Perm.coe_mul, Function.comp_apply] using h3'
      rw [pow_three]
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
        e.symm_apply_apply, Equiv.Perm.coe_one, id_eq]
      exact (congrArg e h3).trans (e.apply_symm_apply i)
    have hσ1 : σ = 1 := (by decide : ∀ τ : Equiv.Perm (Fin 2), τ ^ 3 = 1 → τ = 1) σ hσ3
    have hp1 : p = 1 := by
      ext y : 1
      apply e.injective
      have h1y : σ (e y) = e y := DFunLike.congr_fun hσ1 (e y)
      simpa [σ, Equiv.permCongr_apply] using h1y
    exact congrArg Subtype.val
      (DFunLike.congr_fun hp1 ⟨B, MulAction.mem_orbit_self B⟩)
  have hb_ne_B : model36B s₁ s₂ • B ≠ B := by
    intro hb_fix
    have ha_inv_fix : (model36A s₁ s₂)⁻¹ • B = B := inv_smul_eq_iff.mpr ha_fix_B.symm
    have hb_inv_fix : (model36B s₁ s₂)⁻¹ • B = B := inv_smul_eq_iff.mpr hb_fix.symm
    have hu_fix : model36U s₁ s₂ • B = B := by
      rw [← model36A_mul_model36B_zpow_neg_two, zpow_neg, zpow_ofNat, sq, mul_inv_rev,
        mul_smul, mul_smul, hb_inv_fix, hb_inv_fix, ha_fix_B]
    have hv_fix : model36V s₁ s₂ • B = B := by
      rw [← model36A_inv_mul_model36B_sq, sq, mul_smul, mul_smul, hb_fix, hb_fix, ha_inv_fix]
    have hall_fix : ∀ g : Model36 s₁ s₂, g • B = B := by
      intro g
      rw [← SemidirectProduct.inl_left_mul_inr_right g, mul_smul]
      have hright_fix : (SemidirectProduct.inr g.right : Model36 s₁ s₂) • B = B := by
        let k : ZMod 6 := Multiplicative.toAdd g.right
        have hk : (SemidirectProduct.inr g.right : Model36 s₁ s₂) = model36B s₁ s₂ ^ k.val := by
          rw [← inr_ofAdd_one_eq_model36B, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
            ZMod.natCast_zmod_val]; rfl
        rw [hk]
        induction k.val with
        | zero => simp
        | succ n ih => rw [pow_succ', mul_smul, ih, hb_fix]
      have hleft_fix : (SemidirectProduct.inl g.left : Model36 s₁ s₂) • B = B := by
        have hmemT : (SemidirectProduct.inl g.left : Model36 s₁ s₂) ∈
            Subgroup.closure ({model36U s₁ s₂, model36V s₁ s₂} : Set (Model36 s₁ s₂)) := by
          rw [closure_pair_uv_eq_model36T, model36T_eq_range]; exact ⟨g.left, rfl⟩
        have hfix_closure : ∀ y ∈ Subgroup.closure
            ({model36U s₁ s₂, model36V s₁ s₂} : Set (Model36 s₁ s₂)), y • B = B := by
          intro y hy
          induction hy using Subgroup.closure_induction with
          | mem z hz =>
            rcases Set.mem_insert_iff.mp hz with rfl | hzv
            · exact hu_fix
            · rw [Set.mem_singleton_iff.mp hzv]; exact hv_fix
          | one => simp
          | mul _ _ _ _ ihx ihy => rw [mul_smul, ihy, ihx]
          | inv _ _ ihx => exact inv_smul_eq_iff.mpr ihx.symm
        exact hfix_closure _ hmemT
      rw [hright_fix, hleft_fix]
    have hsub : Subsingleton O := ⟨fun c₁ c₂ ↦ Subtype.ext <| by
      obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp c₁.2
      obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp c₂.2
      rw [← hg₁, ← hg₂, hall_fix g₁, hall_fix g₂]⟩
    have hcard_le : Nat.card O ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hwB : (model36A s₁ s₂ * model36B s₁ s₂) • x₀ ∉ B := by
    intro hmem
    have hblock := isBlock_orbit_normal (model36T s₁ s₂) x₀
    have hEq_B : (model36A s₁ s₂ * model36B s₁ s₂) • B = B := by
      by_contra hne
      have hdisj : Disjoint ((model36A s₁ s₂ * model36B s₁ s₂) • B) B := by
        simpa [one_smul] using hblock (g₁ := model36A s₁ s₂ * model36B s₁ s₂)
          (g₂ := (1 : Model36 s₁ s₂)) (by simpa [one_smul] using hne)
      exact Set.disjoint_left.mp hdisj
        (Set.smul_mem_smul_set (a := model36A s₁ s₂ * model36B s₁ s₂)
          (MulAction.mem_orbit_self x₀)) hmem
    rw [mul_smul] at hEq_B
    have hb_eq : model36B s₁ s₂ • B = B := by
      rw [← inv_smul_smul (model36A s₁ s₂) (model36B s₁ s₂ • B), hEq_B]
      exact inv_smul_eq_iff.mpr ha_fix_B.symm
    exact hb_ne_B hb_eq
  exact card_orbit_eq_card_of_two_orbits_of_conj_inv hFT hcomm hm hwB
    (model36AB_conj_inv_mem_model36T s₁ s₂)

/-! ### Theorem 5.4, `{6,3}` duality, and special-case erratum -/

private lemma model36U_pow_mem_zpowers_model36V (s₁ s₂ : ℕ) :
    model36U s₁ s₂ ^ s₁ ∈ Subgroup.zpowers (model36V s₁ s₂) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨-(s₂ : ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast]
  exact (eq_inv_of_mul_eq_one_left (model36U_pow_mul_model36V_pow s₁ s₂)).symm

private lemma model36U_pow_s₂_eq_model36V_pow_add (s₁ s₂ : ℕ) :
    model36U s₁ s₂ ^ s₂ = model36V s₁ s₂ ^ (s₁ + s₂) := by
  have hrel :
      model36U s₁ s₂ ^ (-(s₂ : ℤ)) * model36V s₁ s₂ ^ ((s₁ : ℤ) + (s₂ : ℤ)) = 1 := by
    rw [← inl_ofAdd_hexU_eq_model36U, ← inl_ofAdd_hexV_eq_model36V,
      ← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inl.map_zpow, ← map_mul,
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← map_one SemidirectProduct.inl, ← ofAdd_zero]
    congr 2
    rw [← mk_pair_one_zero_eq_hexU, ← mk_pair_zero_one_eq_hexV, ← QuotientAddGroup.mk_zsmul,
      ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff,
      mem_hexLattice_iff]
    exact ⟨0, 1, by ext <;> simp⟩
  rw [zpow_neg, zpow_natCast] at hrel
  have hinv := inv_inj.mp (mul_eq_one_iff_eq_inv.mp hrel)
  have hcast : model36V s₁ s₂ ^ ((s₁ : ℤ) + (s₂ : ℤ)) = model36V s₁ s₂ ^ (s₁ + s₂) := by norm_cast
  rwa [hcast] at hinv

private lemma model36U_pow_s₂_mem_zpowers_model36V (s₁ s₂ : ℕ) :
    model36U s₁ s₂ ^ s₂ ∈ Subgroup.zpowers (model36V s₁ s₂) := by
  rw [model36U_pow_s₂_eq_model36V_pow_add]
  exact Subgroup.mem_zpowers_iff.mpr ⟨((s₁ + s₂ : ℕ) : ℤ), zpow_natCast _ _⟩

private lemma model36V_pow_s₂_mem_zpowers_model36U (s₁ s₂ : ℕ) :
    model36V s₁ s₂ ^ s₂ ∈ Subgroup.zpowers (model36U s₁ s₂) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨-(s₁ : ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast]
  exact (eq_inv_of_mul_eq_one_right (model36U_pow_mul_model36V_pow s₁ s₂)).symm

private lemma model36V_pow_s₁_mem_zpowers_model36U (s₁ s₂ : ℕ) :
    model36V s₁ s₂ ^ s₁ ∈ Subgroup.zpowers (model36U s₁ s₂) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨((s₁ + s₂ : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, pow_add]
  have hvs₂ : model36V s₁ s₂ ^ s₂ = (model36U s₁ s₂ ^ s₁)⁻¹ :=
    eq_inv_of_mul_eq_one_right (model36U_pow_mul_model36V_pow s₁ s₂)
  calc model36U s₁ s₂ ^ s₁ * model36U s₁ s₂ ^ s₂
      = model36U s₁ s₂ ^ s₁ * model36V s₁ s₂ ^ (s₁ + s₂) := by
          rw [model36U_pow_s₂_eq_model36V_pow_add]
    _ = model36U s₁ s₂ ^ s₁ * (model36V s₁ s₂ ^ s₂ * model36V s₁ s₂ ^ s₁) := by
          rw [add_comm s₁ s₂, pow_add]
    _ = (model36U s₁ s₂ ^ s₁ * (model36U s₁ s₂ ^ s₁)⁻¹) * model36V s₁ s₂ ^ s₁ := by
          rw [hvs₂, mul_assoc]
    _ = model36V s₁ s₂ ^ s₁ := by rw [mul_inv_cancel, one_mul]

/-- **Theorem 5.4 (general case)**: When `s₁ + s₂ > 2`, the set of faithful transitive permutation
degrees of the rotational group `Model36 s₁ s₂` of `{3,6}_{(s₁,s₂)}` is
`{s₁² + s₁ s₂ + s₂², 2(s₁² + s₁ s₂ + s₂²)} ∪ {3(s₁² + s₁ s₂ + s₂²)/d | d ∣ gcd(s₁, s₂)} ∪`
`{6(s₁² + s₁ s₂ + s₂²)/d | d ∣ gcd(s₁, s₂)}`. -/
theorem faithfulTransitiveDegrees_model36 {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    faithfulTransitiveDegrees (Model36 s₁ s₂) =
      {s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2, 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)} ∪
        {3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} ∪
        {6 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} := by
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have _ : Finite (Model36 s₁ s₂) := finite_model36 hs
  have hg_pos : 0 < Nat.gcd s₁ s₂ := by
    rcases hs with h1 | h2
    · exact Nat.gcd_pos_of_pos_left s₂ (Nat.pos_of_ne_zero h1)
    · exact Nat.gcd_pos_of_pos_right s₁ (Nat.pos_of_ne_zero h2)
  ext n
  constructor
  · rintro ⟨X, inst, hfin, hFT, rfl⟩
    obtain ⟨x₀⟩ := hFT.nonempty
    by_cases hcard_eq : Nat.card X = Nat.card (model36T s₁ s₂)
    · left; left
      rw [Set.mem_insert_iff, hcard_eq, card_model36T hs]
      exact Or.inl rfl
    · have hcardT_eq :
          Nat.card (model36T s₁ s₂) = orderOf (model36U s₁ s₂) * Nat.gcd s₁ s₂ := by
        rw [card_model36T hs, orderOf_model36U hs]
        have hg_dvd : Nat.gcd s₁ s₂ ∣ s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 := by
          have hd1 := Nat.gcd_dvd_left s₁ s₂
          have hd2 := Nat.gcd_dvd_right s₁ s₂
          exact dvd_add (dvd_add (dvd_pow hd1 (by decide)) (dvd_mul_of_dvd_left hd1 s₂))
            (dvd_pow hd2 (by decide))
        exact (Nat.div_mul_cancel hg_dvd).symm
      set k := Nat.card (MulAction.orbit (model36T s₁ s₂) x₀)
      set m := Nat.card (MulAction.orbit (Model36 s₁ s₂) (MulAction.orbit (model36T s₁ s₂) x₀))
      obtain ⟨hXk, _, hm_dvd, ⟨d, hd_dvd, _, hkd⟩, hm_gt⟩ :=
        imprimitive_wreath_and_block_divisibility (T := model36T s₁ s₂) hFT
          (model36U_comm_model36V s₁ s₂) rfl hs
          (by rw [orderOf_model36U hs, orderOf_model36V hs]) hcardT_eq
          (model36U_pow_mem_zpowers_model36V s₁ s₂)
          (model36U_pow_s₂_mem_zpowers_model36V s₁ s₂)
          (model36V_pow_s₁_mem_zpowers_model36U s₁ s₂)
          (model36V_pow_s₂_mem_zpowers_model36U s₁ s₂) x₀
      change Nat.card X = m * k at hXk
      change m ∣ Nat.card (Model36 s₁ s₂) / Nat.card (model36T s₁ s₂) at hm_dvd
      have hm_gt' : 1 < m := hm_gt hcard_eq
      have hdiv_six : Nat.card (Model36 s₁ s₂) / Nat.card (model36T s₁ s₂) = 6 := by
        rw [card_model36 hs, card_model36T hs]
        have hpos : 0 < s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 := by rcases hs with h1 | h2 <;> positivity
        exact Nat.mul_div_left 6 hpos
      have hm_dvd6 : m ∣ 6 := hdiv_six ▸ hm_dvd
      have hm_le : m ≤ 6 := Nat.le_of_dvd (by decide) hm_dvd6
      have hd_mem : d ∈ (Nat.gcd s₁ s₂).divisors :=
        Nat.mem_divisors.mpr ⟨hd_dvd, hg_pos.ne'⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
      rw [card_model36T hs] at hkd
      have hm_eq :
          m = Nat.card (MulAction.orbit (Model36 s₁ s₂) (MulAction.orbit (model36T s₁ s₂) x₀)) :=
        rfl
      interval_cases m
      · left; left
        obtain ⟨_, hX2⟩ := card_orbit_eq_card_model36T_of_two_orbits hs hFT x₀ hm_eq.symm
        rw [hX2, card_model36T hs, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr rfl
      · left; right
        refine ⟨d, hd_mem, (Nat.eq_div_of_mul_eq_left hd_pos.ne' ?_).symm⟩
        calc Nat.card X * d = 3 * (k * d) := by rw [hXk]; ring
          _ = 3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by rw [hkd]
      · exact absurd hm_dvd6 (by decide)
      · exact absurd hm_dvd6 (by decide)
      · right
        refine ⟨d, hd_mem, (Nat.eq_div_of_mul_eq_left hd_pos.ne' ?_).symm⟩
        calc Nat.card X * d = 6 * (k * d) := by rw [hXk]; ring
          _ = 6 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by rw [hkd]
  · rintro ((hn1 | ⟨d, hd_mem, rfl⟩) | ⟨d, hd_mem, rfl⟩)
    · rcases hn1 with rfl | hn2
      · exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
          ⟨Subgroup.zpowers (model36B s₁ s₂), normalCore_zpowers_model36B_eq_bot h,
            index_zpowers_model36B h⟩
      · rw [Set.mem_singleton_iff.mp hn2]
        exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
          ⟨Subgroup.zpowers (model36A s₁ s₂), normalCore_zpowers_model36A_eq_bot h,
            index_zpowers_model36A h⟩
    · have hd : d ∣ Nat.gcd s₁ s₂ := (Nat.mem_divisors.mp hd_mem).1
      exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨subgroup36Semidirect s₁ s₂ d, normalCore_subgroup36Semidirect_eq_bot h hd,
          index_subgroup36Semidirect h hd⟩
    · have hd : d ∣ Nat.gcd s₁ s₂ := (Nat.mem_divisors.mp hd_mem).1
      exact mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨subgroup36Div s₁ s₂ d, normalCore_subgroup36Div_eq_bot h hd,
          index_subgroup36Div h hd⟩

/-- **Duality corollary for `{6,3}_{(s₁,s₂)}`**: When `s₁ + s₂ > 2`, the dual toroidal map
`{6,3}_{(s₁,s₂)}` has the same set of faithful transitive permutation degrees as
`{3,6}_{(s₁,s₂)}`. -/
theorem faithfulTransitiveDegrees_presentedGroup63_of_two_lt_add {s₁ s₂ : ℕ} (h : 2 < s₁ + s₂) :
    faithfulTransitiveDegrees (PresentedGroup (relators63 s₁ s₂)) =
      {s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2, 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)} ∪
        {3 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} ∪
        {6 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / d | d ∈ (Nat.gcd s₁ s₂).divisors} := by
  rw [faithfulTransitiveDegrees_presentedGroup63, faithfulTransitiveDegrees_model36 h]

/-- **Erratum counterexample (`(s₁, s₂) = (2, 0)`)**: `Model36 2 0` has order `24` and therefore
admits a faithful transitive regular permutation representation of degree `24`, which is omitted
from `{6, 8, 12}` in Theorem 5.4 of `arXiv:2308.16841`. -/
theorem twentyFour_mem_faithfulTransitiveDegrees_model36_two_zero :
    24 ∈ faithfulTransitiveDegrees (Model36 2 0) ∧ 24 ∉ ({6, 8, 12} : Set ℕ) := by
  have _ : Finite (Model36 2 0) := finite_model36 (by decide)
  have hcard : Nat.card (Model36 2 0) = 24 := by rw [card_model36 (by decide)]; decide
  refine ⟨?_, by simp⟩
  rw [← hcard]; exact natCard_mem_faithfulTransitiveDegrees

/-- **Erratum counterexample (`(s₁, s₂) = (0, 2)`)**: `Model36 0 2` has order `24` and therefore
admits a faithful transitive regular permutation representation of degree `24`, which is omitted
from `{6, 8, 12}` in Theorem 5.4 of `arXiv:2308.16841`. -/
theorem twentyFour_mem_faithfulTransitiveDegrees_model36_zero_two :
    24 ∈ faithfulTransitiveDegrees (Model36 0 2) ∧ 24 ∉ ({6, 8, 12} : Set ℕ) := by
  have _ : Finite (Model36 0 2) := finite_model36 (by decide)
  have hcard : Nat.card (Model36 0 2) = 24 := by rw [card_model36 (by decide)]; decide
  refine ⟨?_, by simp⟩
  rw [← hcard]; exact natCard_mem_faithfulTransitiveDegrees

private lemma not_mem_hexLattice_special_of_odd {s₁ s₂ : ℕ}
    (hcases : (s₁ = 0 ∧ s₂ = 2) ∨ (s₁ = 2 ∧ s₂ = 0)) {w : ℤ × ℤ}
    (hodd : ¬(2 ∣ w.1 ∧ 2 ∣ w.2)) :
    (QuotientAddGroup.mk w : HexQuot s₁ s₂) ≠ 0 := by
  rw [ne_eq, QuotientAddGroup.eq_zero_iff, mem_hexLattice_iff]
  rintro ⟨x, y, hxy⟩
  apply hodd
  rcases Prod.mk.inj hxy with ⟨h1, h2⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> omega

private lemma mem_hexLattice_special_of_even {s₁ s₂ : ℕ}
    (hcases : (s₁ = 0 ∧ s₂ = 2) ∨ (s₁ = 2 ∧ s₂ = 0)) {w : ℤ × ℤ}
    (heven : 2 ∣ w.1 ∧ 2 ∣ w.2) :
    (QuotientAddGroup.mk w : HexQuot s₁ s₂) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, mem_hexLattice_iff]
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := heven
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a + b, -a, by ext <;> simp [ha, hb] <;> ring⟩
  · exact ⟨a, b, by ext <;> simp [ha, hb] <;> ring⟩

private lemma not_mem_faithfulTransitiveDegrees_of_not_dvd_perm {G : Type*} [Group G]
    (m : ℕ) (hndvd : ¬Nat.card G ∣ m.factorial) :
    m ∉ faithfulTransitiveDegrees G := by
  intro hn
  obtain ⟨_, φ, hinj, _⟩ := mem_faithfulTransitiveDegrees_iff_perm.mp hn
  have hcard_range : Nat.card φ.range = Nat.card G :=
    Nat.card_congr (Equiv.ofInjective φ hinj).symm
  have hdvd_perm : Nat.card G ∣ Nat.card (Equiv.Perm (Fin m)) :=
    hcard_range ▸ Subgroup.card_subgroup_dvd_card φ.range
  rw [Nat.card_perm, Nat.card_fin] at hdvd_perm
  exact hndvd hdvd_perm

/-- **Theorem 5.4 (repaired special cases)**: When `(s₁, s₂) ∈ {(0, 2), (2, 0)}`, the set of
faithful transitive permutation degrees of `Model36 s₁ s₂` is `{6, 8, 12, 24}` (correcting the
source statement, which omitted `24 = |G|`). -/
theorem faithfulTransitiveDegrees_model36_special {s₁ s₂ : ℕ}
    (hsp : (s₁, s₂) ∈ ({(0, 2), (2, 0)} : Set (ℕ × ℕ))) :
    faithfulTransitiveDegrees (Model36 s₁ s₂) = {6, 8, 12, 24} := by
  have hcases : (s₁ = 0 ∧ s₂ = 2) ∨ (s₁ = 2 ∧ s₂ = 0) := by
    rcases hsp with h1 | h2
    · exact Or.inl (Prod.mk.inj h1)
    · exact Or.inr (Prod.mk.inj (Set.mem_singleton_iff.mp h2))
  have hs : s₁ ≠ 0 ∨ s₂ ≠ 0 := by omega
  have hhex_sum : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 = 4 := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcardG : Nat.card (Model36 s₁ s₂) = 24 := by rw [card_model36 hs, hhex_sum]
  have _ : Finite (Model36 s₁ s₂) := finite_model36 hs
  ext n
  constructor
  · intro hn
    have hdvd : n ∣ 24 := hcardG ▸ dvd_natCard_of_mem_faithfulTransitiveDegrees hn
    have hn_le : n ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    have hn8 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12 ∨ n = 24 := by
      interval_cases n <;> simp_all
    rcases hn8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (not_mem_faithfulTransitiveDegrees_of_not_dvd_perm 1 (hcardG ▸ by decide) hn)
    · exact False.elim (not_mem_faithfulTransitiveDegrees_of_not_dvd_perm 2 (hcardG ▸ by decide) hn)
    · exact False.elim (not_mem_faithfulTransitiveDegrees_of_not_dvd_perm 3 (hcardG ▸ by decide) hn)
    · obtain ⟨_, φ, hinj, _⟩ := mem_faithfulTransitiveDegrees_iff_perm.mp hn
      have hperm4 : ∀ σ : Equiv.Perm (Fin 4), σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by decide
      rcases hperm4 (φ (model36B s₁ s₂)) with h3 | h4
      · rw [← map_pow, ← map_one φ] at h3
        have hb3 : model36B s₁ s₂ ^ 3 = 1 := hinj h3
        have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hb3
        rw [model36B_pow_three_eq_mk] at hr
        change (3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
      · have h6 : φ (model36B s₁ s₂) ^ 6 = 1 := by rw [← map_pow, model36B_pow_six, map_one]
        have h2 : φ (model36B s₁ s₂) ^ 2 = 1 := by
          have h24 : φ (model36B s₁ s₂) ^ 2 * φ (model36B s₁ s₂) ^ 4 = 1 := by
            rw [← pow_add]; exact h6
          rwa [h4, mul_one] at h24
        rw [← map_pow, ← map_one φ] at h2
        have hb2 : model36B s₁ s₂ ^ 2 = 1 := hinj h2
        have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hb2
        rw [model36B_pow_eq_mk] at hr
        change ((2 : ℕ) : ZMod 6) = 0 at hr; exact absurd hr (by decide)
    · simp
    · simp
    · simp
    · simp
  · rintro (rfl | rfl | rfl | h24)
    · -- Degree 6 via `H₆ = ⟨a b, b a⟩` of order 4
      set x := model36A s₁ s₂ * model36B s₁ s₂
      set y := model36B s₁ s₂ * model36A s₁ s₂
      let H₆ : Subgroup (Model36 s₁ s₂) := Subgroup.closure ({x, y} : Set (Model36 s₁ s₂))
      have hx_eq : x = ⟨Multiplicative.ofAdd (hexU s₁ s₂), Multiplicative.ofAdd 3⟩ :=
        model36AB_eq_mk s₁ s₂
      have hy_eq : y = ⟨Multiplicative.ofAdd (hexV s₁ s₂), Multiplicative.ofAdd 3⟩ :=
        model36BA_eq_mk s₁ s₂
      have hx2 : x * x = 1 := by rw [← sq]; exact model36A_mul_model36B_sq s₁ s₂
      have hy2 : y * y = 1 := by
        rw [hy_eq, model36_mk_mul, show (3 : ZMod 6).val = 3 from rfl]
        ext
        · simp only [SemidirectProduct.one_left, ← ofAdd_zero, Equiv.apply_eq_iff_eq,
            Function.iterate_succ_apply']
          abel
        · change Multiplicative.ofAdd ((3 + 3 : ZMod 6)) = Multiplicative.ofAdd 0; decide
      have hxy_eq :
          x * y = ⟨Multiplicative.ofAdd (hexU s₁ s₂ - hexV s₁ s₂), Multiplicative.ofAdd 0⟩ := by
        rw [hx_eq, hy_eq, model36_mk_mul, show (3 : ZMod 6).val = 3 from rfl]
        ext
        · simp only [Function.iterate_succ_apply', toAdd_ofAdd]; abel
        · change Multiplicative.ofAdd ((3 + 3 : ZMod 6)) = Multiplicative.ofAdd 0; decide
      have hyx_eq : y * x = x * y := by
        rw [hxy_eq, hy_eq, hx_eq, model36_mk_mul, show (3 : ZMod 6).val = 3 from rfl]
        ext
        · simp only [Function.iterate_succ_apply', toAdd_ofAdd]
          have h2 : (QuotientAddGroup.mk ((2 : ℤ), (-2 : ℤ)) : HexQuot s₁ s₂) = 0 :=
            mem_hexLattice_special_of_even hcases ⟨⟨1, by ring⟩, ⟨-1, by ring⟩⟩
          rw [show ((2 : ℤ), (-2 : ℤ)) = (1, 0) - (0, 1) - ((0, 1) - (1, 0)) by ext <;> simp,
            QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub] at h2
          exact (sub_eq_zero.mp h2).symm
        · change Multiplicative.ofAdd ((3 + 3 : ZMod 6)) = Multiplicative.ofAdd 0; decide
      have hxy2 : (x * y) * (x * y) = 1 := by
        calc (x * y) * (x * y) = (x * y) * (y * x) := by rw [hyx_eq]
          _ = x * (y * y) * x := by simp only [mul_assoc]
          _ = 1 := by rw [hy2, mul_one, hx2]
      have hxyx : (x * y) * x = y := by rw [mul_assoc, hyx_eq, ← mul_assoc, hx2, one_mul]
      have hxyy : (x * y) * y = x := by rw [mul_assoc, hy2, mul_one]
      have hmem_four : ∀ z ∈ H₆, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
        intro z hz
        induction hz using Subgroup.closure_induction with
        | mem w hw =>
          rcases Set.mem_insert_iff.mp hw with rfl | hwy
          · exact Or.inr (Or.inl rfl)
          · rw [Set.mem_singleton_iff.mp hwy]; exact Or.inr (Or.inr (Or.inl rfl))
        | one => exact Or.inl rfl
        | mul a b _ _ iha ihb =>
          rcases iha with rfl | rfl | rfl | rfl <;> rcases ihb with rfl | rfl | rfl | rfl <;>
            simp only [one_mul, mul_one, hx2, hy2, hxy2, hyx_eq, hxyx, hxyy, ← mul_assoc,
              or_true, true_or]
        | inv a _ iha =>
          rcases iha with rfl | rfl | rfl | rfl
          · exact Or.inl inv_one
          · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hx2))
          · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hy2)))
          · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right hxy2)))
      have hx_mem : x ∈ H₆ := Subgroup.subset_closure (by simp)
      have hy_mem : y ∈ H₆ := Subgroup.subset_closure (by simp)
      have hxy_mem : x * y ∈ H₆ := Subgroup.mul_mem _ hx_mem hy_mem
      have hne_1_xy : (1 : Model36 s₁ s₂) ≠ x * y := by
        intro hEq; have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hEq.symm
        rw [hxy_eq] at hl; exact not_mem_hexLattice_special_of_odd hcases (by decide) hl
      have hne_x_y : x ≠ y := by
        intro hEq; have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hEq
        rw [hx_eq, hy_eq] at hl
        have hsub : (QuotientAddGroup.mk ((1 : ℤ), (-1 : ℤ)) : HexQuot s₁ s₂) = 0 := by
          rw [show ((1 : ℤ), (-1 : ℤ)) = (1, 0) - (0, 1) by ext <;> simp, QuotientAddGroup.mk_sub]
          exact sub_eq_zero.mpr hl
        exact not_mem_hexLattice_special_of_odd hcases (by decide) hsub
      have hne_1_x : (1 : Model36 s₁ s₂) ≠ x := by
        intro hEq; have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
        rw [hx_eq] at hr; change (0 : ZMod 6) = 3 at hr; exact absurd hr (by decide)
      have hne_1_y : (1 : Model36 s₁ s₂) ≠ y := by
        intro hEq; have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
        rw [hy_eq] at hr; change (0 : ZMod 6) = 3 at hr; exact absurd hr (by decide)
      have hne_x_xy : x ≠ x * y := by
        intro hEq; have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
        rw [hxy_eq, hx_eq] at hr; change (3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
      have hne_y_xy : y ≠ x * y := by
        intro hEq; have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hEq
        rw [hxy_eq, hy_eq] at hr; change (3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
      let f : Fin 4 → H₆
        | 0 => ⟨1, Subgroup.one_mem _⟩ | 1 => ⟨x, hx_mem⟩
        | 2 => ⟨y, hy_mem⟩ | 3 => ⟨x * y, hxy_mem⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun i j hij ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
        · have hv := congrArg Subtype.val hij
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact absurd hv hne_1_x | exact absurd hv hne_1_x.symm |
              exact absurd hv hne_1_y | exact absurd hv hne_1_y.symm |
              exact absurd hv hne_1_xy | exact absurd hv hne_1_xy.symm |
              exact absurd hv hne_x_y | exact absurd hv hne_x_y.symm |
              exact absurd hv hne_x_xy | exact absurd hv hne_x_xy.symm |
              exact absurd hv hne_y_xy | exact absurd hv hne_y_xy.symm
        · rcases hmem_four z hz with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hcard_H₆ : Nat.card H₆ = 4 := by
        rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_fin]
      have hbx_not_mem : (model36B s₁ s₂)⁻¹ * x * model36B s₁ s₂ ∉ H₆ := by
        intro hmem
        have hbx_eq : (model36B s₁ s₂)⁻¹ * x * model36B s₁ s₂ =
            ⟨Multiplicative.ofAdd (hexU s₁ s₂ - hexV s₁ s₂), Multiplicative.ofAdd 3⟩ := by
          rw [hx_eq, model36B_conj_mk, hexRot6_symm_hexU]
        rcases hmem_four _ hmem with h1 | hx' | hy' | hxy'
        · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h1
          rw [hbx_eq] at hr; change (3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
        · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hx'
          rw [hbx_eq, hx_eq] at hl
          change hexU s₁ s₂ - hexV s₁ s₂ = hexU s₁ s₂ at hl
          have h0 : (QuotientAddGroup.mk ((0 : ℤ), (1 : ℤ)) : HexQuot s₁ s₂) = 0 := by
            change hexV s₁ s₂ = 0
            calc hexV s₁ s₂ = hexU s₁ s₂ - (hexU s₁ s₂ - hexV s₁ s₂) := by abel
              _ = 0 := sub_eq_zero.mpr hl.symm
          exact not_mem_hexLattice_special_of_odd hcases (by decide) h0
        · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hy'
          rw [hbx_eq, hy_eq] at hl
          change hexU s₁ s₂ - hexV s₁ s₂ = hexV s₁ s₂ at hl
          have h0 : (QuotientAddGroup.mk ((1 : ℤ), (-2 : ℤ)) : HexQuot s₁ s₂) = 0 := by
            rw [show ((1 : ℤ), (-2 : ℤ)) = (1, 0) - (0, 1) - (0, 1) by ext <;> simp,
              QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub]
            exact sub_eq_zero.mpr hl
          exact not_mem_hexLattice_special_of_odd hcases (by decide) h0
        · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hxy'
          rw [hbx_eq, hxy_eq] at hr; change (3 : ZMod 6) = 0 at hr; exact absurd hr (by decide)
      refine mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr ⟨H₆, ?_, ?_⟩
      · rw [Subgroup.eq_bot_iff_forall]
        intro z hz
        rcases hmem_four z (H₆.normalCore_le hz) with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (H₆.normalCore_le (H₆.normalCore_normal.conj_mem' x hz (model36B s₁ s₂)))
            hbx_not_mem
        · have hconj1 : (model36B s₁ s₂)⁻¹ * y * model36B s₁ s₂ ∈ H₆.normalCore :=
            H₆.normalCore_normal.conj_mem' y hz (model36B s₁ s₂)
          have hconj2 : (model36B s₁ s₂)⁻¹ * ((model36B s₁ s₂)⁻¹ * y * model36B s₁ s₂) *
              model36B s₁ s₂ ∈ H₆ :=
            H₆.normalCore_le (H₆.normalCore_normal.conj_mem' _ hconj1 (model36B s₁ s₂))
          have hby : (model36B s₁ s₂)⁻¹ * y * model36B s₁ s₂ = x := by
            rw [hy_eq, model36B_conj_mk, hexRot6_symm_hexV, hx_eq]
          rw [hby] at hconj2
          exact absurd hconj2 hbx_not_mem
        · have hconj1 :=
            H₆.normalCore_le (H₆.normalCore_normal.conj_mem' (x * y) hz (model36B s₁ s₂))
          have hbxy_eq : (model36B s₁ s₂)⁻¹ * (x * y) * model36B s₁ s₂ =
              ⟨Multiplicative.ofAdd (-hexV s₁ s₂), Multiplicative.ofAdd 0⟩ := by
            rw [hxy_eq, model36B_conj_mk, map_sub, hexRot6_symm_hexU, hexRot6_symm_hexV]
            ext <;> simp
          rcases hmem_four _ hconj1 with h1 | hx' | hy' | hxy'
          · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) h1
            rw [hbxy_eq] at hl
            have h0 : (QuotientAddGroup.mk ((0 : ℤ), (-1 : ℤ)) : HexQuot s₁ s₂) = 0 := by
              rw [show ((0 : ℤ), (-1 : ℤ)) = -(0, 1) by ext <;> simp, QuotientAddGroup.mk_neg]
              exact hl
            exact absurd h0 (not_mem_hexLattice_special_of_odd hcases (by decide))
          · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hx'
            rw [hbxy_eq, hx_eq] at hr; change (0 : ZMod 6) = 3 at hr; exact absurd hr (by decide)
          · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) hy'
            rw [hbxy_eq, hy_eq] at hr; change (0 : ZMod 6) = 3 at hr; exact absurd hr (by decide)
          · have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hxy'
            rw [hbxy_eq, hxy_eq] at hl
            change -hexV s₁ s₂ = hexU s₁ s₂ - hexV s₁ s₂ at hl
            have h0 : (QuotientAddGroup.mk ((1 : ℤ), (0 : ℤ)) : HexQuot s₁ s₂) = 0 := by
              change hexU s₁ s₂ = 0
              rw [← sub_add_cancel (hexU s₁ s₂) (hexV s₁ s₂), ← hl, neg_add_cancel]
            exact absurd h0 (not_mem_hexLattice_special_of_odd hcases (by decide))
      · have hmul := H₆.card_mul_index; rw [hcard_H₆, hcardG] at hmul; omega
    · refine mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨Subgroup.zpowers (model36A s₁ s₂), normalCore_zpowers_model36A_eq_bot_of_ne
          (not_mem_hexLattice_special_of_odd hcases (by decide))
          (not_mem_hexLattice_special_of_odd hcases (by decide)), ?_⟩
      have hmul := (Subgroup.zpowers (model36A s₁ s₂)).card_mul_index
      rw [Nat.card_zpowers, orderOf_model36A, hcardG] at hmul; omega
    · refine mem_faithfulTransitiveDegrees_iff_normalCore_of_finite.mpr
        ⟨Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂),
          normalCore_zpowers_model36AB_eq_bot_of_ne
            (not_mem_hexLattice_special_of_odd hcases (by decide)), ?_⟩
      have hmul := (Subgroup.zpowers (model36A s₁ s₂ * model36B s₁ s₂)).card_mul_index
      rw [Nat.card_zpowers, orderOf_model36AB, hcardG] at hmul; omega
    · rw [Set.mem_singleton_iff.mp h24, ← hcardG]; exact natCard_mem_faithfulTransitiveDegrees

end Papers.arxiv_2308_16841
