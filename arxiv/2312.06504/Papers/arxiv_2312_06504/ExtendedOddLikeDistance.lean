module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ExtendedCodeFactorization

import Mathlib.Tactic.Ring

/-!
# Odd-Like Distance of Extended Splittings (Theorem `\ref{T:3.1}`)

This module formalizes Theorem `\ref{T:3.1}` from Section 4.2 of `arXiv:2312.06504v1`:

* **Theorem `\ref{T:3.1}` Part (1)** (`oddLikeMinDist_extSplit_bounds`,
  `oddLikeMinDist_extSplit_eq`): for non-trivial extended splittings with `|U₀| = 1`,
  `d_o(C₁) * d(C₂) ≤ d_o(C) ≤ d_o(C₁) * d_o(C₂)`, with equality `d_o(C) = d_o(C₁) * d_o(C₂)`
  whenever `d(C₂) = d_o(C₂)`.
* **Preimage-lift weight invariance** (`preimageLift_weights_eq`): for arbitrary fixed-set size
  `|U₀|`, the full preimage lift `(extLiftU n₁ n₂ a U₀, extLiftU n₁ n₂ a U₁)` preserves classical
  minimum distance `d(C) = d(C₂)`, even-like distance `d(D) = d(D₂)`, and odd-like minimum
  weight `d_o(C) = d_o(C₂)`.
* **Theorem `\ref{T:3.1}` Part (2)** (`oddLikeMinDist_extSplit_trivial`): when `(T₀, ∅, ∅)` is a
  trivial splitting of `Ω_a(n₁)` fixed by `μ_{-2}` and `(U₀, U₁, U₂)` has `|U₀| = 1`,
  `d_o(C) = d_o(C₂)`.

## Main declarations

* `Papers.arxiv_2312_06504.oddLikeMinDist_extSplit_bounds`
* `Papers.arxiv_2312_06504.oddLikeMinDist_extSplit_eq`
* `Papers.arxiv_2312_06504.preimageLift_weights_eq`
* `Papers.arxiv_2312_06504.oddLikeMinDist_extSplit_trivial`

## Source correspondence

* Section 4.2: `Theorem \ref{T:3.1}` Parts (1) and (2).
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Strided Slice Decomposition and Theorem `\ref{T:3.1}` -/

section TheoremT31

private noncomputable def stridedSlice (n₁ n₂ : ℕ) (v : Fin (n₁ * n₂) → GF4) (k : Fin n₁) :
    Fin n₂ → GF4 :=
  fun j ↦ v ⟨j.1 * n₁ + k.1, by nlinarith [j.isLt, k.isLt]⟩

private lemma stridedSlice_poly_decomp {K : Type*} [CommRing K] [Algebra GF4 K]
    {n₁ n₂ : ℕ} (v : Fin (n₁ * n₂) → GF4) (x : K) :
    Polynomial.aeval x (codewordToPoly v) =
      ∑ k : Fin n₁,
        x ^ k.1 * Polynomial.aeval (x ^ n₁) (codewordToPoly (stridedSlice n₁ n₂ v k)) := by
  let he : (Fin n₂ × Fin n₁) ≃ Fin (n₁ * n₂) :=
    { toFun := fun p ↦ ⟨p.1.1 * n₁ + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun m ↦
        have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero fun hm0 ↦ absurd m.isLt (by simp [hm0])
        (⟨m.1 / n₁, (Nat.div_lt_iff_lt_mul hn₁).mpr (by rw [mul_comm n₂ n₁]; exact m.isLt)⟩,
          ⟨m.1 % n₁, Nat.mod_lt m.1 hn₁⟩)
      left_inv := fun ⟨j, k⟩ ↦ by
        have hk : k.1 < n₁ := k.isLt
        have hn₁ : 0 < n₁ := by omega
        ext
        · dsimp only
          rw [mul_comm j.1 n₁, Nat.mul_add_div hn₁, Nat.div_eq_of_lt hk, add_zero]
        · dsimp only
          rw [mul_comm j.1 n₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      right_inv := fun m ↦ by
        ext; dsimp only; rw [Nat.div_add_mod'] }
  have hsum_eq : ∑ i : Fin (n₁ * n₂), algebraMap GF4 K (v i) * x ^ i.1 =
      ∑ p : Fin n₂ × Fin n₁, algebraMap GF4 K (v (he p)) * x ^ (he p).1 :=
    (Fintype.sum_equiv he _ _ (fun _ ↦ rfl)).symm
  rw [TauCeti.aeval_codewordToPoly, hsum_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.aeval_codewordToPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [stridedSlice]
  change algebraMap GF4 K (v ⟨j.1 * n₁ + k.1, _⟩) * x ^ (j.1 * n₁ + k.1) = _
  rw [pow_add, show x ^ (j.1 * n₁) = (x ^ n₁) ^ j.1 from by rw [mul_comm, pow_mul]]
  ring

private lemma hammingNorm_stridedSlice_sum {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (v : Fin (n₁ * n₂) → GF4) :
    let _ := Classical.decEq GF4
    hammingNorm v = ∑ k : Fin n₁, hammingNorm (stridedSlice n₁ n₂ v k) := by
  classical
  dsimp only
  let he : (Fin n₂ × Fin n₁) ≃ Fin (n₁ * n₂) :=
    { toFun := fun p ↦ ⟨p.1.1 * n₁ + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun m ↦
        (⟨m.1 / n₁, (Nat.div_lt_iff_lt_mul hn₁).mpr (by rw [mul_comm n₂ n₁]; exact m.isLt)⟩,
          ⟨m.1 % n₁, Nat.mod_lt m.1 hn₁⟩)
      left_inv := fun ⟨j, k⟩ ↦ by
        ext <;> dsimp only
        · rw [mul_comm j.1 n₁, Nat.mul_add_div hn₁, Nat.div_eq_of_lt k.isLt, add_zero]
        · rw [mul_comm j.1 n₁, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun m ↦ by ext; dsimp only; exact Nat.div_add_mod' m.1 n₁ }
  have hsum : hammingNorm v = ∑ m : Fin (n₁ * n₂), if v m ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
  have hsum_k : ∀ k : Fin n₁, hammingNorm (stridedSlice n₁ n₂ v k) =
      ∑ j : Fin n₂, if stridedSlice n₁ n₂ v k j ≠ 0 then 1 else 0 := fun k ↦ by
    rw [hammingNorm, Finset.card_filter]
  have hsum_eq : (∑ m : Fin (n₁ * n₂), if v m ≠ 0 then 1 else 0) =
      ∑ p : Fin n₂ × Fin n₁, if v (he p) ≠ 0 then 1 else 0 :=
    (Fintype.sum_equiv he _ _ (fun _ ↦ rfl)).symm
  rw [hsum]
  simp_rw [hsum_k]
  rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only [he, stridedSlice]
  rfl

private lemma stridedSlice_mem_of_extLiftU {K : Type*} [Field K] [Algebra GF4 K]
    [Algebra.IsAlgebraic GF4 K] {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) {U : Finset (ZMod (orderOf a * n₂))}
    (hU : IsCyclotomicUnion (orderOf a * n₂) U) {v : Fin (n₁ * n₂) → GF4}
    (hv : ∀ x ∈ extLiftU n₁ n₂ a U, Polynomial.aeval (δ ^ x.val) (codewordToPoly v) = 0)
    (k : Fin n₁) :
    let hβ : IsConstacyclicRoot n₂ a (δ ^ n₁) := isConstacyclicRoot_pow_left hn₁.pos hδ
    stridedSlice n₁ n₂ v k ∈ cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ hU) := by
  intro hβ
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
  have hζ : IsPrimitiveRoot (δ ^ (orderOf a * n₂)) n₁ := by
    have hp := hδ.1.pow_of_dvd hne₂.ne ⟨n₁, by ring⟩
    have hdiv : orderOf a * (n₁ * n₂) / (orderOf a * n₂) = n₁ := by
      rw [mul_left_comm, Nat.mul_div_cancel _ hne₂.pos]
    rwa [hdiv] at hp
  rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ]
  intro s hsU
  let ζ := δ ^ (orderOf a * n₂)
  have hgeom : ∀ (d : Fin n₁),
      ∑ r ∈ Finset.range n₁, (ζ ^ (d.1 : ℕ) * (ζ ^ (k.1 : ℕ))⁻¹) ^ r =
        if d = k then (n₁ : K) else 0 := by
    intro d
    split_ifs with hdk
    · subst hdk
      rw [mul_inv_cancel₀ (pow_ne_zero d.1 (hζ.ne_zero hn₁.pos.ne'))]
      simp
    · let q := ζ ^ (d.1 : ℕ) * (ζ ^ (k.1 : ℕ))⁻¹
      have hq1 : q ≠ 1 := by
        intro h1
        have heq : ζ ^ d.1 = ζ ^ k.1 := eq_of_mul_inv_eq_one h1
        exact hdk (Fin.ext (hζ.pow_inj d.isLt k.isLt heq))
      have hqn : q ^ n₁ = 1 := by
        dsimp only [q]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm d.1 n₁, pow_mul, hζ.pow_eq_one, one_pow,
          ← pow_mul, mul_comm k.1 n₁, pow_mul, hζ.pow_eq_one, one_pow, inv_one, mul_one]
      have hmul : (∑ r ∈ Finset.range n₁, q ^ r) * (q - 1) = 0 := by
        rw [geom_sum_mul, hqn, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hq1)
  have hsum0 : ∑ r ∈ Finset.range n₁, (ζ ^ (k.1 : ℕ))⁻¹ ^ r *
      Polynomial.aeval (δ ^ (extLiftUMap n₁ n₂ a s r).val) (codewordToPoly v) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hmem : extLiftUMap n₁ n₂ a s r ∈ extLiftU n₁ n₂ a U := by
      rw [extLiftU_def, Finset.mem_image]
      exact ⟨(s, r), Finset.mem_product.mpr ⟨hsU, hr⟩, rfl⟩
    rw [hv _ hmem, mul_zero]
  have hexpand : ∀ r ∈ Finset.range n₁,
      Polynomial.aeval (δ ^ (extLiftUMap n₁ n₂ a s r).val) (codewordToPoly v) =
        ∑ d : Fin n₁, (δ ^ s.val) ^ d.1 * (ζ ^ (d.1 : ℕ)) ^ r *
          Polynomial.aeval ((δ ^ n₁) ^ s.val) (codewordToPoly (stridedSlice n₁ n₂ v d)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hlt : s.val + r * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
      have := s.val_lt
      have hmul_eq : orderOf a * (n₁ * n₂) = (orderOf a * n₂) * n₁ := by ring
      rw [hmul_eq]; nlinarith
    have hval : (extLiftUMap n₁ n₂ a s r).val = s.val + r * (orderOf a * n₂) := by
      rw [extLiftUMap_def, ZMod.val_natCast_of_lt hlt]
    have hpow_n₁ : (δ ^ (extLiftUMap n₁ n₂ a s r).val) ^ n₁ = (δ ^ n₁) ^ s.val := by
      rw [hval, pow_add, mul_pow, ← pow_mul, ← pow_mul,
        show r * (orderOf a * n₂) * n₁ = (orderOf a * (n₁ * n₂)) * r by ring]
      rw [pow_mul δ (orderOf a * (n₁ * n₂)) r, hδ.1.pow_eq_one, one_pow, mul_one,
        mul_comm s.val n₁, pow_mul]
    rw [stridedSlice_poly_decomp, hpow_n₁]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hval, pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show r * (orderOf a * n₂) * d.1 = (orderOf a * n₂) * d.1 * r by ring,
      pow_mul, pow_mul]
    dsimp only [ζ]
    ring
  have hswap : ∑ r ∈ Finset.range n₁, (ζ ^ (k.1 : ℕ))⁻¹ ^ r *
      Polynomial.aeval (δ ^ (extLiftUMap n₁ n₂ a s r).val) (codewordToPoly v) =
      ∑ d : Fin n₁, ((δ ^ s.val) ^ d.1 *
          Polynomial.aeval ((δ ^ n₁) ^ s.val) (codewordToPoly (stridedSlice n₁ n₂ v d))) *
        ∑ r ∈ Finset.range n₁, (ζ ^ (d.1 : ℕ) * (ζ ^ (k.1 : ℕ))⁻¹) ^ r := by
    calc ∑ r ∈ Finset.range n₁, (ζ ^ (k.1 : ℕ))⁻¹ ^ r *
          Polynomial.aeval (δ ^ (extLiftUMap n₁ n₂ a s r).val) (codewordToPoly v)
        = ∑ r ∈ Finset.range n₁, ∑ d : Fin n₁,
            (ζ ^ (k.1 : ℕ))⁻¹ ^ r * ((δ ^ s.val) ^ d.1 * (ζ ^ (d.1 : ℕ)) ^ r *
              Polynomial.aeval ((δ ^ n₁) ^ s.val) (codewordToPoly (stridedSlice n₁ n₂ v d))) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hexpand r hr, Finset.mul_sum]
      _ = ∑ d : Fin n₁, ∑ r ∈ Finset.range n₁,
            ((δ ^ s.val) ^ d.1 *
              Polynomial.aeval ((δ ^ n₁) ^ s.val) (codewordToPoly (stridedSlice n₁ n₂ v d))) *
            (ζ ^ (d.1 : ℕ) * (ζ ^ (k.1 : ℕ))⁻¹) ^ r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_pow]; ring
      _ = _ := Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap] at hsum0
  have hsingle : (δ ^ s.val) ^ k.1 *
      Polynomial.aeval ((δ ^ n₁) ^ s.val) (codewordToPoly (stridedSlice n₁ n₂ v k)) *
      (n₁ : K) = 0 := by
    rw [← hsum0]
    symm
    refine (Finset.sum_eq_single k (fun d _ hdk ↦ by
      simp only [hgeom d, hdk, ↓reduceIte, mul_zero])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
    simp only [hgeom k, ↓reduceIte]
  have hn₁_ne : (n₁ : K) ≠ 0 := by
    intro h0
    have hd2 : 2 ∣ n₁ := (CharP.cast_eq_zero_iff K 2 n₁).mp h0
    obtain ⟨m, hm⟩ := hn₁
    omega
  have hpow_ne : (δ ^ s.val) ^ k.1 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hδ.1.ne_zero hne.ne))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsingle).resolve_right hn₁_ne)).resolve_left hpow_ne

private lemma prod_word_eval_coeff {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (y : Fin n₁ → GF4) (z : Fin n₂ → GF4) :
    let V : GF4[X] := codewordToPoly y * (codewordToPoly z).comp (X ^ n₁)
    V.degree < ((n₁ * n₂ : ℕ) : WithBot ℕ) ∧
    (∀ k : Fin n₁, ∀ j : Fin n₂,
      polyToCodeword (n₁ * n₂) V ⟨j.1 * n₁ + k.1, by nlinarith [j.isLt, k.isLt]⟩ =
        y k * z j) ∧
    (let _ := Classical.decEq GF4;
      hammingNorm (polyToCodeword (n₁ * n₂) V) = hammingNorm y * hammingNorm z) := by
  classical
  intro V
  have hV_sum : V = ∑ k : Fin n₁, ∑ j : Fin n₂,
      C (y k * z j) * Polynomial.X ^ (j.1 * n₁ + k.1) := by
    have hy_sum : codewordToPoly y = ∑ k : Fin n₁, C (y k) * Polynomial.X ^ k.1 := by
      change (∑ k : Fin n₁, Polynomial.monomial k.1 (y k)) = _
      refine Finset.sum_congr rfl fun k _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hz_sum : (codewordToPoly z).comp (X ^ n₁) =
        ∑ j : Fin n₂, C (z j) * Polynomial.X ^ (j.1 * n₁) := by
      change (∑ j : Fin n₂, Polynomial.monomial j.1 (z j)).comp (X ^ n₁) = _
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm n₁ j.1]
    dsimp only [V]
    rw [hy_sum, hz_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, pow_add]; ring
  have hdeg : V.degree < ((n₁ * n₂ : ℕ) : WithBot ℕ) := by
    rw [hV_sum]
    have hterm_deg : ∀ k : Fin n₁, ∀ j : Fin n₂,
        (C (y k * z j) * Polynomial.X ^ (j.1 * n₁ + k.1)).degree <
          ((n₁ * n₂ : ℕ) : WithBot ℕ) := fun k j ↦
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
        (Nat.cast_lt.mpr (by nlinarith [j.isLt, k.isLt]))
    have hsum_k : ∀ k : Fin n₁, (∑ j : Fin n₂,
        C (y k * z j) * Polynomial.X ^ (j.1 * n₁ + k.1)).degree <
          ((n₁ * n₂ : ℕ) : WithBot ℕ) := fun k ↦ by
      induction (Finset.univ : Finset (Fin n₂)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe _
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hterm_deg k j) ih)
    induction (Finset.univ : Finset (Fin n₁)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe _
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hsum_k k) ih)
  have hcoeff : ∀ k : Fin n₁, ∀ j : Fin n₂,
      polyToCodeword (n₁ * n₂) V ⟨j.1 * n₁ + k.1, by nlinarith [j.isLt, k.isLt]⟩ =
        y k * z j := by
    intro k j
    change V.coeff (j.1 * n₁ + k.1) = y k * z j
    rw [hV_sum]
    have hmap := map_sum (Polynomial.lcoeff GF4 (j.1 * n₁ + k.1))
      (fun k' : Fin n₁ ↦ ∑ j' : Fin n₂, C (y k' * z j') * Polynomial.X ^ (j'.1 * n₁ + k'.1))
      Finset.univ
    simp only [Polynomial.lcoeff_apply] at hmap
    rw [hmap, Finset.sum_eq_single k]
    · have hmap2 := map_sum (Polynomial.lcoeff GF4 (j.1 * n₁ + k.1))
        (fun j' : Fin n₂ ↦ C (y k * z j') * Polynomial.X ^ (j'.1 * n₁ + k.1)) Finset.univ
      simp only [Polynomial.lcoeff_apply] at hmap2
      rw [hmap2, Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro j' _ hj'
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with heq
        · exfalso; apply hj'; exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn₁ (by omega))
        · rfl
      · intro hj'; exact False.elim (hj' (Finset.mem_univ _))
    · intro k' _ hk'
      have hmap2 := map_sum (Polynomial.lcoeff GF4 (j.1 * n₁ + k.1))
        (fun j' : Fin n₂ ↦ C (y k' * z j') * Polynomial.X ^ (j'.1 * n₁ + k'.1)) Finset.univ
      simp only [Polynomial.lcoeff_apply] at hmap2
      rw [hmap2]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · exfalso
        apply hk'
        have hmod := congrArg (· % n₁) heq
        rw [mul_comm j.1 n₁, mul_comm j'.1 n₁, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at hmod
        exact Fin.ext hmod.symm
      · rfl
    · intro hk'; exact False.elim (hk' (Finset.mem_univ _))
  have hwt : hammingNorm (polyToCodeword (n₁ * n₂) V) = hammingNorm y * hammingNorm z := by
    rw [hammingNorm_stridedSlice_sum hn₁]
    have hslice_wt : ∀ k : Fin n₁,
        hammingNorm (stridedSlice n₁ n₂ (polyToCodeword (n₁ * n₂) V) k) =
          if y k ≠ 0 then hammingNorm z else 0 := by
      intro k
      have hvec : stridedSlice n₁ n₂ (polyToCodeword (n₁ * n₂) V) k = y k • z := by
        ext j; dsimp only [stridedSlice]; exact hcoeff k j
      rw [hvec]
      by_cases hyk : y k = 0
      · simp [hyk]
      · simp only [hyk, ne_eq, not_false_eq_true, ↓reduceIte, hammingNorm]
        congr 1
        ext j
        simp [hyk]
    simp_rw [hslice_wt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rfl
  exact ⟨hdeg, hcoeff, hwt⟩

/-- **Theorem `\ref{T:3.1}` Part (1) (Bounds)**: Let `(T₀, T₁, T₂)` and `(U₀, U₁, U₂)` be
`μ_{-2}`-splittings of `Ω_a(n₁)` and `Ω_a(n₂)` with `|U₀| = 1`, and let `(S₀, S₁, S₂)` be their
extended splitting of `Ω_a(n₁ * n₂)`. Then for the corresponding odd-like duadic codes `C₁`, `C₂`,
`C` and even-like subcodes `D₁`, `D₂`, `D`: `d_o(C₁) * d(C₂) ≤ d_o(C) ≤ d_o(C₁) * d_o(C₂)`. -/
theorem oddLikeMinDist_extSplit_bounds {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsSplitting n₁ a T₀ T₁ T₂ (-2)) (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hU₀_card : U₀.card = 1)
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    let hS := (extSplit_isSplitting_of_card_eq_one hn₁ hn₂ a (Or.inl hT) hU hU₀_card).1
    let hβ₁ := isConstacyclicRoot_pow_right hn₂.pos hδ
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    let C₁ := cyclicCodeOfGenPoly n₁ (genPolyOfSet hn₁.pos a hβ₁ hT.isUnion_S₁)
    let D₁ := cyclicCodeOfGenPoly n₁ (genPolyOfSet hn₁.pos a hβ₁
      (isCyclotomicUnion_union hT.isUnion_S₁ hT.isUnion_X))
    let C₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁)
    let D₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂
      (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X))
    let C := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
      hS.isUnion_S₁)
    let D := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
      (isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X))
    oddLikeMinWeight C₁ D₁ *
        (let _ := Classical.decEq GF4; (C₂ : Set (Fin n₂ → GF4)).hammingMinDist) ≤
      oddLikeMinWeight C D ∧
    oddLikeMinWeight C D ≤ oddLikeMinWeight C₁ D₁ * oddLikeMinWeight C₂ D₂ := by
  classical
  intro hS hβ₁ hβ₂ C₁ D₁ C₂ D₂ C D
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hcop3 := coprime_three_of_splitting_card_eq_one hn₂ a hU hU₀_card
  have hU₀_eq : U₀ = {extBaseU0 a n₂} := by
    have hu0 := extBaseU0_mem_of_splitting hn₂ a hU hcop3
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu0)
      (by rw [Finset.card_singleton, hU₀_card])).symm
  have hβ_u0 : ((δ ^ n₁) ^ (extBaseU0 a n₂).val) =
      algebraMap GF4 K ((a : GF4) ^ extShiftCoeff a n₂) := by
    have hmod : (extBaseU0 a n₂).val ≡ extShiftCoeff a n₂ * n₂ [MOD orderOf a * n₂] := by
      rw [extBaseU0_def, ZMod.val_natCast]
      exact Nat.mod_modEq _ _
    rw [pow_eq_pow_of_modEq hβ₂.1.pow_eq_one hmod, ← pow_mul,
      show n₁ * (extShiftCoeff a n₂ * n₂) = (n₁ * n₂) * extShiftCoeff a n₂ by ring,
      pow_mul, hδ.2, map_pow]
  let u₀ : GF4 := (a : GF4) ^ extShiftCoeff a n₂
  let hT₁₀ := isCyclotomicUnion_union hT.isUnion_S₁ hT.isUnion_X
  let f := genPolyOfSet hn₁.pos a hβ₁ hT.isUnion_S₁
  let fD := genPolyOfSet hn₁.pos a hβ₁ hT₁₀
  let f_S := if orderOf a = 1 ∨ n₂ % 3 = 1 then f else f.map (frobenius GF4 2)
  let fD_S := if orderOf a = 1 ∨ n₂ % 3 = 1 then fD else fD.map (frobenius GF4 2)
  let C₁' := cyclicCodeOfGenPoly n₁ f_S
  let D₁' := cyclicCodeOfGenPoly n₁ fD_S
  have hdo_C₁' : oddLikeMinWeight C₁' D₁' = oddLikeMinWeight C₁ D₁ := by
    dsimp only [C₁', D₁', f_S, fD_S]
    split_ifs
    · rfl
    · exact (frobenius_map_preserves_weights f fD).2
  have hf_eq : genPolyOfSet hn_odd.pos a hδ (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT.isUnion_S₁) =
      f_S := genPolyOfSet_extLiftT hn₁ hn₂ a hδ hT.isUnion_S₁
  have hfD_eq : genPolyOfSet hn_odd.pos a hδ (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT₁₀) =
      fD_S := genPolyOfSet_extLiftT hn₁ hn₂ a hδ hT₁₀
  have hy_eval_slice : ∀ (v : Fin (n₁ * n₂) → GF4) (i : ZMod (orderOf a * n₁)),
      i ∈ omegaSet n₁ (orderOf a) →
      let y : Fin n₁ → GF4 := fun k ↦ (codewordToPoly (stridedSlice n₁ n₂ v k)).eval u₀
      Polynomial.aeval (δ ^ (extLiftTMap n₁ n₂ a i).val) (codewordToPoly y) =
        Polynomial.aeval (δ ^ (extLiftTMap n₁ n₂ a i).val) (codewordToPoly v) := by
    intro v i hi y
    have hcast : (δ ^ (extLiftTMap n₁ n₂ a i).val) ^ n₁ = algebraMap GF4 K u₀ := by
      have hi_mod : (extLiftTMap n₁ n₂ a i).val ≡ (extBaseU0 a n₂).val [MOD orderOf a * n₂] := by
        have hz : ((extLiftTMap n₁ n₂ a i).val : ZMod (orderOf a * n₂)) =
            ((extBaseU0 a n₂).val : ZMod (orderOf a * n₂)) := by
          rw [← castHom_extLiftTMap hn₁.pos a hi, ZMod.castHom_apply, ZMod.cast_eq_val]
          simp only [ZMod.natCast_zmod_val]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      rw [← pow_mul, mul_comm _ n₁, pow_mul, pow_eq_pow_of_modEq hβ₂.1.pow_eq_one hi_mod, hβ_u0]
    rw [stridedSlice_poly_decomp v, TauCeti.aeval_codewordToPoly, hcast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Polynomial.aeval_algebraMap_apply]
    rfl
  have hlower : oddLikeMinWeight C₁ D₁ * (C₂ : Set (Fin n₂ → GF4)).hammingMinDist ≤
      oddLikeMinWeight C D := by
    rw [oddLikeMinWeight_def]
    refine le_csInf ?_ ?_
    · have hD_lt_C : D < C := by
        rw [lt_iff_le_and_ne]
        refine ⟨cyclicCodeOfGenPoly_antitone ?_, fun heq ↦ ?_⟩
        · rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
          exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
        · have hdim := congrArg (fun M : LinearCode GF4 (Fin (n₁ * n₂)) ↦ Module.finrank GF4 M)
            heq
          have hT2 := duadicCode_properties hn_odd a hS hδ
          rw [hT2.2.1.2.2.1, hT2.2.1.1] at hdim
          have hX_pos := hS.nonempty_X.card_pos
          have hX_le : (extSplitX n₁ n₂ a T₀).card ≤ n₁ * n₂ := by
            calc (extSplitX n₁ n₂ a T₀).card ≤ (omegaSet (n₁ * n₂) (orderOf a)).card :=
                  Finset.card_le_card (by rw [← hS.union_eq]; exact
                    Finset.subset_union_left.trans Finset.subset_union_left)
              _ = n₁ * n₂ := card_omegaSet hn_odd.pos a
          omega
      obtain ⟨v, hvC, hvD⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hD_lt_C.ne (le_antisymm hD_lt_C.le hle))
      exact ⟨hammingNorm v, v, hvC, hvD, rfl⟩
    · rintro d ⟨v, hvC, hvD, rfl⟩
      have hv_eval : ∀ x ∈ extSplitSet n₁ n₂ a T₁ U₁,
          Polynomial.aeval (δ ^ x.val) (codewordToPoly v) = 0 :=
        (mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ hS.isUnion_S₁ v).mp hvC
      have hslice_C₂ : ∀ k : Fin n₁, stridedSlice n₁ n₂ v k ∈ C₂ := fun k ↦
        stridedSlice_mem_of_extLiftU hn₁ hn₂ a hδ hU.isUnion_S₁
          (fun x hx ↦ hv_eval x (Finset.mem_union_right _ hx)) k
      let y : Fin n₁ → GF4 := fun k ↦ (codewordToPoly (stridedSlice n₁ n₂ v k)).eval u₀
      have hT_sub : T₀ ∪ T₁ ⊆ omegaSet n₁ (orderOf a) := by
        rw [← hT.union_eq]
        exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
          (Finset.subset_union_right.trans Finset.subset_union_left)
      have hy_C₁' : y ∈ C₁' := by
        change y ∈ cyclicCodeOfGenPoly n₁ f_S
        rw [← hf_eq, mem_cyclicCodeOfGenPoly]
        have heval_T₁ : ∀ s ∈ extLiftT n₁ n₂ a T₁,
            Polynomial.aeval (δ ^ s.val) (codewordToPoly y) = 0 := by
          intro s hs
          rw [extLiftT_def, Finset.mem_image] at hs
          obtain ⟨i, hiT₁, rfl⟩ := hs
          rw [hy_eval_slice v i (hT_sub (Finset.mem_union_right _ hiT₁))]
          exact hv_eval _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiT₁))
        rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet]
        have hprod_eq : (∏ s ∈ extLiftT n₁ n₂ a T₁, (X - Polynomial.C (δ ^ s.val))) =
            (Multiset.map (fun b : K ↦ X - Polynomial.C b)
              ((extLiftT n₁ n₂ a T₁).val.map fun s : ZMod (orderOf a * (n₁ * n₂)) ↦
                δ ^ s.val)).prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
        have hnodup : (Multiset.map (fun s : ZMod (orderOf a * (n₁ * n₂)) ↦ δ ^ s.val)
            (extLiftT n₁ n₂ a T₁).val).Nodup :=
          Multiset.Nodup.map_on (fun _ _ _ _ h ↦ ZMod.pow_val_injective hδ.1 h)
            (extLiftT n₁ n₂ a T₁).nodup
        by_cases hy0 : (codewordToPoly y).map (algebraMap GF4 K) = 0
        · rw [hy0]; exact dvd_zero _
        · rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hy0, Multiset.le_iff_subset hnodup]
          intro b hb
          obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hb
          rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
          exact heval_T₁ s hs
      have hy_not_D₁' : y ∉ D₁' := by
        intro hyD
        change y ∈ cyclicCodeOfGenPoly n₁ fD_S at hyD
        rw [← hfD_eq, mem_cyclicCodeOfGenPoly] at hyD
        apply hvD
        rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ]
        intro s hs
        rcases Finset.mem_union.mp hs with hs₁ | hs₀
        · exact hv_eval s hs₁
        · rw [extSplitX_def, extLiftT_def, Finset.mem_image] at hs₀
          obtain ⟨i, hiT₀, rfl⟩ := hs₀
          rw [← hy_eval_slice v i (hT_sub (Finset.mem_union_left _ hiT₀))]
          have hdvd : (∏ x ∈ extLiftT n₁ n₂ a (T₁ ∪ T₀), (X - Polynomial.C (δ ^ x.val))) ∣
              (codewordToPoly y).map (algebraMap GF4 K) := by
            rw [← map_genPolyOfSet hn_odd.pos a hδ (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT₁₀)]
            exact (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr hyD
          have hmem_s : extLiftTMap n₁ n₂ a i ∈ extLiftT n₁ n₂ a (T₁ ∪ T₀) :=
            Finset.mem_image_of_mem _ (Finset.mem_union_right _ hiT₀)
          have hroot : (X - Polynomial.C (δ ^ (extLiftTMap n₁ n₂ a i).val)) ∣
              (codewordToPoly y).map (algebraMap GF4 K) :=
            dvd_trans (Finset.dvd_prod_of_mem
              (fun x : ZMod (orderOf a * (n₁ * n₂)) ↦ X - Polynomial.C (δ ^ x.val)) hmem_s) hdvd
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
            ← aeval_def] at hroot
          exact hroot
      have hy_wt_ge : oddLikeMinWeight C₁ D₁ ≤ hammingNorm y := by
        rw [← hdo_C₁', oddLikeMinWeight_def]
        exact Nat.sInf_le ⟨y, hy_C₁', hy_not_D₁', rfl⟩
      have hslice_ge : ∀ k : Fin n₁, y k ≠ 0 →
          (C₂ : Set (Fin n₂ → GF4)).hammingMinDist ≤ hammingNorm (stridedSlice n₁ n₂ v k) := by
        intro k hyk
        have hnz : stridedSlice n₁ n₂ v k ≠ 0 := by
          intro h0
          apply hyk
          dsimp only [y]
          rw [h0, map_zero, Polynomial.eval_zero]
        exact Set.hammingMinDist_le_hammingNorm C₂.zero_mem (hslice_C₂ k) hnz
      calc oddLikeMinWeight C₁ D₁ * (C₂ : Set (Fin n₂ → GF4)).hammingMinDist
          ≤ hammingNorm y * (C₂ : Set (Fin n₂ → GF4)).hammingMinDist :=
            Nat.mul_le_mul_right _ hy_wt_ge
        _ = ∑ _ ∈ Finset.univ.filter (fun k : Fin n₁ ↦ y k ≠ 0),
              (C₂ : Set (Fin n₂ → GF4)).hammingMinDist := by
            rw [hammingNorm, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ y k ≠ 0),
              hammingNorm (stridedSlice n₁ n₂ v k) :=
            Finset.sum_le_sum fun k hk ↦ hslice_ge k (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k : Fin n₁, hammingNorm (stridedSlice n₁ n₂ v k) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = hammingNorm v := (hammingNorm_stridedSlice_sum hn₁.pos v).symm
  have hupper : oddLikeMinWeight C D ≤ oddLikeMinWeight C₁ D₁ * oddLikeMinWeight C₂ D₂ := by
    have hnonempty₁' : {d : ℕ | ∃ y ∈ C₁', y ∉ D₁' ∧ hammingNorm y = d}.Nonempty := by
      have hD₁_lt_C₁ : D₁ < C₁ := by
        rw [lt_iff_le_and_ne]
        refine ⟨cyclicCodeOfGenPoly_antitone ?_, fun heq ↦ ?_⟩
        · rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
          exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
        · have hdim := congrArg (fun M : LinearCode GF4 (Fin n₁) ↦ Module.finrank GF4 M) heq
          have hT2 := duadicCode_properties hn₁ a hT hβ₁
          rw [hT2.2.1.2.2.1, hT2.2.1.1] at hdim
          have hX_pos := hT.nonempty_X.card_pos
          have hX_le : T₀.card ≤ n₁ := by
            calc T₀.card ≤ (omegaSet n₁ (orderOf a)).card := Finset.card_le_card (by
                  rw [← hT.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
              _ = n₁ := card_omegaSet hn₁.pos a
          omega
      obtain ⟨y₀, hy₀C, hy₀D⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hD₁_lt_C₁.ne (le_antisymm hD₁_lt_C₁.le hle))
      by_cases hc : orderOf a = 1 ∨ n₂ % 3 = 1
      · refine ⟨hammingNorm y₀, y₀, ?_, ?_, rfl⟩
        · dsimp only [C₁', f_S]; simp only [hc, ↓reduceIte]; exact hy₀C
        · dsimp only [D₁', fD_S]; simp only [hc, ↓reduceIte]; exact hy₀D
      · refine ⟨hammingNorm (frobCodewordEquiv n₁ y₀), frobCodewordEquiv n₁ y₀, ?_, ?_, rfl⟩
        · dsimp only [C₁', f_S]; simp only [hc, ↓reduceIte]
          exact (mem_cyclicCodeOfGenPoly_map_frobenius_iff f y₀).mpr hy₀C
        · dsimp only [D₁', fD_S]; simp only [hc, ↓reduceIte]
          exact fun hD ↦ hy₀D ((mem_cyclicCodeOfGenPoly_map_frobenius_iff fD y₀).mp hD)
    have hnonempty₂ : {d : ℕ | ∃ z ∈ C₂, z ∉ D₂ ∧ hammingNorm z = d}.Nonempty := by
      have hD₂_lt_C₂ : D₂ < C₂ := by
        rw [lt_iff_le_and_ne]
        refine ⟨cyclicCodeOfGenPoly_antitone ?_, fun heq ↦ ?_⟩
        · rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
          exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
        · have hdim := congrArg (fun M : LinearCode GF4 (Fin n₂) ↦ Module.finrank GF4 M) heq
          have hT2 := duadicCode_properties hn₂ a hU hβ₂
          rw [hT2.2.1.2.2.1, hT2.2.1.1] at hdim
          have hX_pos := hU.nonempty_X.card_pos
          have hX_le : U₀.card ≤ n₂ := by
            calc U₀.card ≤ (omegaSet n₂ (orderOf a)).card := Finset.card_le_card (by
                  rw [← hU.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
              _ = n₂ := card_omegaSet hn₂.pos a
          omega
      obtain ⟨z₀, hz₀C, hz₀D⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hD₂_lt_C₂.ne (le_antisymm hD₂_lt_C₂.le hle))
      exact ⟨hammingNorm z₀, z₀, hz₀C, hz₀D, rfl⟩
    obtain ⟨y, hyC₁', hyD₁', hy_wt⟩ := Nat.sInf_mem hnonempty₁'
    obtain ⟨z, hzC₂, hzD₂, hz_wt⟩ := Nat.sInf_mem hnonempty₂
    let V : GF4[X] := codewordToPoly y * (codewordToPoly z).comp (X ^ n₁)
    obtain ⟨hV_deg, _, hV_wt⟩ := prod_word_eval_coeff hn₁.pos y z
    let v := polyToCodeword (n₁ * n₂) V
    have hvC : v ∈ C := by
      change v ∈ cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ hS.isUnion_S₁)
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hV_deg]
      have hg_eq := genPolyOfSet_extSplitSet hn₁ hn₂ a hδ hT.isUnion_S₁ hU.isUnion_S₁
        (by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hsub1 : T₁ ⊆ omegaSet n₁ (orderOf a) := by
            rw [← hT.union_eq]
            exact Finset.subset_union_right.trans Finset.subset_union_left
          have hcast_eq := castHom_mem_extLiftT hn₁.pos a hsub1 hw1
          rw [mem_extLiftU_iff hn₁.pos hn₂.pos, hcast_eq] at hw2
          exact Finset.disjoint_left.mp hU.disjoint_XS₁
            (hU₀_eq ▸ Finset.mem_singleton_self _) hw2)
      have hg_eq' : genPolyOfSet hn_odd.pos a hδ hS.isUnion_S₁ =
          f_S * (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁).comp (X ^ n₁) := by
        dsimp only at hg_eq
        rw [← hg_eq]
        apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
        rw [map_genPolyOfSet, map_genPolyOfSet, extSplitSet_def]
      have hfdvd : f_S ∣ codewordToPoly y := mem_cyclicCodeOfGenPoly.mp hyC₁'
      have hedvd : genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁ ∣ codewordToPoly z :=
        mem_cyclicCodeOfGenPoly.mp hzC₂
      have hecomp : (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁).comp (X ^ n₁) ∣
          (codewordToPoly z).comp (X ^ n₁) := by
        obtain ⟨q, hq⟩ := hedvd
        exact ⟨q.comp (X ^ n₁), by rw [hq, Polynomial.mul_comp]⟩
      rw [hg_eq']
      exact mul_dvd_mul hfdvd hecomp
    have hv_not_D : v ∉ D := by
      intro hvD
      have hsubD : ∃ s ∈ extLiftT n₁ n₂ a T₀,
          Polynomial.aeval (δ ^ s.val) (codewordToPoly v) ≠ 0 := by
        have hy_odd : ∃ i₀ ∈ T₀,
            Polynomial.aeval (δ ^ (extLiftTMap n₁ n₂ a i₀).val) (codewordToPoly y) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hyD₁'
          change y ∈ cyclicCodeOfGenPoly n₁ fD_S
          rw [← hfD_eq, mem_cyclicCodeOfGenPoly]
          rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet]
          have hT₁_ev : ∀ i ∈ T₁,
              Polynomial.aeval (δ ^ (extLiftTMap n₁ n₂ a i).val) (codewordToPoly y) = 0 := by
            intro i hi
            have hdvd : (∏ x ∈ extLiftT n₁ n₂ a T₁, (X - Polynomial.C (δ ^ x.val))) ∣
                (codewordToPoly y).map (algebraMap GF4 K) := by
              rw [← map_genPolyOfSet hn_odd.pos a hδ
                (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT.isUnion_S₁), hf_eq]
              exact (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr
                (mem_cyclicCodeOfGenPoly.mp hyC₁')
            have hmem := Finset.mem_image_of_mem (extLiftTMap n₁ n₂ a) hi
            have hr := dvd_trans (Finset.dvd_prod_of_mem
              (fun x : ZMod (orderOf a * (n₁ * n₂)) ↦ X - Polynomial.C (δ ^ x.val)) hmem) hdvd
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
              ← aeval_def] at hr
            exact hr
          have hprod_eq : (∏ x ∈ extLiftT n₁ n₂ a (T₁ ∪ T₀), (X - Polynomial.C (δ ^ x.val))) =
              (Multiset.map (fun b : K ↦ X - Polynomial.C b)
                ((extLiftT n₁ n₂ a (T₁ ∪ T₀)).val.map
                  fun x : ZMod (orderOf a * (n₁ * n₂)) ↦ δ ^ x.val)).prod := by
            rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
          have hnodup : (Multiset.map (fun x : ZMod (orderOf a * (n₁ * n₂)) ↦ δ ^ x.val)
              (extLiftT n₁ n₂ a (T₁ ∪ T₀)).val).Nodup :=
            Multiset.Nodup.map_on (fun _ _ _ _ h ↦ ZMod.pow_val_injective hδ.1 h)
              (extLiftT n₁ n₂ a (T₁ ∪ T₀)).nodup
          by_cases hy0 : (codewordToPoly y).map (algebraMap GF4 K) = 0
          · rw [hy0]; exact dvd_zero _
          · rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hy0,
              Multiset.le_iff_subset hnodup]
            intro b hb
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hb
            rw [Finset.mem_val, extLiftT_def, Finset.mem_image] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
            rcases Finset.mem_union.mp hi with hi₁ | hi₀
            · exact hT₁_ev i hi₁
            · exact hall i hi₀
        have hz_odd : Polynomial.aeval ((δ ^ n₁) ^ (extBaseU0 a n₂).val) (codewordToPoly z) ≠ 0 :=
          by
          intro h0
          apply hzD₂
          rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ₂]
          intro u hu
          rcases Finset.mem_union.mp hu with hu₁ | hu₀
          · exact (mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ₂ hU.isUnion_S₁ z).mp
              hzC₂ u hu₁
          · rw [hU₀_eq, Finset.mem_singleton] at hu₀; rw [hu₀]; exact h0
        obtain ⟨i₀, hi₀, hy_ne⟩ := hy_odd
        refine ⟨extLiftTMap n₁ n₂ a i₀, Finset.mem_image_of_mem _ hi₀, ?_⟩
        rw [codewordToPoly_polyToCodeword_of_degree_lt hV_deg]
        rw [map_mul, Polynomial.aeval_comp, map_pow, aeval_X]
        have hi₀_omega : i₀ ∈ omegaSet n₁ (orderOf a) := by
          rw [← hT.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hi₀)
        have hpow_u0 : (δ ^ (extLiftTMap n₁ n₂ a i₀).val) ^ n₁ =
            (δ ^ n₁) ^ (extBaseU0 a n₂).val := by
          have hmod : (extLiftTMap n₁ n₂ a i₀).val ≡ (extBaseU0 a n₂).val [MOD orderOf a * n₂] := by
            have hz : ((extLiftTMap n₁ n₂ a i₀).val : ZMod (orderOf a * n₂)) =
                ((extBaseU0 a n₂).val : ZMod (orderOf a * n₂)) := by
              rw [← castHom_extLiftTMap hn₁.pos a hi₀_omega, ZMod.castHom_apply,
                ZMod.cast_eq_val]
              simp only [ZMod.natCast_zmod_val]
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
          rw [← pow_mul, mul_comm _ n₁, pow_mul]
          exact pow_eq_pow_of_modEq hβ₂.1.pow_eq_one hmod
        rw [hpow_u0]
        exact mul_ne_zero hy_ne hz_odd
      obtain ⟨s, hs₀, hs_ne⟩ := hsubD
      have hv_all := (mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ
        (isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X) v).mp hvD
      exact hs_ne (hv_all s (Finset.mem_union_right _ (by rw [extSplitX_def]; exact hs₀)))
    calc oddLikeMinWeight C D
        ≤ hammingNorm v := by
          rw [oddLikeMinWeight_def]; exact Nat.sInf_le ⟨v, hvC, hv_not_D, rfl⟩
      _ = hammingNorm y * hammingNorm z := hV_wt
      _ = oddLikeMinWeight C₁ D₁ * oddLikeMinWeight C₂ D₂ := by
          rw [hy_wt, hz_wt, ← hdo_C₁', oddLikeMinWeight_def, oddLikeMinWeight_def]
  exact ⟨hlower, hupper⟩

/-- **Theorem `\ref{T:3.1}` Part (1) (Equality when `Q₂` is non-degenerate)**: Under the hypotheses
of `oddLikeMinDist_extSplit_bounds`, if `d(C₂) = d_o(C₂)`, then
`d_o(C) = d_o(C₁) * d_o(C₂)`. -/
theorem oddLikeMinDist_extSplit_eq {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsSplitting n₁ a T₀ T₁ T₂ (-2)) (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hU₀_card : U₀.card = 1)
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ)
    (hndeg :
      (let _ := Classical.decEq GF4;
        (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a (isConstacyclicRoot_pow_left hn₁.pos hδ)
          hU.isUnion_S₁) : Set (Fin n₂ → GF4)).hammingMinDist) =
        oddLikeMinWeight
          (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a (isConstacyclicRoot_pow_left hn₁.pos hδ)
            hU.isUnion_S₁))
          (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a (isConstacyclicRoot_pow_left hn₁.pos hδ)
            (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X)))) :
    let hS := (extSplit_isSplitting_of_card_eq_one hn₁ hn₂ a (Or.inl hT) hU hU₀_card).1
    let hβ₁ := isConstacyclicRoot_pow_right hn₂.pos hδ
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    let C₁ := cyclicCodeOfGenPoly n₁ (genPolyOfSet hn₁.pos a hβ₁ hT.isUnion_S₁)
    let D₁ := cyclicCodeOfGenPoly n₁ (genPolyOfSet hn₁.pos a hβ₁
      (isCyclotomicUnion_union hT.isUnion_S₁ hT.isUnion_X))
    let C₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁)
    let D₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂
      (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X))
    let C := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
      hS.isUnion_S₁)
    let D := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
      (isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X))
    oddLikeMinWeight C D = oddLikeMinWeight C₁ D₁ * oddLikeMinWeight C₂ D₂ := by
  classical
  have hb := oddLikeMinDist_extSplit_bounds hn₁ hn₂ a hT hU hU₀_card hδ
  dsimp only at hb ⊢
  rw [hndeg] at hb
  exact le_antisymm hb.2 hb.1

private lemma mem_preimageLiftCode_iff_slices {K : Type*} [Field K] [Algebra GF4 K]
    [Algebra.IsAlgebraic GF4 K] {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) {U : Finset (ZMod (orderOf a * n₂))}
    (hU : IsCyclotomicUnion (orderOf a * n₂) U) (v : Fin (n₁ * n₂) → GF4) :
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    v ∈ cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
        (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU)) ↔
      ∀ k : Fin n₁, stridedSlice n₁ n₂ v k ∈
        cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU) := by
  intro hβ₂
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  constructor
  · intro hv k
    exact stridedSlice_mem_of_extLiftU hn₁ hn₂ a hδ hU
      ((mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ
        (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU) v).mp hv) k
  · intro hslices
    rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ]
    intro s hs
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hs
    let u := ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) s
    have hmod : s.val ≡ u.val [MOD orderOf a * n₂] := by
      have hz : ((s.val : ℕ) : ZMod (orderOf a * n₂)) = ((u.val : ℕ) : ZMod (orderOf a * n₂)) := by
        dsimp only [u]; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have hpow : (δ ^ s.val) ^ n₁ = (δ ^ n₁) ^ u.val := by
      rw [← pow_mul, mul_comm s.val n₁, pow_mul]
      exact pow_eq_pow_of_modEq hβ₂.1.pow_eq_one hmod
    rw [stridedSlice_poly_decomp v, hpow]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := (mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ₂ hU (stridedSlice n₁ n₂ v k)).mp
      (hslices k) u hs
    rw [hk, mul_zero]

private lemma expandCodeword_mem_preimageLift_iff {K : Type*} [Field K] [Algebra GF4 K]
    [Algebra.IsAlgebraic GF4 K] {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) {δ : K}
    (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) {U : Finset (ZMod (orderOf a * n₂))}
    (hU : IsCyclotomicUnion (orderOf a * n₂) U) (z : Fin n₂ → GF4) :
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    expandCodeword n₁ n₂ z ∈ cyclicCodeOfGenPoly (n₁ * n₂)
        (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ
          (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU)) ↔
      z ∈ cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU) := by
  intro hβ₂
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ,
    mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ₂,
    codewordToPoly_expandCodeword hn₁.pos]
  constructor
  · intro hexp u hu
    let s := extLiftUMap n₁ n₂ a u 0
    have hs_mem : s ∈ extLiftU n₁ n₂ a U := by
      rw [extLiftU_def, Finset.mem_image]
      exact ⟨(u, 0), Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr hn₁.pos⟩, rfl⟩
    have hlt : u.val < orderOf a * (n₁ * n₂) := by
      have := u.val_lt
      calc u.val < orderOf a * n₂ := this
        _ ≤ n₁ * (orderOf a * n₂) := Nat.le_mul_of_pos_left _ hn₁.pos
        _ = orderOf a * (n₁ * n₂) := by ring
    have hs_val : s.val = u.val := by
      dsimp only [s]; rw [extLiftUMap_def, zero_mul, add_zero, ZMod.val_natCast_of_lt hlt]
    have hres := hexp s hs_mem
    rwa [Polynomial.aeval_comp, map_pow, aeval_X, ← pow_mul, mul_comm s.val n₁, pow_mul, hs_val]
      at hres
  · intro hz s hs
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hs
    let u := ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) s
    have hmod : s.val ≡ u.val [MOD orderOf a * n₂] := by
      have hz' : ((s.val : ℕ) : ZMod (orderOf a * n₂)) = ((u.val : ℕ) : ZMod (orderOf a * n₂)) := by
        dsimp only [u]; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz'
    have hpow : (δ ^ s.val) ^ n₁ = (δ ^ n₁) ^ u.val := by
      rw [← pow_mul, mul_comm s.val n₁, pow_mul]
      exact pow_eq_pow_of_modEq hβ₂.1.pow_eq_one hmod
    rw [Polynomial.aeval_comp, map_pow, aeval_X, hpow]
    exact hz u hs

/-- For any `μ_{-2}`-splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` (of arbitrary fixed-set size `|U₀|`),
the preimage-lifted defining sets `extLiftU n₁ n₂ a U₀` and `extLiftU n₁ n₂ a U₁` preserve
classical minimum distance `d(C) = d(C₂)`, even-like minimum distance `d(D) = d(D₂)`, and
odd-like minimum weight `d_o(C) = d_o(C₂)`. -/
theorem preimageLift_weights_eq {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))} {b : ℤ}
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b)
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    let hS₀ := isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_X
    let hS₁ := isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_S₁
    let hS₁₀ := isCyclotomicUnion_union hS₁ hS₀
    let hU₁₀ := isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X
    let C := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ hS₁)
    let D := cyclicCodeOfGenPoly (n₁ * n₂)
      (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ hS₁₀)
    let C₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁)
    let D₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU₁₀)
    (let _ := Classical.decEq GF4; (C : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist) =
      (let _ := Classical.decEq GF4; (C₂ : Set (Fin n₂ → GF4)).hammingMinDist) ∧
    (let _ := Classical.decEq GF4; (D : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist) =
      (let _ := Classical.decEq GF4; (D₂ : Set (Fin n₂ → GF4)).hammingMinDist) ∧
    oddLikeMinWeight C D = oddLikeMinWeight C₂ D₂ := by
  classical
  intro hβ₂ hS₀ hS₁ hS₁₀ hU₁₀ C D C₂ D₂
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hexpand_union : extLiftU n₁ n₂ a (U₁ ∪ U₀) = extLiftU n₁ n₂ a U₁ ∪ extLiftU n₁ n₂ a U₀ := by
    ext x
    simp only [Finset.mem_union, mem_extLiftU_iff hn₁.pos hn₂.pos]
  have hD_gen_eq : genPolyOfSet hn_odd.pos a hδ hS₁₀ =
      genPolyOfSet hn_odd.pos a hδ (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU₁₀) := by
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [map_genPolyOfSet, map_genPolyOfSet, hexpand_union]
  have hD_eq : D = cyclicCodeOfGenPoly (n₁ * n₂)
      (genPolyOfSet hn_odd.pos a hδ (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU₁₀)) := by
    change cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ hS₁₀) = _
    rw [hD_gen_eq]
  have hU₁_sub : U₁ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hU₁₀_sub : U₁ ∪ U₀ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hD₂_ne : D₂ ≠ ⊥ := by
    intro hbot
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n₂) ↦ Module.finrank GF4 M) hbot
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ₂ hU₁₀_sub hU₁₀,
      finrank_bot GF4 (Fin n₂ → GF4)] at hdim
    have hsub_u2 : U₁ ∪ U₀ ⊆ omegaSet n₂ (orderOf a) \ U₂ := by
      refine Finset.subset_sdiff.mpr ⟨hU₁₀_sub, Finset.disjoint_union_left.mpr
        ⟨hU.disjoint_S₁S₂, hU.disjoint_XS₂⟩⟩
    have hU₂_sub : U₂ ⊆ omegaSet n₂ (orderOf a) := by
      rw [← hU.union_eq]; exact Finset.subset_union_right
    have hU₂_le : U₂.card ≤ n₂ := (Finset.card_le_card hU₂_sub).trans_eq (card_omegaSet hn₂.pos a)
    have hle := Finset.card_le_card hsub_u2
    rw [Finset.card_sdiff_of_subset hU₂_sub, card_omegaSet hn₂.pos a] at hle
    have hU₂_pos := hU.nonempty_S₂.card_pos
    omega
  have hC₂_ne : C₂ ≠ ⊥ := by
    intro hbot
    apply hD₂_ne
    exact le_antisymm (le_trans (cyclicCodeOfGenPoly_antitone (by
      rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)) (le_of_eq hbot)) bot_le
  have hminDist_aux : ∀ {U : Finset (ZMod (orderOf a * n₂))}
      (hU_union : IsCyclotomicUnion (orderOf a * n₂) U),
      cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU_union) ≠ ⊥ →
      (cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ
          (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU_union)) :
        Set (Fin (n₁ * n₂) → GF4)).hammingMinDist =
      (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU_union) :
        Set (Fin n₂ → GF4)).hammingMinDist := by
    intro U hU_union hA₂_ne
    let A := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ
      (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU_union))
    let A₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU_union)
    change (A : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist =
      (A₂ : Set (Fin n₂ → GF4)).hammingMinDist
    have hA₂_add : A₂.toAddSubgroup ≠ ⊥ := fun h ↦ hA₂_ne (Submodule.toAddSubgroup_injective h)
    have hA_ne : A ≠ ⊥ := by
      obtain ⟨z, hzA₂, hz_ne, _⟩ := Set.exists_hammingNorm_eq_hammingMinDist hA₂_add
      intro hbot
      have hexp := (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU_union z).mpr hzA₂
      change expandCodeword n₁ n₂ z ∈ A at hexp
      rw [hbot, Submodule.mem_bot] at hexp
      have hw0 : hammingNorm (expandCodeword n₁ n₂ z) = hammingNorm z :=
        hammingNorm_expandCodeword hn₁.pos z
      rw [hexp, hammingNorm_zero] at hw0
      exact hz_ne (hammingNorm_eq_zero.mp hw0.symm)
    have hA_add : A.toAddSubgroup ≠ ⊥ := fun h ↦ hA_ne (Submodule.toAddSubgroup_injective h)
    obtain ⟨v, hvA, hv_ne, hv_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hA_add
    obtain ⟨z, hzA₂, hz_ne, hz_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hA₂_add
    have hexp_mem := (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU_union z).mpr hzA₂
    have hexp_ne : expandCodeword n₁ n₂ z ≠ 0 := by
      intro h0
      have hw0 : hammingNorm (expandCodeword n₁ n₂ z) = hammingNorm z :=
        hammingNorm_expandCodeword hn₁.pos z
      rw [h0, hammingNorm_zero] at hw0
      exact hz_ne (hammingNorm_eq_zero.mp hw0.symm)
    have hle1 : (A : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist ≤
        (A₂ : Set (Fin n₂ → GF4)).hammingMinDist := by
      calc (A : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist
          ≤ hammingNorm (expandCodeword n₁ n₂ z) :=
            Set.hammingMinDist_le_hammingNorm A.zero_mem hexp_mem hexp_ne
        _ = hammingNorm z := hammingNorm_expandCodeword hn₁.pos z
        _ = (A₂ : Set (Fin n₂ → GF4)).hammingMinDist := hz_wt
    have hslice_nz : ∃ k : Fin n₁, stridedSlice n₁ n₂ v k ≠ 0 := by
      by_contra hall
      push Not at hall
      have hw0 : hammingNorm v = 0 := by
        have hsum := hammingNorm_stridedSlice_sum hn₁.pos v
        dsimp only at hsum
        rw [hsum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hall k, hammingNorm_zero]
      exact hv_ne (hammingNorm_eq_zero.mp hw0)
    obtain ⟨k, hk_ne⟩ := hslice_nz
    have hk_mem := (mem_preimageLiftCode_iff_slices hn₁ hn₂ a hδ hU_union v).mp hvA k
    have hle2 : (A₂ : Set (Fin n₂ → GF4)).hammingMinDist ≤
        (A : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist := by
      calc (A₂ : Set (Fin n₂ → GF4)).hammingMinDist
          ≤ hammingNorm (stridedSlice n₁ n₂ v k) :=
            Set.hammingMinDist_le_hammingNorm A₂.zero_mem hk_mem hk_ne
        _ ≤ ∑ j : Fin n₁, hammingNorm (stridedSlice n₁ n₂ v j) :=
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le (hammingNorm (stridedSlice n₁ n₂ v j)))
              (Finset.mem_univ k)
        _ = hammingNorm v := (hammingNorm_stridedSlice_sum hn₁.pos v).symm
        _ = (A : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist := hv_wt
    exact le_antisymm hle1 hle2
  have hdist_C : (C : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist =
      (C₂ : Set (Fin n₂ → GF4)).hammingMinDist :=
    hminDist_aux hU.isUnion_S₁ hC₂_ne
  have hdist_D : (D : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist =
      (D₂ : Set (Fin n₂ → GF4)).hammingMinDist := by
    rw [hD_eq]
    exact hminDist_aux hU₁₀ hD₂_ne
  have hdo_le1 : oddLikeMinWeight C D ≤ oddLikeMinWeight C₂ D₂ := by
    have hD₂_lt_C₂ : D₂ < C₂ := by
      rw [lt_iff_le_and_ne]
      refine ⟨cyclicCodeOfGenPoly_antitone ?_, fun heq ↦ ?_⟩
      · rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
        exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
      · have hdim := congrArg (fun M : LinearCode GF4 (Fin n₂) ↦ Module.finrank GF4 M) heq
        rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ₂ hU₁₀_sub hU₁₀,
          finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ₂ hU₁_sub hU.isUnion_S₁,
          Finset.card_union_of_disjoint hU.disjoint_XS₁.symm] at hdim
        have hX_pos := hU.nonempty_X.card_pos
        have hsum_le : U₁.card + U₀.card ≤ n₂ := by
          rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁.symm]
          calc (U₁ ∪ U₀).card ≤ (omegaSet n₂ (orderOf a)).card := Finset.card_le_card hU₁₀_sub
            _ = n₂ := card_omegaSet hn₂.pos a
        omega
    have hnonempty₂ : {d : ℕ | ∃ z ∈ C₂, z ∉ D₂ ∧ hammingNorm z = d}.Nonempty := by
      obtain ⟨z₀, hz₀C, hz₀D⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hD₂_lt_C₂.ne (le_antisymm hD₂_lt_C₂.le hle))
      exact ⟨hammingNorm z₀, z₀, hz₀C, hz₀D, rfl⟩
    obtain ⟨z, hzC, hzD, hz_wt⟩ := Nat.sInf_mem hnonempty₂
    have hexp_C : expandCodeword n₁ n₂ z ∈ C :=
      (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU.isUnion_S₁ z).mpr hzC
    have hexp_nD : expandCodeword n₁ n₂ z ∉ D := fun hmem ↦ hzD (by
      rw [hD_eq] at hmem
      exact (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU₁₀ z).mp hmem)
    have hwz : hammingNorm (expandCodeword n₁ n₂ z) = hammingNorm z :=
      hammingNorm_expandCodeword hn₁.pos z
    rw [oddLikeMinWeight_def, oddLikeMinWeight_def, ← hz_wt, ← hwz]
    exact Nat.sInf_le ⟨expandCodeword n₁ n₂ z, hexp_C, hexp_nD, rfl⟩
  have hdo_le2 : oddLikeMinWeight C₂ D₂ ≤ oddLikeMinWeight C D := by
    rw [oddLikeMinWeight_def]
    refine le_csInf ?_ ?_
    · have hD_lt_C : D < C := by
        have hD₂_lt_C₂ : D₂ < C₂ := by
          rw [lt_iff_le_and_ne]
          refine ⟨cyclicCodeOfGenPoly_antitone ?_, fun heq ↦ ?_⟩
          · rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
            exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
          · have hdim := congrArg (fun M : LinearCode GF4 (Fin n₂) ↦ Module.finrank GF4 M) heq
            rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ₂ hU₁₀_sub hU₁₀,
              finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ₂ hU₁_sub hU.isUnion_S₁,
              Finset.card_union_of_disjoint hU.disjoint_XS₁.symm] at hdim
            have hX_pos := hU.nonempty_X.card_pos
            have hsum_le : U₁.card + U₀.card ≤ n₂ := by
              rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁.symm]
              calc (U₁ ∪ U₀).card ≤ (omegaSet n₂ (orderOf a)).card := Finset.card_le_card hU₁₀_sub
                _ = n₂ := card_omegaSet hn₂.pos a
            omega
        obtain ⟨z₀, hz₀C, hz₀D⟩ := IsConcreteLE.not_le_iff_exists.mp
          (fun hle ↦ hD₂_lt_C₂.ne (le_antisymm hD₂_lt_C₂.le hle))
        have hexp_C := (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU.isUnion_S₁ z₀).mpr hz₀C
        have hexp_nD : expandCodeword n₁ n₂ z₀ ∉ D := fun hmem ↦ hz₀D (by
          rw [hD_eq] at hmem
          exact (expandCodeword_mem_preimageLift_iff hn₁ hn₂ a hδ hU₁₀ z₀).mp hmem)
        have hD_le_C : D ≤ C := cyclicCodeOfGenPoly_antitone (by
          rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet]
          exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
        exact lt_of_le_of_ne hD_le_C fun heq ↦ hexp_nD (heq ▸ hexp_C)
      obtain ⟨v, hvC, hvD⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hD_lt_C.ne (le_antisymm hD_lt_C.le hle))
      exact ⟨hammingNorm v, v, hvC, hvD, rfl⟩
    · rintro d ⟨v, hvC, hvD, rfl⟩
      have hslice_nD : ∃ k : Fin n₁, stridedSlice n₁ n₂ v k ∉ D₂ := by
        by_contra hall
        push Not at hall
        apply hvD
        rw [hD_eq]
        exact (mem_preimageLiftCode_iff_slices hn₁ hn₂ a hδ hU₁₀ v).mpr hall
      obtain ⟨k, hk_nD⟩ := hslice_nD
      have hk_C := (mem_preimageLiftCode_iff_slices hn₁ hn₂ a hδ hU.isUnion_S₁ v).mp hvC k
      calc oddLikeMinWeight C₂ D₂
          ≤ hammingNorm (stridedSlice n₁ n₂ v k) := by
            rw [oddLikeMinWeight_def]; exact Nat.sInf_le ⟨_, hk_C, hk_nD, rfl⟩
        _ ≤ ∑ j : Fin n₁, hammingNorm (stridedSlice n₁ n₂ v j) :=
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le (hammingNorm (stridedSlice n₁ n₂ v j)))
              (Finset.mem_univ k)
        _ = hammingNorm v := (hammingNorm_stridedSlice_sum hn₁.pos v).symm
  exact ⟨hdist_C, hdist_D, le_antisymm hdo_le1 hdo_le2⟩

/-- `-2` is coprime to `orderOf a * n` for every odd `n`. -/
theorem int_gcd_negTwo_of_odd {n : ℕ} (hn : Odd n) (a : GF4ˣ) :
    Int.gcd (-2) (orderOf a * n) = 1 := by
  have : (-2 : ℤ).natAbs = 2 := rfl
  rw [Int.gcd, this, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (Nat.coprime_two_left.mpr (odd_orderOf_mul hn a)).gcd_eq_one

/-- **Theorem `\ref{T:3.1}` Part (2) (Trivial first-component splitting)**: When `(T₀, ∅, ∅)` is
a trivial splitting of `Ω_a(n₁)` invariant under `μ_{-2}` and `(U₀, U₁, U₂)` is a
`μ_{-2}`-splitting of `Ω_a(n₂)` with `|U₀| = 1`, the extended splitting `(S₀, S₁, S₂)` satisfies
`d_o(C) = d_o(C₂)`. -/
theorem oddLikeMinDist_extSplit_trivial {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsTrivialSplitting n₁ a T₀ T₁ T₂)
    (hT_fix : ∀ s ∈ T₀, (cyclotomicCoset4 (orderOf a * n₁) s).image
      (multiplier (orderOf a * n₁) (-2)) = cyclotomicCoset4 (orderOf a * n₁) s)
    (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2)) (hU₀_card : U₀.card = 1)
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    let hS := (extSplit_isSplitting_of_card_eq_one hn₁ hn₂ a
      (Or.inr ⟨hT, int_gcd_negTwo_of_odd hn₁ a, hT_fix⟩) hU hU₀_card).1
    let hn_pos := Nat.mul_pos hn₁.pos hn₂.pos
    let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
    let hU₁₀ := isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X
    let hS₁₀ := isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X
    let C₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁)
    let D₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU₁₀)
    let C := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_pos a hδ hS.isUnion_S₁)
    let D := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_pos a hδ hS₁₀)
    oddLikeMinWeight C D = oddLikeMinWeight C₂ D₂ := by
  intro hS hn_pos hβ₂ hU₁₀ hS₁₀ C₂ D₂ C D
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hcop3 := coprime_three_of_splitting_card_eq_one hn₂ a hU hU₀_card
  have hU₀_eq : U₀ = {extBaseU0 a n₂} := by
    have hu0 := extBaseU0_mem_of_splitting hn₂ a hU hcop3
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu0)
      (by rw [Finset.card_singleton, hU₀_card])).symm
  have hS₀_eq : extSplitX n₁ n₂ a T₀ = extLiftU n₁ n₂ a U₀ := by
    rw [extSplitX_def, hT.1, extLiftT_omegaSet_eq_extLiftU_singleton hn₁ hn₂ a, ← hU₀_eq]
  have hS₁_eq : extSplitSet n₁ n₂ a T₁ U₁ = extLiftU n₁ n₂ a U₁ := by
    rw [extSplitSet_def, hT.2.1, extLiftT_def, Finset.image_empty, Finset.empty_union]
  have hC_eq : C = cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ
      (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_S₁)) := by
    dsimp only [C]; congr 1
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [map_genPolyOfSet, map_genPolyOfSet, hS₁_eq]
  have hD_eq : D = cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ
      (isCyclotomicUnion_union (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_S₁)
        (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_X))) := by
    dsimp only [D]; congr 1
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [map_genPolyOfSet, map_genPolyOfSet, hS₁_eq, hS₀_eq]
  rw [hC_eq, hD_eq]
  exact (preimageLift_weights_eq hn₁ hn₂ a hU hδ).2.2

end TheoremT31

end Papers.arxiv_2312_06504
