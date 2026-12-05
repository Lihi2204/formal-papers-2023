module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.JumpersBase

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Jumper Coordinate Decomposition, Forward/Backward Maps, and `permToJumper`

Coordinate decomposition `jumperCoordEquiv`, target decomposition `jumperTargetEquiv`,
the permutation map `jumperPerm`, lattice wraparound `jumper_wraparound_step`, and the
reverse map `permToJumper` from clockwise `(s, k)`-clash-free permutations to
`(s, k, n)`-jumpers (`isJumper_permToJumper`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_03685.jumperCoordFun`,
  `Papers.arxiv_2306_03685.jumperCoordEquiv`: coordinate bijection from
  `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s` to `ZMod n` associated with sequence `a`.
- `Papers.arxiv_2306_03685.jumperTargetFun`,
  `Papers.arxiv_2306_03685.jumperTargetEquiv`: target bijection from
  `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s` to `ZMod n` associated with sequence `b`.
- `Papers.arxiv_2306_03685.jumperPerm`,
  `Papers.arxiv_2306_03685.isClashFree_jumperPerm`,
  `Papers.arxiv_2306_03685.jumper_wraparound_step`: permutation induced by an
  `(s, k, n)`-jumper, its `(s, k)`-clash-freeness, and its lattice wraparound step.
- `Papers.arxiv_2306_03685.permToJumper`,
  `Papers.arxiv_2306_03685.isJumper_permToJumper`: extraction of an `(s, k, n)`-jumper
  from a clockwise `(s, k)`-clash-free permutation.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Jumper Coordinate Decomposition, `jumperPerm`, and Lattice Wraparound -/

/-- Coordinate map sending `(α, ℓ, m)` to `((α * d_k + ℓ) * s + ∑_{t < m} a_t : ZMod n)`. -/
@[expose] def jumperCoordFun (n s k : ℕ) (a : ℤ → ℤ)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) : ZMod n :=
  ((((p.1.val * Nat.gcd n k + p.2.1.val) * s : ℕ) : ℤ) +
    intPrefixSum a (p.2.2.val : ℤ) : ZMod n)

/-- Evaluation of `jumperCoordFun`. -/
theorem jumperCoordFun_apply (n s k : ℕ) (a : ℤ → ℤ)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperCoordFun n s k a p =
      ((((p.1.val * Nat.gcd n k + p.2.1.val) * s : ℕ) : ℤ) +
        intPrefixSum a (p.2.2.val : ℤ) : ZMod n) := rfl

/-- Injectivity of `jumperCoordFun` when prefix sums of `a` are distinct modulo `d_s`. -/
theorem jumperCoordFun_injective {n s k : ℕ} (hn_pos : 0 < n)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) (a : ℤ → ℤ)
    (ha_inj : ∀ m₁ < Nat.gcd n s, ∀ m₂ < Nat.gcd n s,
      ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod (Nat.gcd n s)) =
        ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod (Nat.gcd n s)) → m₁ = m₂) :
    Function.Injective (jumperCoordFun n s k a) := by
  have : NeZero n := ⟨by omega⟩
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  obtain ⟨hds_pos, hdk_pos, _⟩ := gcd_pos_triple hn_pos hdvd
  have hds_n : d_s ∣ n := Nat.gcd_dvd_left n s
  have hds_s : d_s ∣ s := Nat.gcd_dvd_right n s
  rintro ⟨α₁, ℓ₁, m₁⟩ ⟨α₂, ℓ₂, m₂⟩ heq
  simp only [jumperCoordFun] at heq
  have hm_eq : m₁ = m₂ := by
    have hcast := congrArg (ZMod.castHom hds_n (ZMod d_s)) heq
    have hs0 : (s : ZMod d_s) = 0 := (ZMod.natCast_eq_zero_iff s d_s).mpr hds_s
    rw [map_add, map_add, map_intCast, map_intCast, map_intCast, map_intCast,
      Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
      hs0, mul_zero, zero_add, mul_zero, zero_add,
      intPrefixSum_natCast, intPrefixSum_natCast, Int.cast_sum, Int.cast_sum] at hcast
    exact Fin.ext (ha_inj m₁.val m₁.isLt m₂.val m₂.isLt hcast)
  rcases hm_eq with rfl
  have heq_mul :
      (((α₁.val * d_k + ℓ₁.val) * s : ℕ) : ZMod n) =
        (((α₂.val * d_k + ℓ₂.val) * s : ℕ) : ZMod n) := by
    push_cast at heq ⊢
    exact add_right_cancel heq
  set f₁ : ℕ := α₁.val * d_k + ℓ₁.val
  set f₂ : ℕ := α₂.val * d_k + ℓ₂.val
  have hf_eq : f₁ = f₂ := by
    have hdvd_n : (n : ℤ) ∣ ((f₁ : ℤ) - (f₂ : ℤ)) * (s : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h1 : ((f₁ : ZMod n) * (s : ZMod n)) = ((f₂ : ZMod n) * (s : ZMod n)) := by
        exact_mod_cast heq_mul
      rw [sub_mul, h1, sub_self]
    have hdvd_nds : ((n / d_s : ℕ) : ℤ) ∣ ((f₁ : ℤ) - (f₂ : ℤ)) * ((s / d_s : ℕ) : ℤ) := by
      apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hds_pos.ne')
      have hl : (d_s : ℤ) * ((n / d_s : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hds_n
      have hs' : (d_s : ℤ) * ((s / d_s : ℕ) : ℤ) = (s : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hds_s
      have hr : (d_s : ℤ) * (((f₁ : ℤ) - (f₂ : ℤ)) * ((s / d_s : ℕ) : ℤ)) =
          ((f₁ : ℤ) - (f₂ : ℤ)) * (s : ℤ) := by rw [← mul_assoc, mul_comm (d_s : ℤ), mul_assoc, hs']
      rwa [hl, hr]
    have hdvd_sub : ((n / d_s : ℕ) : ℤ) ∣ (f₁ : ℤ) - (f₂ : ℤ) :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hdvd_nds
        (by exact_mod_cast Nat.coprime_div_gcd_div_gcd hds_pos)
    have hm_full : d_s * d_k * (n / (d_s * d_k)) = n := Nat.mul_div_cancel' hdvd
    have hmul_eq : (n / (d_s * d_k)) * d_k = n / d_s := by
      conv_rhs => rw [← hm_full, mul_assoc, Nat.mul_div_cancel_left _ hds_pos]
      ring
    have hf₁_lt : f₁ < n / d_s := by
      have h1 : α₁.val * d_k + ℓ₁.val < (α₁.val + 1) * d_k := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left ℓ₁.isLt _
      have h2 : (α₁.val + 1) * d_k ≤ (n / (d_s * d_k)) * d_k :=
        Nat.mul_le_mul_right d_k α₁.isLt
      omega
    have hf₂_lt : f₂ < n / d_s := by
      have h1 : α₂.val * d_k + ℓ₂.val < (α₂.val + 1) * d_k := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left ℓ₂.isLt _
      have h2 : (α₂.val + 1) * d_k ≤ (n / (d_s * d_k)) * d_k :=
        Nat.mul_le_mul_right d_k α₂.isLt
      omega
    exact eq_of_dvd_sub_of_lt hf₁_lt hf₂_lt hdvd_sub
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    apply Fin.ext
    have hmod := congrArg (· % d_k) hf_eq
    dsimp only [f₁, f₂] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ℓ₁.isLt, Nat.mod_eq_of_lt ℓ₂.isLt] at hmod
    exact hmod
  rcases hℓ_eq with rfl
  exact Prod.ext (Fin.ext (Nat.mul_right_cancel hdk_pos (Nat.add_right_cancel hf_eq))) rfl

/-- Bijection between `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s` and `ZMod n` associated
with the `a`-sequence of an `(s, k, n)`-jumper. -/
noncomputable def jumperCoordEquiv {n s k : ℕ} (hn_pos : 0 < n)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) (a : ℤ → ℤ)
    (ha_inj : ∀ m₁ < Nat.gcd n s, ∀ m₂ < Nat.gcd n s,
      ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod (Nat.gcd n s)) =
        ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod (Nat.gcd n s)) → m₁ = m₂) :
    Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s) ≃ ZMod n :=
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective (jumperCoordFun n s k a)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨jumperCoordFun_injective hn_pos hdvd a ha_inj, by
        simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
        rw [mul_comm (Nat.gcd n k) (Nat.gcd n s), Nat.div_mul_cancel hdvd]⟩)

/-- Evaluation of `jumperCoordEquiv`. -/
@[simp] theorem jumperCoordEquiv_apply {n s k : ℕ} (hn_pos : 0 < n)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) (a : ℤ → ℤ)
    (ha_inj : ∀ m₁ < Nat.gcd n s, ∀ m₂ < Nat.gcd n s,
      ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod (Nat.gcd n s)) =
        ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod (Nat.gcd n s)) → m₁ = m₂)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperCoordEquiv hn_pos hdvd a ha_inj p = jumperCoordFun n s k a p := by
  dsimp only [jumperCoordEquiv]
  exact Equiv.ofBijective_apply _ _ p

/-- Target coordinate map sending `(α, ℓ, m)` to
`(m * k - ∑_{t < ℓ} b_t - α * σ_b : ZMod n)`. -/
@[expose] def jumperTargetFun (n s k : ℕ) (b : ℤ → ℤ)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) : ZMod n :=
  (((p.2.2.val : ℤ) * (k : ℤ) - intPrefixSum b (p.2.1.val : ℤ) -
    (p.1.val : ℤ) * ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ℤ) : ZMod n)

/-- Evaluation of `jumperTargetFun`. -/
theorem jumperTargetFun_apply (n s k : ℕ) (b : ℤ → ℤ)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperTargetFun n s k b p =
      (((p.2.2.val : ℤ) * (k : ℤ) - intPrefixSum b (p.2.1.val : ℤ) -
        (p.1.val : ℤ) * ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ℤ) : ZMod n) := rfl

/-- Injectivity of `jumperTargetFun` for an `(s, k, n)`-jumper `(a, b)`. -/
theorem jumperTargetFun_injective {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    Function.Injective (jumperTargetFun n s k b) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  obtain ⟨hds_pos, hdk_pos, _⟩ := gcd_pos_triple hn_pos hdvd
  have hdk_n : d_k ∣ n := Nat.gcd_dvd_left n k
  have hdk_k : d_k ∣ k := Nat.gcd_dvd_right n k
  obtain ⟨_, _, ⟨hb_inj, hdvd_b⟩, _, _⟩ := (isJumper_iff n s k a b).mp hJ
  set σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  obtain ⟨r_b, hrb⟩ := hdvd_b
  have hσb_pos : 0 < σ_b := by
    have hsum : ∑ _t ∈ Finset.range d_k, (1 : ℤ) ≤ σ_b :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.2 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  have hrb_pos : 0 < r_b := by
    have hdsdk_pos : (0 : ℤ) < (d_s : ℤ) * (d_k : ℤ) := by positivity
    nlinarith
  rintro ⟨α₁, ℓ₁, m₁⟩ ⟨α₂, ℓ₂, m₂⟩ heq
  simp only [jumperTargetFun] at heq
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    have hcast := congrArg (ZMod.castHom hdk_n (ZMod d_k)) heq
    have hk0 : (k : ZMod d_k) = 0 := (ZMod.natCast_eq_zero_iff k d_k).mpr hdk_k
    have hσ0 : ((∑ t ∈ Finset.range d_k, b (t : ℤ) : ℤ) : ZMod d_k) = 0 := by
      dsimp only [σ_b] at hrb
      rw [hrb]
      simp
    rw [map_intCast, map_intCast, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_sub,
      Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      hk0, mul_zero, zero_sub, hσ0, mul_zero, sub_zero,
      mul_zero, zero_sub, mul_zero, sub_zero, neg_inj,
      intPrefixSum_natCast, intPrefixSum_natCast, Int.cast_sum, Int.cast_sum] at hcast
    exact Fin.ext (hb_inj ℓ₁.val ℓ₁.isLt ℓ₂.val ℓ₂.isLt hcast)
  rcases hℓ_eq with rfl
  have hdvd_n :
      (n : ℤ) ∣ ((m₁.val : ℤ) - (m₂.val : ℤ)) * (k : ℤ) -
        ((α₁.val : ℤ) - (α₂.val : ℤ)) * σ_b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 :
        (((m₁.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ₁.val : ℤ) -
            (α₁.val : ℤ) * σ_b : ℤ) : ZMod n) =
          (((m₂.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ₁.val : ℤ) -
            (α₂.val : ℤ) * σ_b : ℤ) : ZMod n) := heq
    calc (((((m₁.val : ℤ) - (m₂.val : ℤ)) * (k : ℤ) -
            ((α₁.val : ℤ) - (α₂.val : ℤ)) * σ_b : ℤ)) : ZMod n)
        = (((m₁.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ₁.val : ℤ) -
              (α₁.val : ℤ) * σ_b : ℤ) : ZMod n) -
            (((m₂.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ₁.val : ℤ) -
              (α₂.val : ℤ) * σ_b : ℤ) : ZMod n) := by push_cast; ring
      _ = 0 := sub_eq_zero.mpr h1
  have hdvd_ndk :
      ((n / d_k : ℕ) : ℤ) ∣ ((m₁.val : ℤ) - (m₂.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
        ((α₁.val : ℤ) - (α₂.val : ℤ)) * (r_b * (d_s : ℤ)) := by
    apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hdk_pos.ne')
    have hl : (d_k : ℤ) * ((n / d_k : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdk_n
    have hr : (d_k : ℤ) * (((m₁.val : ℤ) - (m₂.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
        ((α₁.val : ℤ) - (α₂.val : ℤ)) * (r_b * (d_s : ℤ))) =
        ((m₁.val : ℤ) - (m₂.val : ℤ)) * (k : ℤ) -
          ((α₁.val : ℤ) - (α₂.val : ℤ)) * σ_b := by
      have hk' : (d_k : ℤ) * ((k / d_k : ℕ) : ℤ) = (k : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hdk_k
      calc (d_k : ℤ) * (((m₁.val : ℤ) - (m₂.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
            ((α₁.val : ℤ) - (α₂.val : ℤ)) * (r_b * (d_s : ℤ)))
          = ((m₁.val : ℤ) - (m₂.val : ℤ)) * ((d_k : ℤ) * ((k / d_k : ℕ) : ℤ)) -
              ((α₁.val : ℤ) - (α₂.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ) * r_b) := by ring
        _ = ((m₁.val : ℤ) - (m₂.val : ℤ)) * (k : ℤ) -
              ((α₁.val : ℤ) - (α₂.val : ℤ)) * σ_b := by rw [hk', ← hrb]
    rwa [hl, hr]
  have hm_full : d_s * d_k * (n / (d_s * d_k)) = n := Nat.mul_div_cancel' hdvd
  have hds_ndk : d_s ∣ n / d_k := by
    refine ⟨n / (d_s * d_k), ?_⟩
    conv_lhs => rw [← hm_full, mul_comm d_s d_k, mul_assoc, Nat.mul_div_cancel_left _ hdk_pos]
    rw [mul_comm d_k d_s]
  have hm_eq : m₁ = m₂ := by
    have hds_mul : (d_s : ℤ) ∣ ((m₁.val : ℤ) - (m₂.val : ℤ)) * ((k / d_k : ℕ) : ℤ) := by
      have h1 : (d_s : ℤ) ∣ ((m₁.val : ℤ) - (m₂.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
          ((α₁.val : ℤ) - (α₂.val : ℤ)) * (r_b * (d_s : ℤ)) :=
        dvd_trans (by exact_mod_cast hds_ndk) hdvd_ndk
      have h2 : (d_s : ℤ) ∣ ((α₁.val : ℤ) - (α₂.val : ℤ)) * (r_b * (d_s : ℤ)) :=
        ⟨((α₁.val : ℤ) - (α₂.val : ℤ)) * r_b, by ring⟩
      simpa using dvd_add h1 h2
    have hcop_sk : Nat.Coprime d_s (k / d_k) :=
      (Nat.coprime_div_gcd_div_gcd hdk_pos).coprime_dvd_left hds_ndk
    have hds_sub : (d_s : ℤ) ∣ (m₁.val : ℤ) - (m₂.val : ℤ) :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hds_mul (by exact_mod_cast hcop_sk)
    exact Fin.ext (eq_of_dvd_sub_of_lt m₁.isLt m₂.isLt hds_sub)
  rcases hm_eq with rfl
  have hα_eq : α₁ = α₂ := by
    rw [sub_self, zero_mul, zero_sub, dvd_neg, hrb] at hdvd_n
    have hdsdk_pos : 0 < d_s * d_k := mul_pos hds_pos hdk_pos
    have hdvd_M : ((n / (d_s * d_k) : ℕ) : ℤ) ∣ ((α₁.val : ℤ) - (α₂.val : ℤ)) * r_b := by
      apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hdsdk_pos.ne')
      have hl : ((d_s * d_k : ℕ) : ℤ) * ((n / (d_s * d_k) : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hm_full
      have hr : ((d_s * d_k : ℕ) : ℤ) * (((α₁.val : ℤ) - (α₂.val : ℤ)) * r_b) =
          ((α₁.val : ℤ) - (α₂.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ) * r_b) := by
        push_cast; ring
      rwa [hl, hr]
    have hcop_b : Nat.Coprime (n / (d_s * d_k)) r_b.natAbs := by
      have hdiv_b : σ_b.natAbs / (d_s * d_k) = r_b.natAbs := by
        have h1 : σ_b.natAbs = d_s * d_k * r_b.natAbs := by
          have hcast : ((σ_b.natAbs : ℕ) : ℤ) = ((d_s * d_k * r_b.natAbs : ℕ) : ℤ) := by
            rw [Int.natAbs_of_nonneg (le_of_lt hσb_pos), Nat.cast_mul, Nat.cast_mul,
              Int.natAbs_of_nonneg (le_of_lt hrb_pos)]
            exact hrb
          exact Int.ofNat.inj hcast
        rw [h1, Nat.mul_div_cancel_left _ hdsdk_pos]
      rw [← hdiv_b]
      exact lemma_coprime hkn hs hdvd hJ
    have hrb_cast : (r_b.natAbs : ℤ) = r_b := Int.natAbs_of_nonneg (le_of_lt hrb_pos)
    have hdvd_sub : ((n / (d_s * d_k) : ℕ) : ℤ) ∣ (α₁.val : ℤ) - (α₂.val : ℤ) := by
      rw [← hrb_cast] at hdvd_M
      exact Int.dvd_of_dvd_mul_left_of_gcd_one hdvd_M (by exact_mod_cast hcop_b)
    exact Fin.ext (eq_of_dvd_sub_of_lt α₁.isLt α₂.isLt hdvd_sub)
  rcases hα_eq with rfl
  rfl

/-- Target bijection between `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s` and `ZMod n`
associated with an `(s, k, n)`-jumper `(a, b)`. -/
noncomputable def jumperTargetEquiv {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s) ≃ ZMod n :=
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective (jumperTargetFun n s k b)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨jumperTargetFun_injective hkn hs hdvd hJ, by
        simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
        rw [mul_comm (Nat.gcd n k) (Nat.gcd n s), Nat.div_mul_cancel hdvd]⟩)

/-- Evaluation of `jumperTargetEquiv`. -/
@[simp] theorem jumperTargetEquiv_apply {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperTargetEquiv hkn hs hdvd hJ p = jumperTargetFun n s k b p := by
  dsimp only [jumperTargetEquiv]
  exact Equiv.ofBijective_apply _ _ p

/-- Permutation on `ZMod n` induced by an `(s, k, n)`-jumper `(a, b)`. -/
noncomputable def jumperPerm {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    Equiv.Perm (ZMod n) :=
  (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1).symm.trans
    (jumperTargetEquiv hkn hs hdvd hJ)

/-- Action of `jumperPerm` on `jumperCoordEquiv`. -/
theorem jumperPerm_coordEquiv {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperPerm hkn hs hdvd hJ (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 p) =
      jumperTargetFun n s k b p := by
  dsimp only [jumperPerm]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, jumperTargetEquiv_apply]

/-- Action of `jumperPerm` on `jumperCoordFun`. -/
theorem jumperPerm_coordFun {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperPerm hkn hs hdvd hJ (jumperCoordFun n s k a p) =
      jumperTargetFun n s k b p :=
  jumperPerm_coordEquiv hkn hs hdvd hJ p

/-- The permutation `jumperPerm` associated with any `(s, k, n)`-jumper is `(s, k)`-clash-free. -/
theorem isClashFree_jumperPerm {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    IsClashFree n s k (jumperPerm hkn hs hdvd hJ) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  obtain ⟨hds_pos, hdk_pos, _⟩ := gcd_pos_triple hn_pos hdvd
  have hdiv : k * s + (n - 1) % k = n - 1 := by rw [hs]; exact Nat.div_add_mod (n - 1) k
  rw [mul_comm] at hdiv
  set r := n - s * k
  have hnskr : s * k + r = n := by omega
  obtain ⟨⟨hper_a, hper_b⟩, ⟨ha_rng, hb_rng⟩, ⟨_, hdvd_b⟩, ⟨_, hdvd_a⟩, hmul⟩ :=
    (isJumper_iff n s k a b).mp hJ
  refine isClashFree_of_planarCorner hds_pos hdk_pos
    (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k) hnskr
    a b hper_a hper_b (fun t ↦ (ha_rng t).1) (fun t ↦ (hb_rng t).1)
    hdvd_a hdvd_b hmul (jumperPerm hkn hs hdvd hJ) ?_
  intro x
  obtain ⟨⟨α, ℓ, m⟩, rfl⟩ := (jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1).surjective x
  refine ⟨(α.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ), (m.val : ℤ), ?_, ?_⟩
  · simp only [jumperCoordEquiv_apply, jumperCoordFun, planarCorner_fst]
    push_cast
    ring
  · rw [jumperPerm_coordEquiv, jumperTargetFun, planarCorner_snd]
    dsimp only [d_k]
    rw [intPrefixSum_periodic_add b (Nat.gcd n k) hper_b (α.val : ℤ) (ℓ.val : ℤ)]
    push_cast
    ring

/-- Lattice wraparound step `Δα` reconciling horizontal and vertical period shifts modulo `n`. -/
theorem jumper_wraparound_step {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
    let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
    ∃ Δα : ℤ,
      ((Δα * (d_k : ℤ) * (s : ℤ) : ℤ) : ZMod n) = (σ_a : ZMod n) ∧
      (((d_s : ℤ) * (k : ℤ) + Δα * σ_b : ℤ) : ZMod n) = 0 := by
  intro d_s d_k σ_a σ_b
  have hn_pos : 0 < n := by omega
  obtain ⟨hds_pos, hdk_pos, _⟩ := gcd_pos_triple hn_pos hdvd
  have hdsdk_pos : 0 < d_s * d_k := mul_pos hds_pos hdk_pos
  have hdiv : k * s + (n - 1) % k = n - 1 := by rw [hs]; exact Nat.div_add_mod (n - 1) k
  rw [mul_comm] at hdiv
  set r := n - s * k
  have hnskr : n = s * k + r := by omega
  obtain ⟨_, _, ⟨_, hdvd_b⟩, ⟨_, hdvd_a⟩, hmul⟩ := (isJumper_iff n s k a b).mp hJ
  have hσa_pos : 0 < σ_a := by
    have hsum : ∑ _t ∈ Finset.range d_s, (1 : ℤ) ≤ σ_a :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.1 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  have hσb_pos : 0 < σ_b := by
    have hsum : ∑ _t ∈ Finset.range d_k, (1 : ℤ) ≤ σ_b :=
      Finset.sum_le_sum fun t _ ↦ (hJ.2.1.2 (t : ℤ)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨q_a, hqa⟩ := hdvd_a
  obtain ⟨q_b, hqb⟩ := hdvd_b
  have hdsdk_z : (0 : ℤ) < (d_s : ℤ) * (d_k : ℤ) := by positivity
  have hqa_pos : 0 < q_a := by nlinarith
  have hqb_pos : 0 < q_b := by nlinarith
  set q_a_nat := q_a.natAbs
  set q_b_nat := q_b.natAbs
  have hqa_cast : (q_a_nat : ℤ) = q_a := Int.natAbs_of_nonneg (le_of_lt hqa_pos)
  have hqb_cast : (q_b_nat : ℤ) = q_b := Int.natAbs_of_nonneg (le_of_lt hqb_pos)
  set M := n / (d_s * d_k)
  have hM_mul : d_s * d_k * M = n := Nat.mul_div_cancel' hdvd
  have hM_decomp : M = (s / d_s) * (k / d_k) + q_a_nat * q_b_nat := by
    have h1 : ((d_s * d_k * M : ℕ) : ℤ) =
        ((d_s * d_k * ((s / d_s) * (k / d_k) + q_a_nat * q_b_nat) : ℕ) : ℤ) := by
      have hs_eq : (d_s : ℤ) * ((s / d_s : ℕ) : ℤ) = (s : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)
      have hk_eq : (d_k : ℤ) * ((k / d_k : ℕ) : ℤ) = (k : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
      have hn_eq : ((d_s * d_k * M : ℕ) : ℤ) = (s : ℤ) * (k : ℤ) + (r : ℤ) := by
        rw [hM_mul]; exact_mod_cast hnskr
      rw [hn_eq]
      have hr' : (r : ℤ) = (q_a * q_b) * ((d_s : ℤ) * (d_k : ℤ)) := by
        apply mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.mpr hds_pos.ne')
          (Int.natCast_ne_zero.mpr hdk_pos.ne'))
        calc ((d_s : ℤ) * (d_k : ℤ)) * (r : ℤ) = σ_a * σ_b := by
              simpa [Nat.cast_mul] using hmul.symm
          _ = ((d_s : ℤ) * (d_k : ℤ) * q_a) * ((d_s : ℤ) * (d_k : ℤ) * q_b) := by
              dsimp only [σ_a, σ_b]; rw [hqa, hqb]
          _ = ((d_s : ℤ) * (d_k : ℤ)) * ((q_a * q_b) * ((d_s : ℤ) * (d_k : ℤ))) := by ring
      rw [← hs_eq, ← hk_eq, hr']
      push_cast
      rw [hqa_cast, hqb_cast]
      ring
    exact Nat.mul_left_cancel hdsdk_pos (Int.ofNat.inj h1)
  have hcop_Ms : Nat.Coprime M (s / d_s) := coprime_div_gcd_left_of_dvd hn_pos hdvd
  have hbez : (1 : ℤ) = (M : ℤ) * Nat.gcdA M (s / d_s) +
      ((s / d_s : ℕ) : ℤ) * Nat.gcdB M (s / d_s) := by
    have hg := Nat.gcd_eq_gcd_ab M (s / d_s)
    rwa [hcop_Ms.gcd_eq_one, Nat.cast_one] at hg
  let Δα : ℤ := q_a * Nat.gcdB M (s / d_s)
  let t : ℤ := -q_a * Nat.gcdA M (s / d_s)
  have hΔα_eq : Δα * ((s / d_s : ℕ) : ℤ) = q_a + t * (M : ℤ) := by
    calc Δα * ((s / d_s : ℕ) : ℤ)
        = q_a * ((M : ℤ) * Nat.gcdA M (s / d_s) + ((s / d_s : ℕ) : ℤ) * Nat.gcdB M (s / d_s)) -
            q_a * (M : ℤ) * Nat.gcdA M (s / d_s) := by dsimp only [Δα]; ring
      _ = q_a * 1 - q_a * (M : ℤ) * Nat.gcdA M (s / d_s) := by rw [← hbez]
      _ = q_a + t * (M : ℤ) := by dsimp only [t]; ring
  have hn' : (d_s : ℤ) * (d_k : ℤ) * (M : ℤ) = (n : ℤ) := by exact_mod_cast hM_mul
  refine ⟨Δα, ?_, ?_⟩
  · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨t, ?_⟩
    have hs_eq : (d_s : ℤ) * ((s / d_s : ℕ) : ℤ) = (s : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)
    calc Δα * (d_k : ℤ) * (s : ℤ) - σ_a
        = (d_s : ℤ) * (d_k : ℤ) * (Δα * ((s / d_s : ℕ) : ℤ) - q_a) := by
          dsimp only [σ_a]; rw [← hs_eq, hqa]; ring
      _ = (d_s : ℤ) * (d_k : ℤ) * (M : ℤ) * t := by rw [hΔα_eq]; ring
      _ = (n : ℤ) * t := by rw [hn']
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcop_Mqa : Nat.Coprime M q_a_nat := by
      refine Nat.coprime_of_dvd fun p hp hpM hpqa ↦ ?_
      have hpsk : p ∣ (s / d_s) * (k / d_k) :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hpqa q_b_nat)).mp (hM_decomp ▸ hpM)
      rcases hp.dvd_mul.mp hpsk with hps | hpk
      · exact hp.not_dvd_one (hcop_Ms.gcd_eq_one ▸ Nat.dvd_gcd hpM hps)
      · have hcop_Mk : Nat.Coprime M (k / d_k) := by
          have hdvd' : Nat.gcd n k * Nat.gcd n s ∣ n := by rwa [mul_comm]
          have h := coprime_div_gcd_left_of_dvd hn_pos hdvd'
          rwa [show n / (Nat.gcd n k * Nat.gcd n s) = M by dsimp only [M, d_s, d_k]; rw [mul_comm]]
            at h
        exact hp.not_dvd_one (hcop_Mk.gcd_eq_one ▸ Nat.dvd_gcd hpM hpk)
    have hrel : (((k / d_k : ℕ) : ℤ) + Δα * q_b) * (q_a_nat : ℤ) =
        (M : ℤ) * (Δα - t * ((k / d_k : ℕ) : ℤ)) := by
      have hM_z : (M : ℤ) = ((s / d_s : ℕ) : ℤ) * ((k / d_k : ℕ) : ℤ) + q_a * q_b := by
        have h1 : (M : ℤ) = ((s / d_s : ℕ) : ℤ) * ((k / d_k : ℕ) : ℤ) +
            (q_a_nat : ℤ) * (q_b_nat : ℤ) := by exact_mod_cast hM_decomp
        rwa [hqa_cast, hqb_cast] at h1
      calc (((k / d_k : ℕ) : ℤ) + Δα * q_b) * (q_a_nat : ℤ)
          = q_a * ((k / d_k : ℕ) : ℤ) + Δα * (M : ℤ) -
              Δα * ((s / d_s : ℕ) : ℤ) * ((k / d_k : ℕ) : ℤ) := by
            rw [hqa_cast, hM_z]; ring
        _ = (M : ℤ) * (Δα - t * ((k / d_k : ℕ) : ℤ)) := by rw [hΔα_eq]; ring
    obtain ⟨w, hw⟩ : (M : ℤ) ∣ ((k / d_k : ℕ) : ℤ) + Δα * q_b :=
      Int.dvd_of_dvd_mul_left_of_gcd_one ⟨_, hrel⟩ (by exact_mod_cast hcop_Mqa)
    refine ⟨w, ?_⟩
    have hk_eq : (d_k : ℤ) * ((k / d_k : ℕ) : ℤ) = (k : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
    calc (d_s : ℤ) * (k : ℤ) + Δα * σ_b
        = (d_s : ℤ) * (d_k : ℤ) * (((k / d_k : ℕ) : ℤ) + Δα * q_b) := by
          dsimp only [σ_b]; rw [← hk_eq, hqb]; ring
      _ = (d_s : ℤ) * (d_k : ℤ) * (M : ℤ) * w := by rw [hw]; ring
      _ = (n : ℤ) * w := by rw [hn']

/-! ### `permToJumper` Extraction Map and Proof of `isJumper_permToJumper` -/

/-- First sequence `a_t = gapWidth n s k π ((topPerm n s k π ^ (t mod d_s)) 0)` extracted
from a clockwise `(s, k)`-clash-free permutation `π`. -/
@[expose] noncomputable def permToJumperA (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (t : ℤ) : ℤ :=
  let d_s := Nat.gcd n s
  (gapWidth n s k π ((topPerm n s k π ^ (t % (d_s : ℤ)).toNat) 0) : ℤ)

/-- Second sequence `b_t = gapHeight n s k π ((rightPerm n s ^ (t mod d_k)) 0)` extracted
from a clockwise `(s, k)`-clash-free permutation `π`. -/
@[expose] noncomputable def permToJumperB (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (t : ℤ) : ℤ :=
  let d_k := Nat.gcd n k
  (gapHeight n s k π ((rightPerm n s ^ (t % (d_k : ℤ)).toNat) 0) : ℤ)

/-- Map sending a permutation `π` to its associated `(s, k, n)`-jumper `(a, b)`. -/
@[expose] noncomputable def permToJumper (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    (ℤ → ℤ) × (ℤ → ℤ) :=
  (permToJumperA n s k π, permToJumperB n s k π)

/-- Periodicity of `permToJumperA` with period `Nat.gcd n s`. -/
theorem permToJumperA_periodic (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (t : ℤ) :
    permToJumperA n s k π (t + (Nat.gcd n s : ℤ)) = permToJumperA n s k π t := by
  simp [permToJumperA]

/-- Periodicity of `permToJumperB` with period `Nat.gcd n k`. -/
theorem permToJumperB_periodic (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (t : ℤ) :
    permToJumperB n s k π (t + (Nat.gcd n k : ℤ)) = permToJumperB n s k π t := by
  simp [permToJumperB]

/-- Evaluation of `permToJumperA` at `m < Nat.gcd n s`. -/
@[simp] theorem permToJumperA_natCast_of_lt {n s k m : ℕ} (hm : m < Nat.gcd n s)
    (π : Equiv.Perm (ZMod n)) :
    permToJumperA n s k π (m : ℤ) =
      (gapWidth n s k π ((topPerm n s k π ^ m) 0) : ℤ) := by
  simp [permToJumperA, Int.emod_eq_of_lt (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hm)]

/-- Evaluation of `permToJumperB` at `ℓ < Nat.gcd n k`. -/
@[simp] theorem permToJumperB_natCast_of_lt {n s k ℓ : ℕ} (hℓ : ℓ < Nat.gcd n k)
    (π : Equiv.Perm (ZMod n)) :
    permToJumperB n s k π (ℓ : ℤ) =
      (gapHeight n s k π ((rightPerm n s ^ ℓ) 0) : ℤ) := by
  simp [permToJumperB, Int.emod_eq_of_lt (Int.natCast_nonneg ℓ) (Int.ofNat_lt.mpr hℓ)]

private theorem int_periodic_natCast {f : ℤ → ℤ} {d : ℕ}
    (hper : ∀ t : ℤ, f (t + (d : ℤ)) = f t) (m : ℕ) :
    f (m : ℤ) = f ((m % d : ℕ) : ℤ) := by
  have hdiv : (m : ℤ) = (d : ℤ) * ((m / d : ℕ) : ℤ) + ((m % d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod m d).symm
  have hq : ∀ q : ℕ, f ((d : ℤ) * (q : ℤ) + ((m % d : ℕ) : ℤ)) = f ((m % d : ℕ) : ℤ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (d : ℤ) * ((q + 1 : ℕ) : ℤ) + ((m % d : ℕ) : ℤ) =
        ((d : ℤ) * (q : ℤ) + ((m % d : ℕ) : ℤ)) + (d : ℤ) by push_cast; ring, hper, ih]
  rw [hdiv, hq]

/-- Evaluation of `permToJumperA` at any `m : ℕ` by periodicity. -/
theorem permToJumperA_natCast (n s k m : ℕ) (π : Equiv.Perm (ZMod n)) :
    permToJumperA n s k π (m : ℤ) =
      (gapWidth n s k π ((topPerm n s k π ^ (m % Nat.gcd n s)) 0) : ℤ) := by
  rcases Nat.eq_zero_or_pos (Nat.gcd n s) with h0 | hpos
  · simp [permToJumperA, h0]
  · rw [int_periodic_natCast (permToJumperA_periodic n s k π) m,
      permToJumperA_natCast_of_lt (Nat.mod_lt m hpos)]

/-- Evaluation of `permToJumperB` at any `ℓ : ℕ` by periodicity. -/
theorem permToJumperB_natCast (n s k ℓ : ℕ) (π : Equiv.Perm (ZMod n)) :
    permToJumperB n s k π (ℓ : ℤ) =
      (gapHeight n s k π ((rightPerm n s ^ (ℓ % Nat.gcd n k)) 0) : ℤ) := by
  rcases Nat.eq_zero_or_pos (Nat.gcd n k) with h0 | hpos
  · simp [permToJumperB, h0]
  · rw [int_periodic_natCast (permToJumperB_periodic n s k π) ℓ,
      permToJumperB_natCast_of_lt (Nat.mod_lt ℓ hpos)]

/-- Explicit action of `rightPerm n s ^ t` on `ZMod n`. -/
theorem rightPerm_pow_apply (n s t : ℕ) (i : ZMod n) :
    (rightPerm n s ^ t) i = i + ((t * s : ℕ) : ZMod n) := by
  have h := perm_pow_conj (rightPerm n s) (Equiv.refl (ZMod n)) (fun _ ↦ rfl) t i
  simpa using h

private theorem topPerm_pow_add_mod {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (t : ℕ) (i : ZMod n) :
    warpProj n s ((topPerm n s k π ^ t) i) =
      warpProj n s ((topPerm n s k π ^ (t % Nat.gcd n s)) i) := by
  set d_s := Nat.gcd n s
  have hpow_ds : tau n s k π ^ d_s = 1 := by
    have h := pow_orderOf_eq_one (tau n s k π)
    rwa [orderOf_tau hn hr1 hrs hrk hπ] at h
  rw [← tau_pow_warpProj hn hr1 hrs hrk hπ, ← tau_pow_warpProj hn hr1 hrs hrk hπ]
  conv_lhs => rw [← Nat.div_add_mod t d_s, pow_add, Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, Commute.pow_pow_self (tau n s k π) (d_s * (t / d_s)) (t % d_s),
    Equiv.Perm.mul_apply, pow_mul, hpow_ds, one_pow, Equiv.Perm.one_apply]

private theorem rightPerm_pow_add_mod {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (t : ℕ) (i : ZMod n) :
    weftProj n k (π ((rightPerm n s ^ t) i)) =
      weftProj n k (π ((rightPerm n s ^ (t % Nat.gcd n k)) i)) := by
  set d_k := Nat.gcd n k
  have hpow_dk : rho n s k π ^ d_k = 1 := by
    have h := pow_orderOf_eq_one (rho n s k π)
    rwa [orderOf_rho hn hr1 hrs hrk hπ] at h
  rw [← rho_pow_weftProj hn hr1 hrs hrk hπ, ← rho_pow_weftProj hn hr1 hrs hrk hπ]
  conv_lhs => rw [← Nat.div_add_mod t d_k, pow_add, Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, Commute.pow_pow_self (rho n s k π) (d_k * (t / d_k)) (t % d_k),
    Equiv.Perm.mul_apply, pow_mul, hpow_dk, one_pow, Equiv.Perm.one_apply]

/-- Periodicity of `gapWidth` along `topPerm n s k π` orbits modulo `Nat.gcd n s`. -/
theorem gapWidth_topPerm_pow_mod {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (t : ℕ) (i : ZMod n) :
    gapWidth n s k π ((topPerm n s k π ^ t) i) =
      gapWidth n s k π ((topPerm n s k π ^ (t % Nat.gcd n s)) i) :=
  gapWidth_eq_of_warpProj_eq hn hr1 hrs hrk hπ (topPerm_pow_add_mod hn hr1 hrs hrk hπ t i)

/-- Periodicity of `gapHeight` along `rightPerm n s` orbits modulo `Nat.gcd n k`. -/
theorem gapHeight_rightPerm_pow_mod {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (t : ℕ) (i : ZMod n) :
    gapHeight n s k π ((rightPerm n s ^ t) i) =
      gapHeight n s k π ((rightPerm n s ^ (t % Nat.gcd n k)) i) :=
  gapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ (rightPerm_pow_add_mod hn hr1 hrs hrk hπ t i)

private theorem sum_range_periodic_block {M d : ℕ} (g : ℕ → ℕ)
    (hg : ∀ t, g t = g (t % d)) :
    ∑ t ∈ Finset.range (M * d), g t = M * ∑ t ∈ Finset.range d, g t := by
  rw [Finset.sum_congr rfl fun t _ ↦ hg t]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hblock : ∑ t ∈ Finset.range d, g ((M * d + t) % d) = ∑ t ∈ Finset.range d, g t :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.mem_range] at ht
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
    rw [hblock, Nat.succ_mul]

private theorem sum_range_gapWidth_block {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    ∑ t ∈ Finset.range (n / Nat.gcd n k), gapWidth n s k π ((topPerm n s k π ^ t) i) =
      (n / (Nat.gcd n s * Nat.gcd n k)) *
        ∑ t ∈ Finset.range (Nat.gcd n s), gapWidth n s k π ((topPerm n s k π ^ t) i) := by
  obtain ⟨_, hdk_pos, _⟩ := gcd_pos_triple (by omega) hdvd
  have hndk_eq : n / Nat.gcd n k = (n / (Nat.gcd n s * Nat.gcd n k)) * Nat.gcd n s := by
    apply Nat.mul_left_cancel hdk_pos
    calc Nat.gcd n k * (n / Nat.gcd n k) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
      _ = Nat.gcd n s * Nat.gcd n k * (n / (Nat.gcd n s * Nat.gcd n k)) :=
        (Nat.mul_div_cancel' hdvd).symm
      _ = Nat.gcd n k * ((n / (Nat.gcd n s * Nat.gcd n k)) * Nat.gcd n s) := by ring
  rw [hndk_eq]
  exact sum_range_periodic_block _ fun t ↦ gapWidth_topPerm_pow_mod hn hr1 hrs hrk hπ t i

private theorem sum_range_gapHeight_block {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    ∑ t ∈ Finset.range (n / Nat.gcd n s), gapHeight n s k π ((rightPerm n s ^ t) i) =
      (n / (Nat.gcd n s * Nat.gcd n k)) *
        ∑ t ∈ Finset.range (Nat.gcd n k), gapHeight n s k π ((rightPerm n s ^ t) i) := by
  obtain ⟨hds_pos, _, _⟩ := gcd_pos_triple (by omega) hdvd
  have hnds_eq : n / Nat.gcd n s = (n / (Nat.gcd n s * Nat.gcd n k)) * Nat.gcd n k := by
    apply Nat.mul_left_cancel hds_pos
    calc Nat.gcd n s * (n / Nat.gcd n s) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)
      _ = Nat.gcd n s * Nat.gcd n k * (n / (Nat.gcd n s * Nat.gcd n k)) :=
        (Nat.mul_div_cancel' hdvd).symm
      _ = Nat.gcd n s * ((n / (Nat.gcd n s * Nat.gcd n k)) * Nat.gcd n k) := by ring
  rw [hnds_eq]
  exact sum_range_periodic_block _ fun t ↦ gapHeight_rightPerm_pow_mod hn hr1 hrs hrk hπ t i

/-- If `π` is a clockwise `(s, k)`-clash-free permutation under the standing hypotheses and
`d_s * d_k ∣ n`, then `permToJumper n s k π` is an `(s, k, n)`-jumper. -/
theorem isJumper_permToJumper {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hcw : IsClockwise n s k π) :
    IsJumper n s k (permToJumper n s k π).1 (permToJumper n s k π).2 := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  set M := n / (d_s * d_k)
  obtain ⟨hds_pos, hdk_pos, hM_pos⟩ := gcd_pos_triple (by omega) hdvd
  have hM_mul : d_s * d_k * M = n := Nat.mul_div_cancel' hdvd
  have hM_mul' : M * (d_s * d_k) = n := by rw [mul_comm, hM_mul]
  have hwarp_zero : ∀ x : ℕ, d_s ∣ x → warpProj n s (x : ZMod n) = 0 := fun x hx ↦ by
    rw [warpProj_apply, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hx
  have hweft_zero : ∀ x : ℕ, d_k ∣ x → weftProj n k (x : ZMod n) = 0 := fun x hx ↦ by
    rw [weftProj_apply, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hx
  set a := permToJumperA n s k π
  set b := permToJumperB n s k π
  have ha_rng : ∀ t ∈ Finset.range d_s, 1 ≤ a (t : ℤ) ∧ a (t : ℤ) < (s : ℤ) := by
    intro t ht
    rw [Finset.mem_range] at ht
    dsimp only [a]
    rw [permToJumperA_natCast_of_lt ht π]
    exact ⟨by exact_mod_cast one_le_gapWidth hn hr1 hrs hrk hπ _,
      by exact_mod_cast gapWidth_lt hn hr1 hrs hrk hπ _⟩
  have hb_rng : ∀ t ∈ Finset.range d_k, 1 ≤ b (t : ℤ) ∧ b (t : ℤ) < (k : ℤ) := by
    intro t ht
    rw [Finset.mem_range] at ht
    dsimp only [b]
    rw [permToJumperB_natCast_of_lt ht π]
    exact ⟨by exact_mod_cast one_le_gapHeight hn hr1 hrs hrk hπ _,
      by exact_mod_cast gapHeight_lt hn hr1 hrs hrk hπ _⟩
  have hb_inj : ∀ ℓ₁ < d_k, ∀ ℓ₂ < d_k,
      ((∑ t ∈ Finset.range ℓ₁, b (t : ℤ)) : ZMod d_k) =
        ((∑ t ∈ Finset.range ℓ₂, b (t : ℤ)) : ZMod d_k) → ℓ₁ = ℓ₂ := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have hsum_cast : ∀ ℓ ≤ d_k,
        ((∑ t ∈ Finset.range ℓ, b (t : ℤ) : ℤ) : ZMod n) =
          π 0 - π ((rightPerm n s ^ ℓ) 0) := by
      intro ℓ hℓ
      have hcongr : ∑ t ∈ Finset.range ℓ, b (t : ℤ) =
          ((∑ t ∈ Finset.range ℓ, gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        dsimp only [b]
        rw [permToJumperB_natCast_of_lt (lt_of_lt_of_le ht hℓ) π, rightPerm_pow_apply]
      rw [hcongr, Int.cast_natCast, rightPerm_pow_apply,
        pi_add_mul_s_eq_of_isClockwise hn hr1 hrs hrk hcw ℓ 0]
      ring
    have hweft_eq : weftProj n k (π ((rightPerm n s ^ ℓ₁) 0)) =
        weftProj n k (π ((rightPerm n s ^ ℓ₂) 0)) := by
      have h1 := congrArg (weftProj n k) (hsum_cast ℓ₁ hℓ₁.le)
      have h2 := congrArg (weftProj n k) (hsum_cast ℓ₂ hℓ₂.le)
      rw [Int.cast_sum, map_sum, map_sub] at h1 h2
      simp only [weftProj_intCast] at h1 h2
      have hsub : weftProj n k (π 0) - weftProj n k (π ((rightPerm n s ^ ℓ₁) 0)) =
          weftProj n k (π 0) - weftProj n k (π ((rightPerm n s ^ ℓ₂) 0)) :=
        h1.symm.trans (heq.trans h2)
      exact sub_right_injective hsub
    have hrho_eq : (rho n s k π ^ ℓ₁) (weftProj n k (π 0)) =
        (rho n s k π ^ ℓ₂) (weftProj n k (π 0)) := by
      rw [rho_pow_weftProj hn hr1 hrs hrk hπ, rho_pow_weftProj hn hr1 hrs hrk hπ]
      exact hweft_eq
    exact Fin.ext_iff.mp
      ((rho_orbit_bijective hn hr1 hrs hrk hπ (weftProj n k (π 0))).1 (a₁ := ⟨ℓ₁, hℓ₁⟩)
        (a₂ := ⟨ℓ₂, hℓ₂⟩) hrho_eq)
  have ha_inj : ∀ m₁ < d_s, ∀ m₂ < d_s,
      ((∑ t ∈ Finset.range m₁, a (t : ℤ)) : ZMod d_s) =
        ((∑ t ∈ Finset.range m₂, a (t : ℤ)) : ZMod d_s) → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hsum_cast : ∀ m ≤ d_s,
        ((∑ t ∈ Finset.range m, a (t : ℤ) : ℤ) : ZMod n) =
          (topPerm n s k π ^ m) 0 := by
      intro m hm
      have hcongr : ∑ t ∈ Finset.range m, a (t : ℤ) =
          ((∑ t ∈ Finset.range m, gapWidth n s k π ((topPerm n s k π ^ t) 0) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        exact permToJumperA_natCast_of_lt (lt_of_lt_of_le ht hm) π
      rw [hcongr, Int.cast_natCast, topPerm_pow_eq_of_isClockwise hn hr1 hrs hrk hcw m 0,
        zero_add]
    have hwarp_eq : warpProj n s ((topPerm n s k π ^ m₁) 0) =
        warpProj n s ((topPerm n s k π ^ m₂) 0) := by
      have h1 := congrArg (warpProj n s) (hsum_cast m₁ hm₁.le)
      have h2 := congrArg (warpProj n s) (hsum_cast m₂ hm₂.le)
      rw [Int.cast_sum, map_sum] at h1 h2
      simp only [warpProj_intCast] at h1 h2
      exact h1.symm.trans (heq.trans h2)
    have htau_eq : (tau n s k π ^ m₁) (warpProj n s 0) =
        (tau n s k π ^ m₂) (warpProj n s 0) := by
      rw [tau_pow_warpProj hn hr1 hrs hrk hπ, tau_pow_warpProj hn hr1 hrs hrk hπ]
      exact hwarp_eq
    exact Fin.ext_iff.mp
      ((tau_orbit_bijective hn hr1 hrs hrk hπ (warpProj n s 0)).1 (a₁ := ⟨m₁, hm₁⟩)
        (a₂ := ⟨m₂, hm₂⟩) htau_eq)
  set σ_a_nat := ∑ t ∈ Finset.range d_s, gapWidth n s k π ((topPerm n s k π ^ t) 0)
  set σ_b_nat := ∑ t ∈ Finset.range d_k, gapHeight n s k π ((rightPerm n s ^ t) 0)
  have hσa_nat_eq : ∑ t ∈ Finset.range d_s, a (t : ℤ) = (σ_a_nat : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun t ht ↦ permToJumperA_natCast_of_lt (Finset.mem_range.mp ht) π
  have hσb_nat_eq : ∑ t ∈ Finset.range d_k, b (t : ℤ) = (σ_b_nat : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun t ht ↦ permToJumperB_natCast_of_lt (Finset.mem_range.mp ht) π
  have hdvd_b_nat : d_s * d_k ∣ σ_b_nat := by
    have hpow_full : (rightPerm n s ^ (n / d_s)) 0 = 0 := by
      have hord : rightPerm n s ^ (n / d_s) = 1 := by
        rw [← orderOf_rightPerm hn hr1 hrs hrk, pow_orderOf_eq_one]
      rw [hord, Equiv.Perm.one_apply]
    have hpi_full :
        π (0 + (((n / d_s) * s : ℕ) : ZMod n)) = π 0 := by
      rw [← rightPerm_pow_apply, hpow_full]
    rw [pi_add_mul_s_eq_of_isClockwise hn hr1 hrs hrk hcw (n / d_s) 0] at hpi_full
    have hsum0 : ((∑ t ∈ Finset.range (n / d_s),
        gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) : ℕ) : ZMod n) = 0 := by
      have h1 : π 0 - ((∑ t ∈ Finset.range (n / d_s),
          gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) : ℕ) : ZMod n) = π 0 - 0 := by
        rw [sub_zero, hpi_full]
      exact sub_right_injective h1
    have hcongr_b : ∑ t ∈ Finset.range (n / d_s),
        gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) =
        ∑ t ∈ Finset.range (n / d_s), gapHeight n s k π ((rightPerm n s ^ t) 0) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [rightPerm_pow_apply]
    rw [hcongr_b, sum_range_gapHeight_block hn hr1 hrs hrk hdvd hπ 0, Nat.cast_mul] at hsum0
    have hmul0 : ((M * σ_b_nat : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul]
      exact hsum0
    rw [ZMod.natCast_eq_zero_iff, ← hM_mul'] at hmul0
    exact Nat.dvd_of_mul_dvd_mul_left hM_pos hmul0
  have hdvd_a_nat : d_s * d_k ∣ σ_a_nat := by
    have hpow_full : (topPerm n s k π ^ (n / d_k)) 0 = 0 := by
      have hord : topPerm n s k π ^ (n / d_k) = 1 := by
        rw [← orderOf_topPerm hn hr1 hrs hrk π, pow_orderOf_eq_one]
      rw [hord, Equiv.Perm.one_apply]
    have htop_full := topPerm_pow_eq_of_isClockwise hn hr1 hrs hrk hcw (n / d_k) 0
    rw [hpow_full, zero_add, sum_range_gapWidth_block hn hr1 hrs hrk hdvd hπ 0,
      Nat.cast_mul] at htop_full
    have hmul0 : ((M * σ_a_nat : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul]
      exact htop_full.symm
    rw [ZMod.natCast_eq_zero_iff, ← hM_mul'] at hmul0
    exact Nat.dvd_of_mul_dvd_mul_left hM_pos hmul0
  have hcomm_tr : ∀ (u v : ℕ) (i : ZMod n),
      (rightPerm n s ^ v) ((topPerm n s k π ^ u) i) =
        (topPerm n s k π ^ u) ((rightPerm n s ^ v) i) := by
    intro u v i
    have hcomm : Commute (rightPerm n s) (topPerm n s k π) :=
      Equiv.Perm.ext fun z ↦ (topPerm_rightPerm_comm hn hr1 hrs hrk hπ z).symm
    exact Equiv.Perm.ext_iff.mp (hcomm.pow_pow v u) i
  have harea : σ_a_nat * σ_b_nat = d_s * d_k * r := by
    have htotal := sum_gapWidth_mul_gapHeight hn hr1 hrs hrk hπ
    have hnM : n / M = d_s * d_k := by
      apply Nat.mul_left_cancel hM_pos
      rw [Nat.mul_div_cancel' (⟨d_s * d_k, by rw [← hM_mul, mul_comm]⟩ : M ∣ n), mul_comm, hM_mul]
    have hwarp_shift : ∀ (z : ZMod n) (w : Fin M),
        warpProj n s (z + ((w.val * (n / M) : ℕ) : ZMod n)) = warpProj n s z := fun z w ↦ by
      rw [map_add, hwarp_zero (w.val * (n / M))
        (by rw [hnM]; exact dvd_mul_of_dvd_right (dvd_mul_right d_s d_k) _), add_zero]
    have hweft_shift : ∀ (z : ZMod n) (w : Fin M),
        weftProj n k (π (z + ((w.val * (n / M) : ℕ) : ZMod n))) = weftProj n k (π z) := by
      intro z w
      let z_int : ℤ := (w.val : ℤ) * (d_k : ℤ) * Nat.gcdB n s
      let q : ℕ := (z_int : ZMod n).val
      have hqs : ((q * s : ℕ) : ZMod n) = ((w.val * (n / M) : ℕ) : ZMod n) := by
        have hbez : (d_s : ZMod n) = (Nat.gcdB n s : ZMod n) * (s : ZMod n) := by
          have hg := congrArg (fun x : ℤ ↦ (x : ZMod n)) (Nat.gcd_eq_gcd_ab n s)
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
            zero_add] at hg
          rw [mul_comm] at hg
          exact hg
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, hnM, Nat.cast_mul, Nat.cast_mul]
        dsimp only [z_int]
        push_cast
        rw [hbez]
        ring
      have hz_eq : z + ((w.val * (n / M) : ℕ) : ZMod n) = (rightPerm n s ^ q) z := by
        rw [rightPerm_pow_apply, hqs]
      rw [hz_eq, ← rho_pow_weftProj hn hr1 hrs hrk hπ]
      have hq_div : Nat.gcd n k ∣ q := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hcast := congrArg (ZMod.castHom (Nat.gcd_dvd_left n k) (ZMod d_k))
          (ZMod.natCast_zmod_val (z_int : ZMod n))
        simp only [map_natCast, map_intCast] at hcast
        have hz0 : (z_int : ZMod d_k) = 0 := by
          dsimp only [z_int]
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_mul]
        exact hcast.trans hz0
      obtain ⟨c, hc⟩ := hq_div
      have hpow_dk : rho n s k π ^ Nat.gcd n k = 1 := by
        have h := pow_orderOf_eq_one (rho n s k π)
        rwa [orderOf_rho hn hr1 hrs hrk hπ] at h
      rw [hc, pow_mul, hpow_dk, one_pow, Equiv.Perm.one_apply]
    have hcoord_bij : Function.Bijective
        (fun p : Fin d_s × Fin d_k × Fin M ↦
          (rightPerm n s ^ p.2.1.val) ((topPerm n s k π ^ p.1.val) 0) +
            ((p.2.2.val * (n / M) : ℕ) : ZMod n)) := by
      have hcard : Fintype.card (Fin d_s × Fin d_k × Fin M) = Fintype.card (ZMod n) := by
        simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
        rw [← mul_assoc, hM_mul]
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
      rintro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ heq
      have hu_eq : u₁ = u₂ := by
        have hwarp := congrArg (warpProj n s) heq
        have hdrop : ∀ (u : Fin d_s) (v : Fin d_k) (w : Fin M),
            warpProj n s ((rightPerm n s ^ v.val) ((topPerm n s k π ^ u.val) 0) +
              ((w.val * (n / M) : ℕ) : ZMod n)) =
            (tau n s k π ^ u.val) (warpProj n s 0) := fun u v w ↦ by
          rw [hwarp_shift, rightPerm_pow_apply, map_add,
            hwarp_zero (v.val * s) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n s) _),
            add_zero, tau_pow_warpProj hn hr1 hrs hrk hπ]
        rw [hdrop u₁ v₁ w₁, hdrop u₂ v₂ w₂] at hwarp
        exact (tau_orbit_bijective hn hr1 hrs hrk hπ (warpProj n s 0)).1 hwarp
      rcases hu_eq with rfl
      have hv_eq : v₁ = v₂ := by
        have hweft := congrArg (fun z ↦ weftProj n k (π z)) heq
        rw [hweft_shift, hweft_shift, hcomm_tr, hcomm_tr] at hweft
        have hpi1 := pi_topPerm_pow n s k π u₁.val ((rightPerm n s ^ v₁.val) 0)
        have hpi2 := pi_topPerm_pow n s k π u₁.val ((rightPerm n s ^ v₂.val) 0)
        have hk0 : weftProj n k (((u₁.val * k : ℕ) : ZMod n)) = 0 :=
          hweft_zero (u₁.val * k) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n k) _)
        rw [hpi1, hpi2, map_add, map_add, hk0, add_zero, add_zero,
          ← rho_pow_weftProj hn hr1 hrs hrk hπ, ← rho_pow_weftProj hn hr1 hrs hrk hπ] at hweft
        exact (rho_orbit_bijective hn hr1 hrs hrk hπ (weftProj n k (π 0))).1 hweft
      rcases hv_eq with rfl
      have hw_cast : ((w₁.val * (n / M) : ℕ) : ZMod n) = ((w₂.val * (n / M) : ℕ) : ZMod n) :=
        add_left_cancel heq
      rw [← sub_eq_zero, hnM] at hw_cast
      have hdvd_w : (n : ℤ) ∣ (w₁.val : ℤ) * (d_s * d_k : ℕ) - (w₂.val : ℤ) * (d_s * d_k : ℕ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hw_cast ⊢
        exact hw_cast
      have hdvd_M' : (M : ℤ) ∣ (w₁.val : ℤ) - (w₂.val : ℤ) := by
        apply Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr (mul_pos hds_pos hdk_pos).ne')
        have hl : ((w₁.val : ℤ) - (w₂.val : ℤ)) * ((d_s * d_k : ℕ) : ℤ) =
            (w₁.val : ℤ) * (d_s * d_k : ℕ) - (w₂.val : ℤ) * (d_s * d_k : ℕ) := by ring
        have hr : (M : ℤ) * ((d_s * d_k : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hM_mul'
        rwa [hl, hr]
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (eq_of_dvd_sub_of_lt w₁.isLt w₂.isLt hdvd_M')))
    let e := Equiv.ofBijective _ hcoord_bij
    have hsum_eq : ∑ i : ZMod n, gapWidth n s k π i * gapHeight n s k π i =
        ∑ p : Fin d_s × Fin d_k × Fin M, gapWidth n s k π (e p) * gapHeight n s k π (e p) :=
      Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
    have hterm : ∀ p : Fin d_s × Fin d_k × Fin M,
        gapWidth n s k π (e p) * gapHeight n s k π (e p) =
          gapWidth n s k π ((topPerm n s k π ^ p.1.val) 0) *
            gapHeight n s k π ((rightPerm n s ^ p.2.1.val) 0) := by
      rintro ⟨u, v, w⟩
      have he_eq : e (u, v, w) = (rightPerm n s ^ v.val) ((topPerm n s k π ^ u.val) 0) +
          ((w.val * (n / M) : ℕ) : ZMod n) := rfl
      rw [he_eq]
      have hwarp_eq : warpProj n s ((rightPerm n s ^ v.val) ((topPerm n s k π ^ u.val) 0) +
          ((w.val * (n / M) : ℕ) : ZMod n)) =
          warpProj n s ((topPerm n s k π ^ u.val) 0) := by
        rw [hwarp_shift, rightPerm_pow_apply, map_add,
          hwarp_zero (v.val * s) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n s) _), add_zero]
      have hweft_eq : weftProj n k (π ((rightPerm n s ^ v.val) ((topPerm n s k π ^ u.val) 0) +
          ((w.val * (n / M) : ℕ) : ZMod n))) =
          weftProj n k (π ((rightPerm n s ^ v.val) 0)) := by
        rw [hweft_shift, hcomm_tr, pi_topPerm_pow, map_add]
        have hk0 : weftProj n k (((u.val * k : ℕ) : ZMod n)) = 0 :=
          hweft_zero (u.val * k) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n k) _)
        rw [hk0, add_zero]
      rw [gapWidth_eq_of_warpProj_eq hn hr1 hrs hrk hπ hwarp_eq,
        gapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ hweft_eq]
    have htotal' : ∑ p : Fin d_s × Fin d_k × Fin M,
        gapWidth n s k π (e p) * gapHeight n s k π (e p) = n * r := hsum_eq.symm.trans htotal
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p] at htotal'
    simp_rw [Fintype.sum_prod_type] at htotal'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htotal'
    have hsum_prod :
        (∑ x : Fin d_s, ∑ y : Fin d_k,
          M * (gapWidth n s k π ((topPerm n s k π ^ x.val) 0) *
            gapHeight n s k π ((rightPerm n s ^ y.val) 0))) =
        M * (σ_a_nat * σ_b_nat) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [σ_a_nat, σ_b_nat]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ gapWidth n s k π ((topPerm n s k π ^ t) 0)),
        Fin.sum_univ_eq_sum_range (fun t ↦ gapHeight n s k π ((rightPerm n s ^ t) 0))]
    rw [hsum_prod, ← hM_mul] at htotal'
    apply Nat.mul_left_cancel hM_pos
    calc M * (σ_a_nat * σ_b_nat) = d_s * d_k * M * r := htotal'
      _ = M * (d_s * d_k * r) := by ring
  refine isJumper_of_range hds_pos hdk_pos (permToJumperA_periodic n s k π)
    (permToJumperB_periodic n s k π) ha_rng hb_rng ⟨hb_inj, ?_⟩ ⟨ha_inj, ?_⟩ ?_
  · change (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_k, b (t : ℤ)
    rw [hσb_nat_eq]
    obtain ⟨q, hq⟩ := hdvd_b_nat
    exact ⟨(q : ℤ), by rw [hq]; push_cast; ring⟩
  · change (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_s, a (t : ℤ)
    rw [hσa_nat_eq]
    obtain ⟨q, hq⟩ := hdvd_a_nat
    exact ⟨(q : ℤ), by rw [hq]; push_cast; ring⟩
  · change (∑ t ∈ Finset.range d_s, a (t : ℤ)) * (∑ t ∈ Finset.range d_k, b (t : ℤ)) =
      (d_s : ℤ) * (d_k : ℤ) * ((n - s * k : ℕ) : ℤ)
    rw [hσa_nat_eq, hσb_nat_eq, show n - s * k = r by omega]
    exact_mod_cast harea

end Papers.arxiv_2306_03685
