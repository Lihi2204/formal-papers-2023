module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05522.Preliminaries

import Papers.arxiv_2305_05522.ShiftEquivariance
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Inclusion and Coset Equality (`arXiv:2305.05522`)

Multiplicative equivariance of Goodman's polynomial, root extraction for $\mu_d$, stabilizer
inclusion for $\mu_d$ on the residue multiset $\mathfrak{S}$ (Theorem 1), and coset multiset
equality (Corollary 1) from Samuel Goodman, *"On Power Sums and the Kummer Congruences"*
(`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.goodmanPoly_eval_mul_equivariance`:
  multiplicative equivariance $f(n x') \equiv g f(n) \pmod{p^{3a+t+v+2}}$ when $n, x' \perp p$,
  $(x')^{k'} \equiv g \pmod{p^{a+1}}$, and $g^d = 1$.
* `Papers.arxiv_2305_05522.theorem1_pointwise`:
  pointwise equivariance $f(n') \equiv g f(n) \pmod{p^{3a+t+v+2}}$ under $n' \equiv n x'
  \pmod{p^{a+1}}$ and $(x')^{k'} \equiv g \pmod{p^{a+1}}$.
* `Papers.arxiv_2305_05522.exists_pow_kPrime_eq_cast`:
  root extraction $(x')^{k'} \equiv g \pmod{p^{a+1}}$ for $d$-th roots of unity $g$.
* `Papers.arxiv_2305_05522.theorem1_stabilizer`:
  Theorem 1 ($g \cdot \mathfrak{S} = \mathfrak{S}$ for $g^d = 1$).
* `Papers.arxiv_2305_05522.corollary1_coset_eq`:
  Corollary 1 ($\mathfrak{S}_x = \mathfrak{S}_y$ when $x \equiv y \mu \pmod p$ with
  $\mu^{\gcd(k, p-1)} \equiv 1 \pmod p$).

## Source correspondence

* `main.tex`:
  - Section "Theorem 1": `goodmanPoly_eval_mul_equivariance`, `theorem1_pointwise`,
    `exists_pow_kPrime_eq_cast`, `theorem1_stabilizer`.
  - Section "Theorem 1", Corollary 1: `corollary1_coset_eq`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Multiplicative Equivariance of Goodman's Polynomial -/

private lemma shift_param_props {p a t k r k' d A : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_dvd : p ^ (2 * a + 1) ∣ k) (hk_eq : p ^ r * k' = k) (hk'_pos : 0 < k')
    (hk'_cop : k'.Coprime p) (hd_pos : 1 ≤ d) (hd_dvd : d ∣ p - 1)
    (hd_mul : Nat.gcd k (p - 1) * d = p - 1) (hk'_A : k' ∣ A) (hpa_A : p ^ a ∣ A)
    (v : ℕ) (hA_ge : k' * p ^ (3 * a + v + 1) ≤ A) :
    let w := (k + A * (p - 1)) * p ^ t / k'
    k' * w = (k + A * (p - 1)) * p ^ t ∧ 2 * p ^ (a + t + v) ≤ w ∧
      w ≡ 1 [MOD d] ∧ p ^ (a + t) ∣ w := by
  intro w
  have hk'_dvd_k : k' ∣ k := ⟨p ^ r, by rw [← hk_eq, mul_comm]⟩
  have hkw : k' * w = (k + A * (p - 1)) * p ^ t :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_add hk'_dvd_k (dvd_mul_of_dvd_left hk'_A _)) _)
  refine ⟨hkw, ?_, ?_, ?_⟩
  · have hmul : k' * (2 * p ^ (a + t + v)) ≤ k' * w := by
      rw [hkw]
      have h2_le : 2 ≤ p - 1 := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
      have hp_le : p ^ (a + v) ≤ p ^ (3 * a + v + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      calc k' * (2 * p ^ (a + t + v))
          = k' * p ^ (a + v) * 2 * p ^ t := by
              rw [show a + t + v = (a + v) + t by omega, pow_add]; ring
        _ ≤ A * (p - 1) * p ^ t := by
              have h1 : k' * p ^ (a + v) ≤ A := le_trans (Nat.mul_le_mul_left k' hp_le) hA_ge
              gcongr
        _ ≤ (k + A * (p - 1)) * p ^ t := by gcongr; exact Nat.le_add_left _ k
    exact Nat.le_of_mul_le_mul_left hmul hk'_pos
  · have : NeZero d := ⟨by omega⟩
    set c := Nat.gcd k (p - 1)
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right k (Nat.sub_pos_of_lt hp.one_lt)
    have hc_k' : c = Nat.gcd k' (p - 1) := by
      dsimp only [c]; rw [← hk_eq]; exact (prime_pow_coprime_pred hp r).gcd_mul_left_cancel k'
    obtain ⟨k₀, hk₀⟩ : c ∣ k' := hc_k' ▸ Nat.gcd_dvd_left k' (p - 1)
    have hk₀_cop : k₀.Coprime d := (Nat.mul_left_cancel hc_pos (by
      calc c * 1 = c := mul_one c
        _ = Nat.gcd k' (p - 1) := hc_k'
        _ = Nat.gcd (c * k₀) (c * d) := by rw [hk₀, hd_mul]
        _ = c * Nat.gcd k₀ d := Nat.gcd_mul_left c k₀ d)).symm
    have hcancel : k₀ * w = p ^ r * p ^ t * k₀ + A * d * p ^ t :=
      Nat.mul_left_cancel hc_pos (by
        calc c * (k₀ * w) = k' * w := by rw [hk₀, mul_assoc]
          _ = (k + A * (p - 1)) * p ^ t := hkw
          _ = (p ^ r * (c * k₀) + A * (c * d)) * p ^ t := by rw [← hk_eq, hk₀, hd_mul]
          _ = c * (p ^ r * p ^ t * k₀ + A * d * p ^ t) := by ring)
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcongr := congrArg (Nat.cast : ℕ → ZMod d) hcancel
    push_cast at hcongr
    rw [prime_zmod_eq_one_of_dvd_pred hp hd_pos hd_dvd, one_pow, one_pow, one_mul, one_mul,
      ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hcongr
    exact ((ZMod.isUnit_iff_coprime k₀ d).mpr hk₀_cop).mul_left_cancel (by simpa using hcongr)
  · have hpat_num : p ^ (a + t) ∣ k' * w := by
      rw [hkw, pow_add]
      exact mul_dvd_mul
        (dvd_add (dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1)) hk_dvd)
          (dvd_mul_of_dvd_left hpa_A (p - 1))) (dvd_refl (p ^ t))
    exact (hk'_cop.symm.pow_left (a + t)).dvd_of_dvd_mul_left hpat_num

/-- Multiplicative equivariance of `goodmanPoly`: if $n, x' \perp p$,
$(x')^{k'} \equiv g \pmod{p^{a+1}}$, and $g^d = 1$, then
$f(n x') \equiv g f(n) \pmod{p^{3a+t+v+2}}$. -/
theorem goodmanPoly_eval_mul_equivariance {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) (hg : g ^ dParam p k = 1)
    (x' : ℕ) (hx'_cop : x'.Coprime p)
    (hx'_pow : (x' : ZMod (p ^ (a + 1))) ^ (k / p ^ padicValNat p k) =
      ZMod.castHom (pow_dvd_pow p (by rw [modulusExp_def]; omega))
        (ZMod (p ^ (a + 1))) (g : ZMod (p ^ modulusExp a t (vParam p a t k))))
    {n : ℕ} (hn_cop : n.Coprime p) :
    (((goodmanPoly p a t k).eval ((n * x' : ℕ) : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k))) =
    (g : ZMod (p ^ modulusExp a t (vParam p a t k))) *
      (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
        ZMod (p ^ modulusExp a t (vParam p a t k))) := by
  have : Fact p.Prime := ⟨hp⟩
  let M := modulusExp a t (vParam p a t k)
  let v := vParam p a t k
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  set d := dParam p k
  have hd_pos : 1 ≤ d := dParam_pos hp.one_lt k
  have hd_dvd : d ∣ p - 1 := dParam_dvd p k
  have hv_le : v ≤ t := vParam_le_right p a t k
  have hk_v : p ^ (2 * a + 1 + v) ∣ k := (pow_two_mul_add_one_add_vParam_dvd hp hk_pos hk_dvd).2
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t
  set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  set r := padicValNat p k
  set k' := k / p ^ r
  obtain ⟨hk_eq, hk'_cop⟩ := pow_padicValNat_mul_div_and_coprime hp hk_pos.ne'
  have hk'_ne : k' ≠ 0 := fun h0 ↦ hk_pos.ne' (by
    have heq : p ^ r * k' = k := hk_eq
    rw [h0, mul_zero] at heq
    exact heq.symm)
  have hk'_pos : 0 < k' := Nat.pos_of_ne_zero hk'_ne
  have : NeZero k' := ⟨hk'_pos.ne'⟩
  have hu_pow : IsUnit ((p ^ (3 * a + v + 1) : ℕ) : ZMod k') :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hk'_cop.symm.pow_left (3 * a + v + 1))
  have hu_pow' : IsUnit ((p : ZMod k') ^ (3 * a + v + 1)) := by
    simpa [Nat.cast_pow] using hu_pow
  set z₁ : ZMod k' := -((p ^ a : ℕ) : ZMod k') * ((p ^ (3 * a + v + 1) : ℕ) : ZMod k')⁻¹
  set m₁ : ℕ := z₁.val + k'
  have hm₁_ge : k' ≤ m₁ := Nat.le_add_left k' z₁.val
  have hm₁_dvd : k' ∣ m₁ * p ^ (3 * a + v + 1) + p ^ a := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [show (m₁ : ZMod k') = z₁ by simp [m₁]]
    dsimp only [z₁]
    push_cast
    rw [mul_assoc, ZMod.inv_mul_of_unit _ hu_pow', mul_one, neg_add_cancel]
  set m₂ : ℕ := 2 * k' - m₁ % k'
  have hm₁_mod_lt : m₁ % k' < k' := Nat.mod_lt m₁ hk'_pos
  have hm₂_ge : k' + 1 ≤ m₂ := by omega
  have hm₁₂_dvd : k' ∣ m₁ + m₂ := ⟨m₁ / k' + 2, by
    nlinarith [Nat.div_add_mod m₁ k', Nat.sub_add_cancel (by omega : m₁ % k' ≤ 2 * k')]⟩
  have hpa_le_m₂ : p ^ a ≤ m₂ * p ^ (3 * a + v + 1) :=
    le_trans (Nat.pow_le_pow_right hp.pos (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  set A₁ : ℕ := m₁ * p ^ (3 * a + v + 1) + p ^ a
  set A₂ : ℕ := m₂ * p ^ (3 * a + v + 1) - p ^ a
  have hpa_A₁ : p ^ a ∣ A₁ :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : a ≤ 3 * a + v + 1)) m₁) (dvd_refl _)
  have hk'_A₂ : k' ∣ A₂ := by
    rw [← Int.natCast_dvd_natCast,
      show (A₂ : ℤ) = ((m₁ + m₂ : ℕ) : ℤ) * (p : ℤ) ^ (3 * a + v + 1) - (A₁ : ℤ) by
        dsimp only [A₁, A₂]; zify [hpa_le_m₂]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm₁₂_dvd) _)
      (Int.natCast_dvd_natCast.mpr hm₁_dvd)
  have hpa_A₂ : p ^ a ∣ A₂ :=
    Nat.dvd_sub
      (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : a ≤ 3 * a + v + 1)) m₂) (dvd_refl _)
  have hA₁_ge : k' * p ^ (3 * a + v + 1) ≤ A₁ :=
    le_trans (Nat.mul_le_mul_right _ hm₁_ge) (Nat.le_add_right _ _)
  have hA₂_ge : k' * p ^ (3 * a + v + 1) ≤ A₂ := by
    have hpa_le_pow : p ^ a ≤ p ^ (3 * a + v + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hk'1 : (k' + 1) * p ^ (3 * a + v + 1) ≤ m₂ * p ^ (3 * a + v + 1) :=
      Nat.mul_le_mul_right _ hm₂_ge
    dsimp only [A₂]; zify [hpa_le_m₂]; zify at hk'1 hpa_le_pow; linarith
  obtain ⟨hku, hu_ge, hu_d, hu_at⟩ := shift_param_props hp hp_odd hk_dvd hk_eq hk'_pos hk'_cop
    hd_pos hd_dvd (gcd_mul_dParam p k) hm₁_dvd hpa_A₁ v hA₁_ge
  obtain ⟨hku', hu'_ge, hu'_d, hu'_at⟩ := shift_param_props hp hp_odd hk_dvd hk_eq hk'_pos hk'_cop
    hd_pos hd_dvd (gcd_mul_dParam p k) hk'_A₂ hpa_A₂ v hA₂_ge
  set u := (k + A₁ * (p - 1)) * p ^ t / k'
  set u' := (k + A₂ * (p - 1)) * p ^ t / k'
  have hu'_pos : 0 < u' := by have := pow_pos hp.pos (a + t + v); omega
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have htot_M : Nat.totient (p ^ M) = p ^ (3 * a + t + v + 1) * (p - 1) := by
    have hM1 : M = (3 * a + t + v + 1) + 1 := by dsimp only [M]; omega
    rw [hM1, Nat.totient_prime_pow_succ hp]
  have hx'_e₁ : (x' : ZMod (p ^ M)) ^ e₁ = (x' : ZMod (p ^ M)) ^ (k' * u) := by
    have hexp : k' * u = e₁ + m₁ * Nat.totient (p ^ M) := by
      rw [htot_M, hku]; dsimp only [e₁, A₁]
      rw [show 3 * a + t + v + 1 = (3 * a + v + 1) + t by omega, pow_add]; ring
    have htot1 : (x' : ZMod (p ^ M)) ^ (m₁ * Nat.totient (p ^ M)) = 1 := by
      rw [mul_comm m₁ (Nat.totient (p ^ M)), pow_mul,
        zmod_pow_totient_eq_one_of_coprime (hx'_cop.pow_right M) (pow_pos hp.pos M), one_pow]
    rw [hexp, pow_add, htot1, mul_one]
  have hx'_e₂ : (x' : ZMod (p ^ M)) ^ e₂ = (x' : ZMod (p ^ M)) ^ (k' * u') := by
    have hexp : k' * u' = e₂ + m₂ * Nat.totient (p ^ M) := by
      rw [htot_M, hku']; dsimp only [e₂, A₂]; zify [hlt.le, hpa_le_m₂, hp.pos]
      rw [show 3 * a + t + v + 1 = (3 * a + v + 1) + t by omega, pow_add]; ring
    have htot2 : (x' : ZMod (p ^ M)) ^ (m₂ * Nat.totient (p ^ M)) = 1 := by
      rw [mul_comm m₂ (Nat.totient (p ^ M)), pow_mul,
        zmod_pow_totient_eq_one_of_coprime (hx'_cop.pow_right M) (pow_pos hp.pos M), one_pow]
    rw [hexp, pow_add, htot2, mul_one]
  set X_Z : ℤ := (x' : ℤ) ^ k'
  set G_Z : ℤ := ((g : ZMod (p ^ M)).val : ℤ)
  have hG_Z_cast : (G_Z : ZMod (p ^ M)) = (g : ZMod (p ^ M)) := by
    dsimp only [G_Z]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hXG_a1 : (p : ℤ) ^ (a + 1) ∣ X_Z - G_Z := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have hcast_eq : (G_Z : ZMod (p ^ (a + 1))) =
        ZMod.castHom (pow_dvd_pow p (by rw [modulusExp_def]; omega))
          (ZMod (p ^ (a + 1))) (g : ZMod (p ^ M)) := by
      simpa using congrArg
        (ZMod.castHom (pow_dvd_pow p (by omega : a + 1 ≤ M))
          (ZMod (p ^ (a + 1)))) hG_Z_cast
    rw [hcast_eq, ← hx'_pow]; simp [X_Z]
  have hG_ndvd : ¬ (p : ℤ) ∣ G_Z :=
    (isUnit_intCast_zmod_prime_pow_iff hp hM_pos G_Z).mp (hG_Z_cast ▸ g.isUnit)
  have hg_pow_u : (g : ZMod (p ^ M)) ^ u = (g : ZMod (p ^ M)) := by
    simpa [Units.val_pow_eq_pow_val] using
      congrArg (Units.val : (ZMod (p ^ M))ˣ → ZMod (p ^ M)) (pow_eq_pow_of_modEq hg hu_d)
  have hg_pow_u' : (g : ZMod (p ^ M)) ^ u' = (g : ZMod (p ^ M)) := by
    simpa [Units.val_pow_eq_pow_val] using
      congrArg (Units.val : (ZMod (p ^ M))ˣ → ZMod (p ^ M)) (pow_eq_pow_of_modEq hg hu'_d)
  have hL_mod_d : p ^ (a + t + v) ≡ 1 [MOD d] := by
    have : NeZero d := ⟨by omega⟩; rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    rw [prime_zmod_eq_one_of_dvd_pred hp hd_pos hd_dvd, one_pow]
  have h2at1_uu' : p ^ (2 * a + t + v + 1) ∣ u + u' := by
    have hnum_dvd : p ^ (2 * a + t + v + 1) ∣ k' * (u + u') := by
      rw [show k' * (u + u') = (2 * k + (m₁ + m₂) * p ^ (3 * a + v + 1) * (p - 1)) * p ^ t by
        rw [mul_add, hku, hku']; dsimp only [A₁, A₂]; zify [hpa_le_m₂, hp.pos]; ring,
        show 2 * a + t + v + 1 = (2 * a + 1 + v) + t by omega, pow_add]
      exact mul_dvd_mul (dvd_add (dvd_mul_of_dvd_right hk_v 2)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (pow_dvd_pow p (by omega : 2 * a + 1 + v ≤ 3 * a + v + 1)) (m₁ + m₂)) (p - 1)))
        (dvd_refl (p ^ t))
    exact (hk'_cop.symm.pow_left (2 * a + t + v + 1)).dvd_of_dvd_mul_left hnum_dvd
  have hGd_ER : (p : ℤ) ^ (2 * a + t + v + 1) ∣ G_Z ^ d - 1 := by
    have hg_M : (g : ZMod (p ^ M)) ^ d = 1 := by
      simpa [Units.val_pow_eq_pow_val] using
        congrArg (Units.val : (ZMod (p ^ M))ˣ → ZMod (p ^ M)) hg
    have hcast_M : ((G_Z ^ d - 1 : ℤ) : ZMod (p ^ M)) = 0 := by
      simpa [hG_Z_cast, sub_eq_zero] using hg_M
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast_M
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only [M]; omega)) hcast_M
  have hS_sum_dvd := geomSumZ_add_symm_dvd hp hp_odd hv_le hd_pos hXG_a1 hG_ndvd hGd_ER hL_mod_d
    hu_ge hu'_ge hu_d hu'_d hu_at hu'_at h2at1_uu'
  have hS_u'_at : (p : ℤ) ^ (a + t) ∣ geomSumZ X_Z G_Z u' := by
    have hp1 : (p : ℤ) ∣ X_Z - G_Z := dvd_trans (by simp) hXG_a1
    have hvu' : a + t ≤ padicValNat p u' := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hu'_pos.ne').mp hu'_at
    rw [geomSumZ_def]
    exact dvd_trans (pow_dvd_pow (p : ℤ) hvu')
      (int_geomSum_dvd_of_modEq hp hp_odd hp1 hG_ndvd u')
  have hn_e_diff : (p : ℤ) ^ (a + t + 1) ∣ (n : ℤ) ^ e₂ - (n : ℤ) ^ e₁ := by
    refine zmod_pow_sub_pow_dvd hp hn_cop (Nat.modEq_iff_dvd.mpr ?_)
    rw [show ((e₁ : ℤ) - (e₂ : ℤ)) = 2 * ((p : ℤ) ^ (a + t) * ((p : ℤ) - 1)) by
      dsimp only [e₁, e₂]; zify [hlt.le, hp.pos]; ring,
      show ((p ^ (a + t) * (p - 1) : ℕ) : ℤ) = (p : ℤ) ^ (a + t) * ((p : ℤ) - 1) by
        zify [hp.pos]]
    exact dvd_mul_left _ 2
  have hcomb : (p : ℤ) ^ M ∣
      (n : ℤ) ^ e₁ * (X_Z ^ u - G_Z ^ u) + (n : ℤ) ^ e₂ * (X_Z ^ u' - G_Z ^ u') := by
    rw [show (n : ℤ) ^ e₁ * (X_Z ^ u - G_Z ^ u) + (n : ℤ) ^ e₂ * (X_Z ^ u' - G_Z ^ u') =
        (n : ℤ) ^ e₁ * ((X_Z - G_Z) * (geomSumZ X_Z G_Z u + geomSumZ X_Z G_Z u')) +
          ((n : ℤ) ^ e₂ - (n : ℤ) ^ e₁) * (X_Z - G_Z) * geomSumZ X_Z G_Z u' by
      rw [← sub_mul_geomSumZ X_Z G_Z u, ← sub_mul_geomSumZ X_Z G_Z u']; ring]
    have hM_le2 : M ≤ (a + t + 1) + (a + 1) + (a + t) := by omega
    refine dvd_add (dvd_mul_of_dvd_right (by
      rw [show M = (a + 1) + (2 * a + t + v + 1) by dsimp only [M]; omega, pow_add]
      exact mul_dvd_mul hXG_a1 hS_sum_dvd) _)
      (dvd_trans (pow_dvd_pow (p : ℤ) hM_le2) (by
        rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hn_e_diff hXG_a1) hS_u'_at))
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hcomb
  push_cast at hcomb
  have hXu : ((X_Z : ZMod (p ^ M)) ^ u) = (x' : ZMod (p ^ M)) ^ e₁ := by
    rw [hx'_e₁]; simp [X_Z, pow_mul]
  have hXu' : ((X_Z : ZMod (p ^ M)) ^ u') = (x' : ZMod (p ^ M)) ^ e₂ := by
    rw [hx'_e₂]; simp [X_Z, pow_mul]
  rw [hG_Z_cast, hg_pow_u, hg_pow_u', hXu, hXu'] at hcomb
  have hgoal : (n : ZMod (p ^ M)) ^ e₁ * (x' : ZMod (p ^ M)) ^ e₁ +
      (n : ZMod (p ^ M)) ^ e₂ * (x' : ZMod (p ^ M)) ^ e₂ =
      (g : ZMod (p ^ M)) * ((n : ZMod (p ^ M)) ^ e₁ + (n : ZMod (p ^ M)) ^ e₂) := by
    linear_combination hcomb
  change (((goodmanPoly p a t k).eval ((n * x' : ℕ) : ℤ) : ℤ) : ZMod (p ^ M)) =
    (g : ZMod (p ^ M)) * (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M))
  simpa [goodmanPoly_eval, e₁, e₂, mul_pow] using hgoal

/-! ### Theorem 1 and Corollary 1 -/

/-- Pointwise equivariance for Goodman's polynomial: if $n \perp p$,
$n' \equiv n x' \pmod{p^{a+1}}$, and $(x')^{k'} \equiv g \pmod{p^{a+1}}$ where $g^d = 1$, then
$f(n') \equiv g f(n) \pmod{p^{3a+t+v+2}}$. -/
theorem theorem1_pointwise {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) (hg : g ^ dParam p k = 1)
    (x' : ℕ) (hx'_cop : x'.Coprime p)
    (hx'_pow : (x' : ZMod (p ^ (a + 1))) ^ (k / p ^ padicValNat p k) =
      ZMod.castHom (pow_dvd_pow p (by rw [modulusExp_def]; omega))
        (ZMod (p ^ (a + 1))) (g : ZMod (p ^ modulusExp a t (vParam p a t k))))
    {n n' : ℕ} (hn_cop : n.Coprime p) (hn'_mod : n' ≡ n * x' [MOD p ^ (a + 1)]) :
    (((goodmanPoly p a t k).eval (n' : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k))) =
    (g : ZMod (p ^ modulusExp a t (vParam p a t k))) *
      (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
        ZMod (p ^ modulusExp a t (vParam p a t k))) :=
  (goodmanPoly_eval_shift_eq hp hp_odd hk_pos hk_dvd x' hx'_cop hn_cop hn'_mod).trans
    (goodmanPoly_eval_mul_equivariance hp hp_odd hk_pos hk_dvd g hg x' hx'_cop hx'_pow hn_cop)

/-- Root extraction: for an odd prime $p$, $k > 0$, and
$g \in (\mathbb{Z}/p^{3a+t+v+2}\mathbb{Z})^\times$ with $g^d = 1$, there exists $x'$ coprime
to $p$ with $(x')^{k'} \equiv g \pmod{p^{a+1}}$. -/
theorem exists_pow_kPrime_eq_cast {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) (hg : g ^ dParam p k = 1) :
    ∃ x' : ℕ, x'.Coprime p ∧
      (x' : ZMod (p ^ (a + 1))) ^ (k / p ^ padicValNat p k) =
        ZMod.castHom (pow_dvd_pow p (by rw [modulusExp_def]; omega))
          (ZMod (p ^ (a + 1))) (g : ZMod (p ^ modulusExp a t (vParam p a t k))) := by
  obtain ⟨γ, hγ, hordγ_eq⟩ := cyclic_unit_generator hp hp_odd (Nat.succ_pos a)
  set ordγ := orderOf γ; have hordγ_pos : 0 < ordγ := orderOf_pos γ
  set π : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ →* (ZMod (p ^ (a + 1)))ˣ :=
    ZMod.unitsMap (pow_dvd_pow p (by rw [modulusExp_def]; omega))
  set u := π g; have hu_d : u ^ dParam p k = 1 := by rw [← map_pow, hg, map_one]
  obtain ⟨m, hm_eq⟩ := cyclic_zpowers_nat_pow γ u (hγ u)
  have hord_dvd : ordγ ∣ m * dParam p k := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hm_eq, hu_d]
  have hd_pos : 0 < dParam p k := dParam_pos hp.one_lt k
  have hgcd_dvd : Nat.gcd k (p - 1) ∣ m := by
    obtain ⟨q, hq⟩ := hord_dvd
    refine dvd_trans (dvd_mul_left _ (p ^ a)) ⟨q, Nat.mul_left_cancel hd_pos (by
      calc dParam p k * m = m * dParam p k := mul_comm _ _
        _ = ordγ * q := hq
        _ = (p ^ a * (Nat.gcd k (p - 1) * dParam p k)) * q := by
              rw [gcd_mul_dParam p k, hordγ_eq, Nat.succ_sub_one]
        _ = dParam p k * (p ^ a * Nat.gcd k (p - 1) * q) := by ring)⟩
  set k' := k / p ^ padicValNat p k
  have hk'_cop := (pow_padicValNat_mul_div_and_coprime hp hk_pos.ne').2
  have hgcd_k' : Nat.gcd k' ordγ = Nat.gcd k (p - 1) := by
    rw [hordγ_eq, Nat.succ_sub_one, Nat.gcd_comm,
      (hk'_cop.symm.pow_left a).gcd_mul_left_cancel (p - 1), Nat.gcd_comm]
    exact gcd_div_pow_padicValNat hp hk_pos
  obtain ⟨q_m, hq_m⟩ := hgcd_k' ▸ hgcd_dvd
  set e_int : ℤ := Nat.gcdA k' ordγ * (q_m : ℤ); set e : ℕ := (e_int % (ordγ : ℤ)).toNat
  have hek'_mod : e * k' ≡ m [MOD ordγ] := by
    rw [← Int.natCast_modEq_iff]
    have hnn : 0 ≤ e_int % (ordγ : ℤ) := Int.emod_nonneg e_int (by exact_mod_cast hordγ_pos.ne')
    have hm_eq_Z : (m : ℤ) = (k' : ℤ) * e_int + (ordγ : ℤ) * (Nat.gcdB k' ordγ * (q_m : ℤ)) := by
      rw [show (m : ℤ) = (Nat.gcd k' ordγ : ℤ) * (q_m : ℤ) by exact_mod_cast hq_m,
        Nat.gcd_eq_gcd_ab k' ordγ]; ring
    obtain ⟨q_div, hq_div⟩ : (ordγ : ℤ) ∣ (e : ℤ) - e_int := ⟨-(e_int / (ordγ : ℤ)), by
      rw [Int.toNat_of_nonneg hnn]; linarith [Int.emod_add_mul_ediv e_int ordγ]⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB k' ordγ * (q_m : ℤ) - (k' : ℤ) * q_div, ?_⟩
    have hmulZ : ((e * k' : ℕ) : ℤ) = (e : ℤ) * (k' : ℤ) := Nat.cast_mul e k'
    rw [hmulZ]; linear_combination hm_eq_Z - (k' : ℤ) * hq_div
  have hpow_y : (γ ^ e) ^ k' = u := by
    rw [← pow_mul, ← hm_eq]; exact pow_eq_pow_of_modEq (pow_orderOf_eq_one γ) hek'_mod
  have : NeZero (p ^ a.succ) := ⟨pow_ne_zero a.succ hp.ne_zero⟩
  set x' : ℕ := ((γ ^ e : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ (a + 1))).val
  have hx'_cast :
      (x' : ZMod (p ^ (a + 1))) = ((γ ^ e : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ (a + 1))) :=
    ZMod.natCast_zmod_val _
  have hx'_cop : x'.Coprime p :=
    ((ZMod.isUnit_iff_coprime x' (p ^ (a + 1))).mp (hx'_cast ▸ (γ ^ e).isUnit)).coprime_dvd_right
      (dvd_pow_self p (Nat.succ_ne_zero a))
  refine ⟨x', hx'_cop, ?_⟩; rw [hx'_cast, ← Units.val_pow_eq_pow_val, hpow_y]; rfl

private lemma exists_pow_kPrime_eq_one_and_modEq {p a k μ : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hμ : μ ^ Nat.gcd k (p - 1) ≡ 1 [MOD p]) :
    ∃ x' : ℕ, x'.Coprime p ∧
      (x' : ZMod (p ^ (a + 1))) ^ (k / p ^ padicValNat p k) = 1 ∧
      x' ≡ μ [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hgcd_pos : 0 < Nat.gcd k (p - 1) := Nat.gcd_pos_of_pos_right k (Nat.sub_pos_of_lt hp.one_lt)
  have hμ_cop : μ.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hpμ ↦ hp.not_dvd_one ((Nat.ModEq.dvd_iff hμ dvd_rfl).mp (dvd_pow hpμ hgcd_pos.ne'))
  have hu₀ : IsUnit (μ : ZMod p) := (ZMod.isUnit_iff_coprime μ p).mpr hμ_cop
  set π : (ZMod (p ^ (a + 1)))ˣ →* (ZMod p)ˣ :=
    ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero a))
  have hπ_surj : Function.Surjective π :=
    ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero a))
  obtain ⟨ũ, hũ⟩ := hπ_surj hu₀.unit
  obtain ⟨γ, hγ, hordγ_eq⟩ := cyclic_unit_generator hp hp_odd (Nat.succ_pos a)
  set ordγ := orderOf γ
  obtain ⟨s, hs_eq⟩ := cyclic_zpowers_nat_pow γ ũ (hγ ũ)
  have hπγ_gen : ∀ w : (ZMod p)ˣ, w ∈ Subgroup.zpowers (π γ) := by
    intro w; obtain ⟨w', rfl⟩ := hπ_surj w
    obtain ⟨m_z, hm_z⟩ := Subgroup.mem_zpowers_iff.mp (hγ w')
    exact Subgroup.mem_zpowers_iff.mpr ⟨m_z, by rw [← map_zpow, hm_z]⟩
  have hord_πγ : orderOf (π γ) = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hπγ_gen, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hu₀_gcd : hu₀.unit ^ Nat.gcd k (p - 1) = 1 := by
    ext; simpa [Units.val_pow_eq_pow_val, ← ZMod.natCast_eq_natCast_iff] using hμ
  have hd_dvd_s : dParam p k ∣ s := by
    have hpow_1 : (π γ) ^ (s * Nat.gcd k (p - 1)) = 1 := by
      rw [pow_mul, ← map_pow, hs_eq, hũ, hu₀_gcd]
    have hdvd_ord : orderOf (π γ) ∣ s * Nat.gcd k (p - 1) := orderOf_dvd_iff_pow_eq_one.mpr hpow_1
    rw [hord_πγ] at hdvd_ord
    obtain ⟨q, hq⟩ := hdvd_ord
    refine ⟨q, Nat.mul_left_cancel hgcd_pos (by
      calc Nat.gcd k (p - 1) * s = s * Nat.gcd k (p - 1) := mul_comm _ _
        _ = (p - 1) * q := hq
        _ = (Nat.gcd k (p - 1) * dParam p k) * q := by rw [gcd_mul_dParam p k]
        _ = Nat.gcd k (p - 1) * (dParam p k * q) := by ring)⟩
  obtain ⟨i, hi⟩ := hd_dvd_s
  have : NeZero (p ^ a.succ) := ⟨pow_ne_zero a.succ hp.ne_zero⟩
  set y : (ZMod (p ^ (a + 1)))ˣ := γ ^ (p ^ a * dParam p k * i)
  set x' : ℕ := ((y : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ (a + 1))).val
  have hx'_cast : (x' : ZMod (p ^ (a + 1))) = (y : ZMod (p ^ (a + 1))) := ZMod.natCast_zmod_val _
  have hx'_cop : x'.Coprime p :=
    ((ZMod.isUnit_iff_coprime x' (p ^ (a + 1))).mp (hx'_cast ▸ y.isUnit)).coprime_dvd_right
      (dvd_pow_self p (Nat.succ_ne_zero a))
  set k' := k / p ^ padicValNat p k
  obtain ⟨qk, hqk⟩ := (gcd_div_pow_padicValNat hp hk_pos) ▸ Nat.gcd_dvd_left k' (p - 1)
  have hy_k' : (x' : ZMod (p ^ (a + 1))) ^ k' = 1 := by
    rw [hx'_cast, ← Units.val_pow_eq_pow_val]
    have hy1 : y ^ k' = 1 := by
      have hord_eq' : ordγ = p ^ a * (Nat.gcd k (p - 1) * dParam p k) := by
        rw [hordγ_eq, Nat.succ_sub_one, gcd_mul_dParam p k]
      dsimp only [y]; rw [← pow_mul, hqk]
      rw [show p ^ a * dParam p k * i * (Nat.gcd k (p - 1) * qk) = ordγ * (i * qk) by
        rw [hord_eq']; ring, pow_mul, pow_orderOf_eq_one γ, one_pow]
    simp [hy1]
  have hx'_mod : x' ≡ μ [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcast_p : (x' : ZMod p) = ((π y : (ZMod p)ˣ) : ZMod p) := by
      have h1 : (x' : ZMod p) =
          ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero a)) (ZMod p)
            (x' : ZMod (p ^ (a + 1))) := by simp
      rw [h1, hx'_cast]; rfl
    have hπy : π y = hu₀.unit := by
      dsimp only [y]
      rw [map_pow, show p ^ a * dParam p k * i = p ^ a * (dParam p k * i) by ring, ← hi,
        pow_mul', ← map_pow, hs_eq, hũ]
      have hpa_fix : ∀ n : ℕ, hu₀.unit ^ (p ^ n) = hu₀.unit := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          have hp1 : hu₀.unit ^ p = hu₀.unit := by
            have hpred : hu₀.unit ^ (p - 1) = 1 := by
              rw [← ZMod.card_units p]; exact pow_card_eq_one
            calc hu₀.unit ^ p = hu₀.unit ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.pos]
              _ = hu₀.unit ^ (p - 1) * hu₀.unit := pow_succ _ _
              _ = 1 * hu₀.unit := by rw [hpred]
              _ = hu₀.unit := one_mul _
          rw [pow_succ, pow_mul, ih, hp1]
      exact hpa_fix a
    rw [hcast_p, hπy]; simp
  exact ⟨x', hx'_cop, hy_k', hx'_mod⟩

private lemma multiset_filterMap_congr {α β : Type*} (m : Multiset α) (f₁ f₂ : α → Option β)
    (h : ∀ x ∈ m, f₁ x = f₂ x) : m.filterMap f₁ = m.filterMap f₂ := by
  induction m using Quotient.inductionOn with
  | _ l =>
    simp only [Multiset.quot_mk_to_coe, Multiset.filterMap_coe]
    congr 1; exact List.filterMap_congr fun x hx ↦ h x (by simpa using hx)

private lemma filterMap_val_filter_of_none {α β : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → Option β) (hnone : ∀ x ∈ s, ¬ P x → f x = none) :
    (s.filter P).val.filterMap f = s.val.filterMap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hnone_s : ∀ x ∈ s, ¬ P x → f x = none := fun x hx ↦ hnone x (Finset.mem_insert_of_mem hx)
    by_cases hPa : P a
    · rw [Finset.filter_insert]; split_ifs
      rw [Finset.insert_val_of_notMem (by simp [ha]), Finset.insert_val_of_notMem ha,
        Multiset.filterMap_cons, Multiset.filterMap_cons, ih hnone_s]
    · rw [Finset.filter_insert]; split_ifs
      rw [Finset.insert_val_of_notMem ha, Multiset.filterMap_cons,
        hnone a (Finset.mem_insert_self a s) hPa, ih hnone_s]
      simp

private def mulShiftIcc (P x' n : ℕ) : ℕ := (n * x' - 1) % P + 1

private lemma mulShiftIcc_mem {P x' n : ℕ} (hP : 0 < P) (_hn : n ∈ Finset.Icc 1 P) :
    mulShiftIcc P x' n ∈ Finset.Icc 1 P := by
  rw [Finset.mem_Icc]
  have hlt : (n * x' - 1) % P < P := Nat.mod_lt _ hP
  dsimp only [mulShiftIcc]
  exact ⟨by omega, by omega⟩

private lemma mulShiftIcc_modEq {P x' n : ℕ} (hP : 0 < P) (hn : 1 ≤ n) (hx' : 1 ≤ x') :
    mulShiftIcc P x' n ≡ n * x' [MOD P] := by
  have : NeZero P := ⟨hP.ne'⟩; have h1 : 1 ≤ n * x' := Nat.mul_pos hn hx'
  rw [← ZMod.natCast_eq_natCast_iff]; dsimp only [mulShiftIcc]; push_cast
  rw [ZMod.natCast_mod, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]; ring

private lemma mulShiftIcc_injOn {P x' : ℕ} (hP : 0 < P) (hx' : x'.Coprime P) :
    Set.InjOn (mulShiftIcc P x') (Finset.Icc 1 P : Set ℕ) := by
  rcases eq_or_ne P 1 with rfl | hP1
  · intro n₁ hn₁ n₂ hn₂ _; rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; omega
  have : NeZero P := ⟨hP.ne'⟩
  have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hx'; omega
  intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
  have hn_mod : n₁ ≡ n₂ [MOD P] := Nat.ModEq.cancel_right_of_coprime hx'.symm
    ((mulShiftIcc_modEq hP hn₁.1 hx'_pos).symm.trans (heq ▸ mulShiftIcc_modEq hP hn₂.1 hx'_pos))
  have hsub_mod : n₁ - 1 ≡ n₂ - 1 [MOD P] := by
    rw [← ZMod.natCast_eq_natCast_iff] at hn_mod ⊢
    rw [Nat.cast_sub hn₁.1, Nat.cast_sub hn₂.1, hn_mod]
  have hsub_eq : n₁ - 1 = n₂ - 1 := Nat.ModEq.eq_of_lt_of_lt hsub_mod (by omega) (by omega)
  omega

/-- **Theorem 1**: For an odd prime $p$, $a, t \ge 0$, $k > 0$ with $p^{2a+1} \mid k$, and any
$d$-th root of unity $g \in (\mathbb{Z}/p^{3a+t+v+2}\mathbb{Z})^\times$, the action of $g$
stabilizes the residue multiset $\mathfrak{S}$: $g \cdot \mathfrak{S} = \mathfrak{S}$. -/
theorem theorem1_stabilizer {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) (hg : g ^ dParam p k = 1) :
    g • residueMultiset p a t k = residueMultiset p a t k := by
  have : Fact p.Prime := ⟨hp⟩
  let M := modulusExp a t (vParam p a t k)
  obtain ⟨x', hx'_cop, hx'_pow⟩ := exists_pow_kPrime_eq_cast hp hp_odd hk_pos g hg
  set P := p ^ (a + 1)
  have hP_pos : 0 < P := pow_pos hp.pos (a + 1)
  have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hp.ne_one] at hx'_cop
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t
  set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  have he₁_pos : 1 ≤ e₁ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂_pos : 1 ≤ e₂ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have hM_pos : 1 ≤ M := by dsimp only [M]; rw [modulusExp_def]; omega
  classical
  let f_elem : ℕ → Option (ZMod (p ^ M))ˣ := fun n ↦
    let r : ZMod (p ^ M) := ((goodmanPoly p a t k).eval (n : ℤ) : ℤ)
    if h : IsUnit r then some h.unit else none
  have hres_eq : residueMultiset p a t k = (Finset.Icc 1 P).val.filterMap f_elem := by
    rw [residueMultiset_def]
    refine multiset_filterMap_congr _ _ _ fun n _ ↦ ?_
    dsimp only [f_elem]
    split_ifs with h1 <;> simp_all
  set U := (Finset.Icc 1 P).filter (fun n ↦ n.Coprime p)
  have hnone : ∀ n ∈ Finset.Icc 1 P, ¬ n.Coprime p → f_elem n = none := by
    intro n _ hn_ncop
    have hpn : p ∣ n := by
      by_contra hnp; exact hn_ncop (hp.coprime_iff_not_dvd.mpr hnp).symm
    have hp_eval : (p : ℤ) ∣ (goodmanPoly p a t k).eval (n : ℤ) := by
      rw [goodmanPoly_eval]
      exact dvd_add (dvd_pow (Int.natCast_dvd_natCast.mpr hpn) (by omega))
        (dvd_pow (Int.natCast_dvd_natCast.mpr hpn) (by omega))
    have hnunit : ¬ IsUnit (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M)) := by
      rw [isUnit_intCast_zmod_prime_pow_iff hp hM_pos]; exact not_not.mpr hp_eval
    dsimp only [f_elem]; split_ifs; rfl
  have hfilter_eq : (Finset.Icc 1 P).val.filterMap f_elem = U.val.filterMap f_elem :=
    (filterMap_val_filter_of_none (Finset.Icc 1 P) (fun n ↦ n.Coprime p) f_elem hnone).symm
  have hσ_sub : U.image (mulShiftIcc P x') ⊆ U := by
    intro y hy; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hn_icc, hn_cop⟩ := Finset.mem_filter.mp hn
    have hmod_p : mulShiftIcc P x' n ≡ n * x' [MOD p] :=
      Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
        (mulShiftIcc_modEq hP_pos (Finset.mem_Icc.mp hn_icc).1 hx'_pos)
    have hcop_y : (mulShiftIcc P x' n).Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hpy
      rw [← ZMod.natCast_eq_natCast_iff] at hmod_p; rw [← ZMod.natCast_eq_zero_iff] at hpy
      push_cast at hmod_p; rw [hpy, zero_eq_mul] at hmod_p
      rcases hmod_p with hn0 | hx0
      · exact (hp.coprime_iff_not_dvd.mp hn_cop.symm) ((ZMod.natCast_eq_zero_iff n p).mp hn0)
      · exact (hp.coprime_iff_not_dvd.mp hx'_cop.symm) ((ZMod.natCast_eq_zero_iff x' p).mp hx0)
    exact Finset.mem_filter.mpr ⟨mulShiftIcc_mem hP_pos hn_icc, hcop_y⟩
  have hσ_inj : Set.InjOn (mulShiftIcc P x') (U : Set ℕ) :=
    (mulShiftIcc_injOn hP_pos (hx'_cop.pow_right (a + 1))).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hσ_img : U.image (mulShiftIcc P x') = U :=
    Finset.eq_of_subset_of_card_le hσ_sub (Finset.card_image_of_injOn hσ_inj).ge
  have hU_val : U.val = U.val.map (mulShiftIcc P x') := by
    conv_lhs => rw [← hσ_img]
    exact Finset.image_val_of_injOn hσ_inj
  rw [residueMultiset_smul, hres_eq, hfilter_eq]
  conv_rhs => rw [hU_val, Multiset.filterMap_map]
  rw [Multiset.map_filterMap]
  refine multiset_filterMap_congr U.val _ _ fun n hn ↦ ?_
  obtain ⟨hn_icc, hn_cop⟩ := Finset.mem_filter.mp (Finset.mem_val.mp hn)
  have hmod := mulShiftIcc_modEq hP_pos (Finset.mem_Icc.mp hn_icc).1 hx'_pos
  have hpt := theorem1_pointwise hp hp_odd hk_pos hk_dvd g hg x' hx'_cop hx'_pow hn_cop hmod
  dsimp only [f_elem]
  let r₁ : ZMod (p ^ M) := (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M))
  let r₂ : ZMod (p ^ M) :=
    (((goodmanPoly p a t k).eval ((mulShiftIcc P x' n : ℕ) : ℤ) : ℤ) : ZMod (p ^ M))
  change (Option.map (g * ·) (if h : IsUnit r₁ then some h.unit else none) :
      Option (ZMod (p ^ M))ˣ) =
    if h : IsUnit r₂ then some h.unit else none
  have hr_eq : r₂ = (g : ZMod (p ^ M)) * r₁ := hpt
  by_cases hu₁ : IsUnit r₁
  · have hu₂ : IsUnit r₂ := hr_eq ▸ g.isUnit.mul hu₁
    split_ifs; simp [Units.ext_iff, hr_eq]
  · have hu₂ : ¬ IsUnit r₂ := fun hu₂ ↦
      hu₁ (by simpa [hr_eq, ← mul_assoc] using (g⁻¹).isUnit.mul hu₂)
    split_ifs; rfl

/-- **Corollary 1**: For an odd prime $p$, $a, t \ge 0$, $k > 0$ with $p^{2a+1} \mid k$, and
residues $x, y$ with $x \equiv y \mu \pmod p$ for some $\mu$ satisfying $\mu^{\gcd(k, p-1)} \equiv 1
\pmod p$, the coset residue multisets are equal: $\mathfrak{S}_x = \mathfrak{S}_y$. -/
theorem corollary1_coset_eq {p a t k x y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (μ : ℕ)
    (hμ : μ ^ Nat.gcd k (p - 1) ≡ 1 [MOD p]) (hxy : x ≡ y * μ [MOD p]) :
    cosetResidueMultiset p a t k x = cosetResidueMultiset p a t k y := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cosetResidueMultiset_def, cosetResidueMultiset_def]
  by_cases hpy : p ∣ y
  · have hpx : p ∣ x := by
      rw [← ZMod.natCast_eq_natCast_iff] at hxy; rw [← ZMod.natCast_eq_zero_iff] at hpy ⊢
      push_cast at hxy; rw [hxy, hpy, zero_mul]
    congr 2; refine Finset.filter_congr fun n _ ↦ ?_
    have hxy_mod : x ≡ y [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, (ZMod.natCast_eq_zero_iff x p).mpr hpx,
        (ZMod.natCast_eq_zero_iff y p).mpr hpy]
    exact ⟨fun h ↦ h.trans hxy_mod, fun h ↦ h.trans hxy_mod.symm⟩
  · have hy_cop : y.Coprime p := (hp.coprime_iff_not_dvd.mpr hpy).symm
    obtain ⟨x', hx'_cop, hx'_pow, hx'_mod⟩ :=
      exists_pow_kPrime_eq_one_and_modEq hp hp_odd hk_pos hμ
    set P := p ^ (a + 1)
    have hP_pos : 0 < P := pow_pos hp.pos (a + 1)
    have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hp.ne_one] at hx'_cop
    have hx'_cop_P : x'.Coprime P := hx'_cop.pow_right (a + 1)
    set u_x' : (ZMod P)ˣ := ZMod.unitOfCoprime x' hx'_cop_P
    set x'' : ℕ := ((u_x'⁻¹ : (ZMod P)ˣ) : ZMod P).val
    have hx''_cast : (x'' : ZMod P) = ((u_x'⁻¹ : (ZMod P)ˣ) : ZMod P) := ZMod.natCast_zmod_val _
    have hx''_cop_P : x''.Coprime P :=
      (ZMod.isUnit_iff_coprime x'' P).mp (hx''_cast ▸ (u_x'⁻¹).isUnit)
    have hx''_cop : x''.Coprime p :=
      hx''_cop_P.coprime_dvd_right (dvd_pow_self p (Nat.succ_ne_zero a))
    have hx''_pos : 0 < x'' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hp.ne_one] at hx''_cop
    have hx'x''_mod : x' * x'' ≡ 1 [MOD p] := by
      have hmodP : x' * x'' ≡ 1 [MOD P] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast
        rw [hx''_cast, ← Units.val_one, ← mul_inv_cancel u_x', Units.val_mul]; simp [u_x']
      exact Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a)) hmodP
    set S_y := (Finset.Icc 1 P).filter (fun n ↦ n ≡ y [MOD p])
    set S_x := (Finset.Icc 1 P).filter (fun n ↦ n ≡ x [MOD p])
    have hsub_yx : S_y.image (mulShiftIcc P x') ⊆ S_x := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hn_icc, hn_mod⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨mulShiftIcc_mem hP_pos hn_icc, ?_⟩
      exact (Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
        (mulShiftIcc_modEq hP_pos (Finset.mem_Icc.mp hn_icc).1 hx'_pos)).trans
          ((hn_mod.mul hx'_mod).trans hxy.symm)
    have hsub_xy : S_x.image (mulShiftIcc P x'') ⊆ S_y := by
      intro z hz; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hn_icc, hn_mod⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨mulShiftIcc_mem hP_pos hn_icc, ?_⟩
      have h1 := Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
        (mulShiftIcc_modEq hP_pos (Finset.mem_Icc.mp hn_icc).1 hx''_pos)
      have h3 : (y * μ) * x'' ≡ y * (x' * x'') [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff] at hx'_mod ⊢; push_cast; rw [hx'_mod]; ring
      exact h1.trans (((hn_mod.trans hxy).mul_right x'').trans
        (h3.trans (by simpa using Nat.ModEq.mul_left y hx'x''_mod)))
    have hinj_yx : Set.InjOn (mulShiftIcc P x') (S_y : Set ℕ) :=
      (mulShiftIcc_injOn hP_pos hx'_cop_P).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hinj_xy : Set.InjOn (mulShiftIcc P x'') (S_x : Set ℕ) :=
      (mulShiftIcc_injOn hP_pos hx''_cop_P).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hcard_eq : S_y.card = S_x.card := by
      have h1 := (Finset.card_image_of_injOn hinj_yx).symm.trans_le (Finset.card_le_card hsub_yx)
      have h2 := (Finset.card_image_of_injOn hinj_xy).symm.trans_le (Finset.card_le_card hsub_xy)
      omega
    have himg_eq : S_y.image (mulShiftIcc P x') = S_x :=
      Finset.eq_of_subset_of_card_le hsub_yx
        ((Finset.card_image_of_injOn hinj_yx).symm ▸ hcard_eq.symm.le)
    have hSx_val : S_x.val = S_y.val.map (mulShiftIcc P x') := by
      conv_lhs => rw [← himg_eq]
      exact Finset.image_val_of_injOn hinj_yx
    rw [hSx_val, Multiset.map_map]; refine Multiset.map_congr rfl fun n hn ↦ ?_
    obtain ⟨hn_icc, hn_mod⟩ := Finset.mem_filter.mp (Finset.mem_val.mp hn)
    have hn_cop : n.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hpn
      rw [← ZMod.natCast_eq_natCast_iff] at hn_mod; rw [← ZMod.natCast_eq_zero_iff] at hpn
      rw [hpn] at hn_mod
      exact hpy ((ZMod.natCast_eq_zero_iff y p).mp hn_mod.symm)
    have hmod_P := mulShiftIcc_modEq hP_pos (Finset.mem_Icc.mp hn_icc).1 hx'_pos
    have hx'_pow1 : (x' : ZMod (p ^ (a + 1))) ^ (k / p ^ padicValNat p k) =
        ZMod.castHom (pow_dvd_pow p (by rw [modulusExp_def]; omega))
          (ZMod (p ^ (a + 1)))
          ((1 : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) :
            ZMod (p ^ modulusExp a t (vParam p a t k))) := by
      rw [hx'_pow, Units.val_one, map_one]
    have hpt := theorem1_pointwise hp hp_odd hk_pos hk_dvd 1 (one_pow _) x' hx'_cop hx'_pow1
      hn_cop hmod_P
    simpa using hpt

end Papers.arxiv_2305_05522
