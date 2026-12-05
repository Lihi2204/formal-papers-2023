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

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift Equivariance and Geometric-Sum Cancellation (`arXiv:2305.05522`)

Modular arithmetic helpers, binomial shift-invariance lemmas, additive shift equivariance
`goodmanPoly_eval_shift_eq`, and geometric-sum cancellation `geomSumZ_add_symm_dvd` for Samuel
Goodman, *"On Power Sums and the Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.goodmanPoly_eval_shift_eq`:
  additive shift invariance $f(n') \equiv f(n x') \pmod{p^{3a+t+v+2}}$ when $n' \equiv n x'
  \pmod{p^{a+1}}$.
* `Papers.arxiv_2305_05522.geomSumZ`:
  geometric sum $\sum_{i=0}^{m-1} X^{m - 1 - i} G^i$ over a commutative ring.
* `Papers.arxiv_2305_05522.geomSumZ_add_symm_dvd`:
  paired geometric-sum cancellation modulo $p^{2a+t+v+1}$.

## Source correspondence

* `main.tex`:
  - Section "Theorem 1", additive shift congruence and geometric-sum cancellation:
    `goodmanPoly_eval_shift_eq`, `geomSumZ`, `geomSumZ_add_symm_dvd`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Polynomial, Factorial, and Modular Helpers -/

/-- Exponential lower bound $2s + 1 \le 3^s$ for all $s \in \mathbb{N}$. -/
theorem three_pow_ge_two_mul_add_one (s : ℕ) : 2 * s + 1 ≤ 3 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by omega)
    omega

/-- Coprimality $\gcd(p^m, p - 1) = 1$ for any prime $p$ and $m \in \mathbb{N}$. -/
theorem prime_pow_coprime_pred {p : ℕ} (hp : p.Prime) (m : ℕ) : (p ^ m).Coprime (p - 1) :=
  ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left m

private lemma even_poly_zero_X_sq_dvd (R : Polynomial ℤ) (h0 : R.eval 0 = 0)
    (heven : R.comp (-Polynomial.X) = R) : Polynomial.X ^ 2 ∣ R := by
  obtain ⟨S, hS⟩ := (by simpa using Polynomial.dvd_iff_isRoot.mpr h0 : Polynomial.X ∣ R)
  have hS_odd : S = -S.comp (-Polynomial.X) := mul_left_cancel₀ Polynomial.X_ne_zero <| by
    calc Polynomial.X * S = R := hS.symm
      _ = (Polynomial.X * S).comp (-Polynomial.X) := by rw [← hS, heven]
      _ = Polynomial.X * (-S.comp (-Polynomial.X)) := by simp
  have hS0 : S.eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) hS_odd
    simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X, neg_zero] at hev
    linarith
  obtain ⟨T, hT⟩ := (by simpa using Polynomial.dvd_iff_isRoot.mpr hS0 : Polynomial.X ∣ S)
  exact ⟨T, by rw [hS, hT]; ring⟩

private lemma fallingProd_eq_factorial_mul_choose (m j : ℕ) :
    (∏ i ∈ Finset.range j, ((m : ℤ) - (i : ℤ))) = (j.factorial : ℤ) * (m.choose j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    rcases le_or_gt j m with hjm | hmj
    · have hchZ : (m.choose (j + 1) : ℤ) * ((j : ℤ) + 1) =
          (m.choose j : ℤ) * ((m : ℤ) - (j : ℤ)) := by
        have hnat := Nat.choose_succ_right_eq m j
        zify [hjm] at hnat
        exact hnat
      push_cast
      linear_combination (j.factorial : ℤ) * hchZ.symm
    · rw [Nat.choose_eq_zero_of_lt hmj, Nat.choose_eq_zero_of_lt (by omega)]
      simp

private lemma padicValNat_factorial_rec {p : ℕ} (hp : p.Prime) (j : ℕ) :
    padicValNat p j.factorial = j / p + padicValNat p (j / p).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  simp only [← Nat.factorization_def _ hp]
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hdvd : p ∣ j + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      have hj_eq : j = p * (q - 1) + (p - 1) := by
        zify [hq_pos, hp.pos]
        linarith [show (j : ℤ) + 1 = (p : ℤ) * (q : ℤ) by exact_mod_cast hq]
      have hdiv_j : j / p = q - 1 := by
        rw [hj_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one),
          add_zero]
      rw [Nat.factorial_succ, hq,
        Nat.factorization_mul (mul_ne_zero hp.ne_zero hq_pos.ne') (Nat.factorial_ne_zero j),
        Nat.factorization_mul hp.ne_zero hq_pos.ne',
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, hp.factorization_self,
        ih, Nat.mul_div_cancel_left q hp.pos, hdiv_j]
      have hq_fac : q.factorial = q * (q - 1).factorial := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ,
          show q - 1 + 1 = q by omega]
      rw [hq_fac, Nat.factorization_mul hq_pos.ne' (Nat.factorial_ne_zero (q - 1)),
        Finsupp.coe_add, Pi.add_apply]
      omega
    · have hdm := Nat.div_add_mod j p
      have hlt : j % p < p - 1 := by
        have h1 := Nat.mod_lt j hp.pos
        by_contra hge
        have heq : j % p = p - 1 := by omega
        exact hdvd ⟨j / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      have hdiv_eq : (j + 1) / p = j / p := by
        have hlt1 : j % p + 1 < p := by omega
        rw [show j + 1 = p * (j / p) + (j % p + 1) by omega, Nat.mul_add_div hp.pos,
          Nat.div_eq_of_lt hlt1, add_zero]
      rw [Nat.factorial_succ,
        Nat.factorization_mul (Nat.succ_ne_zero j) (Nat.factorial_ne_zero j),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add,
        hdiv_eq, ih]

private lemma two_add_padicValNat_factorial_le {p j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hj : 2 ≤ j) : 2 + padicValNat p j.factorial ≤ j := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hmain : ∀ m : ℕ, 1 ≤ m → (p - 1) * padicValNat p m.factorial + 1 ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases lt_or_ge m p with hmp | hpm
      · have hdiv : m / p = 0 := Nat.div_eq_of_lt hmp
        have h0 : padicValNat p (m / p).factorial = 0 := by
          rw [hdiv, Nat.factorial_zero]
          simp [Nat.padicValNat_def]
        rw [padicValNat_factorial_rec hp m, h0, hdiv, add_zero, mul_zero, zero_add]
        exact hm
      · set q := m / p
        have ihq := ih q (Nat.div_lt_self (by omega) hp.one_lt) (Nat.div_pos hpm hp.pos)
        rw [padicValNat_factorial_rec hp m]
        change (p - 1) * (q + padicValNat p q.factorial) + 1 ≤ m
        have hmul : p * q ≤ m := Nat.mul_div_le m p
        have hpq : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
        rw [Nat.mul_add, Nat.sub_mul, one_mul]
        omega
  have h2_le : 2 * padicValNat p j.factorial + 1 ≤ j :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1) (hmain j (by omega))
  rcases Nat.eq_zero_or_pos (padicValNat p j.factorial) with hv0 | hv_pos <;> omega

/-- Decomposition $m = p^{v_p(m)} (m / p^{v_p(m)})$ together with $(m / p^{v_p(m)}) \perp p$. -/
theorem pow_padicValNat_mul_div_and_coprime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ padicValNat p m * (m / p ^ padicValNat p m) = m ∧
      (m / p ^ padicValNat p m).Coprime p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def m hp]
  exact ⟨Nat.ordProj_mul_ordCompl_eq_self m p, (Nat.coprime_ordCompl hp hm).symm⟩

/-- Invariance of $\gcd(\cdot, p - 1)$ when dividing out the $p$-part of $k$. -/
theorem gcd_div_pow_padicValNat {p k : ℕ} (hp : p.Prime) (hk_pos : 0 < k) :
    Nat.gcd (k / p ^ padicValNat p k) (p - 1) = Nat.gcd k (p - 1) := by
  conv_rhs => rw [← (pow_padicValNat_mul_div_and_coprime hp hk_pos.ne').1]
  exact ((prime_pow_coprime_pred hp (padicValNat p k)).gcd_mul_left_cancel _).symm

/-- Euler's theorem in `ZMod M`: $a^{\varphi(M)} = 1$ whenever $a \perp M$ and $M \ge 1$. -/
theorem zmod_pow_totient_eq_one_of_coprime {a M : ℕ} (ha : a.Coprime M) (hM : 1 ≤ M) :
    (a : ZMod M) ^ Nat.totient M = 1 := by
  have : NeZero M := ⟨by omega⟩
  rw [← ZMod.coe_unitOfCoprime a ha, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]

/-- Periodicity of powers $g^u = g^w$ when $g^d = 1$ and $u \equiv w \pmod d$. -/
theorem pow_eq_pow_of_modEq {G : Type*} [Monoid G] {g : G} {d u w : ℕ}
    (hg : g ^ d = 1) (huw : u ≡ w [MOD d]) : g ^ u = g ^ w := by
  have hsub : ∀ a b : ℕ, a ≤ b → d ∣ b - a → g ^ b = g ^ a := by
    intro a b hab ⟨q, hq⟩
    have hb : b = a + d * q := by
      zify [hab]
      linarith [show (b : ℤ) - (a : ℤ) = (d : ℤ) * (q : ℤ) by exact_mod_cast hq]
    rw [hb, pow_add, pow_mul, hg, one_pow, mul_one]
  rcases le_total u w with huw_le | hwu_le
  · exact (hsub u w huw_le ((Nat.modEq_iff_dvd' huw_le).mp huw)).symm
  · exact hsub w u hwu_le ((Nat.modEq_iff_dvd' hwu_le).mp huw.symm)

/-- Euler-totient divisibility $p^{a+t+1} \mid n^{e_1} - n^{e_2}$ when $n \perp p$ and
$e_1 \equiv e_2 \pmod{p^{a+t}(p-1)}$. -/
theorem zmod_pow_sub_pow_dvd {p a t n e₁ e₂ : ℕ} (hp : p.Prime) (hn : n.Coprime p)
    (hmod : e₁ ≡ e₂ [MOD p ^ (a + t) * (p - 1)]) :
    (p : ℤ) ^ (a + t + 1) ∣ (n : ℤ) ^ e₁ - (n : ℤ) ^ e₂ := by
  have hpow1 : (n : ZMod (p ^ (a + t + 1))) ^ (p ^ (a + t) * (p - 1)) = 1 := by
    rw [← Nat.totient_prime_pow_succ hp (a + t)]
    exact zmod_pow_totient_eq_one_of_coprime (hn.pow_right (a + t + 1)) (pow_pos hp.pos _)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [sub_eq_zero] using pow_eq_pow_of_modEq hpow1 hmod

private lemma pow_sub_one_add_eq_one {R : Type*} [CommRing R] {G : R} {d L q y : ℕ}
    (hd : 1 ≤ d) (hGd : G ^ d = 1) (hLd : L ≡ 1 [MOD d]) (hq : 1 ≤ q)
    (hu : q * L + y ≡ 1 [MOD d]) : G ^ (q - 1 + y) = 1 := by
  have : NeZero d := ⟨by omega⟩
  have hqy1 : q + y ≡ 1 [MOD d] :=
    (by simpa using (Nat.ModEq.mul_left q hLd.symm).add_right y :
      q + y ≡ q * L + y [MOD d]).trans hu
  have hmod0 : q - 1 + y ≡ 0 [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff] at hqy1 ⊢
    rw [show q - 1 + y = (q + y) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q + y)]
    simp [hqy1]
  obtain ⟨m, hm⟩ := Nat.modEq_zero_iff_dvd.mp hmod0
  rw [hm, pow_mul, hGd, one_pow]

/-- Residue identity $(p : \mathrm{ZMod}\;d) = 1$ whenever $d \mid p - 1$ and $d \ge 1$. -/
theorem prime_zmod_eq_one_of_dvd_pred {p d : ℕ} (hp : p.Prime) (hd_pos : 1 ≤ d)
    (hd_dvd : d ∣ p - 1) : (p : ZMod d) = 1 := by
  have : NeZero d := ⟨by omega⟩
  have hdvd_z : ((p - 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) d).mpr hd_dvd
  rwa [Nat.cast_sub hp.pos, Nat.cast_one, sub_eq_zero] at hdvd_z

/-- Existence of a primitive root modulo $p^m$ for an odd prime $p$ and $m \ge 1$. -/
theorem cyclic_unit_generator {p m : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hm : 1 ≤ m) :
    ∃ γ : (ZMod (p ^ m))ˣ, (∀ x, x ∈ Subgroup.zpowers γ) ∧
      orderOf γ = p ^ (m - 1) * (p - 1) := by
  have hp2 : p ≠ 2 := by obtain ⟨q, rfl⟩ := hp_odd; omega
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨γ, hγ⟩ := (ZMod.isCyclic_units_of_prime_pow p hp hp2 m).exists_generator
  exact ⟨γ, hγ, by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]⟩

/-- Expressing any element of a finite cyclic subgroup generated by `γ` as a natural power
`γ ^ m`. -/
theorem cyclic_zpowers_nat_pow {G : Type*} [Group G] [Finite G] (γ x : G)
    (hx : x ∈ Subgroup.zpowers γ) : ∃ m : ℕ, γ ^ m = x := by
  obtain ⟨k_int, hk_int⟩ := Subgroup.mem_zpowers_iff.mp hx
  set ordγ := orderOf γ
  have hdiv : k_int % (ordγ : ℤ) + (ordγ : ℤ) * (k_int / (ordγ : ℤ)) = k_int :=
    Int.emod_add_mul_ediv k_int ordγ
  have hnn : 0 ≤ k_int % (ordγ : ℤ) :=
    Int.emod_nonneg k_int (by exact_mod_cast (orderOf_pos γ).ne')
  refine ⟨(k_int % (ordγ : ℤ)).toNat, ?_⟩
  calc γ ^ (k_int % (ordγ : ℤ)).toNat
      = γ ^ ((k_int % (ordγ : ℤ)).toNat : ℤ) := (zpow_natCast γ _).symm
    _ = γ ^ (k_int % (ordγ : ℤ)) := by rw [Int.toNat_of_nonneg hnn]
    _ = γ ^ (k_int % (ordγ : ℤ)) * (γ ^ ordγ) ^ (k_int / (ordγ : ℤ)) := by
          rw [pow_orderOf_eq_one γ, one_zpow, mul_one]
    _ = γ ^ (k_int % (ordγ : ℤ) + (ordγ : ℤ) * (k_int / (ordγ : ℤ))) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    _ = γ ^ k_int := by rw [hdiv]
    _ = x := hk_int

private lemma goodman_exps_cast {p a t k : ℕ} (hp : p.Prime) (hlt : p ^ a * (p - 1) < k) :
    (((k + p ^ a * (p - 1)) * p ^ t : ℕ) : ℤ) =
      (k : ℤ) * (p : ℤ) ^ t + (p : ℤ) ^ (a + t) * ((p : ℤ) - 1) ∧
    (((k - p ^ a * (p - 1)) * p ^ t : ℕ) : ℤ) =
      (k : ℤ) * (p : ℤ) ^ t - (p : ℤ) ^ (a + t) * ((p : ℤ) - 1) :=
  ⟨by zify [hp.pos]; rw [pow_add]; ring,
   by zify [hlt.le, hp.pos]; rw [pow_add]; ring⟩

/-! ### Binomial Shift Invariance and Geometric Sum Cancellation -/

private lemma choose_add_choose_symm_mul_pow_dvd {p a t k j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hj : 2 ≤ j) (c : ℤ) :
    ((p : ℤ) ^ modulusExp a t (vParam p a t k)) ∣
      (((k + p ^ a * (p - 1)) * p ^ t).choose j +
        ((k - p ^ a * (p - 1)) * p ^ t).choose j : ℤ) *
        ((p : ℤ) ^ (a + 1) * c) ^ j := by
  set v := vParam p a t k
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t
  set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  have hv_le : v ≤ t := vParam_le_right p a t k
  have hk_v : p ^ (2 * a + 1 + v) ∣ k := (pow_two_mul_add_one_add_vParam_dvd hp hk_pos hk_dvd).2
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set Q : Polynomial ℤ := ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℤ))
  set K_t : ℤ := (k : ℤ) * (p : ℤ) ^ t
  set D_t : ℤ := (p : ℤ) ^ (a + t) * ((p : ℤ) - 1)
  obtain ⟨he₁_eq, he₂_eq⟩ := goodman_exps_cast (t := t) hp hlt
  have hQ_sum : Q.eval (e₁ : ℤ) + Q.eval (e₂ : ℤ) =
      (j.factorial : ℤ) * ((e₁.choose j : ℤ) + (e₂.choose j : ℤ)) := by
    have h1 : Q.eval (e₁ : ℤ) = (j.factorial : ℤ) * (e₁.choose j : ℤ) := by
      simpa [Q, Polynomial.eval_prod] using fallingProd_eq_factorial_mul_choose e₁ j
    have h2 : Q.eval (e₂ : ℤ) = (j.factorial : ℤ) * (e₂.choose j : ℤ) := by
      simpa [Q, Polynomial.eval_prod] using fallingProd_eq_factorial_mul_choose e₂ j
    linarith
  have hKt_dvd : (p : ℤ) ^ (2 * a + 1 + t + v) ∣ K_t := by
    obtain ⟨q, hq⟩ := hk_v
    exact ⟨(q : ℤ), by
      dsimp only [K_t]
      rw [show (k : ℤ) = (p : ℤ) ^ (2 * a + 1 + v) * (q : ℤ) by exact_mod_cast hq,
        show 2 * a + 1 + t + v = (2 * a + 1 + v) + t by omega, pow_add]
      ring⟩
  have hQ1 : (p : ℤ) ^ (2 * a + 1 + t + v) ∣ Q.eval (e₁ : ℤ) - Q.eval D_t := by
    rw [he₁_eq]
    have hd := Polynomial.sub_dvd_eval_sub (K_t + D_t) D_t Q
    rw [add_sub_cancel_right] at hd
    exact dvd_trans hKt_dvd hd
  have hQ2 : (p : ℤ) ^ (2 * a + 1 + t + v) ∣ Q.eval (e₂ : ℤ) - Q.eval (-D_t) := by
    rw [he₂_eq]
    have hd := Polynomial.sub_dvd_eval_sub (K_t - D_t) (-D_t) Q
    rw [sub_neg_eq_add, sub_add_cancel] at hd
    exact dvd_trans hKt_dvd hd
  have hDt_dvd : (p : ℤ) ^ (2 * a + 2 * t) ∣ Q.eval D_t + Q.eval (-D_t) := by
    set R : Polynomial ℤ := Q + Q.comp (-Polynomial.X)
    have hQ0 : Q.eval 0 = 0 := by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
    have hReven : R.comp (-Polynomial.X) = R := by
      dsimp only [R]
      rw [Polynomial.add_comp, Polynomial.comp_assoc]
      have hneg : (-Polynomial.X : Polynomial ℤ).comp (-Polynomial.X) = Polynomial.X := by
        rw [Polynomial.neg_comp, Polynomial.X_comp, neg_neg]
      rw [hneg, Polynomial.comp_X, add_comm]
    obtain ⟨T, hT⟩ :=
      even_poly_zero_X_sq_dvd R (by simp [R, hQ0, Polynomial.eval_comp]) hReven
    rw [show Q.eval D_t + Q.eval (-D_t) = D_t ^ 2 * T.eval D_t by
      simpa [R] using congrArg (Polynomial.eval D_t) hT]
    refine dvd_mul_of_dvd_left ?_ (T.eval D_t)
    dsimp only [D_t]
    rw [mul_pow, ← pow_mul, show (a + t) * 2 = 2 * a + 2 * t by omega]
    exact dvd_mul_right _ _
  set vj := padicValNat p j.factorial
  have hj_bound : 2 + vj ≤ j := two_add_padicValNat_factorial_le hp hp_odd hj
  have hw_dvd : (p : ℤ) ^ (j * (a + 1)) ∣ ((p : ℤ) ^ (a + 1) * c) ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm (a + 1) j]
    exact dvd_mul_right _ _
  have hja : 2 * a + (j - 2) * a = j * a := by rw [← Nat.add_mul, Nat.add_sub_of_le hj]
  have hexp1 : (3 * a + t + v + 2) + vj ≤ (2 * a + 1 + t + v) + j * (a + 1) := by
    rw [Nat.mul_add, mul_one, ← hja]
    omega
  have hexp2 : (3 * a + t + v + 2) + vj ≤ (2 * a + 2 * t) + j * (a + 1) := by
    rw [Nat.mul_add, mul_one, ← hja]
    omega
  have hQ_all : (p : ℤ) ^ ((3 * a + t + v + 2) + vj) ∣
      (Q.eval (e₁ : ℤ) + Q.eval (e₂ : ℤ)) * ((p : ℤ) ^ (a + 1) * c) ^ j := by
    rw [show Q.eval (e₁ : ℤ) + Q.eval (e₂ : ℤ) =
        (Q.eval (e₁ : ℤ) - Q.eval D_t) + (Q.eval (e₂ : ℤ) - Q.eval (-D_t)) +
          (Q.eval D_t + Q.eval (-D_t)) by ring]
    have d1 : (p : ℤ) ^ ((3 * a + t + v + 2) + vj) ∣
        (Q.eval (e₁ : ℤ) - Q.eval D_t) * ((p : ℤ) ^ (a + 1) * c) ^ j := by
      have hm := mul_dvd_mul hQ1 hw_dvd; rw [← pow_add] at hm
      exact dvd_trans (pow_dvd_pow (p : ℤ) hexp1) hm
    have d2 : (p : ℤ) ^ ((3 * a + t + v + 2) + vj) ∣
        (Q.eval (e₂ : ℤ) - Q.eval (-D_t)) * ((p : ℤ) ^ (a + 1) * c) ^ j := by
      have hm := mul_dvd_mul hQ2 hw_dvd; rw [← pow_add] at hm
      exact dvd_trans (pow_dvd_pow (p : ℤ) hexp1) hm
    have d3 : (p : ℤ) ^ ((3 * a + t + v + 2) + vj) ∣
        (Q.eval D_t + Q.eval (-D_t)) * ((p : ℤ) ^ (a + 1) * c) ^ j := by
      have hm := mul_dvd_mul hDt_dvd hw_dvd; rw [← pow_add] at hm
      exact dvd_trans (pow_dvd_pow (p : ℤ) hexp2) hm
    simpa [add_mul] using (d1.add d2).add d3
  rw [hQ_sum] at hQ_all
  have hdiv_fac := pow_padicValNat_mul_div_and_coprime hp (Nat.factorial_ne_zero j)
  set q_fac := j.factorial / p ^ vj
  set S_ch : ℤ := ((e₁.choose j : ℤ) + (e₂.choose j : ℤ)) * ((p : ℤ) ^ (a + 1) * c) ^ j
  have hdvd_mul : (p : ℤ) ^ (3 * a + t + v + 2) ∣ (q_fac : ℤ) * S_ch := by
    have hmul_eq : (j.factorial : ℤ) * ((e₁.choose j : ℤ) + (e₂.choose j : ℤ)) *
        ((p : ℤ) ^ (a + 1) * c) ^ j = (p : ℤ) ^ vj * ((q_fac : ℤ) * S_ch) := by
      rw [show (j.factorial : ℤ) = (p : ℤ) ^ vj * (q_fac : ℤ) by exact_mod_cast hdiv_fac.1.symm]
      dsimp only [S_ch]; ring
    rw [hmul_eq, show (3 * a + t + v + 2) + vj = vj + (3 * a + t + v + 2) by omega,
      pow_add] at hQ_all
    exact (mul_dvd_mul_iff_left (pow_ne_zero vj (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hQ_all
  rw [modulusExp_def]
  exact (hdiv_fac.2.pow_right (3 * a + t + v + 2)).isCoprime.symm.dvd_of_dvd_mul_left hdvd_mul

private lemma sum_range_choose_reflect (z w : ℤ) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), z ^ j * w ^ (e - j) * (e.choose j : ℤ)) =
      ∑ j ∈ Finset.range (e + 1), (e.choose j : ℤ) * z ^ (e - j) * w ^ j := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show e + 1 - 1 - j = e - j by omega, show e - (e - j) = j by omega,
    Nat.choose_symm (by omega)]
  ring

/-- Additive shift invariance for `goodmanPoly`: if $n \perp p$, $x' \perp p$, and
$n' \equiv n x' \pmod{p^{a+1}}$, then $f(n') \equiv f(n x') \pmod{p^{3a+t+v+2}}$. -/
theorem goodmanPoly_eval_shift_eq {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (x' : ℕ) (hx'_cop : x'.Coprime p)
    {n n' : ℕ} (hn_cop : n.Coprime p) (hn'_mod : n' ≡ n * x' [MOD p ^ (a + 1)]) :
    (((goodmanPoly p a t k).eval (n' : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k))) =
    (((goodmanPoly p a t k).eval ((n * x' : ℕ) : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k))) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := vParam p a t k
  have hv_le : v ≤ t := vParam_le_right p a t k
  have hk_v : p ^ (2 * a + 1 + v) ∣ k := (pow_two_mul_add_one_add_vParam_dvd hp hk_pos hk_dvd).2
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t
  set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  have he₂_pos : 1 ≤ e₂ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂_le_e₁ : e₂ ≤ e₁ := Nat.mul_le_mul_right (p ^ t) (by omega)
  have hdvd_diff : ((p : ℤ) ^ (a + 1)) ∣ (((n * x' : ℕ) : ℤ) - (n' : ℤ)) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact hn'_mod.symm
  obtain ⟨c, hc⟩ := hdvd_diff
  set z : ℤ := (n' : ℤ)
  set w : ℤ := (p : ℤ) ^ (a + 1) * c
  have hnx_eq : ((n * x' : ℕ) : ℤ) = z + w := by dsimp only [z, w]; linarith
  have hn'_cop : n'.Coprime p := by
    have hmod_p : n' ≡ n * x' [MOD p] :=
      Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a)) hn'_mod
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpn'
    rw [← ZMod.natCast_eq_natCast_iff] at hmod_p
    rw [← ZMod.natCast_eq_zero_iff] at hpn'
    push_cast at hmod_p
    rw [hpn', zero_eq_mul] at hmod_p
    rcases hmod_p with hn0 | hx0
    · exact (hp.coprime_iff_not_dvd.mp hn_cop.symm) ((ZMod.natCast_eq_zero_iff n p).mp hn0)
    · exact (hp.coprime_iff_not_dvd.mp hx'_cop.symm) ((ZMod.natCast_eq_zero_iff x' p).mp hx0)
  have hz_pow_sub : ∀ m : ℕ, m ≤ e₂ → (p : ℤ) ^ (a + t + 1) ∣ z ^ (e₁ - m) - z ^ (e₂ - m) := by
    intro m hm
    refine zmod_pow_sub_pow_dvd hp hn'_cop (Nat.modEq_iff_dvd.mpr ?_)
    rw [show ((e₂ - m : ℕ) : ℤ) - ((e₁ - m : ℕ) : ℤ) =
        -(2 * ((p : ℤ) ^ (a + t) * ((p : ℤ) - 1))) by
      zify [hm, le_trans hm he₂_le_e₁]
      dsimp only [e₁, e₂]
      zify [hlt.le, hp.pos]
      ring,
      show ((p ^ (a + t) * (p - 1) : ℕ) : ℤ) = (p : ℤ) ^ (a + t) * ((p : ℤ) - 1) by
        zify [hp.pos]]
    exact dvd_neg.mpr (dvd_mul_left _ 2)
  have hM_dvd : ((p : ℤ) ^ (3 * a + t + v + 2)) ∣
      ((z + w) ^ e₁ + (z + w) ^ e₂ - (z ^ e₁ + z ^ e₂)) := by
    rw [add_pow, add_pow, sum_range_choose_reflect z w e₁, sum_range_choose_reflect z w e₂]
    have hsub2 : (∑ j ∈ Finset.range (e₂ + 1), (e₂.choose j : ℤ) * z ^ (e₂ - j) * w ^ j) =
        ∑ j ∈ Finset.range (e₁ + 1), (e₂.choose j : ℤ) * z ^ (e₂ - j) * w ^ j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 ↦ ?_
      rw [Finset.mem_range] at hj1 hj2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hsub2, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ e₁))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    rw [add_sub_cancel_left, ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩)]
    refine dvd_add ?_ (Finset.dvd_sum fun j hj ↦ ?_)
    · simp only [Nat.choose_one_right, pow_one]
      obtain ⟨he₁_eq, he₂_eq⟩ := goodman_exps_cast (t := t) hp hlt
      rw [show (e₁ : ℤ) * z ^ (e₁ - 1) * w + (e₂ : ℤ) * z ^ (e₂ - 1) * w =
          ((k : ℤ) * (p : ℤ) ^ t * w) * (z ^ (e₁ - 1) + z ^ (e₂ - 1)) +
          ((p : ℤ) ^ (a + t) * ((p : ℤ) - 1) * w) * (z ^ (e₁ - 1) - z ^ (e₂ - 1)) by
        rw [he₁_eq, he₂_eq]
        ring]
      refine dvd_add ?_ ?_
      · obtain ⟨q, hq⟩ := hk_v
        refine dvd_mul_of_dvd_left ⟨q * c, ?_⟩ _
        rw [show (k : ℤ) = (p : ℤ) ^ (2 * a + 1 + v) * (q : ℤ) by exact_mod_cast hq,
          show 3 * a + t + v + 2 = (2 * a + 1 + v) + t + (a + 1) by omega,
          pow_add, pow_add]
        ring
      · have hDt_w : (p : ℤ) ^ (2 * a + t + 1) ∣ (p : ℤ) ^ (a + t) * ((p : ℤ) - 1) * w :=
          ⟨((p : ℤ) - 1) * c, by
            dsimp only [w]
            rw [show 2 * a + t + 1 = (a + t) + (a + 1) by omega, pow_add]
            ring⟩
        rw [show 3 * a + t + v + 2 = (2 * a + t + 1) + (a + v + 1) by omega, pow_add]
        exact mul_dvd_mul hDt_w
          (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : a + v + 1 ≤ a + t + 1))
            (hz_pow_sub 1 he₂_pos))
    · obtain ⟨hj1, hj_lt⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj0, _⟩ := Finset.mem_erase.mp hj_lt
      have hj2 : 2 ≤ j := by omega
      have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
      have hja : 2 * a + (j - 2) * a = j * a := by rw [← Nat.add_mul, Nat.add_sub_of_le hj2]
      rcases lt_or_ge e₂ j with he₂j | hje₂
      · rw [Nat.choose_eq_zero_of_lt he₂j, Nat.cast_zero, zero_mul, zero_mul, add_zero]
        refine dvd_mul_of_dvd_right ?_ _
        rw [mul_pow, ← pow_mul, mul_comm (a + 1) j]
        refine dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) ?_) _
        have hk_ge : p ^ (2 * a + 1) ≤ k := Nat.le_of_dvd hk_pos hk_dvd
        have he₂_ge : p ^ (a + t) ≤ e₂ := by
          have h1 : p ^ a * (p - 1) + p ^ a ≤ p ^ (2 * a + 1) := by
            calc p ^ a * (p - 1) + p ^ a = p ^ a * p := by zify [hp.pos]; ring
              _ = p ^ (a + 1) := (pow_succ p a).symm
              _ ≤ p ^ (2 * a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          calc p ^ (a + t) = p ^ a * p ^ t := pow_add p a t
            _ ≤ (k - p ^ a * (p - 1)) * p ^ t := Nat.mul_le_mul_right (p ^ t) (by omega)
        have hp_at : 2 * (a + t) + 1 ≤ p ^ (a + t) :=
          le_trans (three_pow_ge_two_mul_add_one (a + t)) (Nat.pow_le_pow_left hp3 (a + t))
        rw [Nat.mul_add, mul_one, ← hja]
        omega
      · rw [show (e₁.choose j : ℤ) * z ^ (e₁ - j) * w ^ j +
            (e₂.choose j : ℤ) * z ^ (e₂ - j) * w ^ j =
            (e₁.choose j : ℤ) * (z ^ (e₁ - j) - z ^ (e₂ - j)) * w ^ j +
              ((e₁.choose j : ℤ) + (e₂.choose j : ℤ)) * w ^ j * z ^ (e₂ - j) by ring]
        have hch_symm :=
          choose_add_choose_symm_mul_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd hj2 c
        rw [modulusExp_def] at hch_symm
        refine dvd_add ?_ (dvd_mul_of_dvd_left hch_symm _)
        set vj := padicValNat p j
        rcases le_or_gt vj (a + t) with hvj_le | hvj_gt
        · have hch_dvd : (p : ℤ) ^ (a + t - vj) ∣ (e₁.choose j : ℤ) := by
            have hdiv_j := pow_padicValNat_mul_div_and_coprime hp (by omega : j ≠ 0)
            have hmul_ch : j * e₁.choose j = e₁ * (e₁ - 1).choose (j - 1) := by
              have hraw := Nat.add_one_mul_choose_eq (e₁ - 1) (j - 1)
              have he₁_pos : 1 ≤ e₁ := le_trans he₂_pos he₂_le_e₁
              rw [show e₁ - 1 + 1 = e₁ by omega, show j - 1 + 1 = j by omega] at hraw
              linarith
            have he₁_dvd : p ^ (a + t) ∣ e₁ := by
              obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1)) hk_dvd
              exact ⟨q + (p - 1), by dsimp only [e₁]; rw [hq, pow_add]; ring⟩
            have hpat_mul : p ^ (a + t) ∣ p ^ vj * ((j / p ^ vj) * e₁.choose j) := by
              have hpat0 := dvd_trans he₁_dvd ⟨(e₁ - 1).choose (j - 1), hmul_ch⟩
              have hj_eq : p ^ vj * (j / p ^ vj) * e₁.choose j = j * e₁.choose j := by
                have heq : p ^ vj * (j / p ^ vj) = j := hdiv_j.1
                rw [heq]
              rw [← mul_assoc, hj_eq]
              exact hpat0
            have hsub_dvd : p ^ (a + t - vj) ∣ (j / p ^ vj) * e₁.choose j := by
              obtain ⟨r, hr⟩ := hpat_mul
              rw [show p ^ (a + t) = p ^ vj * p ^ (a + t - vj) by
                rw [← pow_add, Nat.add_sub_of_le hvj_le], mul_assoc] at hr
              exact ⟨r, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos vj) hr⟩
            exact Int.natCast_dvd_natCast.mpr
              ((hdiv_j.2.symm.pow_left (a + t - vj)).dvd_of_dvd_mul_left hsub_dvd)
          have hw_dvd : (p : ℤ) ^ (j * (a + 1)) ∣ w ^ j := by
            dsimp only [w]
            rw [mul_pow, ← pow_mul, mul_comm (a + 1) j]
            exact dvd_mul_right _ _
          have hvj_dvd : p ^ vj ∣ j := by
            dsimp only [vj]
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd p j
          have hvj_lt_j : vj + 1 ≤ j := le_trans (by omega : vj + 1 ≤ 2 * vj + 1)
            (le_trans (three_pow_ge_two_mul_add_one vj)
              (le_trans (Nat.pow_le_pow_left hp3 vj) (Nat.le_of_dvd (by omega) hvj_dvd)))
          have hM_le : 3 * a + t + v + 2 ≤ (a + t - vj) + (a + t + 1) + j * (a + 1) := by
            rw [Nat.mul_add, mul_one, ← hja]
            omega
          refine dvd_trans (pow_dvd_pow (p : ℤ) hM_le) ?_
          rw [pow_add, pow_add]
          exact mul_dvd_mul (mul_dvd_mul hch_dvd (hz_pow_sub j hje₂)) hw_dvd
        · refine dvd_mul_of_dvd_right ?_ _
          dsimp only [w]
          rw [mul_pow, ← pow_mul, mul_comm (a + 1) j]
          refine dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) ?_) _
          have hvj_dvd : p ^ vj ∣ j := by
            dsimp only [vj]
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd p j
          have hj_ge : 2 * (a + t + 1) + 1 ≤ j :=
            le_trans (three_pow_ge_two_mul_add_one (a + t + 1))
              (le_trans (Nat.pow_le_pow_right (by omega) hvj_gt)
                (le_trans (Nat.pow_le_pow_left hp3 vj) (Nat.le_of_dvd (by omega) hvj_dvd)))
          rw [Nat.mul_add, mul_one, ← hja]
          omega
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hM_dvd
  rw [modulusExp_def]
  simpa [v, goodmanPoly_eval, hnx_eq, e₁, e₂] using hM_dvd.symm

/-- Geometric sum $\sum_{i=0}^{m-1} X^{m - 1 - i} G^i$ over a commutative ring. -/
def geomSumZ {R : Type*} [CommRing R] (X G : R) (m : ℕ) : R :=
  ∑ i ∈ Finset.range m, X ^ (m - 1 - i) * G ^ i

/-- Definitional unfolding of `geomSumZ`. -/
theorem geomSumZ_def {R : Type*} [CommRing R] (X G : R) (m : ℕ) :
    geomSumZ X G m = ∑ i ∈ Finset.range m, X ^ (m - 1 - i) * G ^ i := by
  rfl

/-- Telescoping identity $(X - G) \cdot \mathrm{geomSumZ}\;X\;G\;m = X^m - G^m$ in a
commutative ring. -/
theorem sub_mul_geomSumZ {R : Type*} [CommRing R] (X G : R) (m : ℕ) :
    (X - G) * geomSumZ X G m = X ^ m - G ^ m := by
  rw [geomSumZ_def]
  have hgs := (Commute.all G X).mul_geom_sum₂ m
  have hsum : (∑ i ∈ Finset.range m, G ^ i * X ^ (m - 1 - i)) =
      ∑ i ∈ Finset.range m, X ^ (m - 1 - i) * G ^ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum] at hgs
  linear_combination -hgs

private lemma geomSumZ_add_eq {R : Type*} [CommRing R] (X G : R) (m L : ℕ) :
    geomSumZ X G (m + L) = X ^ L * geomSumZ X G m + G ^ m * geomSumZ X G L := by
  simp only [geomSumZ_def]
  rw [Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m + L - 1 - i = L + (m - 1 - i) by omega, pow_add, mul_assoc]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m + L - 1 - (m + i) = L - 1 - i by omega, add_comm m i, pow_add]
    ring

private lemma geomSumZ_mul_add {R : Type*} [CommRing R] {X G : R} {L : ℕ}
    (hXL : X ^ L = G) (hGL : G ^ L = G) {q : ℕ} (hq : 1 ≤ q) (y : ℕ) :
    geomSumZ X G (q * L + y) =
      G ^ q * geomSumZ X G y + (q : R) * G ^ (q - 1 + y) * geomSumZ X G L := by
  have hG_qL : ∀ n : ℕ, 1 ≤ n → G ^ (n * L) = G ^ n := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hGL
      · rw [Nat.succ_mul, pow_add, ih (by omega), hGL, ← pow_succ]
  induction q with
  | zero => omega
  | succ q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [add_comm L y, geomSumZ_add_eq X G y L, hXL]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hG_qLy : G ^ (q * L + y) = G ^ (q + y) := by
        rw [pow_add, hG_qL q hq1, ← pow_add]
      rw [show (q + 1) * L + y = (q * L + y) + L by ring, geomSumZ_add_eq X G (q * L + y) L,
        hXL, ih hq1, hG_qLy, show q + 1 - 1 + y = q + y by omega]
      have hG_step : G * ((q : R) * G ^ (q - 1 + y)) = (q : R) * G ^ (q + y) := by
        calc G * ((q : R) * G ^ (q - 1 + y)) = (q : R) * (G ^ (q - 1 + y) * G) := by ring
          _ = (q : R) * G ^ (q - 1 + y + 1) := by rw [← pow_succ]
          _ = (q : R) * G ^ (q + y) := by rw [show q - 1 + y + 1 = q + y by omega]
      push_cast
      linear_combination hG_step * geomSumZ X G L

private lemma sub_mul_prime_pow_dvd {p a t u q L : ℕ} (hp : p.Prime)
    (hu : p ^ (a + t) ∣ u) (hL : p ^ (a + t) ∣ L) (hqL : q * L ≤ u) :
    p ^ (a + t) ∣ u - q * L := by
  obtain ⟨qu, hqu⟩ := hu; obtain ⟨qL, hqL'⟩ := hL
  have hqL_le : q * qL ≤ qu := Nat.le_of_mul_le_mul_left (by
    calc p ^ (a + t) * (q * qL) = q * (p ^ (a + t) * qL) := by ring
      _ = q * L := by rw [← hqL']
      _ ≤ u := hqL
      _ = p ^ (a + t) * qu := hqu) (pow_pos hp.pos (a + t))
  refine ⟨qu - q * qL, ?_⟩; zify [hqL_le, hqL]
  rw [show (u : ℤ) = (p : ℤ) ^ (a + t) * (qu : ℤ) by exact_mod_cast hqu,
    show (L : ℤ) = (p : ℤ) ^ (a + t) * (qL : ℤ) by exact_mod_cast hqL']
  ring

/-- Paired geometric-sum cancellation modulo $p^{2a+t+v+1}$: if $X \equiv G \pmod{p^{a+1}}$,
$p \nmid G$, $G^d \equiv 1 \pmod{p^{2a+t+v+1}}$, $u, u' \equiv 1 \pmod d$, $p^{a+t} \mid u, u'$,
and $p^{2a+t+v+1} \mid u + u'$, then $p^{2a+t+v+1} \mid \mathrm{geomSumZ}\;X\;G\;u +
\mathrm{geomSumZ}\;X\;G\;u'$. -/
theorem geomSumZ_add_symm_dvd {p a t v d u u' : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hv : v ≤ t) (hd_pos : 1 ≤ d) {X_Z G_Z : ℤ} (hXG : (p : ℤ) ^ (a + 1) ∣ X_Z - G_Z)
    (hG_ndvd : ¬ (p : ℤ) ∣ G_Z) (hGd : (p : ℤ) ^ (2 * a + t + v + 1) ∣ G_Z ^ d - 1)
    (hLd : p ^ (a + t + v) ≡ 1 [MOD d])
    (hu_ge : 2 * p ^ (a + t + v) ≤ u) (hu'_ge : 2 * p ^ (a + t + v) ≤ u')
    (hu_d : u ≡ 1 [MOD d]) (hu'_d : u' ≡ 1 [MOD d])
    (hu_at : p ^ (a + t) ∣ u) (hu'_at : p ^ (a + t) ∣ u')
    (huu' : p ^ (2 * a + t + v + 1) ∣ u + u') :
    (p : ℤ) ^ (2 * a + t + v + 1) ∣ geomSumZ X_Z G_Z u + geomSumZ X_Z G_Z u' := by
  have : Fact p.Prime := ⟨hp⟩
  set L : ℕ := p ^ (a + t + v)
  have hL_pos : 1 ≤ L := pow_pos hp.pos (a + t + v)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  set R_ring := ZMod (p ^ (2 * a + t + v + 1))
  set X_R : R_ring := (X_Z : R_ring); set G_R : R_ring := (G_Z : R_ring)
  have hcast_gs : ∀ m : ℕ, ((geomSumZ X_Z G_Z m : ℤ) : R_ring) = geomSumZ X_R G_R m := fun m ↦ by
    simp [geomSumZ_def, X_R, G_R]
  rw [Int.cast_add, hcast_gs u, hcast_gs u']
  have hvL : padicValNat p L = a + t + v := by
    dsimp only [L]; rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, hp.factorization_pow]
    simp
  have hXL_R : X_R ^ L = G_R ^ L := by
    have hdvd_L : (p : ℤ) ^ (2 * a + t + v + 1) ∣ X_Z ^ L - G_Z ^ L := by
      obtain ⟨y_xg, hy_xg⟩ := hXG
      have hX_eq : X_Z = G_Z + (p : ℤ) ^ (a + 1) * y_xg := by linarith
      have hlte := int_pow_add_prime_pow_sub_pow hp hp_odd (by omega : 1 ≤ a + 1) G_Z y_xg L
      rw [← hX_eq] at hlte
      rwa [hvL, show (a + 1) + (a + t + v) = 2 * a + t + v + 1 by omega] at hlte
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hdvd_L
    simpa [X_R, G_R] using hdvd_L
  have hG_d_R : G_R ^ d = 1 := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hGd
    simpa [G_R] using hGd
  have hGL_R : G_R ^ L = G_R := by simpa using pow_eq_pow_of_modEq hG_d_R hLd
  have hXL_eq : X_R ^ L = G_R := hXL_R.trans hGL_R
  set q := u / L; set y := u % L; set q' := u' / L; set y' := u' % L
  have hu_div : u = q * L + y := (Nat.div_add_mod u L).symm.trans (by ring)
  have hu'_div : u' = q' * L + y' := (Nat.div_add_mod u' L).symm.trans (by ring)
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hL_pos
  have hq'_pos : 1 ≤ q' := Nat.div_pos (by omega) hL_pos
  have hy_lt : y < L := Nat.mod_lt u hL_pos; have hy'_lt : y' < L := Nat.mod_lt u' hL_pos
  rw [hu_div, hu'_div, geomSumZ_mul_add hXL_eq hGL_R hq_pos y,
    geomSumZ_mul_add hXL_eq hGL_R hq'_pos y',
    pow_sub_one_add_eq_one hd_pos hG_d_R hLd hq_pos (hu_div ▸ hu_d),
    pow_sub_one_add_eq_one hd_pos hG_d_R hLd hq'_pos (hu'_div ▸ hu'_d), mul_one, mul_one]
  have hp1_XG : (p : ℤ) ∣ X_Z - G_Z := dvd_trans (by simp) hXG
  have hFL_dvd : (p : ℤ) ^ (a + t + v) ∣ geomSumZ X_Z G_Z L := by
    simpa [geomSumZ_def, hvL] using int_geomSum_dvd_of_modEq hp hp_odd hp1_XG hG_ndvd L
  have hsum_L_zero : ∀ s : ℕ, p ^ (a + 1) ∣ s → (s : R_ring) * geomSumZ X_R G_R L = 0 := by
    rintro s ⟨mq, hmq⟩; obtain ⟨mF, hmF⟩ := hFL_dvd
    have hd : (p : ℤ) ^ (2 * a + t + v + 1) ∣ (s : ℤ) * geomSumZ X_Z G_Z L := ⟨(mq : ℤ) * mF, by
      rw [show (s : ℤ) = (p : ℤ) ^ (a + 1) * (mq : ℤ) by exact_mod_cast hmq,
        hmF, show 2 * a + t + v + 1 = (a + 1) + (a + t + v) by omega, pow_add]; ring⟩
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    push_cast at hd; simpa [hcast_gs L] using hd
  have hL_dvd_yy' : L ∣ y + y' := by
    obtain ⟨m, hm⟩ := dvd_trans (pow_dvd_pow p (by omega : a + t + v ≤ 2 * a + t + v + 1)) huu'
    have hm_ge : q + q' ≤ m := Nat.le_of_mul_le_mul_left (by
      calc L * (q + q') = q * L + q' * L := by ring
        _ ≤ q * L + y + (q' * L + y') := by omega
        _ = u + u' := by rw [← hu_div, ← hu'_div]
        _ = L * m := hm) hL_pos
    refine ⟨m - (q + q'), ?_⟩; zify [hm_ge]
    linarith [show (u : ℤ) + (u' : ℤ) = ((q + q' : ℕ) : ℤ) * (L : ℤ) + ((y + y' : ℕ) : ℤ) from by
        exact_mod_cast (show u + u' = (q + q') * L + (y + y') by rw [hu_div, hu'_div]; ring),
      show (u : ℤ) + (u' : ℤ) = (L : ℤ) * (m : ℤ) by exact_mod_cast hm]
  rcases Nat.eq_zero_or_pos (y + y') with hyy0 | _
  · have hy0 : y = 0 := by omega
    have hy'0 : y' = 0 := by omega
    have hgs0 : geomSumZ X_R G_R 0 = 0 := by simp [geomSumZ_def]
    rw [hy0, hy'0, hgs0, mul_zero, zero_add]
    have hpa1_dvd : p ^ (a + 1) ∣ q + q' := by
      obtain ⟨m, hm⟩ := huu'; refine ⟨m, Nat.mul_left_cancel hL_pos ?_⟩
      calc L * (q + q') = (q * L + y) + (q' * L + y') := by rw [hy0, hy'0]; ring
        _ = u + u' := by rw [← hu_div, ← hu'_div]
        _ = p ^ (2 * a + t + v + 1) * m := hm
        _ = L * (p ^ (a + 1) * m) := by
              dsimp only [L]; rw [show 2 * a + t + v + 1 = (a + t + v) + (a + 1) by omega, pow_add]
              ring
    have hz := hsum_L_zero (q + q') hpa1_dvd; push_cast at hz; linear_combination hz
  · have hyy_eq_L : y + y' = L := by
      obtain ⟨m, hm⟩ := hL_dvd_yy'
      have hm1 : m = 1 := by
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm; omega
        have hm_lt_2 : m < 2 := by
          by_contra hm_ge2
          have h2L_le : 2 * L ≤ L * m := by nlinarith
          omega
        omega
      rw [hm, hm1, mul_one]
    have hpa1_dvd : p ^ (a + 1) ∣ q + q' + 1 := by
      obtain ⟨m, hm⟩ := huu'; refine ⟨m, Nat.mul_left_cancel hL_pos ?_⟩
      calc L * (q + q' + 1) = (q * L + y) + (q' * L + y') := by rw [← hyy_eq_L]; ring
        _ = u + u' := by rw [← hu_div, ← hu'_div]
        _ = p ^ (2 * a + t + v + 1) * m := hm
        _ = L * (p ^ (a + 1) * m) := by
              dsimp only [L]; rw [show 2 * a + t + v + 1 = (a + t + v) + (a + 1) by omega, pow_add]
              ring
    have hq_FL : ((q : R_ring) + (q' : R_ring)) * geomSumZ X_R G_R L = -geomSumZ X_R G_R L := by
      have hz := hsum_L_zero (q + q' + 1) hpa1_dvd; push_cast at hz; linear_combination hz
    rw [show G_R ^ q * geomSumZ X_R G_R y + (q : R_ring) * geomSumZ X_R G_R L +
          (G_R ^ q' * geomSumZ X_R G_R y' + (q' : R_ring) * geomSumZ X_R G_R L) =
        G_R ^ q * geomSumZ X_R G_R y + G_R ^ q' * geomSumZ X_R G_R y' +
          ((q : R_ring) + (q' : R_ring)) * geomSumZ X_R G_R L by ring,
      hq_FL, show geomSumZ X_R G_R L =
        X_R ^ y' * geomSumZ X_R G_R y + G_R ^ y * geomSumZ X_R G_R y' by
      rw [← hyy_eq_L, geomSumZ_add_eq X_R G_R y y']]
    have hq_mod_y' : q ≡ y' [MOD d] := by
      have h2 : q + y ≡ y + y' [MOD d] :=
        (by simpa using (Nat.ModEq.mul_left q hLd.symm).add_right y :
          q + y ≡ q * L + y [MOD d]).trans ((hu_div ▸ hu_d).trans (hyy_eq_L ▸ hLd.symm))
      rw [← ZMod.natCast_eq_natCast_iff] at h2 ⊢; push_cast at h2; linear_combination h2
    have hq'_mod_y : q' ≡ y [MOD d] := by
      have h2 : q' + y' ≡ y' + y [MOD d] :=
        (by simpa using (Nat.ModEq.mul_left q' hLd.symm).add_right y' :
          q' + y' ≡ q' * L + y' [MOD d]).trans
            ((hu'_div ▸ hu'_d).trans ((add_comm y' y ▸ hyy_eq_L) ▸ hLd.symm))
      rw [← ZMod.natCast_eq_natCast_iff] at h2 ⊢; push_cast at h2; linear_combination h2
    rw [pow_eq_pow_of_modEq hG_d_R hq_mod_y', pow_eq_pow_of_modEq hG_d_R hq'_mod_y]
    have hGX_zero : (G_R ^ y' - X_R ^ y') * geomSumZ X_R G_R y = 0 := by
      have hL_at : p ^ (a + t) ∣ L := pow_dvd_pow p (by omega : a + t ≤ a + t + v)
      have hy_at : p ^ (a + t) ∣ y :=
        (Nat.sub_eq_of_eq_add' hu_div).symm ▸ sub_mul_prime_pow_dvd hp hu_at hL_at (by omega)
      have hy'_at : p ^ (a + t) ∣ y' :=
        (Nat.sub_eq_of_eq_add' hu'_div).symm ▸ sub_mul_prime_pow_dvd hp hu'_at hL_at (by omega)
      have hdvd1 : (p : ℤ) ^ (2 * a + t + 1) ∣ G_Z ^ y' - X_Z ^ y' := by
        obtain ⟨y_xg, hy_xg⟩ := hXG
        have hX_eq : X_Z = G_Z + (p : ℤ) ^ (a + 1) * y_xg := by linarith
        have hlte := int_pow_add_prime_pow_sub_pow hp hp_odd (by omega : 1 ≤ a + 1) G_Z y_xg y'
        rw [← hX_eq] at hlte
        have hvy' : a + t ≤ padicValNat p y' := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp hy'_at
        simpa [dvd_sub_comm] using dvd_trans
          (pow_dvd_pow (p : ℤ) (by omega : 2 * a + t + 1 ≤ (a + 1) + padicValNat p y')) hlte
      have hdvd2 : (p : ℤ) ^ (a + t) ∣ geomSumZ X_Z G_Z y := by
        have hvy : a + t ≤ padicValNat p y := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp hy_at
        rw [geomSumZ_def]
        exact dvd_trans (pow_dvd_pow (p : ℤ) hvy)
          (int_geomSum_dvd_of_modEq hp hp_odd hp1_XG hG_ndvd y)
      have hprod : (p : ℤ) ^ (2 * a + t + v + 1) ∣
          (G_Z ^ y' - X_Z ^ y') * geomSumZ X_Z G_Z y :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * a + t + v + 1 ≤ (2 * a + t + 1) + (a + t)))
          (by rw [pow_add]; exact mul_dvd_mul hdvd1 hdvd2)
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hprod
      simpa [geomSumZ_def, X_R, G_R] using hprod
    linear_combination hGX_zero

end Papers.arxiv_2305_05522
