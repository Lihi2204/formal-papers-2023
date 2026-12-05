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

public import Papers.arxiv_2303_07350.TrigonometricDiag

/-!
# Mixed-Pole Prefactor and Algebraic Residue Factorization

Algebraic foundation for Lemma 2 (`\label{lemmap2}`, mixed-pole residue recursion) and the
mixed-pole prefactor `\varphi_p` in N. Belousov, S. Derkachov, S. Kharchev, and
S. Khoroshkin, *Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- **Mixed-pole residue prefactor**:
  `Papers.arxiv_2303_07350.phiFactor`, `Papers.arxiv_2303_07350.phiFactorPaper`,
  `Papers.arxiv_2303_07350.phiFactorStd`,
  `Papers.arxiv_2303_07350.phiFactor_def`, `Papers.arxiv_2303_07350.phiFactorPaper_def`,
  `Papers.arxiv_2303_07350.phiFactorStd_def`,
  `Papers.arxiv_2303_07350.phiFactor_eq_mul_phiFactorStd`.

## Source correspondence

Source file: `main.tex`:

- `\label{p15b}`: `phiFactor` (repaired numerator `[t q^{1-p}; q]_{2p}`), `phiFactorPaper`
  (literal numerator `[t q; q]_{2p}`), `phiFactorStd` (rational `TauCeti.qPochhammer` form),
  `phiFactor_eq_mul_phiFactorStd`.

## Formalization Notes

In `main.tex` (`\label{p15b}`, line 389), the leading numerator of
$\varphi_p(\mathbf{u};\mathbf{v})$ is written as $[tq; q]_{2p}$ rather than $[t q^{1-p}; q]_{2p}$;
see `Papers.arxiv_2303_07350.phiFactorPaper_not_lemmap2` in
`Papers.arxiv_2303_07350.TrigonometricMixedAnalytic`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_07350

/-! ### Mixed-pole residue prefactor `\varphi_p` and standard bridge -/

section PhiDefs

variable {K : Type*} [Field K]

/-- Corrected mixed-pole residue prefactor `\varphi_p(u; v)` using
`[t q^{1 - p}; q]_{2p}` in the leading numerator. -/
def phiFactor (sq st : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n) (p : ℕ) : K :=
  (-1 : K) ^ p *
    (symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p) /
      (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1))) *
    (∏ j ∈ Finset.univ.erase i₀,
      symQPochhammerNat (st * (su j / sv i₀)) sq p /
        symQPochhammerNat (su i₀ / su j) sq p) *
    (∏ b ∈ Finset.univ.erase i₀,
      symQPochhammerNat (st * (su i₀ / sv b)) sq p /
        symQPochhammerNat (sv b / sv i₀) sq p)

/-- Literal prefactor formula from eq. `(2.16)` of `arXiv:2303.07350`, with
`[t q; q]_{2p}` in the leading numerator; see `phiFactorPaper_not_lemmap2`. -/
def phiFactorPaper (sq st : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n) (p : ℕ) : K :=
  (-1 : K) ^ p *
    (symQPochhammerNat (st * sq) sq (2 * p) /
      (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1))) *
    (∏ j ∈ Finset.univ.erase i₀,
      symQPochhammerNat (st * (su j / sv i₀)) sq p /
        symQPochhammerNat (su i₀ / su j) sq p) *
    (∏ b ∈ Finset.univ.erase i₀,
      symQPochhammerNat (st * (su i₀ / sv b)) sq p /
        symQPochhammerNat (sv b / sv i₀) sq p)

/-- Rational `TauCeti.qPochhammer` prefactor equal to `t ^ p * phiFactor` (for `p ≥ 1`), avoiding
square roots in the residue recursion for `trigTermLHS` and `trigTermRHS`. -/
def phiFactorStd (q t : K) {n : ℕ} (u v : Fin n → K) (i₀ : Fin n) (p : ℕ) : K :=
  -(-1 : K) ^ p * q ^ (p * (p - 1) / 2) * t ^ (-(((n - 1) * p : ℕ) : ℤ)) *
    (TauCeti.qPochhammer (t * q ^ (1 - (p : ℤ))) q (2 * p) /
      (TauCeti.qPochhammer q q p * TauCeti.qPochhammer q q (p - 1))) *
    (∏ j ∈ Finset.univ.erase i₀,
      (u j) ^ (-(p : ℤ)) *
        (TauCeti.qPochhammer (t * (u j / v i₀)) q p / TauCeti.qPochhammer (u i₀ / u j) q p)) *
    (∏ b ∈ Finset.univ.erase i₀,
      (v b) ^ p *
        (TauCeti.qPochhammer (t * (u i₀ / v b)) q p / TauCeti.qPochhammer (v b / v i₀) q p))

/-- Definitional unfolding of `phiFactor`. -/
theorem phiFactor_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n) (p : ℕ) :
    phiFactor sq st su sv i₀ p =
      (-1 : K) ^ p *
        (symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p) /
          (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1))) *
        (∏ j ∈ Finset.univ.erase i₀,
          symQPochhammerNat (st * (su j / sv i₀)) sq p /
            symQPochhammerNat (su i₀ / su j) sq p) *
        (∏ b ∈ Finset.univ.erase i₀,
          symQPochhammerNat (st * (su i₀ / sv b)) sq p /
            symQPochhammerNat (sv b / sv i₀) sq p) :=
  rfl

/-- Definitional unfolding of `phiFactorPaper`. -/
theorem phiFactorPaper_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n) (p : ℕ) :
    phiFactorPaper sq st su sv i₀ p =
      (-1 : K) ^ p *
        (symQPochhammerNat (st * sq) sq (2 * p) /
          (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1))) *
        (∏ j ∈ Finset.univ.erase i₀,
          symQPochhammerNat (st * (su j / sv i₀)) sq p /
            symQPochhammerNat (su i₀ / su j) sq p) *
        (∏ b ∈ Finset.univ.erase i₀,
          symQPochhammerNat (st * (su i₀ / sv b)) sq p /
            symQPochhammerNat (sv b / sv i₀) sq p) :=
  rfl

/-- Definitional unfolding of `phiFactorStd`. -/
theorem phiFactorStd_def (q t : K) {n : ℕ} (u v : Fin n → K) (i₀ : Fin n) (p : ℕ) :
    phiFactorStd q t u v i₀ p =
      -(-1 : K) ^ p * q ^ (p * (p - 1) / 2) * t ^ (-(((n - 1) * p : ℕ) : ℤ)) *
        (TauCeti.qPochhammer (t * q ^ (1 - (p : ℤ))) q (2 * p) /
          (TauCeti.qPochhammer q q p * TauCeti.qPochhammer q q (p - 1))) *
        (∏ j ∈ Finset.univ.erase i₀,
          (u j) ^ (-(p : ℤ)) *
            (TauCeti.qPochhammer (t * (u j / v i₀)) q p / TauCeti.qPochhammer (u i₀ / u j) q p)) *
        (∏ b ∈ Finset.univ.erase i₀,
          (v b) ^ p *
            (TauCeti.qPochhammer (t * (u i₀ / v b)) q p / TauCeti.qPochhammer (v b / v i₀) q p)) :=
  rfl

private theorem sq_zpow_sq' (x : K) (m : ℤ) : (x ^ m) ^ 2 = (x ^ 2) ^ m := by
  rw [← zpow_natCast (x ^ m) 2, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast]

/-- Exact bridge between `phiFactor` and `phiFactorStd` for `1 ≤ p`:
`phiFactor sq st su sv i₀ p =`
`st ^ (-2 * p) * phiFactorStd (sq ^ 2) (st ^ 2) (su ^ 2) (sv ^ 2) i₀ p`. -/
theorem phiFactor_eq_mul_phiFactorStd {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (i₀ : Fin n) {p : ℕ}
    (hp : 1 ≤ p) :
    phiFactor sq st su sv i₀ p =
      st ^ (-2 * (p : ℤ)) *
        phiFactorStd (sq ^ 2) (st ^ 2) (fun i ↦ su i ^ 2) (fun b ↦ sv b ^ 2) i₀ p := by
  have h1 : symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p) /
        (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1)) =
      -(st ^ (-2 * (p : ℤ)) * (sq ^ 2) ^ (p * (p - 1) / 2)) *
        (TauCeti.qPochhammer (st ^ 2 * (sq ^ 2) ^ (1 - (p : ℤ))) (sq ^ 2) (2 * p) /
          (TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) p *
            TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) (p - 1))) := by
    rw [symQPochhammerNat_eq_qPochhammer (mul_ne_zero hst (zpow_ne_zero _ hsq)) hsq (2 * p),
      symQPochhammerNat_eq_qPochhammer hsq hsq p,
      symQPochhammerNat_eq_qPochhammer hsq hsq (p - 1), mul_pow, sq_zpow_sq']
    have hsign : (-1 : K) ^ (2 * p) = -((-1 : K) ^ p * (-1 : K) ^ (p - 1)) := by
      have hp1 : p + (p - 1) + 1 = 2 * p := by omega
      rw [← pow_add, ← hp1, pow_succ', neg_one_mul]
    have hst_pow : (st * sq ^ (1 - (p : ℤ)))⁻¹ ^ (2 * p) =
        st ^ (-2 * (p : ℤ)) * sq ^ (2 * (p : ℤ) * ((p : ℤ) - 1)) := by
      rw [mul_inv, mul_pow, inv_pow, ← zpow_natCast st (2 * p), ← zpow_neg,
        show -((2 * p : ℕ) : ℤ) = -2 * (p : ℤ) by push_cast; ring,
        ← zpow_neg, ← zpow_natCast _ (2 * p), ← zpow_mul]
      congr 2; push_cast; ring
    have hsq_exp : sq ^ (2 * (p : ℤ) * ((p : ℤ) - 1)) * sq⁻¹ ^ (2 * p * (2 * p - 1) / 2) =
        (sq ^ 2) ^ (p * (p - 1) / 2) *
          (sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
            (sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2))) := by
      have hp_inv : ∀ m : ℕ, sq⁻¹ ^ m = sq ^ (-(m : ℤ)) := fun m ↦ by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      have hsq2 : ∀ m : ℕ, (sq ^ 2) ^ m = sq ^ (2 * (m : ℤ)) := fun m ↦ by
        rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
      have hdiv2 : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
      have hdiv2' : 2 * ((p - 1) * (p - 1 - 1) / 2) = (p - 1) * (p - 1 - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (p - 1)).two_dvd
      have hdiv2p : 2 * p * (2 * p - 1) / 2 = p * (2 * p - 1) := by
        rw [mul_assoc, Nat.mul_div_right _ two_pos]
      simp_rw [hp_inv, hsq2, ← zpow_add₀ hsq]
      congr 1
      have h2m : (2 : ℤ) * ((p * (p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hdiv2, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
      have h2m' : (2 : ℤ) * (((p - 1) * (p - 1 - 1) / 2 : ℕ) : ℤ) =
          ((p : ℤ) - 1) * (((p - 1 - 1 : ℕ) : ℤ)) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hdiv2', Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
      have h2p1 : ((p * (2 * p - 1) : ℕ) : ℤ) = (p : ℤ) * (2 * (p : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
      rw [hdiv2p, h2p1, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
      rcases Nat.eq_or_lt_of_le hp with rfl | hgt
      · simp
      · have hcast2 : (((p - 1 - 1 : ℕ) : ℤ)) = (p : ℤ) - 2 := by omega
        rw [hcast2] at h2m'
        linarith
    have hden_c : (-1 : K) ^ p * sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
        ((-1 : K) ^ (p - 1) * sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
      all_goals exact pow_ne_zero _ (by first | exact inv_ne_zero hsq | norm_num)
    have hnum_eq : (-1 : K) ^ (2 * p) * (st * sq ^ (1 - (p : ℤ)))⁻¹ ^ (2 * p) *
          sq⁻¹ ^ (2 * p * (2 * p - 1) / 2) =
        -(st ^ (-2 * (p : ℤ)) * (sq ^ 2) ^ (p * (p - 1) / 2)) *
          ((-1 : K) ^ p * sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
            ((-1 : K) ^ (p - 1) * sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2))) := by
      rw [hsign, hst_pow]
      calc -((-1 : K) ^ p * (-1 : K) ^ (p - 1)) *
            (st ^ (-2 * (p : ℤ)) * sq ^ (2 * (p : ℤ) * ((p : ℤ) - 1))) *
            sq⁻¹ ^ (2 * p * (2 * p - 1) / 2)
          = -((-1 : K) ^ p * (-1 : K) ^ (p - 1)) * st ^ (-2 * (p : ℤ)) *
              (sq ^ (2 * (p : ℤ) * ((p : ℤ) - 1)) * sq⁻¹ ^ (2 * p * (2 * p - 1) / 2)) := by ring
        _ = -((-1 : K) ^ p * (-1 : K) ^ (p - 1)) * st ^ (-2 * (p : ℤ)) *
              ((sq ^ 2) ^ (p * (p - 1) / 2) *
                (sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
                  (sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2)))) := by rw [hsq_exp]
        _ = _ := by ring
    rw [hnum_eq]
    set C := (-1 : K) ^ p * sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
      ((-1 : K) ^ (p - 1) * sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2))
    set A := -(st ^ (-2 * (p : ℤ)) * (sq ^ 2) ^ (p * (p - 1) / 2))
    have hden_eq : (-1 : K) ^ p * sq⁻¹ ^ p * sq⁻¹ ^ (p * (p - 1) / 2) *
          TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) p *
          ((-1 : K) ^ (p - 1) * sq⁻¹ ^ (p - 1) * sq⁻¹ ^ ((p - 1) * (p - 1 - 1) / 2) *
            TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) (p - 1)) =
        C * (TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) p *
          TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) (p - 1)) := by dsimp [C]; ring
    rw [hden_eq, mul_comm A C, mul_assoc C A, mul_div_mul_left _ _ hden_c, mul_div_assoc]
  have hrat : ∀ {sa sb : K}, sa ≠ 0 → sb ≠ 0 →
      symQPochhammerNat sa sq p / symQPochhammerNat sb sq p =
        (sa / sb)⁻¹ ^ p *
          (TauCeti.qPochhammer (sa ^ 2) (sq ^ 2) p / TauCeti.qPochhammer (sb ^ 2) (sq ^ 2) p) := by
    intro sa sb hsa hsb
    have h := symQPochhammerNat_div_eq_qPochhammer_div (sa := sa / sb) (sz := sb)
      (div_ne_zero hsa hsb) hsb hsq p
    rw [div_mul_cancel₀ _ hsb, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsb)] at h
    exact h
  have h2 : (∏ j ∈ Finset.univ.erase i₀,
        symQPochhammerNat (st * (su j / sv i₀)) sq p / symQPochhammerNat (su i₀ / su j) sq p) =
      (∏ j ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)) ^ p) *
        ∏ j ∈ Finset.univ.erase i₀,
          (su j ^ 2) ^ (-(p : ℤ)) *
            (TauCeti.qPochhammer (st ^ 2 * (su j ^ 2 / sv i₀ ^ 2)) (sq ^ 2) p /
              TauCeti.qPochhammer (su i₀ ^ 2 / su j ^ 2) (sq ^ 2) p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hrat (mul_ne_zero hst (div_ne_zero (hsu j) (hsv i₀))) (div_ne_zero (hsu i₀) (hsu j)),
      mul_pow, div_pow, div_pow, ← mul_assoc]
    congr 1
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]; congr 1
    field_simp [hst, hsu i₀, hsu j, hsv i₀]
  have h3 : (∏ b ∈ Finset.univ.erase i₀,
        symQPochhammerNat (st * (su i₀ / sv b)) sq p / symQPochhammerNat (sv b / sv i₀) sq p) =
      (∏ b ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)⁻¹) ^ p) *
        ∏ b ∈ Finset.univ.erase i₀,
          (sv b ^ 2) ^ p *
            (TauCeti.qPochhammer (st ^ 2 * (su i₀ ^ 2 / sv b ^ 2)) (sq ^ 2) p /
              TauCeti.qPochhammer (sv b ^ 2 / sv i₀ ^ 2) (sq ^ 2) p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hrat (mul_ne_zero hst (div_ne_zero (hsu i₀) (hsv b))) (div_ne_zero (hsv b) (hsv i₀)),
      mul_pow, div_pow, div_pow, ← mul_assoc]
    congr 1
    rw [← mul_pow]; congr 1
    field_simp [hst, hsu i₀, hsv b, hsv i₀]
  have hcancel : (∏ _j ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)) ^ p) *
        (∏ _b ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)⁻¹) ^ p) =
      (st ^ 2) ^ (-(((n - 1) * p : ℕ) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    have hfac : ∀ _x ∈ Finset.univ.erase i₀,
        (st⁻¹ * (su i₀ * sv i₀)) ^ p * (st⁻¹ * (su i₀ * sv i₀)⁻¹) ^ p =
          (st ^ 2)⁻¹ ^ p := fun _ _ ↦ by
      rw [← mul_pow]; congr 1; field_simp [hst, hsu i₀, hsv i₀]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm p (n - 1), inv_pow, ← zpow_natCast (st ^ 2), ← zpow_neg]
  rw [phiFactor, phiFactorStd, h1, h2, h3]
  calc _ = (-1 : K) ^ p * -(st ^ (-2 * (p : ℤ)) * (sq ^ 2) ^ (p * (p - 1) / 2)) *
        ((∏ _j ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)) ^ p) *
          (∏ _b ∈ Finset.univ.erase i₀, (st⁻¹ * (su i₀ * sv i₀)⁻¹) ^ p)) *
        (TauCeti.qPochhammer (st ^ 2 * (sq ^ 2) ^ (1 - (p : ℤ))) (sq ^ 2) (2 * p) /
          (TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) p *
            TauCeti.qPochhammer (sq ^ 2) (sq ^ 2) (p - 1))) *
        (∏ j ∈ Finset.univ.erase i₀, (su j ^ 2) ^ (-(p : ℤ)) *
          (TauCeti.qPochhammer (st ^ 2 * (su j ^ 2 / sv i₀ ^ 2)) (sq ^ 2) p /
            TauCeti.qPochhammer (su i₀ ^ 2 / su j ^ 2) (sq ^ 2) p)) *
        (∏ b ∈ Finset.univ.erase i₀, (sv b ^ 2) ^ p *
          (TauCeti.qPochhammer (st ^ 2 * (su i₀ ^ 2 / sv b ^ 2)) (sq ^ 2) p /
            TauCeti.qPochhammer (sv b ^ 2 / sv i₀ ^ 2) (sq ^ 2) p)) := by ring
    _ = _ := by rw [hcancel]; ring

/-- Inversion-swap symmetry `(u, v) ↦ (v⁻¹, u⁻¹)` of the standard $q$-Pochhammer mixed-pole
prefactor `phiFactorStd`. -/
theorem phiFactorStd_inv_swap (q t : K) {n : ℕ} (u v : Fin n → K) (i₀ : Fin n) (p : ℕ) :
    phiFactorStd q t (fun i ↦ (v i)⁻¹) (fun b ↦ (u b)⁻¹) i₀ p =
      phiFactorStd q t u v i₀ p := by
  rw [phiFactorStd, phiFactorStd]
  have h1 : (∏ j ∈ Finset.univ.erase i₀,
        ((v j)⁻¹) ^ (-(p : ℤ)) *
          (TauCeti.qPochhammer (t * ((v j)⁻¹ / (u i₀)⁻¹)) q p /
            TauCeti.qPochhammer ((v i₀)⁻¹ / (v j)⁻¹) q p)) =
      ∏ b ∈ Finset.univ.erase i₀,
        (v b) ^ p *
          (TauCeti.qPochhammer (t * (u i₀ / v b)) q p / TauCeti.qPochhammer (v b / v i₀) q p) :=
    Finset.prod_congr rfl fun b _ ↦ by
      simp only [inv_div_inv, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  have h2 : (∏ b ∈ Finset.univ.erase i₀,
        ((u b)⁻¹) ^ p *
          (TauCeti.qPochhammer (t * ((v i₀)⁻¹ / (u b)⁻¹)) q p /
            TauCeti.qPochhammer ((u b)⁻¹ / (u i₀)⁻¹) q p)) =
      ∏ j ∈ Finset.univ.erase i₀,
        (u j) ^ (-(p : ℤ)) *
          (TauCeti.qPochhammer (t * (u j / v i₀)) q p / TauCeti.qPochhammer (u i₀ / u j) q p) :=
    Finset.prod_congr rfl fun j _ ↦ by simp only [inv_div_inv, zpow_neg, zpow_natCast, inv_pow]
  rw [h1, h2]; ring

end PhiDefs

/-! ### Algebraic mixed-pole block identities and Lemma 2 -/

section Lemma2Algebra

variable {K : Type*} [Field K]

/-- Symmetric $q$-Pochhammer product omitting the single factor at index `r₀`. -/
def symQPochRed (sz sq : K) (m r₀ : ℕ) : K :=
  ∏ r ∈ (Finset.range m).erase r₀, (sq ^ r * sz - (sq ^ r * sz)⁻¹)

/-- Definitional unfolding of `symQPochRed`. -/
theorem symQPochRed_def (sz sq : K) (m r₀ : ℕ) :
    symQPochRed sz sq m r₀ =
      ∏ r ∈ (Finset.range m).erase r₀, (sq ^ r * sz - (sq ^ r * sz)⁻¹) := rfl

private theorem symQPochRed_neg_nat' {sq : K} (hsq : sq ≠ 0) {m r₀ : ℕ} (hr₀ : r₀ < m) :
    symQPochRed (sq ^ (-(r₀ : ℤ))) sq m r₀ =
      (-1 : K) ^ r₀ * symQPochhammerNat sq sq r₀ * symQPochhammerNat sq sq (m - 1 - r₀) := by
  rw [symQPochRed, show (Finset.range m).erase r₀ = Finset.range r₀ ∪ Finset.Ico (r₀ + 1) m by
    ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hpre : (∏ r ∈ Finset.range r₀,
      (sq ^ r * sq ^ (-(r₀ : ℤ)) - (sq ^ r * sq ^ (-(r₀ : ℤ)))⁻¹)) =
      (-1 : K) ^ r₀ * symQPochhammerNat sq sq r₀ := by
    have hinv := symQPochhammerNat_inv_shift (sz := sq) hsq r₀
    rwa [show sq ^ (1 - (r₀ : ℤ)) * sq⁻¹ = sq ^ (-(r₀ : ℤ)) by
      rw [← zpow_neg_one sq, ← zpow_add₀ hsq]; congr 1; ring, symQPochhammerNat_def] at hinv
  have hsuf : (∏ r ∈ Finset.Ico (r₀ + 1) m,
      (sq ^ r * sq ^ (-(r₀ : ℤ)) - (sq ^ r * sq ^ (-(r₀ : ℤ)))⁻¹)) =
      symQPochhammerNat sq sq (m - 1 - r₀) := by
    rw [symQPochhammerNat_def]
    refine Finset.prod_bij (fun r _ ↦ r - (r₀ + 1))
      (fun _ hr ↦ by rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega)
      (fun _ ha _ hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs ↦ by rw [Finset.mem_range] at hs; exact ⟨r₀ + 1 + s, Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩, by omega⟩) fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        rw [show sq ^ r * sq ^ (-(r₀ : ℤ)) = sq ^ (r - (r₀ + 1)) * sq by
          rw [← zpow_natCast sq r, ← zpow_add₀ hsq,
            show (r : ℤ) + -(r₀ : ℤ) = ((r - (r₀ + 1) : ℕ) : ℤ) + 1 by omega,
            zpow_add₀ hsq, zpow_natCast, zpow_one]]
  rw [hpre, hsuf]

/-- Reduced denominator of `symTermV` omitting the `(i₀, i₀)` factor at index `r₀`. -/
def symDenVRed (sq : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) : K :=
  (∏ a : Fin n, symQPochhammerNat sq sq (k a)) *
    (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
    (∏ a : Fin n, ∏ j : Fin n,
      if a = i₀ ∧ j = i₀ then symQPochRed (su j / sv a) sq (k a) r₀
      else symQPochhammerNat (su j / sv a) sq (k a))

/-- Definitional unfolding of `symDenVRed`. -/
theorem symDenVRed_def (sq : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) :
    symDenVRed sq su sv i₀ k r₀ =
      (∏ a : Fin n, symQPochhammerNat sq sq (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
        (∏ a : Fin n, ∏ j : Fin n,
          if a = i₀ ∧ j = i₀ then symQPochRed (su j / sv a) sq (k a) r₀
          else symQPochhammerNat (su j / sv a) sq (k a)) := rfl

/-- Single-factor extraction from `symNumV sq 1 su sv k` at `(i₀, i₀)` and shift `r₀ < k i₀`. -/
theorem symNumV_one_eq_mul_symDenVRed (sq : K) {n : ℕ} (su sv : Fin n → K) (i₀ : Fin n)
    (k : Fin n → ℕ) {r₀ : ℕ} (hr₀ : r₀ < k i₀) :
    symNumV sq 1 su sv k =
      (sq ^ r₀ * (su i₀ / sv i₀) - (sq ^ r₀ * (su i₀ / sv i₀))⁻¹) *
        symDenVRed sq su sv i₀ k r₀ := by
  rw [symNumV_one_eq_den, symDenVRed]
  set h1 : Fin n → Fin n → K := fun a j ↦ symQPochhammerNat (su j / sv a) sq (k a)
  set h2 : Fin n → Fin n → K := fun a j ↦
    if a = i₀ ∧ j = i₀ then symQPochRed (su j / sv a) sq (k a) r₀ else h1 a j
  have hC : (∏ a : Fin n, ∏ j : Fin n, h1 a j) =
      (sq ^ r₀ * (su i₀ / sv i₀) - (sq ^ r₀ * (su i₀ / sv i₀))⁻¹) *
        ∏ a : Fin n, ∏ j : Fin n, h2 a j := by
    have hmain : h1 i₀ i₀ =
        (sq ^ r₀ * (su i₀ / sv i₀) - (sq ^ r₀ * (su i₀ / sv i₀))⁻¹) * h2 i₀ i₀ := by
      simp only [h1, h2, true_and, ↓reduceIte, symQPochhammerNat_def, symQPochRed]
      exact (Finset.mul_prod_erase (Finset.range (k i₀)) _ (Finset.mem_range.mpr hr₀)).symm
    have hrest_j : ∏ j ∈ Finset.univ.erase i₀, h1 i₀ j = ∏ j ∈ Finset.univ.erase i₀, h2 i₀ j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [h2, Finset.ne_of_mem_erase hj]
    have hrest_a : ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n, h1 a j =
        ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n, h2 a j :=
      Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ by
        simp [h2, Finset.ne_of_mem_erase ha]
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h1 a j) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h2 a j) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (h1 i₀) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (h2 i₀) (Finset.mem_univ i₀), hmain, hrest_j, hrest_a]
    ring
  rw [hC]; ring

private theorem split_prod_i0 {n : ℕ} (i₀ : Fin n) (f : Fin n → K)
    (g : Fin n → Fin n → K) (h : Fin n → Fin n → K) :
    (∏ a : Fin n, f a) * (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a, g a b) *
        (∏ a : Fin n, ∏ j : Fin n, h a j) =
      (f i₀ * h i₀ i₀) *
        (∏ b ∈ Finset.univ.erase i₀, g b i₀ * g i₀ b * h b i₀) *
        (∏ j ∈ Finset.univ.erase i₀, h i₀ j) *
        ((∏ a ∈ Finset.univ.erase i₀, f a) *
          (∏ a ∈ Finset.univ.erase i₀, ∏ b ∈ (Finset.univ.erase i₀).erase a, g a b) *
          (∏ a ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i₀, h a j)) := by
  set S := Finset.univ.erase i₀
  have hf : ∏ a : Fin n, f a = f i₀ * ∏ a ∈ S, f a :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hg_a : ∀ a ∈ S, (∏ b ∈ Finset.univ.erase a, g a b) = g a i₀ * ∏ b ∈ S.erase a, g a b :=
    fun a ha ↦ by
      have hm : i₀ ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ i₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) (g a) hm,
        show (Finset.univ.erase a).erase i₀ = S.erase a by
          ext x; simp only [S, Finset.mem_erase]; tauto]
  have hg : (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a, g a b) =
      (∏ b ∈ S, g b i₀ * g i₀ b) * ∏ a ∈ S, ∏ b ∈ S.erase a, g a b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ b ∈ Finset.univ.erase a, g a b)
        (Finset.mem_univ i₀), Finset.prod_congr rfl hg_a, Finset.prod_mul_distrib]
    simp_rw [Finset.prod_mul_distrib]; ring
  have hh : (∏ a : Fin n, ∏ j : Fin n, h a j) =
      h i₀ i₀ * (∏ j ∈ S, h i₀ j) * (∏ b ∈ S, h b i₀) *
        ∏ a ∈ S, ∏ j ∈ S, h a j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h a j) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (h i₀) (Finset.mem_univ i₀),
      Finset.prod_congr rfl fun a _ ↦
        (Finset.mul_prod_erase Finset.univ (h a) (Finset.mem_univ i₀)).symm,
      Finset.prod_mul_distrib]; ring
  rw [hf, hg, hh]; simp_rw [Finset.prod_mul_distrib]; ring

/-- Algebraic core of Lemma 2: at `sv i₀ = sq ^ (p - 1) * su i₀` and
`1 ≤ p ≤ k i₀`, the reduced symmetric quotient `-(symNumV / symDenVRed)` factors as
`phiFactor * symTermV` evaluated at the shifted parameters `(u*, v*, k*)`. -/
theorem neg_symNumV_div_symDenVRed_eq {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (i₀ : Fin n) {k : Fin n → ℕ}
    {p : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k i₀) (hrel : sv i₀ = sq ^ (p - 1) * su i₀)
    (hden_ne : symDenVRed sq su sv i₀ k (p - 1) ≠ 0) :
    -(symNumV sq st su sv k / symDenVRed sq su sv i₀ k (p - 1)) =
      phiFactor sq st su sv i₀ p *
        symTermV sq st (Function.update su i₀ (sq ^ p * su i₀))
          (Function.update sv i₀ (sq⁻¹ * su i₀)) (Function.update k i₀ (k i₀ - p)) := by
  set su' := Function.update su i₀ (sq ^ p * su i₀)
  set sv' := Function.update sv i₀ (sq⁻¹ * su i₀)
  set k' := Function.update k i₀ (k i₀ - p)
  set S := Finset.univ.erase i₀
  have hk1 : k i₀ = p + (k i₀ - p) := (Nat.add_sub_cancel' hpk).symm
  have hsu_div_sv : su i₀ / sv i₀ = sq ^ (1 - (p : ℤ)) := by
    rw [hrel, div_mul_eq_div_div_swap, div_self (hsu i₀), one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  have hsu'_div_sv' : su' i₀ / sv' i₀ = sq ^ (p + 1) := by
    simp only [su', sv', Function.update_self]
    rw [mul_div_mul_right _ _ (hsu i₀), div_inv_eq_mul, pow_succ]
  -- Unfold `symNumV`, `symDenVRed`, `symTermV`, and `phiFactor`
  have hnum_eq : symNumV sq st su sv k =
      (-1 : K) ^ (S.card * p) *
        (symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p) *
          (∏ j ∈ S, symQPochhammerNat (st * (su j / sv i₀)) sq p) *
          (∏ b ∈ S, symQPochhammerNat (st * (su i₀ / sv b)) sq p)) *
        symNumV sq st su' sv' k' := by
    rw [symNumV_def, symNumV_def, split_prod_i0 i₀, split_prod_i0 i₀]
    -- Diagonal block
    have hdiag : symQPochhammerNat (sq * st) sq (k i₀) *
          symQPochhammerNat (st * (su i₀ / sv i₀)) sq (k i₀) =
        symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p) *
          (symQPochhammerNat (sq * st) sq (k' i₀) *
            symQPochhammerNat (st * (su' i₀ / sv' i₀)) sq (k' i₀)) := by
      simp only [k', Function.update_self]
      rw [hsu_div_sv, hsu'_div_sv']
      conv_lhs => rw [hk1, symQPochhammerNat_add, symQPochhammerNat_add]
      rw [show 2 * p = p + p by omega, symQPochhammerNat_add]
      have h1 : sq ^ p * (st * sq ^ (1 - (p : ℤ))) = sq * st := by
        rw [← zpow_natCast sq p, mul_left_comm, ← zpow_add₀ hsq,
          show (p : ℤ) + (1 - (p : ℤ)) = 1 by ring, zpow_one]; ring
      have h2 : sq ^ p * (sq * st) = st * sq ^ (p + 1) := by rw [pow_succ]; ring
      rw [h1, h2]; ring
    -- `b ∈ S` block
    have hb_blk : (∏ b ∈ S,
          symQPochhammerNat (st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) sq (k i₀) *
            symQPochhammerNat (st⁻¹ * sq ^ (-(k i₀ : ℤ)) * (sv i₀ / sv b)) sq (k b) *
            symQPochhammerNat (st * (su i₀ / sv b)) sq (k b)) =
        (-1 : K) ^ (S.card * p) *
          (∏ b ∈ S, symQPochhammerNat (st * (su i₀ / sv b)) sq p) *
          (∏ b ∈ S,
            symQPochhammerNat (st⁻¹ * sq ^ (-(k' b : ℤ)) * (sv' b / sv' i₀)) sq (k' i₀) *
              symQPochhammerNat (st⁻¹ * sq ^ (-(k' i₀ : ℤ)) * (sv' i₀ / sv' b)) sq (k' b) *
              symQPochhammerNat (st * (su' i₀ / sv' b)) sq (k' b)) := by
      rw [show (-1 : K) ^ (S.card * p) = ∏ _b ∈ S, (-1 : K) ^ p by
          rw [Finset.prod_const, ← pow_mul, mul_comm],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hbi : b ≠ i₀ := Finset.ne_of_mem_erase hb
      simp only [su', sv', k', Function.update_self, Function.update_of_ne hbi]
      have hmid : sq ^ (-(k i₀ : ℤ)) * (sv i₀ / sv b) =
          sq ^ (-((k i₀ - p : ℕ) : ℤ)) * (sq⁻¹ * su i₀ / sv b) := by
        have hexp : -(k i₀ : ℤ) + ((p - 1 : ℕ) : ℤ) = -((k i₀ - p : ℕ) : ℤ) + -1 := by
          rw [Nat.cast_sub hpk, Nat.cast_sub hp1]; push_cast; ring
        rw [hrel, ← mul_div_assoc, ← mul_assoc, ← zpow_natCast sq (p - 1), ← zpow_add₀ hsq,
          ← mul_div_assoc, ← mul_assoc, ← zpow_neg_one sq, ← zpow_add₀ hsq, hexp]
      have hshift_v : sq ^ p * (st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) =
          st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / (sq⁻¹ * su i₀)) := by
        rw [hrel]; field_simp [hsq, hst, hsu i₀, hsv b]
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have hinv : symQPochhammerNat (st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) sq p =
          (-1 : K) ^ p * symQPochhammerNat (sq ^ (k b) * (st * (su i₀ / sv b))) sq p := by
        have h := symQPochhammerNat_inv_shift (sz := sq ^ (k b) * (st * (su i₀ / sv b))) hsq p
        rwa [show sq ^ (1 - (p : ℤ)) * (sq ^ (k b) * (st * (su i₀ / sv b)))⁻¹ =
            st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / sv i₀) by
          rw [hrel, mul_inv, mul_inv, inv_div, ← zpow_natCast sq (k b), ← zpow_neg,
            show (1 - (p : ℤ)) = -((p - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          field_simp [hsq, hst, hsu i₀, hsv b]] at h
      have hadd_u : symQPochhammerNat (st * (su i₀ / sv b)) sq p *
            symQPochhammerNat (st * (sq ^ p * su i₀ / sv b)) sq (k b) =
          symQPochhammerNat (st * (su i₀ / sv b)) sq (k b) *
            symQPochhammerNat (sq ^ (k b) * (st * (su i₀ / sv b))) sq p := by
        rw [show st * (sq ^ p * su i₀ / sv b) = sq ^ p * (st * (su i₀ / sv b)) by ring,
          ← symQPochhammerNat_add, add_comm p (k b), symQPochhammerNat_add]
      nth_rw 1 [hk1]
      rw [symQPochhammerNat_add, hshift_v, hinv, mul_assoc st⁻¹ (sq ^ (-(k i₀ : ℤ))), hmid,
        ← mul_assoc st⁻¹ (sq ^ (-((k i₀ - p : ℕ) : ℤ)))]
      calc _ = (-1 : K) ^ p *
            (symQPochhammerNat (st * (su i₀ / sv b)) sq (k b) *
              symQPochhammerNat (sq ^ (k b) * (st * (su i₀ / sv b))) sq p) *
            symQPochhammerNat (st⁻¹ * sq ^ (-(k b : ℤ)) * (sv b / (sq⁻¹ * su i₀))) sq (k i₀ - p) *
            symQPochhammerNat (st⁻¹ * (sq ^ (-((k i₀ - p : ℕ) : ℤ)) * (sq⁻¹ * su i₀ / sv b)))
              sq (k b) := by
            rw [← mul_assoc st⁻¹ (sq ^ (-((k i₀ - p : ℕ) : ℤ)))]
            ring
        _ = _ := by rw [← hadd_u, ← mul_assoc st⁻¹]; ring
    -- `j ∈ S` block
    have hj_blk : (∏ j ∈ S, symQPochhammerNat (st * (su j / sv i₀)) sq (k i₀)) =
        (∏ j ∈ S, symQPochhammerNat (st * (su j / sv i₀)) sq p) *
          ∏ j ∈ S, symQPochhammerNat (st * (su' j / sv' i₀)) sq (k' i₀) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp only [su', sv', k', Function.update_self, Function.update_of_ne hji]
      nth_rw 1 [hk1]
      rw [symQPochhammerNat_add]
      congr 2; rw [hrel]; field_simp [hsq, hsu i₀]
      nth_rw 1 [show p = p - 1 + 1 by omega]; rw [pow_succ]; ring
    -- Tail block
    have htail : (∏ a ∈ S, symQPochhammerNat (sq * st) sq (k a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
          (∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (st * (su j / sv a)) sq (k j)) =
        (∏ a ∈ S, symQPochhammerNat (sq * st) sq (k' a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (st⁻¹ * sq ^ (-(k' a : ℤ)) * (sv' a / sv' b)) sq (k' b)) *
          (∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (st * (su' j / sv' a)) sq (k' j)) := by
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a ha ↦ by simp [k', Finset.ne_of_mem_erase ha])
        (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
          simp [sv', k', Finset.ne_of_mem_erase ha,
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)]))
        (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j hj ↦ by
          simp [su', sv', k', Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hj])
    have htail_j : (∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (st * (su j / sv a)) sq (k a)) =
        ∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (st * (su' j / sv' a)) sq (k' a) :=
      Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j hj ↦ by
        simp [su', sv', k', Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hj]
    have htail_ab : (∏ a ∈ S, symQPochhammerNat (sq * st) sq (k a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) =
        (∏ a ∈ S, symQPochhammerNat (sq * st) sq (k' a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (st⁻¹ * sq ^ (-(k' a : ℤ)) * (sv' a / sv' b)) sq (k' b)) :=
      congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a ha ↦ by simp [k', Finset.ne_of_mem_erase ha])
        (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
          simp [sv', k', Finset.ne_of_mem_erase ha,
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)])
    rw [hdiag, hb_blk, hj_blk, htail_ab, htail_j]; ring
  -- Now the denominator identity:
  have hden_eq : symDenVRed sq su sv i₀ k (p - 1) =
      -((-1 : K) ^ p * (-1 : K) ^ (S.card * p)) *
        (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1) *
          (∏ j ∈ S, symQPochhammerNat (su i₀ / su j) sq p) *
          (∏ b ∈ S, symQPochhammerNat (sv b / sv i₀) sq p)) *
        symNumV sq 1 su' sv' k' := by
    rw [symDenVRed, symNumV_one_eq_den, split_prod_i0 i₀, split_prod_i0 i₀]
    have hite_b : ∀ b ∈ S, (if b = i₀ ∧ i₀ = i₀ then symQPochRed (su i₀ / sv b) sq (k b) (p - 1)
        else symQPochhammerNat (su i₀ / sv b) sq (k b)) =
        symQPochhammerNat (su i₀ / sv b) sq (k b) := fun b hb ↦ by
      simp [Finset.ne_of_mem_erase hb]
    have hite_j : ∀ j ∈ S, (if i₀ = i₀ ∧ j = i₀ then symQPochRed (su j / sv i₀) sq (k i₀) (p - 1)
        else symQPochhammerNat (su j / sv i₀) sq (k i₀)) =
        symQPochhammerNat (su j / sv i₀) sq (k i₀) := fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj]
    have hite_tail : ∀ a ∈ S, ∀ j ∈ S,
        (if a = i₀ ∧ j = i₀ then symQPochRed (su j / sv a) sq (k a) (p - 1)
        else symQPochhammerNat (su j / sv a) sq (k a)) =
        symQPochhammerNat (su j / sv a) sq (k a) := fun a ha _ _ ↦ by
      simp [Finset.ne_of_mem_erase ha]
    rw [Finset.prod_congr rfl fun b hb ↦ by rw [hite_b b hb],
      Finset.prod_congr rfl hite_j,
      Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl (hite_tail a ha)]
    simp only [true_and, ↓reduceIte]
    -- Diagonal denominator block
    have hdiag_d : symQPochhammerNat sq sq (k i₀) * symQPochRed (su i₀ / sv i₀) sq (k i₀) (p - 1) =
        -(-1 : K) ^ p *
          (symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1)) *
          (symQPochhammerNat sq sq (k' i₀) * symQPochhammerNat (su' i₀ / sv' i₀) sq (k' i₀)) := by
      simp only [k', Function.update_self]
      rw [hsu_div_sv, hsu'_div_sv', show (1 - (p : ℤ)) = -((p - 1 : ℕ) : ℤ) by omega,
        symQPochRed_neg_nat' hsq (by omega),
        show k i₀ - 1 - (p - 1) = k i₀ - p by omega]
      nth_rw 1 [hk1]
      rw [symQPochhammerNat_add, show sq ^ p * sq = sq ^ (p + 1) by rw [pow_succ],
        show (-1 : K) ^ (p - 1) = -(-1 : K) ^ p by
          nth_rw 2 [show p = (p - 1) + 1 by omega]; rw [pow_succ]; ring]
      ring
    -- `b ∈ S` denominator block (no extra sign!)
    have hb_d : (∏ b ∈ S,
          symQPochhammerNat (sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) sq (k i₀) *
            symQPochhammerNat (sq ^ (-(k i₀ : ℤ)) * (sv i₀ / sv b)) sq (k b) *
            symQPochhammerNat (su i₀ / sv b) sq (k b)) =
        (∏ b ∈ S, symQPochhammerNat (sv b / sv i₀) sq p) *
          (∏ b ∈ S,
            symQPochhammerNat (sq ^ (-(k' b : ℤ)) * (sv' b / sv' i₀)) sq (k' i₀) *
              symQPochhammerNat (sq ^ (-(k' i₀ : ℤ)) * (sv' i₀ / sv' b)) sq (k' b) *
              symQPochhammerNat (su' i₀ / sv' b) sq (k' b)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hbi : b ≠ i₀ := Finset.ne_of_mem_erase hb
      simp only [su', sv', k', Function.update_self, Function.update_of_ne hbi]
      have hmid : sq ^ (-(k i₀ : ℤ)) * (sv i₀ / sv b) =
          sq ^ (-((k i₀ - p : ℕ) : ℤ)) * (sq⁻¹ * su i₀ / sv b) := by
        have hexp : -(k i₀ : ℤ) + ((p - 1 : ℕ) : ℤ) = -((k i₀ - p : ℕ) : ℤ) + -1 := by
          rw [Nat.cast_sub hpk, Nat.cast_sub hp1]; push_cast; ring
        rw [hrel, ← mul_div_assoc, ← mul_assoc, ← zpow_natCast sq (p - 1), ← zpow_add₀ hsq,
          ← mul_div_assoc, ← mul_assoc, ← zpow_neg_one sq, ← zpow_add₀ hsq, hexp]
      have hshift_v : sq ^ p * (sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) =
          sq ^ (-(k b : ℤ)) * (sv b / (sq⁻¹ * su i₀)) := by
        rw [hrel]; field_simp [hsq, hsu i₀, hsv b]
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have hinv1 : symQPochhammerNat (sq ^ (-(k b : ℤ)) * (sv b / sv i₀)) sq p =
          (-1 : K) ^ p * symQPochhammerNat (sq ^ (k b) * (su i₀ / sv b)) sq p := by
        have h := symQPochhammerNat_inv_shift (sz := sq ^ (k b) * (su i₀ / sv b)) hsq p
        rwa [show sq ^ (1 - (p : ℤ)) * (sq ^ (k b) * (su i₀ / sv b))⁻¹ =
            sq ^ (-(k b : ℤ)) * (sv b / sv i₀) by
          rw [hrel, mul_inv, inv_div, ← zpow_natCast sq (k b), ← zpow_neg,
            show (1 - (p : ℤ)) = -((p - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          field_simp [hsq, hsu i₀, hsv b]] at h
      have hinv2 : symQPochhammerNat (sv b / sv i₀) sq p =
          (-1 : K) ^ p * symQPochhammerNat (su i₀ / sv b) sq p := by
        have h := symQPochhammerNat_inv_shift (sz := su i₀ / sv b) hsq p
        rwa [show sq ^ (1 - (p : ℤ)) * (su i₀ / sv b)⁻¹ = sv b / sv i₀ by
          rw [hrel, inv_div, show (1 - (p : ℤ)) = -((p - 1 : ℕ) : ℤ) by omega, zpow_neg,
            zpow_natCast]
          field_simp [hsq, hsu i₀, hsv b]] at h
      have hadd_u : symQPochhammerNat (su i₀ / sv b) sq p *
            symQPochhammerNat (sq ^ p * su i₀ / sv b) sq (k b) =
          symQPochhammerNat (su i₀ / sv b) sq (k b) *
            symQPochhammerNat (sq ^ (k b) * (su i₀ / sv b)) sq p := by
        rw [show sq ^ p * su i₀ / sv b = sq ^ p * (su i₀ / sv b) by ring,
          ← symQPochhammerNat_add, add_comm p (k b), symQPochhammerNat_add]
      nth_rw 1 [hk1]
      rw [symQPochhammerNat_add, hshift_v, hinv1, hinv2, hmid]
      calc _ = (-1 : K) ^ p *
            (symQPochhammerNat (su i₀ / sv b) sq (k b) *
              symQPochhammerNat (sq ^ (k b) * (su i₀ / sv b)) sq p) *
            symQPochhammerNat (sq ^ (-(k b : ℤ)) * (sv b / (sq⁻¹ * su i₀))) sq (k i₀ - p) *
            symQPochhammerNat (sq ^ (-((k i₀ - p : ℕ) : ℤ)) * (sq⁻¹ * su i₀ / sv b)) sq (k b) := by
            ring
        _ = _ := by rw [← hadd_u]; ring
    -- `j ∈ S` denominator block (carries `(-1)^(S.card * p)`!)
    have hj_d : (∏ j ∈ S, symQPochhammerNat (su j / sv i₀) sq (k i₀)) =
        (-1 : K) ^ (S.card * p) *
          (∏ j ∈ S, symQPochhammerNat (su i₀ / su j) sq p) *
          ∏ j ∈ S, symQPochhammerNat (su' j / sv' i₀) sq (k' i₀) := by
      rw [show (-1 : K) ^ (S.card * p) = ∏ _j ∈ S, (-1 : K) ^ p by
          rw [Finset.prod_const, ← pow_mul, mul_comm],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp only [su', sv', k', Function.update_self, Function.update_of_ne hji]
      nth_rw 1 [hk1]
      rw [symQPochhammerNat_add]
      have hinv : symQPochhammerNat (su j / sv i₀) sq p =
          (-1 : K) ^ p * symQPochhammerNat (su i₀ / su j) sq p := by
        have h := symQPochhammerNat_inv_shift (sz := su i₀ / su j) hsq p
        rwa [show sq ^ (1 - (p : ℤ)) * (su i₀ / su j)⁻¹ = su j / sv i₀ by
          rw [hrel, inv_div, show (1 - (p : ℤ)) = -((p - 1 : ℕ) : ℤ) by omega, zpow_neg,
            zpow_natCast]
          field_simp [hsq, hsu i₀, hsu j]] at h
      have hshift : sq ^ p * (su j / sv i₀) = su j / (sq⁻¹ * su i₀) := by
        rw [hrel]; field_simp [hsq, hsu i₀]
        nth_rw 1 [show p = p - 1 + 1 by omega]; rw [pow_succ]; ring
      rw [hinv, hshift]
    have htail_d1 : (∏ a ∈ S, symQPochhammerNat sq sq (k a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) =
        (∏ a ∈ S, symQPochhammerNat sq sq (k' a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            symQPochhammerNat (sq ^ (-(k' a : ℤ)) * (sv' a / sv' b)) sq (k' b)) :=
      congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun a ha ↦ by simp [k', Finset.ne_of_mem_erase ha])
        (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
          simp [sv', k', Finset.ne_of_mem_erase ha,
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)])
    have htail_d2 : (∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (su j / sv a) sq (k a)) =
        ∏ a ∈ S, ∏ j ∈ S, symQPochhammerNat (su' j / sv' a) sq (k' a) :=
      Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j hj ↦ by
        simp [su', sv', k', Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hj]
    rw [hdiag_d, hb_d, hj_d, htail_d1, htail_d2]; ring
  -- Combine `hnum_eq` and `hden_eq`
  rw [hden_eq] at hden_ne
  have hsgn_ne : (-1 : K) ^ (S.card * p) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hphi_den_ne : symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1) *
      (∏ j ∈ S, symQPochhammerNat (su i₀ / su j) sq p) *
      (∏ b ∈ S, symQPochhammerNat (sv b / sv i₀) sq p) ≠ 0 := fun h ↦ hden_ne (by simp [h])
  have hstar_den_ne : symNumV sq 1 su' sv' k' ≠ 0 := fun h ↦ hden_ne (by simp [h])
  have h1p : (-1 : K) ^ p * (-1 : K) ^ p = 1 := by rw [← mul_pow]; norm_num
  have hphi_d1 : symQPochhammerNat sq sq p * symQPochhammerNat sq sq (p - 1) ≠ 0 :=
    fun h ↦ hphi_den_ne (by simp [h])
  have hQd1 : symQPochhammerNat sq sq p ≠ 0 := left_ne_zero_of_mul hphi_d1
  have hQd2 : symQPochhammerNat sq sq (p - 1) ≠ 0 := right_ne_zero_of_mul hphi_d1
  have hphi_d2 : (∏ j ∈ S, symQPochhammerNat (su i₀ / su j) sq p) ≠ 0 :=
    fun h ↦ hphi_den_ne (by simp [h])
  have hphi_d3 : (∏ b ∈ S, symQPochhammerNat (sv b / sv i₀) sq p) ≠ 0 :=
    fun h ↦ hphi_den_ne (by simp [h])
  have hpm_ne : (-1 : K) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  rw [hnum_eq, hden_eq, phiFactor_def, symTermV_def]
  simp only [Finset.prod_div_distrib, ← show Finset.univ.erase i₀ = S from rfl]
  set C0 := symQPochhammerNat (st * sq ^ (1 - (p : ℤ))) sq (2 * p)
  set Pj := ∏ j ∈ S, symQPochhammerNat (st * (su j / sv i₀)) sq p
  set Pb := ∏ b ∈ S, symQPochhammerNat (st * (su i₀ / sv b)) sq p
  set Qd1 := symQPochhammerNat sq sq p
  set Qd2 := symQPochhammerNat sq sq (p - 1)
  set Qj := ∏ j ∈ S, symQPochhammerNat (su i₀ / su j) sq p
  set Qb := ∏ b ∈ S, symQPochhammerNat (sv b / sv i₀) sq p
  set N' := symNumV sq st su' sv' k'
  set D' := symNumV sq 1 su' sv' k'
  field_simp [hsgn_ne, hpm_ne, hQd1, hQd2, hphi_d2, hphi_d3, hstar_den_ne]
  calc _ = ((-1 : K) ^ p * (-1 : K) ^ p) * (C0 * Pj * Pb * N') := by rw [h1p]; ring
    _ = _ := by ring

end Lemma2Algebra

end Papers.arxiv_2303_07350

end
