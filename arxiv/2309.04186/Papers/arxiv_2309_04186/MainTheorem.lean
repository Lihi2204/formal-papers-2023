module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_04186.PrimePowerPieces
public import Papers.arxiv_2309_04186.ShortInterval

/-!
# Prime Geodesic Theorem in Arithmetic Progressions for $\mathrm{PSL}_2(\mathbb{Z})$

Assembles the prime geodesic theorem in arithmetic progressions modulo an odd prime $p \ge 3$
for the full modular group $\Gamma = \mathrm{PSL}_2(\mathbb{Z})$:

1. **Ramified valuation piece asymptotics**: establishes the odd and even $p$-adic valuation piece
   asymptotics for $\Psi_\Gamma(x; p, \pm 2; 2n - 1)$ and $\Psi_\Gamma(x; p, \pm 2; 2n)$ with
   implied constants independent of $n$.
2. **Prime geodesic theorem in arithmetic progressions**: establishes the three-case asymptotic
   for $\Psi_\Gamma(x; p, a)$ according to the Legendre symbol $\left(\frac{a^2 - 4}{p}\right)
   \in \{1, -1, 0\}$ (with constants independent of $p$ when $a \not\equiv \pm 2 \pmod p$),
   together with its combined three-case form and unconditional instantiation (with standard
   axioms) at the
   convexity exponent $\theta = 1 / 4$ (error term $O_{p,\varepsilon}(x^{7/8 + \varepsilon})$).
3. **Aggregated residue-class asymptotics**: sums the asymptotic over each Legendre class
   modulo $p$ using the exact residue counts $(p - 3)/2$, $(p - 1)/2$, and $2$, along with its
   unconditional $\theta = 1 / 4$ instantiation.
4. **Degenerate prime $p = 3$ and intended-domain non-vacuity**: proves that no residue satisfies
   $\left(\frac{a^2 - 4}{3}\right) = 1$, and exhibits a joint intended-domain witness at $p = 5$
   and $\theta = 1 / 4$ simultaneously inhabiting all three Legendre classes.

## Main declarations

- `psiGammaPiece_odd_asymptotic`, `psiGammaPiece_even_asymptotic`
- `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_one`,
  `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_neg_one`,
  `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_zero`,
  `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap`,
  `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_unconditional`
- `sum_psiGamma_legendre_one`, `sum_psiGamma_legendre_neg_one`,
  `sum_psiGamma_legendre_zero`, `sum_psiGamma_legendre_unconditional`
- `Papers.arxiv_2309_04186.not_legendreSym_three_sq_sub_four_eq_one`,
  `Papers.arxiv_2309_04186.intended_domain_nonvacuity_witness`

## Source correspondence

- arXiv:2309.04186v1:
  - Eqs. (3.1), (3.2) (lines 349–366):
    `Papers.arxiv_2309_04186.psiGammaPiece_odd_asymptotic`,
    `Papers.arxiv_2309_04186.psiGammaPiece_even_asymptotic`.
  - Theorem 1.1, Eq. (1.2) (lines 123–138):
    `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_one`,
    `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_neg_one`,
    `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_legendre_zero`,
    `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap`,
    `Papers.arxiv_2309_04186.prime_geodesic_theorem_ap_unconditional`.
  - Corollary 1.2 (lines 162–173):
    `Papers.arxiv_2309_04186.sum_psiGamma_legendre_one`,
    `Papers.arxiv_2309_04186.sum_psiGamma_legendre_neg_one`,
    `Papers.arxiv_2309_04186.sum_psiGamma_legendre_zero`,
    `Papers.arxiv_2309_04186.sum_psiGamma_legendre_unconditional`.
  - Line 140 (voidness of the first case at $p = 3$):
    `Papers.arxiv_2309_04186.not_legendreSym_three_sq_sub_four_eq_one`.
-/

public section

namespace Papers.arxiv_2309_04186

open Finset

/-! ### Private Analytic and Algebraic Helpers -/

private lemma abs_sum_sub_card_mul_le {α : Type*} (S : Finset α) (f : α → ℝ) (m E : ℝ)
    (h : ∀ a ∈ S, |f a - m| ≤ E) :
    |(∑ a ∈ S, f a) - (S.card : ℝ) * m| ≤ (S.card : ℝ) * E := by
  rw [show (∑ a ∈ S, f a) - (S.card : ℝ) * m = ∑ a ∈ S, (f a - m) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]]
  calc |∑ a ∈ S, (f a - m)|
      ≤ ∑ a ∈ S, |f a - m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, E := Finset.sum_le_sum h
    _ = (S.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma odd_prime_sub_div_two_cast {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : k ≤ p) (hk_odd : k % 2 = 1) :
    (((p - k) / 2 : ℕ) : ℝ) = ((p : ℝ) - (k : ℝ)) / 2 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : (2 : ℝ) * (((p - k) / 2 : ℕ) : ℝ) = ((p - k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * ((p - k) / 2) = p - k)
  rw [Nat.cast_sub hk] at h2; linarith

private lemma inv_one_sub_inv_le_two {p : ℕ} (hp3 : 3 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
  have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp
  calc (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 2 := by norm_num

private lemma nat_log_succ_le_rpow {p : ℕ} (hp3 : 3 ≤ p) {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    ((Nat.log p (⌊Real.sqrt x + 1 / Real.sqrt x⌋₊ + 2) + 1 : ℕ) : ℝ) ≤
      ((4 : ℝ) ^ δ / δ + 1) * x ^ δ := by
  set X : ℝ := Real.sqrt x + 1 / Real.sqrt x
  set m : ℕ := ⌊X⌋₊ + 2
  have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsx_le : Real.sqrt x ≤ x := by
    have hsq : (Real.sqrt x) ^ 2 ≤ x ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [sq_nonneg (x - Real.sqrt x)]
  have hX_le : X ≤ 2 * x := by
    dsimp only [X]; linarith [div_le_one_of_le₀ hsx1 (by linarith : 0 ≤ Real.sqrt x)]
  have hm_le : (m : ℝ) ≤ 4 * x := by
    dsimp only [m]; push_cast; linarith [Nat.floor_le (by dsimp only [X]; positivity : 0 ≤ X)]
  have hlogp : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 : (1 : ℝ) < Real.log 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact h1.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
  have hnatlog_le : (Nat.log p m : ℝ) ≤ Real.log (4 * x) := by
    have hpow_le : ((p : ℝ) ^ Nat.log p m) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : m ≠ 0)
    calc (Nat.log p m : ℝ) ≤ (Nat.log p m : ℝ) * Real.log (p : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hlogp
      _ = Real.log ((p : ℝ) ^ Nat.log p m) := (Real.log_pow (p : ℝ) (Nat.log p m)).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hpow_le
      _ ≤ Real.log (4 * x) := Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le
  have hlog_rpow : Real.log (4 * x) ≤ (4 : ℝ) ^ δ / δ * x ^ δ := by
    have h4x_pos : 0 < 4 * x := by linarith
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4x_pos δ)
    rw [Real.log_rpow h4x_pos] at hle
    have hdiv : Real.log (4 * x) ≤ (4 * x) ^ δ / δ := (le_div_iff₀ hδ).mpr (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hdiv
    linarith [show (4 : ℝ) ^ δ * x ^ δ / δ = (4 : ℝ) ^ δ / δ * x ^ δ by ring]
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  push_cast
  calc (Nat.log p m : ℝ) + 1 ≤ (4 : ℝ) ^ δ / δ * x ^ δ + x ^ δ := by linarith
    _ = ((4 : ℝ) ^ δ / δ + 1) * x ^ δ := by ring

private lemma modEq_two_or_neg_two_of_legendreSym_eq_zero {p : ℕ} [Fact p.Prime] {a : ℤ}
    (hleg : legendreSym p (a ^ 2 - 4) = 0) :
    ∃ a₀ : ℤ, (a₀ = 2 ∨ a₀ = -2) ∧ a ≡ a₀ [ZMOD (p : ℤ)] := by
  have hz : ((a ^ 2 - 4 : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p (a ^ 2 - 4)).mp hleg
  have hfac : ((a : ZMod p) - 2) * ((a : ZMod p) + 2) = 0 := by
    rw [show ((a : ZMod p) - 2) * ((a : ZMod p) + 2) = (a : ZMod p) ^ 2 - 4 by ring]
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] using hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · refine ⟨2, Or.inl rfl, Int.modEq_iff_dvd.mpr ?_⟩
    have hdvd : (p : ℤ) ∣ a - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 2) p).mp (by
      simpa [Int.cast_sub, Int.cast_ofNat] using h1)
    simpa [neg_sub] using dvd_neg.mpr hdvd
  · refine ⟨-2, Or.inr rfl, Int.modEq_iff_dvd.mpr ?_⟩
    have hdvd : (p : ℤ) ∣ a + 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 2) p).mp (by
      simpa [Int.cast_add, Int.cast_ofNat] using h2)
    simpa [sub_eq_add_neg, neg_add] using dvd_neg.mpr hdvd

private lemma sum_psiGamma_filter_le {p : ℕ} [Fact p.Prime] {s : ℤ} {x c m C₁ E : ℝ}
    (hcard : (((Finset.univ : Finset (ZMod p)).filter
        (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = s)).card : ℝ) = c)
    (hcard_le : c ≤ (p : ℝ)) (hE : 0 ≤ C₁ * E)
    (hpt : ∀ a : ZMod p, legendreSym p ((a.val : ℤ) ^ 2 - 4) = s →
      |psiGamma x p (a.val : ℤ) - m| ≤ C₁ * E) :
    |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
          (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = s),
        psiGamma x p (a.val : ℤ)) - c * m| ≤ (p : ℝ) * C₁ * E := by
  set S := (Finset.univ : Finset (ZMod p)).filter
    (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = s)
  rw [← hcard]
  calc |(∑ a ∈ S, psiGamma x p (a.val : ℤ)) - (S.card : ℝ) * m|
      ≤ (S.card : ℝ) * (C₁ * E) :=
        abs_sum_sub_card_mul_le S _ m (C₁ * E) (fun a ha ↦ hpt a (Finset.mem_filter.mp ha).2)
    _ ≤ (p : ℝ) * (C₁ * E) := mul_le_mul_of_nonneg_right (hcard ▸ hcard_le) hE
    _ = (p : ℝ) * C₁ * E := by ring

/-! ### Section 1: Odd and Even Valuation Piece Asymptotics -/

/-- Asymptotic formula for the odd $p$-adic valuation piece $\Psi_\Gamma(x; p, a_0; 2n - 1)$
with $a_0 \in \{2, -2\}$ and $n \ge 1$. For any admissible quadratic critical-line exponent
$\theta$, odd prime $p \ge 3$, and $\varepsilon > 0$, the implied constant $C > 0$ is independent
of $a_0$, $n$, and $x \ge 1$. -/
theorem psiGammaPiece_odd_asymptotic {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a₀ : ℤ), (a₀ = 2 ∨ a₀ = -2) → ∀ (n : ℕ), 1 ≤ n → ∀ (x : ℝ), 1 ≤ x →
        |psiGammaPiece x p a₀ (2 * n - 1) -
          ((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) * x| ≤
          C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hstar⟩ := psiGammaStar_asymptotic hθ ε hε
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  refine ⟨2 * ((p : ℝ) - 1) * C₁, by nlinarith, fun a₀ ha₀ n hn x hx ↦ ?_⟩
  set c : ℝ := (1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹)
  set S : Finset ℕ := Finset.Icc 1 (p - 1)
  have hcard : (S.card : ℝ) = (p : ℝ) - 1 := by
    rw [show S.card = p - 1 by simp [S], Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hmain : ((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) * x =
      c * ((S.card : ℝ) * (x / ((p ^ (2 * n) : ℕ) : ℝ))) := by
    rw [← odd_ramified_coeff_eq hp3 n, hcard, Nat.cast_pow]; dsimp only [c]; ring
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (p : ℝ))]
  have hpn_le : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hc_le : |c| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpn_le) hden_pos.le), div_eq_mul_inv]
    calc (1 - (p : ℝ) ^ (-(n : ℤ))) * (1 - (p : ℝ)⁻¹)⁻¹
        ≤ 1 * (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ (p : ℝ) ^ (-(n : ℤ)) by positivity])
          (inv_nonneg.mpr hden_pos.le)
      _ ≤ 2 := by rw [one_mul]; exact inv_one_sub_inv_le_two hp3
  rw [psiGammaPiece_odd_eq hp hp3 ha₀ x hn, hmain, ← mul_sub, abs_mul]
  have hsum := abs_sum_sub_card_mul_le S
    (fun m ↦ psiGammaStar x p (2 * n) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n - 1)))
    (x / ((p ^ (2 * n) : ℕ) : ℝ)) (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε))
    (fun m _ ↦ hstar p hp hp3 (2 * n) (by omega) _ x hx)
  calc _ ≤ 2 * ((S.card : ℝ) * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε))) :=
        mul_le_mul hc_le hsum (abs_nonneg _) (by norm_num)
    _ = 2 * ((p : ℝ) - 1) * C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by rw [hcard]; ring

/-- Asymptotic formula for the even $p$-adic valuation piece $\Psi_\Gamma(x; p, a_0; 2n)$
with $a_0 \in \{2, -2\}$ and $n \ge 1$. For any admissible quadratic critical-line exponent
$\theta$, odd prime $p \ge 3$, and $\varepsilon > 0$, the implied constant $C > 0$ is independent
of $a_0$, $n$, and $x \ge 1$. -/
theorem psiGammaPiece_even_asymptotic {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a₀ : ℤ), (a₀ = 2 ∨ a₀ = -2) → ∀ (n : ℕ), 1 ≤ n → ∀ (x : ℝ), 1 ≤ x →
        |psiGammaPiece x p a₀ (2 * n) -
          ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1)) * x| ≤
          C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  have hp : p.Prime := Fact.out
  obtain ⟨C₁, hC₁, hstar⟩ := psiGammaStar_asymptotic hθ ε hε
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  refine ⟨2 * ((p : ℝ) - 1) * C₁, by nlinarith, fun a₀ ha₀ n hn x hx ↦ ?_⟩
  set c₁ : ℝ := (1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
    (p : ℝ) ^ (-(n : ℤ)) / (1 - (p : ℝ)⁻¹)
  set c₂ : ℝ := (1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
    (p : ℝ) ^ (-(n : ℤ)) / (1 + (p : ℝ)⁻¹)
  set S_pos := (Finset.Icc 1 (p - 1)).filter
    (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1)
  set S_neg := (Finset.Icc 1 (p - 1)).filter
    (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1)
  have hcard_pos : (S_pos.card : ℝ) = ((p : ℝ) - 1) / 2 := by
    rw [card_filter_legendreSym_two_mul_eq_one hp3 ha₀,
      odd_prime_sub_div_two_cast hp hp3 (by omega) rfl, Nat.cast_one]
  have hcard_neg : (S_neg.card : ℝ) = ((p : ℝ) - 1) / 2 := by
    rw [card_filter_legendreSym_two_mul_eq_neg_one hp3 ha₀,
      odd_prime_sub_div_two_cast hp hp3 (by omega) rfl, Nat.cast_one]
  set F_pos : ℝ := ∑ m ∈ S_pos, psiGammaStar x p (2 * n + 1) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n))
  set F_neg : ℝ := ∑ m ∈ S_neg, psiGammaStar x p (2 * n + 1) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n))
  set m₀ : ℝ := x / ((p ^ (2 * n + 1) : ℕ) : ℝ)
  have hmain : ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1)) * x =
      c₁ * ((S_pos.card : ℝ) * m₀) + c₂ * ((S_neg.card : ℝ) * m₀) := by
    rw [← even_ramified_coeff_eq hp3 n, hcard_pos, hcard_neg]
    dsimp only [c₁, c₂, m₀]; rw [Nat.cast_pow]; ring
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (p : ℝ))]
  have hc₁_eq : c₁ = (1 - (p : ℝ)⁻¹)⁻¹ := by
    dsimp only [c₁]; rw [← add_div, sub_add_cancel, one_div]
  have hc₁_le : |c₁| ≤ 2 := by
    rw [hc₁_eq, abs_of_nonneg (inv_nonneg.mpr hden_pos.le)]; exact inv_one_sub_inv_le_two hp3
  have hc₂_le : |c₂| ≤ 2 := by
    have hpn_le : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have hc₂_nn : 0 ≤ c₂ := add_nonneg (div_nonneg (sub_nonneg.mpr hpn_le) hden_pos.le)
      (by positivity)
    have hle_c₁ : c₂ ≤ c₁ := by
      dsimp only [c₁, c₂]; gcongr; linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity]
    rw [abs_of_nonneg hc₂_nn]
    exact hle_c₁.trans (hc₁_eq.symm ▸ inv_one_sub_inv_le_two hp3)
  have hsum_pos : |F_pos - (S_pos.card : ℝ) * m₀| ≤
      (S_pos.card : ℝ) * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε)) :=
    abs_sum_sub_card_mul_le S_pos _ m₀ _ (fun m _ ↦ hstar p hp hp3 (2 * n + 1) (by omega) _ x hx)
  have hsum_neg : |F_neg - (S_neg.card : ℝ) * m₀| ≤
      (S_neg.card : ℝ) * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε)) :=
    abs_sum_sub_card_mul_le S_neg _ m₀ _ (fun m _ ↦ hstar p hp hp3 (2 * n + 1) (by omega) _ x hx)
  rw [psiGammaPiece_even_eq hp3 ha₀ x hn, hmain,
    show c₁ * F_pos + c₂ * F_neg - (c₁ * ((S_pos.card : ℝ) * m₀) + c₂ * ((S_neg.card : ℝ) * m₀)) =
      c₁ * (F_pos - (S_pos.card : ℝ) * m₀) + c₂ * (F_neg - (S_neg.card : ℝ) * m₀) by ring]
  calc _ ≤ |c₁ * (F_pos - (S_pos.card : ℝ) * m₀)| + |c₂ * (F_neg - (S_neg.card : ℝ) * m₀)| :=
        abs_add_le _ _
    _ = |c₁| * |F_pos - (S_pos.card : ℝ) * m₀| + |c₂| * |F_neg - (S_neg.card : ℝ) * m₀| := by
        rw [abs_mul, abs_mul]
    _ ≤ 2 * ((S_pos.card : ℝ) * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε))) +
          2 * ((S_neg.card : ℝ) * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε))) :=
        add_le_add (mul_le_mul hc₁_le hsum_pos (abs_nonneg _) (by norm_num))
          (mul_le_mul hc₂_le hsum_neg (abs_nonneg _) (by norm_num))
    _ = 2 * ((p : ℝ) - 1) * C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
        rw [hcard_pos, hcard_neg]; ring

/-! ### Section 2: Prime Geodesic Theorem in Arithmetic Progressions -/

/-- Prime geodesic theorem in arithmetic progressions for the split non-ramified class
$\left(\frac{a^2 - 4}{p}\right) = 1$: for any admissible quadratic critical-line exponent $\theta$
and $\varepsilon > 0$, there is $C > 0$ independent of $p$, $a$, and $x$ such that for all odd
primes $p \ge 3$, $a \in \mathbb{Z}$ with $\left(\frac{a^2 - 4}{p}\right) = 1$, and $x \ge 1$,
$|\Psi_\Gamma(x; p, a) - \frac{1}{p - 1} x| \le C x^{3/4 + \theta/2 + \varepsilon}$. -/
theorem prime_geodesic_theorem_ap_legendre_one {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (a : ℤ), legendreSym p (a ^ 2 - 4) = 1 →
        ∀ (x : ℝ), 1 ≤ x →
          |psiGamma x p a - (1 / ((p : ℝ) - 1)) * x| ≤
            C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hstar⟩ := psiGammaStar_asymptotic hθ ε hε
  refine ⟨2 * C₁, by positivity, fun p _ hp3 a hleg x hx ↦ ?_⟩
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  rw [psiGamma_eq_mul_psiGammaStar_of_legendre_one hp3 hleg hx,
    show (1 / ((p : ℝ) - 1)) * x = ((p : ℝ) / ((p : ℝ) - 1)) * (x / ((p ^ 1 : ℕ) : ℝ)) by
      rw [pow_one]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith],
    ← mul_sub, abs_mul, abs_of_pos (div_pos (by linarith) (by linarith))]
  calc _ ≤ 2 * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε)) := mul_le_mul
        ((div_le_iff₀ (by linarith)).mpr (by linarith))
        (hstar p Fact.out hp3 1 le_rfl a x hx) (abs_nonneg _) (by norm_num)
    _ = 2 * C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by ring

/-- Prime geodesic theorem in arithmetic progressions for the inert non-ramified class
$\left(\frac{a^2 - 4}{p}\right) = -1$: for any admissible quadratic critical-line exponent $\theta$
and $\varepsilon > 0$, there is $C > 0$ independent of $p$, $a$, and $x$ such that for all odd
primes $p \ge 3$, $a \in \mathbb{Z}$ with $\left(\frac{a^2 - 4}{p}\right) = -1$, and $x \ge 1$,
$|\Psi_\Gamma(x; p, a) - \frac{1}{p + 1} x| \le C x^{3/4 + \theta/2 + \varepsilon}$. -/
theorem prime_geodesic_theorem_ap_legendre_neg_one {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (a : ℤ), legendreSym p (a ^ 2 - 4) = -1 →
        ∀ (x : ℝ), 1 ≤ x →
          |psiGamma x p a - (1 / ((p : ℝ) + 1)) * x| ≤
            C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hstar⟩ := psiGammaStar_asymptotic hθ ε hε
  refine ⟨C₁, hC₁, fun p _ hp3 a hleg x hx ↦ ?_⟩
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  rw [psiGamma_eq_mul_psiGammaStar_of_legendre_neg_one hp3 hleg hx,
    show (1 / ((p : ℝ) + 1)) * x = ((p : ℝ) / ((p : ℝ) + 1)) * (x / ((p ^ 1 : ℕ) : ℝ)) by
      rw [pow_one]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) + 1 ≠ 0 by linarith],
    ← mul_sub, abs_mul, abs_of_pos (div_pos (by linarith) (by linarith))]
  calc _ ≤ 1 * (C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε)) := mul_le_mul
        ((div_le_one (by linarith)).mpr (by linarith))
        (hstar p Fact.out hp3 1 le_rfl a x hx) (abs_nonneg _) zero_le_one
    _ = C₁ * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := one_mul _

/-- Prime geodesic theorem in arithmetic progressions for the ramified class
$\left(\frac{a^2 - 4}{p}\right) = 0$ (i.e., $a \equiv \pm 2 \pmod p$): for any admissible
quadratic critical-line exponent $\theta$, odd prime $p \ge 3$, and $\varepsilon > 0$, there is
$C > 0$ depending only on $\theta, p, \varepsilon$ such that for all $a \in \mathbb{Z}$ with
$\left(\frac{a^2 - 4}{p}\right) = 0$ and all $x \ge 1$,
$|\Psi_\Gamma(x; p, a) - \frac{p}{p^2 - 1} x| \le C x^{3/4 + \theta/2 + \varepsilon}$. -/
theorem prime_geodesic_theorem_ap_legendre_zero {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℤ), legendreSym p (a ^ 2 - 4) = 0 →
        ∀ (x : ℝ), 1 ≤ x →
          |psiGamma x p a - ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x| ≤
            C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  have hp : p.Prime := Fact.out
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨C_odd, hC_odd, hodd⟩ := psiGammaPiece_odd_asymptotic hθ hp hp3 δ hδ
  obtain ⟨C_even, hC_even, heven⟩ := psiGammaPiece_even_asymptotic hθ hp3 δ hδ
  let C : ℝ := ((4 : ℝ) ^ δ / δ + 1) * (C_odd + C_even) + 1
  refine ⟨C, by positivity, fun a hleg x hx ↦ ?_⟩
  obtain ⟨a₀, ha₀, hmod⟩ := modEq_two_or_neg_two_of_legendreSym_eq_zero hleg
  rw [psiGamma_modEq_congr hmod]
  set X : ℝ := Real.sqrt x + 1 / Real.sqrt x
  set N : ℕ := Nat.log p (⌊X⌋₊ + 2) + 1
  have hlt_pN : ⌊X⌋₊ + 2 < p ^ N := Nat.lt_pow_succ_log_self (by omega : 1 < p) (⌊X⌋₊ + 2)
  have hN : ⌊X⌋₊ + 2 < p ^ (2 * N + 1) :=
    hlt_pN.trans_le (Nat.pow_le_pow_right hp.pos (by omega : N ≤ 2 * N + 1))
  rw [psiGamma_eq_sum_psiGammaPiece hp hp3 ha₀ hx hN]
  let c_odd : ℕ → ℝ := fun n ↦ (p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))
  let c_even : ℕ → ℝ := fun n ↦ (p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1)
  have hpieces :
      |∑ n ∈ Finset.Icc 1 N, ((psiGammaPiece x p a₀ (2 * n - 1) - c_odd n * x) +
          (psiGammaPiece x p a₀ (2 * n) - c_even n * x))| ≤
        (N : ℝ) * (C_odd + C_even) * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, |(psiGammaPiece x p a₀ (2 * n - 1) - c_odd n * x) +
            (psiGammaPiece x p a₀ (2 * n) - c_even n * x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (C_odd + C_even) * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) :=
            Finset.sum_le_sum fun n hn ↦ (abs_add_le _ _).trans (by
              have h1 := hodd a₀ ha₀ n (Finset.mem_Icc.mp hn).1 x hx
              have h2 := heven a₀ ha₀ n (Finset.mem_Icc.mp hn).1 x hx
              linarith)
      _ = (N : ℝ) * (C_odd + C_even) * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) := by
            rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]; ring
  have htail :
      |((∑ n ∈ Finset.Icc 1 N, (c_odd n + c_even n)) - (p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
    have hsqrt_lt : Real.sqrt x < ((p ^ N : ℕ) : ℝ) := by
      have h1 : Real.sqrt x ≤ X := by
        dsimp only [X]; linarith [show 0 ≤ 1 / Real.sqrt x by positivity]
      have h3 : (⌊X⌋₊ : ℝ) + 2 < ((p ^ N : ℕ) : ℝ) := by exact_mod_cast hlt_pN
      linarith [Nat.lt_floor_add_one X]
    have hx_le_p2N : x ≤ (p : ℝ) ^ (2 * N) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg x) hsqrt_lt.le 2
      rwa [Real.sq_sqrt (by linarith), Nat.cast_pow, ← pow_mul, mul_comm] at hsq
    have hpow_le : (p : ℝ) ^ (-(2 * N : ℤ)) ≤ x⁻¹ := by
      rw [zpow_neg, show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact inv_anti₀ (by linarith) hx_le_p2N
    calc _ ≤ (p : ℝ) ^ (-(2 * N : ℤ)) * x :=
            mul_le_mul_of_nonneg_right (abs_sum_ramified_coeff_sub_le hp3 N) (by linarith)
      _ ≤ x⁻¹ * x := mul_le_mul_of_nonneg_right hpow_le (by linarith)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 N, (psiGammaPiece x p a₀ (2 * n - 1) + psiGammaPiece x p a₀ (2 * n))) -
        ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x =
      (∑ n ∈ Finset.Icc 1 N, ((psiGammaPiece x p a₀ (2 * n - 1) - c_odd n * x) +
          (psiGammaPiece x p a₀ (2 * n) - c_even n * x))) +
        ((∑ n ∈ Finset.Icc 1 N, (c_odd n + c_even n)) - (p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hN_le : (N : ℝ) ≤ ((4 : ℝ) ^ δ / δ + 1) * x ^ δ := nat_log_succ_le_rpow hp3 hδ hx
  have hrpow_split :
      x ^ δ * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) = x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; dsimp only [δ]; ring
  have hone_le_rpow : 1 ≤ x ^ ((3 / 4 : ℝ) + θ / 2 + ε) :=
    Real.one_le_rpow hx (by linarith [hθ.nonneg])
  rw [hdecomp]
  calc _ ≤ (N : ℝ) * (C_odd + C_even) * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) + 1 :=
        (abs_add_le _ _).trans (add_le_add hpieces htail)
    _ ≤ (((4 : ℝ) ^ δ / δ + 1) * x ^ δ) * (C_odd + C_even) * x ^ ((3 / 4 : ℝ) + θ / 2 + δ) +
          x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by gcongr
    _ = C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
        have hmul : (((4 : ℝ) ^ δ / δ + 1) * x ^ δ) * (C_odd + C_even) *
            x ^ ((3 / 4 : ℝ) + θ / 2 + δ) =
            (((4 : ℝ) ^ δ / δ + 1) * (C_odd + C_even)) *
              (x ^ δ * x ^ ((3 / 4 : ℝ) + θ / 2 + δ)) := by ring
        rw [hmul, hrpow_split]; dsimp only [C]; ring

/-- Combined three-case prime geodesic theorem in arithmetic progressions modulo an odd prime
$p \ge 3$ for $\Gamma = \mathrm{PSL}_2(\mathbb{Z})$: for any admissible quadratic critical-line
exponent $\theta$, odd prime $p \ge 3$, and $\varepsilon > 0$, there is $C > 0$ such that for
every residue class $a \in \mathbb{Z}$ and every $x \ge 1$, $\Psi_\Gamma(x; p, a)$ equals
$\frac{x}{p - 1}$, $\frac{x}{p + 1}$, or $\frac{p x}{p^2 - 1}$ according as
$\left(\frac{a^2 - 4}{p}\right)$ is $1$, $-1$, or $0$, up to
$C x^{3/4 + \theta/2 + \varepsilon}$. -/
theorem prime_geodesic_theorem_ap {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℤ) (x : ℝ), 1 ≤ x →
        |psiGamma x p a -
          (if legendreSym p (a ^ 2 - 4) = 1 then (1 / ((p : ℝ) - 1)) * x
           else if legendreSym p (a ^ 2 - 4) = -1 then (1 / ((p : ℝ) + 1)) * x
           else ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x)| ≤
          C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := prime_geodesic_theorem_ap_legendre_one hθ ε hε
  obtain ⟨C₂, hC₂, h2⟩ := prime_geodesic_theorem_ap_legendre_neg_one hθ ε hε
  obtain ⟨C₀, hC₀, h0⟩ := prime_geodesic_theorem_ap_legendre_zero hθ hp3 ε hε
  refine ⟨max C₁ (max C₂ C₀), lt_of_lt_of_le hC₁ (le_max_left _ _), fun a x hx ↦ ?_⟩
  split_ifs with hleg1 hlegm1
  · exact (h1 p hp3 a hleg1 x hx).trans (by gcongr; exact le_max_left _ _)
  · exact (h2 p hp3 a hlegm1 x hx).trans
      (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have hleg0 : legendreSym p (a ^ 2 - 4) = 0 := by
      by_cases hz : ((a ^ 2 - 4 : ℤ) : ZMod p) = 0
      · exact (legendreSym.eq_zero_iff p (a ^ 2 - 4)).mpr hz
      · rcases legendreSym.eq_one_or_neg_one p hz with h | h
        · exact absurd h hleg1
        · exact absurd h hlegm1
    exact (h0 a hleg0 x hx).trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-- Unconditional prime geodesic theorem in arithmetic progressions modulo an odd prime $p \ge 3$,
obtained by specializing `prime_geodesic_theorem_ap` to the convexity exponent $\theta = 1 / 4$,
yielding error term $O_{p,\varepsilon}(x^{7/8 + \varepsilon})$. -/
theorem prime_geodesic_theorem_ap_unconditional
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℤ) (x : ℝ), 1 ≤ x →
        |psiGamma x p a -
          (if legendreSym p (a ^ 2 - 4) = 1 then (1 / ((p : ℝ) - 1)) * x
           else if legendreSym p (a ^ 2 - 4) = -1 then (1 / ((p : ℝ) + 1)) * x
           else ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x)| ≤
          C * x ^ ((7 / 8 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC, hmain⟩ := prime_geodesic_theorem_ap
    DirichletCharacter.isQuadraticCriticalLineExponent_one_fourth hp3 ε hε
  refine ⟨C, hC, fun a x hx ↦ ?_⟩
  have h := hmain a x hx
  rwa [show (3 / 4 : ℝ) + (1 / 4 : ℝ) / 2 + ε = (7 / 8 : ℝ) + ε by ring] at h

/-! ### Section 3: Summed Asymptotics by Legendre Class -/

/-- Summed prime geodesic asymptotic over all residue classes $a \pmod p$ with
$\left(\frac{a^2 - 4}{p}\right) = 1$: the main term is $\frac{p - 3}{2(p - 1)} x$. -/
theorem sum_psiGamma_legendre_one {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x →
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1),
          psiGamma x p (a.val : ℤ)) -
        (((p : ℝ) - 3) / (2 * ((p : ℝ) - 1))) * x| ≤
        C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := prime_geodesic_theorem_ap_legendre_one hθ ε hε
  have hcard : (((Finset.univ : Finset (ZMod p)).filter
      (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1)).card : ℝ) = ((p : ℝ) - 3) / 2 := by
    rw [card_legendreSym_sq_sub_four_eq_one hp3,
      odd_prime_sub_div_two_cast Fact.out hp3 hp3 rfl, Nat.cast_ofNat]
  refine ⟨(p : ℝ) * C₁, by positivity, fun x hx ↦ ?_⟩
  rw [show (((p : ℝ) - 3) / (2 * ((p : ℝ) - 1))) * x =
    (((p : ℝ) - 3) / 2) * ((1 / ((p : ℝ) - 1)) * x) by
      rw [← mul_assoc, div_mul_div_comm, mul_one]]
  exact sum_psiGamma_filter_le hcard
    (by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]) (by positivity)
    (fun a ha ↦ h1 p hp3 (a.val : ℤ) ha x hx)

/-- Summed prime geodesic asymptotic over all residue classes $a \pmod p$ with
$\left(\frac{a^2 - 4}{p}\right) = -1$: the main term is $\frac{p - 1}{2(p + 1)} x$. -/
theorem sum_psiGamma_legendre_neg_one {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x →
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = -1),
          psiGamma x p (a.val : ℤ)) -
        (((p : ℝ) - 1) / (2 * ((p : ℝ) + 1))) * x| ≤
        C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h2⟩ := prime_geodesic_theorem_ap_legendre_neg_one hθ ε hε
  have hcard : (((Finset.univ : Finset (ZMod p)).filter
      (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = -1)).card : ℝ) = ((p : ℝ) - 1) / 2 := by
    rw [card_legendreSym_sq_sub_four_eq_neg_one hp3,
      odd_prime_sub_div_two_cast Fact.out hp3 (by omega) rfl, Nat.cast_one]
  refine ⟨(p : ℝ) * C₁, by positivity, fun x hx ↦ ?_⟩
  rw [show (((p : ℝ) - 1) / (2 * ((p : ℝ) + 1))) * x =
    (((p : ℝ) - 1) / 2) * ((1 / ((p : ℝ) + 1)) * x) by
      rw [← mul_assoc, div_mul_div_comm, mul_one]]
  exact sum_psiGamma_filter_le hcard
    (by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]) (by positivity)
    (fun a ha ↦ h2 p hp3 (a.val : ℤ) ha x hx)

/-- Summed prime geodesic asymptotic over the two ramified residue classes $a \pmod p$ with
$\left(\frac{a^2 - 4}{p}\right) = 0$: the main term is $\frac{2p}{p^2 - 1} x$. -/
theorem sum_psiGamma_legendre_zero {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x →
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0),
          psiGamma x p (a.val : ℤ)) -
        (2 * (p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x| ≤
        C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₀, hC₀, h0⟩ := prime_geodesic_theorem_ap_legendre_zero hθ hp3 ε hε
  have hcard : (((Finset.univ : Finset (ZMod p)).filter
      (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0)).card : ℝ) = 2 := by
    rw [card_legendreSym_sq_sub_four_eq_zero hp3]; norm_num
  refine ⟨(p : ℝ) * C₀, by positivity, fun x hx ↦ ?_⟩
  rw [show (2 * (p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x =
    2 * (((p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x) by ring]
  exact sum_psiGamma_filter_le hcard
    (by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]) (by positivity)
    (fun a ha ↦ h0 (a.val : ℤ) ha x hx)

/-- Unconditional summed prime geodesic asymptotics over the three Legendre classes modulo an odd
prime $p \ge 3$, specialized to the convexity exponent $\theta = 1 / 4$ with error term
$O_{p,\varepsilon}(x^{7/8 + \varepsilon})$. -/
theorem sum_psiGamma_legendre_unconditional
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x →
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1),
          psiGamma x p (a.val : ℤ)) -
        (((p : ℝ) - 3) / (2 * ((p : ℝ) - 1))) * x| ≤ C * x ^ ((7 / 8 : ℝ) + ε) ∧
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = -1),
          psiGamma x p (a.val : ℤ)) -
        (((p : ℝ) - 1) / (2 * ((p : ℝ) + 1))) * x| ≤ C * x ^ ((7 / 8 : ℝ) + ε) ∧
      |(∑ a ∈ (Finset.univ : Finset (ZMod p)).filter
            (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0),
          psiGamma x p (a.val : ℤ)) -
        (2 * (p : ℝ) / ((p : ℝ) ^ 2 - 1)) * x| ≤ C * x ^ ((7 / 8 : ℝ) + ε) := by
  intro ε hε
  have hθ := DirichletCharacter.isQuadraticCriticalLineExponent_one_fourth
  obtain ⟨C₁, hC₁, h1⟩ := sum_psiGamma_legendre_one hθ hp3 ε hε
  obtain ⟨C₂, hC₂, h2⟩ := sum_psiGamma_legendre_neg_one hθ hp3 ε hε
  obtain ⟨C₀, hC₀, h0⟩ := sum_psiGamma_legendre_zero hθ hp3 ε hε
  have hexp : (3 / 4 : ℝ) + (1 / 4 : ℝ) / 2 + ε = (7 / 8 : ℝ) + ε := by ring
  refine ⟨max C₁ (max C₂ C₀), lt_of_lt_of_le hC₁ (le_max_left _ _), fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := h1 x hx; rw [hexp] at h; exact h.trans (by gcongr; exact le_max_left _ _)
  · have h := h2 x hx; rw [hexp] at h
    exact h.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have h := h0 x hx; rw [hexp] at h
    exact h.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-! ### Section 4: Void First Case at $p = 3$ and Intended-Domain Non-Vacuity -/

/-- For $p = 3$, no integer $a$ satisfies $\left(\frac{a^2 - 4}{3}\right) = 1$, so the split
non-ramified branch is void at $p = 3$. -/
theorem not_legendreSym_three_sq_sub_four_eq_one (a : ℤ) :
    legendreSym 3 (a ^ 2 - 4) ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : ((Finset.univ : Finset (ZMod 3)).filter
      (fun b ↦ legendreSym 3 ((b.val : ℤ) ^ 2 - 4) = 1)).card = 0 := by
    simpa using card_legendreSym_sq_sub_four_eq_one (p := 3) le_rfl
  intro hleg
  let b : ZMod 3 := (a : ZMod 3)
  have hba : (b.val : ℤ) ≡ a [ZMOD ((3 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [b]
  have hmod : (b.val : ℤ) ^ 2 - 4 ≡ a ^ 2 - 4 [ZMOD ((3 : ℕ) : ℤ)] := (hba.pow 2).sub_right 4
  have hb_leg : legendreSym 3 ((b.val : ℤ) ^ 2 - 4) = 1 := by
    rw [legendreSym.mod 3 ((b.val : ℤ) ^ 2 - 4), hmod, ← legendreSym.mod 3 (a ^ 2 - 4), hleg]
  have hmem : b ∈ (Finset.univ : Finset (ZMod 3)).filter
      (fun b ↦ legendreSym 3 ((b.val : ℤ) ^ 2 - 4) = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_leg⟩
  exact Finset.notMem_empty b (Finset.card_eq_zero.mp hcard ▸ hmem)

/-- Joint intended-domain non-vacuity witness: on the non-degenerate odd prime $p = 5$ and the
unconditional convexity exponent $\theta = 1 / 4$, all three Legendre residue classes
$\left(\frac{a^2 - 4}{5}\right) \in \{1, -1, 0\}$ are simultaneously inhabited (by $a = 0, 1, 2$),
confirming that every branch of the main asymptotic theorems applies non-vacuously. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (θ : ℝ) (p : ℕ) (_ : Fact p.Prime),
      3 ≤ p ∧
      DirichletCharacter.IsQuadraticCriticalLineExponent θ ∧
      (∃ a₁ : ℤ, legendreSym p (a₁ ^ 2 - 4) = 1) ∧
      (∃ a₂ : ℤ, legendreSym p (a₂ ^ 2 - 4) = -1) ∧
      (∃ a₃ : ℤ, legendreSym p (a₃ ^ 2 - 4) = 0) := by
  have hne0 : ((0 ^ 2 - 4 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hsq0 : ((0 ^ 2 - 4 : ℤ) : ZMod 5) = 1 * 1 := by decide
  have hnsq1 : ∀ r : ZMod 5, ((1 ^ 2 - 4 : ℤ) : ZMod 5) ≠ r * r := by decide
  have hzero2 : ((2 ^ 2 - 4 : ℤ) : ZMod 5) = 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨1 / 4, 5, hp5, by decide,
    DirichletCharacter.isQuadraticCriticalLineExponent_one_fourth,
    ⟨0, (legendreSym.eq_one_iff 5 hne0).mpr ⟨1, hsq0⟩⟩,
    ⟨1, (legendreSym.eq_neg_one_iff 5).mpr fun ⟨r, hr⟩ ↦ hnsq1 r hr⟩,
    ⟨2, (legendreSym.eq_zero_iff 5 (2 ^ 2 - 4)).mpr hzero2⟩⟩

end Papers.arxiv_2309_04186
