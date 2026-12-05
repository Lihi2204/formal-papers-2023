module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, "An esoteric identity with many
parameters and other elliptic extensions of elementary identities", arXiv:2310.20219 (v1),
https://arxiv.org/abs/2310.20219. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.Basic
public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Special Elliptic and Multibasic Indefinite Summations

Formalization in Lean 4 under standard Lean axioms of Section 3 of Bhatnagar,
Kumari, and Schlosser, *An esoteric identity with many parameters and other elliptic extensions of
elementary identities* (`arXiv:2310.20219v1`).

Using Weierstrass's three-term theta addition formula (`weierstrass_theta_addition_five`) and the
inversion laws for theta-shifted factorials (`thetaPochhammer_div_inv`), this module proves:

1. **Gasper--Schlosser multibasic indefinite elliptic summation**
   (`multibasic_indefinite_elliptic_sum`): the $t = q$ case of the four-base indefinite elliptic
   summation over $\mathbb{C}$ for $\lVert p \rVert < 1$.
2. **Frenkel--Turaev indefinite specialization** (`frenkelTuraev_indefinite_sum`): the
   $e = a q^{n+1}$ terminating very-well-poised elliptic indefinite sum.
3. **Elliptic and $q$-indefinite summations** (`elliptic_indefinite_sum`,
   `thetaPochhammer_ratio_inversion_step`, `q_indefinite_sum`,
   `elliptic_indefinite_sum_zero_nome`): the elliptic analogue of Schlosser's $q$-indefinite
   summation with nome $p^2$ and auxiliary balancing parameter $c$, plus its nome-$0$ reduction.
4. **Elliptic Warnaar $q$-cubes sum** (`elliptic_warnaar_cubes`, `warnaar_q_cubes`,
   `elliptic_warnaar_cubes_zero_nome`): the $a = b = q^2$ specialization and its nome-$0$
   reduction to Warnaar's $q$-cubes formula.
5. **Sum of the first $n$ odd $q$-integers and its cubic basic hypergeometric extension**
   (`q_sum_odd_numbers`, `q_sum_odd_numbers_qNumber`, `cubic_q_sum_odd_numbers`,
   `cubic_q_sum_odd_numbers_zero_left`): the $q$-odd-sum formula and its cubic
   $(a q; q^3)_k / (a q^5; q^3)_k$ extension, together with the $a = 0$ collapse.
6. **Non-vacuity witnesses** (`multibasic_indefinite_elliptic_sum_witness`,
   `elliptic_indefinite_sum_witness`, `elliptic_warnaar_cubes_witness`): joint intended-domain
   witnesses at $p = 1/10$ verifying all nonvanishing hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2310_20219.multibasic_indefinite_elliptic_sum`,
  `Papers.arxiv_2310_20219.frenkelTuraev_indefinite_sum`,
  `Papers.arxiv_2310_20219.thetaPochhammer_ratio_inversion_step`
* `Papers.arxiv_2310_20219.q_indefinite_sum`,
  `Papers.arxiv_2310_20219.elliptic_indefinite_sum`,
  `Papers.arxiv_2310_20219.elliptic_indefinite_sum_zero_nome`
* `Papers.arxiv_2310_20219.elliptic_warnaar_cubes`,
  `Papers.arxiv_2310_20219.warnaar_q_cubes`,
  `Papers.arxiv_2310_20219.elliptic_warnaar_cubes_zero_nome`
* `Papers.arxiv_2310_20219.q_sum_odd_numbers`,
  `Papers.arxiv_2310_20219.q_sum_odd_numbers_qNumber`,
  `Papers.arxiv_2310_20219.cubic_q_sum_odd_numbers`,
  `Papers.arxiv_2310_20219.cubic_q_sum_odd_numbers_zero_left`
* `Papers.arxiv_2310_20219.multibasic_indefinite_elliptic_sum_witness`,
  `Papers.arxiv_2310_20219.elliptic_indefinite_sum_witness`,
  `Papers.arxiv_2310_20219.elliptic_warnaar_cubes_witness`

## Source correspondence

* `main.tex`:
  - Eq. `\label{indef-sum-1}`: `q_indefinite_sum`.
  - Eq. `\label{E-indef-sum-1}` and proof: `elliptic_indefinite_sum`,
    `elliptic_indefinite_sum_zero_nome`, `frenkelTuraev_indefinite_sum`,
    `thetaPochhammer_ratio_inversion_step`.
  - Elliptic extension of Warnaar's $q$-cubes formula `\label{warnaar-cubes}`:
    `elliptic_warnaar_cubes`, `warnaar_q_cubes`, `elliptic_warnaar_cubes_zero_nome`.
  - Remark 1 (`\label{qodds}` and cubic extension): `q_sum_odd_numbers`,
    `q_sum_odd_numbers_qNumber`, `cubic_q_sum_odd_numbers`, `cubic_q_sum_odd_numbers_zero_left`.
  - Remark 2, Eq. `\label{m00}` (Gasper--Schlosser multibasic identity):
    `multibasic_indefinite_elliptic_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_20219

open PaperLib.EllipticHypergeometric

/-! ### Four-term Weierstrass telescoping step -/

section MultibasicAndFrenkelTuraev

private theorem four_term_weierstrass {p A B C D : ℂ} (hp : ‖p‖ < 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
    TauCeti.qTheta p A * TauCeti.qTheta p B * TauCeti.qTheta p C *
        TauCeti.qTheta p (A * D ^ 2 / (B * C)) -
      TauCeti.qTheta p D * TauCeti.qTheta p (A * D / B) * TauCeti.qTheta p (A * D / C) *
        TauCeti.qTheta p (B * C / D) =
      D * TauCeti.qTheta p (A * D) * TauCeti.qTheta p (B / D) * TauCeti.qTheta p (C / D) *
        TauCeti.qTheta p (A * D / (B * C)) := by
  have hBC : B * C ≠ 0 := mul_ne_zero hB hC
  have hW := weierstrass_theta_addition_five hp (inv_ne_zero hBC)
    (mul_ne_zero hA hD) hD hBC hC
  have h1 : (B * C)⁻¹ * (A * D) * D = A * D ^ 2 / (B * C) := by field_simp
  have h2 : A * D / D = A := mul_div_cancel_right₀ A hD
  have h3 : (B * C)⁻¹ * (B * C) * C = C := by field_simp
  have h4 : B * C / C = B := mul_div_cancel_right₀ B hC
  have h5 : (B * C)⁻¹ * (A * D) * C = A * D / B := by field_simp
  have h6 : (B * C)⁻¹ * D * (B * C) = D := by field_simp
  have h7 : (B * C)⁻¹ * D * C = (B / D)⁻¹ := by field_simp
  have h8 : D / C = (C / D)⁻¹ := by field_simp
  have h9 : (B * C)⁻¹ * (A * D) * (B * C) = A * D := by field_simp
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9,
    theta_inv p (div_ne_zero hB hD), theta_inv p (div_ne_zero hC hD)] at hW
  have hW' :
      TauCeti.qTheta p A * TauCeti.qTheta p B * TauCeti.qTheta p C *
          TauCeti.qTheta p (A * D ^ 2 / (B * C)) -
        TauCeti.qTheta p D * TauCeti.qTheta p (A * D / B) * TauCeti.qTheta p (A * D / C) *
          TauCeti.qTheta p (B * C / D) =
        (B * C / D) * ((-(B / D)⁻¹ * TauCeti.qTheta p (B / D)) *
          (-(C / D)⁻¹ * TauCeti.qTheta p (C / D)) *
          TauCeti.qTheta p (A * D) * TauCeti.qTheta p (A * D / (B * C))) := by
    linear_combination hW
  rw [hW']
  field_simp [hB, hC, hD]

/-- **Gasper--Schlosser multibasic indefinite elliptic summation** (the $t = q$ specialization):
for $\lVert p \rVert < 1$, nonzero $a, b, c, d, q, r, s \in \mathbb{C}$, $n \in \mathbb{N}$, and
nonvanishing denominator factors, the four-base elliptic indefinite sum evaluates in closed form
as a difference of balanced theta products. -/
theorem multibasic_indefinite_elliptic_sum
    {p a b c d q r s : ℂ} (hp : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (n : ℕ)
    (had : TauCeti.qTheta p (a * d) ≠ 0)
    (hbd : TauCeti.qTheta p (b / d) ≠ 0)
    (hcd : TauCeti.qTheta p (c / d) ≠ 0)
    (hadbc : TauCeti.qTheta p (a * d / (b * c)) ≠ 0)
    (hdq : thetaPochhammer (d * q) q p n ≠ 0)
    (hadr : thetaPochhammer (a * d * r / c) r p n ≠ 0)
    (hads : thetaPochhammer (a * d * s / b) s p n ≠ 0)
    (hbcrs : thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qTheta p (a * d * (r * s) ^ k) *
          TauCeti.qTheta p (b * r ^ k / (d * q ^ k)) *
          TauCeti.qTheta p (c * s ^ k / (d * q ^ k))) /
        (TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) * TauCeti.qTheta p (c / d)) *
        ((thetaPochhammer (a * d ^ 2 / (b * c)) q p k *
            thetaPochhammer b r p k * thetaPochhammer c s p k *
            thetaPochhammer a (r * s / q) p k) /
          (thetaPochhammer (d * q) q p k *
            thetaPochhammer (a * d * r / c) r p k *
            thetaPochhammer (a * d * s / b) s p k *
            thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p k)) * q ^ k =
      (TauCeti.qTheta p a * TauCeti.qTheta p b * TauCeti.qTheta p c *
          TauCeti.qTheta p (a * d ^ 2 / (b * c))) /
        (d * TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) *
          TauCeti.qTheta p (c / d) * TauCeti.qTheta p (a * d / (b * c))) *
        ((thetaPochhammer (a * d ^ 2 * q / (b * c)) q p n *
            thetaPochhammer (b * r) r p n * thetaPochhammer (c * s) s p n *
            thetaPochhammer (a * r * s / q) (r * s / q) p n) /
          (thetaPochhammer (d * q) q p n *
            thetaPochhammer (a * d * r / c) r p n *
            thetaPochhammer (a * d * s / b) s p n *
            thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p n)) -
      (TauCeti.qTheta p d * TauCeti.qTheta p (a * d / b) *
          TauCeti.qTheta p (a * d / c) * TauCeti.qTheta p (b * c / d)) /
        (d * TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) *
          TauCeti.qTheta p (c / d) * TauCeti.qTheta p (a * d / (b * c))) := by
  let C0 : ℂ := TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) * TauCeti.qTheta p (c / d)
  let C1 : ℂ := d * C0 * TauCeti.qTheta p (a * d / (b * c))
  have hC0 : C0 ≠ 0 := mul_ne_zero (mul_ne_zero had hbd) hcd
  have hC1 : C1 ≠ 0 := mul_ne_zero (mul_ne_zero hd hC0) hadbc
  let num : ℕ → ℂ := fun k ↦
    thetaPochhammer (a * d ^ 2 / (b * c)) q p k *
      thetaPochhammer b r p k * thetaPochhammer c s p k *
      thetaPochhammer a (r * s / q) p k
  let num' : ℕ → ℂ := fun k ↦
    thetaPochhammer (a * d ^ 2 * q / (b * c)) q p k *
      thetaPochhammer (b * r) r p k * thetaPochhammer (c * s) s p k *
      thetaPochhammer (a * r * s / q) (r * s / q) p k
  let den : ℕ → ℂ := fun k ↦
    thetaPochhammer (d * q) q p k *
      thetaPochhammer (a * d * r / c) r p k *
      thetaPochhammer (a * d * s / b) s p k *
      thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p k
  let N0 : ℂ :=
    TauCeti.qTheta p a * TauCeti.qTheta p b * TauCeti.qTheta p c *
      TauCeti.qTheta p (a * d ^ 2 / (b * c))
  let M0 : ℂ :=
    TauCeti.qTheta p d * TauCeti.qTheta p (a * d / b) *
      TauCeti.qTheta p (a * d / c) * TauCeti.qTheta p (b * c / d)
  have hnum_succ : ∀ k, N0 * num' k = num (k + 1) := fun k ↦ by
    simp only [N0, num', num, thetaPochhammer_succ_left]
    rw [show a * d ^ 2 / (b * c) * q = a * d ^ 2 * q / (b * c) by ring,
      show a * (r * s / q) = a * r * s / q by ring]
    ring
  induction n with
  | zero =>
    have hW0 := four_term_weierstrass hp ha hb hc hd
    rw [zero_add, Finset.sum_range_one]
    simp only [pow_zero, mul_one, div_one, thetaPochhammer_zero]
    rw [div_self hC0]
    calc
      (1 : ℂ) = C1 / C1 := (div_self hC1).symm
      _ = (N0 - M0) / C1 := by
        congr 1
        linear_combination -hW0
      _ = _ := by
        simp only [N0, M0, C1, C0]
        ring
  | succ m ih =>
    have hdq_m : thetaPochhammer (d * q) q p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hdq
      exact left_ne_zero_of_mul hdq
    have hadr_m : thetaPochhammer (a * d * r / c) r p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hadr
      exact left_ne_zero_of_mul hadr
    have hads_m : thetaPochhammer (a * d * s / b) s p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hads
      exact left_ne_zero_of_mul hads
    have hbcrs_m : thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hbcrs
      exact left_ne_zero_of_mul hbcrs
    have him := ih hdq_m hadr_m hads_m hbcrs_m
    have hden_m : den m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hdq_m hadr_m) hads_m) hbcrs_m
    have hden_m1 : den (m + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hdq hadr) hads) hbcrs
    let A : ℂ := a * (r * s / q) ^ (m + 1)
    let B : ℂ := b * r ^ (m + 1)
    let C : ℂ := c * s ^ (m + 1)
    let D : ℂ := d * q ^ (m + 1)
    have hA : A ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (div_ne_zero (mul_ne_zero hr hs) hq))
    have hB : B ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hr)
    have hC : C ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hs)
    have hD : D ≠ 0 := mul_ne_zero hd (pow_ne_zero _ hq)
    have hWm := four_term_weierstrass hp hA hB hC hD
    have hAD2BC : A * D ^ 2 / (B * C) = a * d ^ 2 / (b * c) * q ^ (m + 1) := by
      simp only [A, B, C, D]; rw [div_pow, mul_pow]; field_simp
    have hADB : A * D / B = a * d * s / b * s ^ m := by
      simp only [A, B, D]; rw [div_pow, mul_pow, pow_succ' s m]; field_simp
    have hADC : A * D / C = a * d * r / c * r ^ m := by
      simp only [A, C, D]; rw [div_pow, mul_pow, pow_succ' r m]; field_simp
    have hBCD : B * C / D = b * c * r * s / (d * q) * (r * s / q) ^ m := by
      simp only [B, C, D]
      rw [div_pow, mul_pow, pow_succ' r m, pow_succ' s m, pow_succ' q m]
      field_simp
    have hAD : A * D = a * d * (r * s) ^ (m + 1) := by
      simp only [A, D]; rw [div_pow, mul_pow]; field_simp
    have hBD : B / D = b * r ^ (m + 1) / (d * q ^ (m + 1)) := by simp only [B, D]
    have hCD : C / D = c * s ^ (m + 1) / (d * q ^ (m + 1)) := by simp only [C, D]
    have hADBC : A * D / (B * C) = a * d / (b * c) := by
      simp only [A, B, C, D]; rw [div_pow, mul_pow]; field_simp
    let F1 : ℂ :=
      TauCeti.qTheta p A * TauCeti.qTheta p B * TauCeti.qTheta p C *
        TauCeti.qTheta p (A * D ^ 2 / (B * C))
    let F2 : ℂ :=
      TauCeti.qTheta p D * TauCeti.qTheta p (A * D / B) *
        TauCeti.qTheta p (A * D / C) * TauCeti.qTheta p (B * C / D)
    let F3 : ℂ :=
      D * TauCeti.qTheta p (A * D) * TauCeti.qTheta p (B / D) *
        TauCeti.qTheta p (C / D) * TauCeti.qTheta p (A * D / (B * C))
    have hWm' : F1 - F2 = F3 := hWm
    have hnum_step : num (m + 2) = num (m + 1) * F1 := by
      simp only [num, F1, thetaPochhammer_succ, hAD2BC]
      simp only [A, B, C]
      ring
    have hden_step : den (m + 1) = den m * F2 := by
      simp only [den, F2, thetaPochhammer_succ, show d * q * q ^ m = D by simp only [D]; ring,
        hADC, hADB, hBCD]
      ring
    rw [Finset.sum_range_succ, him]
    have hterm_eq :
        (TauCeti.qTheta p (a * d * (r * s) ^ (m + 1)) *
            TauCeti.qTheta p (b * r ^ (m + 1) / (d * q ^ (m + 1))) *
            TauCeti.qTheta p (c * s ^ (m + 1) / (d * q ^ (m + 1)))) /
          (TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) * TauCeti.qTheta p (c / d)) *
          ((thetaPochhammer (a * d ^ 2 / (b * c)) q p (m + 1) *
              thetaPochhammer b r p (m + 1) * thetaPochhammer c s p (m + 1) *
              thetaPochhammer a (r * s / q) p (m + 1)) /
            (thetaPochhammer (d * q) q p (m + 1) *
              thetaPochhammer (a * d * r / c) r p (m + 1) *
              thetaPochhammer (a * d * s / b) s p (m + 1) *
              thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p (m + 1))) *
          q ^ (m + 1) =
        N0 / C1 * (num' (m + 1) / den (m + 1)) - N0 / C1 * (num' m / den m) := by
      have hlhs :
          (TauCeti.qTheta p (a * d * (r * s) ^ (m + 1)) *
              TauCeti.qTheta p (b * r ^ (m + 1) / (d * q ^ (m + 1))) *
              TauCeti.qTheta p (c * s ^ (m + 1) / (d * q ^ (m + 1)))) /
            (TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) * TauCeti.qTheta p (c / d)) *
            ((thetaPochhammer (a * d ^ 2 / (b * c)) q p (m + 1) *
                thetaPochhammer b r p (m + 1) * thetaPochhammer c s p (m + 1) *
                thetaPochhammer a (r * s / q) p (m + 1)) /
              (thetaPochhammer (d * q) q p (m + 1) *
                thetaPochhammer (a * d * r / c) r p (m + 1) *
                thetaPochhammer (a * d * s / b) s p (m + 1) *
                thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p (m + 1))) *
            q ^ (m + 1) =
          (num (m + 1) / den (m + 1)) * F3 / C1 := by
        let P_th : ℂ :=
          TauCeti.qTheta p (A * D) * TauCeti.qTheta p (B / D) * TauCeti.qTheta p (C / D)
        let T : ℂ := TauCeti.qTheta p (a * d / (b * c))
        have hT : T ≠ 0 := hadbc
        have hF3 : F3 = D * P_th * T := by simp only [F3, P_th, T, hADBC]; ring
        rw [← hAD, ← hBD, ← hCD]
        change P_th / C0 * (num (m + 1) / den (m + 1)) * q ^ (m + 1) =
          (num (m + 1) / den (m + 1)) * F3 / C1
        rw [hF3, show C1 = d * C0 * T from rfl, show D = d * q ^ (m + 1) from rfl]
        field_simp [hC0, hT, hd, hden_m1]
      have hden_fac : F2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hden_step
        exact hden_m1 hden_step
      rw [hlhs, ← hWm']
      calc
        num (m + 1) / den (m + 1) * (F1 - F2) / C1
          = (num (m + 1) * F1 / (den m * F2) - num (m + 1) * F2 / (den m * F2)) / C1 := by
              rw [hden_step]
              ring
        _ = (num (m + 2) / den (m + 1) - num (m + 1) / den m) / C1 := by
              rw [hnum_step, hden_step]
              field_simp [hden_m, hden_fac, hC1]
        _ = N0 / C1 * (num' (m + 1) / den (m + 1)) - N0 / C1 * (num' m / den m) := by
              rw [← hnum_succ (m + 1), ← hnum_succ m]
              ring
    rw [hterm_eq]
    simpa only [N0, M0, C1, C0, num', den, mul_assoc] using
      (by ring :
        (N0 / C1 * (num' m / den m) - M0 / C1) +
            (N0 / C1 * (num' (m + 1) / den (m + 1)) - N0 / C1 * (num' m / den m)) =
          N0 / C1 * (num' (m + 1) / den (m + 1)) - M0 / C1)

/-- **Frenkel--Turaev terminating indefinite elliptic summation** (the $e = a q^{n+1}$
specialization): for $\lVert p \rVert < 1$, nonzero $a, b, c, q \in \mathbb{C}$, $n \in \mathbb{N}$,
and nonvanishing denominators, the balanced elliptic sum evaluates to a single ratio of
theta-shifted factorials. -/
theorem frenkelTuraev_indefinite_sum
    {p a b c q : ℂ} (hp : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hta : TauCeti.qTheta p a ≠ 0)
    (hqn : thetaPochhammer q q p n ≠ 0)
    (habn : thetaPochhammer (a * q / b) q p n ≠ 0)
    (hacn : thetaPochhammer (a * q / c) q p n ≠ 0)
    (hbcn : thetaPochhammer (b * c * q) q p n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qTheta p (a * q ^ (2 * k)) / TauCeti.qTheta p a) *
        ((thetaPochhammer a q p k * thetaPochhammer b q p k *
            thetaPochhammer c q p k * thetaPochhammer (a / (b * c)) q p k) /
          (thetaPochhammer q q p k * thetaPochhammer (a * q / b) q p k *
            thetaPochhammer (a * q / c) q p k * thetaPochhammer (b * c * q) q p k)) * q ^ k =
      (thetaPochhammer (a * q) q p n * thetaPochhammer (b * q) q p n *
          thetaPochhammer (c * q) q p n * thetaPochhammer (a * q / (b * c)) q p n) /
        (thetaPochhammer q q p n * thetaPochhammer (a * q / b) q p n *
          thetaPochhammer (a * q / c) q p n * thetaPochhammer (b * c * q) q p n) := by
  let P : ℕ → ℂ := fun k ↦
    thetaPochhammer a q p k * thetaPochhammer b q p k *
      thetaPochhammer c q p k * thetaPochhammer (a / (b * c)) q p k
  let P' : ℕ → ℂ := fun k ↦
    thetaPochhammer (a * q) q p k * thetaPochhammer (b * q) q p k *
      thetaPochhammer (c * q) q p k * thetaPochhammer (a * q / (b * c)) q p k
  let Q : ℕ → ℂ := fun k ↦
    thetaPochhammer q q p k * thetaPochhammer (a * q / b) q p k *
      thetaPochhammer (a * q / c) q p k * thetaPochhammer (b * c * q) q p k
  have hP_succ : ∀ k,
      P (k + 1) =
        (TauCeti.qTheta p a * TauCeti.qTheta p b * TauCeti.qTheta p c *
          TauCeti.qTheta p (a / (b * c))) * P' k := fun k ↦ by
    simp only [P, P', thetaPochhammer_succ_left]
    rw [show a / (b * c) * q = a * q / (b * c) by ring]
    ring
  induction n with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    simp only [pow_zero, mul_zero, mul_one, thetaPochhammer_zero, div_one]
    exact div_self hta
  | succ m ih =>
    have hqm : thetaPochhammer q q p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hqn
      exact left_ne_zero_of_mul hqn
    have habm : thetaPochhammer (a * q / b) q p m ≠ 0 := by
      rw [thetaPochhammer_succ] at habn
      exact left_ne_zero_of_mul habn
    have hacm : thetaPochhammer (a * q / c) q p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hacn
      exact left_ne_zero_of_mul hacn
    have hbcm : thetaPochhammer (b * c * q) q p m ≠ 0 := by
      rw [thetaPochhammer_succ] at hbcn
      exact left_ne_zero_of_mul hbcn
    have him := ih hqm habm hacm hbcm
    have hQm : Q m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqm habm) hacm) hbcm
    have hQm1 : Q (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqn habn) hacn) hbcn
    let A : ℂ := a * q ^ (m + 1)
    let B : ℂ := b * q ^ (m + 1)
    let C : ℂ := c * q ^ (m + 1)
    let D : ℂ := q ^ (m + 1)
    have hW := four_term_weierstrass hp
      (mul_ne_zero ha (pow_ne_zero (m + 1) hq)) (mul_ne_zero hb (pow_ne_zero (m + 1) hq))
      (mul_ne_zero hc (pow_ne_zero (m + 1) hq)) (pow_ne_zero (m + 1) hq)
    have hAD2BC : A * D ^ 2 / (B * C) = a * q / (b * c) * q ^ m := by
      simp only [A, B, C, D]; rw [pow_succ']; field_simp
    have hADB : A * D / B = a * q / b * q ^ m := by
      simp only [A, B, D]; rw [pow_succ']; field_simp
    have hADC : A * D / C = a * q / c * q ^ m := by
      simp only [A, C, D]; rw [pow_succ']; field_simp
    have hBCD : B * C / D = b * c * q * q ^ m := by
      simp only [B, C, D]; rw [pow_succ']; field_simp
    have hAD : A * D = a * q ^ (2 * (m + 1)) := by simp only [A, D]; ring
    have hBD : B / D = b := mul_div_cancel_right₀ b (pow_ne_zero (m + 1) hq)
    have hCD : C / D = c := mul_div_cancel_right₀ c (pow_ne_zero (m + 1) hq)
    have hADBC : A * D / (B * C) = a / (b * c) := by simp only [A, B, C, D]; field_simp
    let F1 : ℂ :=
      TauCeti.qTheta p A * TauCeti.qTheta p B * TauCeti.qTheta p C *
        TauCeti.qTheta p (A * D ^ 2 / (B * C))
    let F2 : ℂ :=
      TauCeti.qTheta p D * TauCeti.qTheta p (A * D / B) *
        TauCeti.qTheta p (A * D / C) * TauCeti.qTheta p (B * C / D)
    let F3 : ℂ :=
      D * TauCeti.qTheta p (A * D) * TauCeti.qTheta p (B / D) *
        TauCeti.qTheta p (C / D) * TauCeti.qTheta p (A * D / (B * C))
    have hW' : F1 - F2 = F3 := hW
    have hP'_step : P' (m + 1) = P' m * F1 := by
      simp only [P', F1, thetaPochhammer_succ, hAD2BC]
      rw [show a * q * q ^ m = A by simp only [A]; ring,
        show b * q * q ^ m = B by simp only [B]; ring,
        show c * q * q ^ m = C by simp only [C]; ring]
      ring
    have hQ_step : Q (m + 1) = Q m * F2 := by
      simp only [Q, F2, thetaPochhammer_succ, hADB, hADC, hBCD]
      rw [show q * q ^ m = D by simp only [D]; rw [pow_succ']]
      ring
    rw [Finset.sum_range_succ, him]
    change P' m / Q m +
        (TauCeti.qTheta p (a * q ^ (2 * (m + 1))) / TauCeti.qTheta p a) *
          (P (m + 1) / Q (m + 1)) * q ^ (m + 1) =
      P' (m + 1) / Q (m + 1)
    rw [hP_succ m, ← hADBC, ← hAD, ← hBD, ← hCD]
    have hstep_num :
        (TauCeti.qTheta p (A * D) / TauCeti.qTheta p a) *
            ((TauCeti.qTheta p a * TauCeti.qTheta p (B / D) * TauCeti.qTheta p (C / D) *
                TauCeti.qTheta p (A * D / (B * C)) * P' m) / Q (m + 1)) * D =
          P' m * F3 / Q (m + 1) := by
      simp only [F3]
      field_simp [hta, hQm1]
    have hQ_fac : F2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ_step
      exact hQm1 hQ_step
    rw [show q ^ (m + 1) = D from rfl, hstep_num, hP'_step, hQ_step]
    field_simp [hQm, hQ_fac]
    linear_combination -P' m * hW'

end MultibasicAndFrenkelTuraev

/-! ### Elliptic and $q$-indefinite summations -/

section EllipticAndQIndefiniteSums

/-- Quotient inversion identity for theta-shifted factorials appearing in the derivation of the
elliptic indefinite sum: for nonzero $a, b, c, p, q \in \mathbb{C}$ and $k \in \mathbb{N}$,
$(a / (b c p); q, p^2)_k / (a q / (c p); q, p^2)_k =
(b^k q^k)^{-1} (b c p / a; q^{-1}, p^2)_k / (c p / (a q); q^{-1}, p^2)_k$. -/
theorem thetaPochhammer_ratio_inversion_step
    {p a b c q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hp0 : p ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    thetaPochhammer (a / (b * c * p)) q (p ^ 2) k /
        thetaPochhammer (a * q / (c * p)) q (p ^ 2) k =
      (b ^ k * q ^ k)⁻¹ *
        (thetaPochhammer (b * c * p / a) q⁻¹ (p ^ 2) k /
          thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) k) := by
  have h1 : a / (b * c * p) ≠ 0 := div_ne_zero ha (mul_ne_zero (mul_ne_zero hb hc) hp0)
  have h2 : a * q / (c * p) ≠ 0 := div_ne_zero (mul_ne_zero ha hq) (mul_ne_zero hc hp0)
  rw [thetaPochhammer_div_inv (p ^ 2) h1 h2 hq k]
  have hbase : (a / (b * c * p)) / (a * q / (c * p)) = (b * q)⁻¹ := by field_simp
  have hinv1 : (a / (b * c * p))⁻¹ = b * c * p / a := by field_simp
  have hinv2 : (a * q / (c * p))⁻¹ = c * p / (a * q) := by field_simp
  rw [hbase, hinv1, hinv2, inv_pow, mul_pow]

/-- **Schlosser's $q$-indefinite summation formula** over an arbitrary field $K$: for
$a, b, q \in K$ and $n \in \mathbb{N}$ with $1 - a \ne 0$, $b \ne 0$, $(q; q)_n \ne 0$, and
$(a q / b; q)_n \ne 0$,
$\sum_{k=0}^n \frac{1 - a q^{2k}}{1 - a} \frac{(a, b; q)_k}{(q, a q / b; q)_k} b^{n - k} =
\frac{(a q, b q; q)_n}{(q, a q / b; q)_n}$. -/
theorem q_indefinite_sum {K : Type*} [Field K] {a b q : K}
    (ha1 : 1 - a ≠ 0) (hb : b ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (haqn : TauCeti.qPochhammer (a * q / b) q n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        ((1 - a * q ^ (2 * k)) / (1 - a)) *
        ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k)) *
        b ^ (n - k) =
      (TauCeti.qPochhammer (a * q) q n * TauCeti.qPochhammer (b * q) q n) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * q / b) q n) := by
  induction n with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    simp only [pow_zero, mul_zero, mul_one, TauCeti.qPochhammer_zero, div_one, Nat.sub_self]
    exact div_self ha1
  | succ m ih =>
    have hqm : TauCeti.qPochhammer q q m ≠ 0 := by
      rw [TauCeti.qPochhammer_succ] at hqn
      exact left_ne_zero_of_mul hqn
    have haqm : TauCeti.qPochhammer (a * q / b) q m ≠ 0 := by
      rw [TauCeti.qPochhammer_succ] at haqn
      exact left_ne_zero_of_mul haqn
    have him := ih hqm haqm
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ k ∈ Finset.range (m + 1),
            ((1 - a * q ^ (2 * k)) / (1 - a)) *
            ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k)) *
            b ^ (m + 1 - k) =
          b *
            ∑ k ∈ Finset.range (m + 1),
              ((1 - a * q ^ (2 * k)) / (1 - a)) *
              ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k)) *
              b ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.succ_sub hkm, pow_succ']
      ring
    rw [hshift, him, Nat.sub_self, pow_zero, mul_one]
    rw [TauCeti.qPochhammer_succ_left a q m, TauCeti.qPochhammer_succ_left b q m,
      TauCeti.qPochhammer_succ (a * q) q m, TauCeti.qPochhammer_succ (b * q) q m]
    have hq_succ : TauCeti.qPochhammer q q (m + 1) =
        TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, pow_succ']
    have haq_succ : TauCeti.qPochhammer (a * q / b) q (m + 1) =
        TauCeti.qPochhammer (a * q / b) q m * (1 - a * q / b * q ^ m) :=
      TauCeti.qPochhammer_succ (a * q / b) q m
    rw [hq_succ, haq_succ]
    have hq1 : 1 - q ^ (m + 1) ≠ 0 := by
      rw [hq_succ] at hqn
      exact right_ne_zero_of_mul hqn
    have hq2 : 1 - a * q / b * q ^ m ≠ 0 := by
      rw [haq_succ] at haqn
      exact right_ne_zero_of_mul haqn
    have hq2' : b - a * q * q ^ m ≠ 0 := by
      intro h0
      apply hq2
      have hdiv : a * q / b * q ^ m = 1 := by
        field_simp [hb]
        linear_combination -h0
      rw [hdiv, sub_self]
    have hpow2 : q ^ (2 * (m + 1)) = (q * q ^ m) ^ 2 := by
      rw [mul_comm 2 (m + 1), pow_mul, pow_succ', mul_pow]
      ring
    rw [pow_succ'] at hq1
    rw [hpow2, pow_succ' q m,
      show 1 - a * q / b * q ^ m = (b - a * q * q ^ m) / b by field_simp [hb]]
    field_simp [ha1, hb, hqm, haqm, hq1, hq2']
    ring

/-- At nome $p = 0$, both sides of the elliptic indefinite summation identity collapse
unconditionally to the corresponding sides of Schlosser's $q$-indefinite summation formula. -/
theorem elliptic_indefinite_sum_zero_nome (a b c q : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (TauCeti.qTheta (0 ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (0 ^ 2) a) *
        ((thetaPochhammer a q (0 ^ 2) k * thetaPochhammer b q (0 ^ 2) k *
            thetaPochhammer (c * 0) q (0 ^ 2) k) /
          (thetaPochhammer q q (0 ^ 2) k * thetaPochhammer (a * q / b) q (0 ^ 2) k *
            thetaPochhammer (b * c * 0 * q) q (0 ^ 2) k)) *
        (thetaPochhammer (b * c * 0 / a) q⁻¹ (0 ^ 2) k /
          thetaPochhammer (c * 0 / (a * q)) q⁻¹ (0 ^ 2) k) *
        b ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        ((1 - a * q ^ (2 * k)) / (1 - a)) *
        ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k)) *
        b ^ (n - k)) ∧
    (((thetaPochhammer (a * q) q (0 ^ 2) n * thetaPochhammer (b * q) q (0 ^ 2) n *
          thetaPochhammer (c * 0 * q) q (0 ^ 2) n) /
        (thetaPochhammer q q (0 ^ 2) n * thetaPochhammer (a * q / b) q (0 ^ 2) n *
          thetaPochhammer (b * c * 0 * q) q (0 ^ 2) n)) *
      (thetaPochhammer (b * c * 0 / (a * q)) q⁻¹ (0 ^ 2) n /
        thetaPochhammer (c * 0 / (a * q)) q⁻¹ (0 ^ 2) n) =
      (TauCeti.qPochhammer (a * q) q n * TauCeti.qPochhammer (b * q) q n) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * q / b) q n)) := by
  simp

/-- **Elliptic indefinite summation formula**: for $\lVert p \rVert < 1$, $a, b, q \ne 0$,
$p \ne 0 \implies c \ne 0$, $n \in \mathbb{N}$, and nonvanishing denominator factors, the balanced
nome-$p^2$ elliptic sum evaluates in closed form, reducing to `q_indefinite_sum` at $p = 0$. -/
theorem elliptic_indefinite_sum
    {p a b c q : ℂ} (hp : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : p ≠ 0 → c ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hta : TauCeti.qTheta (p ^ 2) a ≠ 0)
    (hqn : thetaPochhammer q q (p ^ 2) n ≠ 0)
    (habn : thetaPochhammer (a * q / b) q (p ^ 2) n ≠ 0)
    (hbcn : thetaPochhammer (b * c * p * q) q (p ^ 2) n ≠ 0)
    (hcpn : thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qTheta (p ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) a) *
        ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
            thetaPochhammer (c * p) q (p ^ 2) k) /
          (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
            thetaPochhammer (b * c * p * q) q (p ^ 2) k)) *
        (thetaPochhammer (b * c * p / a) q⁻¹ (p ^ 2) k /
          thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) k) *
        b ^ (n - k) =
      ((thetaPochhammer (a * q) q (p ^ 2) n * thetaPochhammer (b * q) q (p ^ 2) n *
          thetaPochhammer (c * p * q) q (p ^ 2) n) /
        (thetaPochhammer q q (p ^ 2) n * thetaPochhammer (a * q / b) q (p ^ 2) n *
          thetaPochhammer (b * c * p * q) q (p ^ 2) n)) *
      (thetaPochhammer (b * c * p / (a * q)) q⁻¹ (p ^ 2) n /
        thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n) := by
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨hlhs, hrhs⟩ := elliptic_indefinite_sum_zero_nome a b c q n
    rw [hlhs, hrhs]
    simp only [sq, mul_zero, theta_zero_left, thetaPochhammer_zero_nome] at hta hqn habn
    exact q_indefinite_sum hta hb n hqn habn
  · have hc0 : c ≠ 0 := hc hp0
    have hcp : c * p ≠ 0 := mul_ne_zero hc0 hp0
    have hp2 : ‖p ^ 2‖ < 1 := by
      rw [norm_pow, sq]
      nlinarith [norm_nonneg p]
    have haqcp : thetaPochhammer (a * q / (c * p)) q (p ^ 2) n ≠ 0 := by
      have hinv := thetaPochhammer_inv (p ^ 2) (div_ne_zero (mul_ne_zero ha hq) hcp) hq n
      rw [show (a * q / (c * p))⁻¹ = c * p / (a * q) by field_simp] at hinv
      rw [hinv]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha hq) hcp)))
          (pow_ne_zero _ hq)) hcpn
    have hbcn' : thetaPochhammer (b * (c * p) * q) q (p ^ 2) n ≠ 0 := by
      rwa [show b * (c * p) * q = b * c * p * q by ring]
    have hft := frenkelTuraev_indefinite_sum hp2 ha hb hcp hq n hta hqn habn haqcp hbcn'
    have hmul := congrArg (· * b ^ n) hft
    rw [Finset.sum_mul] at hmul
    have hlhs :
        ∑ k ∈ Finset.range (n + 1),
            (TauCeti.qTheta (p ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) a) *
            ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
                thetaPochhammer (c * p) q (p ^ 2) k *
                thetaPochhammer (a / (b * (c * p))) q (p ^ 2) k) /
              (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
                thetaPochhammer (a * q / (c * p)) q (p ^ 2) k *
                thetaPochhammer (b * (c * p) * q) q (p ^ 2) k)) * q ^ k * b ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.qTheta (p ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) a) *
            ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
                thetaPochhammer (c * p) q (p ^ 2) k) /
              (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
                thetaPochhammer (b * c * p * q) q (p ^ 2) k)) *
            (thetaPochhammer (b * c * p / a) q⁻¹ (p ^ 2) k /
              thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) k) *
            b ^ (n - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hstep := thetaPochhammer_ratio_inversion_step ha hb hc0 hp0 hq k
      have hsplit :
          (thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
              thetaPochhammer (c * p) q (p ^ 2) k *
              thetaPochhammer (a / (b * (c * p))) q (p ^ 2) k) /
            (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
              thetaPochhammer (a * q / (c * p)) q (p ^ 2) k *
              thetaPochhammer (b * (c * p) * q) q (p ^ 2) k) =
          ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
              thetaPochhammer (c * p) q (p ^ 2) k) /
            (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
              thetaPochhammer (b * c * p * q) q (p ^ 2) k)) *
          (thetaPochhammer (a / (b * c * p)) q (p ^ 2) k /
            thetaPochhammer (a * q / (c * p)) q (p ^ 2) k) := by
        rw [show b * (c * p) = b * c * p by ring]
        ring
      rw [hsplit, hstep]
      have hpow_bq : (b ^ k * q ^ k)⁻¹ * q ^ k * b ^ n = b ^ (n - k) := by
        have hbn : b ^ n = b ^ (n - k) * b ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hbn]
        field_simp [pow_ne_zero k hb, pow_ne_zero k hq]
      linear_combination
        (TauCeti.qTheta (p ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) a) *
          ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
              thetaPochhammer (c * p) q (p ^ 2) k) /
            (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
              thetaPochhammer (b * c * p * q) q (p ^ 2) k)) *
          (thetaPochhammer (b * c * p / a) q⁻¹ (p ^ 2) k /
            thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) k) * hpow_bq
    have hrhs_div :
        thetaPochhammer (a * q / (b * (c * p))) q (p ^ 2) n /
            thetaPochhammer (a * q / (c * p)) q (p ^ 2) n * b ^ n =
          thetaPochhammer (b * c * p / (a * q)) q⁻¹ (p ^ 2) n /
            thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n := by
      have hdiv := thetaPochhammer_div_inv (p ^ 2)
        (div_ne_zero (mul_ne_zero ha hq) (mul_ne_zero hb hcp))
        (div_ne_zero (mul_ne_zero ha hq) hcp) hq n
      rw [show b * (c * p) = b * c * p by ring] at hdiv ⊢
      rw [hdiv, show (a * q / (b * c * p)) / (a * q / (c * p)) = b⁻¹ by field_simp,
        show (a * q / (b * c * p))⁻¹ = b * c * p / a / q by field_simp,
        show (a * q / (c * p))⁻¹ = c * p / (a * q) by field_simp, inv_pow]
      have hbc_eq : b * c * p / a / q = b * c * p / (a * q) := by ring
      rw [hbc_eq]
      calc
        (b ^ n)⁻¹ *
              (thetaPochhammer (b * c * p / (a * q)) q⁻¹ (p ^ 2) n /
                thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n) *
            b ^ n
          = ((b ^ n)⁻¹ * b ^ n) *
              (thetaPochhammer (b * c * p / (a * q)) q⁻¹ (p ^ 2) n /
                thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero n hb), one_mul]
    rw [hlhs] at hmul
    rw [hmul, show b * (c * p) * q = b * c * p * q by ring]
    calc
      (thetaPochhammer (a * q) q (p ^ 2) n * thetaPochhammer (b * q) q (p ^ 2) n *
            thetaPochhammer (c * p * q) q (p ^ 2) n *
            thetaPochhammer (a * q / (b * (c * p))) q (p ^ 2) n) /
          (thetaPochhammer q q (p ^ 2) n * thetaPochhammer (a * q / b) q (p ^ 2) n *
            thetaPochhammer (a * q / (c * p)) q (p ^ 2) n *
            thetaPochhammer (b * c * p * q) q (p ^ 2) n) * b ^ n
        = ((thetaPochhammer (a * q) q (p ^ 2) n * thetaPochhammer (b * q) q (p ^ 2) n *
              thetaPochhammer (c * p * q) q (p ^ 2) n) /
            (thetaPochhammer q q (p ^ 2) n * thetaPochhammer (a * q / b) q (p ^ 2) n *
              thetaPochhammer (b * c * p * q) q (p ^ 2) n)) *
          (thetaPochhammer (a * q / (b * (c * p))) q (p ^ 2) n /
            thetaPochhammer (a * q / (c * p)) q (p ^ 2) n * b ^ n) := by ring
      _ = _ := by rw [hrhs_div]

end EllipticAndQIndefiniteSums

/-! ### Elliptic extension of Warnaar's $q$-cubes sum -/

section EllipticWarnaarCubes

/-- **Elliptic extension of Warnaar's $q$-cubes formula**: for $\lVert p \rVert < 1$, $q \ne 0$,
$p \ne 0 \implies c \ne 0$, $1 \le n$, and nonvanishing denominator factors, setting $a = b = q^2$
and shifting $n \mapsto n - 1$ in `elliptic_indefinite_sum` yields a closed-form evaluation of the
elliptic cubes sum. -/
theorem elliptic_warnaar_cubes
    {p c q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (hc : p ≠ 0 → c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (htq2 : TauCeti.qTheta (p ^ 2) (q ^ 2) ≠ 0)
    (hqn : thetaPochhammer q q (p ^ 2) (n - 1) ≠ 0)
    (hcpq3 : thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (n - 1) ≠ 0)
    (hcpdiv : thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (n - 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (TauCeti.qTheta (p ^ 2) (q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) (q ^ 2)) *
        ((thetaPochhammer (q ^ 2) q (p ^ 2) (k - 1) ^ 2 *
            thetaPochhammer (c * p) q (p ^ 2) (k - 1)) /
          (thetaPochhammer q q (p ^ 2) (k - 1) ^ 2 *
            thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (k - 1))) *
        (thetaPochhammer (c * p) q⁻¹ (p ^ 2) (k - 1) /
          thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (k - 1)) * q ^ (2 * (n - k)) =
      ((thetaPochhammer (q ^ 3) q (p ^ 2) (n - 1) ^ 2 *
          thetaPochhammer (c * p * q) q (p ^ 2) (n - 1)) /
        (thetaPochhammer q q (p ^ 2) (n - 1) ^ 2 *
          thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (n - 1))) *
      (thetaPochhammer (c * p / q) q⁻¹ (p ^ 2) (n - 1) /
        thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hqn hcpq3 hcpdiv ⊢
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have haqb : q ^ 2 * q / q ^ 2 = q := mul_div_cancel_left₀ q hq2
  have hbc : q ^ 2 * c * p * q = c * p * q ^ 3 := by ring
  have hcp_div : c * p / (q ^ 2 * q) = c * p / q ^ 3 := by rw [show q ^ 2 * q = q ^ 3 by ring]
  have hbc_div : q ^ 2 * c * p / q ^ 2 = c * p := by field_simp
  have hbc_div2 : q ^ 2 * c * p / (q ^ 2 * q) = c * p / q := by field_simp
  have hq3 : q ^ 2 * q = q ^ 3 := by ring
  have hsum := elliptic_indefinite_sum hp hq2 hq2 hc hq m htq2 hqn
    (by rwa [haqb]) (by rwa [hbc]) (by rwa [hcp_div])
  rw [haqb, hbc, hcp_div, hbc_div, hbc_div2, hq3] at hsum
  have hshift :
      ∑ k ∈ Finset.Icc 1 (m + 1),
          (TauCeti.qTheta (p ^ 2) (q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) (q ^ 2)) *
          ((thetaPochhammer (q ^ 2) q (p ^ 2) (k - 1) ^ 2 *
              thetaPochhammer (c * p) q (p ^ 2) (k - 1)) /
            (thetaPochhammer q q (p ^ 2) (k - 1) ^ 2 *
              thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (k - 1))) *
          (thetaPochhammer (c * p) q⁻¹ (p ^ 2) (k - 1) /
            thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (k - 1)) * q ^ (2 * (m + 1 - k)) =
        ∑ k ∈ Finset.range (m + 1),
          (TauCeti.qTheta (p ^ 2) (q ^ 2 * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) (q ^ 2)) *
          ((thetaPochhammer (q ^ 2) q (p ^ 2) k * thetaPochhammer (q ^ 2) q (p ^ 2) k *
              thetaPochhammer (c * p) q (p ^ 2) k) /
            (thetaPochhammer q q (p ^ 2) k * thetaPochhammer q q (p ^ 2) k *
              thetaPochhammer (c * p * q ^ 3) q (p ^ 2) k)) *
          (thetaPochhammer (c * p) q⁻¹ (p ^ 2) k /
            thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) k) * (q ^ 2) ^ (m - k) := by
    rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) from rfl, Finset.sum_Ico_eq_sum_range,
      show m + 2 - 1 = m + 1 by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 1 + k - 1 = k by omega, show m + 1 - (1 + k) = m - k by omega,
      show 2 * (1 + k) = 2 + 2 * k by omega, pow_add, ← pow_mul, ← sq, ← sq]
  rw [hshift, hsum]
  ring

private theorem qBinom_two_mul_qInt_two {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    QAnalogue.qBinom q (n + 1) 2 * QAnalogue.qInt q 2 =
      QAnalogue.qInt q n * QAnalogue.qInt q (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_one_right,
      add_mul, mul_assoc, show (1 + 1 : ℕ) = 2 from rfl, ih]
    have h2 : QAnalogue.qInt q 2 = 1 + q := by
      rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right]
      ring
    have hn2 : QAnalogue.qInt q (n + 2) = 1 + q + q ^ 2 * QAnalogue.qInt q n := by
      rw [QAnalogue.qInt_succ', QAnalogue.qInt_succ']
      ring
    rw [h2, hn2]
    ring

private theorem qInt_cubes_step {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    QAnalogue.qInt q 2 * (q ^ 2 * QAnalogue.qBinom q (n + 1) 2 + QAnalogue.qInt q (n + 1)) ^ 2 =
      q ^ 2 * (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1)) * QAnalogue.qBinom q (n + 1) 2 +
        QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (2 * (n + 1)) := by
  set A : R := QAnalogue.qBinom q (n + 1) 2
  set B : R := QAnalogue.qInt q (n + 1)
  set C : R := QAnalogue.qInt q n
  set D : R := QAnalogue.qInt q 2
  have hDA : A * D = C * B := qBinom_two_mul_qInt_two q n
  have hD : D = 1 + q := by
    simp only [D]
    rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right]
    ring
  have hC : C * (q - 1) = q ^ n - 1 := QAnalogue.qInt_mul_sub_one q n
  have hB1 : B = C + q ^ n := QAnalogue.qInt_succ q n
  have hB2 : B = 1 + q * C := QAnalogue.qInt_succ' q n
  have h2n : QAnalogue.qInt q (2 * (n + 1)) = B * (1 + q ^ (n + 1)) := by
    rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, QAnalogue.qInt_add]
    ring
  have hrel : B * (1 + q ^ (n + 1)) = q ^ 2 * (q ^ n + 1) * C + D := by
    rw [hD, pow_succ']
    linear_combination (1 + q * q ^ n) * hB2 + q * hB2 - q * hB1
  have hquad : q ^ 2 * (q ^ 2 - 1) * A * C * B = q ^ 2 * (q ^ n - 1) * C * B ^ 2 := by
    calc
      q ^ 2 * (q ^ 2 - 1) * A * C * B
        = q ^ 2 * (A * (1 + q)) * (C * (q - 1)) * B := by ring
      _ = q ^ 2 * (A * D) * (q ^ n - 1) * B := by rw [← hD, hC]
      _ = q ^ 2 * (C * B) * (q ^ n - 1) * B := by rw [hDA]
      _ = q ^ 2 * (q ^ n - 1) * C * B ^ 2 := by ring
  rw [h2n, hrel]
  calc
    D * (q ^ 2 * A + B) ^ 2
      = q ^ 4 * A * (A * D) + 2 * q ^ 2 * (A * D) * B + D * B ^ 2 := by ring
    _ = q ^ 4 * A * (C * B) + 2 * q ^ 2 * (C * B) * B + D * B ^ 2 := by rw [hDA]
    _ = q ^ 2 * (C * B) * A + q ^ 2 * (q ^ 2 - 1) * A * C * B +
          2 * q ^ 2 * C * B ^ 2 + D * B ^ 2 := by ring
    _ = q ^ 2 * (C * B) * A +
          B ^ 2 * (q ^ 2 * (q ^ n - 1) * C + 2 * q ^ 2 * C + D) := by rw [hquad]; ring
    _ = q ^ 2 * (C * B) * A + B ^ 2 * (q ^ 2 * (q ^ n + 1) * C + D) := by ring

/-- **Warnaar's $q$-cubes formula** over an arbitrary field $K$: for $q \in K$ with
$[2]_q \ne 0$ and $n \in \mathbb{N}$,
$\sum_{k=1}^n q^{2(n - k)} \frac{[k]_q^2 [2k]_q}{[2]_q} = \binom{n + 1}{2}_q^2$. -/
theorem warnaar_q_cubes {K : Type*} [Field K] {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (2 * (n - k)) *
          (QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (2 * k) / QAnalogue.qInt q 2) =
      QAnalogue.qBinom q (n + 1) 2 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 n,
            q ^ (2 * (n + 1 - k)) *
              (QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (2 * k) / QAnalogue.qInt q 2) =
          q ^ 2 *
            ∑ k ∈ Finset.Icc 1 n,
              q ^ (2 * (n - k)) *
                (QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (2 * k) / QAnalogue.qInt q 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [show 2 * (n + 1 - k) = 2 + 2 * (n - k) by omega, pow_add]
      ring
    have hbinom_succ :
        QAnalogue.qBinom q (n + 1 + 1) 2 =
          q ^ 2 * QAnalogue.qBinom q (n + 1) 2 + QAnalogue.qInt q (n + 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_one_right]
    rw [hsplit, ih, Nat.sub_self, mul_zero, pow_zero, one_mul, hbinom_succ]
    apply mul_left_cancel₀ hq2
    have hstep := qInt_cubes_step q n
    calc
      QAnalogue.qInt q 2 *
          (q ^ 2 * QAnalogue.qBinom q (n + 1) 2 ^ 2 +
            QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (2 * (n + 1)) / QAnalogue.qInt q 2)
        = q ^ 2 * (QAnalogue.qBinom q (n + 1) 2 * QAnalogue.qInt q 2) *
              QAnalogue.qBinom q (n + 1) 2 +
            QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (2 * (n + 1)) := by
              field_simp [hq2]
      _ = q ^ 2 * (QAnalogue.qInt q n * QAnalogue.qInt q (n + 1)) * QAnalogue.qBinom q (n + 1) 2 +
            QAnalogue.qInt q (n + 1) ^ 2 * QAnalogue.qInt q (2 * (n + 1)) := by
              rw [qBinom_two_mul_qInt_two]
      _ = QAnalogue.qInt q 2 *
            (q ^ 2 * QAnalogue.qBinom q (n + 1) 2 + QAnalogue.qInt q (n + 1)) ^ 2 := hstep.symm

/-- At nome $p = 0$, both sides of `elliptic_warnaar_cubes` reduce to the corresponding sides of
Warnaar's $q$-cubes formula `warnaar_q_cubes`. -/
theorem elliptic_warnaar_cubes_zero_nome
    {q c : ℂ} (hq2 : 1 - q ^ 2 ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hqn : TauCeti.qPochhammer q q (n - 1) ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n,
        (TauCeti.qTheta (0 ^ 2) (q ^ (2 * k)) / TauCeti.qTheta (0 ^ 2) (q ^ 2)) *
        ((thetaPochhammer (q ^ 2) q (0 ^ 2) (k - 1) ^ 2 *
            thetaPochhammer (c * 0) q (0 ^ 2) (k - 1)) /
          (thetaPochhammer q q (0 ^ 2) (k - 1) ^ 2 *
            thetaPochhammer (c * 0 * q ^ 3) q (0 ^ 2) (k - 1))) *
        (thetaPochhammer (c * 0) q⁻¹ (0 ^ 2) (k - 1) /
          thetaPochhammer (c * 0 / q ^ 3) q⁻¹ (0 ^ 2) (k - 1)) * q ^ (2 * (n - k)) =
      ∑ k ∈ Finset.Icc 1 n,
        q ^ (2 * (n - k)) *
          (QAnalogue.qInt q k ^ 2 * QAnalogue.qInt q (2 * k) / QAnalogue.qInt q 2)) ∧
    (((thetaPochhammer (q ^ 3) q (0 ^ 2) (n - 1) ^ 2 *
          thetaPochhammer (c * 0 * q) q (0 ^ 2) (n - 1)) /
        (thetaPochhammer q q (0 ^ 2) (n - 1) ^ 2 *
          thetaPochhammer (c * 0 * q ^ 3) q (0 ^ 2) (n - 1))) *
      (thetaPochhammer (c * 0 / q) q⁻¹ (0 ^ 2) (n - 1) /
        thetaPochhammer (c * 0 / q ^ 3) q⁻¹ (0 ^ 2) (n - 1)) =
      QAnalogue.qBinom q (n + 1) 2 ^ 2) := by
  have hq1 : 1 - q ≠ 0 := fun h ↦ hq2 (by linear_combination (1 + q) * h)
  have h1q : q ≠ 1 := fun h ↦ hq1 (by simp [h])
  have hq2_int : QAnalogue.qInt q 2 ≠ 0 := by
    rw [QCalculus.qInt_eq_one_sub_pow_div h1q]
    exact div_ne_zero hq2 hq1
  have hz2 : (0 : ℂ) ^ 2 = 0 := zero_pow two_ne_zero
  constructor
  · simp only [hz2, mul_zero, zero_mul, zero_div, theta_zero_left, thetaPochhammer_zero_nome]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hqk_sub : TauCeti.qPochhammer q q (k - 1) ≠ 0 := by
      have hadd : TauCeti.qPochhammer q q (n - 1) =
          TauCeti.qPochhammer q q (k - 1) * TauCeti.qPochhammer (q * q ^ (k - 1)) q (n - k) := by
        rw [← show (k - 1) + (n - k) = n - 1 by omega, TauCeti.qPochhammer_add]
      rw [hadd] at hqn
      exact left_ne_zero_of_mul hqn
    have hpoch_k :
        TauCeti.qPochhammer (q ^ 2) q (k - 1) / TauCeti.qPochhammer q q (k - 1) =
          QAnalogue.qInt q k := by
      have h1 : TauCeti.qPochhammer q q k =
          (1 - q) * TauCeti.qPochhammer (q ^ 2) q (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [TauCeti.qPochhammer_succ_left, sq]
      have h2 : TauCeti.qPochhammer q q k =
          TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [TauCeti.qPochhammer_succ, show q * q ^ (k - 1) = q ^ k by
          rw [← pow_succ', Nat.sub_add_cancel hk1]]
      rw [QCalculus.qInt_eq_one_sub_pow_div h1q]
      apply mul_left_cancel₀ hq1
      apply mul_right_cancel₀ hqk_sub
      calc
        (1 - q) * (TauCeti.qPochhammer (q ^ 2) q (k - 1) / TauCeti.qPochhammer q q (k - 1)) *
            TauCeti.qPochhammer q q (k - 1)
          = (1 - q) * TauCeti.qPochhammer (q ^ 2) q (k - 1) := by field_simp [hqk_sub]
        _ = TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k) := by rw [← h1, h2]
        _ = (1 - q) * ((1 - q ^ k) / (1 - q)) * TauCeti.qPochhammer q q (k - 1) := by
              field_simp [hq1]
    have htheta_k :
        (1 - q ^ (2 * k)) / (1 - q ^ 2) =
          QAnalogue.qInt q (2 * k) / QAnalogue.qInt q 2 := by
      rw [QCalculus.qInt_eq_one_sub_pow_div h1q, QCalculus.qInt_eq_one_sub_pow_div h1q]
      field_simp [hq1, hq2]
    rw [htheta_k]
    simp only [TauCeti.qPochhammer_zero_left, mul_one, div_one]
    rw [← div_pow, hpoch_k]
    ring
  · simp only [hz2, mul_zero, zero_mul, zero_div, thetaPochhammer_zero_nome,
      TauCeti.qPochhammer_zero_left, mul_one, div_one]
    have h1 : TauCeti.qPochhammer q q (n + 1) =
        TauCeti.qPochhammer q q 2 * TauCeti.qPochhammer (q ^ 3) q (n - 1) := by
      rw [show n + 1 = 2 + (n - 1) by omega, TauCeti.qPochhammer_add,
        show q * q ^ 2 = q ^ 3 by ring]
    have h2 : TauCeti.qPochhammer q q (n + 1) =
        TauCeti.qPochhammer q q (n - 1) * TauCeti.qPochhammer (q ^ n) q 2 := by
      rw [show n + 1 = (n - 1) + 2 by omega, TauCeti.qPochhammer_add,
        show q * q ^ (n - 1) = q ^ n by rw [← pow_succ', Nat.sub_add_cancel hn]]
    have hq2_eq : TauCeti.qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one, sq]
    have hqn_eq : TauCeti.qPochhammer (q ^ n) q 2 = (1 - q ^ n) * (1 - q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one, ← pow_succ]
    have hratio :
        TauCeti.qPochhammer (q ^ 3) q (n - 1) / TauCeti.qPochhammer q q (n - 1) =
          QAnalogue.qBinom q (n + 1) 2 := by
      apply mul_right_cancel₀ hq2_int
      rw [qBinom_two_mul_qInt_two, QCalculus.qInt_eq_one_sub_pow_div h1q,
        QCalculus.qInt_eq_one_sub_pow_div h1q, QCalculus.qInt_eq_one_sub_pow_div h1q]
      have h12 : (1 - q) * (1 - q ^ 2) * TauCeti.qPochhammer (q ^ 3) q (n - 1) =
          TauCeti.qPochhammer q q (n - 1) * ((1 - q ^ n) * (1 - q ^ (n + 1))) := by
        rw [← hq2_eq, ← hqn_eq, ← h1, h2]
      field_simp [hq1, hq2, hqn]
      linear_combination h12
    rw [← div_pow, hratio]

end EllipticWarnaarCubes

/-! ### Sum of the first $n$ odd $q$-integers and its cubic extension -/

section QSumOddNumbers

private theorem qInt_odd_step {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    q * QAnalogue.qInt q n ^ 2 + QAnalogue.qInt q (2 * n + 1) = QAnalogue.qInt q (n + 1) ^ 2 := by
  have hadd : QAnalogue.qInt q (2 * n + 1) =
      QAnalogue.qInt q (n + 1) + q * q ^ n * QAnalogue.qInt q n := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, QAnalogue.qInt_add, pow_succ']
  have hs1 : QAnalogue.qInt q (n + 1) = QAnalogue.qInt q n + q ^ n := QAnalogue.qInt_succ q n
  have hs2 : QAnalogue.qInt q (n + 1) = 1 + q * QAnalogue.qInt q n := QAnalogue.qInt_succ' q n
  rw [hadd]
  calc
    q * QAnalogue.qInt q n ^ 2 + (QAnalogue.qInt q (n + 1) + q * q ^ n * QAnalogue.qInt q n)
      = QAnalogue.qInt q (n + 1) + q * QAnalogue.qInt q n * (QAnalogue.qInt q n + q ^ n) := by
          ring
    _ = QAnalogue.qInt q (n + 1) * (1 + q * QAnalogue.qInt q n) := by
          rw [← hs1]
          ring
    _ = QAnalogue.qInt q (n + 1) ^ 2 := by
          rw [← hs2]
          ring

/-- **$q$-analogue of the sum of the first $n$ odd integers** over an arbitrary field $K$:
for $q \ne 0$ in $K$ and $n \in \mathbb{N}$,
$\sum_{k=0}^{n-1} [2k+1]_q q^{-k} = [n]_q^2 q^{1-n}$. -/
theorem q_sum_odd_numbers {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) * (q ^ (k : ℤ))⁻¹ =
      QAnalogue.qInt q n ^ 2 * q ^ (1 - (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow1 : q ^ (1 - (n : ℤ)) = q * (q ^ (n : ℤ))⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_one, zpow_neg]
    have hpow2 : q ^ (1 - ((n + 1 : ℕ) : ℤ)) = (q ^ (n : ℤ))⁻¹ := by
      rw [Nat.cast_succ, show 1 - ((n : ℤ) + 1) = -(n : ℤ) by ring, zpow_neg]
    rw [hpow1, hpow2]
    calc
      QAnalogue.qInt q n ^ 2 * (q * (q ^ (n : ℤ))⁻¹) +
          QAnalogue.qInt q (2 * n + 1) * (q ^ (n : ℤ))⁻¹
        = (q * QAnalogue.qInt q n ^ 2 + QAnalogue.qInt q (2 * n + 1)) * (q ^ (n : ℤ))⁻¹ := by
            ring
      _ = QAnalogue.qInt q (n + 1) ^ 2 * (q ^ (n : ℤ))⁻¹ := by
            rw [qInt_odd_step]

/-- Complex `QCalculus.qNumber` formulation of `q_sum_odd_numbers`: for $q \in \mathbb{C}$ with
$q \ne 0$, $q \ne 1$, and $n \in \mathbb{N}$,
$\sum_{k=0}^{n-1} [2k+1]_q q^{-k} = [n]_q^2 q^{1-n}$. -/
theorem q_sum_odd_numbers_qNumber {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        QCalculus.qNumber q (2 * (k : ℂ) + 1) * q ^ (-(k : ℤ)) =
      QCalculus.qNumber q (n : ℂ) ^ 2 * q ^ (1 - (n : ℤ)) := by
  have hsum :
      ∑ k ∈ Finset.range n, QCalculus.qNumber q (2 * (k : ℂ) + 1) * q ^ (-(k : ℤ)) =
        ∑ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) * (q ^ (k : ℤ))⁻¹ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; rfl,
      QCalculus.qNumber_natCast hq1, zpow_neg]
  rw [hsum, q_sum_odd_numbers hq0 n, QCalculus.qNumber_natCast hq1]

/-- **Cubic basic hypergeometric extension of the $q$-odd-sum identity** over an arbitrary
field $K$: for $a, q \in K$ with $q \ne 0$, $1 - q \ne 0$, $1 - a q \ne 0$, $n \in \mathbb{N}$, and
$(a q^5; q^3)_{n-1} \ne 0$,
$\sum_{k=0}^{n-1} q^{-k} \frac{(a q; q^3)_k}{(a q^5; q^3)_k} \frac{1 - q^{2k+1}}{1 - q}
\frac{(1 - a q^{2k+1})^2}{(1 - a q)^2} =
\frac{(1 - q^n)^2 (1 - a q^n)}{(1 - q)^2 (1 - a q)} \frac{(a q^4; q^3)_{n-1}}{(a q^5; q^3)_{n-1}}
q^{1-n}$. -/
theorem cubic_q_sum_odd_numbers {K : Type*} [Field K] {a q : K}
    (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) (haq : 1 - a * q ≠ 0) (n : ℕ)
    (hden : TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) (n - 1) ≠ 0) :
    ∑ k ∈ Finset.range n,
        q ^ (-(k : ℤ)) *
        (TauCeti.qPochhammer (a * q) (q ^ 3) k /
          TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) k) *
        ((1 - q ^ (2 * k + 1)) / (1 - q)) *
        ((1 - a * q ^ (2 * k + 1)) ^ 2 / (1 - a * q) ^ 2) =
      ((1 - q ^ n) ^ 2 * (1 - a * q ^ n) / ((1 - q) ^ 2 * (1 - a * q))) *
      (TauCeti.qPochhammer (a * q ^ 4) (q ^ 3) (n - 1) /
        TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) (n - 1)) * q ^ (1 - (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zpow_zero,
        TauCeti.qPochhammer_zero, div_one, mul_zero, zero_add, pow_one, Nat.sub_self, one_mul,
        Nat.cast_one, sub_self]
      rw [div_self hq1, div_self (pow_ne_zero 2 haq),
        div_self (mul_ne_zero (pow_ne_zero 2 hq1) haq), mul_one, mul_one]
    | succ m =>
      have hden_m : TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) m ≠ 0 := by
        rw [Nat.add_sub_cancel, TauCeti.qPochhammer_succ] at hden
        exact left_ne_zero_of_mul hden
      have him := ih (by simpa using hden_m)
      rw [Finset.sum_range_succ, him]
      simp only [Nat.add_sub_cancel] at hden ⊢
      set X : K := q ^ (m + 1)
      have hnum_succ :
          TauCeti.qPochhammer (a * q) (q ^ 3) (m + 1) =
            (1 - a * q) * TauCeti.qPochhammer (a * q ^ 4) (q ^ 3) m := by
        rw [TauCeti.qPochhammer_succ_left, show a * q * q ^ 3 = a * q ^ 4 by ring]
      have hX3 : (q ^ 3) ^ m * q ^ 3 = X ^ 3 := by
        simp only [X]
        rw [← pow_succ, ← pow_mul, ← pow_mul, mul_comm (m + 1) 3]
      have hnum4_succ :
          TauCeti.qPochhammer (a * q ^ 4) (q ^ 3) (m + 1) =
            TauCeti.qPochhammer (a * q ^ 4) (q ^ 3) m * (1 - a * q * X ^ 3) := by
        rw [TauCeti.qPochhammer_succ]
        congr 2
        calc
          a * q ^ 4 * (q ^ 3) ^ m = a * q * ((q ^ 3) ^ m * q ^ 3) := by ring
          _ = a * q * X ^ 3 := by rw [hX3]
      have hden5_succ :
          TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) (m + 1) =
            TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) m * (1 - a * q ^ 2 * X ^ 3) := by
        rw [TauCeti.qPochhammer_succ]
        congr 2
        calc
          a * q ^ 5 * (q ^ 3) ^ m = a * q ^ 2 * ((q ^ 3) ^ m * q ^ 3) := by ring
          _ = a * q ^ 2 * X ^ 3 := by rw [hX3]
      have hlast : 1 - a * q ^ 2 * X ^ 3 ≠ 0 := by
        rw [hden5_succ] at hden
        exact right_ne_zero_of_mul hden
      have hX0 : X ≠ 0 := pow_ne_zero (m + 1) hq0
      have hpow_neg : q ^ (1 - ((m + 1 : ℕ) : ℤ)) = q * X⁻¹ := by
        simp only [X]
        rw [← zpow_natCast, ← zpow_neg, ← zpow_one_add₀ hq0,
          show (1 : ℤ) + -(m + 1 : ℕ) = 1 - ((m + 1 : ℕ) : ℤ) by omega]
      have hpow_neg2 : q ^ (1 - ((m + 2 : ℕ) : ℤ)) = X⁻¹ := by
        simp only [X]
        rw [← zpow_natCast, ← zpow_neg]
        congr 1
      have hpow_k : q ^ (-((m + 1 : ℕ) : ℤ)) = X⁻¹ := by
        simp only [X]
        rw [← zpow_natCast, ← zpow_neg]
      have hq_m2 : q ^ (m + 2) = q * X := pow_succ' q (m + 1)
      have hq_2m3 : q ^ (2 * (m + 1) + 1) = q * X ^ 2 := by
        simp only [X]
        rw [← pow_mul, mul_comm (m + 1) 2, ← pow_succ']
      rw [hnum_succ, hnum4_succ, hden5_succ, hpow_neg, hpow_neg2, hpow_k, hq_m2, hq_2m3]
      let P : K := TauCeti.qPochhammer (a * q ^ 4) (q ^ 3) m
      let Q : K := TauCeti.qPochhammer (a * q ^ 5) (q ^ 3) m
      let L : K := 1 - a * q ^ 2 * X ^ 3
      let M : K := (1 - q) ^ 2 * (1 - a * q) ^ 2 * Q * L * X
      have hM : M ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq1)
          (pow_ne_zero 2 haq)) hden_m) hlast) hX0
      have h1q_aq : (1 - q) ^ 2 * (1 - a * q) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq1) haq
      apply mul_right_cancel₀ hM
      have hterm1 :
          (1 - X) ^ 2 * (1 - a * X) / ((1 - q) ^ 2 * (1 - a * q)) * (P / Q) * (q * X⁻¹) * M =
            q * (1 - X) ^ 2 * (1 - a * X) * (1 - a * q) * P * L := by
        calc
          (1 - X) ^ 2 * (1 - a * X) / ((1 - q) ^ 2 * (1 - a * q)) * (P / Q) * (q * X⁻¹) * M
            = ((1 - X) ^ 2 * (1 - a * X) / ((1 - q) ^ 2 * (1 - a * q)) *
                  ((1 - q) ^ 2 * (1 - a * q))) *
                (P / Q * Q) * (q * (X⁻¹ * X)) * ((1 - a * q) * L) := by
                  simp only [M]; ring
          _ = ((1 - X) ^ 2 * (1 - a * X)) * P * (q * 1) * ((1 - a * q) * L) := by
                rw [div_mul_cancel₀ _ h1q_aq, div_mul_cancel₀ _ hden_m, inv_mul_cancel₀ hX0]
          _ = q * (1 - X) ^ 2 * (1 - a * X) * (1 - a * q) * P * L := by ring
      have hterm2 :
          X⁻¹ * ((1 - a * q) * P / (Q * L)) *
              ((1 - q * X ^ 2) / (1 - q)) * ((1 - a * (q * X ^ 2)) ^ 2 / (1 - a * q) ^ 2) * M =
            (1 - a * q) * P * (1 - q) * (1 - q * X ^ 2) * (1 - a * q * X ^ 2) ^ 2 := by
        calc
          X⁻¹ * ((1 - a * q) * P / (Q * L)) * ((1 - q * X ^ 2) / (1 - q)) *
                ((1 - a * (q * X ^ 2)) ^ 2 / (1 - a * q) ^ 2) * M
            = (X⁻¹ * X) * ((1 - a * q) * P / (Q * L) * (Q * L)) *
                ((1 - q * X ^ 2) / (1 - q) * (1 - q)) *
                ((1 - a * (q * X ^ 2)) ^ 2 / (1 - a * q) ^ 2 * (1 - a * q) ^ 2) * (1 - q) := by
                  simp only [M]; ring
          _ = 1 * ((1 - a * q) * P) * (1 - q * X ^ 2) * (1 - a * (q * X ^ 2)) ^ 2 * (1 - q) := by
                rw [inv_mul_cancel₀ hX0, div_mul_cancel₀ _ (mul_ne_zero hden_m hlast),
                  div_mul_cancel₀ _ hq1, div_mul_cancel₀ _ (pow_ne_zero 2 haq)]
          _ = (1 - a * q) * P * (1 - q) * (1 - q * X ^ 2) * (1 - a * q * X ^ 2) ^ 2 := by ring
      have hrhs_m :
          (1 - q * X) ^ 2 * (1 - a * (q * X)) / ((1 - q) ^ 2 * (1 - a * q)) *
              (P * (1 - a * q * X ^ 3) / (Q * L)) * X⁻¹ * M =
            (1 - q * X) ^ 2 * (1 - a * q * X) * (1 - a * q) * P * (1 - a * q * X ^ 3) := by
        calc
          (1 - q * X) ^ 2 * (1 - a * (q * X)) / ((1 - q) ^ 2 * (1 - a * q)) *
                (P * (1 - a * q * X ^ 3) / (Q * L)) * X⁻¹ * M
            = ((1 - q * X) ^ 2 * (1 - a * (q * X)) / ((1 - q) ^ 2 * (1 - a * q)) *
                  ((1 - q) ^ 2 * (1 - a * q))) *
                (P * (1 - a * q * X ^ 3) / (Q * L) * (Q * L)) * (X⁻¹ * X) * (1 - a * q) := by
                  simp only [M]; ring
          _ = (1 - q * X) ^ 2 * (1 - a * (q * X)) * (P * (1 - a * q * X ^ 3)) *
                1 * (1 - a * q) := by
                rw [div_mul_cancel₀ _ h1q_aq, div_mul_cancel₀ _ (mul_ne_zero hden_m hlast),
                  inv_mul_cancel₀ hX0]
          _ = (1 - q * X) ^ 2 * (1 - a * q * X) * (1 - a * q) * P * (1 - a * q * X ^ 3) := by ring
      change
        ((1 - X) ^ 2 * (1 - a * X) / ((1 - q) ^ 2 * (1 - a * q)) * (P / Q) * (q * X⁻¹) +
          X⁻¹ * ((1 - a * q) * P / (Q * L)) *
            ((1 - q * X ^ 2) / (1 - q)) * ((1 - a * (q * X ^ 2)) ^ 2 / (1 - a * q) ^ 2)) * M =
          ((1 - q * X) ^ 2 * (1 - a * (q * X)) / ((1 - q) ^ 2 * (1 - a * q)) *
            (P * (1 - a * q * X ^ 3) / (Q * L)) * X⁻¹) * M
      rw [add_mul, hterm1, hterm2, hrhs_m]
      simp only [L]
      ring

/-- At $a = 0$, the cubic basic hypergeometric identity `cubic_q_sum_odd_numbers` collapses to
the $q$-odd-sum identity `q_sum_odd_numbers`. -/
theorem cubic_q_sum_odd_numbers_zero_left {K : Type*} [Field K] {q : K}
    (hq1 : 1 - q ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.range n,
        q ^ (-(k : ℤ)) *
        (TauCeti.qPochhammer (0 * q) (q ^ 3) k /
          TauCeti.qPochhammer (0 * q ^ 5) (q ^ 3) k) *
        ((1 - q ^ (2 * k + 1)) / (1 - q)) *
        ((1 - 0 * q ^ (2 * k + 1)) ^ 2 / (1 - 0 * q) ^ 2) =
      ∑ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) * (q ^ (k : ℤ))⁻¹) ∧
    (((1 - q ^ n) ^ 2 * (1 - 0 * q ^ n) / ((1 - q) ^ 2 * (1 - 0 * q))) *
      (TauCeti.qPochhammer (0 * q ^ 4) (q ^ 3) (n - 1) /
        TauCeti.qPochhammer (0 * q ^ 5) (q ^ 3) (n - 1)) * q ^ (1 - (n : ℤ)) =
      QAnalogue.qInt q n ^ 2 * q ^ (1 - (n : ℤ))) := by
  have hq_ne : q ≠ 1 := fun h ↦ hq1 (by simp [h])
  constructor
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [zero_mul, TauCeti.qPochhammer_zero_left, div_one, sub_zero, one_pow,
      mul_one, zpow_neg]
    rw [QCalculus.qInt_eq_one_sub_pow_div hq_ne]
    ring
  · simp only [zero_mul, sub_zero, mul_one, TauCeti.qPochhammer_zero_left, div_one]
    rw [QCalculus.qInt_eq_one_sub_pow_div hq_ne, div_pow]

end QSumOddNumbers

/-! ### Joint intended-domain non-vacuity witnesses -/

section Witnesses

private theorem qTheta_one_div_ne_zero_of_prime_dvd {N : ℕ} (hN : 1 < N) {z : ℂ} (u v ℓ : ℕ)
    (hℓ : Nat.Prime ℓ) (hℓN : ¬ ℓ ∣ N) (hv : 0 < v)
    (hdiv : (ℓ ∣ u ∧ ¬ ℓ ∣ v) ∨ (¬ ℓ ∣ u ∧ ℓ ∣ v))
    (hz : z = (u : ℂ) / (v : ℂ)) :
    TauCeti.qTheta (1 / (N : ℂ)) z ≠ 0 := by
  rw [hz]
  have hnorm : ‖(1 / (N : ℂ))‖ < 1 := by
    have hNr : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    rw [one_div, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hNr
  refine TauCeti.qTheta_ne_zero hnorm fun k hk ↦ ?_
  have hrat : (u : ℚ) / (v : ℚ) = (1 / (N : ℚ)) ^ k :=
    Rat.cast_inj (α := ℂ).mp (by simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_zpow] using hk)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  cases k with
  | ofNat m =>
    have hrat' : (u : ℚ) * (N : ℚ) ^ m = (v : ℚ) := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, one_div, inv_pow] at hrat
      field_simp [hv0, hN0] at hrat
      exact hrat
    have hnat : u * N ^ m = v := by exact_mod_cast hrat'
    rcases hdiv with ⟨hdu, hndv⟩ | ⟨hndu, hdv⟩
    · exact hndv (hnat ▸ dvd_mul_of_dvd_left hdu (N ^ m))
    · rcases hℓ.dvd_mul.mp (hnat ▸ hdv) with h1 | h2
      · exact hndu h1
      · exact hℓN (hℓ.dvd_of_dvd_pow h2)
  | negSucc m =>
    have hrat' : (u : ℚ) = (v : ℚ) * (N : ℚ) ^ (m + 1) := by
      rw [zpow_negSucc, one_div, inv_pow, inv_inv] at hrat
      field_simp [hv0] at hrat
      exact hrat
    have hnat : u = v * N ^ (m + 1) := by exact_mod_cast hrat'
    rcases hdiv with ⟨hdu, hndv⟩ | ⟨hndu, hdv⟩
    · rcases hℓ.dvd_mul.mp (hnat ▸ hdu) with h1 | h2
      · exact hndv h1
      · exact hℓN (hℓ.dvd_of_dvd_pow h2)
    · exact hndu (hnat ▸ dvd_mul_of_dvd_left hdv (N ^ (m + 1)))

private theorem qTheta_tenth_ne {z : ℂ} (u v ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓ10 : ¬ ℓ ∣ 10)
    (hv : 0 < v) (hdiv : (ℓ ∣ u ∧ ¬ ℓ ∣ v) ∨ (¬ ℓ ∣ u ∧ ℓ ∣ v))
    (hz : z = (u : ℂ) / (v : ℂ)) :
    TauCeti.qTheta (1 / 10 : ℂ) z ≠ 0 := by
  simpa using qTheta_one_div_ne_zero_of_prime_dvd (N := 10) (by omega) u v ℓ hℓ hℓ10 hv hdiv hz

private theorem qTheta_hundredth_ne {z : ℂ} (u v ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓ100 : ¬ ℓ ∣ 100)
    (hv : 0 < v) (hdiv : (ℓ ∣ u ∧ ¬ ℓ ∣ v) ∨ (¬ ℓ ∣ u ∧ ℓ ∣ v))
    (hz : z = (u : ℂ) / (v : ℂ)) :
    TauCeti.qTheta ((1 / 10 : ℂ) ^ 2) z ≠ 0 := by
  rw [show ((1 / 10 : ℂ) ^ 2) = 1 / ((100 : ℕ) : ℂ) by norm_num]
  exact qTheta_one_div_ne_zero_of_prime_dvd (N := 100) (by omega) u v ℓ hℓ hℓ100 hv hdiv hz

private theorem thetaPochhammer_two_ne_zero {p a q : ℂ}
    (h0 : TauCeti.qTheta p a ≠ 0) (h1 : TauCeti.qTheta p (a * q) ≠ 0) :
    thetaPochhammer a q p 2 ≠ 0 := by
  rw [thetaPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one,
    mul_one]
  exact mul_ne_zero h0 h1

/-- Joint intended-domain non-vacuity witness for `multibasic_indefinite_elliptic_sum` at
$p = 1/10$, $(a, b, c, d, q, r, s) = (3, 5, 7, 11, 13, 17, 19)$, and $n = 2$, certifying all
nonvanishing hypotheses and the full multibasic summation identity simultaneously. -/
theorem multibasic_indefinite_elliptic_sum_witness :
    let p : ℂ := 1 / 10; let a : ℂ := 3; let b : ℂ := 5; let c : ℂ := 7
    let d : ℂ := 11; let q : ℂ := 13; let r : ℂ := 17; let s : ℂ := 19
    let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      TauCeti.qTheta p (a * d) ≠ 0 ∧
      TauCeti.qTheta p (b / d) ≠ 0 ∧
      TauCeti.qTheta p (c / d) ≠ 0 ∧
      TauCeti.qTheta p (a * d / (b * c)) ≠ 0 ∧
      thetaPochhammer (d * q) q p n ≠ 0 ∧
      thetaPochhammer (a * d * r / c) r p n ≠ 0 ∧
      thetaPochhammer (a * d * s / b) s p n ≠ 0 ∧
      thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1),
          (TauCeti.qTheta p (a * d * (r * s) ^ k) *
            TauCeti.qTheta p (b * r ^ k / (d * q ^ k)) *
            TauCeti.qTheta p (c * s ^ k / (d * q ^ k))) /
          (TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) * TauCeti.qTheta p (c / d)) *
          ((thetaPochhammer (a * d ^ 2 / (b * c)) q p k *
              thetaPochhammer b r p k * thetaPochhammer c s p k *
              thetaPochhammer a (r * s / q) p k) /
            (thetaPochhammer (d * q) q p k *
              thetaPochhammer (a * d * r / c) r p k *
              thetaPochhammer (a * d * s / b) s p k *
              thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p k)) * q ^ k =
        (TauCeti.qTheta p a * TauCeti.qTheta p b * TauCeti.qTheta p c *
            TauCeti.qTheta p (a * d ^ 2 / (b * c))) /
          (d * TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) *
            TauCeti.qTheta p (c / d) * TauCeti.qTheta p (a * d / (b * c))) *
          ((thetaPochhammer (a * d ^ 2 * q / (b * c)) q p n *
              thetaPochhammer (b * r) r p n * thetaPochhammer (c * s) s p n *
              thetaPochhammer (a * r * s / q) (r * s / q) p n) /
            (thetaPochhammer (d * q) q p n *
              thetaPochhammer (a * d * r / c) r p n *
              thetaPochhammer (a * d * s / b) s p n *
              thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p n)) -
        (TauCeti.qTheta p d * TauCeti.qTheta p (a * d / b) *
            TauCeti.qTheta p (a * d / c) * TauCeti.qTheta p (b * c / d)) /
          (d * TauCeti.qTheta p (a * d) * TauCeti.qTheta p (b / d) *
            TauCeti.qTheta p (c / d) * TauCeti.qTheta p (a * d / (b * c))) := by
  intro p a b c d q r s n
  have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hp0 : p ≠ 0 := by simp only [p]; norm_num
  have had : TauCeti.qTheta p (a * d) ≠ 0 :=
    qTheta_tenth_ne 33 1 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, d]; norm_num)
  have hbd : TauCeti.qTheta p (b / d) ≠ 0 :=
    qTheta_tenth_ne 5 11 11 (by decide) (by decide) (by omega)
      (Or.inr ⟨by decide, by decide⟩) (by simp [b, d])
  have hcd : TauCeti.qTheta p (c / d) ≠ 0 :=
    qTheta_tenth_ne 7 11 7 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [c, d])
  have hadbc : TauCeti.qTheta p (a * d / (b * c)) ≠ 0 :=
    qTheta_tenth_ne 33 35 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, b, c, d]; norm_num)
  have hdq : thetaPochhammer (d * q) q p n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_tenth_ne 143 1 11 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [d, q]; norm_num))
    (qTheta_tenth_ne 1859 1 11 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [d, q]; norm_num))
  have hadr : thetaPochhammer (a * d * r / c) r p n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_tenth_ne 561 7 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, c, d, r]; norm_num))
    (qTheta_tenth_ne 9537 7 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, c, d, r]; norm_num))
  have hads : thetaPochhammer (a * d * s / b) s p n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_tenth_ne 627 5 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, b, d, s]; norm_num))
    (qTheta_tenth_ne 11913 5 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, b, d, s]; norm_num))
  have hbcrs : thetaPochhammer (b * c * r * s / (d * q)) (r * s / q) p n ≠ 0 :=
    thetaPochhammer_two_ne_zero
      (qTheta_tenth_ne 11305 143 7 (by decide) (by decide) (by omega)
        (Or.inl ⟨by decide, by decide⟩) (by simp [b, c, d, q, r, s]; norm_num))
      (qTheta_tenth_ne 3651515 1859 7 (by decide) (by decide) (by omega)
        (Or.inl ⟨by decide, by decide⟩) (by simp [b, c, d, q, r, s]; norm_num))
  refine ⟨hp, hp0, had, hbd, hcd, hadbc, hdq, hadr, hads, hbcrs,
    multibasic_indefinite_elliptic_sum hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) n had hbd hcd hadbc hdq hadr hads hbcrs⟩

/-- Joint intended-domain non-vacuity witness for `elliptic_indefinite_sum` at
$p = 1/10$, $(a, b, c, q) = (3, 7, 11, 13)$, and $n = 2$, certifying all nonvanishing hypotheses
and the full elliptic indefinite sum identity simultaneously. -/
theorem elliptic_indefinite_sum_witness :
    let p : ℂ := 1 / 10; let a : ℂ := 3; let b : ℂ := 7; let c : ℂ := 11; let q : ℂ := 13
    let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      TauCeti.qTheta (p ^ 2) a ≠ 0 ∧
      thetaPochhammer q q (p ^ 2) n ≠ 0 ∧
      thetaPochhammer (a * q / b) q (p ^ 2) n ≠ 0 ∧
      thetaPochhammer (b * c * p * q) q (p ^ 2) n ≠ 0 ∧
      thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1),
          (TauCeti.qTheta (p ^ 2) (a * q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) a) *
          ((thetaPochhammer a q (p ^ 2) k * thetaPochhammer b q (p ^ 2) k *
              thetaPochhammer (c * p) q (p ^ 2) k) /
            (thetaPochhammer q q (p ^ 2) k * thetaPochhammer (a * q / b) q (p ^ 2) k *
              thetaPochhammer (b * c * p * q) q (p ^ 2) k)) *
          (thetaPochhammer (b * c * p / a) q⁻¹ (p ^ 2) k /
            thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) k) *
          b ^ (n - k) =
        ((thetaPochhammer (a * q) q (p ^ 2) n * thetaPochhammer (b * q) q (p ^ 2) n *
            thetaPochhammer (c * p * q) q (p ^ 2) n) /
          (thetaPochhammer q q (p ^ 2) n * thetaPochhammer (a * q / b) q (p ^ 2) n *
            thetaPochhammer (b * c * p * q) q (p ^ 2) n)) *
        (thetaPochhammer (b * c * p / (a * q)) q⁻¹ (p ^ 2) n /
          thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n) := by
  intro p a b c q n
  have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hp0 : p ≠ 0 := by simp only [p]; norm_num
  have hta : TauCeti.qTheta (p ^ 2) a ≠ 0 :=
    qTheta_hundredth_ne 3 1 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a])
  have hqn : thetaPochhammer q q (p ^ 2) n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_hundredth_ne 13 1 13 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [q]))
    (qTheta_hundredth_ne 169 1 13 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [q]; norm_num))
  have habn : thetaPochhammer (a * q / b) q (p ^ 2) n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_hundredth_ne 39 7 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, b, q]; norm_num))
    (qTheta_hundredth_ne 507 7 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [a, b, q]; norm_num))
  have hbcn : thetaPochhammer (b * c * p * q) q (p ^ 2) n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_hundredth_ne 1001 10 7 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [p, b, c, q]; norm_num))
    (qTheta_hundredth_ne 13013 10 7 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [p, b, c, q]; norm_num))
  have hcpn : thetaPochhammer (c * p / (a * q)) q⁻¹ (p ^ 2) n ≠ 0 := thetaPochhammer_two_ne_zero
    (qTheta_hundredth_ne 11 390 3 (by decide) (by decide) (by omega)
      (Or.inr ⟨by decide, by decide⟩) (by simp [p, a, c, q]; norm_num))
    (qTheta_hundredth_ne 11 5070 3 (by decide) (by decide) (by omega)
      (Or.inr ⟨by decide, by decide⟩) (by simp [p, a, c, q]; norm_num))
  refine ⟨hp, hp0, hta, hqn, habn, hbcn, hcpn,
    elliptic_indefinite_sum hp (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (by norm_num) n hta hqn habn hbcn hcpn⟩

/-- Joint intended-domain non-vacuity witness for `elliptic_warnaar_cubes` at
$p = 1/10$, $c = 7$, $q = 3$, and $n = 2$. -/
theorem elliptic_warnaar_cubes_witness :
    let p : ℂ := 1 / 10; let c : ℂ := 7; let q : ℂ := 3; let n : ℕ := 2
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      TauCeti.qTheta (p ^ 2) (q ^ 2) ≠ 0 ∧
      thetaPochhammer q q (p ^ 2) (n - 1) ≠ 0 ∧
      thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (n - 1) ≠ 0 ∧
      thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (n - 1) ≠ 0 ∧
      ∑ k ∈ Finset.Icc 1 n,
          (TauCeti.qTheta (p ^ 2) (q ^ (2 * k)) / TauCeti.qTheta (p ^ 2) (q ^ 2)) *
          ((thetaPochhammer (q ^ 2) q (p ^ 2) (k - 1) ^ 2 *
              thetaPochhammer (c * p) q (p ^ 2) (k - 1)) /
            (thetaPochhammer q q (p ^ 2) (k - 1) ^ 2 *
              thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (k - 1))) *
          (thetaPochhammer (c * p) q⁻¹ (p ^ 2) (k - 1) /
            thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (k - 1)) * q ^ (2 * (n - k)) =
        ((thetaPochhammer (q ^ 3) q (p ^ 2) (n - 1) ^ 2 *
            thetaPochhammer (c * p * q) q (p ^ 2) (n - 1)) /
          (thetaPochhammer q q (p ^ 2) (n - 1) ^ 2 *
            thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (n - 1))) *
        (thetaPochhammer (c * p / q) q⁻¹ (p ^ 2) (n - 1) /
          thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (n - 1)) := by
  intro p c q n
  have hp : ‖p‖ < 1 := by simp only [p]; norm_num
  have hp0 : p ≠ 0 := by simp only [p]; norm_num
  have htq2 : TauCeti.qTheta (p ^ 2) (q ^ 2) ≠ 0 :=
    qTheta_hundredth_ne 9 1 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [q]; norm_num)
  have hqn : thetaPochhammer q q (p ^ 2) (n - 1) ≠ 0 := by
    rw [show n - 1 = 1 by rfl, thetaPochhammer_one]
    exact qTheta_hundredth_ne 3 1 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [q])
  have hcpq3 : thetaPochhammer (c * p * q ^ 3) q (p ^ 2) (n - 1) ≠ 0 := by
    rw [show n - 1 = 1 by rfl, thetaPochhammer_one]
    exact qTheta_hundredth_ne 189 10 3 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [p, c, q]; norm_num)
  have hcpdiv : thetaPochhammer (c * p / q ^ 3) q⁻¹ (p ^ 2) (n - 1) ≠ 0 := by
    rw [show n - 1 = 1 by rfl, thetaPochhammer_one]
    exact qTheta_hundredth_ne 7 270 7 (by decide) (by decide) (by omega)
      (Or.inl ⟨by decide, by decide⟩) (by simp [p, c, q]; norm_num)
  refine ⟨hp, hp0, htq2, hqn, hcpq3, hcpdiv,
    elliptic_warnaar_cubes hp (by norm_num) (fun _ ↦ by norm_num) (by omega)
      htq2 hqn hcpq3 hcpdiv⟩

end Witnesses

end Papers.arxiv_2310_20219
