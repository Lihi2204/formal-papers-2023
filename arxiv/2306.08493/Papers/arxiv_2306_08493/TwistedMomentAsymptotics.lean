module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08493.TwistedMomentDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Formulas for Twisted Second Moments of Dirichlet $L$-Functions over $\mathbb{F}_q[T]$

Sharp repaired asymptotic formulas, common-divisor reductions, and pure-diagonal degree regimes
under standard Lean axioms for the single-twist and two-twist central second moments of primitive
Dirichlet $L$-functions modulo a monic polynomial $R \in \mathbb{F}_q[T]$ over a finite field of
odd cardinality. Concrete $\mathbb{F}_3[T]$ counterexamples to the un-repaired statements and a
composite non-squarefree witness are established in
`Papers.arxiv_2306_08493.TwistedMomentCounterexamples`.

## Main declarations

* `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentTwo_sub_le`,
  `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentTwo_sub_le_general`: repaired
  two-twist central second moment asymptotics across the full degree range
  $\deg(H) + \deg(K) < \deg(R)$, both for coprime twists and for arbitrary monic twists coprime to
  $R$ via cancellation of $\gcd(H, K)$.
* `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentTwo_sub_le_diag`,
  `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentTwo_sub_le_diag_of_two_le`,
  `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentTwo_sub_le_diag_general`: pure
  diagonal-error two-twist asymptotics in the degree regime
  $\deg(H_0) + \deg(K_0) \le (1 / 3 - \delta) \deg(R)$, with $\log(\omega(R) + 2)$ and unshifted
  $\log \omega(R)$ when $\omega(R) \ge 2$.
* `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentOne_sub_le`,
  `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentOne_sub_le_diag`,
  `Papers.arxiv_2306_08493.exists_norm_twistedSecondMomentOne_sub_le_diag_of_two_le`: repaired
  single-twist central second moment asymptotics across the full degree range $\deg(H) < \deg(R)$
  and in the pure diagonal-error regime $\deg(H) \le (1 / 3 - \delta) \deg(R)$.

## Source correspondence

* `main.tex`, Sections 1, 4, and 5:
  * Theorem 1.6 `\thlabel{onetwist}`, eq. (1.4) `\label{eqnmonic1twist}` (lines 152–158) and
    Section 4 (lines 438–490): `exists_norm_twistedSecondMomentOne_sub_le`,
    `exists_norm_twistedSecondMomentOne_sub_le_diag`,
    `exists_norm_twistedSecondMomentOne_sub_le_diag_of_two_le`.
  * Theorem 1.7 `\thlabel{twotwist}`, eq. (1.5) `\label{eqnmonic2twist}` (lines 162–167) and
    Section 5 (lines 492–548): `exists_norm_twistedSecondMomentTwo_sub_le`,
    `exists_norm_twistedSecondMomentTwo_sub_le_general`,
    `exists_norm_twistedSecondMomentTwo_sub_le_diag`,
    `exists_norm_twistedSecondMomentTwo_sub_le_diag_of_two_le`,
    `exists_norm_twistedSecondMomentTwo_sub_le_diag_general`.

## Formalization Notes

* In `arXiv:2306.08493v1`, Theorem 1.6 (`\thlabel{onetwist}`, lines 152–158) and Theorem 1.7
  (`\thlabel{twotwist}`, lines 162–167) inherit the algebraic substitution discrepancy from
  Lemma 3.2 (`MainTermLemma`), writing $|H|^{1/2} \frac{\phi(R)}{|R|} \deg(H R) +
  O(|H|^{1/2} \log \omega(R))$ and $|H K|^{1/2} \frac{\phi(R)}{|R|} \deg(H K R) +
  O(|H K|^{1/2} \log \omega(R))$ instead of
  $|H|^{-1/2} \frac{\phi(R)}{|R|} (\deg(R) - \deg(H))$ and
  $|H_0 K_0|^{-1/2} \frac{\phi(R)}{|R|} (\deg(R) - \deg(H_0) - \deg(K_0))$ for $(H K, R) = 1$ with
  $H_0 = H / \gcd(H, K)$ and $K_0 = K / \gcd(H, K)$. Moreover, absorbing the off-diagonal error
  $O_\varepsilon(|H_0 K_0| |R|^{\varepsilon - 1/2})$ into the diagonal error
  $O(|H_0 K_0|^{-1/2} \log(\omega(R) + 2))$ requires
  $\deg(H_0) + \deg(K_0) \le (1 / 3 - \delta) \deg(R)$ rather than $\deg(H) + \deg(K) < \deg(R)$
  alone; see `Papers.arxiv_2306_08493.TwistedMomentCounterexamples` for counterexamples over
  $\mathbb{F}_3[T]$.
-/

public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### Repaired Two-Twist and Single-Twist Moment Asymptotics -/

section MainAsymptotics

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- **Repaired two-twist central second moment asymptotic** (coprime twists): for any finite field
`Fq` of odd cardinality and any `0 < ε`, there exists `C > 0` such that for all monic polynomials
`R, H, K : Fq[X]` with `IsCoprime R (H * K)`, `IsCoprime H K`, and
`H.natDegree + K.natDegree < R.natDegree`,
`‖twistedSecondMomentTwo R H K - |H * K|^(-1/2) * (φ(R) / |R|) * (deg(R) - deg(H) - deg(K))‖`
is bounded by `C * (|H * K|^(-1/2) * log(ω(R) + 2) + |H * K| * |R|^(ε - 1/2))`. -/
theorem exists_norm_twistedSecondMomentTwo_sub_le (hodd : Odd (Nat.card Fq)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H K : Fq[X],
      R.Monic → H.Monic → K.Monic → IsCoprime R (H * K) → IsCoprime H K →
      H.natDegree + K.natDegree < R.natDegree →
      ‖twistedSecondMomentTwo R H K -
          ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
              Real.log ((polyOmega R : ℝ) + 2) +
            (Polynomial.polyNorm (H * K) : ℝ) *
              (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_two_pow_polyOmega_le_rpow (Fq := Fq) hε
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le_of_odd (Fq := Fq) hodd hε
  let C : ℝ := max 50 (2 * C₁ + 67 * C₂)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun R H K hR hH hK hcopR hcopHK hdeg ↦ ?_⟩
  have hq3 : 2 < Nat.card Fq := by have := three_le_natCard_of_odd hodd; omega
  have hφs : 0 < polyPrimitiveTotient R := polyPrimitiveTotient_pos hR (Or.inl hq3)
  have hR_pos : (0 : ℝ) < (Polynomial.polyNorm R : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hR.ne_zero)
  have hexp := norm_twistedSecondMomentTwo_sub_le_explicit hR hH hK hφs hcopR hcopHK hdeg
  have hb1 : (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) ≤
      C₁ * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) := by
    have hm := mul_le_mul_of_nonneg_right (hC₁ R hR) (Real.rpow_nonneg hR_pos.le (-(1 : ℝ) / 2))
    rw [mul_assoc, ← Real.rpow_add hR_pos, show ε + -(1 : ℝ) / 2 = ε - (1 : ℝ) / 2 by ring] at hm
    exact hm
  have hb2 := hC₂ R hR
  have ht1 : 2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) ≤
      (2 * C₁) * ((Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by
    calc 2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)
      _ = 2 * (Polynomial.polyNorm (H * K) : ℝ) *
            ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ 2 * (Polynomial.polyNorm (H * K) : ℝ) *
            (C₁ * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = _ := by ring
  have ht2 : 67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
        (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) * (Polynomial.polyNorm (H * K) : ℝ) ≤
      (67 * C₂) * ((Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by
    calc 67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
          (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) * (Polynomial.polyNorm (H * K) : ℝ)
      _ = 67 * (Polynomial.polyNorm (H * K) : ℝ) *
            (((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
              (R.natDegree : ℝ)) / (polyPrimitiveTotient R : ℝ)) := by ring
      _ ≤ 67 * (Polynomial.polyNorm (H * K) : ℝ) *
            (C₂ * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = _ := by ring
  have h50_C : (50 : ℝ) ≤ C := le_max_left _ _
  have hsum_C : 2 * C₁ + 67 * C₂ ≤ C := le_max_right _ _
  have hnn_diag : 0 ≤ (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
      Real.log ((polyOmega R : ℝ) + 2) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)]))
  have hnn_off : 0 ≤ (Polynomial.polyNorm (H * K) : ℝ) *
      (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) := by positivity
  calc ‖twistedSecondMomentTwo R H K - _‖
    _ ≤ 50 * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) +
          (2 * C₁ + 67 * C₂) * ((Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by linarith
    _ ≤ C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) +
          C * ((Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right h50_C hnn_diag)
            (mul_le_mul_of_nonneg_right hsum_C hnn_off)
    _ = _ := by ring

private theorem monicGcd_reduction {R H K : Fq[X]} (hH : H.Monic) (hK : K.Monic)
    (hcopR : IsCoprime R (H * K)) (hdeg : H.natDegree + K.natDegree < R.natDegree) :
    (H /ₘ monicGcd H K).Monic ∧ (K /ₘ monicGcd H K).Monic ∧
      IsCoprime R ((H /ₘ monicGcd H K) * (K /ₘ monicGcd H K)) ∧
      IsCoprime (H /ₘ monicGcd H K) (K /ₘ monicGcd H K) ∧
      (H /ₘ monicGcd H K).natDegree + (K /ₘ monicGcd H K).natDegree < R.natDegree ∧
      twistedSecondMomentTwo R H K =
        twistedSecondMomentTwo R (H /ₘ monicGcd H K) (K /ₘ monicGcd H K) := by
  let H₀ := H /ₘ monicGcd H K
  let K₀ := K /ₘ monicGcd H K
  obtain ⟨hGm, hGH, _, hH₀m, hK₀m, hmulH, hmulK, hcopHK₀⟩ := monicGcd_spec hH hK
  have hG_cop : IsCoprime R (monicGcd H K) :=
    isCoprime_of_dvd_of_dvd hcopR dvd_rfl (hGH.trans (dvd_mul_right H K))
  have hHK₀_cop : IsCoprime R (H₀ * K₀) :=
    isCoprime_of_dvd_of_dvd hcopR dvd_rfl
      ⟨monicGcd H K * monicGcd H K, by
        dsimp only [H₀, K₀]
        calc H * K = (monicGcd H K * (H /ₘ monicGcd H K)) *
              (monicGcd H K * (K /ₘ monicGcd H K)) := by rw [hmulH, hmulK]
          _ = (H /ₘ monicGcd H K * (K /ₘ monicGcd H K)) *
              (monicGcd H K * monicGcd H K) := by ring⟩
  have hdeg₀ : H₀.natDegree + K₀.natDegree < R.natDegree := by
    have hdH : H.natDegree = (monicGcd H K).natDegree + H₀.natDegree := by
      dsimp only [H₀]; rw [← hGm.natDegree_mul hH₀m, hmulH]
    have hdK : K.natDegree = (monicGcd H K).natDegree + K₀.natDegree := by
      dsimp only [K₀]; rw [← hGm.natDegree_mul hK₀m, hmulK]
    omega
  have hcancel : twistedSecondMomentTwo R H K = twistedSecondMomentTwo R H₀ K₀ := by
    calc twistedSecondMomentTwo R H K
      _ = twistedSecondMomentTwo R (monicGcd H K * H₀) (monicGcd H K * K₀) := by
            dsimp only [H₀, K₀]; rw [hmulH, hmulK]
      _ = twistedSecondMomentTwo R H₀ K₀ := twistedSecondMomentTwo_mul_left_cancel hG_cop
  exact ⟨hH₀m, hK₀m, hHK₀_cop, hcopHK₀, hdeg₀, hcancel⟩

/-- **General repaired two-twist central second moment asymptotic** (arbitrary monic twists `H, K`
coprime to `R`, without requiring `IsCoprime H K`): cancelling `G = monicGcd H K` reduces `(H, K)`
to the coprime quotients `H₀ = H /ₘ G` and `K₀ = K /ₘ G`. -/
theorem exists_norm_twistedSecondMomentTwo_sub_le_general (hodd : Odd (Nat.card Fq)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H K : Fq[X],
      R.Monic → H.Monic → K.Monic → IsCoprime R (H * K) →
      H.natDegree + K.natDegree < R.natDegree →
      let H₀ := H /ₘ monicGcd H K
      let K₀ := K /ₘ monicGcd H K
      ‖twistedSecondMomentTwo R H K -
          ((((Polynomial.polyNorm (H₀ * K₀) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H₀.natDegree : ℝ) - (K₀.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm (H₀ * K₀) : ℝ) ^ (-(1 : ℝ) / 2) *
              Real.log ((polyOmega R : ℝ) + 2) +
            (Polynomial.polyNorm (H₀ * K₀) : ℝ) *
              (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_twistedSecondMomentTwo_sub_le (Fq := Fq) hodd hε
  refine ⟨C, hC_pos, fun R H K hR hH hK hcopR hdeg ↦ ?_⟩
  intro H₀ K₀
  obtain ⟨hH₀m, hK₀m, hHK₀_cop, hcopHK₀, hdeg₀, hcancel⟩ := monicGcd_reduction hH hK hcopR hdeg
  rw [hcancel]
  exact hC R H₀ K₀ hR hH₀m hK₀m hHK₀_cop hcopHK₀ hdeg₀

/-- **Pure diagonal-error two-twist asymptotic** in the degree regime
`deg(H) + deg(K) ≤ (1 / 3 - δ) * deg(R)` (`0 < δ`): the off-diagonal error is absorbed into
`O_δ(|H * K|^(-1/2) * log(ω(R) + 2))`. -/
theorem exists_norm_twistedSecondMomentTwo_sub_le_diag (hodd : Odd (Nat.card Fq)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H K : Fq[X],
      R.Monic → H.Monic → K.Monic → IsCoprime R (H * K) → IsCoprime H K →
      H.natDegree + K.natDegree < R.natDegree →
      ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - δ) * (R.natDegree : ℝ) →
      ‖twistedSecondMomentTwo R H K -
          ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2)) := by
  let ε : ℝ := min ((1 : ℝ) / 4) ((3 / 2 : ℝ) * δ)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_twistedSecondMomentTwo_sub_le (Fq := Fq) hodd hε
  refine ⟨3 * C₀, by positivity, fun R H K hR hH hK hcopR hcopHK hdeg hdeg_δ ↦ ?_⟩
  have hb := hC₀ R H K hR hH hK hcopR hcopHK hdeg
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := lt_of_lt_of_le zero_lt_one hq1
  have habsorb : (Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) ≤
      (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hHK_eq : (Polynomial.polyNorm (H * K) : ℝ) =
        (Nat.card Fq : ℝ) ^ (((H.natDegree + K.natDegree : ℕ) : ℝ)) := by
      rw [(hH.mul hK).polyNorm, hH.natDegree_mul hK, Nat.cast_pow, Real.rpow_natCast]
    have hHK_inv_eq : (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) =
        (Nat.card Fq : ℝ) ^ ((-(1 : ℝ) / 2) * ((H.natDegree + K.natDegree : ℕ) : ℝ)) := by
      rw [hHK_eq, ← Real.rpow_mul hq_pos.le, mul_comm]
    have hR_eq : (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) =
        (Nat.card Fq : ℝ) ^ ((ε - (1 : ℝ) / 2) * (R.natDegree : ℝ)) := by
      rw [hR.polyNorm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm]
    have hε_le : ε ≤ (3 / 2 : ℝ) * δ := min_le_right _ _
    have hexp_le : ((H.natDegree + K.natDegree : ℕ) : ℝ) +
          (ε - (1 : ℝ) / 2) * (R.natDegree : ℝ) ≤
        (-(1 : ℝ) / 2) * ((H.natDegree + K.natDegree : ℕ) : ℝ) := by
      have h1 : (3 / 2 : ℝ) * ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤
          ((1 : ℝ) / 2 - (3 / 2 : ℝ) * δ) * (R.natDegree : ℝ) := by linarith
      have h2 : (ε - (1 : ℝ) / 2) * (R.natDegree : ℝ) ≤
          ((3 / 2 : ℝ) * δ - (1 : ℝ) / 2) * (R.natDegree : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [hHK_inv_eq, hHK_eq, hR_eq, ← Real.rpow_add hq_pos]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
  have hone_le_2log : (1 : ℝ) ≤ 2 * Real.log ((polyOmega R : ℝ) + 2) := by
    have hlog2 : Real.log 2 ≤ Real.log ((polyOmega R : ℝ) + 2) :=
      Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)])
    linarith [Real.log_two_gt_d9]
  have habsorb_log : (Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) ≤
      2 * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.log ((polyOmega R : ℝ) + 2)) := by
    calc (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)
      _ ≤ (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * 1 := by
            rw [mul_one]; exact habsorb
      _ ≤ (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            (2 * Real.log ((polyOmega R : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hone_le_2log (by positivity)
      _ = _ := by ring
  calc ‖twistedSecondMomentTwo R H K - _‖
    _ ≤ C₀ * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2) +
          (Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := hb
    _ ≤ C₀ * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2) +
          2 * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl habsorb_log) hC₀_pos.le
    _ = (3 * C₀) * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2)) := by ring

private theorem log_add_two_le_two_mul_log_of_two_le {ω : ℕ} (hω : 2 ≤ ω) :
    Real.log ((ω : ℝ) + 2) ≤ 2 * Real.log (ω : ℝ) := by
  have hω2 : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hle_sq : (ω : ℝ) + 2 ≤ (ω : ℝ) ^ 2 := by nlinarith
  calc Real.log ((ω : ℝ) + 2)
    _ ≤ Real.log ((ω : ℝ) ^ 2) := Real.log_le_log (by linarith) hle_sq
    _ = 2 * Real.log (ω : ℝ) := by rw [Real.log_pow]; norm_num

/-- Unshifted `log(ω(R))` companion to `exists_norm_twistedSecondMomentTwo_sub_le_diag` under
`2 ≤ polyOmega R`. -/
theorem exists_norm_twistedSecondMomentTwo_sub_le_diag_of_two_le (hodd : Odd (Nat.card Fq))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H K : Fq[X],
      R.Monic → H.Monic → K.Monic → 2 ≤ polyOmega R →
      IsCoprime R (H * K) → IsCoprime H K →
      H.natDegree + K.natDegree < R.natDegree →
      ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - δ) * (R.natDegree : ℝ) →
      ‖twistedSecondMomentTwo R H K -
          ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log (polyOmega R : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_twistedSecondMomentTwo_sub_le_diag (Fq := Fq) hodd hδ
  refine ⟨2 * C₀, by positivity, fun R H K hR hH hK hω hcopR hcopHK hdeg hdeg_δ ↦ ?_⟩
  have hb := hC₀ R H K hR hH hK hcopR hcopHK hdeg hdeg_δ
  have hlog := log_add_two_le_two_mul_log_of_two_le hω
  calc ‖twistedSecondMomentTwo R H K - _‖
    _ ≤ C₀ * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2)) := hb
    _ ≤ C₀ * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          (2 * Real.log (polyOmega R : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hC₀_pos.le
    _ = (2 * C₀) * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log (polyOmega R : ℝ)) := by ring

/-- **General pure diagonal-error two-twist asymptotic** (arbitrary monic twists `H, K` coprime to
`R`, without requiring `IsCoprime H K`) in the reduced degree regime
`deg(H /ₘ gcd(H, K)) + deg(K /ₘ gcd(H, K)) ≤ (1 / 3 - δ) * deg(R)`. -/
theorem exists_norm_twistedSecondMomentTwo_sub_le_diag_general (hodd : Odd (Nat.card Fq))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H K : Fq[X],
      R.Monic → H.Monic → K.Monic → IsCoprime R (H * K) →
      H.natDegree + K.natDegree < R.natDegree →
      let H₀ := H /ₘ monicGcd H K
      let K₀ := K /ₘ monicGcd H K
      ((H₀.natDegree + K₀.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - δ) * (R.natDegree : ℝ) →
      ‖twistedSecondMomentTwo R H K -
          ((((Polynomial.polyNorm (H₀ * K₀) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H₀.natDegree : ℝ) - (K₀.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm (H₀ * K₀) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_twistedSecondMomentTwo_sub_le_diag (Fq := Fq) hodd hδ
  refine ⟨C, hC_pos, fun R H K hR hH hK hcopR hdeg ↦ ?_⟩
  intro H₀ K₀ hdeg_δ
  obtain ⟨hH₀m, hK₀m, hHK₀_cop, hcopHK₀, hdeg₀, hcancel⟩ := monicGcd_reduction hH hK hcopR hdeg
  rw [hcancel]
  exact hC R H₀ K₀ hR hH₀m hK₀m hHK₀_cop hcopHK₀ hdeg₀ hdeg_δ

/-- **Repaired single-twist central second moment asymptotic**: for any finite field `Fq` of odd
cardinality and any `0 < ε`, there exists `C > 0` such that for all monic polynomials `R, H : Fq[X]`
with `IsCoprime R H` and `H.natDegree < R.natDegree`,
`‖twistedSecondMomentOne R H - |H|^(-1/2) * (φ(R) / |R|) * (deg(R) - deg(H))‖` is bounded by
`C * (|H|^(-1/2) * log(ω(R) + 2) + |H| * |R|^(ε - 1/2))`. -/
theorem exists_norm_twistedSecondMomentOne_sub_le (hodd : Odd (Nat.card Fq)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : Fq[X],
      R.Monic → H.Monic → IsCoprime R H → H.natDegree < R.natDegree →
      ‖twistedSecondMomentOne R H -
          ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((polyOmega R : ℝ) + 2) +
          (Polynomial.polyNorm H : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_twistedSecondMomentTwo_sub_le (Fq := Fq) hodd hε
  refine ⟨C, hC_pos, fun R H hR hH hcop hdeg ↦ ?_⟩
  rw [twistedSecondMomentOne_eq_two]
  have hb := hC R H 1 hR hH monic_one (by simpa only [mul_one] using hcop) isCoprime_one_right
    (by simpa only [natDegree_one, add_zero] using hdeg)
  simpa only [mul_one, natDegree_one, Nat.cast_zero, sub_zero] using hb

/-- **Pure diagonal-error single-twist asymptotic** in the degree regime
`deg(H) ≤ (1 / 3 - δ) * deg(R)` (`0 < δ`). -/
theorem exists_norm_twistedSecondMomentOne_sub_le_diag (hodd : Odd (Nat.card Fq)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : Fq[X],
      R.Monic → H.Monic → IsCoprime R H → H.natDegree < R.natDegree →
      (H.natDegree : ℝ) ≤ ((1 : ℝ) / 3 - δ) * (R.natDegree : ℝ) →
      ‖twistedSecondMomentOne R H -
          ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_twistedSecondMomentTwo_sub_le_diag (Fq := Fq) hodd hδ
  refine ⟨C, hC_pos, fun R H hR hH hcop hdeg hdeg_δ ↦ ?_⟩
  rw [twistedSecondMomentOne_eq_two]
  have hb := hC R H 1 hR hH monic_one (by simpa only [mul_one] using hcop) isCoprime_one_right
    (by simpa only [natDegree_one, add_zero] using hdeg)
    (by simpa only [natDegree_one, add_zero] using hdeg_δ)
  simpa only [mul_one, natDegree_one, Nat.cast_zero, sub_zero] using hb

/-- Unshifted `log(ω(R))` companion to `exists_norm_twistedSecondMomentOne_sub_le_diag` under
`2 ≤ polyOmega R`. -/
theorem exists_norm_twistedSecondMomentOne_sub_le_diag_of_two_le (hodd : Odd (Nat.card Fq))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : Fq[X],
      R.Monic → H.Monic → 2 ≤ polyOmega R → IsCoprime R H → H.natDegree < R.natDegree →
      (H.natDegree : ℝ) ≤ ((1 : ℝ) / 3 - δ) * (R.natDegree : ℝ) →
      ‖twistedSecondMomentOne R H -
          ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        C * ((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log (polyOmega R : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_twistedSecondMomentTwo_sub_le_diag_of_two_le (Fq := Fq) hodd hδ
  refine ⟨C, hC_pos, fun R H hR hH hω hcop hdeg hdeg_δ ↦ ?_⟩
  rw [twistedSecondMomentOne_eq_two]
  have hb := hC R H 1 hR hH monic_one hω (by simpa only [mul_one] using hcop) isCoprime_one_right
    (by simpa only [natDegree_one, add_zero] using hdeg)
    (by simpa only [natDegree_one, add_zero] using hdeg_δ)
  simpa only [mul_one, natDegree_one, Nat.cast_zero, sub_zero] using hb

end MainAsymptotics

end Papers.arxiv_2306_08493
