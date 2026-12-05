module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, "An esoteric identity with many
parameters and other elliptic extensions of elementary identities", arXiv:2310.20219 (v1),
https://arxiv.org/abs/2310.20219. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticNumber
public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticFunctionFactorization

/-!
# An Esoteric Elliptic Identity with Many Parameters

This module formalizes in Lean 4 under standard Lean axioms the Section 1 geometric-sum identities,
ellipticity (double periodicity, meromorphy, and Rosengren theta-product representations), and the
Section 4 proof of the multi-parameter elliptic summation identity of Gaurav Bhatnagar, Archna
Kumari, and Michael J. Schlosser, *"An esoteric identity with many parameters and other elliptic
extensions of elementary identities"* (`arXiv:2310.20219v1`):

1. **Section 1 geometric sums**:
   the $q$-geometric sum $\sum_{k=0}^{n-1} q^k = [n]_q$, the complex limit
   $\lim_{q \to 1} [z]_q = z$, collapse of $[z]_{a,b;q,p}$ and $W_{a,b;q,p}(k)$ at
   $p = a = b = 0$ to $[z]_q$ and $q^k$, and the elliptic geometric sum
   $1 + \sum_{k=1}^{n-1} W_{a,b;q,p}(k) = [n]_{a,b;q,p}$.
2. **Ellipticity of $[z]_{a,b;q,p}$ and $W_{a,b;q,p}(k)$**:
   multiplicative nome invariance in $a$ and $b$, explicit double periodicity and meromorphy in $z$,
   $k$, $\log_q a$, and $\log_q b$ with periods $2\pi i / \log q$ and $\log p / \log q$ whose ratio
   lies in the upper half-plane, explicit balanced `thetaRatio` representations, and canonical
   normal-form factorizations via Rosengren's characterization.
3. **The esoteric elliptic identity and its Section 4 telescoping proof**:
   the quadratic difference specialization, weight-ratio reduction, single-step telescoping
   identity $u_k - v_k = t_k$, and the multi-parameter elliptic summation identity in complex
   parameters $c, d, g, h$ and $n \in \mathbb{N}$.
4. **Concrete joint intended-domain witness**:
   non-degenerate witness at genuinely nonzero nome $p = 1/10$ ($\lVert p \rVert < 1$, $p \ne 0$),
   $q = 1/3$, $a = 1/5$, $b = 1/7$, $c = d = g = h = 1$, and $n = 2$.

## Main declarations

* `Papers.arxiv_2310_20219.q_geometric_sum`, `Papers.arxiv_2310_20219.q_number_limit_one`,
  `Papers.arxiv_2310_20219.ellipticNumber_zero_params`,
  `Papers.arxiv_2310_20219.ellipticWeight_zero_params`,
  `Papers.arxiv_2310_20219.elliptic_geometric_sum`: Section 1 $q$-number and elliptic geometric
  summations.
* `Papers.arxiv_2310_20219.ellipticNumber_mul_nome_left`,
  `Papers.arxiv_2310_20219.ellipticNumber_mul_nome_second`,
  `Papers.arxiv_2310_20219.ellipticWeight_mul_nome_left`,
  `Papers.arxiv_2310_20219.ellipticWeight_mul_nome_second`,
  `Papers.arxiv_2310_20219.ellipticNumber_elliptic_periods`,
  `Papers.arxiv_2310_20219.ellipticNumber_logA_elliptic_periods`,
  `Papers.arxiv_2310_20219.ellipticNumber_logB_elliptic_periods`,
  `Papers.arxiv_2310_20219.ellipticWeight_elliptic_periods`,
  `Papers.arxiv_2310_20219.ellipticWeight_logA_elliptic_periods`,
  `Papers.arxiv_2310_20219.ellipticWeight_logB_elliptic_periods`: double periodicity of elliptic
  numbers and weights in $z$, $k$, $\log_q a$, and $\log_q b$.
* `Papers.arxiv_2310_20219.ellipticNumber_eq_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticNumber_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticNumber_logA_eq_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticNumber_logA_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticNumber_logB_eq_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticNumber_logB_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticWeight_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticWeight_logA_eq_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticWeight_logA_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticWeight_logB_eq_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticWeight_logB_meromorphicAt`,
  `Papers.arxiv_2310_20219.ellipticNumber_exists_thetaRatio`,
  `Papers.arxiv_2310_20219.ellipticWeight_exists_thetaRatio`: meromorphy and balanced Rosengren
  `thetaRatio` representations of $[z]_{a,b;q,p}$ and $W_{a,b;q,p}(k)$.
* `Papers.arxiv_2310_20219.esoteric_quad_rel_step`,
  `Papers.arxiv_2310_20219.esoteric_weight_ratio`,
  `Papers.arxiv_2310_20219.esoteric_telescope_step`,
  `Papers.arxiv_2310_20219.esoteric_elliptic_identity`: Section 4 telescoping proof and the main
  multi-parameter elliptic identity.
* `Papers.arxiv_2310_20219.esoteric_elliptic_identity_witness`: concrete non-vacuity witness at
  $p = 1/10$.

## Source correspondence

* Section 1:
  * `\label{geo}` and $\lim_{q \to 1} [z]_q = z$: `q_geometric_sum`, `q_number_limit_one`.
  * `\label{elliptic-n}`, and $p = a = b = 0$ reduction:
    `ellipticNumber`, `ellipticWeight`, `ellipticNumber_add`, `ellipticNumber_zero_params`,
    `ellipticWeight_zero_params`, `qNumber_add`.
  * `\label{basic-g}`: `elliptic_geometric_sum`, `sum_ellipticWeight_eq_ellipticNumber`.
  * `\label{big-theorem}`: `esoteric_elliptic_identity`.
  * Background items 2–4 (`\label{prop}`, ellipticity and meromorphy in $z$, $k$, $\log_q a$,
    $\log_q b$): `exists_thetaRatio_of_doubly_periodic`, `thetaRatio`, `meromorphicAt_thetaRatio`,
    `thetaRatio_periodic_left`, `thetaRatio_periodic_right`, `ellipticNumber_elliptic_periods`,
    `ellipticNumber_logA_elliptic_periods`, `ellipticNumber_logB_elliptic_periods`,
    `ellipticWeight_elliptic_periods`, `ellipticWeight_logA_elliptic_periods`,
    `ellipticWeight_logB_elliptic_periods`, `ellipticNumber_eq_thetaRatio`,
    `ellipticNumber_meromorphicAt`, `ellipticNumber_logA_eq_thetaRatio`,
    `ellipticNumber_logA_meromorphicAt`, `ellipticNumber_logB_eq_thetaRatio`,
    `ellipticNumber_logB_meromorphicAt`, `ellipticWeight_meromorphicAt`,
    `ellipticWeight_logA_eq_thetaRatio`, `ellipticWeight_logA_meromorphicAt`,
    `ellipticWeight_logB_eq_thetaRatio`, `ellipticWeight_logB_meromorphicAt`,
    `ellipticNumber_exists_thetaRatio`, `ellipticWeight_exists_thetaRatio`.
  * Background items 1, 5, 6, 7 (`\label{GR11.2.42}`, `\label{z-abq}`–`\label{W-bq}`):
    `theta_div_left`, `theta_eq_neg_mul_inv`, `weierstrass_theta_addition`, `ellipticWeight_add`,
    `ellipticWeight_zero`, `ellipticWeight_neg`, `ellipticNumber_neg`,
    `ellipticNumber_neg_eq_inv_mul`, `ellipticNumber_mul`, `ellipticNumber_quad_rel`,
    `thetaPochhammer`, `euler_telescoping`, `abqNumber`, `aqNumber`, `bqNumber`, `abqWeight`,
    `aqWeight`, `bqWeight`.
* Section 4:
  * Proof of `\label{big-theorem}` and `\label{eq:telescope}`: `esoteric_quad_rel_step`,
    `esoteric_weight_ratio`, `esoteric_telescope_step`, `esoteric_elliptic_identity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_20219

open PaperLib.EllipticHypergeometric
open scoped Real Topology

/-! ### Section 1 geometric sums: $q$-geometric sum, $q \to 1$ limit, and elliptic geometric sum -/

section GeometricSums

/-- Finite geometric sum in terms of the complex $q$-number: for $q \ne 1$ and $n \in \mathbb{N}$,
$\sum_{k=0}^{n-1} q^k = [n]_q$. -/
theorem q_geometric_sum {q : ℂ} (hq : q ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k = QCalculus.qNumber q (n : ℂ) := by
  rw [QCalculus.qNumber_natCast hq, QAnalogue.qInt_def]

/-- Classical limit $\lim_{q \to 1} [z]_q = z$ for every $z \in \mathbb{C}$. -/
theorem q_number_limit_one (z : ℂ) :
    Filter.Tendsto (fun q : ℂ ↦ QCalculus.qNumber q z)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds z) := by
  have hd : HasDerivAt (fun q : ℂ ↦ q ^ z) z 1 := by
    simpa using (Complex.hasStrictDerivAt_cpow_const (c := z) Complex.one_mem_slitPlane).hasDerivAt
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun q ↦ ?_
  rw [slope_def_field, Complex.one_cpow, QCalculus.qNumber_def, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- At $p = 0$, $a = 0$, and $b = 0$, the elliptic number $[z]_{0,0;q,0}$ reduces to $[z]_q$. -/
theorem ellipticNumber_zero_params (q z : ℂ) :
    ellipticNumber 0 0 q 0 z = QCalculus.qNumber q z := by
  simp [ellipticNumber_zero_nome, abqNumber_zero_left, bqNumber_def, QCalculus.qNumber_def]

/-- At $p = 0$, $a = 0$, and $b = 0$, the elliptic weight $W_{0,0;q,0}(k)$ reduces to $q^k$. -/
theorem ellipticWeight_zero_params (q k : ℂ) :
    ellipticWeight 0 0 q 0 k = q ^ k := by
  simp [ellipticWeight_zero_nome, abqWeight_zero_left, bqWeight_def]

/-- **Elliptic geometric sum** with leading term $W_{a,b;q,p}(0) = 1$ separated: for
$\lVert p \rVert < 1$, nonzero $a, b, q \in \mathbb{C}$, $\theta_p(q) \ne 0$, $1 \le n$, and
nonvanishing weight denominators for all $k < n$,
$1 + \sum_{k=1}^{n-1} W_{a,b;q,p}(k) = [n]_{a,b;q,p}$. -/
theorem elliptic_geometric_sum {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (hqθ : TauCeti.qTheta p q ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hk : ∀ k < n,
      TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) :
    1 + ∑ k ∈ Finset.Ico 1 n, ellipticWeight a b q p (k : ℂ) =
      ellipticNumber a b q p (n : ℂ) := by
  have hsum := sum_ellipticWeight_eq_ellipticNumber hp ha hb hq hqθ n hk
  obtain ⟨h01, h02, h03, h04, h05⟩ := hk 0 hn
  have hw0 : ellipticWeight a b q p 0 = 1 := by
    refine ellipticWeight_zero ?_
    simpa [Complex.cpow_neg_one] using
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h01 h02) h03) h04) h05
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.cast_zero, hw0] at hsum
  exact hsum

end GeometricSums

/-! ### Double periodicity (ellipticity) of $[z]_{a,b;q,p}$ and $W_{a,b;q,p}(k)$ -/

section Ellipticity

private lemma cpow_ne_zero' {q : ℂ} (hq : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

private lemma log_ne_zero_of_ne {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : Complex.log q ≠ 0 := by
  intro h
  exact hq1 (by rw [← Complex.exp_log hq0, h, Complex.exp_zero])

private lemma cpow_add_period_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (z : ℂ) :
    q ^ (z + 2 * Real.pi * Complex.I / Complex.log q) = q ^ z := by
  have hlog : Complex.log q ≠ 0 := log_ne_zero_of_ne hq0 hq1
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, mul_add,
    mul_div_cancel₀ _ hlog, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma cpow_add_period_tau {q p : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hp0 : p ≠ 0) (z : ℂ) :
    q ^ (z + Complex.log p / Complex.log q) = p * q ^ z := by
  have hlog : Complex.log q ≠ 0 := log_ne_zero_of_ne hq0 hq1
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, mul_add,
    mul_div_cancel₀ _ hlog, Complex.exp_add, Complex.exp_log hp0, mul_comm]

private lemma theta_mul_nome_inv {p a : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (ha : a ≠ 0) :
    TauCeti.qTheta p (p⁻¹ * a) = -p⁻¹ * a * TauCeti.qTheta p a := by
  simpa [zpow_neg_one] using theta_zpow_mul hp hp0 ha (-1)

/-- Multiplicative nome invariance of $[z]_{a,b;q,p}$ in the parameter $a$: for
$\lVert p \rVert < 1$ and nonzero $p, a, b, q \in \mathbb{C}$,
$[z]_{p a, b; q, p} = [z]_{a, b; q, p}$. -/
theorem ellipticNumber_mul_nome_left {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    ellipticNumber (p * a) b q p z = ellipticNumber a b q p z := by
  have hqz : q ^ z ≠ 0 := cpow_ne_zero' hq z
  have hqzm1 : q ^ (z - 1) ≠ 0 := cpow_ne_zero' hq (z - 1)
  rw [ellipticNumber_def, ellipticNumber_def,
    show p * a * q ^ z = p * (a * q ^ z) by ring,
    show p * a / b = p * (a / b) by ring,
    show p * a * q = p * (a * q) by ring,
    show p * a * q ^ (z - 1) / b = p * (a * q ^ (z - 1) / b) by ring,
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero ha hqz),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero ha hb),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero ha hq),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqzm1) hb)]
  have hqz_eq : q * q ^ (z - 1) = q ^ z := by
    conv_rhs => rw [show z = 1 + (z - 1) by ring, Complex.cpow_add 1 (z - 1) hq, Complex.cpow_one]
  set N := TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
    TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)
  set D := TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
    TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b)
  have hnum : TauCeti.qTheta p (q ^ z) * (-(a * q ^ z)⁻¹ * TauCeti.qTheta p (a * q ^ z)) *
      TauCeti.qTheta p (b * q ^ 2) * (-(a / b)⁻¹ * TauCeti.qTheta p (a / b)) =
      N * (b / (a ^ 2 * q ^ z)) := by
    dsimp only [N]; field_simp [ha, hb, hqz]
  have hden : TauCeti.qTheta p q * (-(a * q)⁻¹ * TauCeti.qTheta p (a * q)) *
      TauCeti.qTheta p (b * q ^ (z + 1)) *
      (-(a * q ^ (z - 1) / b)⁻¹ * TauCeti.qTheta p (a * q ^ (z - 1) / b)) =
      D * (b / (a ^ 2 * q ^ z)) := by
    dsimp only [D]; field_simp [ha, hb, hq, hqzm1, hqz]; rw [← hqz_eq]; ring
  rw [hnum, hden, mul_div_mul_right _ _ (div_ne_zero hb (mul_ne_zero (pow_ne_zero 2 ha) hqz))]

/-- Multiplicative nome invariance of $[z]_{a,b;q,p}$ in the parameter $b$: for
$\lVert p \rVert < 1$ and nonzero $p, a, b, q \in \mathbb{C}$,
$[z]_{a, p b; q, p} = [z]_{a, b; q, p}$. -/
theorem ellipticNumber_mul_nome_second {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    ellipticNumber a (p * b) q p z = ellipticNumber a b q p z := by
  have hqz1 : q ^ (z + 1) ≠ 0 := cpow_ne_zero' hq (z + 1)
  have hqzm1 : q ^ (z - 1) ≠ 0 := cpow_ne_zero' hq (z - 1)
  rw [ellipticNumber_def, ellipticNumber_def,
    show p * b * q ^ 2 = p * (b * q ^ 2) by ring,
    show a / (p * b) = p⁻¹ * (a / b) by field_simp [hp0, hb],
    show p * b * q ^ (z + 1) = p * (b * q ^ (z + 1)) by ring,
    show a * q ^ (z - 1) / (p * b) = p⁻¹ * (a * q ^ (z - 1) / b) by field_simp [hp0, hb],
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb (pow_ne_zero 2 hq)),
    theta_mul_nome_inv hp hp0 (div_ne_zero ha hb),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqz1),
    theta_mul_nome_inv hp hp0 (div_ne_zero (mul_ne_zero ha hqzm1) hb)]
  have hq2 : q ^ 2 * q ^ (z - 1) = q ^ (z + 1) := by
    rw [← Complex.cpow_two, ← Complex.cpow_add _ _ hq]; congr 1; ring
  set N := TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
    TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)
  set D := TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
    TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b)
  have hnum : TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
      (-(b * q ^ 2)⁻¹ * TauCeti.qTheta p (b * q ^ 2)) *
      (-p⁻¹ * (a / b) * TauCeti.qTheta p (a / b)) =
      N * (a / (p * b ^ 2 * q ^ 2)) := by
    dsimp only [N]; field_simp [hp0, hb, hq]
  have hden : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
      (-(b * q ^ (z + 1))⁻¹ * TauCeti.qTheta p (b * q ^ (z + 1))) *
      (-p⁻¹ * (a * q ^ (z - 1) / b) * TauCeti.qTheta p (a * q ^ (z - 1) / b)) =
      D * (a / (p * b ^ 2 * q ^ 2)) := by
    dsimp only [D]; field_simp [hp0, hb, hq, hqz1]; rw [← hq2]; ring
  rw [hnum, hden, mul_div_mul_right _ _
    (div_ne_zero ha (mul_ne_zero (mul_ne_zero hp0 (pow_ne_zero 2 hb)) (pow_ne_zero 2 hq)))]

private lemma prod5_scale_div {t1 t2 t3 t4 t5 b1 b2 b3 b4 b5 s1 s2 s3 s4 s5 u1 u2 u3 u4 u5 c : ℂ}
    (hc : c ≠ 0) (hnum : s1 * s2 * s3 * s4 * s5 = c) (hden : u1 * u2 * u3 * u4 * u5 = c) :
    ((s1 * t1) * (s2 * t2) * (s3 * t3) * (s4 * t4) * (s5 * t5)) /
        ((u1 * b1) * (u2 * b2) * (u3 * b3) * (u4 * b4) * (u5 * b5)) =
      (t1 * t2 * t3 * t4 * t5) / (b1 * b2 * b3 * b4 * b5) := by
  rw [show (s1 * t1) * (s2 * t2) * (s3 * t3) * (s4 * t4) * (s5 * t5) =
      (t1 * t2 * t3 * t4 * t5) * (s1 * s2 * s3 * s4 * s5) by ring,
    show (u1 * b1) * (u2 * b2) * (u3 * b3) * (u4 * b4) * (u5 * b5) =
      (b1 * b2 * b3 * b4 * b5) * (u1 * u2 * u3 * u4 * u5) by ring,
    hnum, hden, mul_div_mul_right _ _ hc]

/-- Multiplicative nome invariance of $W_{a,b;q,p}(k)$ in the parameter $a$: for
$\lVert p \rVert < 1$ and nonzero $p, a, b, q \in \mathbb{C}$,
$W_{p a, b; q, p}(k) = W_{a, b; q, p}(k)$. -/
theorem ellipticWeight_mul_nome_left {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (k : ℂ) :
    ellipticWeight (p * a) b q p k = ellipticWeight a b q p k := by
  have hq2k1 : q ^ (2 * k + 1) ≠ 0 := cpow_ne_zero' hq (2 * k + 1)
  have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero' hq (k - 1)
  have hqk : q ^ k ≠ 0 := cpow_ne_zero' hq k
  rw [ellipticWeight_def, ellipticWeight_def,
    show p * a * q ^ (2 * k + 1) = p * (a * q ^ (2 * k + 1)) by ring,
    show p * a * q⁻¹ / b = p * (a * q⁻¹ / b) by ring,
    show p * a / b = p * (a / b) by ring,
    show p * a * q = p * (a * q) by ring,
    show p * a * q ^ (k - 1) / b = p * (a * q ^ (k - 1) / b) by ring,
    show p * a * q ^ k / b = p * (a * q ^ k / b) by ring,
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero ha hq2k1),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha (inv_ne_zero hq)) hb),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero ha hb),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero ha hq),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqkm1) hb),
    TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqk) hb)]
  have hqpow : q ^ 2 * q ^ (k - 1) * q ^ k = q ^ (2 * k + 1) := by
    rw [← Complex.cpow_two, mul_assoc, ← Complex.cpow_add (k - 1) k hq,
      ← Complex.cpow_add _ _ hq]
    congr 1; ring
  congr 1
  simpa only [one_mul] using prod5_scale_div
    (c := -(b ^ 2 * q / (a ^ 3 * q ^ (2 * k + 1))))
    (s1 := -(a * q ^ (2 * k + 1))⁻¹) (s2 := 1) (s3 := 1)
    (s4 := -(a * q⁻¹ / b)⁻¹) (s5 := -(a / b)⁻¹)
    (u1 := -(a * q)⁻¹) (u2 := 1) (u3 := 1)
    (u4 := -(a * q ^ (k - 1) / b)⁻¹) (u5 := -(a * q ^ k / b)⁻¹)
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hq)
      (mul_ne_zero (pow_ne_zero 3 ha) hq2k1)))
    (by field_simp [ha, hb, hq, hq2k1])
    (by rw [← hqpow]; field_simp [ha, hb, hq, hqkm1, hqk])

/-- Multiplicative nome invariance of $W_{a,b;q,p}(k)$ in the parameter $b$: for
$\lVert p \rVert < 1$ and nonzero $p, a, b, q \in \mathbb{C}$,
$W_{a, p b; q, p}(k) = W_{a, b; q, p}(k)$. -/
theorem ellipticWeight_mul_nome_second {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (k : ℂ) :
    ellipticWeight a (p * b) q p k = ellipticWeight a b q p k := by
  have hqk1 : q ^ (k + 1) ≠ 0 := cpow_ne_zero' hq (k + 1)
  have hqk2 : q ^ (k + 2) ≠ 0 := cpow_ne_zero' hq (k + 2)
  have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero' hq (k - 1)
  have hqk : q ^ k ≠ 0 := cpow_ne_zero' hq k
  rw [ellipticWeight_def, ellipticWeight_def,
    show p * b * q = p * (b * q) by ring,
    show p * b * q ^ 2 = p * (b * q ^ 2) by ring,
    show a * q⁻¹ / (p * b) = p⁻¹ * (a * q⁻¹ / b) by field_simp [hp0, hb],
    show a / (p * b) = p⁻¹ * (a / b) by field_simp [hp0, hb],
    show p * b * q ^ (k + 1) = p * (b * q ^ (k + 1)) by ring,
    show p * b * q ^ (k + 2) = p * (b * q ^ (k + 2)) by ring,
    show a * q ^ (k - 1) / (p * b) = p⁻¹ * (a * q ^ (k - 1) / b) by field_simp [hp0, hb],
    show a * q ^ k / (p * b) = p⁻¹ * (a * q ^ k / b) by field_simp [hp0, hb],
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hq),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb (pow_ne_zero 2 hq)),
    theta_mul_nome_inv hp hp0 (div_ne_zero (mul_ne_zero ha (inv_ne_zero hq)) hb),
    theta_mul_nome_inv hp hp0 (div_ne_zero ha hb),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqk1),
    TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqk2),
    theta_mul_nome_inv hp hp0 (div_ne_zero (mul_ne_zero ha hqkm1) hb),
    theta_mul_nome_inv hp hp0 (div_ne_zero (mul_ne_zero ha hqk) hb)]
  have hqpow : q ^ 4 * q ^ (k - 1) * q ^ k = q ^ (k + 1) * q ^ (k + 2) := by
    rw [show q ^ 4 = q ^ (4 : ℂ) by norm_cast, mul_assoc, ← Complex.cpow_add (k - 1) k hq,
      ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1; ring
  congr 1
  simpa only [one_mul, mul_assoc] using prod5_scale_div
    (c := a ^ 2 / (p ^ 2 * b ^ 4 * q ^ 4))
    (s1 := 1) (s2 := -(b * q)⁻¹) (s3 := -(b * q ^ 2)⁻¹)
    (s4 := -p⁻¹ * (a * q⁻¹ / b)) (s5 := -p⁻¹ * (a / b))
    (u1 := 1) (u2 := -(b * q ^ (k + 1))⁻¹) (u3 := -(b * q ^ (k + 2))⁻¹)
    (u4 := -p⁻¹ * (a * q ^ (k - 1) / b)) (u5 := -p⁻¹ * (a * q ^ k / b))
    (div_ne_zero (pow_ne_zero 2 ha)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp0) (pow_ne_zero 4 hb)) (pow_ne_zero 4 hq)))
    (by field_simp [hp0, hb, hq])
    (by field_simp [hp0, hb, hq, hqk1, hqk2]; linear_combination hqpow)

/-- Double periodicity of $z \mapsto [z]_{a,b;q,p}$ with periods $\omega_1 = 2 \pi i / \log q$ and
$\omega_2 = \log p / \log q$ ($\mathrm{Im}(\omega_2 / \omega_1) > 0$) for $\lVert p \rVert < 1$,
$p \ne 0$, $q \notin \{0, 1\}$, and nonzero $a, b \in \mathbb{C}$. -/
theorem ellipticNumber_elliptic_periods {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (z : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    0 < (ω₂ / ω₁).im ∧
      ellipticNumber a b q p (z + ω₁) = ellipticNumber a b q p z ∧
      ellipticNumber a b q p (z + ω₂) = ellipticNumber a b q p z := by
  dsimp only
  have hlogq : Complex.log q ≠ 0 := log_ne_zero_of_ne hq0 hq1
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : (Complex.log p / Complex.log q) /
        (2 * Real.pi * Complex.I / Complex.log q) =
        (-(Complex.I / (2 * Real.pi : ℂ))) * Complex.log p := by
      field_simp [hlogq, Real.pi_ne_zero, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hdiv, Complex.mul_im]
    have hre : (-(Complex.I / (2 * Real.pi : ℂ))).re = 0 := by simp [div_eq_mul_inv]
    have him : (-(Complex.I / (2 * Real.pi : ℂ))).im = -(2 * Real.pi)⁻¹ := by
      simp [div_eq_mul_inv]
    rw [hre, him, zero_mul, zero_add, Complex.log_re,
      show -(2 * Real.pi)⁻¹ * Real.log ‖p‖ = -Real.log ‖p‖ / (2 * Real.pi) by ring]
    exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hp0) hp)) Real.two_pi_pos
  · set ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    rw [ellipticNumber_def, ellipticNumber_def, cpow_add_period_one hq0 hq1 z,
      show z + ω₁ + 1 = (z + 1) + ω₁ by ring, cpow_add_period_one hq0 hq1 (z + 1),
      show z + ω₁ - 1 = (z - 1) + ω₁ by ring, cpow_add_period_one hq0 hq1 (z - 1)]
  · set ω₂ := Complex.log p / Complex.log q
    have hqz : q ^ z ≠ 0 := cpow_ne_zero' hq0 z
    have hqz1 : q ^ (z + 1) ≠ 0 := cpow_ne_zero' hq0 (z + 1)
    have hqzm1 : q ^ (z - 1) ≠ 0 := cpow_ne_zero' hq0 (z - 1)
    rw [ellipticNumber_def, ellipticNumber_def, cpow_add_period_tau hq0 hq1 hp0 z,
      show z + ω₂ + 1 = (z + 1) + ω₂ by ring, cpow_add_period_tau hq0 hq1 hp0 (z + 1),
      show z + ω₂ - 1 = (z - 1) + ω₂ by ring, cpow_add_period_tau hq0 hq1 hp0 (z - 1),
      show a * (p * q ^ z) = p * (a * q ^ z) by ring,
      show b * (p * q ^ (z + 1)) = p * (b * q ^ (z + 1)) by ring,
      show a * (p * q ^ (z - 1)) / b = p * (a * q ^ (z - 1) / b) by ring,
      TauCeti.qTheta_mul_left hp hp0 hqz,
      TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero ha hqz),
      TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqz1),
      TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqzm1) hb)]
    have hqpow : q ^ (z + 1) * q ^ (z - 1) = (q ^ z) ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]; congr 1; ring
    set N := TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
      TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)
    set D := TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
      TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b)
    have hnum : (-(q ^ z)⁻¹ * TauCeti.qTheta p (q ^ z)) *
        (-(a * q ^ z)⁻¹ * TauCeti.qTheta p (a * q ^ z)) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) =
        N * (a * (q ^ z) ^ 2)⁻¹ := by
      dsimp only [N]; field_simp [ha, hqz]
    have hden_fac : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
        (-(b * q ^ (z + 1))⁻¹ * TauCeti.qTheta p (b * q ^ (z + 1))) *
        (-(a * q ^ (z - 1) / b)⁻¹ * TauCeti.qTheta p (a * q ^ (z - 1) / b)) =
        D * (-(b * q ^ (z + 1))⁻¹ * (-(a * q ^ (z - 1) / b)⁻¹)) := by
      dsimp only [D]; ring
    have hden_sc : -(b * q ^ (z + 1))⁻¹ * (-(a * q ^ (z - 1) / b)⁻¹) = (a * (q ^ z) ^ 2)⁻¹ := by
      field_simp [ha, hb, hqz1, hqzm1, hqz]
      exact hqpow.symm
    rw [hnum, hden_fac, hden_sc,
      mul_div_mul_right _ _ (inv_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hqz)))]

/-- Double periodicity of $\alpha \mapsto [z]_{q^\alpha, b; q, p}$ (ellipticity in $\log_q a$) with
periods $2 \pi i / \log q$ and $\log p / \log q$. -/
theorem ellipticNumber_logA_elliptic_periods {b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (hb : b ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (α z : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    ellipticNumber (q ^ (α + ω₁)) b q p z = ellipticNumber (q ^ α) b q p z ∧
      ellipticNumber (q ^ (α + ω₂)) b q p z = ellipticNumber (q ^ α) b q p z :=
  ⟨by rw [cpow_add_period_one hq0 hq1 α],
    by rw [cpow_add_period_tau hq0 hq1 hp0 α,
      ellipticNumber_mul_nome_left hp hp0 (cpow_ne_zero' hq0 α) hb hq0 z]⟩

/-- Double periodicity of $\beta \mapsto [z]_{a, q^\beta; q, p}$ (ellipticity in $\log_q b$) with
periods $2 \pi i / \log q$ and $\log p / \log q$. -/
theorem ellipticNumber_logB_elliptic_periods {a q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (β z : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    ellipticNumber a (q ^ (β + ω₁)) q p z = ellipticNumber a (q ^ β) q p z ∧
      ellipticNumber a (q ^ (β + ω₂)) q p z = ellipticNumber a (q ^ β) q p z :=
  ⟨by rw [cpow_add_period_one hq0 hq1 β],
    by rw [cpow_add_period_tau hq0 hq1 hp0 β,
      ellipticNumber_mul_nome_second hp hp0 ha (cpow_ne_zero' hq0 β) hq0 z]⟩

/-- Double periodicity of $k \mapsto W_{a,b;q,p}(k)$ with periods $\omega_1 = 2 \pi i / \log q$ and
$\omega_2 = \log p / \log q$. -/
theorem ellipticWeight_elliptic_periods {a b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (k : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    ellipticWeight a b q p (k + ω₁) = ellipticWeight a b q p k ∧
      ellipticWeight a b q p (k + ω₂) = ellipticWeight a b q p k := by
  dsimp only
  refine ⟨?_, ?_⟩
  · set ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    have h2w : q ^ (2 * (k + ω₁) + 1) = q ^ (2 * k + 1) := by
      rw [show 2 * (k + ω₁) + 1 = ((2 * k + 1) + ω₁) + ω₁ by ring,
        cpow_add_period_one hq0 hq1, cpow_add_period_one hq0 hq1]
    rw [ellipticWeight_def, ellipticWeight_def, h2w,
      show k + ω₁ + 1 = (k + 1) + ω₁ by ring, cpow_add_period_one hq0 hq1 (k + 1),
      show k + ω₁ + 2 = (k + 2) + ω₁ by ring, cpow_add_period_one hq0 hq1 (k + 2),
      show k + ω₁ - 1 = (k - 1) + ω₁ by ring, cpow_add_period_one hq0 hq1 (k - 1),
      cpow_add_period_one hq0 hq1 k]
  · set ω₂ := Complex.log p / Complex.log q
    have hq2k1 : q ^ (2 * k + 1) ≠ 0 := cpow_ne_zero' hq0 (2 * k + 1)
    have hqk1 : q ^ (k + 1) ≠ 0 := cpow_ne_zero' hq0 (k + 1)
    have hqk2 : q ^ (k + 2) ≠ 0 := cpow_ne_zero' hq0 (k + 2)
    have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero' hq0 (k - 1)
    have hqk : q ^ k ≠ 0 := cpow_ne_zero' hq0 k
    have h2w : q ^ (2 * (k + ω₂) + 1) = p ^ (2 : ℤ) * q ^ (2 * k + 1) := by
      rw [show 2 * (k + ω₂) + 1 = ((2 * k + 1) + ω₂) + ω₂ by ring,
        cpow_add_period_tau hq0 hq1 hp0, cpow_add_period_tau hq0 hq1 hp0, zpow_two]; ring
    have hth2 : TauCeti.qTheta p (p ^ (2 : ℤ) * (a * q ^ (2 * k + 1))) =
        p⁻¹ * (a * q ^ (2 * k + 1)) ^ (-2 : ℤ) * TauCeti.qTheta p (a * q ^ (2 * k + 1)) := by
      simpa using theta_zpow_mul hp hp0 (mul_ne_zero ha hq2k1) 2
    rw [ellipticWeight_def, ellipticWeight_def, h2w,
      show a * (p ^ (2 : ℤ) * q ^ (2 * k + 1)) = p ^ (2 : ℤ) * (a * q ^ (2 * k + 1)) by ring,
      hth2,
      show k + ω₂ + 1 = (k + 1) + ω₂ by ring, cpow_add_period_tau hq0 hq1 hp0 (k + 1),
      show k + ω₂ + 2 = (k + 2) + ω₂ by ring, cpow_add_period_tau hq0 hq1 hp0 (k + 2),
      show k + ω₂ - 1 = (k - 1) + ω₂ by ring, cpow_add_period_tau hq0 hq1 hp0 (k - 1),
      cpow_add_period_tau hq0 hq1 hp0 k,
      show b * (p * q ^ (k + 1)) = p * (b * q ^ (k + 1)) by ring,
      show b * (p * q ^ (k + 2)) = p * (b * q ^ (k + 2)) by ring,
      show a * (p * q ^ (k - 1)) / b = p * (a * q ^ (k - 1) / b) by ring,
      show a * (p * q ^ k) / b = p * (a * q ^ k / b) by ring,
      TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqk1),
      TauCeti.qTheta_mul_left hp hp0 (mul_ne_zero hb hqk2),
      TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqkm1) hb),
      TauCeti.qTheta_mul_left hp hp0 (div_ne_zero (mul_ne_zero ha hqk) hb)]
    have hqpow : q ^ (k + 1) * q ^ (k + 2) * q ^ (k - 1) * q ^ k = (q ^ (2 * k + 1)) ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
        ← Complex.cpow_add _ _ hq0]
      congr 1; ring
    set N := TauCeti.qTheta p (a * q ^ (2 * k + 1)) * TauCeti.qTheta p (b * q) *
      TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a * q⁻¹ / b) * TauCeti.qTheta p (a / b)
    set D := TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q ^ (k + 1)) *
      TauCeti.qTheta p (b * q ^ (k + 2)) * TauCeti.qTheta p (a * q ^ (k - 1) / b) *
      TauCeti.qTheta p (a * q ^ k / b)
    rw [show (a * q ^ (2 * k + 1)) ^ (-2 : ℤ) = ((a * q ^ (2 * k + 1)) ^ 2)⁻¹ by
      rw [zpow_neg, zpow_two, ← sq]]
    have hden_fac : TauCeti.qTheta p (a * q) *
        (-(b * q ^ (k + 1))⁻¹ * TauCeti.qTheta p (b * q ^ (k + 1))) *
        (-(b * q ^ (k + 2))⁻¹ * TauCeti.qTheta p (b * q ^ (k + 2))) *
        (-(a * q ^ (k - 1) / b)⁻¹ * TauCeti.qTheta p (a * q ^ (k - 1) / b)) *
        (-(a * q ^ k / b)⁻¹ * TauCeti.qTheta p (a * q ^ k / b)) =
        D * (-(b * q ^ (k + 1))⁻¹ * (-(b * q ^ (k + 2))⁻¹) *
          (-(a * q ^ (k - 1) / b)⁻¹) * (-(a * q ^ k / b)⁻¹)) := by
      dsimp only [D]; ring
    have hden_sc : -(b * q ^ (k + 1))⁻¹ * (-(b * q ^ (k + 2))⁻¹) *
        (-(a * q ^ (k - 1) / b)⁻¹) * (-(a * q ^ k / b)⁻¹) =
        (a ^ 2 * (q ^ (2 * k + 1)) ^ 2)⁻¹ := by
      rw [← hqpow]; field_simp [ha, hb, hqk1, hqk2, hqkm1, hqk]
    rw [hden_fac, hden_sc]
    dsimp only [N]
    field_simp [hp0, ha, hq2k1]

/-- Double periodicity of $\alpha \mapsto W_{q^\alpha, b; q, p}(k)$ (ellipticity in $\log_q a$) with
periods $2 \pi i / \log q$ and $\log p / \log q$. -/
theorem ellipticWeight_logA_elliptic_periods {b q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (hb : b ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (α k : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    ellipticWeight (q ^ (α + ω₁)) b q p k = ellipticWeight (q ^ α) b q p k ∧
      ellipticWeight (q ^ (α + ω₂)) b q p k = ellipticWeight (q ^ α) b q p k :=
  ⟨by rw [cpow_add_period_one hq0 hq1 α],
    by rw [cpow_add_period_tau hq0 hq1 hp0 α,
      ellipticWeight_mul_nome_left hp hp0 (cpow_ne_zero' hq0 α) hb hq0 k]⟩

/-- Double periodicity of $\beta \mapsto W_{a, q^\beta; q, p}(k)$ (ellipticity in $\log_q b$) with
periods $2 \pi i / \log q$ and $\log p / \log q$. -/
theorem ellipticWeight_logB_elliptic_periods {a q p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0)
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (β k : ℂ) :
    let ω₁ := 2 * Real.pi * Complex.I / Complex.log q
    let ω₂ := Complex.log p / Complex.log q
    ellipticWeight a (q ^ (β + ω₁)) q p k = ellipticWeight a (q ^ β) q p k ∧
      ellipticWeight a (q ^ (β + ω₂)) q p k = ellipticWeight a (q ^ β) q p k :=
  ⟨by rw [cpow_add_period_one hq0 hq1 β],
    by rw [cpow_add_period_tau hq0 hq1 hp0 β,
      ellipticWeight_mul_nome_second hp hp0 ha (cpow_ne_zero' hq0 β) hq0 k]⟩

private lemma theta_div_cpow {p x q : ℂ} (hx : x ≠ 0) (hq : q ≠ 0) (β : ℂ) :
    TauCeti.qTheta p (x / q ^ β) = -(x / q ^ β) * TauCeti.qTheta p (x⁻¹ * q ^ β) := by
  have h : x / q ^ β = (x⁻¹ * q ^ β)⁻¹ := by rw [mul_inv, inv_inv, div_eq_mul_inv]
  conv_lhs => rw [h]
  rw [theta_inv p (mul_ne_zero (inv_ne_zero hx) (cpow_ne_zero' hq β)), ← h]

private lemma differentiable_cpow_comp {q : ℂ} (hq : q ≠ 0) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ fun w ↦ q ^ f w := by
  have h : (fun w ↦ q ^ f w) = fun w ↦ Complex.exp (Complex.log q * f w) :=
    funext fun w ↦ Complex.cpow_def_of_ne_zero hq (f w)
  rw [h]
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul hf)

private lemma differentiable_qTheta_const_mul_cpow {p q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (α : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun w ↦ TauCeti.qTheta p (α * q ^ f w) := by
  by_cases hα : α = 0
  · simp [hα]
  · exact fun w ↦ ((TauCeti.differentiableOn_qTheta hp).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hα (cpow_ne_zero' hq (f w))))).comp w
      (((differentiable_const α).mul (differentiable_cpow_comp hq hf)) w)

/-- Representation of $z \mapsto [z]_{a,b;q,p}$ for $q \ne 0$ as a balanced order-$2$ theta ratio
`thetaRatio` with parameters $![1, a]$ and $![b q, a q^{-1} / b]$. -/
theorem ellipticNumber_eq_thetaRatio {a b q p : ℂ} (hq : q ≠ 0) (z : ℂ) :
    ellipticNumber a b q p z =
      thetaRatio p q ((TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p q * TauCeti.qTheta p (a * q))) ![1, a] ![b * q, a * q⁻¹ / b] z := by
  have h1 : b * q * q ^ z = b * q ^ (z + 1) := by
    rw [mul_assoc]; conv_rhs => rw [add_comm, Complex.cpow_add 1 z hq, Complex.cpow_one]
  have h2 : a * q⁻¹ / b * q ^ z = a * q ^ (z - 1) / b := by
    conv_rhs => rw [show z - 1 = -1 + z by ring, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
    ring
  rw [ellipticNumber_def, thetaRatio_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_mul, mul_one, h1, h2]
  rw [div_mul_eq_mul_div, div_div]; congr 1 <;> ring

/-- Meromorphy of $w \mapsto [w]_{a,b;q,p}$ everywhere on $\mathbb{C}$ for $\lVert p \rVert < 1$
and $q \ne 0$. -/
theorem ellipticNumber_meromorphicAt {a b q p : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (z : ℂ) :
    MeromorphicAt (fun w ↦ ellipticNumber a b q p w) z := by
  rw [funext fun w : ℂ ↦ ellipticNumber_eq_thetaRatio hq w]
  exact meromorphicAt_thetaRatio hp hq _ _ _ z

/-- Representation of $\alpha \mapsto [z]_{q^\alpha, b; q, p}$ as a balanced order-$2$ theta ratio
`thetaRatio` with parameters $![q^z, b^{-1}]$ and $![q, q^{z-1} / b]$. -/
theorem ellipticNumber_logA_eq_thetaRatio (b q p z α : ℂ) :
    ellipticNumber (q ^ α) b q p z =
      thetaRatio p q ((TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (b * q ^ 2)) /
        (TauCeti.qTheta p q * TauCeti.qTheta p (b * q ^ (z + 1))))
        ![q ^ z, b⁻¹] ![q, q ^ (z - 1) / b] α := by
  rw [ellipticNumber_def, thetaRatio_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]
  rw [show q ^ z * q ^ α = q ^ α * q ^ z by ring, show b⁻¹ * q ^ α = q ^ α / b by ring,
    show q * q ^ α = q ^ α * q by ring,
    show q ^ (z - 1) / b * q ^ α = q ^ α * q ^ (z - 1) / b by ring, div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

/-- Meromorphy of $\alpha \mapsto [z]_{q^\alpha, b; q, p}$ everywhere on $\mathbb{C}$ for
$\lVert p \rVert < 1$ and $q \ne 0$. -/
theorem ellipticNumber_logA_meromorphicAt {b q p : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (z α : ℂ) :
    MeromorphicAt (fun w ↦ ellipticNumber (q ^ w) b q p z) α := by
  rw [funext fun w : ℂ ↦ ellipticNumber_logA_eq_thetaRatio b q p z w]
  exact meromorphicAt_thetaRatio hp hq _ _ _ α

/-- Representation of $\beta \mapsto [z]_{a, q^\beta; q, p}$ for $a \ne 0$ and $q \ne 0$ (via
`theta_inv`) as a balanced order-$2$ theta ratio `thetaRatio` with parameters $![q^2, a^{-1}]$ and
$![q^{z+1}, (a q^{z-1})^{-1}]$. -/
theorem ellipticNumber_logB_eq_thetaRatio {a q p : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (z β : ℂ) :
    ellipticNumber a (q ^ β) q p z =
      thetaRatio p q ((TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z)) /
        (q ^ (z - 1) * TauCeti.qTheta p q * TauCeti.qTheta p (a * q)))
        ![q ^ 2, a⁻¹] ![q ^ (z + 1), (a * q ^ (z - 1))⁻¹] β := by
  have hqβ : q ^ β ≠ 0 := cpow_ne_zero' hq β
  rw [ellipticNumber_def, thetaRatio_def, theta_div_cpow ha hq β,
    theta_div_cpow (mul_ne_zero ha (cpow_ne_zero' hq (z - 1))) hq β]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]
  rw [show q ^ 2 * q ^ β = q ^ β * q ^ 2 by ring,
    show q ^ (z + 1) * q ^ β = q ^ β * q ^ (z + 1) by ring, div_mul_eq_mul_div, div_div]
  conv_rhs => rw [← mul_div_mul_right _ _ (neg_ne_zero.mpr (div_ne_zero ha hqβ))]
  congr 1 <;> ring

/-- Meromorphy of $\beta \mapsto [z]_{a, q^\beta; q, p}$ everywhere on $\mathbb{C}$ for
$\lVert p \rVert < 1$, $a \ne 0$, and $q \ne 0$. -/
theorem ellipticNumber_logB_meromorphicAt {a q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hq : q ≠ 0)
    (z β : ℂ) : MeromorphicAt (fun w ↦ ellipticNumber a (q ^ w) q p z) β := by
  rw [funext fun w : ℂ ↦ ellipticNumber_logB_eq_thetaRatio ha hq z w]
  exact meromorphicAt_thetaRatio hp hq _ _ _ β

/-- Meromorphy of $w \mapsto W_{a,b;q,p}(w)$ everywhere on $\mathbb{C}$ for $\lVert p \rVert < 1$
and $q \ne 0$. -/
theorem ellipticWeight_meromorphicAt {a b q p : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (k : ℂ) :
    MeromorphicAt (fun w ↦ ellipticWeight a b q p w) k := by
  have hnum := ((((differentiable_qTheta_const_mul_cpow hp hq a
      (f := fun w ↦ 2 * w + 1) (by fun_prop)).mul
    (differentiable_const (TauCeti.qTheta p (b * q)))).mul
    (differentiable_const (TauCeti.qTheta p (b * q ^ 2)))).mul
    (differentiable_const (TauCeti.qTheta p (a * q⁻¹ / b)))).mul
    (differentiable_const (TauCeti.qTheta p (a / b))) |>.mul
    (differentiable_cpow_comp hq differentiable_id)
  have hden := ((((differentiable_const (TauCeti.qTheta p (a * q))).mul
    (differentiable_qTheta_const_mul_cpow hp hq b (f := fun w ↦ w + 1) (by fun_prop))).mul
    (differentiable_qTheta_const_mul_cpow hp hq b (f := fun w ↦ w + 2) (by fun_prop))).mul
    (differentiable_qTheta_const_mul_cpow hp hq (a / b) (f := fun w ↦ w - 1) (by fun_prop))).mul
    (differentiable_qTheta_const_mul_cpow hp hq (a / b) differentiable_id)
  refine ((hnum.analyticAt k).meromorphicAt.div (hden.analyticAt k).meromorphicAt).congr
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.div_apply, Pi.mul_apply, id_eq]
  rw [ellipticWeight_def, show a * q ^ (w - 1) / b = (a / b) * q ^ (w - 1) by ring,
    show a * q ^ w / b = (a / b) * q ^ w by ring]
  ring

/-- Representation of $\alpha \mapsto W_{q^\alpha, b; q, p}(k)$ as a balanced order-$3$ theta ratio
`thetaRatio` with parameters $![q^{2k+1}, q^{-1} / b, b^{-1}]$ and
$![q, q^{k-1} / b, q^k / b]$. -/
theorem ellipticWeight_logA_eq_thetaRatio (b q p k α : ℂ) :
    ellipticWeight (q ^ α) b q p k =
      thetaRatio p q ((TauCeti.qTheta p (b * q) * TauCeti.qTheta p (b * q ^ 2) * q ^ k) /
        (TauCeti.qTheta p (b * q ^ (k + 1)) * TauCeti.qTheta p (b * q ^ (k + 2))))
        ![q ^ (2 * k + 1), q⁻¹ / b, b⁻¹] ![q, q ^ (k - 1) / b, q ^ k / b] α := by
  rw [ellipticWeight_def, thetaRatio_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]
  rw [show q ^ (2 * k + 1) * q ^ α = q ^ α * q ^ (2 * k + 1) by ring,
    show q⁻¹ / b * q ^ α = q ^ α * q⁻¹ / b by ring, show b⁻¹ * q ^ α = q ^ α / b by ring,
    show q * q ^ α = q ^ α * q by ring,
    show q ^ (k - 1) / b * q ^ α = q ^ α * q ^ (k - 1) / b by ring,
    show q ^ k / b * q ^ α = q ^ α * q ^ k / b by ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

/-- Meromorphy of $\alpha \mapsto W_{q^\alpha, b; q, p}(k)$ everywhere on $\mathbb{C}$ for
$\lVert p \rVert < 1$ and $q \ne 0$. -/
theorem ellipticWeight_logA_meromorphicAt {b q p : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (k α : ℂ) :
    MeromorphicAt (fun w ↦ ellipticWeight (q ^ w) b q p k) α := by
  rw [funext fun w : ℂ ↦ ellipticWeight_logA_eq_thetaRatio b q p k w]
  exact meromorphicAt_thetaRatio hp hq _ _ _ α

/-- Representation of $\beta \mapsto W_{a, q^\beta; q, p}(k)$ for $a \ne 0$ and $q \ne 0$ (via
`theta_inv`) as a balanced order-$4$ theta ratio `thetaRatio` with parameters
$![q, q^2, (a q^{-1})^{-1}, a^{-1}]$ and $![q^{k+1}, q^{k+2}, (a q^{k-1})^{-1}, (a q^k)^{-1}]$. -/
theorem ellipticWeight_logB_eq_thetaRatio {a q p : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (k β : ℂ) :
    ellipticWeight a (q ^ β) q p k =
      thetaRatio p q (TauCeti.qTheta p (a * q ^ (2 * k + 1)) / (q ^ k * TauCeti.qTheta p (a * q)))
        ![q, q ^ 2, (a * q⁻¹)⁻¹, a⁻¹]
        ![q ^ (k + 1), q ^ (k + 2), (a * q ^ (k - 1))⁻¹, (a * q ^ k)⁻¹] β := by
  have hqβ : q ^ β ≠ 0 := cpow_ne_zero' hq β
  have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero' hq (k - 1)
  have hqinv_mul : q⁻¹ * q ^ k = q ^ (k - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq]; congr 1; ring
  rw [ellipticWeight_def, thetaRatio_def, div_mul_eq_mul_div,
    theta_div_cpow (mul_ne_zero ha (inv_ne_zero hq)) hq β, theta_div_cpow ha hq β,
    theta_div_cpow (mul_ne_zero ha hqkm1) hq β,
    theta_div_cpow (mul_ne_zero ha (cpow_ne_zero' hq k)) hq β]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]
  rw [show q * q ^ β = q ^ β * q by ring, show q ^ 2 * q ^ β = q ^ β * q ^ 2 by ring,
    show q ^ (k + 1) * q ^ β = q ^ β * q ^ (k + 1) by ring,
    show q ^ (k + 2) * q ^ β = q ^ β * q ^ (k + 2) by ring, div_mul_eq_mul_div, div_div]
  conv_rhs =>
    rw [← mul_div_mul_right _ _ (mul_ne_zero hqkm1 (pow_ne_zero 2 (div_ne_zero ha hqβ)))]
  congr 1; · rw [← hqinv_mul]; ring
  · ring

/-- Meromorphy of $\beta \mapsto W_{a, q^\beta; q, p}(k)$ everywhere on $\mathbb{C}$ for
$\lVert p \rVert < 1$, $a \ne 0$, and $q \ne 0$. -/
theorem ellipticWeight_logB_meromorphicAt {a q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hq : q ≠ 0)
    (k β : ℂ) : MeromorphicAt (fun w ↦ ellipticWeight a (q ^ w) q p k) β := by
  rw [funext fun w : ℂ ↦ ellipticWeight_logB_eq_thetaRatio ha hq k w]
  exact meromorphicAt_thetaRatio hp hq _ _ _ β

/-- Canonical Rosengren theta-product normal-form factorization of $z \mapsto [z]_{a,b;q,p}$
obtained from `exists_thetaRatio_of_doubly_periodic`, with coprime zero/pole
parameters ($\forall i\, j,\, \forall m \in \mathbb{Z},\, u_i \ne p^m v_j$). -/
theorem ellipticNumber_exists_thetaRatio {a b q p : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) :
    ∃ (r : ℕ) (c : ℂ) (u v : Fin r → ℂ),
      (∀ i, u i ≠ 0) ∧ (∀ i, v i ≠ 0) ∧ (∏ i, u i = ∏ i, v i) ∧
      (∀ i j, ∀ m : ℤ, u i ≠ p ^ m * v j) ∧
      (∀ z, toMeromorphicNFOn (fun w ↦ ellipticNumber a b q p w) Set.univ z =
        thetaRatio p q c u v z) ∧
      (∀ z, AnalyticAt ℂ (fun w ↦ ellipticNumber a b q p w) z →
        ellipticNumber a b q p z = thetaRatio p q c u v z ∧
          ∏ i, TauCeti.qTheta p (v i * q ^ z) ≠ 0) :=
  exists_thetaRatio_of_doubly_periodic hp₀ hp₁ hq₀ hq₁ (ellipticNumber_meromorphicAt hp₁ hq₀)
    (fun z ↦ (ellipticNumber_elliptic_periods hp₁ (norm_pos_iff.mp hp₀) ha hb hq₀ hq₁ z).2.1)
    (fun z ↦ (ellipticNumber_elliptic_periods hp₁ (norm_pos_iff.mp hp₀) ha hb hq₀ hq₁ z).2.2)

/-- Canonical Rosengren theta-product normal-form factorization of $k \mapsto W_{a,b;q,p}(k)$
obtained from `exists_thetaRatio_of_doubly_periodic`, representing the elliptic
weight in `q ^ k`-coordinates as a balanced coprime theta-product ratio. -/
theorem ellipticWeight_exists_thetaRatio {a b q p : ℂ} (hp₀ : 0 < ‖p‖) (hp₁ : ‖p‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) :
    ∃ (r : ℕ) (c : ℂ) (u v : Fin r → ℂ),
      (∀ i, u i ≠ 0) ∧ (∀ i, v i ≠ 0) ∧ (∏ i, u i = ∏ i, v i) ∧
      (∀ i j, ∀ m : ℤ, u i ≠ p ^ m * v j) ∧
      (∀ k, toMeromorphicNFOn (fun w ↦ ellipticWeight a b q p w) Set.univ k =
        thetaRatio p q c u v k) ∧
      (∀ k, AnalyticAt ℂ (fun w ↦ ellipticWeight a b q p w) k →
        ellipticWeight a b q p k = thetaRatio p q c u v k ∧
          ∏ i, TauCeti.qTheta p (v i * q ^ k) ≠ 0) :=
  exists_thetaRatio_of_doubly_periodic hp₀ hp₁ hq₀ hq₁ (ellipticWeight_meromorphicAt hp₁ hq₀)
    (fun k ↦ (ellipticWeight_elliptic_periods hp₁ (norm_pos_iff.mp hp₀) ha hb hq₀ hq₁ k).1)
    (fun k ↦ (ellipticWeight_elliptic_periods hp₁ (norm_pos_iff.mp hp₀) ha hb hq₀ hq₁ k).2)

end Ellipticity

/-! ### Section 4 telescoping proof and the multi-parameter esoteric elliptic identity -/

section EsotericElliptic

private lemma mul_cpow_eq' {a q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u + v = w) :
    a * q ^ u * q ^ v = a * q ^ w := by
  rw [mul_assoc, ← Complex.cpow_add u v hq, h]

private lemma mul_cpow_one_eq' {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 1 = w) :
    a * q ^ u * q = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 1 hq, Complex.cpow_one]

private lemma mul_cpow_two_eq' {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 2 = w) :
    a * q ^ u * q ^ 2 = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 2 hq, Complex.cpow_two]

private lemma mul_cpow_div_cpow' {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u - v = w) :
    a * q ^ u / (b * q ^ v) = a * q ^ w / b := by
  have hqu : q ^ u = q ^ w * q ^ v := by rw [← Complex.cpow_add w v hq, ← h, sub_add_cancel]
  rw [hqu, ← mul_assoc, mul_div_mul_right _ _ (cpow_ne_zero' hq v)]

private lemma mul_cpow_mul_div_cpow' {a b q : ℂ} (hq : q ≠ 0) {u t v w : ℂ}
    (h : u + t - v = w) : a * q ^ u * q ^ t / (b * q ^ v) = a * q ^ w / b := by
  rw [mul_cpow_eq' hq rfl, mul_cpow_div_cpow' hq h]

private lemma mul_cpow_inv_div_cpow' {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ}
    (h : u - 1 - v = w) : a * q ^ u * q⁻¹ / (b * q ^ v) = a * q ^ w / b := by
  rw [← Complex.cpow_neg_one, mul_cpow_eq' hq rfl,
    mul_cpow_div_cpow' hq (show u + -1 - v = w by rw [← h]; ring)]

/-- Quadratic difference specialization at $x = (gk - g + c)(hk + d)$,
$y = -(gk + c)(hk - h + d)$, and $r = 2ghk + ch + dg$ used in the Section 4 proof. -/
theorem esoteric_quad_rel_step {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hq : q ≠ 0) (c d g h k : ℂ)
    (h1 : TauCeti.qTheta p (b * q ^ (2 * (g * k + c) * (h * k + d) + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ (2 * (g * k + c) * (h * k + d) - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (a * q ^ (2 * (g * k - g + c) * (h * k + d) + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (b * q ^ ((g * k - g + c) * (h * k + d) + 2)) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ ((g * k - g + c) * (h * k + d)) / b) ≠ 0) :
    ellipticNumber a b q p ((g * k - g + c) * (h * k + d)) *
        ellipticNumber (a * q ^ (4 * (g * k + c) * (h * k + d)))
          (b * q ^ (2 * (g * k + c) * (h * k + d))) q p (-(g * k + c) * (h * k - h + d)) -
      ellipticNumber a b q p ((g * k + c) * (h * k + h + d)) *
        ellipticNumber (a * q ^ (4 * (g * k + c) * (h * k + d)))
          (b * q ^ (2 * (g * k + c) * (h * k + d))) q p (-(g * k + g + c) * (h * k + d)) =
      ellipticNumber a b q p (2 * (g * k + c) * (h * k + d)) *
        ellipticNumber (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
          (b * q ^ ((g * k - g + c) * (h * k + d))) q p (2 * g * h * k + c * h + d * g) *
        ellipticWeight (a * q ^ (4 * (g * k + c) * (h * k + d)))
          (b * q ^ (2 * (g * k + c) * (h * k + d))) q p (-(g * k + g + c) * (h * k + d)) := by
  set x := (g * k - g + c) * (h * k + d)
  set y := -(g * k + c) * (h * k - h + d)
  set r := 2 * g * h * k + c * h + d * g
  have h2x : 2 * (g * k - g + c) * (h * k + d) = 2 * x := by dsimp only [x]; ring
  have hs : r + x - y = 2 * (g * k + c) * (h * k + d) := by dsimp only [x, y, r]; ring
  have h2s : 2 * r + 2 * x - 2 * y = 4 * (g * k + c) * (h * k + d) := by
    dsimp only [x, y, r]; ring
  have hxr : x + r = (g * k + c) * (h * k + h + d) := by dsimp only [x, r]; ring
  have hyr : y - r = -(g * k + g + c) * (h * k + d) := by dsimp only [y, r]; ring
  have h := ellipticNumber_quad_rel hp ha hq r x y (by rwa [hs]) (by rwa [hs])
    (by rwa [← h2x]) h4 h5
  rwa [hs, h2s, hxr, hyr, ← h2x] at h

/-- Weight-ratio reduction identity used in the Section 4 proof:
$\frac{W_{a q^{2(gk-g+c)(hk+d)}, b q^{(gk-g+c)(hk+d)}; q, p}((gk+g+c)(hk+d))}
{W_{a q^{2(gk+c)(hk+h+d)}, b q^{(gk+c)(hk+h+d)}; q, p}((gk+c)(hk-h+d))} =
W_{a q^{2(gk-g+c)(hk+d)}, b q^{(gk-g+c)(hk+d)}; q, p}(2ghk + ch + dg)$. -/
theorem esoteric_weight_ratio {a b q p : ℂ} (hq : q ≠ 0) (c d g h k : ℂ)
    (h1 : TauCeti.qTheta p (a * q ^ (2 * (g * k + c) * (h * k + h + d) + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (b * q ^ ((g * k + c) * (h * k + h + d) + 1)) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ ((g * k + c) * (h * k + h + d) + 2)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q ^ ((g * k + c) * (h * k + h + d) - 1) / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ ((g * k + c) * (h * k + h + d)) / b) ≠ 0)
    (hw : ellipticWeight (a * q ^ (2 * (g * k + c) * (h * k + h + d)))
      (b * q ^ ((g * k + c) * (h * k + h + d))) q p ((g * k + c) * (h * k - h + d)) ≠ 0) :
    ellipticWeight (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
        (b * q ^ ((g * k - g + c) * (h * k + d))) q p ((g * k + g + c) * (h * k + d)) /
      ellipticWeight (a * q ^ (2 * (g * k + c) * (h * k + h + d)))
        (b * q ^ ((g * k + c) * (h * k + h + d))) q p ((g * k + c) * (h * k - h + d)) =
      ellipticWeight (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
        (b * q ^ ((g * k - g + c) * (h * k + d))) q p (2 * g * h * k + c * h + d * g) := by
  set x := (g * k - g + c) * (h * k + d)
  set r := 2 * g * h * k + c * h + d * g
  set Y := (g * k + c) * (h * k - h + d)
  set X := (g * k + c) * (h * k + h + d)
  have h2x : 2 * (g * k - g + c) * (h * k + d) = 2 * x := by dsimp only [x]; ring
  have h2X : 2 * (g * k + c) * (h * k + h + d) = 2 * X := by dsimp only [X]; ring
  have hrY : r + Y = (g * k + g + c) * (h * k + d) := by dsimp only [r, Y]; ring
  have hadd := ellipticWeight_add (a := a * q ^ (2 * x)) (b := b * q ^ x) (p := p) hq r Y
    (by rw [mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : 2 * x + (2 * r + 1) = 2 * X + 1)]
        rwa [← h2X])
    (by rw [mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : x + (r + 1) = X + 1)]; exact h2)
    (by rw [mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : x + (r + 2) = X + 2)]; exact h3)
    (by rw [mul_cpow_mul_div_cpow' hq (by dsimp only [x, r, X]; ring : 2 * x + (r - 1) - x = X - 1)]
        exact h4)
    (by rw [mul_cpow_mul_div_cpow' hq (by dsimp only [x, r, X]; ring : 2 * x + r - x = X)]
        exact h5)
  rw [hrY, mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : 2 * x + 2 * r = 2 * X),
    mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : x + r = X)] at hadd
  rw [h2X] at hw
  rw [h2x, h2X, hadd, mul_div_cancel_right₀ _ hw]

/-- **Single-step esoteric telescoping identity** $u_k - v_k = t_k$: for $\lVert p \rVert < 1$,
nonzero $a, b, q \in \mathbb{C}$, $c, d, g, h, k \in \mathbb{C}$, and nonzero cancelled theta
denominator factors of $v_k$,
$[(gk+c)(hk+h+d)]_{a,b;q,p} [(gk+g+c)(hk+d)]_{aq^{2(gk-g+c)(hk+d)}, bq^{(gk-g+c)(hk+d)}; q, p}
- [(gk-g+c)(hk+d)]_{a,b;q,p} [(gk+c)(hk-h+d)]_{aq^{2(gk+c)(hk+h+d)}, bq^{(gk+c)(hk+h+d)}; q, p}
W_{aq^{2(gk-g+c)(hk+d)}, bq^{(gk-g+c)(hk+d)}; q, p}(2ghk+ch+dg)
= [2(gk+c)(hk+d)]_{a,b;q,p} [2ghk+ch+dg]_{aq^{2(gk-g+c)(hk+d)}, bq^{(gk-g+c)(hk+d)}; q, p}$. -/
theorem esoteric_telescope_step {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (c d g h k : ℂ)
    (h1 : TauCeti.qTheta p (b * q ^ ((g * k - g + c) * (h * k + d) + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ ((g * k - g + c) * (h * k + d) - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (a * q ^ (2 * (g * k + c) * (h * k + h + d) + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (b * q ^ ((g * k + c) * (h * k + h + d) + 2)) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ ((g * k + c) * (h * k + h + d)) / b) ≠ 0) :
    ellipticNumber a b q p ((g * k + c) * (h * k + h + d)) *
        ellipticNumber (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
          (b * q ^ ((g * k - g + c) * (h * k + d))) q p ((g * k + g + c) * (h * k + d)) -
      ellipticNumber a b q p ((g * k - g + c) * (h * k + d)) *
        ellipticNumber (a * q ^ (2 * (g * k + c) * (h * k + h + d)))
          (b * q ^ ((g * k + c) * (h * k + h + d))) q p ((g * k + c) * (h * k - h + d)) *
        ellipticWeight (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
          (b * q ^ ((g * k - g + c) * (h * k + d))) q p (2 * g * h * k + c * h + d * g) =
      ellipticNumber a b q p (2 * (g * k + c) * (h * k + d)) *
        ellipticNumber (a * q ^ (2 * (g * k - g + c) * (h * k + d)))
          (b * q ^ ((g * k - g + c) * (h * k + d))) q p (2 * g * h * k + c * h + d * g) := by
  set x := (g * k - g + c) * (h * k + d)
  set X := (g * k + c) * (h * k + h + d)
  set Y := (g * k + c) * (h * k - h + d)
  set Z := (g * k + g + c) * (h * k + d)
  set r := 2 * g * h * k + c * h + d * g
  set S := 2 * (g * k + c) * (h * k + d)
  have h2X : 2 * (g * k + c) * (h * k + h + d) = 2 * X := by dsimp only [X]; ring
  rw [h2X] at h3
  have hqx : q ^ x ≠ 0 := cpow_ne_zero' hq x
  have hqY : q ^ Y ≠ 0 := cpow_ne_zero' hq Y
  have hW := weierstrass_theta_addition_five hp (div_ne_zero ha (pow_ne_zero 2 hb))
    (mul_ne_zero hb (cpow_ne_zero' hq X)) hb (mul_ne_zero hb (cpow_ne_zero' hq S))
    (mul_ne_zero hb hqx)
  have w1 : a / b ^ 2 * (b * q ^ X) * b = a * q ^ X := by field_simp [hb]
  have w2 : b * q ^ X / b = q ^ X := mul_div_cancel_left₀ _ hb
  have w3 : a / b ^ 2 * (b * q ^ S) * (b * q ^ x) = a * q ^ (2 * x + Z) := by
    have hbcancel : a / b ^ 2 * (b * q ^ S) * (b * q ^ x) = a * q ^ S * q ^ x := by field_simp [hb]
    rw [hbcancel, mul_cpow_eq' hq rfl]; congr 2; dsimp only [S, x, Z]; ring
  have w4 : b * q ^ S / (b * q ^ x) = q ^ Z := by
    rw [mul_div_mul_left _ _ hb, ← Complex.cpow_sub _ _ hq]; congr 1; dsimp only [S, x, Z]; ring
  have w5 : a / b ^ 2 * (b * q ^ X) * (b * q ^ x) = a * q ^ (2 * x + r) := by
    have hbcancel : a / b ^ 2 * (b * q ^ X) * (b * q ^ x) = a * q ^ X * q ^ x := by field_simp [hb]
    rw [hbcancel, mul_cpow_eq' hq rfl]; congr 2; dsimp only [X, x, r]; ring
  have w6 : b * q ^ X / (b * q ^ x) = q ^ r := by
    rw [mul_div_mul_left _ _ hb, ← Complex.cpow_sub _ _ hq]; congr 1; dsimp only [X, x, r]; ring
  have w7 : a / b ^ 2 * b * (b * q ^ S) = a * q ^ S := by field_simp [hb]
  have w8 : b * q ^ S / b = q ^ S := mul_div_cancel_left₀ _ hb
  have w9 : a / b ^ 2 * b * (b * q ^ x) = a * q ^ x := by field_simp [hb]
  have w10 : b / (b * q ^ x) = (q ^ x)⁻¹ := by field_simp [hb]
  have w11 : a / b ^ 2 * (b * q ^ X) * (b * q ^ S) = a * q ^ (2 * X + Y) := by
    have hbcancel : a / b ^ 2 * (b * q ^ X) * (b * q ^ S) = a * q ^ X * q ^ S := by field_simp [hb]
    rw [hbcancel, mul_cpow_eq' hq rfl]; congr 2; dsimp only [X, S, Y]; ring
  have w12 : b * q ^ X / (b * q ^ S) = (q ^ Y)⁻¹ := by
    rw [mul_div_mul_left _ _ hb, ← Complex.cpow_sub _ _ hq, ← Complex.cpow_neg]
    congr 1; dsimp only [X, S, Y]; ring
  rw [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    theta_inv p hqx, theta_inv p hqY] at hW
  have hqpow : q ^ S * (q ^ x)⁻¹ * (q ^ Y)⁻¹ = q ^ r := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq,
      ← Complex.cpow_add _ _ hq]
    congr 1; dsimp only [S, x, Y, r]; ring
  have hcore :
      TauCeti.qTheta p (q ^ X) * TauCeti.qTheta p (a * q ^ X) *
          TauCeti.qTheta p (q ^ Z) * TauCeti.qTheta p (a * q ^ (2 * x + Z)) -
        q ^ r * (TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x) *
          TauCeti.qTheta p (q ^ Y) * TauCeti.qTheta p (a * q ^ (2 * X + Y))) =
        TauCeti.qTheta p (q ^ S) * TauCeti.qTheta p (a * q ^ S) *
          TauCeti.qTheta p (q ^ r) * TauCeti.qTheta p (a * q ^ (2 * x + r)) := by
    linear_combination hW + TauCeti.qTheta p (a * q ^ x) * TauCeti.qTheta p (q ^ x) *
      TauCeti.qTheta p (a * q ^ (2 * X + Y)) * TauCeti.qTheta p (q ^ Y) * hqpow
  rw [show 2 * (g * k - g + c) * (h * k + d) = 2 * x by dsimp only [x]; ring, h2X,
    ellipticNumber_def, ellipticNumber_def, ellipticNumber_def, ellipticNumber_def,
    ellipticWeight_def, ellipticNumber_def, ellipticNumber_def,
    mul_cpow_eq' (u := 2 * x) (v := Z) hq rfl, mul_cpow_two_eq' (u := x) hq rfl,
    mul_cpow_div_cpow' hq (by ring : 2 * x - x = x), mul_cpow_one_eq' (u := 2 * x) hq rfl,
    mul_cpow_eq' hq (by dsimp only [x, Z, S]; ring : x + (Z + 1) = S + 1),
    mul_cpow_mul_div_cpow' hq (by dsimp only [x, Z, S]; ring : 2 * x + (Z - 1) - x = S - 1),
    mul_cpow_eq' (u := 2 * X) (v := Y) hq rfl, mul_cpow_two_eq' (u := X) hq rfl,
    mul_cpow_div_cpow' hq (by ring : 2 * X - X = X), mul_cpow_one_eq' (u := 2 * X) hq rfl,
    mul_cpow_eq' hq (by dsimp only [X, Y, S]; ring : X + (Y + 1) = S + 1),
    mul_cpow_mul_div_cpow' hq (by dsimp only [X, Y, S]; ring : 2 * X + (Y - 1) - X = S - 1),
    mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : 2 * x + (2 * r + 1) = 2 * X + 1),
    mul_cpow_one_eq' (u := x) hq rfl,
    mul_cpow_inv_div_cpow' hq (by ring : 2 * x - 1 - x = x - 1),
    mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : x + (r + 1) = X + 1),
    mul_cpow_eq' hq (by dsimp only [x, r, X]; ring : x + (r + 2) = X + 2),
    mul_cpow_mul_div_cpow' hq (by dsimp only [x, r, X]; ring : 2 * x + (r - 1) - x = X - 1),
    mul_cpow_mul_div_cpow' hq (by dsimp only [x, r, X]; ring : 2 * x + r - x = X),
    mul_cpow_eq' (u := 2 * x) (v := r) hq rfl]
  set P := TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) *
    TauCeti.qTheta p (b * q ^ (x + 2)) * TauCeti.qTheta p (a * q ^ x / b)
  set D := TauCeti.qTheta p q ^ 2 * TauCeti.qTheta p (a * q) *
    TauCeti.qTheta p (a * q ^ (2 * x + 1)) * TauCeti.qTheta p (b * q ^ (X + 1)) *
    TauCeti.qTheta p (a * q ^ (X - 1) / b) * TauCeti.qTheta p (b * q ^ (S + 1)) *
    TauCeti.qTheta p (a * q ^ (S - 1) / b)
  set C := TauCeti.qTheta p (b * q ^ (x + 1)) * TauCeti.qTheta p (a * q ^ (x - 1) / b) *
    TauCeti.qTheta p (a * q ^ (2 * X + 1)) * TauCeti.qTheta p (b * q ^ (X + 2)) *
    TauCeti.qTheta p (a * q ^ X / b)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div _ _ (q ^ r), div_mul_div_comm,
    div_mul_div_comm]
  have hu_eq :
      TauCeti.qTheta p (q ^ X) * TauCeti.qTheta p (a * q ^ X) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) *
          (TauCeti.qTheta p (q ^ Z) * TauCeti.qTheta p (a * q ^ (2 * x + Z)) *
            TauCeti.qTheta p (b * q ^ (x + 2)) * TauCeti.qTheta p (a * q ^ x / b)) /
          (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
            TauCeti.qTheta p (b * q ^ (X + 1)) * TauCeti.qTheta p (a * q ^ (X - 1) / b) *
            (TauCeti.qTheta p q * TauCeti.qTheta p (a * q ^ (2 * x + 1)) *
              TauCeti.qTheta p (b * q ^ (S + 1)) * TauCeti.qTheta p (a * q ^ (S - 1) / b))) =
        (P * (TauCeti.qTheta p (q ^ X) * TauCeti.qTheta p (a * q ^ X) *
          TauCeti.qTheta p (q ^ Z) * TauCeti.qTheta p (a * q ^ (2 * x + Z)))) / D := by
    dsimp only [P, D]; congr 1 <;> ring
  have hv_eq :
      TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) *
          (TauCeti.qTheta p (q ^ Y) * TauCeti.qTheta p (a * q ^ (2 * X + Y)) *
            TauCeti.qTheta p (b * q ^ (X + 2)) * TauCeti.qTheta p (a * q ^ X / b)) *
          (TauCeti.qTheta p (a * q ^ (2 * X + 1)) * TauCeti.qTheta p (b * q ^ (x + 1)) *
            TauCeti.qTheta p (b * q ^ (x + 2)) * TauCeti.qTheta p (a * q ^ (x - 1) / b) *
            TauCeti.qTheta p (a * q ^ x / b) * q ^ r) /
          (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
            TauCeti.qTheta p (b * q ^ (x + 1)) * TauCeti.qTheta p (a * q ^ (x - 1) / b) *
            (TauCeti.qTheta p q * TauCeti.qTheta p (a * q ^ (2 * X + 1)) *
              TauCeti.qTheta p (b * q ^ (S + 1)) * TauCeti.qTheta p (a * q ^ (S - 1) / b)) *
            (TauCeti.qTheta p (a * q ^ (2 * x + 1)) * TauCeti.qTheta p (b * q ^ (X + 1)) *
              TauCeti.qTheta p (b * q ^ (X + 2)) * TauCeti.qTheta p (a * q ^ (X - 1) / b) *
              TauCeti.qTheta p (a * q ^ X / b))) =
        (P * (q ^ r * (TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x) *
          TauCeti.qTheta p (q ^ Y) * TauCeti.qTheta p (a * q ^ (2 * X + Y))))) / D := by
    rw [← mul_div_mul_right _ D hC]
    dsimp only [P, D, C]; congr 1 <;> ring
  have ht_eq :
      TauCeti.qTheta p (q ^ S) * TauCeti.qTheta p (a * q ^ S) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) *
          (TauCeti.qTheta p (q ^ r) * TauCeti.qTheta p (a * q ^ (2 * x + r)) *
            TauCeti.qTheta p (b * q ^ (x + 2)) * TauCeti.qTheta p (a * q ^ x / b)) /
          (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
            TauCeti.qTheta p (b * q ^ (S + 1)) * TauCeti.qTheta p (a * q ^ (S - 1) / b) *
            (TauCeti.qTheta p q * TauCeti.qTheta p (a * q ^ (2 * x + 1)) *
              TauCeti.qTheta p (b * q ^ (X + 1)) * TauCeti.qTheta p (a * q ^ (X - 1) / b))) =
        (P * (TauCeti.qTheta p (q ^ S) * TauCeti.qTheta p (a * q ^ S) *
          TauCeti.qTheta p (q ^ r) * TauCeti.qTheta p (a * q ^ (2 * x + r)))) / D := by
    dsimp only [P, D]; congr 1 <;> ring
  rw [hu_eq, hv_eq, ht_eq, ← sub_div, ← mul_sub, hcore]

private lemma prod_ratio_shift_Icc {K : Type*} [Field K] (Z Y Z1 : ℕ → K) (n : ℕ)
    (hY : ∀ j, Y (j + 1) = Z1 j) :
    Z n * (∏ j ∈ Finset.range n, Z j / Z1 j) =
      Z 0 * ∏ j ∈ Finset.Icc 1 n, Z j / Y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos n), ← hY n]
    calc
      Z (n + 1) * ((∏ j ∈ Finset.range n, Z j / Z1 j) * (Z n / Y (n + 1)))
        = (Z n * ∏ j ∈ Finset.range n, Z j / Z1 j) * (Z (n + 1) / Y (n + 1)) := by ring
      _ = (Z 0 * ∏ j ∈ Finset.Icc 1 n, Z j / Y j) * (Z (n + 1) / Y (n + 1)) := by rw [ih]
      _ = _ := by ring

private lemma prod_inv_shift_Icc {K : Type*} [Field K] (W W1 : ℕ → K) (n : ℕ)
    (hW : ∀ j, W (j + 1) = W1 j) :
    ∏ j ∈ Finset.range n, (W1 j)⁻¹ = ∏ j ∈ Finset.Icc 1 n, (W j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, hW n]

private lemma esoteric_abstract_telescoping {K : Type*} [Field K]
    (X0 x0 Z Y Z1 W W1 t : ℕ → K) (t0 x0_z Z_z Y_z W_z : K) (n : ℕ)
    (ht0 : t0 ≠ 0)
    (hx_shift : ∀ j, x0 (j + 1) = X0 j)
    (hY_shift : ∀ j, Y (j + 1) = Z1 j)
    (hW_shift : ∀ j, W (j + 1) = W1 j)
    (hx0 : x0 0 = x0_z) (hZ0 : Z 0 = Z_z) (hY0 : Y 0 = Y_z) (hW0 : W 0 = W_z)
    (hden_Y : ∀ j ∈ Finset.Icc 1 n, Y j ≠ 0)
    (hden_W : ∀ j ∈ Finset.Icc 1 n, W j ≠ 0)
    (hstep : ∀ k ≤ n, X0 k * Z k - x0 k * Y k * W k = t k) :
    ∑ k ∈ Finset.range (n + 1),
        (t k / t0 * (∏ j ∈ Finset.range k, Z j / Z1 j) *
          (∏ j ∈ Finset.range k, (W1 j)⁻¹)) =
      (X0 n * Z_z) / t0 * (∏ j ∈ Finset.Icc 1 n, Z j / Y j) *
          (∏ j ∈ Finset.Icc 1 n, (W j)⁻¹) -
        (x0_z * Y_z) / t0 * W_z := by
  let Q : ℕ → K := fun k ↦
    (∏ j ∈ Finset.range k, Z j / Z1 j) * (∏ j ∈ Finset.range k, (W1 j)⁻¹)
  let U : ℕ → K := fun k ↦ X0 k * Z k * Q k
  let V : ℕ → K := fun k ↦ x0 k * Y k * W k * Q k
  let T : ℕ → K := fun k ↦ t k * Q k
  have hT : ∀ k ≤ n, T k = U k - V k := fun k hk ↦ by
    dsimp only [T, U, V]; rw [← sub_mul, hstep k hk]
  have hV_shift : ∀ k < n, V (k + 1) = U k := fun k hk ↦ by
    have hk_mem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have hY_ne : Z1 k ≠ 0 := hY_shift k ▸ hden_Y (k + 1) hk_mem
    have hW_ne : W1 k ≠ 0 := hW_shift k ▸ hden_W (k + 1) hk_mem
    dsimp only [U, V, Q]
    rw [hx_shift k, hY_shift k, hW_shift k, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hY_ne, hW_ne]
  have htel := euler_telescoping_shift U V T n hT hV_shift
  have hUn : U n = X0 n * Z_z * (∏ j ∈ Finset.Icc 1 n, Z j / Y j) *
      (∏ j ∈ Finset.Icc 1 n, (W j)⁻¹) := by
    dsimp only [U, Q]
    rw [show X0 n * Z n * ((∏ j ∈ Finset.range n, Z j / Z1 j) *
        (∏ j ∈ Finset.range n, (W1 j)⁻¹)) =
      X0 n * (Z n * ∏ j ∈ Finset.range n, Z j / Z1 j) *
        (∏ j ∈ Finset.range n, (W1 j)⁻¹) by ring,
      prod_ratio_shift_Icc Z Y Z1 n hY_shift, prod_inv_shift_Icc W W1 n hW_shift, hZ0]
    ring
  have hV0 : V 0 = x0_z * Y_z * W_z := by
    dsimp only [V, Q]; simp [hx0, hY0, hW0]
  have hdiv : ∑ k ∈ Finset.range (n + 1),
      (t k / t0 * (∏ j ∈ Finset.range k, Z j / Z1 j) *
        (∏ j ∈ Finset.range k, (W1 j)⁻¹)) =
      t0⁻¹ * ∑ k ∈ Finset.range (n + 1), T k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [T, Q]; ring
  rw [hdiv, htel, hUn, hV0]
  field_simp [ht0]

/-- **Esoteric multi-parameter elliptic summation identity**: for $\lVert p \rVert < 1$, nonzero
$a, b, q \in \mathbb{C}$, $c, d, g, h \in \mathbb{C}$, $n \in \mathbb{N}$, nonvanishing denominators
in the identity, and nonvanishing cancelled theta factors in the telescoping step for $k \le n$,
the $(n + 1)$-term elliptic sum evaluates in closed product form. -/
theorem esoteric_elliptic_identity {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (c d g h : ℂ) (n : ℕ)
    (ht0_1 : ellipticNumber a b q p (2 * c * d) ≠ 0)
    (ht0_2 : ellipticNumber (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
      (c * h + d * g) ≠ 0)
    (hden_num : ∀ j ∈ Finset.Icc 1 n,
      ellipticNumber (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d)))
        (b * q ^ ((g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q p
        ((g * (j : ℂ) + c) * (h * (j : ℂ) - h + d)) ≠ 0)
    (hden_wt : ∀ j ∈ Finset.Icc 1 n,
      ellipticWeight (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d)))
        (b * q ^ ((g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q p
        (2 * g * h * (j : ℂ) + c * h + d * g) ≠ 0)
    (hpole : ∀ k ≤ n,
      TauCeti.qTheta p (b * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + h + d) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((g * (k : ℂ) + c) * (h * (k : ℂ) + h + d) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((g * (k : ℂ) + c) * (h * (k : ℂ) + h + d)) / b) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        ((ellipticNumber a b q p (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
            ellipticNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
              (b * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q p
              (2 * g * h * (k : ℂ) + c * h + d * g)) /
          (ellipticNumber a b q p (2 * c * d) *
            ellipticNumber (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
              (c * h + d * g)) *
          (∏ j ∈ Finset.range k,
            ellipticNumber (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d)))
              (b * q ^ ((g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q p
              ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)) /
            ellipticNumber (a * q ^ (2 * (g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d)))
              (b * q ^ ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d))) q p
              ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d))) *
          (∏ j ∈ Finset.range k,
            (ellipticWeight (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d)))
              (b * q ^ ((g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q p
              (2 * g * h * (j : ℂ) + 2 * g * h + c * h + d * g))⁻¹)) =
      (ellipticNumber a b q p ((g * (n : ℂ) + c) * (h * (n : ℂ) + h + d)) *
          ellipticNumber (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
            ((g + c) * d)) /
        (ellipticNumber a b q p (2 * c * d) *
          ellipticNumber (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
            (c * h + d * g)) *
        (∏ j ∈ Finset.Icc 1 n,
          ellipticNumber (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d)))
            (b * q ^ ((g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q p
            ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)) /
          ellipticNumber (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d)))
            (b * q ^ ((g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q p
            ((g * (j : ℂ) + c) * (h * (j : ℂ) - h + d))) *
        (∏ j ∈ Finset.Icc 1 n,
          (ellipticWeight (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d)))
            (b * q ^ ((g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q p
            (2 * g * h * (j : ℂ) + c * h + d * g))⁻¹) -
      (ellipticNumber a b q p ((c - g) * d) *
          ellipticNumber (a * q ^ (2 * c * (h + d))) (b * q ^ (c * (h + d))) q p
            (c * (d - h))) /
        (ellipticNumber a b q p (2 * c * d) *
          ellipticNumber (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
            (c * h + d * g)) *
        ellipticWeight (a * q ^ (2 * (c - g) * d)) (b * q ^ ((c - g) * d)) q p
          (c * h + d * g) := by
  refine esoteric_abstract_telescoping
    (fun k ↦ ellipticNumber a b q p ((g * (k : ℂ) + c) * (h * (k : ℂ) + h + d)))
    (fun k ↦ ellipticNumber a b q p ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
    (fun k ↦ ellipticNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
      (b * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q p
      ((g * (k : ℂ) + g + c) * (h * (k : ℂ) + d)))
    (fun k ↦ ellipticNumber (a * q ^ (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + h + d)))
      (b * q ^ ((g * (k : ℂ) + c) * (h * (k : ℂ) + h + d))) q p
      ((g * (k : ℂ) + c) * (h * (k : ℂ) - h + d)))
    (fun j ↦ ellipticNumber (a * q ^ (2 * (g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d)))
      (b * q ^ ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d))) q p
      ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)))
    (fun k ↦ ellipticWeight (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
      (b * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q p
      (2 * g * h * (k : ℂ) + c * h + d * g))
    (fun j ↦ ellipticWeight (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d)))
      (b * q ^ ((g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q p
      (2 * g * h * (j : ℂ) + 2 * g * h + c * h + d * g))
    (fun k ↦ ellipticNumber a b q p (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
      ellipticNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
        (b * q ^ ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q p
        (2 * g * h * (k : ℂ) + c * h + d * g))
    _ _ _ _ _ n (mul_ne_zero ht0_1 ht0_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hden_num hden_wt ?_
  · intro j; push_cast; congr 1; ring
  · intro j; push_cast; congr 1; (· congr 2; ring); (· congr 2; ring); ring
  · intro j; push_cast; congr 1; (· congr 2; ring); (· congr 2; ring); ring
  · push_cast; congr 1; ring
  · push_cast; congr 1; (· congr 2; ring); (· congr 2; ring); ring
  · push_cast; congr 1; (· congr 2; ring); (· congr 2; ring); ring
  · push_cast; congr 1; (· congr 2; ring); (· congr 2; ring); ring
  · intro k hk
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hpole k hk
    exact esoteric_telescope_step hp ha hb hq c d g h (k : ℂ) hp1 hp2 hp3 hp4 hp5

end EsotericElliptic

/-! ### Concrete joint intended-domain witness -/

section Witness

private lemma qTheta_tenth_ne_zero_of_odd_div {n d : ℕ} (hn : n % 2 = 1) (hd : d % 2 = 1)
    (hnd : n ≠ d) : TauCeti.qTheta (1 / 10 : ℂ) ((n : ℂ) / (d : ℂ)) ≠ 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine (theta_ne_zero_iff (by norm_num) (div_ne_zero hn_ne hd_ne)).mpr fun k hk ↦ ?_
  have hreal : (n : ℝ) / (d : ℝ) = (1 / 10 : ℝ) ^ k := by
    apply Complex.ofReal_inj.mp; push_cast; exact hk
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, one_div, inv_pow] at hreal
    have hnat_r : ((n * 10 ^ m : ℕ) : ℝ) = (d : ℝ) := by
      push_cast; have h10m : (10 : ℝ) ^ m ≠ 0 := by positivity
      have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; linarith
    have hnat : n * 10 ^ m = d := Nat.cast_injective hnat_r
    cases m with
    | zero => exact hnd (by simpa using hnat)
    | succ m =>
      have : d % 2 = 0 := by rw [← hnat, pow_succ, ← mul_assoc]; omega
      omega
  | negSucc m =>
    rw [zpow_negSucc, one_div, inv_pow, inv_inv] at hreal
    have hnat_r : (n : ℝ) = ((d * 10 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast; have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; exact hreal
    have hnat : n = d * 10 ^ (m + 1) := Nat.cast_injective hnat_r
    have : n % 2 = 0 := by rw [hnat, pow_succ, ← mul_assoc]; omega
    omega

private lemma qTheta_tenth_q_pow_ne_zero {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]]
  refine qTheta_tenth_ne_zero_of_odd_div rfl (by simp [Nat.pow_mod]) ?_
  have h3m : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) hm; omega

private lemma qTheta_tenth_c_q_pow_ne_zero {c : ℕ} (hc : c % 2 = 1) (hc1 : 1 < c)
    {z : ℂ} {m : ℕ} (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((c * 3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]; ring]
  refine qTheta_tenth_ne_zero_of_odd_div rfl ?_ ?_
  · have hpow : 3 ^ m % 2 = 1 := by simp [Nat.pow_mod]
    rw [Nat.mul_mod, hc, hpow]
  · have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num); nlinarith

private lemma qTheta_tenth_ab_q_pow_ne_zero {z : ℂ} {m : ℤ} (hz : z = m) :
    TauCeti.qTheta (1 / 10 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ z / (1 / 7 : ℂ)) ≠ 0 := by
  rw [hz, Complex.cpow_intCast]
  cases m with
  | ofNat k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ Int.ofNat k / (1 / 7 : ℂ) =
        ((7 : ℕ) : ℂ) / ((5 * 3 ^ k : ℕ) : ℂ) by
      rw [Int.ofNat_eq_natCast, zpow_natCast]; push_cast; simp [one_div]; ring]
    refine qTheta_tenth_ne_zero_of_odd_div (by norm_num) ?_ ?_
    · have hpow : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq'; have : 5 ∣ 7 := by rw [heq']; exact dvd_mul_right 5 (3 ^ k)
      omega
  | negSucc k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ Int.negSucc k / (1 / 7 : ℂ) =
        ((7 * 3 ^ (k + 1) : ℕ) : ℂ) / ((5 : ℕ) : ℂ) by
      rw [zpow_negSucc]; push_cast; simp [one_div]; ring]
    refine qTheta_tenth_ne_zero_of_odd_div ?_ (by norm_num) ?_
    · have hpow : 3 ^ (k + 1) % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq'
      have h3k : 5 ∣ 3 ^ (k + 1) :=
        (by decide : Nat.Coprime 5 7).dvd_of_dvd_mul_left (heq' ▸ dvd_refl _)
      have hpow5 : 3 ^ (k + 1) % 5 ≠ 0 := by
        induction k with
        | zero => norm_num
        | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
      omega

private lemma witness10_ellipticNumber_ne_zero (m n z : ℕ) (hz : z ≠ 0) :
    ellipticNumber ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (1 / 10) (z : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [ellipticNumber_def,
    mul_cpow_eq' hq (by push_cast; ring : (m : ℂ) + (z : ℂ) = ((m + z : ℕ) : ℂ)),
    mul_cpow_two_eq' hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_div_cpow' hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq' hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq' hq (by push_cast; ring : (n : ℂ) + ((z : ℂ) + 1) = ((n + z + 1 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow' hq
      (by push_cast; ring : (m : ℂ) + ((z : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + z - 1 - n : ℤ) : ℂ))]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (qTheta_tenth_q_pow_ne_zero hz rfl)
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by simpa using qTheta_tenth_q_pow_ne_zero (z := (1 : ℂ)) one_ne_zero (by norm_num))
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))

private lemma witness10_ellipticWeight_ne_zero (m n k : ℕ) :
    ellipticWeight ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (1 / 10) (k : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [ellipticWeight_def,
    mul_cpow_eq' hq (by push_cast; ring : (m : ℂ) + (2 * (k : ℂ) + 1) = ((m + 2 * k + 1 : ℕ) : ℂ)),
    mul_cpow_one_eq' hq (by push_cast; ring : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ)),
    mul_cpow_two_eq' hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_inv_div_cpow' hq
      (by push_cast; ring : (m : ℂ) - 1 - (n : ℂ) = (((m : ℤ) - 1 - n : ℤ) : ℂ)),
    mul_cpow_div_cpow' hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq' hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq' hq (by push_cast; ring : (n : ℂ) + ((k : ℂ) + 1) = ((n + k + 1 : ℕ) : ℂ)),
    mul_cpow_eq' hq (by push_cast; ring : (n : ℂ) + ((k : ℂ) + 2) = ((n + k + 2 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow' hq
      (by push_cast; ring : (m : ℂ) + ((k : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + k - 1 - n : ℤ) : ℂ)),
    mul_cpow_mul_div_cpow' hq
      (by push_cast; ring : (m : ℂ) + (k : ℂ) - (n : ℂ) = (((m : ℤ) + k - n : ℤ) : ℂ))]
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl)
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl)
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl))
      (qTheta_tenth_ab_q_pow_ne_zero rfl)))
    (cpow_ne_zero' hq k)

/-- Concrete intended-domain witness for `esoteric_elliptic_identity` at genuinely nonzero nome
$p = 1/10$ ($\lVert p \rVert < 1$, $p \ne 0$), $q = 1/3$, $a = 1/5$, $b = 1/7$,
$c = d = g = h = 1$, and $n = 2$, establishing simultaneous nonvanishing of all denominators,
intermediate theta factors, and leading closed-form factors. -/
theorem esoteric_elliptic_identity_witness :
    let a : ℂ := 1 / 5
    let b : ℂ := 1 / 7
    let q : ℂ := 1 / 3
    let p : ℂ := 1 / 10
    ‖p‖ < 1 ∧ p ≠ 0 ∧
      ∑ k ∈ Finset.range 3,
          ((ellipticNumber a b q p (2 * ((k : ℂ) + 1) * ((k : ℂ) + 1)) *
              ellipticNumber (a * q ^ (2 * (k : ℂ) * ((k : ℂ) + 1)))
                (b * q ^ ((k : ℂ) * ((k : ℂ) + 1))) q p (2 * (k : ℂ) + 2)) /
            (ellipticNumber a b q p 2 * ellipticNumber a b q p 2) *
            (∏ j ∈ Finset.range k,
              ellipticNumber (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1)))
                (b * q ^ ((j : ℂ) * ((j : ℂ) + 1))) q p (((j : ℂ) + 2) * ((j : ℂ) + 1)) /
              ellipticNumber (a * q ^ (2 * ((j : ℂ) + 2) * ((j : ℂ) + 3)))
                (b * q ^ (((j : ℂ) + 2) * ((j : ℂ) + 3))) q p (((j : ℂ) + 2) * ((j : ℂ) + 1))) *
            (∏ j ∈ Finset.range k,
              (ellipticWeight (a * q ^ (2 * ((j : ℂ) + 1) * ((j : ℂ) + 2)))
                (b * q ^ (((j : ℂ) + 1) * ((j : ℂ) + 2))) q p (2 * (j : ℂ) + 4))⁻¹)) =
        (ellipticNumber a b q p 12 * ellipticNumber a b q p 2) /
          (ellipticNumber a b q p 2 * ellipticNumber a b q p 2) *
          (∏ j ∈ Finset.Icc (1 : ℕ) 2,
            ellipticNumber (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1)))
              (b * q ^ ((j : ℂ) * ((j : ℂ) + 1))) q p (((j : ℂ) + 2) * ((j : ℂ) + 1)) /
            ellipticNumber (a * q ^ (2 * ((j : ℂ) + 1) * ((j : ℂ) + 2)))
              (b * q ^ (((j : ℂ) + 1) * ((j : ℂ) + 2))) q p (((j : ℂ) + 1) * (j : ℂ))) *
          (∏ j ∈ Finset.Icc (1 : ℕ) 2,
            (ellipticWeight (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1)))
              (b * q ^ ((j : ℂ) * ((j : ℂ) + 1))) q p (2 * (j : ℂ) + 2))⁻¹) ∧
      ellipticNumber a b q p 12 ≠ 0 ∧ ellipticNumber a b q p 2 ≠ 0 := by
  have ht2 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 10) 2 ≠ 0 := by
    have h := witness10_ellipticNumber_ne_zero 0 0 2 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one,
      show ((2 : ℕ) : ℂ) = 2 by norm_num] at h
  have ht12 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 10) 12 ≠ 0 := by
    have h := witness10_ellipticNumber_ne_zero 0 0 12 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, mul_one,
      show ((12 : ℕ) : ℂ) = 12 by norm_num] at h
  have hmain := esoteric_elliptic_identity (a := (1 / 5 : ℂ)) (b := (1 / 7 : ℂ))
    (q := (1 / 3 : ℂ)) (p := (1 / 10 : ℂ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1 1 1 1 2
    (by rwa [show (2 : ℂ) * 1 * 1 = 2 by norm_num])
    (by
      rw [show (2 : ℂ) * (1 - 1) * 1 = 0 by norm_num, show (1 - 1 : ℂ) * 1 = 0 by norm_num,
        Complex.cpow_zero, mul_one, mul_one, show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num]
      exact ht2)
    (fun j hj ↦ by
      rcases (by rw [Finset.mem_Icc] at hj; omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [show (2 : ℂ) * (1 * ((1 : ℕ) : ℂ) + 1) * (1 * ((1 : ℕ) : ℂ) + 1 + 1) = ((12 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((1 : ℕ) : ℂ) + 1) * (1 * ((1 : ℕ) : ℂ) + 1 + 1) = ((6 : ℕ) : ℂ) by norm_num,
          show (1 * ((1 : ℕ) : ℂ) + 1) * (1 * ((1 : ℕ) : ℂ) - 1 + 1) = ((2 : ℕ) : ℂ) by norm_num]
        exact witness10_ellipticNumber_ne_zero 12 6 2 (by norm_num)
      · rw [show (2 : ℂ) * (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) + 1 + 1) = ((24 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) + 1 + 1) = ((12 : ℕ) : ℂ) by norm_num,
          show (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) - 1 + 1) = ((6 : ℕ) : ℂ) by norm_num]
        exact witness10_ellipticNumber_ne_zero 24 12 6 (by norm_num))
    (fun j hj ↦ by
      rcases (by rw [Finset.mem_Icc] at hj; omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [show (2 : ℂ) * (1 * ((1 : ℕ) : ℂ) - 1 + 1) * (1 * ((1 : ℕ) : ℂ) + 1) = ((4 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((1 : ℕ) : ℂ) - 1 + 1) * (1 * ((1 : ℕ) : ℂ) + 1) = ((2 : ℕ) : ℂ) by norm_num,
          show (2 : ℂ) * 1 * 1 * ((1 : ℕ) : ℂ) + 1 * 1 + 1 * 1 = ((4 : ℕ) : ℂ) by norm_num]
        exact witness10_ellipticWeight_ne_zero 4 2 4
      · rw [show (2 : ℂ) * (1 * ((2 : ℕ) : ℂ) - 1 + 1) * (1 * ((2 : ℕ) : ℂ) + 1) = ((12 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((2 : ℕ) : ℂ) - 1 + 1) * (1 * ((2 : ℕ) : ℂ) + 1) = ((6 : ℕ) : ℂ) by norm_num,
          show (2 : ℂ) * 1 * 1 * ((2 : ℕ) : ℂ) + 1 * 1 + 1 * 1 = ((6 : ℕ) : ℂ) by norm_num]
        exact witness10_ellipticWeight_ne_zero 12 6 6)
    (fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 1)
          (by norm_num), qTheta_tenth_ab_q_pow_ne_zero (m := -1) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 5) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 4) (by norm_num),
          qTheta_tenth_ab_q_pow_ne_zero (m := 2) (by norm_num)⟩
      · exact ⟨qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 3)
          (by norm_num), qTheta_tenth_ab_q_pow_ne_zero (m := 1) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 13) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 8) (by norm_num),
          qTheta_tenth_ab_q_pow_ne_zero (m := 6) (by norm_num)⟩
      · exact ⟨qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 7)
          (by norm_num), qTheta_tenth_ab_q_pow_ne_zero (m := 5) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 25) (by norm_num),
          qTheta_tenth_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 14) (by norm_num),
          qTheta_tenth_ab_q_pow_ne_zero (m := 12) (by norm_num)⟩)
  refine ⟨by norm_num, by norm_num, ?_, ht12, ht2⟩
  have n11 : (1 : ℂ) + 1 = 2 := by norm_num
  have n21 : (2 : ℂ) + 1 = 3 := by norm_num
  have n31 : (3 : ℂ) + 1 = 4 := by norm_num
  have n34 : (3 : ℂ) * 4 = 12 := by norm_num
  simpa only [Nat.cast_ofNat, one_mul, mul_one, sub_self, zero_mul, mul_zero, sub_add_cancel,
    ellipticNumber_zero, zero_div, sub_zero, Complex.cpow_zero, add_assoc,
    n11, n21, n31, n34] using hmain

end Witness

end Papers.arxiv_2310_20219
