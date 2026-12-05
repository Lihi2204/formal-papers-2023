module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pishtiwan Othman Sabir, Ravi P. Agarwal,
   Shabaz Jalil MohammedFaeq, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, Thabet Abdeljawad,
   "Hankel determinant for a general subclass of m-fold symmetric bi-univalent functions defined
   by Ruscheweyh operator", arXiv:2304.11695 (v1), https://arxiv.org/abs/2304.11695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11695.RuscheweyhSubclass

/-!
# Second Hankel Determinant Bounds for $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ (Theorem 2.1)

This module formalizes Section 2's main coefficient-estimation theorem (Theorem 2.1,
`Hankel-Sabir-etal-2023.tex:292-712`), including:

* The structural constants $\omega_1, \omega_2, \omega_3, \omega_4$ (eqs. (2.3)–(2.6)) and the
  threshold $\tau$ (L311).
* The coefficient functions $F_1, F_2, F_3, F_4$ (L457–461) and the quadratic-bivariate maximization
  $F(\mu_1, \mu_2) \le F(1, 1) = K(\rho)$ on $[0, 1]^2$ (eq. (2.26), L486–574).
* The quartic-in-$\rho$ maximization of $K(\rho)$ on $[0, 2]$ across $\beta \in [0, \tau]$ and
  $\beta \in [\tau, 1)$ (Result 1, Result 2, and boundary checks $\rho \in \{0, 2\}$, L584–712).
* The complete proof of Theorem 2.1 (`norm_hankelDet_mFold_le_of_isRuscheweyhMFoldBiUnivalent`).

## Main declarations

* `Papers.arxiv_2304_11695.omega1`, `Papers.arxiv_2304_11695.omega2`,
  `Papers.arxiv_2304_11695.omega3`, `Papers.arxiv_2304_11695.omega4`: structural weights
  (eqs. (2.3)–(2.6)).
* `Papers.arxiv_2304_11695.tauThreshold`: threshold $\tau$ separating the two regimes (L311).
* `Papers.arxiv_2304_11695.thm2_1Branch1`, `Papers.arxiv_2304_11695.thm2_1Branch2`: the two
  piecewise upper bounds in Theorem 2.1 (L298, L300).
* `Papers.arxiv_2304_11695.norm_hankelDet_mFold_le_of_isRuscheweyhMFoldBiUnivalent`: Theorem 2.1.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_11695

/-! ### Structural constants $\omega_1, \omega_2, \omega_3, \omega_4$ and threshold $\tau$ -/

section StructuralConstants

/-- First structural weight $\omega_1(m, \lambda, \gamma)$ (eq. (2.3)). -/
@[expose] def omega1 (m : ℕ) (lam : ℝ) (gam : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
    (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1)

/-- Second structural weight $\omega_2(m, \lambda, \gamma)$ (eq. (2.4)). -/
@[expose] def omega2 (m : ℕ) (lam : ℝ) (gam : ℕ) : ℝ :=
  (m : ℝ) * ((gam + 1 : ℕ) : ℝ) * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
    ((m : ℝ) * lam + 1) ^ 2 * (2 * (m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1)

/-- Third structural weight $\omega_3(m, \lambda, \gamma)$ (eq. (2.5)). -/
@[expose] def omega3 (m : ℕ) (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 3 *
    (2 * (m : ℝ) * lam + 1) ^ 2

/-- Fourth structural weight $\omega_4(m, \lambda, \gamma)$ (eq. (2.6)). -/
@[expose] def omega4 (m : ℕ) (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 *
    (3 * (m : ℝ) * lam + 1)

/-- Critical threshold $\tau(m, \lambda, \gamma)$ separating the two upper-bound regimes. -/
@[expose] noncomputable def tauThreshold (m : ℕ) (lam : ℝ) (gam : ℕ) : ℝ :=
  1 - (omega2 m lam gam +
      Real.sqrt (omega2 m lam gam ^ 2 + 12 * omega1 m lam gam * omega3 m lam gam)) /
    (2 * omega1 m lam gam)

/-- First branch of the second Hankel determinant upper bound, valid for $\beta \in [0, \tau]$. -/
@[expose] noncomputable def thm2_1Branch1 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta : ℝ) : ℝ :=
  (4 * (1 - beta) ^ 2 / (((gam + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * lam + 1))) *
    (((m + 1 : ℕ) : ℝ) ^ 2 * (1 - beta) ^ 2 /
        (((gam + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * lam + 1) ^ 3) +
      6 / (((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) * (3 * (m : ℝ) * lam + 1)))

/-- Second branch of the second Hankel determinant upper bound, valid for $\beta \in [\tau, 1)$. -/
@[expose] noncomputable def thm2_1Branch2 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta : ℝ) : ℝ :=
  let w1 := omega1 m lam gam
  let w2 := omega2 m lam gam
  let w3 := omega3 m lam gam
  let w4 := omega4 m lam gam
  (4 * (1 - beta) ^ 2 /
      (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * lam + 1) ^ 2)) *
    (4 - (w2 * (1 - beta) + 9 * w3 - 4 * w4) ^ 2 /
      (w4 * (w1 * (1 - beta) ^ 2 - 2 * w2 * (1 - beta) - 12 * w3 + 4 * w4)))

/-- Definitional formula for `omega1`. -/
theorem omega1_def (m : ℕ) (lam : ℝ) (gam : ℕ) :
    omega1 m lam gam =
      ((m + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
        (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1) := rfl

/-- Definitional formula for `omega2`. -/
theorem omega2_def (m : ℕ) (lam : ℝ) (gam : ℕ) :
    omega2 m lam gam =
      (m : ℝ) * ((gam + 1 : ℕ) : ℝ) * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) ^ 2 * (2 * (m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1) := rfl

/-- Definitional formula for `omega3`. -/
theorem omega3_def (m : ℕ) (lam : ℝ) (gam : ℕ) :
    omega3 m lam gam =
      ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 3 *
        (2 * (m : ℝ) * lam + 1) ^ 2 := rfl

/-- Definitional formula for `omega4`. -/
theorem omega4_def (m : ℕ) (lam : ℝ) (gam : ℕ) :
    omega4 m lam gam =
      ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 *
        (3 * (m : ℝ) * lam + 1) := rfl

/-- Definitional formula for `tauThreshold`. -/
theorem tauThreshold_def (m : ℕ) (lam : ℝ) (gam : ℕ) :
    tauThreshold m lam gam =
      1 - (omega2 m lam gam +
          Real.sqrt (omega2 m lam gam ^ 2 + 12 * omega1 m lam gam * omega3 m lam gam)) /
        (2 * omega1 m lam gam) := rfl

/-- Definitional formula for `thm2_1Branch1`. -/
theorem thm2_1Branch1_def (m : ℕ) (lam : ℝ) (gam : ℕ) (beta : ℝ) :
    thm2_1Branch1 m lam gam beta =
      (4 * (1 - beta) ^ 2 / (((gam + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * lam + 1))) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * (1 - beta) ^ 2 /
            (((gam + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * lam + 1) ^ 3) +
          6 / (((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) * (3 * (m : ℝ) * lam + 1))) := rfl

/-- Definitional formula for `thm2_1Branch2`. -/
theorem thm2_1Branch2_def (m : ℕ) (lam : ℝ) (gam : ℕ) (beta : ℝ) :
    thm2_1Branch2 m lam gam beta =
      (4 * (1 - beta) ^ 2 /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * lam + 1) ^ 2)) *
        (4 - (omega2 m lam gam * (1 - beta) + 9 * omega3 m lam gam - 4 * omega4 m lam gam) ^ 2 /
          (omega4 m lam gam *
            (omega1 m lam gam * (1 - beta) ^ 2 - 2 * omega2 m lam gam * (1 - beta) -
              12 * omega3 m lam gam + 4 * omega4 m lam gam))) := rfl

/-- Positivity of `omega1` for `1 ≤ m` and `1 ≤ lam`. -/
theorem omega1_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) :
    0 < omega1 m lam gam := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [omega1_def]; positivity

/-- Positivity of `omega2` for `1 ≤ m` and `1 ≤ lam`. -/
theorem omega2_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) :
    0 < omega2 m lam gam := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [omega2_def]; positivity

/-- Positivity of `omega3` for `1 ≤ m` and `1 ≤ lam`. -/
theorem omega3_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) :
    0 < omega3 m lam gam := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [omega3_def]; positivity

/-- Positivity of `omega4` for `1 ≤ m` and `1 ≤ lam`. -/
theorem omega4_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) :
    0 < omega4 m lam gam := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [omega4_def]; positivity

/-- Structural dominance $9 \omega_3 - 4 \omega_4 > 0$ for all valid parameters. -/
theorem nine_omega3_sub_four_omega4_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) : 0 < 9 * omega3 m lam gam - 4 * omega4 m lam gam := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 1 ≤ (m : ℝ) * lam := by nlinarith
  have hg1 : (0 : ℝ) < ((gam + 1 : ℕ) : ℝ) := by positivity
  have hg : (0 : ℝ) ≤ (gam : ℝ) := by positivity
  rw [omega3_def, omega4_def]
  have hcast2 : ((gam + 2 : ℕ) : ℝ) = (gam : ℝ) + 2 := by push_cast; ring
  have hcast3 : ((gam + 3 : ℕ) : ℝ) = (gam : ℝ) + 3 := by push_cast; ring
  rw [hcast2, hcast3, mul_assoc (2 : ℝ), mul_assoc (3 : ℝ)]
  set x : ℝ := (m : ℝ) * lam
  have hfac :
      9 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * (x + 1) ^ 3 * (2 * x + 1) ^ 2) -
        4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 3) * (x + 1) ^ 4 * (3 * x + 1)) =
      ((gam + 1 : ℕ) : ℝ) ^ 2 * (x + 1) ^ 3 *
        ((gam : ℝ) * (24 * x ^ 2 + 20 * x + 5) + (36 * x ^ 2 + 24 * x + 6)) := by ring
  rw [hfac]
  positivity

/-- The threshold `tauThreshold` is always strictly less than `1`. -/
theorem tauThreshold_lt_one {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) :
    tauThreshold m lam gam < 1 := by
  have hw1 := omega1_pos hm hlam gam
  have hw2 := omega2_pos hm hlam gam
  have hsq : 0 ≤ Real.sqrt (omega2 m lam gam ^ 2 + 12 * omega1 m lam gam * omega3 m lam gam) :=
    Real.sqrt_nonneg _
  rw [tauThreshold_def]
  have hpos : 0 < (omega2 m lam gam +
      Real.sqrt (omega2 m lam gam ^ 2 + 12 * omega1 m lam gam * omega3 m lam gam)) /
    (2 * omega1 m lam gam) := by positivity
  linarith

end StructuralConstants

/-! ### Coefficient functions $F_1, F_2, F_3, F_4$ and maximization on $[0, 1]^2 \times [0, 2]$ -/

section BivariateAndQuarticMax

/-- First bivariate coefficient weight $F_1(\rho)$ (L457). -/
noncomputable def coeffBoundF1 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho : ℝ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - beta) ^ 4 * rho ^ 4 /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((m : ℝ) * lam + 1) ^ 4) +
    3 * (1 - beta) ^ 2 * rho ^ 4 /
      (2 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1)) +
    3 * (1 - beta) ^ 2 * rho * (4 - rho ^ 2) /
      (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1))

/-- Second bivariate coefficient weight $F_2(\rho)$ (L459). -/
noncomputable def coeffBoundF2 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho : ℝ) : ℝ :=
  (m : ℝ) * (1 - beta) ^ 3 * rho ^ 2 * (4 - rho ^ 2) /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 3 * ((gam + 2 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 2 *
        (2 * (m : ℝ) * lam + 1)) +
    3 * (1 - beta) ^ 2 * rho ^ 2 * (4 - rho ^ 2) /
      (2 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1))

/-- Third bivariate coefficient weight $F_3(\rho)$ (L460). -/
noncomputable def coeffBoundF3 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho : ℝ) : ℝ :=
  3 * (1 - beta) ^ 2 * rho ^ 2 * (4 - rho ^ 2) /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1)) -
    3 * (1 - beta) ^ 2 * rho * (4 - rho ^ 2) /
      (2 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1))

/-- Fourth bivariate coefficient weight $F_4(\rho)$ (L461). -/
noncomputable def coeffBoundF4 (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho : ℝ) : ℝ :=
  (1 - beta) ^ 2 * (4 - rho ^ 2) ^ 2 /
    (4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * lam + 1) ^ 2)

/-- Bivariate quadratic form $F(\mu_1, \mu_2)$ on $[0, 1]^2$ (L488). -/
noncomputable def quadFormF (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho mu1 mu2 : ℝ) : ℝ :=
  coeffBoundF1 m lam gam beta rho +
    coeffBoundF2 m lam gam beta rho * (mu1 + mu2) +
    coeffBoundF3 m lam gam beta rho * (mu1 ^ 2 + mu2 ^ 2) +
    coeffBoundF4 m lam gam beta rho * (mu1 + mu2) ^ 2

/-- Boundary maximum function $K(\rho) = F(1, 1) = F_1 + 2(F_2 + F_3) + 4F_4$ (eq. (2.26)). -/
noncomputable def boundaryMaxK (m : ℕ) (lam : ℝ) (gam : ℕ) (beta rho : ℝ) : ℝ :=
  quadFormF m lam gam beta rho 1 1

/-- Nonnegativity of `coeffBoundF1` on $\rho \in [0, 2]$ (L458). -/
theorem coeffBoundF1_nonneg {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    {beta rho : ℝ} (hb1 : beta < 1) (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2) :
    0 ≤ coeffBoundF1 m lam gam beta rho := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b : 0 ≤ 1 - beta := by linarith
  have h4r : 0 ≤ 4 - rho ^ 2 := by nlinarith
  dsimp only [coeffBoundF1]
  positivity

/-- Nonnegativity of `coeffBoundF2` on $\rho \in [0, 2]$ (L459). -/
theorem coeffBoundF2_nonneg {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    {beta rho : ℝ} (hb1 : beta < 1) (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2) :
    0 ≤ coeffBoundF2 m lam gam beta rho := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b : 0 ≤ 1 - beta := by linarith
  have h4r : 0 ≤ 4 - rho ^ 2 := by nlinarith
  dsimp only [coeffBoundF2]
  positivity

/-- Nonpositivity of `coeffBoundF3` on $\rho \in [0, 2]$ (L461). -/
theorem coeffBoundF3_nonpos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    {beta rho : ℝ} (hb1 : beta < 1) (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2) :
    coeffBoundF3 m lam gam beta rho ≤ 0 := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b : 0 ≤ 1 - beta := by linarith
  have h4r : 0 ≤ 4 - rho ^ 2 := by nlinarith
  have hfac : coeffBoundF3 m lam gam beta rho =
      -(3 * (1 - beta) ^ 2 * rho * (2 - rho) * (4 - rho ^ 2) /
        (4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
          ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1))) := by
    have hden : 0 < 4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1) := by positivity
    dsimp only [coeffBoundF3]
    field_simp [hden.ne']
    ring
  rw [hfac]
  have hnum_den : 0 ≤ 3 * (1 - beta) ^ 2 * rho * (2 - rho) * (4 - rho ^ 2) /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1)) := by
    have hr2' : 0 ≤ 2 - rho := by linarith
    positivity
  linarith

/-- Nonnegativity of `coeffBoundF4` on $\rho \in [0, 2]$ (L461). -/
theorem coeffBoundF4_nonneg {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    {beta : ℝ} (hb1 : beta < 1) (rho : ℝ) :
    0 ≤ coeffBoundF4 m lam gam beta rho := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b : 0 ≤ 1 - beta := by linarith
  dsimp only [coeffBoundF4]
  positivity

private lemma coeffBoundF2_add_two_F3_add_four_F4_nonneg {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ) {beta rho : ℝ} (hb1 : beta < 1)
    (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2) :
    0 ≤ coeffBoundF2 m lam gam beta rho + 2 * coeffBoundF3 m lam gam beta rho +
      4 * coeffBoundF4 m lam gam beta rho := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 1 ≤ (m : ℝ) * lam := by nlinarith
  have h1b : 0 ≤ 1 - beta := by linarith
  have h4r : 0 ≤ 4 - rho ^ 2 := by nlinarith
  have hg : (0 : ℝ) ≤ (gam : ℝ) := by positivity
  have hcast2 : ((gam + 2 : ℕ) : ℝ) = (gam : ℝ) + 2 := by push_cast; ring
  have hcast3 : ((gam + 3 : ℕ) : ℝ) = (gam : ℝ) + 3 := by push_cast; ring
  have ht1 : 0 ≤ (m : ℝ) * (1 - beta) ^ 3 * rho ^ 2 * (4 - rho ^ 2) /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 3 * ((gam + 2 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 2 *
        (2 * (m : ℝ) * lam + 1)) := by positivity
  rw [mul_assoc (2 : ℝ)] at ht1
  set x : ℝ := (m : ℝ) * lam
  have hdenA : 0 < ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
      (x + 1) * (3 * x + 1) := by positivity
  have hdenB : 0 < ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2 := by
    positivity
  have hrem :
      coeffBoundF2 m lam gam beta rho + 2 * coeffBoundF3 m lam gam beta rho +
        4 * coeffBoundF4 m lam gam beta rho -
      (m : ℝ) * (1 - beta) ^ 3 * rho ^ 2 * (4 - rho ^ 2) /
        (4 * ((gam + 1 : ℕ) : ℝ) ^ 3 * ((gam + 2 : ℕ) : ℝ) * (x + 1) ^ 2 * (2 * x + 1)) =
      (1 - beta) ^ 2 * (4 - rho ^ 2) *
        (3 * rho * (rho - 1) /
            (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) * (x + 1) * (3 * x + 1)) +
          (4 - rho ^ 2) /
            (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2)) := by
    dsimp only [coeffBoundF2, coeffBoundF3, coeffBoundF4]
    rw [mul_assoc (2 : ℝ), mul_assoc (3 : ℝ), hcast2, hcast3]
    field_simp [hdenA.ne', hdenB.ne']
    ring
  have hbrack : 0 ≤
      3 * rho * (rho - 1) /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) * (x + 1) * (3 * x + 1)) +
        (4 - rho ^ 2) /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2) := by
    by_cases hr1 : 1 ≤ rho
    · have h1 : 0 ≤ 3 * rho * (rho - 1) := by nlinarith
      positivity
    · push Not at hr1
      have hden_cmp :
          ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2 ≤
            4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
              (x + 1) * (3 * x + 1)) := by
        have hg1_sq : 0 ≤ ((gam + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hg2_nonneg : 0 ≤ (gam : ℝ) + 2 := by linarith
        have hinner : ((gam : ℝ) + 2) * (2 * x + 1) ^ 2 ≤
            4 * (((gam : ℝ) + 3) * (x + 1) * (3 * x + 1)) := by
          nlinarith [sq_nonneg x]
        calc ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2
            = ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * (((gam : ℝ) + 2) * (2 * x + 1) ^ 2) := by
                ring
          _ ≤ ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) *
                (4 * (((gam : ℝ) + 3) * (x + 1) * (3 * x + 1))) :=
                mul_le_mul_of_nonneg_left hinner (mul_nonneg hg1_sq hg2_nonneg)
          _ = 4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
                (x + 1) * (3 * x + 1)) := by ring
      have hnum_cmp : 12 * rho * (1 - rho) ≤ 4 - rho ^ 2 := by nlinarith [sq_nonneg (2 * rho - 1)]
      have hquot1 : 12 * rho * (1 - rho) /
          (4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
            (x + 1) * (3 * x + 1))) ≤
          (4 - rho ^ 2) /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hdenB]
        calc 12 * rho * (1 - rho) *
              (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2)
            ≤ (4 - rho ^ 2) *
                (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hnum_cmp hdenB.le
          _ ≤ (4 - rho ^ 2) *
                (4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
                  (x + 1) * (3 * x + 1))) :=
                mul_le_mul_of_nonneg_left hden_cmp h4r
      have hscale : 12 * rho * (1 - rho) /
          (4 * (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
            (x + 1) * (3 * x + 1))) =
          -(3 * rho * (rho - 1) /
            (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) *
              (x + 1) * (3 * x + 1))) := by
        field_simp [hdenA.ne']; ring
      linarith
  have hprod_nonneg : 0 ≤ (1 - beta) ^ 2 * (4 - rho ^ 2) *
      (3 * rho * (rho - 1) /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) * ((gam : ℝ) + 3) * (x + 1) * (3 * x + 1)) +
        (4 - rho ^ 2) /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam : ℝ) + 2) ^ 2 * (2 * x + 1) ^ 2)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) h4r) hbrack
  linarith

/-- **Bivariate maximum on $[0, 1]^2$ (`Hankel-Sabir-etal-2023.tex:486-574`)**:
For every $(\mu_1, \mu_2) \in [0, 1]^2$ and $\rho \in [0, 2]$,
$F(\mu_1, \mu_2) \le F(1, 1) = K(\rho)$. -/
theorem quadFormF_le_boundaryMaxK {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    {beta rho mu1 mu2 : ℝ} (hb1 : beta < 1) (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2)
    (hmu1_0 : 0 ≤ mu1) (hmu1_1 : mu1 ≤ 1) (hmu2_0 : 0 ≤ mu2) (hmu2_1 : mu2 ≤ 1) :
    quadFormF m lam gam beta rho mu1 mu2 ≤ boundaryMaxK m lam gam beta rho := by
  set F1 := coeffBoundF1 m lam gam beta rho
  set F2 := coeffBoundF2 m lam gam beta rho
  set F3 := coeffBoundF3 m lam gam beta rho
  set F4 := coeffBoundF4 m lam gam beta rho
  have hF2 : 0 ≤ F2 := coeffBoundF2_nonneg hm hlam gam hb1 hr0 hr2
  have hF3 : F3 ≤ 0 := coeffBoundF3_nonpos hm hlam gam hb1 hr0 hr2
  have hcomb : 0 ≤ F2 + 2 * F3 + 4 * F4 :=
    coeffBoundF2_add_two_F3_add_four_F4_nonneg hm hlam gam hb1 hr0 hr2
  set s : ℝ := mu1 + mu2
  have hs0 : 0 ≤ s := by linarith
  have hs2 : s ≤ 2 := by linarith
  have hsq_half : F3 * (mu1 ^ 2 + mu2 ^ 2) ≤ F3 * (s ^ 2 / 2) := by
    have hdiff : 0 ≤ (mu1 ^ 2 + mu2 ^ 2) - s ^ 2 / 2 := by
      dsimp only [s]; nlinarith [sq_nonneg (mu1 - mu2)]
    nlinarith
  have hquad_s : F1 + F2 * s + (F3 / 2 + F4) * s ^ 2 ≤ F1 + 2 * F2 + 2 * F3 + 4 * F4 := by
    have hfac : (F1 + 2 * F2 + 2 * F3 + 4 * F4) - (F1 + F2 * s + (F3 / 2 + F4) * s ^ 2) =
        (2 - s) * (F2 + (F3 / 2 + F4) * (2 + s)) := by ring
    have hlin : 0 ≤ F2 + (F3 / 2 + F4) * (2 + s) := by
      by_cases hsign : 0 ≤ F3 / 2 + F4
      · nlinarith
      · push Not at hsign
        nlinarith
    have hprod : 0 ≤ (2 - s) * (F2 + (F3 / 2 + F4) * (2 + s)) :=
      mul_nonneg (by linarith) hlin
    linarith
  have hK : boundaryMaxK m lam gam beta rho = F1 + 2 * F2 + 2 * F3 + 4 * F4 := by
    dsimp only [boundaryMaxK, quadFormF, F1, F2, F3, F4]; ring
  have hF : quadFormF m lam gam beta rho mu1 mu2 =
      F1 + F2 * s + F3 * (mu1 ^ 2 + mu2 ^ 2) + F4 * s ^ 2 := by
    dsimp only [quadFormF, F1, F2, F3, F4, s]
  rw [hF, hK]
  linarith

/-- Expanded quartic polynomial identity for $K(\rho) = F(1, 1)$ (L595–601). -/
theorem boundaryMaxK_eq_quartic {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam) (gam : ℕ)
    (beta rho : ℝ) :
    boundaryMaxK m lam gam beta rho =
      ((1 - beta) ^ 2 /
          (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
            ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1))) *
        ((omega1 m lam gam * (1 - beta) ^ 2 - 2 * omega2 m lam gam * (1 - beta) -
            12 * omega3 m lam gam + 4 * omega4 m lam gam) * rho ^ 4 +
          8 * (omega2 m lam gam * (1 - beta) + 9 * omega3 m lam gam - 4 * omega4 m lam gam) *
            rho ^ 2 +
          64 * omega4 m lam gam) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hden : 0 < 4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 *
      ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 *
      (3 * (m : ℝ) * lam + 1) := by positivity
  dsimp only [boundaryMaxK, quadFormF, coeffBoundF1, coeffBoundF2, coeffBoundF3, coeffBoundF4,
    omega1, omega2, omega3, omega4]
  field_simp [hden.ne']
  ring

/-- Endpoint identity $K(2) = \text{thm2\_1Branch1}$ (L633 / L681). -/
theorem boundaryMaxK_two_eq_thm2_1Branch1 {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) (beta : ℝ) :
    boundaryMaxK m lam gam beta 2 = thm2_1Branch1 m lam gam beta := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hden : 0 < 4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 *
      ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 *
      (3 * (m : ℝ) * lam + 1) := by positivity
  rw [boundaryMaxK_eq_quartic hm hlam gam beta 2, thm2_1Branch1_def, omega1_def, omega2_def,
    omega3_def, omega4_def]
  field_simp [hden.ne']
  ring

/-- **Regime 1 ($\beta \in [0, \tau]$, Result 1 & boundary $\rho \in \{0, 2\}$)**:
$K(\rho) \le \text{thm2\_1Branch1}$ for all $\rho \in [0, 2]$ when $\beta \le \tau$. -/
theorem boundaryMaxK_le_thm2_1Branch1_of_le_tau {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) {beta rho : ℝ} (hb1 : beta < 1) (hbtau : beta ≤ tauThreshold m lam gam)
    (hr0 : 0 ≤ rho) (hr2 : rho ≤ 2) :
    boundaryMaxK m lam gam beta rho ≤ thm2_1Branch1 m lam gam beta := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hw1 := omega1_pos hm hlam gam
  have hw2 := omega2_pos hm hlam gam
  have hw3 := omega3_pos hm hlam gam
  have hw4 := omega4_pos hm hlam gam
  set w1 := omega1 m lam gam
  set w2 := omega2 m lam gam
  set w3 := omega3 m lam gam
  set w4 := omega4 m lam gam
  set u := 1 - beta
  have hu : 0 < u := by linarith
  have hu_tau : (w2 + Real.sqrt (w2 ^ 2 + 12 * w1 * w3)) / (2 * w1) ≤ u := by
    rw [tauThreshold_def] at hbtau; linarith
  have hsqrt_le : Real.sqrt (w2 ^ 2 + 12 * w1 * w3) ≤ 2 * w1 * u - w2 := by
    have hmul : w2 + Real.sqrt (w2 ^ 2 + 12 * w1 * w3) ≤ 2 * w1 * u := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * w1)).mp hu_tau
      linarith
    linarith
  have hquad_u : 0 ≤ w1 * u ^ 2 - w2 * u - 3 * w3 := by
    have hsq_nonneg : 0 ≤ 2 * w1 * u - w2 := (Real.sqrt_nonneg _).trans hsqrt_le
    have hsq : w2 ^ 2 + 12 * w1 * w3 ≤ (2 * w1 * u - w2) ^ 2 := by
      calc w2 ^ 2 + 12 * w1 * w3
          = Real.sqrt (w2 ^ 2 + 12 * w1 * w3) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
        _ ≤ (2 * w1 * u - w2) ^ 2 := by nlinarith [Real.sqrt_nonneg (w2 ^ 2 + 12 * w1 * w3)]
    nlinarith
  set A := w1 * u ^ 2 - 2 * w2 * u - 12 * w3 + 4 * w4
  set B := 8 * (w2 * u + 9 * w3 - 4 * w4)
  set C := 64 * w4
  set t := rho ^ 2
  have ht0 : 0 ≤ t := sq_nonneg rho
  have ht4 : t ≤ 4 := by nlinarith
  have hP_diff : (A * 4 ^ 2 + B * 4 + C) - (A * t ^ 2 + B * t + C) =
      (4 - t) * (A * (4 + t) + B) := by ring
  have hlin_nonneg : 0 ≤ A * (4 + t) + B := by
    by_cases hA : 0 ≤ A
    · have h94 := nine_omega3_sub_four_omega4_pos hm hlam gam
      have hB_pos : 0 < B := by dsimp only [B]; nlinarith
      nlinarith
    · push Not at hA
      have h8AB : 8 * A + B = 8 * (w1 * u ^ 2 - w2 * u - 3 * w3) := by dsimp only [A, B]; ring
      have hpos8 : 0 ≤ 8 * A + B := by rw [h8AB]; linarith
      nlinarith
  have hP_le : A * t ^ 2 + B * t + C ≤ A * 4 ^ 2 + B * 4 + C := by
    have hprod : 0 ≤ (4 - t) * (A * (4 + t) + B) := mul_nonneg (by linarith) hlin_nonneg
    linarith
  rw [← boundaryMaxK_two_eq_thm2_1Branch1 hm hlam gam beta,
    boundaryMaxK_eq_quartic hm hlam gam beta rho,
    boundaryMaxK_eq_quartic hm hlam gam beta 2]
  have hpref : 0 ≤ (1 - beta) ^ 2 /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1)) := by
    positivity
  have h1 : (omega1 m lam gam * (1 - beta) ^ 2 - 2 * omega2 m lam gam * (1 - beta) -
      12 * omega3 m lam gam + 4 * omega4 m lam gam) * rho ^ 4 +
      8 * (omega2 m lam gam * (1 - beta) + 9 * omega3 m lam gam - 4 * omega4 m lam gam) * rho ^ 2 +
      64 * omega4 m lam gam = A * t ^ 2 + B * t + C := by
    dsimp only [A, B, C, t, w1, w2, w3, w4, u]; ring
  have h2 : (omega1 m lam gam * (1 - beta) ^ 2 - 2 * omega2 m lam gam * (1 - beta) -
      12 * omega3 m lam gam + 4 * omega4 m lam gam) * (2 : ℝ) ^ 4 +
      8 * (omega2 m lam gam * (1 - beta) + 9 * omega3 m lam gam - 4 * omega4 m lam gam) *
        (2 : ℝ) ^ 2 +
      64 * omega4 m lam gam = A * 4 ^ 2 + B * 4 + C := by
    dsimp only [A, B, C, w1, w2, w3, w4, u]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hP_le hpref

/-- **Regime 2 ($\beta \in [\tau, 1)$, Result 2 & boundary $\rho \in \{0, 2\}$)**:
$K(\rho) \le \text{thm2\_1Branch2}$ for all $\rho \in [0, 2]$ when $\tau \le \beta < 1$. -/
theorem boundaryMaxK_le_thm2_1Branch2_of_tau_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) {beta rho : ℝ} (hb1 : beta < 1) (htaub : tauThreshold m lam gam ≤ beta) :
    boundaryMaxK m lam gam beta rho ≤ thm2_1Branch2 m lam gam beta := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hw1 := omega1_pos hm hlam gam
  have hw2 := omega2_pos hm hlam gam
  have hw3 := omega3_pos hm hlam gam
  have hw4 := omega4_pos hm hlam gam
  have h94 := nine_omega3_sub_four_omega4_pos hm hlam gam
  set w1 := omega1 m lam gam
  set w2 := omega2 m lam gam
  set w3 := omega3 m lam gam
  set w4 := omega4 m lam gam
  set u := 1 - beta
  have hu : 0 < u := by linarith
  have hu_le : u ≤ (w2 + Real.sqrt (w2 ^ 2 + 12 * w1 * w3)) / (2 * w1) := by
    rw [tauThreshold_def] at htaub; linarith
  have hquad_u : w1 * u ^ 2 - w2 * u - 3 * w3 ≤ 0 := by
    have hmul : 2 * w1 * u - w2 ≤ Real.sqrt (w2 ^ 2 + 12 * w1 * w3) := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * w1)).mp hu_le
      linarith
    by_cases hneg : 2 * w1 * u - w2 ≤ 0
    · nlinarith
    · push Not at hneg
      have hsq : (2 * w1 * u - w2) ^ 2 ≤ w2 ^ 2 + 12 * w1 * w3 := by
        calc (2 * w1 * u - w2) ^ 2
            ≤ Real.sqrt (w2 ^ 2 + 12 * w1 * w3) ^ 2 := by nlinarith
          _ = w2 ^ 2 + 12 * w1 * w3 := Real.sq_sqrt (by positivity)
      nlinarith
  set A := w1 * u ^ 2 - 2 * w2 * u - 12 * w3 + 4 * w4
  set B := 8 * (w2 * u + 9 * w3 - 4 * w4)
  set C := 64 * w4
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have h8AB : 8 * A + B ≤ 0 := by
    have hid : 8 * A + B = 8 * (w1 * u ^ 2 - w2 * u - 3 * w3) := by dsimp only [A, B]; ring
    rw [hid]; linarith
  have hA_neg : A < 0 := by linarith
  set t := rho ^ 2
  have hsq_comp : A * t ^ 2 + B * t + C =
      (C - B ^ 2 / (4 * A)) + A * (t + B / (2 * A)) ^ 2 := by
    field_simp [hA_neg.ne]; ring
  have hP_le : A * t ^ 2 + B * t + C ≤ C - B ^ 2 / (4 * A) := by
    rw [hsq_comp]
    have hterm : A * (t + B / (2 * A)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hA_neg.le (sq_nonneg _)
    linarith
  have hden : 0 < 4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 *
      ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 *
      (3 * (m : ℝ) * lam + 1) := by positivity
  have hpref : 0 ≤ (1 - beta) ^ 2 /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1)) := by
    positivity
  have hrhs_eq :
      ((1 - beta) ^ 2 /
          (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) *
            ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 * (3 * (m : ℝ) * lam + 1))) *
        (C - B ^ 2 / (4 * A)) = thm2_1Branch2 m lam gam beta := by
    rw [thm2_1Branch2_def]
    change _ * (C - B ^ 2 / (4 * A)) =
      (4 * (1 - beta) ^ 2 /
          (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * lam + 1) ^ 2)) *
        (4 - (w2 * (1 - beta) + 9 * w3 - 4 * w4) ^ 2 / (w4 * A))
    dsimp only [B, C, w4, u]
    rw [omega4_def]
    field_simp [hden.ne', hA_neg.ne]
    ring
  rw [boundaryMaxK_eq_quartic hm hlam gam beta rho, ← hrhs_eq]
  have h1 : (omega1 m lam gam * (1 - beta) ^ 2 - 2 * omega2 m lam gam * (1 - beta) -
      12 * omega3 m lam gam + 4 * omega4 m lam gam) * rho ^ 4 +
      8 * (omega2 m lam gam * (1 - beta) + 9 * omega3 m lam gam - 4 * omega4 m lam gam) * rho ^ 2 +
      64 * omega4 m lam gam = A * t ^ 2 + B * t + C := by
    dsimp only [A, B, C, t, w1, w2, w3, w4, u]; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hP_le hpref

end BivariateAndQuarticMax

/-! ### Proof of Theorem 2.1 (`Hankel-Sabir-etal-2023.tex:292-313`) -/

section MainTheorem

private lemma norm_hankelDet_mFold_le_quadFormF_of_im_zero {m : ℕ} {lam : ℝ} {gam : ℕ}
    {beta : ℝ} {f p q : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f)
    (hp : Complex.IsMFoldSymmetricCaratheodory m p)
    (hq : Complex.IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ruscheweyhCombOp m lam gam f z = (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * p z)
    (hq_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w =
        (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * q w)
    (him : (Complex.taylorCoeffZero p m).im = 0)
    (hre : 0 ≤ (Complex.taylorCoeffZero p m).re) :
    ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      boundaryMaxK m lam gam beta (Complex.taylorCoeffZero p m).re := by
  rcases hf with ⟨hm, hlam, hb0, hb1, hf_bi, hre_f, hre_g⟩
  have hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f :=
    ⟨hm, hlam, hb0, hb1, hf_bi, hre_f, hre_g⟩
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b : 0 ≤ 1 - beta := by linarith
  obtain ⟨hqm, hexp⟩ := hankelDet_mFold_eq_of_caratheodory_pair hf hp_eq hq_eq
  have hqm_im : (Complex.taylorCoeffZero q m).im = 0 := by rw [hqm]; simp [him]
  obtain ⟨x, z, hx, hz, hp2, hp3⟩ := exists_mFold_coeff_two_three_of_im_zero hp him
  obtain ⟨y, w, hy, hw, hq2, hq3⟩ := exists_mFold_coeff_two_three_of_im_zero hq hqm_im
  rw [hqm] at hq2 hq3
  set rho : ℝ := (Complex.taylorCoeffZero p m).re
  have hpm_cast : Complex.taylorCoeffZero p m = (rho : ℂ) := Complex.ext rfl him
  have hrho_le2 : rho ≤ 2 := by
    have hnorm := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory
      hp.isNormalizedCaratheodory hm
    rw [hpm_cast, Complex.norm_real, Real.norm_of_nonneg hre] at hnorm
    exact hnorm
  have h4r : 0 ≤ 4 - rho ^ 2 := by nlinarith
  have hp2_q2 : Complex.taylorCoeffZero p (2 * m) - Complex.taylorCoeffZero q (2 * m) =
      (((4 - rho ^ 2 : ℝ) / 2 : ℝ) : ℂ) * (x - y) := by
    have hsub : 2 * (Complex.taylorCoeffZero p (2 * m) - Complex.taylorCoeffZero q (2 * m)) =
        ((4 - rho ^ 2 : ℝ) : ℂ) * (x - y) := by
      calc 2 * (Complex.taylorCoeffZero p (2 * m) - Complex.taylorCoeffZero q (2 * m))
          = (Complex.taylorCoeffZero p m ^ 2 + x * (4 - Complex.taylorCoeffZero p m ^ 2)) -
              ((-Complex.taylorCoeffZero p m) ^ 2 +
                y * (4 - (-Complex.taylorCoeffZero p m) ^ 2)) := by
              linear_combination hp2 - hq2
        _ = (4 - Complex.taylorCoeffZero p m ^ 2) * (x - y) := by ring
        _ = ((4 - rho ^ 2 : ℝ) : ℂ) * (x - y) := by rw [hpm_cast]; push_cast; ring
    push_cast at hsub ⊢
    linear_combination hsub / 2
  have hp3_q3 : Complex.taylorCoeffZero p (3 * m) - Complex.taylorCoeffZero q (3 * m) =
      (((rho ^ 3 / 2 : ℝ) : ℂ)) +
        (((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ)) * (x + y) -
        (((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ)) * (x ^ 2 + y ^ 2) +
        (((4 - rho ^ 2) / 2 : ℝ) : ℂ) *
          (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w) := by
    have hsub : 4 * (Complex.taylorCoeffZero p (3 * m) - Complex.taylorCoeffZero q (3 * m)) =
        2 * Complex.taylorCoeffZero p m ^ 3 +
          2 * (4 - Complex.taylorCoeffZero p m ^ 2) * Complex.taylorCoeffZero p m * (x + y) -
          Complex.taylorCoeffZero p m * (4 - Complex.taylorCoeffZero p m ^ 2) * (x ^ 2 + y ^ 2) +
          2 * (4 - Complex.taylorCoeffZero p m ^ 2) *
            (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w) := by
      calc 4 * (Complex.taylorCoeffZero p (3 * m) - Complex.taylorCoeffZero q (3 * m))
          = (Complex.taylorCoeffZero p m ^ 3 +
              2 * (4 - Complex.taylorCoeffZero p m ^ 2) * Complex.taylorCoeffZero p m * x -
              Complex.taylorCoeffZero p m * (4 - Complex.taylorCoeffZero p m ^ 2) * x ^ 2 +
              2 * (4 - Complex.taylorCoeffZero p m ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z) -
            ((-Complex.taylorCoeffZero p m) ^ 3 +
              2 * (4 - (-Complex.taylorCoeffZero p m) ^ 2) * (-Complex.taylorCoeffZero p m) * y -
              (-Complex.taylorCoeffZero p m) * (4 - (-Complex.taylorCoeffZero p m) ^ 2) * y ^ 2 +
              2 * (4 - (-Complex.taylorCoeffZero p m) ^ 2) * ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w) := by
              linear_combination hp3 - hq3
        _ = _ := by ring
    rw [hpm_cast] at hsub
    push_cast at hsub ⊢
    linear_combination hsub / 4
  set c1 : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - beta) ^ 4 * rho ^ 4 /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((m : ℝ) * lam + 1) ^ 4)
  set c2 : ℝ := (m : ℝ) * (1 - beta) ^ 3 * rho ^ 2 * (4 - rho ^ 2) /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 3 * ((gam + 2 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 2 *
        (2 * (m : ℝ) * lam + 1))
  set c3 : ℝ := 3 * (1 - beta) ^ 2 * rho /
      (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1))
  set c4 : ℝ := (1 - beta) ^ 2 * (4 - rho ^ 2) ^ 2 /
      (4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * lam + 1) ^ 2)
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hc3 : 0 ≤ c3 := by dsimp only [c3]; positivity
  have hc4 : 0 ≤ c4 := by dsimp only [c4]; positivity
  have hdecomp :
      Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
        Complex.taylorCoeffZero f (2 * m + 1) ^ 2 =
      (-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)) +
        ((c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)) +
        (-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
          (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
            (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)) -
        (c4 : ℂ) * (x - y) ^ 2 := by
    have hd1 : ((4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((m : ℝ) * lam + 1) ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hd2 : ((4 * ((gam + 1 : ℕ) : ℝ) ^ 3 * ((gam + 2 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) ^ 2 * (2 * (m : ℝ) * lam + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hd3 : ((((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
        ((m : ℝ) * lam + 1) * (3 * (m : ℝ) * lam + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hd4 : ((4 * ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 *
        (2 * (m : ℝ) * lam + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at hd1 hd2 hd3 hd4
    have ht1 :
        -(((m + 1 : ℕ) : ℂ) ^ 2 * ((1 - beta : ℝ) : ℂ) ^ 4 /
            (4 * ((gam + 1 : ℕ) : ℂ) ^ 4 * ((m : ℂ) * (lam : ℂ) + 1) ^ 4)) *
          (rho : ℂ) ^ 4 = -(c1 : ℂ) := by
      dsimp only [c1]; push_cast; field_simp [hd1]
    have ht2 :
        ((m : ℂ) * ((1 - beta : ℝ) : ℂ) ^ 3 /
            (2 * ((gam + 1 : ℕ) : ℂ) ^ 3 * ((gam + 2 : ℕ) : ℂ) *
              ((m : ℂ) * (lam : ℂ) + 1) ^ 2 * (2 * (m : ℂ) * (lam : ℂ) + 1))) *
          (rho : ℂ) ^ 2 * (((4 - rho ^ 2 : ℝ) / 2 : ℝ) : ℂ) * (x - y) =
        (c2 : ℂ) * (x - y) := by
      dsimp only [c2]; push_cast; field_simp [hd2]; ring
    have ht3 :
        (3 * ((1 - beta : ℝ) : ℂ) ^ 2 /
            (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) * ((gam + 3 : ℕ) : ℂ) *
              ((m : ℂ) * (lam : ℂ) + 1) * (3 * (m : ℂ) * (lam : ℂ) + 1))) *
          (rho : ℂ) = (c3 : ℂ) := by
      dsimp only [c3]; push_cast; field_simp [hd3]
    have ht4 :
        (((1 - beta : ℝ) : ℂ) ^ 2 /
            (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) ^ 2 *
              (2 * (m : ℂ) * (lam : ℂ) + 1) ^ 2)) *
          (((4 - rho ^ 2 : ℝ) / 2 : ℝ) : ℂ) ^ 2 = (c4 : ℂ) := by
      dsimp only [c4]; push_cast; field_simp [hd4]; ring
    rw [hexp, hp2_q2, hp3_q3, hpm_cast]
    calc _ = (-(((m + 1 : ℕ) : ℂ) ^ 2 * ((1 - beta : ℝ) : ℂ) ^ 4 /
            (4 * ((gam + 1 : ℕ) : ℂ) ^ 4 * ((m : ℂ) * (lam : ℂ) + 1) ^ 4)) * (rho : ℂ) ^ 4) +
          (((m : ℂ) * ((1 - beta : ℝ) : ℂ) ^ 3 /
            (2 * ((gam + 1 : ℕ) : ℂ) ^ 3 * ((gam + 2 : ℕ) : ℂ) *
              ((m : ℂ) * (lam : ℂ) + 1) ^ 2 * (2 * (m : ℂ) * (lam : ℂ) + 1))) *
            (rho : ℂ) ^ 2 * (((4 - rho ^ 2 : ℝ) / 2 : ℝ) : ℂ) * (x - y)) +
          ((3 * ((1 - beta : ℝ) : ℂ) ^ 2 /
            (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) * ((gam + 3 : ℕ) : ℂ) *
              ((m : ℂ) * (lam : ℂ) + 1) * (3 * (m : ℂ) * (lam : ℂ) + 1))) * (rho : ℂ)) *
            ((((rho ^ 3 / 2 : ℝ) : ℂ)) +
              (((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ)) * (x + y) -
              (((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ)) * (x ^ 2 + y ^ 2) +
              (((4 - rho ^ 2) / 2 : ℝ) : ℂ) *
                (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)) -
          ((((1 - beta : ℝ) : ℂ) ^ 2 /
            (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) ^ 2 *
              (2 * (m : ℂ) * (lam : ℂ) + 1) ^ 2)) *
            (((4 - rho ^ 2 : ℝ) / 2 : ℝ) : ℂ) ^ 2) * (x - y) ^ 2 := by ring
      _ = _ := by rw [ht1, ht2, ht3, ht4]; ring
  have hB1 : ‖-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)‖ ≤ c1 + c3 * (rho ^ 3 / 2) := by
    calc ‖-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)‖
        ≤ ‖-(c1 : ℂ)‖ + ‖(c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = c1 + c3 * (rho ^ 3 / 2) := by
          simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg, hc1, hc3,
            show 0 ≤ rho ^ 3 / 2 by positivity]
  have hB2 : ‖(c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)‖ ≤
      (c2 + c3 * (rho * (4 - rho ^ 2) / 2)) * (‖x‖ + ‖y‖) := by
    have hxy1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hxy2 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    calc ‖(c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)‖
        ≤ ‖(c2 : ℂ) * (x - y)‖ +
            ‖(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)‖ := norm_add_le _ _
      _ = c2 * ‖x - y‖ + (c3 * (rho * (4 - rho ^ 2) / 2)) * ‖x + y‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg, hc2, hc3,
            show 0 ≤ rho * (4 - rho ^ 2) / 2 by positivity]
      _ ≤ c2 * (‖x‖ + ‖y‖) + (c3 * (rho * (4 - rho ^ 2) / 2)) * (‖x‖ + ‖y‖) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hxy1 hc2)
            (mul_le_mul_of_nonneg_left hxy2 (by positivity))
      _ = (c2 + c3 * (rho * (4 - rho ^ 2) / 2)) * (‖x‖ + ‖y‖) := by ring
  have hB3 : ‖-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
        (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
          (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)‖ ≤
      c3 * ((4 - rho ^ 2) / 2) * 2 +
        (c3 * (rho * (4 - rho ^ 2) / 4) - c3 * ((4 - rho ^ 2) / 2)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg x) hx)
    have h1y : 0 ≤ 1 - ‖y‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg y) hy)
    have hzw : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w‖ ≤
        (1 - ‖x‖ ^ 2) + (1 - ‖y‖ ^ 2) := by
      calc ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w‖
          ≤ ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z‖ + ‖((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w‖ := norm_sub_le _ _
        _ = (1 - ‖x‖ ^ 2) * ‖z‖ + (1 - ‖y‖ ^ 2) * ‖w‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg, h1x, h1y]
        _ ≤ (1 - ‖x‖ ^ 2) * 1 + (1 - ‖y‖ ^ 2) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hz h1x) (mul_le_mul_of_nonneg_left hw h1y)
        _ = (1 - ‖x‖ ^ 2) + (1 - ‖y‖ ^ 2) := by ring
    have hxy_sq : ‖x ^ 2 + y ^ 2‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      calc ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_add_le _ _
        _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_pow, norm_pow]
    calc ‖-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
            (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
              (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)‖
        ≤ ‖-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2)‖ +
            ‖(c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
              (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)‖ := norm_add_le _ _
      _ = c3 * (rho * (4 - rho ^ 2) / 4) * ‖x ^ 2 + y ^ 2‖ +
            c3 * ((4 - rho ^ 2) / 2) *
              ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w‖ := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg, hc3,
            show 0 ≤ rho * (4 - rho ^ 2) / 4 by positivity,
            show 0 ≤ (4 - rho ^ 2) / 2 by positivity]
      _ ≤ c3 * (rho * (4 - rho ^ 2) / 4) * (‖x‖ ^ 2 + ‖y‖ ^ 2) +
            c3 * ((4 - rho ^ 2) / 2) * ((1 - ‖x‖ ^ 2) + (1 - ‖y‖ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hxy_sq (by positivity))
            (mul_le_mul_of_nonneg_left hzw (by positivity))
      _ = c3 * ((4 - rho ^ 2) / 2) * 2 +
            (c3 * (rho * (4 - rho ^ 2) / 4) - c3 * ((4 - rho ^ 2) / 2)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
          ring
  have hB4 : ‖(c4 : ℂ) * (x - y) ^ 2‖ ≤ c4 * (‖x‖ + ‖y‖) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc4]
    have hxy : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hc4
  have hquad_eq :
      (c1 + c3 * (rho ^ 3 / 2)) +
        (c2 + c3 * (rho * (4 - rho ^ 2) / 2)) * (‖x‖ + ‖y‖) +
        (c3 * ((4 - rho ^ 2) / 2) * 2 +
          (c3 * (rho * (4 - rho ^ 2) / 4) - c3 * ((4 - rho ^ 2) / 2)) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) +
        c4 * (‖x‖ + ‖y‖) ^ 2 =
      quadFormF m lam gam beta rho ‖x‖ ‖y‖ := by
    have hden : 0 < 4 * ((gam + 1 : ℕ) : ℝ) ^ 4 * ((gam + 2 : ℕ) : ℝ) ^ 2 *
        ((gam + 3 : ℕ) : ℝ) * ((m : ℝ) * lam + 1) ^ 4 * (2 * (m : ℝ) * lam + 1) ^ 2 *
        (3 * (m : ℝ) * lam + 1) := by positivity
    dsimp only [quadFormF, coeffBoundF1, coeffBoundF2, coeffBoundF3, coeffBoundF4,
      c1, c2, c3, c4]
    field_simp [hden.ne']
    ring
  clear_value c1 c2 c3 c4
  have htri :
      ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
        Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      quadFormF m lam gam beta rho ‖x‖ ‖y‖ := by
    rw [hdecomp]
    have hsub_le :
        ‖(-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)) +
          ((c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)) +
          (-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
            (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
              (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)) -
          (c4 : ℂ) * (x - y) ^ 2‖ ≤
        ‖-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)‖ +
          ‖(c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)‖ +
          ‖-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
            (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
              (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w)‖ +
          ‖(c4 : ℂ) * (x - y) ^ 2‖ := by
      calc _ ≤ ‖(-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)) +
                ((c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)) +
                (-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
                  (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
                    (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w))‖ +
              ‖(c4 : ℂ) * (x - y) ^ 2‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [(norm_add_le
              ((-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ)) +
                ((c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)))
              (-(c3 : ℂ) * ((rho * (4 - rho ^ 2) / 4 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) +
                (c3 : ℂ) * ((4 - rho ^ 2) / 2 : ℝ) *
                  (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z - ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * w))),
            (norm_add_le
              (-(c1 : ℂ) + (c3 : ℂ) * ((rho ^ 3 / 2 : ℝ) : ℂ))
              ((c2 : ℂ) * (x - y) + (c3 : ℂ) * ((rho * (4 - rho ^ 2) / 2 : ℝ) : ℂ) * (x + y)))]
    linarith
  exact htri.trans (quadFormF_le_boundaryMaxK hm hlam gam hb1 hre hrho_le2
    (norm_nonneg x) hx (norm_nonneg y) hy)

/-- Existence of $\rho \in [0, 2]$ such that $|a_{m+1} a_{3m+1} - a_{2m+1}^2| \le K(\rho)$
(L449–588). -/
theorem exists_rho_norm_hankelDet_mFold_le_boundaryMaxK {m : ℕ} {lam : ℝ} {gam : ℕ} {beta : ℝ}
    {f : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f) :
    ∃ rho : ℝ, 0 ≤ rho ∧ rho ≤ 2 ∧
      ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
        Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
        boundaryMaxK m lam gam beta rho := by
  rcases hf with ⟨hm, hlam, hb0, hb1, hf_bi, hre_f, hre_g⟩
  have hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f :=
    ⟨hm, hlam, hb0, hb1, hf_bi, hre_f, hre_g⟩
  obtain ⟨p, _, hp, _, hp_eq, _⟩ := exists_caratheodory_pair_of_isRuscheweyhMFoldBiUnivalent hf
  obtain ⟨θ, him, hre⟩ := exists_rotateCaratheodory_coeff_nonneg_real hp
  have hf_rot := hf.rotateConj θ
  have hp_rot := isMFoldSymmetricCaratheodory_rotateCaratheodory hp θ
  have hq_rot_ex := exists_caratheodory_pair_of_isRuscheweyhMFoldBiUnivalent hf_rot
  obtain ⟨p', q', hp', hq', hp'_eq, hq'_eq⟩ := hq_rot_ex
  have hf_diff := hf_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hp_diff :=
    (Complex.isCaratheodoryOnDisc_iff.mp
      (Complex.isNormalizedCaratheodory_iff.mp hp.isNormalizedCaratheodory).1).1
  have hp'_eq_rot : ∀ z ∈ Metric.ball (0 : ℂ) 1, p' z = rotateCaratheodory θ p z := by
    intro z hz
    have h1b : ((1 - beta : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have heq1 := hp'_eq z hz
    rw [ruscheweyhCombOp_rotateConj hm lam gam hf_diff θ hz] at heq1
    have hz_rot : Complex.exp ((θ : ℂ) * Complex.I) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      simpa using hz
    have heq2 := hp_eq _ hz_rot
    rw [rotateCaratheodory_apply] at heq1 ⊢
    have hdiff_c : ((1 - beta : ℝ) : ℂ) * p' z =
        ((1 - beta : ℝ) : ℂ) * p (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
      linear_combination heq2 - heq1
    exact mul_left_cancel₀ h1b hdiff_c
  have hp'_coeff : Complex.taylorCoeffZero p' m =
      Complex.taylorCoeffZero (rotateCaratheodory θ p) m :=
    Complex.taylorCoeffZero_congr_ball hp'_eq_rot m
  have him' : (Complex.taylorCoeffZero p' m).im = 0 := by rw [hp'_coeff]; exact him
  have hre' : 0 ≤ (Complex.taylorCoeffZero p' m).re := by rw [hp'_coeff]; exact hre
  set rho : ℝ := (Complex.taylorCoeffZero p' m).re
  have hrho_le2 : rho ≤ 2 := by
    have hpm_cast : Complex.taylorCoeffZero p' m = (rho : ℂ) := Complex.ext rfl him'
    have hnorm := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory
      hp'.isNormalizedCaratheodory hm
    rw [hpm_cast, Complex.norm_real, Real.norm_of_nonneg hre'] at hnorm
    exact hnorm
  refine ⟨rho, hre', hrho_le2, ?_⟩
  rw [← norm_hankelDet_mFold_rotateConj hf_bi.isMFoldSymmetricAnalytic θ]
  exact norm_hankelDet_mFold_le_quadFormF_of_im_zero hf_rot hp' hq' hp'_eq hq'_eq him' hre'

/-- First regime upper bound on $|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ when $\beta \le \tau$. -/
theorem norm_hankelDet_mFold_le_of_le_tau {m : ℕ} {lam : ℝ} {gam : ℕ} {beta : ℝ} {f : ℂ → ℂ}
    (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f)
    (hbtau : beta ≤ tauThreshold m lam gam) :
    ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      thm2_1Branch1 m lam gam beta := by
  obtain ⟨rho, hr0, hr2, hK⟩ := exists_rho_norm_hankelDet_mFold_le_boundaryMaxK hf
  exact hK.trans (boundaryMaxK_le_thm2_1Branch1_of_le_tau hf.1 hf.2.1 gam hf.2.2.2.1 hbtau hr0 hr2)

/-- Second regime upper bound on $|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ when $\tau \le \beta$. -/
theorem norm_hankelDet_mFold_le_of_tau_le {m : ℕ} {lam : ℝ} {gam : ℕ} {beta : ℝ} {f : ℂ → ℂ}
    (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f)
    (htaub : tauThreshold m lam gam ≤ beta) :
    ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      thm2_1Branch2 m lam gam beta := by
  obtain ⟨rho, _, _, hK⟩ := exists_rho_norm_hankelDet_mFold_le_boundaryMaxK hf
  exact hK.trans (boundaryMaxK_le_thm2_1Branch2_of_tau_le hf.1 hf.2.1 gam hf.2.2.2.1 htaub)

/-- Second Hankel determinant bound for every $f \in \Xi_{\Sigma_m}(\lambda, \gamma; \beta)$:
$|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ is bounded above by `thm2_1Branch1` when $\beta \le \tau$ and by
`thm2_1Branch2` when $\tau < \beta$. -/
theorem norm_hankelDet_mFold_le_of_isRuscheweyhMFoldBiUnivalent {m : ℕ} {lam : ℝ} {gam : ℕ}
    {beta : ℝ} {f : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f) :
    ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      if beta ≤ tauThreshold m lam gam then thm2_1Branch1 m lam gam beta
      else thm2_1Branch2 m lam gam beta := by
  split_ifs with hbtau
  · exact norm_hankelDet_mFold_le_of_le_tau hf hbtau
  · push Not at hbtau
    exact norm_hankelDet_mFold_le_of_tau_le hf hbtau.le

end MainTheorem

end Papers.arxiv_2304_11695
