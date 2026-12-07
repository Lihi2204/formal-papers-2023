module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pishtiwan Othman Sabir, Ravi P. Agarwal,
   Shabaz Jalil MohammedFaeq, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, Thabet Abdeljawad,
   "Hankel determinant for a general subclass of m-fold symmetric bi-univalent functions defined
   by Ruscheweyh operator", arXiv:2304.11695 (v2), https://arxiv.org/abs/2304.11695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11695.MainBounds

/-!
# Parameter Specializations of Theorem 2.1 (Corollaries 2.1–2.4)

This module formalizes the four specializations in Section 2 of `arXiv:2304.11695v2`
(`Hankel-Sabir-etal-2023.tex:714-820`):

* **Corollary 2.1** (`norm_hankelDet_mFold_le_of_isMFoldBiUnivalentOrder`, L716–740):
  setting $\lambda = 1, \gamma = 0$ for $f \in \Xi_{\Sigma_m}(\beta)$, recovering Altınkaya–Yalçın.
* **Corollary 2.2** (`norm_hankelDet_two_two_le_of_isRuscheweyhBiUnivalent`, L744–767):
  setting $m = 1$ for $f \in \Xi_{\Sigma}(\lambda, \gamma; \beta)$.
* **Corollary 2.3** (`norm_hankelDet_two_two_le_of_isLambdaBiUnivalent`, L775–798):
  setting $\gamma = 0$ in Corollary 2.2 for $f \in \Xi_{\Sigma}(\lambda; \beta)$, together with the
  comparison against the printed second branch on L782 (which omits the factor of $2$ inside the
  leading bracket `4 - ...` vs `2 - ...`, yielding a strictly looser bound).
* **Corollary 2.4** (`norm_hankelDet_two_two_le_of_isBiUnivalentOrder`, L806–816):
  setting $\lambda = 1$ in Corollary 2.3 for $f \in \Xi_{\Sigma}(\beta)$, recovering
  Çağlar–Deniz–Srivastava.

## Main declarations

* `Papers.arxiv_2304_11695.norm_hankelDet_mFold_le_of_isMFoldBiUnivalentOrder`: Corollary 2.1.
* `Papers.arxiv_2304_11695.norm_hankelDet_two_two_le_of_isRuscheweyhBiUnivalent`: Corollary 2.2.
* `Papers.arxiv_2304_11695.norm_hankelDet_two_two_le_of_isLambdaBiUnivalent`: Corollary 2.3
  (repaired sharp bound) and `norm_hankelDet_two_two_le_of_isLambdaBiUnivalent_printed` (printed
  bound).
* `Papers.arxiv_2304_11695.norm_hankelDet_two_two_le_of_isBiUnivalentOrder`: Corollary 2.4.
-/

public section

namespace Papers.arxiv_2304_11695

/-! ### Corollary 2.1: $\lambda = 1, \gamma = 0$ (`Hankel-Sabir-etal-2023.tex:716-740`) -/

section Corollary21

/-- Auxiliary weight $\psi_1 = (2m + 1)(3m + 1)$ for $\lambda = 1, \gamma = 0$. -/
def psi1 (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * (3 * (m : ℝ) + 1)

/-- Auxiliary weight $\psi_2 = (m + 1)(2m + 1)^2$ for $\lambda = 1, \gamma = 0$. -/
def psi2 (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) ^ 2

/-- Auxiliary weight $\psi_3 = (m + 1)^2 (3m + 1)$ for $\lambda = 1, \gamma = 0$. -/
def psi3 (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) ^ 2 * (3 * (m : ℝ) + 1)

/-- Critical threshold $v(m)$ for $\lambda = 1, \gamma = 0$. -/
noncomputable def upsilonThreshold (m : ℕ) : ℝ :=
  ((3 * (m : ℝ) + 1) * (7 * (m : ℝ) + 4) -
      Real.sqrt ((m : ℝ) ^ 2 * (3 * (m : ℝ) + 1) ^ 2 + 8 * psi2 m * (3 * (m : ℝ) + 1))) /
    (4 * psi1 m)

/-- First branch of the second Hankel determinant bound for $\Xi_{\Sigma_m}(\beta)$. -/
noncomputable def cor2_1Branch1 (m : ℕ) (beta : ℝ) : ℝ :=
  (4 * (1 - beta) ^ 2 / ((m + 1 : ℕ) : ℝ)) *
    ((1 - beta) ^ 2 / ((m + 1 : ℕ) : ℝ) + 1 / (3 * (m : ℝ) + 1))

/-- Second branch of the second Hankel determinant bound for $\Xi_{\Sigma_m}(\beta)$. -/
noncomputable def cor2_1Branch2 (m : ℕ) (beta : ℝ) : ℝ :=
  ((1 - beta) ^ 2 / (2 * (m : ℝ) + 1) ^ 2) *
    (4 - ((m : ℝ) * (1 - beta) * psi1 m + 3 * psi2 m - 2 * psi3 m) ^ 2 /
      (psi3 m * ((2 * (m : ℝ) + 1) * (1 - beta) ^ 2 * psi1 m -
        (m : ℝ) * (1 - beta) * psi1 m + psi3 m - 2 * psi2 m)))

/-- Identification $v = \tau|_{\lambda=1, \gamma=0}$ for all $m \ge 1$. -/
theorem upsilonThreshold_eq_tauThreshold (m : ℕ) :
    upsilonThreshold m = tauThreshold m 1 0 := by
  have h2m1 : 0 < 2 * (m : ℝ) + 1 := by positivity
  have h3m1 : 0 < 3 * (m : ℝ) + 1 := by positivity
  have hw1 : omega1 m 1 0 = 12 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) * psi1 m := by
    rw [omega1_def]; dsimp only [psi1]; push_cast; ring
  have hw2 : omega2 m 1 0 = 6 * ((m + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) * psi1 m := by
    rw [omega2_def]; dsimp only [psi1]; push_cast; ring
  have hw3 : omega3 m 1 0 = 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * psi2 m := by
    rw [omega3_def]; dsimp only [psi2]; push_cast; ring
  have hrad_eq :
      omega2 m 1 0 ^ 2 + 12 * omega1 m 1 0 * omega3 m 1 0 =
        (6 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) ^ 2 *
          ((m : ℝ) ^ 2 * (3 * (m : ℝ) + 1) ^ 2 + 8 * psi2 m * (3 * (m : ℝ) + 1)) := by
    rw [hw1, hw2, hw3]
    dsimp only [psi1, psi2]
    ring
  have hsqrt_eq :
      Real.sqrt (omega2 m 1 0 ^ 2 + 12 * omega1 m 1 0 * omega3 m 1 0) =
        6 * ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) + 1) *
          Real.sqrt ((m : ℝ) ^ 2 * (3 * (m : ℝ) + 1) ^ 2 + 8 * psi2 m * (3 * (m : ℝ) + 1)) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [upsilonThreshold, tauThreshold_def, hsqrt_eq, hw1, hw2]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpsi1_pos : 0 < psi1 m := by dsimp only [psi1]; positivity
  dsimp only [psi1]
  field_simp [hm1_pos.ne', h2m1.ne', h3m1.ne']
  ring

/-- Identification of the first branch of the $\Xi_{\Sigma_m}(\beta)$ bound with
`thm2_1Branch1 m 1 0 beta`. -/
theorem cor2_1Branch1_eq_thm2_1Branch1 (m : ℕ) (beta : ℝ) :
    cor2_1Branch1 m beta = thm2_1Branch1 m 1 0 beta := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h3m1 : 0 < 3 * (m : ℝ) + 1 := by positivity
  rw [cor2_1Branch1, thm2_1Branch1_def]
  push_cast
  field_simp [hm1.ne', h3m1.ne']
  ring

/-- Identification of the second branch of the $\Xi_{\Sigma_m}(\beta)$ bound with
`thm2_1Branch2 m 1 0 beta`. -/
theorem cor2_1Branch2_eq_thm2_1Branch2 (m : ℕ) (beta : ℝ) :
    cor2_1Branch2 m beta = thm2_1Branch2 m 1 0 beta := by
  have hfac_ne : 36 * ((m + 1 : ℕ) : ℝ) ^ 4 ≠ 0 := by positivity
  have hpre : (1 - beta) ^ 2 / (2 * (m : ℝ) + 1) ^ 2 =
      4 * (1 - beta) ^ 2 /
        (((0 + 1 : ℕ) : ℝ) ^ 2 * ((0 + 2 : ℕ) : ℝ) ^ 2 * (2 * (m : ℝ) * 1 + 1) ^ 2) := by
    field_simp; ring
  have hnum :
      (omega2 m 1 0 * (1 - beta) + 9 * omega3 m 1 0 - 4 * omega4 m 1 0) ^ 2 =
        (36 * ((m + 1 : ℕ) : ℝ) ^ 4) *
          ((m : ℝ) * (1 - beta) * psi1 m + 3 * psi2 m - 2 * psi3 m) ^ 2 := by
    rw [omega2_def, omega3_def, omega4_def]
    dsimp only [psi1, psi2, psi3]
    push_cast
    ring
  have hden :
      omega4 m 1 0 *
        (omega1 m 1 0 * (1 - beta) ^ 2 - 2 * omega2 m 1 0 * (1 - beta) -
          12 * omega3 m 1 0 + 4 * omega4 m 1 0) =
        (36 * ((m + 1 : ℕ) : ℝ) ^ 4) *
          (psi3 m * ((2 * (m : ℝ) + 1) * (1 - beta) ^ 2 * psi1 m -
            (m : ℝ) * (1 - beta) * psi1 m + psi3 m - 2 * psi2 m)) := by
    rw [omega1_def, omega2_def, omega3_def, omega4_def]
    dsimp only [psi1, psi2, psi3]
    push_cast
    ring
  rw [cor2_1Branch2, thm2_1Branch2_def, hnum, hden, mul_div_mul_left _ _ hfac_ne, hpre]

/-- Second Hankel determinant bound for $f \in \Xi_{\Sigma_m}(\beta)$:
$|a_{m+1} a_{3m+1} - a_{2m+1}^2|$ is bounded by `cor2_1Branch1` for $\beta \le v$ and by
`cor2_1Branch2` for $v < \beta$. -/
theorem norm_hankelDet_mFold_le_of_isMFoldBiUnivalentOrder {m : ℕ} {beta : ℝ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalentOrder m beta f) :
    ‖Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2‖ ≤
      if beta ≤ upsilonThreshold m then cor2_1Branch1 m beta else cor2_1Branch2 m beta := by
  have h := norm_hankelDet_mFold_le_of_isRuscheweyhMFoldBiUnivalent hf
  rwa [← upsilonThreshold_eq_tauThreshold, ← cor2_1Branch1_eq_thm2_1Branch1,
    ← cor2_1Branch2_eq_thm2_1Branch2] at h

end Corollary21

/-! ### Corollary 2.2: $m = 1$ (`Hankel-Sabir-etal-2023.tex:744-767`) -/

section Corollary22

/-- Auxiliary weight $\vartheta_1$ for $m = 1$. -/
def vartheta1 (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 2 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) * (2 * lam + 1) ^ 2 * (3 * lam + 1)

/-- Auxiliary weight $\vartheta_2$ for $m = 1$. -/
def vartheta2 (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 1 : ℕ) : ℝ) * ((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) *
    (lam + 1) ^ 2 * (2 * lam + 1) * (3 * lam + 1)

/-- Auxiliary weight $\vartheta_3$ for $m = 1$. -/
def vartheta3 (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) * (lam + 1) ^ 3 * (2 * lam + 1) ^ 2

/-- Auxiliary weight $\vartheta_4$ for $m = 1$. -/
def vartheta4 (lam : ℝ) (gam : ℕ) : ℝ :=
  ((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 3 : ℕ) : ℝ) * (lam + 1) ^ 4 * (3 * lam + 1)

/-- Critical threshold $\xi(\lambda, \gamma)$ for $m = 1$. -/
noncomputable def xiThreshold (lam : ℝ) (gam : ℕ) : ℝ :=
  1 - (vartheta2 lam gam +
      Real.sqrt (vartheta2 lam gam ^ 2 + 48 * vartheta1 lam gam * vartheta3 lam gam)) /
    (8 * vartheta1 lam gam)

/-- First branch of the second Hankel determinant bound for
$\Xi_{\Sigma}(\lambda, \gamma; \beta)$. -/
noncomputable def cor2_2Branch1 (lam : ℝ) (gam : ℕ)
    (beta : ℝ) : ℝ :=
  (8 * (1 - beta) ^ 2 / (((gam + 1 : ℕ) : ℝ) ^ 2 * (lam + 1))) *
    (2 * (1 - beta) ^ 2 / (((gam + 1 : ℕ) : ℝ) ^ 2 * (lam + 1) ^ 3) +
      3 / (((gam + 2 : ℕ) : ℝ) * ((gam + 3 : ℕ) : ℝ) * (3 * lam + 1)))

/-- Second branch of the second Hankel determinant bound for
$\Xi_{\Sigma}(\lambda, \gamma; \beta)$. -/
noncomputable def cor2_2Branch2 (lam : ℝ) (gam : ℕ) (beta : ℝ) : ℝ :=
  let v1 := vartheta1 lam gam
  let v2 := vartheta2 lam gam
  let v3 := vartheta3 lam gam
  let v4 := vartheta4 lam gam
  (4 * (1 - beta) ^ 2 /
      (((gam + 1 : ℕ) : ℝ) ^ 2 * ((gam + 2 : ℕ) : ℝ) ^ 2 * (2 * lam + 1) ^ 2)) *
    (4 - (v2 * (1 - beta) + 9 * v3 - 4 * v4) ^ 2 /
      (v4 * (4 * v1 * (1 - beta) ^ 2 - 2 * v2 * (1 - beta) - 12 * v3 + 4 * v4)))

/-- Identification $\xi = \tau|_{m=1}$. -/
theorem xiThreshold_eq_tauThreshold (lam : ℝ) (gam : ℕ) :
    xiThreshold lam gam = tauThreshold 1 lam gam := by
  have hw1 : omega1 1 lam gam = 4 * vartheta1 lam gam := by
    rw [omega1_def]; dsimp only [vartheta1]; push_cast; ring
  have hw2 : omega2 1 lam gam = vartheta2 lam gam := by
    rw [omega2_def]; dsimp only [vartheta2]; push_cast; ring
  have hw3 : omega3 1 lam gam = vartheta3 lam gam := by
    rw [omega3_def]; dsimp only [vartheta3]; push_cast; ring
  rw [xiThreshold, tauThreshold_def, hw1, hw2, hw3]
  congr 1
  have h12 : 12 * (4 * vartheta1 lam gam) * vartheta3 lam gam =
      48 * vartheta1 lam gam * vartheta3 lam gam := by ring
  have h24 : 2 * (4 * vartheta1 lam gam) = 8 * vartheta1 lam gam := by ring
  rw [h12, h24]

/-- Identification of the first branch of the $\Xi_{\Sigma}(\lambda, \gamma; \beta)$ bound with
`thm2_1Branch1 1 lam gam beta`. -/
theorem cor2_2Branch1_eq_thm2_1Branch1 (lam : ℝ) (gam : ℕ) (beta : ℝ) :
    cor2_2Branch1 lam gam beta = thm2_1Branch1 1 lam gam beta := by
  rw [cor2_2Branch1, thm2_1Branch1_def]
  push_cast
  ring

/-- Identification of the second branch of the $\Xi_{\Sigma}(\lambda, \gamma; \beta)$ bound with
`thm2_1Branch2 1 lam gam beta`. -/
theorem cor2_2Branch2_eq_thm2_1Branch2 (lam : ℝ) (gam : ℕ) (beta : ℝ) :
    cor2_2Branch2 lam gam beta = thm2_1Branch2 1 lam gam beta := by
  have hw1 : omega1 1 lam gam = 4 * vartheta1 lam gam := by
    rw [omega1_def]; dsimp only [vartheta1]; push_cast; ring
  have hw2 : omega2 1 lam gam = vartheta2 lam gam := by
    rw [omega2_def]; dsimp only [vartheta2]; push_cast; ring
  have hw3 : omega3 1 lam gam = vartheta3 lam gam := by
    rw [omega3_def]; dsimp only [vartheta3]; push_cast; ring
  have hw4 : omega4 1 lam gam = vartheta4 lam gam := by
    rw [omega4_def]; dsimp only [vartheta4]; push_cast; ring
  rw [cor2_2Branch2, thm2_1Branch2_def, hw1, hw2, hw3, hw4]
  ring

/-- Second Hankel determinant bound for $f \in \Xi_{\Sigma}(\lambda, \gamma; \beta)$:
$|H_2(2)| = |a_2 a_4 - a_3^2|$ is bounded by `cor2_2Branch1` for $\beta \le \xi$ and by
`cor2_2Branch2` for $\xi < \beta$. -/
theorem norm_hankelDet_two_two_le_of_isRuscheweyhBiUnivalent {lam : ℝ} {gam : ℕ} {beta : ℝ}
    {f : ℂ → ℂ} (hf : IsRuscheweyhBiUnivalent lam gam beta f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      if beta ≤ xiThreshold lam gam then cor2_2Branch1 lam gam beta
      else cor2_2Branch2 lam gam beta := by
  have h := norm_hankelDet_mFold_le_of_isRuscheweyhMFoldBiUnivalent hf
  rw [← xiThreshold_eq_tauThreshold, ← cor2_2Branch1_eq_thm2_1Branch1,
    ← cor2_2Branch2_eq_thm2_1Branch2] at h
  rw [taylorHankelDet_two_two]
  exact h

end Corollary22

/-! ### Corollary 2.3: $m = 1, \gamma = 0$ (`Hankel-Sabir-etal-2023.tex:775-798`) -/

section Corollary23

/-- Auxiliary weight $\eta_1 = (2\lambda + 1)^2 (3\lambda + 1)$ for $m = 1, \gamma = 0$. -/
def eta1 (lam : ℝ) : ℝ :=
  (2 * lam + 1) ^ 2 * (3 * lam + 1)

/-- Auxiliary weight $\eta_2 = (\lambda + 1)^2 (2\lambda + 1)(3\lambda + 1)$ for $m = 1,
\gamma = 0$. -/
def eta2 (lam : ℝ) : ℝ :=
  (lam + 1) ^ 2 * (2 * lam + 1) * (3 * lam + 1)

/-- Auxiliary weight $\eta_3 = (\lambda + 1)^3 (2\lambda + 1)^2$ for $m = 1, \gamma = 0$. -/
def eta3 (lam : ℝ) : ℝ :=
  (lam + 1) ^ 3 * (2 * lam + 1) ^ 2

/-- Auxiliary weight $\eta_4 = (\lambda + 1)^4 (3\lambda + 1)$ for $m = 1, \gamma = 0$. -/
def eta4 (lam : ℝ) : ℝ :=
  (lam + 1) ^ 4 * (3 * lam + 1)

/-- Critical threshold $\epsilon(\lambda)$ for $m = 1, \gamma = 0$. -/
noncomputable def epsThreshold (lam : ℝ) : ℝ :=
  1 - ((lam + 1) ^ 2 * (3 * lam + 1) +
      Real.sqrt ((lam + 1) ^ 4 * (3 * lam + 1) ^ 2 +
        32 * (lam + 1) ^ 3 * (2 * lam + 1) ^ 2 * (3 * lam + 1))) /
    (16 * (2 * lam + 1) * (3 * lam + 1))

/-- First branch of the second Hankel determinant bound for $\Xi_{\Sigma}(\lambda; \beta)$. -/
noncomputable def cor2_3Branch1 (lam beta : ℝ) : ℝ :=
  (8 * (1 - beta) ^ 2 / (lam + 1)) *
    (2 * (1 - beta) ^ 2 / (lam + 1) ^ 3 + 1 / (2 * (3 * lam + 1)))

/-- Repaired sharp second branch of the second Hankel determinant bound for
$\Xi_{\Sigma}(\lambda; \beta)$ (replacing the leading `4 - ...` on L782 with `2 - ...` after
factoring out $2$). -/
noncomputable def cor2_3Branch2 (lam beta : ℝ) : ℝ :=
  (2 * (1 - beta) ^ 2 / (2 * lam + 1) ^ 2) *
    (2 - (eta2 lam * (1 - beta) + 3 * eta3 lam - 2 * eta4 lam) ^ 2 /
      (eta4 lam * (8 * eta1 lam * (1 - beta) ^ 2 - 2 * eta2 lam * (1 - beta) -
        4 * eta3 lam + 2 * eta4 lam)))

/-- Printed second branch on L782 (which leaves `4 - ...` inside the bracket after factoring out
$2$, exceeding `cor2_3Branch2` by $4(1 - \beta)^2 / (2\lambda + 1)^2 > 0$). -/
noncomputable def cor2_3Branch2Printed (lam beta : ℝ) : ℝ :=
  (2 * (1 - beta) ^ 2 / (2 * lam + 1) ^ 2) *
    (4 - (eta2 lam * (1 - beta) + 3 * eta3 lam - 2 * eta4 lam) ^ 2 /
      (eta4 lam * (8 * eta1 lam * (1 - beta) ^ 2 - 2 * eta2 lam * (1 - beta) -
        4 * eta3 lam + 2 * eta4 lam)))

/-- Identification $\epsilon = \xi|_{\gamma=0}$ for $\lambda \ge 1$. -/
theorem epsThreshold_eq_xiThreshold {lam : ℝ} (hlam : 1 ≤ lam) :
    epsThreshold lam = xiThreshold lam 0 := by
  have h2l1 : 0 < 2 * lam + 1 := by linarith
  have h3l1 : 0 < 3 * lam + 1 := by linarith
  have hl1 : 0 < lam + 1 := by linarith
  have hv1 : vartheta1 lam 0 = 12 * eta1 lam := by
    dsimp only [vartheta1, eta1]; push_cast; ring
  have hv2 : vartheta2 lam 0 = 6 * eta2 lam := by
    dsimp only [vartheta2, eta2]; push_cast; ring
  have hv3 : vartheta3 lam 0 = 2 * eta3 lam := by
    dsimp only [vartheta3, eta3]; push_cast; ring
  have hrad_eq :
      vartheta2 lam 0 ^ 2 + 48 * vartheta1 lam 0 * vartheta3 lam 0 =
        (6 * (2 * lam + 1)) ^ 2 *
          ((lam + 1) ^ 4 * (3 * lam + 1) ^ 2 +
            32 * (lam + 1) ^ 3 * (2 * lam + 1) ^ 2 * (3 * lam + 1)) := by
    rw [hv1, hv2, hv3]
    dsimp only [eta1, eta2, eta3]
    ring
  have hsqrt_eq :
      Real.sqrt (vartheta2 lam 0 ^ 2 + 48 * vartheta1 lam 0 * vartheta3 lam 0) =
        6 * (2 * lam + 1) *
          Real.sqrt ((lam + 1) ^ 4 * (3 * lam + 1) ^ 2 +
            32 * (lam + 1) ^ 3 * (2 * lam + 1) ^ 2 * (3 * lam + 1)) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [epsThreshold, xiThreshold, hsqrt_eq, hv1, hv2]
  dsimp only [eta1, eta2]
  field_simp [h2l1.ne', h3l1.ne']
  ring

/-- Identification of the first branch of the $\Xi_{\Sigma}(\lambda; \beta)$ bound with
`cor2_2Branch1 lam 0 beta`. -/
theorem cor2_3Branch1_eq_cor2_2Branch1 (lam beta : ℝ) :
    cor2_3Branch1 lam beta = cor2_2Branch1 lam 0 beta := by
  rw [cor2_3Branch1, cor2_2Branch1]
  push_cast
  congr 1
  · ring
  · congr 1
    · ring
    · have h3 : (3 : ℝ) / (2 * 3 * (3 * lam + 1)) =
          (3 * 1) / (3 * (2 * (3 * lam + 1))) := by ring
      rw [h3, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-- Identification of the repaired sharp second branch of the $\Xi_{\Sigma}(\lambda; \beta)$ bound
with `cor2_2Branch2 lam 0 beta`. -/
theorem cor2_3Branch2_eq_cor2_2Branch2 (lam beta : ℝ) :
    cor2_3Branch2 lam beta = cor2_2Branch2 lam 0 beta := by
  have hpre : 4 * (1 - beta) ^ 2 /
      (((0 + 1 : ℕ) : ℝ) ^ 2 * ((0 + 2 : ℕ) : ℝ) ^ 2 * (2 * lam + 1) ^ 2) =
      (1 - beta) ^ 2 / (2 * lam + 1) ^ 2 := by
    field_simp; ring
  have hnum :
      (vartheta2 lam 0 * (1 - beta) + 9 * vartheta3 lam 0 - 4 * vartheta4 lam 0) ^ 2 =
        18 * (2 * (eta2 lam * (1 - beta) + 3 * eta3 lam - 2 * eta4 lam) ^ 2) := by
    dsimp only [vartheta2, vartheta3, vartheta4, eta2, eta3, eta4]
    push_cast
    ring
  have hden :
      vartheta4 lam 0 *
        (4 * vartheta1 lam 0 * (1 - beta) ^ 2 - 2 * vartheta2 lam 0 * (1 - beta) -
          12 * vartheta3 lam 0 + 4 * vartheta4 lam 0) =
        18 * (eta4 lam * (8 * eta1 lam * (1 - beta) ^ 2 - 2 * eta2 lam * (1 - beta) -
          4 * eta3 lam + 2 * eta4 lam)) := by
    dsimp only [vartheta1, vartheta2, vartheta3, vartheta4, eta1, eta2, eta3, eta4]
    push_cast
    ring
  rw [cor2_3Branch2, cor2_2Branch2, hpre, hnum, hden,
    mul_div_mul_left _ _ (by norm_num : (18 : ℝ) ≠ 0)]
  ring

/-- The printed second branch `cor2_3Branch2Printed` on L782 strictly exceeds the sharp bound
`cor2_3Branch2` by $4(1 - \beta)^2 / (2\lambda + 1)^2 > 0$. -/
theorem cor2_3Branch2_lt_printed {lam beta : ℝ} (hlam : 1 ≤ lam) (hb1 : beta < 1) :
    cor2_3Branch2 lam beta < cor2_3Branch2Printed lam beta := by
  have h1b : 0 < 1 - beta := by linarith
  have h2l1 : 0 < 2 * lam + 1 := by linarith
  have hdiff : cor2_3Branch2Printed lam beta - cor2_3Branch2 lam beta =
      4 * (1 - beta) ^ 2 / (2 * lam + 1) ^ 2 := by
    rw [cor2_3Branch2Printed, cor2_3Branch2]; ring
  have hpos : 0 < 4 * (1 - beta) ^ 2 / (2 * lam + 1) ^ 2 := by positivity
  linarith

/-- Sharp second Hankel determinant bound for $f \in \Xi_{\Sigma}(\lambda; \beta)$:
$|H_2(2)| = |a_2 a_4 - a_3^2|$ is bounded by `cor2_3Branch1` for $\beta \le \epsilon$ and by
`cor2_3Branch2` for $\epsilon < \beta$. -/
theorem norm_hankelDet_two_two_le_of_isLambdaBiUnivalent {lam beta : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaBiUnivalent lam beta f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      if beta ≤ epsThreshold lam then cor2_3Branch1 lam beta
      else cor2_3Branch2 lam beta := by
  have h := norm_hankelDet_two_two_le_of_isRuscheweyhBiUnivalent hf
  rwa [← epsThreshold_eq_xiThreshold hf.2.1, ← cor2_3Branch1_eq_cor2_2Branch1,
    ← cor2_3Branch2_eq_cor2_2Branch2] at h

/-- Printed second Hankel determinant bound on L782 for $f \in \Xi_{\Sigma}(\lambda; \beta)$
(valid with strict slack $4(1 - \beta)^2 / (2\lambda + 1)^2$ on the second branch). -/
theorem norm_hankelDet_two_two_le_of_isLambdaBiUnivalent_printed {lam beta : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaBiUnivalent lam beta f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      if beta ≤ epsThreshold lam then cor2_3Branch1 lam beta
      else cor2_3Branch2Printed lam beta := by
  refine (norm_hankelDet_two_two_le_of_isLambdaBiUnivalent hf).trans ?_
  split_ifs with h
  · exact le_rfl
  · exact (cor2_3Branch2_lt_printed hf.2.1 hf.2.2.2.1).le

end Corollary23

/-! ### Corollary 2.4: $m = 1, \gamma = 0, \lambda = 1$ (`Hankel-Sabir-etal-2023.tex:806-816`) -/

section Corollary24

/-- Critical threshold $(11 - \sqrt{37}) / 12$ for $\Xi_{\Sigma}(\beta)$. -/
noncomputable def cor2_4Threshold : ℝ :=
  (11 - Real.sqrt 37) / 12

/-- First branch of the second Hankel determinant bound for $\Xi_{\Sigma}(\beta)$. -/
noncomputable def cor2_4Branch1 (beta : ℝ) : ℝ :=
  (1 - beta) ^ 2 * ((1 - beta) ^ 2 + 1 / 2)

/-- Second branch of the second Hankel determinant bound for $\Xi_{\Sigma}(\beta)$. -/
noncomputable def cor2_4Branch2 (beta : ℝ) : ℝ :=
  ((1 - beta) ^ 2 / 16) * ((60 * beta ^ 2 - 84 * beta - 25) / (9 * beta ^ 2 - 15 * beta + 1))

/-- Identification $(11 - \sqrt{37}) / 12 = \epsilon|_{\lambda=1}$. -/
theorem cor2_4Threshold_eq_epsThreshold :
    cor2_4Threshold = epsThreshold 1 := by
  have hsqrt : Real.sqrt ((1 + 1 : ℝ) ^ 4 * (3 * 1 + 1) ^ 2 +
      32 * (1 + 1) ^ 3 * (2 * 1 + 1) ^ 2 * (3 * 1 + 1)) = 16 * Real.sqrt 37 := by
    have hnum : (1 + 1 : ℝ) ^ 4 * (3 * 1 + 1) ^ 2 +
        32 * (1 + 1) ^ 3 * (2 * 1 + 1) ^ 2 * (3 * 1 + 1) = 16 ^ 2 * 37 := by norm_num
    rw [hnum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [cor2_4Threshold, epsThreshold, hsqrt]
  ring

/-- Identification of the first branch of the $\Xi_{\Sigma}(\beta)$ bound with
`cor2_3Branch1 1 beta`. -/
theorem cor2_4Branch1_eq_cor2_3Branch1 (beta : ℝ) :
    cor2_4Branch1 beta = cor2_3Branch1 1 beta := by
  rw [cor2_4Branch1, cor2_3Branch1]
  ring

/-- Identification of the sharp second branch of the $\Xi_{\Sigma}(\beta)$ bound with
`cor2_3Branch2 1 beta` (when $9\beta^2 - 15\beta + 1 \neq 0$). -/
theorem cor2_4Branch2_eq_cor2_3Branch2 {beta : ℝ} (hden : 9 * beta ^ 2 - 15 * beta + 1 ≠ 0) :
    cor2_4Branch2 beta = cor2_3Branch2 1 beta := by
  have hnum :
      (eta2 1 * (1 - beta) + 3 * eta3 1 - 2 * eta4 1) ^ 2 =
        64 * (17 - 6 * beta) ^ 2 := by
    dsimp only [eta2, eta3, eta4]; ring
  have hden1 :
      eta4 1 * (8 * eta1 1 * (1 - beta) ^ 2 - 2 * eta2 1 * (1 - beta) -
        4 * eta3 1 + 2 * eta4 1) =
        64 * (32 * (9 * beta ^ 2 - 15 * beta + 1)) := by
    dsimp only [eta1, eta2, eta3, eta4]; ring
  set q := 9 * beta ^ 2 - 15 * beta + 1
  have hq32 : 32 * q ≠ 0 := mul_ne_zero (by norm_num) hden
  have hsub : 2 - (17 - 6 * beta) ^ 2 / (32 * q) =
      (9 * (60 * beta ^ 2 - 84 * beta - 25)) / (32 * q) := by
    have hnum_sub : 2 * (32 * q) - (17 - 6 * beta) ^ 2 =
        9 * (60 * beta ^ 2 - 84 * beta - 25) := by
      dsimp only [q]; ring
    rw [← hnum_sub, sub_div, mul_div_cancel_right₀ _ hq32]
  rw [cor2_4Branch2, cor2_3Branch2, hnum, hden1,
    mul_div_mul_left _ _ (by norm_num : (64 : ℝ) ≠ 0), hsub, div_mul_eq_div_div]
  dsimp only [q]
  ring

/-- Second Hankel determinant bound for $f \in \Xi_{\Sigma}(\beta)$:
$|H_2(2)| = |a_2 a_4 - a_3^2|$ is bounded by $(1 - \beta)^2 [(1 - \beta)^2 + \frac{1}{2}]$ for
$\beta \le (11 - \sqrt{37}) / 12$ and by
$\frac{(1 - \beta)^2}{16} \frac{60\beta^2 - 84\beta - 25}{9\beta^2 - 15\beta + 1}$ for
$(11 - \sqrt{37}) / 12 < \beta < 1$. -/
theorem norm_hankelDet_two_two_le_of_isBiUnivalentOrder {beta : ℝ} {f : ℂ → ℂ}
    (hf : IsBiUnivalentOrder beta f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      if beta ≤ cor2_4Threshold then cor2_4Branch1 beta
      else cor2_4Branch2 beta := by
  have h := norm_hankelDet_two_two_le_of_isLambdaBiUnivalent hf
  rw [← cor2_4Threshold_eq_epsThreshold, ← cor2_4Branch1_eq_cor2_3Branch1] at h
  split_ifs at h ⊢ with hb
  · exact h
  · push Not at hb
    have hsqrt_lt : Real.sqrt 37 < 7 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hb_gt : (1 : ℝ) / 3 < beta := by
      have : (1 : ℝ) / 3 < cor2_4Threshold := by
        rw [cor2_4Threshold]; linarith
      linarith
    have hb1 : beta < 1 := hf.2.2.2.1
    have hden_neg : 9 * beta ^ 2 - 15 * beta + 1 < 0 := by
      have hfac : 9 * beta ^ 2 - 15 * beta + 1 = (3 * beta - 1) * (3 * beta - 4) - 3 := by ring
      nlinarith
    rwa [cor2_4Branch2_eq_cor2_3Branch2 hden_neg.ne]

end Corollary24

end Papers.arxiv_2304_11695
