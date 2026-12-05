module

/-
Source paper attribution (adapted work):
- Title: Orthogonality of the big -1 Jacobi polynomials for non-standard parameters
- Authors: Howard S. Cohl, Roberto S. Costas-Santos
- Source: https://arxiv.org/abs/2308.13583 (arXiv:2308.13583v1)
- Copyright / Dedication: CC0 1.0 Public Domain Dedication (2023) by the authors
- License: Creative Commons CC0 1.0 Universal
  https://creativecommons.org/publicdomain/zero/1.0/
  https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as-is" without warranty of any kind (CC0 1.0 Section 4).
- Adaptation notice: This AI-generated Lean 4 module is an adaptation of the source paper above.
- Non-endorsement: The authors and creators do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2308_13583.Recurrence

/-!
# Vinet–Zhedanov Weight, Squared-Norm Formula, and Remark 3.6 Formal Limits

This module formalizes the weight function, squared-norm recurrence, regularized coupling constant,
and formal limit identities of Theorem 3.5 and Remark 3.6 in
Cohl and Costas-Santos (`arXiv:2308.13583v1`):
- The Vinet–Zhedanov weight function `bigMinusOneJacobiWeight` on $[-c, -1] \cup [1, c]$ and its
  positivity on both open intervals $(1, c)$ and $(-c, -1)$ for $c > 1$.
- The closed-form squared-norm sequence $h_n(\alpha, \beta, c)$ (Eq. (3.14))
  and its recurrence $h_n = u_n h_{n - 1}$ (Eq. (3.18)), proved both
  algebraically from Eq. (3.14) and for any orthogonal linear functional $\mathbf{u} \in
  \mathbb{P}'$.
- The non-vanishing regularized coupling constant
  $\lambda_N^{\mathrm{reg}}(u_0, \gamma, c) = \lim_{\varepsilon \to 0} \frac{1}{2}
  h_{2N + 1}(u_0 / \varepsilon; -2N - 1 + \varepsilon, \gamma, c)$ and the genuine punctured
  $\varepsilon \to 0$ (`Filter.Tendsto ... (𝓝[≠] 0)`) formal limit and ratio-limit theorems of
  Remark 3.6 (`main.tex:876-905`).
-/

namespace Papers.arxiv_2308_13583

open Complex PaperLib Polynomial Finset Filter Topology

public section

/-! ## Section 3: Vinet–Zhedanov Weight Function (`main.tex:717-718`) -/

/-- The Vinet–Zhedanov weight function on $[-c, -1] \cup [1, c]$ (Theorem 3.5, lines 717–718):
$$w(x; \alpha, \beta, c) =
  \frac{x}{|x|} (x + 1)(c - x)(x^2 - 1)^{\frac{1}{2}(\alpha - 1)}
  (c^2 - x^2)^{\frac{1}{2}(\beta - 1)}.$$ -/
noncomputable def bigMinusOneJacobiWeight (α β c x : ℝ) : ℝ :=
  (x / |x|) * (x + 1) * (c - x) *
    Real.rpow (x ^ 2 - 1) ((α - 1) / 2) *
    Real.rpow (c ^ 2 - x ^ 2) ((β - 1) / 2)

theorem bigMinusOneJacobiWeight_def (α β c x : ℝ) :
    bigMinusOneJacobiWeight α β c x =
      (x / |x|) * (x + 1) * (c - x) *
        Real.rpow (x ^ 2 - 1) ((α - 1) / 2) *
        Real.rpow (c ^ 2 - x ^ 2) ((β - 1) / 2) := by
  unfold bigMinusOneJacobiWeight
  rfl

/-- Positivity of the Vinet–Zhedanov weight function $w(x; \alpha, \beta, c)$ on the upper
support interval $(1, c)$ for $c > 1$. -/
theorem bigMinusOneJacobiWeight_pos_of_mem_Ioo_one (α β c x : ℝ)
    (hx1 : 1 < x) (hxc : x < c) :
    0 < bigMinusOneJacobiWeight α β c x := by
  rw [bigMinusOneJacobiWeight_def]
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x / |x| := div_pos hx0 (abs_pos.mpr (ne_of_gt hx0))
  have h2 : 0 < x + 1 := by linarith
  have h3 : 0 < c - x := by linarith
  have h4 : 0 < Real.rpow (x ^ 2 - 1) ((α - 1) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  have h5 : 0 < Real.rpow (c ^ 2 - x ^ 2) ((β - 1) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  positivity

/-- Positivity of the Vinet–Zhedanov weight function $w(x; \alpha, \beta, c)$ on the lower
support interval $(-c, -1)$ for $c > 1$. -/
theorem bigMinusOneJacobiWeight_pos_of_mem_Ioo_neg (α β c x : ℝ)
    (hcx : -c < x) (hx1 : x < -1) :
    0 < bigMinusOneJacobiWeight α β c x := by
  rw [bigMinusOneJacobiWeight_def]
  have hx0 : x < 0 := by linarith
  have hsign : x / |x| = -1 := by
    rw [abs_of_neg hx0, div_neg, div_self (ne_of_lt hx0)]
  rw [hsign]
  have h1 : 0 < (-1 : ℝ) * (x + 1) := by linarith
  have h2 : 0 < c - x := by linarith
  have h3 : 0 < Real.rpow (x ^ 2 - 1) ((α - 1) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  have h4 : 0 < Real.rpow (c ^ 2 - x ^ 2) ((β - 1) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  positivity

/-! ## Section 3: Squared-Norm Formula (3.16) and Ratio (3.19) -/

/-- Normalized closed-form factor in Equation (3.16) (`\label{eq:bonejn}`, lines 726–735):
- If $n = 2m$ is even:
  $$\frac{2(c^2 - 1)^n m! \left(\frac{\alpha + 1}{2}\right)_m \left(\frac{\beta + 1}{2}\right)_m}
    {\left(\frac{\alpha + \beta}{2} + 1\right)_n \left(\frac{\alpha + \beta + n}{2} + 1\right)_m}.$$
- If $n = 2m + 1$ is odd:
  $$\frac{2(c - 1)^{n - 1} (c + 1)^{n + 1} m!
      \left(\frac{\alpha + 1}{2}\right)_{m + 1} \left(\frac{\beta + 1}{2}\right)_{m + 1}}
    {\left(\frac{\alpha + \beta}{2} + 1\right)_n
      \left(\frac{\alpha + \beta + n + 1}{2}\right)_{m + 1}}.$$ -/
noncomputable def bigMinusOneJacobiNormFactor (α β c : ℂ) (n : ℕ) : ℂ :=
  if Even n then
    let m := n / 2
    2 * (c ^ 2 - 1) ^ n * (m.factorial : ℂ) *
      (ascPochhammer ℂ m).eval ((α + 1) / 2) *
      (ascPochhammer ℂ m).eval ((β + 1) / 2) /
      ((ascPochhammer ℂ n).eval ((α + β) / 2 + 1) *
        (ascPochhammer ℂ m).eval ((α + β + (n : ℂ)) / 2 + 1))
  else
    let m := (n - 1) / 2
    2 * (c - 1) ^ (n - 1) * (c + 1) ^ (n + 1) * (m.factorial : ℂ) *
      (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) *
      (ascPochhammer ℂ (m + 1)).eval ((β + 1) / 2) /
      ((ascPochhammer ℂ n).eval ((α + β) / 2 + 1) *
        (ascPochhammer ℂ (m + 1)).eval ((α + β + (n : ℂ) + 1) / 2))

theorem bigMinusOneJacobiNormFactor_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiNormFactor α β c n =
      if Even n then
        let m := n / 2
        2 * (c ^ 2 - 1) ^ n * (m.factorial : ℂ) *
          (ascPochhammer ℂ m).eval ((α + 1) / 2) *
          (ascPochhammer ℂ m).eval ((β + 1) / 2) /
          ((ascPochhammer ℂ n).eval ((α + β) / 2 + 1) *
            (ascPochhammer ℂ m).eval ((α + β + (n : ℂ)) / 2 + 1))
      else
        let m := (n - 1) / 2
        2 * (c - 1) ^ (n - 1) * (c + 1) ^ (n + 1) * (m.factorial : ℂ) *
          (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) *
          (ascPochhammer ℂ (m + 1)).eval ((β + 1) / 2) /
          ((ascPochhammer ℂ n).eval ((α + β) / 2 + 1) *
            (ascPochhammer ℂ (m + 1)).eval ((α + β + (n : ℂ) + 1) / 2)) := by
  unfold bigMinusOneJacobiNormFactor
  rfl

@[simp]
theorem bigMinusOneJacobiNormFactor_zero (α β c : ℂ) :
    bigMinusOneJacobiNormFactor α β c 0 = 2 := by
  simp [bigMinusOneJacobiNormFactor]

/-- Symmetry of `bigMinusOneJacobiNormFactor` in the parameters $\alpha$ and $\beta$. -/
theorem bigMinusOneJacobiNormFactor_comm (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiNormFactor α β c n = bigMinusOneJacobiNormFactor β α c n := by
  rw [bigMinusOneJacobiNormFactor_def, bigMinusOneJacobiNormFactor_def]
  split_ifs
  · dsimp only
    rw [add_comm α β]
    ring
  · dsimp only
    rw [add_comm α β]
    ring

/-- At the non-standard parameter $\alpha = -2N - 1$, the literal squared-norm factor
`bigMinusOneJacobiNormFactor (-2 * N - 1) β c (2 * N + 1)` vanishes identically because
$\left(\frac{-2N - 1 + 1}{2}\right)_{N + 1} = (-N)_{N + 1} = 0$. Consequently, Theorem 3.5's
coupling constant $\lambda_N(\beta) = \frac{1}{2} h_{2N + 1}(-2N - 1, \beta, c)$ vanishes for any
finite $u_0$, motivating the regularized limit constant `bigMinusOneJacobiLambdaReg`. -/
theorem bigMinusOneJacobiNormFactor_two_mul_add_one_alpha_neg (N : ℕ) (β c : ℂ) :
    bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1) β c (2 * N + 1) = 0 := by
  rw [bigMinusOneJacobiNormFactor_def]
  have hodd : ¬ Even (2 * N + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one N
  simp only [hodd, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2)]
  have hpoch0 : (ascPochhammer ℂ (N + 1)).eval ((-2 * (N : ℂ) - 1 + 1) / 2) = 0 := by
    rw [ascPochhammer_eval_eq_zero_iff]
    refine ⟨N, Nat.lt_succ_self N, ?_⟩
    ring
  rw [hpoch0, mul_zero, zero_mul, zero_div]

/-- Symmetric vanishing of the literal squared-norm factor at $\beta = -2N - 1$:
`bigMinusOneJacobiNormFactor α (-2 * N - 1) c (2 * N + 1) = 0`. -/
theorem bigMinusOneJacobiNormFactor_two_mul_add_one_beta_neg (N : ℕ) (α c : ℂ) :
    bigMinusOneJacobiNormFactor α (-2 * (N : ℂ) - 1) c (2 * N + 1) = 0 := by
  rw [bigMinusOneJacobiNormFactor_comm]
  exact bigMinusOneJacobiNormFactor_two_mul_add_one_alpha_neg N α c

/-- Closed-form squared norm $h_n(\alpha, \beta, c)$ of Equation (3.14),
parameterized by the zeroth moment $u_0 = \langle \mathbf{u}, 1 \rangle$. -/
noncomputable def bigMinusOneJacobiNorm (u0 α β c : ℂ) (n : ℕ) : ℂ :=
  u0 * bigMinusOneJacobiNormFactor α β c n

theorem bigMinusOneJacobiNorm_def (u0 α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiNorm u0 α β c n = u0 * bigMinusOneJacobiNormFactor α β c n := by
  unfold bigMinusOneJacobiNorm
  rfl

/-- Symmetry of `bigMinusOneJacobiNorm` in $\alpha$ and $\beta$. -/
theorem bigMinusOneJacobiNorm_comm (u0 α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiNorm u0 α β c n = bigMinusOneJacobiNorm u0 β α c n := by
  rw [bigMinusOneJacobiNorm_def, bigMinusOneJacobiNorm_def, bigMinusOneJacobiNormFactor_comm]

/-- Non-vanishing regularized coupling constant $\lambda_N^{\mathrm{reg}}(u_0, \gamma, c)$ arising
as the $\varepsilon \to 0$ limit of
$\frac{1}{2} h_{2N + 1}(u_0 / \varepsilon; -2N - 1 + \varepsilon, \gamma, c)$
(Theorem 3.5 lines 778–781 and Remark 3.6 lines 885–905):
$$\lambda_N^{\mathrm{reg}}(u_0, \gamma, c) =
  \frac{u_0}{2} \cdot
  \frac{(c - 1)^{2N} (c + 1)^{2N + 2} (-1)^N (N!)^2}
    {\left(\frac{\gamma - 2N + 1}{2}\right)_{2N + 1}}.$$ -/
noncomputable def bigMinusOneJacobiLambdaReg (u0 : ℂ) (N : ℕ) (γ c : ℂ) : ℂ :=
  (u0 / 2) *
    ((c - 1) ^ (2 * N) * (c + 1) ^ (2 * N + 2) * (-1 : ℂ) ^ N * (N.factorial : ℂ) ^ 2 /
      (ascPochhammer ℂ (2 * N + 1)).eval ((γ - 2 * (N : ℂ) + 1) / 2))

theorem bigMinusOneJacobiLambdaReg_def (u0 : ℂ) (N : ℕ) (γ c : ℂ) :
    bigMinusOneJacobiLambdaReg u0 N γ c =
      (u0 / 2) *
        ((c - 1) ^ (2 * N) * (c + 1) ^ (2 * N + 2) * (-1 : ℂ) ^ N * (N.factorial : ℂ) ^ 2 /
          (ascPochhammer ℂ (2 * N + 1)).eval ((γ - 2 * (N : ℂ) + 1) / 2)) := by
  unfold bigMinusOneJacobiLambdaReg
  rfl

/-- Non-vanishing of the regularized coupling constant `bigMinusOneJacobiLambdaReg` whenever
$u_0 \ne 0$, $c \ne \pm 1$, and the denominator Pochhammer symbol
$\left(\frac{\gamma - 2N + 1}{2}\right)_{2N + 1}$ is nonzero. -/
theorem bigMinusOneJacobiLambdaReg_ne_zero {u0 : ℂ} {N : ℕ} {γ c : ℂ}
    (hu0 : u0 ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hden : (ascPochhammer ℂ (2 * N + 1)).eval ((γ - 2 * (N : ℂ) + 1) / 2) ≠ 0) :
    bigMinusOneJacobiLambdaReg u0 N γ c ≠ 0 := by
  rw [bigMinusOneJacobiLambdaReg_def]
  refine mul_ne_zero (div_ne_zero hu0 two_ne_zero) (div_ne_zero ?_ hden)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact pow_ne_zero _ (sub_ne_zero.mpr hc1)
  · exact pow_ne_zero _ (by intro h; apply hcm1; linear_combination h)
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))

/-- Even-to-odd step ($n = 2m \to 2m + 1$) of the squared-norm recurrence (3.19)
(`\label{eq:3.18}`, lines 836–843) for `bigMinusOneJacobiNormFactor`:
$$h_{2m + 1}(\alpha, \beta, c) = u_{2m + 1}(\alpha, \beta, c) h_{2m}(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiNormFactor_two_mul_add_one (α β c : ℂ) (m : ℕ) :
    bigMinusOneJacobiNormFactor α β c (2 * m + 1) =
      bigMinusOneJacobiRecU α β c (2 * m + 1) *
        bigMinusOneJacobiNormFactor α β c (2 * m) := by
  rw [bigMinusOneJacobiNormFactor_def α β c (2 * m + 1),
    bigMinusOneJacobiNormFactor_def α β c (2 * m),
    bigMinusOneJacobiRecU_def α β c (2 * m + 1)]
  have heven : Even (2 * m) := even_two_mul m
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp only [heven, hodd, ↓reduceIte, Nat.add_sub_cancel,
    Nat.mul_div_right m (by omega : 0 < 2)]
  have hc_pow : (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) =
      (c ^ 2 - 1) ^ (2 * m) * (c + 1) ^ 2 := by
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add (c + 1) (2 * m) 2, ← mul_assoc,
      ← mul_pow, show (c - 1) * (c + 1) = c ^ 2 - 1 by ring]
  have hp_α : (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) =
      (ascPochhammer ℂ m).eval ((α + 1) / 2) * ((α + ((2 * m + 1 : ℕ) : ℂ)) / 2) := by
    rw [ascPochhammer_succ_eval m ((α + 1) / 2)]
    congr 1; push_cast; ring
  have hp_β : (ascPochhammer ℂ (m + 1)).eval ((β + 1) / 2) =
      (ascPochhammer ℂ m).eval ((β + 1) / 2) * ((β + ((2 * m + 1 : ℕ) : ℂ)) / 2) := by
    rw [ascPochhammer_succ_eval m ((β + 1) / 2)]
    congr 1; push_cast; ring
  have hd_1 : (ascPochhammer ℂ (2 * m + 1)).eval ((α + β) / 2 + 1) =
      (ascPochhammer ℂ (2 * m)).eval ((α + β) / 2 + 1) *
        ((α + β + 2 * ((2 * m + 1 : ℕ) : ℂ)) / 2) := by
    rw [ascPochhammer_succ_eval (2 * m) ((α + β) / 2 + 1)]
    congr 1; push_cast; ring
  have harg_d2 : (α + β + ((2 * m + 1 : ℕ) : ℂ) + 1) / 2 =
      (α + β + ((2 * m : ℕ) : ℂ)) / 2 + 1 := by
    push_cast; ring
  have hd_2 : (ascPochhammer ℂ (m + 1)).eval ((α + β + ((2 * m + 1 : ℕ) : ℂ) + 1) / 2) =
      (ascPochhammer ℂ m).eval ((α + β + ((2 * m : ℕ) : ℂ)) / 2 + 1) *
        ((α + β + 2 * ((2 * m + 1 : ℕ) : ℂ)) / 2) := by
    rw [harg_d2, ascPochhammer_succ_eval m ((α + β + ((2 * m : ℕ) : ℂ)) / 2 + 1)]
    congr 1; push_cast; ring
  rw [hp_α, hp_β, hd_1, hd_2]
  set Pα := (ascPochhammer ℂ m).eval ((α + 1) / 2)
  set Pβ := (ascPochhammer ℂ m).eval ((β + 1) / 2)
  set D1 := (ascPochhammer ℂ (2 * m)).eval ((α + β) / 2 + 1)
  set D2 := (ascPochhammer ℂ m).eval ((α + β + ((2 * m : ℕ) : ℂ)) / 2 + 1)
  set Aα := α + ((2 * m + 1 : ℕ) : ℂ)
  set Aβ := β + ((2 * m + 1 : ℕ) : ℂ)
  set B := α + β + 2 * ((2 * m + 1 : ℕ) : ℂ)
  calc
    2 * (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (m.factorial : ℂ) *
        (Pα * (Aα / 2)) * (Pβ * (Aβ / 2)) /
        (D1 * (B / 2) * (D2 * (B / 2)))
        = (2 * ((c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1)) * (m.factorial : ℂ) *
            (Pα * (Aα / 2)) * (Pβ * (Aβ / 2))) /
          (D1 * (B / 2) * (D2 * (B / 2))) := by ring
    _ = ((c + 1) ^ 2 * Aα * Aβ / 4 * (2 * (c ^ 2 - 1) ^ (2 * m) * (m.factorial : ℂ) * Pα * Pβ)) /
          (B ^ 2 / 4 * (D1 * D2)) := by
          rw [hc_pow]; ring
    _ = ((c + 1) ^ 2 * Aα * Aβ / 4) / (B ^ 2 / 4) *
          ((2 * (c ^ 2 - 1) ^ (2 * m) * (m.factorial : ℂ) * Pα * Pβ) / (D1 * D2)) :=
          mul_div_mul_comm _ _ _ _
    _ = (c + 1) ^ 2 * Aα * Aβ / B ^ 2 *
          (2 * (c ^ 2 - 1) ^ (2 * m) * (m.factorial : ℂ) * Pα * Pβ / (D1 * D2)) := by
          congr 1
          rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℂ) ≠ 0)]

/-- Odd-to-even step ($n = 2m + 1 \to 2m + 2$) of the squared-norm recurrence (3.19)
(`\label{eq:3.18}`, lines 836–843) for `bigMinusOneJacobiNormFactor`:
$$h_{2m + 2}(\alpha, \beta, c) = u_{2m + 2}(\alpha, \beta, c) h_{2m + 1}(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiNormFactor_two_mul_add_two (α β c : ℂ) (m : ℕ)
    (hαβ : α + β + 2 * (m : ℂ) + 2 ≠ 0) :
    bigMinusOneJacobiNormFactor α β c (2 * (m + 1)) =
      bigMinusOneJacobiRecU α β c (2 * (m + 1)) *
        bigMinusOneJacobiNormFactor α β c (2 * m + 1) := by
  rw [bigMinusOneJacobiNormFactor_def α β c (2 * (m + 1)),
    bigMinusOneJacobiNormFactor_def α β c (2 * m + 1),
    bigMinusOneJacobiRecU_def α β c (2 * (m + 1))]
  have heven : Even (2 * (m + 1)) := even_two_mul (m + 1)
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp only [heven, hodd, ↓reduceIte, Nat.add_sub_cancel,
    Nat.mul_div_right (m + 1) (by omega : 0 < 2),
    Nat.mul_div_right m (by omega : 0 < 2)]
  have hc_pow : (c ^ 2 - 1) ^ (2 * (m + 1)) =
      (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (c - 1) ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      show c ^ 2 - 1 = (c - 1) * (c + 1) by ring, mul_pow, pow_add (c - 1) (2 * m) 2]
    ring
  have hfac : ((m + 1).factorial : ℂ) = (((2 * (m + 1) : ℕ) : ℂ) / 2) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hd_1 : (ascPochhammer ℂ (2 * (m + 1))).eval ((α + β) / 2 + 1) =
      (ascPochhammer ℂ (2 * m + 1)).eval ((α + β) / 2 + 1) *
        ((α + β + 2 * ((2 * (m + 1) : ℕ) : ℂ)) / 2) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      ascPochhammer_succ_eval (2 * m + 1) ((α + β) / 2 + 1)]
    congr 1; push_cast; ring
  set b := (α + β + ((2 * m + 1 : ℕ) : ℂ) + 1) / 2
  have hb_ne : b ≠ 0 := by
    dsimp [b]
    intro h0
    apply hαβ
    push_cast at h0
    linear_combination 2 * h0
  have harg_b1 : (α + β + ((2 * (m + 1) : ℕ) : ℂ)) / 2 + 1 = b + 1 := by
    dsimp [b]; push_cast; ring
  have hd_2 : (ascPochhammer ℂ (m + 1)).eval ((α + β + ((2 * (m + 1) : ℕ) : ℂ)) / 2 + 1) =
      (ascPochhammer ℂ (m + 1)).eval b *
        (((α + β + 2 * ((2 * (m + 1) : ℕ) : ℂ)) / 2) / b) := by
    rw [harg_b1]
    have h1 := ascPochhammer_eval_succ_left b (m + 1)
    have h2 := ascPochhammer_succ_eval (m + 1) b
    have h3 : b * (ascPochhammer ℂ (m + 1)).eval (b + 1) =
        (ascPochhammer ℂ (m + 1)).eval b * ((α + β + 2 * ((2 * (m + 1) : ℕ) : ℂ)) / 2) := by
      rw [← h1, h2]
      congr 1; dsimp [b]; push_cast; ring
    rw [← mul_div_assoc, ← h3, mul_div_cancel_left₀ _ hb_ne]
  have hnum_u : α + β + ((2 * (m + 1) : ℕ) : ℂ) = 2 * b := by
    dsimp [b]; push_cast; ring
  rw [hc_pow, hfac, hd_1, hd_2, hnum_u]
  set Pα := (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2)
  set Pβ := (ascPochhammer ℂ (m + 1)).eval ((β + 1) / 2)
  set D1 := (ascPochhammer ℂ (2 * m + 1)).eval ((α + β) / 2 + 1)
  set D2 := (ascPochhammer ℂ (m + 1)).eval b
  set N2 := ((2 * (m + 1) : ℕ) : ℂ)
  set B := α + β + 2 * N2
  have h2b_ne : (2 : ℂ) * b ≠ 0 := mul_ne_zero two_ne_zero hb_ne
  calc
    2 * ((c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (c - 1) ^ 2) *
        (N2 / 2 * (m.factorial : ℂ)) * Pα * Pβ /
        (D1 * (B / 2) * (D2 * (B / 2 / b)))
        = ((c - 1) ^ 2 * N2 / 2 *
            (2 * (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (m.factorial : ℂ) * Pα * Pβ)) /
          (((B / 2) * (B / 2 / b)) * (D1 * D2)) := by ring
    _ = ((c - 1) ^ 2 * N2 / 2) / ((B / 2) * (B / 2 / b)) *
          ((2 * (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (m.factorial : ℂ) * Pα * Pβ) /
            (D1 * D2)) :=
          mul_div_mul_comm _ _ _ _
    _ = (c - 1) ^ 2 * N2 * (2 * b) / B ^ 2 *
          (2 * (c - 1) ^ (2 * m) * (c + 1) ^ (2 * m + 1 + 1) * (m.factorial : ℂ) * Pα * Pβ /
            (D1 * D2)) := by
          congr 1
          have hden_eq : (B / 2) * (B / 2 / b) = B ^ 2 / (4 * b) := by
            rw [div_div, div_mul_div_comm]
            ring
          have hnum_eq : (c - 1) ^ 2 * N2 / 2 =
              ((c - 1) ^ 2 * N2 * (2 * b)) / (4 * b) := by
            have h4b : (4 : ℂ) * b = 2 * (2 * b) := by ring
            rw [h4b, mul_div_mul_right _ _ h2b_ne]
          rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ (mul_ne_zero (by norm_num) hb_ne)]

/-- Unified squared-norm recurrence Equation (3.19) (`\label{eq:3.18}`, lines 836–843) for the
closed-form norm $h_n(\alpha, \beta, c)$ of Equation (3.16):
$$h_{n + 1}(\alpha, \beta, c) = u_{n + 1}(\alpha, \beta, c) h_n(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiNorm_succ (u0 α β c : ℂ) (n : ℕ)
    (hαβ : ∀ m : ℕ, n = 2 * m + 1 → α + β + 2 * (m : ℂ) + 2 ≠ 0) :
    bigMinusOneJacobiNorm u0 α β c (n + 1) =
      bigMinusOneJacobiRecU α β c (n + 1) * bigMinusOneJacobiNorm u0 α β c n := by
  rw [bigMinusOneJacobiNorm_def, bigMinusOneJacobiNorm_def]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [bigMinusOneJacobiNormFactor_two_mul_add_one α β c m]
    ring
  · have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h2m2, bigMinusOneJacobiNormFactor_two_mul_add_two α β c m (hαβ m rfl)]
    ring

/-- Closed-form product representation of $h_n(\alpha, \beta, c)$ in terms of the recurrence
coefficients $u_1, \dots, u_n$:
$$h_n(\alpha, \beta, c) = 2 u_0 \prod_{k = 0}^{n - 1} u_{k + 1}(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiNorm_eq_two_mul_prod (u0 α β c : ℂ) (n : ℕ)
    (hαβ : ∀ m : ℕ, 2 * m + 1 < n → α + β + 2 * (m : ℂ) + 2 ≠ 0) :
    bigMinusOneJacobiNorm u0 α β c n =
      2 * u0 * ∏ k ∈ range n, bigMinusOneJacobiRecU α β c (k + 1) := by
  induction n with
  | zero => simp [bigMinusOneJacobiNorm_def, mul_comm]
  | succ k ih =>
    rw [bigMinusOneJacobiNorm_succ u0 α β c k (fun m hm ↦ hαβ m (by omega)),
      ih (fun m hm ↦ hαβ m (by omega)), prod_range_succ]
    ring

/-- Functional squared-norm recurrence Equation (3.18) (`\label{eq:3.18}`, lines 836–840): for any
linear functional $\mathbf{u} \in \mathbb{P}'$ (`u : ℂ[X] →ₗ[ℂ] ℂ`) with respect to which the monic
big $-1$ Jacobi polynomials $(Q_k^{(0)})_k$ are orthogonal,
$$\langle \mathbf{u}, (Q_{n + 1}^{(0)})^2 \rangle =
  u_{n + 1}(\alpha, \beta, c) \langle \mathbf{u}, (Q_n^{(0)})^2 \rangle.$$ -/
theorem apply_sq_bigMinusOneJacobiPoly_succ (u : ℂ[X] →ₗ[ℂ] ℂ) (α β c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0)
    (horth : ∀ i : ℕ, ∀ j < i, u (X ^ j * bigMinusOneJacobiPoly α β c i) = 0)
    (n : ℕ) :
    u (bigMinusOneJacobiPoly α β c (n + 1) ^ 2) =
      bigMinusOneJacobiRecU α β c (n + 1) * u (bigMinusOneJacobiPoly α β c n ^ 2) := by
  have heq : ∀ i : ℕ, bigMinusOneJacobiPoly α β c i =
      Polynomial.monicThreeTerm
        (bigMinusOneJacobiRecB α β c) (bigMinusOneJacobiRecU α β c) i :=
    fun i ↦ bigMinusOneJacobiPoly_eq_monicThreeTerm α β c i hc1 hcm1
      (fun r _ hrne ↦ hvalid r hrne)
  have horth' : ∀ i : ℕ, ∀ j < i,
      u (X ^ j * Polynomial.monicThreeTerm
        (bigMinusOneJacobiRecB α β c) (bigMinusOneJacobiRecU α β c) i) = 0 := by
    intro i j hji
    rw [← heq i]
    exact horth i j hji
  rw [heq (n + 1), heq n]
  have h := Polynomial.apply_sq_monicThreeTerm horth' (Nat.succ_pos n)
  simpa using h

/-- First equality of Equation (3.18) (`\label{eq:3.18}`, line 837): by monicity of
$Q_{n - 1}^{(0)}$ and orthogonality of $Q_n^{(0)}$ to polynomials of degree $< n$,
$$\langle \mathbf{u}, Q_n^{(0)} Q_n^{(0)} \rangle =
  \langle \mathbf{u}, X Q_n^{(0)} Q_{n - 1}^{(0)} \rangle.$$ -/
theorem apply_sq_bigMinusOneJacobiPoly_eq_apply_X_mul (u : ℂ[X] →ₗ[ℂ] ℂ) (α β c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0)
    (horth : ∀ i : ℕ, ∀ j < i, u (X ^ j * bigMinusOneJacobiPoly α β c i) = 0)
    (n : ℕ) :
    u (bigMinusOneJacobiPoly α β c (n + 1) ^ 2) =
      u (X * bigMinusOneJacobiPoly α β c (n + 1) * bigMinusOneJacobiPoly α β c n) := by
  have horth_lt {q : ℂ[X]} (hq : q.degree < (n + 1 : ℕ)) :
      u (bigMinusOneJacobiPoly α β c (n + 1) * q) = 0 :=
    Polynomial.apply_mul_eq_zero_of_forall_lt_X_pow (horth (n + 1)) hq
  have hdeg_n : (bigMinusOneJacobiPoly α β c n).natDegree = n :=
    natDegree_bigMinusOneJacobiPoly α β c n hc1 hcm1 (fun r _ hrne ↦ hvalid r hrne)
  have hstep : ∃ q : ℂ[X], q.degree < (n + 1 : ℕ) ∧
      bigMinusOneJacobiPoly α β c (n + 1) = X * bigMinusOneJacobiPoly α β c n - q := by
    rcases n with _ | m
    · refine ⟨C (bigMinusOneJacobiRecB α β c 0), ?_, ?_⟩
      · exact (degree_C_le).trans_lt (by decide)
      · rw [bigMinusOneJacobiPoly_zero, mul_one,
          bigMinusOneJacobiPoly_one α β c hcm1 (by simpa using hvalid 1 (by omega))]
    · refine ⟨C (bigMinusOneJacobiRecB α β c (m + 1)) * bigMinusOneJacobiPoly α β c (m + 1) +
          C (bigMinusOneJacobiRecU α β c (m + 1)) * bigMinusOneJacobiPoly α β c m, ?_, ?_⟩
      · have hd1 : (C (bigMinusOneJacobiRecB α β c (m + 1)) *
            bigMinusOneJacobiPoly α β c (m + 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
          degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
            ((natDegree_C_mul_le _ _).trans_lt (by rw [hdeg_n]; omega)))
        have hdeg_m : (bigMinusOneJacobiPoly α β c m).natDegree = m :=
          natDegree_bigMinusOneJacobiPoly α β c m hc1 hcm1 (fun r _ hrne ↦ hvalid r hrne)
        have hd2 : (C (bigMinusOneJacobiRecU α β c (m + 1)) *
            bigMinusOneJacobiPoly α β c m).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
          degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
            ((natDegree_C_mul_le _ _).trans_lt (by rw [hdeg_m]; omega)))
        exact (degree_add_le _ _).trans_lt (max_lt hd1 hd2)
      · have hv : BigMinusOneJacobiRecurrenceValid α β (m + 1) := by
          rw [bigMinusOneJacobiRecurrenceValid_def]
          exact fun r _ hrne ↦ hvalid r hrne
        rw [bigMinusOneJacobiPoly_add_two α β c m hc1 hcm1 hv]
        ring
  rcases hstep with ⟨q, hq, hQ⟩
  have hmul : bigMinusOneJacobiPoly α β c (n + 1) ^ 2 =
      X * bigMinusOneJacobiPoly α β c (n + 1) * bigMinusOneJacobiPoly α β c n -
        bigMinusOneJacobiPoly α β c (n + 1) * q := by
    calc
      bigMinusOneJacobiPoly α β c (n + 1) ^ 2
          = bigMinusOneJacobiPoly α β c (n + 1) * bigMinusOneJacobiPoly α β c (n + 1) := sq _
      _ = bigMinusOneJacobiPoly α β c (n + 1) * (X * bigMinusOneJacobiPoly α β c n - q) :=
          congrArg (bigMinusOneJacobiPoly α β c (n + 1) * ·) hQ
      _ = X * bigMinusOneJacobiPoly α β c (n + 1) * bigMinusOneJacobiPoly α β c n -
            bigMinusOneJacobiPoly α β c (n + 1) * q := by ring
  rw [hmul, map_sub, horth_lt hq, sub_zero]

/-! ## Section 3: Remark 3.6 Squared-Norm Factorization & Formal Limits -/

/-- For any $\alpha, \beta, c \in \mathbb{C}$ and $N, m \in \mathbb{N}$, the closed-form squared
norm $h_{2N + 1 + m}(\alpha, \beta, c)$ factorizes into $h_{2N + 1}(\alpha, \beta, c)$ times the
shifted product of $u_{k + 1 + 2N + 1}(\alpha, \beta, c)$:
$$h_{2N + 1 + m}(\alpha, \beta, c) =
  h_{2N + 1}(\alpha, \beta, c) \prod_{k = 0}^{m - 1} u_{k + 1 + 2N + 1}(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiNorm_add_prod_shift (u0 α β c : ℂ) (N m : ℕ)
    (hαβ : ∀ r : ℕ, 2 * r + 1 < 2 * N + 1 + m → α + β + 2 * (r : ℂ) + 2 ≠ 0) :
    bigMinusOneJacobiNorm u0 α β c (2 * N + 1 + m) =
      bigMinusOneJacobiNorm u0 α β c (2 * N + 1) *
        ∏ k ∈ range m, bigMinusOneJacobiRecU α β c (k + 1 + (2 * N + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * N + 1 + (k + 1) = (2 * N + 1 + k) + 1 by omega,
      bigMinusOneJacobiNorm_succ u0 α β c (2 * N + 1 + k) (fun r hr ↦ hαβ r (by omega)),
      ih (fun r hr ↦ hαβ r (by omega)), prod_range_succ,
      show 2 * N + 1 + k + 1 = k + 1 + (2 * N + 1) by omega]
    ring

/-- Remark 3.6 (`\label{rem:2}`, lines 876–890) algebraic norm factorization for $\alpha = -2N - 1$:
using Lemma 3.4 (`bigMinusOneJacobiRecU_shift_alpha_neg`),
$$\frac{1}{2} h_{2N + 1}(\alpha, \beta, c)\, h_m(1; 2N + 1, \beta, -c) =
  h_{2N + 1}(\alpha, \beta, c) \prod_{k = 0}^{m - 1} u_{k + 1 + 2N + 1}(-2N - 1, \beta, c).$$ -/
theorem remark_3_6_norm_factorization_alpha (u0 α β c : ℂ) (N m : ℕ)
    (hβ : ∀ r : ℕ, 2 * r + 1 < m → (2 * (N : ℂ) + 1) + β + 2 * (r : ℂ) + 2 ≠ 0) :
    (1 / 2 : ℂ) * bigMinusOneJacobiNorm u0 α β c (2 * N + 1) *
        bigMinusOneJacobiNorm 1 (2 * (N : ℂ) + 1) β (-c) m =
      bigMinusOneJacobiNorm u0 α β c (2 * N + 1) *
        ∏ k ∈ range m, bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)) := by
  rw [bigMinusOneJacobiNorm_eq_two_mul_prod 1 (2 * (N : ℂ) + 1) β (-c) m hβ]
  have hprod : (∏ k ∈ range m, bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c) (k + 1)) =
      ∏ k ∈ range m, bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)) := by
    refine prod_congr rfl fun k _ ↦ ?_
    exact (bigMinusOneJacobiRecU_shift_alpha_neg N (k + 1) β c).symm
  rw [hprod]
  ring

/-- Remark 3.6 (`\label{rem:2}`, lines 900–905) algebraic norm factorization for $\beta = -2N - 1$:
using Lemma 3.4 (`bigMinusOneJacobiRecU_shift_beta_neg`),
$$\frac{1}{2} h_{2N + 1}(\alpha, \beta, c)\, h_m(1; \alpha, 2N + 1, -c) =
  h_{2N + 1}(\alpha, \beta, c) \prod_{k = 0}^{m - 1} u_{k + 1 + 2N + 1}(\alpha, -2N - 1, c).$$ -/
theorem remark_3_6_norm_factorization_beta (u0 α β c : ℂ) (N m : ℕ)
    (hα : ∀ r : ℕ, 2 * r + 1 < m → α + (2 * (N : ℂ) + 1) + 2 * (r : ℂ) + 2 ≠ 0) :
    (1 / 2 : ℂ) * bigMinusOneJacobiNorm u0 α β c (2 * N + 1) *
        bigMinusOneJacobiNorm 1 α (2 * (N : ℂ) + 1) (-c) m =
      bigMinusOneJacobiNorm u0 α β c (2 * N + 1) *
        ∏ k ∈ range m, bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (k + 1 + (2 * N + 1)) := by
  rw [bigMinusOneJacobiNorm_eq_two_mul_prod 1 α (2 * (N : ℂ) + 1) (-c) m hα]
  have hprod : (∏ k ∈ range m, bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c) (k + 1)) =
      ∏ k ∈ range m, bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (k + 1 + (2 * N + 1)) := by
    refine prod_congr rfl fun k _ ↦ ?_
    exact (bigMinusOneJacobiRecU_shift_beta_neg N (k + 1) α c).symm
  rw [hprod]
  ring

private theorem ascPochhammer_eval_neg_nat (N : ℕ) :
    (ascPochhammer ℂ N).eval (-(N : ℂ)) = (-1 : ℂ) ^ N * (N.factorial : ℂ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_succ_left, show -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) by push_cast; ring,
      ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem continuousAt_bigMinusOneJacobiRecU_alpha (α β c : ℂ) (k : ℕ)
    (hden : α + β + 2 * (k : ℂ) ≠ 0) :
    ContinuousAt (fun ε : ℂ ↦ bigMinusOneJacobiRecU (α + ε) β c k) 0 := by
  have hcongr : (fun ε : ℂ ↦ bigMinusOneJacobiRecU (α + ε) β c k) =
      if Even k then
        fun ε : ℂ ↦ (c - 1) ^ 2 * (k : ℂ) * (α + ε + β + (k : ℂ)) /
          (α + ε + β + 2 * (k : ℂ)) ^ 2
      else
        fun ε : ℂ ↦ (c + 1) ^ 2 * (α + ε + (k : ℂ)) * (β + (k : ℂ)) /
          (α + ε + β + 2 * (k : ℂ)) ^ 2 := by
    ext ε
    rw [bigMinusOneJacobiRecU_def]
    split_ifs <;> rfl
  rw [hcongr]
  split_ifs
  · refine ContinuousAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · simpa using pow_ne_zero 2 hden
  · refine ContinuousAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · simpa using pow_ne_zero 2 hden

private theorem normFactor_alpha_eps_div_eq (N : ℕ) (β c ε : ℂ) (hε : ε ≠ 0) :
    bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1) / ε =
      (c - 1) ^ (2 * N) * (c + 1) ^ (2 * N + 2) * (N.factorial : ℂ) *
        (ascPochhammer ℂ N).eval (ε / 2 - (N : ℂ)) *
        (ascPochhammer ℂ (N + 1)).eval ((β + 1) / 2) /
        ((ascPochhammer ℂ (2 * N + 1)).eval ((β - 2 * (N : ℂ) + 1 + ε) / 2) *
          (ascPochhammer ℂ (N + 1)).eval ((β + 1 + ε) / 2)) := by
  rw [bigMinusOneJacobiNormFactor_def]
  have hodd : ¬ Even (2 * N + 1) := by simp
  simp only [hodd, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_div_right N (by omega : 0 < 2)]
  have harg1 : (-2 * (N : ℂ) - 1 + ε + 1) / 2 = ε / 2 - (N : ℂ) := by ring
  have hpoch : (ascPochhammer ℂ (N + 1)).eval (ε / 2 - (N : ℂ)) =
      (ascPochhammer ℂ N).eval (ε / 2 - (N : ℂ)) * (ε / 2) := by
    rw [ascPochhammer_succ_eval]
    congr 1; ring
  have harg2 : (-2 * (N : ℂ) - 1 + ε + β) / 2 + 1 = (β - 2 * (N : ℂ) + 1 + ε) / 2 := by ring
  have harg3 : (-2 * (N : ℂ) - 1 + ε + β + ((2 * N + 1 : ℕ) : ℂ) + 1) / 2 =
      (β + 1 + ε) / 2 := by push_cast; ring
  rw [harg1, hpoch, harg2, harg3, show 2 * N + 1 + 1 = 2 * N + 2 by omega]
  field_simp [hε]

/-- Punctured $\varepsilon \to 0$ limit for the $\varepsilon^{-1}$-regularized coupling factor
$\frac{1}{2} h_{2N + 1}(u_0 / \varepsilon; -2N - 1 + \varepsilon, \beta, c)$ converging to the
non-vanishing regularized constant `bigMinusOneJacobiLambdaReg u0 N β c`. -/
theorem tendsto_bigMinusOneJacobiNorm_div_eps_alpha_base (u0 β c : ℂ) (N : ℕ)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((β - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((β + 1) / 2) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦ (1 / 2 : ℂ) *
        bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (bigMinusOneJacobiLambdaReg u0 N β c)) := by
  let g : ℂ → ℂ := fun ε ↦
    (u0 / 2) *
      ((c - 1) ^ (2 * N) * (c + 1) ^ (2 * N + 2) * (N.factorial : ℂ) *
        (ascPochhammer ℂ N).eval (ε / 2 - (N : ℂ)) *
        (ascPochhammer ℂ (N + 1)).eval ((β + 1) / 2) /
        ((ascPochhammer ℂ (2 * N + 1)).eval ((β - 2 * (N : ℂ) + 1 + ε) / 2) *
          (ascPochhammer ℂ (N + 1)).eval ((β + 1 + ε) / 2)))
  have hev :
      (fun ε : ℂ ↦ (1 / 2 : ℂ) *
        bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1))
      =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    rw [bigMinusOneJacobiNorm_def]
    calc
      (1 / 2 : ℂ) *
          (u0 / ε * bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1))
          = (u0 / 2) *
              (bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1) / ε) := by
            ring
      _ = g ε := by rw [normFactor_alpha_eps_div_eq N β c ε hε']
  refine Filter.Tendsto.congr' hev.symm ?_
  have hg0 : g 0 = bigMinusOneJacobiLambdaReg u0 N β c := by
    dsimp [g]
    rw [bigMinusOneJacobiLambdaReg_def, zero_div, zero_sub, add_zero, add_zero,
      ascPochhammer_eval_neg_nat]
    field_simp [hden1, hden2]
  rw [← hg0]
  have hcont : ContinuousAt g 0 := by
    dsimp [g]
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.div ?_ ?_ ?_)
    · refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
      exact ((ascPochhammer ℂ N).continuous.continuousAt).comp (by fun_prop)
    · refine ContinuousAt.mul ?_ ?_
      · exact ((ascPochhammer ℂ (2 * N + 1)).continuous.continuousAt).comp (by fun_prop)
      · exact ((ascPochhammer ℂ (N + 1)).continuous.continuousAt).comp (by fun_prop)
    · simpa using mul_ne_zero hden1 hden2
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Punctured $\varepsilon \to 0$ limit for the $\varepsilon^{-1}$-regularized coupling factor in
the $\beta = -2N - 1 + \varepsilon$ branch:
$$\frac{1}{2} h_{2N + 1}(u_0 / \varepsilon; \alpha, -2N - 1 + \varepsilon, c) \longrightarrow
  \lambda_N^{\mathrm{reg}}(u_0, \alpha, c).$$ -/
theorem tendsto_bigMinusOneJacobiNorm_div_eps_beta_base (u0 α c : ℂ) (N : ℕ)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((α - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((α + 1) / 2) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦ (1 / 2 : ℂ) *
        bigMinusOneJacobiNorm (u0 / ε) α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (bigMinusOneJacobiLambdaReg u0 N α c)) := by
  have hcomm : (fun ε : ℂ ↦ (1 / 2 : ℂ) *
      bigMinusOneJacobiNorm (u0 / ε) α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1)) =
      (fun ε : ℂ ↦ (1 / 2 : ℂ) *
        bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1)) := by
    ext ε; rw [bigMinusOneJacobiNorm_comm]
  rw [hcomm]
  exact tendsto_bigMinusOneJacobiNorm_div_eps_alpha_base u0 α c N hden1 hden2

/-- Remark 3.6 (`\label{rem:2}`, lines 885–890) genuine punctured $\varepsilon \to 0$ formal
limit theorem for $\alpha = -2N - 1 + \varepsilon$: with $u_0(\varepsilon) = u_0 / \varepsilon$
cancelling the simple zero of $h_{2N + 1}(-2N - 1 + \varepsilon, \beta, c)$,
$$\lim_{\varepsilon \to 0}
    h_{2N + 1 + m}(u_0 / \varepsilon; -2N - 1 + \varepsilon, \beta, c) =
  \lambda_N^{\mathrm{reg}}(u_0, \beta, c) \cdot h_m(1; 2N + 1, \beta, -c),$$
whose right-hand side is non-vanishing whenever $u_0 \ne 0$, $c \ne \pm 1$, and the shifted
parameters are non-degenerate. -/
theorem remark_3_6_formal_limit_alpha (u0 β c : ℂ) (N m : ℕ)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((β - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((β + 1) / 2) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦ bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1 + m))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (bigMinusOneJacobiLambdaReg u0 N β c *
        bigMinusOneJacobiNorm 1 (2 * (N : ℂ) + 1) β (-c) m)) := by
  have hbase := tendsto_bigMinusOneJacobiNorm_div_eps_alpha_base u0 β c N hden1 hden2
  have hbase2 : Tendsto
      (fun ε : ℂ ↦ bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * bigMinusOneJacobiLambdaReg u0 N β c)) := by
    have h := hbase.const_mul (2 : ℂ)
    convert h using 1
    ext ε; ring
  have hprod_lim : Tendsto
      (fun ε : ℂ ↦ ∏ k ∈ range m,
        bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1 + ε) β c (k + 1 + (2 * N + 1)))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (∏ k ∈ range m,
        bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)))) := by
    have hstep : ∀ n : ℕ, Tendsto
        (fun ε : ℂ ↦ ∏ k ∈ range n,
          bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1 + ε) β c (k + 1 + (2 * N + 1)))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (∏ k ∈ range n,
          bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)))) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hdk : (-2 * (N : ℂ) - 1) + β + 2 * ((k + 1 + (2 * N + 1) : ℕ) : ℂ) ≠ 0 :=
          hvalid (k + 1 + (2 * N + 1)) (by omega)
        have hck : Tendsto
            (fun ε : ℂ ↦ bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1 + ε) β c (k + 1 + (2 * N + 1)))
            (𝓝[≠] (0 : ℂ))
            (𝓝 (bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)))) := by
          have hc := continuousAt_bigMinusOneJacobiRecU_alpha (-2 * (N : ℂ) - 1) β c
            (k + 1 + (2 * N + 1)) hdk
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa [prod_range_succ] using ih.mul hck
    exact hstep m
  have hmul := hbase2.mul hprod_lim
  have htarget : 2 * bigMinusOneJacobiLambdaReg u0 N β c *
      (∏ k ∈ range m, bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1))) =
      bigMinusOneJacobiLambdaReg u0 N β c *
        bigMinusOneJacobiNorm 1 (2 * (N : ℂ) + 1) β (-c) m := by
    have hβm : ∀ r : ℕ, 2 * r + 1 < m → (2 * (N : ℂ) + 1) + β + 2 * (r : ℂ) + 2 ≠ 0 := by
      intro r _
      have h := hvalid (2 * N + r + 2) (by omega)
      push_cast at h ⊢; convert h using 1; ring
    rw [bigMinusOneJacobiNorm_eq_two_mul_prod 1 (2 * (N : ℂ) + 1) β (-c) m hβm]
    have hshift : (∏ k ∈ range m, bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c) (k + 1)) =
        ∏ k ∈ range m, bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (k + 1 + (2 * N + 1)) := by
      refine prod_congr rfl fun k _ ↦ (bigMinusOneJacobiRecU_shift_alpha_neg N (k + 1) β c).symm
    rw [hshift]; ring
  rw [htarget] at hmul
  have hev : (fun ε : ℂ ↦
      bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1) *
        ∏ k ∈ range m, bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1 + ε) β c (k + 1 + (2 * N + 1)))
      =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun ε : ℂ ↦
        bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1 + m)) := by
    have hopen : ∀ r ∈ range (2 * N + 1 + m),
        ∀ᶠ ε in 𝓝 (0 : ℂ), (-2 * (N : ℂ) - 1 + ε) + β + 2 * (r : ℂ) + 2 ≠ 0 := by
      intro r _
      have h0 : (-2 * (N : ℂ) - 1 + (0 : ℂ)) + β + 2 * (r : ℂ) + 2 ≠ 0 := by
        have h := hvalid (r + 1) (by omega)
        push_cast at h ⊢; convert h using 1; ring
      have hc : ContinuousAt (fun ε : ℂ ↦ (-2 * (N : ℂ) - 1 + ε) + β + 2 * (r : ℂ) + 2) 0 := by
        fun_prop
      exact hc.eventually_ne h0
    have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ r ∈ range (2 * N + 1 + m),
        (-2 * (N : ℂ) - 1 + ε) + β + 2 * (r : ℂ) + 2 ≠ 0 :=
      Filter.eventually_all_finset (range (2 * N + 1 + m)) |>.mpr hopen
    filter_upwards [nhdsWithin_le_nhds hall] with ε hε
    exact (bigMinusOneJacobiNorm_add_prod_shift (u0 / ε) (-2 * (N : ℂ) - 1 + ε) β c N m
      (fun r hr ↦ hε r (mem_range.mpr (by omega)))).symm
  exact hmul.congr' hev

/-- Remark 3.6 (`\label{rem:2}`, lines 885–890) $u_0$-independent punctured $\varepsilon \to 0$
ratio limit for $\alpha = -2N - 1 + \varepsilon$:
$$\lim_{\varepsilon \to 0}
    \frac{h_{2N + 1 + m}(-2N - 1 + \varepsilon, \beta, c)}
      {h_{2N + 1}(-2N - 1 + \varepsilon, \beta, c)} =
  \frac{1}{2} h_m(1; 2N + 1, \beta, -c).$$ -/
theorem remark_3_6_ratio_limit_alpha (β c : ℂ) (N m : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((β - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((β + 1) / 2) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦
        bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1 + m) /
          bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) β c (2 * N + 1))
      (𝓝[≠] (0 : ℂ))
      (𝓝 ((1 / 2 : ℂ) * bigMinusOneJacobiNormFactor (2 * (N : ℂ) + 1) β (-c) m)) := by
  have hnum := remark_3_6_formal_limit_alpha 1 β c N m hden1 hden2 hvalid
  have hden := (tendsto_bigMinusOneJacobiNorm_div_eps_alpha_base 1 β c N hden1 hden2).const_mul
    (2 : ℂ)
  have hlam_ne : bigMinusOneJacobiLambdaReg 1 N β c ≠ 0 :=
    bigMinusOneJacobiLambdaReg_ne_zero one_ne_zero hc1 hcm1 hden1
  have hdiv := hnum.div hden (mul_ne_zero two_ne_zero hlam_ne)
  have hlim_eq : bigMinusOneJacobiLambdaReg 1 N β c *
      bigMinusOneJacobiNorm 1 (2 * (N : ℂ) + 1) β (-c) m /
      (2 * bigMinusOneJacobiLambdaReg 1 N β c) =
      (1 / 2 : ℂ) * bigMinusOneJacobiNormFactor (2 * (N : ℂ) + 1) β (-c) m := by
    rw [bigMinusOneJacobiNorm_def, one_mul]
    field_simp [hlam_ne]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  dsimp only [Pi.div_apply]
  rw [bigMinusOneJacobiNorm_def, bigMinusOneJacobiNorm_def]
  field_simp [hε']

/-- Remark 3.6 (`\label{rem:2}`, lines 900–905) genuine punctured $\varepsilon \to 0$ formal
limit theorem for $\beta = -2N - 1 + \varepsilon$:
$$\lim_{\varepsilon \to 0}
    h_{2N + 1 + m}(u_0 / \varepsilon; \alpha, -2N - 1 + \varepsilon, c) =
  \lambda_N^{\mathrm{reg}}(u_0, \alpha, c) \cdot h_m(1; \alpha, 2N + 1, -c).$$ -/
theorem remark_3_6_formal_limit_beta (u0 α c : ℂ) (N m : ℕ)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((α - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((α + 1) / 2) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦ bigMinusOneJacobiNorm (u0 / ε) α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1 + m))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (bigMinusOneJacobiLambdaReg u0 N α c *
        bigMinusOneJacobiNorm 1 α (2 * (N : ℂ) + 1) (-c) m)) := by
  have hvalid' : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + α + 2 * (r : ℂ) ≠ 0 := by
    intro r hr; rw [add_comm (-2 * (N : ℂ) - 1) α]; exact hvalid r hr
  have h := remark_3_6_formal_limit_alpha u0 α c N m hden1 hden2 hvalid'
  have hfun : (fun ε : ℂ ↦
      bigMinusOneJacobiNorm (u0 / ε) (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1 + m)) =
      (fun ε : ℂ ↦
        bigMinusOneJacobiNorm (u0 / ε) α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1 + m)) := by
    ext ε; exact bigMinusOneJacobiNorm_comm _ _ _ _ _
  rw [hfun, bigMinusOneJacobiNorm_comm 1 (2 * (N : ℂ) + 1) α (-c) m] at h
  exact h

/-- Remark 3.6 (`\label{rem:2}`, lines 900–905) $u_0$-independent punctured $\varepsilon \to 0$
ratio limit for $\beta = -2N - 1 + \varepsilon$:
$$\lim_{\varepsilon \to 0}
    \frac{h_{2N + 1 + m}(\alpha, -2N - 1 + \varepsilon, c)}
      {h_{2N + 1}(\alpha, -2N - 1 + \varepsilon, c)} =
  \frac{1}{2} h_m(1; \alpha, 2N + 1, -c).$$ -/
theorem remark_3_6_ratio_limit_beta (α c : ℂ) (N m : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hden1 : (ascPochhammer ℂ (2 * N + 1)).eval ((α - 2 * (N : ℂ) + 1) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (N + 1)).eval ((α + 1) / 2) ≠ 0)
    (hvalid : ∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) :
    Tendsto
      (fun ε : ℂ ↦
        bigMinusOneJacobiNormFactor α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1 + m) /
          bigMinusOneJacobiNormFactor α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1))
      (𝓝[≠] (0 : ℂ))
      (𝓝 ((1 / 2 : ℂ) * bigMinusOneJacobiNormFactor α (2 * (N : ℂ) + 1) (-c) m)) := by
  have hvalid' : ∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + α + 2 * (r : ℂ) ≠ 0 := by
    intro r hr; rw [add_comm (-2 * (N : ℂ) - 1) α]; exact hvalid r hr
  have h := remark_3_6_ratio_limit_alpha α c N m hc1 hcm1 hden1 hden2 hvalid'
  have hfun : (fun ε : ℂ ↦
      bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1 + m) /
        bigMinusOneJacobiNormFactor (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1)) =
      (fun ε : ℂ ↦
        bigMinusOneJacobiNormFactor α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1 + m) /
          bigMinusOneJacobiNormFactor α (-2 * (N : ℂ) - 1 + ε) c (2 * N + 1)) := by
    ext ε
    rw [bigMinusOneJacobiNormFactor_comm (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1 + m),
      bigMinusOneJacobiNormFactor_comm (-2 * (N : ℂ) - 1 + ε) α c (2 * N + 1)]
  rw [hfun, bigMinusOneJacobiNormFactor_comm (2 * (N : ℂ) + 1) α (-c) m] at h
  exact h

end

end Papers.arxiv_2308_13583
