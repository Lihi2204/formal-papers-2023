module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Preliminary Carathéodory–Libera–Złotkiewicz and Choi–Kim–Sugawa Lemmas

Formalizes under standard Lean axioms Section 2 of Mandal
and Ahamed (`arXiv:2307.02741v1`):

* Carathéodory coefficient bound `|c_n| ≤ 2` (`norm_caratheodoryCoeff_le_two`).
* Third-order Libera–Złotkiewicz coefficient parameterization (`liberaZlotkiewicz_nonneg_repr`),
  first and second extremal rational Carathéodory uniqueness theorems
  (`caratheodory_unique_of_norm_tau1_eq_one`, `caratheodory_unique_of_norm_tau2_eq_one`,
  `caratheodory_unique_of_real_tau1_of_norm_tau2_eq_one`), and a counterexample
  (`not_exists_caratheodory_unconjugated_tau2`) showing that $|\tau_1|^2$ and $\overline{\tau_1}$
  are required when $\tau_1 \in \mathbb{D}$ is non-real (with the third-order extremal rational
  function and uniqueness in `CaratheodoryExtremals.lean`).
* Choi–Kim–Sugawa closed-disc quadratic maximization formula (`choiKimSugawa_max_closedBall`) and
  all branch evaluations of $Y(A, B, C)$ and $R(A, B, C)$ in Cases (i) and (ii).

## Main declarations

* `Papers.arxiv_2307_02741.liberaZlotkiewicz_nonneg_repr`: third-order Libera–Złotkiewicz
  parameterization for normalized Carathéodory functions with `c₁ ≥ 0`.
* `Papers.arxiv_2307_02741.caratheodory_unique_of_norm_tau1_eq_one`,
  `Papers.arxiv_2307_02741.caratheodory_unique_of_norm_tau2_eq_one`,
  `Papers.arxiv_2307_02741.not_exists_caratheodory_unconjugated_tau2`: first and second extremal
  uniqueness and non-real-$\tau_1$ counterexample.
* `Papers.arxiv_2307_02741.choiKimSugawa_max_closedBall`: Choi–Kim–Sugawa closed-disc maximum
  theorem.

## Source correspondence

In `main.tex` (Section 2):

* `\label{eq-1.5}`: `norm_caratheodoryCoeff_le_two`.
* `\label{lem-2.1}`, `\label{eq-2.3}`:
  `liberaZlotkiewicz_nonneg_repr`, `caratheodory_unique_of_norm_tau1_eq_one`,
  `caratheodory_unique_of_norm_tau2_eq_one`, `caratheodory_unique_of_real_tau1_of_norm_tau2_eq_one`.
* `\label{lem-2.2}`: `choiKimSugawa_max_closedBall`, `choiKimSugawa_case_one_ge`,
  `choiKimSugawa_case_one_lt`, `choiKimSugawa_case_two_first`, `choiKimSugawa_case_two_second`,
  `choiKimSugawa_case_two_otherwise`, `choiKimSugawaR_first`, `choiKimSugawaR_second`,
  `choiKimSugawaR_otherwise`.

## Formalization Notes

In `\label{lem-2.1}`, `\label{eq-2.1}`–`\label{eq-2.3}` assume real $\tau_1 \in [0, 1]$ (so
$|\tau_1|^2 = \tau_1^2$ and $\overline{\tau_1} = \tau_1$), whereas the uniqueness clauses on p. 4
quantify over complex $\tau_1 \in \mathbb{D}$. For non-real $\tau_1 \in \mathbb{D}$, $|\tau_1|^2$
and $\overline{\tau_1}\tau_2^2$ must replace $\tau_1^2$ and $\tau_1\tau_2^2$
(`not_exists_caratheodory_unconjugated_tau2`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-! ### 1. Carathéodory coefficient bound and Libera–Złotkiewicz parameterization -/

section LiberaZlotkiewiczSection

/-- Every normalized Carathéodory function $p(z) = 1 + \sum_{n=1}^{\infty} c_n z^n \in \mathcal{P}$
satisfies $|c_n| \le 2$ for all $n \ge 1$. -/
theorem norm_caratheodoryCoeff_le_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ 2 := by
  rw [taylorCoeffZero_def]
  exact hp.norm_iteratedDeriv_zero_div_factorial_le hn

/-- **Libera–Złotkiewicz parameterization.**
If $p \in \mathcal{P}$ has $c_1 = (r : \mathbb{C})$ with $r \ge 0$, then there exist
$\tau_1 \in [0, 1]$ and $\tau_2, \tau_3 \in \overline{\mathbb{D}}$ expressing $c_1, c_2, c_3$ in
terms of $\tau_1, \tau_2, \tau_3$. -/
theorem liberaZlotkiewicz_nonneg_repr {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {r : ℝ} (hr : 0 ≤ r) (hc₁ : taylorCoeffZero p 1 = (r : ℂ)) :
    ∃ τ₁ : ℝ, τ₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ τ₂ ∈ Metric.closedBall (0 : ℂ) 1, ∃ τ₃ ∈ Metric.closedBall (0 : ℂ) 1,
        taylorCoeffZero p 1 = 2 * (τ₁ : ℂ) ∧
        taylorCoeffZero p 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ∧
        taylorCoeffZero p 3 =
          2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
            2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
            2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  obtain ⟨hr_le, τ₂, hτ₂, τ₃, hτ₃, h2, h3⟩ :=
    hp.exists_liberaZlotkiewicz_of_real_nonneg hr hc₁
  let τ₁ : ℝ := r / 2
  have hτ₁_mem : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [τ₁]; linarith, by dsimp [τ₁]; linarith⟩
  have hr_eq : (r : ℂ) = 2 * (τ₁ : ℂ) := by
    dsimp only [τ₁]
    push_cast
    ring
  have h4_eq : ((4 - r ^ 2 : ℝ) : ℂ) = 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) := by
    dsimp only [τ₁]
    push_cast
    ring
  refine ⟨τ₁, hτ₁_mem, τ₂, hτ₂, τ₃, hτ₃, hc₁.trans hr_eq, ?_, ?_⟩
  · have h2' : 2 * taylorCoeffZero p 2 =
        2 * (2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂) := by
      rw [h2, hr_eq, h4_eq]
      ring
    linear_combination h2' / 2
  · have h3' : 4 * taylorCoeffZero p 3 =
        4 * (2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
      rw [h3, hr_eq, h4_eq]
      ring
    linear_combination h3' / 4

/-- First-order extremal Carathéodory uniqueness: if $|\tau_1| = 1$ and $p \in \mathcal{P}$ has
$c_1 = 2\tau_1$, then $p(z) = (1 + \tau_1 z) / (1 - \tau_1 z)$ on $\mathbb{D}$. -/
theorem caratheodory_unique_of_norm_tau1_eq_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {τ₁ : ℂ} (hτ₁ : ‖τ₁‖ = 1) (hc₁ : taylorCoeffZero p 1 = 2 * τ₁) :
    Set.EqOn p (caratheodoryExtremalOne τ₁) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  exact hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hτ₁ hc₁

/-- Second-order extremal Carathéodory uniqueness: if $|\tau_1| < 1$, $|\tau_2| = 1$, and
$p \in \mathcal{P}$ has $c_1 = 2\tau_1$ and $c_2 = 2\tau_1^2 + 2(1 - |\tau_1|^2)\tau_2$, then $p$
agrees on $\mathbb{D}$ with `caratheodoryExtremalTwo τ₁ τ₂`. -/
theorem caratheodory_unique_of_norm_tau2_eq_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {τ₁ τ₂ : ℂ} (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * τ₁)
    (hc₂ : taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) :
    Set.EqOn p (caratheodoryExtremalTwo τ₁ τ₂) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  rw [Complex.taylorCoeffZero_two] at hc₂
  exact hp.eqOn_caratheodoryExtremalTwo_of_coeff hτ₁ hτ₂ hc₁ hc₂

/-- Real-$\tau_1 \in [0, 1)$ specialization of second-order extremal Carathéodory uniqueness. -/
theorem caratheodory_unique_of_real_tau1_of_norm_tau2_eq_one {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Ico (0 : ℝ) 1)
    {τ₂ : ℂ} (hτ₂ : ‖τ₂‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * (τ₁ : ℂ))
    (hc₂ : taylorCoeffZero p 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂) :
    Set.EqOn p (caratheodoryExtremalTwo (τ₁ : ℂ) τ₂) (Metric.ball 0 1) := by
  have hnorm : ‖(τ₁ : ℂ)‖ = τ₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ₁.1]
  exact caratheodory_unique_of_norm_tau2_eq_one hp (by rw [hnorm]; exact hτ₁.2) hτ₂ hc₁
    (by rwa [hnorm])

/-- Non-existence of a Carathéodory function with unconjugated complex $\tau_1$ in the second-order
parameterization: at $\tau_1 = i / 2 \in \mathbb{D}$ and $\tau_2 = 1 \in \mathbb{T}$, no
$p \in \mathcal{P}$ satisfies $c_1 = 2\tau_1$ and $c_2 = 2\tau_1^2 + 2(1 - \tau_1^2)\tau_2$. -/
theorem not_exists_caratheodory_unconjugated_tau2 :
    let τ₁ : ℂ := I / 2
    let τ₂ : ℂ := 1
    ‖τ₁‖ < 1 ∧ ‖τ₂‖ = 1 ∧
      ¬ ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
        taylorCoeffZero p 1 = 2 * τ₁ ∧
        taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * (1 - τ₁ ^ 2) * τ₂ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨p, hp, hc₁, hc₂⟩
  have hle := hp.norm_coeff_two_sub_half_sq_le
  rw [← Complex.taylorCoeffZero_one, ← Complex.taylorCoeffZero_two, hc₁, hc₂] at hle
  have h1 : 2 * (I / 2) = I := by ring
  have h2 : 2 * (I / 2) ^ 2 + 2 * (1 - (I / 2) ^ 2) * (1 : ℂ) - (2 * (I / 2)) ^ 2 / 2 =
      (5 / 2 : ℂ) := by
    rw [h1, div_pow, I_sq]; norm_num
  rw [h2, h1, Complex.norm_I] at hle
  norm_num at hle

end LiberaZlotkiewiczSection

/-! ### 2. Choi–Kim–Sugawa quadratic disc maximum -/

section ChoiKimSugawaSection

/-- **Choi–Kim–Sugawa closed-disc maximum.**
For any real numbers $A, B, C$, `choiKimSugawaY A B C` is the greatest value of
`|A + B z + C z^2| + 1 - |z|^2` over $z \in \overline{\mathbb{D}}$. -/
theorem choiKimSugawa_max_closedBall (A B C : ℝ) :
    IsGreatest
      ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaY A B C) :=
  isGreatest_norm_quad_closedBall A B C

/-- Upper branch of `choiKimSugawaY` for $AC \ge 0$: when $|B| \ge 2(1 - |C|)$,
$Y(A, B, C) = |A| + |B| + |C|$. -/
theorem choiKimSugawa_case_one_ge {A B C : ℝ} (hAC : 0 ≤ A * C) (hB : 2 * (1 - |C|) ≤ |B|) :
    choiKimSugawaY A B C = |A| + |B| + |C| :=
  choiKimSugawaY_of_mul_nonneg_of_ge hAC hB

/-- Lower branch of `choiKimSugawaY` for $AC \ge 0$: when $|B| < 2(1 - |C|)$,
$Y(A, B, C) = 1 + |A| + B^2 / (4(1 - |C|))$. -/
theorem choiKimSugawa_case_one_lt {A B C : ℝ} (hAC : 0 ≤ A * C) (hB : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 - |C|)) :=
  choiKimSugawaY_of_mul_nonneg_of_lt hAC hB

/-- First branch of `choiKimSugawaY` for $AC < 0$: when $-4AC(C^{-2} - 1) \le B^2$ and
$|B| < 2(1 - |C|)$, $Y(A, B, C) = 1 - |A| + B^2 / (4(1 - |C|))$. -/
theorem choiKimSugawa_case_two_first {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2) (h₂ : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 - |A| + B ^ 2 / (4 * (1 - |C|)) :=
  choiKimSugawaY_of_mul_neg_of_first hAC h₁ h₂

/-- Second branch of `choiKimSugawaY` for $AC < 0$: when
$B^2 < \min(4(1 + |C|)^2, -4AC(C^{-2} - 1))$,
$Y(A, B, C) = 1 + |A| + B^2 / (4(1 + |C|))$. -/
theorem choiKimSugawa_case_two_second {A B C : ℝ} (hAC : A * C < 0)
    (h : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 + |C|)) :=
  choiKimSugawaY_of_mul_neg_of_second hAC h

/-- Third branch of `choiKimSugawaY` for $AC < 0$: when neither interior condition holds,
$Y(A, B, C) = R(A, B, C)$. -/
theorem choiKimSugawa_case_two_otherwise {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (h₂ : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2) :
    choiKimSugawaY A B C = choiKimSugawaR A B C :=
  choiKimSugawaY_of_mul_neg_of_otherwise hAC h₁ h₂

/-- First branch of `choiKimSugawaR`: when $|C|(|B| + 4|A|) \le |AB|$,
$R(A, B, C) = |A| + |B| - |C|$. -/
theorem choiKimSugawaR_first {A B C : ℝ} (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choiKimSugawaR A B C = |A| + |B| - |C| :=
  choiKimSugawaR_of_le_first h

/-- Second branch of `choiKimSugawaR`: when $AC < 0$ and $|AB| \le |C|(|B| - 4|A|)$,
$R(A, B, C) = -|A| + |B| + |C|$. -/
theorem choiKimSugawaR_second {A B C : ℝ} (hAC : A * C < 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choiKimSugawaR A B C = -|A| + |B| + |C| :=
  choiKimSugawaR_of_le_second hAC h

/-- Third branch of `choiKimSugawaR`: when $|C|(|B| - 4|A|) < |AB| < |C|(|B| + 4|A|)$,
$R(A, B, C) = (|C| + |A|) \sqrt{1 - B^2 / (4AC)}$. -/
theorem choiKimSugawaR_otherwise {A B C : ℝ} (h₁ : |A * B| < |C| * (|B| + 4 * |A|))
    (h₂ : |C| * (|B| - 4 * |A|) < |A * B|) :
    choiKimSugawaR A B C = (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rw [choiKimSugawaR_of_otherwise h₁ h₂, add_comm |A| |C|]

end ChoiKimSugawaSection

end Papers.arxiv_2307_02741
