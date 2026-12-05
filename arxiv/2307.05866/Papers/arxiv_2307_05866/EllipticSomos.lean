module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Papers.arxiv_2307_05866.SomosLaurent

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Weierstrass Sigma Solution of Somos-4, Three-Term Gale--Robinson Relations, and Subsequences

Formalization of Sections 1 and 5 of Andrei K. Svinin, *Somos-4 equation and related equations*
(`arXiv:2307.05866`, `main.tex`), covering:

1. **Analytic Weierstrass $\sigma$ parametrization (Section 1)**:
   `companionEDS_eq_weierstrassSigma_div` (formula `(1.11)`, `\label{77766}`) and
   `somosFour_sigma_solution` / `somosFour_sigma_solution_exists` (Theorem `\label{987}`, `(1.10)`),
   expressing `companionEDS` and everywhere nonzero complex Somos-4 sequences (for $\alpha \neq 0$,
   $g_2^3 - 27 g_3^2 \neq 0$) via `PeriodPair.weierstrassSigma` with repaired
   $B = t_1 \sigma_L(z_0) \sigma_L(\kappa) / (t_0 \sigma_L(z_0 + \kappa))$.
2. **Three-term Gale--Robinson relations (Section 5, Theorem `\label{77651}`)**:
   `galeRobinson_companionEDS_complex` over $\mathbb{C}$ via
   `PeriodPair.weierstrassSigma_riemann_addition`; `galeRobinson_companionEDS` over any field `K`
   (without assuming $b \neq 0$, $g_2^3 - 27 g_3^2 \neq 0$, or `CharZero K`) via real-box
   polynomial vanishing and localization away from $t_0 t_1 t_2 t_3$;
   `galeRobinson_companionEDS_eval_unit` / `galeRobinson_companionEDS_of_domain` over commutative
   rings and domains; and `vanDerPoortenSwart_even` / `vanDerPoortenSwart_odd`.
3. **Subsequence closure (Section 5, Corollary `\label{7653096}` and repaired `\label{7688896}`)**:
   `somosFour_subsequence_mul_sq`, `somosFour_subsequence` (with repaired $\beta_d = -W_{3d}/W_d$),
   `companionEDS_subsequence_two_coeffs`, `companionEDS_subsequence_three_coeffs`, and
   unconditional field theorems `somosFour_subsequence_two` and `somosFour_subsequence_three`.
4. **Witnesses and source discrepancy counterexamples**:
   Positive witnesses on `classicalSomosFour` over $\mathbb{Q}$ and $\mathbb{C}$, plus compiling
   counterexamples on `2 * classicalSomosFour` and `classicalSomosFour` for the missing $t_0$ in
   $B$ (`\label{987}`) and the positive sign in `\label{7688896}` at $d = 2, 3$.

## Main declarations

* `Papers.arxiv_2307_05866.companionEDS_eq_weierstrassSigma_div`,
  `Papers.arxiv_2307_05866.somosFour_sigma_solution`,
  `Papers.arxiv_2307_05866.somosFour_sigma_solution_exists`
* `Papers.arxiv_2307_05866.galeRobinson_companionEDS_complex`,
  `Papers.arxiv_2307_05866.galeRobinson_companionEDS`,
  `Papers.arxiv_2307_05866.galeRobinson_companionEDS_eval_unit`,
  `Papers.arxiv_2307_05866.galeRobinson_companionEDS_of_domain`,
  `Papers.arxiv_2307_05866.vanDerPoortenSwart_even`,
  `Papers.arxiv_2307_05866.vanDerPoortenSwart_odd`
* `Papers.arxiv_2307_05866.somosFour_subsequence_mul_sq`,
  `Papers.arxiv_2307_05866.somosFour_subsequence`,
  `Papers.arxiv_2307_05866.companionEDS_subsequence_two_coeffs`,
  `Papers.arxiv_2307_05866.companionEDS_subsequence_three_coeffs`,
  `Papers.arxiv_2307_05866.somosFour_subsequence_two`,
  `Papers.arxiv_2307_05866.somosFour_subsequence_three`
* `Papers.arxiv_2307_05866.classicalSomosFour_sigma_witness`,
  `Papers.arxiv_2307_05866.classicalSomosFour_subsequence_two`,
  `Papers.arxiv_2307_05866.classicalSomosFour_subsequence_three`,
  `Papers.arxiv_2307_05866.not_somosFour_sigma_solution_unrepaired_B`,
  `Papers.arxiv_2307_05866.vanDerPoortenSwart_odd_literal_q_eq_succ`,
  `Papers.arxiv_2307_05866.classicalSomosFour_subsequence_mul_sq_ne_zero`,
  `Papers.arxiv_2307_05866.not_isSomosFour_classicalSomosFour_subsequence_two_pos_sign`,
  `Papers.arxiv_2307_05866.not_isSomosFour_classicalSomosFour_subsequence_three_pos_sign`

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 1, lines 104--116 (`\label{987}`, `(1.10)`/`\label{7766557654}`):
    `somosFour_sigma_solution`, `somosFour_sigma_solution_exists`.
  * Section 1, lines 168--173 (`(1.11)`/`\label{77766}`): `companionEDS_eq_weierstrassSigma_div`.
  * Section 5, lines 571--625 (`\label{77651}`, `\label{9909984322}`, van der Poorten--Swart):
    `galeRobinson_companionEDS*`, `vanDerPoortenSwart_even`, `vanDerPoortenSwart_odd`.
  * Section 5, lines 631--660 (`\label{7653096}`, `\label{7688896}`, `d = 2, 3`):
    `somosFour_subsequence*`, `companionEDS_subsequence_*`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05866

open PeriodPair

/-! ### Weierstrass sigma solution of Somos-4 and companion EDS (Section 1) -/

section AnalyticSigma

private lemma zpow_four_mul {c : ℂ} (hc : c ≠ 0) (a b d e : ℤ) :
    c ^ a * c ^ b * c ^ d * c ^ e = c ^ (a + b + d + e) := by
  rw [← zpow_add₀ hc, ← zpow_add₀ hc, ← zpow_add₀ hc]

private lemma exists_weierstrassPoint_eq_some (L : PeriodPair) {x y : ℂ}
    (heq : L.weierstrassCurve.toAffine.Equation x y) :
    ∃ z ∉ L.lattice, ℘[L] z = x ∧ ℘'[L] z = 2 * y := by
  have hns : L.weierstrassCurve.toAffine.Nonsingular x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  obtain ⟨z, hzpt⟩ := L.weierstrassPoint_surjective (.some x y hns)
  have hz_not : z ∉ L.lattice := by
    intro hmem
    rw [L.weierstrassPoint_of_mem hmem] at hzpt
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hzpt.symm
  rw [L.weierstrassPoint_of_notMem hz_not, WeierstrassCurve.Affine.Point.some.injEq] at hzpt
  exact ⟨z, hz_not, hzpt.1, by linear_combination 2 * hzpt.2⟩

private lemma curve_eq_kappa {α β H b : ℂ} (hα : α ≠ 0) (hb : b ^ 2 = α) :
    let x := (H ^ 2 - 4 * β) / (12 * α)
    (-b / 2) ^ 2 = x ^ 3 - (somosFourCurveG₂ α β H / 4) * x - somosFourCurveG₃ α β H / 4 := by
  dsimp only
  rw [somosFourCurveG₂_def, somosFourCurveG₃_def, ← hb]
  have hb_ne : b ≠ 0 := fun h0 ↦ hα (by rw [← hb, h0]; ring)
  field_simp [hb_ne]
  ring

private lemma curve_eq_z1 {α β H b r q : ℂ} (hα : α ≠ 0) (hb : b ^ 2 = α)
    (hH : H * r * q = r ^ 2 * q ^ 2 + α * q + α * r + β) :
    let x := (H ^ 2 - 4 * β) / (12 * α) - r
    let y := (H * r - α - 2 * r ^ 2 * q) / (2 * b)
    y ^ 2 = x ^ 3 - (somosFourCurveG₂ α β H / 4) * x - somosFourCurveG₃ α β H / 4 := by
  dsimp only
  have hb_ne : b ≠ 0 := fun h0 ↦ hα (by rw [← hb, h0]; ring)
  have hβ : β = H * r * q - r ^ 2 * q ^ 2 - α * q - α * r := by linear_combination -hH
  rw [somosFourCurveG₂_def, somosFourCurveG₃_def, hβ, ← hb]
  field_simp [hb_ne]
  ring

private lemma somosFourInvariant_mul_rq {α β : ℂ} {t : ℤ → ℂ} (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    let H := somosFourInvariant α β t 0
    let r := t 0 * t 2 / t 1 ^ 2
    let q := t 1 * t 3 / t 2 ^ 2
    H * r * q = r ^ 2 * q ^ 2 + α * q + α * r + β := by
  dsimp only
  rw [somosFourInvariant_zero]
  field_simp [ht_ne 0, ht_ne 1, ht_ne 2, ht_ne 3]

private lemma diff_z1_add_kappa {α β H b r q : ℂ} (hb : b ^ 2 = α) (hb_ne : b ≠ 0)
    (hr_ne : r ≠ 0) (hH : H * r * q = r ^ 2 * q ^ 2 + α * q + α * r + β) :
    let xκ := (H ^ 2 - 4 * β) / (12 * α)
    let x₁ := xκ - r
    (((H * r - α - 2 * r ^ 2 * q) / b - -b) / (x₁ - xκ)) ^ 2 / 4 - x₁ - xκ - xκ = -q := by
  dsimp only
  have hβ : β = H * r * q - r ^ 2 * q ^ 2 - α * q - α * r := by linear_combination -hH
  rw [hβ, ← hb]
  field_simp [hb_ne, hr_ne]
  ring

private lemma weierstrassSigma_riemann_ellipticNet (L : PeriodPair) {κ : ℂ}
    (hσ : L.weierstrassSigma κ ≠ 0) :
    IsEllipticNet
      (fun n : ℤ ↦ L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) := by
  intro p q r s
  let u : ℂ := ((2 * p + s : ℤ) : ℂ) * (κ / 2); let v : ℂ := ((2 * q + s : ℤ) : ℂ) * (κ / 2)
  let w : ℂ := ((2 * r + s : ℤ) : ℂ) * (κ / 2); let z : ℂ := (s : ℂ) * (κ / 2)
  have h12 : u + v = ((p + q + s : ℤ) : ℂ) * κ ∧ u - v = ((p - q : ℤ) : ℂ) * κ ∧
      w + z = ((r + s : ℤ) : ℂ) * κ ∧ w - z = (r : ℂ) * κ ∧
      u + w = ((p + r + s : ℤ) : ℂ) * κ ∧ u - w = ((p - r : ℤ) : ℂ) * κ ∧
      v + z = ((q + s : ℤ) : ℂ) * κ ∧ v - z = (q : ℂ) * κ ∧
      u + z = ((p + s : ℤ) : ℂ) * κ ∧ u - z = (p : ℂ) * κ ∧
      v + w = ((q + r + s : ℤ) : ℂ) * κ ∧ v - w = ((q - r : ℤ) : ℂ) * κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp [u, v, w, z]; push_cast; ring
  have hriem := L.weierstrassSigma_riemann_addition u v w z
  rw [h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2.1, h12.2.2.2.2.2.2.1,
    h12.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.2.1,
    h12.2.2.2.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.2.2.2] at hriem
  let E : ℤ := (p + q + s) ^ 2 + (p - q) ^ 2 + (r + s) ^ 2 + r ^ 2
  have hdiv := congr_arg (· / L.weierstrassSigma κ ^ E) hriem
  rw [zero_div] at hdiv
  have hterm (x₁ x₂ x₃ x₄ d₁ d₂ d₃ d₄ : ℂ) :
      (x₁ / d₁) * (x₂ / d₂) * (x₃ / d₃) * (x₄ / d₄) =
        (x₁ * x₂ * x₃ * x₄) / (d₁ * d₂ * d₃ * d₄) := by ring
  change (L.weierstrassSigma _ / _) * _ * _ * _ - _ + _ = 0
  rw [hterm, hterm, hterm, zpow_four_mul hσ, zpow_four_mul hσ, zpow_four_mul hσ,
    show (p + r + s) ^ 2 + (p - r) ^ 2 + (q + s) ^ 2 + q ^ 2 = E by dsimp [E]; ring,
    show (q + r + s) ^ 2 + (q - r) ^ 2 + (p + s) ^ 2 + p ^ 2 = E by dsimp [E]; ring]
  linear_combination hdiv

private lemma weierstrassSigma_riemann_galeRobinson (L : PeriodPair) {κ z₀ A B : ℂ}
    (hσ : L.weierstrassSigma κ ≠ 0) (hB : B ≠ 0) (N p q n : ℤ) :
    let V : ℤ → ℂ := fun k ↦ L.weierstrassSigma (k * κ) / L.weierstrassSigma κ ^ (k ^ 2 : ℤ)
    let s : ℤ → ℂ :=
      fun k ↦ A * B ^ k * L.weierstrassSigma (z₀ + k * κ) / L.weierstrassSigma κ ^ (k ^ 2 : ℤ)
    V (q - p) * V (N - p - q) * s n * s (n + N) =
      V q * V (N - q) * s (n + p) * s (n + N - p) -
        V p * V (N - p) * s (n + q) * s (n + N - q) := by
  dsimp only
  let a : ℂ := z₀ + ((2 * n + N : ℤ) : ℂ) * (κ / 2)
  let b : ℂ := ((N - 2 * p : ℤ) : ℂ) * (κ / 2)
  let c : ℂ := ((N - 2 * q : ℤ) : ℂ) * (κ / 2); let d : ℂ := (N : ℂ) * (κ / 2)
  have h12 : a + b = z₀ + ((n + N - p : ℤ) : ℂ) * κ ∧
      a - b = z₀ + ((n + p : ℤ) : ℂ) * κ ∧
      c + d = ((N - q : ℤ) : ℂ) * κ ∧ c - d = -((q : ℤ) * κ) ∧
      a + c = z₀ + ((n + N - q : ℤ) : ℂ) * κ ∧ a - c = z₀ + ((n + q : ℤ) : ℂ) * κ ∧
      b + d = ((N - p : ℤ) : ℂ) * κ ∧ b - d = -((p : ℤ) * κ) ∧
      a + d = z₀ + ((n + N : ℤ) : ℂ) * κ ∧ a - d = z₀ + (n : ℂ) * κ ∧
      b + c = ((N - p - q : ℤ) : ℂ) * κ ∧ b - c = ((q - p : ℤ) : ℂ) * κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp [a, b, c, d]; push_cast; ring
  have hriem := L.weierstrassSigma_riemann_addition a b c d
  rw [h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2.1, h12.2.2.2.2.2.2.1,
    h12.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.2.1,
    h12.2.2.2.2.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2.2.2.2,
    L.weierstrassSigma_neg, L.weierstrassSigma_neg] at hriem
  let E : ℤ := (q - p) ^ 2 + (N - p - q) ^ 2 + n ^ 2 + (n + N) ^ 2
  have hdiv := congr_arg (· * (A ^ 2 * B ^ (2 * n + N) / L.weierstrassSigma κ ^ E)) hriem
  rw [zero_mul] at hdiv
  have hterm (x₁ x₂ x₃ x₄ d₁ d₂ d₃ d₄ c₁ c₂ : ℂ) :
      (x₁ / d₁) * (x₂ / d₂) * (c₁ * x₃ / d₃) * (c₂ * x₄ / d₄) =
        (x₁ * x₂ * x₃ * x₄) * ((c₁ * c₂) / (d₁ * d₂ * d₃ * d₄)) := by ring
  have hBmul (u v : ℤ) (huv : u + v = 2 * n + N) :
      (A * B ^ u) * (A * B ^ v) = A ^ 2 * B ^ (2 * n + N) := by
    calc (A * B ^ u) * (A * B ^ v) = A ^ 2 * (B ^ u * B ^ v) := by ring
    _ = A ^ 2 * B ^ (2 * n + N) := by rw [← zpow_add₀ hB, huv]
  rw [hterm, hterm, hterm, zpow_four_mul hσ, zpow_four_mul hσ, zpow_four_mul hσ,
    show q ^ 2 + (N - q) ^ 2 + (n + p) ^ 2 + (n + N - p) ^ 2 = E by dsimp [E]; ring,
    show p ^ 2 + (N - p) ^ 2 + (n + q) ^ 2 + (n + N - q) ^ 2 = E by dsimp [E]; ring,
    hBmul n (n + N) (by ring), hBmul (n + p) (n + N - p) (by ring),
    hBmul (n + q) (n + N - q) (by ring)]
  linear_combination hdiv

/-- Analytic Weierstrass $\sigma$-function formula for the companion elliptic sequence
`Somos.companionEDS`: for `α β b H : ℂ` with `α ≠ 0`, `b ^ 2 = α`, and nonvanishing Weierstrass
curve discriminant `g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0`, there exist a period pair `L : PeriodPair` and
`κ ∉ L.lattice` with `L.g₂ = somosFourCurveG₂ α β H`, `L.g₃ = somosFourCurveG₃ α β H`,
`℘[L] κ = (H ^ 2 - 4 * β) / (12 * α)`, `℘'[L] κ = -b`, and
`companionEDS b β H n = L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2)` for all
`n : ℤ`. -/
theorem companionEDS_eq_weierstrassSigma_div {α β b H : ℂ} (hα : α ≠ 0) (hb : b ^ 2 = α)
    (hΔ : somosFourCurveG₂ α β H ^ 3 - 27 * somosFourCurveG₃ α β H ^ 2 ≠ 0) :
    ∃ (L : PeriodPair) (κ : ℂ),
      L.g₂ = somosFourCurveG₂ α β H ∧
      L.g₃ = somosFourCurveG₃ α β H ∧
      κ ∉ L.lattice ∧
      ℘[L] κ = (H ^ 2 - 4 * β) / (12 * α) ∧
      ℘'[L] κ = -b ∧
      ∀ n : ℤ, companionEDS b β H n =
        L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ) := by
  obtain ⟨L, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  let xκ : ℂ := (H ^ 2 - 4 * β) / (12 * α)
  let yκ : ℂ := -b / 2
  have heqκ : L.weierstrassCurve.toAffine.Equation xκ yκ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
      L.weierstrassCurve_a₄, L.weierstrassCurve_a₆, hg₂, hg₃, zero_mul, add_zero]
    linear_combination curve_eq_kappa (β := β) (H := H) hα hb
  obtain ⟨κ, hκ_not, hPκ, hdPκ_two⟩ := exists_weierstrassPoint_eq_some L heqκ
  have hdPκ : ℘'[L] κ = -b := by rw [hdPκ_two]; dsimp only [yκ]; ring
  have hb_ne : b ≠ 0 := fun h0 ↦ hα (by rw [← hb, h0]; ring)
  have h2κ_not : 2 * κ ∉ L.lattice :=
    mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hκ_not).mpr
      (by rw [hdPκ]; exact neg_ne_zero.mpr hb_ne)
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ_not
  have hnsκ : L.weierstrassCurve.toAffine.Nonsingular xκ yκ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp heqκ
  have hyκ_ne : yκ ≠ L.weierstrassCurve.toAffine.negY xκ yκ := by
    simp only [WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₃,
      zero_mul, sub_zero, yκ]
    intro h0; apply hb_ne; linear_combination -h0
  have h2κpt : L.weierstrassPoint (2 * κ) =
      .some _ _ (WeierstrassCurve.Affine.nonsingular_add hnsκ hnsκ fun hxy ↦ hyκ_ne hxy.right) := by
    rw [two_mul, L.weierstrassPoint_add]
    have hptκ : L.weierstrassPoint κ = .some xκ yκ hnsκ := by
      rw [L.weierstrassPoint_of_notMem hκ_not]; simp [hPκ, hdPκ, yκ]
    rw [hptκ, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyκ_ne]
  rw [L.weierstrassPoint_of_notMem h2κ_not, WeierstrassCurve.Affine.Point.some.injEq] at h2κpt
  let ℓ : ℂ := L.weierstrassCurve.toAffine.slope xκ xκ yκ yκ
  have hℓ : ℓ = -H / (2 * b) := by
    dsimp only [ℓ]; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyκ_ne]
    simp only [WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
      L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, hg₂, zero_mul, mul_zero, add_zero, sub_zero]
    rw [somosFourCurveG₂_def]; dsimp only [xκ, yκ]; rw [← hb]; field_simp [hb_ne]; ring
  have hP2κ : ℘[L] (2 * κ) = (H ^ 2 + 8 * β) / (12 * α) := by
    rw [h2κpt.1]
    simp only [WeierstrassCurve.Affine.addX, L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
      zero_mul, add_zero, sub_zero]
    change ℓ ^ 2 - xκ - xκ = _
    rw [hℓ]; dsimp only [xκ]; rw [← hb]; field_simp [hb_ne]; ring
  have hdP2κ : ℘'[L] (2 * κ) = somosFourI α β H / (b * α) := by
    have h2 : ℘'[L] (2 * κ) = 2 * L.weierstrassCurve.toAffine.addY xκ xκ yκ ℓ := by
      linear_combination 2 * h2κpt.2
    rw [h2, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
    simp only [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃, zero_mul, add_zero,
      sub_zero]
    change 2 * -(ℓ * (ℓ ^ 2 - xκ - xκ - xκ) + yκ) = _
    rw [hℓ, somosFourI_def]; dsimp only [xκ, yκ]; rw [← hb]; field_simp [hb_ne]; ring
  let V : ℤ → ℂ := fun n ↦ L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)
  have hσ2κ_eq : L.weierstrassSigma (2 * κ) = b * L.weierstrassSigma κ ^ 4 := by
    have hd := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ_not
    rw [hdPκ] at hd; field_simp [hσκ] at hd ⊢; linear_combination hd
  have hV1 : V 1 = 1 := by simp only [V, Int.cast_one, one_mul, one_pow, zpow_one, div_self hσκ]
  have hV2 : V 2 = b := by
    dsimp only [V]
    rw [show ((2 : ℤ) : ℂ) = 2 by rfl, show ((2 : ℤ) ^ 2 : ℤ) = 4 by norm_num, zpow_ofNat,
      hσ2κ_eq]
    field_simp [hσκ]
  have hV3 : V 3 = -β := by
    have hsub := L.weierstrassP_sub_eq_weierstrassSigma h2κ_not hκ_not
    have hdiff : ℘[L] (2 * κ) - ℘[L] κ = β / α := by
      rw [hP2κ, hPκ]; dsimp only [xκ]; field_simp [hα]; ring
    rw [hdiff, show 2 * κ + κ = ((3 : ℤ) : ℂ) * κ by push_cast; ring,
      show 2 * κ - κ = κ by ring, hσ2κ_eq, ← hb] at hsub
    dsimp only [V]; rw [show ((3 : ℤ) ^ 2 : ℤ) = 9 by norm_num, zpow_ofNat]
    field_simp [hσκ, hb_ne] at hsub ⊢; linear_combination hsub
  have hV4 : V 4 = -somosFourI α β H * b := by
    have hd2 := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul h2κ_not
    rw [hdP2κ, show 2 * (2 * κ) = ((4 : ℤ) : ℂ) * κ by push_cast; ring, hσ2κ_eq, ← hb] at hd2
    dsimp only [V]; rw [show ((4 : ℤ) ^ 2 : ℤ) = 16 by norm_num, zpow_ofNat, ← hb]
    field_simp [hσκ, hb_ne] at hd2 ⊢; linear_combination hd2
  have hWV : companionEDS b β H = V :=
    (isEllipticSequence_companionEDS b β H).ext
      (weierstrassSigma_riemann_ellipticNet L hσκ).isEllipticSequence
      (by rw [companionEDS_one]; exact one_mem (nonZeroDivisors ℂ))
      (by rw [companionEDS_two]; exact mem_nonZeroDivisors_of_ne_zero hb_ne)
      (by rw [companionEDS_one, hV1]) (by rw [companionEDS_two, hV2])
      (by rw [companionEDS_three, hV3]) (by rw [companionEDS_four, hb, hV4])
  exact ⟨L, κ, hg₂, hg₃, hκ_not, hPκ, hdPκ, fun n ↦ congr_fun hWV n⟩

/-- Weierstrass $\sigma$-function general solution of the Somos-4 equation: given `α β b : ℂ` with
`α ≠ 0`, `b ^ 2 = α`, and an everywhere nonzero Somos-4 sequence `t : ℤ → ℂ` with first integral
`H = somosFourInvariant α β t 0` and nonvanishing curve discriminant `g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0`,
there exist a period pair `L : PeriodPair` and `κ z₀ A B : ℂ` such that `κ, z₀, z₀ + κ ∉ L.lattice`,
`A = t 0 / σ(z₀)`, `B = t 1 * σ(z₀) * σ(κ) / (t 0 * σ(z₀ + κ))`,
`t n = A * B ^ n * σ(z₀ + n * κ) / σ(κ) ^ (n ^ 2)`, and
`companionEDS b β H n = σ(n * κ) / σ(κ) ^ (n ^ 2)` for all `n : ℤ`. -/
theorem somosFour_sigma_solution {α β b : ℂ} (hα : α ≠ 0) (hb : b ^ 2 = α) {t : ℤ → ℂ}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (hΔ : somosFourCurveG₂ α β (somosFourInvariant α β t 0) ^ 3 -
      27 * somosFourCurveG₃ α β (somosFourInvariant α β t 0) ^ 2 ≠ 0) :
    ∃ (L : PeriodPair) (κ z₀ A B : ℂ),
      L.g₂ = somosFourCurveG₂ α β (somosFourInvariant α β t 0) ∧
      L.g₃ = somosFourCurveG₃ α β (somosFourInvariant α β t 0) ∧
      κ ∉ L.lattice ∧
      z₀ ∉ L.lattice ∧
      z₀ + κ ∉ L.lattice ∧
      A = t 0 / L.weierstrassSigma z₀ ∧
      B = t 1 * L.weierstrassSigma z₀ * L.weierstrassSigma κ /
        (t 0 * L.weierstrassSigma (z₀ + κ)) ∧
      (∀ n : ℤ, t n = A * B ^ n * L.weierstrassSigma (z₀ + n * κ) /
        L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) ∧
      (∀ n : ℤ, companionEDS b β (somosFourInvariant α β t 0) n =
        L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) := by
  let H : ℂ := somosFourInvariant α β t 0
  obtain ⟨L, κ, hg₂, hg₃, hκ_not, hPκ, hdPκ, hW⟩ :=
    companionEDS_eq_weierstrassSigma_div hα hb hΔ
  let r : ℂ := t 0 * t 2 / t 1 ^ 2
  let q : ℂ := t 1 * t 3 / t 2 ^ 2
  have hr_ne : r ≠ 0 := div_ne_zero (mul_ne_zero (ht_ne 0) (ht_ne 2)) (pow_ne_zero 2 (ht_ne 1))
  let x₁ : ℂ := ℘[L] κ - r
  let y₁ : ℂ := (H * r - α - 2 * r ^ 2 * q) / (2 * b)
  have heq₁ : L.weierstrassCurve.toAffine.Equation x₁ y₁ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
      L.weierstrassCurve_a₄, L.weierstrassCurve_a₆, hg₂, hg₃, zero_mul, add_zero]
    dsimp only [x₁, y₁]; rw [hPκ]
    linear_combination curve_eq_z1 (β := β) (H := H) hα hb (somosFourInvariant_mul_rq ht_ne)
  obtain ⟨z₁, hz₁_not, hPz₁, hdPz₁_two⟩ := exists_weierstrassPoint_eq_some L heq₁
  have hdPz₁ : ℘'[L] z₁ = (H * r - α - 2 * r ^ 2 * q) / b := by
    rw [hdPz₁_two]; dsimp only [y₁]; ring
  have hPz₁_ne : ℘[L] z₁ ≠ ℘[L] κ := by
    rw [hPz₁]; dsimp only [x₁]; intro h; apply hr_ne; linear_combination -h
  let z₀ : ℂ := z₁ - κ
  have hz₀_add : z₀ + κ = z₁ := sub_add_cancel z₁ κ
  have hz₀_not : z₀ ∉ L.lattice := fun hmem ↦ hPz₁_ne (by
    calc ℘[L] z₁ = ℘[L] (κ + (⟨z₀, hmem⟩ : L.lattice)) := by congr 1; dsimp [z₀]; ring
    _ = ℘[L] κ := L.weierstrassP_add_coe κ ⟨z₀, hmem⟩)
  have hz₁_add_not : z₁ + κ ∉ L.lattice := fun hmem ↦ hPz₁_ne (by
    calc ℘[L] z₁ = ℘[L] (-κ + (⟨z₁ + κ, hmem⟩ : L.lattice)) := by congr 1; ring
    _ = ℘[L] κ := by rw [L.weierstrassP_add_coe, L.weierstrassP_neg])
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ_not
  have hσz₀ : L.weierstrassSigma z₀ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z₀).mp hz₀_not
  have hσz₁ : L.weierstrassSigma z₁ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z₁).mp hz₁_not
  let A : ℂ := t 0 / L.weierstrassSigma z₀
  let B : ℂ := t 1 * L.weierstrassSigma z₀ * L.weierstrassSigma κ /
    (t 0 * L.weierstrassSigma (z₀ + κ))
  have hB_ne : B ≠ 0 := by
    dsimp only [B]; rw [hz₀_add]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (ht_ne 1) hσz₀) hσκ)
      (mul_ne_zero (ht_ne 0) hσz₁)
  let s : ℤ → ℂ := fun n ↦ A * B ^ n * L.weierstrassSigma (z₀ + n * κ) /
    L.weierstrassSigma κ ^ (n ^ 2 : ℤ)
  have hs_rec : IsSomosFour α β s := by
    rw [isSomosFour_iff]
    intro n
    have hgr := weierstrassSigma_riemann_galeRobinson L (z₀ := z₀) (A := A) hσκ hB_ne 4 1 2 n
    dsimp only at hgr
    simp_rw [← hW] at hgr
    rw [show (2 : ℤ) - 1 = 1 by norm_num, show (4 : ℤ) - 1 - 2 = 1 by norm_num,
      show (4 : ℤ) - 2 = 2 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num,
      show n + 4 - 1 = n + 3 by ring, show n + 4 - 2 = n + 2 by ring,
      companionEDS_one, companionEDS_two, companionEDS_three] at hgr
    change 1 * 1 * s n * s (n + 4) =
      b * b * s (n + 1) * s (n + 3) - 1 * (-β) * s (n + 2) * s (n + 2) at hgr
    rw [← sq b, hb] at hgr
    linear_combination hgr
  have hs0 : t 0 = s 0 := by
    simp only [s, A, Int.cast_zero, zero_mul, add_zero, zpow_zero, mul_one,
      show ((0 : ℤ) ^ 2 : ℤ) = 0 by norm_num, zpow_zero, div_one, div_mul_cancel₀ _ hσz₀]
  have hs1 : t 1 = s 1 := by
    dsimp only [s, A, B]
    rw [Int.cast_one, one_mul, show ((1 : ℤ) ^ 2 : ℤ) = 1 by norm_num, zpow_one, zpow_one, hz₀_add]
    field_simp [ht_ne 0, hσz₀, hσz₁, hσκ]
  have hσ2 : L.weierstrassSigma (z₀ + ((2 : ℤ) : ℂ) * κ) =
      r * L.weierstrassSigma z₁ ^ 2 * L.weierstrassSigma κ ^ 2 / L.weierstrassSigma z₀ := by
    have hsub := L.weierstrassP_sub_eq_weierstrassSigma hz₁_not hκ_not
    rw [hPz₁, show x₁ - ℘[L] κ = -r by dsimp [x₁]; ring,
      show z₁ + κ = z₀ + ((2 : ℤ) : ℂ) * κ by dsimp [z₀]; push_cast; ring,
      show z₁ - κ = z₀ by rfl] at hsub
    dsimp only [r] at hsub ⊢
    field_simp [ht_ne 1, hσz₀, hσz₁, hσκ] at hsub ⊢
    linear_combination hsub
  have hs2 : t 2 = s 2 := by
    dsimp only [s]
    rw [show B ^ (2 : ℤ) = B ^ 2 by norm_num,
      show L.weierstrassSigma κ ^ ((2 : ℤ) ^ 2 : ℤ) = L.weierstrassSigma κ ^ 4 by norm_num, hσ2]
    dsimp only [A, B, r]
    rw [hz₀_add]
    field_simp [ht_ne 0, ht_ne 1, hσz₀, hσz₁, hσκ]
  have hs3 : t 3 = s 3 := by
    have hb_ne : b ≠ 0 := fun h0 ↦ hα (by rw [← hb, h0]; ring)
    have hadd := L.weierstrassP_add hz₁_not hκ_not hPz₁_ne
    rw [hPz₁, hdPz₁, hdPκ] at hadd
    have hdiff : ℘[L] (z₁ + κ) - ℘[L] κ = -q := by
      rw [hadd]; dsimp only [x₁]; rw [hPκ]
      exact diff_z1_add_kappa hb hb_ne hr_ne (somosFourInvariant_mul_rq (α := α) (β := β) ht_ne)
    have hσz₁κ : L.weierstrassSigma (z₁ + κ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp hz₁_add_not
    have hσ3 : L.weierstrassSigma (z₀ + ((3 : ℤ) : ℂ) * κ) =
        q * L.weierstrassSigma (z₁ + κ) ^ 2 * L.weierstrassSigma κ ^ 2 / L.weierstrassSigma z₁ := by
      have hsub := L.weierstrassP_sub_eq_weierstrassSigma hz₁_add_not hκ_not
      rw [hdiff, show z₁ + κ + κ = z₀ + ((3 : ℤ) : ℂ) * κ by dsimp [z₀]; push_cast; ring,
        show z₁ + κ - κ = z₁ by ring] at hsub
      dsimp only [q] at hsub ⊢
      field_simp [ht_ne 2, hσz₁, hσz₁κ, hσκ] at hsub ⊢
      linear_combination hsub
    dsimp only [s]
    rw [show B ^ (3 : ℤ) = B ^ 3 by norm_num,
      show L.weierstrassSigma κ ^ ((3 : ℤ) ^ 2 : ℤ) = L.weierstrassSigma κ ^ 9 by norm_num, hσ3,
      show z₁ + κ = z₀ + ((2 : ℤ) : ℂ) * κ by dsimp [z₀]; push_cast; ring, hσ2]
    dsimp only [A, B, r, q]
    rw [hz₀_add]
    field_simp [ht_ne 0, ht_ne 1, ht_ne 2, hσz₀, hσz₁, hσκ]
  have hts : t = s := isSomosFour_eq_of_four ht hs_rec ht_ne hs0 hs1 hs2 hs3
  exact ⟨L, κ, z₀, A, B, hg₂, hg₃, hκ_not, hz₀_not, hz₀_add.symm ▸ hz₁_not, rfl, rfl,
    fun n ↦ congr_fun hts n, hW⟩

/-- Existence version of `Somos.somosFour_sigma_solution` choosing a square root `b` of `α` over
`ℂ` internally. -/
theorem somosFour_sigma_solution_exists {α β : ℂ} (hα : α ≠ 0) {t : ℤ → ℂ}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (hΔ : somosFourCurveG₂ α β (somosFourInvariant α β t 0) ^ 3 -
      27 * somosFourCurveG₃ α β (somosFourInvariant α β t 0) ^ 2 ≠ 0) :
    ∃ (b : ℂ) (L : PeriodPair) (κ z₀ A B : ℂ),
      b ^ 2 = α ∧
      L.g₂ = somosFourCurveG₂ α β (somosFourInvariant α β t 0) ∧
      L.g₃ = somosFourCurveG₃ α β (somosFourInvariant α β t 0) ∧
      κ ∉ L.lattice ∧
      z₀ ∉ L.lattice ∧
      z₀ + κ ∉ L.lattice ∧
      A = t 0 / L.weierstrassSigma z₀ ∧
      B = t 1 * L.weierstrassSigma z₀ * L.weierstrassSigma κ /
        (t 0 * L.weierstrassSigma (z₀ + κ)) ∧
      (∀ n : ℤ, t n = A * B ^ n * L.weierstrassSigma (z₀ + n * κ) /
        L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) ∧
      (∀ n : ℤ, companionEDS b β (somosFourInvariant α β t 0) n =
        L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C α : Polynomial ℂ).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C α : Polynomial ℂ) hdeg
  have hb' : b ^ 2 = α := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hb)
  obtain ⟨L, κ, z₀, A, B, rest⟩ := somosFour_sigma_solution hα hb' ht ht_ne hΔ
  exact ⟨b, L, κ, z₀, A, B, hb', rest⟩

end AnalyticSigma

/-! ### Three-term Gale--Robinson relations (Section 5, Theorem `\label{77651}`) -/

section GaleRobinson

/-- Three-term Gale--Robinson relation for Somos-4 sequences over `ℂ`: assuming `α ≠ 0`,
`b ^ 2 = α`, global nonvanishing `∀ k, t k ≠ 0`, and nonvanishing curve discriminant
`g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0`, with `W := companionEDS b β (somosFourInvariant α β t 0)`, we have
`W (q - p) * W (N - p - q) * t n * t (n + N) =`
`W q * W (N - q) * t (n + p) * t (n + N - p) - W p * W (N - p) * t (n + q) * t (n + N - q)`
for all `N p q n : ℤ`. -/
theorem galeRobinson_companionEDS_complex {α β b : ℂ} (hα : α ≠ 0) (hb : b ^ 2 = α)
    {t : ℤ → ℂ} (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (hΔ : somosFourCurveG₂ α β (somosFourInvariant α β t 0) ^ 3 -
      27 * somosFourCurveG₃ α β (somosFourInvariant α β t 0) ^ 2 ≠ 0)
    (N p q n : ℤ) :
    let W := companionEDS b β (somosFourInvariant α β t 0)
    W (q - p) * W (N - p - q) * t n * t (n + N) =
      W q * W (N - q) * t (n + p) * t (n + N - p) -
        W p * W (N - p) * t (n + q) * t (n + N - q) := by
  obtain ⟨L, κ, z₀, A, B, -, -, hκ_not, -, hz₀κ_not, -, hB_eq, ht_eq, hW_eq⟩ :=
    somosFour_sigma_solution hα hb ht ht_ne hΔ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ_not
  have hσz₀κ : L.weierstrassSigma (z₀ + κ) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (z₀ + κ)).mp hz₀κ_not
  have hB_ne : B ≠ 0 := by
    rw [hB_eq]
    have hσz₀ : L.weierstrassSigma z₀ ≠ 0 := by
      intro h0
      have ht0 := ht_eq 0
      rw [Int.cast_zero, zero_mul, add_zero, h0] at ht0
      simp only [zpow_zero, mul_zero, zero_div] at ht0
      exact ht_ne 0 ht0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (ht_ne 1) hσz₀) hσκ)
      (mul_ne_zero (ht_ne 0) hσz₀κ)
  dsimp only
  simp_rw [hW_eq, ht_eq]
  exact weierstrassSigma_riemann_galeRobinson L hσκ hB_ne N p q n

private noncomputable def bInitMonomial : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5

private lemma bInitMonomial_ne_zero : bInitMonomial ≠ 0 := by
  intro h0
  have hev := congr_arg (MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ ↦ 1)) h0
  simp [bInitMonomial] at hev

private def bFin6Vec {R : Type*} (b β t₀ t₁ t₂ t₃ : R) : Fin 6 → R
  | 0 => b | 1 => β | 2 => t₀ | 3 => t₁ | 4 => t₂ | 5 => t₃

private noncomputable def bLaurentMap {R : Type*} [CommRing R] (b β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) :
    Localization.Away bInitMonomial →+* R :=
  IsLocalization.Away.lift bInitMonomial
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) (bFin6Vec b β t₀ t₁ t₂ t₃))
    (by
      simp only [bInitMonomial, map_mul, MvPolynomial.eval₂Hom_X', bFin6Vec]
      exact ((h0.mul h1).mul h2).mul h3)

@[simp]
private lemma bLaurentMap_X {R : Type*} [CommRing R] (b β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) (i : Fin 6) :
    bLaurentMap b β h0 h1 h2 h3
        (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
          (MvPolynomial.X i)) =
      bFin6Vec b β t₀ t₁ t₂ t₃ i := by
  simp [bLaurentMap]

private noncomputable def somosParamToBPoly : SomosFourParam → MvPolynomial (Fin 6) ℤ
  | .alpha => MvPolynomial.X 0 ^ 2
  | .beta => MvPolynomial.X 1
  | .t0 => MvPolynomial.X 2
  | .t1 => MvPolynomial.X 3
  | .t2 => MvPolynomial.X 4
  | .t3 => MvPolynomial.X 5

private noncomputable def polyToBPoly : SomosFourPolyRing →+* MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin 6) ℤ)) somosParamToBPoly

private lemma polyToBPoly_initMonomial : polyToBPoly somosFourInitMonomial = bInitMonomial := by
  rw [somosFourInitMonomial_def, bInitMonomial]
  simp [polyToBPoly, somosParamToBPoly]

private lemma polyToBPoly_injective : Function.Injective polyToBPoly := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply somosFourPoly_eq_zero_of_eval_on_box (Set.Ioo_infinite (by norm_num : (1 : ℝ) < 4))
  intro w hw
  let v : Fin 6 → ℝ :=
    bFin6Vec (Real.sqrt (w .alpha)) (w .beta) (w .t0) (w .t1) (w .t2) (w .t3)
  have hv_sq : Real.sqrt (w .alpha) ^ 2 = w .alpha := Real.sq_sqrt (by linarith [(hw .alpha).1])
  have hev : MvPolynomial.aeval w P = MvPolynomial.aeval v (polyToBPoly P) := by
    let f : SomosFourPolyRing →ₐ[ℤ] ℝ := MvPolynomial.aeval w
    let g : SomosFourPolyRing →ₐ[ℤ] ℝ :=
      { (MvPolynomial.aeval v).toRingHom.comp polyToBPoly with
        commutes' := fun z ↦ by simp [polyToBPoly] }
    change f P = g P
    refine DFunLike.congr_fun ?_ P
    apply MvPolynomial.algHom_ext
    intro p
    cases p <;> simp [f, g, polyToBPoly, somosParamToBPoly, v, bFin6Vec, hv_sq]
  rw [hev, hP, map_zero]

private noncomputable def laurentToBLaurent :
    SomosFourLaurentRing →+* Localization.Away bInitMonomial :=
  IsLocalization.Away.lift somosFourInitMonomial
    (g := (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)).comp
      polyToBPoly)
    (by
      rw [RingHom.comp_apply, polyToBPoly_initMonomial]
      exact IsLocalization.Away.algebraMap_isUnit bInitMonomial)

private lemma laurentToBLaurent_injective : Function.Injective laurentToBLaurent := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj somosFourInitMonomial l
  have hl' := congr_arg laurentToBLaurent ha
  rw [map_mul, hl, zero_mul, laurentToBLaurent, IsLocalization.Away.lift_eq,
    RingHom.comp_apply] at hl'
  have hinj :
      Function.Injective
        (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)) :=
    IsLocalization.injective (Localization.Away bInitMonomial)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero bInitMonomial_ne_zero))
  have ha0 : a = 0 := polyToBPoly_injective (hinj (hl'.symm.trans (map_zero _).symm))
  rw [ha0, map_zero] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit somosFourInitMonomial).pow k).mul_left_eq_zero.mp
    ha

private lemma bLaurentMap_comp_laurentToBLaurent {R : Type*} [CommRing R] (b β : R)
    {t₀ t₁ t₂ t₃ : R} (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) :
    (bLaurentMap b β h0 h1 h2 h3).comp laurentToBLaurent =
      somosFourLaurentEval (b ^ 2) β h0 h1 h2 h3 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers somosFourInitMonomial)
  apply MvPolynomial.ringHom_ext
  · intro z; simp
  · intro p
    change bLaurentMap b β h0 h1 h2 h3
        (laurentToBLaurent (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p))) =
      somosFourLaurentEval (b ^ 2) β h0 h1 h2 h3
        (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p))
    rw [laurentToBLaurent, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    cases p <;> simp [polyToBPoly, somosParamToBPoly, bFin6Vec]

private lemma map_ringInverse_of_isUnit {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {x : A} (hx : IsUnit x) : f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  change ((Units.map (f : A →* B) u⁻¹ : Bˣ) : B) =
    Ring.inverse ((Units.map (f : A →* B) u : Bˣ) : B)
  rw [map_inv, Ring.inverse_unit]

private lemma map_companionEDS {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (b β H : A) (m : ℤ) :
    f (companionEDS b β H m) = companionEDS (f b) (f β) (f H) m := by
  rw [companionEDS_def, companionEDS_def, map_normEDS, map_neg, map_neg, somosFourI_def,
    somosFourI_def, map_add, map_pow, map_pow, map_mul]

private lemma bInit_isUnits :
    let toL := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
    IsUnit (toL (MvPolynomial.X 2)) ∧ IsUnit (toL (MvPolynomial.X 3)) ∧
      IsUnit (toL (MvPolynomial.X 4)) ∧ IsUnit (toL (MvPolynomial.X 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine IsLocalization.Away.isUnit_of_dvd bInitMonomial ?_
  · exact ⟨MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5, by simp [bInitMonomial]; ring⟩
  · exact ⟨MvPolynomial.X 2 * MvPolynomial.X 4 * MvPolynomial.X 5, by simp [bInitMonomial]; ring⟩
  · exact ⟨MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5, by simp [bInitMonomial]; ring⟩
  · exact ⟨MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4, by simp [bInitMonomial]; ring⟩

private lemma laurent_init_isUnits :
    let toL := algebraMap SomosFourPolyRing SomosFourLaurentRing
    IsUnit (toL (MvPolynomial.X .t0)) ∧ IsUnit (toL (MvPolynomial.X .t1)) ∧
      IsUnit (toL (MvPolynomial.X .t2)) ∧ IsUnit (toL (MvPolynomial.X .t3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine IsLocalization.Away.isUnit_of_dvd somosFourInitMonomial ?_
  · exact ⟨MvPolynomial.X .t1 * MvPolynomial.X .t2 * MvPolynomial.X .t3, by
      simp [somosFourInitMonomial_def]; ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t2 * MvPolynomial.X .t3, by
      simp [somosFourInitMonomial_def]; ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t3, by
      simp [somosFourInitMonomial_def]; ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t2, by
      simp [somosFourInitMonomial_def]; ring⟩

private noncomputable def bLaurentH : Localization.Away bInitMonomial :=
  let b := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 0)
  let β := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 1)
  let t₀ := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 2)
  let t₁ := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 3)
  let t₂ := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 4)
  let t₃ := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 5)
  t₀ * t₃ * Ring.inverse (t₁ * t₂) + b ^ 2 * t₁ ^ 2 * Ring.inverse (t₀ * t₂) +
    b ^ 2 * t₂ ^ 2 * Ring.inverse (t₁ * t₃) + β * t₁ * t₂ * Ring.inverse (t₀ * t₃)

private lemma bLaurentMap_bLaurentH {R : Type*} [CommRing R] (b β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) :
    bLaurentMap b β h0 h1 h2 h3 bLaurentH =
      t₀ * t₃ * Ring.inverse (t₁ * t₂) + b ^ 2 * t₁ ^ 2 * Ring.inverse (t₀ * t₂) +
        b ^ 2 * t₂ ^ 2 * Ring.inverse (t₁ * t₃) + β * t₁ * t₂ * Ring.inverse (t₀ * t₃) := by
  let f := bLaurentMap b β h0 h1 h2 h3
  obtain ⟨u0, u1, u2, u3⟩ := bInit_isUnits
  change f bLaurentH = _
  dsimp only [bLaurentH]
  simp only [map_add, map_mul, map_pow]
  rw [map_ringInverse_of_isUnit f (u1.mul u2), map_ringInverse_of_isUnit f (u0.mul u2),
    map_ringInverse_of_isUnit f (u1.mul u3), map_ringInverse_of_isUnit f (u0.mul u3)]
  simp only [map_mul, bLaurentMap_X, bFin6Vec, f]

private lemma bLaurentMap_companionEDS {R : Type*} [CommRing R] (b β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) (m : ℤ) :
    let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 0)
    let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 1)
    let H := t₀ * t₃ * Ring.inverse (t₁ * t₂) + b ^ 2 * t₁ ^ 2 * Ring.inverse (t₀ * t₂) +
      b ^ 2 * t₂ ^ 2 * Ring.inverse (t₁ * t₃) + β * t₁ * t₂ * Ring.inverse (t₀ * t₃)
    bLaurentMap b β h0 h1 h2 h3 (companionEDS bB βB bLaurentH m) = companionEDS b β H m := by
  dsimp only
  rw [map_companionEDS, bLaurentMap_X, bLaurentMap_X, bLaurentMap_bLaurentH, bFin6Vec, bFin6Vec]

private noncomputable def realHBox (v : Fin 6 → ℝ) : ℝ :=
  v 2 * v 5 / (v 3 * v 4) + v 0 ^ 2 * v 3 ^ 2 / (v 2 * v 4) +
    v 0 ^ 2 * v 4 ^ 2 / (v 3 * v 5) + v 1 * v 3 * v 4 / (v 2 * v 5)

private noncomputable def curveDisc3 (p : ℝ × ℝ × ℝ) : ℝ :=
  somosFourCurveG₂ (p.1 ^ 2) p.2.1 p.2.2 ^ 3 -
    27 * somosFourCurveG₃ (p.1 ^ 2) p.2.1 p.2.2 ^ 2

private noncomputable def realDiscBox (v : Fin 6 → ℝ) : ℝ :=
  curveDisc3 (v 0, v 1, realHBox v)

private lemma continuousAt_realHBox (v₁ : Fin 6 → ℝ) (hv : ∀ i, v₁ i = 1) :
    ContinuousAt realHBox v₁ := by
  let c (i : Fin 6) : ContinuousAt (fun v : Fin 6 → ℝ ↦ v i) v₁ :=
    (continuous_apply i).continuousAt
  change ContinuousAt (fun v : Fin 6 → ℝ ↦
    v 2 * v 5 / (v 3 * v 4) + v 0 ^ 2 * v 3 ^ 2 / (v 2 * v 4) +
      v 0 ^ 2 * v 4 ^ 2 / (v 3 * v 5) + v 1 * v 3 * v 4 / (v 2 * v 5)) v₁
  exact (((((c 2).mul (c 5)).div ((c 3).mul (c 4)) (by simp [hv])).add
    ((((c 0).pow 2).mul ((c 3).pow 2)).div ((c 2).mul (c 4)) (by simp [hv]))).add
    ((((c 0).pow 2).mul ((c 4).pow 2)).div ((c 3).mul (c 5)) (by simp [hv]))).add
    ((((c 1).mul (c 3)).mul (c 4)).div ((c 2).mul (c 5)) (by simp [hv]))

private lemma continuousAt_curveDisc3 : ContinuousAt curveDisc3 (1, 1, 4) := by
  have hg2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ somosFourCurveG₂ (p.1 ^ 2) p.2.1 p.2.2)
      (1, 1, 4) := by simp only [somosFourCurveG₂_def]; fun_prop (disch := norm_num)
  have hg3 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ somosFourCurveG₃ (p.1 ^ 2) p.2.1 p.2.2)
      (1, 1, 4) := by simp only [somosFourCurveG₃_def]; fun_prop (disch := norm_num)
  change ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
    somosFourCurveG₂ (p.1 ^ 2) p.2.1 p.2.2 ^ 3 -
      27 * somosFourCurveG₃ (p.1 ^ 2) p.2.1 p.2.2 ^ 2) (1, 1, 4)
  exact (hg2.pow 3).sub ((continuousAt_const (y := 27)).mul (hg3.pow 2))

private lemma exists_real_box_disc_ne_zero :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ v : Fin 6 → ℝ, (∀ i, v i ∈ Set.Ioo (1 - δ) (1 + δ)) → realDiscBox v ≠ 0 := by
  let v₁ : Fin 6 → ℝ := fun _ ↦ 1
  have hfH : ContinuousAt realHBox v₁ := continuousAt_realHBox v₁ (fun _ ↦ rfl)
  have hvec : ContinuousAt (fun v : Fin 6 → ℝ ↦ (v 0, v 1, realHBox v)) v₁ :=
    (continuous_apply 0).continuousAt.prodMk ((continuous_apply 1).continuousAt.prodMk hfH)
  have hcont : ContinuousAt realDiscBox v₁ :=
    continuousAt_curveDisc3.comp_of_eq hvec (by simp [v₁, realHBox]; norm_num)
  have hv₁_ne : realDiscBox v₁ ≠ 0 := by
    have hH1 : realHBox v₁ = 4 := by simp [realHBox, v₁]; norm_num
    dsimp only [realDiscBox, curveDisc3]
    rw [hH1]
    simp only [v₁, one_pow, somosFourCurveG₂_def, somosFourCurveG₃_def]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hv₁_ne)
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, fun v hv ↦ hball ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have hi := hv i; have hle : min ε (1 / 2) ≤ ε := min_le_left _ _
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private lemma galeRobinson_bLaurent (N p q n : ℤ) :
    let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 0)
    let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 1)
    let tB : ℤ → Localization.Away bInitMonomial := fun k ↦ laurentToBLaurent (somosFourLaurent k)
    let WB : ℤ → Localization.Away bInitMonomial := companionEDS bB βB bLaurentH
    WB (q - p) * WB (N - p - q) * tB n * tB (n + N) =
      WB q * WB (N - q) * tB (n + p) * tB (n + N - p) -
        WB p * WB (N - p) * tB (n + q) * tB (n + N - q) := by
  dsimp only
  let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 0)
  let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 1)
  let tB : ℤ → Localization.Away bInitMonomial := fun k ↦ laurentToBLaurent (somosFourLaurent k)
  let WB : ℤ → Localization.Away bInitMonomial := companionEDS bB βB bLaurentH
  let expr : Localization.Away bInitMonomial :=
    WB (q - p) * WB (N - p - q) * tB n * tB (n + N) -
      (WB q * WB (N - q) * tB (n + p) * tB (n + N - p) -
        WB p * WB (N - p) * tB (n + q) * tB (n + N - q))
  suffices h0 : expr = 0 from sub_eq_zero.mp h0
  obtain ⟨k, P, hP⟩ := IsLocalization.Away.surj bInitMonomial expr
  obtain ⟨δ, hδ_pos, hδ_half, hbox⟩ := exists_real_box_disc_ne_zero
  have hP_zero : P = 0 := by
    apply mvPolynomial_eq_zero_of_eval_on_box
      (Set.Ioo_infinite (by linarith : 1 - δ < 1 + δ))
    intro v hv
    have hv_pos : ∀ i : Fin 6, 0 < v i := fun i ↦ by linarith [(hv i).1, hδ_half]
    let evR := bLaurentMap (v 0) (v 1) (hv_pos 2).ne'.isUnit (hv_pos 3).ne'.isUnit
      (hv_pos 4).ne'.isUnit (hv_pos 5).ne'.isUnit
    let tR : ℤ → ℝ := somosFourRealPos (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    have htR_eq : ∀ m : ℤ, evR (tB m) = tR m := fun m ↦ by
      change (evR.comp laurentToBLaurent) (somosFourLaurent m) = tR m
      rw [bLaurentMap_comp_laurentToBLaurent]
      exact somosFourUniversal_eval_realPos (hv_pos 0) (hv_pos 1) (hv_pos 2) (hv_pos 3) (hv_pos 4)
        (hv_pos 5) m
    have hHR :
        v 2 * v 5 * Ring.inverse (v 3 * v 4) + v 0 ^ 2 * v 3 ^ 2 * Ring.inverse (v 2 * v 4) +
            v 0 ^ 2 * v 4 ^ 2 * Ring.inverse (v 3 * v 5) +
            v 1 * v 3 * v 4 * Ring.inverse (v 2 * v 5) =
          somosFourInvariant (v 0 ^ 2) (v 1) tR 0 := by
      rw [somosFourInvariant_zero]
      simp only [tR, somosFourRealPos_zero, somosFourRealPos_one, somosFourRealPos_two,
        somosFourRealPos_three, Ring.inverse_eq_inv', div_eq_mul_inv]
    have hWR_eq : ∀ m : ℤ, evR (WB m) =
        companionEDS (v 0) (v 1) (somosFourInvariant (v 0 ^ 2) (v 1) tR 0) m := fun m ↦ by
      change evR (companionEDS bB βB bLaurentH m) = _
      rw [bLaurentMap_companionEDS, hHR]
    let tC : ℤ → ℂ := fun m ↦ (tR m : ℂ)
    have htC_rec : IsSomosFour ((v 0 : ℂ) ^ 2) (v 1 : ℂ) tC := by
      rw [isSomosFour_iff]; intro m
      simpa [tC] using congr_arg Complex.ofRealHom ((isSomosFour_iff _ _ _).mp
        (somosFourRealPos_isSomosFour (hv_pos 0) (hv_pos 1) (hv_pos 2) (hv_pos 3) (hv_pos 4)
          (hv_pos 5)) m)
    have htC_ne : ∀ m : ℤ, tC m ≠ 0 := fun m ↦
      Complex.ofReal_ne_zero.mpr (somosFourRealPos_pos (hv_pos 0) (hv_pos 1) (hv_pos 2)
        (hv_pos 3) (hv_pos 4) (hv_pos 5) m).ne'
    have hHC : somosFourInvariant ((v 0 : ℂ) ^ 2) (v 1 : ℂ) tC 0 =
        ((somosFourInvariant (v 0 ^ 2) (v 1) tR 0 : ℝ) : ℂ) := by
      simp [tC, somosFourInvariant_zero]
    have hΔC : somosFourCurveG₂ ((v 0 : ℂ) ^ 2) (v 1 : ℂ)
          (somosFourInvariant ((v 0 : ℂ) ^ 2) (v 1 : ℂ) tC 0) ^ 3 -
        27 * somosFourCurveG₃ ((v 0 : ℂ) ^ 2) (v 1 : ℂ)
          (somosFourInvariant ((v 0 : ℂ) ^ 2) (v 1 : ℂ) tC 0) ^ 2 ≠ 0 := by
      have hHR' : somosFourInvariant (v 0 ^ 2) (v 1) tR 0 = realHBox v := by
        simp [tR, realHBox, somosFourInvariant_zero]
      rw [hHC]
      have hcast : somosFourCurveG₂ ((v 0 : ℂ) ^ 2) (v 1 : ℂ)
            ((somosFourInvariant (v 0 ^ 2) (v 1) tR 0 : ℝ) : ℂ) ^ 3 -
          27 * somosFourCurveG₃ ((v 0 : ℂ) ^ 2) (v 1 : ℂ)
            ((somosFourInvariant (v 0 ^ 2) (v 1) tR 0 : ℝ) : ℂ) ^ 2 =
          ((realDiscBox v : ℝ) : ℂ) := by
        dsimp only [realDiscBox, curveDisc3]
        rw [← hHR', somosFourCurveG₂_def, somosFourCurveG₃_def, somosFourCurveG₂_def,
          somosFourCurveG₃_def]
        push_cast; ring
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr (hbox v hv)
    have hgrC := galeRobinson_companionEDS_complex
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hv_pos 0).ne')) rfl htC_rec htC_ne hΔC N p q n
    have hWC_eq : ∀ m : ℤ,
        companionEDS (v 0 : ℂ) (v 1 : ℂ) (somosFourInvariant ((v 0 : ℂ) ^ 2) (v 1 : ℂ) tC 0) m =
        ((companionEDS (v 0) (v 1) (somosFourInvariant (v 0 ^ 2) (v 1) tR 0) m : ℝ) : ℂ) :=
      fun m ↦ by
        rw [hHC]; exact (map_companionEDS Complex.ofRealHom (v 0) (v 1) _ m).symm
    dsimp only at hgrC; simp_rw [hWC_eq] at hgrC
    have hexprR : evR expr = 0 := Complex.ofReal_injective (by
      dsimp only [expr]; simp only [map_sub, map_mul, htR_eq, hWR_eq]
      push_cast; exact sub_eq_zero.mpr hgrC)
    have hmul := congr_arg evR hP
    rw [map_mul, hexprR, zero_mul] at hmul
    have hevP : MvPolynomial.aeval v P =
        evR (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) P) := by
      change (MvPolynomial.aeval v).toRingHom P =
        (evR.comp (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial))) P
      refine DFunLike.congr_fun ?_ P
      apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro i; fin_cases i <;> simp [evR, bFin6Vec]
    rw [hevP, ← hmul]
  rw [hP_zero, map_zero] at hP
  exact ((IsLocalization.Away.algebraMap_isUnit bInitMonomial).pow k).mul_left_eq_zero.mp hP

/-- Three-term Gale--Robinson identity for `Somos.companionEDS` over any field `K`: for any
`b β : K` and everywhere nonzero `t : ℤ → K` satisfying `IsSomosFour (b ^ 2) β t`, with
`W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)`, we have
`W (q - p) * W (N - p - q) * t n * t (n + N) =`
`W q * W (N - q) * t (n + p) * t (n + N - p) - W p * W (N - p) * t (n + q) * t (n + N - q)`
for all `N p q n : ℤ`. -/
theorem galeRobinson_companionEDS {K : Type*} [Field K] {b β : K} {t : ℤ → K}
    (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (N p q n : ℤ) :
    let W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)
    W (q - p) * W (N - p - q) * t n * t (n + N) =
      W q * W (N - q) * t (n + p) * t (n + N - p) -
        W p * W (N - p) * t (n + q) * t (n + N - q) := by
  let ev := bLaurentMap b β (ht_ne 0).isUnit (ht_ne 1).isUnit (ht_ne 2).isUnit (ht_ne 3).isUnit
  have ht_eq : ∀ m : ℤ, ev (laurentToBLaurent (somosFourLaurent m)) = t m := fun m ↦ by
    change (ev.comp laurentToBLaurent) (somosFourLaurent m) = t m
    rw [bLaurentMap_comp_laurentToBLaurent]
    exact (somosFourUniversal_eval_eq_of_domain ht ht_ne (ht_ne 0).isUnit (ht_ne 1).isUnit
      (ht_ne 2).isUnit (ht_ne 3).isUnit m).symm
  have hHK :
      t 0 * t 3 * Ring.inverse (t 1 * t 2) + b ^ 2 * t 1 ^ 2 * Ring.inverse (t 0 * t 2) +
          b ^ 2 * t 2 ^ 2 * Ring.inverse (t 1 * t 3) +
          β * t 1 * t 2 * Ring.inverse (t 0 * t 3) =
        somosFourInvariant (b ^ 2) β t 0 := by
    rw [somosFourInvariant_zero]
    simp only [Ring.inverse_eq_inv', div_eq_mul_inv]
  have hgr := congr_arg ev (galeRobinson_bLaurent N p q n)
  dsimp only at hgr ⊢
  simp only [map_sub, map_mul, ht_eq, bLaurentMap_companionEDS, hHK, ev] at hgr
  exact hgr

/-- Universal three-term Gale--Robinson identity over any commutative ring `R`: specializing
`Somos.somosFourLaurent` to parameters `(b ^ 2, β)` and unit initial values `(t₀, t₁, t₂, t₃)`
via `Somos.somosFourLaurentEval`, with `W := companionEDS b β H`, satisfies
`W (q - p) * W (N - p - q) * t n * t (n + N) =`
`W q * W (N - q) * t (n + p) * t (n + N - p) - W p * W (N - p) * t (n + q) * t (n + N - q)`
for all `N p q n : ℤ`. -/
theorem galeRobinson_companionEDS_eval_unit {R : Type*} [CommRing R] (b β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) (N p q n : ℤ) :
    let t : ℤ → R := fun k ↦ somosFourLaurentEval (b ^ 2) β h0 h1 h2 h3 (somosFourLaurent k)
    let H : R := t₀ * t₃ * Ring.inverse (t₁ * t₂) + b ^ 2 * t₁ ^ 2 * Ring.inverse (t₀ * t₂) +
      b ^ 2 * t₂ ^ 2 * Ring.inverse (t₁ * t₃) + β * t₁ * t₂ * Ring.inverse (t₀ * t₃)
    let W : ℤ → R := companionEDS b β H
    W (q - p) * W (N - p - q) * t n * t (n + N) =
      W q * W (N - q) * t (n + p) * t (n + N - p) -
        W p * W (N - p) * t (n + q) * t (n + N - q) := by
  let ev := bLaurentMap b β h0 h1 h2 h3
  have ht_eq : ∀ m : ℤ, ev (laurentToBLaurent (somosFourLaurent m)) =
      somosFourLaurentEval (b ^ 2) β h0 h1 h2 h3 (somosFourLaurent m) := fun m ↦ by
    change (ev.comp laurentToBLaurent) (somosFourLaurent m) = _
    rw [bLaurentMap_comp_laurentToBLaurent]
  have hgr := congr_arg ev (galeRobinson_bLaurent N p q n)
  dsimp only at hgr ⊢
  simp only [map_sub, map_mul, ht_eq, bLaurentMap_companionEDS, ev] at hgr
  exact hgr

/-- Integral-domain three-term Gale--Robinson identity: for any everywhere nonzero Somos-4 sequence
`t : ℤ → R` over an integral domain `R` with parameters `(b ^ 2, β)` whose initial four terms
`t 0, t 1, t 2, t 3` are units, `W := companionEDS b β H` satisfies
`W (q - p) * W (N - p - q) * t n * t (n + N) =`
`W q * W (N - q) * t (n + p) * t (n + N - p) - W p * W (N - p) * t (n + q) * t (n + N - q)`
for all `N p q n : ℤ`. -/
theorem galeRobinson_companionEDS_of_domain {R : Type*} [CommRing R] [IsDomain R] {b β : R}
    {t : ℤ → R} (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (h0 : IsUnit (t 0)) (h1 : IsUnit (t 1)) (h2 : IsUnit (t 2)) (h3 : IsUnit (t 3))
    (N p q n : ℤ) :
    let H : R := t 0 * t 3 * Ring.inverse (t 1 * t 2) +
      b ^ 2 * t 1 ^ 2 * Ring.inverse (t 0 * t 2) +
      b ^ 2 * t 2 ^ 2 * Ring.inverse (t 1 * t 3) +
      β * t 1 * t 2 * Ring.inverse (t 0 * t 3)
    let W : ℤ → R := companionEDS b β H
    W (q - p) * W (N - p - q) * t n * t (n + N) =
      W q * W (N - q) * t (n + p) * t (n + N - p) -
        W p * W (N - p) * t (n + q) * t (n + N - q) := by
  have hspec := galeRobinson_companionEDS_eval_unit b β h0 h1 h2 h3 N p q n
  dsimp only at hspec ⊢
  have ht_eq : ∀ m : ℤ, somosFourLaurentEval (b ^ 2) β h0 h1 h2 h3 (somosFourLaurent m) = t m :=
    fun m ↦ (somosFourUniversal_eval_eq_of_domain ht ht_ne h0 h1 h2 h3 m).symm
  simpa only [ht_eq] using hspec

/-- Even-order van der Poorten--Swart relation (`N = 2 * p`):
`W 1 ^ 2 * t (n - p) * t (n + p) =`
`W p ^ 2 * t (n - 1) * t (n + 1) - W (p - 1) * W (p + 1) * t n ^ 2`. -/
theorem vanDerPoortenSwart_even {K : Type*} [Field K] {b β : K} {t : ℤ → K}
    (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (p n : ℤ) :
    let W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)
    W 1 ^ 2 * t (n - p) * t (n + p) =
      W p ^ 2 * t (n - 1) * t (n + 1) - W (p - 1) * W (p + 1) * t n ^ 2 := by
  have hgr := galeRobinson_companionEDS ht ht_ne (2 * p) p (p + 1) (n - p)
  dsimp only at hgr ⊢
  rw [show (p + 1) - p = 1 by ring, show 2 * p - p - (p + 1) = -1 by ring,
    show 2 * p - (p + 1) = p - 1 by ring, show 2 * p - p = p by ring,
    show (n - p) + 2 * p = n + p by ring, show (n - p) + p = n by ring,
    show (n - p) + (p + 1) = n + 1 by ring, companionEDS_neg] at hgr
  rw [show n + p - p = n by ring, show n + p - (p + 1) = n - 1 by ring] at hgr
  linear_combination -hgr

/-- Odd-order van der Poorten--Swart relation (`N = 2 * p + 1`):
`W 1 * W 2 * t (n - p) * t (n + p + 1) =`
`W p * W (p + 1) * t (n - 1) * t (n + 2) - W (p - 1) * W (p + 2) * t n * t (n + 1)`. -/
theorem vanDerPoortenSwart_odd {K : Type*} [Field K] {b β : K} {t : ℤ → K}
    (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (p n : ℤ) :
    let W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)
    W 1 * W 2 * t (n - p) * t (n + p + 1) =
      W p * W (p + 1) * t (n - 1) * t (n + 2) -
        W (p - 1) * W (p + 2) * t n * t (n + 1) := by
  have hgr := galeRobinson_companionEDS ht ht_ne (2 * p + 1) (p - 1) p (n - p)
  dsimp only at hgr ⊢
  rw [show p - (p - 1) = 1 by ring, show 2 * p + 1 - (p - 1) - p = 2 by ring,
    show 2 * p + 1 - p = p + 1 by ring, show 2 * p + 1 - (p - 1) = p + 2 by ring,
    show (n - p) + (2 * p + 1) = n + p + 1 by ring, show (n - p) + (p - 1) = n - 1 by ring,
    show (n - p) + p = n by ring] at hgr
  rw [show n + p + 1 - (p - 1) = n + 2 by ring, show n + p + 1 - p = n + 1 by ring] at hgr
  linear_combination hgr

end GaleRobinson

/-! ### Subsequence Corollary and explicit `d = 2, 3` formulas (Section 5) -/

section Subsequences

/-- Division-free arithmetic-progression subsequence Somos-4 identity: for `(d, r, n) : ℤ³`,
`W d ^ 2 * t (d * n + r) * t (d * (n + 4) + r) =`
`W (2 * d) ^ 2 * t (d * (n + 1) + r) * t (d * (n + 3) + r) -`
`W d * W (3 * d) * t (d * (n + 2) + r) ^ 2`. -/
theorem somosFour_subsequence_mul_sq {K : Type*} [Field K] {b β : K} {t : ℤ → K}
    (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (d r n : ℤ) :
    let W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)
    W d ^ 2 * t (d * n + r) * t (d * (n + 4) + r) =
      W (2 * d) ^ 2 * t (d * (n + 1) + r) * t (d * (n + 3) + r) -
        W d * W (3 * d) * t (d * (n + 2) + r) ^ 2 := by
  have hgr := galeRobinson_companionEDS ht ht_ne (4 * d) d (2 * d) (d * n + r)
  dsimp only at hgr ⊢
  rw [show 2 * d - d = d by ring, show 4 * d - d - 2 * d = d by ring,
    show 4 * d - 2 * d = 2 * d by ring, show 4 * d - d = 3 * d by ring,
    show (d * n + r) + 4 * d = d * (n + 4) + r by ring,
    show (d * n + r) + d = d * (n + 1) + r by ring,
    show (d * n + r) + 2 * d = d * (n + 2) + r by ring] at hgr
  rw [show d * (n + 4) + r - d = d * (n + 3) + r by ring,
    show d * (n + 4) + r - 2 * d = d * (n + 2) + r by ring] at hgr
  linear_combination hgr

/-- Arithmetic-progression subsequence closure of Somos-4: whenever `W d ≠ 0`, the subsequence
`fun n ↦ t (d * n + r)` satisfies `IsSomosFour` with parameters
`(W (2 * d) ^ 2 / W d ^ 2, -(W (3 * d) / W d))`. -/
theorem somosFour_subsequence {K : Type*} [Field K] {b β : K} {t : ℤ → K}
    (ht : IsSomosFour (b ^ 2) β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    {d : ℤ} (hd : companionEDS b β (somosFourInvariant (b ^ 2) β t 0) d ≠ 0) (r : ℤ) :
    let W := companionEDS b β (somosFourInvariant (b ^ 2) β t 0)
    IsSomosFour (W (2 * d) ^ 2 / W d ^ 2) (-(W (3 * d) / W d)) (fun n ↦ t (d * n + r)) := by
  rw [isSomosFour_iff]
  intro n
  have hmul := somosFour_subsequence_mul_sq ht ht_ne d r n
  dsimp only at hmul ⊢
  field_simp [hd]
  linear_combination hmul

/-- Explicit companion-EDS subsequence coefficients for `d = 2` (when `b ≠ 0`):
`W 4 ^ 2 / W 2 ^ 2 = I ^ 2` and `-(W 6 / W 2) = -β * (I ^ 2 + J)`. -/
theorem companionEDS_subsequence_two_coeffs {K : Type*} [Field K] {b β H : K} (hb : b ≠ 0) :
    let W := companionEDS b β H
    let I := somosFourI (b ^ 2) β H
    let J := somosFourJ (b ^ 2) β H
    W 4 ^ 2 / W 2 ^ 2 = I ^ 2 ∧ -(W 6 / W 2) = -β * (I ^ 2 + J) := by
  dsimp only
  rw [companionEDS_two, companionEDS_four, companionEDS_six]
  exact ⟨by field_simp [hb], by field_simp [hb]⟩

/-- Explicit companion-EDS subsequence coefficients for `d = 3` (when `β ≠ 0`):
`W 6 ^ 2 / W 3 ^ 2 = b ^ 2 * (I ^ 2 + J) ^ 2` and
`-(W 9 / W 3) = -((b ^ 2) ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3)`. -/
theorem companionEDS_subsequence_three_coeffs {K : Type*} [Field K] {b β H : K} (hβ : β ≠ 0) :
    let W := companionEDS b β H
    let I := somosFourI (b ^ 2) β H
    let J := somosFourJ (b ^ 2) β H
    W 6 ^ 2 / W 3 ^ 2 = b ^ 2 * (I ^ 2 + J) ^ 2 ∧
      -(W 9 / W 3) = -((b ^ 2) ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3) := by
  dsimp only
  rw [companionEDS_three, companionEDS_six, companionEDS_nine]
  exact ⟨by field_simp [hβ], by field_simp [hβ]⟩

private noncomputable def laurentH : SomosFourLaurentRing :=
  let α := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha)
  let β := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta)
  let t₀ := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t0)
  let t₁ := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t1)
  let t₂ := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t2)
  let t₃ := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t3)
  t₀ * t₃ * Ring.inverse (t₁ * t₂) + α * t₁ ^ 2 * Ring.inverse (t₀ * t₂) +
    α * t₂ ^ 2 * Ring.inverse (t₁ * t₃) + β * t₁ * t₂ * Ring.inverse (t₀ * t₃)

private lemma laurentToBLaurent_X (p : SomosFourParam) :
    laurentToBLaurent (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p)) =
      algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
        (somosParamToBPoly p) := by
  rw [laurentToBLaurent, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  simp [polyToBPoly]

private lemma laurentToBLaurent_laurentH : laurentToBLaurent laurentH = bLaurentH := by
  obtain ⟨u0, u1, u2, u3⟩ := laurent_init_isUnits
  dsimp only [laurentH, bLaurentH]
  simp only [map_add, map_mul, map_pow]
  rw [map_ringInverse_of_isUnit laurentToBLaurent (u1.mul u2),
    map_ringInverse_of_isUnit laurentToBLaurent (u0.mul u2),
    map_ringInverse_of_isUnit laurentToBLaurent (u1.mul u3),
    map_ringInverse_of_isUnit laurentToBLaurent (u0.mul u3)]
  simp only [map_mul, laurentToBLaurent_X, somosParamToBPoly, map_pow]

private lemma bLaurent_X_sq_ne_zero (i : Fin 6) :
    (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X i)) ^ 2 ≠ 0 := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)) :=
    IsLocalization.injective (Localization.Away bInitMonomial)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero bInitMonomial_ne_zero))
  rw [← map_pow]
  intro h0
  have hX := hinj (h0.trans (map_zero _).symm)
  have hev := congr_arg (MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ ↦ 1)) hX
  simp at hev

private lemma bLaurent_subsequence_mul_sq (d r n : ℤ) :
    let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 0)
    let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial)
      (MvPolynomial.X 1)
    let tB : ℤ → Localization.Away bInitMonomial := fun k ↦ laurentToBLaurent (somosFourLaurent k)
    let WB : ℤ → Localization.Away bInitMonomial := companionEDS bB βB bLaurentH
    WB d ^ 2 * (tB (d * n + r) * tB (d * (n + 4) + r)) =
      WB (2 * d) ^ 2 * tB (d * (n + 1) + r) * tB (d * (n + 3) + r) -
        WB d * WB (3 * d) * tB (d * (n + 2) + r) ^ 2 := by
  have hgr := galeRobinson_bLaurent (4 * d) d (2 * d) (d * n + r)
  dsimp only at hgr ⊢
  rw [show 2 * d - d = d by ring, show 4 * d - d - 2 * d = d by ring,
    show 4 * d - 2 * d = 2 * d by ring, show 4 * d - d = 3 * d by ring,
    show (d * n + r) + 4 * d = d * (n + 4) + r by ring,
    show (d * n + r) + d = d * (n + 1) + r by ring,
    show (d * n + r) + 2 * d = d * (n + 2) + r by ring] at hgr
  rw [show d * (n + 4) + r - d = d * (n + 3) + r by ring,
    show d * (n + 4) + r - 2 * d = d * (n + 2) + r by ring] at hgr
  linear_combination hgr

private lemma map_somosFourI {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β H : A) : f (somosFourI α β H) = somosFourI (f α) (f β) (f H) := by
  simp only [somosFourI_def, map_add, map_pow, map_mul]

private lemma map_somosFourJ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β H : A) : f (somosFourJ α β H) = somosFourJ (f α) (f β) (f H) := by
  simp only [somosFourJ_def, map_sub, map_mul, map_pow, map_somosFourI]

private lemma laurent_subsequence_two (r n : ℤ) :
    let α := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha)
    let β := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta)
    let I := somosFourI α β laurentH
    let J := somosFourJ α β laurentH
    let t := somosFourLaurent
    t (2 * n + r) * t (2 * (n + 4) + r) =
      I ^ 2 * t (2 * (n + 1) + r) * t (2 * (n + 3) + r) +
        (-β * (I ^ 2 + J)) * t (2 * (n + 2) + r) ^ 2 := by
  apply laurentToBLaurent_injective
  let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 0)
  let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 1)
  let IB := somosFourI (bB ^ 2) βB bLaurentH; let JB := somosFourJ (bB ^ 2) βB bLaurentH
  let tB : ℤ → Localization.Away bInitMonomial := fun k ↦ laurentToBLaurent (somosFourLaurent k)
  have hgr := bLaurent_subsequence_mul_sq 2 r n
  dsimp only at hgr
  rw [show (2 : ℤ) * 2 = 4 by norm_num, show (3 : ℤ) * 2 = 6 by norm_num,
    companionEDS_two, companionEDS_four, companionEDS_six] at hgr
  have hB := mul_left_cancel₀ (bLaurent_X_sq_ne_zero 0)
    (show bB ^ 2 * (tB (2 * n + r) * tB (2 * (n + 4) + r)) =
      bB ^ 2 * (IB ^ 2 * tB (2 * (n + 1) + r) * tB (2 * (n + 3) + r) +
        (-βB * (IB ^ 2 + JB)) * tB (2 * (n + 2) + r) ^ 2) by linear_combination hgr)
  simpa only [map_mul, map_add, map_neg, map_pow, map_somosFourI, map_somosFourJ,
    laurentToBLaurent_laurentH, laurentToBLaurent_X, somosParamToBPoly] using hB

private lemma laurent_subsequence_three (r n : ℤ) :
    let α := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha)
    let β := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta)
    let I := somosFourI α β laurentH
    let J := somosFourJ α β laurentH
    let t := somosFourLaurent
    t (3 * n + r) * t (3 * (n + 4) + r) =
      (α * (I ^ 2 + J) ^ 2) * t (3 * (n + 1) + r) * t (3 * (n + 3) + r) +
        (-(α ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3)) * t (3 * (n + 2) + r) ^ 2 := by
  apply laurentToBLaurent_injective
  let bB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 0)
  let βB := algebraMap (MvPolynomial (Fin 6) ℤ) (Localization.Away bInitMonomial) (MvPolynomial.X 1)
  let IB := somosFourI (bB ^ 2) βB bLaurentH; let JB := somosFourJ (bB ^ 2) βB bLaurentH
  let tB : ℤ → Localization.Away bInitMonomial := fun k ↦ laurentToBLaurent (somosFourLaurent k)
  have hgr := bLaurent_subsequence_mul_sq 3 r n
  dsimp only at hgr
  rw [show (2 : ℤ) * 3 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    companionEDS_three, companionEDS_six, companionEDS_nine] at hgr
  have hB := mul_left_cancel₀ (bLaurent_X_sq_ne_zero 1)
    (show βB ^ 2 * (tB (3 * n + r) * tB (3 * (n + 4) + r)) =
      βB ^ 2 * ((bB ^ 2 * (IB ^ 2 + JB) ^ 2) * tB (3 * (n + 1) + r) * tB (3 * (n + 3) + r) +
        (-((bB ^ 2) ^ 2 * IB ^ 3 * (IB ^ 2 + JB) + JB ^ 3)) * tB (3 * (n + 2) + r) ^ 2) by
      linear_combination hgr)
  simpa only [map_mul, map_add, map_neg, map_pow, map_somosFourI, map_somosFourJ,
    laurentToBLaurent_laurentH, laurentToBLaurent_X, somosParamToBPoly] using hB

private lemma eval_laurentH_field {K : Type*} [Field K] {α β : K} {t : ℤ → K}
    (ht_ne : ∀ k : ℤ, t k ≠ 0) :
    somosFourLaurentEval α β (ht_ne 0).isUnit (ht_ne 1).isUnit (ht_ne 2).isUnit
        (ht_ne 3).isUnit laurentH =
      somosFourInvariant α β t 0 := by
  obtain ⟨u0, u1, u2, u3⟩ := laurent_init_isUnits
  let ev := somosFourLaurentEval α β (ht_ne 0).isUnit (ht_ne 1).isUnit (ht_ne 2).isUnit
    (ht_ne 3).isUnit
  change ev laurentH = _
  dsimp only [laurentH]
  simp only [map_add, map_mul, map_pow]
  rw [map_ringInverse_of_isUnit ev (u1.mul u2), map_ringInverse_of_isUnit ev (u0.mul u2),
    map_ringInverse_of_isUnit ev (u1.mul u3), map_ringInverse_of_isUnit ev (u0.mul u3)]
  simp only [map_mul, ev, somosFourLaurentEval_X, somosFourInvariant_zero, Ring.inverse_eq_inv',
    div_eq_mul_inv]

/-- Explicit `d = 2` subsequence Somos-4 closure over any field `K`: for any everywhere nonzero
`t : ℤ → K` satisfying `IsSomosFour α β t` and any `r : ℤ`, the subsequence `fun n ↦ t (2 * n + r)`
satisfies `IsSomosFour (I ^ 2) (-β * (I ^ 2 + J))`, where `H = somosFourInvariant α β t 0`,
`I = somosFourI α β H`, and `J = somosFourJ α β H`. -/
theorem somosFour_subsequence_two {K : Type*} [Field K] {α β : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (r : ℤ) :
    let H := somosFourInvariant α β t 0
    let I := somosFourI α β H
    let J := somosFourJ α β H
    IsSomosFour (I ^ 2) (-β * (I ^ 2 + J)) (fun n ↦ t (2 * n + r)) := by
  rw [isSomosFour_iff]; intro n
  let ev := somosFourLaurentEval α β (ht_ne 0).isUnit (ht_ne 1).isUnit (ht_ne 2).isUnit
    (ht_ne 3).isUnit
  have ht_eq : ∀ m : ℤ, ev (somosFourLaurent m) = t m := fun m ↦
    (somosFourUniversal_eval_eq_of_domain ht ht_ne (ht_ne 0).isUnit (ht_ne 1).isUnit
      (ht_ne 2).isUnit (ht_ne 3).isUnit m).symm
  simpa only [map_mul, map_add, map_neg, map_pow, map_somosFourI, map_somosFourJ,
    somosFourLaurentEval_X, eval_laurentH_field ht_ne, ht_eq, ev] using
    congr_arg ev (laurent_subsequence_two r n)

/-- Explicit `d = 3` subsequence Somos-4 closure over any field `K`: for any everywhere nonzero
`t : ℤ → K` satisfying `IsSomosFour α β t` and any `r : ℤ`, the subsequence `fun n ↦ t (3 * n + r)`
satisfies `IsSomosFour (α * (I ^ 2 + J) ^ 2) (-(α ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3))`,
where `H = somosFourInvariant α β t 0`, `I = somosFourI α β H`, and `J = somosFourJ α β H`. -/
theorem somosFour_subsequence_three {K : Type*} [Field K] {α β : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (r : ℤ) :
    let H := somosFourInvariant α β t 0
    let I := somosFourI α β H
    let J := somosFourJ α β H
    IsSomosFour (α * (I ^ 2 + J) ^ 2) (-(α ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3))
      (fun n ↦ t (3 * n + r)) := by
  rw [isSomosFour_iff]; intro n
  let ev := somosFourLaurentEval α β (ht_ne 0).isUnit (ht_ne 1).isUnit (ht_ne 2).isUnit
    (ht_ne 3).isUnit
  have ht_eq : ∀ m : ℤ, ev (somosFourLaurent m) = t m := fun m ↦
    (somosFourUniversal_eval_eq_of_domain ht ht_ne (ht_ne 0).isUnit (ht_ne 1).isUnit
      (ht_ne 2).isUnit (ht_ne 3).isUnit m).symm
  simpa only [map_mul, map_add, map_neg, map_pow, map_somosFourI, map_somosFourJ,
    somosFourLaurentEval_X, eval_laurentH_field ht_ne, ht_eq, ev] using
    congr_arg ev (laurent_subsequence_three r n)

end Subsequences

/-! ### Positive witnesses and source discrepancy counterexamples -/

section Witnesses

private lemma classicalSomosFour_add_four_eq (n : ℤ) {a₀ a₁ a₂ a₃ a₄ : ℚ}
    (h0 : classicalSomosFour n = a₀) (h1 : classicalSomosFour (n + 1) = a₁)
    (h2 : classicalSomosFour (n + 2) = a₂) (h3 : classicalSomosFour (n + 3) = a₃)
    (ha : a₀ * a₄ = a₁ * a₃ + a₂ ^ 2) :
    classicalSomosFour (n + 4) = a₄ := by
  have hrec := (isSomosFour_iff (1 : ℚ) 1 classicalSomosFour).mp isSomosFour_classicalSomosFour n
  rw [h0, h1, h2, h3, one_mul, one_mul] at hrec
  apply mul_left_cancel₀ (h0 ▸ classicalSomosFour_ne_zero n)
  exact hrec.trans ha.symm

private lemma classicalSomosFour_eight_to_twelve :
    classicalSomosFour 8 = 59 ∧ classicalSomosFour 9 = 314 ∧
      classicalSomosFour 10 = 1529 ∧ classicalSomosFour 11 = 8209 ∧
      classicalSomosFour 12 = 83313 := by
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := classicalSomosFour_values
  have h7 : classicalSomosFour 7 = 23 := classicalSomosFour_seven
  have h8 := classicalSomosFour_add_four_eq 4 h4 h5 h6 h7 (a₄ := 59) (by norm_num)
  have h9 := classicalSomosFour_add_four_eq 5 h5 h6 h7 h8 (a₄ := 314) (by norm_num)
  have h10 := classicalSomosFour_add_four_eq 6 h6 h7 h8 h9 (a₄ := 1529) (by norm_num)
  have h11 := classicalSomosFour_add_four_eq 7 h7 h8 h9 h10 (a₄ := 8209) (by norm_num)
  have h12 := classicalSomosFour_add_four_eq 8 h8 h9 h10 h11 (a₄ := 83313) (by norm_num)
  exact ⟨h8, h9, h10, h11, h12⟩

private lemma classicalSomosFour_H_I_J :
    somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0 = 4 ∧
      somosFourI (1 : ℚ) 1 4 = 5 ∧ somosFourJ (1 : ℚ) 1 4 = 4 := by
  refine ⟨somosFourInvariant_classicalSomosFour, ?_, ?_⟩
  · rw [somosFourI_def]; norm_num
  · rw [somosFourJ_def, somosFourI_def]; norm_num

/-- Joint non-vacuity witness for `Somos.somosFour_sigma_solution` on the complexified classical
Somos-4 sequence `fun n ↦ (classicalSomosFour n : ℂ)` with `H = 4`, `g₂ = 4`, `g₃ = -1`, and
discriminant `37 ≠ 0`. -/
theorem classicalSomosFour_sigma_witness :
    ∃ (L : PeriodPair) (κ z₀ A B : ℂ),
      L.g₂ = 4 ∧ L.g₃ = -1 ∧
      κ ∉ L.lattice ∧ z₀ ∉ L.lattice ∧ z₀ + κ ∉ L.lattice ∧
      A = 1 / L.weierstrassSigma z₀ ∧
      B = L.weierstrassSigma z₀ * L.weierstrassSigma κ / L.weierstrassSigma (z₀ + κ) ∧
      (∀ n : ℤ, (classicalSomosFour n : ℂ) =
        A * B ^ n * L.weierstrassSigma (z₀ + n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) ∧
      (∀ n : ℤ, ((companionEDS (1 : ℤ) 1 4 n : ℤ) : ℂ) =
        L.weierstrassSigma (n * κ) / L.weierstrassSigma κ ^ (n ^ 2 : ℤ)) := by
  let tC : ℤ → ℂ := fun n ↦ (classicalSomosFour n : ℂ)
  have htC : IsSomosFour (1 : ℂ) 1 tC := by
    rw [isSomosFour_iff]; intro n
    simpa [tC] using congr_arg (Rat.cast : ℚ → ℂ)
      ((isSomosFour_iff (1 : ℚ) 1 classicalSomosFour).mp isSomosFour_classicalSomosFour n)
  have htC_ne : ∀ k : ℤ, tC k ≠ 0 := fun k ↦ Rat.cast_ne_zero.mpr (classicalSomosFour_ne_zero k)
  have hHC : somosFourInvariant (1 : ℂ) 1 tC 0 = 4 := by
    simpa [tC, somosFourInvariant_zero] using
      congr_arg (Rat.cast : ℚ → ℂ) somosFourInvariant_classicalSomosFour
  have hg₂C : somosFourCurveG₂ (1 : ℂ) 1 4 = 4 := by
    simpa [somosFourCurveG₂_def] using
      congr_arg (Rat.cast : ℚ → ℂ) somosFourCurveG₂_classicalSomosFour
  have hg₃C : somosFourCurveG₃ (1 : ℂ) 1 4 = -1 := by
    simpa [somosFourCurveG₃_def] using
      congr_arg (Rat.cast : ℚ → ℂ) somosFourCurveG₃_classicalSomosFour
  have hΔ : somosFourCurveG₂ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 tC 0) ^ 3 -
      27 * somosFourCurveG₃ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 tC 0) ^ 2 ≠ 0 := by
    rw [hHC, hg₂C, hg₃C]; norm_num
  obtain ⟨L, κ, z₀, A, B, hg₂, hg₃, hκ, hz₀, hz₀κ, hA, hB, ht_eq, hW_eq⟩ :=
    somosFour_sigma_solution one_ne_zero (one_pow 2) htC htC_ne hΔ
  rw [hHC, hg₂C] at hg₂; rw [hHC, hg₃C] at hg₃
  obtain ⟨h0, h1, -, -, -, -, -⟩ := classicalSomosFour_values
  rw [show tC 0 = 1 by simp [tC, h0]] at hA
  rw [show tC 1 = 1 by simp [tC, h1], show tC 0 = 1 by simp [tC, h0], one_mul, one_mul] at hB
  have hWC : ∀ n : ℤ, ((companionEDS (1 : ℤ) 1 4 n : ℤ) : ℂ) =
      companionEDS (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 tC 0) n := fun n ↦ by
    rw [hHC]
    have hm := map_companionEDS (Int.castRingHom ℂ) (1 : ℤ) 1 4 n
    simp only [eq_intCast, Int.cast_one, Int.cast_ofNat] at hm
    exact hm
  exact ⟨L, κ, z₀, A, B, hg₂, hg₃, hκ, hz₀, hz₀κ, hA, hB, ht_eq,
    fun n ↦ (hWC n).trans (hW_eq n)⟩

/-- Positive `d = 2` subsequence witness on `Somos.classicalSomosFour` (`α₂ = 25`, `β₂ = -29`)
with explicit numerical check `t₀ * t₈ = 59 = 25 * t₂ * t₆ - 29 * t₄ ^ 2`. -/
theorem classicalSomosFour_subsequence_two (r : ℤ) :
    IsSomosFour (25 : ℚ) (-29) (fun n ↦ classicalSomosFour (2 * n + r)) ∧
      classicalSomosFour 0 * classicalSomosFour 8 =
        25 * classicalSomosFour 2 * classicalSomosFour 6 +
          (-29) * classicalSomosFour 4 ^ 2 := by
  obtain ⟨hH, hI, hJ⟩ := classicalSomosFour_H_I_J
  have hsub (s : ℤ) : IsSomosFour (25 : ℚ) (-29) (fun n ↦ classicalSomosFour (2 * n + s)) := by
    have h := somosFour_subsequence_two isSomosFour_classicalSomosFour classicalSomosFour_ne_zero s
    dsimp only at h; rw [hH, hI, hJ] at h
    rwa [show (5 : ℚ) ^ 2 = 25 by norm_num, show -(1 : ℚ) * (25 + 4) = -29 by norm_num] at h
  exact ⟨hsub r, by
    simpa using (isSomosFour_iff (25 : ℚ) (-29) (fun n ↦ classicalSomosFour (2 * n + 0))).mp
      (hsub 0) 0⟩

/-- Positive `d = 3` subsequence witness on `Somos.classicalSomosFour` (`α₃ = 841`, `β₃ = -3689`)
with explicit numerical check `t₀ * t₁₂ = 83313 = 841 * t₃ * t₉ - 3689 * t₆ ^ 2`. -/
theorem classicalSomosFour_subsequence_three (r : ℤ) :
    IsSomosFour (841 : ℚ) (-3689) (fun n ↦ classicalSomosFour (3 * n + r)) ∧
      classicalSomosFour 0 * classicalSomosFour 12 =
        841 * classicalSomosFour 3 * classicalSomosFour 9 +
          (-3689) * classicalSomosFour 6 ^ 2 := by
  obtain ⟨hH, hI, hJ⟩ := classicalSomosFour_H_I_J
  have hsub (s : ℤ) : IsSomosFour (841 : ℚ) (-3689) (fun n ↦ classicalSomosFour (3 * n + s)) := by
    have h := somosFour_subsequence_three isSomosFour_classicalSomosFour
      classicalSomosFour_ne_zero s
    dsimp only at h; rw [hH, hI, hJ] at h
    rwa [show (1 : ℚ) * (5 ^ 2 + 4) ^ 2 = 841 by norm_num,
      show -((1 : ℚ) ^ 2 * 5 ^ 3 * (5 ^ 2 + 4) + 4 ^ 3) = -3689 by norm_num] at h
  exact ⟨hsub r, by
    simpa using (isSomosFour_iff (841 : ℚ) (-3689) (fun n ↦ classicalSomosFour (3 * n + 0))).mp
      (hsub 0) 0⟩

/-- Counterexample to the Weierstrass $\sigma$ Somos-4 formula without the $t_0$ denominator in
`B`: on `t n := 2 * (classicalSomosFour n : ℂ)` (`α = 1`, `β = 1`, `H = 4`,
`g₂³ - 27 g₃² = 37 ≠ 0`), taking `A = t 0 / σ(z₀)` and `B = t 1 * σ(z₀) * σ(κ) / σ(z₀ + κ)`
yields `4 ≠ 2 = t 1` at `n = 1` for every `L : PeriodPair` and `κ, z₀ ∈ ℂ` with
`κ, z₀, z₀ + κ ∉ L.lattice`. -/
theorem not_somosFour_sigma_solution_unrepaired_B :
    let t : ℤ → ℂ := fun n ↦ 2 * (classicalSomosFour n : ℂ)
    IsSomosFour (1 : ℂ) 1 t ∧ (∀ k : ℤ, t k ≠ 0) ∧
      somosFourCurveG₂ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 t 0) ^ 3 -
        27 * somosFourCurveG₃ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 t 0) ^ 2 ≠ 0 ∧
      ∀ (L : PeriodPair) (κ z₀ : ℂ), κ ∉ L.lattice → z₀ ∉ L.lattice → z₀ + κ ∉ L.lattice →
        let A := t 0 / L.weierstrassSigma z₀
        let B := t 1 * L.weierstrassSigma z₀ * L.weierstrassSigma κ / L.weierstrassSigma (z₀ + κ)
        A * B ^ (1 : ℤ) * L.weierstrassSigma (z₀ + (1 : ℤ) * κ) /
          L.weierstrassSigma κ ^ ((1 : ℤ) ^ 2 : ℤ) ≠ t 1 := by
  let t : ℤ → ℂ := fun n ↦ 2 * (classicalSomosFour n : ℂ)
  have ht : IsSomosFour (1 : ℂ) 1 t := by
    rw [isSomosFour_iff]; intro n
    have hq := congr_arg (Rat.cast : ℚ → ℂ)
      ((isSomosFour_iff (1 : ℚ) 1 classicalSomosFour).mp isSomosFour_classicalSomosFour n)
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, one_mul] at hq
    dsimp only [t]; linear_combination 4 * hq
  have ht_ne : ∀ k : ℤ, t k ≠ 0 := fun k ↦
    mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr (classicalSomosFour_ne_zero k))
  obtain ⟨h0, h1, h2, h3, -, -, -⟩ := classicalSomosFour_values
  have hH : somosFourInvariant (1 : ℂ) 1 t 0 = 4 := by
    rw [somosFourInvariant_zero, show t 0 = 2 by simp [t, h0], show t 1 = 2 by simp [t, h1],
      show t 2 = 2 by simp [t, h2], show t 3 = 2 by simp [t, h3]]
    norm_num
  have hΔ : somosFourCurveG₂ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 t 0) ^ 3 -
      27 * somosFourCurveG₃ (1 : ℂ) 1 (somosFourInvariant (1 : ℂ) 1 t 0) ^ 2 ≠ 0 := by
    rw [hH, somosFourCurveG₂_def, somosFourCurveG₃_def]; norm_num
  refine ⟨ht, ht_ne, hΔ, fun L κ z₀ hκ hz₀ hz₀κ ↦ ?_⟩
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσz₀ : L.weierstrassSigma z₀ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z₀).mp hz₀
  have hσz₀κ : L.weierstrassSigma (z₀ + κ) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (z₀ + κ)).mp hz₀κ
  dsimp only
  simp only [h0, h1, Rat.cast_one, mul_one, Int.cast_one, one_mul,
    show ((1 : ℤ) ^ 2 : ℤ) = 1 by norm_num, zpow_one]
  field_simp [hσκ, hσz₀, hσz₀κ]; norm_num

/-- Counterexample showing sign necessity in the `d = 2` subsequence Somos-4 formula: the
positive-sign parameter `β₂ = +β * (I ^ 2 + J) = +W 6 / W 2 = 29` fails on `classicalSomosFour`
(`t 0 * t 8 = 59 ≠ 291`). -/
theorem not_isSomosFour_classicalSomosFour_subsequence_two_pos_sign :
    let H := somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0
    let I := somosFourI (1 : ℚ) 1 H
    let J := somosFourJ (1 : ℚ) 1 H
    let W := companionEDS (1 : ℚ) 1 H
    ¬ IsSomosFour (I ^ 2) (1 * (I ^ 2 + J)) (fun n ↦ classicalSomosFour (2 * n)) ∧
      ¬ IsSomosFour (W 4 ^ 2 / W 2 ^ 2) (W 6 / W 2) (fun n ↦ classicalSomosFour (2 * n)) := by
  obtain ⟨hH, hI, hJ⟩ := classicalSomosFour_H_I_J
  obtain ⟨h0, -, h2, -, h4, -, h6⟩ := classicalSomosFour_values
  obtain ⟨h8, -, -, -, -⟩ := classicalSomosFour_eight_to_twelve
  have hfail : ¬ IsSomosFour (25 : ℚ) 29 (fun n ↦ classicalSomosFour (2 * n)) := by
    rw [isSomosFour_iff]; intro h; have hn := h 0
    simp only [mul_zero, zero_add, Int.reduceMul, h0, h2, h4, h6, h8] at hn; norm_num at hn
  dsimp only; rw [hH, hI, hJ]
  have hW42 : companionEDS (1 : ℚ) 1 4 4 ^ 2 / companionEDS (1 : ℚ) 1 4 2 ^ 2 = 25 := by
    rw [companionEDS_four, companionEDS_two, one_pow, hI]; norm_num
  have hW62 : companionEDS (1 : ℚ) 1 4 6 / companionEDS (1 : ℚ) 1 4 2 = 29 := by
    rw [companionEDS_six, companionEDS_two, one_pow, hI, hJ]; norm_num
  refine ⟨?_, by rw [hW42, hW62]; exact hfail⟩
  rw [show (5 : ℚ) ^ 2 = 25 by norm_num, show (1 : ℚ) * (25 + 4) = 29 by norm_num]; exact hfail

/-- Counterexample showing sign necessity in the `d = 3` subsequence Somos-4 formula: the
positive-sign parameter `β₃ = α ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3 = +W 9 / W 3 = 3689` fails
on `classicalSomosFour` (`t 0 * t 12 = 83313 ≠ 444835`). -/
theorem not_isSomosFour_classicalSomosFour_subsequence_three_pos_sign :
    let H := somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0
    let I := somosFourI (1 : ℚ) 1 H
    let J := somosFourJ (1 : ℚ) 1 H
    let W := companionEDS (1 : ℚ) 1 H
    ¬ IsSomosFour (1 * (I ^ 2 + J) ^ 2) (1 ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3)
        (fun n ↦ classicalSomosFour (3 * n)) ∧
      ¬ IsSomosFour (W 6 ^ 2 / W 3 ^ 2) (W 9 / W 3) (fun n ↦ classicalSomosFour (3 * n)) := by
  obtain ⟨hH, hI, hJ⟩ := classicalSomosFour_H_I_J
  obtain ⟨h0, -, -, h3, -, -, h6⟩ := classicalSomosFour_values
  obtain ⟨-, h9, -, -, h12⟩ := classicalSomosFour_eight_to_twelve
  have hfail : ¬ IsSomosFour (841 : ℚ) 3689 (fun n ↦ classicalSomosFour (3 * n)) := by
    rw [isSomosFour_iff]; intro h; have hn := h 0
    simp only [mul_zero, zero_add, Int.reduceMul, h0, h3, h6, h9, h12] at hn; norm_num at hn
  dsimp only; rw [hH, hI, hJ]
  have hW63 : companionEDS (1 : ℚ) 1 4 6 ^ 2 / companionEDS (1 : ℚ) 1 4 3 ^ 2 = 841 := by
    rw [companionEDS_six, companionEDS_three, one_pow, hI, hJ]; norm_num
  have hW93 : companionEDS (1 : ℚ) 1 4 9 / companionEDS (1 : ℚ) 1 4 3 = 3689 := by
    rw [companionEDS_nine, companionEDS_three, one_pow, hI, hJ]; norm_num
  refine ⟨?_, by rw [hW63, hW93]; exact hfail⟩
  rw [show (1 : ℚ) * (5 ^ 2 + 4) ^ 2 = 841 by norm_num,
    show (1 : ℚ) ^ 2 * 5 ^ 3 * (5 ^ 2 + 4) + 4 ^ 3 = 3689 by norm_num]
  exact hfail

/-- Degeneracy witness for substituting `N = 2 * p + 1` and `q = p + 1` into the three-term
Gale--Robinson relation: `W (N - p - q) = W 0 = 0` collapses both sides identically to `0 = 0`,
whereas on `classicalSomosFour` at `p = 1, n = 0` the odd van der Poorten--Swart left-hand side
`W 1 * W 2 * t (-1) * t 2 = 2 ≠ 0`. -/
theorem vanDerPoortenSwart_odd_literal_q_eq_succ :
    (∀ {K : Type*} [Field K] (b β H : K) (t : ℤ → K) (p n : ℤ),
      let W := companionEDS b β H
      let N : ℤ := 2 * p + 1
      let q : ℤ := p + 1
      W (q - p) * W (N - p - q) * t (n - p) * t ((n - p) + N) = 0 ∧
        W q * W (N - q) * t ((n - p) + p) * t ((n - p) + N - p) -
          W p * W (N - p) * t ((n - p) + q) * t ((n - p) + N - q) = 0) ∧
      (let W := companionEDS (1 : ℚ) 1 (somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0)
       W 1 * W 2 * classicalSomosFour (0 - 1) * classicalSomosFour (0 + 1 + 1) = 2 ∧
         (2 : ℚ) ≠ 0) := by
  refine ⟨fun b β H t p n ↦ ?_, ?_⟩
  · dsimp only
    rw [show 2 * p + 1 - p - (p + 1) = 0 by ring, companionEDS_zero, mul_zero, zero_mul, zero_mul,
      show 2 * p + 1 - (p + 1) = p by ring, show 2 * p + 1 - p = p + 1 by ring,
      show n - p + (2 * p + 1) - p = n + 1 by ring,
      show n - p + (p + 1) = n + 1 by ring,
      show n - p + (2 * p + 1) - (p + 1) = n by ring,
      show n - p + p = n by ring]
    exact ⟨rfl, by ring⟩
  · dsimp only
    obtain ⟨h0, h1, h2, h3, -, -, -⟩ := classicalSomosFour_values
    have hm1 : classicalSomosFour (0 - 1) = 2 := by
      have hr := (isSomosFour_iff (1 : ℚ) 1 classicalSomosFour).mp isSomosFour_classicalSomosFour
        (-1)
      simp only [one_mul, show (-1 : ℤ) + 4 = 3 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
        show (-1 : ℤ) + 3 = 2 by norm_num, show (-1 : ℤ) + 2 = 1 by norm_num, h0, h1, h2, h3] at hr
      norm_num at hr; exact hr
    rw [somosFourInvariant_classicalSomosFour, companionEDS_one, companionEDS_two, hm1,
      show (0 + 1 + 1 : ℤ) = 2 by norm_num, h2]
    norm_num

/-- Nonvanishing witness on `Somos.classicalSomosFour` at `d = 1, n = 0`:
`W 1 ^ 2 * t 0 * t 4 = 2 ≠ 0`, showing that the subsequence identity does not vanish identically
to `0`. -/
theorem classicalSomosFour_subsequence_mul_sq_ne_zero :
    let W := companionEDS (1 : ℚ) 1 (somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0)
    W 1 ^ 2 * classicalSomosFour 0 * classicalSomosFour (0 + 4 * 1) = 2 ∧
      W 1 ^ 2 * classicalSomosFour 0 * classicalSomosFour (0 + 4 * 1) ≠ 0 := by
  dsimp only
  obtain ⟨h0, -, -, -, h4, -, -⟩ := classicalSomosFour_values
  rw [somosFourInvariant_classicalSomosFour, companionEDS_one, one_pow, one_mul, zero_add,
    mul_one, h0, h4]
  norm_num

end Witnesses

end Papers.arxiv_2307_05866
