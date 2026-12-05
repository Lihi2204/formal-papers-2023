module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chaggara, A. Gahami, and N. Ben
   Romdhane, "Some Expansion Formulas for Brenke Polynomial Sets", arXiv:2301.13643,
   https://arxiv.org/abs/2301.13643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13643.Defs
public import Papers.arxiv_2301_13643.Operators
public import Papers.arxiv_2301_13643.GouldHopper
public import Papers.arxiv_2301_13643.GeneralizedHermite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Un-Repaired Formulas in `arXiv:2301.13643`

Machine-checked counterexamples on canonical carriers (`ℂ`, `ℚ[X]`, `gghPoly`) demonstrating that
three displayed formulas in `BrenkeExpansion.tex` are mathematically
false under the paper's own standing assumptions when read literally without the repairs documented
in `README.md#formalization-notes`:

1. **Proposition 2.2, Eq. (2.16) (`\label{rep intg teta 2}`, line 357)**:
   `counterexample_eq_2_17` shows that for $p = 1$, $r = s = 0$, $\gamma_1 = 1$, $\delta_1 = 2$,
   and $x = 0$ (satisfying $0 < \Re(\gamma_1) < \Re(\delta_1)$, $r \le s + 1$, $|x| < 1$),
   the paper's prefactor $\prod_{i=1}^p 1/\beta(\gamma_i, \delta_i)$ evaluates the RHS to $2$,
   whereas $\theta({}_0F_0)(0) = {}_1F_1(1; 2; 0) = 1$ (recovered by the repaired prefactor
   $\prod_{i=1}^p 1/\beta(\gamma_i, \delta_i - \gamma_i)$).
2. **Proposition 2.3, Eq. (2.20) (`\label{xd dev hyp geo}`, line 405)**:
   `counterexample_eq_2_21` shows that for $\gamma = 1$, $\delta = 3$ (satisfying
   $0 < \Re(\gamma) < \Re(\delta)$) and $f(X) = X \in \mathbb{Q}[X]$, the paper's $XD$-expansion
   $\sum_{k \ge 0} \frac{(-1)^k}{k!} \frac{(\delta - \gamma)_k}{(\gamma)_k} X^k D^k$ yields
   $-X$, whereas $\theta(X) = \frac{(1)_1}{(3)_1} X = \frac{1}{3} X$ (recovered by the repaired
   denominator $(\delta)_k$).
3. **Section 4.2, unnumbered display (`\label{linearization gld hpr}`, lines 986–991)**:
   `counterexample_eq_4_11_unbounded` (at $d = 1, a_1 = a_2 = a_3 = 1, \mu_1 = \mu_2 = \mu_3 = 0,
   i = 2, j = 2, r = 2$, yielding $16 \ne 8$) and `counterexample_eq_4_11_bounded` (at $r = 1$
   even with $m + n \le r$ restored, yielding $-18 \ne -8$) show that the paper's linearization
   formula with denominator $\gamma_{\mu_2}(j - r(d+1))$ instead of $\gamma_{\mu_2}(j - m(d+1))$
   is false.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Finset MeasureTheory Nat Polynomial PowerSeries Set

namespace Papers.arxiv_2301_13643

/-! ### 1. Counterexample to Proposition 2.2, Eq. (2.16) -/

/-- Counterexample to the literal prefactor $\prod_{i=1}^p 1/\beta(\gamma_i, \delta_i)$ in
Proposition 2.2, Eq. (2.16) (`BrenkeExpansion.tex`, line 357):
with $p = 1$, $r = s = 0$, $\gamma_1 = 1$, $\delta_1 = 2$ ($0 < \Re(\gamma_1) < \Re(\delta_1)$),
and $x = 0$ ($|x| < 1$), the paper's formula gives $2$ while the true value of
$\theta({}_0F_0)(0)$ is $1$. -/
theorem counterexample_eq_2_17 :
    let γ : Fin 1 → ℂ := ![1]
    let δ : Fin 1 → ℂ := ![2]
    let α : Fin 0 → ℂ := ![]
    let β : Fin 0 → ℂ := ![]
    let lhs : ℂ := ∑' k : ℕ, hypTransferSeq γ δ k * genHypergeomCoeff α β k * (0 : ℂ) ^ k
    let paperRhs : ℂ :=
      (∏ i : Fin 1, (Complex.betaIntegral (γ i) (δ i))⁻¹) *
        ∫ u in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1),
          (∏ i : Fin 1,
            (u i : ℂ) ^ (γ i - 1) * (1 - (u i : ℂ)) ^ (δ i - γ i - 1)) *
            genHypergeom α β ((0 : ℂ) * ∏ i : Fin 1, (u i : ℂ))
    (∀ i : Fin 1, 0 < (γ i).re) ∧
    (∀ i : Fin 1, (γ i).re < (δ i).re) ∧
    (0 : ℕ) ≤ 0 + 1 ∧
    ‖(0 : ℂ)‖ < 1 ∧
    lhs = 1 ∧
    paperRhs = 2 ∧
    paperRhs ≠ lhs := by
  intro γ δ α β lhs paperRhs
  have hγ : ∀ i : Fin 1, 0 < (γ i).re := by
    intro i; fin_cases i; simp [γ]
  have hγδ : ∀ i : Fin 1, (γ i).re < (δ i).re := by
    intro i; fin_cases i; simp [γ, δ]
  have hβ0 : ∀ (j : Fin 0) (k : ℕ), pochhammer (β j) k ≠ 0 := fun j ↦ j.elim0
  have hlhs : lhs = 1 := by
    dsimp only [lhs]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [hk]
  have hrepaired := transferSeries_multi_hyp_integral γ δ hγ hγδ α β (by omega) hβ0
    (by simp : ‖(0 : ℂ)‖ < 1)
  change lhs = _ at hrepaired
  have hgamma2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one]
    norm_num
  have hbeta11 : Complex.betaIntegral 1 1 = 1 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div 1 1 (by simp) (by simp)]
    norm_num [Complex.Gamma_one, hgamma2]
  have hbeta12 : Complex.betaIntegral 1 2 = 1 / 2 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div 1 2 (by simp) (by simp)]
    have hg3 : Complex.Gamma (1 + 2) = 2 := by
      rw [show (1 + 2 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
        hgamma2]
      norm_num
    rw [Complex.Gamma_one, hgamma2, hg3]
    norm_num
  have hint :
      (∫ u in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1),
        (∏ i : Fin 1,
          (u i : ℂ) ^ (γ i - 1) * (1 - (u i : ℂ)) ^ (δ i - γ i - 1)) *
          genHypergeom α β ((0 : ℂ) * ∏ i : Fin 1, (u i : ℂ))) = 1 := by
    have h1 : (∏ i : Fin 1, (Complex.betaIntegral (γ i) (δ i - γ i))⁻¹) = 1 := by
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, γ, δ]
      norm_num [hbeta11]
    rw [hlhs, h1, one_mul] at hrepaired
    exact hrepaired.symm
  have hpaper : paperRhs = 2 := by
    dsimp only [paperRhs]
    rw [hint, mul_one]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, γ, δ, hbeta12]
    norm_num
  refine ⟨hγ, hγδ, by omega, by simp, hlhs, hpaper, ?_⟩
  rw [hlhs, hpaper]
  norm_num

/-! ### 2. Counterexample to Proposition 2.3, Eq. (2.20) -/

/-- Counterexample to the literal $XD$-expansion denominator $(\gamma)_k$ in Proposition 2.3,
Eq. (2.20) (`BrenkeExpansion.tex`, line 405): with $\gamma = 1$,
$\delta = 3$ ($0 < \gamma < \delta$) applied to $f(X) = X \in \mathbb{Q}[X]$, the true operator
gives $\theta(X) = \frac{1}{3} X$, whereas the paper's formula with denominator $(\gamma)_k$
gives $-X$. -/
theorem counterexample_eq_2_21 :
    let γ : ℚ := 1
    let δ : ℚ := 3
    let f : ℚ[X] := Polynomial.X
    let b₁ : ℕ → ℚ := fun _ ↦ 1
    let b₂ : ℕ → ℚ := fun n ↦ pochhammer γ n / pochhammer δ n
    let trueVal : ℚ[X] := transferPolyMap b₁ b₂ f
    let paperXdVal : ℚ[X] :=
      ∑ k ∈ Finset.range (f.natDegree + 1),
        Polynomial.C ((-1 : ℚ) ^ k / (k ! : ℚ) * (pochhammer (δ - γ) k / pochhammer γ k)) *
          Polynomial.X ^ k * (Polynomial.derivative^[k] f)
    (0 : ℚ) < γ ∧
    γ < δ ∧
    trueVal = Polynomial.C (1 / 3 : ℚ) * Polynomial.X ∧
    paperXdVal = Polynomial.C (-1 : ℚ) * Polynomial.X ∧
    paperXdVal ≠ trueVal := by
  intro γ δ f b₁ b₂ trueVal paperXdVal
  have htrue : trueVal = Polynomial.C (1 / 3 : ℚ) * Polynomial.X := by
    dsimp only [trueVal, f, b₁, b₂, γ, δ]
    rw [← pow_one (Polynomial.X : ℚ[X]), transferPolyMap_X_pow]
    simp [pochhammer_zero]
  have hpaper : paperXdVal = Polynomial.C (-1 : ℚ) * Polynomial.X := by
    dsimp only [paperXdVal, f, γ, δ]
    rw [Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
    simp [pochhammer_zero, Polynomial.C_ofNat]
    ring
  refine ⟨by norm_num, by norm_num, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro h
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) h
  simp at hcoeff
  norm_num at hcoeff

/-! ### 3. Counterexamples to Section 4.2 (`\label{linearization gld hpr}`) -/

/-- Counterexample to Section 4.2, unnumbered display (`\label{linearization gld hpr}`,
lines 986–991 of `BrenkeExpansion.tex`): for $d = 1$, $a_1 = a_2 = a_3 = 1$,
$\mu_1 = \mu_2 = \mu_3 = 0$, $i = 2$, $j = 2$, $r = 2$
($0 \le r \le \lfloor (i + j)/(d + 1) \rfloor$), the true linearization coefficient is
$L_{2,2}(0) = 8$, whereas the paper's literal formula (with denominator $\gamma_{\mu_2}(j - r(d+1))$
instead of $\gamma_{\mu_2}(j - m(d+1))$) evaluates to $16$. -/
theorem counterexample_eq_4_11_unbounded :
    let d : ℕ := 1
    let a₁ : ℚ := 1
    let a₂ : ℚ := 1
    let a₃ : ℚ := 1
    let μ₁ : ℚ := 0
    let μ₂ : ℚ := 0
    let μ₃ : ℚ := 0
    let i : ℕ := 2
    let j : ℕ := 2
    let r : ℕ := 2
    let trueCoeff : ℚ :=
      linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j (i + j - r * (d + 1))
    let paperRhsUnbounded : ℚ :=
      ((i ! : ℚ) * (j ! : ℚ) / ((i + j - r * (d + 1))! : ℚ)) *
        ∑ n ∈ Finset.range (i / (d + 1) + 1),
          ∑ m ∈ Finset.range (j / (d + 1) + 1),
            (a₁ ^ n * a₂ ^ m * (-a₃) ^ (r - m - n) /
              ((n ! : ℚ) * (m ! : ℚ) * ((r - m - n)! : ℚ))) *
            (dunklFact μ₃ (i + j - (m + n) * (d + 1)) /
              (dunklFact μ₁ (i - n * (d + 1)) * dunklFact μ₂ (j - r * (d + 1))))
    r ≤ (i + j) / (d + 1) ∧
    trueCoeff = 8 ∧
    paperRhsUnbounded = 16 ∧
    paperRhsUnbounded ≠ trueCoeff := by
  intro d a₁ a₂ a₃ μ₁ μ₂ μ₃ i j r trueCoeff paperRhsUnbounded
  have hμ0 : ∀ k : ℕ, (0 : ℚ) + (2 : ℚ)⁻¹ + (k : ℚ) ≠ 0 := fun k h ↦ by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have htrue : trueCoeff = 8 := by
    dsimp only [trueCoeff, d, a₁, a₂, a₃, μ₁, μ₂, μ₃, i, j, r]
    rw [linCoeff_gghPoly 1 1 1 1 hμ0 hμ0 hμ0 (by decide : 2 ≤ (2 + 2) / (1 + 1))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, dunklFact_zero_param]
    norm_num [Nat.factorial]
  have hpaper : paperRhsUnbounded = 16 := by
    dsimp only [paperRhsUnbounded, d, a₁, a₂, a₃, μ₁, μ₂, μ₃, i, j, r]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, dunklFact_zero_param]
    norm_num [Nat.factorial]
  refine ⟨by decide, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Even if the omitted upper bound $m + n \le r$ is restored in the Section 4.2 linearization
display, the misprinted
denominator $\gamma_{\mu_2}(j - r(d+1))$ (instead of $\gamma_{\mu_2}(j - m(d+1))$) still yields
$-18 \ne -8$ on the witness $d = 1, a_1 = a_2 = a_3 = 1, \mu_1 = \mu_2 = \mu_3 = 0,
i = j = 2, r = 1$. -/
theorem counterexample_eq_4_11_bounded :
    let d : ℕ := 1
    let a₁ : ℚ := 1
    let a₂ : ℚ := 1
    let a₃ : ℚ := 1
    let μ₁ : ℚ := 0
    let μ₂ : ℚ := 0
    let μ₃ : ℚ := 0
    let i : ℕ := 2
    let j : ℕ := 2
    let r : ℕ := 1
    let trueCoeff : ℚ :=
      linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j (i + j - r * (d + 1))
    let paperRhsBounded : ℚ :=
      ((i ! : ℚ) * (j ! : ℚ) / ((i + j - r * (d + 1))! : ℚ)) *
        ∑ n ∈ Finset.range (i / (d + 1) + 1),
          ∑ m ∈ Finset.range (j / (d + 1) + 1),
            if m + n ≤ r then
              (a₁ ^ n * a₂ ^ m * (-a₃) ^ (r - m - n) /
                ((n ! : ℚ) * (m ! : ℚ) * ((r - m - n)! : ℚ))) *
              (dunklFact μ₃ (i + j - (m + n) * (d + 1)) /
                (dunklFact μ₁ (i - n * (d + 1)) * dunklFact μ₂ (j - r * (d + 1))))
            else 0
    r ≤ (i + j) / (d + 1) ∧
    trueCoeff = -8 ∧
    paperRhsBounded = -18 ∧
    paperRhsBounded ≠ trueCoeff := by
  intro d a₁ a₂ a₃ μ₁ μ₂ μ₃ i j r trueCoeff paperRhsBounded
  have hμ0 : ∀ k : ℕ, (0 : ℚ) + (2 : ℚ)⁻¹ + (k : ℚ) ≠ 0 := fun k h ↦ by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have htrue : trueCoeff = -8 := by
    dsimp only [trueCoeff, d, a₁, a₂, a₃, μ₁, μ₂, μ₃, i, j, r]
    rw [linCoeff_gghPoly 1 1 1 1 hμ0 hμ0 hμ0 (by decide : 1 ≤ (2 + 2) / (1 + 1))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, dunklFact_zero_param]
    norm_num [Nat.factorial]
  have hpaper : paperRhsBounded = -18 := by
    dsimp only [paperRhsBounded, d, a₁, a₂, a₃, μ₁, μ₂, μ₃, i, j, r]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, dunklFact_zero_param]
    norm_num [Nat.factorial]
  refine ⟨by decide, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

end Papers.arxiv_2301_13643
