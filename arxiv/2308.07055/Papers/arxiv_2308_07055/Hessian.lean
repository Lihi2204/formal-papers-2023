module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07055.Coercivity

/-!
# Hessian Coefficients, Second Derivatives, and Cauchy Mean-Value Bounds

This module formalizes the second-order Hessian computation and `Corollary 1` from Section 3 of
Evgeny Yu. Panov, *"On solutions of an ill-posed Stefan problem"* (`arXiv:2308.07055`):

1. **Hessian coefficients**: `extCDFDeriv`, `intervalLeftCDFDeriv`,
   `intervalRightCDFDeriv`, `betaMinus` (`β_i^-`), `betaPlus` (`β_i^+`), and `gammaTerm` (`γ_i`),
   with boundary vanishing and nonnegativity `gammaTerm_nonneg`.
2. **Cauchy mean-value bounds (`Corollary 1`)**:
   `exists_betaMinus_betaPlus_eq`, `betaMinus_pos`, `betaPlus_pos`, and
   `min_kappa_lt_betaMinus_add_betaPlus`.
3. **Second Fréchet derivatives**:
   `fderiv_fderiv_stefanEnergyTerm`, `second_deriv_stefanEnergyTerm_left`,
   `second_deriv_stefanEnergyTerm_right`, `second_deriv_stefanEnergyTerm_mixed`, and the global
   energy Hessian quadratic form `fderiv_fderiv_stefanEnergy_diag`.

## Main declarations

* `Papers.arxiv_2308_07055.betaMinus`, `betaPlus`, `gammaTerm`: Hessian coefficients `β_{j+1}^-`,
  `β_j^+`, `γ_i`.
* `Papers.arxiv_2308_07055.exists_betaMinus_betaPlus_eq`,
  `Papers.arxiv_2308_07055.min_kappa_lt_betaMinus_add_betaPlus`: `Corollary 1`.
* `Papers.arxiv_2308_07055.fderiv_fderiv_stefanEnergyTerm`,
  `Papers.arxiv_2308_07055.second_deriv_stefanEnergyTerm_left`,
  `Papers.arxiv_2308_07055.second_deriv_stefanEnergyTerm_right`,
  `Papers.arxiv_2308_07055.second_deriv_stefanEnergyTerm_mixed`: second-derivative formulas.
* `Papers.arxiv_2308_07055.fderiv_fderiv_stefanEnergy_diag`: quadratic form `D²E(ξ)(v, v)`.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 3: `betaMinus`, `betaPlus`, `gammaTerm`,
  `fderiv_fderiv_stefanEnergyTerm`, `second_deriv_stefanEnergyTerm_left`,
  `second_deriv_stefanEnergyTerm_right`, `second_deriv_stefanEnergyTerm_mixed`,
  `fderiv_fderiv_stefanEnergy_diag`.
* Section 3, `Corollary 1`:
  `exists_betaMinus_betaPlus_eq`, `betaMinus_pos`, `betaPlus_pos`,
  `min_kappa_lt_betaMinus_add_betaPlus`.

## Formalization Notes

None (the proof of `Corollary 1` on line 301 cites `Lemma~\ref{lem1}` rather than `Lemma~\ref{lem2}`
as a minor cross-reference slip).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter Set
open scoped ContDiff InnerProductSpace Topology

/-! ### Hessian coefficients (13)–(14) -/

/-- Extended boundary derivative `F'(ξ_j / a)` on `Fin (n + 2)`, vanishing at `±∞`. -/
def extCDFDeriv {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) : ℝ :=
  if _h0 : j.val = 0 then 0
  else if _h1 : j.val = n + 1 then 0
  else deriv stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / a)

/-- Unfolding formula for `extCDFDeriv`. -/
theorem extCDFDeriv_def {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) :
    extCDFDeriv a ξ j =
      if _h0 : j.val = 0 then 0
      else if _h1 : j.val = n + 1 then 0
      else deriv stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / a) := rfl

@[simp]
theorem extCDFDeriv_zero {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    extCDFDeriv a ξ 0 = 0 := by simp [extCDFDeriv]

@[simp]
theorem extCDFDeriv_last {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    extCDFDeriv a ξ (Fin.last (n + 1)) = 0 := by
  simp [extCDFDeriv, Fin.last]

/-- Interior evaluation formula `extCDFDeriv a ξ j.succ.castSucc = F'(ξ_j / a)`. -/
theorem extCDFDeriv_succ_castSucc {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    extCDFDeriv a ξ j.succ.castSucc = deriv stefanCDF (ξ.ofLp j / a) := by
  rw [extCDFDeriv, dite_eq_right (by simp), dite_eq_right (by simp; omega)]
  rfl

/-- Left-endpoint Gaussian derivative `F'(ξ_{i-1} / a_i)` on phase `i : Fin (n + 1)`
(with `0` for `i = 0`). -/
def intervalLeftCDFDeriv {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  extCDFDeriv (P.a i) ξ i.castSucc

/-- Unfolding formula for `intervalLeftCDFDeriv`. -/
theorem intervalLeftCDFDeriv_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    intervalLeftCDFDeriv P ξ i = extCDFDeriv (P.a i) ξ i.castSucc := rfl

@[simp]
theorem intervalLeftCDFDeriv_zero {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    intervalLeftCDFDeriv P ξ 0 = 0 := by
  rw [intervalLeftCDFDeriv_def, Fin.castSucc_zero, extCDFDeriv_zero]

/-- Interior evaluation `intervalLeftCDFDeriv P ξ i = F'(ξ_{i-1} / a_i)` when `0 < i`. -/
theorem intervalLeftCDFDeriv_pos {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hi0 : 0 < i.val) :
    intervalLeftCDFDeriv P ξ i =
      deriv stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) := by
  rw [intervalLeftCDFDeriv_def]
  have hcast : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin n).succ.castSucc := by ext; simp; omega
  rw [hcast, extCDFDeriv_succ_castSucc]

/-- Right-endpoint Gaussian derivative `F'(ξ_i / a_i)` on phase `i : Fin (n + 1)`
(with `0` for `i = Fin.last n`). -/
def intervalRightCDFDeriv {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  extCDFDeriv (P.a i) ξ i.succ

/-- Unfolding formula for `intervalRightCDFDeriv`. -/
theorem intervalRightCDFDeriv_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    intervalRightCDFDeriv P ξ i = extCDFDeriv (P.a i) ξ i.succ := rfl

@[simp]
theorem intervalRightCDFDeriv_last {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    intervalRightCDFDeriv P ξ (Fin.last n) = 0 := by
  rw [intervalRightCDFDeriv_def, Fin.succ_last, extCDFDeriv_last]

/-- Interior evaluation `intervalRightCDFDeriv P ξ i = F'(ξ_i / a_i)` when `i < n`. -/
theorem intervalRightCDFDeriv_lt {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hin : i.val < n) :
    intervalRightCDFDeriv P ξ i = deriv stefanCDF (ξ.ofLp ⟨i.val, hin⟩ / P.a i) := by
  rw [intervalRightCDFDeriv_def]
  have hsucc : i.succ = (⟨i.val, hin⟩ : Fin n).succ.castSucc := by ext; simp
  rw [hsucc, extCDFDeriv_succ_castSucc]

/-- Coefficient `β_{j+1}^-` from at coordinate `ξ_j` (`j : Fin n`, phase `j.succ`).
-/
def betaMinus {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
    intervalLeftCDFDeriv P ξ j.succ / cdfDiff P ξ j.succ *
    (-(ξ.ofLp j / P.a j.succ / 2) -
      (intervalRightCDFDeriv P ξ j.succ - intervalLeftCDFDeriv P ξ j.succ) /
        cdfDiff P ξ j.succ)

/-- Unfolding formula for `betaMinus`. -/
theorem betaMinus_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    betaMinus P ξ j =
      P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        intervalLeftCDFDeriv P ξ j.succ / cdfDiff P ξ j.succ *
        (-(ξ.ofLp j / P.a j.succ / 2) -
          (intervalRightCDFDeriv P ξ j.succ - intervalLeftCDFDeriv P ξ j.succ) /
            cdfDiff P ξ j.succ) := rfl

/-- Coefficient `β_j^+` from at coordinate `ξ_j` (`j : Fin n`, phase `j.castSucc`).
-/
def betaPlus {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
    intervalRightCDFDeriv P ξ j.castSucc / cdfDiff P ξ j.castSucc *
    (ξ.ofLp j / P.a j.castSucc / 2 +
      (intervalRightCDFDeriv P ξ j.castSucc - intervalLeftCDFDeriv P ξ j.castSucc) /
        cdfDiff P ξ j.castSucc)

/-- Unfolding formula for `betaPlus`. -/
theorem betaPlus_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    betaPlus P ξ j =
      P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        intervalRightCDFDeriv P ξ j.castSucc / cdfDiff P ξ j.castSucc *
        (ξ.ofLp j / P.a j.castSucc / 2 +
          (intervalRightCDFDeriv P ξ j.castSucc - intervalLeftCDFDeriv P ξ j.castSucc) /
            cdfDiff P ξ j.castSucc) := rfl

/-- Off-diagonal coupling coefficient `γ_i` from– on phase
`i : Fin (n + 1)`. -/
def gammaTerm {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  P.kappa i * (P.u i.succ - P.u i.castSucc) *
    intervalLeftCDFDeriv P ξ i * intervalRightCDFDeriv P ξ i / cdfDiff P ξ i ^ 2

/-- Unfolding formula for `gammaTerm`. -/
theorem gammaTerm_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    gammaTerm P ξ i =
      P.kappa i * (P.u i.succ - P.u i.castSucc) *
        intervalLeftCDFDeriv P ξ i * intervalRightCDFDeriv P ξ i / cdfDiff P ξ i ^ 2 := rfl

@[simp]
theorem gammaTerm_zero {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    gammaTerm P ξ 0 = 0 := by
  simp [gammaTerm]

@[simp]
theorem gammaTerm_last {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    gammaTerm P ξ (Fin.last n) = 0 := by
  simp [gammaTerm]

/-- Nonnegativity `0 ≤ gammaTerm P ξ i` for every `ξ ∈ stefanDomain n` and phase `i`. -/
theorem gammaTerm_nonneg {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) : 0 ≤ gammaTerm P ξ i := by
  rw [gammaTerm_def]
  have hL : 0 ≤ intervalLeftCDFDeriv P ξ i := by
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; subst hi0; simp
    · rw [intervalLeftCDFDeriv_pos P ξ (Nat.pos_of_ne_zero h0)]
      exact (deriv_stefanCDF_pos _).le
  have hR : 0 ≤ intervalRightCDFDeriv P ξ i := by
    by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn; subst hin; simp
    · rw [intervalRightCDFDeriv_lt P ξ (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn)]
      exact (deriv_stefanCDF_pos _).le
  have hku : 0 < P.kappa i * (P.u i.succ - P.u i.castSucc) := P.kappa_mul_u_diff_pos i
  have hcd : 0 < cdfDiff P ξ i ^ 2 := sq_pos_of_pos (cdfDiff_pos P hξ i)
  positivity

/-! ### Cauchy mean-value identities and bounds (`Corollary 1`) -/

private lemma exists_betaMinus_eq {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    ∃ θ₁ > ξ.ofLp j / P.a j.succ,
      (∀ hjn : j.val + 1 < n, θ₁ < ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) ∧
      betaMinus P ξ j =
        P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.succ) / (4 * deriv stefanCDF θ₁) := by
  have hpos_succ : 0 < j.succ.val := by simp
  have hL : intervalLeftCDFDeriv P ξ j.succ = deriv stefanCDF (ξ.ofLp j / P.a j.succ) := by
    rw [intervalLeftCDFDeriv_pos P ξ hpos_succ]
    have hidx : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by ext; simp [Fin.val_succ]
    rw [hidx]
  by_cases hjn : j.val + 1 < n
  · have hsucc_lt : j.succ.val < n := by simp only [Fin.val_succ]; exact hjn
    have hcd : cdfDiff P ξ j.succ =
        stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
          stefanCDF (ξ.ofLp j / P.a j.succ) := by
      rw [cdfDiff_interior P ξ hpos_succ hsucc_lt]
      have h1 : (⟨j.succ.val, hsucc_lt⟩ : Fin n) = ⟨j.val + 1, hjn⟩ := by
        ext; simp [Fin.val_succ]
      have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by ext; simp [Fin.val_succ]
      rw [h1, h2]
    have hR : intervalRightCDFDeriv P ξ j.succ =
        deriv stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) := by
      rw [intervalRightCDFDeriv_lt P ξ hsucc_lt]
      have h1 : (⟨j.succ.val, hsucc_lt⟩ : Fin n) = ⟨j.val + 1, hjn⟩ := by
        ext; simp [Fin.val_succ]
      rw [h1]
    have hyx : ξ.ofLp j / P.a j.succ < ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ :=
      div_lt_div_of_pos_right
        (stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val)))
        (P.a_pos j.succ)
    obtain ⟨θ₁, hθ₁, hrat⟩ := exists_ratio_stefanCDF_left_eq hyx
    refine ⟨θ₁, hθ₁.1, fun _ ↦ hθ₁.2, ?_⟩
    rw [betaMinus_def, hL, hR, hcd]
    have hneg : -(ξ.ofLp j / P.a j.succ / 2) = -(ξ.ofLp j / P.a j.succ) / 2 := by ring
    rw [hneg]
    calc P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
            (stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
              stefanCDF (ξ.ofLp j / P.a j.succ)) *
            (-(ξ.ofLp j / P.a j.succ) / 2 -
              (deriv stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
                deriv stefanCDF (ξ.ofLp j / P.a j.succ)) /
                (stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
                  stefanCDF (ξ.ofLp j / P.a j.succ)))
        = P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.succ) *
            ((stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
                stefanCDF (ξ.ofLp j / P.a j.succ))⁻¹ *
              (-(ξ.ofLp j / P.a j.succ) / 2 -
                (deriv stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
                  deriv stefanCDF (ξ.ofLp j / P.a j.succ)) /
                  (stefanCDF (ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) -
                    stefanCDF (ξ.ofLp j / P.a j.succ)))) := by ring
      _ = P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.succ) * (4 * deriv stefanCDF θ₁)⁻¹ := by
          rw [hrat]
      _ = _ := by ring
  · have hjlast : j.succ = Fin.last n := by
      ext; simp only [Fin.val_succ, Fin.val_last]; have := j.isLt; omega
    have hjl : j.val + 1 = n := by
      simpa [Fin.val_succ, Fin.val_last] using congrArg Fin.val hjlast
    have hcd : cdfDiff P ξ j.succ = 1 - stefanCDF (ξ.ofLp j / P.a j.succ) := by
      rw [hjlast, cdfDiff_last]
      have hidx : (⟨n - 1, by have := P.hn; omega⟩ : Fin n) = j := by
        ext; simp only; omega
      rw [hidx, ← hjlast]
    have hR : intervalRightCDFDeriv P ξ j.succ = 0 := by
      rw [hjlast, intervalRightCDFDeriv_last]
    obtain ⟨θ₁, hθ₁, hrat⟩ := exists_ratio_stefanCDF_left_top_eq (ξ.ofLp j / P.a j.succ)
    refine ⟨θ₁, hθ₁, fun h ↦ absurd h hjn, ?_⟩
    rw [betaMinus_def, hL, hR, hcd]
    calc P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
            (1 - stefanCDF (ξ.ofLp j / P.a j.succ)) *
            (-(ξ.ofLp j / P.a j.succ / 2) -
              (0 - deriv stefanCDF (ξ.ofLp j / P.a j.succ)) /
                (1 - stefanCDF (ξ.ofLp j / P.a j.succ)))
        = P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.succ) *
            ((1 - stefanCDF (ξ.ofLp j / P.a j.succ))⁻¹ *
              (-(ξ.ofLp j / P.a j.succ) / 2 +
                deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
                  (1 - stefanCDF (ξ.ofLp j / P.a j.succ)))) := by ring
      _ = P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.succ) * (4 * deriv stefanCDF θ₁)⁻¹ := by
          rw [hrat]
      _ = _ := by ring

private lemma exists_betaPlus_eq {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    ∃ θ₂ < ξ.ofLp j / P.a j.castSucc,
      (∀ hj0 : 0 < j.val, ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc < θ₂) ∧
      betaPlus P ξ j =
        P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) / (4 * deriv stefanCDF θ₂) := by
  have hlt_cast : j.castSucc.val < n := by simp
  have hR : intervalRightCDFDeriv P ξ j.castSucc =
      deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) := by
    rw [intervalRightCDFDeriv_lt P ξ hlt_cast]
    have hidx : (⟨j.castSucc.val, hlt_cast⟩ : Fin n) = j := by ext; simp
    rw [hidx]
  by_cases hj0 : 0 < j.val
  · have hcast_pos : 0 < j.castSucc.val := by simp [hj0]
    have hcd : cdfDiff P ξ j.castSucc =
        stefanCDF (ξ.ofLp j / P.a j.castSucc) -
          stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc) := by
      rw [cdfDiff_interior P ξ hcast_pos hlt_cast]
      have h1 : (⟨j.castSucc.val, hlt_cast⟩ : Fin n) = j := by ext; simp
      have h2 : (⟨j.castSucc.val - 1, by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ := by
        ext; simp
      rw [h1, h2]
    have hL : intervalLeftCDFDeriv P ξ j.castSucc =
        deriv stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc) := by
      rw [intervalLeftCDFDeriv_pos P ξ hcast_pos]
      have h2 : (⟨j.castSucc.val - 1, by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ := by
        ext; simp
      rw [h2]
    have hyx : ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc < ξ.ofLp j / P.a j.castSucc :=
      div_lt_div_of_pos_right
        (stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (by omega)))
        (P.a_pos j.castSucc)
    obtain ⟨θ₂, hθ₂, hrat⟩ := exists_ratio_stefanCDF_right_eq hyx
    refine ⟨θ₂, hθ₂.2, fun _ ↦ hθ₂.1, ?_⟩
    rw [betaPlus_def, hL, hR, hcd]
    calc P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
            (stefanCDF (ξ.ofLp j / P.a j.castSucc) -
              stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc)) *
            (ξ.ofLp j / P.a j.castSucc / 2 +
              (deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) -
                deriv stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc)) /
                (stefanCDF (ξ.ofLp j / P.a j.castSucc) -
                  stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc)))
        = P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) *
            ((stefanCDF (ξ.ofLp j / P.a j.castSucc) -
                stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc))⁻¹ *
              (ξ.ofLp j / P.a j.castSucc / 2 +
                (deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) -
                  deriv stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc)) /
                  (stefanCDF (ξ.ofLp j / P.a j.castSucc) -
                    stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc)))) := by ring
      _ = P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) * (4 * deriv stefanCDF θ₂)⁻¹ := by
          rw [hrat]
      _ = _ := by ring
  · have hj0' : j.val = 0 := Nat.eq_zero_of_not_pos hj0
    have hjz : j.castSucc = 0 := by ext; simp [hj0']
    have hcd : cdfDiff P ξ j.castSucc = stefanCDF (ξ.ofLp j / P.a j.castSucc) := by
      rw [hjz, cdfDiff_zero]
      have hidx : (⟨0, P.hn⟩ : Fin n) = j := by ext; simp [hj0']
      rw [hidx, ← hjz]
    have hL : intervalLeftCDFDeriv P ξ j.castSucc = 0 := by
      rw [hjz, intervalLeftCDFDeriv_zero]
    obtain ⟨θ₂, hθ₂, hrat⟩ := exists_ratio_stefanCDF_right_bot_eq (ξ.ofLp j / P.a j.castSucc)
    refine ⟨θ₂, hθ₂, fun h ↦ absurd h hj0, ?_⟩
    rw [betaPlus_def, hL, hR, hcd]
    calc P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
            stefanCDF (ξ.ofLp j / P.a j.castSucc) *
            (ξ.ofLp j / P.a j.castSucc / 2 +
              (deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) - 0) /
                stefanCDF (ξ.ofLp j / P.a j.castSucc))
        = P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) *
            ((stefanCDF (ξ.ofLp j / P.a j.castSucc))⁻¹ *
              (ξ.ofLp j / P.a j.castSucc / 2 +
                deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
                  stefanCDF (ξ.ofLp j / P.a j.castSucc))) := by ring
      _ = P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) * (4 * deriv stefanCDF θ₂)⁻¹ := by
          rw [hrat]
      _ = _ := by ring

/-- **`Corollary 1`**: representation of `betaMinus P ξ j` and
`betaPlus P ξ j` via intermediate points `θ₁` and `θ₂`. -/
theorem exists_betaMinus_betaPlus_eq {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    (∃ θ₁ > ξ.ofLp j / P.a j.succ,
      (∀ hjn : j.val + 1 < n, θ₁ < ξ.ofLp ⟨j.val + 1, hjn⟩ / P.a j.succ) ∧
      betaMinus P ξ j =
        P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.succ) / (4 * deriv stefanCDF θ₁)) ∧
    (∃ θ₂ < ξ.ofLp j / P.a j.castSucc,
      (∀ hj0 : 0 < j.val, ξ.ofLp ⟨j.val - 1, by omega⟩ / P.a j.castSucc < θ₂) ∧
      betaPlus P ξ j =
        P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) / (4 * deriv stefanCDF θ₂)) :=
  ⟨exists_betaMinus_eq P hξ j, exists_betaPlus_eq P hξ j⟩

/-- Strict positivity `0 < betaMinus P ξ j` on `stefanDomain n` (`Corollary 1`). -/
theorem betaMinus_pos {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (j : Fin n) : 0 < betaMinus P ξ j := by
  obtain ⟨⟨θ₁, _, _, heq⟩, _⟩ := exists_betaMinus_betaPlus_eq P hξ j
  rw [heq]
  have hku := P.kappa_mul_u_diff_pos j.succ
  have h1 := deriv_stefanCDF_pos (ξ.ofLp j / P.a j.succ)
  have h2 := deriv_stefanCDF_pos θ₁
  positivity

/-- Strict positivity `0 < betaPlus P ξ j` on `stefanDomain n` (`Corollary 1`). -/
theorem betaPlus_pos {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (j : Fin n) : 0 < betaPlus P ξ j := by
  obtain ⟨_, ⟨θ₂, _, _, heq⟩⟩ := exists_betaMinus_betaPlus_eq P hξ j
  rw [heq]
  have hku : 0 < P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) := by
    have := P.kappa_mul_u_diff_pos j.castSucc; rwa [Fin.succ_castSucc] at this
  have h1 := deriv_stefanCDF_pos (ξ.ofLp j / P.a j.castSucc)
  have h2 := deriv_stefanCDF_pos θ₂
  positivity

/-- **`Corollary 1`**:
`(1 / 4) * min (κ_{j+1}(u_{j+2} - u_{j+1})) (κ_j(u_{j+1} - u_j)) < β_{j+1}^- + β_j^+`
for every `ξ ∈ Ω` and `j : Fin n`. -/
theorem min_kappa_lt_betaMinus_add_betaPlus {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    (1 / 4 : ℝ) * min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) <
      betaMinus P ξ j + betaPlus P ξ j := by
  obtain ⟨⟨θ₁, hθ₁, _, hbm⟩, ⟨θ₂, hθ₂, _, hbp⟩⟩ := exists_betaMinus_betaPlus_eq P hξ j
  have hbm_pos : 0 < betaMinus P ξ j := betaMinus_pos P hξ j
  have hbp_pos : 0 < betaPlus P ξ j := betaPlus_pos P hξ j
  by_cases hsign : 0 ≤ ξ.ofLp j
  · have hy_nn : 0 ≤ ξ.ofLp j / P.a j.succ := div_nonneg hsign (P.a_pos j.succ).le
    have hsq : (ξ.ofLp j / P.a j.succ) ^ 2 < θ₁ ^ 2 := by nlinarith
    have hratio : 1 < deriv stefanCDF (ξ.ofLp j / P.a j.succ) / deriv stefanCDF θ₁ := by
      rw [deriv_stefanCDF, deriv_stefanCDF,
        div_div_div_cancel_right₀ (by positivity : 2 * Real.sqrt Real.pi ≠ 0),
        one_lt_div (Real.exp_pos _), Real.exp_lt_exp]
      linarith
    have hku := P.kappa_mul_u_diff_pos j.succ
    have hbm_gt : (1 / 4 : ℝ) * (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc)) <
        betaMinus P ξ j := by
      rw [hbm]
      have hmul : P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) / 4 * 1 <
          P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) / 4 *
            (deriv stefanCDF (ξ.ofLp j / P.a j.succ) / deriv stefanCDF θ₁) :=
        mul_lt_mul_of_pos_left hratio (by positivity)
      rw [div_mul_div_comm] at hmul
      linarith
    have hmin_le : (1 / 4 : ℝ) * min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) ≤
        (1 / 4 : ℝ) * (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc)) := by
      nlinarith [min_le_left (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc))]
    linarith
  · have hx_np : ξ.ofLp j / P.a j.castSucc ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_le.mp hsign).le (P.a_pos j.castSucc).le
    have hsq : (ξ.ofLp j / P.a j.castSucc) ^ 2 < θ₂ ^ 2 := by nlinarith
    have hratio : 1 < deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) / deriv stefanCDF θ₂ := by
      rw [deriv_stefanCDF, deriv_stefanCDF,
        div_div_div_cancel_right₀ (by positivity : 2 * Real.sqrt Real.pi ≠ 0),
        one_lt_div (Real.exp_pos _), Real.exp_lt_exp]
      linarith
    have hku : 0 < P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) := by
      have := P.kappa_mul_u_diff_pos j.castSucc; rwa [Fin.succ_castSucc] at this
    have hbp_gt : (1 / 4 : ℝ) *
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) <
        betaPlus P ξ j := by
      rw [hbp]
      have hmul : P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) / 4 * 1 <
          P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) / 4 *
            (deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) / deriv stefanCDF θ₂) :=
        mul_lt_mul_of_pos_left hratio (by positivity)
      rw [div_mul_div_comm] at hmul
      linarith
    have hmin_le : (1 / 4 : ℝ) * min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) ≤
        (1 / 4 : ℝ) * (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) := by
      nlinarith [min_le_right (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc))]
    linarith

/-! ### Second Fréchet derivatives of `stefanEnergyTerm` and `stefanEnergy` -/

private def stefanTermGradRight {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if h1 : i.val < n then
    (-(P.k i * (P.u i.succ - P.u i.castSucc) * deriv stefanCDF (ξ.ofLp ⟨i.val, h1⟩ / P.a i) /
        (P.a i * cdfDiff P ξ i))) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  else 0

private def stefanTermGradLeft {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if h0 : 0 < i.val then
    (P.k i * (P.u i.succ - P.u i.castSucc) *
        deriv stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) /
        (P.a i * cdfDiff P ξ i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  else 0

private lemma hasFDerivAt_stefanEnergyTerm {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) :
    HasFDerivAt (stefanEnergyTerm P i)
      (stefanTermGradRight P ξ i + stefanTermGradLeft P ξ i) ξ := by
  have hterm_fn : stefanEnergyTerm P i = fun η ↦
      -(P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P η i)) := by
    ext η; rw [stefanEnergyTerm_def]
  rw [hterm_fn]
  have hlog := (((hasFDerivAt_cdfDiff P ξ i).log (cdfDiff_pos P hξ i).ne').const_mul
    (P.k i * (P.u i.succ - P.u i.castSucc))).neg
  refine hlog.congr_fderiv ?_
  ext v
  simp only [stefanTermGradRight, stefanTermGradLeft, FunLike.coe_neg, FunLike.coe_smul,
    FunLike.coe_sub, FunLike.coe_add, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, div_eq_mul_inv]
  by_cases h1 : i.val < n <;> by_cases h0 : 0 < i.val <;>
    simp [h1, h0] <;> ring

private def stefanTermRightCoeffDeriv {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) (h1 : i.val < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let j : Fin n := ⟨i.val, h1⟩
  have hj_cast : j.castSucc = i := by ext; simp [j]
  (betaPlus P ξ j + gammaTerm P ξ i) •
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
  (if h0 : 0 < i.val then
    gammaTerm P ξ i •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
   else 0)

private def stefanTermLeftCoeffDeriv {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) (h0 : 0 < i.val) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let j : Fin n := ⟨i.val - 1, by omega⟩
  (betaMinus P ξ j + gammaTerm P ξ i) •
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
  (if h1 : i.val < n then
    gammaTerm P ξ i •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
   else 0)

private lemma hasFDerivAt_stefanTermRightCoeff {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) (h1 : i.val < n) :
    HasFDerivAt (fun η ↦
      -(P.k i * (P.u i.succ - P.u i.castSucc) *
          deriv stefanCDF (η.ofLp ⟨i.val, h1⟩ / P.a i) / (P.a i * cdfDiff P η i)))
      (stefanTermRightCoeffDeriv P ξ i h1) ξ := by
  let j : Fin n := ⟨i.val, h1⟩
  have hj_cast : j.castSucc = i := by ext; simp [j]
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j
  have hai : 0 < P.a i := P.a_pos i
  have hcd_pos : 0 < cdfDiff P ξ i := cdfDiff_pos P hξ i
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ deriv stefanCDF (η.ofLp j / P.a i)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ cdfDiff P η i
  have hf_deriv : HasFDerivAt f
      ((-(ξ.ofLp j / P.a i / 2) * deriv stefanCDF (ξ.ofLp j / P.a i) / P.a i) • pj) ξ := by
    have hproj : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp j / P.a i)
        ((P.a i)⁻¹ • pj) ξ := by
      simpa [div_eq_mul_inv, mul_comm, pj] using (pj.hasFDerivAt.const_mul (P.a i)⁻¹)
    have hcomp := (hasDerivAt_deriv_stefanCDF (ξ.ofLp j / P.a i)).comp_hasFDerivAt ξ hproj
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, pj, smul_eq_mul]
    ring
  have hg_deriv := hasFDerivAt_cdfDiff P ξ i
  have hinv_deriv := (hasDerivAt_inv hcd_pos.ne').comp_hasFDerivAt ξ hg_deriv
  have hquot := (hf_deriv.fun_mul hinv_deriv).const_mul
    (-(P.k i * (P.u i.succ - P.u i.castSucc) / P.a i))
  have hfn_eq : (fun η ↦ -(P.k i * (P.u i.succ - P.u i.castSucc) *
      deriv stefanCDF (η.ofLp ⟨i.val, h1⟩ / P.a i) / (P.a i * cdfDiff P η i))) =
      fun η ↦ -(P.k i * (P.u i.succ - P.u i.castSucc) / P.a i) * (f η * (g η)⁻¹) := by
    ext η; dsimp only [f, g, j]; ring
  rw [hfn_eq]
  refine hquot.congr_fderiv ?_
  ext v
  have hR_eq : intervalRightCDFDeriv P ξ i = deriv stefanCDF (ξ.ofLp j / P.a i) :=
    intervalRightCDFDeriv_lt P ξ h1
  have hβ : betaPlus P ξ j = P.kappa i * (P.u i.succ - P.u i.castSucc) *
      deriv stefanCDF (ξ.ofLp j / P.a i) / cdfDiff P ξ i *
      (ξ.ofLp j / P.a i / 2 +
        (deriv stefanCDF (ξ.ofLp j / P.a i) - intervalLeftCDFDeriv P ξ i) / cdfDiff P ξ i) := by
    rw [betaPlus_def, ← Fin.succ_castSucc, hj_cast, hR_eq]
  have hγ : gammaTerm P ξ i = P.kappa i * (P.u i.succ - P.u i.castSucc) *
      intervalLeftCDFDeriv P ξ i * deriv stefanCDF (ξ.ofLp j / P.a i) / cdfDiff P ξ i ^ 2 := by
    rw [gammaTerm_def, hR_eq]
  simp only [stefanTermRightCoeffDeriv, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, pj, j]
  by_cases h0 : 0 < i.val
  · have hL_eq : intervalLeftCDFDeriv P ξ i =
        deriv stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) :=
      intervalLeftCDFDeriv_pos P ξ h0
    rw [dite_eq_left h0]
    rw [hβ, hγ, hL_eq]
    have ha_ne : P.a i ≠ 0 := hai.ne'
    have hcd_ne : cdfDiff P ξ i ≠ 0 := hcd_pos.ne'
    dsimp only [f, g, j]
    simp only [dite_eq_left h1, dite_eq_left h0, FunLike.coe_add, FunLike.coe_sub,
      FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
      Function.comp_apply, P.kappa_def]
    field_simp [ha_ne, hcd_ne]
    ring
  · have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have hL_eq : intervalLeftCDFDeriv P ξ i = 0 := by rw [hi0, intervalLeftCDFDeriv_zero]
    rw [dite_eq_right h0]
    simp only [sub_zero]
    rw [hβ, hγ, hL_eq]
    have ha_ne : P.a i ≠ 0 := hai.ne'
    have hcd_ne : cdfDiff P ξ i ≠ 0 := hcd_pos.ne'
    dsimp only [f, g, j]
    simp only [dite_eq_left h1, dite_eq_right h0, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Function.comp_apply, zero_apply,
      sub_zero, P.kappa_def]
    field_simp [ha_ne, hcd_ne]
    ring

private lemma hasFDerivAt_stefanTermLeftCoeff {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) (h0 : 0 < i.val) :
    HasFDerivAt (fun η ↦
      P.k i * (P.u i.succ - P.u i.castSucc) *
          deriv stefanCDF (η.ofLp ⟨i.val - 1, by omega⟩ / P.a i) / (P.a i * cdfDiff P η i))
      (stefanTermLeftCoeffDeriv P ξ i h0) ξ := by
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hj_succ : j.succ = i := by ext; simp [j]; omega
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j
  have hai : 0 < P.a i := P.a_pos i
  have hcd_pos : 0 < cdfDiff P ξ i := cdfDiff_pos P hξ i
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ deriv stefanCDF (η.ofLp j / P.a i)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ cdfDiff P η i
  have hf_deriv : HasFDerivAt f
      ((-(ξ.ofLp j / P.a i / 2) * deriv stefanCDF (ξ.ofLp j / P.a i) / P.a i) • pj) ξ := by
    have hproj : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp j / P.a i)
        ((P.a i)⁻¹ • pj) ξ := by
      simpa [div_eq_mul_inv, mul_comm, pj] using (pj.hasFDerivAt.const_mul (P.a i)⁻¹)
    have hcomp := (hasDerivAt_deriv_stefanCDF (ξ.ofLp j / P.a i)).comp_hasFDerivAt ξ hproj
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, pj, smul_eq_mul]
    ring
  have hg_deriv := hasFDerivAt_cdfDiff P ξ i
  have hinv_deriv := (hasDerivAt_inv hcd_pos.ne').comp_hasFDerivAt ξ hg_deriv
  have hquot := (hf_deriv.fun_mul hinv_deriv).const_mul
    (P.k i * (P.u i.succ - P.u i.castSucc) / P.a i)
  have hfn_eq : (fun η ↦ P.k i * (P.u i.succ - P.u i.castSucc) *
      deriv stefanCDF (η.ofLp ⟨i.val - 1, by omega⟩ / P.a i) / (P.a i * cdfDiff P η i)) =
      fun η ↦ (P.k i * (P.u i.succ - P.u i.castSucc) / P.a i) * (f η * (g η)⁻¹) := by
    ext η; dsimp only [f, g, j]; ring
  rw [hfn_eq]
  refine hquot.congr_fderiv ?_
  ext v
  have hL_eq : intervalLeftCDFDeriv P ξ i = deriv stefanCDF (ξ.ofLp j / P.a i) :=
    intervalLeftCDFDeriv_pos P ξ h0
  have hβ : betaMinus P ξ j = P.kappa i * (P.u i.succ - P.u i.castSucc) *
      deriv stefanCDF (ξ.ofLp j / P.a i) / cdfDiff P ξ i *
      (-(ξ.ofLp j / P.a i / 2) -
        (intervalRightCDFDeriv P ξ i - deriv stefanCDF (ξ.ofLp j / P.a i)) / cdfDiff P ξ i) := by
    rw [betaMinus_def, hj_succ, hL_eq]
  have hγ : gammaTerm P ξ i = P.kappa i * (P.u i.succ - P.u i.castSucc) *
      deriv stefanCDF (ξ.ofLp j / P.a i) * intervalRightCDFDeriv P ξ i / cdfDiff P ξ i ^ 2 := by
    rw [gammaTerm_def, hL_eq]
  simp only [stefanTermLeftCoeffDeriv, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, pj, j]
  by_cases h1 : i.val < n
  · have hR_eq : intervalRightCDFDeriv P ξ i =
        deriv stefanCDF (ξ.ofLp ⟨i.val, h1⟩ / P.a i) :=
      intervalRightCDFDeriv_lt P ξ h1
    rw [dite_eq_left h1]
    rw [hβ, hγ, hR_eq]
    have ha_ne : P.a i ≠ 0 := hai.ne'
    have hcd_ne : cdfDiff P ξ i ≠ 0 := hcd_pos.ne'
    dsimp only [f, g, j]
    simp only [dite_eq_left h1, dite_eq_left h0, FunLike.coe_add, FunLike.coe_sub,
      FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
      Function.comp_apply, P.kappa_def]
    field_simp [ha_ne, hcd_ne]
    ring
  · have hin : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    have hR_eq : intervalRightCDFDeriv P ξ i = 0 := by rw [hin, intervalRightCDFDeriv_last]
    rw [hβ, hγ, hR_eq]
    have ha_ne : P.a i ≠ 0 := hai.ne'
    have hcd_ne : cdfDiff P ξ i ≠ 0 := hcd_pos.ne'
    dsimp only [f, g, j]
    simp only [dite_eq_right h1, dite_eq_left h0, FunLike.coe_add, FunLike.coe_neg,
      FunLike.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
      Function.comp_apply, zero_apply, zero_sub, sub_zero, P.kappa_def]
    field_simp [ha_ne, hcd_ne]
    ring

private def stefanTermHessian {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (if h1 : i.val < n then
    (stefanTermRightCoeffDeriv P ξ i h1).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩)
   else 0) +
  (if h0 : 0 < i.val then
    (stefanTermLeftCoeffDeriv P ξ i h0).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩)
   else 0)

private lemma hasFDerivAt_fderiv_stefanEnergyTerm {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) :
    HasFDerivAt (fderiv ℝ (stefanEnergyTerm P i)) (stefanTermHessian P ξ i) ξ := by
  have hev : fderiv ℝ (stefanEnergyTerm P i) =ᶠ[𝓝 ξ]
      fun η ↦ stefanTermGradRight P η i + stefanTermGradLeft P η i := by
    filter_upwards [(isOpen_stefanDomain n).mem_nhds hξ] with η hη using
      (hasFDerivAt_stefanEnergyTerm P hη i).fderiv
  have hR : HasFDerivAt (fun η ↦ stefanTermGradRight P η i)
      (if h1 : i.val < n then
        (stefanTermRightCoeffDeriv P ξ i h1).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩)
       else 0) ξ := by
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1]
      have hfn : (fun η ↦ stefanTermGradRight P η i) = fun η ↦
          (-(P.k i * (P.u i.succ - P.u i.castSucc) *
              deriv stefanCDF (η.ofLp ⟨i.val, h1⟩ / P.a i) / (P.a i * cdfDiff P η i))) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩ :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        ext η v; simp [stefanTermGradRight, h1]
      rw [hfn]
      exact (hasFDerivAt_stefanTermRightCoeff P hξ i h1).smul_const _
    · rw [dite_eq_right h1]
      have hfn : (fun η ↦ stefanTermGradRight P η i) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        ext η v; simp [stefanTermGradRight, h1]
      rw [hfn]
      exact hasFDerivAt_const _ ξ
  have hL : HasFDerivAt (fun η ↦ stefanTermGradLeft P η i)
      (if h0 : 0 < i.val then
        (stefanTermLeftCoeffDeriv P ξ i h0).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩)
       else 0) ξ := by
    by_cases h0 : 0 < i.val
    · rw [dite_eq_left h0]
      have hfn : (fun η ↦ stefanTermGradLeft P η i) = fun η ↦
          (P.k i * (P.u i.succ - P.u i.castSucc) *
              deriv stefanCDF (η.ofLp ⟨i.val - 1, by omega⟩ / P.a i) / (P.a i * cdfDiff P η i)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩ :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        ext η v; simp [stefanTermGradLeft, h0]
      rw [hfn]
      exact (hasFDerivAt_stefanTermLeftCoeff P hξ i h0).smul_const _
    · rw [dite_eq_right h0]
      have hfn : (fun η ↦ stefanTermGradLeft P η i) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        ext η v; simp [stefanTermGradLeft, h0]
      rw [hfn]
      exact hasFDerivAt_const _ ξ
  exact (hR.add hL).congr_of_eventuallyEq hev

/-- Second Fréchet derivative bilinear evaluation `D² E_i(ξ)(v, w)`.
-/
theorem fderiv_fderiv_stefanEnergyTerm {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1))
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (stefanEnergyTerm P i)) ξ v w =
      (if h0 : 0 < i.val then
        (betaMinus P ξ ⟨i.val - 1, by omega⟩ + gammaTerm P ξ i) *
          v.ofLp ⟨i.val - 1, by omega⟩ * w.ofLp ⟨i.val - 1, by omega⟩
       else 0) +
      (if h1 : i.val < n then
        (betaPlus P ξ ⟨i.val, h1⟩ + gammaTerm P ξ i) *
          v.ofLp ⟨i.val, h1⟩ * w.ofLp ⟨i.val, h1⟩
       else 0) -
      (if h01 : 0 < i.val ∧ i.val < n then
        gammaTerm P ξ i *
          (v.ofLp ⟨i.val - 1, by omega⟩ * w.ofLp ⟨i.val, h01.2⟩ +
            v.ofLp ⟨i.val, h01.2⟩ * w.ofLp ⟨i.val - 1, by omega⟩)
       else 0) := by
  rw [(hasFDerivAt_fderiv_stefanEnergyTerm P hξ i).fderiv]
  simp only [stefanTermHessian, add_apply]
  by_cases h1 : i.val < n <;> by_cases h0 : 0 < i.val
  · have h01 : 0 < i.val ∧ i.val < n := ⟨h0, h1⟩
    rw [dite_eq_left h1, dite_eq_left h0, dite_eq_left h0, dite_eq_left h1, dite_eq_left h01]
    simp only [ContinuousLinearMap.smulRight_apply, stefanTermRightCoeffDeriv,
      stefanTermLeftCoeffDeriv, dite_eq_left h0, dite_eq_left h1, FunLike.coe_sub,
      FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
    rw [dite_eq_left h1, dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_right h01]
    simp only [ContinuousLinearMap.smulRight_apply, stefanTermRightCoeffDeriv,
      dite_eq_right h0, zero_apply, sub_zero, FunLike.coe_smul,
      Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, zero_add]
    ring
  · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
    rw [dite_eq_right h1, dite_eq_left h0, dite_eq_left h0, dite_eq_right h1, dite_eq_right h01]
    simp only [ContinuousLinearMap.smulRight_apply, stefanTermLeftCoeffDeriv,
      dite_eq_right h1, zero_apply, sub_zero, FunLike.coe_smul,
      Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, add_zero]
    ring
  · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
    rw [dite_eq_right h1, dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h01]
    simp

/-- Diagonal second derivative: `∂²E_{j+1}/∂ξ_j² = β_{j+1}^- + γ_{j+1}`. -/
theorem second_deriv_stefanEnergyTerm_left {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    fderiv ℝ (fderiv ℝ (stefanEnergyTerm P j.succ)) ξ
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      betaMinus P ξ j + gammaTerm P ξ j.succ := by
  rw [fderiv_fderiv_stefanEnergyTerm P hξ j.succ]
  have h0 : 0 < j.succ.val := by simp
  rw [dite_eq_left h0]
  have hidx : (⟨j.succ.val - 1, by simp [Fin.val_succ]⟩ : Fin n) = j := by
    ext; simp [Fin.val_succ]
  rw [hidx]
  simp only [PiLp.ofLp_single, Pi.single_eq_same, mul_one]
  by_cases h1 : j.succ.val < n
  · have h01 : 0 < j.succ.val ∧ j.succ.val < n := ⟨h0, h1⟩
    rw [dite_eq_left h1, dite_eq_left h01]
    simp [Fin.ext_iff]
  · have h01 : ¬ (0 < j.succ.val ∧ j.succ.val < n) := by omega
    rw [dite_eq_right h1, dite_eq_right h01]
    ring

/-- Diagonal second derivative: `∂²E_j/∂ξ_j² = β_j^+ + γ_j`. -/
theorem second_deriv_stefanEnergyTerm_right {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    fderiv ℝ (fderiv ℝ (stefanEnergyTerm P j.castSucc)) ξ
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      betaPlus P ξ j + gammaTerm P ξ j.castSucc := by
  rw [fderiv_fderiv_stefanEnergyTerm P hξ j.castSucc]
  have h1 : j.castSucc.val < n := by simp
  rw [dite_eq_left h1]
  have hidx : (⟨j.castSucc.val, h1⟩ : Fin n) = j := by ext; simp
  rw [hidx]
  simp only [PiLp.ofLp_single, Pi.single_eq_same, mul_one]
  by_cases h0 : 0 < j.castSucc.val
  · have h01 : 0 < j.castSucc.val ∧ j.castSucc.val < n := ⟨h0, h1⟩
    have hj0 : 0 < j.val := by simpa [Fin.val_castSucc] using h0
    rw [dite_eq_left h0, dite_eq_left h01]
    simp [Fin.ext_iff, Nat.ne_of_lt (Nat.sub_lt hj0 zero_lt_one)]
  · have h01 : ¬ (0 < j.castSucc.val ∧ j.castSucc.val < n) := by omega
    rw [dite_eq_right h0, dite_eq_right h01]
    ring

/-- Off-diagonal mixed second derivative: `∂²E_i/∂ξ_{i-1}∂ξ_i = -γ_i`. -/
theorem second_deriv_stefanEnergyTerm_mixed {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (k : Fin (n - 1)) :
    let i : Fin (n + 1) := ⟨k.val + 1, by omega⟩
    let j₁ : Fin n := ⟨k.val, by omega⟩
    let j₂ : Fin n := ⟨k.val + 1, by omega⟩
    fderiv ℝ (fderiv ℝ (stefanEnergyTerm P i)) ξ
        (EuclideanSpace.single j₁ 1) (EuclideanSpace.single j₂ 1) =
      -gammaTerm P ξ i := by
  intro i j₁ j₂
  rw [fderiv_fderiv_stefanEnergyTerm P hξ i]
  have h0 : 0 < i.val := by simp [i]
  have h1 : i.val < n := by simp [i]; omega
  have h01 : 0 < i.val ∧ i.val < n := ⟨h0, h1⟩
  rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h01]
  have idx1 : (⟨i.val - 1, by omega⟩ : Fin n) = j₁ := by ext; simp [i, j₁]
  have idx2 : (⟨i.val, h1⟩ : Fin n) = j₂ := by ext; simp [i, j₂]
  have hne : j₁ ≠ j₂ := by intro heq; have := congrArg Fin.val heq; simp [j₁, j₂] at this
  rw [idx1, idx2]
  simp [hne, hne.symm]

private lemma contDiffAt_stefanEnergyTerm {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) :
    ContDiffAt ℝ 2 (stefanEnergyTerm P i) ξ := by
  have hcd : ContDiffOn ℝ 2 (stefanEnergyTerm P i) (stefanDomain n) := by
    rw [funext (stefanEnergyTerm_def P i)]
    refine ContDiffOn.neg (contDiffOn_const.mul fun η hη ↦ ?_)
    exact (contDiffOn_cdfDiff P i η hη).log (cdfDiff_pos P hη i).ne'
  exact hcd.contDiffAt ((isOpen_stefanDomain n).mem_nhds hξ)

private lemma hasFDerivAt_stefanEnergyQuadTerm {n : ℕ} (P : StefanParams n)
    (η : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ P.d j * y.ofLp j ^ 2 / 4)
      ((P.d j * η.ofLp j / 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) η := by
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j ^ 2)
      ((2 * η.ofLp j) • pj) η := by
    simpa [pj] using (pj.hasFDerivAt.pow 2)
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ P.d j * (4 : ℝ)⁻¹ * y.ofLp j ^ 2)
      ((P.d j * (4 : ℝ)⁻¹) • ((2 * η.ofLp j) • pj)) η :=
    hp.const_mul (P.d j * (4 : ℝ)⁻¹)
  have hfeq : (fun y : EuclideanSpace ℝ (Fin n) ↦ P.d j * y.ofLp j ^ 2 / 4) =
      fun y ↦ P.d j * (4 : ℝ)⁻¹ * y.ofLp j ^ 2 := by
    ext y; ring
  rw [hfeq]
  refine hd.congr_fderiv ?_
  ext w
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, pj]
  ring

private lemma hasFDerivAt_fderiv_stefanEnergyQuad {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fderiv ℝ fun η : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, P.d j * η.ofLp j ^ 2 / 4)
      (∑ j : Fin n,
        ((P.d j / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) ξ := by
  have hQ_fderiv : ∀ η : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, P.d j * y.ofLp j ^ 2 / 4) η =
        ∑ j : Fin n, (P.d j * η.ofLp j / 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun η ↦
    (HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_stefanEnergyQuadTerm P η j).fderiv
  rw [funext hQ_fderiv]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hc : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ P.d j * η.ofLp j / 2)
      ((P.d j / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ξ := by
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j
    have hfn : (fun η : EuclideanSpace ℝ (Fin n) ↦ P.d j * η.ofLp j / 2) =
        fun η ↦ (P.d j / 2) * pj η := by
      ext η; simp only [pj, PiLp.proj_apply]; ring
    rw [hfn]
    exact pj.hasFDerivAt.const_mul (P.d j / 2)
  exact hc.smul_const _

private lemma hasFDerivAt_fderiv_stefanEnergy {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) :
    HasFDerivAt (fderiv ℝ (stefanEnergy P))
      ((∑ i : Fin (n + 1), stefanTermHessian P ξ i) +
        ∑ j : Fin n,
          ((P.d j / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) ξ := by
  have hsum_terms_hess : HasFDerivAt
      (fderiv ℝ fun η : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin (n + 1), stefanEnergyTerm P i η)
      (∑ i : Fin (n + 1), stefanTermHessian P ξ i) ξ := by
    have hev : (fderiv ℝ fun η ↦ ∑ i : Fin (n + 1), stefanEnergyTerm P i η) =ᶠ[𝓝 ξ]
        fun η ↦ ∑ i : Fin (n + 1), fderiv ℝ (stefanEnergyTerm P i) η := by
      filter_upwards [(isOpen_stefanDomain n).mem_nhds hξ] with η hη
      exact (HasFDerivAt.fun_sum fun i _ ↦
        ((contDiffAt_stefanEnergyTerm P hη i).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    exact (HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_fderiv_stefanEnergyTerm P hξ i).congr_of_eventuallyEq hev
  have hev : fderiv ℝ (stefanEnergy P) =ᶠ[𝓝 ξ] fun η ↦
      (fderiv ℝ fun y ↦ ∑ i : Fin (n + 1), stefanEnergyTerm P i y) η +
      (fderiv ℝ fun y ↦ ∑ j : Fin n, P.d j * y.ofLp j ^ 2 / 4) η := by
    filter_upwards [(isOpen_stefanDomain n).mem_nhds hξ] with η hη
    have h1 : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin (n + 1), stefanEnergyTerm P i y) η :=
      DifferentiableAt.fun_sum fun i _ ↦
        (contDiffAt_stefanEnergyTerm P hη i).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, P.d j * y.ofLp j ^ 2 / 4) η :=
      DifferentiableAt.fun_sum fun j _ ↦ (hasFDerivAt_stefanEnergyQuadTerm P η j).differentiableAt
    rw [funext (stefanEnergy_eq_sum_terms P)]
    exact fderiv_add h1 h2
  exact (hsum_terms_hess.add (hasFDerivAt_fderiv_stefanEnergyQuad P ξ)).congr_of_eventuallyEq hev

private lemma sum_gammaTerm_interior {n : ℕ} (P : StefanParams n)
    (ξ v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin (n + 1),
      if h01 : 0 < i.val ∧ i.val < n then
        gammaTerm P ξ i * (v.ofLp ⟨i.val, h01.2⟩ - v.ofLp ⟨i.val - 1, by omega⟩) ^ 2
      else 0) =
      ∑ k : Fin (n - 1), gammaTerm P ξ ⟨k.val + 1, by have := k.isLt; omega⟩ *
        (v.ofLp ⟨k.val + 1, by have := k.isLt; omega⟩ -
          v.ofLp ⟨k.val, by have := k.isLt; omega⟩) ^ 2 := by
  let g : Fin (n + 1) → ℝ := fun i ↦
    if h01 : 0 < i.val ∧ i.val < n then
      gammaTerm P ξ i * (v.ofLp ⟨i.val, h01.2⟩ - v.ofLp ⟨i.val - 1, by omega⟩) ^ 2
    else 0
  have hfilt : ∑ i : Fin (n + 1), g i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 0 < i.val ∧ i.val < n), g i := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
      (fun i : Fin (n + 1) ↦ 0 < i.val ∧ i.val < n) g
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬(0 < i.val ∧ i.val < n)),
        g i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      exact dite_eq_right hi.2
    linarith
  rw [show (∑ i : Fin (n + 1),
      if h01 : 0 < i.val ∧ i.val < n then
        gammaTerm P ξ i * (v.ofLp ⟨i.val, h01.2⟩ - v.ofLp ⟨i.val - 1, by omega⟩) ^ 2
      else 0) = ∑ i : Fin (n + 1), g i from rfl, hfilt]
  let iMap : Fin (n - 1) → Fin (n + 1) :=
    fun k ↦ ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩
  let jMap : (i : Fin (n + 1)) →
      i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 0 < i.val ∧ i.val < n) → Fin (n - 1) :=
    fun i hi ↦ ⟨i.val - 1, Nat.sub_lt_sub_right ((Finset.mem_filter.mp hi).2.1)
      ((Finset.mem_filter.mp hi).2.2)⟩
  refine (Finset.sum_bij'
    (fun k _ ↦ iMap k)
    jMap
    (fun k _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iMap]
      exact ⟨Nat.succ_pos _, Nat.add_lt_of_lt_sub k.isLt⟩)
    (fun i hi ↦ Finset.mem_univ _)
    (fun k _ ↦ by ext; simp [iMap, jMap])
    (fun i hi ↦ by
      ext; have h := (Finset.mem_filter.mp hi).2; simp only [iMap, jMap]; omega)
    (fun k _ ↦ ?_)).symm
  have h01 : 0 < (iMap k).val ∧ (iMap k).val < n :=
    ⟨Nat.succ_pos _, Nat.add_lt_of_lt_sub k.isLt⟩
  dsimp only [g]
  rw [dite_eq_left h01]
  have h1 : (⟨(iMap k).val, h01.2⟩ : Fin n) = ⟨k.val + 1, by have := k.isLt; omega⟩ := rfl
  have h2 : (⟨(iMap k).val - 1, by omega⟩ : Fin n) = ⟨k.val, by have := k.isLt; omega⟩ := by
    ext; simp [iMap]
  rw [h1, h2]

private lemma sum_stefanTermHessian_diag {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin (n + 1), stefanTermHessian P ξ i v v) =
      (∑ j : Fin n, betaMinus P ξ j * v.ofLp j ^ 2) +
      (∑ j : Fin n, betaPlus P ξ j * v.ofLp j ^ 2) +
      ∑ k : Fin (n - 1), gammaTerm P ξ ⟨k.val + 1, by omega⟩ *
        (v.ofLp ⟨k.val + 1, by omega⟩ - v.ofLp ⟨k.val, by omega⟩) ^ 2 := by
  have hterm_sum : (∑ i : Fin (n + 1), stefanTermHessian P ξ i v v) =
      ∑ i : Fin (n + 1),
        ((if h0 : 0 < i.val then
            betaMinus P ξ ⟨i.val - 1, by omega⟩ * v.ofLp ⟨i.val - 1, by omega⟩ ^ 2
          else 0) +
         (if h1 : i.val < n then
            betaPlus P ξ ⟨i.val, h1⟩ * v.ofLp ⟨i.val, h1⟩ ^ 2
          else 0) +
         (if h01 : 0 < i.val ∧ i.val < n then
            gammaTerm P ξ i *
              (v.ofLp ⟨i.val, h01.2⟩ - v.ofLp ⟨i.val - 1, by omega⟩) ^ 2
          else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd := fderiv_fderiv_stefanEnergyTerm P hξ i v v
    rw [(hasFDerivAt_fderiv_stefanEnergyTerm P hξ i).fderiv] at hfd
    rw [hfd]
    by_cases h0 : 0 < i.val <;> by_cases h1 : i.val < n
    · have h01 : 0 < i.val ∧ i.val < n := ⟨h0, h1⟩; split_ifs; ring
    · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
      have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      have hg0 : gammaTerm P ξ i = 0 := by rw [hi, gammaTerm_last]
      split_ifs; rw [hg0]; ring
    · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hg0 : gammaTerm P ξ i = 0 := by rw [hi, gammaTerm_zero]
      split_ifs; rw [hg0]; ring
    · have h01 : ¬ (0 < i.val ∧ i.val < n) := by omega
      split_ifs; ring
  have hbm_sum : (∑ i : Fin (n + 1),
      if h0 : 0 < i.val then
        betaMinus P ξ ⟨i.val - 1, by omega⟩ * v.ofLp ⟨i.val - 1, by omega⟩ ^ 2
      else 0) = ∑ j : Fin n, betaMinus P ξ j * v.ofLp j ^ 2 := by
    rw [Fin.sum_univ_succ (n := n)]
    have h0 : (if h : 0 < (0 : Fin (n + 1)).val then
        betaMinus P ξ ⟨(0 : Fin (n + 1)).val - 1, by omega⟩ *
          v.ofLp ⟨(0 : Fin (n + 1)).val - 1, by omega⟩ ^ 2
      else 0) = 0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left (by simp : 0 < j.succ.val)]
    have hj : (⟨j.succ.val - 1, by simp [Fin.val_succ]⟩ : Fin n) = j := by
      ext; simp [Fin.val_succ]
    rw [hj]
  have hbp_sum : (∑ i : Fin (n + 1),
      if h1 : i.val < n then
        betaPlus P ξ ⟨i.val, h1⟩ * v.ofLp ⟨i.val, h1⟩ ^ 2
      else 0) = ∑ j : Fin n, betaPlus P ξ j * v.ofLp j ^ 2 := by
    rw [Fin.sum_univ_castSucc (n := n)]
    have hl : (if h1 : (Fin.last n : Fin (n + 1)).val < n then
        betaPlus P ξ ⟨(Fin.last n : Fin (n + 1)).val, h1⟩ *
          v.ofLp ⟨(Fin.last n : Fin (n + 1)).val, h1⟩ ^ 2
      else 0) = 0 := by simp
    rw [hl, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left (by simp : j.castSucc.val < n)]
    have hj : (⟨j.castSucc.val, by simp⟩ : Fin n) = j := by ext; simp
    rw [hj]
  rw [hterm_sum]
  simp only [Finset.sum_add_distrib]
  rw [hbm_sum, hbp_sum, sum_gammaTerm_interior P ξ v]

/-- Explicit quadratic form of the Hessian `D²E(ξ)(v, v)` on `stefanDomain n`. -/
theorem fderiv_fderiv_stefanEnergy_diag {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (stefanEnergy P)) ξ v v =
      (∑ j : Fin n, (P.d j / 2 + betaMinus P ξ j + betaPlus P ξ j) * v.ofLp j ^ 2) +
        ∑ k : Fin (n - 1), gammaTerm P ξ ⟨k.val + 1, by omega⟩ *
          (v.ofLp ⟨k.val + 1, by omega⟩ - v.ofLp ⟨k.val, by omega⟩) ^ 2 := by
  rw [(hasFDerivAt_fderiv_stefanEnergy P hξ).fderiv]
  simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [sum_stefanTermHessian_diag P hξ v]
  have hcomb : (∑ j : Fin n, betaMinus P ξ j * v.ofLp j ^ 2) +
        (∑ j : Fin n, betaPlus P ξ j * v.ofLp j ^ 2) +
        (∑ j : Fin n, P.d j / 2 * v.ofLp j * v.ofLp j) =
      ∑ j : Fin n, (P.d j / 2 + betaMinus P ξ j + betaPlus P ξ j) * v.ofLp j ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith [hcomb]

end Papers.arxiv_2308_07055

end
