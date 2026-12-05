module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04010.Identities

import Mathlib.Tactic.FinCases

/-!
# Strong Transposed Poisson $n$-Lie Algebras (Section 2 of arXiv:2312.04010v1)

Formalization of Definition 2.4, Remark 2.5, and Proposition 2.6 in Section 2 of Junyuan Huang,
Xueqing Chen, Zhiqi Chen, and Ming Ding, *On a conjecture of transposed Poisson $n$-Lie algebras*
(`arXiv:2312.04010v1`):

* Strong transposed Poisson $n$-Lie algebras (`IsStrongTransposedPoissonNLie`, `def2.4`).
* Binary (`n = 2`) skew-symmetric reformulation and automatic strongness (Remark 2.5).
* Strong difference identity (Proposition 2.6).

## Main declarations

* `Papers.arxiv_2312_04010.IsStrongTransposedPoissonNLie`
* `Papers.arxiv_2312_04010.def2_4_isStrongTransposedPoissonNLie`
* `Papers.arxiv_2312_04010.remark2_5_binary_strong_iff`
* `Papers.arxiv_2312_04010.remark2_5_binary_isStrong`
* `Papers.arxiv_2312_04010.prop2_8_strong_diff_eq`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 426--454):
* `\label{def2.4}` (Definition 2.4; `\label{(strong)}`): `IsStrongTransposedPoissonNLie`,
  `def2_4_isStrongTransposedPoissonNLie`.
* Remark 2.5 (lines 437--439): `remark2_5_binary_strong_iff`, `remark2_5_binary_isStrong`.
* `\label{2.8}` (Proposition 2.6; `\label{(strong1)}`): `prop2_8_strong_diff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma removeNth_zero_cons {L : Type*} {k : ℕ} (a : L) (v : Fin k → L) :
    (0 : Fin (k + 1)).removeNth (Fin.cons a v : Fin (k + 1) → L) = v := by
  ext i; simp [Fin.removeNth_apply]

private lemma removeNth_succ_cons {L : Type*} {k : ℕ} (i : Fin (k + 1)) (a : L)
    (v : Fin (k + 1) → L) :
    i.succ.removeNth (Fin.cons a v : Fin (k + 2) → L) =
      (Fin.cons a (i.removeNth v) : Fin (k + 1) → L) := by
  ext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r' => simp [Fin.removeNth_apply]

end Helpers

section Definitions

variable {R L : Type*} [CommRing R] [NonUnitalCommRing L] [Module R L]

/-- A transposed Poisson `(m + 2)`-Lie bracket `μ` is *strong* if for all `h, y₁, y₂ : L` and
`x : Fin (m + 1) → L`, `y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x)` plus
`∑ i, (-1)^i • (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x))))` equals `0`. -/
@[expose] def IsStrongTransposedPoissonNLie {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) : Prop :=
  μ.IsTransposedPoissonNLie ∧
    ∀ (h y₁ y₂ : L) (x : Fin (m + 1) → L),
      y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x) +
          ∑ i : Fin (m + 1),
            (-1 : ℤ) ^ (i : ℕ) •
              (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0

/-- Definitional unfolding of `IsStrongTransposedPoissonNLie`. -/
theorem isStrongTransposedPoissonNLie_def {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) :
    IsStrongTransposedPoissonNLie μ =
      (μ.IsTransposedPoissonNLie ∧
        ∀ (h y₁ y₂ : L) (x : Fin (m + 1) → L),
          y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x) +
              ∑ i : Fin (m + 1),
                (-1 : ℤ) ^ (i : ℕ) •
                  (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0) :=
  rfl

/-- Characterization of `IsStrongTransposedPoissonNLie`. -/
@[simp, grind =] theorem isStrongTransposedPoissonNLie_iff {m : ℕ}
    {μ : L [⋀^Fin (m + 2)]→ₗ[R] L} :
    IsStrongTransposedPoissonNLie μ ↔
      μ.IsTransposedPoissonNLie ∧
        ∀ (h y₁ y₂ : L) (x : Fin (m + 1) → L),
          y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x) +
              ∑ i : Fin (m + 1),
                (-1 : ℤ) ^ (i : ℕ) •
                  (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 :=
  Iff.rfl

/-- Underlying transposed Poisson `(m + 2)`-Lie property of a strong bracket. -/
theorem IsStrongTransposedPoissonNLie.isTransposedPoissonNLie {m : ℕ}
    {μ : L [⋀^Fin (m + 2)]→ₗ[R] L} (hμ : IsStrongTransposedPoissonNLie μ) :
    μ.IsTransposedPoissonNLie :=
  hμ.1

/-- Strong compatibility condition extracted from `IsStrongTransposedPoissonNLie`. -/
theorem IsStrongTransposedPoissonNLie.strong {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    (hμ : IsStrongTransposedPoissonNLie μ) (h y₁ y₂ : L) (x : Fin (m + 1) → L) :
    y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x) +
        ∑ i : Fin (m + 1),
          (-1 : ℤ) ^ (i : ℕ) •
            (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 :=
  hμ.2 h y₁ y₂ x

/-- The zero alternating map is a strong transposed Poisson `(m + 2)`-Lie bracket. -/
theorem isStrongTransposedPoissonNLie_zero {m : ℕ} :
    IsStrongTransposedPoissonNLie (0 : L [⋀^Fin (m + 2)]→ₗ[R] L) :=
  ⟨AlternatingMap.isTransposedPoissonNLie_zero, fun _ _ _ _ ↦ by simp⟩

end Definitions

section PaperStatements

variable {K L : Type*} [Field K] [NonUnitalCommRing L] [Module K L]

/-- Strong transposed Poisson `(m + 2)`-Lie algebra condition (`n = m + 2 ≥ 2`): `μ` is a
transposed Poisson `(m + 2)`-Lie bracket satisfying the strong compatibility identity. -/
theorem def2_4_isStrongTransposedPoissonNLie {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) :
    IsStrongTransposedPoissonNLie μ ↔
      μ.IsTransposedPoissonNLie ∧
        ∀ (h y₁ y₂ : L) (x : Fin (m + 1) → L),
          y₁ * μ (Fin.cons (h * y₂) x) - y₂ * μ (Fin.cons (h * y₁) x) +
              ∑ i : Fin (m + 1),
                (-1 : ℤ) ^ (i : ℕ) •
                  (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 :=
  isStrongTransposedPoissonNLie_iff

/-- Binary (`n = 2`, `m = 0`) equivalence for the strong transposed Poisson condition in the exact
skew-symmetric form `y₁ * μ ![h * y₂, x₁] + y₂ * μ ![x₁, h * y₁] + h * x₁ * μ ![y₁, y₂] = 0`. -/
theorem remark2_5_binary_strong_iff (μ : L [⋀^Fin 2]→ₗ[K] L) :
    IsStrongTransposedPoissonNLie μ ↔
      μ.IsTransposedPoissonNLie ∧
        ∀ h y₁ y₂ x₁ : L,
          y₁ * μ ![h * y₂, x₁] + y₂ * μ ![x₁, h * y₁] + h * x₁ * μ ![y₁, y₂] = 0 := by
  rw [def2_4_isStrongTransposedPoissonNLie]
  refine and_congr Iff.rfl ?_
  have hskew : ∀ a b : L, μ ![a, b] = -μ ![b, a] := fun a b ↦ by
    simpa [AlternatingMap.toBilinear_apply] using μ.toBilinear_skew a b
  constructor
  · intro hstr h y₁ y₂ x₁
    have hs := hstr h y₁ y₂ ![x₁]
    rw [Fin.sum_univ_one] at hs
    have h0 : Fin.cons (h * y₂) ![x₁] = ![h * y₂, x₁] := by ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (h * y₁) ![x₁] = ![h * y₁, x₁] := by ext i; fin_cases i <;> rfl
    have h2 : Fin.cons y₁ (Fin.cons y₂ ((0 : Fin 1).removeNth ![x₁])) = ![y₁, y₂] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2] at hs
    simp only [Fin.val_zero, pow_zero, one_smul] at hs
    rw [hskew x₁ (h * y₁), mul_neg, ← sub_eq_add_neg]
    exact hs
  · intro hbin h y₁ y₂ x
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx, Fin.sum_univ_one]
    have h0 : Fin.cons (h * y₂) ![x 0] = ![h * y₂, x 0] := by ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (h * y₁) ![x 0] = ![h * y₁, x 0] := by ext i; fin_cases i <;> rfl
    have h2 : Fin.cons y₁ (Fin.cons y₂ ((0 : Fin 1).removeNth ![x 0])) = ![y₁, y₂] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hb := hbin h y₁ y₂ (x 0)
    rwa [hskew (x 0) (h * y₁), mul_neg, ← sub_eq_add_neg] at hb

variable [CharZero K]

/-- Every transposed Poisson `2`-Lie algebra over a characteristic-zero field `K` is automatically
strong and satisfies `y₁ * μ ![h * y₂, x₁] + y₂ * μ ![x₁, h * y₁] + h * x₁ * μ ![y₁, y₂] = 0`. -/
theorem remark2_5_binary_isStrong {μ : L [⋀^Fin 2]→ₗ[K] L} (hμ : μ.IsTransposedPoissonNLie) :
    IsStrongTransposedPoissonNLie μ ∧
      ∀ h y₁ y₂ x₁ : L,
        y₁ * μ ![h * y₂, x₁] + y₂ * μ ![x₁, h * y₁] + h * x₁ * μ ![y₁, y₂] = 0 := by
  have hinv : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hs : IsStrongTransposedPoissonNLie μ := by
    refine ⟨hμ, fun h y₁ y₂ x ↦ ?_⟩
    have hTP : μ.toBilinear.IsTransposedPoissonBracket :=
      (AlternatingMap.isTransposedPoissonNLie_iff_isTransposedPoissonBracket μ).mp hμ
    rw [Fin.sum_univ_one]
    have h0 : Fin.cons (h * y₂) x = ![h * y₂, x 0] := by ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (h * y₁) x = ![h * y₁, x 0] := by ext i; fin_cases i <;> rfl
    have h2 : Fin.cons y₁ (Fin.cons y₂ ((0 : Fin 1).removeNth x)) = ![y₁, y₂] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
    simp only [Fin.val_zero, pow_zero, one_smul]
    change y₁ * μ.toBilinear (h * y₂) (x 0) - y₂ * μ.toBilinear (h * y₁) (x 0) +
        h * x 0 * μ.toBilinear y₁ y₂ = 0
    have hcyc := hTP.cyclic_mul_apply y₁ y₂ (x 0)
    have htl1 := hTP.transposedLeibniz y₂ (x 0) h
    have htl2 := hTP.transposedLeibniz (x 0) y₁ h
    have hsum :
        (2 : ℕ) • (h * (y₁ * μ.toBilinear y₂ (x 0) + y₂ * μ.toBilinear (x 0) y₁ +
          x 0 * μ.toBilinear y₁ y₂)) = 0 := by
      rw [hcyc, mul_zero, smul_zero]
    have h2y₁ : (2 : ℕ) • (y₁ * (h * μ.toBilinear y₂ (x 0))) =
        y₁ * μ.toBilinear (h * y₂) (x 0) + y₁ * μ.toBilinear y₂ (h * x 0) := by
      rw [← mul_smul_comm, htl1, mul_add]
    have h2y₂ : (2 : ℕ) • (y₂ * (h * μ.toBilinear (x 0) y₁)) =
        y₂ * μ.toBilinear (h * x 0) y₁ + y₂ * μ.toBilinear (x 0) (h * y₁) := by
      rw [← mul_smul_comm, htl2, mul_add]
    have hcyc2 := hTP.cyclic_mul_apply y₁ y₂ (h * x 0)
    have hskew : μ.toBilinear (x 0) (h * y₁) = -μ.toBilinear (h * y₁) (x 0) :=
      hTP.skew (x 0) (h * y₁)
    have hcomb :
        y₁ * μ.toBilinear (h * y₂) (x 0) - y₂ * μ.toBilinear (h * y₁) (x 0) +
            h * x 0 * μ.toBilinear y₁ y₂ =
          (2 : ℕ) • (h * (y₁ * μ.toBilinear y₂ (x 0) + y₂ * μ.toBilinear (x 0) y₁ +
            x 0 * μ.toBilinear y₁ y₂)) -
            (y₁ * μ.toBilinear y₂ (h * x 0) + y₂ * μ.toBilinear (h * x 0) y₁ +
              h * x 0 * μ.toBilinear y₁ y₂) := by
      rw [mul_add, mul_add, smul_add, smul_add, mul_left_comm h y₁, mul_left_comm h y₂,
        h2y₁, h2y₂, hskew, two_nsmul]
      simp only [mul_neg, mul_assoc]
      abel
    rw [hcomb, hsum, hcyc2, sub_zero]
  exact ⟨hs, ((remark2_5_binary_strong_iff μ).mp hs).2⟩

/-- Strong transposed Poisson difference identity: for any strong transposed Poisson
`(m + 2)`-Lie algebra over a characteristic-zero field `K`,
`y₁ * μ (Fin.cons (h * y₂) x) - h * y₁ * μ (Fin.cons y₂ x) =
y₂ * μ (Fin.cons (h * y₁) x) - h * y₂ * μ (Fin.cons y₁ x)`. -/
theorem prop2_8_strong_diff_eq {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : IsStrongTransposedPoissonNLie μ) (h y₁ y₂ : L) (x : Fin (m + 1) → L) :
    y₁ * μ (Fin.cons (h * y₂) x) - h * y₁ * μ (Fin.cons y₂ x) =
      y₂ * μ (Fin.cons (h * y₁) x) - h * y₂ * μ (Fin.cons y₁ x) := by
  have hnp1 := thm2_4_identity_np1 hμ.isTransposedPoissonNLie (Fin.cons y₁ (Fin.cons y₂ x))
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hnp1
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
    Fin.val_succ, Fin.cons_succ, removeNth_succ_cons] at hnp1
  have hnp1' :
      y₁ * μ (Fin.cons y₂ x) - y₂ * μ (Fin.cons y₁ x) +
        ∑ i : Fin (m + 1),
          (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 := by
    calc
      y₁ * μ (Fin.cons y₂ x) - y₂ * μ (Fin.cons y₁ x) +
          ∑ i : Fin (m + 1),
            (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x))))
          = y₁ * μ (Fin.cons y₂ x) +
              ((-1 : ℤ) ^ (0 + 1) • (y₂ * μ (Fin.cons y₁ x)) +
                ∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + 1 + 1) •
                  (x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x))))) := by
            simp only [pow_add, pow_zero, pow_one, mul_neg, mul_one, neg_one_smul,
              neg_neg, sub_eq_add_neg, add_assoc]
      _ = 0 := hnp1
  have hscaled :
      h * y₁ * μ (Fin.cons y₂ x) - h * y₂ * μ (Fin.cons y₁ x) +
        ∑ i : Fin (m + 1),
          (-1 : ℤ) ^ (i : ℕ) • (h * x i * μ (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 := by
    have hmul := congrArg (h * ·) hnp1'
    rw [mul_zero, mul_add, mul_sub, Finset.mul_sum] at hmul
    rw [← hmul]
    congr 1
    · simp only [mul_assoc]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm]
      simp only [mul_assoc]
  have hstrong := hμ.strong h y₁ y₂ x
  have hdiff := congrArg₂ (· - ·) hstrong hscaled
  rw [sub_self] at hdiff
  exact sub_eq_zero.mp (by rw [← hdiff]; abel)

end PaperStatements

end Papers.arxiv_2312_04010
