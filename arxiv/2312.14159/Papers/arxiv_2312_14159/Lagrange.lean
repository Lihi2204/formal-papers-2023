module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjia Quan, "Enhancing Ethereum's Security
   with LUMEN, a Novel Zero-Knowledge Protocol Generating Transparent and Efficient zk-SNARKs",
   arXiv:2312.14159 (v1), https://arxiv.org/abs/2312.14159. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14159.Defs
public import PaperLib.Algebra.Field.Finite.SubgroupLagrange
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Preliminaries: Cryptographic Commitments and Subgroup Lagrange Polynomials

This module formalizes Section 2 (`\section{Preliminaries}\label{2}`, lines 124–185) of
`arXiv:2312.14159v1`:

1. **Commitment Schemes, Polynomial Commitment Schemes, and Interactive Oracle Proofs**
   (Section 2, lines 128–147):
   - Re-exports `CommitmentScheme`, `PolynomialCommitmentScheme`, and `InteractiveOracleProof`
     from `Papers.«arxiv-2312.14159».Defs`.
   - Provides concrete algebraic instances `CommitmentScheme.linearCommitmentScheme` and
     factor-theorem quotient division
     `PolynomialCommitmentScheme.quotientPolynomialCommitmentScheme` together with
     `isCorrect_linearCommitmentScheme`, `eq_of_openCommit_linearCommitmentScheme`,
     `isEvalComplete_quotientPolynomialCommitmentScheme`,
     `isEvalSound_quotientPolynomialCommitmentScheme`, `quotientPolynomialCommitmentScheme_isValid`,
     and `InteractiveOracleProof.exists_witness_of_hasExtractor`.
2. **Subgroup Vanishing, Univariate Lagrange, and Bivariate Lagrange Expansion**
   (Section 2, lines 153–184):
   - Re-exports `subgroupNodes`, `vanishingPoly`, `subgroupLagrangeBasis`, and
     `subgroupBivariateLagrange` from `PaperLib.Algebra.Field.Finite.SubgroupLagrange`
     (`namespace Field.SubgroupLagrange`).
   - Recalls 1-to-1 the Section 2 results with paper-scoped names:
     - `section2_vanishingPoly_eval`: $Z_{\mathbb{H}}(x) = x^{|\mathbb{H}|} - 1$ (line 153).
     - `section2_subgroupLagrangeBasis_closed_form`:
       $\Delta_h(x) = \frac{h}{|\mathbb{H}|} \frac{x^{|\mathbb{H}|} - 1}{x - h}$ for $x \neq h$
       (lines 155–158).
     - `section2_first_moment_eq_X`: $\sum_{h \in \mathbb{H}} h \cdot \Delta_h(X) = X$ for
       $|\mathbb{H}| > 1$ (lines 179–180).
     - `section2_subgroupBivariateLagrange_expansion`:
       $\Lambda_{\mathbb{H}}(x, y) = \sum_{h \in \mathbb{H}} \Delta_h(x) \cdot \Delta_h(y)$ for
       distinct $x \neq y$ over any field $\mathbb{F}$ (lines 168–184).
     - `section2_subgroupBivariateLagrange_expansion_finiteField`: finite-field specialization of
       the bivariate Lagrange expansion theorem for `[Finite F]` (lines 162–170).
     - `section2_subgroupBivariateLagrange_witness`: non-vacuity witness on $\mathbb{F}_5^\times$
       (`Field.SubgroupLagrange.exists_subgroupBivariateLagrange_witness`).

## Main declarations

- `Papers.«arxiv-2312.14159».CommitmentScheme.linearCommitmentScheme`
- `Papers.«arxiv-2312.14159».CommitmentScheme.isCorrect_linearCommitmentScheme`
- `Papers.«arxiv-2312.14159».CommitmentScheme.eq_of_openCommit_linearCommitmentScheme`
- `Papers.«arxiv-2312.14159».PolynomialCommitmentScheme.quotientPolynomialCommitmentScheme`
- `PolynomialCommitmentScheme.isEvalComplete_quotientPolynomialCommitmentScheme`
- `PolynomialCommitmentScheme.isEvalSound_quotientPolynomialCommitmentScheme`
- `Papers.«arxiv-2312.14159».InteractiveOracleProof.exists_witness_of_hasExtractor`
- `Papers.«arxiv-2312.14159».section2_vanishingPoly_eval`
- `Papers.«arxiv-2312.14159».section2_subgroupLagrangeBasis_closed_form`
- `Papers.«arxiv-2312.14159».section2_first_moment_eq_X`
- `Papers.«arxiv-2312.14159».section2_subgroupBivariateLagrange_expansion`
- `Papers.«arxiv-2312.14159».section2_subgroupBivariateLagrange_expansion_finiteField`
- `Papers.«arxiv-2312.14159».section2_subgroupBivariateLagrange_witness`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_14159

open Field.SubgroupLagrange Finset Polynomial

/-! ### Section 2.1: Commitment Schemes, PCS, and Interactive Oracle Proofs -/

namespace CommitmentScheme

/-- Linear-combination commitment scheme over any commutative ring `R` with decidable equality,
where public parameter `pp : R` binds message `x : R` and blinding factor `r : R` via the
linear commitment $C = \mathrm{pp} \cdot x + r$. -/
def linearCommitmentScheme (R : Type*) [CommRing R] [DecidableEq R] (pp₀ : R) :
    CommitmentScheme Unit R R R R where
  setup _ := pp₀
  commit pp x r := pp * x + r
  openCommit pp c x r := decide (c = pp * x + r)

theorem isCorrect_linearCommitmentScheme (R : Type*) [CommRing R] [DecidableEq R] (pp₀ : R) :
    (linearCommitmentScheme R pp₀).IsCorrect := by
  intro γ x r
  simp [linearCommitmentScheme]

/-- For fixed opening randomness $r_1 = r_2$ and a left-cancellable public parameter $\mathrm{pp}$
(e.g., $\mathrm{pp} \neq 0$ in an integral domain), the linear commitment
$C = \mathrm{pp} \cdot x + r$ uniquely binds the message $x$. -/
theorem eq_of_openCommit_linearCommitmentScheme {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {pp₀ pp c x₁ x₂ r : R} (hpp : pp ≠ 0)
    (h₁ : (linearCommitmentScheme R pp₀).openCommit pp c x₁ r = true)
    (h₂ : (linearCommitmentScheme R pp₀).openCommit pp c x₂ r = true) :
    x₁ = x₂ := by
  simp only [linearCommitmentScheme, decide_eq_true_eq] at h₁ h₂
  have hmul : pp * x₁ = pp * x₂ := add_right_cancel (h₁.symm.trans h₂)
  exact mul_left_cancel₀ hpp hmul

end CommitmentScheme

namespace PolynomialCommitmentScheme

/-- Polynomial quotient evaluation commitment scheme over `R[X]`, where the evaluation proof for
$f(z) = y$ is the factor-theorem quotient polynomial $\pi(X) = (f(X) - C(f(z))) /_{m} (X - C z)$
satisfying $(X - C z) \cdot \pi(X) + C y = f(X)$. -/
noncomputable def quotientPolynomialCommitmentScheme (R : Type*) [CommRing R] [DecidableEq R] :
    PolynomialCommitmentScheme Unit R[X] R R[X] R[X] R (R[X] × R[X]) where
  toCommitmentScheme := CommitmentScheme.linearCommitmentScheme R[X] 1
  evalProver _ f r z _ := ((f - C (f.eval z)) /ₘ (X - C z), r)
  evalVerifier pp c z y _ π :=
    decide (c = pp * ((X - C z) * π.1 + C y) + π.2)

theorem isEvalComplete_quotientPolynomialCommitmentScheme
    (R : Type*) [CommRing R] [DecidableEq R] :
    (quotientPolynomialCommitmentScheme R).IsEvalComplete := by
  intro γ f r z α
  simp only [quotientPolynomialCommitmentScheme, CommitmentScheme.linearCommitmentScheme,
    decide_eq_true_eq, one_mul]
  have hmod : (f - C (f.eval z)) %ₘ (X - C z) = 0 := by
    rw [modByMonic_X_sub_C_eq_C_eval, eval_sub, eval_C, sub_self, C_0]
  have hdiv := modByMonic_add_div (f - C (f.eval z)) (X - C z)
  rw [hmod, zero_add] at hdiv
  rw [hdiv, sub_add_cancel]

theorem isEvalSound_quotientPolynomialCommitmentScheme
    (R : Type*) [CommRing R] [DecidableEq R] {f r : R[X]} {z y α : R} {q : R[X]}
    (h : (quotientPolynomialCommitmentScheme R).evalVerifier 1
      ((quotientPolynomialCommitmentScheme R).commit 1 f r) z y α (q, r) = true) :
    y = f.eval z := by
  simp only [quotientPolynomialCommitmentScheme, CommitmentScheme.linearCommitmentScheme,
    decide_eq_true_eq, one_mul] at h
  have hpoly : f = (X - C z) * q + C y := add_right_cancel h
  have heval := congrArg (Polynomial.eval z) hpoly
  simpa using heval.symm

/-- A deterministic quotient polynomial commitment scheme (`PP = Unit`, `Opening = Unit`) over
any commutative ring `R` satisfies full PCS validity `IsValid` (`IsCorrect`, `IsBinding`,
`IsEvalComplete`, and `IsEvalSound`). -/
theorem quotientPolynomialCommitmentScheme_isValid
    (R : Type*) [CommRing R] [DecidableEq R] (r₀ : R[X]) :
    let pcs : PolynomialCommitmentScheme Unit Unit R R[X] Unit R (R[X] × R[X]) :=
      { setup := fun _ ↦ ()
        commit := fun _ f _ ↦ f + r₀
        openCommit := fun _ c f _ ↦ decide (c = f + r₀)
        evalProver := fun _ f _ z _ ↦ ((f - C (f.eval z)) /ₘ (X - C z), r₀)
        evalVerifier := fun _ c z y _ π ↦
          decide (c = ((X - C z) * π.1 + C y) + r₀ ∧ π.2 = r₀) }
    pcs.IsValid := by
  intro pcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ f _
    simp [pcs]
  · intro _ c f₁ f₂ _ _ h₁ h₂
    simp only [pcs, decide_eq_true_eq] at h₁ h₂
    exact add_right_cancel (h₁.symm.trans h₂)
  · intro _ f _ z _
    simp only [pcs, decide_eq_true_eq, and_true]
    have hmod : (f - C (f.eval z)) %ₘ (X - C z) = 0 := by
      rw [modByMonic_X_sub_C_eq_C_eval, eval_sub, eval_C, sub_self, C_0]
    have hdiv := modByMonic_add_div (f - C (f.eval z)) (X - C z)
    rw [hmod, zero_add] at hdiv
    rw [hdiv, sub_add_cancel]
  · intro _ f _ z y _ π h
    simp only [pcs, decide_eq_true_eq] at h
    have hpoly : f = (X - C z) * π.1 + C y := add_right_cancel h.1
    have heval := congrArg (Polynomial.eval z) hpoly
    simpa using heval.symm

end PolynomialCommitmentScheme

namespace InteractiveOracleProof

/-- Soundness follows from the existence of a knowledge extractor: if the verifier accepts a
transcript family $\tau$, then there exists a witness $x$ with $(y, x) \in \mathcal{R}$. -/
theorem exists_witness_of_hasExtractor
    {PublicInput PrivateInput Challenge Transcript : Type*}
    {I : InteractiveOracleProof PublicInput PrivateInput Challenge Transcript}
    {extractor : PublicInput → (Challenge → Transcript) → PrivateInput}
    (hExt : I.HasExtractor extractor) (y : PublicInput) (τ : Challenge → Transcript)
    (hAcc : ∀ c : Challenge, I.verifier y c (τ c) = true) :
    ∃ x : PrivateInput, I.relation y x :=
  ⟨extractor y τ, hExt y τ hAcc⟩

end InteractiveOracleProof

/-! ### Section 2.2–2.4: Subgroup Vanishing, Univariate Lagrange, and Bivariate Expansion -/

section Section2Recalls

variable {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H]

/-- Section 2 vanishing polynomial evaluation $Z_{\mathbb{H}}(x) = x^{|\mathbb{H}|} - 1$
(`main.tex`, line 153). -/
theorem section2_vanishingPoly_eval (x : F) :
    (vanishingPoly H).eval x = x ^ Fintype.card H - 1 :=
  eval_vanishingPoly H x

/-- Section 2 closed-form evaluation of the subgroup Lagrange basis polynomial
$\Delta_h(x) = \frac{h}{|\mathbb{H}|} \frac{x^{|\mathbb{H}|} - 1}{x - h}$ for $x \neq h$
(`main.tex`, lines 155–158). -/
theorem section2_subgroupLagrangeBasis_closed_form {h : Fˣ} (hh : h ∈ H) {x : F} (hx : x ≠
    (h : F)) :
    (subgroupLagrangeBasis H h).eval x =
      ((h : F) / (Fintype.card H : F)) * ((x ^ Fintype.card H - 1) / (x - (h : F))) :=
  eval_subgroupLagrangeBasis_eq_of_ne H hh hx

/-- Section 2 first-moment Lagrange interpolation identity
$\sum_{h \in \mathbb{H}} h \cdot \Delta_h(X) = X$ for $|\mathbb{H}| > 1$
(`main.tex`, lines 179–180). -/
theorem section2_first_moment_eq_X (hcard : 1 < Fintype.card H) :
    ∑ h ∈ subgroupNodes H, C (h : F) * subgroupLagrangeBasis H h = X :=
  sum_C_mul_subgroupLagrangeBasis_eq_X H hcard

/-- Section 2 Bivariate Lagrange Expansion Theorem over any field $\mathbb{F}$
(`main.tex`, lines 168–184):
$$\Lambda_{\mathbb{H}}(x, y) =
  \sum_{h \in \mathbb{H}} \Delta_h(x) \cdot \Delta_h(y) \quad (x \neq y).$$ -/
theorem section2_subgroupBivariateLagrange_expansion {x y : F} (hxy : x ≠ y) :
    subgroupBivariateLagrange H x y =
      ∑ h ∈ subgroupNodes H,
        (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y :=
  subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul H hxy

/-- Non-vacuity witness for the Section 2 Bivariate Lagrange Expansion Theorem
(`Field.SubgroupLagrange.exists_subgroupBivariateLagrange_witness`). -/
theorem section2_subgroupBivariateLagrange_witness :
    ∃ (F : Type) (_ : Field F) (H : Subgroup Fˣ) (_ : Fintype H) (x y : F),
      1 < Fintype.card H ∧ x ≠ y ∧
        subgroupBivariateLagrange H x y =
          ∑ h ∈ subgroupNodes H,
            (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y ∧
        subgroupBivariateLagrange H x y ≠ 0 := by
  let H : Subgroup ℚˣ :=
    { carrier := {1, -1}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hneNeg : (-1 : ℚˣ) ≠ 1 := by decide
  let e : H ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = 1)
      invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hneNeg]
      right_inv := fun b ↦ by cases b <;> simp [hneNeg] }
  let : Fintype H := Fintype.ofEquiv Bool e.symm
  have hcardH : Fintype.card H = 2 := by
    rw [Fintype.card_congr e, Fintype.card_bool]
  refine ⟨ℚ, inferInstance, H, inferInstance, 2, 3, ?_, by norm_num, ?_, ?_⟩
  · omega
  · exact subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul H (by norm_num)
  · rw [subgroupBivariateLagrange_def, eval_vanishingPoly, eval_vanishingPoly, hcardH]
    norm_num

end Section2Recalls

/-- Section 2 Bivariate Lagrange Expansion Theorem specialized to a finite field $\mathbb{F}$
and any multiplicative subgroup $\mathbb{H} \le \mathbb{F}^\times$
(`main.tex`, lines 162–170). -/
theorem section2_subgroupBivariateLagrange_expansion_finiteField
    (F : Type*) [Field F] [Finite F] (H : Subgroup Fˣ) {x y : F} (hxy : x ≠ y) :
    let _ : Fintype H := Fintype.ofFinite H
    subgroupBivariateLagrange H x y =
      ∑ h ∈ subgroupNodes H,
        (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y := by
  let _ : Fintype H := Fintype.ofFinite H
  exact subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul H hxy

end Papers.arxiv_2312_14159
