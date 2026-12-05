module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, Quoc Tung Le, Hoang Ta, "On
   the Asymptotic Nonnegative Rank of Matrices and its Applications in Information Theory",
   arXiv:2308.07187 (v1), https://arxiv.org/abs/2308.07187v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2308_07187.SemiringOrder
public import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fractional Cover Number in the Asymptotic Spectrum of Nonnegative Matrices

This module formalizes Subsection 4.2 of Chee–Le–Ta (`arXiv:2308.07187v1`), proving that the
fractional cover number `F(A)` is a spectral point in `Order.AsymptoticSpectrum NonnegMatrixQuot`
and establishing its incomparability with matrix rank.

## Main declarations

- `SuppIdx`, `MonoRect`, `rectIncidence`, `IsFracCoverFeasible`, `IsFracCoverBoundedFeasible`,
  `IsFracFoolingFeasible`, `IsFracFoolingBoundedFeasible`, `fractionalCover`,
  `fractionalDualCover`.
- `fractionalCover_eq_fractionalDualCover`, `exists_optimal_fracCover`,
  `exists_optimal_fracFooling`.
- `fractionalCover_directSumMat`, `fractionalCover_kronMat`.
- `tFoldCoverNum`, `asympTFoldCover`, `asympTFoldCover_eq_fractionalCover`.
- `matrixSupport_mul_eq`, `fractionalCover_mul_le_min`, `fractionalCover_le_of_nonnegMatrixLe`,
  `fractionalSpectralPoint`, `fractionalCover_le_asympNonnegRank`.
- `incompMatA`, `incompMatB`, `exists_rank_incomparable_fractionalCover`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v1`), Section 4.2
(lines 781–920), including `\label{prop:fractionalcharacterization}`, monotonicity under `≤₊`,
membership in `X(M_+, ≤_+)`, and the
incomparability remark comparing `F` and `rank`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2308_07187

/-! ### 1. Monochromatic Rectangles, Primal & Dual LP, and Fractional Cover Number -/

section FractionalCoverDef

/-- Positive support indices `{(i, j) | 0 < A i j}` of an `m × n` real matrix `A`. -/
@[expose] def SuppIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Type :=
  { p : Fin m × Fin n // 0 < A p.1 p.2 }

/-- Finiteness of positive support indices `SuppIdx A`. -/
noncomputable instance instFintypeSuppIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fintype (SuppIdx A) := by
  classical
  exact Subtype.fintype (fun p : Fin m × Fin n ↦ 0 < A p.1 p.2)

/-- Decidable equality on positive support indices `SuppIdx A`. -/
instance instDecidableEqSuppIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    DecidableEq (SuppIdx A) :=
  inferInstanceAs (DecidableEq { p : Fin m × Fin n // 0 < A p.1 p.2 })

/-- Monochromatic rectangles `X × Y ⊆ supp(A)` of an `m × n` real matrix `A`. -/
@[expose] def MonoRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Type :=
  { R : Finset (Fin m) × Finset (Fin n) // ∀ i ∈ R.1, ∀ j ∈ R.2, 0 < A i j }

/-- Finiteness of monochromatic rectangles `MonoRect A`. -/
noncomputable instance instFintypeMonoRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fintype (MonoRect A) := by
  classical
  exact Subtype.fintype (fun R : Finset (Fin m) × Finset (Fin n) ↦
    ∀ i ∈ R.1, ∀ j ∈ R.2, 0 < A i j)

/-- Decidable equality on monochromatic rectangles `MonoRect A`. -/
instance instDecidableEqMonoRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    DecidableEq (MonoRect A) :=
  inferInstanceAs (DecidableEq
    { R : Finset (Fin m) × Finset (Fin n) // ∀ i ∈ R.1, ∀ j ∈ R.2, 0 < A i j })

/-- The empty rectangle `(∅, ∅)` witnesses `Nonempty (MonoRect A)`. -/
instance instNonemptyMonoRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Nonempty (MonoRect A) :=
  ⟨⟨(∅, ∅), fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩⟩

private def singletonRect {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (p : SuppIdx A) :
    MonoRect A :=
  ⟨({p.1.1}, {p.1.2}), fun i hi j hj ↦ by
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    exact p.2⟩

private lemma singletonRect_mem_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (p q : SuppIdx A) :
    (q.1.1 ∈ (singletonRect p).1.1 ∧ q.1.2 ∈ (singletonRect p).1.2) ↔ q = p := by
  simp only [singletonRect, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2), fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

private lemma sum_filter_sum_ite_eq {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid γ] (P : β → Prop) [DecidablePred P] (f : α → β) (g : α → γ) :
    (∑ b : β with P b, ∑ a : α, if b = f a then g a else 0) =
      ∑ a : α with P (f a), g a := by
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_ite_eq']
  simp

private lemma sum_sum_ite_eq {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid γ] (f : α → β) (g : α → γ) :
    (∑ b : β, ∑ a : α, if b = f a then g a else 0) = ∑ a : α, g a := by
  rw [Finset.sum_comm]
  simp

private lemma sum_filter_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ x : α × β with P x.1 ∧ Q x.2, f x.1 * g x.2) =
      (∑ a : α with P a, f a) * (∑ b : β with Q b, g b) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr (by ext ⟨_, _⟩; simp [Finset.mem_product, Finset.mem_filter])
    fun _ _ ↦ rfl

/-- Incidence matrix between support entries `SuppIdx A` and monochromatic rectangles
`MonoRect A`. -/
def rectIncidence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (SuppIdx A) (MonoRect A) ℝ :=
  fun p R ↦ if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then 1 else 0

theorem rectIncidence_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rectIncidence A = fun p R ↦ if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then 1 else 0 := by rfl

@[simp] theorem rectIncidence_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : SuppIdx A) (R : MonoRect A) :
    rectIncidence A p R = if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then 1 else 0 := by rfl

private lemma rectIncidence_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (τ : MonoRect A → ℝ) (p : SuppIdx A) :
    (rectIncidence A *ᵥ τ) p = ∑ R : MonoRect A with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, τ R := by
  classical
  simp only [Matrix.mulVec, dotProduct, rectIncidence_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

private lemma rectIncidence_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ : SuppIdx A → ℝ) (R : MonoRect A) :
    ((rectIncidence A)ᵀ *ᵥ μ) R = ∑ p : SuppIdx A with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rectIncidence_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_filter]

/-- Primal feasibility for the fractional cover LP of `A` (unbounded above). -/
def IsFracCoverFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : MonoRect A → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible (rectIncidence A) (fun _ ↦ 1) τ

theorem isFracCoverFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : MonoRect A → ℝ) :
    IsFracCoverFeasible A τ =
      LinearProgramming.IsIneqPrimalFeasible (rectIncidence A) (fun _ ↦ 1) τ := by rfl

@[simp, grind =] theorem isFracCoverFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {τ : MonoRect A → ℝ} :
    IsFracCoverFeasible A τ ↔
      (∀ p : SuppIdx A, 1 ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, τ R) ∧
        ∀ R, 0 ≤ τ R := by
  rw [isFracCoverFeasible_def, LinearProgramming.isIneqPrimalFeasible_iff]
  simp_rw [rectIncidence_mulVec]

/-- Bounded primal feasibility `0 ≤ τ R ≤ 1` matching the paper's LP formulation. -/
def IsFracCoverBoundedFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (τ : MonoRect A → ℝ) : Prop :=
  IsFracCoverFeasible A τ ∧ ∀ R, τ R ≤ 1

theorem isFracCoverBoundedFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (τ : MonoRect A → ℝ) :
    IsFracCoverBoundedFeasible A τ = (IsFracCoverFeasible A τ ∧ ∀ R, τ R ≤ 1) := by rfl

@[simp, grind =] theorem isFracCoverBoundedFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {τ : MonoRect A → ℝ} :
    IsFracCoverBoundedFeasible A τ ↔ IsFracCoverFeasible A τ ∧ ∀ R, τ R ≤ 1 := Iff.rfl

/-- Dual feasibility for the fractional cover LP of `A`. -/
def IsFracFoolingFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ : SuppIdx A → ℝ) : Prop :=
  LinearProgramming.IsIneqDualFeasible (rectIncidence A) (fun _ ↦ 1) μ

theorem isFracFoolingFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ : SuppIdx A → ℝ) :
    IsFracFoolingFeasible A μ =
      LinearProgramming.IsIneqDualFeasible (rectIncidence A) (fun _ ↦ 1) μ := by rfl

@[simp, grind =] theorem isFracFoolingFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : SuppIdx A → ℝ} :
    IsFracFoolingFeasible A μ ↔
      (∀ R : MonoRect A, (∑ p with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p) ≤ 1) ∧
        ∀ p, 0 ≤ μ p := by
  rw [isFracFoolingFeasible_def, LinearProgramming.isIneqDualFeasible_iff]
  simp_rw [rectIncidence_transpose_mulVec]

/-- Bounded dual feasibility `0 ≤ μ p ≤ 1` matching the paper's dual LP formulation. -/
def IsFracFoolingBoundedFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ : SuppIdx A → ℝ) : Prop :=
  IsFracFoolingFeasible A μ ∧ ∀ p, μ p ≤ 1

theorem isFracFoolingBoundedFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ : SuppIdx A → ℝ) :
    IsFracFoolingBoundedFeasible A μ = (IsFracFoolingFeasible A μ ∧ ∀ p, μ p ≤ 1) := by rfl

/-- Every dual feasible weighting `μ` satisfies `μ p ≤ 1` on every support index `p`. -/
theorem isFracFoolingFeasible_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : SuppIdx A → ℝ} (hμ : IsFracFoolingFeasible A μ) (p : SuppIdx A) : μ p ≤ 1 := by
  have hR := (isFracFoolingFeasible_iff.mp hμ).1 (singletonRect p)
  have hsum : (∑ q : SuppIdx A with q.1.1 ∈ (singletonRect p).1.1 ∧
      q.1.2 ∈ (singletonRect p).1.2, μ q) = μ p := by
    classical
    rw [Finset.sum_filter]; simp_rw [singletonRect_mem_iff]; simp
  linarith

@[simp, grind =] theorem isFracFoolingBoundedFeasible_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : SuppIdx A → ℝ} :
    IsFracFoolingBoundedFeasible A μ ↔ IsFracFoolingFeasible A μ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isFracFoolingFeasible_le_one h⟩⟩

/-- Fractional cover number `F(A)` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def fractionalCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf ((fun τ : MonoRect A → ℝ ↦ ∑ R, τ R) '' { τ | IsFracCoverFeasible A τ })

theorem fractionalCover_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover A =
      sInf ((fun τ : MonoRect A → ℝ ↦ ∑ R, τ R) '' { τ | IsFracCoverFeasible A τ }) := by rfl

/-- Dual fractional cover value `F_D(A)` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def fractionalDualCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup ((fun μ : SuppIdx A → ℝ ↦ ∑ p, μ p) '' { μ | IsFracFoolingFeasible A μ })

theorem fractionalDualCover_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalDualCover A =
      sSup ((fun μ : SuppIdx A → ℝ ↦ ∑ p, μ p) '' { μ | IsFracFoolingFeasible A μ }) := by rfl

private lemma exists_isFracCoverBoundedFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ τ : MonoRect A → ℝ, IsFracCoverBoundedFeasible A τ := by
  refine ⟨fun _ ↦ 1, isFracCoverFeasible_iff.mpr ⟨fun p ↦ ?_, fun _ ↦ zero_le_one⟩,
    fun _ ↦ le_rfl⟩
  have hmem : singletonRect p ∈
      Finset.univ.filter (fun R : MonoRect A ↦ p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singletonRect]⟩
  simpa using Finset.single_le_sum (fun _ _ ↦ zero_le_one (α := ℝ)) hmem

/-- Existence of a primal feasible fractional cover for every real matrix `A`. -/
theorem exists_isFracCoverFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ τ : MonoRect A → ℝ, IsFracCoverFeasible A τ :=
  let ⟨τ, hτ⟩ := exists_isFracCoverBoundedFeasible A
  ⟨τ, hτ.1⟩

/-- Existence of a dual feasible weighting (`μ = 0`) for every real matrix `A`. -/
theorem exists_isFracFoolingFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : SuppIdx A → ℝ, IsFracFoolingFeasible A μ :=
  ⟨0, isFracFoolingFeasible_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩⟩

private lemma one_dotProduct_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ x = ∑ i, x i := by
  simp [dotProduct]

/-- Strong LP duality for the fractional cover number: `F(A) = F_D(A)`. -/
theorem fractionalCover_eq_fractionalDualCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover A = fractionalDualCover A := by
  rw [fractionalCover_def, fractionalDualCover_def]
  simp only [isFracCoverFeasible_def, isFracFoolingFeasible_def]
  have h := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
    (exists_isFracCoverFeasible A) (exists_isFracFoolingFeasible A)
  simpa only [one_dotProduct_eq_sum] using h

/-- Attainment of `fractionalCover A` by a `[0, 1]`-bounded primal feasible cover `τ`. -/
theorem exists_optimal_fracCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ τ : MonoRect A → ℝ, IsFracCoverBoundedFeasible A τ ∧ ∑ R, τ R = fractionalCover A := by
  obtain ⟨τ₀, _, hopt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (exists_isFracCoverFeasible A) (exists_isFracFoolingFeasible A)
  have hEq0 : ∑ R, τ₀ R = fractionalCover A := by
    have hinf := hopt.dotProduct_eq_sInf
    rw [fractionalCover_def]; simp only [isFracCoverFeasible_def]
    simpa only [one_dotProduct_eq_sum] using hinf
  let τ : MonoRect A → ℝ := fun R ↦ min (τ₀ R) 1
  have hfeas0 : IsFracCoverFeasible A τ₀ := hopt.isIneqPrimalFeasible
  have hτ_feas : IsFracCoverFeasible A τ := by
    rw [isFracCoverFeasible_iff]
    refine ⟨fun p ↦ ?_, fun R ↦ le_min ((isFracCoverFeasible_iff.mp hfeas0).2 R) zero_le_one⟩
    by_cases hbig : ∃ R : MonoRect A, (p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) ∧ 1 ≤ τ₀ R
    · rcases hbig with ⟨R₀, hR₀, h1⟩
      have hmem : R₀ ∈ Finset.univ.filter (fun R : MonoRect A ↦ p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₀⟩
      have hle := Finset.single_le_sum
        (fun R _ ↦ le_min ((isFracCoverFeasible_iff.mp hfeas0).2 R) zero_le_one) hmem
      have hmin : τ R₀ = 1 := min_eq_right h1; linarith
    · push Not at hbig
      have hsum_eq : (∑ R : MonoRect A with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, τ R) =
          ∑ R : MonoRect A with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, τ₀ R :=
        Finset.sum_congr rfl fun R hR ↦ min_eq_left (hbig R (Finset.mem_filter.mp hR).2).le
      linarith [(isFracCoverFeasible_iff.mp hfeas0).1 p]
  have hle_sum : ∑ R, τ R ≤ ∑ R, τ₀ R := Finset.sum_le_sum fun R _ ↦ min_le_left _ _
  have hge_sum : ∑ R, τ₀ R ≤ ∑ R, τ R := by
    simpa only [one_dotProduct_eq_sum] using hopt.le_dotProduct hτ_feas
  refine ⟨τ, ⟨hτ_feas, fun R ↦ min_le_right _ _⟩, by linarith⟩

/-- The fractional cover number equals the infimum over `[0, 1]`-bounded primal covers. -/
theorem fractionalCover_eq_sInf_bounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover A =
      sInf ((fun τ : MonoRect A → ℝ ↦ ∑ R, τ R) '' { τ | IsFracCoverBoundedFeasible A τ }) := by
  obtain ⟨τ, hτ, hEq⟩ := exists_optimal_fracCover A
  refine le_antisymm ?_ ?_
  · rw [fractionalCover_def]
    refine le_csInf ⟨_, ⟨τ, hτ, rfl⟩⟩ ?_
    rintro _ ⟨τ', hτ', rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact Finset.sum_nonneg fun R _ ↦
      (isFracCoverFeasible_iff.mp hσ).2 R⟩ ⟨τ', hτ'.1, rfl⟩
  · rw [← hEq]
    exact csInf_le ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact Finset.sum_nonneg fun R _ ↦
      (isFracCoverFeasible_iff.mp hσ.1).2 R⟩ ⟨τ, hτ, rfl⟩

/-- Attainment of `fractionalCover A` by a `[0, 1]`-bounded dual feasible weighting `μ`. -/
theorem exists_optimal_fracFooling {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : SuppIdx A → ℝ, IsFracFoolingBoundedFeasible A μ ∧ ∑ p, μ p = fractionalCover A := by
  obtain ⟨τ, μ, hτ, hμ, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (exists_isFracCoverFeasible A) (exists_isFracFoolingFeasible A)
  have hP : ∑ R, τ R = fractionalCover A := by
    have hinf := hτ.dotProduct_eq_sInf
    rw [fractionalCover_def]; simp only [isFracCoverFeasible_def]
    simpa only [one_dotProduct_eq_sum] using hinf
  have hD : ∑ p, μ p = fractionalCover A := by
    rw [← hP]; simpa only [one_dotProduct_eq_sum] using hEq.symm
  exact ⟨μ, isFracFoolingBoundedFeasible_iff.mpr hμ.isIneqDualFeasible, hD⟩

/-- The dual fractional cover equals the supremum over `[0, 1]`-bounded dual feasible
weightings. -/
theorem fractionalDualCover_eq_sSup_bounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalDualCover A =
      sSup ((fun μ : SuppIdx A → ℝ ↦ ∑ p, μ p) ''
        { μ | IsFracFoolingBoundedFeasible A μ }) := by
  rw [fractionalDualCover_def]
  congr 1; ext x
  simp only [mem_image, mem_ofPred_eq, isFracFoolingBoundedFeasible_iff]

/-- Nonnegativity of `fractionalCover A`. -/
theorem fractionalCover_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ fractionalCover A := by
  obtain ⟨τ, hτ, hEq⟩ := exists_optimal_fracCover A
  rw [← hEq]
  exact Finset.sum_nonneg fun R _ ↦ (isFracCoverFeasible_iff.mp hτ.1).2 R

/-- Every primal feasible fractional cover upper-bounds `fractionalCover A`. -/
theorem fractionalCover_le_of_feasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {τ : MonoRect A → ℝ} (hτ : IsFracCoverFeasible A τ) :
    fractionalCover A ≤ ∑ R, τ R := by
  rw [fractionalCover_def]
  refine csInf_le ⟨0, by rintro _ ⟨σ, hσ, rfl⟩; exact Finset.sum_nonneg fun R _ ↦
    (isFracCoverFeasible_iff.mp hσ).2 R⟩ ⟨τ, hτ, rfl⟩

/-- Every dual feasible weighting lower-bounds `fractionalCover A`. -/
theorem le_fractionalCover_of_dualFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : SuppIdx A → ℝ} (hμ : IsFracFoolingFeasible A μ) :
    ∑ p, μ p ≤ fractionalCover A := by
  rw [fractionalCover_eq_fractionalDualCover, fractionalDualCover_def]
  refine le_csSup ⟨(Fintype.card (SuppIdx A) : ℝ), ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, hν, rfl⟩
  calc ∑ p : SuppIdx A, ν p ≤ ∑ _p : SuppIdx A, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ isFracFoolingFeasible_le_one hν p
    _ = (Fintype.card (SuppIdx A) : ℝ) := by simp

private lemma fractionalCover_le_of_coverMap {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {ι : Type*} [Fintype ι] (φ : ι → MonoRect B) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_cov : ∀ p : SuppIdx B, 1 ≤ ∑ i with p.1.1 ∈ (φ i).1.1 ∧ p.1.2 ∈ (φ i).1.2, w i) :
    fractionalCover B ≤ ∑ i, w i := by
  let τ : MonoRect B → ℝ := fun R ↦ ∑ i : ι, if R = φ i then w i else 0
  have hnn : ∀ R, 0 ≤ τ R := fun R ↦ Finset.sum_nonneg fun i _ ↦ by
    split_ifs; exacts [hw_nn i, le_rfl]
  have hfeas : IsFracCoverFeasible B τ := by
    rw [isFracCoverFeasible_iff]
    refine ⟨fun p ↦ ?_, hnn⟩
    classical
    rw [sum_filter_sum_ite_eq (fun R : MonoRect B ↦ p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) φ w]
    exact hw_cov p
  exact (fractionalCover_le_of_feasible hfeas).trans_eq (sum_sum_ite_eq φ w)

private lemma fractionalCover_le_of_push {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    (φ : MonoRect A → MonoRect B) (ψ : SuppIdx B → SuppIdx A)
    (hcov : ∀ (p : SuppIdx B) (R : MonoRect A),
      (ψ p).1.1 ∈ R.1.1 ∧ (ψ p).1.2 ∈ R.1.2 →
      p.1.1 ∈ (φ R).1.1 ∧ p.1.2 ∈ (φ R).1.2) :
    fractionalCover B ≤ fractionalCover A := by
  obtain ⟨τ, hτ, hEq⟩ := exists_optimal_fracCover A
  have hτ_nn : ∀ R, 0 ≤ τ R := (isFracCoverFeasible_iff.mp hτ.1).2
  refine (fractionalCover_le_of_coverMap φ τ hτ_nn fun p ↦ ?_).trans_eq hEq
  refine ((isFracCoverFeasible_iff.mp hτ.1).1 (ψ p)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun R hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov p R (Finset.mem_filter.mp hR).2⟩)
    fun R _ _ ↦ hτ_nn R

@[simp] theorem fractionalCover_zero (m n : ℕ) :
    fractionalCover (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (fractionalCover_nonneg _)
  have hfeas : IsFracCoverFeasible (0 : Matrix (Fin m) (Fin n) ℝ) 0 :=
    isFracCoverFeasible_iff.mpr ⟨fun p ↦ by have hp := p.2; simp at hp, fun _ ↦ le_rfl⟩
  simpa using fractionalCover_le_of_feasible hfeas

@[simp] theorem fractionalCover_one (n : ℕ) :
    fractionalCover (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  have hdiag : ∀ p : SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ), p.1.1 = p.1.2 := fun p ↦ by
    by_contra hne; have := p.2; simp [Matrix.one_apply, hne] at this
  refine le_antisymm ?_ ?_
  · let diagRect : Fin n → MonoRect (1 : Matrix (Fin n) (Fin n) ℝ) := fun i ↦
      ⟨({i}, {i}), fun a ha b hb ↦ by
        rw [Finset.mem_singleton] at ha hb; subst ha hb; simp⟩
    have hle := fractionalCover_le_of_coverMap diagRect (fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) fun p ↦ by
        have hmem : p.1.1 ∈ Finset.univ.filter (fun i : Fin n ↦
            p.1.1 ∈ (diagRect i).1.1 ∧ p.1.2 ∈ (diagRect i).1.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [diagRect, hdiag p]⟩
        simpa using Finset.single_le_sum (fun _ _ ↦ zero_le_one (α := ℝ)) hmem
    simpa using hle
  · let μ : SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ := fun _ ↦ 1
    have hfeas : IsFracFoolingFeasible (1 : Matrix (Fin n) (Fin n) ℝ) μ := by
      rw [isFracFoolingFeasible_iff]
      refine ⟨fun R ↦ ?_, fun _ ↦ zero_le_one⟩
      let S := Finset.univ.filter (fun p : SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2)
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
        rw [Finset.mem_filter] at hp hq
        have hcross : 0 < (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.2 := R.2 _ hp.2.1 _ hq.2.2
        have hpq : p.1.1 = q.1.2 := by
          by_contra hne; simp [Matrix.one_apply, hne] at hcross
        exact Subtype.ext (Prod.ext (hpq.trans (hdiag q).symm) ((hdiag p).symm.trans hpq))
      calc (∑ p with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p) = (S.card : ℝ) := by simp [S, μ]
        _ ≤ 1 := by exact_mod_cast hcard
    have hcard : Fintype.card (SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ)) = n := by
      let e : Fin n ≃ SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ) :=
        { toFun := fun i ↦ ⟨(i, i), by simp⟩
          invFun := fun p ↦ p.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (hdiag p)) }
      simpa using (Fintype.card_congr e).symm
    exact (by simp [μ, hcard] :
      (n : ℝ) = ∑ p : SuppIdx (1 : Matrix (Fin n) (Fin n) ℝ), μ p).trans_le
      (le_fractionalCover_of_dualFeasible hfeas)

private lemma fractionalCover_reindex_le {m n m' n' : ℕ} (e₁ : Fin m ≃ Fin m')
    (e₂ : Fin n ≃ Fin n') (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover (Matrix.reindex e₁ e₂ A) ≤ fractionalCover A :=
  fractionalCover_le_of_push
    (fun R ↦ ⟨(R.1.1.map e₁.toEmbedding, R.1.2.map e₂.toEmbedding), fun i' hi' j' hj' ↦ by
      rw [Finset.mem_map] at hi' hj'
      rcases hi' with ⟨i, hi, rfl⟩
      rcases hj' with ⟨j, hj, rfl⟩
      simpa [Matrix.reindex_apply] using R.2 i hi j hj⟩)
    (fun p' ↦ ⟨(e₁.symm p'.1.1, e₂.symm p'.1.2), by simpa [Matrix.reindex_apply] using p'.2⟩)
    fun _ _ ⟨h1, h2⟩ ↦
      ⟨Finset.mem_map.mpr ⟨_, h1, by simp⟩, Finset.mem_map.mpr ⟨_, h2, by simp⟩⟩

/-- Invariance of `fractionalCover` under row and column permutations (`Matrix.reindex`). -/
theorem fractionalCover_reindex {m n m' n' : ℕ} (e₁ : Fin m ≃ Fin m') (e₂ : Fin n ≃ Fin n')
    (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover (Matrix.reindex e₁ e₂ A) = fractionalCover A := by
  refine le_antisymm (fractionalCover_reindex_le e₁ e₂ A) ?_
  have h := fractionalCover_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A)
  simpa [Matrix.reindex_apply] using h

private lemma fractionalCover_transpose_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover Aᵀ ≤ fractionalCover A :=
  fractionalCover_le_of_push
    (fun R ↦ ⟨(R.1.2, R.1.1), fun j hj i hi ↦ R.2 i hi j hj⟩)
    (fun p' ↦ ⟨(p'.1.2, p'.1.1), p'.2⟩)
    fun _ _ h ↦ h.symm

@[simp] theorem fractionalCover_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fractionalCover Aᵀ = fractionalCover A := by
  refine le_antisymm (fractionalCover_transpose_le A) ?_
  simpa using fractionalCover_transpose_le Aᵀ

end FractionalCoverDef

/-! ### 2. Lovász Additivity and Multiplicativity -/

section AdditivityAndMultiplicativity

/-- Additivity of `fractionalCover` under block direct sum:
`F(A ⊕ B) = F(A) + F(B)`. -/
theorem fractionalCover_directSumMat {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    fractionalCover (directSumMat A B) = fractionalCover A + fractionalCover B := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τA, hτA, hEqA⟩ := exists_optimal_fracCover A
    obtain ⟨τB, hτB, hEqB⟩ := exists_optimal_fracCover B
    let inlRect : MonoRect A → MonoRect (directSumMat A B) := fun R ↦
      ⟨(R.1.1.map (Fin.castAddEmb m₂), R.1.2.map (Fin.castAddEmb n₂)), fun i hi j hj ↦ by
        rw [Finset.mem_map] at hi hj
        rcases hi with ⟨i₁, hi₁, rfl⟩; rcases hj with ⟨j₁, hj₁, rfl⟩
        simpa using R.2 i₁ hi₁ j₁ hj₁⟩
    let inrRect : MonoRect B → MonoRect (directSumMat A B) := fun R ↦
      ⟨(R.1.1.map (Fin.natAddEmb m₁), R.1.2.map (Fin.natAddEmb n₁)), fun i hi j hj ↦ by
        rw [Finset.mem_map] at hi hj
        rcases hi with ⟨i₂, hi₂, rfl⟩; rcases hj with ⟨j₂, hj₂, rfl⟩
        simpa using R.2 i₂ hi₂ j₂ hj₂⟩
    have hτA_nn : ∀ R₁, 0 ≤ τA R₁ := (isFracCoverFeasible_iff.mp hτA.1).2
    have hτB_nn : ∀ R₂, 0 ≤ τB R₂ := (isFracCoverFeasible_iff.mp hτB.1).2
    have hle := fractionalCover_le_of_coverMap (Sum.elim inlRect inrRect) (Sum.elim τA τB)
      (by rintro (R₁ | R₂); exacts [hτA_nn R₁, hτB_nn R₂]) fun p ↦ by
        classical
        rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
        rcases hi : finSumFinEquiv.symm p.1.1 with i₁ | i₂ <;>
          rcases hj : finSumFinEquiv.symm p.1.2 with j₁ | j₂
        · have hp1 : p.1.1 = Fin.castAdd m₂ i₁ :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hi])
          have hp2 : p.1.2 = Fin.castAdd n₂ j₁ :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hj])
          let p₁ : SuppIdx A := ⟨(i₁, j₁), by simpa [hp1, hp2] using p.2⟩
          have h1 := (isFracCoverFeasible_iff.mp hτA.1).1 p₁
          have hcongr : (∑ R₁ : MonoRect A with p₁.1.1 ∈ R₁.1.1 ∧ p₁.1.2 ∈ R₁.1.2, τA R₁) =
              ∑ R₁ : MonoRect A with
                p.1.1 ∈ (inlRect R₁).1.1 ∧ p.1.2 ∈ (inlRect R₁).1.2, τA R₁ :=
            Finset.sum_congr (by
              ext R₁; simp only [inlRect, p₁, hp1, hp2, ← Fin.castAddEmb_apply, Finset.mem_map'])
              fun _ _ ↦ rfl
          exact le_add_of_le_of_nonneg (h1.trans_eq hcongr)
            (Finset.sum_nonneg fun R₂ _ ↦ hτB_nn R₂)
        · exfalso; have := p.2; simp [directSumMat_apply, hi, hj] at this
        · exfalso; have := p.2; simp [directSumMat_apply, hi, hj] at this
        · have hp1 : p.1.1 = Fin.natAdd m₁ i₂ :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hi])
          have hp2 : p.1.2 = Fin.natAdd n₁ j₂ :=
            (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hj])
          let p₂ : SuppIdx B := ⟨(i₂, j₂), by simpa [hp1, hp2] using p.2⟩
          have h2 := (isFracCoverFeasible_iff.mp hτB.1).1 p₂
          have hcongr : (∑ R₂ : MonoRect B with p₂.1.1 ∈ R₂.1.1 ∧ p₂.1.2 ∈ R₂.1.2, τB R₂) =
              ∑ R₂ : MonoRect B with
                p.1.1 ∈ (inrRect R₂).1.1 ∧ p.1.2 ∈ (inrRect R₂).1.2, τB R₂ :=
            Finset.sum_congr (by
              ext R₂; simp only [inrRect, p₂, hp1, hp2, ← Fin.natAddEmb_apply, Finset.mem_map'])
              fun _ _ ↦ rfl
          exact le_add_of_nonneg_of_le
            (Finset.sum_nonneg fun R₁ _ ↦ hτA_nn R₁) (h2.trans_eq hcongr)
    simpa [Fintype.sum_sum_type, hEqA, hEqB] using hle
  · obtain ⟨μA, hμA, hEqA⟩ := exists_optimal_fracFooling A
    obtain ⟨μB, hμB, hEqB⟩ := exists_optimal_fracFooling B
    let eFun : SuppIdx A ⊕ SuppIdx B → SuppIdx (directSumMat A B) := fun x ↦
      match x with
      | .inl p₁ => ⟨(Fin.castAdd m₂ p₁.1.1, Fin.castAdd n₂ p₁.1.2), by simpa using p₁.2⟩
      | .inr p₂ => ⟨(Fin.natAdd m₁ p₂.1.1, Fin.natAdd n₁ p₂.1.2), by simpa using p₂.2⟩
    have hinj : Function.Injective eFun := by
      rintro (p₁ | p₂) (q₁ | q₂) h <;> have h1 := congrArg (·.1.1.1) h <;>
        have h2 := congrArg (·.1.2.1) h <;> dsimp only [eFun] at h1 h2 <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h1 h2
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
      · omega
      · omega
      · exact congrArg Sum.inr
          (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    have hsurj : Function.Surjective eFun := fun p ↦ by
      rcases hi : finSumFinEquiv.symm p.1.1 with i₁ | i₂ <;>
        rcases hj : finSumFinEquiv.symm p.1.2 with j₁ | j₂
      · have h1 : p.1.1 = Fin.castAdd m₂ i₁ :=
          (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hi])
        have h2 : p.1.2 = Fin.castAdd n₂ j₁ :=
          (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hj])
        exact ⟨.inl ⟨(i₁, j₁), by simpa [h1, h2] using p.2⟩,
          Subtype.ext (Prod.ext h1.symm h2.symm)⟩
      · exfalso; have := p.2; simp [directSumMat_apply, hi, hj] at this
      · exfalso; have := p.2; simp [directSumMat_apply, hi, hj] at this
      · have h1 : p.1.1 = Fin.natAdd m₁ i₂ :=
          (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hi])
        have h2 : p.1.2 = Fin.natAdd n₁ j₂ :=
          (finSumFinEquiv.apply_symm_apply _).symm.trans (by simp [hj])
        exact ⟨.inr ⟨(i₂, j₂), by simpa [h1, h2] using p.2⟩,
          Subtype.ext (Prod.ext h1.symm h2.symm)⟩
    let e : SuppIdx A ⊕ SuppIdx B ≃ SuppIdx (directSumMat A B) :=
      Equiv.ofBijective eFun ⟨hinj, hsurj⟩
    let μ : SuppIdx (directSumMat A B) → ℝ := fun p ↦ Sum.elim μA μB (e.symm p)
    have hμ_nonneg : ∀ p, 0 ≤ μ p := fun p ↦ by
      dsimp only [μ]; rcases e.symm p with p₁ | p₂
      · exact (isFracFoolingFeasible_iff.mp hμA.1).2 p₁
      · exact (isFracFoolingFeasible_iff.mp hμB.1).2 p₂
    have hfeas : IsFracFoolingFeasible (directSumMat A B) μ := by
      rw [isFracFoolingFeasible_iff]
      refine ⟨fun R ↦ ?_, hμ_nonneg⟩
      let XA := Finset.univ.filter fun i₁ : Fin m₁ ↦ Fin.castAdd m₂ i₁ ∈ R.1.1
      let YA := Finset.univ.filter fun j₁ : Fin n₁ ↦ Fin.castAdd n₂ j₁ ∈ R.1.2
      let XB := Finset.univ.filter fun i₂ : Fin m₂ ↦ Fin.natAdd m₁ i₂ ∈ R.1.1
      let YB := Finset.univ.filter fun j₂ : Fin n₂ ↦ Fin.natAdd n₁ j₂ ∈ R.1.2
      let RA : MonoRect A := ⟨(XA, YA), fun i₁ hi₁ j₁ hj₁ ↦ by
        rw [Finset.mem_filter] at hi₁ hj₁; simpa using R.2 _ hi₁.2 _ hj₁.2⟩
      let RB : MonoRect B := ⟨(XB, YB), fun i₂ hi₂ j₂ hj₂ ↦ by
        rw [Finset.mem_filter] at hi₂ hj₂; simpa using R.2 _ hi₂.2 _ hj₂.2⟩
      have hsplit : (∑ p : SuppIdx (directSumMat A B) with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p) =
          (∑ p₁ : SuppIdx A with p₁.1.1 ∈ RA.1.1 ∧ p₁.1.2 ∈ RA.1.2, μA p₁) +
            (∑ p₂ : SuppIdx B with p₂.1.1 ∈ RB.1.1 ∧ p₂.1.2 ∈ RB.1.2, μB p₂) := by
        classical
        rw [Finset.sum_filter, ← Fintype.sum_equiv e
          (fun x ↦ if (e x).1.1 ∈ R.1.1 ∧ (e x).1.2 ∈ R.1.2 then μ (e x) else 0)
          (fun p ↦ if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then μ p else 0) fun _ ↦ rfl,
          Fintype.sum_sum_type, Finset.sum_filter, Finset.sum_filter]
        congr 1
        · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          simp [μ, RA, XA, YA, show (e (.inl p₁)).1.1 = Fin.castAdd m₂ p₁.1.1 from rfl,
            show (e (.inl p₁)).1.2 = Fin.castAdd n₂ p₁.1.2 from rfl]
        · refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          simp [μ, RB, XB, YB, show (e (.inr p₂)).1.1 = Fin.natAdd m₁ p₂.1.1 from rfl,
            show (e (.inr p₂)).1.2 = Fin.natAdd n₁ p₂.1.2 from rfl]
      rw [hsplit]
      by_cases hA_ne : XA.Nonempty ∧ YA.Nonempty
      · rcases hA_ne with ⟨⟨_, _⟩, ⟨j₁, hj₁⟩⟩
        have hB0 : (∑ p₂ : SuppIdx B with p₂.1.1 ∈ RB.1.1 ∧ p₂.1.2 ∈ RB.1.2, μB p₂) = 0 :=
          Finset.sum_eq_zero fun p₂ hp₂ ↦ by
            have hi₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).2.1).2
            have h0 := R.2 _ hi₂ _ (Finset.mem_filter.mp hj₁).2; simp at h0
        linarith [(isFracFoolingFeasible_iff.mp hμA.1).1 RA]
      · have hA0 : (∑ p₁ : SuppIdx A with p₁.1.1 ∈ RA.1.1 ∧ p₁.1.2 ∈ RA.1.2, μA p₁) = 0 :=
          Finset.sum_eq_zero fun p₁ hp₁ ↦ False.elim <| hA_ne
            ⟨⟨p₁.1.1, (Finset.mem_filter.mp hp₁).2.1⟩,
              ⟨p₁.1.2, (Finset.mem_filter.mp hp₁).2.2⟩⟩
        linarith [(isFracFoolingFeasible_iff.mp hμB.1).1 RB]
    have hsum :
        ∑ p : SuppIdx (directSumMat A B), μ p = fractionalCover A + fractionalCover B := by
      rw [← hEqA, ← hEqB]; simp only [μ]
      rw [Fintype.sum_equiv e.symm _ (Sum.elim μA μB) fun _ ↦ rfl, Fintype.sum_sum_type]; rfl
    exact hsum.symm.trans_le (le_fractionalCover_of_dualFeasible hfeas)

/-- Multiplicativity of `fractionalCover` under Kronecker product:
`F(A ⊗ B) = F(A) · F(B)`. -/
theorem fractionalCover_kronMat {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    fractionalCover (kronMat A B) = fractionalCover A * fractionalCover B := by
  have pos_left : ∀ {i₁ : Fin m₁} {i₂ : Fin m₂} {j₁ : Fin n₁} {j₂ : Fin n₂},
      0 < A i₁ j₁ * B i₂ j₂ → 0 < A i₁ j₁ := fun {i₁ i₂ j₁ j₂} h ↦
    lt_of_le_of_ne (hA i₁ j₁) fun h0 ↦ by simp [← h0] at h
  have pos_right : ∀ {i₁ : Fin m₁} {i₂ : Fin m₂} {j₁ : Fin n₁} {j₂ : Fin n₂},
      0 < A i₁ j₁ * B i₂ j₂ → 0 < B i₂ j₂ := fun {i₁ i₂ j₁ j₂} h ↦
    lt_of_le_of_ne (hB i₂ j₂) fun h0 ↦ by simp [← h0] at h
  refine le_antisymm ?_ ?_
  · obtain ⟨τA, hτA, hEqA⟩ := exists_optimal_fracCover A
    obtain ⟨τB, hτB, hEqB⟩ := exists_optimal_fracCover B
    let prodRect : MonoRect A × MonoRect B → MonoRect (kronMat A B) := fun pR ↦
      ⟨((pR.1.1.1 ×ˢ pR.2.1.1).map finProdFinEquiv.toEmbedding,
        (pR.1.1.2 ×ˢ pR.2.1.2).map finProdFinEquiv.toEmbedding), fun i hi j hj ↦ by
        rw [Finset.mem_map] at hi hj
        rcases hi with ⟨⟨i₁, i₂⟩, hi', rfl⟩; rcases hj with ⟨⟨j₁, j₂⟩, hj', rfl⟩
        rw [Finset.mem_product] at hi' hj'
        dsimp only [Equiv.coe_toEmbedding]; rw [kronMat_finProdFinEquiv]
        exact mul_pos (pR.1.2 i₁ hi'.1 j₁ hj'.1) (pR.2.2 i₂ hi'.2 j₂ hj'.2)⟩
    have hτA_nn : ∀ R₁, 0 ≤ τA R₁ := (isFracCoverFeasible_iff.mp hτA.1).2
    have hτB_nn : ∀ R₂, 0 ≤ τB R₂ := (isFracCoverFeasible_iff.mp hτB.1).2
    have hle := fractionalCover_le_of_coverMap prodRect (fun pR ↦ τA pR.1 * τB pR.2)
      (fun pR ↦ mul_nonneg (hτA_nn _) (hτB_nn _)) fun p ↦ by
        classical
        have hpos : 0 < A (finProdFinEquiv.symm p.1.1).1 (finProdFinEquiv.symm p.1.2).1 *
            B (finProdFinEquiv.symm p.1.1).2 (finProdFinEquiv.symm p.1.2).2 := by
          simpa [kronMat_apply] using p.2
        let p₁ : SuppIdx A :=
          ⟨((finProdFinEquiv.symm p.1.1).1, (finProdFinEquiv.symm p.1.2).1), pos_left hpos⟩
        let p₂ : SuppIdx B :=
          ⟨((finProdFinEquiv.symm p.1.1).2, (finProdFinEquiv.symm p.1.2).2), pos_right hpos⟩
        have hsub : Finset.univ.filter (fun pR : MonoRect A × MonoRect B ↦
              (p₁.1.1 ∈ pR.1.1.1 ∧ p₁.1.2 ∈ pR.1.1.2) ∧
                (p₂.1.1 ∈ pR.2.1.1 ∧ p₂.1.2 ∈ pR.2.1.2)) ⊆
            Finset.univ.filter (fun pR : MonoRect A × MonoRect B ↦
              p.1.1 ∈ (prodRect pR).1.1 ∧ p.1.2 ∈ (prodRect pR).1.2) := fun pR hpR ↦ by
          rw [Finset.mem_filter] at hpR ⊢
          refine ⟨Finset.mem_univ _,
            Finset.mem_map.mpr ⟨finProdFinEquiv.symm p.1.1,
              Finset.mem_product.mpr ⟨hpR.2.1.1, hpR.2.2.1⟩, finProdFinEquiv.apply_symm_apply _⟩,
            Finset.mem_map.mpr ⟨finProdFinEquiv.symm p.1.2,
              Finset.mem_product.mpr ⟨hpR.2.1.2, hpR.2.2.2⟩, finProdFinEquiv.apply_symm_apply _⟩⟩
        have hfact := sum_filter_prod_mul
          (fun R₁ : MonoRect A ↦ p₁.1.1 ∈ R₁.1.1 ∧ p₁.1.2 ∈ R₁.1.2)
          (fun R₂ : MonoRect B ↦ p₂.1.1 ∈ R₂.1.1 ∧ p₂.1.2 ∈ R₂.1.2) τA τB
        have hmul : (1 : ℝ) ≤ (∑ R₁ with p₁.1.1 ∈ R₁.1.1 ∧ p₁.1.2 ∈ R₁.1.2, τA R₁) *
            (∑ R₂ with p₂.1.1 ∈ R₂.1.1 ∧ p₂.1.2 ∈ R₂.1.2, τB R₂) := by
          simpa using mul_le_mul ((isFracCoverFeasible_iff.mp hτA.1).1 p₁)
            ((isFracCoverFeasible_iff.mp hτB.1).1 p₂) zero_le_one
            (Finset.sum_nonneg fun R₁ _ ↦ hτA_nn R₁)
        exact hmul.trans (hfact.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ mul_nonneg (hτA_nn _) (hτB_nn _)))
    simpa [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hEqA, hEqB] using hle
  · obtain ⟨μA, hμA, hEqA⟩ := exists_optimal_fracFooling A
    obtain ⟨μB, hμB, hEqB⟩ := exists_optimal_fracFooling B
    let e : SuppIdx A × SuppIdx B ≃ SuppIdx (kronMat A B) :=
      { toFun := fun ⟨p₁, p₂⟩ ↦
          ⟨(finProdFinEquiv (p₁.1.1, p₂.1.1), finProdFinEquiv (p₁.1.2, p₂.1.2)), by
            rw [kronMat_finProdFinEquiv]; exact mul_pos p₁.2 p₂.2⟩
        invFun := fun p ↦
          let hpos : 0 < A (finProdFinEquiv.symm p.1.1).1 (finProdFinEquiv.symm p.1.2).1 *
              B (finProdFinEquiv.symm p.1.1).2 (finProdFinEquiv.symm p.1.2).2 := by
            simpa [kronMat_apply] using p.2
          (⟨((finProdFinEquiv.symm p.1.1).1, (finProdFinEquiv.symm p.1.2).1), pos_left hpos⟩,
            ⟨((finProdFinEquiv.symm p.1.1).2, (finProdFinEquiv.symm p.1.2).2), pos_right hpos⟩)
        left_inv := fun ⟨_, _⟩ ↦ by
          dsimp only
          refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_)) <;>
            simp only [Equiv.symm_apply_apply]
        right_inv := fun p ↦ Subtype.ext (Prod.ext
          (finProdFinEquiv.apply_symm_apply p.1.1) (finProdFinEquiv.apply_symm_apply p.1.2)) }
    let μ : SuppIdx (kronMat A B) → ℝ := fun p ↦ μA (e.symm p).1 * μB (e.symm p).2
    have hμA_nn : ∀ p₁, 0 ≤ μA p₁ := (isFracFoolingFeasible_iff.mp hμA.1).2
    have hμB_nn : ∀ p₂, 0 ≤ μB p₂ := (isFracFoolingFeasible_iff.mp hμB.1).2
    have hfeas : IsFracFoolingFeasible (kronMat A B) μ := by
      rw [isFracFoolingFeasible_iff]
      refine ⟨fun R ↦ ?_, fun _ ↦ mul_nonneg (hμA_nn _) (hμB_nn _)⟩
      classical
      let R₁ : MonoRect A :=
        ⟨(R.1.1.image (fun i ↦ (finProdFinEquiv.symm i).1),
          R.1.2.image (fun j ↦ (finProdFinEquiv.symm j).1)), fun i₁ hi₁ j₁ hj₁ ↦ by
        rw [Finset.mem_image] at hi₁ hj₁
        rcases hi₁ with ⟨i, hi, rfl⟩; rcases hj₁ with ⟨j, hj, rfl⟩
        exact pos_left (by simpa [kronMat_apply] using R.2 i hi j hj)⟩
      let R₂ : MonoRect B :=
        ⟨(R.1.1.image (fun i ↦ (finProdFinEquiv.symm i).2),
          R.1.2.image (fun j ↦ (finProdFinEquiv.symm j).2)), fun i₂ hi₂ j₂ hj₂ ↦ by
        rw [Finset.mem_image] at hi₂ hj₂
        rcases hi₂ with ⟨i, hi, rfl⟩; rcases hj₂ with ⟨j, hj, rfl⟩
        exact pos_right (by simpa [kronMat_apply] using R.2 i hi j hj)⟩
      have heq : (∑ p : SuppIdx (kronMat A B) with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p) =
          ∑ q : SuppIdx A × SuppIdx B with (e q).1.1 ∈ R.1.1 ∧ (e q).1.2 ∈ R.1.2,
            μA q.1 * μB q.2 := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact (Fintype.sum_equiv e
          (fun q ↦ if (e q).1.1 ∈ R.1.1 ∧ (e q).1.2 ∈ R.1.2 then μA q.1 * μB q.2 else 0)
          (fun p ↦ if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then μ p else 0) fun q ↦ by simp [μ]).symm
      have hsub : Finset.univ.filter (fun q : SuppIdx A × SuppIdx B ↦
            (e q).1.1 ∈ R.1.1 ∧ (e q).1.2 ∈ R.1.2) ⊆
          Finset.univ.filter (fun q : SuppIdx A × SuppIdx B ↦
            (q.1.1.1 ∈ R₁.1.1 ∧ q.1.1.2 ∈ R₁.1.2) ∧
              (q.2.1.1 ∈ R₂.1.1 ∧ q.2.1.2 ∈ R₂.1.2)) := fun q hq ↦ by
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _,
          ⟨Finset.mem_image.mpr ⟨(e q).1.1, hq.2.1,
              congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (q.1.1.1, q.2.1.1))⟩,
            Finset.mem_image.mpr ⟨(e q).1.2, hq.2.2,
              congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (q.1.1.2, q.2.1.2))⟩⟩,
          ⟨Finset.mem_image.mpr ⟨(e q).1.1, hq.2.1,
              congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (q.1.1.1, q.2.1.1))⟩,
            Finset.mem_image.mpr ⟨(e q).1.2, hq.2.2,
              congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (q.1.1.2, q.2.1.2))⟩⟩⟩
      calc (∑ p : SuppIdx (kronMat A B) with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p)
          = ∑ q : SuppIdx A × SuppIdx B with (e q).1.1 ∈ R.1.1 ∧ (e q).1.2 ∈ R.1.2,
              μA q.1 * μB q.2 := heq
        _ ≤ ∑ q : SuppIdx A × SuppIdx B with
              (q.1.1.1 ∈ R₁.1.1 ∧ q.1.1.2 ∈ R₁.1.2) ∧
                (q.2.1.1 ∈ R₂.1.1 ∧ q.2.1.2 ∈ R₂.1.2), μA q.1 * μB q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (hμA_nn _) (hμB_nn _)
        _ = (∑ p₁ : SuppIdx A with p₁.1.1 ∈ R₁.1.1 ∧ p₁.1.2 ∈ R₁.1.2, μA p₁) *
              (∑ p₂ : SuppIdx B with p₂.1.1 ∈ R₂.1.1 ∧ p₂.1.2 ∈ R₂.1.2, μB p₂) :=
          sum_filter_prod_mul (fun p₁ : SuppIdx A ↦ p₁.1.1 ∈ R₁.1.1 ∧ p₁.1.2 ∈ R₁.1.2)
            (fun p₂ : SuppIdx B ↦ p₂.1.1 ∈ R₂.1.1 ∧ p₂.1.2 ∈ R₂.1.2) μA μB
        _ ≤ 1 * 1 := mul_le_mul ((isFracFoolingFeasible_iff.mp hμA.1).1 R₁)
            ((isFracFoolingFeasible_iff.mp hμB.1).1 R₂)
            (Finset.sum_nonneg fun p₂ _ ↦ hμB_nn p₂) zero_le_one
        _ = 1 := one_mul 1
    have hsum : ∑ p : SuppIdx (kronMat A B), μ p = fractionalCover A * fractionalCover B := by
      rw [← hEqA, ← hEqB]; simp only [μ]
      rw [Fintype.sum_equiv e.symm _ (fun q : SuppIdx A × SuppIdx B ↦ μA q.1 * μB q.2)
        fun _ ↦ rfl, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    exact hsum.symm.trans_le (le_fractionalCover_of_dualFeasible hfeas)

end AdditivityAndMultiplicativity

/-! ### 3. `t`-Fold Coverings and Asymptotic Fractional Cover Number -/

section TFoldCover

/-- A `t`-fold covering of `A` by monochromatic rectangles with integer multiplicities. -/
def IsTFoldCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ)
    (f : MonoRect A → ℕ) : Prop :=
  ∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R

theorem isTFoldCover_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ)
    (f : MonoRect A → ℕ) :
    IsTFoldCover A t f =
      (∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R) := by rfl

@[simp, grind =] theorem isTFoldCover_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {t : ℕ}
    {f : MonoRect A → ℕ} :
    IsTFoldCover A t f ↔ ∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R :=
  Iff.rfl

/-- The `t`-fold covering number `F_t(A)` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def tFoldCoverNum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) : ℕ :=
  sInf (Set.range fun f : { f : MonoRect A → ℕ //
    ∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R } ↦ ∑ R, f.1 R)

theorem tFoldCoverNum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    tFoldCoverNum A t = sInf (Set.range fun f : { f : MonoRect A → ℕ //
      ∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R } ↦
        ∑ R, f.1 R) := by rfl

private lemma exists_isTFoldCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    ∃ f : MonoRect A → ℕ, IsTFoldCover A t f := by
  refine ⟨fun _ ↦ t, fun p ↦ ?_⟩
  have hmem : singletonRect p ∈
      Finset.univ.filter (fun R : MonoRect A ↦ p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singletonRect]⟩
  simpa using Finset.single_le_sum (f := fun _ : MonoRect A ↦ t) (fun _ _ ↦ Nat.zero_le _) hmem

/-- Every `t`-fold cover `f` upper-bounds `tFoldCoverNum A t`. -/
theorem tFoldCoverNum_le_of_feasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {t : ℕ}
    {f : MonoRect A → ℕ} (hf : IsTFoldCover A t f) :
    tFoldCoverNum A t ≤ ∑ R, f R := by
  rw [tFoldCoverNum_def]
  exact Nat.sInf_le ⟨⟨f, hf⟩, rfl⟩

private lemma tFoldCoverNum_le_of_coverMap {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} {t : ℕ}
    {ι : Type*} [Fintype ι] (φ : ι → MonoRect B) (w : ι → ℕ)
    (hw_cov : ∀ p : SuppIdx B, t ≤ ∑ i with p.1.1 ∈ (φ i).1.1 ∧ p.1.2 ∈ (φ i).1.2, w i) :
    tFoldCoverNum B t ≤ ∑ i, w i := by
  let f : MonoRect B → ℕ := fun R ↦ ∑ i : ι, if R = φ i then w i else 0
  have hf : IsTFoldCover B t f := fun p ↦ by
    classical
    rw [sum_filter_sum_ite_eq (fun R : MonoRect B ↦ p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) φ w]
    exact hw_cov p
  exact (tFoldCoverNum_le_of_feasible hf).trans_eq (sum_sum_ite_eq φ w)

/-- Existence of a `t`-fold cover attaining `tFoldCoverNum A t`. -/
theorem exists_tFoldCoverNum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    ∃ f : MonoRect A → ℕ, IsTFoldCover A t f ∧ ∑ R, f R = tFoldCoverNum A t := by
  obtain ⟨f₀, hf₀⟩ := exists_isTFoldCover A t
  have hne : (Set.range fun f : { f : MonoRect A → ℕ //
      ∀ p : SuppIdx A, t ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, f R } ↦
        ∑ R, f.1 R).Nonempty :=
    ⟨_, ⟨⟨f₀, hf₀⟩, rfl⟩⟩
  obtain ⟨⟨f, hf⟩, hEq⟩ := Nat.sInf_mem hne
  exact ⟨f, hf, hEq⟩

/-- Subadditivity of `t ↦ (tFoldCoverNum A t : ℝ)`. -/
theorem subadditive_tFoldCoverNum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Subadditive (fun t : ℕ ↦ (tFoldCoverNum A t : ℝ)) := by
  intro s t
  obtain ⟨f₁, hf₁, hEq₁⟩ := exists_tFoldCoverNum A s
  obtain ⟨f₂, hf₂, hEq₂⟩ := exists_tFoldCoverNum A t
  have hf : IsTFoldCover A (s + t) (f₁ + f₂) := fun p ↦ by
    have h1 := hf₁ p; have h2 := hf₂ p
    simp only [Pi.add_apply, Finset.sum_add_distrib] at *
    omega
  have hnat : tFoldCoverNum A (s + t) ≤ tFoldCoverNum A s + tFoldCoverNum A t :=
    (tFoldCoverNum_le_of_feasible hf).trans_eq (by
      simp [Finset.sum_add_distrib, ← hEq₁, ← hEq₂])
  dsimp only; exact_mod_cast hnat

/-- The asymptotic fractional covering number `F^*(A) = inf_{t ≥ 1} F_t(A) / t`. -/
noncomputable def asympTFoldCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf ((fun t : ℕ ↦ (tFoldCoverNum A t : ℝ) / t) '' Set.Ici 1)

theorem asympTFoldCover_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    asympTFoldCover A = sInf ((fun t : ℕ ↦ (tFoldCoverNum A t : ℝ) / t) '' Set.Ici 1) := by rfl

private lemma bddBelow_tFoldCoverNum_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow (Set.range fun t : ℕ ↦ (tFoldCoverNum A t : ℝ) / t) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩

/-- For every `t ≥ 1`, `F^*(A) ≤ F_t(A) / t`. -/
theorem asympTFoldCover_le_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {t : ℕ} (ht : 1 ≤ t) :
    asympTFoldCover A ≤ (tFoldCoverNum A t : ℝ) / t :=
  csInf_le ((bddBelow_tFoldCoverNum_div A).mono (Set.image_subset_range _ _))
    ⟨t, Set.mem_Ici.mpr ht, rfl⟩

/-- `asympTFoldCover A` coincides with `Subadditive.lim`. -/
theorem asympTFoldCover_eq_subadditive_lim {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    asympTFoldCover A = (subadditive_tFoldCoverNum A).lim := by
  have hsub := subadditive_tFoldCoverNum A
  have hbdd := bddBelow_tFoldCoverNum_div A
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hsub.tendsto_lim hbdd) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact asympTFoldCover_le_div A ht
  · rw [asympTFoldCover_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hsub.lim_le_div hbdd (Nat.pos_iff_ne_zero.mp ht)

/-- Fekete convergence `F_t(A) / t → F^*(A)` as `t → ∞`. -/
theorem tendsto_tFoldCoverNum_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Tendsto (fun t : ℕ ↦ (tFoldCoverNum A t : ℝ) / t) atTop (𝓝 (asympTFoldCover A)) := by
  rw [asympTFoldCover_eq_subadditive_lim]
  exact (subadditive_tFoldCoverNum A).tendsto_lim (bddBelow_tFoldCoverNum_div A)

/-- Proposition `prop:fractionalcharacterization`: `F^*(A) = F(A)`. -/
theorem asympTFoldCover_eq_fractionalCover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    asympTFoldCover A = fractionalCover A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ, hEq⟩ := exists_optimal_fracCover A
    have hbound : ∀ t : ℕ, 1 ≤ t →
        asympTFoldCover A ≤ fractionalCover A + (Fintype.card (MonoRect A) : ℝ) / t := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      let f : MonoRect A → ℕ := fun R ↦ Nat.ceil ((t : ℝ) * τ R)
      have hf : IsTFoldCover A t f := fun p ↦ by
        have hmul : (t : ℝ) ≤
            ∑ R : MonoRect A with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, (t : ℝ) * τ R :=
          (le_mul_of_one_le_right ht_pos.le
            ((isFracCoverFeasible_iff.mp hτ.1).1 p)).trans_eq (Finset.mul_sum ..)
        exact_mod_cast hmul.trans (Finset.sum_le_sum fun R _ ↦ Nat.le_ceil _)
      have hsum_ceil : (∑ R : MonoRect A, (f R : ℝ)) ≤
          (t : ℝ) * fractionalCover A + (Fintype.card (MonoRect A) : ℝ) := by
        calc (∑ R : MonoRect A, (f R : ℝ))
            ≤ ∑ R : MonoRect A, ((t : ℝ) * τ R + 1) := Finset.sum_le_sum fun R _ ↦
              (Nat.ceil_lt_add_one (mul_nonneg ht_pos.le
                ((isFracCoverFeasible_iff.mp hτ.1).2 R))).le
          _ = (t : ℝ) * fractionalCover A + (Fintype.card (MonoRect A) : ℝ) := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum, hEq]
      have hdiv : (tFoldCoverNum A t : ℝ) / t ≤
          fractionalCover A + (Fintype.card (MonoRect A) : ℝ) / t := by
        rw [div_le_iff₀ ht_pos, add_mul, div_mul_cancel₀ _ ht_pos.ne',
          mul_comm (fractionalCover A)]
        exact (Nat.cast_le.mpr (tFoldCoverNum_le_of_feasible hf)).trans
          (by exact_mod_cast hsum_ceil)
      exact (asympTFoldCover_le_div A ht).trans hdiv
    have htend : Tendsto (fun t : ℕ ↦
        fractionalCover A + (Fintype.card (MonoRect A) : ℝ) / t) atTop
        (𝓝 (fractionalCover A)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hbound⟩)
  · rw [asympTFoldCover_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Set.mem_Ici.mp ht)
    obtain ⟨f, hf, hEq⟩ := exists_tFoldCoverNum A t
    let τ : MonoRect A → ℝ := fun R ↦ (f R : ℝ) / t
    have hfeas : IsFracCoverFeasible A τ := isFracCoverFeasible_iff.mpr ⟨fun p ↦ by
      have hp : (t : ℝ) ≤ ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, (f R : ℝ) := by
        exact_mod_cast hf p
      calc (1 : ℝ) = (t : ℝ) / t := (div_self ht_pos.ne').symm
        _ ≤ (∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, (f R : ℝ)) / t :=
          div_le_div_of_nonneg_right hp ht_pos.le
        _ = ∑ R with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, τ R := by simp [τ, Finset.sum_div],
      fun R ↦ div_nonneg (Nat.cast_nonneg _) ht_pos.le⟩
    exact (fractionalCover_le_of_feasible hfeas).trans_eq (by
      simp only [τ, ← Finset.sum_div]; norm_cast; rw [hEq])

end TFoldCover

/-! ### 4. Support Product Identity, `prop:fracorder`, and `AsymptoticSpectrum` -/

section PropFracOrderAndSpectrum

/-- Support product identity (`eq:supportrelation`) for entrywise nonnegative matrices. -/
theorem matrixSupport_mul_eq {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg)
    {i : Fin m} {j : Fin n} :
    (i, j) ∈ matrixSupport (B * C) ↔
      ∃ l : Fin k, (i, l) ∈ matrixSupport B ∧ (l, j) ∈ matrixSupport C := by
  simp only [mem_matrixSupport_iff, Matrix.mul_apply]
  constructor
  · intro h
    by_contra! hnot
    have hle : (∑ l : Fin k, B i l * C l j) ≤ 0 := Finset.sum_nonpos fun l _ ↦ by
      by_cases hBl : 0 < B i l
      · exact mul_nonpos_of_nonneg_of_nonpos (hB i l) (hnot l hBl)
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hBl) (hC l j)
    linarith
  · rintro ⟨l, hBl, hCl⟩
    have hpos : 0 < B i l * C l j := mul_pos hBl hCl
    have hle : B i l * C l j ≤ ∑ l' : Fin k, B i l' * C l' j :=
      Finset.single_le_sum (fun l' _ ↦ mul_nonneg (hB i l') (hC l' j)) (Finset.mem_univ l)
    linarith

private lemma tFoldCoverNum_transpose_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    tFoldCoverNum Aᵀ t ≤ tFoldCoverNum A t := by
  obtain ⟨f, hf, hEq⟩ := exists_tFoldCoverNum A t
  let swapRect : MonoRect A → MonoRect Aᵀ := fun R ↦
    ⟨(R.1.2, R.1.1), fun j hj i hi ↦ R.2 i hi j hj⟩
  refine (tFoldCoverNum_le_of_coverMap swapRect f fun p' ↦ ?_).trans_eq hEq
  let p : SuppIdx A := ⟨(p'.1.2, p'.1.1), p'.2⟩
  refine (hf p).trans_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext R
  simp [swapRect, p, and_comm]

/-- Transpose invariance of the `t`-fold covering number. -/
theorem tFoldCoverNum_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    tFoldCoverNum Aᵀ t = tFoldCoverNum A t := by
  refine le_antisymm (tFoldCoverNum_transpose_le A t) ?_
  simpa using tFoldCoverNum_transpose_le Aᵀ t

/-- Left product monotonicity of `tFoldCoverNum`: `F_t(B * C) ≤ F_t(B)` for nonnegative `B, C`. -/
theorem tFoldCoverNum_mul_le_left {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg)
    (t : ℕ) : tFoldCoverNum (B * C) t ≤ tFoldCoverNum B t := by
  obtain ⟨f, hf, hEq⟩ := exists_tFoldCoverNum B t
  let pushRect : MonoRect B → MonoRect (B * C) := fun R ↦
    ⟨(R.1.1, Finset.univ.filter fun j : Fin n ↦ ∃ l ∈ R.1.2, 0 < C l j), fun i hi j hj ↦ by
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨l, hl, hClj⟩
      exact mem_matrixSupport_iff.mp ((matrixSupport_mul_eq hB hC).mpr
        ⟨l, mem_matrixSupport_iff.mpr (R.2 i hi l hl), mem_matrixSupport_iff.mpr hClj⟩)⟩
  refine (tFoldCoverNum_le_of_coverMap pushRect f fun p ↦ ?_).trans_eq hEq
  obtain ⟨l, hBil, hClj⟩ := (matrixSupport_mul_eq hB hC).mp (mem_matrixSupport_iff.mpr p.2)
  let q : SuppIdx B := ⟨(p.1.1, l), mem_matrixSupport_iff.mp hBil⟩
  refine (hf q).trans (Finset.sum_le_sum_of_subset fun R hR ↦ ?_)
  rw [Finset.mem_filter] at hR ⊢
  refine ⟨Finset.mem_univ _, hR.2.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨l, hR.2.2, mem_matrixSupport_iff.mp hClj⟩⟩⟩

/-- Right product monotonicity of `tFoldCoverNum`: `F_t(B * C) ≤ F_t(C)` for nonnegative
`B, C`. -/
theorem tFoldCoverNum_mul_le_right {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg)
    (t : ℕ) : tFoldCoverNum (B * C) t ≤ tFoldCoverNum C t := by
  rw [← tFoldCoverNum_transpose (B * C) t, Matrix.transpose_mul, ← tFoldCoverNum_transpose C t]
  exact tFoldCoverNum_mul_le_left hC.transpose hB.transpose t

/-- Left product monotonicity of `fractionalCover`: `F(B * C) ≤ F(B)` for nonnegative `B, C`. -/
theorem fractionalCover_mul_le_left {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg) :
    fractionalCover (B * C) ≤ fractionalCover B := by
  rw [← asympTFoldCover_eq_fractionalCover, ← asympTFoldCover_eq_fractionalCover,
    asympTFoldCover_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Set.mem_Ici.mp ht)
  have hle : (tFoldCoverNum (B * C) t : ℝ) / t ≤ (tFoldCoverNum B t : ℝ) / t :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (tFoldCoverNum_mul_le_left hB hC t)) ht_pos.le
  exact (asympTFoldCover_le_div (B * C) ht).trans hle

/-- Right product monotonicity of `fractionalCover`: `F(B * C) ≤ F(C)` for nonnegative `B, C`. -/
theorem fractionalCover_mul_le_right {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg) :
    fractionalCover (B * C) ≤ fractionalCover C := by
  rw [← fractionalCover_transpose (B * C), Matrix.transpose_mul, ← fractionalCover_transpose C]
  exact fractionalCover_mul_le_left hC.transpose hB.transpose

/-- Proposition `prop:fracorder`: if `A = B * C` for nonnegative `B, C`, then
`F(A) ≤ min (F(B)) (F(C))`. -/
theorem fractionalCover_mul_le_min {m k n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ}
    (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg) (hEq : A = B * C) :
    fractionalCover A ≤ min (fractionalCover B) (fractionalCover C) := by
  subst hEq
  exact le_min (fractionalCover_mul_le_left hB hC) (fractionalCover_mul_le_right hB hC)

/-- Monotonicity of `fractionalCover` with respect to the restriction preorder `≤₊`. -/
theorem fractionalCover_le_of_nonnegMatrixLe {A B : NonnegMatrix} (h : A ≤₊ B) :
    fractionalCover A.val ≤ fractionalCover B.val := by
  rw [nonnegMatrixLe_iff] at h
  rcases h with ⟨X, Y, hX, hY, hEq⟩
  have h1 : fractionalCover A.val ≤ fractionalCover (X * B.val) := by
    rw [hEq]
    exact fractionalCover_mul_le_left (hX.mul B.nonneg) hY.transpose
  have h2 : fractionalCover (X * B.val) ≤ fractionalCover B.val :=
    fractionalCover_mul_le_right hX B.nonneg
  exact h1.trans h2

/-- Congruence `A ≅ B` preserves `fractionalCover`. -/
theorem NonnegMatrixCong.fractionalCover_eq {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    fractionalCover A.val = fractionalCover B.val :=
  le_antisymm (fractionalCover_le_of_nonnegMatrixLe h.nonnegMatrixLe)
    (fractionalCover_le_of_nonnegMatrixLe (nonnegMatrixCong_symm h).nonnegMatrixLe)

/-- Stable congruence equivalence `A ∼ B` preserves `fractionalCover`. -/
theorem NonnegMatrixEquiv.fractionalCover_eq {A B : NonnegMatrix} (h : NonnegMatrixEquiv A B) :
    fractionalCover A.val = fractionalCover B.val := by
  rcases nonnegMatrixEquiv_iff.mp h with ⟨a₁, a₂, b₁, b₂, hcong⟩
  have hA : fractionalCover (A ⊕ₘ zeroMat a₁ a₂).val = fractionalCover A.val := by
    simpa [NonnegMatrix.directSum_val, zeroMat_val] using
      fractionalCover_directSumMat A.val (zeroMat a₁ a₂).val
  have hB : fractionalCover (B ⊕ₘ zeroMat b₁ b₂).val = fractionalCover B.val := by
    simpa [NonnegMatrix.directSum_val, zeroMat_val] using
      fractionalCover_directSumMat B.val (zeroMat b₁ b₂).val
  rw [← hA, ← hB, hcong.fractionalCover_eq]

private noncomputable def fractionalNNReal (A : NonnegMatrix) : NNReal :=
  ⟨fractionalCover A.val, fractionalCover_nonneg A.val⟩

/-- The fractional cover number as an element of `Order.AsymptoticSpectrum NonnegMatrixQuot`. -/
noncomputable def fractionalSpectralPoint : Order.AsymptoticSpectrum NonnegMatrixQuot where
  toRingHom :=
    { toFun := NonnegMatrixQuot.lift fractionalNNReal fun _ _ h ↦ NNReal.eq h.fractionalCover_eq
      map_one' := by
        rw [← toQuot_idMat_one, NonnegMatrixQuot.lift_toQuot]
        apply NNReal.eq
        change fractionalCover (idMat 1).val = 1
        simp
      map_mul' := fun x y ↦ by
        rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
        rcases NonnegMatrixQuot.exists_rep y with ⟨B, rfl⟩
        rw [← toQuot_kron, NonnegMatrixQuot.lift_toQuot, NonnegMatrixQuot.lift_toQuot,
          NonnegMatrixQuot.lift_toQuot]
        exact NNReal.eq (fractionalCover_kronMat A.nonneg B.nonneg)
      map_zero' := by
        rw [← toQuot_zeroMat 0 0, NonnegMatrixQuot.lift_toQuot]
        apply NNReal.eq
        change fractionalCover (zeroMat 0 0).val = 0
        simp
      map_add' := fun x y ↦ by
        rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
        rcases NonnegMatrixQuot.exists_rep y with ⟨B, rfl⟩
        rw [← toQuot_directSum, NonnegMatrixQuot.lift_toQuot, NonnegMatrixQuot.lift_toQuot,
          NonnegMatrixQuot.lift_toQuot]
        exact NNReal.eq (fractionalCover_directSumMat A.val B.val) }
  monotone' := fun x y hxy ↦ by
    rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
    rcases NonnegMatrixQuot.exists_rep y with ⟨B, rfl⟩
    rw [toQuot_le_toQuot_iff] at hxy
    change NonnegMatrixQuot.lift fractionalNNReal _ (toQuot A) ≤
      NonnegMatrixQuot.lift fractionalNNReal _ (toQuot B)
    rw [NonnegMatrixQuot.lift_toQuot, NonnegMatrixQuot.lift_toQuot]
    exact NNReal.coe_le_coe.mp (fractionalCover_le_of_nonnegMatrixLe hxy)

/-- Real-valued evaluation of `fractionalSpectralPoint` on a representative `toQuot A`. -/
@[simp] theorem fractionalSpectralPoint_toQuot (A : NonnegMatrix) :
    (fractionalSpectralPoint (toQuot A) : ℝ) = fractionalCover A.val := by
  rw [Order.AsymptoticSpectrum.coe_def]
  have h : fractionalSpectralPoint.toRingHom (toQuot A) = fractionalNNReal A := by
    change NonnegMatrixQuot.lift fractionalNNReal _ (toQuot A) = fractionalNNReal A
    exact NonnegMatrixQuot.lift_toQuot _ _ A
  exact congrArg Subtype.val h

/-- Fractional cover number lower-bounds asymptotic nonnegative rank: `F(A) ≤ R̃_+(A)`. -/
theorem fractionalCover_le_asympNonnegRank (A : NonnegMatrix) :
    fractionalCover A.val ≤ asympNonnegRank A := by
  have h := Order.coe_asymptoticSpectrum_le_asymptoticSemiringRank
    fractionalSpectralPoint (toQuot A)
  simpa [asymptoticSemiringRank_toQuot] using h

end PropFracOrderAndSpectrum

/-! ### 5. Incomparability Between Rank and Fractional Cover Number -/

section Incomparability

/-- Explicit `4 × 4` binary matrix with `rank = 3` and `fractionalCover = 4`. -/
def incompMatA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 3 => (1 : ℝ)
    | _, _ => 0

/-- Definitional expansion of `incompMatA`. -/
theorem incompMatA_def :
    incompMatA = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 3 => (1 : ℝ)
      | _, _ => 0 := by rfl

/-- `incompMatA` is entrywise nonnegative. -/
theorem incompMatA_nonneg : incompMatA.IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [incompMatA_def]

/-- Matrix rank of `incompMatA` equals `3`. -/
theorem incompMatA_rank : incompMatA.rank = 3 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank_le_iff_exists_eq_mul]
    let L : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k ↦
      match i, k with
      | 0, 0 | 1, 1 | 2, 2 | 3, 1 | 3, 2 => 1
      | 3, 0 => -1
      | _, _ => 0
    let R : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k j ↦
      match k, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 => 1
      | _, _ => 0
    refine ⟨L, R, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [incompMatA_def, L, R, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Fin.castLEEmb (by decide), Fin.castLEEmb (by decide), ?_⟩
    rw [Matrix.det_fin_three]
    norm_num [incompMatA_def]

private def incompBoolA : Fin 4 → Fin 4 → Bool
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 3 => true
  | _, _ => false

private def rowRectListA : Fin 4 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0}, {0, 1}), ({1}, {0, 2}), ({2}, {1, 3}), ({3}, {2, 3})]

private lemma incompMatA_pos_iff_bool (i j : Fin 4) :
    0 < incompMatA i j ↔ incompBoolA i j = true := by
  fin_cases i <;> fin_cases j <;> simp [incompMatA_def, incompBoolA]

private lemma rowRectListA_valid :
    ∀ k i j : Fin 4,
      i ∈ (rowRectListA k).1 → j ∈ (rowRectListA k).2 → incompBoolA i j = true := by
  decide

private lemma rowRectListA_cover :
    ∀ i j : Fin 4, incompBoolA i j = true →
      i ∈ (rowRectListA i).1 ∧ j ∈ (rowRectListA i).2 := by
  decide

private lemma incompBoolA_rect_card_le_two :
    ∀ (x y : Fin 4 → Bool),
      (∀ i j : Fin 4, x i = true → y j = true → incompBoolA i j = true) →
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ x p.1 && y p.2).card ≤ 2 := by
  decide

/-- Fractional cover number of `incompMatA` equals `4`. -/
theorem incompMatA_fractionalCover : fractionalCover incompMatA = 4 := by
  refine le_antisymm ?_ ?_
  · let rowRect : Fin 4 → MonoRect incompMatA := fun k ↦
      ⟨rowRectListA k, fun i hi j hj ↦
        (incompMatA_pos_iff_bool i j).mpr (rowRectListA_valid k i j hi hj)⟩
    have hle := fractionalCover_le_of_coverMap rowRect (fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) fun p ↦ by
        have hmem : p.1.1 ∈ Finset.univ.filter (fun k : Fin 4 ↦
            p.1.1 ∈ (rowRect k).1.1 ∧ p.1.2 ∈ (rowRect k).1.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            rowRectListA_cover p.1.1 p.1.2 ((incompMatA_pos_iff_bool _ _).mp p.2)⟩
        simpa using Finset.single_le_sum (fun _ _ ↦ zero_le_one (α := ℝ)) hmem
    simpa using hle
  · let μ : SuppIdx incompMatA → ℝ := fun _ ↦ 1 / 2
    have hfeas : IsFracFoolingFeasible incompMatA μ := by
      rw [isFracFoolingFeasible_iff]
      refine ⟨fun R ↦ ?_, fun _ ↦ by norm_num⟩
      classical
      let x : Fin 4 → Bool := fun i ↦ decide (i ∈ R.1.1)
      let y : Fin 4 → Bool := fun j ↦ decide (j ∈ R.1.2)
      have hcard_bool := incompBoolA_rect_card_le_two x y fun i j hi hj ↦
        (incompMatA_pos_iff_bool i j).mp
          (R.2 i (decide_eq_true_eq.mp hi) j (decide_eq_true_eq.mp hj))
      have hcard : (Finset.univ.filter fun p : SuppIdx incompMatA ↦
          p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2).card ≤ 2 :=
        (Finset.card_le_card_of_injOn (fun p ↦ p.1)
          (fun p hp ↦ by
            have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp [x, y, hmem.1, hmem.2]⟩))
          (fun _ _ _ _ h ↦ Subtype.ext h)).trans hcard_bool
      calc (∑ p with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p)
          = ((Finset.univ.filter fun p : SuppIdx incompMatA ↦
              p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2).card : ℝ) * (1 / 2) := by
            simp [μ, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 2) := by gcongr; exact_mod_cast hcard
        _ = 1 := by norm_num
    have hcard_supp : Fintype.card (SuppIdx incompMatA) = 8 := by
      classical
      exact (Fintype.card_of_subtype _ fun p ↦ by simp [incompMatA_pos_iff_bool]).trans
        (by decide : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ incompBoolA p.1 p.2).card = 8)
    have hsum : ∑ p : SuppIdx incompMatA, μ p = 4 := by
      simp only [μ, Finset.sum_const, Finset.card_univ, hcard_supp, nsmul_eq_mul]; norm_num
    exact hsum.symm.trans_le (le_fractionalCover_of_dualFeasible hfeas)

/-- Explicit `4 × 4` binary matrix with `rank = 4` and `fractionalCover = 7 / 2`. -/
def incompMatB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 3 => (1 : ℝ)
    | _, _ => 0

/-- Definitional expansion of `incompMatB`. -/
theorem incompMatB_def :
    incompMatB = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 3 => (1 : ℝ)
      | _, _ => 0 := by rfl

/-- `incompMatB` is entrywise nonnegative. -/
theorem incompMatB_nonneg : incompMatB.IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [incompMatB_def]

/-- Matrix rank of `incompMatB` equals `4`. -/
theorem incompMatB_rank : incompMatB.rank = 4 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨1, incompMatB, (Matrix.one_mul _).symm⟩
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
    have hdet : incompMatB.det = 2 := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, incompMatB_def]; norm_num
    simp only [Function.Embedding.coe_refl, Matrix.submatrix_id_id]; linarith

private def incompBoolB : Fin 4 → Fin 4 → Bool
  | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 3 => true
  | _, _ => false

private def incompDualSupportB : Fin 4 → Fin 4 → Bool
  | 0, 0 | 0, 2 | 1, 1 | 1, 2 | 2, 3 | 3, 0 | 3, 1 => true
  | _, _ => false

private def rectListB : Fin 7 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0}, {0, 2, 3}), ({3}, {0, 1, 3}), ({0, 3}, {0, 3}), ({0, 2}, {2, 3}),
    ({2, 3}, {1, 3}), ({1, 2}, {1, 2}), ({1}, {1, 2})]

private lemma incompMatB_pos_iff_bool (i j : Fin 4) :
    0 < incompMatB i j ↔ incompBoolB i j = true := by
  fin_cases i <;> fin_cases j <;> simp [incompMatB_def, incompBoolB]

private lemma rectListB_valid :
    ∀ (k : Fin 7) (i j : Fin 4),
      i ∈ (rectListB k).1 → j ∈ (rectListB k).2 → incompBoolB i j = true := by
  decide

private lemma rectListB_two_cover :
    ∀ i j : Fin 4, incompBoolB i j = true →
      2 ≤ (Finset.univ.filter fun k : Fin 7 ↦
        i ∈ (rectListB k).1 ∧ j ∈ (rectListB k).2).card := by
  decide

private lemma incompBoolB_dual_card_le_two :
    ∀ (x y : Fin 4 → Bool),
      (∀ i j : Fin 4, x i = true → y j = true → incompBoolB i j = true) →
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        (x p.1 && y p.2) && incompDualSupportB p.1 p.2).card ≤ 2 := by
  decide

/-- Fractional cover number of `incompMatB` equals `7 / 2`. -/
theorem incompMatB_fractionalCover : fractionalCover incompMatB = 7 / 2 := by
  refine le_antisymm ?_ ?_
  · let coverRect : Fin 7 → MonoRect incompMatB := fun k ↦
      ⟨rectListB k, fun i hi j hj ↦
        (incompMatB_pos_iff_bool i j).mpr (rectListB_valid k i j hi hj)⟩
    have hle := fractionalCover_le_of_coverMap coverRect (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num) fun p ↦ by
        have hcount := rectListB_two_cover p.1.1 p.1.2 ((incompMatB_pos_iff_bool _ _).mp p.2)
        calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
          _ ≤ ((Finset.univ.filter fun k : Fin 7 ↦
                p.1.1 ∈ (coverRect k).1.1 ∧ p.1.2 ∈ (coverRect k).1.2).card : ℝ) * (1 / 2) := by
              gcongr; exact_mod_cast hcount
          _ = ∑ k : Fin 7 with p.1.1 ∈ (coverRect k).1.1 ∧ p.1.2 ∈ (coverRect k).1.2,
                (1 / 2 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    exact hle.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; norm_num)
  · let μ : SuppIdx incompMatB → ℝ := fun p ↦
      if incompDualSupportB p.1.1 p.1.2 = true then 1 / 2 else 0
    have hfeas : IsFracFoolingFeasible incompMatB μ := by
      rw [isFracFoolingFeasible_iff]
      refine ⟨fun R ↦ ?_, fun p ↦ by dsimp only [μ]; split_ifs <;> norm_num⟩
      classical
      let x : Fin 4 → Bool := fun i ↦ decide (i ∈ R.1.1)
      let y : Fin 4 → Bool := fun j ↦ decide (j ∈ R.1.2)
      have hcard_bool := incompBoolB_dual_card_le_two x y fun i j hi hj ↦
        (incompMatB_pos_iff_bool i j).mp
          (R.2 i (decide_eq_true_eq.mp hi) j (decide_eq_true_eq.mp hj))
      let S := Finset.univ.filter fun p : SuppIdx incompMatB ↦
        (p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) ∧ incompDualSupportB p.1.1 p.1.2 = true
      have hcard : S.card ≤ 2 :=
        (Finset.card_le_card_of_injOn (fun p ↦ p.1)
          (fun p hp ↦ by
            have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp [x, y, hmem.1.1, hmem.1.2, hmem.2]⟩))
          (fun _ _ _ _ h ↦ Subtype.ext h)).trans hcard_bool
      have hsum_eq : (∑ p : SuppIdx incompMatB with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p) =
          (S.card : ℝ) * (1 / 2) := by
        rw [Finset.sum_filter]
        calc (∑ p : SuppIdx incompMatB,
                if p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2 then μ p else 0)
            = ∑ p : SuppIdx incompMatB,
                if (p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2) ∧
                  incompDualSupportB p.1.1 p.1.2 = true then (1 / 2 : ℝ) else 0 :=
              Finset.sum_congr rfl fun p _ ↦ by dsimp only [μ]; split_ifs <;> simp_all
          _ = (S.card : ℝ) * (1 / 2) := by
              rw [← Finset.sum_filter]; simp [S, Finset.sum_const, nsmul_eq_mul]
      calc (∑ p with p.1.1 ∈ R.1.1 ∧ p.1.2 ∈ R.1.2, μ p)
          = (S.card : ℝ) * (1 / 2) := hsum_eq
        _ ≤ 2 * (1 / 2) := by gcongr; exact_mod_cast hcard
        _ = 1 := by norm_num
    have hcard_dual : (Finset.univ.filter fun p : SuppIdx incompMatB ↦
        incompDualSupportB p.1.1 p.1.2 = true).card = 7 := by
      classical
      rw [← (by decide : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          incompBoolB p.1 p.2 && incompDualSupportB p.1 p.2).card = 7)]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
          ⟨(incompMatB_pos_iff_bool p.1.1 p.1.2).mp p.2, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ by
          rcases Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hq).2 with ⟨hqB, hqD⟩
          exact ⟨⟨q, (incompMatB_pos_iff_bool q.1 q.2).mpr hqB⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqD⟩, rfl⟩)
    have hsum : ∑ p : SuppIdx incompMatB, μ p = 7 / 2 := by
      classical
      simp only [μ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_dual]; norm_num
    exact hsum.symm.trans_le (le_fractionalCover_of_dualFeasible hfeas)

/-- Matrix rank and fractional cover number are incomparable on `NonnegMatrix`. -/
theorem exists_rank_incomparable_fractionalCover :
    ∃ A B : NonnegMatrix,
      (A.val.rank : ℝ) < fractionalCover A.val ∧ fractionalCover B.val < (B.val.rank : ℝ) := by
  refine ⟨⟨4, 4, incompMatA, incompMatA_nonneg⟩, ⟨4, 4, incompMatB, incompMatB_nonneg⟩, ?_, ?_⟩
  · dsimp only; rw [incompMatA_rank, incompMatA_fractionalCover]; norm_num
  · dsimp only; rw [incompMatB_fractionalCover, incompMatB_rank]; norm_num

end Incomparability

end Papers.arxiv_2308_07187
