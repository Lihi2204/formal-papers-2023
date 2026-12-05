module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import PaperLib.Analysis.Complex.BlochCarleson.CarlesonTail
public import PaperLib.Analysis.Complex.BlochCarleson.ShapiroShields
public import PaperLib.Analysis.InnerProductSpace.FrameOperator
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

/-!
# Carleson Frames: Core Definitions

Core 1-based (`ℕ+`) definitions and bridges for Christensen, Hasannasab, Philipp, and Stoeva,
*The mystery of Carleson frames* (`arXiv:2312.11978`):

- Introduction (`main.tex:682-685`): `carlesonCondition` on `ℕ+ → ℂ` and
  equivalences (`carlesonCondition_iff_isUniformlySeparatedSeq`, `carlesonCondition_iff_nat`,
  `carlesonCondition_of_nat`) with `Complex.IsUniformlySeparatedSeq`.
- Carleson diagonal operator, seed vector, and multiplier equivalence (`main.tex:688-695, 750-758`):
  `carlesonDiagCLM`, `carlesonSeedVector`, and `diagMultiplierCLE`.
- Section 2 open weaving conjecture (`main.tex:917-922`): `carlesonFrameWeavingConjecture`.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp

/-! ### 1. 1-Based Carleson Condition and Bridges -/

section CarlesonCondition

private lemma norm_sub_div_norm_one_sub_star_mul (a b : ℂ) :
    ‖a - b‖ / ‖1 - star a * b‖ = TauCeti.pseudoHyperbolicExpr a b := by
  rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_sub_rev, RCLike.star_def]

/-- The 1-based Carleson separation condition (`\label{carleson}`, `main.tex:682-685`) for a
sequence `Λ : ℕ+ → ℂ` in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def carlesonCondition (Λ : ℕ+ → ℂ) : Prop :=
  (∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ+,
      (Multipliable fun k : {k : ℕ+ // k ≠ n} ↦
        ‖Λ k.1 - Λ n‖ / ‖1 - star (Λ k.1) * Λ n‖) ∧
      δ ≤ ∏' k : {k : ℕ+ // k ≠ n},
        ‖Λ k.1 - Λ n‖ / ‖1 - star (Λ k.1) * Λ n‖

/-- Definitional unfolding of `carlesonCondition`. -/
theorem carlesonCondition_def (Λ : ℕ+ → ℂ) :
    carlesonCondition Λ =
      ((∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ+,
          (Multipliable fun k : {k : ℕ+ // k ≠ n} ↦
            ‖Λ k.1 - Λ n‖ / ‖1 - star (Λ k.1) * Λ n‖) ∧
          δ ≤ ∏' k : {k : ℕ+ // k ≠ n},
            ‖Λ k.1 - Λ n‖ / ‖1 - star (Λ k.1) * Λ n‖) := by rfl

/-- Bridge between the 1-based Carleson condition and `Complex.IsUniformlySeparatedSeq` on
`ℕ+ → ℂ`. -/
@[simp]
theorem carlesonCondition_iff_isUniformlySeparatedSeq {Λ : ℕ+ → ℂ} :
    carlesonCondition Λ ↔ Complex.IsUniformlySeparatedSeq Λ := by
  rw [carlesonCondition_def, Complex.isUniformlySeparatedSeq_iff]
  simp_rw [norm_sub_div_norm_one_sub_star_mul]

/-- Equivalence between `carlesonCondition Λ` on `ℕ+ → ℂ` and `Complex.IsUniformlySeparatedSeq`
on the 0-based reindexing `k ↦ Λ k.succPNat`. -/
theorem carlesonCondition_iff_nat {Λ : ℕ+ → ℂ} :
    carlesonCondition Λ ↔ Complex.IsUniformlySeparatedSeq (fun k : ℕ ↦ Λ k.succPNat) := by
  rw [carlesonCondition_iff_isUniformlySeparatedSeq]
  refine ⟨fun h ↦ h.comp_injective Equiv.pnatEquivNat.symm.injective, fun h ↦ ?_⟩
  have hcomp := h.comp_injective Equiv.pnatEquivNat.injective
  simpa only [Function.comp_def, Equiv.pnatEquivNat_apply, PNat.succPNat_natPred] using hcomp

/-- Equivalence between `Complex.IsUniformlySeparatedSeq` on `z : ℕ → ℂ` and `carlesonCondition`
on its 1-based shift `k ↦ z ((k : ℕ) - 1)`. -/
theorem carlesonCondition_of_nat {z : ℕ → ℂ} :
    Complex.IsUniformlySeparatedSeq z ↔ carlesonCondition (fun k : ℕ+ ↦ z (k - 1)) := by
  rw [carlesonCondition_iff_isUniformlySeparatedSeq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, Equiv.pnatEquivNat_apply, PNat.natPred] using
      h.comp_injective Equiv.pnatEquivNat.injective
  · have hcomp := h.comp_injective Equiv.pnatEquivNat.symm.injective
    simpa only [Function.comp_def, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
      Nat.succ_sub_one] using hcomp

end CarlesonCondition

/-! ### 2. Carleson Operator, Seed Vector, Multiplier Equivalence, and Weaving Conjecture -/

section CoreObjects

/-- Boundedness in `ℓ^∞` for any uniformly bounded sequence. -/
theorem memℓp_infty_of_bound {ι 𝕜 : Type*} [NormedField 𝕜] {m : ι → 𝕜} {C : ℝ}
    (hC : ∀ k : ι, ‖m k‖ ≤ C) : Memℓp m ∞ :=
  memℓp_infty ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩

private lemma clm_eq_of_apply_basis' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {T₁ T₂ : H →L[ℂ] H}
    (h : ∀ k : ℕ+, T₁ (e k) = T₂ (e k)) : T₁ = T₂ := by
  ext x
  have h₁ : HasSum (fun k : ℕ+ ↦ e.repr x k • T₁ (e k)) (T₁ x) := by
    simpa only [map_smul] using T₁.hasSum (e.hasSum_repr x)
  have h₂ : HasSum (fun k : ℕ+ ↦ e.repr x k • T₂ (e k)) (T₂ x) := by
    simpa only [map_smul] using T₂.hasSum (e.hasSum_repr x)
  simp_rw [h] at h₁
  exact h₁.unique h₂

/-- Bounded diagonal operator `T` on `H` defined on the Hilbert basis `e : HilbertBasis ℕ+ ℂ H`
by `T (e k) = Λ k • e k` for `Λ` taking values in `Metric.ball (0 : ℂ) 1`. -/
def carlesonDiagCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hΛ : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) : H →L[ℂ] H :=
  InnerProductSpace.basisDiagonalCLM e (InnerProductSpace.memℓp_infty_of_mem_ball_one hΛ)

/-- Definitional equation for `carlesonDiagCLM`. -/
theorem carlesonDiagCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hΛ : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) :
    carlesonDiagCLM e hΛ =
      InnerProductSpace.basisDiagonalCLM e
        (InnerProductSpace.memℓp_infty_of_mem_ball_one hΛ) := by
  rfl

/-- Coordinate action of `carlesonDiagCLM` in `e.repr`. -/
@[simp]
theorem repr_carlesonDiagCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hΛ : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) (x : H) (k : ℕ+) :
    e.repr (carlesonDiagCLM e hΛ x) k = Λ k * e.repr x k := by
  rw [carlesonDiagCLM_def, InnerProductSpace.repr_basisDiagonalCLM_apply]

/-- Action of `carlesonDiagCLM` on basis vectors `e k`. -/
@[simp]
theorem carlesonDiagCLM_apply_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hΛ : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) (k : ℕ+) :
    carlesonDiagCLM e hΛ (e k) = Λ k • e k := by
  rw [carlesonDiagCLM_def, InnerProductSpace.basisDiagonalCLM_apply_basis]

/-- Seed vector `φ = ∑' k : ℕ+, (m k * √(1 - ‖Λ k‖ ^ 2)) • e k` (`\label{232111a}`,
`main.tex:693, 757`). -/
def carlesonSeedVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) (Λ m : ℕ+ → ℂ) : H :=
  ∑' k : ℕ+, (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k

/-- Definitional unfolding of `carlesonSeedVector`. -/
theorem carlesonSeedVector_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) (Λ m : ℕ+ → ℂ) :
    carlesonSeedVector e Λ m = ∑' k : ℕ+, (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k := by rfl

/-- Congruence of `carlesonSeedVector` under pointwise equality of coefficients. -/
theorem carlesonSeedVector_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ₁ Λ₂ m₁ m₂ : ℕ+ → ℂ}
    (h : ∀ k : ℕ+, m₁ k * (√(1 - ‖Λ₁ k‖ ^ 2) : ℂ) = m₂ k * (√(1 - ‖Λ₂ k‖ ^ 2) : ℂ)) :
    carlesonSeedVector e Λ₁ m₁ = carlesonSeedVector e Λ₂ m₂ := by
  simp only [carlesonSeedVector_def]
  exact tsum_congr fun k ↦ by rw [h k]

/-- Continuous linear equivalence on `H` scaling each Hilbert basis vector `e k` by `m k` when
`0 < C₁ ≤ ‖m k‖ ≤ C₂`. -/
def diagMultiplierCLE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    H ≃L[ℂ] H :=
  let M : H →L[ℂ] H := InnerProductSpace.basisDiagonalCLM e (memℓp_infty_of_bound hhi)
  let M_inv : H →L[ℂ] H := InnerProductSpace.basisDiagonalCLM e <|
    memℓp_infty_of_bound (C := C₁⁻¹) fun k ↦ by
      rw [norm_inv]
      exact inv_anti₀ hC₁ (hlo k)
  ContinuousLinearEquiv.equivOfInverse' M M_inv
    (clm_eq_of_apply_basis' e fun k ↦ by
      have hm_ne : m k ≠ 0 := norm_ne_zero_iff.mp (hC₁.trans_le (hlo k)).ne'
      simp [M, M_inv, smul_smul, inv_mul_cancel₀ hm_ne])
    (clm_eq_of_apply_basis' e fun k ↦ by
      have hm_ne : m k ≠ 0 := norm_ne_zero_iff.mp (hC₁.trans_le (hlo k)).ne'
      simp [M, M_inv, smul_smul, mul_inv_cancel₀ hm_ne])

/-- Underlying `ContinuousLinearMap` coercion of `diagMultiplierCLE`. -/
theorem coe_diagMultiplierCLE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    (diagMultiplierCLE e hC₁ hlo hhi : H →L[ℂ] H) =
      InnerProductSpace.basisDiagonalCLM e (memℓp_infty_of_bound hhi) := by
  rfl

/-- Definitional application formula for `diagMultiplierCLE`. -/
theorem diagMultiplierCLE_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) (x : H) :
    diagMultiplierCLE e hC₁ hlo hhi x =
      InnerProductSpace.basisDiagonalCLM e (memℓp_infty_of_bound hhi) x := by
  rfl

section
universe u

/-- **Carleson Frame Tail-Weaving Conjecture** (`main.tex:917-922`): for any positive strictly
increasing Carleson sequence `Λ : ℕ+ → ℝ` in `(0, 1)`, orthonormal basis `e` of `H`, diagonal
operator `T (e k) = Λ k • e k`, bounded coefficients `0 < C₁ ≤ ‖m k‖ ≤ C₂`, integer `N ≥ 2`,
and selector `j : ℕ → ℕ` with `j k < N`, the woven family `{(T ^ (N * k + j k)) φ}_{k=0}^∞`
forms a Hilbert frame for `H` (`J = 0` in Theorem `10918f`). -/
def carlesonFrameWeavingConjecture : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ},
    (∀ k : ℕ+, 0 < Λ k) → (∀ k : ℕ+, Λ k < 1) → StrictMono Λ →
    carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)) →
    ∀ {T : H →L[ℂ] H}, (∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k) →
    ∀ {C₁ C₂ : ℝ}, 0 < C₁ → (∀ k : ℕ+, C₁ ≤ ‖m k‖) → (∀ k : ℕ+, ‖m k‖ ≤ C₂) →
    ∀ (N : ℕ+), 2 ≤ (N : ℕ) → ∀ (j : ℕ → ℕ), (∀ k : ℕ, j k < (N : ℕ)) →
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun k : ℕ ↦ (T ^ ((N : ℕ) * k + j k))
          (carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m)) A B

/-- Definitional unfolding of `carlesonFrameWeavingConjecture`. -/
theorem carlesonFrameWeavingConjecture_def :
    carlesonFrameWeavingConjecture.{u} =
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℝ} {m : ℕ+ → ℂ},
        (∀ k : ℕ+, 0 < Λ k) → (∀ k : ℕ+, Λ k < 1) → StrictMono Λ →
        carlesonCondition (fun k : ℕ+ ↦ (Λ k : ℂ)) →
        ∀ {T : H →L[ℂ] H}, (∀ k : ℕ+, T (e k) = (Λ k : ℂ) • e k) →
        ∀ {C₁ C₂ : ℝ}, 0 < C₁ → (∀ k : ℕ+, C₁ ≤ ‖m k‖) → (∀ k : ℕ+, ‖m k‖ ≤ C₂) →
        ∀ (N : ℕ+), 2 ≤ (N : ℕ) → ∀ (j : ℕ → ℕ), (∀ k : ℕ, j k < (N : ℕ)) →
          ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
            (fun k : ℕ ↦ (T ^ ((N : ℕ) * k + j k))
              (carlesonSeedVector e (fun k : ℕ+ ↦ (Λ k : ℂ)) m)) A B) := by
  rfl

end

end CoreObjects

end Papers.arxiv_2312_11978
