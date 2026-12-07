module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Vannucci, "Elastic bounds of the
   coupling tensor of anisotropic composite laminates: a polar approach", arXiv:2309.17312,
   https://arxiv.org/abs/2309.17312, DOI: https://doi.org/10.1098/rspa.2024.0050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17312.AlignedOrthotropic
public import Papers.arxiv_2309_17312.PlyStacking

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Elastic Symmetries and Indefiniteness of the Coupling Tensor

Formalizes Sections 5.2–5.5 and the indefiniteness of any nonzero coupling tensor `B` (Sections 1,
5, and 6) in P. Vannucci, *Elastic bounds of the coupling tensor of anisotropic composite laminates:
a polar approach* (`arXiv:2309.17312v3`): indefiniteness of `B ≠ 0`, square-symmetric coupling
(`R₁^B = 0`), fully square-symmetric laminates (`R₁^A = R₁^B = R₁^D = 0`), `R₀`-orthotropic
laminates (`R₀^A = R₀^B = R₀^D = 0`), and coupled isotropic laminates
(`R₀^A = R₁^A = R₀^D = R₁^D = 0`).

## Main declarations

- `tensorB_indefinite_of_ne_zero`: any nonzero coupling tensor `B` is indefinite on symmetric
  `2 × 2` matrices.
- `condM2_imp_condM3_of_R₁B_eq_zero`, `normM4_shifted_of_R₁B_eq_zero`,
  `forall_posDef_iff_of_R₁B_eq_zero`, `tensorB_indep_Φ₁B_of_R₁B_eq_zero`, `sqSymmBM4_1`,
  `condSquareSymmBAligned`, `forall_posDef_iff_condSquareSymmBAligned`: bounds for `R₁^B = 0`.
- `IsFullySquareSymmetric`, `laminateOfPlyStack_isFullySquareSymmetric`,
  `fullySqSymmM4_1`–`fullySqSymmM4_4`, `condFullySquareSymmAligned`,
  `forall_posDef_iff_condFullySquareSymmAligned`: bounds for `R₁^A = R₁^B = R₁^D = 0`.
- `IsR0OrthotropicLaminate`, `laminateOfPlyStack_isR0OrthotropicLaminate`, `r0OrthotropicM4`,
  `condR0Orthotropic`, `forall_posDef_iff_condR0Orthotropic`, `r0AlignedM4_1`–`r0AlignedM4_3`,
  `condR0OrthotropicAligned`, `forall_posDef_iff_condR0OrthotropicAligned`: `R₀`-orthotropy bounds.
- `IsExtensionBendingIsotropic`, `IsExtensionBendingIsotropic.tensorA_eq_tensorD_and_isotropic`,
  `tensorB_ne_zero_iff_anisotropic`, `coupledIsoM4`, `condCoupledIsotropic`,
  `forall_posDef_iff_condCoupledIsotropic`, `coupledIsoM4_1`, `coupledIsoM4_2`, `coupledIsoM4_4`,
  `condCoupledIsotropicOrthotropic`, `forall_posDef_iff_condCoupledIsotropicOrthotropic`,
  `glassEpoxy18_satisfies_condCoupledIsotropic`: coupled isotropic bounds and Werren–Norris witness.

## Source correspondence

- `article_bounds.tex` (`arXiv:2309.17312v3`): Sections 1, 5, and 6
  lines 159, 533, 790 (indefiniteness of `B`), Section 5.2 (Eqs. (47)–(50), lines 619–661),
  Section 5.3 (Eqs. (51)–(53), lines 663–693), Section 5.4 (Eqs. (54)–(57), lines 695–738),
  Section 5.5 (Eqs. (58)–(61), lines 739–779).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_17312

open Elasticity Matrix Real IdenticalLayerLaminate
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Indefiniteness of Any Nonzero Coupling Tensor `B` -/

private lemma frobenius_inner_polarSymmMatrix2_tensorB (L : IdenticalLayerLaminate) (t r φ : ℝ) :
    ⟪polarSymmMatrix2 t r φ 0, applyMatrix (L.tensorB 0) (polarSymmMatrix2 t r φ 0)⟫_ℝ =
      4 * (L.R₀B * Real.cos (4 * (L.Φ₀B - φ)) * r ^ 2 +
        4 * L.R₁B * t * r * Real.cos (2 * (L.Φ₁B - φ))) := by
  rw [tensorB_def, frobenius_inner_polarSymmMatrix2_self_polarFourthOrder]; ring

/-- Every nonzero coupling stiffness tensor `B` of an identical-layer laminate is indefinite on the
space of symmetric `2 × 2` strain matrices, admitting symmetric tensors `εPos` and `εNeg` with
strictly positive and strictly negative quadratic forms `⟪ε, B : ε⟫_ℝ`. -/
theorem tensorB_indefinite_of_ne_zero (L : IdenticalLayerLaminate) (hB : L.tensorB 0 ≠ 0) :
    ∃ εPos εNeg : Matrix (Fin 2) (Fin 2) ℝ, εPos.IsSymm ∧ εNeg.IsSymm ∧
      0 < ⟪εPos, applyMatrix (L.tensorB 0) εPos⟫_ℝ ∧
      ⟪εNeg, applyMatrix (L.tensorB 0) εNeg⟫_ℝ < 0 := by
  suffices hpair : ∃ ε₁ ε₂ : Matrix (Fin 2) (Fin 2) ℝ, ε₁.IsSymm ∧ ε₂.IsSymm ∧
      ⟪ε₁, applyMatrix (L.tensorB 0) ε₁⟫_ℝ ≠ 0 ∧
      ⟪ε₂, applyMatrix (L.tensorB 0) ε₂⟫_ℝ = -⟪ε₁, applyMatrix (L.tensorB 0) ε₁⟫_ℝ by
    rcases hpair with ⟨ε₁, ε₂, hs₁, hs₂, hne, hneg⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨ε₂, ε₁, hs₂, hs₁, by linarith, hlt⟩
    · exact ⟨ε₁, ε₂, hs₁, hs₂, hgt, by linarith⟩
  have hR : L.R₀B ≠ 0 ∨ L.R₁B ≠ 0 := by
    by_contra h0; push Not at h0; exact hB ((tensorB_eq_zero_iff L).mpr h0)
  by_cases h0 : L.R₀B = 0
  · have h1 : L.R₁B ≠ 0 := hR.resolve_left (not_not.mpr h0)
    refine ⟨polarSymmMatrix2 1 1 L.Φ₁B 0, polarSymmMatrix2 (-1) 1 L.Φ₁B 0,
      polarSymmMatrix2_isSymm _ _ _ _, polarSymmMatrix2_isSymm _ _ _ _, ?_, ?_⟩
    · rw [frobenius_inner_polarSymmMatrix2_tensorB, h0, sub_self, mul_zero, Real.cos_zero]
      intro hz; apply h1; linarith
    · rw [frobenius_inner_polarSymmMatrix2_tensorB, frobenius_inner_polarSymmMatrix2_tensorB]
      simp [h0]
  · refine ⟨polarSymmMatrix2 0 1 L.Φ₀B 0, polarSymmMatrix2 0 1 (L.Φ₀B - Real.pi / 4) 0,
      polarSymmMatrix2_isSymm _ _ _ _, polarSymmMatrix2_isSymm _ _ _ _, ?_, ?_⟩
    · rw [frobenius_inner_polarSymmMatrix2_tensorB, sub_self, mul_zero, Real.cos_zero]
      intro hz; apply h0; linarith
    · rw [frobenius_inner_polarSymmMatrix2_tensorB, frobenius_inner_polarSymmMatrix2_tensorB,
        show 4 * (L.Φ₀B - (L.Φ₀B - Real.pi / 4)) = Real.pi by ring]; simp

/-! ### 2. Square-Symmetric Coupling Tensor `B` (`R₁^B = 0`) -/

/-- When `R₁^B = 0`, `exactCondM3_4 L` factors as `T₁` times the second `M2` polynomial. -/
theorem exactCondM3_4_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (hR₁B : L.R₁B = 0) :
    exactCondM3_4 L = L.T₁ * (L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) -
      2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * Real.cos (4 * L.phiA))) := by
  rw [exactCondM3_4_def, hR₁B]; ring

/-- Redundancy of `condM3` when `R₁^B = 0`: under `0 < L.T₁` and `0 ≤ L.R₀A`, `condM2 L` implies
`condM3 L`. -/
theorem condM2_imp_condM3_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (hT₁ : 0 < L.T₁)
    (hR₀A : 0 ≤ L.R₀A) (hR₁B : L.R₁B = 0) (hM2 : condM2 L) : condM3 L := by
  have h1 : 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 := condM2_imp_T₀T₁_sub_R₁A_sq_pos L hR₀A hM2
  rw [condM3_iff, exactCondM3_4_of_R₁B_eq_zero L hR₁B, hR₁B]
  exact ⟨by linarith, mul_pos hT₁ (condM2_iff.mp hM2).2⟩

/-- Reduced form of `normM4 (L.rotateFrame L.Φ₁B) fe fk` when `R₁^B = 0`. -/
theorem normM4_shifted_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (hR₁B : L.R₁B = 0) (fe fk : ℝ) :
    normM4 (L.rotateFrame L.Φ₁B) fe fk =
      (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.phiA - L.deltaA - fe)) -
          2 * L.R₁A ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
        (L.T₀ * L.T₁ + L.T₁ * L.R₀D * Real.cos (4 * (L.phiD - L.deltaD - fk)) -
          2 * L.R₁D ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) -
      3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 := by
  rw [normM4_shifted, hR₁B]; ring

/-- Positive-definiteness characterization for general laminates with `R₁^B = 0`, eliminating
`condM3` completely. -/
theorem forall_posDef_iff_of_R₁B_eq_zero (L : IdenticalLayerLaminate)
    (hL : L.HasNonnegAnisoModuli) (hR₁B : L.R₁B = 0) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔
      condM2 L ∧ ∀ fe fk : ℝ,
        0 < (L.T₀ * L.T₁ + L.T₁ * L.R₀A * Real.cos (4 * (L.phiA - L.deltaA - fe)) -
              2 * L.R₁A ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
            (L.T₀ * L.T₁ + L.T₁ * L.R₀D * Real.cos (4 * (L.phiD - L.deltaD - fk)) -
              2 * L.R₁D ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) -
          3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨_, hT₁, _, hR₀A, _, _, _, _, _⟩
  rw [forall_posDef_iff_condGeneral L hL, condGeneral_iff]
  simp_rw [normM4_shifted_of_R₁B_eq_zero L hR₁B]
  exact ⟨fun ⟨_, hM2, _, hM4⟩ ↦ ⟨hM2, hM4⟩,
    fun ⟨hM2, hM4⟩ ↦ ⟨hL, hM2, condM2_imp_condM3_of_R₁B_eq_zero L hT₁ hR₀A hR₁B hM2, hM4⟩⟩

/-- When `R₁^B = 0`, `L.tensorB θ` is independent of the undefined polar angle `Φ₁^B`. -/
theorem tensorB_indep_Φ₁B_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (hR₁B : L.R₁B = 0)
    (φ₁ θ : ℝ) : polarFourthOrder 0 0 L.R₀B 0 L.Φ₀B φ₁ θ = L.tensorB θ := by
  rw [tensorB_def, hR₁B]
  refine eq_of_isHookeTensor_fin2 (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _)
    (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111]

/-- First corner value `M4₁` for an aligned orthotropic laminate with `R₁^B = 0`. -/
def sqSymmBM4_1 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2) *
    (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2) - 3 * L.T₁ ^ 2 * L.R₀B ^ 2
theorem sqSymmBM4_1_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    sqSymmBM4_1 L kA kD = (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2) *
      (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2) - 3 * L.T₁ ^ 2 * L.R₀B ^ 2 := by rfl

/-- Second corner value `M4₂` for an aligned orthotropic laminate with `R₁^B = 0`. -/
def sqSymmBM4_2 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2)
theorem sqSymmBM4_2_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    sqSymmBM4_2 L kA kD = L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
      (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2) := by rfl

/-- Third corner value `M4₃` for an aligned orthotropic laminate with `R₁^B = 0`. -/
def sqSymmBM4_3 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) * (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2)
theorem sqSymmBM4_3_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    sqSymmBM4_3 L kA kD = L.T₁ * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) *
      (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2) := by rfl

/-- Fourth corner value `M4₄` for an aligned orthotropic laminate with `R₁^B = 0`. -/
def sqSymmBM4_4 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ ^ 2 * ((L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2)
theorem sqSymmBM4_4_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    sqSymmBM4_4 L kA kD = L.T₁ ^ 2 *
      ((L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2) := by rfl

/-- When `R₁^B = 0`, `alignedM4_1` reduces to `sqSymmBM4_1`. -/
theorem alignedM4_1_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ)
    (hR₁B : L.R₁B = 0) : alignedM4_1 L lamA lamD kA kB kD = sqSymmBM4_1 L kA kD := by
  rw [alignedM4_1_def, sqSymmBM4_1_def, hR₁B]; ring

/-- When `R₁^B = 0`, `alignedM4_2` reduces to `sqSymmBM4_2`. -/
theorem alignedM4_2_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (kA kD : ℕ) (hR₁B : L.R₁B = 0) :
    alignedM4_2 L kA kD = sqSymmBM4_2 L kA kD := by
  rw [alignedM4_2_def, sqSymmBM4_2_def, hR₁B]; ring

/-- When `R₁^B = 0`, `alignedM4_3` reduces to `sqSymmBM4_3`. -/
theorem alignedM4_3_of_R₁B_eq_zero (L : IdenticalLayerLaminate) (kA kD : ℕ) (hR₁B : L.R₁B = 0) :
    alignedM4_3 L kA kD = sqSymmBM4_3 L kA kD := by
  rw [alignedM4_3_def, sqSymmBM4_3_def, hR₁B]; ring

/-- `alignedM4_4` coincides identically with `sqSymmBM4_4`. -/
theorem alignedM4_4_eq_sqSymmBM4_4 (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    alignedM4_4 L kA kD = sqSymmBM4_4 L kA kD := by rw [alignedM4_4_def, sqSymmBM4_4_def]

/-- Algebraic bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for an
aligned orthotropic laminate with square-symmetric coupling (`R₁^B = 0`). -/
def condSquareSymmBAligned (L : IdenticalLayerLaminate) (kA kD : ℕ) : Prop :=
  0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ - L.R₀A ∧
    0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 ∧
    0 < min (min (sqSymmBM4_1 L kA kD) (sqSymmBM4_2 L kA kD))
      (min (sqSymmBM4_3 L kA kD) (sqSymmBM4_4 L kA kD))
theorem condSquareSymmBAligned_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    condSquareSymmBAligned L kA kD =
      (0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ - L.R₀A ∧
        0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 ∧
        0 < min (min (sqSymmBM4_1 L kA kD) (sqSymmBM4_2 L kA kD))
          (min (sqSymmBM4_3 L kA kD) (sqSymmBM4_4 L kA kD))) := by rfl
@[simp, grind =]
theorem condSquareSymmBAligned_iff {L : IdenticalLayerLaminate} {kA kD : ℕ} :
    condSquareSymmBAligned L kA kD ↔
      0 ≤ L.R₀A ∧ 0 ≤ L.R₁A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ - L.R₀A ∧
        0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 ∧
        0 < min (min (sqSymmBM4_1 L kA kD) (sqSymmBM4_2 L kA kD))
          (min (sqSymmBM4_3 L kA kD) (sqSymmBM4_4 L kA kD)) := Iff.rfl

private lemma sign_R₀_bounds {T₀ R₀ : ℝ} {k : ℕ} (hk : k = 0 ∨ k = 1) (hR₀ : 0 ≤ R₀)
    (hsub : 0 < T₀ - R₀) : 0 < T₀ - (-1 : ℝ) ^ k * R₀ ∧ 0 < T₀ + (-1 : ℝ) ^ k * R₀ := by
  rcases hk with rfl | rfl <;> norm_num <;> exact ⟨by linarith, by linarith⟩

/-- For an aligned orthotropic laminate with nonnegative polar moduli and square-symmetric coupling
(`R₁^B = 0`), uniform positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to
`condSquareSymmBAligned L kA kD`. -/
theorem forall_posDef_iff_condSquareSymmBAligned (L : IdenticalLayerLaminate)
    {lamA lamD kA kB kD : ℕ} (hL : L.HasNonnegAnisoModuli) (hR₁B : L.R₁B = 0)
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condSquareSymmBAligned L kA kD := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨_, hT₁, _, hR₀A, hR₁A, hR₀B, _, hR₀D, hR₁D⟩
  have hkA : kA = 0 ∨ kA = 1 := (isAlignedOrthotropic_iff.mp hAO).2.2.1
  rw [forall_posDef_iff_condAlignedOrthotropic L hL hAO, condAlignedOrthotropic_iff,
    condSquareSymmBAligned_iff, alignedM4_1_of_R₁B_eq_zero L lamA lamD kA kB kD hR₁B,
    alignedM4_2_of_R₁B_eq_zero L kA kD hR₁B, alignedM4_3_of_R₁B_eq_zero L kA kD hR₁B,
    alignedM4_4_eq_sqSymmBM4_4, hR₁B]
  constructor
  · rintro ⟨_, h1, _, h3, hmin⟩
    exact ⟨hR₀A, hR₁A, hR₀B, hR₀D, hR₁D, h1, by linarith, hmin⟩
  · rintro ⟨_, _, _, _, _, h1, h3, hmin⟩
    have hsub : 0 < L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) :=
      mul_pos hT₁ (sign_R₀_bounds hkA hR₀A h1).1
    exact ⟨hL, h1, by linarith, by linarith, hmin⟩

/-! ### 3. Fully Square-Symmetric Laminates (`R₁^A = R₁^B = R₁^D = 0`) -/

/-- A laminate is fully square symmetric when `R₁^A = R₁^B = R₁^D = 0`. -/
def IsFullySquareSymmetric (L : IdenticalLayerLaminate) : Prop :=
  L.R₁A = 0 ∧ L.R₁B = 0 ∧ L.R₁D = 0
theorem isFullySquareSymmetric_def (L : IdenticalLayerLaminate) :
    IsFullySquareSymmetric L = (L.R₁A = 0 ∧ L.R₁B = 0 ∧ L.R₁D = 0) := by rfl
@[simp, grind =]
theorem isFullySquareSymmetric_iff {L : IdenticalLayerLaminate} :
    IsFullySquareSymmetric L ↔ L.R₁A = 0 ∧ L.R₁B = 0 ∧ L.R₁D = 0 := Iff.rfl

/-- Stacking square-symmetric plies (`P.R₁ = 0`) produces a laminate satisfying
`IsFullySquareSymmetric`. -/
theorem laminateOfPlyStack_isFullySquareSymmetric (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ)
    (hR₁ : P.R₁ = 0) : IsFullySquareSymmetric (laminateOfPlyStack P h α) :=
  laminateOfPlyStack_squareSymm P h α hR₁

/-- First normalized corner factor `M4₁` for an aligned fully square-symmetric laminate. -/
def fullySqSymmM4_1 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2
theorem fullySqSymmM4_1_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    fullySqSymmM4_1 L kA kD =
      (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2 := by rfl

/-- Second normalized corner factor `M4₂` for an aligned fully square-symmetric laminate. -/
def fullySqSymmM4_2 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D)
theorem fullySqSymmM4_2_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    fullySqSymmM4_2 L kA kD = (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) := by
  rfl

/-- Third normalized corner factor `M4₃` for an aligned fully square-symmetric laminate. -/
def fullySqSymmM4_3 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A)
theorem fullySqSymmM4_3_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    fullySqSymmM4_3 L kA kD = (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) := by
  rfl

/-- Fourth normalized corner factor `M4₄` for an aligned fully square-symmetric laminate. -/
def fullySqSymmM4_4 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2
theorem fullySqSymmM4_4_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    fullySqSymmM4_4 L kA kD =
      (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2 := by rfl

/-- Factorization `sqSymmBM4_1 = T₁^2 * fullySqSymmM4_1` under `IsFullySquareSymmetric`. -/
theorem sqSymmBM4_1_of_isFullySquareSymmetric {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsFullySquareSymmetric L) : sqSymmBM4_1 L kA kD = L.T₁ ^ 2 * fullySqSymmM4_1 L kA kD := by
  rcases h with ⟨hA, _, hD⟩; rw [sqSymmBM4_1_def, fullySqSymmM4_1_def, hA, hD]; ring

/-- Factorization `sqSymmBM4_2 = T₁^2 * fullySqSymmM4_2` under `IsFullySquareSymmetric`. -/
theorem sqSymmBM4_2_of_isFullySquareSymmetric {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsFullySquareSymmetric L) : sqSymmBM4_2 L kA kD = L.T₁ ^ 2 * fullySqSymmM4_2 L kA kD := by
  rcases h with ⟨_, _, hD⟩; rw [sqSymmBM4_2_def, fullySqSymmM4_2_def, hD]; ring

/-- Factorization `sqSymmBM4_3 = T₁^2 * fullySqSymmM4_3` under `IsFullySquareSymmetric`. -/
theorem sqSymmBM4_3_of_isFullySquareSymmetric {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsFullySquareSymmetric L) : sqSymmBM4_3 L kA kD = L.T₁ ^ 2 * fullySqSymmM4_3 L kA kD := by
  rcases h with ⟨hA, _, _⟩; rw [sqSymmBM4_3_def, fullySqSymmM4_3_def, hA]; ring

/-- Exact identity `sqSymmBM4_4 = T₁^2 * fullySqSymmM4_4`. -/
theorem sqSymmBM4_4_eq_mul_fullySqSymmM4_4 (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    sqSymmBM4_4 L kA kD = L.T₁ ^ 2 * fullySqSymmM4_4 L kA kD := by
  rw [sqSymmBM4_4_def, fullySqSymmM4_4_def]

/-- Simplified bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for an
aligned fully square-symmetric laminate (`R₁^A = R₁^B = R₁^D = 0`). -/
def condFullySquareSymmAligned (L : IdenticalLayerLaminate) (kA kD : ℕ) : Prop :=
  0 ≤ L.R₀A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 < L.T₀ - L.R₀A ∧
    0 < min (min (fullySqSymmM4_1 L kA kD) (fullySqSymmM4_2 L kA kD))
      (min (fullySqSymmM4_3 L kA kD) (fullySqSymmM4_4 L kA kD))
theorem condFullySquareSymmAligned_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    condFullySquareSymmAligned L kA kD =
      (0 ≤ L.R₀A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 < L.T₀ - L.R₀A ∧
        0 < min (min (fullySqSymmM4_1 L kA kD) (fullySqSymmM4_2 L kA kD))
          (min (fullySqSymmM4_3 L kA kD) (fullySqSymmM4_4 L kA kD))) := by rfl
@[simp, grind =]
theorem condFullySquareSymmAligned_iff {L : IdenticalLayerLaminate} {kA kD : ℕ} :
    condFullySquareSymmAligned L kA kD ↔
      0 ≤ L.R₀A ∧ 0 ≤ L.R₀B ∧ 0 ≤ L.R₀D ∧ 0 < L.T₀ - L.R₀A ∧
        0 < min (min (fullySqSymmM4_1 L kA kD) (fullySqSymmM4_2 L kA kD))
          (min (fullySqSymmM4_3 L kA kD) (fullySqSymmM4_4 L kA kD)) := Iff.rfl

/-- For an aligned fully square-symmetric laminate (`R₁^A = R₁^B = R₁^D = 0`) with nonnegative
polar moduli, uniform positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to
`condFullySquareSymmAligned L kA kD`. -/
theorem forall_posDef_iff_condFullySquareSymmAligned (L : IdenticalLayerLaminate)
    {lamA lamD kA kB kD : ℕ} (hL : L.HasNonnegAnisoModuli) (hFS : IsFullySquareSymmetric L)
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condFullySquareSymmAligned L kA kD := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨_, hT₁, _, hR₀A, hR₁A, hR₀B, _, hR₀D, hR₁D⟩
  have hkA : kA = 0 ∨ kA = 1 := (isAlignedOrthotropic_iff.mp hAO).2.2.1
  have hT₁_sq : 0 < L.T₁ ^ 2 := by positivity
  rw [forall_posDef_iff_condSquareSymmBAligned L hL hFS.2.1 hAO, condSquareSymmBAligned_iff,
    condFullySquareSymmAligned_iff, sqSymmBM4_1_of_isFullySquareSymmetric kA kD hFS,
    sqSymmBM4_2_of_isFullySquareSymmetric kA kD hFS,
    sqSymmBM4_3_of_isFullySquareSymmetric kA kD hFS, sqSymmBM4_4_eq_mul_fullySqSymmM4_4]
  simp only [lt_min_iff]
  constructor
  · rintro ⟨_, _, _, _, _, h1, _, ⟨hm1, hm2⟩, hm3, hm4⟩
    exact ⟨hR₀A, hR₀B, hR₀D, h1, ⟨⟨pos_of_mul_pos_right hm1 hT₁_sq.le,
      pos_of_mul_pos_right hm2 hT₁_sq.le⟩, pos_of_mul_pos_right hm3 hT₁_sq.le,
      pos_of_mul_pos_right hm4 hT₁_sq.le⟩⟩
  · rintro ⟨_, _, _, h1, ⟨⟨hm1, hm2⟩, hm3, hm4⟩⟩
    have hplus : 0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 := by
      rw [hFS.1]; simpa using mul_pos hT₁ (sign_R₀_bounds hkA hR₀A h1).2
    exact ⟨hR₀A, hR₁A, hR₀B, hR₀D, hR₁D, h1, hplus,
      ⟨⟨mul_pos hT₁_sq hm1, mul_pos hT₁_sq hm2⟩, mul_pos hT₁_sq hm3, mul_pos hT₁_sq hm4⟩⟩

/-! ### 4. `R₀`-Orthotropic Laminates (`R₀^A = R₀^B = R₀^D = 0`) -/

/-- A laminate is `R₀`-orthotropic when `R₀^A = R₀^B = R₀^D = 0`. -/
def IsR0OrthotropicLaminate (L : IdenticalLayerLaminate) : Prop :=
  L.R₀A = 0 ∧ L.R₀B = 0 ∧ L.R₀D = 0
theorem isR0OrthotropicLaminate_def (L : IdenticalLayerLaminate) :
    IsR0OrthotropicLaminate L = (L.R₀A = 0 ∧ L.R₀B = 0 ∧ L.R₀D = 0) := by rfl
@[simp, grind =]
theorem isR0OrthotropicLaminate_iff {L : IdenticalLayerLaminate} :
    IsR0OrthotropicLaminate L ↔ L.R₀A = 0 ∧ L.R₀B = 0 ∧ L.R₀D = 0 := Iff.rfl

/-- Stacking `R₀`-orthotropic plies (`P.R₀ = 0`) produces a laminate satisfying
`IsR0OrthotropicLaminate`. -/
theorem laminateOfPlyStack_isR0OrthotropicLaminate (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ)
    (hR₀ : P.R₀ = 0) : IsR0OrthotropicLaminate (laminateOfPlyStack P h α) :=
  laminateOfPlyStack_r0Orthotropic P h α hR₀

/-- Normalized fourth principal minor `normM4` (in the `Φ₁^B` reference frame) specialized to an
`R₀`-orthotropic laminate (`R₀^A = R₀^B = R₀^D = 0`). -/
noncomputable def r0OrthotropicM4 (L : IdenticalLayerLaminate) (fe fk : ℝ) : ℝ :=
  (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
    (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) +
  36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
  6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
  24 * L.R₁A * L.R₁B ^ 2 * L.R₁D * Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fe) *
    Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fk)
theorem r0OrthotropicM4_def (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    r0OrthotropicM4 L fe fk =
      (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 * Real.cos (2 * (L.deltaA + fe)) ^ 2) *
        (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2 * Real.cos (2 * (L.deltaD + fk)) ^ 2) +
      36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
      6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
      24 * L.R₁A * L.R₁B ^ 2 * L.R₁D * Real.cos (2 * (L.deltaA + fe)) * Real.cos (2 * fe) *
        Real.cos (2 * (L.deltaD + fk)) * Real.cos (2 * fk) := by rfl

/-- Under `IsR0OrthotropicLaminate L`, `normM4 (L.rotateFrame L.Φ₁B) fe fk` equals
`r0OrthotropicM4 L fe fk`. -/
theorem normM4_shifted_eq_r0OrthotropicM4 (L : IdenticalLayerLaminate)
    (hR0 : IsR0OrthotropicLaminate L) (fe fk : ℝ) :
    normM4 (L.rotateFrame L.Φ₁B) fe fk = r0OrthotropicM4 L fe fk := by
  rcases hR0 with ⟨hA, hB, hD⟩; rw [normM4_shifted, r0OrthotropicM4_def, hA, hB, hD]; ring

/-- Polar bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for a
general (not necessarily aligned) `R₀`-orthotropic laminate (`R₀^A = R₀^B = R₀^D = 0`). -/
def condR0Orthotropic (L : IdenticalLayerLaminate) : Prop :=
  0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 ∧
    0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
    0 < L.T₀ ^ 2 * L.T₁ ^ 2 - 2 * L.R₁A ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2) -
      6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) ∧
    ∀ fe fk : ℝ, 0 < r0OrthotropicM4 L fe fk
theorem condR0Orthotropic_def (L : IdenticalLayerLaminate) :
    condR0Orthotropic L =
      (0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 ∧
        0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
        0 < L.T₀ ^ 2 * L.T₁ ^ 2 - 2 * L.R₁A ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2) -
          6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) ∧
        ∀ fe fk : ℝ, 0 < r0OrthotropicM4 L fe fk) := by rfl
@[simp, grind =]
theorem condR0Orthotropic_iff {L : IdenticalLayerLaminate} :
    condR0Orthotropic L ↔
      0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 ∧
        0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
        0 < L.T₀ ^ 2 * L.T₁ ^ 2 - 2 * L.R₁A ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2) -
          6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) ∧
        ∀ fe fk : ℝ, 0 < r0OrthotropicM4 L fe fk := Iff.rfl

/-- For an `R₀`-orthotropic laminate (`R₀^A = R₀^B = R₀^D = 0`) with nonnegative polar moduli,
uniform positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to `condR0Orthotropic L`. -/
theorem forall_posDef_iff_condR0Orthotropic (L : IdenticalLayerLaminate)
    (hL : L.HasNonnegAnisoModuli) (hR0 : IsR0OrthotropicLaminate L) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condR0Orthotropic L := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨hT₀, _, _, _, hR₁A, _, hR₁B, _, hR₁D⟩
  rw [forall_posDef_iff_condGeneral L hL, condGeneral_iff, condM2_iff, condM3_iff,
    exactCondM3_4_def, condR0Orthotropic_iff]
  simp_rw [normM4_shifted_eq_r0OrthotropicM4 L hR0]
  rw [hR0.1]
  have hidM2 : L.T₁ * (L.T₀ ^ 2 - 0 ^ 2) - 2 * L.R₁A ^ 2 * (L.T₀ - 0 * Real.cos (4 * L.phiA)) =
      L.T₀ * (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2) := by ring
  have hidM3 : L.T₁ ^ 2 * (L.T₀ ^ 2 - 0 ^ 2) +
      6 * L.T₁ * 0 * L.R₁B ^ 2 * Real.cos (4 * (L.phiA - L.deltaA)) -
      2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - 0 * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
      6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) =
      L.T₀ ^ 2 * L.T₁ ^ 2 - 2 * L.R₁A ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2) -
        6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * Real.cos (4 * L.deltaA)) := by ring
  rw [hidM2, hidM3]
  exact ⟨fun ⟨_, ⟨_, hm2⟩, ⟨hm3a, hm3b⟩, hm4⟩ ↦
      ⟨hR₁A, hR₁B, hR₁D, pos_of_mul_pos_right hm2 hT₀.le, hm3a, hm3b, hm4⟩,
    fun ⟨_, _, _, hm2, hm3a, hm3b, hm4⟩ ↦
      ⟨hL, ⟨by linarith, mul_pos hT₀ hm2⟩, ⟨hm3a, hm3b⟩, hm4⟩⟩

/-- First corner value `M4₁` for an aligned `R₀`-orthotropic laminate. -/
def r0AlignedM4_1 (L : IdenticalLayerLaminate) (lamA lamD : ℕ) : ℝ :=
  (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2) * (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2) - 12 * L.R₁B ^ 2 *
    (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2 + 2 * (-1 : ℝ) ^ lamA * (-1 : ℝ) ^ lamD * L.R₁A * L.R₁D)
theorem r0AlignedM4_1_def (L : IdenticalLayerLaminate) (lamA lamD : ℕ) :
    r0AlignedM4_1 L lamA lamD =
      (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2) * (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2) - 12 * L.R₁B ^ 2 *
        (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2 +
          2 * (-1 : ℝ) ^ lamA * (-1 : ℝ) ^ lamD * L.R₁A * L.R₁D) := by rfl

/-- Second corner value `M4₂` for an aligned `R₀`-orthotropic laminate. -/
def r0AlignedM4_2 (L : IdenticalLayerLaminate) : ℝ :=
  L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2 - 6 * L.R₁B ^ 2)
theorem r0AlignedM4_2_def (L : IdenticalLayerLaminate) :
    r0AlignedM4_2 L = L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 2 * L.R₁D ^ 2 - 6 * L.R₁B ^ 2) := by rfl

/-- Third corner value `M4₃` for an aligned `R₀`-orthotropic laminate. -/
def r0AlignedM4_3 (L : IdenticalLayerLaminate) : ℝ :=
  L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2)
theorem r0AlignedM4_3_def (L : IdenticalLayerLaminate) :
    r0AlignedM4_3 L = L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2) := by rfl

/-- Under `IsR0OrthotropicLaminate L`, `alignedM4_1` reduces to `r0AlignedM4_1 L lamA lamD`. -/
theorem alignedM4_1_of_isR0OrthotropicLaminate {L : IdenticalLayerLaminate} (lamA lamD kA kB kD : ℕ)
    (h : IsR0OrthotropicLaminate L) :
    alignedM4_1 L lamA lamD kA kB kD = r0AlignedM4_1 L lamA lamD := by
  rcases h with ⟨hA, hB, hD⟩; rw [alignedM4_1_def, r0AlignedM4_1_def, hA, hB, hD]; ring

/-- Under `IsR0OrthotropicLaminate L`, `alignedM4_2` reduces to `r0AlignedM4_2 L`. -/
theorem alignedM4_2_of_isR0OrthotropicLaminate {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsR0OrthotropicLaminate L) : alignedM4_2 L kA kD = r0AlignedM4_2 L := by
  rcases h with ⟨hA, _, hD⟩; rw [alignedM4_2_def, r0AlignedM4_2_def, hA, hD]; ring

/-- Under `IsR0OrthotropicLaminate L`, `alignedM4_3` reduces to `r0AlignedM4_3 L`. -/
theorem alignedM4_3_of_isR0OrthotropicLaminate {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsR0OrthotropicLaminate L) : alignedM4_3 L kA kD = r0AlignedM4_3 L := by
  rcases h with ⟨hA, _, hD⟩; rw [alignedM4_3_def, r0AlignedM4_3_def, hA, hD]; ring

/-- Under `IsR0OrthotropicLaminate L`, `alignedM4_4` equals `T₀^2 * T₁^2`. -/
theorem alignedM4_4_of_isR0OrthotropicLaminate {L : IdenticalLayerLaminate} (kA kD : ℕ)
    (h : IsR0OrthotropicLaminate L) : alignedM4_4 L kA kD = L.T₀ ^ 2 * L.T₁ ^ 2 := by
  rcases h with ⟨hA, hB, hD⟩; rw [alignedM4_4_def, hA, hB, hD]; ring

/-- Algebraic bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for an
aligned `R₀`-orthotropic laminate (`R₀^A = R₀^B = R₀^D = 0`). -/
def condR0OrthotropicAligned (L : IdenticalLayerLaminate) (lamA lamD : ℕ) : Prop :=
  0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
    0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
    0 < min (min (r0AlignedM4_1 L lamA lamD) (r0AlignedM4_2 L)) (r0AlignedM4_3 L)
theorem condR0OrthotropicAligned_def (L : IdenticalLayerLaminate) (lamA lamD : ℕ) :
    condR0OrthotropicAligned L lamA lamD =
      (0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
        0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
        0 < min (min (r0AlignedM4_1 L lamA lamD) (r0AlignedM4_2 L)) (r0AlignedM4_3 L)) := by rfl
@[simp, grind =]
theorem condR0OrthotropicAligned_iff {L : IdenticalLayerLaminate} {lamA lamD : ℕ} :
    condR0OrthotropicAligned L lamA lamD ↔
      0 ≤ L.R₁A ∧ 0 ≤ L.R₁B ∧ 0 ≤ L.R₁D ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
        0 < L.T₀ * L.T₁ - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
        0 < min (min (r0AlignedM4_1 L lamA lamD) (r0AlignedM4_2 L)) (r0AlignedM4_3 L) := Iff.rfl

/-- For an aligned `R₀`-orthotropic laminate (`R₀^A = R₀^B = R₀^D = 0`) with nonnegative polar
moduli, uniform positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to
`condR0OrthotropicAligned L lamA lamD`. -/
theorem forall_posDef_iff_condR0OrthotropicAligned (L : IdenticalLayerLaminate)
    {lamA lamD kA kB kD : ℕ} (hL : L.HasNonnegAnisoModuli) (hR0 : IsR0OrthotropicLaminate L)
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condR0OrthotropicAligned L lamA lamD := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨hT₀, hT₁, _, _, hR₁A, _, hR₁B, _, hR₁D⟩
  rw [forall_posDef_iff_condAlignedOrthotropic L hL hAO, condAlignedOrthotropic_iff,
    condR0OrthotropicAligned_iff, alignedM4_1_of_isR0OrthotropicLaminate lamA lamD kA kB kD hR0,
    alignedM4_2_of_isR0OrthotropicLaminate kA kD hR0,
    alignedM4_3_of_isR0OrthotropicLaminate kA kD hR0,
    alignedM4_4_of_isR0OrthotropicLaminate kA kD hR0, hR0.1]
  simp only [lt_min_iff]
  constructor
  · rintro ⟨_, _, h2, h3, ⟨hm1, hm2⟩, hm3, _⟩
    exact ⟨hR₁A, hR₁B, hR₁D, h2, by linarith, ⟨hm1, hm2⟩, hm3⟩
  · rintro ⟨_, _, _, h2, h3, ⟨hm1, hm2⟩, hm3⟩
    exact ⟨hL, by linarith, h2, by linarith, ⟨hm1, hm2⟩, hm3, by positivity⟩

/-! ### 5. Coupled Isotropic Laminates (`R₀^A = R₁^A = R₀^D = R₁^D = 0`) -/

/-- A laminate is isotropic in both extension and bending when `R₀^A = R₁^A = R₀^D = R₁^D = 0`. -/
def IsExtensionBendingIsotropic (L : IdenticalLayerLaminate) : Prop :=
  L.R₀A = 0 ∧ L.R₁A = 0 ∧ L.R₀D = 0 ∧ L.R₁D = 0
theorem isExtensionBendingIsotropic_def (L : IdenticalLayerLaminate) :
    IsExtensionBendingIsotropic L = (L.R₀A = 0 ∧ L.R₁A = 0 ∧ L.R₀D = 0 ∧ L.R₁D = 0) := by rfl
@[simp, grind =]
theorem isExtensionBendingIsotropic_iff {L : IdenticalLayerLaminate} :
    IsExtensionBendingIsotropic L ↔ L.R₀A = 0 ∧ L.R₁A = 0 ∧ L.R₀D = 0 ∧ L.R₁D = 0 := Iff.rfl

/-- An identical-layer laminate isotropic in extension and bending satisfies `A = D` and both equal
`isotropicElasticity (2 * L.T₁) L.T₀`. -/
theorem IsExtensionBendingIsotropic.tensorA_eq_tensorD_and_isotropic {L : IdenticalLayerLaminate}
    (hIso : IsExtensionBendingIsotropic L) :
    L.tensorA 0 = L.tensorD 0 ∧ L.tensorA 0 = isotropicElasticity (2 * L.T₁) L.T₀ := by
  rcases hIso with ⟨h0A, h1A, h0D, h1D⟩
  have hA : L.tensorA 0 = isotropicElasticity (2 * L.T₁) L.T₀ := by
    rw [tensorA_def, h0A, h1A]
    exact polarFourthOrder_eq_isotropicElasticity_of_R_zero L.T₀ L.T₁ L.Φ₀A L.Φ₁A 0
  have hD : L.tensorD 0 = isotropicElasticity (2 * L.T₁) L.T₀ := by
    rw [tensorD_def, h0D, h1D]
    exact polarFourthOrder_eq_isotropicElasticity_of_R_zero L.T₀ L.T₁ L.Φ₀D L.Φ₁D 0
  exact ⟨hA.trans hD.symm, hA⟩

/-- Because `T₀^B = T₁^B = 0`, any nonzero coupling tensor `B` with nonnegative polar moduli has
`R₀^B + R₁^B ≠ 0` and is necessarily anisotropic (`¬ IsPlanarIsotropic L.R₀B L.R₁B`). -/
theorem tensorB_ne_zero_iff_anisotropic (L : IdenticalLayerLaminate) (hR₀B : 0 ≤ L.R₀B)
    (hR₁B : 0 ≤ L.R₁B) :
    L.tensorB 0 ≠ 0 ↔ L.R₀B + L.R₁B ≠ 0 ∧ ¬ IsPlanarIsotropic L.R₀B L.R₁B := by
  rw [ne_eq, tensorB_eq_zero_iff, isPlanarIsotropic_iff]
  exact ⟨fun hne ↦ ⟨fun hsum ↦ hne ⟨by linarith, by linarith⟩, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩

/-- Normalized fourth principal minor `normM4` (in the `Φ₁^B` reference frame) for a laminate
isotropic in extension and bending (`R₀^A = R₁^A = R₀^D = R₁^D = 0`). -/
noncomputable def coupledIsoM4 (L : IdenticalLayerLaminate) (fe fk : ℝ) : ℝ :=
  L.T₀ ^ 2 * L.T₁ ^ 2 + 36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
    6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
    3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2
theorem coupledIsoM4_def (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    coupledIsoM4 L fe fk =
      L.T₀ ^ 2 * L.T₁ ^ 2 + 36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
        6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
        3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 := by rfl

/-- Under `IsExtensionBendingIsotropic L`, `normM4 (L.rotateFrame L.Φ₁B) fe fk` equals
`coupledIsoM4 L fe fk`. -/
theorem normM4_shifted_eq_coupledIsoM4 (L : IdenticalLayerLaminate)
    (hIso : IsExtensionBendingIsotropic L) (fe fk : ℝ) :
    normM4 (L.rotateFrame L.Φ₁B) fe fk = coupledIsoM4 L fe fk := by
  rcases hIso with ⟨h0A, h1A, h0D, h1D⟩
  rw [normM4_shifted, coupledIsoM4_def, h0A, h1A, h0D, h1D]; ring

/-- Polar bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for a
coupled laminate with isotropic extension and bending stiffnesses. -/
def condCoupledIsotropic (L : IdenticalLayerLaminate) : Prop :=
  0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
    ∀ fe fk : ℝ, 0 < coupledIsoM4 L fe fk
theorem condCoupledIsotropic_def (L : IdenticalLayerLaminate) :
    condCoupledIsotropic L = (0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
      ∀ fe fk : ℝ, 0 < coupledIsoM4 L fe fk) := by rfl
@[simp, grind =]
theorem condCoupledIsotropic_iff {L : IdenticalLayerLaminate} :
    condCoupledIsotropic L ↔ 0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
      ∀ fe fk : ℝ, 0 < coupledIsoM4 L fe fk := Iff.rfl

/-- For a laminate isotropic in extension and bending (`R₀^A = R₁^A = R₀^D = R₁^D = 0`) with
nonnegative polar moduli, uniform positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to
`condCoupledIsotropic L`. -/
theorem forall_posDef_iff_condCoupledIsotropic (L : IdenticalLayerLaminate)
    (hL : L.HasNonnegAnisoModuli) (hIso : IsExtensionBendingIsotropic L) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condCoupledIsotropic L := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨hT₀, hT₁, _, _, _, hR₀B, hR₁B, _, _⟩
  have hTT : 0 < L.T₀ * L.T₁ := mul_pos hT₀ hT₁
  rw [forall_posDef_iff_condGeneral L hL, condGeneral_iff, condM2_iff, condM3_iff,
    exactCondM3_4_def, condCoupledIsotropic_iff]
  simp_rw [normM4_shifted_eq_coupledIsoM4 L hIso]
  rw [hIso.1, hIso.2.1]
  have hidM3 : L.T₁ ^ 2 * (L.T₀ ^ 2 - 0 ^ 2) +
      6 * L.T₁ * 0 * L.R₁B ^ 2 * Real.cos (4 * (L.phiA - L.deltaA)) -
      2 * 0 ^ 2 * (L.T₁ * (L.T₀ - 0 * Real.cos (4 * L.phiA)) - 3 * L.R₁B ^ 2) -
      6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + 0 ^ 2 * Real.cos (4 * L.deltaA)) =
      L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 6 * L.R₁B ^ 2) := by ring
  rw [hidM3]
  constructor
  · rintro ⟨_, _, ⟨_, hm3⟩, hm4⟩
    exact ⟨hR₀B, hR₁B, pos_of_mul_pos_right hm3 hTT.le, hm4⟩
  · rintro ⟨_, _, h6, hm4⟩
    exact ⟨hL, ⟨by linarith, by simpa using mul_pos hT₁ (sq_pos_of_pos hT₀)⟩,
      ⟨by nlinarith [sq_nonneg L.R₁B], mul_pos hTT h6⟩, hm4⟩

/-- First corner value `M4₁` of `coupledIsoM4` when `B` is orthotropic. -/
def coupledIsoM4_1 (L : IdenticalLayerLaminate) : ℝ :=
  L.T₁ ^ 2 * (L.T₀ ^ 2 - 3 * L.R₀B ^ 2) - 12 * L.R₁B ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2)
theorem coupledIsoM4_1_def (L : IdenticalLayerLaminate) :
    coupledIsoM4_1 L = L.T₁ ^ 2 * (L.T₀ ^ 2 - 3 * L.R₀B ^ 2) -
      12 * L.R₁B ^ 2 * (L.T₀ * L.T₁ - 3 * L.R₁B ^ 2) := by rfl

/-- Common second and third corner value `M4₂ = M4₃` of `coupledIsoM4` when `B` is orthotropic. -/
def coupledIsoM4_2 (L : IdenticalLayerLaminate) : ℝ := L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 6 * L.R₁B ^ 2)
theorem coupledIsoM4_2_def (L : IdenticalLayerLaminate) :
    coupledIsoM4_2 L = L.T₀ * L.T₁ * (L.T₀ * L.T₁ - 6 * L.R₁B ^ 2) := by rfl

/-- Fourth corner value `M4₄` of `coupledIsoM4` when `B` is orthotropic. -/
def coupledIsoM4_4 (L : IdenticalLayerLaminate) : ℝ := L.T₁ ^ 2 * (L.T₀ ^ 2 - 3 * L.R₀B ^ 2)
theorem coupledIsoM4_4_def (L : IdenticalLayerLaminate) :
    coupledIsoM4_4 L = L.T₁ ^ 2 * (L.T₀ ^ 2 - 3 * L.R₀B ^ 2) := by rfl

/-- Exact corner evaluations of `coupledIsoM4` at `(0, 0)`, `(π / 4, 0)`, `(0, π / 4)`, and
`(π / 4, π / 4)` when `B` is orthotropic (`L.phiB = kB (π / 4)`, `kB ∈ {0, 1}`). -/
theorem coupledIsoM4_corner_evals (L : IdenticalLayerLaminate) {kB : ℕ} (hkB : kB = 0 ∨ kB = 1)
    (hφB : L.phiB = (kB : ℝ) * (Real.pi / 4)) :
    coupledIsoM4 L 0 0 = coupledIsoM4_1 L ∧
    coupledIsoM4 L (Real.pi / 4) 0 = coupledIsoM4_2 L ∧
    coupledIsoM4 L 0 (Real.pi / 4) = coupledIsoM4_2 L ∧
    coupledIsoM4 L (Real.pi / 4) (Real.pi / 4) = coupledIsoM4_4 L := by
  have hmix : ∀ fe fk : ℝ,
      Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 = Real.cos (2 * (fe + fk)) ^ 2 := by
    rcases hkB with rfl | rfl <;> intro fe fk <;> rw [hφB]
    · rw [show 2 * (2 * (((0 : ℕ) : ℝ) * (Real.pi / 4)) - fe - fk) = -(2 * (fe + fk)) by
        push_cast; ring, Real.cos_neg]
    · rw [show 2 * (2 * (((1 : ℕ) : ℝ) * (Real.pi / 4)) - fe - fk) = Real.pi - 2 * (fe + fk) by
        push_cast; ring, Real.cos_pi_sub, neg_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coupledIsoM4_def, coupledIsoM4_1_def, hmix]; simp only [add_zero, mul_zero, Real.cos_zero]
    ring
  · rw [coupledIsoM4_def, coupledIsoM4_2_def, hmix, add_zero,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
    ring
  · rw [coupledIsoM4_def, coupledIsoM4_2_def, hmix, zero_add,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
    ring
  · rw [coupledIsoM4_def, coupledIsoM4_4_def, hmix,
      show 2 * (Real.pi / 4 + Real.pi / 4) = Real.pi by ring,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi, Real.cos_pi_div_two]; ring

/-- Closed-form bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]` for a
coupled laminate isotropic in extension and bending with orthotropic coupling tensor `B`. -/
def condCoupledIsotropicOrthotropic (L : IdenticalLayerLaminate) : Prop :=
  0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
    0 < min (min (coupledIsoM4_1 L) (coupledIsoM4_2 L)) (coupledIsoM4_4 L)
theorem condCoupledIsotropicOrthotropic_def (L : IdenticalLayerLaminate) :
    condCoupledIsotropicOrthotropic L = (0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
      0 < min (min (coupledIsoM4_1 L) (coupledIsoM4_2 L)) (coupledIsoM4_4 L)) := by rfl
@[simp, grind =]
theorem condCoupledIsotropicOrthotropic_iff {L : IdenticalLayerLaminate} :
    condCoupledIsotropicOrthotropic L ↔ 0 ≤ L.R₀B ∧ 0 ≤ L.R₁B ∧ 0 < L.T₀ * L.T₁ - 6 * L.R₁B ^ 2 ∧
      0 < min (min (coupledIsoM4_1 L) (coupledIsoM4_2 L)) (coupledIsoM4_4 L) := Iff.rfl

/-- For a laminate isotropic in extension and bending (`R₀^A = R₁^A = R₀^D = R₁^D = 0`) with
nonnegative polar moduli and orthotropic coupling (`L.phiB = kB (π / 4)`, `kB ∈ {0, 1}`), uniform
positive definiteness of `[M(φ_ε, φ_κ)]` is equivalent to `condCoupledIsotropicOrthotropic L` with
zero hypotheses on the undefined polar angles `Φ_A, Φ_D, δ_A, δ_D`. -/
theorem forall_posDef_iff_condCoupledIsotropicOrthotropic (L : IdenticalLayerLaminate) {kB : ℕ}
    (hL : L.HasNonnegAnisoModuli) (hIso : IsExtensionBendingIsotropic L) (hkB : kB = 0 ∨ kB = 1)
    (hφB : L.phiB = (kB : ℝ) * (Real.pi / 4)) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔ condCoupledIsotropicOrthotropic L := by
  rw [forall_posDef_iff_condCoupledIsotropic L hL hIso, condCoupledIsotropic_iff,
    condCoupledIsotropicOrthotropic_iff]
  rcases coupledIsoM4_corner_evals L hkB hφB with ⟨he1, he2, _, he4⟩
  simp only [lt_min_iff]
  constructor
  · rintro ⟨h0, h1, h6, hall⟩
    exact ⟨h0, h1, h6, ⟨he1 ▸ hall 0 0, he2 ▸ hall (Real.pi / 4) 0⟩,
      he4 ▸ hall (Real.pi / 4) (Real.pi / 4)⟩
  · rintro ⟨h0, h1, h6, ⟨hm1, _⟩, _⟩
    refine ⟨h0, h1, h6, fun fe fk ↦ ?_⟩
    let u := 1 - Real.cos (2 * fe) ^ 2
    let v := 1 - Real.cos (2 * fk) ^ 2
    let w := 1 - Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2
    have hu : 0 ≤ u := by linarith [Real.cos_sq_le_one (2 * fe)]
    have hv : 0 ≤ v := by linarith [Real.cos_sq_le_one (2 * fk)]
    have hw : 0 ≤ w := by linarith [Real.cos_sq_le_one (2 * (2 * L.phiB - fe - fk))]
    have hid : coupledIsoM4 L fe fk - coupledIsoM4_1 L =
        6 * (L.T₀ * L.T₁ - 6 * L.R₁B ^ 2) * L.R₁B ^ 2 * (u + v) +
        36 * L.R₁B ^ 4 * u * v + 3 * L.T₁ ^ 2 * L.R₀B ^ 2 * w := by
      rw [coupledIsoM4_def, coupledIsoM4_1_def]; dsimp [u, v, w]; ring
    have hdiff : 0 ≤ coupledIsoM4 L fe fk - coupledIsoM4_1 L := by rw [hid]; positivity
    linarith

/-! ### 6. Concrete Ply-Stack and Special-Symmetry Non-Vacuity Witnesses -/

/-- The 18-ply Werren–Norris E-glass/epoxy laminate satisfies `IsExtensionBendingIsotropic`,
`condCoupledIsotropic`, and has a nonzero (hence indefinite and anisotropic) coupling tensor `B`. -/
theorem glassEpoxy18_satisfies_condCoupledIsotropic :
    let L := laminateOfPlyStack glassEpoxyPly 1 werrenNorrisAngles18
    IsExtensionBendingIsotropic L ∧ condCoupledIsotropic L ∧ L.tensorB 0 ≠ 0 := by
  intro L
  have hWN := laminateOfPlyStack_werrenNorris18 glassEpoxyPly 1 (by norm_num) (by norm_num)
  have hIso : IsExtensionBendingIsotropic L := hWN.1
  have hL : L.HasNonnegAnisoModuli :=
    (laminateOfPlyStack_tensors glassEpoxyPly 1 (by decide : 0 < 18)
      werrenNorrisAngles18).2.2.2 (by norm_num) (by norm_num) (by norm_num)
  rcases glassEpoxy18_condGeneral with ⟨_, _, hBne, hPD⟩
  exact ⟨hIso, (forall_posDef_iff_condCoupledIsotropic L hL hIso).mp hPD, hBne⟩

/-- Joint non-vacuity witness for aligned fully square-symmetric coupled laminates (`B ≠ 0`,
`condFullySquareSymmAligned L 0 1`, and uniform positive definiteness of `[M]`). -/
theorem exists_coupled_fullySquareSymmAligned_witness :
    ∃ L : IdenticalLayerLaminate, L.HasNonnegAnisoModuli ∧ IsFullySquareSymmetric L ∧
      IsAlignedOrthotropic L 0 0 0 0 1 ∧ L.tensorB 0 ≠ 0 ∧
      condFullySquareSymmAligned L 0 1 ∧ ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 2, h := 1, R₀A := 3, R₁A := 0, Φ₀A := 0, Φ₁A := 0
      R₀D := 2, R₁D := 0, Φ₀D := Real.pi / 4, Φ₁D := 0, R₀B := 2, R₁B := 0, Φ₀B := 0, Φ₁B := 0 }
  have hL : L.HasNonnegAnisoModuli := by rw [hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hFS : IsFullySquareSymmetric L := by rw [isFullySquareSymmetric_iff]; dsimp [L]; norm_num
  have hAO : IsAlignedOrthotropic L 0 0 0 0 1 := by
    rw [isAlignedOrthotropic_iff, deltaA_def, deltaD_def, phiA_def, phiB_def, phiD_def]
    simp_rw [polarAngleShift_def]; dsimp [L]; simp
  have hBne : L.tensorB 0 ≠ 0 := by rw [ne_eq, tensorB_eq_zero_iff]; dsimp [L]; norm_num
  have hC : condFullySquareSymmAligned L 0 1 := by
    rw [condFullySquareSymmAligned_iff, fullySqSymmM4_1_def, fullySqSymmM4_2_def,
      fullySqSymmM4_3_def, fullySqSymmM4_4_def]; dsimp [L]; norm_num
  exact ⟨L, hL, hFS, hAO, hBne, hC,
    (forall_posDef_iff_condFullySquareSymmAligned L hL hFS hAO).mpr hC⟩

/-- Joint non-vacuity witness for aligned `R₀`-orthotropic coupled laminates (`B ≠ 0`,
`condR0OrthotropicAligned L 0 1`, and uniform positive definiteness of `[M]`). -/
theorem exists_coupled_r0OrthotropicAligned_witness :
    ∃ L : IdenticalLayerLaminate, L.HasNonnegAnisoModuli ∧ IsR0OrthotropicLaminate L ∧
      IsAlignedOrthotropic L 0 1 0 0 0 ∧ L.tensorB 0 ≠ 0 ∧
      condR0OrthotropicAligned L 0 1 ∧ ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 2, h := 1, R₀A := 0, R₁A := 2, Φ₀A := 0, Φ₁A := 0, R₀B := 0, R₁B := 1
      R₀D := 0, R₁D := 1, Φ₀D := -(Real.pi / 2), Φ₁D := -(Real.pi / 2), Φ₀B := 0, Φ₁B := 0 }
  have hL : L.HasNonnegAnisoModuli := by rw [hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hR0 : IsR0OrthotropicLaminate L := by rw [isR0OrthotropicLaminate_iff]; dsimp [L]; norm_num
  have hAO : IsAlignedOrthotropic L 0 1 0 0 0 := by
    rw [isAlignedOrthotropic_iff, deltaA_def, deltaD_def, phiA_def, phiB_def, phiD_def]
    simp_rw [polarAngleShift_def]; dsimp [L]; simp
  have hBne : L.tensorB 0 ≠ 0 := by rw [ne_eq, tensorB_eq_zero_iff]; dsimp [L]; norm_num
  have hC : condR0OrthotropicAligned L 0 1 := by
    rw [condR0OrthotropicAligned_iff, r0AlignedM4_1_def, r0AlignedM4_2_def, r0AlignedM4_3_def]
    dsimp [L]; norm_num
  exact ⟨L, hL, hR0, hAO, hBne, hC,
    (forall_posDef_iff_condR0OrthotropicAligned L hL hR0 hAO).mpr hC⟩

/-- Joint non-vacuity witness for coupled isotropic laminates with orthotropic coupling `B`
(`R₀^B > 0`, `R₁^B > 0`, `condCoupledIsotropicOrthotropic L`, and uniform positive definiteness). -/
theorem exists_coupled_isotropicOrthotropic_witness :
    ∃ L : IdenticalLayerLaminate, L.HasNonnegAnisoModuli ∧ IsExtensionBendingIsotropic L ∧
      0 < L.R₀B ∧ 0 < L.R₁B ∧ L.tensorB 0 ≠ 0 ∧ L.phiB = (1 : ℕ) * (Real.pi / 4) ∧
      condCoupledIsotropicOrthotropic L ∧ ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 2, h := 1, R₀A := 0, R₁A := 0, Φ₀A := 0, Φ₁A := 0
      R₀D := 0, R₁D := 0, Φ₀D := 0, Φ₁D := 0, R₀B := 2, R₁B := 1, Φ₀B := Real.pi / 4, Φ₁B := 0 }
  have hL : L.HasNonnegAnisoModuli := by rw [hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hIso : IsExtensionBendingIsotropic L := by
    rw [isExtensionBendingIsotropic_iff]; dsimp [L]; norm_num
  have hφB : L.phiB = (1 : ℕ) * (Real.pi / 4) := by rw [phiB_def, polarAngleShift_def]; simp [L]
  have hBne : L.tensorB 0 ≠ 0 := by rw [ne_eq, tensorB_eq_zero_iff]; dsimp [L]; norm_num
  have hC : condCoupledIsotropicOrthotropic L := by
    rw [condCoupledIsotropicOrthotropic_iff, coupledIsoM4_1_def, coupledIsoM4_2_def,
      coupledIsoM4_4_def]; dsimp [L]; norm_num
  exact ⟨L, hL, hIso, by dsimp [L]; norm_num, by dsimp [L]; norm_num, hBne, hφB, hC,
    (forall_posDef_iff_condCoupledIsotropicOrthotropic L hL hIso (Or.inr rfl) hφB).mpr hC⟩

end Papers.arxiv_2309_17312
