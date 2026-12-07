/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_07847.Defs
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import PaperLib.Analysis.HilbertCStarModule.Surjectivity
import PaperLib.Analysis.HilbertCStarModule.OperatorRange

/-!
# Range Inclusion and Invertibility for Controlled `⋆-K`-Operator Frames (`arXiv:2302.07847`)

This module formalizes Section 3 (*Operators preserving controlled $\ast$-$K$-operator frame*) of
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator
frame for $End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_of_range_subset`: Section 3,
  Proposition 4 (range inclusion `Set.range U ⊆ Set.range K` transfers `(C, C')`-controlled
  `⋆-K`-operator frames to `(C, C')`-controlled `⋆-U`-operator frames).
* `Papers.arxiv_2302_07847.isUnit_of_controlledStarKOperatorFrame_mul_left_right`,
  `Papers.arxiv_2302_07847.isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit`,
  `Papers.arxiv_2302_07847.isUnit_of_controlledStarKOperatorFrame_mul_left_right_complex`:
  Section 3, Theorem 4 (repaired invertibility criterion when `{Tᵢ U}` and `{Tᵢ U*}` are
  `(C, C')`-controlled `⋆-K`-operator frames with positive-conjugation-injective or invertible
  lower bounds, and unconditionally over `A = ℂ`).

## Source correspondence

* Section 3, Proposition 4 — `controlledStarKOperatorFrame_of_range_subset`.
* Section 3, Theorem 4 (repaired) — `isUnit_of_controlledStarKOperatorFrame_mul_left_right`,
  `isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit`,
  `isUnit_of_controlledStarKOperatorFrame_mul_left_right_complex`.

## Formalization Notes

See `README.md#formalization-notes` for Section 3, Theorem 4 (`A_k ≠ 0` without a zero-divisor /
positive-conjugation-cancellation assumption on `A` allows non-invertible closed-range `U`).
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Papers.arxiv_2302_07847

open CStarModule

section Section3

variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- **Section 3, Proposition 4**: if `Set.range U ⊆ Set.range K` and `T` is a
`(C, C')`-controlled `*-K`-operator frame for `AdjointableEnd A H`, then `T` is a
`(C, C')`-controlled `*-U`-operator frame for `AdjointableEnd A H`. -/
theorem controlledStarKOperatorFrame_of_range_subset
    {C C' K U : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hrng : Set.range U ⊆ Set.range K)
    (hT : IsControlledStarKOperatorFrame C C' K T) :
    IsControlledStarKOperatorFrame C C' U T := by
  rw [isControlledStarKOperatorFrame_iff] at hT ⊢
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  obtain ⟨l, hl_pos, hle⟩ := AdjointableMap.majorization_of_range_subset K U hrng
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  let A' : A := (Real.sqrt l)⁻¹ • A_bd
  have hA' : A' ≠ 0 := smul_ne_zero (inv_ne_zero hsqrt_pos.ne') hTB.lower_ne_zero
  refine ⟨A', B_bd, hTB.toBesselWith, hA', fun x ↦ ?_⟩
  have hpt := (AdjointableEnd.le_iff_forall_inner_self_le _ _).mp hle x
  have hsmul : (l • (K.comp K.symm)) x = l • (K.comp K.symm) x := by
    rw [← Complex.coe_smul, AdjointableMap.smul_apply', Complex.coe_smul]
  rw [hsmul, CStarModule.inner_smul_right_real, AdjointableMap.inner_comp_symm_self,
    AdjointableMap.inner_comp_symm_self] at hpt
  have hconj := CStarAlgebra.conjugate_le_conjugate A' hpt
  have hstarA' : star A' = (Real.sqrt l)⁻¹ • star A_bd := by
    dsimp [A']
    rw [star_smul, star_trivial]
  have hrew : A' * (l • ⟪K.adjoint x, K.adjoint x⟫_A) * star A' =
      A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd := by
    dsimp [A']
    rw [hstarA', smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      smul_smul, smul_smul]
    have hcoef : (Real.sqrt l)⁻¹ * (Real.sqrt l)⁻¹ * l = 1 := by
      calc (Real.sqrt l)⁻¹ * (Real.sqrt l)⁻¹ * l
          = (Real.sqrt l)⁻¹ * (Real.sqrt l)⁻¹ * (Real.sqrt l * Real.sqrt l) := by
              rw [Real.mul_self_sqrt hl_pos.le]
        _ = 1 := by field_simp [hsqrt_pos.ne']
    rw [hcoef, one_smul]
  exact hconj.trans (hrew ▸ hTB.lower_le x)

/-- **Section 3, Theorem 4 (repaired)**: if `K : AdjointableEnd A H` has dense range, `U` has
closed range and commutes with `C, C' ∈ GL⁺(H)`, and `{T i * U}` and `{T i * U.symm}` are
`(C, C')`-controlled `*-K`-operator frames with lower bounds `A₁, A₂` whose positive conjugation
maps `y ↦ A_k * y * star A_k` have trivial kernel on `0 ≤ y`, then `U` is invertible in
`AdjointableEnd A H`. -/
theorem isUnit_of_controlledStarKOperatorFrame_mul_left_right
    {C C' K U : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hdense : DenseRange K) (hU_closed : IsClosed (Set.range U))
    (hUC : U * C = C * U) (hUC' : U * C' = C' * U)
    {A₁ B₁ A₂ B₂ : A}
    (hTU : IsControlledStarKOperatorFrameWith C C' K (fun i : I ↦ T i * U) A₁ B₁)
    (hA₁ : ∀ y : A, 0 ≤ y → A₁ * y * star A₁ = 0 → y = 0)
    (hTUadj : IsControlledStarKOperatorFrameWith C C' K (fun i : I ↦ T i * U.symm) A₂ B₂)
    (hA₂ : ∀ y : A, 0 ≤ y → A₂ * y * star A₂ = 0 → y = 0) :
    IsUnit U := by
  have hK_adj_inj : Function.Injective K.adjoint :=
    AdjointableMap.injective_adjoint_of_denseRange hdense
  have hU_inj : Function.Injective U := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum0 : ∑' i : I, ⟪(T i * U) (C x), (T i * U) (C' x)⟫_A = 0 := by
      have hterm : ∀ i : I, ⟪(T i * U) (C x), (T i * U) (C' x)⟫_A = 0 := by
        intro i
        have hUx0 : (T i * U) (C x) = 0 := by
          rw [AdjointableMap.mul_apply, ← AdjointableMap.mul_apply U C, hUC,
            AdjointableMap.mul_apply, hx, map_zero, map_zero]
        rw [hUx0, CStarModule.inner_zero_left]
      simp_rw [hterm, tsum_zero]
    have hlow := hTU.lower_le x
    rw [hsum0] at hlow
    have hnn : 0 ≤ A₁ * ⟪K.adjoint x, K.adjoint x⟫_A * star A₁ :=
      CStarAlgebra.conjugate_nonneg_of_nonneg' A₁ inner_self_nonneg
    have heq0 : A₁ * ⟪K.adjoint x, K.adjoint x⟫_A * star A₁ = 0 := le_antisymm hlow hnn
    have hKeq0 : ⟪K.adjoint x, K.adjoint x⟫_A = 0 := hA₁ _ inner_self_nonneg heq0
    exact hK_adj_inj (by simpa only [map_zero] using inner_self.mp hKeq0)
  have hUadjC : U.symm * C = C * U.symm := by
    have h1 := congrArg star hUC
    have hs1 : star (U * C) = star C * star U := AdjointableMap.symm_comp U C
    have hs2 : star (C * U) = star U * star C := AdjointableMap.symm_comp C U
    rw [hs1, hs2, hTU.posInvertible_left.isSelfAdjoint.star_eq] at h1
    exact h1.symm
  have hUadjC' : U.symm * C' = C' * U.symm := by
    have h1 := congrArg star hUC'
    have hs1 : star (U * C') = star C' * star U := AdjointableMap.symm_comp U C'
    have hs2 : star (C' * U) = star U * star C' := AdjointableMap.symm_comp C' U
    rw [hs1, hs2, hTU.posInvertible_right.isSelfAdjoint.star_eq] at h1
    exact h1.symm
  have hU_adj_inj : Function.Injective U.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum0 : ∑' i : I, ⟪(T i * U.symm) (C x), (T i * U.symm) (C' x)⟫_A = 0 := by
      have hterm : ∀ i : I, ⟪(T i * U.symm) (C x), (T i * U.symm) (C' x)⟫_A = 0 := by
        intro i
        have hUadjx0 : (T i * U.symm) (C x) = 0 := by
          rw [AdjointableMap.mul_apply, ← AdjointableMap.mul_apply U.symm C, hUadjC,
            AdjointableMap.mul_apply, AdjointableMap.symm_apply, hx, map_zero, map_zero]
        rw [hUadjx0, CStarModule.inner_zero_left]
      simp_rw [hterm, tsum_zero]
    have hlow := hTUadj.lower_le x
    rw [hsum0] at hlow
    have hnn : 0 ≤ A₂ * ⟪K.adjoint x, K.adjoint x⟫_A * star A₂ :=
      CStarAlgebra.conjugate_nonneg_of_nonneg' A₂ inner_self_nonneg
    have heq0 : A₂ * ⟪K.adjoint x, K.adjoint x⟫_A * star A₂ = 0 := le_antisymm hlow hnn
    have hKeq0 : ⟪K.adjoint x, K.adjoint x⟫_A = 0 := hA₂ _ inner_self_nonneg heq0
    exact hK_adj_inj (by simpa only [map_zero] using inner_self.mp hKeq0)
  exact AdjointableEnd.isUnit_of_injective_of_isClosed_range U hU_inj hU_adj_inj hU_closed

/-- **Section 3, Theorem 4 (invertible-bounds specialization)**: if `{T i * U}` and
`{T i * U.symm}` are `(C, C')`-controlled `*-K`-operator frames with invertible lower bounds
`A₁, A₂`, then `U` is invertible in `AdjointableEnd A H`. -/
theorem isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit
    {C C' K U : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hdense : DenseRange K) (hU_closed : IsClosed (Set.range U))
    (hUC : U * C = C * U) (hUC' : U * C' = C' * U)
    {A₁ B₁ A₂ B₂ : A}
    (hTU : IsControlledStarKOperatorFrameWith C C' K (fun i : I ↦ T i * U) A₁ B₁)
    (hA₁ : IsUnit A₁)
    (hTUadj : IsControlledStarKOperatorFrameWith C C' K (fun i : I ↦ T i * U.symm) A₂ B₂)
    (hA₂ : IsUnit A₂) :
    IsUnit U := by
  have cancel_of_isUnit : ∀ {a : A}, IsUnit a → ∀ y : A, 0 ≤ y → a * y * star a = 0 → y = 0 := by
    intro a ha y _ hy
    obtain ⟨u, hu⟩ := ha
    let uinv : A := ↑u⁻¹
    have hmulL : uinv * a = 1 := by rw [← hu]; exact u.inv_mul
    have hmulR : star a * star uinv = 1 := by
      calc star a * star uinv = star (uinv * a) := (star_mul uinv a).symm
        _ = star (1 : A) := by rw [hmulL]
        _ = 1 := star_one A
    calc y = 1 * y * 1 := by rw [one_mul, mul_one]
      _ = (uinv * a) * y * (star a * star uinv) := by rw [hmulL, hmulR]
      _ = uinv * (a * y * star a) * star uinv := by simp only [mul_assoc]
      _ = 0 := by rw [hy, mul_zero, zero_mul]
  exact isUnit_of_controlledStarKOperatorFrame_mul_left_right hdense hU_closed hUC hUC'
    hTU (cancel_of_isUnit hA₁) hTUadj (cancel_of_isUnit hA₂)

end Section3

section ComplexCase

/-- **Section 3, Theorem 4 (Hilbert space specialization, `A = ℂ`)**: over `ℂ`, nonzero frame
bounds are automatically units, so the literal statement holds without extra cancellation
hypotheses. -/
theorem isUnit_of_controlledStarKOperatorFrame_mul_left_right_complex
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C C' K U : AdjointableEnd ℂ H} {T : I → AdjointableEnd ℂ H}
    (hdense : DenseRange K) (hU_closed : IsClosed (Set.range U))
    (hUC : U * C = C * U) (hUC' : U * C' = C' * U)
    (hTU : IsControlledStarKOperatorFrame C C' K (fun i : I ↦ T i * U))
    (hTUadj : IsControlledStarKOperatorFrame C C' K (fun i : I ↦ T i * U.symm)) :
    IsUnit U := by
  obtain ⟨A₁, B₁, hTU_with⟩ := hTU
  obtain ⟨A₂, B₂, hTUadj_with⟩ := hTUadj
  exact isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit hdense hU_closed hUC hUC'
    hTU_with (Ne.isUnit hTU_with.lower_ne_zero) hTUadj_with (Ne.isUnit hTUadj_with.lower_ne_zero)

end ComplexCase

end Papers.arxiv_2302_07847
