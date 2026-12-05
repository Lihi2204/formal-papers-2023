module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Papers.arxiv_2301_03175.ProximalPoint

import TauCeti.Data.EReal.Operations

/-!
# Finite $\mathcal{F}_{0,\infty}$ Nonsmooth Convex Interpolation

This module formalizes the $(0, 0, 0)$-augmented point-triple indexing and finite
$\mathcal{F}_{0,\infty}$ nonsmooth convex interpolation equivalence used in Guoyong Gu and
Junfeng Yang, *Tight Convergence Rate in Subgradient Norm of the Proximal Point Algorithm*
(`arXiv:2301.03175v1`, Section 2.1, citing Taylor–Hendrickx–Glineur).

All declarations live in `namespace Papers.arxiv_2301_03175` and all proofs use only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2301_03175.zeroAugmentedPts`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_def`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_zero`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_succ`: the `Fin (N + 1)`-indexed $(0, 0, 0)$-augmented
  sequence `{(0, 0, 0), (x 1, g 1, fVal 1), ..., (x N, g N, fVal N)}` and its simp/definitional API.
* `Papers.arxiv_2301_03175.IsConvexInterpolable`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_def`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_iff`: $\mathcal{F}_{0,\infty}$-interpolability
  by a closed proper convex functional `Optimization.ProxMoreau.IsClosedProperConvex`.
* `Papers.arxiv_2301_03175.isConvexInterpolable_iff_subgradient_ineq`: equivalence of finite
  $\mathcal{F}_{0,\infty}$-interpolability on a real inner product space with all pairwise
  subgradient inequalities `f_i + ⟪x_j - x_i, g_i⟫_ℝ ≤ f_j`.
* `Papers.arxiv_2301_03175.isConvexInterpolable_zero_cons_iff`: origin-augmented
  $\mathcal{F}_{0,\infty}$-interpolability equivalence on `Finset.Icc 1 N`.

## Source correspondence

Read against `main.tex` (`arXiv:2301.03175v1`, Section 2.1):

* $\mathcal{F}_{0,\infty}$ interpolation definition and Taylor–Hendrickx–Glineur criterion
  (Section 2.1, lines 310–349): `Papers.arxiv_2301_03175.zeroAugmentedPts`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_def`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_zero`,
  `Papers.arxiv_2301_03175.zeroAugmentedPts_succ`,
  `Papers.arxiv_2301_03175.IsConvexInterpolable`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_def`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_iff`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_iff_subgradient_ineq`,
  `Papers.arxiv_2301_03175.isConvexInterpolable_zero_cons_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_03175

open Set Optimization.ProxMoreau
open scoped InnerProductSpace RealInnerProductSpace

/-! ### $\mathcal{F}_{0,\infty}$ Nonsmooth Convex Interpolation -/

section ZeroAugmentedPts

variable {H : Type*} [Zero H]

/-- The `(0, 0, 0)`-augmented interpolation family
`{(0, 0, 0), (x 1, g 1, fVal 1), ..., (x N, g N, fVal N)}` indexed by `Fin (N + 1)`, sending `0` to
`(0, 0, 0)` and `i.succ` (`i : Fin N`) to `(x (i + 1), g (i + 1), fVal (i + 1))`. -/
def zeroAugmentedPts (N : ℕ) (x g : ℕ → H) (fVal : ℕ → ℝ) : Fin (N + 1) → H × H × ℝ :=
  Fin.cases (0, 0, 0) (fun i ↦ (x (i.1 + 1), g (i.1 + 1), fVal (i.1 + 1)))

/-- Definitional unfolding of `zeroAugmentedPts`. -/
theorem zeroAugmentedPts_def (N : ℕ) (x g : ℕ → H) (fVal : ℕ → ℝ) :
    zeroAugmentedPts N x g fVal =
      Fin.cases (0, 0, 0) (fun i ↦ (x (i.1 + 1), g (i.1 + 1), fVal (i.1 + 1))) := by rfl

/-- Evaluation of `zeroAugmentedPts` at index `0`. -/
@[simp, grind =]
theorem zeroAugmentedPts_zero (N : ℕ) (x g : ℕ → H) (fVal : ℕ → ℝ) :
    zeroAugmentedPts N x g fVal 0 = (0, 0, 0) := by simp [zeroAugmentedPts_def]

/-- Evaluation of `zeroAugmentedPts` at successor index `i.succ`. -/
@[simp, grind =]
theorem zeroAugmentedPts_succ {N : ℕ} (x g : ℕ → H) (fVal : ℕ → ℝ) (i : Fin N) :
    zeroAugmentedPts N x g fVal i.succ = (x (i.1 + 1), g (i.1 + 1), fVal (i.1 + 1)) := by
  simp [zeroAugmentedPts_def]

end ZeroAugmentedPts

section ConvexInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonsmooth convex interpolation ($\mathcal{F}_{0,\infty}$-interpolability) for an indexed family
of triples `(x_i, g_i, f_i) : H × H × ℝ`: there exists a closed proper convex functional
`f : H → EReal` satisfying `f x_i = f_i` and `g_i ∈ ∂f(x_i)` for every index `i`. -/
def IsConvexInterpolable {ι : Type*} (pts : ι → H × H × ℝ) : Prop :=
  ∃ f : H → EReal, IsClosedProperConvex f ∧
    ∀ i, f (pts i).1 = ((pts i).2.2 : EReal) ∧
      (pts i).2.1 ∈ TauCeti.subdifferential (innerₗ H) f (pts i).1

/-- Definitional unfolding of `IsConvexInterpolable`. -/
theorem isConvexInterpolable_def {ι : Type*} (pts : ι → H × H × ℝ) :
    IsConvexInterpolable pts = (∃ f : H → EReal, IsClosedProperConvex f ∧
      ∀ i, f (pts i).1 = ((pts i).2.2 : EReal) ∧
        (pts i).2.1 ∈ TauCeti.subdifferential (innerₗ H) f (pts i).1) := by rfl

/-- Characterization of `IsConvexInterpolable`. -/
@[simp, grind =]
theorem isConvexInterpolable_iff {ι : Type*} {pts : ι → H × H × ℝ} :
    IsConvexInterpolable pts ↔ ∃ f : H → EReal, IsClosedProperConvex f ∧
      ∀ i, f (pts i).1 = ((pts i).2.2 : EReal) ∧
        (pts i).2.1 ∈ TauCeti.subdifferential (innerₗ H) f (pts i).1 := by
  rw [isConvexInterpolable_def]

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {F : α → X → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ F i x)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa only [Finset.cons_empty, Finset.sup'_singleton] using hF a (Finset.mem_cons_self a ∅)
    · rw [show (fun x ↦ (Finset.cons a t hat).sup' hs (fun i ↦ F i x)) =
        fun x ↦ max (F a x) (t.sup' ht (fun i ↦ F i x)) from
          funext fun x ↦ Finset.sup'_cons ht (fun i ↦ F i x)]
      exact (hF a (Finset.mem_cons_self a t)).max
        (ih ht fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

/-- **Finite $\mathcal{F}_{0,\infty}$ convex interpolation criterion.** On any real inner product
space `H`, a nonempty finite family `pts : ι → H × H × ℝ` of triples `(x_i, g_i, f_i)` is
interpolable by a closed proper convex functional `f : H → EReal` if and only if all pairwise
subgradient inequalities `f_i + ⟪x_j - x_i, g_i⟫_ℝ ≤ f_j` hold. -/
theorem isConvexInterpolable_iff_subgradient_ineq {ι : Type*} [Finite ι] [Nonempty ι]
    {pts : ι → H × H × ℝ} :
    IsConvexInterpolable pts ↔
      ∀ i j, (pts i).2.2 + ⟪(pts j).1 - (pts i).1, (pts i).2.1⟫_ℝ ≤ (pts j).2.2 := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [isConvexInterpolable_iff]
  refine ⟨fun ⟨f, _, hpts⟩ i j ↦ ?_, fun hineq ↦ ?_⟩
  · have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) (hpts i).2 (pts j).1
    rw [(hpts i).1, (hpts j).1, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    exact hsub
  · let piece : ι → H → ℝ := fun i x ↦ (pts i).2.2 + ⟪x - (pts i).1, (pts i).2.1⟫_ℝ
    let φ : H → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ piece i x)
    let f : H → EReal := fun x ↦ (φ x : EReal)
    have hcont : Continuous φ :=
      continuous_finset_sup' Finset.univ_nonempty fun _ _ ↦
        continuous_const.add ((continuous_id.sub continuous_const).inner continuous_const)
    have hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a₁ a₂ ha₁ ha₂ ha₁₂
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, f,
        EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hvec : a₁ • x₁ + a₂ • x₂ - (pts i).1 =
          a₁ • (x₁ - (pts i).1) + a₂ • (x₂ - (pts i).1) := by
        conv_lhs => rw [← one_smul ℝ (pts i).1, ← ha₁₂, add_smul]
        simp only [smul_sub]; abel
      have hle₁ : piece i x₁ ≤ φ x₁ := Finset.le_sup' (fun k ↦ piece k x₁) (Finset.mem_univ i)
      have hle₂ : piece i x₂ ≤ φ x₂ := Finset.le_sup' (fun k ↦ piece k x₂) (Finset.mem_univ i)
      dsimp only [piece] at hle₁ hle₂ ⊢
      rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hval : (pts i).2.2 = (a₁ + a₂) * (pts i).2.2 := by rw [ha₁₂, one_mul]
      nlinarith
    have hf : IsClosedProperConvex f := isClosedProperConvex_iff.mpr
      ⟨TauCeti.isProper_coe φ, hconv, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
    have hφ_eq (j : ι) : φ (pts j).1 = (pts j).2.2 :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hineq i j)
        (by simpa only [piece, sub_self, inner_zero_left, add_zero] using
          Finset.le_sup' (fun i ↦ piece i (pts j).1) (Finset.mem_univ j))
    refine ⟨f, hf, fun j ↦ ⟨congrArg (fun r : ℝ ↦ (r : EReal)) (hφ_eq j), ?_⟩⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x; rw [hφ_eq j, innerₗ_apply_apply]
    exact Finset.le_sup' (fun i ↦ piece i x) (Finset.mem_univ j)

/-- **Origin-augmented $\mathcal{F}_{0,\infty}$ interpolation criterion.** The family
`{(0, 0, 0), (x 1, g 1, fVal 1), ..., (x N, g N, fVal N)}` is interpolable by a closed proper convex
functional on `H` if and only if `0 ≤ fVal i` (`1 ≤ i ≤ N`), `fVal i + ⟪g i, -x i⟫_ℝ ≤ 0`
(`1 ≤ i ≤ N`), and `fVal i + ⟪g i, x j - x i⟫_ℝ ≤ fVal j` (`1 ≤ i, j ≤ N`, `i ≠ j`). -/
theorem isConvexInterpolable_zero_cons_iff {N : ℕ} {x g : ℕ → H} {fVal : ℕ → ℝ} :
    IsConvexInterpolable (zeroAugmentedPts N x g fVal) ↔
      (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
        (∀ i ∈ Finset.Icc 1 N, fVal i + ⟪g i, -x i⟫_ℝ ≤ 0) ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
          fVal i + ⟪g i, x j - x i⟫_ℝ ≤ fVal j) := by
  rw [isConvexInterpolable_iff_subgradient_ineq]
  refine ⟨fun hall ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi j hj _ ↦ ?_⟩, ?_⟩
  · obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    simpa only [zeroAugmentedPts_zero, zeroAugmentedPts_succ, Nat.sub_add_cancel hi1, sub_zero,
      inner_zero_right, add_zero] using hall 0 (Fin.succ ⟨i - 1, by omega⟩)
  · obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    simpa only [zeroAugmentedPts_zero, zeroAugmentedPts_succ, Nat.sub_add_cancel hi1, zero_sub,
      real_inner_comm] using hall (Fin.succ ⟨i - 1, by omega⟩) 0
  · obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    simpa only [zeroAugmentedPts_succ, Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1,
      real_inner_comm] using hall (Fin.succ ⟨i - 1, by omega⟩) (Fin.succ ⟨j - 1, by omega⟩)
  · rintro ⟨hf_nonneg, hOpt, hInterp⟩ p q
    refine Fin.cases (Fin.cases (by simp) fun b ↦ ?_) (fun a ↦ Fin.cases ?_ fun b ↦ ?_) p q
    · simp only [zeroAugmentedPts_zero, zeroAugmentedPts_succ, sub_zero, inner_zero_right, add_zero]
      exact hf_nonneg (b.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · simp only [zeroAugmentedPts_zero, zeroAugmentedPts_succ, zero_sub]; rw [real_inner_comm]
      exact hOpt (a.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rcases eq_or_ne a b with rfl | hab
      · simp
      · simp only [zeroAugmentedPts_succ]; rw [real_inner_comm]
        exact hInterp (a.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (b.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun heq ↦ hab (Fin.ext (by omega))

end ConvexInterpolation

end Papers.arxiv_2301_03175

end

end
