/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Relaxed Monotonicity of Clarke Subgradients and Section 4 Remark 11

Formalization under standard Lean axioms of Section 4, Remark 11 (`\label{RRCC}`, equations `(6)`
`\label{EXX1}` and `(8)` `\label{EXX2}`) of *A Class of Elliptic
Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Relaxed and shifted monotonicity**: `IsRelaxedMonotoneSubdiff`, Hilbert-space agreement
   between `TauCeti.clarkeSubdiff` and `VariationalAnalysis.clarkeGradSubdiff` under
   `LocallyLipschitz`, `m = 0` monotonicity for continuous convex functionals, and equivalence with
   monotonicity of `x ↦ ∂j(x) + m J(x)` and of `∂(j + (m / 2) ‖·‖²)`.
2. **Literal formula (`remark11LiteralJ`)**: disproof showing that `j(r) = 1` on `[1, ∞)` jumps
   from `1 / 2` to `1` at `r = 1`, refuting continuity, local Lipschitzness, and boundedness of
   `∂j(1) = [0, ∞)` (`≠ [0, 1]`).
3. **Repaired `1`-Lipschitz potential (`remark11J`)**: setting `j(r) = 1 / 2` on `[1, ∞)` yields a
   `1`-Lipschitz nonconvex potential satisfying the stated `∂j(r)` formula, the `H(j)` bound `≤ 1`
   (`α = 1`, `β = 0`), and `¬ IsRelaxedMonotoneSubdiff m remark11J` for every `m : ℝ`.

## Main declarations

* `Papers.arxiv_2309_04609.IsRelaxedMonotoneSubdiff`,
  `Papers.arxiv_2309_04609.coe_clarkeDirDeriv_eq`,
  `Papers.arxiv_2309_04609.mem_clarkeSubdiff_iff_toDual_symm_mem_clarkeGradSubdiff`,
  `Papers.arxiv_2309_04609.isRelaxedMonotoneSubdiff_iff_clarkeGradSubdiff`,
  `Papers.arxiv_2309_04609.isRelaxedMonotoneSubdiff_zero_of_convexOn`,
  `Papers.arxiv_2309_04609.isRelaxedMonotoneSubdiff_iff_monotone_shift_duality`,
  `Papers.arxiv_2309_04609.isRelaxedMonotoneSubdiff_iff_monotone_shift_toDual`,
  `Papers.arxiv_2309_04609.isRelaxedMonotoneSubdiff_iff_monotone_clarkeGradSubdiff_add_sq`.
* `Papers.arxiv_2309_04609.remark11LiteralJ`,
  `Papers.arxiv_2309_04609.tendsto_remark11LiteralJ_nhdsLT_one`,
  `Papers.arxiv_2309_04609.not_continuousAt_remark11LiteralJ_one`,
  `Papers.arxiv_2309_04609.not_isLocallyLipschitzAt_remark11LiteralJ_one`,
  `Papers.arxiv_2309_04609.not_locallyLipschitz_remark11LiteralJ`,
  `Papers.arxiv_2309_04609.clarkeDirDeriv_remark11LiteralJ_one_one`,
  `Papers.arxiv_2309_04609.clarkeGradSubdiff_remark11LiteralJ_one`,
  `Papers.arxiv_2309_04609.clarkeGradSubdiff_remark11LiteralJ_one_ne_Icc`,
  `Papers.arxiv_2309_04609.not_isBounded_clarkeGradSubdiff_remark11LiteralJ_one`.
* `Papers.arxiv_2309_04609.remark11J`, `Papers.arxiv_2309_04609.lipschitzWith_one_remark11J`,
  `Papers.arxiv_2309_04609.locallyLipschitz_remark11J`,
  `Papers.arxiv_2309_04609.not_convexOn_univ_remark11J`,
  `Papers.arxiv_2309_04609.hasStrictDerivAt_remark11J_zero`,
  `Papers.arxiv_2309_04609.clarkeGradSubdiff_remark11J`,
  `Papers.arxiv_2309_04609.norm_le_one_of_mem_clarkeSubdiff_remark11J`,
  `Papers.arxiv_2309_04609.abs_le_one_of_mem_clarkeGradSubdiff_remark11J`,
  `Papers.arxiv_2309_04609.not_isRelaxedMonotoneSubdiff_remark11J`.

## Source correspondence
* `main.tex` (`arXiv:2309.04609v1`), Section 4, Remark 11
  (`\label{RRCC}`, lines 1295–1356).

## Formalization Notes
* In `arXiv:2309.04609v1` (`main.tex`, Section 4, Remark 11, lines 1313–1333), setting `j(r) =
  1` for `r ≥ 1` next to `j(r) = r ^ 2 / 2` on
  `[0, 1)` creates a jump from `1 / 2` to `1` at `r = 1`, so `remark11LiteralJ` is not locally
  Lipschitz at `1` and has `∂j(1) = [0, ∞) ≠ [0, 1]`. Setting `j(r) = 1 / 2` for `r ≥ 1`
  (`remark11J`) restores `1`-Lipschitz continuity and recovers all conclusions of Remark 11.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2309_04609

private lemma ereal_limsup_le_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b); rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
private lemma ereal_le_limsup_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
private lemma clarkeDirDeriv_neg_one_nonpos_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) :
    VariationalAnalysis.clarkeDirDeriv f r (-1) ≤ 0 := by
  rw [VariationalAnalysis.clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually ?_
  filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
    with p ⟨_, (ht : 0 < p.2)⟩
  exact EReal.coe_le_coe_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hf (by rw [smul_eq_mul]; linarith))) ht.le)

/-! ### Relaxed monotonicity and shifted monotonicity -/

section Seminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Relaxed monotonicity with constant `m : ℝ` of the Clarke generalized gradient of `j : X → ℝ`:
`-m * ‖x₁ - x₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (x₁ - x₂)` for all `x₁, x₂ : X`, `ζ₁ ∈ ∂j(x₁)`, `ζ₂ ∈ ∂j(x₂)`. -/
def IsRelaxedMonotoneSubdiff (m : ℝ) (j : X → ℝ) : Prop :=
  ∀ x₁ x₂ : X, ∀ ζ₁ ∈ TauCeti.clarkeSubdiff j x₁, ∀ ζ₂ ∈ TauCeti.clarkeSubdiff j x₂,
    -m * ‖x₁ - x₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (x₁ - x₂)
theorem isRelaxedMonotoneSubdiff_def (m : ℝ) (j : X → ℝ) :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X, ∀ ζ₁ ∈ TauCeti.clarkeSubdiff j x₁, ∀ ζ₂ ∈ TauCeti.clarkeSubdiff j x₂,
        -m * ‖x₁ - x₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (x₁ - x₂) := Iff.rfl
@[simp, grind =] theorem isRelaxedMonotoneSubdiff_iff {m : ℝ} {j : X → ℝ} :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X, ∀ ζ₁ ∈ TauCeti.clarkeSubdiff j x₁, ∀ ζ₂ ∈ TauCeti.clarkeSubdiff j x₂,
        -m * ‖x₁ - x₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (x₁ - x₂) := Iff.rfl
/-- Monotonicity of `IsRelaxedMonotoneSubdiff` in the relaxation parameter `m`. -/
theorem IsRelaxedMonotoneSubdiff.mono {m₁ m₂ : ℝ} {j : X → ℝ} (hm : m₁ ≤ m₂)
    (hj : IsRelaxedMonotoneSubdiff m₁ j) : IsRelaxedMonotoneSubdiff m₂ j :=
  fun x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂ ↦ (mul_le_mul_of_nonneg_right (neg_le_neg hm) (sq_nonneg _)).trans
    (hj x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂)
/-- Existence of `m ≥ 0` satisfying `IsRelaxedMonotoneSubdiff m j` is equivalent to existence of an
arbitrary real parameter `m : ℝ` satisfying `IsRelaxedMonotoneSubdiff m j`. -/
theorem exists_nonneg_isRelaxedMonotoneSubdiff_iff {j : X → ℝ} :
    (∃ m ≥ (0 : ℝ), IsRelaxedMonotoneSubdiff m j) ↔ ∃ m : ℝ, IsRelaxedMonotoneSubdiff m j :=
  ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨max m 0, le_max_right m 0, hm.mono (le_max_left m 0)⟩⟩
/-- Under `LocallyLipschitz j`, `(TauCeti.clarkeDirDeriv j x v : EReal)` agrees with
`VariationalAnalysis.clarkeDirDeriv j x v`. -/
theorem coe_clarkeDirDeriv_eq {j : X → ℝ} (hj : LocallyLipschitz j) (x v : X) :
    (TauCeti.clarkeDirDeriv j x v : EReal) = VariationalAnalysis.clarkeDirDeriv j x v := by
  have hjOn : LocallyLipschitzOn Set.univ j := locallyLipschitzOn_univ.2 hj
  obtain ⟨K, hK⟩ := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hj x
  refine le_antisymm ?_ ?_ <;> rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] <;>
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  · set s : ℝ := (VariationalAnalysis.clarkeDirDeriv j x v).toReal
    have hlt : VariationalAnalysis.clarkeDirDeriv j x v < ((s + ε : ℝ) : EReal) := by
      rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; linarith
    rw [VariationalAnalysis.clarkeDirDeriv_def] at hlt; rw [TauCeti.clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hjOn
      (mem_univ x) v) ((Filter.eventually_lt_of_limsup_lt hlt).mono
        fun _ hp ↦ (EReal.coe_lt_coe_iff.1 hp).le)
  · have hev := Filter.eventually_lt_of_limsup_lt (by linarith :
      TauCeti.clarkeDirDeriv j x v < TauCeti.clarkeDirDeriv j x v + ε)
      (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hjOn (mem_univ x) v)
    have hle : VariationalAnalysis.clarkeDirDeriv j x v ≤
        ((TauCeti.clarkeDirDeriv j x v + ε : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      exact ereal_limsup_le_of_eventually (hev.mono fun _ hp ↦ EReal.coe_le_coe_iff.2 hp.le)
    exact EReal.coe_le_coe_iff.1 ((hK.coe_toReal_clarkeDirDeriv v).trans_le hle)
/-- Under `LocallyLipschitz j`, `TauCeti.clarkeSubdiff j x = VariationalAnalysis.clarkeSubdiff j x`.
-/
theorem clarkeSubdiff_eq_variationalClarkeSubdiff {j : X → ℝ} (hj : LocallyLipschitz j) (x : X) :
    TauCeti.clarkeSubdiff j x = VariationalAnalysis.clarkeSubdiff j x := by
  ext ζ; simp only [TauCeti.mem_clarkeSubdiff_iff, VariationalAnalysis.mem_clarkeSubdiff_iff,
    ← coe_clarkeDirDeriv_eq hj x, EReal.coe_le_coe_iff]
/-- Shifted monotonicity equivalence in duality form: for any continuous linear map
`J : X →L[ℝ] StrongDual ℝ X` satisfying `(J x) x = ‖x‖ ^ 2`, `IsRelaxedMonotoneSubdiff m j` holds
if and only if `x ↦ (fun ζ ↦ ζ + m • J x) '' ∂j(x)` is monotone. -/
theorem isRelaxedMonotoneSubdiff_iff_monotone_shift_duality {J : X →L[ℝ] StrongDual ℝ X}
    (hJ : ∀ x : X, (J x) x = ‖x‖ ^ 2) {m : ℝ} {j : X → ℝ} :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X,
        ∀ η₁ ∈ (fun ζ ↦ ζ + m • J x₁) '' TauCeti.clarkeSubdiff j x₁,
        ∀ η₂ ∈ (fun ζ ↦ ζ + m • J x₂) '' TauCeti.clarkeSubdiff j x₂,
          0 ≤ (η₁ - η₂) (x₁ - x₂) := by
  rw [isRelaxedMonotoneSubdiff_iff]
  have hident : ∀ (x₁ x₂ : X) (ζ₁ ζ₂ : StrongDual ℝ X),
      ((ζ₁ + m • J x₁) - (ζ₂ + m • J x₂)) (x₁ - x₂) =
        (ζ₁ - ζ₂) (x₁ - x₂) + m * ‖x₁ - x₂‖ ^ 2 := fun x₁ x₂ ζ₁ ζ₂ ↦ by
    rw [show (ζ₁ + m • J x₁) - (ζ₂ + m • J x₂) = (ζ₁ - ζ₂) + m • J (x₁ - x₂) by
      rw [J.map_sub, smul_sub]; abel, add_apply, smul_apply, smul_eq_mul, hJ (x₁ - x₂)]
  refine ⟨fun h x₁ x₂ η₁ hη₁ η₂ hη₂ ↦ ?_, fun h x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  · rcases hη₁ with ⟨ζ₁, hζ₁, rfl⟩; rcases hη₂ with ⟨ζ₂, hζ₂, rfl⟩
    rw [hident]; linarith [h x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂]
  · have h0 := h x₁ x₂ (ζ₁ + m • J x₁) ⟨ζ₁, hζ₁, rfl⟩ (ζ₂ + m • J x₂) ⟨ζ₂, hζ₂, rfl⟩
    rw [hident] at h0; linarith
end Seminormed

/-- Every continuous convex functional `j : X → ℝ` on a real normed space satisfies
`IsRelaxedMonotoneSubdiff 0 j`. -/
theorem isRelaxedMonotoneSubdiff_zero_of_convexOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {j : X → ℝ} (hconv : ConvexOn ℝ Set.univ j) (hcont : Continuous j) :
    IsRelaxedMonotoneSubdiff 0 j := by
  have hj : LocallyLipschitz j :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun x ↦
      VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
  intro x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂
  rw [clarkeSubdiff_eq_variationalClarkeSubdiff hj x₁,
    VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hconv hcont.continuousAt,
    TauCeti.mem_subdifferential_coe_iff] at hζ₁
  rw [clarkeSubdiff_eq_variationalClarkeSubdiff hj x₂,
    VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hconv hcont.continuousAt,
    TauCeti.mem_subdifferential_coe_iff] at hζ₂
  have h1 : j x₁ + ζ₁ (x₂ - x₁) ≤ j x₂ := hζ₁ x₂
  have h2 : j x₂ + ζ₂ (x₁ - x₂) ≤ j x₁ := hζ₂ x₁
  have hflip : ζ₁ (x₂ - x₁) = -ζ₁ (x₁ - x₂) := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, ζ₁.map_neg]
  rw [neg_zero, zero_mul, sub_apply]; linarith

section Hilbert
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Riesz-duality correspondence between `TauCeti.clarkeSubdiff` and
`VariationalAnalysis.clarkeGradSubdiff` for locally Lipschitz functionals on real Hilbert spaces. -/
theorem mem_clarkeSubdiff_iff_toDual_symm_mem_clarkeGradSubdiff {j : X → ℝ}
    (hj : LocallyLipschitz j) {x : X} {ζ : StrongDual ℝ X} :
    ζ ∈ TauCeti.clarkeSubdiff j x ↔
      (InnerProductSpace.toDual ℝ X).symm ζ ∈ VariationalAnalysis.clarkeGradSubdiff j x := by
  have htoDual : ∀ g : X, InnerProductSpace.toDual ℝ X g = innerSL ℝ g := fun _ ↦ by ext; rfl
  rw [clarkeSubdiff_eq_variationalClarkeSubdiff hj x, VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    ← htoDual, LinearIsometryEquiv.apply_symm_apply]
/-- Adjoint Riesz-duality correspondence: `ξ ∈ VariationalAnalysis.clarkeGradSubdiff j x` iff
`InnerProductSpace.toDual ℝ X ξ ∈ TauCeti.clarkeSubdiff j x`. -/
theorem mem_clarkeGradSubdiff_iff_toDual_mem_clarkeSubdiff {j : X → ℝ}
    (hj : LocallyLipschitz j) {x ξ : X} :
    ξ ∈ VariationalAnalysis.clarkeGradSubdiff j x ↔
      InnerProductSpace.toDual ℝ X ξ ∈ TauCeti.clarkeSubdiff j x := by
  rw [mem_clarkeSubdiff_iff_toDual_symm_mem_clarkeGradSubdiff hj,
    LinearIsometryEquiv.symm_apply_apply]
/-- On a real Hilbert space, `IsRelaxedMonotoneSubdiff m j` for locally Lipschitz `j` is equivalent
to `-m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ` on `VariationalAnalysis.clarkeGradSubdiff j`. -/
theorem isRelaxedMonotoneSubdiff_iff_clarkeGradSubdiff {m : ℝ} {j : X → ℝ}
    (hj : LocallyLipschitz j) :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X, ∀ ξ₁ ∈ VariationalAnalysis.clarkeGradSubdiff j x₁,
        ∀ ξ₂ ∈ VariationalAnalysis.clarkeGradSubdiff j x₂,
          -m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ := by
  rw [isRelaxedMonotoneSubdiff_iff]
  refine ⟨fun h x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_, fun h x₁ x₂ ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  · simpa [sub_apply, inner_sub_left] using h x₁ x₂ _
      ((mem_clarkeGradSubdiff_iff_toDual_mem_clarkeSubdiff hj).1 hξ₁) _
      ((mem_clarkeGradSubdiff_iff_toDual_mem_clarkeSubdiff hj).1 hξ₂)
  · have hineq := h x₁ x₂ _ ((mem_clarkeSubdiff_iff_toDual_symm_mem_clarkeGradSubdiff hj).1 hζ₁) _
      ((mem_clarkeSubdiff_iff_toDual_symm_mem_clarkeGradSubdiff hj).1 hζ₂)
    rwa [inner_sub_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply, ← sub_apply] at hineq
/-- Hilbert-space specialization of `isRelaxedMonotoneSubdiff_iff_monotone_shift_duality` with the
Riesz map `J = (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap`. -/
theorem isRelaxedMonotoneSubdiff_iff_monotone_shift_toDual {m : ℝ} {j : X → ℝ} :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X,
        ∀ η₁ ∈ (fun ζ ↦ ζ +
          m • (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap x₁) ''
            TauCeti.clarkeSubdiff j x₁,
        ∀ η₂ ∈ (fun ζ ↦ ζ +
          m • (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap x₂) ''
            TauCeti.clarkeSubdiff j x₂,
          0 ≤ (η₁ - η₂) (x₁ - x₂) :=
  isRelaxedMonotoneSubdiff_iff_monotone_shift_duality fun x ↦ real_inner_self_eq_norm_sq x
/-- Potential-form shifted monotonicity on a real Hilbert space: for locally Lipschitz `j : X → ℝ`,
`IsRelaxedMonotoneSubdiff m j` holds iff `VariationalAnalysis.clarkeGradSubdiff
(fun x ↦ j x + (m / 2) * ‖x‖ ^ 2)` is monotone. -/
theorem isRelaxedMonotoneSubdiff_iff_monotone_clarkeGradSubdiff_add_sq {m : ℝ} {j : X → ℝ}
    (hj : LocallyLipschitz j) :
    IsRelaxedMonotoneSubdiff m j ↔
      ∀ x₁ x₂ : X,
        ∀ η₁ ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ j x + (m / 2) * ‖x‖ ^ 2) x₁,
        ∀ η₂ ∈ VariationalAnalysis.clarkeGradSubdiff (fun x ↦ j x + (m / 2) * ‖x‖ ^ 2) x₂,
          0 ≤ ⟪η₁ - η₂, x₁ - x₂⟫_ℝ := by
  have hshift : ∀ x : X,
      VariationalAnalysis.clarkeGradSubdiff (fun z ↦ j z + (m / 2) * ‖z‖ ^ 2) x =
        VariationalAnalysis.clarkeGradSubdiff j x + {m • x} := fun x ↦ by
    refine VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt ?_
    convert (hasStrictFDerivAt_norm_sq x).const_mul (m / 2) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  rw [isRelaxedMonotoneSubdiff_iff_clarkeGradSubdiff hj]
  have hident : ∀ (x₁ x₂ ξ₁ ξ₂ : X),
      ⟪(ξ₁ + m • x₁) - (ξ₂ + m • x₂), x₁ - x₂⟫_ℝ =
        ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ + m * ‖x₁ - x₂‖ ^ 2 := fun x₁ x₂ ξ₁ ξ₂ ↦ by
    rw [show (ξ₁ + m • x₁) - (ξ₂ + m • x₂) = (ξ₁ - ξ₂) + m • (x₁ - x₂) by rw [smul_sub]; abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨fun h x₁ x₂ η₁ hη₁ η₂ hη₂ ↦ ?_, fun h x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  · rw [hshift x₁] at hη₁; rw [hshift x₂] at hη₂
    obtain ⟨ξ₁, hξ₁, _, rfl, rfl⟩ := Set.mem_add.1 hη₁
    obtain ⟨ξ₂, hξ₂, _, rfl, rfl⟩ := Set.mem_add.1 hη₂
    rw [hident]; linarith [h x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂]
  · have h0 := h x₁ x₂ (ξ₁ + m • x₁) (by rw [hshift x₁]; exact Set.add_mem_add hξ₁ rfl)
      (ξ₂ + m • x₂) (by rw [hshift x₂]; exact Set.add_mem_add hξ₂ rfl)
    rw [hident] at h0; linarith
end Hilbert

/-! ### Literal piecewise formula `remark11LiteralJ` (disproof at `r = 1`) -/

section LiteralFormula

/-- The literal piecewise function printed in Remark 11 (`arXiv:2309.04609v1`, lines 1313–1318),
setting `j(r) = 0` for `r < 0`, `r ^ 2 / 2` for `r ∈ [0, 1)`, and `1` for `r ≥ 1`. -/
def remark11LiteralJ (r : ℝ) : ℝ := if r < 0 then 0 else if r < 1 then r ^ 2 / 2 else 1
theorem remark11LiteralJ_def (r : ℝ) :
    remark11LiteralJ r = if r < 0 then 0 else if r < 1 then r ^ 2 / 2 else 1 := rfl
@[simp] theorem remark11LiteralJ_of_neg {r : ℝ} (hr : r < 0) : remark11LiteralJ r = 0 := by
  simp [remark11LiteralJ_def, hr]
@[simp] theorem remark11LiteralJ_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    remark11LiteralJ r = r ^ 2 / 2 := by
  rcases hr with ⟨hr0, hr1⟩; rw [remark11LiteralJ_def]; split_ifs <;> linarith
@[simp] theorem remark11LiteralJ_of_one_le {r : ℝ} (hr : 1 ≤ r) : remark11LiteralJ r = 1 := by
  rw [remark11LiteralJ_def]; split_ifs <;> linarith
theorem remark11LiteralJ_zero : remark11LiteralJ 0 = 0 := by simp
theorem remark11LiteralJ_one : remark11LiteralJ 1 = 1 := by simp
/-- `remark11LiteralJ` is globally monotone on `ℝ`. -/
theorem monotone_remark11LiteralJ : Monotone remark11LiteralJ := by
  intro a b hab; rw [remark11LiteralJ_def, remark11LiteralJ_def]
  split_ifs with ha₁ ha₂ hb₁ hb₂ hb₂ <;> try linarith
  · positivity
  · exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hab) (by positivity)
  · nlinarith [not_lt.1 ha₁]
/-- Left-hand limit `lim_{r → 1⁻} remark11LiteralJ r = 1 / 2`. -/
theorem tendsto_remark11LiteralJ_nhdsLT_one :
    Filter.Tendsto remark11LiteralJ (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) := by
    simpa using ((continuous_pow 2).div_const 2).tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds
  exact hlim.congr' <| Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
    (remark11LiteralJ_of_mem_Ico ⟨hr.1.le, hr.2⟩).symm
/-- `remark11LiteralJ` has a jump discontinuity from `1 / 2` to `1` at `r = 1`. -/
theorem not_continuousAt_remark11LiteralJ_one : ¬ ContinuousAt remark11LiteralJ 1 := by
  intro hcont
  have h1 : Tendsto remark11LiteralJ (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa [remark11LiteralJ_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique tendsto_remark11LiteralJ_nhdsLT_one h1; norm_num at heq
/-- `remark11LiteralJ` is not locally Lipschitz at `r = 1`. -/
theorem not_isLocallyLipschitzAt_remark11LiteralJ_one :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt remark11LiteralJ 1 :=
  fun hlip ↦ not_continuousAt_remark11LiteralJ_one hlip.continuousAt
/-- `remark11LiteralJ` is not locally Lipschitz on `ℝ`. -/
theorem not_locallyLipschitz_remark11LiteralJ : ¬ LocallyLipschitz remark11LiteralJ :=
  fun hlip ↦ not_continuousAt_remark11LiteralJ_one hlip.continuous.continuousAt
private lemma limsup_comp_le_of_tendsto_ereal {α β : Type*} {l : Filter α} {l' : Filter β}
    {γ : α → β} (hγ : Tendsto γ l l') (g : β → EReal) :
    Filter.limsup (fun t ↦ g (γ t)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hγ.eventually ha
private lemma tendsto_ray_one_nhdsGT (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 + a * t, t)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  refine Tendsto.prodMk ?_ tendsto_id
  have h0 : Tendsto (fun t : ℝ ↦ 1 + a * t) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ 1 + a * t).tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds
/-- At `r = 1` in direction `1`, `VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 1 = ⊤`. -/
theorem clarkeDirDeriv_remark11LiteralJ_one_one :
    VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 1 = ⊤ := by
  suffices hforall : ∀ M : ℝ,
      (M : EReal) ≤ VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 1 by
    generalize VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 1 = z at hforall
    induction z with
    | bot => exact False.elim (EReal.coe_ne_bot 0 (le_bot_iff.1 (hforall 0)))
    | coe r => linarith [EReal.coe_le_coe_iff.1 (hforall (r + 1))]
    | top => rfl
  intro M; let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine (ereal_le_limsup_of_eventually ?_).trans
    (limsup_comp_le_of_tendsto_ereal (tendsto_ray_one_nhdsGT (-1 / 2)) _)
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos zero_lt_one (by positivity :
    0 < 2 * M')))] with t ⟨ht₀, ht₁⟩
  have ht_lt_one : t < 1 := ht₁.trans_le (min_le_left _ _)
  have hmul : t * (2 * M') < 1 := (lt_div_iff₀ (by positivity)).1 (ht₁.trans_le (min_le_right _ _))
  rw [EReal.coe_le_coe_iff, remark11LiteralJ_of_one_le (by rw [smul_eq_mul, mul_one]; linarith),
    remark11LiteralJ_of_mem_Ico ⟨by linarith, by linarith⟩, le_div_iff₀ ht₀]
  nlinarith [le_max_left M 1, show (1 + -1 / 2 * t) ^ 2 ≤ 1 by nlinarith]
/-- At `r = 1` in direction `-1`, `VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 (-1) = 0`.
-/
theorem clarkeDirDeriv_remark11LiteralJ_one_neg_one :
    VariationalAnalysis.clarkeDirDeriv remark11LiteralJ 1 (-1) = 0 := by
  refine le_antisymm (clarkeDirDeriv_neg_one_nonpos_of_monotone monotone_remark11LiteralJ 1) ?_
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine (ereal_le_limsup_of_eventually ?_).trans
    (limsup_comp_le_of_tendsto_ereal (tendsto_ray_one_nhdsGT 2) _)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
  rw [remark11LiteralJ_of_one_le (by rw [smul_eq_mul]; linarith),
    remark11LiteralJ_of_one_le (by linarith), sub_self, zero_div]
  exact le_rfl
/-- Exact Clarke generalized gradient `∂(remark11LiteralJ)(1) = [0, ∞)`. -/
theorem clarkeGradSubdiff_remark11LiteralJ_one :
    VariationalAnalysis.clarkeGradSubdiff remark11LiteralJ 1 = Set.Ici (0 : ℝ) := by
  ext ξ; rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, Set.mem_Ici]
  refine ⟨fun h ↦ ?_, fun hξ v ↦ ?_⟩
  · have hm1 := h (-1); rw [clarkeDirDeriv_remark11LiteralJ_one_neg_one] at hm1
    have hreal : ⟪ξ, (-1 : ℝ)⟫_ℝ ≤ 0 := EReal.coe_le_coe_iff.1 hm1
    simp only [RCLike.inner_apply, conj_trivial] at hreal; linarith
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hv_eq : v = (-v) • (-1 : ℝ) := by simp
      rw [hv_eq, VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos _ _ _ (neg_pos.2 hv),
        clarkeDirDeriv_remark11LiteralJ_one_neg_one, mul_zero, ← hv_eq,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      simp only [RCLike.inner_apply, conj_trivial]; nlinarith
    · simp
    · have hv_eq : v = v • (1 : ℝ) := by simp
      rw [hv_eq, VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos _ _ _ hv,
        clarkeDirDeriv_remark11LiteralJ_one_one, EReal.mul_top_of_pos (EReal.coe_pos.2 hv)]
      exact le_top
/-- At `r = 1`, `clarkeGradSubdiff remark11LiteralJ 1` does not equal `[0, 1]`. -/
theorem clarkeGradSubdiff_remark11LiteralJ_one_ne_Icc :
    VariationalAnalysis.clarkeGradSubdiff remark11LiteralJ 1 ≠ Set.Icc 0 1 := by
  rw [clarkeGradSubdiff_remark11LiteralJ_one]; intro heq
  have hmem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := heq ▸ (by norm_num : (0 : ℝ) ≤ 2); norm_num at hmem
/-- At `r = 1`, `clarkeGradSubdiff remark11LiteralJ 1` is unbounded in `ℝ`. -/
theorem not_isBounded_clarkeGradSubdiff_remark11LiteralJ_one :
    ¬ Bornology.IsBounded (VariationalAnalysis.clarkeGradSubdiff remark11LiteralJ 1) := by
  rw [clarkeGradSubdiff_remark11LiteralJ_one, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  rintro ⟨R, hR⟩
  have hmem := hR (by positivity : (0 : ℝ) ≤ max R 0 + 1)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]
end LiteralFormula

/-! ### Repaired `1`-Lipschitz potential `remark11J` -/

section RepairedPotential

/-- The repaired continuous, `1`-Lipschitz, nonconvex potential of Remark 11, defined by `0` for
`r < 0`, `r ^ 2 / 2` for `r ∈ [0, 1)`, and `1 / 2` for `r ≥ 1`. -/
def remark11J (r : ℝ) : ℝ := if r < 0 then 0 else if r < 1 then r ^ 2 / 2 else 1 / 2
theorem remark11J_def (r : ℝ) :
    remark11J r = if r < 0 then 0 else if r < 1 then r ^ 2 / 2 else 1 / 2 := rfl
@[simp] theorem remark11J_of_neg {r : ℝ} (hr : r < 0) : remark11J r = 0 := by
  simp [remark11J_def, hr]
@[simp] theorem remark11J_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico 0 1) : remark11J r = r ^ 2 / 2 := by
  rcases hr with ⟨hr0, hr1⟩; rw [remark11J_def]; split_ifs <;> linarith
@[simp] theorem remark11J_of_one_le {r : ℝ} (hr : 1 ≤ r) : remark11J r = 1 / 2 := by
  rw [remark11J_def]; split_ifs <;> linarith
theorem remark11J_zero : remark11J 0 = 0 := by simp
theorem remark11J_one : remark11J 1 = 1 / 2 := by simp

private lemma remark11J_eq_clamp_sq (r : ℝ) : remark11J r = (min (max r 0) 1) ^ 2 / 2 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [remark11J_of_neg hr, max_eq_right hr.le, min_eq_left zero_le_one]; norm_num
  · rw [remark11J_zero]; norm_num
  · rcases lt_or_ge r 1 with hr1 | hr1
    · rw [remark11J_of_mem_Ico ⟨hr.le, hr1⟩, max_eq_left hr.le, min_eq_left hr1.le]
    · rw [remark11J_of_one_le hr1, max_eq_left hr.le, min_eq_right hr1]; norm_num

private lemma abs_clamp_sub_le (x y : ℝ) :
    |min (max x 0) 1 - min (max y 0) 1| ≤ |x - y| := by
  have h1 : |max x 0 - max y 0| ≤ |x - y| := by
    simpa [Real.dist_eq] using ((LipschitzWith.id.max (LipschitzWith.const 0)).dist_le_mul x y)
  have h2 : |min (max x 0) 1 - min (max y 0) 1| ≤ |max x 0 - max y 0| := by
    simpa [Real.dist_eq] using ((LipschitzWith.id.min (LipschitzWith.const 1)).dist_le_mul
      (max x 0) (max y 0))
  exact h2.trans h1

/-- `remark11J` is monotone on `ℝ`. -/
theorem monotone_remark11J : Monotone remark11J := fun x y hxy ↦ by
  rw [remark11J_eq_clamp_sq, remark11J_eq_clamp_sq]
  have hc : min (max x 0) 1 ≤ min (max y 0) 1 := min_le_min_right 1 (max_le_max_right 0 hxy)
  have h0 : 0 ≤ min (max x 0) 1 := le_min (le_max_right x 0) zero_le_one
  exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hc) (by positivity)
/-- `remark11J` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_remark11J : LipschitzWith 1 remark11J :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, remark11J_eq_clamp_sq,
      remark11J_eq_clamp_sq]
    set cx : ℝ := min (max x 0) 1; set cy : ℝ := min (max y 0) 1
    have hcx0 : 0 ≤ cx := le_min (le_max_right x 0) zero_le_one
    have hcy0 : 0 ≤ cy := le_min (le_max_right y 0) zero_le_one
    have hcx1 : cx ≤ 1 := min_le_right _ _; have hcy1 : cy ≤ 1 := min_le_right _ _
    rw [show cx ^ 2 / 2 - cy ^ 2 / 2 = ((cx + cy) / 2) * (cx - cy) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact ((mul_le_mul_of_nonneg_right (by linarith : (cx + cy) / 2 ≤ 1)
      (abs_nonneg _)).trans_eq (one_mul _)).trans (abs_clamp_sub_le x y)
/-- `remark11J` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_remark11J : LocallyLipschitz remark11J :=
  lipschitzWith_one_remark11J.locallyLipschitz
/-- `remark11J` is not convex on `ℝ` (witnessed at `0`, `2` with midpoint `1`). -/
theorem not_convexOn_univ_remark11J : ¬ ConvexOn ℝ Set.univ remark11J := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 by norm_num, remark11J_one, remark11J_zero,
    remark11J_of_one_le (by norm_num : (1 : ℝ) ≤ 2)] at hmid; norm_num at hmid
/-- Strict differentiability of `remark11J` at `0` with derivative `0`. -/
theorem hasStrictDerivAt_remark11J_zero : HasStrictDerivAt remark11J 0 0 := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, ContinuousLinearMap.toSpanSingleton_zero,
    hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) (lt_min zero_lt_one hc)] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, lt_min_iff,
    max_lt_iff, max_lt_iff] at hp
  rcases hp with ⟨⟨hx1, hy1⟩, ⟨hxc, hyc⟩⟩
  have hclamp_x : min (max p.1 0) 1 = max p.1 0 :=
    min_eq_left (max_le ((le_abs_self p.1).trans hx1.le) zero_le_one)
  have hclamp_y : min (max p.2 0) 1 = max p.2 0 :=
    min_eq_left (max_le ((le_abs_self p.2).trans hy1.le) zero_le_one)
  have hmx_le : max p.1 0 ≤ |p.1| := max_le (le_abs_self p.1) (abs_nonneg p.1)
  have hmy_le : max p.2 0 ≤ |p.2| := max_le (le_abs_self p.2) (abs_nonneg p.2)
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  rw [remark11J_eq_clamp_sq p.1, remark11J_eq_clamp_sq p.2, hclamp_x, hclamp_y,
    show (max p.1 0) ^ 2 / 2 - (max p.2 0) ^ 2 / 2 =
      ((max p.1 0 + max p.2 0) / 2) * (max p.1 0 - max p.2 0) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  have hdiff : |max p.1 0 - max p.2 0| ≤ |p.1 - p.2| := by
    simpa [Real.dist_eq] using ((LipschitzWith.id.max (LipschitzWith.const 0)).dist_le_mul p.1 p.2)
  exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hdiff hc.le)

private lemma hasStrictDerivAt_to_innerSL {f : ℝ → ℝ} {d r : ℝ} (h : HasStrictDerivAt f d r) :
    HasStrictFDerivAt f (innerSL ℝ d) r := by
  convert h.hasStrictFDerivAt using 1; ext; simp [mul_comm]

/-- For `r < 0`, `VariationalAnalysis.clarkeGradSubdiff remark11J r = {0}`. -/
theorem clarkeGradSubdiff_remark11J_of_neg {r : ℝ} (hr : r < 0) :
    VariationalAnalysis.clarkeGradSubdiff remark11J r = {0} :=
  ((hasStrictDerivAt_to_innerSL (hasStrictDerivAt_const r (0 : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.mono (Iio_mem_nhds hr) fun _ hx ↦
      (remark11J_of_neg hx).symm)).clarkeGradSubdiff_eq_singleton
/-- For `r ∈ [0, 1)`, `VariationalAnalysis.clarkeGradSubdiff remark11J r = {r}`. -/
theorem clarkeGradSubdiff_remark11J_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    VariationalAnalysis.clarkeGradSubdiff remark11J r = {r} := by
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · exact (hasStrictDerivAt_to_innerSL
      hasStrictDerivAt_remark11J_zero).clarkeGradSubdiff_eq_singleton
  · have hpow : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (innerSL ℝ r) r := by
      convert ((hasStrictDerivAt_pow 2 r).hasStrictFDerivAt).const_mul (1 / 2 : ℝ) using 1
      · ext x; ring
      · ext; simp [mul_comm]
    exact (hpow.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hr_pos hr.2) fun _ hx ↦
      (remark11J_of_mem_Ico ⟨hx.1.le, hx.2⟩).symm)).clarkeGradSubdiff_eq_singleton
/-- For `1 < r`, `VariationalAnalysis.clarkeGradSubdiff remark11J r = {0}`. -/
theorem clarkeGradSubdiff_remark11J_of_one_lt {r : ℝ} (hr : 1 < r) :
    VariationalAnalysis.clarkeGradSubdiff remark11J r = {0} :=
  ((hasStrictDerivAt_to_innerSL (hasStrictDerivAt_const r (1 / 2 : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hr) fun _ (hx : 1 < _) ↦
      (remark11J_of_one_le hx.le).symm)).clarkeGradSubdiff_eq_singleton

private lemma isLocallyLipschitzWithAt_one_remark11J (r : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzWithAt 1 remark11J r := by
  simpa using (VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith
    (K := (1 : ℝ≥0)) (f := remark11J) (x := r)).2
    ⟨Set.univ, univ_mem, lipschitzWith_one_remark11J.lipschitzOnWith⟩

/-- At `r = 1`, `VariationalAnalysis.clarkeGradSubdiff remark11J 1 = Set.Icc 0 1`. -/
theorem clarkeGradSubdiff_remark11J_one :
    VariationalAnalysis.clarkeGradSubdiff remark11J 1 = Set.Icc 0 1 := by
  have hlip1 := isLocallyLipschitzWithAt_one_remark11J 1
  refine Subset.antisymm (fun ξ hξ ↦ ⟨?_, ?_⟩) ?_
  · have hreal : ⟪ξ, (-1 : ℝ)⟫_ℝ ≤ 0 := EReal.coe_le_coe_iff.1
      ((VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hξ (-1)).trans
        (clarkeDirDeriv_neg_one_nonpos_of_monotone monotone_remark11J 1))
    simp only [RCLike.inner_apply, conj_trivial] at hreal; linarith
  · exact (le_abs_self ξ).trans <| by
      simpa [Real.norm_eq_abs] using hlip1.norm_le_of_mem_clarkeGradSubdiff hξ
  · have h0_mem : (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff remark11J 1 :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto (l := 𝓝[>] (1 : ℝ))
        hlip1.isLocallyLipschitzAt nhdsWithin_le_nhds tendsto_const_nhds
        (Filter.Eventually.mono (self_mem_nhdsWithin (s := Ioi (1 : ℝ))) fun r hr ↦ by
          rw [clarkeGradSubdiff_remark11J_of_one_lt hr]; rfl)
    have h1_mem : (1 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff remark11J 1 :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto (l := 𝓝[<] (1 : ℝ))
        hlip1.isLocallyLipschitzAt nhdsWithin_le_nhds nhdsWithin_le_nhds
        (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ by
          rw [clarkeGradSubdiff_remark11J_of_mem_Ico ⟨hr.1.le, hr.2⟩]; rfl)
    rw [← segment_eq_Icc (𝕜 := ℝ) (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (VariationalAnalysis.convex_clarkeGradSubdiff remark11J 1).segment_subset h0_mem h1_mem
/-- Complete piecewise formula for `VariationalAnalysis.clarkeGradSubdiff remark11J r` across all
`r : ℝ`, matching Remark 11 (`main.tex`, lines 1323–1331). -/
theorem clarkeGradSubdiff_remark11J (r : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff remark11J r =
      if r < 0 then {0} else if r < 1 then {r} else if r = 1 then Set.Icc 0 1 else {0} := by
  split_ifs with h1 h2 h3
  · exact clarkeGradSubdiff_remark11J_of_neg h1
  · exact clarkeGradSubdiff_remark11J_of_mem_Ico ⟨not_lt.1 h1, h2⟩
  · subst h3; exact clarkeGradSubdiff_remark11J_one
  · exact clarkeGradSubdiff_remark11J_of_one_lt (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h3))
/-- Uniform dual-norm subgradient bound `H(j)` with `α = 1` and `β = 0`: every
`ζ ∈ TauCeti.clarkeSubdiff remark11J r` satisfies `‖ζ‖ ≤ 1`. -/
theorem norm_le_one_of_mem_clarkeSubdiff_remark11J (r : ℝ)
    {ζ : ℝ →L[ℝ] ℝ} (hζ : ζ ∈ TauCeti.clarkeSubdiff remark11J r) : ‖ζ‖ ≤ 1 := by
  simpa using TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith univ_mem
    lipschitzWith_one_remark11J.lipschitzOnWith hζ
/-- Uniform scalar subgradient bound `H(j)` with `α = 1` and `β = 0`: every
`ξ ∈ VariationalAnalysis.clarkeGradSubdiff remark11J r` satisfies `|ξ| ≤ 1`. -/
theorem abs_le_one_of_mem_clarkeGradSubdiff_remark11J (r : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ VariationalAnalysis.clarkeGradSubdiff remark11J r) : |ξ| ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    (isLocallyLipschitzWithAt_one_remark11J r).norm_le_of_mem_clarkeGradSubdiff hξ
/-- Failure of relaxed monotonicity for `remark11J` at every real constant `m : ℝ`, proved via the
sequences `r_n = 1 - 1 / n` and `s_n = 1 + 1 / n` of Remark 11. -/
theorem not_isRelaxedMonotoneSubdiff_remark11J (m : ℝ) :
    ¬ IsRelaxedMonotoneSubdiff m remark11J := by
  intro hm
  have hgrad := (isRelaxedMonotoneSubdiff_iff_clarkeGradSubdiff locallyLipschitz_remark11J).1 hm
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * max m 0 + 2)
  have hn_gt2 : 2 < (n : ℝ) := by linarith [le_max_right m 0]
  have hn_pos : 0 < (n : ℝ) := by linarith
  let rn : ℝ := 1 - 1 / (n : ℝ); let sn : ℝ := 1 + 1 / (n : ℝ)
  have hinv_pos : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have hinv_lt1 : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).2 (by linarith)
  have hrn_mem : rn ∈ VariationalAnalysis.clarkeGradSubdiff remark11J rn := by
    rw [clarkeGradSubdiff_remark11J_of_mem_Ico ⟨by dsimp [rn]; linarith, by dsimp [rn]; linarith⟩]
    rfl
  have hsn_mem : (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff remark11J sn := by
    rw [clarkeGradSubdiff_remark11J_of_one_lt (by dsimp [sn]; linarith)]; rfl
  have hineq := hgrad rn sn rn hrn_mem 0 hsn_mem
  rw [sub_zero, show rn - sn = -(2 / (n : ℝ)) by dsimp [rn, sn]; ring, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos zero_lt_two hn_pos)] at hineq
  simp only [RCLike.inner_apply, conj_trivial] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg (n : ℝ))
  rw [show (n : ℝ) ^ 2 * (-m * (2 / (n : ℝ)) ^ 2) = -4 * m by field_simp; ring,
    show (n : ℝ) ^ 2 * (-(2 / (n : ℝ)) * rn) = -2 * ((n : ℝ) - 1) by dsimp [rn]; field_simp] at hmul
  linarith [le_max_left m 0]
/-- Explicit negation of equation `(6)` for `remark11J`: there is no `m ≥ 0`
satisfying `IsRelaxedMonotoneSubdiff m remark11J`. -/
theorem not_exists_nonneg_isRelaxedMonotoneSubdiff_remark11J :
    ¬ ∃ m ≥ (0 : ℝ), IsRelaxedMonotoneSubdiff m remark11J := fun ⟨m, _, hm⟩ ↦
  not_isRelaxedMonotoneSubdiff_remark11J m hm
end RepairedPotential

end Papers.arxiv_2309_04609
