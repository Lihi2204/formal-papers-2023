module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07552.Defs
public import Papers.arxiv_2302_07552.PeriodicBSpline
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.Basic
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.PeriodicLp
public import PaperLib.Analysis.InnerProductSpace.LowdinOrthogonalization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Splinets, Three-Step Dyadic Orthogonalization, and Orthogonal Projection

Formalization of Sections 3.2–3.3 (lines 174–197) and `project()` (Section 6, lines 370–383) of
Hiba Nassar and Krzysztof Podgórski, *Splinets 1.5.0 -- Periodic Splinets*
(`arXiv:2302.07552v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 3.2 three-step periodic dyadic splinet**: `BSpline.dyadicOrthogonalize` and
   `BSpline.dyadicRegularBSplineTreeLp` (Step 1, regular `finrank = n + 1 - k`); Step 2
   `BSpline.projExtra` orthogonality, linear independence, and `2N - 1` boundary localization;
   Step 3 `InnerProductSpace.lowdinSymm ℝ` (`periodicDyadicSplinet_extra_eq_lowdinSymm`) giving
   `BSpline.periodicDyadicSplinet` / `BSpline.periodicDyadicSplinetLp` with boundary preservation
   (`periodicBoundary_preserved_dyadicSplinet`), plus a `(Fin m ⊕ Fin k)` helper parameterized by
   an orthonormal regular basis `ψReg`.
2. **Section 3.3 representations**: Extended-knot expansion `periodicSpline_eq_sum_extendedBSpline`,
   arbitrary-order (`k ≤ n`) basis `periodicSplineLpSubspaceBasis` and coordinate equivalence
   `periodicSplineLpSubspaceEquivFin` to `Fin (n + 1) → ℝ`, global `C^{k-1}` periodic
   representation `exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp`, and
   `LinearIsometryEquiv` isometries of `periodicSplineLpSubspace hξ k` to
   `EuclideanSpace ℝ (BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k)` and
   `EuclideanSpace ℝ (Fin (n + 1))`.
3. **Sections 3.3 & 6 `project()`**: `splinetCoeffs`, `splinetProject`, `splinetProjectResult`,
   `Submodule.starProjection`, Parseval, best `L²`-approximation, and a concrete `L²([0, 1])`
   witness for `k = 3, N = 2, n = 11`.

## Formalization notes

* Section 3.2 (line 183) counts `2N` boundary `k`-tuplets; sharing the root yields `2N - 1`
  distinct nodes (`BSpline.card_filter_boundaryNodes`). Order-`k` splines have `C^{k-1}` global
  smoothness (`ContDiff ℝ (k - 1 : ℕ)`) and matching endpoint `iteratedDeriv r` (line 186).
-/

public section

namespace Papers.arxiv_2302_07552

open scoped RealInnerProductSpace

/-! ### 1. Three-Step Periodic Dyadic Splinet (Section 3.2) -/

section DyadicThreeStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 2 orthogonality against every node of `BSpline.dyadicOrthogonalize t`. -/
theorem inner_projExtra_dyadicOrthogonalize_eq_zero {k N : ℕ}
    {t : BSpline.DyadicSplinetTree (Fin k → H) N}
    (hli : LinearIndependent ℝ t.flatten) (hortho : t.IsTreeOrtho)
    (bExt : Fin k → H) (j : Fin k) (p : BSpline.DyadicNodeIdx N) (i : Fin k) :
    ⟪BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt j,
      (BSpline.dyadicOrthogonalize t).nodeAt p i⟫ = 0 := by
  have hon := orthonormal_iff_ite.mp (BSpline.orthonormal_dyadicOrthogonalize hli hortho)
  rw [BSpline.projExtra_apply, inner_sub_left, sum_inner]
  have hsum : (∑ q : BSpline.DyadicNodeIdx N, ⟪∑ r : Fin k, ⟪bExt j,
      (BSpline.dyadicOrthogonalize t).nodeAt q r⟫ •
        (BSpline.dyadicOrthogonalize t).nodeAt q r,
      (BSpline.dyadicOrthogonalize t).nodeAt p i⟫) =
      ⟪bExt j, (BSpline.dyadicOrthogonalize t).nodeAt p i⟫ := by
    rw [Finset.sum_eq_single p]
    · rw [sum_inner, Finset.sum_eq_single i]
      · have h1 := hon (p, i) (p, i)
        simp only [↓reduceIte] at h1
        change ⟪(BSpline.dyadicOrthogonalize t).nodeAt p i,
          (BSpline.dyadicOrthogonalize t).nodeAt p i⟫ = 1 at h1
        rw [inner_smul_left, RCLike.conj_to_real, h1, mul_one]
      · intro r _ hri
        have h0 := hon (p, r) (p, i)
        simp only [Prod.mk.injEq, hri, and_false, ↓reduceIte] at h0
        change ⟪(BSpline.dyadicOrthogonalize t).nodeAt p r,
          (BSpline.dyadicOrthogonalize t).nodeAt p i⟫ = 0 at h0
        rw [inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · intro q _ hqp
      rw [sum_inner]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h0 := hon (q, r) (p, i)
      simp only [Prod.mk.injEq, hqp, false_and, ↓reduceIte] at h0
      change ⟪(BSpline.dyadicOrthogonalize t).nodeAt q r,
        (BSpline.dyadicOrthogonalize t).nodeAt p i⟫ = 0 at h0
      rw [inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  rw [hsum, sub_self]

/-- Step 2 subspace orthogonality: `BSpline.projExtra` lies in `(span t.flatten)ᗮ`. -/
theorem projExtra_mem_orthogonal_span {k N : ℕ}
    {t : BSpline.DyadicSplinetTree (Fin k → H) N}
    (hli : LinearIndependent ℝ t.flatten) (hortho : t.IsTreeOrtho)
    (bExt : Fin k → H) (j : Fin k) :
    BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt j ∈
      (Submodule.span ℝ (Set.range t.flatten))ᗮ := by
  rw [← BSpline.span_dyadicOrthogonalize hli hortho, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction (fun _ ⟨idx, hidx⟩ ↦ by
      rw [← hidx, real_inner_comm]
      exact inner_projExtra_dyadicOrthogonalize_eq_zero hli hortho bExt j idx.1 idx.2)
    (inner_zero_left _) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hu

/-- Step 2 linear independence of `BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt`. -/
theorem linearIndependent_projExtra_dyadicOrthogonalize {k N : ℕ}
    {t : BSpline.DyadicSplinetTree (Fin k → H) N} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim t.flatten bExt)) (hortho : t.IsTreeOrtho) :
    LinearIndependent ℝ (BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt) := by
  have hspan := BSpline.span_dyadicOrthogonalize (hli.comp Sum.inl Sum.inl_injective) hortho
  rw [Fintype.linearIndependent_iff]; intro g hg j
  let t' := BSpline.dyadicOrthogonalize t
  let w : H := ∑ r : Fin k, g r •
    (∑ p : BSpline.DyadicNodeIdx N, ∑ i : Fin k, ⟪bExt r, t'.nodeAt p i⟫ • t'.nodeAt p i)
  have hw_mem : w ∈ Submodule.span ℝ (Set.range t.flatten) := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun p _ ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (t'.nodeAt_mem_span p i)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  have hsum_eq : (∑ r : Fin k, g r • bExt r) - w = 0 := by
    simpa [BSpline.projExtra_apply, t', w, smul_sub, Finset.sum_sub_distrib] using hg
  have hzero : ∑ idx : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k,
      Sum.elim (fun a ↦ -α a) g idx • Sum.elim t.flatten bExt idx = 0 := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib, hα]
    simpa [sub_eq_add_neg, add_comm] using hsum_eq
  simpa using Fintype.linearIndependent_iff.mp hli _ hzero (Sum.inr j)

/-- Localization of Step 2 to the `2 * N - 1` distinct boundary nodes. -/
theorem projExtra_dyadicOrthogonalize_localized {k N : ℕ}
    (t : BSpline.DyadicSplinetTree (Fin k → H) N) (bExt : Fin k → H)
    (hint : ∀ p : BSpline.DyadicNodeIdx N, ¬ p.isLeftmost → ¬ p.isRightmost →
      ∀ i j, ⟪bExt j, t.nodeAt p i⟫ = 0) :
    BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt =
      BSpline.projExtraLocalized (BSpline.dyadicOrthogonalize t) bExt ∧
      (Finset.univ.filter (fun p : BSpline.DyadicNodeIdx N ↦
        p.isLeftmost ∨ p.isRightmost)).card = 2 * N - 1 :=
  ⟨BSpline.projExtra_eq_localized t bExt hint, BSpline.card_filter_boundaryNodes N⟩

/-- Step 3 symmetric Gram–Schmidt (Löwdin) characterization of `BSpline.periodicDyadicSplinet`. -/
theorem periodicDyadicSplinet_extra_eq_lowdinSymm {k N : ℕ}
    (t : BSpline.DyadicSplinetTree (Fin k → H) N) (bExt : Fin k → H) (j : Fin k) :
    BSpline.periodicDyadicSplinet t bExt (Sum.inr j) =
      InnerProductSpace.lowdinSymm ℝ
        (BSpline.projExtra (BSpline.dyadicOrthogonalize t) bExt) j :=
  BSpline.periodicDyadicSplinet_apply_inr t bExt j

/-- Step 3 boundary-condition preservation: any linear functional `Δ : H →ₗ[ℝ] W` vanishing on
`t.nodeAt p i` and `bExt j` vanishes on
`Submodule.span ℝ (Set.range (BSpline.periodicDyadicSplinet t bExt))`. -/
theorem periodicBoundary_preserved_dyadicSplinet {k N : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] (Δ : H →ₗ[ℝ] W)
    {t : BSpline.DyadicSplinetTree (Fin k → H) N} {bExt : Fin k → H}
    (ht : ∀ p i, Δ (t.nodeAt p i) = 0) (hb : ∀ j, Δ (bExt j) = 0)
    (x : H) (hx : x ∈ Submodule.span ℝ (Set.range (BSpline.periodicDyadicSplinet t bExt))) :
    Δ x = 0 :=
  BSpline.periodicBoundary_preserved_dyadicSplinet Δ ht hb x hx

end DyadicThreeStep

/-! ### 2. General `(Fin m ⊕ Fin k)` Symmetric Periodic Orthogonalization Helper -/

section GeneralSymmetricHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 2 on an orthonormal regular basis `ψReg : Fin m → H`. -/
noncomputable def projExtraVec {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) (j : Fin k) : H :=
  bExt j - ∑ r : Fin m, ⟪bExt j, ψReg r⟫ • ψReg r

/-- Definitional formula for `projExtraVec`. -/
theorem projExtraVec_def {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) :
    projExtraVec ψReg bExt = fun j ↦ bExt j - ∑ r : Fin m, ⟪bExt j, ψReg r⟫ • ψReg r := by
  unfold projExtraVec; rfl

/-- Pointwise evaluation of `projExtraVec`. -/
@[simp] theorem projExtraVec_apply {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) (j : Fin k) :
    projExtraVec ψReg bExt j = bExt j - ∑ r : Fin m, ⟪bExt j, ψReg r⟫ • ψReg r := by
  unfold projExtraVec; rfl

/-- Each `projExtraVec ψReg bExt j` is orthogonal to every `ψReg r₀`. -/
theorem inner_projExtraVec_regular_eq_zero {m k : ℕ} {ψReg : Fin m → H}
    (hψReg : Orthonormal ℝ ψReg) (bExt : Fin k → H) (j : Fin k) (r₀ : Fin m) :
    ⟪projExtraVec ψReg bExt j, ψReg r₀⟫ = 0 := by
  have horth := orthonormal_iff_ite.mp hψReg
  rw [projExtraVec_apply, inner_sub_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, horth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]

/-- Each `projExtraVec ψReg bExt j` belongs to `(Submodule.span ℝ (Set.range ψReg))ᗮ`. -/
theorem projExtraVec_mem_orthogonal {m k : ℕ} {ψReg : Fin m → H}
    (hψReg : Orthonormal ℝ ψReg) (bExt : Fin k → H) (j : Fin k) :
    projExtraVec ψReg bExt j ∈ (Submodule.span ℝ (Set.range ψReg))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ by
      rw [← hr, real_inner_comm]; exact inner_projExtraVec_regular_eq_zero hψReg bExt j r)
    (inner_zero_left _) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hu

/-- Locality of Step 2: `projExtraVec ψReg bExt j` sums only over indices `r ∈ S`. -/
theorem projExtraVec_eq_sum_support_overlap {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H)
    (j : Fin k) (S : Finset (Fin m)) (hsupp : ∀ r : Fin m, r ∉ S → ⟪bExt j, ψReg r⟫ = 0) :
    projExtraVec ψReg bExt j = bExt j - ∑ r ∈ S, ⟪bExt j, ψReg r⟫ • ψReg r := by
  rw [projExtraVec_apply]; congr 1; symm
  exact Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ by rw [hsupp r hr, zero_smul]

/-- Joint linear independence of `(ψReg, bExt)` implies linear independence of `projExtraVec`. -/
theorem linearIndependent_projExtraVec {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    LinearIndependent ℝ (projExtraVec ψReg bExt) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  let α : Fin m → ℝ := fun r ↦ ∑ i : Fin k, c i * ⟪bExt i, ψReg r⟫
  have hsum_eq : (∑ i : Fin k, c i • bExt i) - ∑ r : Fin m, α r • ψReg r = 0 := by
    calc (∑ i : Fin k, c i • bExt i) - ∑ r : Fin m, α r • ψReg r
        = ∑ i : Fin k, c i • projExtraVec ψReg bExt i := by
          simp only [projExtraVec_apply, α, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
            Finset.sum_smul, mul_smul]; congr 1; rw [Finset.sum_comm]
      _ = 0 := hc
  have hcomb : ∑ x : Fin m ⊕ Fin k,
      Sum.elim (fun r ↦ -α r) c x • Sum.elim ψReg bExt x = 0 := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]; simpa [sub_eq_add_neg, add_comm] using hsum_eq
  simpa using Fintype.linearIndependent_iff.mp hli _ hcomb (Sum.inr j)

/-- Step 3 via symmetric Gram–Schmidt (`InnerProductSpace.lowdinSymm ℝ`). -/
noncomputable def extraSplinetVec {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H)
    (j : Fin k) : H := InnerProductSpace.lowdinSymm ℝ (projExtraVec ψReg bExt) j

/-- Definitional formula for `extraSplinetVec`. -/
theorem extraSplinetVec_def {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) :
    extraSplinetVec ψReg bExt = InnerProductSpace.lowdinSymm ℝ (projExtraVec ψReg bExt) := by
  unfold extraSplinetVec; rfl

/-- Pointwise evaluation of `extraSplinetVec`. -/
@[simp] theorem extraSplinetVec_apply {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H)
    (j : Fin k) :
    extraSplinetVec ψReg bExt j = InnerProductSpace.lowdinSymm ℝ (projExtraVec ψReg bExt) j := by
  unfold extraSplinetVec; rfl

/-- Orthonormality of `extraSplinetVec ψReg bExt` via `InnerProductSpace.orthonormal_lowdinSymm`. -/
theorem orthonormal_extraSplinetVec {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    Orthonormal ℝ (extraSplinetVec ψReg bExt) :=
  InnerProductSpace.orthonormal_lowdinSymm (linearIndependent_projExtraVec hli)

/-- Span equality `span (extraSplinetVec ψReg bExt) = span (projExtraVec ψReg bExt)`. -/
theorem span_extraSplinetVec {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    Submodule.span ℝ (Set.range (extraSplinetVec ψReg bExt)) =
      Submodule.span ℝ (Set.range (projExtraVec ψReg bExt)) :=
  InnerProductSpace.span_lowdinSymm (linearIndependent_projExtraVec hli)

/-- Every extra splinet vector `extraSplinetVec ψReg bExt j` is orthogonal to every `ψReg r`. -/
theorem inner_extraSplinetVec_regular_eq_zero {m k : ℕ} {ψReg : Fin m → H}
    (hψReg : Orthonormal ℝ ψReg) (bExt : Fin k → H) (j : Fin k) (r : Fin m) :
    ⟪extraSplinetVec ψReg bExt j, ψReg r⟫ = 0 := by
  rw [extraSplinetVec_apply]
  refine Submodule.span_induction
    (fun _ ⟨i, hi⟩ ↦ hi ▸ inner_projExtraVec_regular_eq_zero hψReg bExt i r)
    (inner_zero_left _) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero])
    (InnerProductSpace.lowdinSymm_mem_span (𝕜 := ℝ) (projExtraVec ψReg bExt) j)

/-- Complete `(Fin m ⊕ Fin k)` periodic splinet combining `ψReg` and `extraSplinetVec`. -/
noncomputable def periodicSplinetVec {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) :
    Fin m ⊕ Fin k → H := Sum.elim ψReg (extraSplinetVec ψReg bExt)

/-- Definitional formula for `periodicSplinetVec`. -/
theorem periodicSplinetVec_def {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) :
    periodicSplinetVec ψReg bExt = Sum.elim ψReg (extraSplinetVec ψReg bExt) := by
  unfold periodicSplinetVec; rfl

/-- Evaluation of `periodicSplinetVec` on regular indices `Sum.inl r`. -/
@[simp] theorem periodicSplinetVec_apply_inl {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H)
    (r : Fin m) : periodicSplinetVec ψReg bExt (Sum.inl r) = ψReg r := by
  unfold periodicSplinetVec; rfl

/-- Evaluation of `periodicSplinetVec` on extra indices `Sum.inr j`. -/
@[simp] theorem periodicSplinetVec_apply_inr {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H)
    (j : Fin k) : periodicSplinetVec ψReg bExt (Sum.inr j) = extraSplinetVec ψReg bExt j := by
  unfold periodicSplinetVec; rfl

/-- Orthonormality of `periodicSplinetVec ψReg bExt` on `Fin m ⊕ Fin k`. -/
theorem orthonormal_periodicSplinetVec {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hψReg : Orthonormal ℝ ψReg) (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    Orthonormal ℝ (periodicSplinetVec ψReg bExt) := by
  have horthReg := orthonormal_iff_ite.mp hψReg
  have horthExt := orthonormal_iff_ite.mp (orthonormal_extraSplinetVec hli)
  rw [orthonormal_iff_ite]; rintro (r₁ | j₁) (r₂ | j₂)
  · simpa [periodicSplinetVec_apply_inl] using horthReg r₁ r₂
  · simp only [periodicSplinetVec_apply_inl, periodicSplinetVec_apply_inr, reduceCtorEq, ↓reduceIte]
    rw [real_inner_comm]; exact inner_extraSplinetVec_regular_eq_zero hψReg bExt j₂ r₁
  · simp only [periodicSplinetVec_apply_inl, periodicSplinetVec_apply_inr, reduceCtorEq, ↓reduceIte]
    exact inner_extraSplinetVec_regular_eq_zero hψReg bExt j₁ r₂
  · simpa [periodicSplinetVec_apply_inr] using horthExt j₁ j₂

/-- `periodicSplinetVec ψReg bExt` spans the exact same subspace as `Sum.elim ψReg bExt`. -/
theorem span_periodicSplinetVec_eq {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    Submodule.span ℝ (Set.range (periodicSplinetVec ψReg bExt)) =
      Submodule.span ℝ (Set.range (Sum.elim ψReg bExt)) := by
  rw [periodicSplinetVec_def, Set.Sum.elim_range, Submodule.span_union,
    Set.Sum.elim_range, Submodule.span_union, span_extraSplinetVec hli]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    (rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩)
  · rw [projExtraVec_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_left (Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)))
  · rw [show bExt j = projExtraVec ψReg bExt j + ∑ r : Fin m, ⟪bExt j, ψReg r⟫ • ψReg r by
      rw [projExtraVec_apply, sub_add_cancel]]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_left (Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)))

/-- Dimension of the `(Fin m ⊕ Fin k)` periodic spline space equals `m + k`. -/
theorem finrank_periodicSplineSpace_eq {m k : ℕ} {ψReg : Fin m → H} {bExt : Fin k → H}
    (hψReg : Orthonormal ℝ ψReg) (hli : LinearIndependent ℝ (Sum.elim ψReg bExt)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim ψReg bExt))) = m + k := by
  rw [← span_periodicSplinetVec_eq hli,
    finrank_span_eq_card (orthonormal_periodicSplinetVec hψReg hli).linearIndependent,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Boundary-condition preservation for `periodicSplinetVec`. -/
theorem periodicBoundary_preserved_periodicSplinet {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m k : ℕ} (ψReg : Fin m → H) (bExt : Fin k → H) (Δ : H →ₗ[ℝ] W)
    (hΔ_reg : ∀ r : Fin m, Δ (ψReg r) = 0) (hΔ_ext : ∀ j : Fin k, Δ (bExt j) = 0)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range (periodicSplinetVec ψReg bExt))) :
    Δ x = 0 := by
  refine Submodule.span_induction (fun _ ⟨idx, hidx⟩ ↦ ?_) (map_zero Δ)
    (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun a u _ hu ↦ by rw [map_smul, hu, smul_zero]) hx
  rw [← hidx]; rcases idx with r | j
  · rw [periodicSplinetVec_apply_inl]; exact hΔ_reg r
  · rw [periodicSplinetVec_apply_inr, extraSplinetVec_apply]
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) (map_zero Δ)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [map_smul, hu, smul_zero])
      (InnerProductSpace.lowdinSymm_mem_span (𝕜 := ℝ) (projExtraVec ψReg bExt) j)
    rw [← hi, projExtraVec_apply, map_sub, map_sum, hΔ_ext i,
      Finset.sum_eq_zero fun r _ ↦ by rw [map_smul, hΔ_reg r, smul_zero], sub_zero]

end GeneralSymmetricHelper

/-! ### 3. Section 3.3: Extended-Knot Expansion, `L²` Realization, and Euclidean Isometry -/

section PeriodicSplineRepresentations

/-- Extended-knot spline coefficients `cExt : Fin (n + k + 1) → ℝ` from `c : Fin (n + 1) → ℝ`. -/
noncomputable def extendedSplineCoeffs (n k : ℕ) (hkn : k ≤ n + 1)
    (c : Fin (n + 1) → ℝ) (ℓ : Fin (n + k + 1)) : ℝ :=
  if h : ℓ.1 < k then c ⟨n + 1 - k + ℓ.1, by omega⟩ else c ⟨ℓ.1 - k, by omega⟩

/-- Definitional formula for `extendedSplineCoeffs`. -/
theorem extendedSplineCoeffs_def (n k : ℕ) (hkn : k ≤ n + 1) (c : Fin (n + 1) → ℝ) :
    extendedSplineCoeffs n k hkn c = fun ℓ ↦
      if h : ℓ.1 < k then c ⟨n + 1 - k + ℓ.1, by omega⟩ else c ⟨ℓ.1 - k, by omega⟩ := by
  unfold extendedSplineCoeffs; rfl

/-- Pointwise evaluation of `extendedSplineCoeffs`. -/
@[simp] theorem extendedSplineCoeffs_apply (n k : ℕ) (hkn : k ≤ n + 1) (c : Fin (n + 1) → ℝ)
    (ℓ : Fin (n + k + 1)) : extendedSplineCoeffs n k hkn c ℓ =
      if h : ℓ.1 < k then c ⟨n + 1 - k + ℓ.1, by omega⟩ else c ⟨ℓ.1 - k, by omega⟩ := by
  unfold extendedSplineCoeffs; rfl

/-- Periodicity of `extendedSplineCoeffs`: the first `k` and last `k` coefficients match. -/
theorem extendedSplineCoeffs_periodic_match (n k : ℕ) (hkn : k ≤ n + 1)
    (c : Fin (n + 1) → ℝ) (j : Fin k) :
    extendedSplineCoeffs n k hkn c ⟨j.1, by omega⟩ =
      extendedSplineCoeffs n k hkn c ⟨n + 1 + j.1, by omega⟩ := by
  simp only [extendedSplineCoeffs_apply, j.isLt, ↓reduceDIte, show ¬ (n + 1 + j.1 < k) by omega]
  congr 1; apply Fin.ext; dsimp; omega

private lemma sum_fin_eq_sum_range {m : ℕ} (g : Fin m → ℝ) :
    (∑ i : Fin m, g i) = ∑ i ∈ Finset.range m, if hi : i < m then g ⟨i, hi⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < m then g ⟨i, hi⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ by simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- **Section 3.3 extended-knot B-spline expansion**: every periodic spline on `ℝ` is a linear
combination of the `n + k + 1` regular B-splines over `extendedKnots ξ n k`. -/
theorem periodicSpline_eq_sum_extendedBSpline (ξ : ℕ → ℝ) {n k : ℕ} (hkn : k ≤ n + 1)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x) =
      ∑ ℓ : Fin (n + k + 1),
        extendedSplineCoeffs n k hkn c ℓ * extendedBSpline ξ n k ℓ.1 x := by
  let S₁ := ∑ j ∈ Finset.range k,
    if hj : n + 1 - k + j < n + 1 then c ⟨n + 1 - k + j, hj⟩ * extendedBSpline ξ n k j x else 0
  let S₂ := ∑ i ∈ Finset.range (n + 1 - k),
    if hi : i < n + 1 then c ⟨i, hi⟩ * extendedBSpline ξ n k (k + i) x else 0
  let S₃ := ∑ j ∈ Finset.range k, if hj : n + 1 - k + j < n + 1 then
    c ⟨n + 1 - k + j, hj⟩ * extendedBSpline ξ n k (n + 1 + j) x else 0
  have hlhs : (∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x) = S₁ + S₂ + S₃ := by
    rw [sum_fin_eq_sum_range,
      show Finset.range (n + 1) = Finset.range ((n + 1 - k) + k) by congr 1; omega,
      Finset.sum_range_add]
    have h1 : (∑ i ∈ Finset.range (n + 1 - k), if hi : i < n + 1 then
        c ⟨i, hi⟩ * periodicBSpline ξ n k ⟨i, hi⟩ x else 0) = S₂ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; have hi1 : i < n + 1 := by omega
        simp only [hi1, ↓reduceDIte, periodicBSpline_apply, hi, ↓reduceIte]
    have h2 : (∑ j ∈ Finset.range k, if hj : n + 1 - k + j < n + 1 then
        c ⟨n + 1 - k + j, hj⟩ * periodicBSpline ξ n k ⟨n + 1 - k + j, hj⟩ x else 0) =
        S₁ + S₃ := by
      dsimp [S₁, S₃]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj1 : n + 1 - k + j < n + 1 := by omega
      simp only [hj1, ↓reduceDIte,
        show ¬ (n + 1 - k + j < n + 1 - k) by omega, ↓reduceIte,
        show n + 1 - k + j - (n + 1 - k) = j by omega]
      ring
    rw [h1, h2]; ring
  have hrhs : (∑ ℓ : Fin (n + k + 1),
      extendedSplineCoeffs n k hkn c ℓ * extendedBSpline ξ n k ℓ.1 x) = S₁ + S₂ + S₃ := by
    rw [sum_fin_eq_sum_range,
      show Finset.range (n + k + 1) = Finset.range (k + (n + 1)) by congr 1; omega,
      Finset.sum_range_add,
      show Finset.range (n + 1) = Finset.range ((n + 1 - k) + k) by congr 1; omega,
      Finset.sum_range_add]
    have ha : (∑ j ∈ Finset.range k, if hj : j < n + k + 1 then
        extendedSplineCoeffs n k hkn c ⟨j, hj⟩ * extendedBSpline ξ n k j x else 0) = S₁ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hj1 : j < n + k + 1 := by omega
        have hj2 : n + 1 - k + j < n + 1 := by omega
        simp only [hj1, hj2, ↓reduceDIte, extendedSplineCoeffs_apply, hj]
    have hb : (∑ i ∈ Finset.range (n + 1 - k), if hi : k + i < n + k + 1 then
        extendedSplineCoeffs n k hkn c ⟨k + i, hi⟩ * extendedBSpline ξ n k (k + i) x else 0) =
        S₂ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hi1 : k + i < n + k + 1 := by omega
        have hi2 : i < n + 1 := by omega
        simp only [hi1, hi2, ↓reduceDIte, extendedSplineCoeffs_apply,
          show ¬ (k + i < k) by omega, show k + i - k = i by omega]
    have hc : (∑ j ∈ Finset.range k, if hj : k + (n + 1 - k + j) < n + k + 1 then
        extendedSplineCoeffs n k hkn c ⟨k + (n + 1 - k + j), hj⟩ *
          extendedBSpline ξ n k (k + (n + 1 - k + j)) x else 0) = S₃ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hj1 : k + (n + 1 - k + j) < n + k + 1 := by omega
        have hj2 : n + 1 - k + j < n + 1 := by omega
        simp only [hj1, hj2, ↓reduceDIte, extendedSplineCoeffs_apply,
          show ¬ (k + (n + 1 - k + j) < k) by omega]
        congr 1; · congr 1; apply Fin.ext; dsimp; omega
        · congr 1; omega
    rw [ha, hb, hc, add_assoc]
  exact hlhs.trans hrhs.symm

/-- On `[ξ₀, ξ_{n+1})`, `periodicBSplineExtension` combinations expand in `extendedBSpline`. -/
theorem periodicSplineExtension_eq_sum_extendedBSpline_on_Ico {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : ξ 0 < ξ (n + 1)) (hkn : k ≤ n + 1) (c : Fin (n + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    (∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x) =
      ∑ ℓ : Fin (n + k + 1),
        extendedSplineCoeffs n k hkn c ℓ * extendedBSpline ξ n k ℓ.1 x :=
  (Finset.sum_congr rfl fun i _ ↦ by rw [periodicBSplineExtension_eq_on_Ico hξ k i hx]).trans
    (periodicSpline_eq_sum_extendedBSpline ξ hkn c x)

/-- Dimension (`finrank`) of the regular `L²` B-spline subspace equals `n + 1 - k`. -/
theorem finrank_dyadicRegularBSplineTreeLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (BSpline.dyadicRegularBSplineTreeLp hξ hn).flatten)) =
      n + 1 - k := by
  have hli : LinearIndependent ℝ (BSpline.dyadicRegularBSplineTreeLp hξ hn).flatten :=
    (BSpline.linearIndependent_dyadicPeriodicBSplineLp hξ hn hN).comp Sum.inl Sum.inl_injective
  rw [finrank_span_eq_card hli, Fintype.card_prod, BSpline.card_dyadicNodeIdx, Fintype.card_fin]
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow; rw [hn, Nat.sub_mul, one_mul, mul_comm]

/-- Dimension (`finrank`) of the regular dyadic splinet subspace equals `n + 1 - k`. -/
theorem finrank_dyadicOrthogonalize_regularBSplineTreeLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (BSpline.dyadicOrthogonalize
          (BSpline.dyadicRegularBSplineTreeLp hξ hn)).flatten)) = n + 1 - k := by
  have hli : LinearIndependent ℝ (BSpline.dyadicRegularBSplineTreeLp hξ hn).flatten :=
    (BSpline.linearIndependent_dyadicPeriodicBSplineLp hξ hn hN).comp Sum.inl Sum.inl_injective
  rw [BSpline.span_dyadicOrthogonalize hli (BSpline.dyadicRegularBSplineTreeLp_isTreeOrtho hξ hn)]
  exact finrank_dyadicRegularBSplineTreeLp hξ hn hN

/-- Orthonormal basis of `periodicSplineLpSubspace hξ k` via `BSpline.periodicDyadicSplinetLp`. -/
noncomputable def periodicDyadicSplinetOrthonormalBasis {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    OrthonormalBasis (BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) ℝ
      (periodicSplineLpSubspace hξ k) :=
  let v : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k → periodicSplineLpSubspace hξ k :=
    fun idx ↦ ⟨BSpline.periodicDyadicSplinetLp hξ hn idx, by
      change BSpline.periodicDyadicSplinetLp hξ hn idx ∈ BSpline.periodicSplineLpSubspace hξ k
      rw [← BSpline.span_periodicDyadicSplinetLp hξ hn hN]; exact Submodule.subset_span ⟨idx, rfl⟩⟩
  have hon : Orthonormal ℝ v := by
    have h0 := orthonormal_iff_ite.mp (BSpline.orthonormal_periodicDyadicSplinetLp hξ hn hN)
    rw [orthonormal_iff_ite]; intro i j; simpa [v, Submodule.coe_inner] using h0 i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx₀⟩ _; have hx : x ∈ BSpline.periodicSplineLpSubspace hξ k := hx₀
    rw [← BSpline.span_periodicDyadicSplinetLp hξ hn hN] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    rw [← show (∑ idx, c idx • v idx) = ⟨x, hx₀⟩ from Subtype.ext (by simpa [v] using hc)]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  OrthonormalBasis.mk hon hsp

/-- Coercion of `periodicDyadicSplinetOrthonormalBasis hξ hn hN idx` to `L²([ξ₀, ξ_{n+1}])`. -/
@[simp] theorem periodicDyadicSplinetOrthonormalBasis_apply {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    (idx : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) :
    ((periodicDyadicSplinetOrthonormalBasis hξ hn hN idx : periodicSplineLpSubspace hξ k) :
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) =
      BSpline.periodicDyadicSplinetLp hξ hn idx := by
  unfold periodicDyadicSplinetOrthonormalBasis; rw [OrthonormalBasis.coe_mk]

/-- **Section 3.3 Euclidean isometric representation** in
`EuclideanSpace ℝ (BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k)`. -/
noncomputable def periodicSplineLpSubspaceIsometry {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    periodicSplineLpSubspace hξ k ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) :=
  (periodicDyadicSplinetOrthonormalBasis hξ hn hN).repr

/-- Definitional formula for `periodicSplineLpSubspaceIsometry`. -/
theorem periodicSplineLpSubspaceIsometry_def {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    periodicSplineLpSubspaceIsometry hξ hn hN =
      (periodicDyadicSplinetOrthonormalBasis hξ hn hN).repr := by
  unfold periodicSplineLpSubspaceIsometry; rfl

/-- Coordinate formula for `periodicSplineLpSubspaceIsometry`. -/
@[simp] theorem periodicSplineLpSubspaceIsometry_apply {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    (s : periodicSplineLpSubspace hξ k) (idx : BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) :
    periodicSplineLpSubspaceIsometry hξ hn hN s idx =
      ⟪BSpline.periodicDyadicSplinetLp hξ hn idx, (s : MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))))⟫ := by
  rw [periodicSplineLpSubspaceIsometry_def, OrthonormalBasis.repr_apply_apply,
    Submodule.coe_inner, periodicDyadicSplinetOrthonormalBasis_apply]

/-- Norm preservation of `periodicSplineLpSubspaceIsometry`. -/
theorem norm_periodicSplineLpSubspaceIsometry {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    (s : periodicSplineLpSubspace hξ k) :
    ‖periodicSplineLpSubspaceIsometry hξ hn hN s‖ = ‖s‖ :=
  (periodicSplineLpSubspaceIsometry hξ hn hN).norm_map s

/-- Index equivalence `(BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) ≃ Fin (n + 1)`. -/
noncomputable def periodicDyadicSplinetIdxEquiv {n k N : ℕ} (hn : n + 1 = k * 2 ^ N) :
    (BSpline.DyadicNodeIdx N × Fin k ⊕ Fin k) ≃ Fin (n + 1) :=
  Fintype.equivFinOfCardEq <| by
    simp only [Fintype.card_sum, Fintype.card_prod, BSpline.card_dyadicNodeIdx, Fintype.card_fin]
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow; rw [hn]; zify [hpow]; ring

/-- **Section 3.3 `(n + 1)`-dimensional Euclidean isometric representation**:
`periodicSplineLpSubspace hξ k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def periodicSplineLpSubspaceIsometryFin {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    periodicSplineLpSubspace hξ k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((periodicDyadicSplinetOrthonormalBasis hξ hn hN).reindex
    (periodicDyadicSplinetIdxEquiv hn)).repr

/-- Definitional formula for `periodicSplineLpSubspaceIsometryFin`. -/
theorem periodicSplineLpSubspaceIsometryFin_def {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    periodicSplineLpSubspaceIsometryFin hξ hn hN =
      ((periodicDyadicSplinetOrthonormalBasis hξ hn hN).reindex
        (periodicDyadicSplinetIdxEquiv hn)).repr := by
  unfold periodicSplineLpSubspaceIsometryFin; rfl

/-- Norm preservation of `periodicSplineLpSubspaceIsometryFin`. -/
theorem norm_periodicSplineLpSubspaceIsometryFin {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    (s : periodicSplineLpSubspace hξ k) :
    ‖periodicSplineLpSubspaceIsometryFin hξ hn hN s‖ = ‖s‖ :=
  (periodicSplineLpSubspaceIsometryFin hξ hn hN).norm_map s

/-- Global `C^{k-1}` periodic representation: every element `f` of
`Submodule.span ℝ (Set.range (BSpline.periodicDyadicSplinetLp hξ hn))` admits a `T`-periodic
`ContDiff ℝ (k - 1 : ℕ)` representative with matching endpoint `iteratedDeriv r`. -/
theorem exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (hk : 1 ≤ k) (hN : 1 ≤ N)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))}
    (hf : f ∈ Submodule.span ℝ (Set.range (BSpline.periodicDyadicSplinetLp hξ hn))) :
    ∃ c : Fin (n + 1) → ℝ,
      let g : ℝ → ℝ := fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x
      ContDiff ℝ (k - 1 : ℕ) g ∧
      (∀ x : ℝ, g (x + (ξ (n + 1) - ξ 0)) = g x) ∧
      (∀ r : ℕ, iteratedDeriv r g (ξ (n + 1)) = iteratedDeriv r g (ξ 0)) ∧
      (f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))] g ∧
      ∃ hg : MeasureTheory.MemLp g 2
          (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        hg.toLp g = f :=
  BSpline.exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp hξ hn hk hN hf

/-- For arbitrary (possibly non-dyadic) `k ≤ n`, the canonical `ℝ`-basis of
`periodicSplineLpSubspace hξ k` formed by the `n + 1` periodic B-splines
`periodicBSplineLp hξ k`. -/
noncomputable def periodicSplineLpSubspaceBasis {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    Module.Basis (Fin (n + 1)) ℝ (periodicSplineLpSubspace hξ k) :=
  Module.Basis.span (linearIndependent_periodicBSplineLp hkn hξ)

/-- Definitional formula for `periodicSplineLpSubspaceBasis`. -/
theorem periodicSplineLpSubspaceBasis_def {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    periodicSplineLpSubspaceBasis hkn hξ =
      Module.Basis.span (linearIndependent_periodicBSplineLp hkn hξ) := by
  unfold periodicSplineLpSubspaceBasis; rfl

/-- Coercion of `periodicSplineLpSubspaceBasis hkn hξ i` to `L²([ξ₀, ξ_{n+1}])`. -/
@[simp] theorem periodicSplineLpSubspaceBasis_apply {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) :
    (periodicSplineLpSubspaceBasis hkn hξ i :
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) =
      periodicBSplineLp hξ k i := by
  rw [periodicSplineLpSubspaceBasis_def]
  exact Module.Basis.coe_span_apply (linearIndependent_periodicBSplineLp hkn hξ) i

/-- **Section 3.3 arbitrary-order coordinate representation**: for arbitrary (possibly non-dyadic)
`k ≤ n`, `periodicSplineLpSubspace hξ k ≃ₗ[ℝ] (Fin (n + 1) → ℝ)`. -/
noncomputable def periodicSplineLpSubspaceEquivFin {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    periodicSplineLpSubspace hξ k ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (periodicSplineLpSubspaceBasis hkn hξ).equivFun

/-- Definitional formula for `periodicSplineLpSubspaceEquivFin`. -/
theorem periodicSplineLpSubspaceEquivFin_def {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    periodicSplineLpSubspaceEquivFin hkn hξ =
      (periodicSplineLpSubspaceBasis hkn hξ).equivFun := by
  unfold periodicSplineLpSubspaceEquivFin; rfl

/-- Coordinate formula for `periodicSplineLpSubspaceEquivFin`. -/
@[simp] theorem periodicSplineLpSubspaceEquivFin_apply {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (s : periodicSplineLpSubspace hξ k)
    (i : Fin (n + 1)) :
    periodicSplineLpSubspaceEquivFin hkn hξ s i =
      (periodicSplineLpSubspaceBasis hkn hξ).repr s i := by
  rw [periodicSplineLpSubspaceEquivFin_def, Module.Basis.equivFun_apply]

/-- Inverse formula for `periodicSplineLpSubspaceEquivFin`. -/
@[simp] theorem periodicSplineLpSubspaceEquivFin_symm_apply {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (c : Fin (n + 1) → ℝ) :
    ((periodicSplineLpSubspaceEquivFin hkn hξ).symm c :
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) =
      ∑ i : Fin (n + 1), c i • periodicBSplineLp hξ k i := by
  rw [periodicSplineLpSubspaceEquivFin_def, Module.Basis.equivFun_symm_apply]
  change (periodicSplineLpSubspace hξ k).subtype _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Submodule.subtype_apply, periodicSplineLpSubspaceBasis_apply]

/-- Expansion of `s : periodicSplineLpSubspace hξ k` in `periodicBSplineLp hξ k` using the
coordinates from `periodicSplineLpSubspaceEquivFin`. -/
theorem sum_periodicSplineLpSubspaceEquivFin_smul {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (s : periodicSplineLpSubspace hξ k) :
    ∑ i : Fin (n + 1), periodicSplineLpSubspaceEquivFin hkn hξ s i • periodicBSplineLp hξ k i =
      (s : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) := by
  rw [← periodicSplineLpSubspaceEquivFin_symm_apply hkn hξ
    (periodicSplineLpSubspaceEquivFin hkn hξ s), LinearEquiv.symm_apply_apply]

/-- Evaluation of `periodicSplineLpSubspaceEquivFin` on the `i`-th periodic B-spline basis
element. -/
theorem periodicSplineLpSubspaceEquivFin_apply_basis {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i j : Fin (n + 1)) :
    periodicSplineLpSubspaceEquivFin hkn hξ
        ⟨periodicBSplineLp hξ k i, periodicBSplineLp_mem_periodicSplineLpSubspace hξ k i⟩ j =
      if i = j then 1 else 0 := by
  have hi : (⟨periodicBSplineLp hξ k i,
      periodicBSplineLp_mem_periodicSplineLpSubspace hξ k i⟩ :
      periodicSplineLpSubspace hξ k) = periodicSplineLpSubspaceBasis hkn hξ i :=
    Subtype.ext (periodicSplineLpSubspaceBasis_apply hkn hξ i).symm
  rw [hi, periodicSplineLpSubspaceEquivFin_def, Module.Basis.equivFun_self]

/-- Uniqueness of coordinates: if `(s : L²) = ∑ i, c i • periodicBSplineLp hξ k i`, then
`periodicSplineLpSubspaceEquivFin hkn hξ s = c`. -/
theorem periodicSplineLpSubspaceEquivFin_eq_of_eq_sum {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {s : periodicSplineLpSubspace hξ k}
    {c : Fin (n + 1) → ℝ}
    (hs : (s : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) =
      ∑ i : Fin (n + 1), c i • periodicBSplineLp hξ k i) :
    periodicSplineLpSubspaceEquivFin hkn hξ s = c := by
  have hsub : s = (periodicSplineLpSubspaceEquivFin hkn hξ).symm c :=
    Subtype.ext (hs.trans (periodicSplineLpSubspaceEquivFin_symm_apply hkn hξ c).symm)
  rw [hsub, LinearEquiv.apply_symm_apply]

end PeriodicSplineRepresentations

/-! ### 4. Orthogonal Projection `project()`, `SplinetProjectResult`, and `starProjection` -/

section OrthogonalProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Decomposition coefficients `onsp$coeff`: `splinetCoeffs ψ f i = ⟪f, ψ i⟫`. -/
noncomputable def splinetCoeffs {ι : Type*} (ψ : ι → H) (f : H) (i : ι) : ℝ := ⟪f, ψ i⟫

/-- Definitional formula for `splinetCoeffs`. -/
theorem splinetCoeffs_def {ι : Type*} (ψ : ι → H) (f : H) (i : ι) :
    splinetCoeffs ψ f i = ⟪f, ψ i⟫ := by unfold splinetCoeffs; rfl

/-- Pointwise evaluation of `splinetCoeffs`. -/
@[simp] theorem splinetCoeffs_apply {ι : Type*} (ψ : ι → H) (f : H) (i : ι) :
    splinetCoeffs ψ f i = ⟪f, ψ i⟫ := by unfold splinetCoeffs; rfl

/-- Orthogonal projection `onsp$sp`: `splinetProject ψ f = ∑ i, ⟪f, ψ i⟫ • ψ i`. -/
noncomputable def splinetProject {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) : H :=
  ∑ i : ι, splinetCoeffs ψ f i • ψ i

/-- Definitional formula for `splinetProject`. -/
theorem splinetProject_def {ι : Type*} [Fintype ι] (ψ : ι → H) :
    (splinetProject ψ : H → H) = fun f ↦ ∑ i : ι, splinetCoeffs ψ f i • ψ i := by
  unfold splinetProject; rfl

/-- Pointwise evaluation of `splinetProject`. -/
@[simp] theorem splinetProject_apply {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    splinetProject ψ f = ∑ i : ι, splinetCoeffs ψ f i • ψ i := by unfold splinetProject; rfl

/-- Full `project()` return record `SplinetProjectResult`. -/
noncomputable def splinetProjectResult {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    SplinetProjectResult ι H := mkSplinetProjectResult ψ f

/-- Definitional formula for `splinetProjectResult`. -/
theorem splinetProjectResult_def {ι : Type*} [Fintype ι] (ψ : ι → H) :
    (splinetProjectResult ψ : H → SplinetProjectResult ι H) = mkSplinetProjectResult ψ := by
  unfold splinetProjectResult; rfl

/-- Pointwise evaluation of `splinetProjectResult`. -/
@[simp] theorem splinetProjectResult_apply {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    splinetProjectResult ψ f = mkSplinetProjectResult ψ f := by unfold splinetProjectResult; rfl

/-- The `coeff` field of `splinetProjectResult ψ f` equals `splinetCoeffs ψ f`. -/
theorem splinetProjectResult_coeff {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    (splinetProjectResult ψ f).coeff = splinetCoeffs ψ f := by
  funext i; rw [splinetProjectResult_apply, mkSplinetProjectResult_coeff, splinetCoeffs_apply]

/-- The `sp` field of `splinetProjectResult ψ f` equals `splinetProject ψ f`. -/
theorem splinetProjectResult_sp {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    (splinetProjectResult ψ f).sp = splinetProject ψ f := by
  rw [splinetProjectResult_apply, mkSplinetProjectResult_sp, splinetProject_apply]
  simp only [splinetCoeffs_apply]

/-- Identification of `splinetProject ψ f` with `Submodule.starProjection`. -/
theorem splinetProject_eq_starProjection {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) [(Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection] (f : H) :
    splinetProject ψ f = (Submodule.span ℝ (Set.range ψ)).starProjection f := by
  rw [splinetProject_apply]; simp only [splinetCoeffs_apply]
  exact (BSpline.starProjection_eq_sum_orthonormal hψ f).symm

/-- Identification of `(splinetProjectResult ψ f).sp` with `Submodule.starProjection`. -/
theorem splinetProjectResult_sp_eq_starProjection {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) [(Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection] (f : H) :
    (splinetProjectResult ψ f).sp = (Submodule.span ℝ (Set.range ψ)).starProjection f := by
  rw [splinetProjectResult_sp, splinetProject_eq_starProjection hψ f]

/-- Identification of `splinetProject (BSpline.periodicDyadicSplinetLp hξ hn) f` with
`(periodicSplineLpSubspace hξ k).starProjection f`. -/
theorem splinetProject_periodicDyadicSplinetLp_eq_starProjection {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    [(periodicSplineLpSubspace hξ k).HasOrthogonalProjection]
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :
    splinetProject (BSpline.periodicDyadicSplinetLp hξ hn) f =
      (periodicSplineLpSubspace hξ k).starProjection f := by
  rw [splinetProject_apply]; simp only [splinetCoeffs_apply]
  exact (BSpline.starProjection_periodicSplineLpSubspace hξ hn hN f).symm

/-- Every projected element `splinetProject ψ f` lies in `Submodule.span ℝ (Set.range ψ)`. -/
theorem splinetProject_mem_span {ι : Type*} [Fintype ι] (ψ : ι → H) (f : H) :
    splinetProject ψ f ∈ Submodule.span ℝ (Set.range ψ) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Residual orthogonality against every basis element: `⟪f - splinetProject ψ f, ψ j⟫ = 0`. -/
theorem inner_sub_splinetProject_basis_eq_zero {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) (f : H) (j : ι) : ⟪f - splinetProject ψ f, ψ j⟫ = 0 := by
  classical
  rw [orthonormal_iff_ite] at hψ
  rw [splinetProject_apply, inner_sub_left, sum_inner]
  simp only [splinetCoeffs_apply, inner_smul_left, RCLike.conj_to_real, hψ, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]

/-- Residual orthogonality against `Submodule.span ℝ (Set.range ψ)`. -/
theorem inner_sub_splinetProject_of_mem_span {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) (f : H) {s : H} (hs : s ∈ Submodule.span ℝ (Set.range ψ)) :
    ⟪f - splinetProject ψ f, s⟫ = 0 :=
  Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ inner_sub_splinetProject_basis_eq_zero hψ f j)
    (inner_zero_right _) (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hs

/-- Pythagorean identity for orthogonal projection onto a periodic splinet. -/
theorem norm_sq_sub_splinetProject_add {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) (f : H) {s : H} (hs : s ∈ Submodule.span ℝ (Set.range ψ)) :
    ‖f - s‖ ^ 2 = ‖f - splinetProject ψ f‖ ^ 2 + ‖splinetProject ψ f - s‖ ^ 2 := by
  have horth := inner_sub_splinetProject_of_mem_span hψ f
    (Submodule.sub_mem _ (splinetProject_mem_span ψ f) hs)
  rw [show f - s = (f - splinetProject ψ f) + (splinetProject ψ f - s) by abel,
    norm_add_sq_real, horth]; ring

/-- **Best `L²`-approximation**: `‖f - splinetProject ψ f‖ ≤ ‖f - s‖`. -/
theorem norm_sub_splinetProject_le {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) (f : H) {s : H} (hs : s ∈ Submodule.span ℝ (Set.range ψ)) :
    ‖f - splinetProject ψ f‖ ≤ ‖f - s‖ := by
  have hpyth := norm_sq_sub_splinetProject_add hψ f hs
  have hnonneg : 0 ≤ ‖splinetProject ψ f - s‖ ^ 2 := sq_nonneg _
  have hsq : ‖f - splinetProject ψ f‖ ^ 2 ≤ ‖f - s‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (f - splinetProject ψ f), norm_nonneg (f - s)]

/-- **Parseval's identity**: `‖splinetProject ψ f‖ ^ 2 = ∑ i, (splinetCoeffs ψ f i) ^ 2`. -/
theorem norm_sq_splinetProject {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) (f : H) :
    ‖splinetProject ψ f‖ ^ 2 = ∑ i : ι, (splinetCoeffs ψ f i) ^ 2 := by
  classical
  rw [orthonormal_iff_ite] at hψ
  rw [splinetProject_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; simp only [splinetCoeffs_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]; ring

/-- **Exact reproduction (Section 3.3)**: `splinetProject ψ s = s` on the spline space. -/
theorem splinetProject_of_mem_span {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : Orthonormal ℝ ψ) {s : H} (hs : s ∈ Submodule.span ℝ (Set.range ψ)) :
    splinetProject ψ s = s := by
  have hpyth := norm_sq_sub_splinetProject_add hψ s hs
  have h1 : 0 ≤ ‖s - splinetProject ψ s‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖splinetProject ψ s - s‖ ^ 2 := sq_nonneg _
  rw [sub_self, norm_zero] at hpyth
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

/-- Linearity of `splinetProject` over finite scalar sums (sample-mean commutation). -/
theorem splinetProject_sum_smul {ι κ : Type*} [Fintype ι] (ψ : ι → H)
    (s : Finset κ) (w : κ → ℝ) (g : κ → H) :
    splinetProject ψ (∑ j ∈ s, w j • g j) = ∑ j ∈ s, w j • splinetProject ψ (g j) := by
  simp only [splinetProject_apply, splinetCoeffs_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real, Finset.sum_smul, mul_smul, Finset.smul_sum]; rw [Finset.sum_comm]

end OrthogonalProjection

/-! ### 5. Concrete `L²([0, 1])` Non-Vacuity Witness (`k = 3, N = 2, n = 11`) -/

section Witness

/-- Concrete `L²([0, 1])` witness for `k = 3, N = 2, n = 11` (`n + 1 = 12`, `ξ j = j / 12`). -/
theorem exists_periodicDyadicSplinetLp_unitInterval_cubic_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ) / 12
    ∃ hξ : StrictMonoOn ξ (Set.Iic 12), ξ 0 = 0 ∧ ξ 12 = 1 ∧
      Orthonormal ℝ (BSpline.periodicDyadicSplinetLp (n := 11) (k := 3) (N := 2)
        hξ (by decide)) ∧
      Module.finrank ℝ (periodicSplineLpSubspace (n := 11) hξ 3) = 12 ∧
      BSpline.projExtra
          (BSpline.dyadicOrthogonalize
            (BSpline.dyadicRegularBSplineTreeLp (n := 11) (k := 3) (N := 2) hξ (by decide)))
          (BSpline.dyadicExtraBSplineLp (n := 11) (k := 3) (N := 2) hξ (by decide)) =
        BSpline.projExtraLocalized
          (BSpline.dyadicOrthogonalize
            (BSpline.dyadicRegularBSplineTreeLp (n := 11) (k := 3) (N := 2) hξ (by decide)))
          (BSpline.dyadicExtraBSplineLp (n := 11) (k := 3) (N := 2) hξ (by decide)) ∧
      let ψ := BSpline.periodicDyadicSplinetLp (n := 11) (k := 3) (N := 2) hξ (by decide)
      let f := periodicBSplineLp (n := 11) hξ 3 0
      let _ := BSpline.hasOrthogonalProjection_periodicSplineLpSubspace
        (n := 11) (k := 3) (N := 2) hξ (by decide) (by decide)
      f ≠ 0 ∧ (splinetProjectResult ψ f).sp =
        (periodicSplineLpSubspace (n := 11) hξ 3).starProjection f ∧
      splinetProject ψ f = f ∧ ∃ c : Fin 12 → ℝ,
        let g : ℝ → ℝ := fun x ↦ ∑ i : Fin 12, c i * periodicBSplineExtension ξ 11 3 i x
        ContDiff ℝ 2 g ∧ (∀ r : ℕ, iteratedDeriv r g 1 = iteratedDeriv r g 0) ∧
        (f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 1)] g := by
  intro ξ
  have hξ : StrictMonoOn ξ (Set.Iic 12) := fun _ _ _ _ h ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  have h0 : ξ 0 = 0 := by norm_num [ξ]
  have h12 : ξ 12 = 1 := by norm_num [ξ]
  have hon := BSpline.orthonormal_periodicDyadicSplinetLp
    (n := 11) (k := 3) (N := 2) hξ (by decide) (by decide)
  let ψ := BSpline.periodicDyadicSplinetLp (n := 11) (k := 3) (N := 2) hξ (by decide)
  let f := periodicBSplineLp (n := 11) hξ 3 0
  let _ := BSpline.hasOrthogonalProjection_periodicSplineLpSubspace
    (n := 11) (k := 3) (N := 2) hξ (by decide) (by decide)
  have hf_mem : f ∈ Submodule.span ℝ (Set.range ψ) := by
    rw [BSpline.span_periodicDyadicSplinetLp hξ (by decide) (by decide)]
    exact BSpline.periodicBSplineLp_mem_periodicSplineLpSubspace hξ 3 0
  obtain ⟨c, hc_cd, _, hc_der, hc_ae, _⟩ :=
    BSpline.exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp
      hξ (by decide) (by decide) (by decide) hf_mem
  refine ⟨hξ, h0, h12, hon,
    BSpline.finrank_periodicSplineLpSubspace (n := 11) (k := 3) (by decide) hξ,
    BSpline.projExtra_periodicBSplineLp_eq_localized (n := 11) (k := 3) (N := 2) hξ (by decide),
    (BSpline.linearIndependent_periodicBSplineLp (n := 11) (k := 3) (by decide) hξ).ne_zero 0,
    ?_, splinetProject_of_mem_span hon hf_mem, c, hc_cd,
    fun r ↦ by simpa [h0, h12] using hc_der r, by simpa [h0, h12] using hc_ae⟩
  rw [splinetProjectResult_sp,
    splinetProject_periodicDyadicSplinetLp_eq_starProjection hξ (by decide) (by decide) f]

end Witness

end Papers.arxiv_2302_07552
