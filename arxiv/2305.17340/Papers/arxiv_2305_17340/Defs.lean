module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Order.SaddlePoint
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Standing Definitions and Proximal Calculus Tools (`arXiv:2305.17340`, Sections 1–3)

This module defines the standing Hilbert-space saddle-point predicates, partial primal-dual gap,
weak sequential cluster points, constrained extended-real liftings, and Section 3 proximal
subdifferential optimality (`fact:proxsubdiff`) and three-point inner-product identity
(`fact:abc`) for Hui Ouyang's *Alternating Proximity Mapping Method for Convex-Concave
Saddle-Point Problems* (`arXiv:2305.17340`).

## Main declarations

* `Papers.arxiv_2305_17340.shiftPrev`: index shifting `x^{-1} = x^0`, `y^{-1} = y^0`.
* `Papers.arxiv_2305_17340.constrainedReal`,
  `Papers.arxiv_2305_17340.constrainedReal_regularity`: indicator-restricted `EReal` extension.
* `Papers.arxiv_2305_17340.IsSaddlePoint`,
  `Papers.arxiv_2305_17340.isSaddlePoint_iff_isSaddlePointOn`.
* `Papers.arxiv_2305_17340.partialGap`,
  `Papers.arxiv_2305_17340.IsWeakSeqClusterPoint`.
* `Papers.arxiv_2305_17340.fBilinear`,
  `Papers.arxiv_2305_17340.IsBilinearSaddlePoint`.
* `Papers.arxiv_2305_17340.not_fact_proxsubdiff_literal`,
  `Papers.arxiv_2305_17340.eq_proximalOp_add_erealIndicator_iff`,
  `Papers.arxiv_2305_17340.eq_proximalOp_constrainedReal_iff`,
  `Papers.arxiv_2305_17340.eq_proximalOp_constrainedReal_iff_isMinOn`.
* `Papers.arxiv_2305_17340.inner_sub_eq_half_norm_sq`.

## Source correspondence

* `ccspp_proximity.tex`: `\label{eq:solution}`, `\label{fact:abc}`.

## Formalization Notes

* `\label{fact:proxsubdiff}` (`ccspp_proximity.tex:793-803`): the source omits `p ∈ X` from the
  right-hand side (and writes `ℝ ∪ {-∞}` instead of `ℝ ∪ {+∞}`); see
  `not_fact_proxsubdiff_literal` and `eq_proximalOp_add_erealIndicator_iff`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

/-! ### Standing indexing and saddle-point definitions -/

section BasicDefs

/-- Previous-iterate indexing `shiftPrev s 0 = s 0`, `shiftPrev s (k + 1) = s k`, encoding
$x^{-1} = x^0$ and $y^{-1} = y^0$ without `ℕ` subtraction totalization. -/
def shiftPrev {α : Type*} (s : ℕ → α) : ℕ → α
  | 0 => s 0
  | k + 1 => s k

/-- Evaluation of `shiftPrev` at `0`. -/
@[simp, grind =]
theorem shiftPrev_zero {α : Type*} (s : ℕ → α) : shiftPrev s 0 = s 0 := (rfl)

/-- Evaluation of `shiftPrev` at `k + 1`. -/
@[simp, grind =]
theorem shiftPrev_succ {α : Type*} (s : ℕ → α) (k : ℕ) : shiftPrev s (k + 1) = s k := (rfl)

/-- Set membership preservation for `shiftPrev`. -/
theorem shiftPrev_mem {α : Type*} {s : ℕ → α} {S : Set α} (hs : ∀ k, s k ∈ S) (k : ℕ) :
    shiftPrev s k ∈ S := by
  cases k <;> simp [hs]

/-- Indicator-restricted extension of a real function `u : H → ℝ` to `H → EReal`, taking `u x`
on `X` and `⊤` outside `X`. -/
noncomputable def constrainedReal {H : Type*} (X : Set H) (u : H → ℝ) (x : H) : EReal :=
  @ite EReal (x ∈ X) (Classical.propDecidable (x ∈ X)) (u x : EReal) ⊤

/-- Definitional unfolding of `constrainedReal`. -/
theorem constrainedReal_def {H : Type*} (X : Set H) (u : H → ℝ) (x : H) :
    constrainedReal X u x = @ite EReal (x ∈ X) (Classical.propDecidable _) (u x : EReal) ⊤ :=
  (rfl)

/-- On `X`, `constrainedReal X u x` equals `(u x : EReal)`. -/
@[simp, grind =]
theorem constrainedReal_of_mem {H : Type*} {X : Set H} (u : H → ℝ) {x : H} (hx : x ∈ X) :
    constrainedReal X u x = (u x : EReal) := by
  rw [constrainedReal_def]; exact ite_eq_left hx

/-- Outside `X`, `constrainedReal X u x` equals `⊤`. -/
@[simp, grind =]
theorem constrainedReal_of_notMem {H : Type*} {X : Set H} (u : H → ℝ) {x : H} (hx : x ∉ X) :
    constrainedReal X u x = ⊤ := by
  rw [constrainedReal_def]; exact ite_eq_right hx

/-- `constrainedReal X u x` never takes the value `⊥`. -/
@[simp]
theorem constrainedReal_ne_bot {H : Type*} (X : Set H) (u : H → ℝ) (x : H) :
    constrainedReal X u x ≠ ⊥ := by
  by_cases hx : x ∈ X <;> simp [hx]

/-- Properness, convexity, and lower semicontinuity of `constrainedReal X u`. -/
theorem constrainedReal_regularity {H : Type*} [TopologicalSpace H] [AddCommMonoid H]
    [SMul ℝ H] {X : Set H} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {u : H → ℝ} (hu_conv : ConvexOn ℝ X u) (hu_lsc : LowerSemicontinuousOn u X) :
    VariationalAnalysis.IsProperPotential (constrainedReal X u) ∧
      Convex ℝ {q : H × ℝ | constrainedReal X u q.1 ≤ q.2} ∧
      LowerSemicontinuous (constrainedReal X u) := by
  classical
  have heq : constrainedReal X u = fun x ↦ if x ∈ X then (u x : EReal) else ⊤ :=
    funext fun x ↦ constrainedReal_def X u x
  refine ⟨⟨constrainedReal_ne_bot X u, ?_⟩, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    exact ⟨x₀, by simp [hx₀]⟩
  · have hcov := TauCeti.convexOn_iff_convex_epigraph_ite.mp hu_conv
    simpa only [heq] using hcov
  · rw [heq, lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top =>
      have huniv : (fun x ↦ if x ∈ X then (u x : EReal) else ⊤) ⁻¹' Iic ⊤ = univ := by simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : (fun x ↦ if x ∈ X then (u x : EReal) else ⊤) ⁻¹' Iic ⊥ = ∅ := by
        ext x; simp [TauCeti.ite_ne_bot x]
      exact hempty ▸ isClosed_empty
    | coe r =>
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hu_lsc r
      have hsub : (fun x ↦ if x ∈ X then (u x : EReal) else ⊤) ⁻¹' Iic (r : EReal) =
          X ∩ u ⁻¹' Iic r := by
        ext x; by_cases hx : x ∈ X <;> simp [hx]
      exact (hsub.trans hv_eq) ▸ hX_closed.inter hv_closed

/-- A pair `(xStar, yStar) ∈ X × Y` is a saddle point of `f : H₁ → H₂ → ℝ` on `X × Y` if
`f xStar y ≤ f xStar yStar ≤ f x yStar` for all `x ∈ X` and `y ∈ Y`. -/
def IsSaddlePoint {H₁ H₂ : Type*} (f : H₁ → H₂ → ℝ) (X : Set H₁) (Y : Set H₂)
    (xStar : H₁) (yStar : H₂) : Prop :=
  xStar ∈ X ∧ yStar ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar

/-- Definitional characterization of `IsSaddlePoint`. -/
theorem isSaddlePoint_def {H₁ H₂ : Type*} (f : H₁ → H₂ → ℝ) (X : Set H₁) (Y : Set H₂)
    (xStar : H₁) (yStar : H₂) :
    IsSaddlePoint f X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧
        ∀ x ∈ X, ∀ y ∈ Y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar :=
  Iff.rfl

/-- Logical equivalence unfolding `IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {H₁ H₂ : Type*} {f : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {xStar : H₁} {yStar : H₂} :
    IsSaddlePoint f X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧
        ∀ x ∈ X, ∀ y ∈ Y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar :=
  Iff.rfl

/-- Bridge between `IsSaddlePoint` and Mathlib's `IsSaddlePointOn`. -/
theorem isSaddlePoint_iff_isSaddlePointOn {H₁ H₂ : Type*} {f : H₁ → H₂ → ℝ}
    {X : Set H₁} {Y : Set H₂} {xStar : H₁} {yStar : H₂} :
    IsSaddlePoint f X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧ IsSaddlePointOn X Y f xStar yStar := by
  refine ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun x hxx y hyy ↦ ?_⟩,
    fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun x hxx y hyy ↦ ?_⟩⟩
  · exact (h x hxx y hyy).1.trans (h x hxx y hyy).2
  · exact ⟨h xStar hx y hyy, h x hxx yStar hy⟩

/-- Partial primal-dual gap $G^f_{B_1 \times B_2}(x, y) = \sup_{y' \in B_2} f(x, y') -
\inf_{x' \in B_1} f(x', y)$ in `EReal`, avoiding real `sSup`/`sInf`
totalization defaults on unbounded sets. -/
noncomputable def partialGap {H₁ H₂ : Type*} (f : H₁ → H₂ → ℝ)
    (B₁ : Set H₁) (B₂ : Set H₂) (x : H₁) (y : H₂) : EReal :=
  (⨆ y' ∈ B₂, (f x y' : EReal)) - (⨅ x' ∈ B₁, (f x' y : EReal))

/-- Definitional unfolding of `partialGap`. -/
theorem partialGap_def {H₁ H₂ : Type*} (f : H₁ → H₂ → ℝ) (B₁ : Set H₁) (B₂ : Set H₂) :
    partialGap f B₁ B₂ = fun x y ↦
      (⨆ y' ∈ B₂, (f x y' : EReal)) - (⨅ x' ∈ B₁, (f x' y : EReal)) :=
  (rfl)

/-- Pointwise evaluation formula for `partialGap`. -/
@[simp, grind =]
theorem partialGap_apply {H₁ H₂ : Type*} (f : H₁ → H₂ → ℝ) (B₁ : Set H₁) (B₂ : Set H₂)
    (x : H₁) (y : H₂) :
    partialGap f B₁ B₂ x y = (⨆ y' ∈ B₂, (f x y' : EReal)) - (⨅ x' ∈ B₁, (f x' y : EReal)) :=
  (rfl)

/-- Weak sequential cluster point of `(xSeq, ySeq)` in the product weak topology on `H₁ × H₂`. -/
def IsWeakSeqClusterPoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (xBar : H₁) (yBar : H₂) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun i ↦ toWeakSpace ℝ H₁ (xSeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₁ xBar)) ∧
    Tendsto (fun i ↦ toWeakSpace ℝ H₂ (ySeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₂ yBar))

/-- Definitional characterization of `IsWeakSeqClusterPoint`. -/
theorem isWeakSeqClusterPoint_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) (xBar : H₁) (yBar : H₂) :
    IsWeakSeqClusterPoint xSeq ySeq xBar yBar ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H₁ (xSeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₁ xBar)) ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H₂ (ySeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₂ yBar)) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsWeakSeqClusterPoint`. -/
@[simp, grind =]
theorem isWeakSeqClusterPoint_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} {xBar : H₁} {yBar : H₂} :
    IsWeakSeqClusterPoint xSeq ySeq xBar yBar ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H₁ (xSeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₁ xBar)) ∧
        Tendsto (fun i ↦ toWeakSpace ℝ H₂ (ySeq (φ i))) atTop (𝓝 (toWeakSpace ℝ H₂ yBar)) :=
  Iff.rfl

/-- Bilinear-coupled objective `⟪K x, y⟫ + (g x).toReal - (h y).toReal` on finite
representatives. -/
noncomputable def fBilinear {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (x : H₁) (y : H₂) : ℝ :=
  ⟪K x, y⟫_ℝ + (g x).toReal - (h y).toReal

/-- Definitional unfolding of `fBilinear`. -/
theorem fBilinear_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) :
    fBilinear K g h = fun x y ↦ ⟪K x, y⟫_ℝ + (g x).toReal - (h y).toReal :=
  (rfl)

/-- Pointwise evaluation formula for `fBilinear`. -/
@[simp, grind =]
theorem fBilinear_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (x : H₁) (y : H₂) :
    fBilinear K g h x y = ⟪K x, y⟫_ℝ + (g x).toReal - (h y).toReal :=
  (rfl)

/-- Saddle-point predicate for extended-real bilinear-coupled objective `f(x, y) = ⟪K x, y⟫ +
g(x) - h(y)` on `(X ∩ dom g) × (Y ∩ dom h)`, guarding `g(x)` and `h(y)` finiteness. -/
def IsBilinearSaddlePoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (X : Set H₁) (Y : Set H₂) (xStar : H₁) (yStar : H₂) : Prop :=
  xStar ∈ X ∧ yStar ∈ Y ∧ g xStar ≠ ⊤ ∧ g xStar ≠ ⊥ ∧ h yStar ≠ ⊤ ∧ h yStar ≠ ⊥ ∧
    ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
      fBilinear K g h xStar y ≤ fBilinear K g h xStar yStar ∧
        fBilinear K g h xStar yStar ≤ fBilinear K g h x yStar

/-- Definitional characterization of `IsBilinearSaddlePoint`. -/
theorem isBilinearSaddlePoint_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (X : Set H₁) (Y : Set H₂) (xStar : H₁) (yStar : H₂) :
    IsBilinearSaddlePoint K g h X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧ g xStar ≠ ⊤ ∧ g xStar ≠ ⊥ ∧ h yStar ≠ ⊤ ∧ h yStar ≠ ⊥ ∧
        ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
          fBilinear K g h xStar y ≤ fBilinear K g h xStar yStar ∧
            fBilinear K g h xStar yStar ≤ fBilinear K g h x yStar :=
  Iff.rfl

/-- Logical equivalence unfolding `IsBilinearSaddlePoint`. -/
@[simp, grind =]
theorem isBilinearSaddlePoint_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {xStar : H₁} {yStar : H₂} :
    IsBilinearSaddlePoint K g h X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧ g xStar ≠ ⊤ ∧ g xStar ≠ ⊥ ∧ h yStar ≠ ⊤ ∧ h yStar ≠ ⊥ ∧
        ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
          fBilinear K g h xStar y ≤ fBilinear K g h xStar yStar ∧
            fBilinear K g h xStar yStar ≤ fBilinear K g h x yStar :=
  Iff.rfl

end BasicDefs

/-! ### Section 3: Proximal subdifferential characterization (Erratum #1) and Fact 3.2 -/

section ProxSubdiffAndAbc

/-- **Counterexample (`\label{fact:proxsubdiff}`, `ccspp_proximity.tex:793-803`)**:
under all standing assumptions on `H = ℝ`, `X = [0, 1]`, `g ≡ 0`, the literal right-hand side
`(∀ x ∈ X, ⟪x̄ - p, x - p⟫ + g(p) ≤ g(x))` without the missing membership condition `p ∈ X` holds
for `x̄ = 2, p = 2`, whereas `prox_{g + ι_X}(2) = 1 ≠ 2`. -/
theorem not_fact_proxsubdiff_literal :
    ∃ (X : Set ℝ) (g : ℝ → EReal) (xBar p : ℝ),
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
        VariationalAnalysis.IsProperPotential (g + TauCeti.erealIndicator X) ∧
        Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ LowerSemicontinuous g ∧
        (∀ x ∈ X, ((⟪xBar - p, x - p⟫_ℝ : ℝ) : EReal) + g p ≤ g x) ∧
        p ≠ VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) 1 xBar := by
  refine ⟨Set.Icc 0 1, 0, 2, 2, ⟨0, by norm_num, by norm_num⟩, isClosed_Icc, convex_Icc 0 1,
    ?_, ?_, lowerSemicontinuous_const, fun x _ ↦ by simp, ?_⟩
  · refine ⟨fun z ↦ EReal.add_ne_bot_iff.mpr
        ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ z⟩, 0, by simp⟩
  · have hepi : {q : ℝ × ℝ | (0 : ℝ → EReal) q.1 ≤ q.2} = {q : ℝ × ℝ | 0 ≤ q.2} := by
      ext ⟨z, r⟩; simp [EReal.coe_nonneg]
    rw [hepi]
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
    nlinarith
  · have hprop : VariationalAnalysis.IsProperPotential
        (0 + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1)) :=
      ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ z⟩,
        0, by simp⟩
    have hconv : Convex ℝ {q : ℝ × ℝ |
        (0 + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1)) q.1 ≤ q.2} := by
      convert (TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_Icc (0 : ℝ) 1)) using 1
      ext ⟨z, r⟩; simp
    have hlsc : LowerSemicontinuous (0 + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1)) := by
      convert (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr
        (isClosed_Icc (a := (0 : ℝ)) (b := 1)))
      simp
    have hone : (1 : ℝ) = VariationalAnalysis.proximalOp
        (0 + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1)) 1 2 := by
      rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc zero_lt_one,
        TauCeti.mem_subdifferential_iff]
      refine ⟨by simp, by simp, fun x' ↦ ?_⟩
      by_cases hx' : x' ∈ Set.Icc (0 : ℝ) 1
      · simp only [Pi.add_apply, Pi.zero_apply,
          TauCeti.erealIndicator_of_mem (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num),
          TauCeti.erealIndicator_of_mem hx', add_zero, NNReal.coe_one, inv_one, one_smul,
          innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
        rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        nlinarith [hx'.2]
      · simp [TauCeti.erealIndicator_of_notMem hx']
    rw [← hone]
    norm_num

/-- **Repaired Fact 3.1**: for proper, convex, lsc `g : H → EReal`
and nonempty closed convex `X ⊆ H` with `IsProperPotential (g + ι_X)`, `p = prox_{g + ι_X}(xBar)`
holds if and only if `p ∈ X` and `∀ x ∈ X, ⟪xBar - p, x - p⟫ + g(p) ≤ g(x)`. -/
theorem eq_proximalOp_add_erealIndicator_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {g : H → EReal} (hg_bot : ∀ z, g z ≠ ⊥)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hdom : ∃ x₀ ∈ X, g x₀ ≠ ⊤) (xBar p : H) :
    p = VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) 1 xBar ↔
      p ∈ X ∧ ∀ x ∈ X, ((⟪xBar - p, x - p⟫_ℝ : ℝ) : EReal) + g p ≤ g x := by
  have hprop : VariationalAnalysis.IsProperPotential (g + TauCeti.erealIndicator X) := by
    refine ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hg_bot z, TauCeti.erealIndicator_ne_bot X z⟩, ?_⟩
    obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
    exact ⟨x₀, by simp [TauCeti.erealIndicator_of_mem hx₀, hx₀_top]⟩
  have hepi : Convex ℝ {q : H × ℝ | (g + TauCeti.erealIndicator X) q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply] at hq₁ hq₂ ⊢
    have hxq₁ : q₁.1 ∈ X := by
      by_contra hnot
      rw [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hg_bot q₁.1)] at hq₁
      exact EReal.coe_ne_top _ (top_le_iff.mp hq₁)
    have hxq₂ : q₂.1 ∈ X := by
      by_contra hnot
      rw [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hg_bot q₂.1)] at hq₂
      exact EReal.coe_ne_top _ (top_le_iff.mp hq₂)
    rw [TauCeti.erealIndicator_of_mem hxq₁, add_zero] at hq₁
    rw [TauCeti.erealIndicator_of_mem hxq₂, add_zero] at hq₂
    have hxsum : (a • q₁ + b • q₂).1 = a • q₁.1 + b • q₂.1 := by simp
    rw [hxsum, TauCeti.erealIndicator_of_mem (hX_conv hxq₁ hxq₂ ha hb hab), add_zero, ← hxsum]
    exact hg_conv hq₁ hq₂ ha hb hab
  have hlsc : LowerSemicontinuous (g + TauCeti.erealIndicator X) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top =>
      have huniv : (g + TauCeti.erealIndicator X) ⁻¹' Iic ⊤ = univ := by simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : (g + TauCeti.erealIndicator X) ⁻¹' Iic ⊥ = ∅ := by
        ext z; simp [hg_bot z]
      exact hempty ▸ isClosed_empty
    | coe r =>
      have hpre : (g + TauCeti.erealIndicator X) ⁻¹' Iic (r : EReal) =
          X ∩ g ⁻¹' Iic (r : EReal) := by
        ext z
        simp only [mem_preimage, mem_Iic, Pi.add_apply, mem_inter_iff]
        by_cases hz : z ∈ X
        · simp [hz]
        · simp [EReal.add_top_of_ne_bot (hg_bot z), hz]
      exact hpre ▸ hX_closed.inter (lowerSemicontinuous_iff_isClosed_preimage.mp hg_lsc r)
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc zero_lt_one,
    TauCeti.mem_subdifferential_iff]
  simp only [NNReal.coe_one, inv_one, one_smul, Pi.add_apply, innerₗ_apply_apply,
    real_inner_comm _ (xBar - p)]
  constructor
  · rintro ⟨_, hp_top, hle⟩
    have hpX : p ∈ X := by
      by_contra hnot
      exact hp_top
        (by simp [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hg_bot p)])
    refine ⟨hpX, fun x hx ↦ ?_⟩
    have hxle := hle x
    rw [TauCeti.erealIndicator_of_mem hpX, TauCeti.erealIndicator_of_mem hx, add_zero, add_zero,
      add_comm] at hxle
    exact hxle
  · rintro ⟨hpX, hle⟩
    obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
    have hgp_top : g p ≠ ⊤ := by
      intro hgp
      have hle0 := hle x₀ hx₀
      rw [hgp, EReal.coe_add_top] at hle0
      exact hx₀_top (top_le_iff.mp hle0)
    refine ⟨hprop.ne_bot p, by simp [TauCeti.erealIndicator_of_mem hpX, hgp_top], fun x ↦ ?_⟩
    by_cases hx : x ∈ X
    · rw [TauCeti.erealIndicator_of_mem hpX, TauCeti.erealIndicator_of_mem hx, add_zero, add_zero,
        add_comm]
      exact hle x hx
    · rw [TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hg_bot x)]
      exact le_top

/-- Constrained real-valued proximal variational inequality (`\label{fact:proxsubdiff}` for
`constrainedReal X u` and positive step size `τ > 0`), used throughout Section 3. -/
theorem eq_proximalOp_constrainedReal_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {u : H → ℝ} (hu_conv : ConvexOn ℝ X u) (hu_lsc : LowerSemicontinuousOn u X)
    {τ : ℝ≥0} (hτ : 0 < τ) (xBar p : H) :
    p = VariationalAnalysis.proximalOp (constrainedReal X u) τ xBar ↔
      p ∈ X ∧ ∀ x ∈ X, ⟪(τ : ℝ)⁻¹ • (xBar - p), x - p⟫_ℝ + u p ≤ u x := by
  obtain ⟨hprop, hepi, hlsc⟩ := constrainedReal_regularity hX_ne hX_closed hu_conv hu_lsc
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc hτ,
    TauCeti.mem_subdifferential_iff]
  simp only [innerₗ_apply_apply, real_inner_comm _ ((τ : ℝ)⁻¹ • (xBar - p))]
  constructor
  · rintro ⟨_, hp_top, hle⟩
    have hpX : p ∈ X := by
      by_contra hnot
      exact hp_top (constrainedReal_of_notMem u hnot)
    refine ⟨hpX, fun x hx ↦ ?_⟩
    have hlex := hle x
    rw [constrainedReal_of_mem u hpX, constrainedReal_of_mem u hx, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hlex
    linarith
  · rintro ⟨hpX, hle⟩
    refine ⟨constrainedReal_ne_bot X u p, by simp [hpX], fun x ↦ ?_⟩
    by_cases hx : x ∈ X
    · rw [constrainedReal_of_mem u hpX, constrainedReal_of_mem u hx, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith [hle x hx]
    · rw [constrainedReal_of_notMem u hx]
      exact le_top

/-- Equivalence between `p = proximalOp (constrainedReal X u) τ xBar` (`τ > 0`) and constrained
quadratic minimization `p ∈ X ∧ IsMinOn (fun x ↦ u x + ‖x - xBar‖ ^ 2 / (2 * τ)) X p`. -/
theorem eq_proximalOp_constrainedReal_iff_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {u : H → ℝ} (hu_conv : ConvexOn ℝ X u) (hu_lsc : LowerSemicontinuousOn u X)
    {τ : ℝ≥0} (hτ : 0 < τ) (xBar p : H) :
    p = VariationalAnalysis.proximalOp (constrainedReal X u) τ xBar ↔
      p ∈ X ∧ IsMinOn (fun x ↦ u x + ‖x - xBar‖ ^ 2 / (2 * (τ : ℝ))) X p := by
  obtain ⟨hprop, hepi, hlsc⟩ := constrainedReal_regularity hX_ne hX_closed hu_conv hu_lsc
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hrew (x : H) (hx : x ∈ X) :
      constrainedReal X u x +
          ((edist xBar x ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((u x + ‖x - xBar‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [constrainedReal_of_mem u hx, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xBar x,
      dist_eq_norm, norm_sub_rev, ← EReal.coe_add]
  constructor
  · intro hmin
    have hpX : p ∈ X := by
      by_contra hnot
      obtain ⟨x₀, hx₀⟩ := hX_ne
      have hle := hmin x₀
      rw [constrainedReal_of_notMem u hnot, EReal.top_add_of_ne_bot (by simp),
        hrew x₀ hx₀, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨hpX, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    have hlex := hmin x
    rw [hrew p hpX, hrew x hx, EReal.coe_le_coe_iff] at hlex
    exact hlex
  · rintro ⟨hpX, hmin⟩ x
    by_cases hx : x ∈ X
    · rw [hrew p hpX, hrew x hx, EReal.coe_le_coe_iff]
      exact isMinOn_iff.mp hmin x hx
    · rw [constrainedReal_of_notMem u hx, EReal.top_add_of_ne_bot (by simp)]
      exact le_top

/-- **Fact 3.2**: inner-product three-point identity
`⟪a - b, c - b⟫ = (‖a - b‖^2 + ‖c - b‖^2 - ‖c - a‖^2) / 2` in any real inner product space. -/
theorem inner_sub_eq_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) :
    ⟪a - b, c - b⟫_ℝ = (‖a - b‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a‖ ^ 2) / 2 := by
  have h : c - a = (c - b) - (a - b) := by abel
  rw [h, norm_sub_sq_real (c - b) (a - b), real_inner_comm (c - b) (a - b)]
  ring

end ProxSubdiffAndAbc

end Papers.arxiv_2305_17340
