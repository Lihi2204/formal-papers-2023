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
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.FirstOrder.OperatorSaddlePoint
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2305_17340.Algorithm
public import Papers.arxiv_2305_17340.Defs
public import Papers.arxiv_2305_17340.Section2
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Bilinear-Coupled APMM, Examples, and Cluster-Point Saddle-Point Lemma (`arXiv:2305.17340`, §4)

This module formalizes the first part of Section 4 of Hui Ouyang's *Alternating Proximity Mapping
Method for Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`): the bilinear-coupled
alternating proximity mapping method `IsBilinearApmmSeq`,
existence and domain-membership properties, equivalence with general `IsApmmSeq` and variational
and three-point norm bounds, quadratic and inequality-LP
examples (`\label{example:proximity}`, including a Case 1 counterexample and extended-box
projection repair for `\label{example:proximity:lp}`), and the cluster-point saddle-point lemma.

## Main declarations

* `IsBilinearApmmSeq`, `isBilinearApmmSeq_def`, `isBilinearApmmSeq_iff`,
  `exists_isBilinearApmmSeq`, `IsBilinearApmmSeq.mem_left`, `IsBilinearApmmSeq.mem_right`,
  `IsBilinearApmmSeq.mem_dom_succ`, `IsBilinearApmmSeq.apmmAvg_mem_dom_left`,
  `IsBilinearApmmSeq.apmmAvg_mem_dom_right`.
* `IsBilinearApmmSeq.subdifferential_y`, `IsBilinearApmmSeq.subdifferential_x`,
  `IsBilinearApmmSeq.variational_y`, `IsBilinearApmmSeq.variational_x`,
  `IsBilinearApmmSeq.norm_sq_le_y`, `IsBilinearApmmSeq.norm_sq_le_x`,
  `IsBilinearApmmSeq.norm_sq_le`, `lemma_algorithmsymplity_iff_isApmmSeq`.
* `example_proximity_x2_y2`,
  `not_example_proximity_lp_literal`, `example_proximity_lp_repaired`.
* `IsBilinearApmmSeq.isBilinearSaddlePoint_of_subseq_tendsto`,
  `IsBilinearApmmSeq.isBilinearSaddlePoint_of_mapClusterPt`.

## Source correspondence

* `ccspp_proximity.tex` (lines 1173–1436): `\label{eq:lemma:algorithmsymplity}`,
  `\label{lemma:clustersaddle-point}`.

## Formalization Notes

* `\label{example:proximity:lp}` (`ccspp_proximity.tex:1346`): the source writes the unprojected
  dual update `y^{k+1} = y^k + \sigma_k A \bar{x}^k - \sigma_k b` without projecting onto
  `Y = \mathbf{R}^m_+`; see `not_example_proximity_lp_literal` and `example_proximity_lp_repaired`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

/-! ### Bilinear APMM sequence predicate, existence, and domain membership -/

section BilinearApmmScheme

/-- Bilinear-coupled alternating proximity mapping method (APMM) iterate sequence predicate:
starting from `(x^0, y^0) ∈ X × Y`, `y^{k+1}` is the proximal step on `h + \iota_Y` at
`y^k + \sigma_k K \bar{x}^k` with step `\sigma_k`, and `x^{k+1}` is the proximal step on
`g + \iota_X` at `x^k - \tau_k K^* \bar{y}^{k+1}` with step `\tau_k`. -/
def IsBilinearApmmSeq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (X : Set H₁) (Y : Set H₂) (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) : Prop :=
  xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
    ySeq (k + 1) = VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
      (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) ∧
    xSeq (k + 1) = VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) (τ k)
      (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1)))

/-- Definitional characterization of `IsBilinearApmmSeq`. -/
theorem isBilinearApmmSeq_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (X : Set H₁) (Y : Set H₂) (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
    (xSeq : ℕ → H₁) (ySeq : ℕ → H₂) :
    IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq ↔
      xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
        ySeq (k + 1) = VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
          (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) ∧
        xSeq (k + 1) = VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) (τ k)
          (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsBilinearApmmSeq`. -/
@[simp, grind =]
theorem isBilinearApmmSeq_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} :
    IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq ↔
      xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ ∀ k : ℕ,
        ySeq (k + 1) = VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
          (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) ∧
        xSeq (k + 1) = VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) (τ k)
          (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) :=
  Iff.rfl

/-- Existence of a bilinear APMM sequence `(xSeq, ySeq)` starting at any `(x₀, y₀) ∈ X × Y`. -/
theorem exists_isBilinearApmmSeq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (X : Set H₁) (Y : Set H₂) (τ σ : ℕ → ℝ≥0) (α : ℤ → ℝ) (β : ℕ → ℝ)
    {x₀ : H₁} {y₀ : H₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    ∃ xSeq ySeq, xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧
      IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq := by
  let step : ℕ → (H₁ × H₁) × (H₂ × H₂) → (H₁ × H₁) × (H₂ × H₂) := fun k st ↦
    let yNext := VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
      (st.2.1 + (σ k : ℝ) • K st.1.2)
    let yBarNext := yNext + β k • (yNext - st.2.1)
    let xNext := VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) (τ k)
      (st.1.1 - (τ k : ℝ) • K.adjoint yBarNext)
    ((xNext, xNext + α (k : ℤ) • (xNext - st.1.1)), (yNext, yBarNext))
  let z : ℕ → (H₁ × H₁) × (H₂ × H₂) := Nat.rec ((x₀, x₀), (y₀, y₀)) step
  let xSeq : ℕ → H₁ := fun k ↦ (z k).1.1
  let ySeq : ℕ → H₂ := fun k ↦ (z k).2.1
  have hbar : ∀ k, (z k).1.2 = apmmXBar xSeq α k ∧ (z k).2.2 = apmmYBar ySeq β k := fun k ↦ by
    cases k with
    | zero => exact ⟨(apmmXBar_zero xSeq α).symm, (apmmYBar_zero ySeq β).symm⟩
    | succ m => exact ⟨(apmmXBar_succ xSeq α m).symm, (apmmYBar_succ ySeq β m).symm⟩
  refine ⟨xSeq, ySeq, rfl, rfl, isBilinearApmmSeq_iff.mpr ⟨hx₀, hy₀, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · have hxbar := (hbar k).1
    change (step k (z k)).2.1 = _; dsimp only [step]; rw [hxbar]
  · have hybar := (hbar (k + 1)).2
    change (step k (z k)).1.1 = _; dsimp only [step]
    have hybar' : (z (k + 1)).2.2 =
        VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
          ((z k).2.1 + (σ k : ℝ) • K (z k).1.2) +
        β k • (VariationalAnalysis.proximalOp (h + TauCeti.erealIndicator Y) (σ k)
          ((z k).2.1 + (σ k : ℝ) • K (z k).1.2) - (z k).2.1) := rfl
    rw [← hybar', hybar]

private lemma add_erealIndicator_regularity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {g : H → EReal} (hg_bot : ∀ z, g z ≠ ⊥)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hdom : ∃ x₀ ∈ X, g x₀ ≠ ⊤) :
    VariationalAnalysis.IsProperPotential (g + TauCeti.erealIndicator X) ∧
      Convex ℝ {q : H × ℝ | (g + TauCeti.erealIndicator X) q.1 ≤ q.2} ∧
      LowerSemicontinuous (g + TauCeti.erealIndicator X) := by
  refine ⟨⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hg_bot z, TauCeti.erealIndicator_ne_bot X z⟩, ?_⟩,
    ?_, ?_⟩
  · obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
    exact ⟨x₀, by simp [TauCeti.erealIndicator_of_mem hx₀, hx₀_top]⟩
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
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
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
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

private lemma mem_dom_of_proximalOp_add_erealIndicator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {g : H → EReal} (hg_bot : ∀ z, g z ≠ ⊥)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hdom : ∃ x₀ ∈ X, g x₀ ≠ ⊤) {τ : ℝ≥0} (hτ : 0 < τ) (z : H) :
    let p := VariationalAnalysis.proximalOp (g + TauCeti.erealIndicator X) τ z
    p ∈ X ∧ g p ≠ ⊤ ∧ g p ≠ ⊥ := by
  intro p
  obtain ⟨hprop, hepi, hlsc⟩ :=
    add_erealIndicator_regularity hX_closed hX_conv hg_bot hg_conv hg_lsc hdom
  have hp_top : (g + TauCeti.erealIndicator X) p ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hprop hepi hlsc hτ z
  have hpX : p ∈ X := by
    by_contra hnot
    exact hp_top
      (by simp [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hg_bot p)])
  have hgp_top : g p ≠ ⊤ := by
    intro hgt; exact hp_top (by simp [TauCeti.erealIndicator_of_mem hpX, hgt])
  exact ⟨hpX, hgp_top, hg_bot p⟩

section DomainMembership

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
  {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
  {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}

/-- Every successor primal iterate `xSeq (k + 1)` lies in `X ∩ dom g`. -/
theorem IsBilinearApmmSeq.mem_dom_succ_left
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    xSeq (k + 1) ∈ X ∧ g (xSeq (k + 1)) ≠ ⊤ ∧ g (xSeq (k + 1)) ≠ ⊥ := by
  rw [(hseq.2.2 k).2]
  exact mem_dom_of_proximalOp_add_erealIndicator
    hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom (hτ k) _

/-- Every successor dual iterate `ySeq (k + 1)` lies in `Y ∩ dom h`. -/
theorem IsBilinearApmmSeq.mem_dom_succ_right
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ySeq (k + 1) ∈ Y ∧ h (ySeq (k + 1)) ≠ ⊤ ∧ h (ySeq (k + 1)) ≠ ⊥ := by
  rw [(hseq.2.2 k).1]
  exact mem_dom_of_proximalOp_add_erealIndicator
    hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom (hσ k) _

/-- Every successor iterate pair `(xSeq (k + 1), ySeq (k + 1))` lands in
`(X ∩ dom g) × (Y ∩ dom h)`, even when `(xSeq 0, ySeq 0)` only lies in `X × Y`. -/
theorem IsBilinearApmmSeq.mem_dom_succ
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    (ySeq (k + 1) ∈ Y ∧ h (ySeq (k + 1)) ≠ ⊤ ∧ h (ySeq (k + 1)) ≠ ⊥) ∧
      (xSeq (k + 1) ∈ X ∧ g (xSeq (k + 1)) ≠ ⊤ ∧ g (xSeq (k + 1)) ≠ ⊥) :=
  ⟨hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k,
    hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k⟩

/-- Every primal iterate `xSeq k` of a bilinear APMM sequence remains in `X`. -/
theorem IsBilinearApmmSeq.mem_left
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    xSeq k ∈ X := by
  cases k with
  | zero => exact hseq.1
  | succ m =>
    exact (hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ m).1

/-- Every dual iterate `ySeq k` of a bilinear APMM sequence remains in `Y`. -/
theorem IsBilinearApmmSeq.mem_right
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ySeq k ∈ Y := by
  cases k with
  | zero => exact hseq.2.1
  | succ m =>
    exact (hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ m).1

/-- Every primal Cesàro average `apmmAvg xSeq k` lies in `X ∩ dom g`. -/
theorem IsBilinearApmmSeq.apmmAvg_mem_dom_left
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    apmmAvg xSeq k ∈ X ∧ g (apmmAvg xSeq k) ≠ ⊤ ∧ g (apmmAvg xSeq k) ≠ ⊥ := by
  let s' : ℕ → H₁ := fun i ↦ Nat.casesOn i (xSeq 1) (fun j ↦ xSeq (j + 1))
  have hs' : ∀ i, s' i ∈ X ∩ {x : H₁ | g x ≠ ⊤} := fun i ↦ by
    cases i with
    | zero =>
      have h0 := hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ 0
      exact ⟨h0.1, h0.2.1⟩
    | succ j =>
      have hj := hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ j
      exact ⟨hj.1, hj.2.1⟩
  have hmem := apmmAvg_mem_convex hs' (hX_conv.inter (TauCeti.convex_setOf_ne_top hg_conv)) k
  have heq : apmmAvg s' k = apmmAvg xSeq k := by simp only [apmmAvg_apply]; rfl
  rw [heq] at hmem
  exact ⟨hmem.1, hmem.2, hg_bot (apmmAvg xSeq k)⟩

/-- Every dual Cesàro average `apmmAvg ySeq k` lies in `Y ∩ dom h`. -/
theorem IsBilinearApmmSeq.apmmAvg_mem_dom_right
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    apmmAvg ySeq k ∈ Y ∧ h (apmmAvg ySeq k) ≠ ⊤ ∧ h (apmmAvg ySeq k) ≠ ⊥ := by
  let s' : ℕ → H₂ := fun i ↦ Nat.casesOn i (ySeq 1) (fun j ↦ ySeq (j + 1))
  have hs' : ∀ i, s' i ∈ Y ∩ {y : H₂ | h y ≠ ⊤} := fun i ↦ by
    cases i with
    | zero =>
      have h0 := hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ 0
      exact ⟨h0.1, h0.2.1⟩
    | succ j =>
      have hj := hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ j
      exact ⟨hj.1, hj.2.1⟩
  have hmem := apmmAvg_mem_convex hs' (hY_conv.inter (TauCeti.convex_setOf_ne_top hh_conv)) k
  have heq : apmmAvg s' k = apmmAvg ySeq k := by simp only [apmmAvg_apply]; rfl
  rw [heq] at hmem
  exact ⟨hmem.1, hmem.2, hh_bot (apmmAvg ySeq k)⟩

end DomainMembership

end BilinearApmmScheme

/-! ### Lemma 4.1: subdifferential and norm inequalities -/

section Lemma41

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
  {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
  {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}

/-- Dual subdifferential inclusion at `ySeq (k + 1)`. -/
theorem IsBilinearApmmSeq.subdifferential_y
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    K (apmmXBar xSeq α k) + (σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)) ∈
      TauCeti.subdifferential (innerₗ H₂) (h + TauCeti.erealIndicator Y) (ySeq (k + 1)) := by
  obtain ⟨hprop, hepi, hlsc⟩ :=
    add_erealIndicator_regularity hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hprop hepi hlsc
    (hσ k) (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k))
  rw [← (hseq.2.2 k).1] at hsub
  have hσ_ne : (σ k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hσ k)).ne'
  have hvec : (σ k : ℝ)⁻¹ • ((ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) - ySeq (k + 1)) =
      K (apmmXBar xSeq α k) + (σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)) := by
    rw [show (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) - ySeq (k + 1) =
        (σ k : ℝ) • K (apmmXBar xSeq α k) + (ySeq k - ySeq (k + 1)) by abel,
      smul_add, inv_smul_smul₀ hσ_ne]
  rwa [hvec] at hsub

/-- Primal subdifferential inclusion at `xSeq (k + 1)`. -/
theorem IsBilinearApmmSeq.subdifferential_x
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    -K.adjoint (apmmYBar ySeq β (k + 1)) + (τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)) ∈
      TauCeti.subdifferential (innerₗ H₁) (g + TauCeti.erealIndicator X) (xSeq (k + 1)) := by
  obtain ⟨hprop, hepi, hlsc⟩ :=
    add_erealIndicator_regularity hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hprop hepi hlsc
    (hτ k) (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1)))
  rw [← (hseq.2.2 k).2] at hsub
  have hτ_ne : (τ k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hτ k)).ne'
  have hvec : (τ k : ℝ)⁻¹ • ((xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) -
      xSeq (k + 1)) =
      -K.adjoint (apmmYBar ySeq β (k + 1)) + (τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)) := by
    rw [show (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) - xSeq (k + 1) =
        -((τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) + (xSeq k - xSeq (k + 1)) by abel,
      smul_add, smul_neg, inv_smul_smul₀ hτ_ne]
  rwa [hvec] at hsub

/-- Dual variational inequality for `ySeq (k + 1)`. -/
theorem IsBilinearApmmSeq.variational_y
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ y ∈ Y, h y ≠ ⊤ →
      ⟪(σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)) + K (apmmXBar xSeq α k), y - ySeq (k + 1)⟫_ℝ +
        (h (ySeq (k + 1))).toReal ≤ (h y).toReal := by
  intro y hy hy_top
  have hy_mem :=
    (hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k).1
  have hsub := hseq.subdifferential_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k
  have hyI_top : (h + TauCeti.erealIndicator Y) y ≠ ⊤ := by
    simpa [Pi.add_apply, TauCeti.erealIndicator_of_mem hy] using hy_top
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsub hyI_top
  simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hy_mem,
    TauCeti.erealIndicator_of_mem hy, add_zero, innerₗ_apply_apply] at hle
  rw [real_inner_comm, add_comm (K (apmmXBar xSeq α k))] at hle
  linarith

/-- Primal variational inequality for `xSeq (k + 1)`. -/
theorem IsBilinearApmmSeq.variational_x
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ x ∈ X, g x ≠ ⊤ →
      ⟪(τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)) - K.adjoint (apmmYBar ySeq β (k + 1)),
        x - xSeq (k + 1)⟫_ℝ + (g (xSeq (k + 1))).toReal ≤ (g x).toReal := by
  intro x hx hx_top
  have hx_mem :=
    (hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k).1
  have hsub := hseq.subdifferential_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k
  have hxI_top : (g + TauCeti.erealIndicator X) x ≠ ⊤ := by
    simpa [Pi.add_apply, TauCeti.erealIndicator_of_mem hx] using hx_top
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hsub hxI_top
  simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hx_mem,
    TauCeti.erealIndicator_of_mem hx, add_zero, innerₗ_apply_apply] at hle
  rw [real_inner_comm, add_comm (-K.adjoint (apmmYBar ySeq β (k + 1))), ← sub_eq_add_neg] at hle
  linarith

/-- Bilinear dual three-point norm inequality. -/
theorem IsBilinearApmmSeq.norm_sq_le_y
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hσ : ∀ k, 0 < σ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ y ∈ Y, h y ≠ ⊤ →
      (1 / (2 * (σ k : ℝ))) *
            (‖ySeq k - ySeq (k + 1)‖ ^ 2 + ‖y - ySeq (k + 1)‖ ^ 2 - ‖y - ySeq k‖ ^ 2) +
          fBilinear K g h (xSeq (k + 1)) y - fBilinear K g h (xSeq (k + 1)) (ySeq (k + 1)) +
          ⟪K (xSeq (k + 1) - apmmXBar xSeq α k), ySeq (k + 1) - y⟫_ℝ ≤ 0 := by
  intro y hy hy_top
  have hvar := hseq.variational_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k y hy hy_top
  rw [inner_add_left, real_inner_smul_left, inner_sub_eq_half_norm_sq,
    show ∀ a b : ℝ, a⁻¹ * (b / 2) = 1 / (2 * a) * b from fun a b ↦ by ring] at hvar
  have hid : fBilinear K g h (xSeq (k + 1)) y - fBilinear K g h (xSeq (k + 1)) (ySeq (k + 1)) +
      ⟪K (xSeq (k + 1) - apmmXBar xSeq α k), ySeq (k + 1) - y⟫_ℝ =
      ⟪K (apmmXBar xSeq α k), y - ySeq (k + 1)⟫_ℝ + (h (ySeq (k + 1))).toReal - (h y).toReal := by
    simp only [fBilinear_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

/-- Bilinear primal three-point norm inequality. -/
theorem IsBilinearApmmSeq.norm_sq_le_x
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ) :
    ∀ x ∈ X, g x ≠ ⊤ →
      (1 / (2 * (τ k : ℝ))) *
            (‖xSeq k - xSeq (k + 1)‖ ^ 2 + ‖x - xSeq (k + 1)‖ ^ 2 - ‖x - xSeq k‖ ^ 2) +
          fBilinear K g h (xSeq (k + 1)) (ySeq (k + 1)) - fBilinear K g h x (ySeq (k + 1)) -
          ⟪K (xSeq (k + 1) - x), ySeq (k + 1) - apmmYBar ySeq β (k + 1)⟫_ℝ ≤ 0 := by
  intro x hx hx_top
  have hvar := hseq.variational_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k x hx hx_top
  rw [inner_sub_left, real_inner_smul_left, inner_sub_eq_half_norm_sq,
    show ∀ a b : ℝ, a⁻¹ * (b / 2) = 1 / (2 * a) * b from fun a b ↦ by ring,
    K.adjoint_inner_left] at hvar
  have hid : fBilinear K g h (xSeq (k + 1)) (ySeq (k + 1)) - fBilinear K g h x (ySeq (k + 1)) -
      ⟪K (xSeq (k + 1) - x), ySeq (k + 1) - apmmYBar ySeq β (k + 1)⟫_ℝ =
      -⟪apmmYBar ySeq β (k + 1), K (x - xSeq (k + 1))⟫_ℝ +
        (g (xSeq (k + 1))).toReal - (g x).toReal := by
    rw [show ⟪apmmYBar ySeq β (k + 1), K (x - xSeq (k + 1))⟫_ℝ =
      ⟪K (x - xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ from real_inner_comm _ _]
    simp only [fBilinear_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

/-- Combined single-step bilinear three-point norm inequality. -/
theorem IsBilinearApmmSeq.norm_sq_le
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) (k : ℕ)
    {x : H₁} {y : H₂} (hx : x ∈ X) (hx_top : g x ≠ ⊤) (hy : y ∈ Y) (hy_top : h y ≠ ⊤) :
    (1 / (2 * (σ k : ℝ))) *
          (‖ySeq k - ySeq (k + 1)‖ ^ 2 + ‖y - ySeq (k + 1)‖ ^ 2 - ‖y - ySeq k‖ ^ 2) +
        (1 / (2 * (τ k : ℝ))) *
          (‖xSeq k - xSeq (k + 1)‖ ^ 2 + ‖x - xSeq (k + 1)‖ ^ 2 - ‖x - xSeq k‖ ^ 2) +
        fBilinear K g h (xSeq (k + 1)) y - fBilinear K g h x (ySeq (k + 1)) +
        ⟪K (xSeq (k + 1) - apmmXBar xSeq α k), ySeq (k + 1) - y⟫_ℝ -
        ⟪K (xSeq (k + 1) - x), ySeq (k + 1) - apmmYBar ySeq β (k + 1)⟫_ℝ ≤ 0 := by
  have hy_le := hseq.norm_sq_le_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k y hy hy_top
  have hx_le := hseq.norm_sq_le_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k x hx hx_top
  linarith

private lemma convexOn_and_lscOn_toReal_of_regular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} (hX_conv : Convex ℝ X)
    {g : H → EReal} (hg_bot : ∀ z, g z ≠ ⊥)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_fin : ∀ x ∈ X, g x ≠ ⊤) :
    ConvexOn ℝ X (fun x ↦ (g x).toReal) ∧ LowerSemicontinuousOn (fun x ↦ (g x).toReal) X := by
  refine ⟨(TauCeti.convexOn_toReal hg_conv hg_bot).subset (fun x hx ↦ hg_fin x hx) hX_conv,
    lowerSemicontinuousOn_iff_preimage_Iic.mpr fun r ↦ ⟨g ⁻¹' Iic (r : EReal),
      lowerSemicontinuous_iff_isClosed_preimage.mp hg_lsc r, ?_⟩⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Iic]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [← EReal.coe_toReal (hg_fin x hx) (hg_bot x), EReal.coe_le_coe_iff]
    exact hle
  · rw [← EReal.coe_toReal (hg_fin x hx) (hg_bot x), EReal.coe_le_coe_iff] at hle
    exact hle

/-- **Lemma 4.1**: when `g` is finite on `X` and `h` is
finite on `Y` (under standing nonempty closed convex proper lsc assumptions and positive step
sizes), the general APMM iterate scheme `IsApmmSeq (fBilinear K g h)` is equivalent to the
bilinear-coupled APMM iterate scheme `IsBilinearApmmSeq K g h`. -/
theorem lemma_algorithmsymplity_iff_isApmmSeq
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ x, g x ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hg_fin : ∀ x ∈ X, g x ≠ ⊤)
    (hh_bot : ∀ y, h y ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hh_fin : ∀ y ∈ Y, h y ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k) :
    IsApmmSeq (fBilinear K g h) X Y τ σ α β xSeq ySeq ↔
      IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤ := ⟨x₀, hx₀, hg_fin x₀ hx₀⟩
  have hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤ := ⟨y₀, hy₀, hh_fin y₀ hy₀⟩
  obtain ⟨hg_real_conv, hg_real_lsc⟩ :=
    convexOn_and_lscOn_toReal_of_regular hX_conv hg_bot hg_conv hg_lsc hg_fin
  obtain ⟨hh_real_conv, hh_real_lsc⟩ :=
    convexOn_and_lscOn_toReal_of_regular hY_conv hh_bot hh_conv hh_lsc hh_fin
  have hf_x : ∀ y : H₂, ConvexOn ℝ X (fun x ↦ fBilinear K g h x y) ∧
      LowerSemicontinuousOn (fun x ↦ fBilinear K g h x y) X := fun y ↦ by
    refine ⟨⟨hX_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩, ?_⟩
    · have hgle := hg_real_conv.2 hx₁ hx₂ ha hb hab
      simp only [fBilinear_apply, map_add, map_smul, inner_add_left,
        real_inner_smul_left, smul_eq_mul] at hgle ⊢
      have hlin : a * ⟪K x₁, y⟫_ℝ + b * ⟪K x₂, y⟫_ℝ - (a + b) * (h y).toReal =
          a * ⟪K x₁, y⟫_ℝ + b * ⟪K x₂, y⟫_ℝ - (h y).toReal := by rw [hab, one_mul]
      nlinarith
    · have hcont : ContinuousOn (fun x : H₁ ↦ ⟪K x, y⟫_ℝ - (h y).toReal) X :=
        ((K.continuous.inner continuous_const).sub continuous_const).continuousOn
      simpa only [fBilinear_apply, add_sub_right_comm] using
        hcont.lowerSemicontinuousOn.add hg_real_lsc
  have hf_y : ∀ x : H₁, ConcaveOn ℝ Y (fun y ↦ fBilinear K g h x y) ∧
      LowerSemicontinuousOn (fun y ↦ -fBilinear K g h x y) Y := fun x ↦ by
    refine ⟨⟨hY_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩, ?_⟩
    · have hhle := hh_real_conv.2 hy₁ hy₂ ha hb hab
      simp only [fBilinear_apply, inner_add_right,
        real_inner_smul_right, smul_eq_mul] at hhle ⊢
      have hlin : a * ⟪K x, y₁⟫_ℝ + b * ⟪K x, y₂⟫_ℝ + (a + b) * (g x).toReal =
          a * ⟪K x, y₁⟫_ℝ + b * ⟪K x, y₂⟫_ℝ + (g x).toReal := by rw [hab, one_mul]
      nlinarith
    · have hcont : ContinuousOn (fun y : H₂ ↦ -⟪K x, y⟫_ℝ - (g x).toReal) Y :=
        ((continuous_const.inner continuous_id).neg.sub continuous_const).continuousOn
      have hrew : (fun y : H₂ ↦ -fBilinear K g h x y) =
          fun y ↦ (-⟪K x, y⟫_ℝ - (g x).toReal) + (h y).toReal := by
        ext y; simp only [fBilinear_apply]; ring
      rw [hrew]
      exact hcont.lowerSemicontinuousOn.add hh_real_lsc
  obtain ⟨hprop_x, hepi_x, hlsc_x⟩ :=
    add_erealIndicator_regularity hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom
  obtain ⟨hprop_y, hepi_y, hlsc_y⟩ :=
    add_erealIndicator_regularity hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom
  rw [isApmmSeq_iff_variational hX_closed hY_closed hf_x hf_y hτ hσ, isBilinearApmmSeq_iff]
  refine ⟨fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hx0, hy0, hstep⟩ ↦ ⟨hx0, hy0, fun k ↦ ?_⟩⟩
  · obtain ⟨hy_mem, hyvar, _, _⟩ := hstep k
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop_y hepi_y hlsc_y
      (hσ k), TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hh_bot _, TauCeti.erealIndicator_ne_bot _ _⟩,
      by simp [TauCeti.erealIndicator_of_mem hy_mem, hh_fin _ hy_mem], fun y ↦ ?_⟩
    by_cases hy : y ∈ Y
    · rw [Pi.add_apply, Pi.add_apply, TauCeti.erealIndicator_of_mem hy_mem,
        TauCeti.erealIndicator_of_mem hy, add_zero, add_zero,
        ← EReal.coe_toReal (hh_fin _ hy_mem) (hh_bot _),
        ← EReal.coe_toReal (hh_fin y hy) (hh_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hvar_y := hyvar y hy
      simp only [fBilinear_apply, innerₗ_apply_apply] at hvar_y ⊢
      have hσ_ne : (σ k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hσ k)).ne'
      have hinner : ⟪y - ySeq (k + 1),
          (σ k : ℝ)⁻¹ • ((ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) - ySeq (k + 1))⟫_ℝ =
          ⟪(σ k : ℝ)⁻¹ • (ySeq k - ySeq (k + 1)), y - ySeq (k + 1)⟫_ℝ +
            ⟪K (apmmXBar xSeq α k), y - ySeq (k + 1)⟫_ℝ := by
        rw [show (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) - ySeq (k + 1) =
            (σ k : ℝ) • K (apmmXBar xSeq α k) + (ySeq k - ySeq (k + 1)) by abel,
          smul_add, inv_smul_smul₀ hσ_ne, real_inner_comm, inner_add_left, add_comm]
      rw [hinner]
      have hlin_k : ⟪K (apmmXBar xSeq α k), y - ySeq (k + 1)⟫_ℝ =
          ⟪K (apmmXBar xSeq α k), y⟫_ℝ - ⟪K (apmmXBar xSeq α k), ySeq (k + 1)⟫_ℝ :=
        inner_sub_right _ _ _
      linarith
    · simp [TauCeti.erealIndicator_of_notMem hy, EReal.add_top_of_ne_bot (hh_bot y)]
  · obtain ⟨_, _, hx_mem, hxvar⟩ := hstep k
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop_x hepi_x hlsc_x
      (hτ k), TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hg_bot _, TauCeti.erealIndicator_ne_bot _ _⟩,
      by simp [TauCeti.erealIndicator_of_mem hx_mem, hg_fin _ hx_mem], fun x ↦ ?_⟩
    by_cases hx : x ∈ X
    · rw [Pi.add_apply, Pi.add_apply, TauCeti.erealIndicator_of_mem hx_mem,
        TauCeti.erealIndicator_of_mem hx, add_zero, add_zero,
        ← EReal.coe_toReal (hg_fin _ hx_mem) (hg_bot _),
        ← EReal.coe_toReal (hg_fin x hx) (hg_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hvar_x := hxvar x hx
      simp only [fBilinear_apply, innerₗ_apply_apply] at hvar_x ⊢
      have hτ_ne : (τ k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hτ k)).ne'
      have hinner : ⟪x - xSeq (k + 1),
          (τ k : ℝ)⁻¹ •
            ((xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) - xSeq (k + 1))⟫_ℝ =
          ⟪(τ k : ℝ)⁻¹ • (xSeq k - xSeq (k + 1)), x - xSeq (k + 1)⟫_ℝ -
            ⟪K (x - xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ := by
        rw [show (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) - xSeq (k + 1) =
            -((τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) + (xSeq k - xSeq (k + 1)) by abel,
          smul_add, smul_neg, inv_smul_smul₀ hτ_ne, real_inner_comm, inner_add_left,
          inner_neg_left, K.adjoint_inner_left,
          show ⟪apmmYBar ySeq β (k + 1), K (x - xSeq (k + 1))⟫_ℝ =
            ⟪K (x - xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ from real_inner_comm _ _]
        ring
      rw [hinner]
      have hlin_k : ⟪K (x - xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ =
          ⟪K x, apmmYBar ySeq β (k + 1)⟫_ℝ - ⟪K (xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ := by
        rw [map_sub, inner_sub_left]
      linarith
    · simp [TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hg_bot x)]
  · have hseq' : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq :=
      isBilinearApmmSeq_iff.mpr ⟨hx0, hy0, hstep⟩
    have hy_mem :=
      (hseq'.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k).1
    have hx_mem :=
      (hseq'.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k).1
    have hyvar := hseq'.variational_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ k
    have hxvar := hseq'.variational_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ k
    refine ⟨hy_mem, fun y hy ↦ ?_, hx_mem, fun x hx ↦ ?_⟩
    · have hle := hyvar y hy (hh_fin y hy)
      simp only [fBilinear_apply]
      rw [inner_add_left, inner_sub_right (K (apmmXBar xSeq α k)) y (ySeq (k + 1))] at hle
      linarith
    · have hle := hxvar x hx (hg_fin x hx)
      simp only [fBilinear_apply]
      rw [inner_sub_left, K.adjoint_inner_left,
        show ⟪apmmYBar ySeq β (k + 1), K (x - xSeq (k + 1))⟫_ℝ =
          ⟪K (x - xSeq (k + 1)), apmmYBar ySeq β (k + 1)⟫_ℝ from real_inner_comm _ _,
        map_sub, inner_sub_left] at hle
      linarith

end Lemma41

/-! ### Example 4.2: quadratic and inequality-LP instances -/

section ExampleProximity

private lemma proximalOp_sq_add_erealIndicator_univ {τ : ℝ≥0} (hτ : 0 < τ) (u : ℝ) :
    VariationalAnalysis.proximalOp
      ((fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) + TauCeti.erealIndicator Set.univ) τ u =
      (1 + 2 * (τ : ℝ))⁻¹ * u := by
  have heq : (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) + TauCeti.erealIndicator Set.univ =
      fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) := by
    ext x; simp
  rw [heq]
  have hprop : VariationalAnalysis.IsProperPotential (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {q : ℝ × ℝ | ((q.1 ^ 2 : ℝ) : EReal) ≤ q.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp₁ hp₂ ⊢
    have hdiff : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
        a * b * (p₁.1 - p₂.1) ^ 2 := by
      linear_combination (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) * hab.symm
    nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb]
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc hτ,
    TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hden : 0 < 1 + 2 * (τ : ℝ) := by linarith
  intro x
  have hslope : (τ : ℝ)⁻¹ * (u - (1 + 2 * (τ : ℝ))⁻¹ * u) =
      2 * ((1 + 2 * (τ : ℝ))⁻¹ * u) := by
    field_simp [hden.ne', hτ_pos.ne']
    ring
  rw [hslope]
  nlinarith [sq_nonneg (x - (1 + 2 * (τ : ℝ))⁻¹ * u)]

/-- **Example 4.2(i)**: for $f(x, y) = x^2 - y^2$ on
$\mathbb{R} \times \mathbb{R}$ ($K = 0$, $X = Y = \mathbb{R}$, $g(x) = x^2$, $h(y) = y^2$) and
positive step sizes $(\tau_k), (\sigma_k)$, the bilinear APMM scheme reduces to
$y^{k+1} = (1 + 2\sigma_k)^{-1} y^k$ and $x^{k+1} = (1 + 2\tau_k)^{-1} x^k$. -/
theorem example_proximity_x2_y2 {τ σ : ℕ → ℝ≥0} (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (α : ℤ → ℝ) (β : ℕ → ℝ) (xSeq ySeq : ℕ → ℝ) :
    IsBilinearApmmSeq (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal))
        (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) Set.univ Set.univ τ σ α β xSeq ySeq ↔
      ∀ k : ℕ, ySeq (k + 1) = (1 + 2 * (σ k : ℝ))⁻¹ * ySeq k ∧
        xSeq (k + 1) = (1 + 2 * (τ k : ℝ))⁻¹ * xSeq k := by
  rw [isBilinearApmmSeq_iff]
  simp only [mem_univ, true_and, zero_apply, smul_zero, add_zero, map_zero, sub_zero]
  refine forall_congr' fun k ↦ ?_
  rw [proximalOp_sq_add_erealIndicator_univ (hσ k) (ySeq k),
    proximalOp_sq_add_erealIndicator_univ (hτ k) (xSeq k)]

/-- **Counterexample (`\label{example:proximity:lp}`, `ccspp_proximity.tex:1346`)**:
for the inequality-form LP Lagrangian $f(x, y) = y^T A x + c^T x - b^T y$ on
$\mathbb{R}^1 \times \mathbb{R}^1_+$ with $A = I$, $b = (1)$, $c = (0)$, $x^0 = 0$, $y^0 = 0$,
and $\sigma_0 = \tau_0 = 1$, the source's unprojected update
$y^0 + \sigma_0 A \bar{x}^0 - \sigma_0 b = (-1)$ leaves $Y = \mathbb{R}^1_+$ and differs from
the actual proximal update $\mathrm{prox}_{\sigma_0 (h + \iota_Y)}(y^0 + \sigma_0 A \bar{x}^0) = 0$.
-/
theorem not_example_proximity_lp_literal :
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.id ℝ _
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Y : Set (EuclideanSpace ℝ (Fin 1)) :=
      BoxProjection.extendedBox (fun _ ↦ 0) (fun _ ↦ ⊤)
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let σ₀ : ℝ≥0 := 1
    let yLit : EuclideanSpace ℝ (Fin 1) := y₀ + (σ₀ : ℝ) • (A x₀) - (σ₀ : ℝ) • b
    yLit ∉ Y ∧
      yLit ≠ VariationalAnalysis.proximalOp
        ((fun y ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)) + TauCeti.erealIndicator Y) σ₀
        (y₀ + (σ₀ : ℝ) • A x₀) := by
  intro A b Y x₀ y₀ σ₀ yLit
  have hyLit_not : yLit ∉ Y := by
    intro hmem
    have h0 : (0 : EReal) ≤ (yLit 0 : EReal) := (hmem 0).1
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    have hy0 : yLit 0 = -1 := by simp [yLit, x₀, y₀, σ₀, A, b]
    linarith
  have hbox : BoxProjection.IsExtendedBox (fun _ : Fin 1 ↦ (0 : EReal)) (fun _ ↦ ⊤) :=
    fun _ ↦ ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  have hfun : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)) +
      TauCeti.erealIndicator Y) = PrimalDualSplitting.tiltedIndicator Y b := by
    ext y; rfl
  have hprox : VariationalAnalysis.proximalOp
      ((fun y ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)) + TauCeti.erealIndicator Y) σ₀
      (y₀ + (σ₀ : ℝ) • A x₀) ∈ Y := by
    rw [hfun, PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox hbox b _ zero_lt_one]
    exact BoxProjection.extendedEuclideanBoxProj_mem hbox _
  exact ⟨hyLit_not, fun heq ↦ hyLit_not (heq ▸ hprox)⟩

/-- **Repaired Example 4.2(ii)**: for the inequality-form LP
Lagrangian $f(x, y) = \langle A x, y \rangle + \langle c, x \rangle - \langle b, y \rangle$ on
`EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` with $X = \text{univ}$ and
$Y = \text{extendedBox } 0 \, \top$ ($\mathbf{R}^\kappa_+$), the bilinear APMM updates are
$y^{k+1} = \mathrm{Proj}_{\mathbf{R}^\kappa_+}(y^k + \sigma_k (A \bar{x}^k - b))$ and
$x^{k+1} = x^k - \tau_k (A^* \bar{y}^{k+1} + c)$. -/
theorem example_proximity_lp_repaired {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (c : EuclideanSpace ℝ ι)
    {τ σ : ℕ → ℝ≥0} (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (α : ℤ → ℝ) (β : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ ι) (ySeq : ℕ → EuclideanSpace ℝ κ) :
    let Y : Set (EuclideanSpace ℝ κ) := BoxProjection.extendedBox (fun _ ↦ 0) (fun _ ↦ ⊤)
    IsBilinearApmmSeq A (fun x ↦ ((⟪c, x⟫_ℝ : ℝ) : EReal)) (fun y ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal))
        Set.univ Y τ σ α β xSeq ySeq ↔
      ySeq 0 ∈ Y ∧ ∀ k : ℕ,
        ySeq (k + 1) = BoxProjection.extendedEuclideanBoxProj (fun _ ↦ 0) (fun _ ↦ ⊤)
          (ySeq k + (σ k : ℝ) • (A (apmmXBar xSeq α k) - b)) ∧
        xSeq (k + 1) = xSeq k - (τ k : ℝ) • (A.adjoint (apmmYBar ySeq β (k + 1)) + c) := by
  intro Y
  have hbox : BoxProjection.IsExtendedBox (fun _ : κ ↦ (0 : EReal)) (fun _ ↦ ⊤) :=
    fun _ ↦ ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  have hfun_y : ((fun y : EuclideanSpace ℝ κ ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)) +
      TauCeti.erealIndicator Y) = PrimalDualSplitting.tiltedIndicator Y b := by
    ext y; rfl
  have hfun_x : ((fun x : EuclideanSpace ℝ ι ↦ ((⟪c, x⟫_ℝ : ℝ) : EReal)) +
      TauCeti.erealIndicator Set.univ) = PrimalDualSplitting.tiltedIndicator Set.univ c := by
    ext x; rfl
  rw [isBilinearApmmSeq_iff]
  simp only [mem_univ, true_and, hfun_y, hfun_x]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ and_congr ?_ ?_
  · rw [PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox hbox b _ (hσ k)]
    have harg : (ySeq k + (σ k : ℝ) • A (apmmXBar xSeq α k)) - (σ k : ℝ) • b =
        ySeq k + (σ k : ℝ) • (A (apmmXBar xSeq α k) - b) := by
      rw [smul_sub]; abel
    rw [harg]
  · rw [PrimalDualSplitting.proximalOp_tiltedIndicator Set.univ_nonempty isComplete_univ
      convex_univ c _ (hτ k),
      GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ
        (mem_univ _)]
    have harg : (xSeq k - (τ k : ℝ) • A.adjoint (apmmYBar ySeq β (k + 1))) - (τ k : ℝ) • c =
        xSeq k - (τ k : ℝ) • (A.adjoint (apmmYBar ySeq β (k + 1)) + c) := by
      rw [smul_add]; abel
    rw [harg]

end ExampleProximity

/-! ### Lemma 4.3: cluster points are saddle points -/

section ClusterSaddlePoint

private lemma tendsto_smul_sub_zero_of_bdd {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s : ℕ → H} (hs : Tendsto (fun k ↦ ‖s k - s (k + 1)‖) atTop (𝓝 0))
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_bdd : BddAbove (Set.range γ))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun i ↦ γ (ψ i) • (s (ψ i + 1) - s (ψ i))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hγ_bdd
  have hM_nn : 0 ≤ M := (hγ_nn 0).trans (hM ⟨0, rfl⟩)
  refine squeeze_zero_norm (a := fun i ↦ M * ‖s (ψ i) - s (ψ i + 1)‖) (fun i ↦ ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (hγ_nn (ψ i)), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hM ⟨ψ i, rfl⟩) (norm_nonneg _)
  · simpa using (hs.comp hψ).const_mul M

private lemma tendsto_inv_smul_sub_zero_of_pos_iInf {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s : ℕ → H} (hs : Tendsto (fun k ↦ ‖s k - s (k + 1)‖) atTop (𝓝 0))
    {σ : ℕ → ℝ≥0} (hσ_inf : 0 < ⨅ k, (σ k : ℝ))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun i ↦ (σ (φ i) : ℝ)⁻¹ • (s (φ i) - s (φ i + 1))) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ (σ k : ℝ)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact NNReal.coe_nonneg _⟩
  set c : ℝ := ⨅ k, (σ k : ℝ)
  refine squeeze_zero_norm (a := fun i ↦ c⁻¹ * ‖s (φ i) - s (φ i + 1)‖) (fun i ↦ ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))]
    have hle : c ≤ (σ (φ i) : ℝ) := ciInf_le hbdd (φ i)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ_inf hle) (norm_nonneg _)
  · simpa using (hs.comp hφ).const_mul c⁻¹

/-- **Lemma 4.3 (`\label{lemma:clustersaddle-point}`, subsequence form)**: if `(xSeq, ySeq)` is
generated by the bilinear APMM scheme under standing closed, convex, proper, lsc hypotheses, with
nonnegative bounded extrapolation sequences `(\alpha_k), (\beta_k)`, step sizes bounded away from
zero (`0 < \inf_k \sigma_k`, `0 < \inf_k \tau_k`), and vanishing successive differences
`‖x^k - x^{k+1}‖ → 0` and `‖y^k - y^{k+1}‖ → 0`, then every subsequential limit `(xStar, yStar)`
is a bilinear saddle point of `fBilinear K g h` on `X × Y`. -/
theorem IsBilinearApmmSeq.isBilinearSaddlePoint_of_subseq_tendsto {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hα_nn : ∀ k : ℕ, 0 ≤ α (k : ℤ)) (hβ_nn : ∀ k : ℕ, 0 ≤ β k)
    (hα_bdd : BddAbove (Set.range fun k : ℕ ↦ α (k : ℤ))) (hβ_bdd : BddAbove (Set.range β))
    (hσ_inf : 0 < ⨅ k, (σ k : ℝ)) (hτ_inf : 0 < ⨅ k, (τ k : ℝ))
    (hx_diff : Tendsto (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) atTop (𝓝 0))
    (hy_diff : Tendsto (fun k ↦ ‖ySeq k - ySeq (k + 1)‖) atTop (𝓝 0))
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx_lim : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar))
    (hy_lim : Tendsto (ySeq ∘ φ) atTop (𝓝 yStar)) :
    IsBilinearSaddlePoint K g h X Y xStar yStar := by
  have hx_φ : Tendsto (fun i ↦ xSeq (φ i)) atTop (𝓝 xStar) := hx_lim
  have hy_φ : Tendsto (fun i ↦ ySeq (φ i)) atTop (𝓝 yStar) := hy_lim
  have hx_succ : Tendsto (fun i ↦ xSeq (φ i + 1)) atTop (𝓝 xStar) := by
    have hd : Tendsto (fun i ↦ xSeq (φ i + 1) - xSeq (φ i)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (hx_diff.comp hφ.tendsto_atTop).congr fun i ↦ norm_sub_rev _ _
    have hadd := hd.add hx_φ
    rw [zero_add] at hadd
    exact hadd.congr fun i ↦ sub_add_cancel _ _
  have hy_succ : Tendsto (fun i ↦ ySeq (φ i + 1)) atTop (𝓝 yStar) := by
    have hd : Tendsto (fun i ↦ ySeq (φ i + 1) - ySeq (φ i)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (hy_diff.comp hφ.tendsto_atTop).congr fun i ↦ norm_sub_rev _ _
    have hadd := hd.add hy_φ
    rw [zero_add] at hadd
    exact hadd.congr fun i ↦ sub_add_cancel _ _
  have hx_bar : Tendsto (fun i ↦ apmmXBar xSeq α (φ i)) atTop (𝓝 xStar) := by
    have hpred : Tendsto (fun i ↦ φ i - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun i hi ↦ by have hle : i ≤ φ i := hφ.id_le i; omega⟩
    have hcorr : Tendsto (fun i ↦ α (((φ i - 1 : ℕ) : ℤ)) •
        (xSeq (φ i - 1 + 1) - xSeq (φ i - 1))) atTop (𝓝 0) :=
      tendsto_smul_sub_zero_of_bdd hx_diff hα_nn hα_bdd hpred
    have hev : (fun i ↦ xSeq (φ i) + α (((φ i - 1 : ℕ) : ℤ)) •
        (xSeq (φ i - 1 + 1) - xSeq (φ i - 1))) =ᶠ[atTop] fun i ↦ apmmXBar xSeq α (φ i) := by
      filter_upwards [eventually_ge_atTop 1] with i hi
      have hφi : 1 ≤ φ i := hi.trans (hφ.id_le i)
      obtain ⟨m, hm⟩ : ∃ m, φ i = m + 1 := ⟨φ i - 1, by omega⟩
      have hm_eq : φ i - 1 = m := by omega
      rw [hm_eq, hm, apmmXBar_succ]
    have hadd := (hx_φ.add hcorr).congr' hev
    rwa [add_zero] at hadd
  have hy_bar : Tendsto (fun i ↦ apmmYBar ySeq β (φ i + 1)) atTop (𝓝 yStar) := by
    have hcorr : Tendsto (fun i ↦ β (φ i) • (ySeq (φ i + 1) - ySeq (φ i))) atTop (𝓝 0) :=
      tendsto_smul_sub_zero_of_bdd hy_diff hβ_nn hβ_bdd hφ.tendsto_atTop
    have heq : (fun i ↦ apmmYBar ySeq β (φ i + 1)) =
        fun i ↦ ySeq (φ i + 1) + β (φ i) • (ySeq (φ i + 1) - ySeq (φ i)) :=
      funext fun i ↦ apmmYBar_succ ySeq β (φ i)
    rw [heq]
    have hadd := hy_succ.add hcorr
    rwa [add_zero] at hadd
  have hgy_lim : Tendsto
      (fun i ↦ K (apmmXBar xSeq α (φ i)) + (σ (φ i) : ℝ)⁻¹ • (ySeq (φ i) - ySeq (φ i + 1)))
      atTop (𝓝 (K xStar)) := by
    have hk : Tendsto (fun i ↦ K (apmmXBar xSeq α (φ i))) atTop (𝓝 (K xStar)) :=
      (K.continuous.tendsto xStar).comp hx_bar
    have hadd := hk.add
      (tendsto_inv_smul_sub_zero_of_pos_iInf hy_diff hσ_inf hφ.tendsto_atTop)
    rwa [add_zero] at hadd
  have hgx_lim : Tendsto
      (fun i ↦ -K.adjoint (apmmYBar ySeq β (φ i + 1)) +
        (τ (φ i) : ℝ)⁻¹ • (xSeq (φ i) - xSeq (φ i + 1)))
      atTop (𝓝 (-K.adjoint yStar)) := by
    have hk : Tendsto (fun i ↦ -K.adjoint (apmmYBar ySeq β (φ i + 1))) atTop
        (𝓝 (-K.adjoint yStar)) :=
      ((K.adjoint.continuous.tendsto yStar).comp hy_bar).neg
    have hadd := hk.add
      (tendsto_inv_smul_sub_zero_of_pos_iInf hx_diff hτ_inf hφ.tendsto_atTop)
    rwa [add_zero] at hadd
  obtain ⟨hprop_x, hepi_x, hlsc_x⟩ :=
    add_erealIndicator_regularity hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom
  obtain ⟨hprop_y, hepi_y, hlsc_y⟩ :=
    add_erealIndicator_regularity hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom
  have hmax_x := MonotoneOperator.isMaximalMonotone_subdifferential hprop_x hepi_x hlsc_x
  have hmax_y := MonotoneOperator.isMaximalMonotone_subdifferential hprop_y hepi_y hlsc_y
  have hy_weak : Tendsto (fun i ↦ toWeakSpace ℝ H₂ (ySeq (φ i + 1))) atTop
      (𝓝 (toWeakSpace ℝ H₂ yStar)) :=
    ((toWeakSpaceCLM ℝ H₂).continuous.tendsto yStar).comp hy_succ
  have hx_weak : Tendsto (fun i ↦ toWeakSpace ℝ H₁ (xSeq (φ i + 1))) atTop
      (𝓝 (toWeakSpace ℝ H₁ xStar)) :=
    ((toWeakSpaceCLM ℝ H₁).continuous.tendsto xStar).comp hx_succ
  have hmem_y : K xStar ∈ TauCeti.subdifferential (innerₗ H₂)
      (h + TauCeti.erealIndicator Y) yStar :=
    hmax_y.mem_of_tendsto_toWeakSpace_of_tendsto hy_weak hgy_lim fun i ↦
      hseq.subdifferential_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ (φ i)
  have hmem_x : -K.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H₁)
      (g + TauCeti.erealIndicator X) xStar :=
    hmax_x.mem_of_tendsto_toWeakSpace_of_tendsto hx_weak hgx_lim fun i ↦
      hseq.subdifferential_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ (φ i)
  exact (isBilinearSaddlePoint_iff_mem_subdifferential K hg_bot hh_bot X Y).mpr ⟨hmem_x, hmem_y⟩

/-- **Lemma 4.3 (`\label{lemma:clustersaddle-point}`, cluster-point form)**: every topological
cluster point `(xStar, yStar)` of `((x^k, y^k))_{k \in \mathbf{N}}` in `H₁ × H₂` is a bilinear
saddle point of `fBilinear K g h` on `X × Y`. -/
theorem IsBilinearApmmSeq.isBilinearSaddlePoint_of_mapClusterPt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hα_nn : ∀ k : ℕ, 0 ≤ α (k : ℤ)) (hβ_nn : ∀ k : ℕ, 0 ≤ β k)
    (hα_bdd : BddAbove (Set.range fun k : ℕ ↦ α (k : ℤ))) (hβ_bdd : BddAbove (Set.range β))
    (hσ_inf : 0 < ⨅ k, (σ k : ℝ)) (hτ_inf : 0 < ⨅ k, (τ k : ℝ))
    (hx_diff : Tendsto (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) atTop (𝓝 0))
    (hy_diff : Tendsto (fun k ↦ ‖ySeq k - ySeq (k + 1)‖) atTop (𝓝 0))
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂}
    (hclust : MapClusterPt (xStar, yStar) atTop (fun k ↦ (xSeq k, ySeq k))) :
    IsBilinearSaddlePoint K g h X Y xStar yStar := by
  obtain ⟨φ, hφ, hlim⟩ := Filter.subseq_tendsto_of_neBot hclust.neBot
  exact hseq.isBilinearSaddlePoint_of_subseq_tendsto
    hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc hx_dom
    hh_bot hh_conv hh_lsc hy_dom hτ hσ hα_nn hβ_nn hα_bdd hβ_bdd hσ_inf hτ_inf
    hx_diff hy_diff hφ
    ((continuous_fst.tendsto (xStar, yStar)).comp hlim)
    ((continuous_snd.tendsto (xStar, yStar)).comp hlim)

end ClusterSaddlePoint

end Papers.arxiv_2305_17340
