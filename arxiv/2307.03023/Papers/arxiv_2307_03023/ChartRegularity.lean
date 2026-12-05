module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.SignatureCondition

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Chart-Wise $C^1$ and $C^2$ Cost Regularity on Embedded Product Submanifolds

This module defines intrinsic submanifold-domain regularity predicates on embedded product
submanifolds `∏ i, X i ⊆ (Fin m → EuclideanSpace ℝ (Fin N))`:

* `Papers.«arxiv-2307.03023».IsC2OnProduct`: `c` is continuous on `Set.univ.pi X` and $C^2$ on
  the domain ball `Set.univ.pi (fun i ↦ Metric.ball 0 (R i))` of every tuple of local $C^2$
  submanifold charts `IsLocalC2Chart`.
* `Papers.«arxiv-2307.03023».IsChartDifferentiableOnProduct`: `c` is continuous on `Set.univ.pi X`
  and differentiable on `Set.univ.pi (fun i ↦ Metric.ball 0 (R i))` in every local $C^2$ chart.

It also provides constructors from ambient `ContDiffOn ℝ 2 c U` (`of_contDiffOn`) and global
`ContDiff ℝ 2 c` (`of_contDiff`), together with deduction of `LocallyLipschitzOn (Set.univ.pi X) c`
when each `X i` is a $C^2$ submanifold.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_03023

section ChartRegularity

/-- A cost function `c : (Fin m → ℝ^N) → ℝ` is $C^2$ on a product of embedded submanifolds
`Set.univ.pi X` if it is continuous on `Set.univ.pi X` and its pullback
`fun y ↦ c (fun i ↦ ψ_inv i (y i))` is `ContDiffOn ℝ 2` on `Set.univ.pi (fun i ↦ ball 0 (R i))`
for every family of local $C^2$ charts around points of `Set.univ.pi X`. -/
def IsC2OnProduct {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) : Prop :=
  ContinuousOn c (Set.univ.pi X) ∧
  ∀ ⦃x : Fin m → EuclideanSpace ℝ (Fin N)⦄, (∀ i, x i ∈ X i) →
    ∀ ⦃W : Fin m → Set (EuclideanSpace ℝ (Fin N))⦄ ⦃R : Fin m → ℝ⦄
      ⦃ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))⦄
      ⦃ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)⦄,
      (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) →
      ContDiffOn ℝ 2 (fun y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ↦
        c (fun i ↦ ψ_inv i (y i))) (Set.univ.pi fun i ↦ Metric.ball 0 (R i))

/-- Definitional unfolding of `IsC2OnProduct`. -/
theorem isC2OnProduct_iff {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) :
    IsC2OnProduct d X c ↔
      ContinuousOn c (Set.univ.pi X) ∧
      ∀ ⦃x : Fin m → EuclideanSpace ℝ (Fin N)⦄, (∀ i, x i ∈ X i) →
        ∀ ⦃W : Fin m → Set (EuclideanSpace ℝ (Fin N))⦄ ⦃R : Fin m → ℝ⦄
          ⦃ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))⦄
          ⦃ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)⦄,
          (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) →
          ContDiffOn ℝ 2 (fun y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ↦
            c (fun i ↦ ψ_inv i (y i))) (Set.univ.pi fun i ↦ Metric.ball 0 (R i)) :=
  Iff.rfl

/-- A cost function `c : (Fin m → ℝ^N) → ℝ` is chart-differentiable on `Set.univ.pi X` if it is
continuous on `Set.univ.pi X` and differentiable in every tuple of local $C^2$ submanifold charts
on `Set.univ.pi (fun i ↦ ball 0 (R i))`. -/
def IsChartDifferentiableOnProduct {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) : Prop :=
  ContinuousOn c (Set.univ.pi X) ∧
  ∀ ⦃x : Fin m → EuclideanSpace ℝ (Fin N)⦄, (∀ i, x i ∈ X i) →
    ∀ ⦃W : Fin m → Set (EuclideanSpace ℝ (Fin N))⦄ ⦃R : Fin m → ℝ⦄
      ⦃ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))⦄
      ⦃ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)⦄,
      (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) →
      DifferentiableOn ℝ (fun y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ↦
        c (fun i ↦ ψ_inv i (y i))) (Set.univ.pi fun i ↦ Metric.ball 0 (R i))

/-- Definitional unfolding of `IsChartDifferentiableOnProduct`. -/
theorem isChartDifferentiableOnProduct_iff {m N : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) :
    IsChartDifferentiableOnProduct d X c ↔
      ContinuousOn c (Set.univ.pi X) ∧
      ∀ ⦃x : Fin m → EuclideanSpace ℝ (Fin N)⦄, (∀ i, x i ∈ X i) →
        ∀ ⦃W : Fin m → Set (EuclideanSpace ℝ (Fin N))⦄ ⦃R : Fin m → ℝ⦄
          ⦃ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))⦄
          ⦃ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)⦄,
          (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) →
          DifferentiableOn ℝ (fun y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ↦
            c (fun i ↦ ψ_inv i (y i))) (Set.univ.pi fun i ↦ Metric.ball 0 (R i)) :=
  Iff.rfl

/-- An ambient `ContDiffOn ℝ 2 c U` cost on an open set `U ⊇ Set.univ.pi X` satisfies
`IsC2OnProduct d X c`. -/
theorem IsC2OnProduct.of_contDiffOn {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {U : Set (Fin m → EuclideanSpace ℝ (Fin N))} (hXU : Set.univ.pi X ⊆ U)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : ContDiffOn ℝ 2 c U) :
    IsC2OnProduct d X c := by
  refine ⟨hc.continuousOn.mono hXU, fun x _ W R ψ ψ_inv hchart ↦ ?_⟩
  refine hc.comp (contDiffOn_pi.mpr fun i ↦ ?_) fun y hy ↦ ?_
  · have hR := (hchart i).2.2.1
    exact ((hchart i).2.2.2.2.1).comp (contDiffOn_pi.mp contDiffOn_id i) fun z hz ↦
      Metric.ball_subset_ball (by linarith) (hz i (mem_univ i))
  · exact hXU fun i _ ↦ ((hchart i).2.2.2.2.2.2.1 (hy i (mem_univ i))).2

/-- A globally `ContDiff ℝ 2 c` cost satisfies `IsC2OnProduct d X c` for every submanifold
family `X`. -/
theorem IsC2OnProduct.of_contDiff {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : ContDiff ℝ 2 c) :
    IsC2OnProduct d X c :=
  IsC2OnProduct.of_contDiffOn (subset_univ _) hc.contDiffOn

/-- `IsC2OnProduct` implies continuity on `Set.univ.pi X`. -/
theorem IsC2OnProduct.continuousOn {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c) :
    ContinuousOn c (Set.univ.pi X) :=
  hc.1

/-- `IsC2OnProduct` yields `ContDiffOn ℝ 2` for the chart pullback on `∏ i, ball 0 (R i)`. -/
theorem IsC2OnProduct.contDiffOn_chart {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c)
    {x : Fin m → EuclideanSpace ℝ (Fin N)} (hx : ∀ i, x i ∈ X i)
    {W : Fin m → Set (EuclideanSpace ℝ (Fin N))} {R : Fin m → ℝ}
    {ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))}
    {ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)}
    (hchart : ∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) :
    ContDiffOn ℝ 2 (fun y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ↦
      c (fun i ↦ ψ_inv i (y i))) (Set.univ.pi fun i ↦ Metric.ball 0 (R i)) :=
  hc.2 hx hchart

/-- Every $C^2$ cost on `Set.univ.pi X` is chart-differentiable on `Set.univ.pi X`. -/
theorem IsC2OnProduct.isChartDifferentiableOnProduct {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c) :
    IsChartDifferentiableOnProduct d X c :=
  ⟨hc.1, fun x hx W R ψ ψ_inv hchart ↦ (hc.2 hx hchart).differentiableOn (by norm_num)⟩

/-- On a product of $C^2$ submanifolds `X i`, any `IsC2OnProduct d X c` cost is locally
Lipschitz on `Set.univ.pi X`. -/
theorem IsC2OnProduct.locallyLipschitzOn {m N : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c) :
    LocallyLipschitzOn (Set.univ.pi X) c := by
  intro x hx
  have hx' : ∀ i, x i ∈ X i := fun i ↦ hx i (mem_univ i)
  choose W R ψ ψ_inv Lψ Lψ_inv hW hxW hR hψ_c2 hψ_inv_c2 hmaps_to hmaps_from _
    hleft hright hlip hlip_inv using fun i : Fin m ↦ (hX i).exists_convex_bilipschitz_chart (hx' i)
  have hchart : ∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i) := fun i ↦
    ⟨hW i, hxW i, hR i, hψ_c2 i, hψ_inv_c2 i, hmaps_to i, hmaps_from i, hleft i, hright i⟩
  let Ω : Set (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :=
    Set.univ.pi fun i ↦ Metric.ball 0 (R i)
  let cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ :=
    fun y ↦ c (fun i ↦ ψ_inv i (y i))
  have hcChart_c2 : ContDiffOn ℝ 2 cChart Ω := hc.contDiffOn_chart hx' hchart
  have hΩ_conv : Convex ℝ Ω := convex_pi fun i _ ↦ convex_ball 0 (R i)
  have hcChart_ll : LocallyLipschitzOn Ω cChart :=
    (hcChart_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).locallyLipschitzOn hΩ_conv
  let y₀ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) := fun i ↦ ψ i (x i)
  have hy₀ : y₀ ∈ Ω := fun i _ ↦ hmaps_to i ⟨hxW i, hx' i⟩
  obtain ⟨L_c, V, hV_nhds, hV_lip⟩ := hcChart_ll hy₀
  obtain ⟨V₀, hV₀_open, hy₀V₀, hV₀_sub⟩ := mem_nhdsWithin.1 hV_nhds
  let ψProd : (Fin m → EuclideanSpace ℝ (Fin N)) →
      (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) := fun z i ↦ ψ i (z i)
  have hψProd_contOn : ContinuousOn ψProd (Set.univ.pi W) :=
    continuousOn_pi.mpr fun i ↦ (hψ_c2 i).continuousOn.comp
      ((continuous_apply i).continuousOn) fun z hz ↦ hz i (mem_univ i)
  have hW_open : IsOpen (Set.univ.pi W) := isOpen_set_pi finite_univ fun i _ ↦ hW i
  have hxW_pi : x ∈ Set.univ.pi W := fun i _ ↦ hxW i
  have hψProd_at : ContinuousAt ψProd x :=
    hψProd_contOn.continuousAt (hW_open.mem_nhds hxW_pi)
  let L_ψ : ℝ≥0 := Finset.univ.sup Lψ
  let Nhd : Set (Fin m → EuclideanSpace ℝ (Fin N)) :=
    (Set.univ.pi W ∩ ψProd ⁻¹' V₀) ∩ Set.univ.pi X
  have hNhd_mem : Nhd ∈ 𝓝[Set.univ.pi X] x :=
    inter_mem (nhdsWithin_le_nhds (inter_mem (hW_open.mem_nhds hxW_pi)
      (hψProd_at.preimage_mem_nhds (hV₀_open.mem_nhds hy₀V₀)))) self_mem_nhdsWithin
  refine ⟨L_c * L_ψ, Nhd, hNhd_mem, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have haX : ∀ i, a i ∈ X i := fun i ↦ ha.2 i (mem_univ i)
  have hbX : ∀ i, b i ∈ X i := fun i ↦ hb.2 i (mem_univ i)
  have haW : ∀ i, a i ∈ W i := fun i ↦ ha.1.1 i (mem_univ i)
  have hbW : ∀ i, b i ∈ W i := fun i ↦ hb.1.1 i (mem_univ i)
  have haΩ : ψProd a ∈ Ω := fun i _ ↦ hmaps_to i ⟨haW i, haX i⟩
  have hbΩ : ψProd b ∈ Ω := fun i _ ↦ hmaps_to i ⟨hbW i, hbX i⟩
  have haV : ψProd a ∈ V := hV₀_sub ⟨ha.1.2, haΩ⟩
  have hbV : ψProd b ∈ V := hV₀_sub ⟨hb.1.2, hbΩ⟩
  have hca : c a = cChart (ψProd a) := by
    simp only [cChart, ψProd]
    congr 1; exact funext fun i ↦ (hleft i ⟨haW i, haX i⟩).symm
  have hcb : c b = cChart (ψProd b) := by
    simp only [cChart, ψProd]
    congr 1; exact funext fun i ↦ (hleft i ⟨hbW i, hbX i⟩).symm
  have hdist_ψ : dist (ψProd a) (ψProd b) ≤ L_ψ * dist a b := by
    rw [dist_pi_le_iff (mul_nonneg L_ψ.coe_nonneg dist_nonneg)]
    intro i
    have hli : dist (ψ i (a i)) (ψ i (b i)) ≤ Lψ i * dist (a i) (b i) :=
      (lipschitzOnWith_iff_dist_le_mul.mp (hlip i)) (a i) ⟨haW i, haX i⟩ (b i) ⟨hbW i, hbX i⟩
    have h1 : (Lψ i : ℝ) ≤ (L_ψ : ℝ) := by exact_mod_cast Finset.le_sup (Finset.mem_univ i)
    have h2 : dist (a i) (b i) ≤ dist a b := dist_le_pi_dist a b i
    calc dist (ψ i (a i)) (ψ i (b i))
        ≤ (Lψ i : ℝ) * dist (a i) (b i) := hli
      _ ≤ (L_ψ : ℝ) * dist a b := mul_le_mul h1 h2 dist_nonneg L_ψ.coe_nonneg
  have hdist_c : dist (cChart (ψProd a)) (cChart (ψProd b)) ≤ L_c * dist (ψProd a) (ψProd b) :=
    (lipschitzOnWith_iff_dist_le_mul.mp hV_lip) (ψProd a) haV (ψProd b) hbV
  rw [hca, hcb]
  calc dist (cChart (ψProd a)) (cChart (ψProd b))
      ≤ (L_c : ℝ) * dist (ψProd a) (ψProd b) := hdist_c
    _ ≤ (L_c : ℝ) * ((L_ψ : ℝ) * dist a b) := mul_le_mul_of_nonneg_left hdist_ψ L_c.coe_nonneg
    _ = ((L_c * L_ψ : ℝ≥0) : ℝ) * dist a b := by push_cast; ring

end ChartRegularity

end Papers.arxiv_2307_03023
