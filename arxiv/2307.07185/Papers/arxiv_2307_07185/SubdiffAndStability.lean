module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea, "Conic
   cancellation laws and some applications", arXiv:2307.07185, https://arxiv.org/abs/2307.07185.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.FrechetSubdiff
public import PaperLib.Optimization.SetOptimization.ConeCompact
public import PaperLib.Optimization.SetOptimization.Excess
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Papers.arxiv_2307_07185.Cancellation

import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Order.OrderClosed

/-!
# Conic Fréchet Subdifferential Calculus, Sharp Weak Minima, and Perturbation Stability

Formalization of Section 3 (Part 2) of Marius Durea and Elena-Andreea Florea, *"Conic
cancellation laws and some applications"* (`arXiv:2307.07185v1`), covering:

1. **Conic Fréchet lower and upper subdifferentials**: excess-quotient and ball-inclusion
   characterizations, scalar reduction to `VariationalAnalysis.frechetSubdiff`, and invariance
   under Minkowski addition of a nonempty weakly `K`-compact set `A`.
2. **Conic Lipschitz continuity and normal cones**: normed characterization of cone normality and
   uniform operator-norm bounds on `u ∈ S_Z ∩ T⁻¹(K ∪ (-K))` for subgradients `T` of a
   `K`-Lipschitz set-valued map with weakly `K`-compact values.
3. **Sharp weak minima and Bouligand necessary optimality conditions**: global and local sharp weak
   minima on `M ⊆ Z` relative to a solid proper cone `K`, necessary optimality conditions for upper
   Fréchet subgradients along `tangentConeAt ℝ≥0 M zbar` (and sequential Bouligand curves), and
   scalar/product order-interval subdifferential formulas.
4. **Perturbation stability via conic cancellation**: quantitative stability bound
   `‖zε - zbar‖ ≤ ε / (μ - L)` for perturbed set-valued optimization problems `F + H` on `M`,
   paired with a concrete joint non-vacuity witness on `ℝ`.

## Main declarations

- `Papers.arxiv_2307_07185.mem_conicFrechetSubdiff_iff_quotient`
- `Papers.arxiv_2307_07185.mem_conicFrechetSubdiff_iff_ball_inclusion`
- `Papers.arxiv_2307_07185.mem_conicUpperFrechetSubdiff_iff_quotient`
- `Papers.arxiv_2307_07185.mem_conicFrechetSubdiff_scalar_iff`
- `Papers.arxiv_2307_07185.conicFrechetSubdiff_add_const_eq`
- `Papers.arxiv_2307_07185.conicUpperFrechetSubdiff_add_const_eq`
- `Papers.arxiv_2307_07185.isKLipschitzAt_iff_paper`
- `Papers.arxiv_2307_07185.isNormal_iff_norm_bound`
- `Papers.arxiv_2307_07185.opNorm_apply_le_of_isKLipschitzAt`
- `Papers.arxiv_2307_07185.IsSharpWeakMinOn` (`_def`, `_iff`, `.isLocalSharpWeakMinOn`)
- `Papers.arxiv_2307_07185.IsLocalSharpWeakMinOn` (`_def`, `_iff`)
- `Papers.arxiv_2307_07185.not_mem_sub_interior_of_isSharpWeakMinOn`
- `Papers.arxiv_2307_07185.not_mem_sub_interior_of_isLocalSharpWeakMinOn`
- `Papers.arxiv_2307_07185.not_mem_sub_interior_of_isSharpWeakMinOn_seq`
- `Papers.arxiv_2307_07185.not_mem_sub_interior_of_isLocalSharpWeakMinOn_seq`
- `Papers.arxiv_2307_07185.conicFrechetSubdiff_inter_upper_Icc_eq_singleton`
- `Papers.arxiv_2307_07185.mem_conicFrechetSubdiff_prod_Icc_iff`
- `Papers.arxiv_2307_07185.mem_conicUpperFrechetSubdiff_prod_Icc_iff`
- `Papers.arxiv_2307_07185.norm_sub_le_of_perturbation_stability`
- `Papers.arxiv_2307_07185.sharpWeakMin_and_perturbation_joint_witness`

## Source correspondence

Formalizes Section 3, Part 2 of `main.tex` (`arXiv:2307.07185v1`,
lines 883–1250):
- Definition `\label{subdiff}` & scalar remark (L883–927):
  `mem_conicFrechetSubdiff_iff_quotient`, `mem_conicFrechetSubdiff_iff_ball_inclusion`,
  `mem_conicUpperFrechetSubdiff_iff_quotient`, `mem_conicFrechetSubdiff_scalar_iff`.
- Constant-set additivity proposition (L932–937):
  `conicFrechetSubdiff_add_const_eq`, `conicUpperFrechetSubdiff_add_const_eq`.
- Conic Lipschitz definition & normality proposition `\label{prop_con_nor}` (L949–969):
  `isKLipschitzAt_iff_paper`, `isNormal_iff_norm_bound`.
- Norm bound for subgradients of `K`-Lipschitz maps (L971–981):
  `opNorm_apply_le_of_isKLipschitzAt`.
- Sharp weak minimum definition, necessary condition `\label{pr_sharp_d+}`, and local remark
  (L1037–1124): `IsSharpWeakMinOn`, `IsLocalSharpWeakMinOn`,
  `not_mem_sub_interior_of_isSharpWeakMinOn`, `not_mem_sub_interior_of_isLocalSharpWeakMinOn`,
  `not_mem_sub_interior_of_isSharpWeakMinOn_seq`,
  `not_mem_sub_interior_of_isLocalSharpWeakMinOn_seq`.
- Scalar and product order-interval remark (L1126–1163):
  `conicFrechetSubdiff_inter_upper_Icc_eq_singleton`, `mem_conicFrechetSubdiff_prod_Icc_iff`,
  `mem_conicUpperFrechetSubdiff_prod_Icc_iff`.
- Perturbation stability proposition (L1172–1196): `norm_sub_le_of_perturbation_stability`.
- Intended-domain joint non-vacuity witness: `sharpWeakMin_and_perturbation_joint_witness`.

## Formalization Notes

- In `main.tex` (L951 and L972), the direction `e` in the definition
  and norm-bound proposition for `K`-Lipschitz maps `F : Z ⇉ X` is written `e ∈ S_Z ∩ K` instead
  of `e ∈ S_X ∩ K`; since `K ⊆ X` and the bound is `‖T u‖ ≤ α ℓ ‖e‖`, `e` belongs to the unit
  sphere `Metric.sphere (0 : X) 1` of the codomain `X`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2307_07185

/-! ### Conic Fréchet subdifferentials and constant-set additivity -/

section SubdiffAndAdditivity

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Excess-quotient characterization of the conic Fréchet lower subdifferential (`\label{subdiff}`,
equation `\eqref{Fr}`). -/
theorem mem_conicFrechetSubdiff_iff_quotient {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ SetValuedMap.conicFrechetSubdiff K F zbar ↔
      Tendsto (fun z : Z ↦
        Metric.setExcess (SetValuedMap.epigraphMap K F z)
          (SetValuedMap.epigraphMap K F zbar + {T (z - zbar)}) /
          ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0) :=
  SetValuedMap.mem_conicFrechetSubdiff_iff

/-- Closed-ball inclusion characterization of the conic Fréchet lower subdifferential
(`\label{subdiff}`, equation `\eqref{Fr2}`). -/
theorem mem_conicFrechetSubdiff_iff_ball_inclusion {K : ProperCone ℝ X} {F : Z → Set X}
    {zbar : Z} {T : Z →L[ℝ] X} :
    T ∈ SetValuedMap.conicFrechetSubdiff K F zbar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        SetValuedMap.epigraphMap K F z ⊆
          SetValuedMap.epigraphMap K F zbar + {T (z - zbar)} +
            (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 :=
  SetValuedMap.mem_conicFrechetSubdiff_iff_ball

/-- Excess-quotient characterization of the conic Fréchet upper subdifferential (`\label{subdiff}`,
equation `\eqref{uFr}`). -/
theorem mem_conicUpperFrechetSubdiff_iff_quotient {K : ProperCone ℝ X} {F : Z → Set X}
    {zbar : Z} {T : Z →L[ℝ] X} :
    T ∈ SetValuedMap.conicUpperFrechetSubdiff K F zbar ↔
      Tendsto (fun z : Z ↦
        Metric.setExcess (SetValuedMap.epigraphMap K F zbar + {T (z - zbar)})
          (SetValuedMap.epigraphMap K F z) /
          ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0) :=
  SetValuedMap.mem_conicUpperFrechetSubdiff_iff

/-- Scalar specialization of the conic Fréchet subdifferential relative to
`ProperCone.positive ℝ ℝ`, identifying `SetValuedMap.conicFrechetSubdiff` with both the ball
inequality and `VariationalAnalysis.frechetSubdiff`. -/
theorem mem_conicFrechetSubdiff_scalar_iff {f : Z → ℝ} {zbar : Z} {T : Z →L[ℝ] ℝ} :
    T ∈ SetValuedMap.conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        -(ε * ‖z - zbar‖) ≤ f z - f zbar - T (z - zbar)) ∧
      T ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z : EReal)) zbar := by
  rw [SetValuedMap.mem_conicFrechetSubdiff_singleton_positive_iff]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (VariationalAnalysis.mem_frechetSubdiff_coe_iff.mp h ε hε)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hle := hball hz
  linarith

private lemma add_cone_add_ball_eq_closure {K : ProperCone ℝ X} (V : Set X) {α : ℝ}
    (hα : 0 < α) :
    V + (K : Set X) + α • Metric.ball (0 : X) 1 =
      closure V + (K : Set X) + α • Metric.ball (0 : X) 1 := by
  refine Subset.antisymm
    (Set.add_subset_add_right (Set.add_subset_add_right subset_closure)) ?_
  rintro _ ⟨_, ⟨y, hy, k, hk, rfl⟩, b, hb, rfl⟩
  rw [_root_.smul_unitBall_of_pos hα, _root_.mem_ball_zero_iff] at hb
  have hopen : IsOpen {v : X | ‖y - v + b‖ < α} :=
    isOpen_lt (continuous_const.sub continuous_id |>.add continuous_const).norm continuous_const
  have hymem : y ∈ {v : X | ‖y - v + b‖ < α} := by simpa using hb
  obtain ⟨v, hvb, hvV⟩ := mem_closure_iff.mp hy _ hopen hymem
  refine ⟨v + k, Set.add_mem_add hvV hk, y - v + b, ?_, ?_⟩
  · rw [_root_.smul_unitBall_of_pos hα, _root_.mem_ball_zero_iff]
    exact hvb
  · change v + k + (y - v + b) = y + k + b
    abel

private lemma setExcess_add_const_eq_of_isWeaklyKCompact {K : ProperCone ℝ X} {U V A : Set X}
    (hAne : A.Nonempty) (hA : K.IsWeaklyKCompact A) (hV : K.IsKConvex (closure V)) :
    Metric.setExcess (U + (K : Set X) + A) (V + (K : Set X) + A) =
      Metric.setExcess (U + (K : Set X)) (V + (K : Set X)) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · have hUKne : (U + (K : Set X)).Nonempty :=
      let ⟨u, hu⟩ := hUne; ⟨u, u, hu, 0, K.zero_mem, add_zero u⟩
    have hUKAne : (U + (K : Set X) + A).Nonempty := hUKne.add hAne
    simp [Metric.setExcess_empty_right hUKAne, Metric.setExcess_empty_right hUKne]
  rw [Metric.setExcess_eq_sInf_ball, Metric.setExcess_eq_sInf_ball]
  refine iInf_congr fun α ↦ iInf_congr fun hα ↦ ?_
  have hiff : U + (K : Set X) + A ⊆ V + (K : Set X) + A + α • Metric.ball (0 : X) 1 ↔
      U + (K : Set X) ⊆ V + (K : Set X) + α • Metric.ball (0 : X) 1 := by
    refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · let B : Set X := V + α • Metric.ball (0 : X) 1
      have hBopen : IsOpen B := (Metric.isOpen_ball.smul₀ hα.ne').add_left
      have hsub' : (U + (K : Set X)) + A ⊆ A + B + (K : Set X) := by
        refine hsub.trans fun x hx ↦ ?_
        obtain ⟨_, ⟨_, ⟨v, hv, k, hk, rfl⟩, a, ha, rfl⟩, b, hb, rfl⟩ := Set.mem_add.mp hx
        refine ⟨a + (v + b), Set.add_mem_add ha (Set.add_mem_add hv hb), k, hk, ?_⟩
        change a + (v + b) + k = v + k + a + b; abel
      have hcancel := radstrom_cancel_open_weaklyKCompact hA hBopen hsub'
      have hconv_eq :
          convexHull ℝ B + (K : Set X) = V + (K : Set X) + α • Metric.ball (0 : X) 1 := by
        have hconv_set : Convex ℝ (closure V + (K : Set X) + α • Metric.ball (0 : X) 1) :=
          hV.convex_add.add ((convex_ball (0 : X) 1).smul α)
        calc
          convexHull ℝ B + (K : Set X)
            = convexHull ℝ (B + (K : Set X)) := K.convexHull_add_cone_eq B
          _ = convexHull ℝ (V + (K : Set X) + α • Metric.ball (0 : X) 1) := by
              congr 1; dsimp only [B]; rw [add_right_comm]
          _ = convexHull ℝ (closure V + (K : Set X) + α • Metric.ball (0 : X) 1) := by
              rw [add_cone_add_ball_eq_closure V hα]
          _ = closure V + (K : Set X) + α • Metric.ball (0 : X) 1 := hconv_set.convexHull_eq
          _ = V + (K : Set X) + α • Metric.ball (0 : X) 1 :=
              (add_cone_add_ball_eq_closure V hα).symm
      rwa [hconv_eq] at hcancel
    · refine (Set.add_subset_add_right hsub).trans fun x hx ↦ ?_
      obtain ⟨_, ⟨y, hy, b, hb, rfl⟩, a, ha, rfl⟩ := Set.mem_add.mp hx
      exact ⟨y + a, Set.add_mem_add hy ha, b, hb, by change y + a + b = y + b + a; abel⟩
  simp only [hiff]

omit [NormedSpace ℝ X] in
private lemma closure_add_singleton_eq (S : Set X) (v : X) :
    closure (S + {v}) = closure S + {v} := by
  have himg : ∀ T : Set X, (Homeomorph.addRight v) '' T = T + {v} := fun T ↦ by
    ext x; simp [Set.add_singleton, add_comm]
  rw [← himg S, ← himg (closure S), (Homeomorph.addRight v).image_closure]

/-- Minkowski addition of a nonempty weakly `K`-compact set `A` preserves the conic Fréchet
lower subdifferential whenever `closure (F zbar)` is `K`-convex. -/
theorem conicFrechetSubdiff_add_const_eq {K : ProperCone ℝ X} {F : Z → Set X} {A : Set X}
    {zbar : Z} (hAne : A.Nonempty) (hA : K.IsWeaklyKCompact A)
    (hconv : K.IsKConvex (closure (F zbar))) :
    SetValuedMap.conicFrechetSubdiff K (fun z ↦ F z + A) zbar =
      SetValuedMap.conicFrechetSubdiff K F zbar := by
  ext T
  simp only [SetValuedMap.mem_conicFrechetSubdiff_iff, SetValuedMap.epigraphMap_apply]
  refine tendsto_congr fun z ↦ ?_
  have hshift_conv : K.IsKConvex (closure (F zbar + {T (z - zbar)})) := by
    rw [closure_add_singleton_eq]
    exact hconv.add_singleton (T (z - zbar))
  have hex := setExcess_add_const_eq_of_isWeaklyKCompact (U := F z)
    (V := F zbar + {T (z - zbar)}) hAne hA hshift_conv
  have h1 : F z + A + (K : Set X) = F z + (K : Set X) + A := add_right_comm _ _ _
  have h2 : F zbar + A + (K : Set X) + {T (z - zbar)} =
      F zbar + {T (z - zbar)} + (K : Set X) + A := by
    rw [add_right_comm (F zbar) A, add_right_comm (F zbar + (K : Set X)) A,
      add_right_comm (F zbar) (K : Set X)]
  have h3 : F zbar + (K : Set X) + {T (z - zbar)} =
      F zbar + {T (z - zbar)} + (K : Set X) := add_right_comm _ _ _
  rw [h1, h2, h3, hex]

/-- Minkowski addition of a nonempty weakly `K`-compact set `A` preserves the conic Fréchet
upper subdifferential whenever `closure (F z)` is `K`-convex for `z` near `zbar`. -/
theorem conicUpperFrechetSubdiff_add_const_eq {K : ProperCone ℝ X} {F : Z → Set X} {A : Set X}
    {zbar : Z} (hAne : A.Nonempty) (hA : K.IsWeaklyKCompact A)
    (hconv : ∀ᶠ z in 𝓝 zbar, K.IsKConvex (closure (F z))) :
    SetValuedMap.conicUpperFrechetSubdiff K (fun z ↦ F z + A) zbar =
      SetValuedMap.conicUpperFrechetSubdiff K F zbar := by
  ext T
  simp only [SetValuedMap.mem_conicUpperFrechetSubdiff_iff, SetValuedMap.epigraphMap_apply]
  refine tendsto_congr' ?_
  filter_upwards [nhdsWithin_le_nhds hconv] with z hz
  have hex := setExcess_add_const_eq_of_isWeaklyKCompact
    (U := F zbar + {T (z - zbar)}) (V := F z) hAne hA hz
  have h1 : F z + A + (K : Set X) = F z + (K : Set X) + A := add_right_comm _ _ _
  have h2 : F zbar + A + (K : Set X) + {T (z - zbar)} =
      F zbar + {T (z - zbar)} + (K : Set X) + A := by
    rw [add_right_comm (F zbar) A, add_right_comm (F zbar + (K : Set X)) A,
      add_right_comm (F zbar) (K : Set X)]
  have h3 : F zbar + (K : Set X) + {T (z - zbar)} =
      F zbar + {T (z - zbar)} + (K : Set X) := add_right_comm _ _ _
  rw [h1, h2, h3, hex]

end SubdiffAndAdditivity

/-! ### Conic Lipschitz continuity and subgradient norm bounds -/

section KLipschitzAndNormal

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ Z] in
/-- Equivalence between `SetValuedMap.IsKLipschitzAt` and the local `K`-Lipschitz inclusion
definition of `arXiv:2307.07185`. -/
theorem isKLipschitzAt_iff_paper {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z} {l : ℝ}
    {e : X} :
    SetValuedMap.IsKLipschitzAt K F zbar l e ↔
      0 < l ∧ e ∈ Metric.sphere (0 : X) 1 ∩ (K : Set X) ∧
        ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U,
          F z'' + {(l * ‖z'' - z'‖) • e} ⊆ F z' + (K : Set X) :=
  SetValuedMap.isKLipschitzAt_iff

/-- Normed characterization of a normal cone: `K` is normal iff there
exists `α > 0` such that `‖z‖ ≤ α * ‖y‖` whenever `z, y ∈ K` and `y - z ∈ K`. -/
theorem isNormal_iff_norm_bound {K : ProperCone ℝ X} :
    K.IsNormal ↔ ∃ α : ℝ, 0 < α ∧ ∀ z ∈ K, ∀ y ∈ K, y - z ∈ K → ‖z‖ ≤ α * ‖y‖ :=
  ProperCone.isNormal_iff_exists_pos_norm_le

private lemma opNorm_apply_le_of_mem_cone {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {l α : ℝ} {e : X} (hlip : SetValuedMap.IsKLipschitzAt K F zbar l e)
    (hval : ∀ᶠ z in 𝓝 zbar, (F z).Nonempty ∧ K.IsWeaklyKCompact (F z))
    (hα_bound : ∀ x ∈ K, ∀ y ∈ K, y - x ∈ K → ‖x‖ ≤ α * ‖y‖)
    {T : Z →L[ℝ] X} (hT : T ∈ SetValuedMap.conicFrechetSubdiff K F zbar)
    {w : Z} (hw : w ∈ Metric.sphere (0 : Z) 1) (hTw : T w ∈ K) :
    ‖T w‖ ≤ α * l * ‖e‖ := by
  obtain ⟨hl, he, U, hU, hlipU⟩ := hlip
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hcl : l • e - T w ∈ (K : Set X) := by
    rw [← K.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      (SetValuedMap.mem_conicFrechetSubdiff_iff_subset.mp hT) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ :=
      Metric.nhds_basis_ball.eventually_iff.mp (Filter.inter_mem hU hval)
    let t : ℝ := min δ₁ δ₂ / 2
    have ht : 0 < t := by positivity
    let z : Z := zbar + t • w
    have hzd : ‖z - zbar‖ = t := by
      simp [z, norm_smul, Real.norm_of_nonneg ht.le, hw_norm]
    have hzδ₁ : z ∈ Metric.ball zbar δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm, hzd]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
    have hzδ₂ : z ∈ Metric.ball zbar δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, hzd]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
    obtain ⟨hzU, _, hFz_wk⟩ := hball₂ hzδ₂
    have hzbarU : zbar ∈ U := mem_of_mem_nhds hU
    let B : Set X := {-((l * t) • e) + T (z - zbar)} + (ε * t) • Metric.ball (0 : X) 1
    have hBopen : IsOpen B := (Metric.isOpen_ball.smul₀ (mul_pos hε ht).ne').add_left
    have hBconv : Convex ℝ B :=
      (convex_singleton _).add ((convex_ball (0 : X) 1).smul (ε * t))
    have hsub : {(0 : X)} + F z ⊆ F z + B + (K : Set X) := by
      intro x hx
      rcases Set.mem_add.mp hx with ⟨_, ha, y, hyFz, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [zero_add]
      obtain ⟨_, ⟨_, ⟨f₀, hf₀, k₁, hk₁, rfl⟩, _, rfl, rfl⟩, d, hd, hy_eq⟩ :=
        Set.mem_add.mp (hball₁ z hzδ₁ hyFz)
      have hlip_pt : f₀ + (l * ‖zbar - z‖) • e ∈ F z + (K : Set X) :=
        hlipU z hzU zbar hzbarU (Set.add_mem_add hf₀ rfl)
      obtain ⟨fz', hfz', k₂, hk₂, hlip_eq⟩ := Set.mem_add.mp hlip_pt
      have hzd' : ‖zbar - z‖ = t := by rw [norm_sub_rev, hzd]
      rw [hzd'] at hlip_eq
      have hd_ball : d ∈ (ε * t) • Metric.ball (0 : X) 1 := by
        rw [hzd, _root_.smul_unitClosedBall_of_nonneg (mul_nonneg (half_pos hε).le ht.le),
          _root_.mem_closedBall_zero_iff] at hd
        rw [_root_.smul_unitBall_of_pos (mul_pos hε ht), _root_.mem_ball_zero_iff]
        have hlt : (ε / 2) * t < ε * t := by nlinarith
        exact hd.trans_lt hlt
      refine ⟨fz' + (-((l * t) • e) + T (z - zbar) + d),
        Set.add_mem_add hfz' (Set.add_mem_add rfl hd_ball), k₁ + k₂, K.add_mem hk₁ hk₂, ?_⟩
      calc
        fz' + (-((l * t) • e) + T (z - zbar) + d) + (k₁ + k₂)
          = (fz' + k₂) - (l * t) • e + T (z - zbar) + d + k₁ := by abel
        _ = (f₀ + (l * t) • e) - (l * t) • e + T (z - zbar) + d + k₁ := by rw [hlip_eq]
        _ = f₀ + k₁ + T (z - zbar) + d := by abel
        _ = y := hy_eq
    have hcancel := radstrom_cancel_open_weaklyKCompact hFz_wk hBopen hsub
    rw [hBconv.convexHull_eq] at hcancel
    rcases Set.mem_add.mp (hcancel (Set.mem_singleton 0)) with
      ⟨_, ⟨_, ha, u, hu, rfl⟩, k, hk, hzero⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [_root_.smul_unitBall_of_pos (mul_pos hε ht), _root_.mem_ball_zero_iff] at hu
    refine ⟨t⁻¹ • k, K.smul_mem hk (inv_nonneg.mpr ht.le), ?_⟩
    have hTzw : T (z - zbar) = t • T w := by simp [z, T.map_smul]
    have hsum_zero : (-((l * t) • e) + t • T w) + u + k = 0 := by
      rwa [hTzw] at hzero
    have hdiff_eq : l • e - T w = t⁻¹ • (u + k) := by
      apply smul_right_injective X ht.ne'
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, smul_sub, ← mul_smul, mul_comm t l]
      calc
        (l * t) • e - t • T w
          = u + k - ((-((l * t) • e) + t • T w) + u + k) := by abel
        _ = u + k := by rw [hsum_zero, sub_zero]
    rw [dist_eq_norm, hdiff_eq, smul_add, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht, mul_comm t ε]
    exact hu
  have hleK : l • e ∈ K := K.smul_mem he.2 hl.le
  have hbound := hα_bound (T w) hTw (l • e) hleK hcl
  rwa [norm_smul, Real.norm_of_nonneg hl.le, ← mul_assoc] at hbound

/-- Uniform operator-norm bound for conic Fréchet subgradients of a locally `K`-Lipschitz
set-valued map with weakly `K`-compact values into a space ordered by a normal cone `K`. -/
theorem opNorm_apply_le_of_isKLipschitzAt {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {l : ℝ} {e : X} (hlip : SetValuedMap.IsKLipschitzAt K F zbar l e)
    (hval : ∀ᶠ z in 𝓝 zbar, (F z).Nonempty ∧ K.IsWeaklyKCompact (F z))
    (hnorm : K.IsNormal) :
    ∃ α > (0 : ℝ),
      (∀ x ∈ K, ∀ y ∈ K, y - x ∈ K → ‖x‖ ≤ α * ‖y‖) ∧
      ∀ T ∈ SetValuedMap.conicFrechetSubdiff K F zbar,
        ∀ u ∈ Metric.sphere (0 : Z) 1 ∩ T ⁻¹' ((K : Set X) ∪ -(K : Set X)),
          ‖T u‖ ≤ α * l * ‖e‖ ∧ ‖T u‖ ≤ α * l := by
  obtain ⟨α, hα, hα_bound⟩ := ProperCone.isNormal_iff_exists_pos_norm_le.mp hnorm
  have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp hlip.2.1.1
  refine ⟨α, hα, hα_bound, fun T hT u hu ↦ ?_⟩
  have hbound : ‖T u‖ ≤ α * l * ‖e‖ := by
    rcases hu.2 with huK | huNegK
    · exact opNorm_apply_le_of_mem_cone hlip hval hα_bound hT hu.1 huK
    · have hneg_sphere : -u ∈ Metric.sphere (0 : Z) 1 := by simpa using hu.1
      have hneg_cone : T (-u) ∈ K := by
        rw [T.map_neg]
        exact Set.mem_neg.mp huNegK
      simpa only [T.map_neg, norm_neg] using
        opNorm_apply_le_of_mem_cone hlip hval hα_bound hT hneg_sphere hneg_cone
  exact ⟨hbound, by simpa only [he_norm, mul_one] using hbound⟩

end KLipschitzAndNormal

/-! ### Sharp weak minima and Bouligand necessary optimality conditions -/

section SharpWeakMinDefs

variable {Z X : Type*} [SeminormedAddCommGroup Z]
  [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]

/-- A point `zbar ∈ M` is a *sharp weak minimum* for `F : Z → Set X` on `M` with modulus `μ > 0`
and direction `e ∈ (K : Set X) \ {0}` relative to a solid proper cone `K` if for all `z ∈ M`,
`¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))`. -/
def IsSharpWeakMinOn (K : ProperCone ℝ X) (F : Z → Set X) (M : Set Z) (zbar : Z)
    (μ : ℝ) (e : X) : Prop :=
  K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
    ∀ z ∈ M, ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))

/-- Definitional formula for `IsSharpWeakMinOn`. -/
lemma isSharpWeakMinOn_def (K : ProperCone ℝ X) (F : Z → Set X) (M : Set Z) (zbar : Z)
    (μ : ℝ) (e : X) :
    IsSharpWeakMinOn K F M zbar μ e =
      (K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
        ∀ z ∈ M, ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))) := rfl

/-- Characterization of `IsSharpWeakMinOn`. -/
@[simp, grind =] lemma isSharpWeakMinOn_iff {K : ProperCone ℝ X} {F : Z → Set X} {M : Set Z}
    {zbar : Z} {μ : ℝ} {e : X} :
    IsSharpWeakMinOn K F M zbar μ e ↔
      K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
        ∀ z ∈ M, ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X)) := Iff.rfl

/-- A point `zbar ∈ M` is a *local sharp weak minimum* for `F : Z → Set X` on `M` with modulus
`μ > 0` and direction `e ∈ (K : Set X) \ {0}` relative to a solid proper cone `K` if
`¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))` holds eventually in
`𝓝[M] zbar`. -/
def IsLocalSharpWeakMinOn (K : ProperCone ℝ X) (F : Z → Set X) (M : Set Z) (zbar : Z)
    (μ : ℝ) (e : X) : Prop :=
  K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
    ∀ᶠ z in 𝓝[M] zbar, ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))

/-- Definitional formula for `IsLocalSharpWeakMinOn`. -/
lemma isLocalSharpWeakMinOn_def (K : ProperCone ℝ X) (F : Z → Set X) (M : Set Z) (zbar : Z)
    (μ : ℝ) (e : X) :
    IsLocalSharpWeakMinOn K F M zbar μ e =
      (K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
        ∀ᶠ z in 𝓝[M] zbar,
          ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X))) := rfl

/-- Characterization of `IsLocalSharpWeakMinOn`. -/
@[simp, grind =] lemma isLocalSharpWeakMinOn_iff {K : ProperCone ℝ X} {F : Z → Set X} {M : Set Z}
    {zbar : Z} {μ : ℝ} {e : X} :
    IsLocalSharpWeakMinOn K F M zbar μ e ↔
      K.IsSolid ∧ zbar ∈ M ∧ 0 < μ ∧ e ∈ (K : Set X) \ {0} ∧
        ∀ᶠ z in 𝓝[M] zbar,
          ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X)) := Iff.rfl

/-- Every global sharp weak minimum on `M` is a local sharp weak minimum on `M`. -/
theorem IsSharpWeakMinOn.isLocalSharpWeakMinOn {K : ProperCone ℝ X} {F : Z → Set X} {M : Set Z}
    {zbar : Z} {μ : ℝ} {e : X} (h : IsSharpWeakMinOn K F M zbar μ e) :
    IsLocalSharpWeakMinOn K F M zbar μ e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, eventually_nhdsWithin_of_forall h.2.2.2.2⟩

end SharpWeakMinDefs

section SharpWeakMin

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma ball_subset_add_interior_of_ball_subset_add_cone {K : ProperCone ℝ X} (v₁ v₂ : X)
    {ε : ℝ} (hε : 0 < ε)
    (hsub : {v₁} + (2 * ε) • Metric.closedBall (0 : X) 1 ⊆ {v₂} + (K : Set X)) :
    {v₁} + ε • Metric.closedBall (0 : X) 1 ⊆ {v₂} + interior (K : Set X) := by
  rintro _ ⟨a, hv₁, w, hw, rfl⟩
  rw [Set.mem_singleton_iff] at hv₁
  rw [hv₁]
  rw [_root_.smul_unitClosedBall_of_nonneg hε.le, _root_.mem_closedBall_zero_iff] at hw
  have hw_int : (v₁ - v₂) + w ∈ interior (K : Set X) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds ((v₁ - v₂) + w) hε) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let y : X := z - (v₁ - v₂)
    have hy_norm : ‖y - w‖ < ε := by
      have hyw : y - w = z - ((v₁ - v₂) + w) := by dsimp only [y]; abel_nf
      rwa [hyw]
    have hy2 : y ∈ (2 * ε) • Metric.closedBall (0 : X) 1 := by
      rw [_root_.smul_unitClosedBall_of_nonneg (by positivity), _root_.mem_closedBall_zero_iff]
      calc
        ‖y‖ = ‖(y - w) + w‖ := by rw [sub_add_cancel y w]
        _ ≤ ‖y - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ε + ε := add_le_add hy_norm.le hw
        _ = 2 * ε := by ring
    obtain ⟨b, hv₂, k, hk, hvk⟩ := Set.mem_add.mp (hsub (Set.add_mem_add rfl hy2))
    rw [Set.mem_singleton_iff] at hv₂
    have hzk : z = k := by
      have hvy : v₁ + y = z + v₂ := by dsimp only [y]; abel_nf
      have hvk' : v₂ + k = v₁ + y := by rwa [← hv₂]
      rw [hvy, add_comm z v₂] at hvk'
      exact (add_left_cancel hvk').symm
    exact hzk ▸ hk
  have hsum_eq : v₂ + ((v₁ - v₂) + w) = v₁ + w := by abel_nf
  refine ⟨v₂, rfl, (v₁ - v₂) + w, hw_int, hsum_eq⟩

/-- Necessary optimality condition for a local sharp weak minimum (`\label{pr_sharp_d+}` and
subsequent remark): for every upper Fréchet subgradient `T ∈ conicUpperFrechetSubdiff K F zbar`
and Bouligand tangent vector `u ∈ tangentConeAt ℝ≥0 M zbar`,
`T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X)`. -/
theorem not_mem_sub_interior_of_isLocalSharpWeakMinOn {K : ProperCone ℝ X} {F : Z → Set X}
    {M : Set Z} {zbar : Z} {μ : ℝ} {e : X} (hmin : IsLocalSharpWeakMinOn K F M zbar μ e)
    {T : Z →L[ℝ] X} (hT : T ∈ SetValuedMap.conicUpperFrechetSubdiff K F zbar)
    {u : Z} (hu : u ∈ tangentConeAt ℝ≥0 M zbar) :
    T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X) := by
  obtain ⟨_, hzbarM, hμ, _, hloc⟩ := hmin
  intro hTu
  rcases eq_or_ne u 0 with rfl | hu0
  · obtain ⟨_, rfl, k, hk, h0eq⟩ := Set.mem_sub.mp hTu
    simp only [norm_zero, mul_zero, zero_smul, T.map_zero, zero_sub] at h0eq
    have hk0 : k = 0 := neg_eq_zero.mp h0eq
    have h0int : (0 : X) ∈ interior (K : Set X) := hk0 ▸ hk
    have hnot_self := hloc.self_of_nhdsWithin hzbarM
    apply hnot_self
    intro y hy
    refine ⟨y - (μ * ‖zbar - zbar‖) • e, ⟨y, hy, _, rfl, rfl⟩, 0, h0int, ?_⟩
    simp
  · obtain ⟨_, rfl, k₀, hk₀, hTu_eq⟩ := Set.mem_sub.mp hTu
    obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hk₀)
    let ε : ℝ := r / 8
    have hε : 0 < ε := by positivity
    have hTu_ball : {T u} + (4 * ε) • Metric.closedBall (0 : X) 1 ⊆
        {(μ * ‖u‖) • e} - interior (K : Set X) := by
      rintro _ ⟨_, rfl, w, hw, rfl⟩
      rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
        _root_.mem_closedBall_zero_iff] at hw
      have hk_mem : k₀ - w ∈ interior (K : Set X) := by
        have hsub_int : Metric.ball k₀ r ⊆ interior (K : Set X) := by
          simpa [Metric.isOpen_ball.interior_eq] using interior_mono hrball
        apply hsub_int
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith [show ε = r / 8 from rfl]
      refine ⟨(μ * ‖u‖) • e, rfl, k₀ - w, hk_mem, ?_⟩
      change (μ * ‖u‖) • e - (k₀ - w) = T u + w
      rw [← sub_add, hTu_eq]
    rcases exists_fun_of_mem_tangentConeAt hu with ⟨ι, l, hl, c, d, hd₀, hdM, hcd⟩
    have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hev_norm : ∀ᶠ i in l, ‖u‖ / 2 < ‖c i • d i‖ :=
      (hcd.norm).eventually (lt_mem_nhds (half_lt_self hunorm_pos))
    have hev_Tu : ∀ᶠ i in l, ‖T (c i • d i) - T u‖ < ε :=
      (Metric.tendsto_nhds.mp ((T.continuous.tendsto u).comp hcd) ε hε).mono fun i hi ↦ by
        simpa [dist_eq_norm] using hi
    have hev_unorm : ∀ᶠ i in l, |μ * ‖u‖ - μ * ‖c i • d i‖| * ‖e‖ < ε := by
      have htend : Tendsto (fun i ↦ |μ * ‖u‖ - μ * ‖c i • d i‖| * ‖e‖) l (𝓝 0) := by
        have hlim : Tendsto (fun i ↦ μ * ‖u‖ - μ * ‖c i • d i‖) l (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := μ * ‖u‖)).sub
            ((tendsto_const_nhds (x := μ)).mul hcd.norm)
        simpa using hlim.abs.mul_const ‖e‖
      exact htend.eventually (gt_mem_nhds hε)
    have hev_u_upper : ∀ᶠ i in l, ‖c i • d i‖ < ‖u‖ + 1 :=
      (hcd.norm).eventually (gt_mem_nhds (lt_add_one ‖u‖))
    let ε' : ℝ := ε / (‖u‖ + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hball_upper⟩ :=
      (SetValuedMap.mem_conicUpperFrechetSubdiff_iff_subset.mp hT) ε' hε'
    have hzd_tendsto : Tendsto (fun i ↦ zbar + d i) l (𝓝 zbar) := by
      simpa using tendsto_const_nhds.add hd₀
    have hev_d_ball : ∀ᶠ i in l, zbar + d i ∈ Metric.ball zbar δ :=
      hzd_tendsto.eventually (Metric.ball_mem_nhds zbar hδ)
    have hzd_nhds : Tendsto (fun i ↦ zbar + d i) l (𝓝[M] zbar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzd_tendsto, hdM⟩
    have hev_loc : ∀ᶠ i in l,
        ¬ (F zbar ⊆ F (zbar + d i) - {(μ * ‖zbar + d i - zbar‖) • e} + interior (K : Set X)) :=
      hzd_nhds.eventually hloc
    obtain ⟨i, hi_norm, hi_Tu, hi_unorm, hi_u_up, hi_ball, hi_not⟩ :=
      (hev_norm.and (hev_Tu.and (hev_unorm.and (hev_u_upper.and (hev_d_ball.and hev_loc))))).exists
    let ui : Z := c i • d i
    have hci_pos : 0 < (c i : ℝ) := by
      by_contra! hle
      have hci0 : (c i : ℝ) = 0 := le_antisymm hle (c i).coe_nonneg
      have hci0' : c i = 0 := NNReal.eq hci0
      simp [hci0'] at hi_norm
      linarith
    let ti : ℝ := (c i : ℝ)⁻¹
    have hti_pos : 0 < ti := inv_pos.mpr hci_pos
    have hdi_eq : d i = ti • ui := by
      dsimp only [ti, ui]
      rw [NNReal.smul_def, inv_smul_smul₀ hci_pos.ne']
    have hstep1 : {T ui} + (3 * ε) • Metric.closedBall (0 : X) 1 ⊆
        {T u} + (4 * ε) • Metric.closedBall (0 : X) 1 := by
      rintro _ ⟨_, rfl, w, hw, rfl⟩
      rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
        _root_.mem_closedBall_zero_iff] at hw
      refine ⟨T u, rfl, (T ui - T u) + w, ?_, by abel⟩
      rw [_root_.smul_unitClosedBall_of_nonneg (by positivity), _root_.mem_closedBall_zero_iff]
      calc
        ‖(T ui - T u) + w‖ ≤ ‖T ui - T u‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ε + 3 * ε := add_le_add hi_Tu.le hw
        _ = 4 * ε := by ring
    have hstep2 : {(μ * ‖u‖) • e} - interior (K : Set X) ⊆
        {(μ * ‖ui‖) • e} - interior (K : Set X) + ε • Metric.closedBall (0 : X) 1 := by
      rintro _ ⟨_, rfl, k, hk, rfl⟩
      refine ⟨(μ * ‖ui‖) • e - k, ⟨(μ * ‖ui‖) • e, rfl, k, hk, rfl⟩,
        (μ * ‖u‖ - μ * ‖ui‖) • e, ?_, ?_⟩
      · rw [_root_.smul_unitClosedBall_of_nonneg hε.le, _root_.mem_closedBall_zero_iff,
          norm_smul, Real.norm_eq_abs]
        exact hi_unorm.le
      · change ((μ * ‖ui‖) • e - k) + (μ * ‖u‖ - μ * ‖ui‖) • e = (μ * ‖u‖) • e - k
        rw [sub_smul]; abel
    have hstep3 : ({T ui} + (2 * ε) • Metric.closedBall (0 : X) 1) +
        ε • Metric.closedBall (0 : X) 1 ⊆
        ε • Metric.closedBall (0 : X) 1 + ({(μ * ‖ui‖) • e} - (K : Set X)) := by
      have hassoc : ({T ui} + (2 * ε) • Metric.closedBall (0 : X) 1) +
          ε • Metric.closedBall (0 : X) 1 =
          {T ui} + (3 * ε) • Metric.closedBall (0 : X) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨_, rfl, w₁, hw₁, rfl⟩, w₂, hw₂, rfl⟩
          rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
            _root_.mem_closedBall_zero_iff] at hw₁ hw₂
          refine ⟨T ui, rfl, w₁ + w₂, ?_, (add_assoc _ _ _).symm⟩
          rw [_root_.smul_unitClosedBall_of_nonneg (by positivity), _root_.mem_closedBall_zero_iff]
          calc
            ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le _ _
            _ ≤ 2 * ε + ε := add_le_add hw₁ hw₂
            _ = 3 * ε := by ring
        · rintro ⟨_, rfl, w, hw, rfl⟩
          rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
            _root_.mem_closedBall_zero_iff] at hw
          refine ⟨T ui + (2 / 3 : ℝ) • w, ⟨T ui, rfl, (2 / 3 : ℝ) • w, ?_, rfl⟩,
            (1 / 3 : ℝ) • w, ?_, ?_⟩
          · rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
              _root_.mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith
          · rw [_root_.smul_unitClosedBall_of_nonneg hε.le, _root_.mem_closedBall_zero_iff,
              norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith
          · change T ui + (2 / 3 : ℝ) • w + (1 / 3 : ℝ) • w = T ui + w
            rw [add_assoc, ← add_smul]; norm_num
      rw [hassoc, add_comm (ε • Metric.closedBall (0 : X) 1)]
      exact (hstep1.trans (hTu_ball.trans hstep2)).trans
        (Set.add_subset_add_right (Set.sub_subset_sub_left interior_subset))
    have hBall_ne : (ε • Metric.closedBall (0 : X) 1).Nonempty :=
      ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩⟩
    have hBall_bdd : Bornology.IsBounded (ε • Metric.closedBall (0 : X) 1) := by
      change Bornology.IsBounded ((ε • ContinuousLinearMap.id ℝ X) '' Metric.closedBall (0 : X) 1)
      exact (ε • ContinuousLinearMap.id ℝ X).lipschitzWith.isBounded_image
        Metric.isBounded_closedBall
    have hKsub_closed : IsClosed ({(μ * ‖ui‖) • e} - (K : Set X)) := by
      have heq : {(μ * ‖ui‖) • e} - (K : Set X) =
          (fun x : X ↦ (μ * ‖ui‖) • e - x) ⁻¹' (K : Set X) := by
        ext x
        constructor
        · rintro ⟨_, rfl, k, hk, rfl⟩
          change (μ * ‖ui‖) • e - ((μ * ‖ui‖) • e - k) ∈ (K : Set X)
          simpa using hk
        · intro hx
          exact ⟨(μ * ‖ui‖) • e, rfl, (μ * ‖ui‖) • e - x, hx, sub_sub_cancel _ _⟩
      rw [heq]
      exact K.isClosed.preimage (continuous_const.sub continuous_id)
    have hKsub_conv : Convex ℝ ({(μ * ‖ui‖) • e} - (K : Set X)) :=
      (convex_singleton _).sub K.convex
    have hcancel := radstrom_cancel_of_isBounded hKsub_closed hKsub_conv hBall_ne hBall_bdd hstep3
    have hneg_2eps : {-T ui} + (2 * ε) • Metric.closedBall (0 : X) 1 ⊆
        {-((μ * ‖ui‖) • e)} + (K : Set X) := by
      rintro _ ⟨_, rfl, w, hw, rfl⟩
      rw [_root_.smul_unitClosedBall_of_nonneg (by positivity),
        _root_.mem_closedBall_zero_iff] at hw
      have hnegw : -w ∈ (2 * ε) • Metric.closedBall (0 : X) 1 := by
        rw [_root_.smul_unitClosedBall_of_nonneg (by positivity), _root_.mem_closedBall_zero_iff,
          norm_neg]
        exact hw
      obtain ⟨_, rfl, k, hk, hsub_eq⟩ := Set.mem_sub.mp (hcancel (Set.add_mem_add rfl hnegw))
      refine ⟨-((μ * ‖ui‖) • e), rfl, k, hk, ?_⟩
      change -((μ * ‖ui‖) • e) + k = -T ui + w
      have hsub_eq' : (μ * ‖ui‖) • e - k = T ui + -w := hsub_eq
      calc
        -((μ * ‖ui‖) • e) + k = -((μ * ‖ui‖) • e - k) := by abel
        _ = -(T ui + -w) := by rw [hsub_eq']
        _ = -T ui + w := by abel
    have hneg_eps : {-T ui} + ε • Metric.closedBall (0 : X) 1 ⊆
        {-((μ * ‖ui‖) • e)} + interior (K : Set X) :=
      ball_subset_add_interior_of_ball_subset_add_cone (-T ui) (-((μ * ‖ui‖) • e)) hε hneg_2eps
    apply hi_not
    intro y hy
    obtain ⟨_, ⟨f₁, hf₁, k₁, hk₁, rfl⟩, w, hw, hy_eq⟩ :=
      Set.mem_add.mp (hball_upper (zbar + d i) hi_ball (Set.add_mem_add hy rfl))
    have hdiff_sub : zbar + d i - zbar = ti • ui := by simp [hdi_eq]
    rw [hdiff_sub] at hy_eq hw
    have hw_bound : ‖w‖ ≤ ε * ti := by
      rw [_root_.smul_unitClosedBall_of_nonneg (mul_nonneg hε'.le (norm_nonneg _)),
        _root_.mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hti_pos.le] at hw
      have hmul : ε' * (ti * ‖ui‖) ≤ ε' * (ti * (‖u‖ + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hi_u_up.le hti_pos.le) hε'.le
      have hcancel' : ε' * (ti * (‖u‖ + 1)) = ε * ti := by
        dsimp only [ε']
        have hpos : ‖u‖ + 1 ≠ 0 := by positivity
        field_simp
      linarith
    have hscaled_mem : -(ti • T ui) + w ∈ {-((μ * ‖ti • ui‖) • e)} + interior (K : Set X) := by
      have hw' : ti⁻¹ • w ∈ ε • Metric.closedBall (0 : X) 1 := by
        rw [_root_.smul_unitClosedBall_of_nonneg hε.le, _root_.mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hti_pos.le), inv_mul_le_iff₀ hti_pos]
        linarith
      obtain ⟨_, rfl, k₂, hk₂, hmem_eq⟩ := Set.mem_add.mp (hneg_eps (Set.add_mem_add rfl hw'))
      have hk₂' : ti • k₂ ∈ interior (K : Set X) := by
        let h : X ≃ₜ X := Homeomorph.smulOfNeZero ti hti_pos.ne'
        refine interior_mono (by rintro _ ⟨z, hz, rfl⟩; exact K.smul_mem hz hti_pos.le :
          h '' (K : Set X) ⊆ (K : Set X)) ?_
        rw [← h.image_interior]
        exact ⟨k₂, hk₂, rfl⟩
      refine ⟨-((μ * ‖ti • ui‖) • e), rfl, ti • k₂, hk₂', ?_⟩
      have hsc : ti • (-((μ * ‖ui‖) • e) + k₂) = ti • (-T ui + ti⁻¹ • w) :=
        congrArg (ti • ·) hmem_eq
      rw [smul_add, smul_add, smul_neg, smul_neg, smul_inv_smul₀ hti_pos.ne', smul_smul] at hsc
      rw [norm_smul, Real.norm_of_nonneg hti_pos.le]
      have hmul_assoc : (ti * (μ * ‖ui‖)) • e = (μ * (ti * ‖ui‖)) • e := by ring_nf
      rwa [hmul_assoc] at hsc
    obtain ⟨_, rfl, k₂, hk₂, hsc_eq⟩ := Set.mem_add.mp hscaled_mem
    have hT_sc : T (ti • ui) = ti • T ui := T.map_smul ti ui
    have hy_eq' : f₁ + k₁ + w = y + T (ti • ui) := hy_eq
    refine ⟨f₁ - (μ * ‖zbar + d i - zbar‖) • e, ⟨f₁, hf₁, _, rfl, rfl⟩,
      k₂ + k₁, ?_, ?_⟩
    · rw [← K.interior_add_cone_eq]
      exact Set.add_mem_add hk₂ hk₁
    · rw [hdiff_sub]
      calc
        f₁ - (μ * ‖ti • ui‖) • e + (k₂ + k₁)
          = f₁ + (-((μ * ‖ti • ui‖) • e) + k₂) + k₁ := by
            rw [sub_eq_add_neg]; ac_rfl
        _ = f₁ + (-(ti • T ui) + w) + k₁ := by rw [hsc_eq]
        _ = (f₁ + k₁ + w) - ti • T ui := by
            rw [sub_eq_add_neg]; ac_rfl
        _ = (y + T (ti • ui)) - ti • T ui := by rw [hy_eq']
        _ = y := by rw [hT_sc, add_sub_cancel_right]

/-- Necessary optimality condition for a global sharp weak minimum:
for every `T ∈ conicUpperFrechetSubdiff K F zbar` and `u ∈ tangentConeAt ℝ≥0 M zbar`,
`T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X)`. -/
theorem not_mem_sub_interior_of_isSharpWeakMinOn {K : ProperCone ℝ X} {F : Z → Set X}
    {M : Set Z} {zbar : Z} {μ : ℝ} {e : X} (hmin : IsSharpWeakMinOn K F M zbar μ e)
    {T : Z →L[ℝ] X} (hT : T ∈ SetValuedMap.conicUpperFrechetSubdiff K F zbar)
    {u : Z} (hu : u ∈ tangentConeAt ℝ≥0 M zbar) :
    T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X) :=
  not_mem_sub_interior_of_isLocalSharpWeakMinOn hmin.isLocalSharpWeakMinOn hT hu

private lemma mem_tangentConeAt_of_seq_pos {M : Set Z} {zbar u : Z} {t : ℕ → ℝ} {v : ℕ → Z}
    (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 u))
    (hM : ∀ n, zbar + t n • v n ∈ M) :
    u ∈ tangentConeAt ℝ≥0 M zbar := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(t n)⁻¹, inv_nonneg.mpr (htpos n).le⟩
  let d : ℕ → Z := fun n ↦ t n • v n
  refine mem_tangentConeAt_of_seq atTop c d ?_ (Eventually.of_forall hM) ?_
  · simpa [zero_smul] using ht0.smul hv
  · refine hv.congr fun n ↦ ?_
    change v n = (t n)⁻¹ • (t n • v n)
    rw [inv_smul_smul₀ (htpos n).ne']

/-- Sequential Bouligand corollary of `not_mem_sub_interior_of_isLocalSharpWeakMinOn`. -/
theorem not_mem_sub_interior_of_isLocalSharpWeakMinOn_seq {K : ProperCone ℝ X} {F : Z → Set X}
    {M : Set Z} {zbar : Z} {μ : ℝ} {e : X} (hmin : IsLocalSharpWeakMinOn K F M zbar μ e)
    {T : Z →L[ℝ] X} (hT : T ∈ SetValuedMap.conicUpperFrechetSubdiff K F zbar)
    {u : Z} (t : ℕ → ℝ) (v : ℕ → Z) (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 u)) (hM : ∀ n, zbar + t n • v n ∈ M) :
    T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X) :=
  not_mem_sub_interior_of_isLocalSharpWeakMinOn hmin hT
    (mem_tangentConeAt_of_seq_pos htpos ht0 hv hM)

/-- Sequential Bouligand corollary of `not_mem_sub_interior_of_isSharpWeakMinOn`. -/
theorem not_mem_sub_interior_of_isSharpWeakMinOn_seq {K : ProperCone ℝ X} {F : Z → Set X}
    {M : Set Z} {zbar : Z} {μ : ℝ} {e : X} (hmin : IsSharpWeakMinOn K F M zbar μ e)
    {T : Z →L[ℝ] X} (hT : T ∈ SetValuedMap.conicUpperFrechetSubdiff K F zbar)
    {u : Z} (t : ℕ → ℝ) (v : ℕ → Z) (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 u)) (hM : ∀ n, zbar + t n • v n ∈ M) :
    T u ∉ {(μ * ‖u‖) • e} - interior (K : Set X) :=
  not_mem_sub_interior_of_isLocalSharpWeakMinOn_seq
    hmin.isLocalSharpWeakMinOn hT t v htpos ht0 hv hM

end SharpWeakMin

/-! ### Scalar and product order-interval subdifferential formulas -/

section IntervalSubdiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local instance : IsOrderedAddMonoid (ℝ × ℝ) where
  add_le_add_left _ _ h c := ⟨add_le_add_left h.1 c.1, add_le_add_left h.2 c.2⟩

local instance : PosSMulMono ℝ (ℝ × ℝ) :=
  PosSMulMono.of_smul_nonneg fun _ ha _ hb ↦ ⟨mul_nonneg ha hb.1, mul_nonneg ha hb.2⟩

local instance : OrderClosedTopology (ℝ × ℝ) where
  isClosed_le' := by
    have heq : {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ≤ p.2} =
        {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 ≤ p.2.1} ∩
          {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 ≤ p.2.2} := by
      ext p; rfl
    rw [heq]
    exact (isClosed_le (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (continuous_snd.comp continuous_fst)
        (continuous_snd.comp continuous_snd))

/-- For an interval-valued map `z ↦ Set.Icc (f z) (g z)` with `f ≤ g` and `HasFDerivAt f f' zbar`,
the intersection of the lower and upper conic Fréchet subdifferentials relative to
`ProperCone.positive ℝ ℝ` is `{f'}`. -/
theorem conicFrechetSubdiff_inter_upper_Icc_eq_singleton {f g : Z → ℝ} (hfg : ∀ z, f z ≤ g z)
    {zbar : Z} {f' : Z →L[ℝ] ℝ} (hf' : HasFDerivAt f f' zbar) :
    SetValuedMap.conicFrechetSubdiff (ProperCone.positive ℝ ℝ)
        (fun z ↦ Set.Icc (f z) (g z)) zbar ∩
      SetValuedMap.conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ)
        (fun z ↦ Set.Icc (f z) (g z)) zbar = {f'} := by
  rw [SetValuedMap.conicFrechetSubdiff_Icc_positive hfg zbar,
    SetValuedMap.conicUpperFrechetSubdiff_Icc_positive hfg zbar]
  ext T
  rw [Set.mem_inter_iff, Set.mem_singleton_iff,
    ← SetValuedMap.hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper]
  exact ⟨fun hT ↦ hT.unique hf', fun hT ↦ hT ▸ hf'⟩

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
private lemma epigraphMap_prod_Icc_positive {f₁ g₁ f₂ g₂ : Z → ℝ}
    (hfg₁ : ∀ z, f₁ z ≤ g₁ z) (hfg₂ : ∀ z, f₂ z ≤ g₂ z) (z : Z) :
    SetValuedMap.epigraphMap (ProperCone.positive ℝ (ℝ × ℝ))
      (fun w ↦ Set.Icc (f₁ w) (g₁ w) ×ˢ Set.Icc (f₂ w) (g₂ w)) z =
      Set.Ici (f₁ z) ×ˢ Set.Ici (f₂ z) := by
  ext ⟨y₁, y₂⟩
  rw [SetValuedMap.mem_epigraphMap_iff]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨k₁, k₂⟩, hk, hsum⟩
    rw [ProperCone.mem_positive, Prod.le_def] at hk
    rw [Set.mem_Icc] at ha₁ ha₂
    obtain ⟨hsum₁, hsum₂⟩ := Prod.mk.inj hsum
    dsimp only at ha₁ ha₂ hk hsum₁ hsum₂
    change 0 ≤ k₁ ∧ 0 ≤ k₂ at hk
    rw [Set.mem_prod, Set.mem_Ici, Set.mem_Ici]
    exact ⟨by linarith [ha₁.1, hk.1, hsum₁], by linarith [ha₂.1, hk.2, hsum₂]⟩
  · rintro ⟨hy₁, hy₂⟩
    have hex : ∀ (a b y : ℝ), a ≤ b → a ≤ y → ∃ x, a ≤ x ∧ x ≤ b ∧ 0 ≤ y - x := by
      intro a b y hab hay
      rcases le_or_gt y b with hyb | hyb
      · exact ⟨y, hay, hyb, sub_nonneg.mpr le_rfl⟩
      · exact ⟨b, hab, le_rfl, sub_nonneg.mpr hyb.le⟩
    obtain ⟨x₁, hx₁a, hx₁b, hk₁⟩ := hex (f₁ z) (g₁ z) y₁ (hfg₁ z) hy₁
    obtain ⟨x₂, hx₂a, hx₂b, hk₂⟩ := hex (f₂ z) (g₂ z) y₂ (hfg₂ z) hy₂
    refine ⟨(x₁, x₂), ⟨⟨hx₁a, hx₁b⟩, ⟨hx₂a, hx₂b⟩⟩, (y₁ - x₁, y₂ - x₂),
      ProperCone.mem_positive.mpr ⟨hk₁, hk₂⟩, ?_⟩
    exact Prod.ext (add_sub_cancel x₁ y₁) (add_sub_cancel x₂ y₂)

private lemma prod_Ici_add_singleton_add_ball_eq (a₁ a₂ b₁ b₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (Set.Ici a₁ ×ˢ Set.Ici a₂) + {(b₁, b₂)} + r • Metric.closedBall (0 : ℝ × ℝ) 1 =
      (Set.Ici a₁ + {b₁} + r • Metric.closedBall (0 : ℝ) 1) ×ˢ
        (Set.Ici a₂ + {b₂} + r • Metric.closedBall (0 : ℝ) 1) := by
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_add, Set.mem_prod, Set.mem_singleton_iff, exists_eq_left,
    _root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff, Prod.norm_def,
    max_le_iff, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨u₁, u₂, ⟨hu₁, hu₂⟩, rfl, rfl⟩, w₁, w₂, ⟨hw₁, hw₂⟩, rfl, rfl⟩
    exact ⟨⟨u₁ + b₁, ⟨u₁, hu₁, rfl⟩, w₁, hw₁, rfl⟩, ⟨u₂ + b₂, ⟨u₂, hu₂, rfl⟩, w₂, hw₂, rfl⟩⟩
  · rintro ⟨⟨_, ⟨u₁, hu₁, rfl⟩, w₁, hw₁, hy₁⟩, ⟨_, ⟨u₂, hu₂, rfl⟩, w₂, hw₂, hy₂⟩⟩
    exact ⟨u₁ + b₁, u₂ + b₂, ⟨u₁, u₂, ⟨hu₁, hu₂⟩, rfl, rfl⟩, w₁, w₂, ⟨hw₁, hw₂⟩, hy₁, hy₂⟩

/-- Componentwise characterization of `SetValuedMap.conicFrechetSubdiff` for a planar product
of order intervals relative to `ProperCone.positive ℝ (ℝ × ℝ)`. -/
theorem mem_conicFrechetSubdiff_prod_Icc_iff {f₁ g₁ f₂ g₂ : Z → ℝ}
    (hfg₁ : ∀ z, f₁ z ≤ g₁ z) (hfg₂ : ∀ z, f₂ z ≤ g₂ z) {zbar : Z} {T : Z →L[ℝ] ℝ × ℝ} :
    T ∈ SetValuedMap.conicFrechetSubdiff (ProperCone.positive ℝ (ℝ × ℝ))
        (fun z ↦ Set.Icc (f₁ z) (g₁ z) ×ˢ Set.Icc (f₂ z) (g₂ z)) zbar ↔
      ContinuousLinearMap.fst ℝ ℝ ℝ ∘L T ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ (f₁ z : EReal)) zbar ∧
      ContinuousLinearMap.snd ℝ ℝ ℝ ∘L T ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ (f₂ z : EReal)) zbar := by
  rw [SetValuedMap.mem_conicFrechetSubdiff_iff_ball,
    ← SetValuedMap.mem_conicFrechetSubdiff_singleton_positive_iff,
    ← SetValuedMap.mem_conicFrechetSubdiff_singleton_positive_iff,
    SetValuedMap.mem_conicFrechetSubdiff_iff_ball,
    SetValuedMap.mem_conicFrechetSubdiff_iff_ball]
  have hball_iff : ∀ (ε : ℝ) (hε : 0 < ε) (z : Z),
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ (ℝ × ℝ))
          (fun w ↦ Set.Icc (f₁ w) (g₁ w) ×ˢ Set.Icc (f₂ w) (g₂ w)) z ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ (ℝ × ℝ))
          (fun w ↦ Set.Icc (f₁ w) (g₁ w) ×ˢ Set.Icc (f₂ w) (g₂ w)) zbar +
          {T (z - zbar)} + (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ × ℝ) 1) ↔
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₁ w}) z ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₁ w}) zbar +
          {(ContinuousLinearMap.fst ℝ ℝ ℝ ∘L T) (z - zbar)} +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ) 1) ∧
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₂ w}) z ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₂ w}) zbar +
          {(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L T) (z - zbar)} +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ) 1) := by
    intro ε hε z
    have hr : 0 ≤ ε * ‖z - zbar‖ := mul_nonneg hε.le (norm_nonneg _)
    rw [epigraphMap_prod_Icc_positive hfg₁ hfg₂ z, epigraphMap_prod_Icc_positive hfg₁ hfg₂ zbar,
      SetValuedMap.epigraphMap_singleton_positive, SetValuedMap.epigraphMap_singleton_positive,
      SetValuedMap.epigraphMap_singleton_positive, SetValuedMap.epigraphMap_singleton_positive,
      prod_Ici_add_singleton_add_ball_eq _ _ _ _ hr, Set.prod_subset_prod_iff]
    simp [Set.nonempty_Ici.ne_empty]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hsub⟩ := h ε hε
      exact ⟨δ, hδ, fun z hz ↦ ((hball_iff ε hε z).mp (hsub z hz)).1⟩
    · obtain ⟨δ, hδ, hsub⟩ := h ε hε
      exact ⟨δ, hδ, fun z hz ↦ ((hball_iff ε hε z).mp (hsub z hz)).2⟩
  · rintro ⟨h₁, h₂⟩ ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := h₁ ε hε
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := h₂ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ (hball_iff ε hε z).mpr
      ⟨hsub₁ z (Metric.ball_subset_ball (min_le_left _ _) hz),
        hsub₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩⟩

/-- Componentwise characterization of `SetValuedMap.conicUpperFrechetSubdiff` for a planar product
of order intervals relative to `ProperCone.positive ℝ (ℝ × ℝ)`. -/
theorem mem_conicUpperFrechetSubdiff_prod_Icc_iff {f₁ g₁ f₂ g₂ : Z → ℝ}
    (hfg₁ : ∀ z, f₁ z ≤ g₁ z) (hfg₂ : ∀ z, f₂ z ≤ g₂ z) {zbar : Z} {T : Z →L[ℝ] ℝ × ℝ} :
    T ∈ SetValuedMap.conicUpperFrechetSubdiff (ProperCone.positive ℝ (ℝ × ℝ))
        (fun z ↦ Set.Icc (f₁ z) (g₁ z) ×ˢ Set.Icc (f₂ z) (g₂ z)) zbar ↔
      -(ContinuousLinearMap.fst ℝ ℝ ℝ ∘L T) ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ ((-f₁ z : ℝ) : EReal)) zbar ∧
      -(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L T) ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ ((-f₂ z : ℝ) : EReal)) zbar := by
  rw [SetValuedMap.mem_conicUpperFrechetSubdiff_iff_ball,
    ← SetValuedMap.mem_conicUpperFrechetSubdiff_singleton_positive_iff,
    ← SetValuedMap.mem_conicUpperFrechetSubdiff_singleton_positive_iff,
    SetValuedMap.mem_conicUpperFrechetSubdiff_iff_ball,
    SetValuedMap.mem_conicUpperFrechetSubdiff_iff_ball]
  have hball_iff : ∀ (ε : ℝ) (hε : 0 < ε) (z : Z),
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ (ℝ × ℝ))
          (fun w ↦ Set.Icc (f₁ w) (g₁ w) ×ˢ Set.Icc (f₂ w) (g₂ w)) zbar + {T (z - zbar)} ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ (ℝ × ℝ))
          (fun w ↦ Set.Icc (f₁ w) (g₁ w) ×ˢ Set.Icc (f₂ w) (g₂ w)) z +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ × ℝ) 1) ↔
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₁ w}) zbar +
          {(ContinuousLinearMap.fst ℝ ℝ ℝ ∘L T) (z - zbar)} ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₁ w}) z +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ) 1) ∧
      (SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₂ w}) zbar +
          {(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L T) (z - zbar)} ⊆
        SetValuedMap.epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f₂ w}) z +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : ℝ) 1) := by
    intro ε hε z
    have hr : 0 ≤ ε * ‖z - zbar‖ := mul_nonneg hε.le (norm_nonneg _)
    have h0_pair : (Set.Ici (f₁ z) ×ˢ Set.Ici (f₂ z)) + {((0 : ℝ), (0 : ℝ))} =
        Set.Ici (f₁ z) ×ˢ Set.Ici (f₂ z) := by
      ext ⟨x, y⟩; simp
    rw [epigraphMap_prod_Icc_positive hfg₁ hfg₂ zbar, epigraphMap_prod_Icc_positive hfg₁ hfg₂ z,
      SetValuedMap.epigraphMap_singleton_positive, SetValuedMap.epigraphMap_singleton_positive,
      SetValuedMap.epigraphMap_singleton_positive, SetValuedMap.epigraphMap_singleton_positive,
      ← h0_pair, prod_Ici_add_singleton_add_ball_eq _ _ 0 0 hr]
    have hprod_add : (Set.Ici (f₁ zbar) ×ˢ Set.Ici (f₂ zbar)) + {T (z - zbar)} =
        (Set.Ici (f₁ zbar) + {(T (z - zbar)).1}) ×ˢ
          (Set.Ici (f₂ zbar) + {(T (z - zbar)).2}) := by
      ext ⟨y₁, y₂⟩
      constructor
      · rintro ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, _, rfl, hsum⟩
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hsum
        exact ⟨⟨u₁, hu₁, (T (z - zbar)).1, rfl, h₁⟩,
          ⟨u₂, hu₂, (T (z - zbar)).2, rfl, h₂⟩⟩
      · rintro ⟨⟨u₁, hu₁, _, rfl, h₁⟩, ⟨u₂, hu₂, _, rfl, h₂⟩⟩
        exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, T (z - zbar), rfl, Prod.ext h₁ h₂⟩
    rw [hprod_add, Set.prod_subset_prod_iff]
    simp [Set.nonempty_Ici.ne_empty]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hsub⟩ := h ε hε
      exact ⟨δ, hδ, fun z hz ↦ ((hball_iff ε hε z).mp (hsub z hz)).1⟩
    · obtain ⟨δ, hδ, hsub⟩ := h ε hε
      exact ⟨δ, hδ, fun z hz ↦ ((hball_iff ε hε z).mp (hsub z hz)).2⟩
  · rintro ⟨h₁, h₂⟩ ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := h₁ ε hε
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := h₂ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ (hball_iff ε hε z).mpr
      ⟨hsub₁ z (Metric.ball_subset_ball (min_le_left _ _) hz),
        hsub₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩⟩

end IntervalSubdiff

/-! ### Perturbation stability and joint non-vacuity witness -/

section PerturbationStability

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ Z] in
/-- Perturbation stability bound for set-valued optimization problems (`arXiv:2307.07185`,
Section 3): under sharp weak minimality of `zbar` for `F` with modulus `μ`, `L`-Lipschitz-type
growth of `H` around `zbar` with `L < μ`, and `ε`-weak minimality of `zε` for `F + H` on `M`,
`‖zε - zbar‖ ≤ ε / (μ - L)`. -/
theorem norm_sub_le_of_perturbation_stability {K : ProperCone ℝ X} {F H : Z → Set X}
    {M : Set Z} {e : X} {μ L ε : ℝ} {zbar zε : Z}
    (he : e ∈ interior (K : Set X)) (hL : 0 < L) (hLμ : L < μ) (hε : 0 < ε)
    (hzbarM : zbar ∈ M) (hzεM : zε ∈ M)
    (hFε_ne : (F zε).Nonempty) (hHbar_ne : (H zbar).Nonempty)
    (hFε_conv : K.IsKConvex (F zε)) (hHbar_wk : K.IsWeaklyKCompact (H zbar))
    (hsharp : ∀ z ∈ M, ¬ (F zbar ⊆ F z - {(μ * ‖z - zbar‖) • e} + interior (K : Set X)))
    (hHlip : ∀ z ∈ M, H z + {(L * ‖z - zbar‖) • e} ⊆ H zbar + (K : Set X))
    (happrox : ∀ z ∈ M, F z + H z ⊆ (F zε + H zε) - {ε • e} + (K : Set X)) :
    ‖zε - zbar‖ ≤ ε / (μ - L) := by
  have hμL : 0 < μ - L := sub_pos.mpr hLμ
  have hμ : 0 < μ := hL.trans hLμ
  have _ := (⟨hFε_ne, hHbar_ne, hμ, hε⟩ :
    (F zε).Nonempty ∧ (H zbar).Nonempty ∧ 0 < μ ∧ 0 < ε)
  by_contra! hgt
  rw [div_lt_iff₀ hμL, mul_comm] at hgt
  let r : ℝ := (μ - L) * ‖zε - zbar‖ - ε
  have hr : 0 < r := sub_pos.mpr hgt
  have hre : r • e ∈ interior (K : Set X) := by
    let h : X ≃ₜ X := Homeomorph.smulOfNeZero r hr.ne'
    refine interior_mono (by rintro _ ⟨z, hz, rfl⟩; exact K.smul_mem hz hr.le :
      h '' (K : Set X) ⊆ (K : Set X)) ?_
    rw [← h.image_interior]
    exact ⟨e, he, rfl⟩
  have hnot_sum : ¬ (F zbar + H zbar ⊆
      F zε + H zbar - {(μ * ‖zε - zbar‖) • e} + interior (K : Set X)) := by
    intro hsum_sub
    have hKsolid : K.IsSolid := ⟨e, he⟩
    have hsub' : F zbar + H zbar ⊆
        H zbar + (F zε - {(μ * ‖zε - zbar‖) • e}) + interior (K : Set X) := by
      refine hsum_sub.trans fun x hx ↦ ?_
      obtain ⟨_, ⟨_, ⟨f, hf, hb, hhb, rfl⟩, _, rfl, rfl⟩, k, hk, rfl⟩ := Set.mem_add.mp hx
      refine ⟨hb + (f - (μ * ‖zε - zbar‖) • e),
        Set.add_mem_add hhb (Set.sub_mem_sub hf rfl), k, hk, ?_⟩
      change hb + (f - (μ * ‖zε - zbar‖) • e) + k = f + hb - (μ * ‖zε - zbar‖) • e + k
      abel
    have hcancel := radstrom_cancel_solid_weaklyKCompact hKsolid hHbar_wk hsub'
    have hshift_eq : F zε - {(μ * ‖zε - zbar‖) • e} = (-((μ * ‖zε - zbar‖) • e)) +ᵥ F zε := by
      ext x
      simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨y, hy, _, rfl, hyx⟩ ↦ ⟨y, hy, by rw [← hyx]; abel⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (μ * ‖zε - zbar‖) • e, rfl, by rw [← hyx]; abel⟩⟩
    have hshift_conv : K.IsKConvex (F zε - {(μ * ‖zε - zbar‖) • e}) := by
      rw [hshift_eq]; exact hFε_conv.vadd _
    rw [hshift_conv.convexHull_add_interior_eq] at hcancel
    exact hsharp zε hzεM hcancel
  apply hnot_sum
  intro x hx
  obtain ⟨_, ⟨_, ⟨fε, hfε, hε_mem, hhε, rfl⟩, _, rfl, rfl⟩, k₁, hk₁, hx_eq⟩ :=
    Set.mem_add.mp (happrox zbar hzbarM hx)
  obtain ⟨hbar, hhbar, k₂, hk₂, hH_eq⟩ :=
    Set.mem_add.mp (hHlip zε hzεM (Set.add_mem_add hhε rfl))
  refine ⟨fε + hbar - (μ * ‖zε - zbar‖) • e,
    ⟨fε + hbar, Set.add_mem_add hfε hhbar, _, rfl, rfl⟩,
    k₁ + k₂ + r • e, ?_, ?_⟩
  · rw [← K.add_interior_eq]
    exact Set.add_mem_add (K.add_mem hk₁ hk₂) hre
  · have hr_eq : r • e =
        (μ * ‖zε - zbar‖) • e - (L * ‖zε - zbar‖) • e - ε • e := by
      dsimp only [r]
      rw [sub_smul, sub_mul, sub_smul]
    have hH_eq' : hbar + k₂ = hε_mem + (L * ‖zε - zbar‖) • e := hH_eq
    calc
      fε + hbar - (μ * ‖zε - zbar‖) • e + (k₁ + k₂ + r • e)
        = fε + (hbar + k₂) - (μ * ‖zε - zbar‖) • e + k₁ + r • e := by abel
      _ = fε + (hε_mem + (L * ‖zε - zbar‖) • e) - (μ * ‖zε - zbar‖) • e + k₁ +
            ((μ * ‖zε - zbar‖) • e - (L * ‖zε - zbar‖) • e - ε • e) := by
          rw [hH_eq', hr_eq]
      _ = fε + hε_mem - ε • e + k₁ := by abel
      _ = x := hx_eq

/-- Joint intended-domain non-vacuity witness on `ℝ` with `K = ProperCone.positive ℝ ℝ`,
`M = Set.Ici (0 : ℝ)`, `F z = Set.Icc z (z + 1)`, and `H z = Set.Icc (-(z / 2)) (-(z / 2) + 1)`,
satisfying sharp weak minimality, the Bouligand upper-subdifferential necessary condition, and
perturbation stability simultaneously. -/
theorem sharpWeakMin_and_perturbation_joint_witness :
    let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let F : ℝ → Set ℝ := fun z ↦ Set.Icc z (z + 1)
    let H : ℝ → Set ℝ := fun z ↦ Set.Icc (-(z / 2)) (-(z / 2) + 1)
    let M : Set ℝ := Set.Ici (0 : ℝ)
    IsSharpWeakMinOn K F M 0 1 1 ∧
      IsLocalSharpWeakMinOn K F M 0 1 1 ∧
      ContinuousLinearMap.id ℝ ℝ ∈ SetValuedMap.conicUpperFrechetSubdiff K F 0 ∧
      (1 : ℝ) ∈ tangentConeAt ℝ≥0 M 0 ∧
      (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) 1 ∉
        {(1 * ‖(1 : ℝ)‖) • (1 : ℝ)} - interior (K : Set ℝ) ∧
      (∀ z ∈ M, H z + {((1 / 2) * ‖z - 0‖) • (1 : ℝ)} ⊆ H 0 + (K : Set ℝ)) ∧
      ‖(1 / 4 : ℝ) - 0‖ ≤ (1 / 4 : ℝ) / (1 - 1 / 2) := by
  intro K F H M
  have hK_int : interior (K : Set ℝ) = Set.Ioi (0 : ℝ) := by
    have hK_eq : (K : Set ℝ) = Set.Ici (0 : ℝ) := by
      ext x; exact ProperCone.mem_positive
    rw [hK_eq, interior_Ici]
  have h1_int : (1 : ℝ) ∈ interior (K : Set ℝ) := by
    rw [hK_int]; exact zero_lt_one
  have hsharp : IsSharpWeakMinOn K F M 0 1 1 := by
    refine ⟨⟨1, h1_int⟩, le_rfl, zero_lt_one,
      ⟨ProperCone.mem_positive.mpr zero_le_one, one_ne_zero⟩, fun z hz hsub ↦ ?_⟩
    have h0F : (0 : ℝ) ∈ F 0 := ⟨le_rfl, by norm_num⟩
    obtain ⟨_, ⟨y, hy, _, rfl, rfl⟩, k, hk, h0eq⟩ := Set.mem_add.mp (hsub h0F)
    rw [hK_int] at hk
    have hznorm : ‖z - 0‖ = z := by
      rw [sub_zero, Real.norm_of_nonneg hz]
    simp only [hznorm, one_mul, smul_eq_mul, mul_one] at h0eq
    have hy1 : z ≤ y := hy.1
    have hk0 : 0 < k := hk
    linarith
  have hupper : ContinuousLinearMap.id ℝ ℝ ∈ SetValuedMap.conicUpperFrechetSubdiff K F 0 := by
    rw [SetValuedMap.conicUpperFrechetSubdiff_Icc_positive (fun z ↦ by linarith)]
    exact (SetValuedMap.hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper.mp (hasFDerivAt_id 0)).2
  have htan : (1 : ℝ) ∈ tangentConeAt ℝ≥0 M 0 :=
    mem_tangentConeAt_of_seq_pos
      (t := fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) (v := fun _ : ℕ ↦ (1 : ℝ))
      (fun _ ↦ by positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div])
      tendsto_const_nhds
      fun n ↦ by
        change 0 ≤ 0 + ((n + 1 : ℝ))⁻¹ • (1 : ℝ)
        positivity
  have hnec := not_mem_sub_interior_of_isSharpWeakMinOn hsharp hupper htan
  have hH_lip : ∀ z ∈ M, H z + {((1 / 2) * ‖z - 0‖) • (1 : ℝ)} ⊆ H 0 + (K : Set ℝ) := by
    intro z hz y hy
    obtain ⟨h_val, hh, _, rfl, rfl⟩ := Set.mem_add.mp hy
    have hznorm : ‖z - 0‖ = z := by rw [sub_zero, Real.norm_of_nonneg hz]
    simp only [hznorm, smul_eq_mul, mul_one]
    refine ⟨0, ⟨by norm_num, by norm_num⟩, h_val + 1 / 2 * z,
      ProperCone.mem_positive.mpr (by linarith [hh.1]), zero_add _⟩
  have hstab : ‖(1 / 4 : ℝ) - 0‖ ≤ (1 / 4 : ℝ) / (1 - 1 / 2) := by
    have hH0_wk : K.IsWeaklyKCompact (H 0) :=
      (isCompact_Icc.isKCompact K ⟨0, by norm_num, by norm_num⟩).isWeaklyKCompact
    refine norm_sub_le_of_perturbation_stability (K := K) (F := F) (H := H) (M := M)
      (e := 1) (μ := 1) (L := 1 / 2) (ε := 1 / 4) (zbar := 0) (zε := 1 / 4)
      h1_int (by norm_num) (by norm_num) (by norm_num) le_rfl
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      ⟨1 / 4, le_rfl, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩
      (convex_Icc _ _).isKConvex hH0_wk
      hsharp.2.2.2.2
      hH_lip
      (fun z hz y hy ↦ ?_)
    obtain ⟨f_val, hf, h_val, hh, rfl⟩ := Set.mem_add.mp hy
    have hz0 : 0 ≤ z := hz
    have hsum_mem : (1 / 4 : ℝ) + -(1 / 4 / 2) ∈ F (1 / 4) + H (1 / 4) :=
      Set.add_mem_add ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    refine ⟨(1 / 4 + -(1 / 4 / 2)) - (1 / 4 : ℝ) • 1,
      ⟨1 / 4 + -(1 / 4 / 2), hsum_mem, _, rfl, rfl⟩,
      f_val + h_val - ((1 / 4 + -(1 / 4 / 2)) - (1 / 4 : ℝ) • 1),
      ProperCone.mem_positive.mpr (by simp only [smul_eq_mul, mul_one]; linarith [hf.1, hh.1]),
      by ring⟩
  exact ⟨hsharp, hsharp.isLocalSharpWeakMinOn, hupper, htan, hnec, hH_lip, hstab⟩

end PerturbationStability

end Papers.arxiv_2307_07185
