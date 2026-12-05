module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonZygmundBMO

/-!
# Cocycle Gluing, Global Representative $\widetilde{T}$, and Rank-One Perturbation

This module establishes the cocycle constant-difference property across cubes for the localized
Calderón–Zygmund operator $T_Q$ on $\mathrm{BMO}(\mathbb{R}^d)$, constructs the global
representative $\widetilde{T} f$ via dyadic cocycle gluing from $Q_0$, proves its seminorm
equality and unit-cube average bound, establishes the repaired rank-one perturbation identity on
compactly supported $L^2$ functions, and provides an explicit counterexample disproving the
misprinted perturbation formula in the source paper, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.ae_localCZBMO_sub_eq_const`,
  `Papers.arxiv_2308_10887.cubeOsc_localCZBMO_eq_of_subset`.
* `Papers.arxiv_2308_10887.exhaustCube`, `Papers.arxiv_2308_10887.exhaustIndex`,
  `Papers.arxiv_2308_10887.cocycleStep`, `Papers.arxiv_2308_10887.cocycleShift`,
  `Papers.arxiv_2308_10887.tildeCZOp`, `Papers.arxiv_2308_10887.opBMOSeminorm`,
  `Papers.arxiv_2308_10887.cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm`,
  `Papers.arxiv_2308_10887.exists_enorm_cubeAvg_tildeCZOp_unitCube_le`.
* `Papers.arxiv_2308_10887.ae_sub_tildeCZOp_eq_integral`,
  `Papers.arxiv_2308_10887.not_vasin_perturbation_formula`.

## Source correspondence

* `main.tex`: §2.3 (lines 361–402: cocycle property, global
  representative $\widetilde{T}$, unit-cube mean bound, and rank-one perturbation identity).

## Formalization Notes

* In `main.tex` §2.3 (line 402), the rank-one perturbation formula
  for $Tf(x) - \widetilde{T}f(x)$ ($x \in Q_0$) is printed as
  $\int_{\mathbb{R}^d \setminus 2Q_0} K(0, y)(f(y) - f_{2Q_0})\,dy$, whereas the true identity is
  $\int_{\mathbb{R}^d \setminus 2Q_0} K(0, y) f(y)\,dy$ (`ae_sub_tildeCZOp_eq_integral`); the
  extra $-f_{2Q_0}$ term fails to be integrable at infinity when $f_{2Q_0} \neq 0$ and fails even
  for integrable kernels (`not_vasin_perturbation_formula`).
-/

@[expose] public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)
local notation "L2Space" d:arg => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Cocycle property, global representative $\widetilde{T}$, and rank-one perturbation -/

section CocycleAndTildeOp

private lemma ae_localCZBounded_sub_eq_const_of_dilate_subset {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {Q₁ Q₂ : Cube d}
    (hsub : (Q₁.dilate 2 two_pos).toSet ⊆ Q₂.toSet)
    {g : RSpace d → ℝ} (hg : MemCubeBMO g) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Q₁.toSet,
      localCZBounded T K Q₂ g x - localCZBounded T K Q₁ g x = c := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  set D₁ := Q₁.dilate 2 two_pos; set D₂ := Q₂.dilate 2 two_pos
  have hD₁_D₂ : D₁.toSet ⊆ D₂.toSet :=
    hsub.trans (Q₂.toSet_subset_dilate_of_one_le two_pos one_le_two)
  have hgD₁ : MemLp g 2 (volume.restrict D₁.toSet) := hg.memLp_two_restrict D₁
  have hgD₂ : MemLp g 2 (volume.restrict D₂.toSet) := hg.memLp_two_restrict D₂
  let s : Set (RSpace d) := D₂.toSet \ interior D₁.toSet
  have hQ₁_not_s : ∀ x ∈ Q₁.toSet, x ∉ s := fun x hx hxs ↦
    hxs.2 (Q₁.toSet_subset_interior_dilate_of_one_lt two_pos one_lt_two hx)
  have hdiff_memLp : MemLp ((D₂.toSet \ D₁.toSet).indicator g) 2 volume := by
    rw [memLp_indicator_iff_restrict
      (D₂.measurableSet_toSet.diff D₁.measurableSet_toSet).nullMeasurableSet]
    exact hgD₂.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  let hLp : L2Space d := hdiff_memLp.toLp ((D₂.toSet \ D₁.toSet).indicator g)
  have hhLp_ae : (hLp : RSpace d → ℝ) =ᵐ[volume] (D₂.toSet \ D₁.toSet).indicator g :=
    hdiff_memLp.coeFn_toLp
  have hLp_split : indicatorTwoCubeLp Q₂ g = indicatorTwoCubeLp Q₁ g + hLp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (indicatorTwoCubeLp Q₁ g) hLp,
      coeFn_indicatorTwoCubeLp hgD₂, coeFn_indicatorTwoCubeLp hgD₁, hhLp_ae]
      with x hadd h2 h1 hdiff
    rw [hadd, Pi.add_apply, h2, h1, hdiff]; dsimp only [D₁, D₂]
    by_cases hx1 : x ∈ (Q₁.dilate 2 two_pos).toSet
    · have hx2 : x ∈ (Q₂.dilate 2 two_pos).toSet := hD₁_D₂ hx1; simp [hx1, hx2]
    · by_cases hx2 : x ∈ (Q₂.dilate 2 two_pos).toSet <;> simp [hx1, hx2]
  have hvan_s : ∀ᵐ y, y ∉ s → hLp y = 0 := by
    filter_upwards [hhLp_ae] with y hy hys
    have hnot : y ∉ D₂.toSet \ D₁.toSet := fun hyd ↦
      hys ⟨hyd.1, fun hint ↦ hyd.2 (interior_subset hint)⟩
    rw [hy, indicator_of_notMem hnot]
  have hTh_ae : ∀ᵐ x, x ∉ s →
      (T hLp : RSpace d → ℝ) x = ∫ y in D₂.toSet \ D₁.toSet, K x y * g y := by
    filter_upwards [hrep hLp s (D₂.isCompact_toSet.diff isOpen_interior) hvan_s] with x hx hxs
    rw [hx hxs, ← integral_indicator (D₂.measurableSet_toSet.diff D₁.measurableSet_toSet)]
    refine integral_congr_ae ?_
    filter_upwards [hhLp_ae] with y hy
    rw [hy]; by_cases hym : y ∈ D₂.toSet \ D₁.toSet <;> simp [hym]
  have hint_ann : ∀ x ∈ Q₁.toSet,
      IntegrableOn (fun y ↦ K x y * g y) (D₂.toSet \ D₁.toSet) volume := fun x hx ↦ by
    refine Integrable.mono' (((hg.integrableOn_cube D₂).mono_set sdiff_subset).norm.const_mul
      ((C₀ : ℝ) * (Q₁.ℓ / 2) ^ (-(d : ℝ))))
      (((hK.stronglyMeasurable_left x).aestronglyMeasurable.mul
        hg.1.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem (D₂.measurableSet_toSet.diff D₁.measurableSet_toSet)] with y hy
    have hsep : Q₁.ℓ / 2 ≤ dist x y := Cube.half_ℓ_le_dist_of_notMem_dilate_two hx hy.2
    have hsz : |K x y| ≤ (C₀ : ℝ) * (Q₁.ℓ / 2) ^ (-(d : ℝ)) :=
      (hK.abs_le (dist_pos.1 (lt_of_lt_of_le Q₁.half_ℓ_pos hsep))).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos Q₁.half_ℓ_pos hsep (neg_nonpos.2 (Nat.cast_nonneg d)))
        C₀.coe_nonneg)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hsz (abs_nonneg _)
  refine ⟨(∫ y in D₂.toSetᶜ, (K Q₁.c y - K Q₂.c y) * g y) +
      (∫ y in D₂.toSet \ D₁.toSet, K Q₁.c y * g y), ?_⟩
  filter_upwards [ae_restrict_mem Q₁.measurableSet_toSet, ae_restrict_of_ae hTh_ae,
    ae_restrict_of_ae (Lp.coeFn_add (T (indicatorTwoCubeLp Q₁ g)) (T hLp))]
    with x hxQ₁ hxTh hadd
  have hT_diff : (T (indicatorTwoCubeLp Q₂ g) : RSpace d → ℝ) x -
      (T (indicatorTwoCubeLp Q₁ g) : RSpace d → ℝ) x =
      ∫ y in D₂.toSet \ D₁.toSet, K x y * g y := by
    rw [hLp_split, map_add, hadd, Pi.add_apply, add_sub_cancel_left]; exact hxTh (hQ₁_not_s x hxQ₁)
  have hcompl_eq : D₁.toSetᶜ = (D₂.toSet \ D₁.toSet) ∪ D₂.toSetᶜ := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun hy ↦ by by_cases hy2 : y ∈ D₂.toSet <;> simp [hy, hy2],
      fun h ↦ by rcases h with ⟨_, hy⟩ | hy2 <;> [exact hy; exact fun hy1 ↦ hy2 (hD₁_D₂ hy1)]⟩
  have hint_D₁c : IntegrableOn (fun y ↦ (K x y - K Q₁.c y) * g y) D₁.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK hg Q₁ hxQ₁
  have hint_D₂c : IntegrableOn (fun y ↦ (K x y - K Q₂.c y) * g y) D₂.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK hg Q₂
      (hsub (Q₁.toSet_subset_dilate_of_one_le two_pos one_le_two hxQ₁))
  have htail_split : localCZTail K Q₁ g x =
      (∫ y in D₂.toSet \ D₁.toSet, (K x y - K Q₁.c y) * g y) +
        ∫ y in D₂.toSetᶜ, (K x y - K Q₁.c y) * g y := by
    rw [localCZTail_def, hcompl_eq]
    exact setIntegral_union (disjoint_compl_right.mono_left sdiff_subset)
      D₂.measurableSet_toSet.compl (hint_D₁c.mono_set (hcompl_eq ▸ subset_union_left))
      (hint_D₁c.mono_set (hcompl_eq ▸ subset_union_right))
  have hann_split : (∫ y in D₂.toSet \ D₁.toSet, (K x y - K Q₁.c y) * g y) =
      (∫ y in D₂.toSet \ D₁.toSet, K x y * g y) -
        (∫ y in D₂.toSet \ D₁.toSet, K Q₁.c y * g y) := by
    rw [show (fun y ↦ (K x y - K Q₁.c y) * g y) =
      (fun y ↦ K x y * g y - K Q₁.c y * g y) by ext y; ring,
      integral_sub (hint_ann x hxQ₁) (hint_ann Q₁.c Q₁.center_mem_toSet)]
  have hfar_split : (∫ y in D₂.toSetᶜ, (K x y - K Q₂.c y) * g y) -
      (∫ y in D₂.toSetᶜ, (K x y - K Q₁.c y) * g y) =
      ∫ y in D₂.toSetᶜ, (K Q₁.c y - K Q₂.c y) * g y := by
    rw [← integral_sub hint_D₂c (hint_D₁c.mono_set (hcompl_eq ▸ subset_union_right))]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  rw [localCZBounded_def, localCZBounded_def, localCZTail_def (Q := Q₂), htail_split, hann_split]
  have h1 : (T (indicatorTwoCubeLp Q₂ g) : RSpace d → ℝ) x =
      (T (indicatorTwoCubeLp Q₁ g) : RSpace d → ℝ) x +
        ∫ y in D₂.toSet \ D₁.toSet, K x y * g y := sub_eq_iff_eq_add'.1 hT_diff
  have h2 : ∫ y in D₂.toSetᶜ, (K x y - K Q₂.c y) * g y =
      (∫ y in D₂.toSetᶜ, (K x y - K Q₁.c y) * g y) +
        ∫ y in D₂.toSetᶜ, (K Q₁.c y - K Q₂.c y) * g y := sub_eq_iff_eq_add'.1 hfar_split
  rw [h1, h2]; ring

private lemma ae_localCZBMO_sub_eq_const_of_dilate_subset {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {Q₁ Q₂ : Cube d}
    (hsub : (Q₁.dilate 2 two_pos).toSet ⊆ Q₂.toSet)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Q₁.toSet,
      localCZBMO T K Q₂ f x - localCZBMO T K Q₁ f x = c := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  have hT' : IsVasinCZOperator T K := ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  set D₁ := Q₁.dilate 2 two_pos; set D₂ := Q₂.dilate 2 two_pos
  set a₁ := cubeAvg f D₁; set a₂ := cubeAvg f D₂
  obtain ⟨c₁, hc₁⟩ := ae_localCZBounded_sub_eq_const_of_dilate_subset hT' hsub (memCubeBMO_const 1)
  obtain ⟨c₂, hc₂⟩ := ae_localCZBounded_sub_eq_const_of_dilate_subset hT' hsub
    (hf.sub (memCubeBMO_const a₂))
  have h1 : MemLp (fun y ↦ f y - a₂) 2 (volume.restrict D₁.toSet) :=
    (hf.sub (memCubeBMO_const a₂)).memLp_two_restrict D₁
  have h2 : MemLp (fun y ↦ f y - a₁) 2 (volume.restrict D₁.toSet) :=
    (hf.sub (memCubeBMO_const a₁)).memLp_two_restrict D₁
  have h3 : MemLp (fun _ : RSpace d ↦ (1 : ℝ)) 2 (volume.restrict D₁.toSet) :=
    (memCubeBMO_const 1).memLp_two_restrict D₁
  have hLp_eq : indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₂) -
      indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₁) =
      (a₁ - a₂) • indicatorTwoCubeLp Q₁ (fun _ ↦ 1) := by
    rw [← indicatorTwoCubeLp_sub h1 h2,
      show (fun y ↦ f y - a₂) - (fun y ↦ f y - a₁) = (a₁ - a₂) • (fun _ ↦ (1 : ℝ)) by ext y; simp,
      indicatorTwoCubeLp_const_smul _ h3]
  have hT_ae : ∀ᵐ x ∂volume.restrict Q₁.toSet,
      (T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₂))) x -
        (T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₁))) x =
        (a₁ - a₂) * (T (indicatorTwoCubeLp Q₁ (fun _ ↦ 1))) x := by
    have hmap : T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₂)) -
        T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₁)) =
        (a₁ - a₂) • T (indicatorTwoCubeLp Q₁ (fun _ ↦ 1)) := by
      rw [← T.map_sub, hLp_eq, T.map_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub
      (T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₂)))
      (T (indicatorTwoCubeLp Q₁ (fun y ↦ f y - a₁)))),
      ae_restrict_of_ae (Lp.coeFn_smul (a₁ - a₂)
        (T (indicatorTwoCubeLp Q₁ (fun _ ↦ 1))))] with x hsub' hsmul'
    rw [← Pi.sub_apply, ← hsub', hmap, hsmul', Pi.smul_apply, smul_eq_mul]
  refine ⟨a₂ * c₁ + c₂, ?_⟩
  filter_upwards [ae_restrict_mem Q₁.measurableSet_toSet, hc₁, hc₂, hT_ae] with x hx hc₁x hc₂x hTx
  have hint1 : IntegrableOn (fun y ↦ (K x y - K Q₁.c y) * (f y - a₂)) D₁.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK (hf.sub (memCubeBMO_const a₂)) Q₁ hx
  have hint2 : IntegrableOn (fun y ↦ (K x y - K Q₁.c y) * (f y - a₁)) D₁.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK (hf.sub (memCubeBMO_const a₁)) Q₁ hx
  have htail_eq : localCZTail K Q₁ (fun y ↦ f y - a₂) x -
      localCZTail K Q₁ (fun y ↦ f y - a₁) x = (a₁ - a₂) * localCZTail K Q₁ (fun _ ↦ 1) x := by
    rw [localCZTail_def, localCZTail_def, localCZTail_def, ← integral_sub hint1 hint2,
      ← smul_eq_mul, ← integral_smul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [smul_eq_mul]; ring)
  rw [localCZBounded_def, localCZBounded_def] at hc₁x hc₂x
  rw [localCZBMO_def, localCZBMO_def, localCZBoundedSubAvg_def, localCZBoundedSubAvg_def,
    localCZBounded_def, localCZBounded_def, localCZBounded_def, localCZBounded_def]
  linear_combination a₂ * hc₁x + hc₂x + hTx + htail_eq

/-- **Cocycle / constant-difference property across cubes (`main.tex` §2.3, line 373)**. -/
theorem ae_localCZBMO_sub_eq_const {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q₁ Q₂ : Cube d) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Q₁.toSet ∩ Q₂.toSet),
      localCZBMO T K Q₁ f x - localCZBMO T K Q₂ f x = c := by
  let L : ℝ := 4 * (‖Q₁.c‖ + ‖Q₂.c‖ + Q₁.ℓ + Q₂.ℓ + 1)
  have hL : 0 < L := by have := Q₁.ℓ_pos; have := Q₂.ℓ_pos; positivity
  let Q₃ : Cube d := ⟨0, L, hL⟩
  have hsub1 : (Q₁.dilate 2 two_pos).toSet ⊆ Q₃.toSet := by
    rw [Cube.toSet_subset_toSet_iff]; intro i
    simp only [Q₃, Cube.dilate_c, Cube.dilate_ℓ]
    change |Q₁.c i - 0| + 2 * Q₁.ℓ / 2 ≤ L / 2
    have hc : |Q₁.c i| ≤ ‖Q₁.c‖ := abs_apply_le_norm Q₁.c i
    rw [sub_zero]; linarith [norm_nonneg Q₂.c, Q₂.ℓ_pos]
  have hsub2 : (Q₂.dilate 2 two_pos).toSet ⊆ Q₃.toSet := by
    rw [Cube.toSet_subset_toSet_iff]; intro i
    simp only [Q₃, Cube.dilate_c, Cube.dilate_ℓ]
    change |Q₂.c i - 0| + 2 * Q₂.ℓ / 2 ≤ L / 2
    have hc : |Q₂.c i| ≤ ‖Q₂.c‖ := abs_apply_le_norm Q₂.c i
    rw [sub_zero]; linarith [norm_nonneg Q₁.c, Q₁.ℓ_pos]
  obtain ⟨c₁, hc₁⟩ := ae_localCZBMO_sub_eq_const_of_dilate_subset hT hsub1 hf
  obtain ⟨c₂, hc₂⟩ := ae_localCZBMO_sub_eq_const_of_dilate_subset hT hsub2 hf
  refine ⟨c₂ - c₁, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : Q₁.toSet ∩ Q₂.toSet ⊆ Q₁.toSet) hc₁,
    ae_restrict_of_ae_restrict_of_subset
    (inter_subset_right : Q₁.toSet ∩ Q₂.toSet ⊆ Q₂.toSet) hc₂] with x hx1 hx2
  linarith

/-- Invariance of local cube oscillation under changing the localizing cube
(`main.tex` line 374). -/
theorem cubeOsc_localCZBMO_eq_of_subset {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {Q Q₁ : Cube d} (hsub : Q.toSet ⊆ Q₁.toSet)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    cubeOsc (localCZBMO T K Q₁ f) Q = cubeOsc (localCZBMO T K Q f) Q := by
  obtain ⟨c, hc⟩ := ae_localCZBMO_sub_eq_const hT Q₁ Q hf
  rw [inter_eq_right.2 hsub] at hc
  refine cubeOsc_congr_add_const_ae (c := c) ?_
  filter_upwards [hc] with x hx; linarith

/-- Dyadic exhausting cube $2^k Q_0$. -/
noncomputable def exhaustCube (d k : ℕ) : Cube d :=
  (unitCube d).dilate ((2 : ℝ) ^ k) (by positivity)

/-- Least dyadic index $k$ such that $x \in 2^k Q_0$. -/
noncomputable def exhaustIndex (d : ℕ) (x : RSpace d) : ℕ := by
  classical
  exact Nat.find (mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x))

/-- Cocycle step constant between $2^{k+1} Q_0$ and $2^k Q_0$. -/
noncomputable def cocycleStep {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) (k : ℕ) : ℝ := by
  classical
  exact Classical.epsilon fun c : ℝ ↦
    ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
      localCZBMO T K (exhaustCube d (k + 1)) f x - localCZBMO T K (exhaustCube d k) f x = c

/-- Cumulative cocycle shift aligning $T_{2^k Q_0} f$ with $T_{Q_0} f$. -/
noncomputable def cocycleShift {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cocycleShift T K f k + cocycleStep T K f k

/-- The global representative $\widetilde{T} f$ anchored at $Q_0 = \mathrm{unitCube}\ d$ and
extended coherently across $2^k Q_0$ via cocycle gluing (`main.tex` §2.3, lines 371–378). -/
noncomputable def tildeCZOp {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) (x : RSpace d) : ℝ :=
  let k := exhaustIndex d x
  localCZBMO T K (exhaustCube d k) f x - cocycleShift T K f k

/-- Definitional unfolding of `tildeCZOp`. -/
theorem tildeCZOp_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) (x : RSpace d) :
    tildeCZOp T K f x =
      localCZBMO T K (exhaustCube d (exhaustIndex d x)) f x -
        cocycleShift T K f (exhaustIndex d x) := rfl

private lemma exhaustCube_zero (d : ℕ) : exhaustCube d 0 = unitCube d := by
  ext <;> simp [exhaustCube]

private lemma exhaustCube_dilate_two (d k : ℕ) :
    (exhaustCube d k).dilate 2 two_pos = exhaustCube d (k + 1) := by
  simp only [exhaustCube]; rw [Cube.dilate_dilate]; congr 1; ring

private lemma exhaustCube_mono {d : ℕ} {k m : ℕ} (hkm : k ≤ m) :
    (exhaustCube d k).toSet ⊆ (exhaustCube d m).toSet :=
  (unitCube d).dilate_mono (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two hkm)

private lemma tildeCZOp_eq_on_unitCube {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) {x : RSpace d} (hx : x ∈ (unitCube d).toSet) :
    tildeCZOp T K f x = localCZBMO T K (unitCube d) f x := by
  classical
  have hk0 : exhaustIndex d x = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min'
      (mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x))
      (by simpa [exhaustCube_zero] using hx))
  rw [tildeCZOp_def, hk0, exhaustCube_zero, cocycleShift, sub_zero]

private lemma ae_exhaustCube_cocycle {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) {k m : ℕ} (hkm : k ≤ m) :
    ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
      localCZBMO T K (exhaustCube d m) f x - cocycleShift T K f m =
        localCZBMO T K (exhaustCube d k) f x - cocycleShift T K f k := by
  classical
  induction m, hkm using Nat.le_induction with
  | base => exact .of_forall fun _ ↦ rfl
  | succ m hkm ih =>
    have hstep : ∀ᵐ x ∂volume.restrict (exhaustCube d m).toSet,
        localCZBMO T K (exhaustCube d (m + 1)) f x - localCZBMO T K (exhaustCube d m) f x =
          cocycleStep T K f m :=
      Classical.epsilon_spec (ae_localCZBMO_sub_eq_const_of_dilate_subset hT
        (by rw [exhaustCube_dilate_two]) hf)
    filter_upwards [ih, ae_restrict_of_ae_restrict_of_subset (exhaustCube_mono hkm) hstep]
      with x h1 h2
    rw [cocycleShift]; linarith

private lemma ae_tildeCZOp_eq_exhaustCube {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) (N : ℕ) :
    ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
      tildeCZOp T K f x = localCZBMO T K (exhaustCube d N) f x - cocycleShift T K f N := by
  classical
  have hall : ∀ k ∈ Finset.range (N + 1),
      ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
        x ∈ (exhaustCube d k).toSet →
          localCZBMO T K (exhaustCube d N) f x - cocycleShift T K f N =
            localCZBMO T K (exhaustCube d k) f x - cocycleShift T K f k := fun k hk ↦ by
    have hres := ae_exhaustCube_cocycle hT hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [ae_restrict_iff' (exhaustCube d k).measurableSet_toSet] at hres
    exact ae_restrict_of_ae hres
  filter_upwards [ae_restrict_mem (exhaustCube d N).measurableSet_toSet,
    (ae_ball_iff (Finset.countable_toSet _)).2 hall] with x hxN hall_x
  have hhex := mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x)
  have hidx_le : exhaustIndex d x ≤ N := Nat.find_min' hhex hxN
  have hidx_mem : x ∈ (exhaustCube d (exhaustIndex d x)).toSet := Nat.find_spec hhex
  rw [tildeCZOp_def,
    ← hall_x (exhaustIndex d x) (Finset.mem_range.2 (Nat.lt_succ_of_le hidx_le)) hidx_mem]

/-- The homogeneous BMO seminorm $\|Tf\|_{\mathrm{BMO}} = \sup_{Q} \|T_Q f\|_Q$
(`main.tex` line 361). -/
noncomputable def opBMOSeminorm {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) : ℝ≥0∞ :=
  ⨆ Q : Cube d, cubeOsc (localCZBMO T K Q f) Q

/-- Definitional unfolding of `opBMOSeminorm`. -/
theorem opBMOSeminorm_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) :
    opBMOSeminorm T K f = ⨆ Q : Cube d, cubeOsc (localCZBMO T K Q f) Q := rfl

/-- **Equality of seminorms (`main.tex` line 377)**: `\|\widetilde{T} f\|_{\mathrm{BMO}} =
\|Tf\|_{\mathrm{BMO}}` for all `f ∈ BMO(ℝ^d)`. -/
theorem cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    cubeBMOSeminorm (tildeCZOp T K f) = opBMOSeminorm T K f := by
  rw [cubeBMOSeminorm_def, opBMOSeminorm_def]
  refine iSup_congr fun Q ↦ ?_
  let N : ℕ := ⌈2 * (‖Q.c‖ + Q.ℓ + 1)⌉₊
  have hQ_sub : Q.toSet ⊆ (exhaustCube d N).toSet := by
    rw [Cube.toSet_subset_toSet_iff]; intro i
    simp only [exhaustCube, Cube.dilate_c, Cube.dilate_ℓ, unitCube_c, unitCube_ℓ, mul_one]
    change |Q.c.ofLp i - (0 : RSpace d).ofLp i| + Q.ℓ / 2 ≤ (2 : ℝ) ^ N / 2
    have hc : |Q.c.ofLp i| ≤ ‖Q.c‖ := abs_apply_le_norm Q.c i
    have hN1 : 2 * (‖Q.c‖ + Q.ℓ + 1) ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero]; linarith [Q.ℓ_pos]
  have hosc_N : cubeOsc (tildeCZOp T K f) Q = cubeOsc (localCZBMO T K (exhaustCube d N) f) Q := by
    refine cubeOsc_congr_add_const_ae (c := -cocycleShift T K f N) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ_sub
      (ae_tildeCZOp_eq_exhaustCube hT hf N)] with x hx; linarith
  rw [hosc_N, cubeOsc_localCZBMO_eq_of_subset hT hQ_sub hf]

/-- **Mean bound on $Q_0$ for $\widetilde{T} f$ (`main.tex` lines 381–387)**: there exists
`C : ℝ≥0` (`0 < C`) such that `|(\widetilde{T} f)_{Q_0}| ≤ C \|f\|^*_{\mathrm{BMO}}`. -/
theorem exists_enorm_cubeAvg_tildeCZOp_unitCube_le {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      ‖cubeAvg (tildeCZOp T K f) (unitCube d)‖ₑ ≤ C * cubeBMONorm f := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  have hT' : IsVasinCZOperator T K := ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  obtain ⟨M_tail, _, htail_bound⟩ := exists_setLIntegral_enorm_sub_center_compl_le hK
  obtain ⟨C_sub, _, hsub_avg⟩ := exists_setLAverage_localCZBoundedSubAvg_le hT'
  set Q₀ := unitCube d; set D₀ := Q₀.dilate 2 two_pos
  have h1_memLp : MemLp (fun _ : RSpace d ↦ (1 : ℝ)) 2 (volume.restrict D₀.toSet) :=
    (memCubeBMO_const 1).memLp_two_restrict D₀
  let C₁_const : ℝ≥0 := ‖T‖₊ * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal + M_tail
  have hT1_avg : ⨍⁻ x in Q₀.toSet, ‖localCZBounded T K Q₀ (fun _ ↦ 1) x‖ₑ ∂volume ≤ C₁_const := by
    have h1_norm : eLpNorm (fun _ : RSpace d ↦ (1 : ℝ)) 2 (volume.restrict D₀.toSet) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        aestronglyMeasurable_const]
      simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
        Measure.restrict_apply, univ_inter, one_mul, ENNReal.toReal_ofNat, D₀, Q₀,
        Cube.volume_dilate_toSet, volume_unitCube_toSet, mul_one]
      rw [ENNReal.ofReal_pow zero_le_two, ← ENNReal.rpow_natCast (ENNReal.ofReal 2) d,
        ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity),
        mul_one_div]
    have htail1 : ⨍⁻ x in Q₀.toSet, ‖localCZTail K Q₀ (fun _ ↦ 1) x‖ₑ ∂volume ≤ M_tail := by
      rw [setLAverage_eq, volume_unitCube_toSet, div_one]
      calc ∫⁻ x in Q₀.toSet, ‖localCZTail K Q₀ (fun _ ↦ 1) x‖ₑ ∂volume
          ≤ ∫⁻ _ in Q₀.toSet, (M_tail : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' Q₀.measurableSet_toSet fun x hx ↦
              ((eNorm_integral_le_lintegral_eNorm _).trans_eq
                (lintegral_congr fun y ↦ by simp)).trans (htail_bound Q₀ hx)
        _ = M_tail := by rw [setLIntegral_const]; simp [Q₀]
    calc ⨍⁻ x in Q₀.toSet, ‖localCZBounded T K Q₀ (fun _ ↦ 1) x‖ₑ ∂volume
        ≤ (volume Q₀.toSet) ^ (-(1 : ℝ) / 2) *
            (‖T‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2))) + M_tail :=
          (setLAverage_localCZBounded_le T K Q₀ h1_memLp).trans (by gcongr)
      _ = C₁_const := by
          rw [volume_unitCube_toSet, ENNReal.one_rpow, one_mul, eNorm_eq_nnNorm,
            ofReal_two_rpow_half_eq_nnreal, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  refine ⟨C₁_const * (2 * 2 ^ d + 1) + C_sub + 1,
    add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun {f} hf ↦ ?_⟩
  have havg_D₀ : ‖cubeAvg f D₀‖ₑ ≤ (2 * 2 ^ d + 1 : ℝ≥0) * cubeBMONorm f := by
    have hdiff := (enorm_cubeAvg_sub_dilate_two_le Q₀ (hf.integrableOn_cube D₀)).trans
      (mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f D₀) _)
    calc ‖cubeAvg f D₀‖ₑ
        = ‖(cubeAvg f D₀ - cubeAvg f Q₀) + cubeAvg f Q₀‖ₑ := by ring_nf
      _ ≤ ‖cubeAvg f D₀ - cubeAvg f Q₀‖ₑ + ‖cubeAvg f Q₀‖ₑ := eNorm_add_le _ _
      _ ≤ (2 * 2 ^ d : ℝ≥0) * cubeBMONorm f + 1 * cubeBMONorm f := by
          rw [eNorm_sub_rev, one_mul]
          exact add_le_add (hdiff.trans (mul_le_mul_right (cubeBMOSeminorm_le_cubeBMONorm f) _))
            (enorm_cubeAvg_unitCube_le_cubeBMONorm f)
      _ = (2 * 2 ^ d + 1 : ℝ≥0) * cubeBMONorm f := by push_cast; ring
  have hmeas_a : AEMeasurable
      (fun x ↦ ‖cubeAvg f D₀‖ₑ * ‖localCZBounded T K Q₀ (fun _ ↦ 1) x‖ₑ)
      (volume.restrict Q₀.toSet) :=
    (((Lp.aestronglyMeasurable _).add ((hK.stronglyMeasurable.sub
      ((hK.stronglyMeasurable_left Q₀.c).comp_measurable measurable_snd)).mul
        stronglyMeasurable_const).integral_prod_right.aestronglyMeasurable).restrict.eNorm.const_mul
      _)
  rw [cubeAvg_congr_ae_restrict (by
    filter_upwards [ae_restrict_mem Q₀.measurableSet_toSet] with x hx
    exact tildeCZOp_eq_on_unitCube T K f hx)]
  calc ‖cubeAvg (localCZBMO T K Q₀ f) Q₀‖ₑ
      ≤ ⨍⁻ x in Q₀.toSet, ‖localCZBMO T K Q₀ f x‖ₑ ∂volume := enorm_cubeAvg_le _ Q₀
    _ ≤ ‖cubeAvg f D₀‖ₑ * (⨍⁻ x in Q₀.toSet, ‖localCZBounded T K Q₀ (fun _ ↦ 1) x‖ₑ ∂volume) +
          (⨍⁻ x in Q₀.toSet, ‖localCZBoundedSubAvg T K Q₀ f x‖ₑ ∂volume) := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← mul_div_assoc, ← ENNReal.add_div]
        refine ENNReal.div_le_div_right ?_ _
        rw [← lintegral_const_mul' ‖cubeAvg f D₀‖ₑ _ eNorm_ne_top, ← lintegral_add_left' hmeas_a]
        refine setLIntegral_mono' Q₀.measurableSet_toSet fun x _ ↦ ?_
        rw [localCZBMO_def]; exact (eNorm_add_le _ _).trans (by rw [eNorm_mul])
    _ ≤ ((2 * 2 ^ d + 1 : ℝ≥0) * cubeBMONorm f) * C₁_const + C_sub * cubeBMOSeminorm f :=
        add_le_add (mul_le_mul' havg_D₀ hT1_avg) (hsub_avg hf Q₀)
    _ ≤ (C₁_const * (2 * 2 ^ d + 1) + C_sub : ℝ≥0) * cubeBMONorm f := by
        have hsemi := cubeBMOSeminorm_le_cubeBMONorm f
        calc ((2 * 2 ^ d + 1 : ℝ≥0) * cubeBMONorm f) * C₁_const + C_sub * cubeBMOSeminorm f
            ≤ ((2 * 2 ^ d + 1 : ℝ≥0) * cubeBMONorm f) * C₁_const + C_sub * cubeBMONorm f :=
              add_le_add_right (mul_le_mul_right hsemi _) _
          _ = (C₁_const * (2 * 2 ^ d + 1) + C_sub : ℝ≥0) * cubeBMONorm f := by push_cast; ring
    _ ≤ ((C₁_const * (2 * 2 ^ d + 1) + C_sub + 1 : ℝ≥0) : ℝ≥0∞) * cubeBMONorm f := by
        refine mul_le_mul_left ?_ _
        exact_mod_cast (le_self_add :
          C₁_const * (2 * 2 ^ d + 1) + C_sub ≤ C₁_const * (2 * 2 ^ d + 1) + C_sub + 1)

/-- **Repaired rank-one perturbation identity (`main.tex` §2.3, line 402)**: for any
$f \in L^2(\mathbb{R}^d)$, on $Q_0$ one has
$$Tf(x) - \widetilde{T}f(x) = \int_{\mathbb{R}^d \setminus 2Q_0} K(0, y) f(y)\,dy$$
for almost every $x \in Q_0$. -/
theorem ae_sub_tildeCZOp_eq_integral {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (f : L2Space d) :
    ∀ᵐ x ∂volume.restrict (unitCube d).toSet,
      (T f : RSpace d → ℝ) x - tildeCZOp T K f x =
        ∫ y in ((unitCube d).dilate 2 two_pos).toSetᶜ, K 0 y * f y := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  have hT' : IsVasinCZOperator T K := ⟨⟨C₀, C₁, δ, hK⟩, hrep⟩
  set Q₀ := unitCube d; set D₀ := Q₀.dilate 2 two_pos
  set a₀ := cubeAvg (f : RSpace d → ℝ) D₀
  have hfin : IsFiniteMeasure (volume.restrict D₀.toSet) :=
    isFiniteMeasure_restrict.2 D₀.volume_toSet_ne_top
  have hf2 : MemLp (f : RSpace d → ℝ) 2 (volume.restrict D₀.toSet) := (Lp.memLp f).restrict D₀.toSet
  have h1_memLp : MemLp (fun _ : RSpace d ↦ (1 : ℝ)) 2 (volume.restrict D₀.toSet) :=
    (memCubeBMO_const 1).memLp_two_restrict D₀
  have hsub_memLp : MemLp (fun y ↦ (f : RSpace d → ℝ) y - a₀) 2 (volume.restrict D₀.toSet) :=
    hf2.sub (memLp_const a₀)
  have hLp_eq : a₀ • indicatorTwoCubeLp Q₀ (fun _ ↦ 1) +
      indicatorTwoCubeLp Q₀ (fun y ↦ (f : RSpace d → ℝ) y - a₀) = indicatorTwoCubeLp Q₀ f := by
    rw [← indicatorTwoCubeLp_const_smul a₀ h1_memLp,
      ← indicatorTwoCubeLp_add (h1_memLp.const_smul a₀) hsub_memLp,
      show a₀ • (fun _ : RSpace d ↦ (1 : ℝ)) +
        (fun y ↦ (f : RSpace d → ℝ) y - a₀) = f by ext y; simp]
  have hT_ae : ∀ᵐ x ∂volume.restrict Q₀.toSet,
      a₀ * (T (indicatorTwoCubeLp Q₀ (fun _ ↦ 1))) x +
        (T (indicatorTwoCubeLp Q₀ (fun y ↦ (f : RSpace d → ℝ) y - a₀))) x =
        (T (indicatorTwoCubeLp Q₀ f)) x := by
    have hmap : a₀ • T (indicatorTwoCubeLp Q₀ (fun _ ↦ 1)) +
        T (indicatorTwoCubeLp Q₀ (fun y ↦ (f : RSpace d → ℝ) y - a₀)) =
        T (indicatorTwoCubeLp Q₀ f) := by rw [← T.map_smul, ← T.map_add, hLp_eq]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add
      (a₀ • T (indicatorTwoCubeLp Q₀ (fun _ ↦ 1)))
      (T (indicatorTwoCubeLp Q₀ (fun y ↦ (f : RSpace d → ℝ) y - a₀)))),
      ae_restrict_of_ae (Lp.coeFn_smul a₀
        (T (indicatorTwoCubeLp Q₀ (fun _ ↦ 1))))] with x hadd' hsmul'
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hsmul', ← Pi.add_apply, ← hadd', hmap]
  filter_upwards [ae_restrict_mem Q₀.measurableSet_toSet,
    ae_localCZBounded_eq_sub_integral hT' Q₀ f, hT_ae] with x hxQ₀ hx hTx
  have hint_1 : IntegrableOn (fun y ↦ (K x y - K Q₀.c y) * (1 : ℝ)) D₀.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK (memCubeBMO_const 1) Q₀ hxQ₀
  have hint_f : IntegrableOn (fun y ↦ (K x y - K Q₀.c y) * f y) D₀.toSetᶜ volume := by
    rw [show (fun y ↦ (K x y - K Q₀.c y) * f y) =
      (fun y ↦ K x y * f y - K Q₀.c y * f y) by ext y; ring]
    exact (integrableOn_kernel_mul_coeFn_compl hK Q₀ hxQ₀ f).sub
      (integrableOn_kernel_mul_coeFn_compl hK Q₀ Q₀.center_mem_toSet f)
  have hint_sub : IntegrableOn (fun y ↦ (K x y - K Q₀.c y) * (f y - a₀)) D₀.toSetᶜ volume := by
    rw [show (fun y ↦ (K x y - K Q₀.c y) * (f y - a₀)) =
      (fun y ↦ (K x y - K Q₀.c y) * f y - a₀ * ((K x y - K Q₀.c y) * 1)) by ext y; ring]
    exact hint_f.sub (hint_1.const_mul a₀)
  have htail_eq : a₀ * localCZTail K Q₀ (fun _ ↦ 1) x +
      localCZTail K Q₀ (fun y ↦ f y - a₀) x = localCZTail K Q₀ f x := by
    rw [localCZTail_def, localCZTail_def, localCZTail_def,
      (integral_const_mul a₀ _).symm, ← integral_add (hint_1.const_mul a₀) hint_sub]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  rw [tildeCZOp_eq_on_unitCube T K f hxQ₀, localCZBMO_def, localCZBoundedSubAvg_def,
    localCZBounded_def, localCZBounded_def]
  have hloc := hx; rw [localCZBounded_def] at hloc
  dsimp only [Q₀, D₀, a₀] at hTx htail_eq hloc ⊢
  rw [unitCube_c] at hloc; linarith [hTx, htail_eq, hloc]

private noncomputable def counterexampleKernel1D (x y : RSpace 1) : ℝ :=
  ((1 + dist x y) ^ 2)⁻¹

private lemma isVasinCZKernel_counterexampleKernel1D :
    IsVasinCZKernel counterexampleKernel1D 1 10 1 := by
  have hcont : Continuous (Function.uncurry counterexampleKernel1D) := by
    unfold Function.uncurry counterexampleKernel1D; fun_prop (disch := intro p; positivity)
  refine ⟨hcont.stronglyMeasurable, zero_lt_one, le_rfl, fun x y hxy ↦ ?_, fun x₁ x₂ y h ↦ ?_⟩
  · have hd : 0 < dist x y := dist_pos.2 hxy
    rw [counterexampleKernel1D, abs_of_pos (by positivity), NNReal.coe_one, one_mul,
      Real.rpow_neg dist_nonneg, Real.rpow_natCast, pow_one]
    exact inv_anti₀ hd (by nlinarith)
  · rcases eq_or_lt_of_le (dist_nonneg (x := x₁) (y := x₂)) with hd0 | hdpos
    · obtain rfl := dist_eq_zero.1 hd0.symm; simp
    · have hd1 : 0 < dist x₁ y := by linarith
      have hd2_ge : (1 / 2 : ℝ) * dist x₁ y ≤ dist x₂ y := by
        have := dist_triangle x₁ x₂ y; linarith
      have h1d2_le : 1 + dist x₂ y ≤ (3 / 2 : ℝ) * (1 + dist x₁ y) := by
        have := dist_triangle x₂ x₁ y; rw [dist_comm x₂ x₁] at this; linarith
      have hdiff_num : |((1 + dist x₂ y) ^ 2 - (1 + dist x₁ y) ^ 2)| ≤
          (5 / 2 : ℝ) * (1 + dist x₁ y) * dist x₁ x₂ := by
        rw [show (1 + dist x₂ y) ^ 2 - (1 + dist x₁ y) ^ 2 =
          (1 + dist x₂ y + (1 + dist x₁ y)) * (dist x₂ y - dist x₁ y) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        have habs_dist : |dist x₂ y - dist x₁ y| ≤ dist x₁ x₂ := by
          have := abs_dist_sub_le x₂ x₁ y; rwa [dist_comm x₂ x₁] at this
        exact mul_le_mul (by linarith) habs_dist (abs_nonneg _) (by positivity)
      have hden_ge : (1 / 4 : ℝ) * (1 + dist x₁ y) ^ 4 ≤
          (1 + dist x₁ y) ^ 2 * (1 + dist x₂ y) ^ 2 := by
        have hsq : (1 / 4 : ℝ) * (1 + dist x₁ y) ^ 2 ≤ (1 + dist x₂ y) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 + dist x₁ y)]
      have hquot : |counterexampleKernel1D x₁ y - counterexampleKernel1D x₂ y| ≤
          10 * (dist x₁ x₂ / (1 + dist x₁ y) ^ 3) := by
        have h1pos : 0 < (1 + dist x₁ y) ^ 2 := by positivity
        have h2pos : 0 < (1 + dist x₂ y) ^ 2 := by positivity
        rw [counterexampleKernel1D, counterexampleKernel1D, inv_sub_inv h1pos.ne' h2pos.ne',
          abs_div, abs_of_pos (mul_pos h1pos h2pos), div_le_iff₀ (mul_pos h1pos h2pos)]
        calc |((1 + dist x₂ y) ^ 2 - (1 + dist x₁ y) ^ 2)|
            ≤ (5 / 2 : ℝ) * (1 + dist x₁ y) * dist x₁ x₂ := hdiff_num
          _ = 10 * (dist x₁ x₂ / (1 + dist x₁ y) ^ 3) * ((1 / 4 : ℝ) * (1 + dist x₁ y) ^ 4) := by
              field_simp; ring
          _ ≤ 10 * (dist x₁ x₂ / (1 + dist x₁ y) ^ 3) *
                ((1 + dist x₁ y) ^ 2 * (1 + dist x₂ y) ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      refine hquot.trans ?_
      rw [NNReal.coe_ofNat, Real.rpow_one, Real.rpow_neg dist_nonneg,
        show ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ dist_nonneg) (by norm_num)
      exact inv_anti₀ (pow_pos hd1 2) (by nlinarith)

private lemma integrable_and_integral_counterexampleKernel1D (x : RSpace 1) :
    Integrable (counterexampleKernel1D x) volume ∧ ∫ y, counterexampleKernel1D x y ≤ 2 := by
  let f₀ : ℝ → ℝ := fun t ↦ ((1 + |t|) ^ 2)⁻¹
  have hf₀_cont : Continuous f₀ := by unfold f₀; fun_prop (disch := intro t; positivity)
  have hf₀_int : Integrable f₀ volume := by
    refine integrable_inv_one_add_sq.mono' hf₀_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs t]
    exact inv_anti₀ (by positivity) (by have := abs_nonneg t; nlinarith)
  have hf₀_val : ∫ t : ℝ, f₀ t = 2 := by
    have heven : ∫ t : ℝ, f₀ t = 2 * ∫ t in Ioi (0 : ℝ), ((1 + t) ^ 2)⁻¹ := by
      have h1 := integral_comp_abs (f := fun r : ℝ ↦ ((1 + r) ^ 2)⁻¹)
      have hcongr : ∫ r in Ioi (0 : ℝ), f₀ r = ∫ r in Ioi (0 : ℝ), ((1 + r) ^ 2)⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by simp [f₀, abs_of_pos hr]
      dsimp only [f₀]; linarith
    have hIoi : ∫ t in Ioi (0 : ℝ), ((1 + t) ^ 2)⁻¹ = 1 := by
      have hshift1 : ∫ t in Ioi (0 : ℝ), ((1 + t) ^ 2)⁻¹ = ∫ u in Ioi (1 : ℝ), u ^ (-2 : ℝ) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self
            (fun u : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun z ↦ z ^ (-2 : ℝ)) u) 1]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        by_cases ht : 0 < t
        · have ht1 : t + 1 ∈ Ioi (1 : ℝ) := by simp [mem_Ioi, ht]
          dsimp only; rw [indicator_of_mem ht, indicator_of_mem ht1,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by linarith), Real.rpow_natCast]; ring
        · have ht1 : t + 1 ∉ Ioi (1 : ℝ) := by simp [mem_Ioi, ht]
          dsimp only; rw [indicator_of_notMem ht, indicator_of_notMem ht1]
      rw [hshift1, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
    rw [heven, hIoi]; norm_num
  let φ : RSpace 1 → ℝ := fun y ↦ y 0
  let ψ : ℝ → RSpace 1 := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  have hφ_emb : MeasurableEmbedding φ :=
    (Homeomorph.mk ⟨φ, ψ, fun y ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
      (by continuity) (by continuity)).measurableEmbedding
  have hφ_mp : MeasurePreserving φ volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))
  have hdist_eq : ∀ y : RSpace 1, dist x y = |y 0 - x 0| := fun y ↦ by
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.dist_eq, abs_sub_comm, Real.sqrt_sq (abs_nonneg _)]
  have hcomp : counterexampleKernel1D x = (fun t : ℝ ↦ f₀ (t - x.ofLp 0)) ∘ φ := by
    ext y; simp [counterexampleKernel1D, f₀, φ, hdist_eq]
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact (hφ_mp.integrable_comp_emb hφ_emb).2 (hf₀_int.comp_sub_right (x.ofLp 0))
  · simp only [hcomp, Function.comp_apply]
    rw [hφ_mp.integral_comp hφ_emb (fun t : ℝ ↦ f₀ (t - x.ofLp 0)),
      integral_sub_right_eq_self f₀ (x.ofLp 0), hf₀_val]

/-- **Counterexample to Vasin's printed rank-one perturbation expression (`main.tex` §2.3,
line 402)**. -/
theorem not_vasin_perturbation_formula :
    ∃ (T : L2Space 1 →L[ℝ] L2Space 1) (K : RSpace 1 → RSpace 1 → ℝ)
      (f : L2Space 1) (s : Set (RSpace 1)),
      IsVasinCZOperator T K ∧ IsCompact s ∧ (∀ᵐ x, x ∉ s → f x = 0) ∧
        ¬ (∀ᵐ x ∂volume.restrict (unitCube 1).toSet,
          (T f : RSpace 1 → ℝ) x - tildeCZOp T K f x =
            ∫ y in ((unitCube 1).dilate 2 two_pos).toSetᶜ,
              K 0 y * (f y - cubeAvg (f : RSpace 1 → ℝ) ((unitCube 1).dilate 2 two_pos))) := by
  let K := counterexampleKernel1D
  have hK_symm : ∀ x y, K x y = K y x := fun x y ↦ by simp [K, counterexampleKernel1D, dist_comm]
  have hK_nonneg : ∀ x y, 0 ≤ K x y := fun x y ↦ by
    simp only [K, counterexampleKernel1D]; positivity
  have hK_le1 : ∀ x y, K x y ≤ 1 := fun x y ↦ by
    simp only [K, counterexampleKernel1D]
    exact inv_le_one_of_one_le₀ (by nlinarith [dist_nonneg (x := x) (y := y)])
  have hK_int : ∀ x, Integrable (K x) volume := fun x ↦
    (integrable_and_integral_counterexampleKernel1D x).1
  have hint_y : ∀ (g : L2Space 1) x, Integrable (fun y ↦ K x y * g y) volume := fun g x ↦ by
    have hlt : eLpNorm (K x) 2 volume < ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hK_int x).aestronglyMeasurable]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      have hle : ∫⁻ y, ‖K x y‖ₑ ^ (2 : ℝ) ∂volume ≤ ∫⁻ y, ‖K x y‖ₑ ∂volume :=
        lintegral_mono fun y ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (hK_nonneg x y),
            ENNReal.ofReal_rpow_of_nonneg (hK_nonneg x y) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_two, sq]; exact mul_le_of_le_one_left (hK_nonneg x y) (hK_le1 x y)
      exact hle.trans_lt (hK_int x).2
    have hK_memLp : MemLp (K x) 2 volume := by rw [memLp_iff]; exact hlt
    exact hK_memLp.integrable_mul (Lp.memLp g)
  have hschur : ∀ g : L2Space 1,
      MemLp (fun x ↦ ∫ y, K x y * g y) 2 volume ∧
        eLpNorm (fun x ↦ ∫ y, K x y * g y) 2 volume ≤ 2 * eLpNorm g 2 volume := fun g ↦ by
    have hcont_K : Continuous (Function.uncurry K) := by
      unfold Function.uncurry K counterexampleKernel1D; fun_prop (disch := intro p; positivity)
    have hmeas_op : AEStronglyMeasurable (fun x ↦ ∫ y, K x y * g y) volume :=
      (AEStronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
        (hcont_K.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))).congr (.of_forall fun _ ↦ rfl)
    have hlint_K : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ 2 := fun x ↦ by
      simp_rw [Real.eNorm_eq_ofReal (hK_nonneg x _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hK_int x) (.of_forall fun y ↦ hK_nonneg x y)]
      exact (ENNReal.ofReal_le_ofReal (integrable_and_integral_counterexampleKernel1D x).2).trans_eq
        (by norm_num)
    have hpt_sq : ∀ x, ‖∫ y, K x y * g y‖ₑ ^ (2 : ℝ) ≤
        2 * ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := fun x ↦ by
      have hm_Kx : AEMeasurable (fun y ↦ ‖K x y‖ₑ ^ ((1 : ℝ) / 2)) volume :=
        (hcont_K.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable.eNorm.pow_const _
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hm_Kx (hm_Kx.mul (Lp.aestronglyMeasurable g).eNorm)
      simp only [Pi.mul_apply] at hcs
      have hsq1 :
          (∫⁻ y, (‖K x y‖ₑ ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ∂volume) = ∫⁻ y, ‖K x y‖ₑ ∂volume :=
        lintegral_congr fun y ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      have hsq2 : (∫⁻ y, (‖K x y‖ₑ ^ ((1 : ℝ) / 2) * ‖g y‖ₑ) ^ (2 : ℝ) ∂volume) =
          ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := lintegral_congr fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      rw [hsq1, hsq2] at hcs
      have hbound1 : ‖∫ y, K x y * g y‖ₑ ≤
          (∫⁻ y, ‖K x y‖ₑ ∂volume) ^ ((1 : ℝ) / 2) *
            (∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        calc ∫⁻ y, ‖K x y * g y‖ₑ ∂volume
            = ∫⁻ y, ‖K x y‖ₑ ^ ((1 : ℝ) / 2) * (‖K x y‖ₑ ^ ((1 : ℝ) / 2) * ‖g y‖ₑ) ∂volume :=
              lintegral_congr fun y ↦ by
                rw [eNorm_mul, ← mul_assoc,
                  ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
                  add_halves, ENNReal.rpow_one]
          _ ≤ _ := hcs
      calc ‖∫ y, K x y * g y‖ₑ ^ (2 : ℝ)
          ≤ ((∫⁻ y, ‖K x y‖ₑ ∂volume) ^ ((1 : ℝ) / 2) *
              (∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hbound1 (by positivity)
        _ = (∫⁻ y, ‖K x y‖ₑ ∂volume) * ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
              ENNReal.rpow_one]
        _ ≤ 2 * ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := mul_le_mul_left (hlint_K x) _
    have htot :
        ∫⁻ x, ‖∫ y, K x y * g y‖ₑ ^ (2 : ℝ) ∂volume ≤ 4 * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
      have hmeas_prod : AEMeasurable
          (fun p : RSpace 1 × RSpace 1 ↦ ‖K p.1 p.2‖ₑ * ‖g p.2‖ₑ ^ (2 : ℝ))
          (volume.prod volume) :=
        hcont_K.aestronglyMeasurable.eNorm.mul
          (((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).eNorm.pow_const _)
      calc ∫⁻ x, ‖∫ y, K x y * g y‖ₑ ^ (2 : ℝ) ∂volume
          ≤ 2 * ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
            (lintegral_mono hpt_sq).trans_eq (lintegral_const_mul' _ _ ENNReal.ofNat_ne_top)
        _ = 2 * ∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ∂volume) * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [lintegral_lintegral_swap hmeas_prod]; congr 1
            exact lintegral_congr fun y ↦ lintegral_mul_const' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top)
        _ ≤ 2 * ∫⁻ y, 2 * ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
            gcongr with y; rw [lintegral_congr fun x ↦ by rw [hK_symm x y]]; exact hlint_K y
        _ = 4 * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← mul_assoc]; norm_num
    have hnorm_le : eLpNorm (fun x ↦ ∫ y, K x y * g y) 2 volume ≤ 2 * eLpNorm g 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_op,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable g)]
      simp only [ENNReal.toReal_ofNat]
      calc (∫⁻ x, ‖∫ y, K x y * g y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
          ≤ (4 * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow htot (by positivity)
        _ = 2 * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul,
              mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    have hmem : MemLp (fun x ↦ ∫ y, K x y * g y) 2 volume := by
      rw [memLp_iff]
      exact hnorm_le.trans_lt (ENNReal.mul_lt_top (by norm_num) (Lp.eLpNorm_lt_top g))
    exact ⟨hmem, hnorm_le⟩
  let T_lm : L2Space 1 →ₗ[ℝ] L2Space 1 :=
    { toFun := fun g ↦ (hschur g).1.toLp (fun x ↦ ∫ y, K x y * g y)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(hschur (g₁ + g₂)).1.coeFn_toLp,
          Lp.coeFn_add ((hschur g₁).1.toLp _) ((hschur g₂).1.toLp _),
          (hschur g₁).1.coeFn_toLp, (hschur g₂).1.coeFn_toLp] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add (hint_y g₁ x) (hint_y g₂ x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with y hy; rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext; rw [RingHom.id_apply]
        filter_upwards [(hschur (c • g)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hschur g).1.toLp _), (hschur g).1.coeFn_toLp] with x hcg hsmul hg
        rw [hcg, hsmul, Pi.smul_apply, hg, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
  let T : L2Space 1 →L[ℝ] L2Space 1 := LinearMap.mkContinuous T_lm 2 fun g ↦ by
    change ‖(hschur g).1.toLp (fun x ↦ ∫ y, K x y * g y)‖ ≤ 2 * ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top g)) (hschur g).2
  have hT_op : IsVasinCZOperator T K := by
    refine ⟨⟨1, 10, 1, isVasinCZKernel_counterexampleKernel1D⟩, fun g s _ _ ↦ ?_⟩
    filter_upwards [(hschur g).1.coeFn_toLp] with x hx _; exact hx
  set Q₀ := unitCube 1
  set D₀ := Q₀.dilate 2 two_pos
  have hf_memLp : MemLp (D₀.toSet.indicator (fun _ : RSpace 1 ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 D₀.measurableSet_toSet.nullMeasurableSet 1
      (Or.inr D₀.volume_toSet_ne_top)
  let f : L2Space 1 := hf_memLp.toLp (D₀.toSet.indicator fun _ ↦ (1 : ℝ))
  have hf_ae : (f : RSpace 1 → ℝ) =ᵐ[volume] D₀.toSet.indicator fun _ ↦ (1 : ℝ) :=
    hf_memLp.coeFn_toLp
  have hf_supp : ∀ᵐ x, x ∉ D₀.toSet → f x = 0 := by
    filter_upwards [hf_ae] with x hx hxn; rw [hx, indicator_of_notMem hxn]
  refine ⟨T, K, f, D₀.toSet, hT_op, D₀.isCompact_toSet, hf_supp, fun hfalse ↦ ?_⟩
  have htrue := ae_sub_tildeCZOp_eq_integral hT_op f
  have htrue_zero : ∫ y in D₀.toSetᶜ, K 0 y * f y = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hf_ae] with y hy hyc; rw [hy, indicator_of_notMem hyc, mul_zero]
  have havg_f : cubeAvg (f : RSpace 1 → ℝ) D₀ = 1 := by
    have hcongr : cubeAvg (f : RSpace 1 → ℝ) D₀ = cubeAvg (fun _ : RSpace 1 ↦ (1 : ℝ)) D₀ := by
      refine cubeAvg_congr_ae_restrict ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' D₀.measurableSet_toSet]
      filter_upwards [hf_ae] with y hy hyD; rw [hy, indicator_of_mem hyD]
    rw [hcongr, cubeAvg_const]
  have hvasin_neg : ∫ y in D₀.toSetᶜ, K 0 y * (f y - cubeAvg (f : RSpace 1 → ℝ) D₀) < 0 := by
    have hcongr : ∫ y in D₀.toSetᶜ, K 0 y * (f y - cubeAvg (f : RSpace 1 → ℝ) D₀) =
        ∫ y in D₀.toSetᶜ, (-K 0 y) := by
      refine setIntegral_congr_ae D₀.measurableSet_toSet.compl ?_
      filter_upwards [hf_ae] with y hy hyc; rw [hy, indicator_of_notMem hyc, havg_f]; ring
    rw [hcongr, integral_neg, neg_lt_zero]
    let p₀ : RSpace 1 := WithLp.toLp 2 fun _ ↦ 3
    have hball_sub : ball p₀ 1 ⊆ D₀.toSetᶜ := fun y hy ↦ by
      simp only [mem_ball, dist_eq_norm] at hy
      have hcoord : |y 0 - p₀ 0| ≤ ‖y - p₀‖ := abs_apply_le_norm (y - p₀) 0
      intro hyD
      have hy0 : |y 0| ≤ 1 := by simpa [D₀, Q₀] using hyD 0
      have hp0 : p₀ 0 = 3 := rfl
      rw [abs_le] at hy0 hcoord; linarith
    have hpos_on : ∀ y ∈ D₀.toSetᶜ, 0 < K 0 y := fun y _ ↦ by
      simp only [K, counterexampleKernel1D]; positivity
    have hsupp_pos : 0 < (volume.restrict D₀.toSetᶜ) (Function.support (K 0)) := by
      rw [Measure.restrict_apply' D₀.measurableSet_toSet.compl]
      refine lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨p₀, mem_ball_self zero_lt_one⟩)
        (measure_mono fun y hy ↦ ⟨(hpos_on y (hball_sub hy)).ne', hball_sub hy⟩)
    exact (integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun y ↦ hK_nonneg 0 y) (hK_int 0).integrableOn).2 hsupp_pos
  have hQ₀_nonempty : ∃ x ∈ Q₀.toSet,
      ((T f : RSpace 1 → ℝ) x - tildeCZOp T K f x = ∫ y in D₀.toSetᶜ, K 0 y * f y) ∧
      ((T f : RSpace 1 → ℝ) x - tildeCZOp T K f x =
        ∫ y in D₀.toSetᶜ, K 0 y * (f y - cubeAvg (f : RSpace 1 → ℝ) D₀)) := by
    have hboth := htrue.and hfalse
    rw [ae_restrict_iff' Q₀.measurableSet_toSet] at hboth
    by_contra hnone; simp only [not_exists, not_and] at hnone
    have hsub : Q₀.toSet ⊆ {x | ¬ (x ∈ Q₀.toSet →
        ((T f : RSpace 1 → ℝ) x - tildeCZOp T K f x = ∫ y in D₀.toSetᶜ, K 0 y * f y) ∧
        ((T f : RSpace 1 → ℝ) x - tildeCZOp T K f x =
          ∫ y in D₀.toSetᶜ, K 0 y * (f y - cubeAvg (f : RSpace 1 → ℝ) D₀)))} :=
      fun x hx h ↦ hnone x hx (h hx).1 (h hx).2
    exact Q₀.volume_toSet_ne_zero (measure_mono_null hsub hboth)
  obtain ⟨x, _, h1, h2⟩ := hQ₀_nonempty
  linarith [h1, h2, htrue_zero, hvasin_neg]

end CocycleAndTildeOp

end Papers.arxiv_2308_10887

end
