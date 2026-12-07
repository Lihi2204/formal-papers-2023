module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10297.FractionalProblem
public import Papers.arxiv_2302_10297.SubdifferentialCalculus

/-!
# Sequential Henig Proper Optimality Conditions

This module formalizes Section 4 (Theorems 6–8) of Moustaid, Laghdir, Dali, and Rikouane
(`arXiv:2302.10297v1`): sequential Henig proper optimality conditions for `(P)` and `(P_{xBar})`.

## Main declarations

* `isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph`,
  `isHenigProperlyEfficient_fracObj_iff_seq_conjEpigraph`,
  `isHenigProperlyEfficient_fracObj_iff_seq_conjEpigraph_of_pos_bounds`:
  Theorem 6 (lines 444–512), sequential optimality via conjugate epigraphs.
* `isHenigProperlyEfficient_paramObj_iff_seq_epsSubdifferential`,
  `isHenigProperlyEfficient_fracObj_iff_seq_epsSubdifferential`,
  `isHenigProperlyEfficient_fracObj_iff_seq_epsSubdifferential_of_pos_bounds`:
  Theorem 7 (lines 514–605), sequential optimality via `γ_n`-subdifferentials.
* `isHenigProperlyEfficient_paramObj_iff_seq_subdifferential`,
  `isHenigProperlyEfficient_fracObj_iff_seq_subdifferential`,
  `isHenigProperlyEfficient_fracObj_iff_seq_subdifferential_of_pos_bounds`:
  Theorem 8 (lines 610–737), sequential optimality via exact subdifferentials.

## Source correspondence

Read against `Sequential_Henig_proper_optimality_conditions__1_.tex`
(`arXiv:2302.10297v1`, lines 443–737). See `README.md#formalization-notes` for the uniform
denominator-ratio bound inherited from Lemma 2 in the fractional forms of Theorems 6–8.
-/

namespace Papers.arxiv_2302_10297

open Set Topology Filter
open scoped Pointwise

public section
noncomputable section

universe u v

/-! ### Private helpers for Section 4 -/

private lemma euclid_add_apply' {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (x + y) i = x i + y i := rfl
private lemma euclid_sub_apply' {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (x - y) i = x i - y i := rfl
private lemma euclid_smul_apply' {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (c • x) i = c * x i := rfl
private lemma euclid_single_apply' {m : ℕ} (i j : Fin m) (a : ℝ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := Pi.single_apply i a j

private def dualWeightVec {m : ℕ} (lam : Fin m → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  ∑ i : Fin m, lam i • EuclideanSpace.proj i

private lemma dualWeightVec_single {m : ℕ} (lam : Fin m → ℝ) (j : Fin m) :
    dualWeightVec lam (EuclideanSpace.single j 1) = lam j := by
  dsimp [dualWeightVec]
  rw [sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma dualWeightVec_mem_strictDualCone {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    dualWeightVec lam ∈ strictDualCone (orthantPointedCone m) :=
  (mem_strictDualCone_orthant_iff _).mpr fun j ↦ by rw [dualWeightVec_single]; exact hlam j

private lemma tendsto_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → StrongDual ℝ E} (hu : Tendsto u atTop (𝓝 0)) (v : E) :
    Tendsto (fun n ↦ u n v) atTop (𝓝 0) :=
  ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto 0).comp hu

private lemma tendsto_fin_sum {m : ℕ} {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : Fin m → ℕ → M} {l : Fin m → M}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i : Fin m, f i n) atTop (𝓝 (∑ i : Fin m, l i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ hf i.castSucc)).add (hf (Fin.last k))

private lemma mem_conjEpigraph_erealIndicator_neg_cone_iff {Y : Type v}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (KY : PointedCone ℝ Y) (yStar : StrongDual ℝ Y) (s : ℝ) :
    (yStar, s) ∈ conjEpigraph (TauCeti.erealIndicator (-(KY : Set Y))) ↔
      yStar ∈ dualCone KY ∧ 0 ≤ s := by
  rw [mem_conjEpigraph_iff, mem_dualCone_iff]
  constructor
  · intro hle
    have hs : 0 ≤ s := by
      have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ Y).flip
        (TauCeti.erealIndicator (-(KY : Set Y))) (0 : Y) yStar
      rw [LinearMap.flip_apply, topDualPairing_apply, map_zero,
        TauCeti.erealIndicator_of_mem (by simp : (0 : Y) ∈ -(KY : Set Y)), sub_zero] at hsub
      exact EReal.coe_le_coe_iff.mp (hsub.trans hle)
    refine ⟨fun k hk ↦ ?_, hs⟩
    by_contra hlt; push Not at hlt
    have hk_pos : 0 < yStar (-k) := by rw [map_neg]; linarith
    set t : ℝ := max 0 ((s + 1) / yStar (-k))
    have hmem : t • (-k) ∈ -(KY : Set Y) := by
      change -(t • (-k)) ∈ KY; rw [smul_neg, neg_neg]; exact KY.smul_mem (le_max_left _ _) hk
    have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ Y).flip
      (TauCeti.erealIndicator (-(KY : Set Y))) (t • (-k)) yStar
    rw [LinearMap.flip_apply, topDualPairing_apply, TauCeti.erealIndicator_of_mem hmem,
      sub_zero, map_smul, smul_eq_mul] at hsub
    have hle_real := EReal.coe_le_coe_iff.mp (hsub.trans hle)
    have hprod := (div_le_iff₀ hk_pos).mp (le_max_right 0 ((s + 1) / yStar (-k)))
    linarith
  · rintro ⟨hdual, hs⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ Y).flip fun y ↦ ?_
    by_cases hy : y ∈ -(KY : Set Y)
    · rw [LinearMap.flip_apply, topDualPairing_apply, TauCeti.erealIndicator_of_mem hy,
        sub_zero, EReal.coe_le_coe_iff]
      have hnonneg := hdual (-y) hy; rw [map_neg] at hnonneg; linarith
    · rw [LinearMap.flip_apply, topDualPairing_apply, TauCeti.erealIndicator_of_notMem hy,
        EReal.sub_top]; exact bot_le

private lemma isConeMonotone_vecIndicator_negCone' {Y : Type v} {Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) :
    IsConeMonotone KY KZ (vecIndicator (-(KY : Set Y)) : Y → WithTop Z) := by
  rw [isConeMonotone_iff]; intro y₁ y₂ hle; rw [coneLe_iff] at hle
  classical
  by_cases hy₂ : y₂ ∈ -(KY : Set Y)
  · have hy₁ : y₁ ∈ -(KY : Set Y) := by
      change -y₁ ∈ KY
      have hid : -y₁ = (-y₂) + (y₂ - y₁) := by abel
      rw [hid]; exact KY.add_mem hy₂ hle
    simp [hy₁, hy₂]
  · simp [hy₂]

private lemma isHenigProperlyEfficient_paramObj_iff_zero_mem_henigSubdifferential
    {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y]
    {m : ℕ} {C : Set X} {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    (f g : Fin m → X → ℝ) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      (0 : X →L[ℝ] EuclideanSpace ℝ (Fin m)) ∈
        henigSubdifferential (orthantPointedCone m)
          (fun x ↦ paramObj f g xBar x +
            vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) xBar := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := mem_fracFeasibleSet_iff.mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  let indH : X → WithTop (EuclideanSpace ℝ (Fin m)) :=
    vecComp (vecIndicator (-(KY : Set Y))) h
  have hS_eq : fracFeasibleSet C KY h = C ∩ vecDom indH := by
    ext x; simp only [mem_fracFeasibleSet_iff, mem_inter_iff, mem_vecDom_iff]
    refine and_congr_right fun _ ↦ ?_
    cases hx : h x with
    | top => simp [indH, hx]
    | coe w =>
      by_cases hw : -w ∈ KY
      · have hw' : w ∈ -(KY : Set Y) := hw; simp [indH, hx, hw, hw']
      · have hw' : w ∉ -(KY : Set Y) := hw; simp [indH, hx, hw, hw']
  have hdom_eq : vecDom (fun x ↦ paramObj f g xBar x + indH x) = vecDom indH := by
    ext x; simp only [mem_vecDom_iff, paramObj_apply]
    cases hx : indH x with | top => simp | coe v => simp [← WithTop.coe_add]
  have hxBar_dom2 : xBar ∈ C ∩ vecDom (fun x ↦ paramObj f g xBar x + indH x) := by
    rw [hdom_eq]; exact ⟨hxBarC, (hS_eq ▸ hxBar).2⟩
  have hxBar_ind0 : indH xBar = ((0 : EuclideanSpace ℝ (Fin m)) : WithTop _) := by
    have hw : yBar ∈ -(KY : Set Y) := hyBar'_KY; simp [indH, hxBar_h, hw]
  have hcongr_obj :
      IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      IsHenigProperlyEfficient (orthantPointedCone m) (fun x ↦ paramObj f g xBar x + indH x)
        C xBar := by
    rw [isHenigProperlyEfficient_iff, isHenigProperlyEfficient_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, KHat, hUniv, hInt, hMin⟩
      refine ⟨hxBarC, KHat, hUniv, hInt, fun x hxC hlt ↦ ?_⟩
      cases hx_ind : indH x with
      | top => rw [show paramObj f g xBar x + indH x = ⊤ by simp [hx_ind]] at hlt
               exact not_top_extConeStrictLt KHat _ hlt
      | coe v =>
        have hxS : x ∈ fracFeasibleSet C KY h :=
          hS_eq ▸ ⟨hxC, mem_vecDom_iff.mpr (by simp [hx_ind])⟩
        have hv0 : v = 0 := by
          obtain ⟨_, w, hxw, hw_neg⟩ := mem_fracFeasibleSet_iff.mp hxS
          have hw' : w ∈ -(KY : Set Y) := hw_neg
          simp only [indH, vecComp_apply_coe _ h hxw, vecIndicator_of_mem hw',
            WithTop.coe_eq_coe] at hx_ind; exact hx_ind.symm
        subst hv0; rw [hx_ind, hxBar_ind0, WithTop.coe_zero, add_zero, add_zero] at hlt
        exact hMin x hxS hlt
    · rintro ⟨_, KHat, hUniv, hInt, hMin⟩
      refine ⟨hxBar, KHat, hUniv, hInt, fun x hxS hlt ↦ ?_⟩
      obtain ⟨_, w, hxw, hw_neg⟩ := mem_fracFeasibleSet_iff.mp hxS
      have hw' : w ∈ -(KY : Set Y) := hw_neg
      have hx_ind0 : indH x = ((0 : EuclideanSpace ℝ (Fin m)) : WithTop _) := by
        simp [indH, hxw, hw']
      refine hMin x (hS_eq ▸ hxS).1 ?_
      rw [hx_ind0, hxBar_ind0, WithTop.coe_zero, add_zero, add_zero]; exact hlt
  exact hcongr_obj.trans
    (isHenigProperlyEfficient_iff_zero_mem_henigSubdifferential_add_vecIndicator hxBar_dom2)

private lemma isHenigProperlyEfficient_paramObj_of_weighted_min
    {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y]
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} {f g : Fin m → X → ℝ} {h : X → WithTop Y}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    (hh_conv : IsConeConvex KY h)
    (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y))
    {lam : Fin m → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hmin : ∀ x ∈ fracFeasibleSet C KY h,
      0 ≤ ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
      (fracFeasibleSet C KY h) xBar := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := mem_fracFeasibleSet_iff.mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  rw [isHenigProperlyEfficient_paramObj_iff_zero_mem_henigSubdifferential f g hxBar hxBar_h]
  have hconv_param : IsConeConvex (orthantPointedCone m) (paramObj f g xBar) := by
    rw [isConeConvex_iff]; intro x₁ x₂ a b ha hb hab
    simp only [paramObj_apply, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff,
      coneLe_iff, mem_orthantPointedCone_iff, euclid_sub_apply', euclid_add_apply',
      euclid_smul_apply']
    intro i
    have hν : 0 ≤ f i xBar / g i xBar := div_nonneg (hf_nonneg i) (hg_pos i).le
    have hfi := (hf_conv i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    have hgi := (hg_conc i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hfi hgi; nlinarith
  have hconv_tot : IsConeConvex (orthantPointedCone m)
      (fun x ↦ paramObj f g xBar x +
        vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) := by
    rw [isConeConvex_iff]; intro x₁ x₂ a b ha hb hab
    have h1 := (isConeConvex_iff _ _).mp hconv_param (x₁ := x₁) (x₂ := x₂) ha hb hab
    have h2 := (isConeConvex_iff _ _).mp (isConeConvex_vecComp
      (isConeConvex_vecIndicator (orthantPointedCone m) KY.convex.neg)
      (isConeMonotone_vecIndicator_negCone' KY (orthantPointedCone m)) hh_conv)
      (x₁ := x₁) (x₂ := x₂) ha hb hab
    have h3 := (isConeConvex_iff _ _).mp
      (isConeConvex_vecIndicator (orthantPointedCone m) hC_conv)
      (x₁ := x₁) (x₂ := x₂) ha hb hab
    have hsum := extConeLe_add (extConeLe_add h1 h2) h3
    have hrhs :
        extConeSmul a (paramObj f g xBar x₁) + extConeSmul b (paramObj f g xBar x₂) +
          (extConeSmul a (vecComp (vecIndicator (-(KY : Set Y))) h x₁) +
            extConeSmul b (vecComp (vecIndicator (-(KY : Set Y))) h x₂)) +
          (extConeSmul a (vecIndicator C x₁) + extConeSmul b (vecIndicator C x₂)) =
        extConeSmul a (paramObj f g xBar x₁ +
            vecComp (vecIndicator (-(KY : Set Y))) h x₁ + vecIndicator C x₁) +
          extConeSmul b (paramObj f g xBar x₂ +
            vecComp (vecIndicator (-(KY : Set Y))) h x₂ + vecIndicator C x₂) := by
      simp only [extConeSmul_add]; ac_rfl
    rwa [hrhs] at hsum
  have hyBar_negKY : yBar ∈ -(KY : Set Y) := hyBar'_KY
  have hxBar_tot : xBar ∈ vecDom (fun x ↦ paramObj f g xBar x +
      vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) := by
    simp [hxBarC, hxBar_h, hyBar_negKY]
  rw [henigSubdifferential_eq_biUnion_strictDualCone (isNontrivialCone_orthantPointedCone hm)
    hconv_tot hxBar_tot, mem_iUnion]
  refine ⟨dualWeightVec lam, mem_iUnion.mpr ⟨dualWeightVec_mem_strictDualCone hlam_pos, ?_⟩⟩
  rw [Set.mem_ofPred_eq, ContinuousLinearMap.comp_zero,
    TauCeti.mem_subdifferential_iff (B := (topDualPairing ℝ X).flip)]
  have hvec_eval : ∀ z ∈ fracFeasibleSet C KY h,
      vecScalarize (dualWeightVec lam) (fun x ↦ paramObj f g xBar x +
        vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) z =
        ((∑ i : Fin m, lam i * (f i z - (f i xBar / g i xBar) * g i z) : ℝ) : EReal) := by
    intro z hzS
    obtain ⟨hzC, w, hzw, hw_neg⟩ := mem_fracFeasibleSet_iff.mp hzS
    have hw' : w ∈ -(KY : Set Y) := hw_neg
    have hobj : paramObj f g xBar z +
        vecComp (vecIndicator (-(KY : Set Y))) h z + vecIndicator C z =
        (WithLp.toLp 2 (fun i ↦ f i z - (f i xBar / g i xBar) * g i z) :
          WithTop (EuclideanSpace ℝ (Fin m))) := by
      rw [paramObj_apply, vecComp_apply_coe _ h hzw, vecIndicator_of_mem hw',
        vecIndicator_of_mem hzC, ← WithTop.coe_add, ← WithTop.coe_add, add_zero, add_zero]
    rw [vecScalarize_apply_coe (dualWeightVec lam) (fun x ↦ paramObj f g xBar x +
      vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) hobj, EReal.coe_eq_coe_iff]
    dsimp [dualWeightVec]; rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [smul_eq_mul]
  have hvalBar : vecScalarize (dualWeightVec lam) (fun x ↦ paramObj f g xBar x +
      vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) xBar = (0 : EReal) := by
    rw [hvec_eval xBar hxBar, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hgi0 : g i xBar ≠ 0 := (hg_pos i).ne'
    have hzero : f i xBar - f i xBar / g i xBar * g i xBar = 0 := by field_simp [hgi0]; ring
    rw [hzero, mul_zero]
  refine ⟨by rw [hvalBar]; exact EReal.zero_ne_bot, by rw [hvalBar]; exact EReal.zero_ne_top,
    fun x ↦ ?_⟩
  simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero]
  rw [hvalBar]
  by_cases hxS : x ∈ fracFeasibleSet C KY h
  · rw [hvec_eval x hxS, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hmin x hxS
  · have htop : paramObj f g xBar x +
        vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x = ⊤ := by
      by_cases hxC : x ∈ C
      · cases hxh : h x with
        | top => simp [hxC, hxh]
        | coe w =>
          have hw' : w ∉ -(KY : Set Y) := fun hw ↦
            hxS (mem_fracFeasibleSet_iff.mpr ⟨hxC, w, hxh, hw⟩)
          simp [hxC, hxh, hw']
      · simp [hxC]
    rw [vecScalarize_apply_top (dualWeightVec lam) (fun x ↦ paramObj f g xBar x +
      vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) htop]; exact le_top

private def idxF {m : ℕ} (i : Fin m) : Fin (2 * m + 1) := ⟨i.val, by omega⟩

private def idxG {m : ℕ} (i : Fin m) : Fin (2 * m + 1) := ⟨m + i.val, by omega⟩

private def splitFin2m1 {α : Type*} {m : ℕ} (u v : Fin m → α) (w : α)
    (j : Fin (2 * m + 1)) : α :=
  if h1 : j.val < m then u ⟨j.val, h1⟩
  else if h2 : j.val < 2 * m then v ⟨j.val - m, by omega⟩
  else w

@[simp]
private lemma splitFin2m1_idxF {α : Type*} {m : ℕ} (u v : Fin m → α) (w : α) (i : Fin m) :
    splitFin2m1 u v w (idxF i) = u i := by
  unfold splitFin2m1 idxF; simp [i.isLt]

@[simp]
private lemma splitFin2m1_idxG {α : Type*} {m : ℕ} (u v : Fin m → α) (w : α) (i : Fin m) :
    splitFin2m1 u v w (idxG i) = v i := by
  unfold splitFin2m1 idxG
  have hnot : ¬ (m + i.val < m) := by omega
  have hlt : m + i.val < 2 * m := by omega
  simp only [hnot, ↓reduceDIte, hlt]
  have hi : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_cancel_left m i.val)
  rw [hi]

@[simp]
private lemma splitFin2m1_last {α : Type*} {m : ℕ} (u v : Fin m → α) (w : α) :
    splitFin2m1 u v w (Fin.last (2 * m)) = w := by
  dsimp [splitFin2m1]
  rw [dite_eq_right (by simp; omega), dite_eq_right (by simp)]

private lemma fin_two_mul_add_one_cases {m : ℕ} {P : Fin (2 * m + 1) → Prop}
    (hF : ∀ i : Fin m, P (idxF i)) (hG : ∀ i : Fin m, P (idxG i))
    (hC : P (Fin.last (2 * m))) (j : Fin (2 * m + 1)) : P j := by
  by_cases h1 : j.val < m
  · have heq : j = idxF ⟨j.val, h1⟩ := Fin.ext rfl; rw [heq]; exact hF _
  · by_cases h2 : j.val < 2 * m
    · have heq : j = idxG ⟨j.val - m, by omega⟩ := Fin.ext (by dsimp [idxG]; omega)
      rw [heq]; exact hG _
    · have heq : j = Fin.last (2 * m) := Fin.ext (by dsimp [Fin.last]; omega)
      rw [heq]; exact hC

private lemma sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] (m : ℕ)
    (u : Fin (2 * m + 1) → M) :
    ∑ j : Fin (2 * m + 1), u j =
      ∑ i : Fin m, u (idxF i) + ∑ i : Fin m, u (idxG i) + u (Fin.last (2 * m)) := by
  rw [Fin.sum_univ_castSucc]; congr 1
  have hreidx : ∑ j : Fin (2 * m), u j.castSucc = ∑ k : Fin (m + m), u ⟨k.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr (two_mul m)) _ _ fun _ ↦ congrArg u (Fin.ext rfl)
  rw [hreidx, Fin.sum_univ_add]; rfl

private def seqOptMap {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ) (C : Set X) (xBar : X) :
    Fin (2 * m + 1) → X → WithTop (EuclideanSpace ℝ (Fin m)) :=
  splitFin2m1
    (fun i x ↦ ((EuclideanSpace.single i (f i x) : EuclideanSpace ℝ (Fin m)) : WithTop _))
    (fun i x ↦ ((EuclideanSpace.single i ((f i xBar / g i xBar) * (-g i x)) :
      EuclideanSpace ℝ (Fin m)) : WithTop _))
    (vecIndicator C)

private lemma coe_sum_withTop {Z : Type*} [AddCommMonoid Z] {n : ℕ} (u : Fin n → Z) :
    (∑ i : Fin n, (u i : WithTop Z)) = ((∑ i : Fin n, u i : Z) : WithTop Z) := by
  induction n with
  | zero => simp
  | succ k ih => simp only [Fin.sum_univ_castSucc, ih (fun i ↦ u i.castSucc), ← WithTop.coe_add]

private lemma seqOptMap_sum_eq {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ) (C : Set X) (xBar x : X) :
    ∑ j : Fin (2 * m + 1), seqOptMap f g C xBar j x =
      paramObj f g xBar x + vecIndicator C x := by
  rw [sum_fin_two_mul_add_one]
  simp only [seqOptMap, splitFin2m1_idxF, splitFin2m1_idxG, splitFin2m1_last, coe_sum_withTop,
    ← WithTop.coe_add]
  congr 1; rw [paramObj_apply]; congr 1
  refine PiLp.ext fun k ↦ ?_
  have hadd : ∀ (u v : EuclideanSpace ℝ (Fin m)), (u + v).ofLp k = u.ofLp k + v.ofLp k :=
    fun _ _ ↦ rfl
  rw [hadd]
  have hsum_single : ∀ (s : Finset (Fin m)) (a : Fin m → ℝ),
      (∑ i ∈ s, EuclideanSpace.single i (a i) : EuclideanSpace ℝ (Fin m)).ofLp k =
        if k ∈ s then a k else 0 := by
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, hadd, euclid_single_apply', ih]
      by_cases hkb : k = b
      · subst hkb; simp [hb]
      · simp [hkb]
  rw [hsum_single, hsum_single]; simp; ring

private lemma isVecProper_seqOptMap {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ)
    {C : Set X} {xBar : X} (hxBarC : xBar ∈ C) (j : Fin (2 * m + 1)) :
    IsVecProper (seqOptMap f g C xBar j) :=
  (isVecProper_iff _).mpr ⟨xBar, mem_vecDom_iff.mpr
    (fin_two_mul_add_one_cases (P := fun l ↦ seqOptMap f g C xBar l xBar ≠ ⊤)
      (fun i ↦ by simp [seqOptMap]) (fun i ↦ by simp [seqOptMap])
      (by simp [seqOptMap, hxBarC]) j)⟩

private lemma isConeConvex_single_real {X : Type u} [AddCommGroup X] [Module ℝ X]
    {m : ℕ} (i : Fin m) {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsConeConvex (orthantPointedCone m)
      (fun x ↦ ((EuclideanSpace.single i (φ x) : EuclideanSpace ℝ (Fin m)) : WithTop _)) := by
  rw [isConeConvex_iff]; intro x₁ x₂ a b ha hb hab
  rw [extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff, coneLe_iff,
    mem_orthantPointedCone_iff]
  intro k
  rw [euclid_sub_apply', euclid_add_apply', euclid_smul_apply', euclid_smul_apply',
    euclid_single_apply', euclid_single_apply', euclid_single_apply']
  split_ifs with hki
  · subst hki; have hconv := hφ.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hconv; linarith
  · simp

private lemma isConeConvex_seqOptMap {X : Type u} [AddCommGroup X] [Module ℝ X]
    {m : ℕ} {f g : Fin m → X → ℝ} {C : Set X} (hC_conv : Convex ℝ C)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    (j : Fin (2 * m + 1)) :
    IsConeConvex (orthantPointedCone m) (seqOptMap f g C xBar j) :=
  fin_two_mul_add_one_cases
    (P := fun j ↦ IsConeConvex (orthantPointedCone m) (seqOptMap f g C xBar j))
    (fun i ↦ by
      simp only [seqOptMap, splitFin2m1_idxF]; exact isConeConvex_single_real i (hf_conv i))
    (fun i ↦ by
      simp only [seqOptMap, splitFin2m1_idxG]
      refine isConeConvex_single_real i ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      have hν : 0 ≤ f i xBar / g i xBar := div_nonneg (hf_nonneg i) (hg_pos i).le
      have hgi := (hg_conc i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hgi ⊢; nlinarith)
    (by simp only [seqOptMap, splitFin2m1_last]; exact isConeConvex_vecIndicator _ hC_conv) j

private lemma euclid_single_smul_one {m : ℕ} (i : Fin m) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin m)) = c • EuclideanSpace.single i 1 := by
  ext k; rw [euclid_smul_apply', euclid_single_apply', euclid_single_apply']; split_ifs <;> ring

private lemma vecScalarize_seqOptMap_idxF {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ)
    (C : Set X) (xBar : X) (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    vecScalarize zStar (seqOptMap f g C xBar (idxF i)) =
      fun x ↦ ((zStar (EuclideanSpace.single i 1) * f i x : ℝ) : EReal) := by
  ext x; simp only [seqOptMap, splitFin2m1_idxF]
  rw [vecScalarize_apply_coe zStar
    (fun x ↦ ((EuclideanSpace.single i (f i x) : EuclideanSpace ℝ (Fin m)) : WithTop _)) rfl,
    EReal.coe_eq_coe_iff, euclid_single_smul_one, map_smul, smul_eq_mul, mul_comm]

private lemma vecScalarize_seqOptMap_idxG {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ)
    (C : Set X) (xBar : X) (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    vecScalarize zStar (seqOptMap f g C xBar (idxG i)) =
      fun x ↦
        ((zStar (EuclideanSpace.single i 1) * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal) := by
  ext x; simp only [seqOptMap, splitFin2m1_idxG]
  rw [vecScalarize_apply_coe zStar
    (fun x ↦ ((EuclideanSpace.single i ((f i xBar / g i xBar) * (-g i x)) :
      EuclideanSpace ℝ (Fin m)) : WithTop _)) rfl,
    EReal.coe_eq_coe_iff, euclid_single_smul_one, map_smul, smul_eq_mul]; ring

private lemma vecScalarize_seqOptMap_last {X : Type u} {m : ℕ} (f g : Fin m → X → ℝ)
    (C : Set X) (xBar : X) (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) :
    vecScalarize zStar (seqOptMap f g C xBar (Fin.last (2 * m))) = TauCeti.erealIndicator C := by
  simp only [seqOptMap, splitFin2m1_last]; exact vecScalarize_vecIndicator zStar C

private lemma lowerSemicontinuous_mul_ereal {X : Type u} [TopologicalSpace X]
    {c : ℝ} (hc : 0 ≤ c) {φ : X → ℝ} (hφ : LowerSemicontinuous φ) :
    LowerSemicontinuous (fun x ↦ ((c * φ x : ℝ) : EReal)) := by
  have hmul : LowerSemicontinuous (fun x ↦ c * φ x) := by
    intro x y hy
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_mul] at hy ⊢; exact Filter.Eventually.of_forall fun _ ↦ hy
    · have hy' : y / c < φ x := (div_lt_iff₀' hc_pos).mpr hy
      filter_upwards [hφ x (y / c) hy'] with z hz; exact (div_lt_iff₀' hc_pos).mp hz
  exact continuous_coe_real_ereal.comp_lowerSemicontinuous hmul
    (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)

private lemma isStrictStarConeLsc_seqOptMap {X : Type u} [TopologicalSpace X]
    {m : ℕ} {f g : Fin m → X → ℝ} {C : Set X} (hC_closed : IsClosed C)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    (j : Fin (2 * m + 1)) :
    IsStrictStarConeLsc (orthantPointedCone m) (seqOptMap f g C xBar j) := by
  rw [isStrictStarConeLsc_iff]; intro zStar hzStar
  have hz_pos : ∀ i : Fin m, 0 < zStar (EuclideanSpace.single i 1) :=
    (mem_strictDualCone_orthant_iff zStar).mp hzStar
  refine fin_two_mul_add_one_cases (m := m)
    (P := fun j ↦ LowerSemicontinuous (vecScalarize zStar (seqOptMap f g C xBar j)))
    (fun i ↦ ?_) (fun i ↦ ?_) ?_ j
  · rw [vecScalarize_seqOptMap_idxF]; exact lowerSemicontinuous_mul_ereal (hz_pos i).le (hf_lsc i)
  · rw [vecScalarize_seqOptMap_idxG]
    have hcoeff : 0 ≤ zStar (EuclideanSpace.single i 1) * (f i xBar / g i xBar) :=
      mul_nonneg (hz_pos i).le (div_nonneg (hf_nonneg i) (hg_pos i).le)
    exact lowerSemicontinuous_mul_ereal hcoeff (hg_neg_lsc i)
  · rw [vecScalarize_seqOptMap_last, TauCeti.lowerSemicontinuous_erealIndicator_iff]
    exact hC_closed

/-! ### Theorem 6 (lines 444–512): Sequential optimality via conjugate epigraphs -/

/-- **Theorem 6 (lines 444–512, parametric form)**: on reflexive real Banach spaces
`X`, `Y` (`1 ≤ m`), `xBar ∈ fracFeasibleSet C KY h` (`h xBar = ↑yBar`) is Henig properly efficient
for `(P_{xBar})` iff conjugate-epigraph sequences exist with vanishing limits. -/
theorem isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    {h : X → WithTop Y} (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (a b : Fin m → ℕ → ℝ) (cStar uStar : ℕ → StrongDual ℝ X)
        (d t s : ℕ → ℝ) (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧
        (∀ i n, (xStar i n, a i n) ∈ conjEpigraph (fun x ↦ ((lam i * f i x : ℝ) : EReal))) ∧
        (∀ i n, (wStar i n, b i n) ∈
          conjEpigraph (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal))) ∧
        (∀ n, (cStar n, d n) ∈ conjEpigraph (TauCeti.erealIndicator C)) ∧
        (∀ n, yStar n ∈ dualCone KY) ∧ (∀ n, 0 ≤ s n) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, (uStar n, t n) ∈ conjEpigraph (vecScalarize (-vStar n) h)) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, a i n + ∑ i, b i n + d n + t n + s n) atTop (𝓝 0) := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := mem_fracFeasibleSet_iff.mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  have hyBar_negKY : yBar ∈ -(KY : Set Y) := hyBar'_KY
  rw [isHenigProperlyEfficient_paramObj_iff_zero_mem_henigSubdifferential f g hxBar hxBar_h]
  have hfun_eq : (fun x ↦ paramObj f g xBar x +
      vecComp (vecIndicator (-(KY : Set Y))) h x + vecIndicator C x) =
      fun x ↦ ∑ j : Fin (2 * m + 1), seqOptMap f g C xBar j x +
        vecComp (vecIndicator (-(KY : Set Y))) h x := by ext x; rw [seqOptMap_sum_eq]; abel
  rw [hfun_eq]
  let gInd : Y → WithTop (EuclideanSpace ℝ (Fin m)) := vecIndicator (-(KY : Set Y))
  have hg_prop : IsVecProper gInd :=
    (isVecProper_iff _).mpr ⟨0, mem_vecDom_iff.mpr (by simp [gInd])⟩
  have hg_lsc : IsStrictStarConeLsc (orthantPointedCone m) gInd := by
    rw [isStrictStarConeLsc_iff]; intro zStar _
    rw [vecScalarize_vecIndicator, TauCeti.lowerSemicontinuous_erealIndicator_iff]
    exact hKY_closed.neg
  have hxBar_mem : xBar ∈ (⋂ j : Fin (2 * m + 1), vecDom (seqOptMap f g C xBar j)) ∩
      vecDom h ∩ {x | ∃ y : Y, h x = (y : WithTop Y) ∧ y ∈ vecDom gInd} := by
    refine ⟨⟨mem_iInter.mpr (fin_two_mul_add_one_cases
        (fun i ↦ mem_vecDom_iff.mpr (by simp [seqOptMap]))
        (fun i ↦ mem_vecDom_iff.mpr (by simp [seqOptMap]))
        (mem_vecDom_iff.mpr (by simp [seqOptMap, hxBarC]))),
      mem_vecDom_iff.mpr (by simp [hxBar_h])⟩,
      yBar, hxBar_h, mem_vecDom_iff.mpr (by simp [gInd, hyBar_negKY])⟩
  rw [mem_henigSubdifferential_sum_add_vecComp_iff hreflX hreflY
    (isNontrivialCone_orthantPointedCone hm) (by omega)
    (isVecProper_seqOptMap f g hxBarC)
    (isConeConvex_seqOptMap hC_conv hf_conv hg_conc hf_nonneg hg_pos)
    (isStrictStarConeLsc_seqOptMap hC_closed hf_lsc hg_neg_lsc hf_nonneg hg_pos)
    hg_prop (isConeConvex_vecIndicator (orthantPointedCone m) KY.convex.neg) hg_lsc
    (isConeMonotone_vecIndicator_negCone' KY _) hh_prop hh_conv hh_epi hxBar_mem 0]
  have htarget_zero (zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) :
      zStar ((0 : X →L[ℝ] EuclideanSpace ℝ (Fin m)) xBar) -
        ∑ j : Fin (2 * m + 1), (vecScalarize zStar (seqOptMap f g C xBar j) xBar).toReal -
        (vecScalarize zStar (vecComp gInd h) xBar).toReal = 0 := by
    rw [zero_apply, map_zero, zero_sub, sum_fin_two_mul_add_one]
    simp only [vecScalarize_seqOptMap_idxF, vecScalarize_seqOptMap_idxG,
      vecScalarize_seqOptMap_last, EReal.toReal_coe]
    have hC0 : (TauCeti.erealIndicator C xBar).toReal = 0 := by
      rw [TauCeti.erealIndicator_of_mem hxBarC, EReal.toReal_zero]
    have hH0 : (vecScalarize zStar (vecComp gInd h) xBar).toReal = 0 := by
      rw [vecScalarize_vecComp_apply_coe zStar gInd h hxBar_h]; simp [gInd, hyBar_negKY]
    rw [hC0, add_zero, hH0, sub_zero, neg_eq_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hgi0 : g i xBar ≠ 0 := (hg_pos i).ne'; field_simp [hgi0]; ring
  simp_rw [htarget_zero]
  constructor
  · rintro ⟨zStar, xBarStar, r, yStar, s, vStar, uStar, t,
      hzStar, hxBar_epi, hy_epi, hv_cone, hu_epi, hlim_x, hlim_y, hlim_r⟩
    have hy_pair : ∀ n, yStar n ∈ dualCone KY ∧ 0 ≤ s n := fun n ↦ by
      have hy := hy_epi n; rw [vecScalarize_vecIndicator] at hy
      exact (mem_conjEpigraph_erealIndicator_neg_cone_iff KY (yStar n) (s n)).mp hy
    refine ⟨fun i ↦ zStar (EuclideanSpace.single i 1),
      fun i n ↦ xBarStar (idxF i) n, fun i n ↦ xBarStar (idxG i) n,
      fun i n ↦ r (idxF i) n, fun i n ↦ r (idxG i) n,
      fun n ↦ xBarStar (Fin.last (2 * m)) n, uStar,
      fun n ↦ r (Fin.last (2 * m)) n, t, s, yStar, vStar,
      (mem_strictDualCone_orthant_iff zStar).mp hzStar,
      fun i n ↦ by have hi := hxBar_epi (idxF i) n; rwa [vecScalarize_seqOptMap_idxF] at hi,
      fun i n ↦ by have hi := hxBar_epi (idxG i) n; rwa [vecScalarize_seqOptMap_idxG] at hi,
      fun n ↦ by have hc := hxBar_epi (Fin.last (2 * m)) n; rwa [vecScalarize_seqOptMap_last] at hc,
      fun n ↦ (hy_pair n).1, fun n ↦ (hy_pair n).2, hv_cone, hu_epi, ?_, hlim_y, ?_⟩
    · rw [ContinuousLinearMap.comp_zero] at hlim_x
      refine hlim_x.congr fun n ↦ ?_; rw [sum_fin_two_mul_add_one]
    · refine hlim_r.congr fun n ↦ ?_; rw [sum_fin_two_mul_add_one]; ring
  · rintro ⟨lam, xStar, wStar, a, b, cStar, uStar, d, t, s, yStar, vStar,
      hlam_pos, ha_epi, hb_epi, hd_epi, hy_dual, hs_nonneg, hv_cone, hu_epi,
      hlim_x, hlim_y, hlim_r⟩
    let xBarStar : Fin (2 * m + 1) → ℕ → StrongDual ℝ X := fun j n ↦
      splitFin2m1 (fun i ↦ xStar i n) (fun i ↦ wStar i n) (cStar n) j
    let r : Fin (2 * m + 1) → ℕ → ℝ := fun j n ↦
      splitFin2m1 (fun i ↦ a i n) (fun i ↦ b i n) (d n) j
    have hxBar_epi : ∀ j n, (xBarStar j n, r j n) ∈
        conjEpigraph (vecScalarize (dualWeightVec lam) (seqOptMap f g C xBar j)) :=
      fun j n ↦ fin_two_mul_add_one_cases
        (P := fun j ↦ (xBarStar j n, r j n) ∈
          conjEpigraph (vecScalarize (dualWeightVec lam) (seqOptMap f g C xBar j)))
        (fun i ↦ by dsimp [xBarStar, r]; rw [splitFin2m1_idxF, splitFin2m1_idxF,
          vecScalarize_seqOptMap_idxF, dualWeightVec_single]; exact ha_epi i n)
        (fun i ↦ by dsimp [xBarStar, r]; rw [splitFin2m1_idxG, splitFin2m1_idxG,
          vecScalarize_seqOptMap_idxG, dualWeightVec_single]; exact hb_epi i n)
        (by dsimp [xBarStar, r]; rw [splitFin2m1_last, splitFin2m1_last,
          vecScalarize_seqOptMap_last]; exact hd_epi n) j
    have hy_epi : ∀ n,
        (yStar n, s n) ∈ conjEpigraph (vecScalarize (dualWeightVec lam) gInd) := fun n ↦ by
      rw [vecScalarize_vecIndicator, mem_conjEpigraph_erealIndicator_neg_cone_iff]
      exact ⟨hy_dual n, hs_nonneg n⟩
    have hlim_x' : Tendsto (fun n ↦ ∑ j : Fin (2 * m + 1), xBarStar j n + uStar n) atTop
        (𝓝 ((dualWeightVec lam).comp (0 : X →L[ℝ] EuclideanSpace ℝ (Fin m)))) := by
      rw [ContinuousLinearMap.comp_zero]
      refine hlim_x.congr fun n ↦ ?_; dsimp [xBarStar]
      rw [sum_fin_two_mul_add_one]; simp only [splitFin2m1_idxF, splitFin2m1_idxG, splitFin2m1_last]
    have hlim_r' : Tendsto (fun n ↦ ∑ j : Fin (2 * m + 1), r j n + s n + t n) atTop (𝓝 0) := by
      refine hlim_r.congr fun n ↦ ?_; dsimp [r]; rw [sum_fin_two_mul_add_one]; simp; ring
    exact ⟨dualWeightVec lam, xBarStar, r, yStar, s, vStar, uStar, t,
      dualWeightVec_mem_strictDualCone hlam_pos, hxBar_epi, hy_epi, hv_cone, hu_epi,
      hlim_x', hlim_y, hlim_r'⟩

/-- **Theorem 6 (lines 444–512, fractional form)**: under a uniform denominator-ratio
bound on `fracFeasibleSet C KY h`, Henig proper efficiency for `(P)` equals the conjugate-epigraph
conditions. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_conjEpigraph
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x)
    (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hg_ratio : ∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j : Fin m, g i x ≤ M * g j x)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (a b : Fin m → ℕ → ℝ) (cStar uStar : ℕ → StrongDual ℝ X)
        (d t s : ℕ → ℝ) (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧
        (∀ i n, (xStar i n, a i n) ∈ conjEpigraph (fun x ↦ ((lam i * f i x : ℝ) : EReal))) ∧
        (∀ i n, (wStar i n, b i n) ∈
          conjEpigraph (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal))) ∧
        (∀ n, (cStar n, d n) ∈ conjEpigraph (TauCeti.erealIndicator C)) ∧
        (∀ n, yStar n ∈ dualCone KY) ∧ (∀ n, 0 ≤ s n) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, (uStar n, t n) ∈ conjEpigraph (vecScalarize (-vStar n) h)) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, a i n + ∑ i, b i n + d n + t n + s n) atTop (𝓝 0) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio hm hg_pos hg_ratio xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph hreflX hreflY hm hC_closed hC_conv
      hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar) (hg_pos xBar hxBar)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

/-- Corollary of Theorem 6: when `0 < c ≤ g i x ≤ C_hi` uniformly on
`fracFeasibleSet C KY h`, Henig proper efficiency for `(P)` equals the conjugate-epigraph
conditions. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_conjEpigraph_of_pos_bounds
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x) {c C_hi : ℝ} (hc : 0 < c)
    (hg_bounds : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, c ≤ g i x ∧ g i x ≤ C_hi)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (a b : Fin m → ℕ → ℝ) (cStar uStar : ℕ → StrongDual ℝ X)
        (d t s : ℕ → ℝ) (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧
        (∀ i n, (xStar i n, a i n) ∈ conjEpigraph (fun x ↦ ((lam i * f i x : ℝ) : EReal))) ∧
        (∀ i n, (wStar i n, b i n) ∈
          conjEpigraph (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal))) ∧
        (∀ n, (cStar n, d n) ∈ conjEpigraph (TauCeti.erealIndicator C)) ∧
        (∀ n, yStar n ∈ dualCone KY) ∧ (∀ n, 0 ≤ s n) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, (uStar n, t n) ∈ conjEpigraph (vecScalarize (-vStar n) h)) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, a i n + ∑ i, b i n + d n + t n + s n) atTop (𝓝 0) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds hm hc hg_bounds xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph hreflX hreflY hm hC_closed
      hC_conv hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar)
      (fun i ↦ lt_of_lt_of_le hc (hg_bounds xBar hxBar i).1)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

/-! ### Theorem 7 (lines 514–605): Sequential `γ_n`-subdifferential optimality -/

private lemma epsSubdifferential_mono {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → EReal} {xBar : E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    TauCeti.epsSubdifferential (topDualPairing ℝ E).flip φ ε₁ xBar ⊆
      TauCeti.epsSubdifferential (topDualPairing ℝ E).flip φ ε₂ xBar := by
  intro xStar hxStar
  rw [TauCeti.mem_epsSubdifferential_iff (B := (topDualPairing ℝ E).flip)] at hxStar ⊢
  refine ⟨hxStar.1, hxStar.2.1, fun x ↦ ?_⟩
  have h2 : φ xBar + ↑((topDualPairing ℝ E).flip (x - xBar) xStar - ε₂) ≤
      φ xBar + ↑((topDualPairing ℝ E).flip (x - xBar) xStar - ε₁) :=
    add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith)) (φ xBar)
  exact h2.trans (hxStar.2.2 x)

private lemma epsNormalCone_mono {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} {xBar : E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsNormalCone ε₁ C xBar ⊆ epsNormalCone ε₂ C xBar := fun _ h ↦
  mem_epsNormalCone_iff.mpr
    ⟨(mem_epsNormalCone_iff.mp h).1, fun x hx ↦ ((mem_epsNormalCone_iff.mp h).2 x hx).trans hε⟩

private lemma mem_conjEpigraph_coe_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (φ : E → ℝ) (xBar : E) (xStar : StrongDual ℝ E) (r : ℝ) :
    (xStar, r) ∈ conjEpigraph (fun x ↦ ((φ x : ℝ) : EReal)) ↔
      ∃ ε ≥ 0, xStar ∈ TauCeti.epsSubdifferential (topDualPairing ℝ E).flip
        (fun x ↦ ((φ x : ℝ) : EReal)) ε xBar ∧ r = xStar xBar + ε - φ xBar := by
  rw [conjEpigraph_eq_biUnion_epsSubdifferential (fun _ ↦ EReal.coe_ne_bot _)
    (f := fun x ↦ ((φ x : ℝ) : EReal)) (r := φ xBar) rfl]
  simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop]

private lemma mem_conjEpigraph_indicator_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} {xBar : E} (hxBar : xBar ∈ S)
    (xStar : StrongDual ℝ E) (r : ℝ) :
    (xStar, r) ∈ conjEpigraph (TauCeti.erealIndicator S) ↔
      ∃ ε ≥ 0, xStar ∈ epsNormalCone ε S xBar ∧ r = xStar xBar + ε := by
  rw [conjEpigraph_eq_biUnion_epsSubdifferential (TauCeti.erealIndicator_ne_bot S)
    (r := 0) (TauCeti.erealIndicator_of_mem hxBar)]
  simp only [← epsNormalCone_eq_epsSubdifferential_erealIndicator,
    mem_iUnion, Set.mem_ofPred_eq, exists_prop, sub_zero]

/-- **Theorem 7 (lines 514–605, parametric form)**: on reflexive real Banach spaces
`X`, `Y` (`1 ≤ m`), `xBar ∈ fracFeasibleSet C KY h` (`h xBar = ↑yBar`) is Henig properly efficient
for `(P_{xBar})` iff `γ_n`-subgradients/normals at `xBar`, `yBar` exist with vanishing limits. -/
theorem isHenigProperlyEfficient_paramObj_iff_seq_epsSubdifferential
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    {h : X → WithTop Y} (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (γ : ℕ → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (cStar uStar : ℕ → StrongDual ℝ X) (vStar yStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, 0 ≤ γ n) ∧
        (∀ i n, xStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ i n, wStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ n, cStar n ∈ epsNormalCone (γ n) C xBar) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, yStar n ∈ dualCone KY ∧ yStar n ∈ epsNormalCone (γ n) (-(KY : Set Y)) yBar) ∧
        (∀ n, uStar n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (γ n) xBar) ∧
        Tendsto γ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := mem_fracFeasibleSet_iff.mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  have hyBar_negKY : yBar ∈ -(KY : Set Y) := hyBar'_KY
  constructor
  · intro hopt
    obtain ⟨lam, xStar, wStar, a, b, cStar, uStar, d, t, s, yStar, vStar,
      hlam_pos, ha_epi, hb_epi, hd_epi, hy_dual, hs_nonneg, hv_cone, hu_epi,
      hlim_x, hlim_y, hlim_r⟩ :=
      (isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph hreflX hreflY hm hC_closed hC_conv
        hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc hf_nonneg hg_pos
        hh_prop hh_conv hh_epi hxBar hxBar_h).mp hopt
    have hα_ex := fun i n ↦ (mem_conjEpigraph_coe_iff (fun x ↦ lam i * f i x) xBar
      (xStar i n) (a i n)).mp (ha_epi i n)
    have hβ_ex := fun i n ↦ (mem_conjEpigraph_coe_iff
      (fun x ↦ lam i * (f i xBar / g i xBar) * (-g i x)) xBar (wStar i n) (b i n)).mp (hb_epi i n)
    have hη_ex := fun n ↦ (mem_conjEpigraph_indicator_iff hxBarC (cStar n) (d n)).mp (hd_epi n)
    have hθ_ex := fun n ↦ (mem_conjEpigraph_indicator_iff hyBar_negKY (yStar n) (s n)).mp
      ((mem_conjEpigraph_erealIndicator_neg_cone_iff KY (yStar n) (s n)).mpr
        ⟨hy_dual n, hs_nonneg n⟩)
    have hε_ex : ∀ n, ∃ ε ≥ 0,
        uStar n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) ε xBar ∧
        t n = uStar n xBar + ε - (-vStar n) yBar := fun n ↦ by
      have hmem := hu_epi n
      rw [conjEpigraph_eq_biUnion_epsSubdifferential (vecScalarize_ne_bot (-vStar n) h)
        (r := (-vStar n) yBar) (vecScalarize_apply_coe (-vStar n) h hxBar_h)] at hmem
      simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hmem; exact hmem
    classical
    choose α hα_nonneg hx_eps ha_eq using hα_ex; choose β hβ_nonneg hw_eps hb_eq using hβ_ex
    choose η hη_nonneg hc_eps hd_eq using hη_ex; choose θ hθ_nonneg hy_eps hs_eq using hθ_ex
    choose ε hε_nonneg hu_eps ht_eq using hε_ex
    let γ : ℕ → ℝ := fun n ↦ ∑ i, α i n + ∑ i, β i n + η n + θ n + ε n
    have hα_sum : ∀ n, 0 ≤ ∑ k, α k n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hα_nonneg k n
    have hβ_sum : ∀ n, 0 ≤ ∑ k, β k n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hβ_nonneg k n
    have hγ_nonneg : ∀ n, 0 ≤ γ n := fun n ↦ by
      dsimp [γ]; linarith [hα_sum n, hβ_sum n, hη_nonneg n, hθ_nonneg n, hε_nonneg n]
    have hγ_ident : ∀ n, γ n =
        (∑ i, a i n + ∑ i, b i n + d n + t n + s n) -
          (∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) xBar -
          (yStar n + vStar n) yBar := by
      intro n; dsimp [γ]; simp_rw [ha_eq, hb_eq, hd_eq, hs_eq, ht_eq]
      simp only [add_apply, sum_apply, neg_apply, ← Finset.sum_add_distrib]
      have hcancel : ∑ i : Fin m, (xStar i n xBar + α i n - lam i * f i xBar +
          (wStar i n xBar + β i n - lam i * (f i xBar / g i xBar) * (-g i xBar))) =
          (∑ i : Fin m, (xStar i n xBar + wStar i n xBar)) +
            (∑ i : Fin m, (α i n + β i n)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hz : lam i * f i xBar + lam i * (f i xBar / g i xBar) * (-g i xBar) = 0 := by
          field_simp [(hg_pos i).ne']; ring
        linarith
      linarith
    have hγ_lim : Tendsto γ atTop (𝓝 0) := by
      have hsub := (hlim_r.sub (tendsto_apply_zero hlim_x xBar)).sub
        (tendsto_apply_zero hlim_y yBar)
      rw [sub_zero, sub_zero] at hsub; exact hsub.congr fun n ↦ (hγ_ident n).symm
    refine ⟨lam, γ, xStar, wStar, cStar, uStar, vStar, yStar,
      hlam_pos, hγ_nonneg,
      fun i n ↦ epsSubdifferential_mono (by
        have := Finset.single_le_sum (fun k _ ↦ hα_nonneg k n) (Finset.mem_univ i)
        dsimp [γ]; linarith [hβ_sum n, hη_nonneg n, hθ_nonneg n, hε_nonneg n]) (hx_eps i n),
      fun i n ↦ epsSubdifferential_mono (by
        have := Finset.single_le_sum (fun k _ ↦ hβ_nonneg k n) (Finset.mem_univ i)
        dsimp [γ]; linarith [hα_sum n, hη_nonneg n, hθ_nonneg n, hε_nonneg n]) (hw_eps i n),
      fun n ↦ epsNormalCone_mono (by
        dsimp [γ]; linarith [hα_sum n, hβ_sum n, hθ_nonneg n, hε_nonneg n]) (hc_eps n),
      hv_cone,
      fun n ↦ ⟨hy_dual n, epsNormalCone_mono (by
        dsimp [γ]; linarith [hα_sum n, hβ_sum n, hη_nonneg n, hε_nonneg n]) (hy_eps n)⟩,
      fun n ↦ epsSubdifferential_mono (by
        dsimp [γ]; linarith [hα_sum n, hβ_sum n, hη_nonneg n, hθ_nonneg n]) (hu_eps n),
      hγ_lim, hlim_x, hlim_y⟩
  · rintro ⟨lam, γ, xStar, wStar, cStar, uStar, vStar, yStar,
      hlam_pos, _, hx_eps, hw_eps, hc_eps, _, hy_eps, hu_eps, hγ_lim, hlim_x, hlim_y⟩
    refine isHenigProperlyEfficient_paramObj_of_weighted_min hm hC_conv hf_conv hg_conc
      hf_nonneg hg_pos hh_conv hxBar hxBar_h hlam_pos fun x hxS ↦ ?_
    obtain ⟨hxC, y, hxy, hy_KY⟩ := mem_fracFeasibleSet_iff.mp hxS
    have hy_negKY : y ∈ -(KY : Set Y) := hy_KY
    have hseq_le : ∀ n : ℕ,
        (∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) (x - xBar) +
          (yStar n + vStar n) (y - yBar) - (2 * (m : ℝ) + 3) * γ n ≤
          ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) := by
      intro n
      have h1 : ∀ i : Fin m,
          xStar i n (x - xBar) + lam i * f i xBar - γ n ≤ lam i * f i x := fun i ↦ by
        have hi := ((TauCeti.mem_epsSubdifferential_iff (B := (topDualPairing ℝ X).flip)).mp
          (hx_eps i n)).2.2 x
        rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
        linarith
      have h2 : ∀ i : Fin m,
          wStar i n (x - xBar) + lam i * (f i xBar / g i xBar) * (-g i xBar) - γ n ≤
            lam i * (f i xBar / g i xBar) * (-g i x) := fun i ↦ by
        have hi := ((TauCeti.mem_epsSubdifferential_iff (B := (topDualPairing ℝ X).flip)).mp
          (hw_eps i n)).2.2 x
        rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
        linarith
      have h3 : cStar n (x - xBar) ≤ γ n := (mem_epsNormalCone_iff.mp (hc_eps n)).2 x hxC
      have h4 : yStar n (y - yBar) ≤ γ n := (mem_epsNormalCone_iff.mp (hy_eps n).2).2 y hy_negKY
      have h5 : uStar n (x - xBar) + (-vStar n) yBar - γ n ≤ (-vStar n) y := by
        have hu := ((TauCeti.mem_epsSubdifferential_iff (B := (topDualPairing ℝ X).flip)).mp
          (hu_eps n)).2.2 x
        rw [LinearMap.flip_apply, topDualPairing_apply,
          vecScalarize_apply_coe (-vStar n) h hxBar_h,
          vecScalarize_apply_coe (-vStar n) h hxy,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
        linarith
      have hsum1 : ∑ i : Fin m, (xStar i n (x - xBar) + lam i * f i xBar - γ n) ≤
          ∑ i : Fin m, lam i * f i x := Finset.sum_le_sum fun i _ ↦ h1 i
      have hsum2 : ∑ i : Fin m,
          (wStar i n (x - xBar) + lam i * (f i xBar / g i xBar) * (-g i xBar) - γ n) ≤
          ∑ i : Fin m, lam i * (f i xBar / g i xBar) * (-g i x) :=
        Finset.sum_le_sum fun i _ ↦ h2 i
      have hcancelBar : ∑ i : Fin m, lam i * f i xBar +
          ∑ i : Fin m, lam i * (f i xBar / g i xBar) * (-g i xBar) = 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hgi0 : g i xBar ≠ 0 := (hg_pos i).ne'; field_simp [hgi0]; ring
      have hrhs_eq : ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) =
          ∑ i : Fin m, lam i * f i x +
            ∑ i : Fin m, lam i * (f i xBar / g i xBar) * (-g i x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv_diff : (-vStar n) y - (-vStar n) yBar = -vStar n (y - yBar) := by
        simp only [neg_apply, map_sub]; ring
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_apply, sum_apply] at hsum1 hsum2 ⊢
      rw [hrhs_eq]; linarith
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        (∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) (x - xBar) +
          (yStar n + vStar n) (y - yBar) - (2 * (m : ℝ) + 3) * γ n) atTop (𝓝 0) := by
      simpa only [add_zero, sub_zero, mul_zero] using
        ((tendsto_apply_zero hlim_x (x - xBar)).add
          (tendsto_apply_zero hlim_y (y - yBar))).sub (hγ_lim.const_mul (2 * (m : ℝ) + 3))
    exact le_of_tendsto' hlim_lhs hseq_le

/-- **Theorem 7 (lines 514–605, fractional form)**: under a uniform denominator-ratio
bound on `fracFeasibleSet C KY h`, Henig proper efficiency for `(P)` equals the
`γ_n`-subdifferential conditions at `xBar`. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_epsSubdifferential
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x)
    (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hg_ratio : ∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j : Fin m, g i x ≤ M * g j x)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (γ : ℕ → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (cStar uStar : ℕ → StrongDual ℝ X) (vStar yStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, 0 ≤ γ n) ∧
        (∀ i n, xStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ i n, wStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ n, cStar n ∈ epsNormalCone (γ n) C xBar) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, yStar n ∈ dualCone KY ∧ yStar n ∈ epsNormalCone (γ n) (-(KY : Set Y)) yBar) ∧
        (∀ n, uStar n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (γ n) xBar) ∧
        Tendsto γ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio hm hg_pos hg_ratio xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_epsSubdifferential hreflX hreflY hm hC_closed hC_conv
      hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar) (hg_pos xBar hxBar)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

/-- Corollary of Theorem 7: when `0 < c ≤ g i x ≤ C_hi` uniformly on
`fracFeasibleSet C KY h`, Henig proper efficiency for `(P)` equals the `γ_n`-subdifferential
conditions at `xBar`. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_epsSubdifferential_of_pos_bounds
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x) {c C_hi : ℝ} (hc : 0 < c)
    (hg_bounds : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, c ≤ g i x ∧ g i x ≤ C_hi)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (γ : ℕ → ℝ) (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (cStar uStar : ℕ → StrongDual ℝ X) (vStar yStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, 0 ≤ γ n) ∧
        (∀ i n, xStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ i n, wStar i n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (γ n) xBar) ∧
        (∀ n, cStar n ∈ epsNormalCone (γ n) C xBar) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, yStar n ∈ dualCone KY ∧ yStar n ∈ epsNormalCone (γ n) (-(KY : Set Y)) yBar) ∧
        (∀ n, uStar n ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (γ n) xBar) ∧
        Tendsto γ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds hm hc hg_bounds xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_epsSubdifferential hreflX hreflY hm hC_closed
      hC_conv hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar)
      (fun i ↦ lt_of_lt_of_le hc (hg_bounds xBar hxBar i).1)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

/-! ### Theorem 8 (lines 610–737): Sequential exact-subdifferential optimality -/

private lemma completeSpace_of_bijective_inclusionInDoubleDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E)) : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let j := NormedSpace.inclusionInDoubleDualLi ℝ (E := E)
  have hj_cauchy : CauchySeq (j ∘ u) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa [j.isometry.dist_eq] using hN m hm n hn⟩
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete hj_cauchy
  obtain ⟨x, hx⟩ := hrefl.2 Φ
  have hjx : j x = Φ := hx
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  rw [show (fun n ↦ dist (u n) x) = (fun n ↦ dist ((j ∘ u) n) Φ) from by
    ext n; rw [Function.comp_apply, ← hjx, j.isometry.dist_eq]]
  exact tendsto_iff_dist_tendsto_zero.mp hΦ

private lemma convex_epigraph_coe_real {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (φ : E → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx₁ hx₂ ⊢
  have h := hφ.2 (mem_univ x₁) (mem_univ x₂) ha hb hab; simp only [smul_eq_mul] at h; nlinarith

private lemma convex_epigraph_erealIndicator' {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | TauCeti.erealIndicator S p.1 ≤ (p.2 : EReal)} := by
  classical
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    at hx₁ hx₂ ⊢
  have hx₁S : x₁ ∈ S := by_contra fun h ↦
    EReal.coe_ne_top r₁ (top_le_iff.mp (TauCeti.erealIndicator_of_notMem h ▸ hx₁))
  have hx₂S : x₂ ∈ S := by_contra fun h ↦
    EReal.coe_ne_top r₂ (top_le_iff.mp (TauCeti.erealIndicator_of_notMem h ▸ hx₂))
  rw [TauCeti.erealIndicator_of_mem hx₁S, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx₁
  rw [TauCeti.erealIndicator_of_mem hx₂S, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx₂
  rw [TauCeti.erealIndicator_of_mem (hS hx₁S hx₂S ha hb hab), ← EReal.coe_zero,
    EReal.coe_le_coe_iff, smul_eq_mul, smul_eq_mul]; nlinarith

private lemma tendsto_of_norm_sub_le_sqrt {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {uBar : E} {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    (hbound : ∀ n, ‖u n - uBar‖ ≤ Real.sqrt (γ n)) : Tendsto u atTop (𝓝 uBar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hγ_lim)
    (fun _ ↦ norm_nonneg _) hbound)

private lemma tendsto_sub_zero_of_norm_sub_le_sqrt {E : Type*} [NormedAddCommGroup E]
    {a b : ℕ → E} {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    (hd : ∀ n, ‖a n - b n‖ ≤ Real.sqrt (γ n)) : Tendsto (fun n ↦ a n - b n) atTop (𝓝 0) :=
  tendsto_of_norm_sub_le_sqrt hγ_lim (fun n ↦ by simpa only [sub_zero] using hd n)

private lemma tendsto_of_abs_sub_le_two_mul {a : ℕ → ℝ} {aBar : ℝ} {γ : ℕ → ℝ}
    (hγ_lim : Tendsto γ atTop (𝓝 0)) (hbound : ∀ n, |a n - aBar| ≤ 2 * γ n) :
    Tendsto a atTop (𝓝 aBar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [mul_zero] using hγ_lim.const_mul 2)
    (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n))

private lemma brondsted_rockafellar_coe_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ}
    (hlsc : LowerSemicontinuous (fun z ↦ ((φ z : ℝ) : EReal))) (hconv : ConvexOn ℝ Set.univ φ)
    {xBar : E} {xBarStar : StrongDual ℝ E} {ε : ℝ} (hε : 0 ≤ ε)
    (hxBar : xBarStar ∈ TauCeti.epsSubdifferential (topDualPairing ℝ E).flip
      (fun z ↦ ((φ z : ℝ) : EReal)) ε xBar) :
    ∃ (x : E) (xStar : StrongDual ℝ E),
      xStar ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ ((φ z : ℝ) : EReal)) x ∧
      ‖x - xBar‖ ≤ Real.sqrt ε ∧ ‖xStar - xBarStar‖ ≤ Real.sqrt ε ∧
      |φ x - xStar (x - xBar) - φ xBar| ≤ 2 * ε := by
  obtain ⟨x, xStar, -, hxStar, hp, hd, hval⟩ := brondsted_rockafellar_two_eps_of_nonneg
    (TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, xBar, EReal.coe_ne_top _⟩)
    hlsc (convex_epigraph_coe_real φ hconv) hε hxBar
  simp only [EReal.toReal_coe] at hval; rw [sub_right_comm] at hval
  exact ⟨x, xStar, hxStar, hp, hd, hval⟩

private lemma brondsted_rockafellar_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {xBar : E} (hxBarS : xBar ∈ S) {xBarStar : StrongDual ℝ E} {ε : ℝ} (hε : 0 ≤ ε)
    (hxBar : xBarStar ∈ epsNormalCone ε S xBar) :
    ∃ (x : E) (xStar : StrongDual ℝ E),
      x ∈ S ∧ xStar ∈ normalCone S x ∧
      ‖x - xBar‖ ≤ Real.sqrt ε ∧ ‖xStar - xBarStar‖ ≤ Real.sqrt ε ∧
      |xStar (x - xBar) - 0| ≤ 2 * ε := by
  rw [epsNormalCone_eq_epsSubdifferential_erealIndicator] at hxBar
  obtain ⟨x, xStar, hx_top, hxStar, hp, hd, hval⟩ := brondsted_rockafellar_two_eps_of_nonneg
    (TauCeti.isProper_iff.mpr ⟨TauCeti.erealIndicator_ne_bot S, xBar, by simp [hxBarS]⟩)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hS_closed)
    (convex_epigraph_erealIndicator' hS_conv) hε hxBar
  have hxS : x ∈ S := by rwa [ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not] at hx_top
  rw [← normalCone_eq_subdifferential_erealIndicator] at hxStar
  rw [TauCeti.erealIndicator_of_mem hxS, TauCeti.erealIndicator_of_mem hxBarS,
    EReal.toReal_zero, sub_self, zero_sub, abs_neg] at hval
  simp only [sub_zero]; exact ⟨x, xStar, hxS, hxStar, hp, hd, hval⟩

private lemma brondsted_rockafellar_coneVec {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {KY : PointedCone ℝ Y} {h : X → WithTop Y}
    (hh_conv : IsConeConvex KY h) (hh_epi : IsConeEpiClosed KY h)
    {xBar : X} {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y))
    {uBarStar : StrongDual ℝ X} {vBarStar : StrongDual ℝ Y}
    (hvBar_cone : -vBarStar ∈ dualCone KY) {ε : ℝ} (hε : 0 ≤ ε)
    (huBar : uBarStar ∈ TauCeti.epsSubdifferential (topDualPairing ℝ X).flip
      (vecScalarize (-vBarStar) h) ε xBar) :
    ∃ (u : X) (uStar : StrongDual ℝ X) (vStar : StrongDual ℝ Y) (hu : Y),
      u ∈ vecDom h ∧ h u = (hu : WithTop Y) ∧ -vStar ∈ dualCone KY ∧
      uStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip (vecScalarize (-vStar) h) u ∧
      ‖u - xBar‖ ≤ Real.sqrt ε ∧ ‖uStar - uBarStar‖ ≤ Real.sqrt ε ∧
      ‖vStar - vBarStar‖ ≤ Real.sqrt ε ∧
      |uStar (u - xBar) + vStar (hu - yBar) - 0| ≤ 2 * ε := by
  have instCompXY : CompleteSpace (ProdL2 X Y) :=
    completeSpace_of_bijective_inclusionInDoubleDual (reflexive_prodL2 hreflX hreflY)
  let S : Set (ProdL2 X Y) := (WithLp.ofLp : ProdL2 X Y → X × Y) ⁻¹' vecEpigraph KY h
  have hS_closed : IsClosed S :=
    ((isConeEpiClosed_iff KY h).mp hh_epi).preimage (WithLp.prod_continuous_ofLp 2 X Y)
  have hS_conv : Convex ℝ S :=
    (convex_vecEpigraph hh_conv).linear_preimage (WithLp.linearEquiv 2 ℝ (X × Y)).toLinearMap
  let pBar : ProdL2 X Y := WithLp.toLp 2 (xBar, yBar)
  have hpBar_S : pBar ∈ S := (mem_vecEpigraph_iff).mpr ⟨yBar, hxBar_h, coneLe_refl KY yBar⟩
  let zBarStar : StrongDual ℝ (ProdL2 X Y) := prodStrongDualEquiv.symm (uBarStar, vBarStar)
  have hzBar_eps : zBarStar ∈ epsNormalCone ε S pBar := by
    refine (mem_epsNormalCone_iff).mpr ⟨hpBar_S, fun p hp ↦ ?_⟩
    obtain ⟨yx, hyx_h, hyx_le⟩ := (mem_vecEpigraph_iff).mp hp
    have h0 := (mem_dualCone_iff).mp hvBar_cone _ ((coneLe_iff KY _ _).mp hyx_le)
    have hu_le := ((TauCeti.mem_epsSubdifferential_iff (B := (topDualPairing ℝ X).flip)).mp
      huBar).2.2 (WithLp.ofLp p).1
    rw [LinearMap.flip_apply, topDualPairing_apply, vecScalarize_apply_coe (-vBarStar) h hxBar_h,
      vecScalarize_apply_coe (-vBarStar) h hyx_h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu_le
    simp only [neg_apply, map_sub] at h0 hu_le
    dsimp [zBarStar]; rw [prodStrongDualEquiv_symm_apply_eval]
    change uBarStar ((WithLp.ofLp p).1 - xBar) + vBarStar ((WithLp.ofLp p).2 - yBar) ≤ ε
    simp only [map_sub]; linarith
  obtain ⟨p, zStar, hpS, hzStar, hp_dist, hz_dist, hz_gap⟩ :=
    brondsted_rockafellar_indicator hS_closed hS_conv hpBar_S hε hzBar_eps
  obtain ⟨hu, hhu, hle_y⟩ := (mem_vecEpigraph_iff).mp hpS
  let u : X := (WithLp.ofLp p).1; let yTilde : Y := (WithLp.ofLp p).2
  let uStar : StrongDual ℝ X := (prodStrongDualEquiv zStar).1
  let vStar : StrongDual ℝ Y := (prodStrongDualEquiv zStar).2
  have hzStar_eval (q : ProdL2 X Y) :
      zStar q = uStar (WithLp.ofLp q).1 + vStar (WithLp.ofLp q).2 := by
    conv_lhs => rw [← prodStrongDualEquiv.symm_apply_apply zStar]
    exact prodStrongDualEquiv_symm_apply_eval (prodStrongDualEquiv zStar) q
  have hv_cone : -vStar ∈ dualCone KY := (mem_dualCone_iff).mpr fun k hk ↦ by
    have hqS : WithLp.toLp 2 (u, yTilde + k) ∈ S := (mem_vecEpigraph_iff).mpr ⟨hu, hhu,
      (coneLe_iff KY _ _).mpr (by
        change yTilde + k - hu ∈ KY
        simpa [yTilde, add_sub_right_comm] using KY.add_mem ((coneLe_iff KY _ _).mp hle_y) hk)⟩
    have hnorm := (mem_normalCone_iff.mp hzStar).2 _ hqS
    rw [hzStar_eval] at hnorm
    change uStar (u - u) + vStar (yTilde + k - yTilde) ≤ 0 at hnorm
    simp only [sub_self, map_zero, zero_add, add_sub_cancel_left] at hnorm
    simp only [neg_apply]; linarith
  have hv_eq : vStar hu = vStar yTilde := by
    have hnorm := (mem_normalCone_iff.mp hzStar).2 (WithLp.toLp 2 (u, hu))
      ((mem_vecEpigraph_iff).mpr ⟨hu, hhu, coneLe_refl KY hu⟩)
    rw [hzStar_eval] at hnorm; change uStar (u - u) + vStar (hu - yTilde) ≤ 0 at hnorm
    simp only [sub_self, map_zero, zero_add, map_sub] at hnorm
    have h0 := (mem_dualCone_iff).mp hv_cone _ ((coneLe_iff KY _ _).mp hle_y)
    simp only [neg_apply, map_sub] at h0; linarith
  have huStar : uStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
      (vecScalarize (-vStar) h) u := by
    refine (TauCeti.mem_subdifferential_iff (B := (topDualPairing ℝ X).flip)).mpr
      ⟨vecScalarize_ne_bot (-vStar) h u,
        vecScalarize_apply_coe (-vStar) h hhu ▸ EReal.coe_ne_top _, fun x ↦ ?_⟩
    cases hx : h x with
    | top => simp [vecScalarize_apply_top (-vStar) h hx]
    | coe yx =>
      have hnorm := (mem_normalCone_iff.mp hzStar).2 (WithLp.toLp 2 (x, yx))
        ((mem_vecEpigraph_iff).mpr ⟨yx, hx, coneLe_refl KY yx⟩)
      rw [hzStar_eval] at hnorm; change uStar (x - u) + vStar (yx - yTilde) ≤ 0 at hnorm
      simp only [map_sub, ← hv_eq] at hnorm
      rw [LinearMap.flip_apply, topDualPairing_apply, vecScalarize_apply_coe (-vStar) h hhu,
        vecScalarize_apply_coe (-vStar) h hx, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [neg_apply, map_sub]; linarith
  have hfst : ‖u - xBar‖ ≤ Real.sqrt ε := (show ‖u - xBar‖ ≤ ‖p - pBar‖ by
    rw [WithLp.prod_norm_eq_of_L2 (p - pBar)]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans hp_dist
  have huStar_dist : ‖uStar - uBarStar‖ ≤ Real.sqrt ε :=
    (show uStar - uBarStar = (prodStrongDualEquiv (zStar - zBarStar)).1 by
      ext x; simp [uStar, zBarStar, prodStrongDualEquiv_apply_fst]) ▸
      (opNorm_prodStrongDualEquiv_fst_le (zStar - zBarStar)).trans hz_dist
  have hvStar_dist : ‖vStar - vBarStar‖ ≤ Real.sqrt ε :=
    (show vStar - vBarStar = (prodStrongDualEquiv (zStar - zBarStar)).2 by
      ext y; simp [vStar, zBarStar, prodStrongDualEquiv_apply_snd]) ▸
      (opNorm_prodStrongDualEquiv_snd_le (zStar - zBarStar)).trans hz_dist
  have hgap' : |uStar (u - xBar) + vStar (hu - yBar) - 0| ≤ 2 * ε := by
    rwa [show uStar (u - xBar) + vStar (hu - yBar) = zStar (p - pBar) by
      rw [hzStar_eval, show vStar (hu - yBar) = vStar (yTilde - yBar) by
        simp only [map_sub, hv_eq]]; rfl]
  exact ⟨u, uStar, vStar, hu, mem_vecDom_iff.mpr (hhu ▸ WithTop.coe_ne_top), hhu, hv_cone,
    huStar, hfst, huStar_dist, hvStar_dist, hgap'⟩

/-- **Theorem 8 (lines 610–737, parametric form)**: on reflexive real Banach spaces `X`, `Y`
(`1 ≤ m`), `xBar ∈ fracFeasibleSet C KY h` (`h xBar = ↑yBar`) is Henig properly efficient for
`(P_{xBar})` iff exact subgradients/normals exist at nearby points with vanishing limits. -/
theorem isHenigProperlyEfficient_paramObj_iff_seq_subdifferential
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    {xBar : X} (hf_nonneg : ∀ i, 0 ≤ f i xBar) (hg_pos : ∀ i, 0 < g i xBar)
    {h : X → WithTop Y} (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h)
    (hxBar : xBar ∈ fracFeasibleSet C KY h) {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (paramObj f g xBar)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xSeq wSeq : Fin m → ℕ → X) (cSeq uSeq : ℕ → X) (ySeq : ℕ → Y)
        (xStar wStar : Fin m → ℕ → StrongDual ℝ X)
        (cStar uStar : ℕ → StrongDual ℝ X) (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, cSeq n ∈ C) ∧ (∀ n, uSeq n ∈ vecDom h) ∧
        (∀ n, ySeq n ∈ -(KY : Set Y)) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ i n, xStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (xSeq i n)) ∧
        (∀ i n, wStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (wSeq i n)) ∧
        (∀ n, cStar n ∈ normalCone C (cSeq n)) ∧
        (∀ n, yStar n ∈ normalCone (-(KY : Set Y)) (ySeq n)) ∧
        (∀ n, uStar n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (uSeq n)) ∧
        (∀ i, Tendsto (xSeq i) atTop (𝓝 xBar)) ∧ (∀ i, Tendsto (wSeq i) atTop (𝓝 xBar)) ∧
        Tendsto cSeq atTop (𝓝 xBar) ∧ Tendsto uSeq atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n ↦ lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) atTop
          (𝓝 (lam i * f i xBar))) ∧
        (∀ i, Tendsto (fun n ↦
          lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) - wStar i n (wSeq i n - xBar)) atTop
          (𝓝 (lam i * (f i xBar / g i xBar) * (-g i xBar)))) ∧
        Tendsto (fun n ↦ cStar n (cSeq n - xBar)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n (ySeq n - yBar)) atTop (𝓝 0) ∧
        (∃ hu : ℕ → Y, (∀ n, h (uSeq n) = (hu n : WithTop Y)) ∧
          Tendsto (fun n ↦ uStar n (uSeq n - xBar) + vStar n (hu n - yBar)) atTop (𝓝 0)) := by
  obtain ⟨hxBarC, yBar', hxBar_h', hyBar'_KY⟩ := mem_fracFeasibleSet_iff.mp hxBar
  rw [hxBar_h] at hxBar_h'; cases hxBar_h'
  constructor
  · intro hopt
    have instCompX : CompleteSpace X := completeSpace_of_bijective_inclusionInDoubleDual hreflX
    have instCompY : CompleteSpace Y := completeSpace_of_bijective_inclusionInDoubleDual hreflY
    obtain ⟨lam, γ, xBarStar, wBarStar, cBarStar, uBarStar, vBarStar, yBarStar,
      hlam_pos, hγ_nonneg, hx_eps, hw_eps, hc_eps, hv_cone, hy_eps, hu_eps,
      hγ_lim, hlim_xBar, hlim_yBar⟩ :=
      (isHenigProperlyEfficient_paramObj_iff_seq_epsSubdifferential hreflX hreflY hm hC_closed
        hC_conv hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc hf_nonneg hg_pos
        hh_prop hh_conv hh_epi hxBar hxBar_h).mp hopt
    have hbr_f := fun i n ↦ brondsted_rockafellar_coe_real
      (lowerSemicontinuous_mul_ereal (hlam_pos i).le (hf_lsc i))
      ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
        have hfi := (hf_conv i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
        simp only [smul_eq_mul] at hfi ⊢; nlinarith [hlam_pos i]⟩ (hγ_nonneg n) (hx_eps i n)
    have hbr_g := fun i n ↦ brondsted_rockafellar_coe_real
      (lowerSemicontinuous_mul_ereal
        (mul_nonneg (hlam_pos i).le (div_nonneg (hf_nonneg i) (hg_pos i).le)) (hg_neg_lsc i))
      ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
        have hgi := (hg_conc i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
        have hcoeff : 0 ≤ lam i * (f i xBar / g i xBar) :=
          mul_nonneg (hlam_pos i).le (div_nonneg (hf_nonneg i) (hg_pos i).le)
        simp only [smul_eq_mul] at hgi ⊢; nlinarith⟩ (hγ_nonneg n) (hw_eps i n)
    have hbr_c := fun n ↦ brondsted_rockafellar_indicator hC_closed hC_conv hxBarC
      (hγ_nonneg n) (hc_eps n)
    have hbr_y := fun n ↦ brondsted_rockafellar_indicator hKY_closed.neg KY.convex.neg
      hyBar'_KY (hγ_nonneg n) (hy_eps n).2
    have hbr_u := fun n ↦ brondsted_rockafellar_coneVec hreflX hreflY hh_conv hh_epi hxBar_h
      (hv_cone n) (hγ_nonneg n) (hu_eps n)
    classical
    choose xSeq xStar hxStar hx_prim hx_dual hx_gap using hbr_f
    choose wSeq wStar hwStar hw_prim hw_dual hw_gap using hbr_g
    choose cSeq cStar hcC hcStar hc_prim hc_dual hc_gap using hbr_c
    choose ySeq yStar hyK hyStar _ hy_dual hy_gap using hbr_y
    choose uSeq uStar vStar hu hu_dom hhu hvStar_cone huStar hu_prim hu_dual hv_dual hu_gap
      using hbr_u
    refine ⟨lam, xSeq, wSeq, cSeq, uSeq, ySeq, xStar, wStar, cStar, uStar, yStar, vStar,
      hlam_pos, hcC, hu_dom, hyK, hvStar_cone, hxStar, hwStar, hcStar, hyStar, huStar,
      fun i ↦ tendsto_of_norm_sub_le_sqrt hγ_lim (hx_prim i),
      fun i ↦ tendsto_of_norm_sub_le_sqrt hγ_lim (hw_prim i),
      tendsto_of_norm_sub_le_sqrt hγ_lim hc_prim, tendsto_of_norm_sub_le_sqrt hγ_lim hu_prim,
      ?_, ?_,
      fun i ↦ tendsto_of_abs_sub_le_two_mul hγ_lim (hx_gap i),
      fun i ↦ tendsto_of_abs_sub_le_two_mul hγ_lim (hw_gap i),
      tendsto_of_abs_sub_le_two_mul hγ_lim hc_gap, tendsto_of_abs_sub_le_two_mul hγ_lim hy_gap,
      hu, hhu, tendsto_of_abs_sub_le_two_mul hγ_lim hu_gap⟩
    · have h0 := ((((tendsto_fin_sum fun i ↦ tendsto_sub_zero_of_norm_sub_le_sqrt hγ_lim
          (hx_dual i)).add (tendsto_fin_sum fun i ↦ tendsto_sub_zero_of_norm_sub_le_sqrt
          hγ_lim (hw_dual i))).add (tendsto_sub_zero_of_norm_sub_le_sqrt hγ_lim hc_dual)).add
          (tendsto_sub_zero_of_norm_sub_le_sqrt hγ_lim hu_dual)).add hlim_xBar
      simp only [Finset.sum_const_zero, add_zero] at h0
      refine h0.congr fun n ↦ ?_; simp only [Finset.sum_sub_distrib]; abel
    · have h0 := ((tendsto_sub_zero_of_norm_sub_le_sqrt hγ_lim hy_dual).add
          (tendsto_sub_zero_of_norm_sub_le_sqrt hγ_lim hv_dual)).add hlim_yBar
      simp only [add_zero] at h0; refine h0.congr fun n ↦ by abel
  · rintro ⟨lam, xSeq, wSeq, cSeq, uSeq, ySeq, xStar, wStar, cStar, uStar, yStar, vStar,
      hlam_pos, _, _, _, _, hxStar, hwStar, hcStar, hyStar, huStar,
      _, _, _, _, hlim_x, hlim_y, hlim_f, hlim_g, hlim_c, hlim_y_gap, hu, hhu, hlim_u⟩
    refine isHenigProperlyEfficient_paramObj_of_weighted_min hm hC_conv hf_conv hg_conc
      hf_nonneg hg_pos hh_conv hxBar hxBar_h hlam_pos fun x hxS ↦ ?_
    obtain ⟨hxC, y, hxy, hy_KY⟩ := mem_fracFeasibleSet_iff.mp hxS
    have hy_negKY : y ∈ -(KY : Set Y) := hy_KY
    have hseq_le : ∀ n : ℕ,
        ∑ i : Fin m, (lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) +
          ∑ i : Fin m,
            (lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) - wStar i n (wSeq i n - xBar)) -
          cStar n (cSeq n - xBar) - yStar n (ySeq n - yBar) -
          (uStar n (uSeq n - xBar) + vStar n (hu n - yBar)) +
          (∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) (x - xBar) +
          (yStar n + vStar n) (y - yBar) ≤
        ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) := by
      intro n
      have h1 : ∀ i : Fin m, (lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) +
          xStar i n (x - xBar) ≤ lam i * f i x := fun i ↦ by
        have hi := TauCeti.add_le_of_mem_subdifferential (B := (topDualPairing ℝ X).flip)
          (hxStar i n) x
        rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
          show x - xSeq i n = (x - xBar) - (xSeq i n - xBar) by abel, map_sub] at hi; linarith
      have h2 : ∀ i : Fin m, (lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) -
          wStar i n (wSeq i n - xBar)) + wStar i n (x - xBar) ≤
          lam i * (f i xBar / g i xBar) * (-g i x) := fun i ↦ by
        have hi := TauCeti.add_le_of_mem_subdifferential (B := (topDualPairing ℝ X).flip)
          (hwStar i n) x
        rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
          show x - wSeq i n = (x - xBar) - (wSeq i n - xBar) by abel, map_sub] at hi; linarith
      have h3 : cStar n (x - xBar) ≤ cStar n (cSeq n - xBar) := by
        have hc := (mem_normalCone_iff.mp (hcStar n)).2 x hxC
        rw [show x - cSeq n = (x - xBar) - (cSeq n - xBar) by abel, map_sub] at hc; linarith
      have h4 : yStar n (y - yBar) ≤ yStar n (ySeq n - yBar) := by
        have hy := (mem_normalCone_iff.mp (hyStar n)).2 y hy_negKY
        rw [show y - ySeq n = (y - yBar) - (ySeq n - yBar) by abel, map_sub] at hy; linarith
      have h5 : uStar n (x - xBar) + vStar n (y - yBar) ≤
          uStar n (uSeq n - xBar) + vStar n (hu n - yBar) := by
        have hu_ineq := TauCeti.add_le_of_mem_subdifferential (B := (topDualPairing ℝ X).flip)
          (huStar n) x
        rw [LinearMap.flip_apply, topDualPairing_apply, vecScalarize_apply_coe (-vStar n) h (hhu n),
          vecScalarize_apply_coe (-vStar n) h hxy, ← EReal.coe_add, EReal.coe_le_coe_iff,
          show x - uSeq n = (x - xBar) - (uSeq n - xBar) by abel, map_sub] at hu_ineq
        simp only [neg_apply] at hu_ineq
        have hv_sub : vStar n (hu n) - vStar n y = vStar n (hu n - yBar) - vStar n (y - yBar) := by
          rw [← map_sub, show hu n - y = (hu n - yBar) - (y - yBar) by abel, map_sub]
        linarith
      have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
      have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
      have hrhs_eq : ∑ i : Fin m, lam i * (f i x - (f i xBar / g i xBar) * g i x) =
          ∑ i : Fin m, lam i * f i x + ∑ i : Fin m, lam i * (f i xBar / g i xBar) * (-g i x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Finset.sum_add_distrib, add_apply, sum_apply] at hsum1 hsum2 ⊢
      rw [hrhs_eq]; linarith
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        ∑ i : Fin m, (lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) +
          ∑ i : Fin m,
            (lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) - wStar i n (wSeq i n - xBar)) -
          cStar n (cSeq n - xBar) - yStar n (ySeq n - yBar) -
          (uStar n (uSeq n - xBar) + vStar n (hu n - yBar)) +
          (∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) (x - xBar) +
          (yStar n + vStar n) (y - yBar)) atTop (𝓝 0) := by
      have htot := ((((((tendsto_fin_sum hlim_f).add (tendsto_fin_sum hlim_g)).sub hlim_c).sub
        hlim_y_gap).sub hlim_u).add (tendsto_apply_zero hlim_x (x - xBar))).add
        (tendsto_apply_zero hlim_y (y - yBar))
      have hlim_zero : ∑ i : Fin m, lam i * f i xBar +
          ∑ i : Fin m, lam i * (f i xBar / g i xBar) * (-g i xBar) - 0 - 0 - 0 + 0 + 0 = 0 := by
        rw [← Finset.sum_add_distrib]
        have hsum0 : ∑ i : Fin m,
            (lam i * f i xBar + lam i * (f i xBar / g i xBar) * (-g i xBar)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by field_simp [(hg_pos i).ne']; ring
        linarith
      rwa [hlim_zero] at htot
    exact le_of_tendsto' hlim_lhs hseq_le

/-- **Theorem 8 (lines 610–737, fractional form)**: under a uniform denominator-ratio bound on
`fracFeasibleSet C KY h`, Henig proper efficiency for `(P)` equals the exact-subdifferential
conditions at nearby points. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_subdifferential
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x)
    (hg_pos : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 < g i x)
    (hg_ratio : ∃ M > 0, ∀ x ∈ fracFeasibleSet C KY h, ∀ i j : Fin m, g i x ≤ M * g j x)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xSeq wSeq : Fin m → ℕ → X) (cSeq uSeq : ℕ → X) (ySeq : ℕ → Y)
        (xStar wStar : Fin m → ℕ → StrongDual ℝ X) (cStar uStar : ℕ → StrongDual ℝ X)
        (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, cSeq n ∈ C) ∧ (∀ n, uSeq n ∈ vecDom h) ∧
        (∀ n, ySeq n ∈ -(KY : Set Y)) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ i n, xStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (xSeq i n)) ∧
        (∀ i n, wStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (wSeq i n)) ∧
        (∀ n, cStar n ∈ normalCone C (cSeq n)) ∧
        (∀ n, yStar n ∈ normalCone (-(KY : Set Y)) (ySeq n)) ∧
        (∀ n, uStar n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (uSeq n)) ∧
        (∀ i, Tendsto (xSeq i) atTop (𝓝 xBar)) ∧ (∀ i, Tendsto (wSeq i) atTop (𝓝 xBar)) ∧
        Tendsto cSeq atTop (𝓝 xBar) ∧ Tendsto uSeq atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n ↦ lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) atTop
          (𝓝 (lam i * f i xBar))) ∧
        (∀ i, Tendsto (fun n ↦ lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) -
          wStar i n (wSeq i n - xBar)) atTop (𝓝 (lam i * (f i xBar / g i xBar) * (-g i xBar)))) ∧
        Tendsto (fun n ↦ cStar n (cSeq n - xBar)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n (ySeq n - yBar)) atTop (𝓝 0) ∧
        (∃ hu : ℕ → Y, (∀ n, h (uSeq n) = (hu n : WithTop Y)) ∧
          Tendsto (fun n ↦ uStar n (uSeq n - xBar) + vStar n (hu n - yBar)) atTop (𝓝 0)) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio hm hg_pos hg_ratio xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_subdifferential hreflX hreflY hm hC_closed hC_conv
      hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar) (hg_pos xBar hxBar)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

/-- Corollary of Theorem 8: when `0 < c ≤ g i x ≤ C_hi` uniformly on `fracFeasibleSet C KY h`,
Henig proper efficiency for `(P)` equals the exact-subdifferential conditions at nearby points. -/
theorem isHenigProperlyEfficient_fracObj_iff_seq_subdifferential_of_pos_bounds
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m : ℕ} (hm : 1 ≤ m) {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {KY : PointedCone ℝ Y} (hKY_closed : IsClosed (KY : Set Y)) {f g : Fin m → X → ℝ}
    {h : X → WithTop Y} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_neg_lsc : ∀ i, LowerSemicontinuous (fun x ↦ -g i x))
    (hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x) {c C_hi : ℝ} (hc : 0 < c)
    (hg_bounds : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, c ≤ g i x ∧ g i x ≤ C_hi)
    (hh_prop : IsVecProper h) (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h) {xBar : X} (hxBar : xBar ∈ fracFeasibleSet C KY h)
    {yBar : Y} (hxBar_h : h xBar = (yBar : WithTop Y)) :
    IsHenigProperlyEfficient (orthantPointedCone m) (fracObj f g)
        (fracFeasibleSet C KY h) xBar ↔
      ∃ (lam : Fin m → ℝ) (xSeq wSeq : Fin m → ℕ → X) (cSeq uSeq : ℕ → X) (ySeq : ℕ → Y)
        (xStar wStar : Fin m → ℕ → StrongDual ℝ X) (cStar uStar : ℕ → StrongDual ℝ X)
        (yStar vStar : ℕ → StrongDual ℝ Y),
        (∀ i, 0 < lam i) ∧ (∀ n, cSeq n ∈ C) ∧ (∀ n, uSeq n ∈ vecDom h) ∧
        (∀ n, ySeq n ∈ -(KY : Set Y)) ∧ (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ i n, xStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * f i x : ℝ) : EReal)) (xSeq i n)) ∧
        (∀ i n, wStar i n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (fun x ↦ ((lam i * (f i xBar / g i xBar) * (-g i x) : ℝ) : EReal)) (wSeq i n)) ∧
        (∀ n, cStar n ∈ normalCone C (cSeq n)) ∧
        (∀ n, yStar n ∈ normalCone (-(KY : Set Y)) (ySeq n)) ∧
        (∀ n, uStar n ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
          (vecScalarize (-vStar n) h) (uSeq n)) ∧
        (∀ i, Tendsto (xSeq i) atTop (𝓝 xBar)) ∧ (∀ i, Tendsto (wSeq i) atTop (𝓝 xBar)) ∧
        Tendsto cSeq atTop (𝓝 xBar) ∧ Tendsto uSeq atTop (𝓝 xBar) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + ∑ i, wStar i n + cStar n + uStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n ↦ lam i * f i (xSeq i n) - xStar i n (xSeq i n - xBar)) atTop
          (𝓝 (lam i * f i xBar))) ∧
        (∀ i, Tendsto (fun n ↦ lam i * (f i xBar / g i xBar) * (-g i (wSeq i n)) -
          wStar i n (wSeq i n - xBar)) atTop (𝓝 (lam i * (f i xBar / g i xBar) * (-g i xBar)))) ∧
        Tendsto (fun n ↦ cStar n (cSeq n - xBar)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ yStar n (ySeq n - yBar)) atTop (𝓝 0) ∧
        (∃ hu : ℕ → Y, (∀ n, h (uSeq n) = (hu n : WithTop Y)) ∧
          Tendsto (fun n ↦ uStar n (uSeq n - xBar) + vStar n (hu n - yBar)) atTop (𝓝 0)) :=
  (isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds hm hc hg_bounds xBar).trans
    (isHenigProperlyEfficient_paramObj_iff_seq_subdifferential hreflX hreflY hm hC_closed hC_conv
      hKY_closed hf_conv hg_conc hf_lsc hg_neg_lsc (hf_nonneg xBar hxBar)
      (fun i ↦ lt_of_lt_of_le hc (hg_bounds xBar hxBar i).1)
      hh_prop hh_conv hh_epi hxBar hxBar_h)

end
end

end Papers.arxiv_2302_10297
