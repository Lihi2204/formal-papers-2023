module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderGluing
public import Papers.arxiv_2311_11624.ApproachingCylinderIso
public import Papers.arxiv_2311_11624.ApproachingCylinderProps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Approaching Map Extensions on the Approaching Cylinder (§6 Proposition 6.8)

This module formalizes Proposition 6.8 of Vladislav Zemlyanoy, *Fine shape
of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex:1863-1893`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

Given `w : AdditiveNegligibleWitness X` on `X ⊆ M`, an approaching map
`φ : C(↥(Xᶜ), ↥(Yᶜ))`, approaching maps `ψ : C(↥(Xᶜ), ↥(Zᶜ))` and `χ : C(↥(Yᶜ), ↥(Zᶜ))`, and an
approaching homotopy `Ψ : ApproachingHomotopy (χ.comp φ) ψ` (so `Ψ₀ = χ ∘ φ` and `Ψ₁ = ψ`), we
construct `acExtendMap : C(↥((fineShapeSub φ w)ᶜ), ↥(Zᶜ))` and prove:

1. **Restriction formulas**: `acExtendMap` restricts to `ψ` on `M \ X` (`acExtendMap_inclDomAC`)
   and to `χ` on `N \ Y` (`acExtendMap_inclCodAC`), with explicit formulas on upper and lower
   cylinder points (`acExtendMap_mkUpperAC`, `acExtendMap_mkLowerAC`).
2. **Approaching property**: `isApproachingMap_acExtendMap` proves that `acExtendMap` is
   `FC(φ, w)`-`Z`-approaching.
3. **Extension-set preservation**: `acExtendMap` extends on `inclDomAC '' X(ψ)` and
   `inclCodAC '' Y(χ)` by the exact same maps extending `ψ` and `χ`
   (`subset_extensionSet_acExtendMap_dom`, `subset_extensionSet_acExtendMap_cod`,
   `extensionMap_acExtendMap_inclDomAC`, `extensionMap_acExtendMap_inclCodAC`,
   `extendsOnSubspace_acExtendMap_dom`, `extendsOnSubspace_acExtendMap_cod`).
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Function Set Topology TopologicalSpace unitInterval

universe u v w

section Prop68

variable {M : Type u} {N : Type v} {L : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  [MetrizableSpace M] [MetrizableSpace N]
  {X : Set M} {Y : Set N} {Z : Set L}
  (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
  (ψ : C(↥(Xᶜ), ↥(Zᶜ))) (χ : C(↥(Yᶜ), ↥(Zᶜ)))
  (Ψ : ApproachingHomotopy (χ.comp φ) ψ)

private lemma tendsto_ite_nhds_ext {α : Type*} [TopologicalSpace α] {P : ℕ → Prop} [DecidablePred P]
    {f g : ℕ → α} {a : α} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun k ↦ if P k then f k else g k) atTop (𝓝 a) :=
  tendsto_nhds.mpr fun s hs hm ↦ ((hf.eventually (hs.mem_nhds hm)).and
    (hg.eventually (hs.mem_nhds hm))).mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; split_ifs <;> assumption

private def acExtendUpperFun (c : MetrizableCylinder (graphMap φ)) : ↥(Zᶜ) :=
  match c.toJoin with
  | MetrizableJoin.left m => ψ m
  | MetrizableJoin.mid m s _ =>
    Ψ.toProd (m, ⟨min 1 (s.1 + 1),
      le_min zero_le_one (by linarith [(mem_Ioo.mp s.2).1]), min_le_left _ _⟩)
  | MetrizableJoin.right p => χ p.2

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma acExtendUpperFun_mkBase (p : ↥(Xᶜ) × ↥(Yᶜ)) :
    acExtendUpperFun φ ψ χ Ψ (MetrizableCylinder.mkBase (f := graphMap φ) p) = χ p.2 := by
  dsimp only [acExtendUpperFun]; rw [MetrizableCylinder.toJoin_mkBase]

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma acExtendUpperFun_mkTop (m : ↥(Xᶜ)) :
    acExtendUpperFun φ ψ χ Ψ (MetrizableCylinder.mkTop (f := graphMap φ) m) = ψ m := by
  dsimp only [acExtendUpperFun]; rw [MetrizableCylinder.toJoin_mkTop]

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma acExtendUpperFun_mkCyl (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    acExtendUpperFun φ ψ χ Ψ (MetrizableCylinder.mkCyl (f := graphMap φ) m s) =
      Ψ.toProd (m, ⟨min 1 (2 * s.1),
        le_min zero_le_one (by linarith [(mem_Ioc.mp s.2).1]), min_le_left _ _⟩) := by
  by_cases hs : s.1 = 1
  · rw [MetrizableCylinder.mkCyl_of_eq_one m hs, acExtendUpperFun_mkTop]
    have h1 : (⟨min 1 (2 * s.1), le_min zero_le_one (by linarith [(mem_Ioc.mp s.2).1]),
        min_le_left _ _⟩ : unitInterval) = 1 :=
      Subtype.ext (by change min 1 (2 * s.1) = 1; rw [hs]; norm_num)
    rw [h1, Ψ.toProd_one]
  · have hlt : s.1 < 1 := lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs
    dsimp only [acExtendUpperFun]
    rw [MetrizableCylinder.toJoin_mkCyl_of_lt hlt]; dsimp only
    congr 1; exact Prod.ext rfl (Subtype.ext (by dsimp; ring_nf))

private lemma continuous_acExtendUpperFun : Continuous (acExtendUpperFun φ ψ χ Ψ) := by
  classical
  refine SeqContinuous.continuous fun u c huc ↦ ?_
  induction c using MetrizableCylinder.ind with
  | cyl m s =>
    have hht : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.1) := by
      have h := (continuous_subtype_val.comp
        MetrizableCylinder.continuous_height).continuousAt.tendsto.comp huc
      dsimp only [Function.comp_apply] at h; rwa [MetrizableCylinder.height_mkCyl] at h
    have hpos : ∀ᶠ k in atTop, 0 < ((u k).height : ℝ) :=
      hht.eventually (Ioi_mem_nhds (mem_Ioc.mp s.2).1)
    have hproj1 : Tendsto (fun k ↦ (MetrizableCylinder.proj (graphMap φ) (u k)).1) atTop (𝓝 m) := by
      have h := (continuous_fst.comp
        (MetrizableCylinder.proj (graphMap φ)).continuous).continuousAt.tendsto.comp huc
      dsimp only [Function.comp_def] at h
      rwa [MetrizableCylinder.proj_mkCyl, graphMap_apply] at h
    let tSeq : ℕ → unitInterval := fun k ↦
      ⟨min 1 (2 * ((u k).height : ℝ)),
        le_min zero_le_one (by linarith [(u k).height.2.1]), min_le_left _ _⟩
    have htLim : Tendsto tSeq atTop
        (𝓝 ⟨min 1 (2 * s.1), le_min zero_le_one (by linarith [(mem_Ioc.mp s.2).1]),
          min_le_left _ _⟩) :=
      tendsto_subtype_rng.mpr (tendsto_const_nhds.min (tendsto_const_nhds.mul hht))
    have hΨ := Ψ.toProd.continuous.continuousAt.tendsto.comp (hproj1.prodMk_nhds htLim)
    rw [acExtendUpperFun_mkCyl]
    refine hΨ.congr' (hpos.mono fun k hk ↦ ?_)
    obtain ⟨mk, sk, huk⟩ := MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase
      ((MetrizableCylinder.height_eq_zero_iff (u k)).not.mp (ne_of_gt hk))
    dsimp only [Function.comp_apply, tSeq]
    rw [huk, acExtendUpperFun_mkCyl, MetrizableCylinder.proj_mkCyl, graphMap_apply]
    refine congrArg Ψ.toProd (Prod.ext rfl (Subtype.ext ?_))
    change min 1 (2 * ((MetrizableCylinder.mkCyl (f := graphMap φ) mk sk).height : ℝ)) =
      min 1 (2 * sk.1)
    rw [MetrizableCylinder.height_mkCyl]
  | base p =>
    rw [acExtendUpperFun_mkBase]
    have hseq := MetrizableCylinder.tendsto_mkBase_iff_seq.mp huc
    have hproj1 := continuous_fst.continuousAt.tendsto.comp hseq.2
    have hproj2 := continuous_snd.continuousAt.tendsto.comp hseq.2
    by_cases hp : φ p.1 = p.2
    · let tSeq : ℕ → unitInterval := fun k ↦
        ⟨min 1 (2 * ((u k).height : ℝ)),
          le_min zero_le_one (by linarith [(u k).height.2.1]), min_le_left _ _⟩
      have htLim : Tendsto tSeq atTop (𝓝 0) := by
        rw [tendsto_subtype_rng]
        have h := tendsto_const_nhds (x := (1 : ℝ)).min
          (tendsto_const_nhds (x := (2 : ℝ)).mul hseq.1)
        simpa using h
      have hΨ : Tendsto (fun k ↦ Ψ.toProd ((MetrizableCylinder.proj (graphMap φ) (u k)).1, tSeq k))
          atTop (𝓝 (χ p.2)) := by
        have h := Ψ.toProd.continuous.continuousAt.tendsto.comp (hproj1.prodMk_nhds htLim)
        rwa [Ψ.toProd_zero, ContinuousMap.comp_apply, hp] at h
      have hχLim : Tendsto (fun k ↦ χ (MetrizableCylinder.proj (graphMap φ) (u k)).2) atTop
          (𝓝 (χ p.2)) := χ.continuous.continuousAt.tendsto.comp hproj2
      refine (tendsto_ite_nhds_ext (P := fun k ↦ 0 < ((u k).height : ℝ)) hΨ hχLim).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hk : 0 < ((u k).height : ℝ)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
        obtain ⟨mk, sk, huk⟩ := MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase
          ((MetrizableCylinder.height_eq_zero_iff (u k)).not.mp (ne_of_gt hk))
        rw [huk, acExtendUpperFun_mkCyl, MetrizableCylinder.proj_mkCyl, graphMap_apply]
        refine congrArg Ψ.toProd (Prod.ext rfl (Subtype.ext ?_))
        change min 1 (2 * ((u k).height : ℝ)) = min 1 (2 * sk.1)
        rw [huk, MetrizableCylinder.height_mkCyl]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        have h0 : (u k).height = 0 := Subtype.ext (le_antisymm (not_lt.mp hk) (u k).height.2.1)
        obtain ⟨pk, hpk⟩ := (MetrizableCylinder.height_eq_zero_iff (u k)).mp h0
        rw [← hpk, acExtendUpperFun_mkBase, MetrizableCylinder.proj_mkBase]
    · obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation hp
      have hφU : ∀ᶠ k in atTop, φ (MetrizableCylinder.proj (graphMap φ) (u k)).1 ∈ U :=
        (φ.continuous.continuousAt.tendsto.comp hproj1).eventually (hU.mem_nhds hpU)
      have hp2V : ∀ᶠ k in atTop, (MetrizableCylinder.proj (graphMap φ) (u k)).2 ∈ V :=
        hproj2.eventually (hV.mem_nhds hpV)
      have hχLim : Tendsto (fun k ↦ χ (MetrizableCylinder.proj (graphMap φ) (u k)).2) atTop
          (𝓝 (χ p.2)) := χ.continuous.continuousAt.tendsto.comp hproj2
      refine hχLim.congr' ((hφU.and hp2V).mono fun k ⟨hkU, hkV⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hbase : u k ∈ Set.range (MetrizableCylinder.mkBase (f := graphMap φ)) := by
        by_contra hnot
        obtain ⟨mk, sk, huk⟩ := MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase hnot
        rw [huk, MetrizableCylinder.proj_mkCyl, graphMap_apply] at hkU hkV
        exact Set.disjoint_left.mp hUV hkU hkV
      obtain ⟨pk, hpk⟩ := hbase
      rw [← hpk, acExtendUpperFun_mkBase, MetrizableCylinder.proj_mkBase]

private def acExtendUpper : C(MetrizableCylinder (graphMap φ), ↥(Zᶜ)) :=
  ⟨acExtendUpperFun φ ψ χ Ψ, continuous_acExtendUpperFun φ ψ χ Ψ⟩

private def acExtendLower : C(MetrizableCylinder (sndComplMap (X := X) (Y := Y)), ↥(Zᶜ)) :=
  χ.comp (MetrizableCylinder.proj sndComplMap)

/-- **Proposition 6.8 (`AC_extend`)** (`fSh_frac.tex:1863-1893`): continuous map
`ω : AC(φ, w) \ FC(φ, w) → L \ Z` extending `ψ` on `M \ X`, `χ` on `N \ Y`, and interpolating
along `Ψ` on the upper half cylinder. -/
noncomputable def acExtendMap : C(↥((fineShapeSub φ w)ᶜ), ↥(Zᶜ)) :=
  (ClosedGluing.lift (acExtendUpper φ ψ χ Ψ) (acExtendLower χ) fun p ↦ by
    change acExtendUpperFun φ ψ χ Ψ (MetrizableCylinder.mkBase p) =
      χ (MetrizableCylinder.proj sndComplMap (MetrizableCylinder.mkTop p))
    rw [acExtendUpperFun_mkBase, MetrizableCylinder.proj_mkTop, sndComplMap_apply]).comp
    (complHomeomorphGluingProd φ w : C(↥((fineShapeSub φ w)ᶜ),
      ClosedGluing (MetrizableCylinder.mkBase (f := graphMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap))))

/-- Value of `acExtendMap` on `inclDomAC φ w m` (`m ∈ Xᶜ`) equals `ψ m`. -/
@[simp] theorem acExtendMap_inclDomAC (m : ↥(Xᶜ)) :
    acExtendMap φ w ψ χ Ψ ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩ =
      ψ m := by
  have heq : (⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩ :
      ↥((fineShapeSub φ w)ᶜ)) =
      (complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inl (MetrizableCylinder.mkTop (f := graphMap φ) m)) :=
    Subtype.ext (complHomeomorphGluingProd_symm_inl_mkTop φ w m).symm
  dsimp only [acExtendMap, ContinuousMap.comp_apply]
  rw [heq]
  change ClosedGluing.lift _ _ _ ((complHomeomorphGluingProd φ w)
    ((complHomeomorphGluingProd φ w).symm _)) = _
  rw [(complHomeomorphGluingProd φ w).apply_symm_apply, ClosedGluing.lift_inl]
  exact acExtendUpperFun_mkTop φ ψ χ Ψ m

/-- Value of `acExtendMap` on `inclCodAC φ w n` (`n ∈ Yᶜ`) equals `χ n`. -/
@[simp] theorem acExtendMap_inclCodAC (n : ↥(Yᶜ)) :
    acExtendMap φ w ψ χ Ψ ⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ =
      χ n := by
  have heq : (⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ :
      ↥((fineShapeSub φ w)ᶜ)) =
      (complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inr (MetrizableCylinder.mkBase (f := sndComplMap) n)) :=
    Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w n).symm
  dsimp only [acExtendMap, ContinuousMap.comp_apply]
  rw [heq]
  change ClosedGluing.lift _ _ _ ((complHomeomorphGluingProd φ w)
    ((complHomeomorphGluingProd φ w).symm _)) = _
  rw [(complHomeomorphGluingProd φ w).apply_symm_apply, ClosedGluing.lift_inr]
  change χ (MetrizableCylinder.proj sndComplMap (MetrizableCylinder.mkBase n)) = χ n
  rw [MetrizableCylinder.proj_mkBase]

/-- Value of `acExtendMap` on upper cylinder points `mkUpperAC φ w m s` (`m ∈ Xᶜ`, `s ∈ (0, 1]`). -/
@[simp] theorem acExtendMap_mkUpperAC (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    acExtendMap φ w ψ χ Ψ ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ =
      Ψ.toProd (m, ⟨min 1 (2 * s.1),
        le_min zero_le_one (by linarith [(mem_Ioc.mp s.2).1]), min_le_left _ _⟩) := by
  have heq : (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ :
      ↥((fineShapeSub φ w)ᶜ)) =
      (complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s)) :=
    Subtype.ext (complHomeomorphGluingProd_symm_inl_mkCyl φ w m s).symm
  dsimp only [acExtendMap, ContinuousMap.comp_apply]
  rw [heq]
  change ClosedGluing.lift _ _ _ ((complHomeomorphGluingProd φ w)
    ((complHomeomorphGluingProd φ w).symm _)) = _
  rw [(complHomeomorphGluingProd φ w).apply_symm_apply, ClosedGluing.lift_inl]
  exact acExtendUpperFun_mkCyl φ ψ χ Ψ m s

/-- On upper points with `1 / 2 ≤ s`, `acExtendMap` equals `ψ m`. -/
theorem acExtendMap_mkUpperAC_of_ge_half (m : ↥(Xᶜ)) {s : Set.Ioc (0 : ℝ) 1}
    (hs : (1 : ℝ) / 2 ≤ s.1) :
    acExtendMap φ w ψ χ Ψ ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ = ψ m := by
  rw [acExtendMap_mkUpperAC]
  have h1 : (⟨min 1 (2 * s.1), le_min zero_le_one (by linarith [(mem_Ioc.mp s.2).1]),
      min_le_left _ _⟩ : unitInterval) = 1 :=
    Subtype.ext (min_eq_left (by linarith))
  rw [h1, Ψ.toProd_one]

/-- On upper points with `s ≤ 1 / 2`, `acExtendMap` equals `Ψ.toProd (m, 2 * s)`. -/
theorem acExtendMap_mkUpperAC_of_le_half (m : ↥(Xᶜ)) {s : Set.Ioc (0 : ℝ) 1}
    (hs : s.1 ≤ (1 : ℝ) / 2) :
    acExtendMap φ w ψ χ Ψ ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ =
      Ψ.toProd (m, ⟨2 * s.1, by linarith [(mem_Ioc.mp s.2).1], by linarith⟩) := by
  rw [acExtendMap_mkUpperAC]
  congr 1; exact Prod.ext rfl (Subtype.ext (min_eq_right (by linarith)))

/-- Value of `acExtendMap` on lower cylinder points `mkLowerAC φ w m s n` (`m ∈ Xᶜ`, `n ∈ Yᶜ`)
equals `χ n`. -/
@[simp] theorem acExtendMap_mkLowerAC (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)) :
    acExtendMap φ w ψ χ Ψ
      ⟨mkLowerAC φ w m.1 s n (Or.inl ⟨m.2, n.2⟩), mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ =
      χ n := by
  let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1],
    by linarith [(mem_Ioc.mp s.2).2]⟩
  have hs' : (⟨s'.1 - 1, by linarith [(mem_Ioc.mp s'.2).1],
      by linarith [(mem_Ioc.mp s'.2).2]⟩ : Set.Ioc (-1 : ℝ) 0) = s :=
    Subtype.ext (by dsimp [s']; ring)
  have heq : (⟨mkLowerAC φ w m.1 s n (Or.inl ⟨m.2, n.2⟩),
      mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ : ↥((fineShapeSub φ w)ᶜ)) =
      (complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inr (MetrizableCylinder.mkCyl (f := sndComplMap) (m, n) s')) := by
    apply Subtype.ext
    rw [complHomeomorphGluingProd_symm_inr_mkCyl φ w (m, n) s', hs']
  dsimp only [acExtendMap, ContinuousMap.comp_apply]
  rw [heq]
  change ClosedGluing.lift _ _ _ ((complHomeomorphGluingProd φ w)
    ((complHomeomorphGluingProd φ w).symm _)) = _
  rw [(complHomeomorphGluingProd φ w).apply_symm_apply, ClosedGluing.lift_inr]
  change χ (MetrizableCylinder.proj sndComplMap (MetrizableCylinder.mkCyl (m, n) s')) = χ n
  rw [MetrizableCylinder.proj_mkCyl, sndComplMap_apply]

private lemma acExtendMap_of_half_le_coord (z : ↥((fineShapeSub φ w)ᶜ))
    (hz : (1 : ℝ) / 2 ≤ z.1.toJoin.coord) (m₀ : M) :
    ∃ m : ↥(Xᶜ), m.1 = z.1.toJoin.leftProj m₀ ∧ acExtendMap φ w ψ χ Ψ z = ψ m := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, hm, h⟩ | ⟨n, _, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · refine ⟨⟨m, hm⟩, by rw [h, MetrizableJoin.leftProj_left], ?_⟩
    have hz_eq : z = ⟨inclDomAC φ w m, mem_compl_fineShapeSub_of_inclDomAC φ w hm⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_inclDomAC φ w m).symm))
    rw [hz_eq]; exact acExtendMap_inclDomAC φ w ψ χ Ψ ⟨m, hm⟩
  · rw [h, MetrizableJoin.coord_right] at hz; linarith
  · rw [h, MetrizableJoin.coord_mid] at hz
    let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    have hs'_lt : s'.1 < 1 := (mem_Ioo.mp s.2).2
    have hs'_ge : (1 : ℝ) / 2 ≤ s'.1 := by simpa [s'] using hz
    have hz_eq : z = ⟨mkUpperAC φ w m.1 s', mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkUpperAC_of_lt φ w m.1 hs'_lt).symm))
    refine ⟨m, by rw [h, MetrizableJoin.leftProj_mid], ?_⟩
    rw [hz_eq]; exact acExtendMap_mkUpperAC_of_ge_half φ w ψ χ Ψ m hs'_ge
  · rw [h, MetrizableJoin.coord_mid, coe_iocNegToIoo] at hz
    linarith [(mem_Ioc.mp s.2).2]

private lemma acExtendMap_of_pos_coord (z : ↥((fineShapeSub φ w)ᶜ))
    (hz : 0 < z.1.toJoin.coord) (m₀ : M) :
    ∃ (m : ↥(Xᶜ)) (t : unitInterval),
      m.1 = z.1.toJoin.leftProj m₀ ∧ acExtendMap φ w ψ χ Ψ z = Ψ.toProd (m, t) := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, hm, h⟩ | ⟨n, _, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · refine ⟨⟨m, hm⟩, 1, by rw [h, MetrizableJoin.leftProj_left], ?_⟩
    have hz_eq : z = ⟨inclDomAC φ w m, mem_compl_fineShapeSub_of_inclDomAC φ w hm⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_inclDomAC φ w m).symm))
    rw [hz_eq, acExtendMap_inclDomAC φ w ψ χ Ψ ⟨m, hm⟩, Ψ.toProd_one]
  · rw [h, MetrizableJoin.coord_right] at hz; linarith
  · let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    have hs'_lt : s'.1 < 1 := (mem_Ioo.mp s.2).2
    have hz_eq : z = ⟨mkUpperAC φ w m.1 s', mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkUpperAC_of_lt φ w m.1 hs'_lt).symm))
    refine ⟨m, ⟨min 1 (2 * s'.1),
      le_min zero_le_one (by linarith [(mem_Ioc.mp s'.2).1]), min_le_left _ _⟩,
      by rw [h, MetrizableJoin.leftProj_mid], ?_⟩
    rw [hz_eq]; exact acExtendMap_mkUpperAC φ w ψ χ Ψ m s'
  · rw [h, MetrizableJoin.coord_mid, coe_iocNegToIoo] at hz
    linarith [(mem_Ioc.mp s.2).2]

private lemma acExtendMap_of_coord_nonpos (z : ↥((fineShapeSub φ w)ᶜ))
    (hz : z.1.toJoin.coord ≤ 0) (n₀ : N) :
    ∃ n : ↥(Yᶜ), n.1 = z.1.toJoin.rightProj n₀ ∧ acExtendMap φ w ψ χ Ψ z = χ n := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, _, h⟩ | ⟨n, hn, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · rw [h, MetrizableJoin.coord_left] at hz; linarith
  · refine ⟨⟨n, hn⟩, by rw [h, MetrizableJoin.rightProj_right], ?_⟩
    have hz_eq : z = ⟨inclCodAC φ w n, mem_compl_fineShapeSub_of_inclCodAC φ w hn⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_inclCodAC φ w n).symm))
    rw [hz_eq]; exact acExtendMap_inclCodAC φ w ψ χ Ψ ⟨n, hn⟩
  · rw [h, MetrizableJoin.coord_mid] at hz
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := by
      simpa using (mem_Ioo.mp s.2).1
    linarith
  · have hz_eq : z = ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkLowerAC φ w m.1 s n.1 _).symm))
    refine ⟨n, by rw [h, MetrizableJoin.rightProj_mid], ?_⟩
    rw [hz_eq]; exact acExtendMap_mkLowerAC φ w ψ χ Ψ m s n

/-- **Proposition 6.8 (`AC_extend`, approaching property)** (`fSh_frac.tex:1873-1876`):
`acExtendMap φ w ψ χ Ψ` is `FC(φ, w)`-`Z`-approaching whenever `χ` is `Y`-`Z`-approaching. -/
theorem isApproachingMap_acExtendMap (hχ : IsApproachingMap Y Z χ) :
    IsApproachingMap (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) := by
  classical
  rw [isApproachingMap_iff]
  intro u z₀ hz₀ hu
  have huJ : Tendsto (fun k ↦ (u k).1.toJoin) atTop (𝓝 z₀.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp hu
  rcases (mem_fineShapeSub_iff φ w).mp hz₀ with
    ⟨x, hx, h⟩ | ⟨y, hy, h⟩ | ⟨x, s, h⟩ | ⟨x, s, y, h⟩
  · rw [h, MetrizableJoin.tendsto_left_iff_seq] at huJ
    have hge : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤ (u k).1.toJoin.coord :=
      (huJ.1.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).mono fun _ hk ↦ le_of_lt hk
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hge
    have hex : ∀ k : ℕ, ∃ m : ↥(Xᶜ), m.1 = (u (k + N₀)).1.toJoin.leftProj x ∧
        acExtendMap φ w ψ χ Ψ (u (k + N₀)) = ψ m :=
      fun k ↦ acExtendMap_of_half_le_coord φ w ψ χ Ψ (u (k + N₀)) (hN₀ _ (Nat.le_add_left N₀ k)) x
    choose m hm_eq hm_val using hex
    have hm_lim : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) :=
      (huJ.2.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ (hm_eq k).symm
    obtain ⟨z, hz, ns, hns, hlim⟩ :=
      ((isApproachingMap_iff X Z ψ).mp Ψ.isApproachingMap_right) m x hx hm_lim
    refine ⟨z, hz, fun k ↦ ns k + N₀, fun a b hab ↦ Nat.add_lt_add_right (hns hab) N₀, ?_⟩
    exact hlim.congr fun k ↦ congrArg Subtype.val (hm_val (ns k)).symm
  · rw [h, MetrizableJoin.tendsto_right_iff_seq] at huJ
    have hle : ∀ᶠ k in atTop, (u k).1.toJoin.coord ≤ 0 :=
      (huJ.1.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ hk ↦ le_of_lt hk
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
    have hex : ∀ k : ℕ, ∃ n : ↥(Yᶜ), n.1 = (u (k + N₀)).1.toJoin.rightProj y ∧
        acExtendMap φ w ψ χ Ψ (u (k + N₀)) = χ n :=
      fun k ↦ acExtendMap_of_coord_nonpos φ w ψ χ Ψ (u (k + N₀)) (hN₀ _ (Nat.le_add_left N₀ k)) y
    choose n hn_eq hn_val using hex
    have hn_lim : Tendsto (fun k ↦ (n k : N)) atTop (𝓝 y) :=
      (huJ.2.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ (hn_eq k).symm
    obtain ⟨z, hz, ns, hns, hlim⟩ := ((isApproachingMap_iff Y Z χ).mp hχ) n y hy hn_lim
    refine ⟨z, hz, fun k ↦ ns k + N₀, fun a b hab ↦ Nat.add_lt_add_right (hns hab) N₀, ?_⟩
    exact hlim.congr fun k ↦ congrArg Subtype.val (hn_val (ns k)).symm
  · rw [h, MetrizableJoin.tendsto_mid_iff_seq] at huJ
    have hs_pos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := by
      simpa using (mem_Ioo.mp s.2).1
    have hpos : ∀ᶠ k in atTop, 0 < (u k).1.toJoin.coord :=
      huJ.1.eventually (Ioi_mem_nhds hs_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpos
    have hex : ∀ k : ℕ, ∃ (m : ↥(Xᶜ)) (t : unitInterval),
        m.1 = (u (k + N₀)).1.toJoin.leftProj x.1 ∧
        acExtendMap φ w ψ χ Ψ (u (k + N₀)) = Ψ.toProd (m, t) :=
      fun k ↦ acExtendMap_of_pos_coord φ w ψ χ Ψ (u (k + N₀)) (hN₀ _ (Nat.le_add_left N₀ k)) x.1
    choose m t hm_eq hm_val using hex
    have hm_lim : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x.1) :=
      (huJ.2.1.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ (hm_eq k).symm
    obtain ⟨z, hz, ns, hns, hlim⟩ := Ψ.exists_subseq_tendsto_toProd t x.2 hm_lim
    refine ⟨z, hz, fun k ↦ ns k + N₀, fun a b hab ↦ Nat.add_lt_add_right (hns hab) N₀, ?_⟩
    exact hlim.congr fun k ↦ congrArg Subtype.val (hm_val (ns k)).symm
  · rw [h, MetrizableJoin.tendsto_mid_iff_seq] at huJ
    by_cases hinf : Set.Infinite {k : ℕ | 0 < (u k).1.toJoin.coord}
    · have hfreq : ∃ᶠ k in atTop, 0 < (u k).1.toJoin.coord :=
        frequently_atTop.mpr fun N ↦ (hinf.exists_gt N).imp fun k ⟨hk, hgt⟩ ↦ ⟨hgt.le, hk⟩
      obtain ⟨ns₁, hns₁_mono, hns₁_pos⟩ := extraction_of_frequently_atTop hfreq
      have hex : ∀ k : ℕ, ∃ (m : ↥(Xᶜ)) (t : unitInterval),
          m.1 = (u (ns₁ k)).1.toJoin.leftProj x.1 ∧
          acExtendMap φ w ψ χ Ψ (u (ns₁ k)) = Ψ.toProd (m, t) :=
        fun k ↦ acExtendMap_of_pos_coord φ w ψ χ Ψ (u (ns₁ k)) (hns₁_pos k) x.1
      choose m t hm_eq hm_val using hex
      have hm_lim : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x.1) :=
        (huJ.2.1.comp hns₁_mono.tendsto_atTop).congr fun k ↦ (hm_eq k).symm
      obtain ⟨z, hz, ns₂, hns₂, hlim⟩ := Ψ.exists_subseq_tendsto_toProd t x.2 hm_lim
      refine ⟨z, hz, ns₁ ∘ ns₂, hns₁_mono.comp hns₂, ?_⟩
      exact hlim.congr fun k ↦ congrArg Subtype.val (hm_val (ns₂ k)).symm
    · have hfin : ({k : ℕ | 0 < (u k).1.toJoin.coord}).Finite := Set.not_infinite.mp hinf
      obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
      have hle : ∀ k : ℕ, (u (k + (N₀ + 1))).1.toJoin.coord ≤ 0 := fun k ↦ by
        by_contra hgt
        have hmem : k + (N₀ + 1) ∈ {k : ℕ | 0 < (u k).1.toJoin.coord} := not_le.mp hgt
        have := hN₀ hmem; omega
      have hex : ∀ k : ℕ, ∃ n : ↥(Yᶜ), n.1 = (u (k + (N₀ + 1))).1.toJoin.rightProj y.1 ∧
          acExtendMap φ w ψ χ Ψ (u (k + (N₀ + 1))) = χ n :=
        fun k ↦ acExtendMap_of_coord_nonpos φ w ψ χ Ψ (u (k + (N₀ + 1))) (hle k) y.1
      choose n hn_eq hn_val using hex
      have hn_lim : Tendsto (fun k ↦ (n k : N)) atTop (𝓝 y.1) :=
        (huJ.2.2.comp (tendsto_add_atTop_nat (N₀ + 1))).congr fun k ↦ (hn_eq k).symm
      obtain ⟨z, hz, ns, hns, hlim⟩ := ((isApproachingMap_iff Y Z χ).mp hχ) n y.1 y.2 hn_lim
      refine ⟨z, hz, fun k ↦ ns k + (N₀ + 1), fun a b hab ↦ Nat.add_lt_add_right (hns hab) _, ?_⟩
      exact hlim.congr fun k ↦ congrArg Subtype.val (hn_val (ns k)).symm

private lemma tendsto_acExtendMap_of_tendsto_inclDomAC {x : M} {z : L}
    (hlim_x : ∀ u : ℕ → ↥(Xᶜ), Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
      Tendsto (fun k ↦ (ψ (u k) : L)) atTop (𝓝 z))
    {u : ℕ → ↥((fineShapeSub φ w)ᶜ)}
    (hu : Tendsto (fun k ↦ (u k : ApproachingCylinder φ w)) atTop (𝓝 (inclDomAC φ w x))) :
    Tendsto (fun k ↦ (acExtendMap φ w ψ χ Ψ (u k) : L)) atTop (𝓝 z) := by
  have huJ : Tendsto (fun k ↦ (u k).1.toJoin) atTop (𝓝 (MetrizableJoin.left x)) := by
    have h := ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp hu
    rwa [toJoin_inclDomAC] at h
  rw [MetrizableJoin.tendsto_left_iff_seq] at huJ
  have hge : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤ (u k).1.toJoin.coord :=
    (huJ.1.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).mono fun _ hk ↦ le_of_lt hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hge
  have hex : ∀ k : ℕ, ∃ m : ↥(Xᶜ), m.1 = (u (k + N₀)).1.toJoin.leftProj x ∧
      acExtendMap φ w ψ χ Ψ (u (k + N₀)) = ψ m :=
    fun k ↦ acExtendMap_of_half_le_coord φ w ψ χ Ψ (u (k + N₀)) (hN₀ _ (Nat.le_add_left N₀ k)) x
  choose m hm_eq hm_val using hex
  have hm_lim : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) :=
    (huJ.2.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ (hm_eq k).symm
  have hψ_lim := hlim_x m hm_lim
  rw [← tendsto_add_atTop_iff_nat N₀]
  exact hψ_lim.congr fun k ↦ congrArg Subtype.val (hm_val k).symm

private lemma tendsto_acExtendMap_of_tendsto_inclCodAC {y : N} {z : L}
    (hlim_y : ∀ u : ℕ → ↥(Yᶜ), Tendsto (fun k ↦ (u k : N)) atTop (𝓝 y) →
      Tendsto (fun k ↦ (χ (u k) : L)) atTop (𝓝 z))
    {u : ℕ → ↥((fineShapeSub φ w)ᶜ)}
    (hu : Tendsto (fun k ↦ (u k : ApproachingCylinder φ w)) atTop (𝓝 (inclCodAC φ w y))) :
    Tendsto (fun k ↦ (acExtendMap φ w ψ χ Ψ (u k) : L)) atTop (𝓝 z) := by
  have huJ : Tendsto (fun k ↦ (u k).1.toJoin) atTop (𝓝 (MetrizableJoin.right y)) := by
    have h := ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp hu
    rwa [toJoin_inclCodAC] at h
  rw [MetrizableJoin.tendsto_right_iff_seq] at huJ
  have hle : ∀ᶠ k in atTop, (u k).1.toJoin.coord ≤ 0 :=
    (huJ.1.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ hk ↦ le_of_lt hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  have hex : ∀ k : ℕ, ∃ n : ↥(Yᶜ), n.1 = (u (k + N₀)).1.toJoin.rightProj y ∧
      acExtendMap φ w ψ χ Ψ (u (k + N₀)) = χ n :=
    fun k ↦ acExtendMap_of_coord_nonpos φ w ψ χ Ψ (u (k + N₀)) (hN₀ _ (Nat.le_add_left N₀ k)) y
  choose n hn_eq hn_val using hex
  have hn_lim : Tendsto (fun k ↦ (n k : N)) atTop (𝓝 y) :=
    (huJ.2.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ (hn_eq k).symm
  have hχ_lim := hlim_y n hn_lim
  rw [← tendsto_add_atTop_iff_nat N₀]
  exact hχ_lim.congr fun k ↦ congrArg Subtype.val (hn_val k).symm

/-- **Proposition 6.8 (`AC_extend`, domain extension set)** (`fSh_frac.tex:1877-1878`):
every point `x ∈ X(ψ)` maps under `inclDomAC φ w` into the extension set of `acExtendMap`. -/
theorem inclDomAC_mem_extensionSet_acExtendMap {x : M} (hx : x ∈ extensionSet X Z ψ) :
    inclDomAC φ w x ∈ extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) := by
  rw [mem_extensionSet_iff] at hx ⊢
  obtain ⟨hxX, z, hzZ, hlim⟩ := hx
  refine ⟨(mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w x)).mpr hxX, z, hzZ,
    fun u hu ↦ tendsto_acExtendMap_of_tendsto_inclDomAC φ w ψ χ Ψ hlim hu⟩

/-- **Proposition 6.8 (`AC_extend`, codomain extension set)** (`fSh_frac.tex:1877-1878`):
every point `y ∈ Y(χ)` maps under `inclCodAC φ w` into the extension set of `acExtendMap`. -/
theorem inclCodAC_mem_extensionSet_acExtendMap {y : N} (hy : y ∈ extensionSet Y Z χ) :
    inclCodAC φ w y ∈ extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) := by
  rw [mem_extensionSet_iff] at hy ⊢
  obtain ⟨hyY, z, hzZ, hlim⟩ := hy
  refine ⟨(mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y)).mpr hyY, z, hzZ,
    fun u hu ↦ tendsto_acExtendMap_of_tendsto_inclCodAC φ w ψ χ Ψ hlim hu⟩

/-- Inclusion `inclDomAC '' X(ψ) ⊆ FC(φ, w)(ω)` (Proposition 6.8). -/
theorem subset_extensionSet_acExtendMap_dom :
    inclDomAC φ w '' extensionSet X Z ψ ⊆
      extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact inclDomAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ hx

/-- Inclusion `inclCodAC '' Y(χ) ⊆ FC(φ, w)(ω)` (Proposition 6.8). -/
theorem subset_extensionSet_acExtendMap_cod :
    inclCodAC φ w '' extensionSet Y Z χ ⊆
      extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) := by
  rintro _ ⟨y, hy, rfl⟩
  exact inclCodAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ hy

variable [MetrizableSpace L]

/-- **Proposition 6.8 (`AC_extend`, domain extension value)** (`fSh_frac.tex:1877-1878`):
on `inclDomAC '' X(ψ)`, the canonical extension of `acExtendMap` agrees with `extensionMap` of `ψ`.
-/
theorem extensionMap_acExtendMap_inclDomAC (hY : IsDeformationNegligible Y)
    (x : ↥(extensionSet X Z ψ)) :
    extensionMap (isDeformationNegligible_fineShapeSub φ w hY) (acExtendMap φ w ψ χ Ψ)
      ⟨inclDomAC φ w x.1, inclDomAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ x.2⟩ =
      extensionMap w.isDeformationNegligible ψ x := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := exists_seq_compl_tendsto_of_isDeformationNegligible
    (isDeformationNegligible_fineShapeSub φ w hY) (inclDomAC φ w x.1)
    ((mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w x.1)).mpr
      (extensionSet_subset X Z ψ x.2))
  have h1 := tendsto_extensionMap (isDeformationNegligible_fineShapeSub φ w hY)
    (acExtendMap φ w ψ χ Ψ)
    ⟨inclDomAC φ w x.1, inclDomAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ x.2⟩ hu
  have h2 := tendsto_acExtendMap_of_tendsto_inclDomAC φ w ψ χ Ψ
    (fun v hv ↦ tendsto_extensionMap w.isDeformationNegligible ψ x hv) hu
  exact tendsto_nhds_unique h1 h2

/-- **Proposition 6.8 (`AC_extend`, codomain extension value)** (`fSh_frac.tex:1877-1878`):
on `inclCodAC '' Y(χ)`, the canonical extension of `acExtendMap` agrees with `extensionMap` of `χ`.
-/
theorem extensionMap_acExtendMap_inclCodAC (hY : IsDeformationNegligible Y)
    (y : ↥(extensionSet Y Z χ)) :
    extensionMap (isDeformationNegligible_fineShapeSub φ w hY) (acExtendMap φ w ψ χ Ψ)
      ⟨inclCodAC φ w y.1, inclCodAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ y.2⟩ =
      extensionMap hY χ y := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := exists_seq_compl_tendsto_of_isDeformationNegligible
    (isDeformationNegligible_fineShapeSub φ w hY) (inclCodAC φ w y.1)
    ((mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y.1)).mpr
      (extensionSet_subset Y Z χ y.2))
  have h1 := tendsto_extensionMap (isDeformationNegligible_fineShapeSub φ w hY)
    (acExtendMap φ w ψ χ Ψ)
    ⟨inclCodAC φ w y.1, inclCodAC_mem_extensionSet_acExtendMap φ w ψ χ Ψ y.2⟩ hu
  have h2 := tendsto_acExtendMap_of_tendsto_inclCodAC φ w ψ χ Ψ
    (fun v hv ↦ tendsto_extensionMap hY χ y hv) hu
  exact tendsto_nhds_unique h1 h2

/-- **Proposition 6.8 (`AC_extend`, subspace extension on `X`)** (`fSh_frac.tex:1877-1878`):
if `ψ` extends on `A ⊆ X` by `g : C(↥A, ↥Z)`, then `acExtendMap` extends on `inclDomAC '' A`
by the corresponding map `g ∘ (inclDomAC)⁻¹`. -/
theorem extendsOnSubspace_acExtendMap_dom (hY : IsDeformationNegligible Y)
    {A : Set M} (hAX : A ⊆ X) (g : C(↥A, ↥Z)) (hg : ExtendsOnSubspace X ψ A g) :
    ∃ g' : C(↥(inclDomAC φ w '' A), ↥Z),
      (∀ a : ↥A, g' ⟨inclDomAC φ w a.1, mem_image_of_mem _ a.2⟩ = g a) ∧
      ExtendsOnSubspace (fineShapeSub φ w) (acExtendMap φ w ψ χ Ψ) (inclDomAC φ w '' A) g' := by
  obtain ⟨hAE, hgeq⟩ := (extendsOnSubspace_iff_subset_extensionSet
    w.isDeformationNegligible ψ hAX g).mp hg
  let eA : ↥A ≃ₜ ↥(inclDomAC φ w '' A) :=
    ((isClosedEmbedding_inclDomAC φ w).isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by ext z; simp [Set.range_comp]))
  let g' : C(↥(inclDomAC φ w '' A), ↥Z) := g.comp (eA.symm : C(↥(inclDomAC φ w '' A), ↥A))
  have hg'_eq : ∀ a : ↥A, g' ⟨inclDomAC φ w a.1, mem_image_of_mem _ a.2⟩ = g a := by
    intro a
    dsimp only [g', ContinuousMap.comp_apply]
    have he : eA a = ⟨inclDomAC φ w a.1, mem_image_of_mem _ a.2⟩ := rfl
    rw [← he]
    exact congrArg g (eA.left_inv a)
  refine ⟨g', hg'_eq, ?_⟩
  have hsubFC : inclDomAC φ w '' A ⊆ fineShapeSub φ w := by
    rintro _ ⟨a, ha, rfl⟩
    exact (mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w a)).mpr (hAX ha)
  rw [extendsOnSubspace_iff_subset_extensionSet
    (isDeformationNegligible_fineShapeSub φ w hY) (acExtendMap φ w ψ χ Ψ) hsubFC g']
  have hsubExt : inclDomAC φ w '' A ⊆
      extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) :=
    (image_mono hAE).trans (subset_extensionSet_acExtendMap_dom φ w ψ χ Ψ)
  refine ⟨hsubExt, fun z ↦ ?_⟩
  rcases z with ⟨z₀, a, ha, rfl⟩
  rw [hg'_eq ⟨a, ha⟩, hgeq ⟨a, ha⟩]
  exact (extensionMap_acExtendMap_inclDomAC φ w ψ χ Ψ hY ⟨a, hAE ha⟩).symm

/-- **Proposition 6.8 (`AC_extend`, subspace extension on `Y`)** (`fSh_frac.tex:1877-1878`):
if `χ` extends on `B ⊆ Y` by `h : C(↥B, ↥Z)`, then `acExtendMap` extends on `inclCodAC '' B`
by the corresponding map `h ∘ (inclCodAC)⁻¹`. -/
theorem extendsOnSubspace_acExtendMap_cod (hY : IsDeformationNegligible Y)
    {B : Set N} (hBY : B ⊆ Y) (h : C(↥B, ↥Z)) (hh : ExtendsOnSubspace Y χ B h) :
    ∃ h' : C(↥(inclCodAC φ w '' B), ↥Z),
      (∀ b : ↥B, h' ⟨inclCodAC φ w b.1, mem_image_of_mem _ b.2⟩ = h b) ∧
      ExtendsOnSubspace (fineShapeSub φ w) (acExtendMap φ w ψ χ Ψ) (inclCodAC φ w '' B) h' := by
  obtain ⟨hBE, hheq⟩ := (extendsOnSubspace_iff_subset_extensionSet hY χ hBY h).mp hh
  let eB : ↥B ≃ₜ ↥(inclCodAC φ w '' B) :=
    ((isClosedEmbedding_inclCodAC φ w).isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by ext z; simp [Set.range_comp]))
  let h' : C(↥(inclCodAC φ w '' B), ↥Z) := h.comp (eB.symm : C(↥(inclCodAC φ w '' B), ↥B))
  have hh'_eq : ∀ b : ↥B, h' ⟨inclCodAC φ w b.1, mem_image_of_mem _ b.2⟩ = h b := by
    intro b
    dsimp only [h', ContinuousMap.comp_apply]
    have he : eB b = ⟨inclCodAC φ w b.1, mem_image_of_mem _ b.2⟩ := rfl
    rw [← he]
    exact congrArg h (eB.left_inv b)
  refine ⟨h', hh'_eq, ?_⟩
  have hsubFC : inclCodAC φ w '' B ⊆ fineShapeSub φ w := by
    rintro _ ⟨b, hb, rfl⟩
    exact (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w b)).mpr (hBY hb)
  rw [extendsOnSubspace_iff_subset_extensionSet
    (isDeformationNegligible_fineShapeSub φ w hY) (acExtendMap φ w ψ χ Ψ) hsubFC h']
  have hsubExt : inclCodAC φ w '' B ⊆
      extensionSet (fineShapeSub φ w) Z (acExtendMap φ w ψ χ Ψ) :=
    (image_mono hBE).trans (subset_extensionSet_acExtendMap_cod φ w ψ χ Ψ)
  refine ⟨hsubExt, fun z ↦ ?_⟩
  rcases z with ⟨z₀, b, hb, rfl⟩
  rw [hh'_eq ⟨b, hb⟩, hheq ⟨b, hb⟩]
  exact (extensionMap_acExtendMap_inclCodAC φ w ψ χ Ψ hY ⟨b, hBE hb⟩).symm

end Prop68

end Papers.arxiv_2311_11624
