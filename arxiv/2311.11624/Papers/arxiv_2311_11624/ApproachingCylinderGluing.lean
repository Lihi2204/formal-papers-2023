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

public import PaperLib.Topology.Metrizable.ClosedGluing
public import Papers.arxiv_2311_11624.ApproachingCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Complement Gluing for the Approaching Cylinder (Proposition 6.3(1b))

Formalization of Proposition 6.3(1b) and the hybrid-gluing
counterexample of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction
localization* (`arXiv:2311.11624`, `fSh_frac.tex:1626-1632, 1661-1666`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `complHomeomorphGluingProd`: $AC(\phi, H) \setminus FC(\phi, H) \simeq_t
  MC(p) \cup_{(M \setminus X) \times (N \setminus Y)} MC(q)$.
- `complHomeomorphGluingGraph`: $AC(\phi, H) \setminus FC(\phi, H) \simeq_t
  MC(p_\Gamma) \cup_{\Gamma_\phi} MC(q)$ along closed embeddings into both cylinders.
- `hybrid_gluing_not_homeomorph_compl`: proof that gluing $MC(p)$ and $MC(q)$
  along $\Gamma_\phi$ rather than $(M \setminus X) \times (N \setminus Y)$ fails in general.
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Function Set Topology TopologicalSpace unitInterval

universe u v

section Prop62Part1Gluing

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

private noncomputable def toComplProdFun [MetrizableSpace M] [MetrizableSpace N]
    (c : MetrizableCylinder (graphMap φ)) : ↥((fineShapeSub φ w)ᶜ) :=
  match c.toJoin with
  | MetrizableJoin.left m => ⟨inclDomAC φ w m.1,
      mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩
  | MetrizableJoin.mid m s _ =>
    ⟨mkUpperAC φ w m.1 ⟨(s.1 + 1) / 2, by linarith [(mem_Ioo.mp s.2).1],
      by linarith [(mem_Ioo.mp s.2).2]⟩, mem_compl_fineShapeSub_of_mkUpper φ w⟩
  | MetrizableJoin.right p =>
    ⟨mkLowerAC φ w p.1.1 ⟨0, by norm_num, le_rfl⟩ p.2.1 (Or.inl ⟨p.1.2, p.2.2⟩),
      mem_compl_fineShapeSub_of_mkLower φ w p.1 _ p.2⟩

private lemma toComplProdFun_mkCyl [MetrizableSpace M] [MetrizableSpace N] (m : ↥(Xᶜ))
    (s : Set.Ioc (0 : ℝ) 1) :
    (toComplProdFun φ w (MetrizableCylinder.mkCyl (f := graphMap φ) m s)).1 =
      mkUpperAC φ w m.1 s := by
  by_cases hs : s.1 = 1
  · rw [MetrizableCylinder.mkCyl_of_eq_one m hs,
      show s = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hs, mkUpperAC_one]
    apply ApproachingCylinder.ext; dsimp [toComplProdFun]
    rw [MetrizableCylinder.toJoin_mkTop, toJoin_inclDomAC]
  · apply ApproachingCylinder.ext; dsimp [toComplProdFun]
    rw [MetrizableCylinder.toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs)]
    have hs_eq : (⟨((2 * s.1 - 1) + 1) / 2, by linarith [(mem_Ioc.mp s.2).1],
        by linarith [(mem_Ioc.mp s.2).2]⟩ : Set.Ioc (0 : ℝ) 1) = s := Subtype.ext (by dsimp; ring)
    change (mkUpperAC φ w m.1 _).toJoin = _; rw [hs_eq]

private lemma toComplProdFun_mkBase [MetrizableSpace M] [MetrizableSpace N]
    (p : ↥(Xᶜ) × ↥(Yᶜ)) :
    (toComplProdFun φ w (MetrizableCylinder.mkBase (f := graphMap φ) p)).1.toJoin =
      MetrizableJoin.mid p.1.1 (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) p.2.1 := by
  dsimp [toComplProdFun]; rw [MetrizableCylinder.toJoin_mkBase]
  exact toJoin_mkLowerAC _ _ _ _ _ _

private lemma toComplProdFun_props [MetrizableSpace M] [MetrizableSpace N]
    (c : MetrizableCylinder (graphMap φ)) :
    (toComplProdFun φ w c).1.toJoin.coord = (c.height : ℝ) ∧
      (∀ (m₀ : M), (c.height : ℝ) < 1 →
        (toComplProdFun φ w c).1.toJoin.leftProj m₀ =
          ((MetrizableCylinder.proj (graphMap φ) c).1 : M)) ∧
      (∀ (n₀ : N), (c.height : ℝ) < 1 →
        (toComplProdFun φ w c).1.toJoin.rightProj n₀ =
          if hpos : 0 < (c.height : ℝ) then
            (φ ⟨w.homotopy ((MetrizableCylinder.proj (graphMap φ) c).1.1, c.height),
              w.notMem_of_pos _ _ hpos⟩).1
          else ((MetrizableCylinder.proj (graphMap φ) c).2 : N)) := by
  induction c using MetrizableCylinder.ind with
  | cyl m s =>
    refine ⟨by rw [toComplProdFun_mkCyl, toJoin_mkUpperAC_coord φ w m.1 s,
        MetrizableCylinder.height_mkCyl],
      fun m₀ _ ↦ by rw [toComplProdFun_mkCyl, toJoin_mkUpperAC_leftProj φ w m.1 m₀ s,
        MetrizableCylinder.proj_mkCyl, graphMap_apply],
      fun _ hc ↦ ?_⟩
    rw [MetrizableCylinder.height_mkCyl] at hc
    rw [toComplProdFun_mkCyl, toJoin_mkUpperAC_of_lt φ w m.1 hc, MetrizableJoin.rightProj_mid,
      dite_eq_left (by rw [MetrizableCylinder.height_mkCyl]; exact (mem_Ioc.mp s.2).1)]
    congr 2; exact Subtype.ext (congrArg w.homotopy (Prod.ext
      (by rw [MetrizableCylinder.proj_mkCyl, graphMap_apply])
      (Subtype.ext (MetrizableCylinder.height_mkCyl m s).symm)))
  | base p =>
    refine ⟨by rw [toComplProdFun_mkBase, MetrizableJoin.coord_mid,
        MetrizableCylinder.height_mkBase, Icc.coe_zero]; rfl,
      fun _ _ ↦ by rw [toComplProdFun_mkBase, MetrizableJoin.leftProj_mid,
        MetrizableCylinder.proj_mkBase],
      fun _ _ ↦ by rw [toComplProdFun_mkBase, MetrizableJoin.rightProj_mid, dite_eq_right
        (by rw [MetrizableCylinder.height_mkBase, Icc.coe_zero]; exact lt_irrefl 0),
        MetrizableCylinder.proj_mkBase]⟩

private lemma toComplProdFun_injective [MetrizableSpace M] [MetrizableSpace N] :
    Injective (toComplProdFun φ w) := fun c₁ c₂ h ↦ by
  have hpr1 := toComplProdFun_props φ w c₁; have hpr2 := toComplProdFun_props φ w c₂
  have hht : c₁.height = c₂.height := Subtype.ext (by rw [← hpr1.1, ← hpr2.1, h])
  induction c₁ using MetrizableCylinder.ind with
  | cyl m₁ s₁ => induction c₂ using MetrizableCylinder.ind with
    | cyl m₂ s₂ =>
      have hs : s₁ = s₂ := Subtype.ext <| by
        simpa [MetrizableCylinder.height_mkCyl] using congrArg Subtype.val hht
      have hm : m₁ = m₂ := Subtype.ext <| by
        have hjoin := congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦ x.1.toJoin.leftProj m₁.1) h
        rw [toComplProdFun_mkCyl, toComplProdFun_mkCyl,
          toJoin_mkUpperAC_leftProj φ w m₁.1 m₁.1 s₁,
          toJoin_mkUpperAC_leftProj φ w m₂.1 m₁.1 s₂] at hjoin
        exact hjoin
      rw [hm, hs]
    | base _ =>
      exfalso; have h0 := congrArg Subtype.val hht
      rw [MetrizableCylinder.height_mkCyl, MetrizableCylinder.height_mkBase, Icc.coe_zero] at h0
      linarith [(mem_Ioc.mp s₁.2).1]
  | base p₁ => induction c₂ using MetrizableCylinder.ind with
    | cyl _ s₂ =>
      exfalso; have h0 := congrArg Subtype.val hht
      rw [MetrizableCylinder.height_mkBase, MetrizableCylinder.height_mkCyl, Icc.coe_zero] at h0
      linarith [(mem_Ioc.mp s₂.2).1]
    | base p₂ =>
      have hlt1 : ((MetrizableCylinder.mkBase (f := graphMap φ) p₁).height : ℝ) < 1 := by
        rw [MetrizableCylinder.height_mkBase, Icc.coe_zero]; exact zero_lt_one
      have hnp : ¬ 0 < ((MetrizableCylinder.mkBase (f := graphMap φ) p₁).height : ℝ) := by
        rw [MetrizableCylinder.height_mkBase, Icc.coe_zero]; exact lt_irrefl 0
      have hl := (hpr1.2.1 p₁.1.1 hlt1).symm.trans ((congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦
        x.1.toJoin.leftProj p₁.1.1) h).trans (hpr2.2.1 p₁.1.1 (hht ▸ hlt1)))
      have hr := (hpr1.2.2 p₁.2.1 hlt1).symm.trans ((congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦
        x.1.toJoin.rightProj p₁.2.1) h).trans (hpr2.2.2 p₁.2.1 (hht ▸ hlt1)))
      rw [MetrizableCylinder.proj_mkBase, MetrizableCylinder.proj_mkBase] at hl
      rw [dite_eq_right hnp, dite_eq_right (hht ▸ hnp),
        MetrizableCylinder.proj_mkBase, MetrizableCylinder.proj_mkBase] at hr
      exact congrArg MetrizableCylinder.mkBase (Prod.ext (Subtype.ext hl) (Subtype.ext hr))

private lemma tendsto_ite_nhds {α : Type*} [TopologicalSpace α] {P : ℕ → Prop} [DecidablePred P]
    {f g : ℕ → α} {a : α} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun k ↦ if P k then f k else g k) atTop (𝓝 a) :=
  tendsto_nhds.mpr fun s hs hm ↦ ((hf.eventually (hs.mem_nhds hm)).and
    (hg.eventually (hs.mem_nhds hm))).mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; split_ifs <;> assumption

private lemma tendsto_φ_push_zero [MetrizableSpace M] [MetrizableSpace N]
    {cSeq : ℕ → MetrizableCylinder (graphMap φ)} {m : ↥(Xᶜ)}
    (hm : Tendsto (fun k ↦ (MetrizableCylinder.proj (graphMap φ) (cSeq k)).1) atTop (𝓝 m))
    (hht : Tendsto (fun k ↦ ((cSeq k).height : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ if hk : 0 < ((cSeq k).height : ℝ) then
      (φ ⟨w.homotopy ((MetrizableCylinder.proj (graphMap φ) (cSeq k)).1.1, (cSeq k).height),
        w.notMem_of_pos _ _ hk⟩).1 else (φ m).1) atTop (𝓝 (φ m).1) := by
  classical
  have hH : Tendsto (fun k ↦ w.homotopy
      ((MetrizableCylinder.proj (graphMap φ) (cSeq k)).1.1, (cSeq k).height)) atTop (𝓝 m.1) := by
    have hpair : Tendsto (fun k ↦
        ((MetrizableCylinder.proj (graphMap φ) (cSeq k)).1.1, (cSeq k).height))
        atTop (𝓝 (m.1, (0 : unitInterval))) := by
      rw [nhds_prod_eq]
      exact (continuous_subtype_val.continuousAt.tendsto.comp hm).prodMk
        (tendsto_subtype_rng.mpr (by simpa using hht))
    have hlim := w.homotopy.continuous.continuousAt.tendsto.comp hpair
    change Tendsto _ atTop (𝓝 (w.homotopy (m.1, 0))) at hlim; rwa [w.apply_zero] at hlim
  let xSeq : ℕ → ↥(Xᶜ) := fun k ↦ if hk : 0 < ((cSeq k).height : ℝ) then
    ⟨w.homotopy ((MetrizableCylinder.proj (graphMap φ) (cSeq k)).1.1, (cSeq k).height),
      w.notMem_of_pos _ _ hk⟩ else m
  have hx : Tendsto xSeq atTop (𝓝 m) := tendsto_subtype_rng.mpr
    ((tendsto_ite_nhds (P := fun k ↦ 0 < ((cSeq k).height : ℝ)) hH tendsto_const_nhds).congr
      fun k ↦ by dsimp only [xSeq]; split_ifs <;> rfl)
  exact ((continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp hx).congr
    fun k ↦ by dsimp only [Function.comp_apply, xSeq]; split_ifs <;> rfl

private lemma continuous_toComplProdFun [MetrizableSpace M] [MetrizableSpace N] :
    Continuous (toComplProdFun φ w) := SeqContinuous.continuous fun u c hc ↦ by
  induction c using MetrizableCylinder.ind with
  | cyl m s =>
    have hht : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.1) := by
      have h := (continuous_subtype_val.comp
        MetrizableCylinder.continuous_height).continuousAt.tendsto.comp hc
      dsimp [Function.comp_apply] at h; rwa [MetrizableCylinder.height_mkCyl] at h
    have hpos : ∀ᶠ k in atTop, 0 < ((u k).height : ℝ) :=
      hht.eventually (Ioi_mem_nhds (mem_Ioc.mp s.2).1)
    let q : ℕ → ↥(Xᶜ) × Set.Ioc (0 : ℝ) 1 := fun k ↦
      if hk : 0 < ((u k).height : ℝ) then
        let ex := MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase
          ((MetrizableCylinder.height_eq_zero_iff (u k)).not.mp (ne_of_gt hk))
        (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
      else (m, s)
    have hq_eq : ∀ᶠ k in atTop, MetrizableCylinder.cylOpen (graphMap φ) (q k) = u k :=
      hpos.mono fun k hk ↦ by
        dsimp [q]; rw [dite_eq_left hk, MetrizableCylinder.cylOpen_apply]
        exact (Classical.choose_spec (Classical.choose_spec
          (MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase
            ((MetrizableCylinder.height_eq_zero_iff (u k)).not.mp (ne_of_gt hk))))).symm
    have hq_lim : Tendsto q atTop (𝓝 (m, s)) :=
      (MetrizableCylinder.isOpenEmbedding_cylOpen
        (graphMap φ)).isInducing.tendsto_nhds_iff.mpr (by
          rw [Function.comp_def, MetrizableCylinder.cylOpen_apply]
          exact hc.congr' (hq_eq.mono fun _ h ↦ h.symm))
    have hval := (continuous_subtype_val.comp ((upperHalfHomeomorph φ w).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd))).continuousAt.tendsto.comp hq_lim
    refine tendsto_subtype_rng.mpr (by
      rw [toComplProdFun_mkCyl, ← coe_upperHalfHomeomorph_symm_apply]
      refine hval.congr' (hq_eq.mono fun k hk ↦ ?_)
      dsimp only [Function.comp_apply]; rw [← hk, MetrizableCylinder.cylOpen_apply,
        toComplProdFun_mkCyl, coe_upperHalfHomeomorph_symm_apply])
  | base p =>
    rw [tendsto_subtype_rng, ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff,
      toComplProdFun_mkBase]
    have hseq := MetrizableCylinder.tendsto_mkBase_iff_seq.mp hc
    have hproj_all :
        Tendsto (fun k ↦ MetrizableCylinder.proj (graphMap φ) (u k)) atTop (𝓝 p) := by
      have hlim := (MetrizableCylinder.proj (graphMap φ)).continuous.continuousAt.tendsto.comp hc
      rwa [MetrizableCylinder.proj_mkBase] at hlim
    have hproj1 := continuous_fst.continuousAt.tendsto.comp hproj_all
    have hproj2 := continuous_snd.continuousAt.tendsto.comp hproj_all
    have hlt1 := hseq.1.eventually (Iio_mem_nhds zero_lt_one)
    refine MetrizableJoin.tendsto_mid_iff_seq.mpr
      ⟨(by simpa using hseq.1 : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop
          (𝓝 ((iocNegToIoo ⟨0, by norm_num, le_rfl⟩).1))).congr
          fun k ↦ (toComplProdFun_props φ w (u k)).1.symm,
        (continuous_subtype_val.continuousAt.tendsto.comp hproj1).congr'
          (hlt1.mono fun k hk ↦ ((toComplProdFun_props φ w (u k)).2.1 p.1.1 hk).symm), ?_⟩
    by_cases hp_rng : p ∈ Set.range (graphMap φ)
    · obtain ⟨_, hm₀⟩ := hp_rng
      have hp2 : (φ p.1 : N) = p.2.1 := by
        rw [(congrArg Prod.fst hm₀).symm, (congrArg Prod.snd hm₀).symm, graphMap_apply]
      have hpush := tendsto_φ_push_zero φ w hproj1 hseq.1; rw [hp2] at hpush
      refine (tendsto_ite_nhds (P := fun k ↦ 0 < ((u k).height : ℝ))
        hpush (continuous_subtype_val.continuousAt.tendsto.comp hproj2)).congr'
        (hlt1.mono fun k hk ↦ ?_)
      dsimp only [Function.comp_apply]; rw [(toComplProdFun_props φ w (u k)).2.2 p.2.1 hk]
      by_cases hpos : 0 < ((u k).height : ℝ)
      · rw [dite_eq_left hpos, dite_eq_left hpos]; exact ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
      · rw [dite_eq_right hpos, dite_eq_right hpos]
        exact ite_eq_right_iff.mpr fun h ↦ (hpos h).elim
    · have hnot_rng :=
        hproj_all.eventually ((isClosed_range_graphMap φ).isOpen_compl.mem_nhds hp_rng)
      refine (continuous_subtype_val.continuousAt.tendsto.comp hproj2).congr'
        ((hlt1.and hnot_rng).mono fun k ⟨hk, hnr⟩ ↦ ?_)
      have h0 : ((u k).height : ℝ) = 0 := by
        induction hk' : u k using MetrizableCylinder.ind with
        | cyl m' s' =>
          exact False.elim (hnr ⟨m', (hk' ▸ MetrizableCylinder.proj_mkCyl m' s').symm⟩)
        | base _ => rw [MetrizableCylinder.height_mkBase, Icc.coe_zero]
      dsimp only [Function.comp_apply]
      rw [(toComplProdFun_props φ w (u k)).2.2 p.2.1 hk,
        dite_eq_right (by rw [h0]; exact lt_irrefl 0)]

private noncomputable def toComplProd [MetrizableSpace M] [MetrizableSpace N] :
    C(MetrizableCylinder (graphMap φ), ↥((fineShapeSub φ w)ᶜ)) :=
  ⟨toComplProdFun φ w, continuous_toComplProdFun φ w⟩

private lemma mem_compl_nonpos_iff {z : ↥((fineShapeSub φ w)ᶜ)} :
    z.1.toJoin.coord ≤ 0 ↔
      z.1.toJoin ∈ cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
      ⟨_, _, h⟩ | ⟨n, hn, h⟩ | ⟨_, s, h⟩ | ⟨m, s, n, h⟩
    · exfalso; rw [h, MetrizableJoin.coord_left] at hz; linarith
    · exact mem_cylMinusUnionCompl_iff.mpr (Or.inr ⟨⟨n, hn⟩, h⟩)
    · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
      have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
      linarith
    · exact mem_cylMinusUnionCompl_iff.mpr (Or.inl ⟨m, s, n, h⟩)
  · rcases mem_cylMinusUnionCompl_iff.mp hz with ⟨m, s, n, h⟩ | ⟨n, h⟩
    · rw [h, MetrizableJoin.coord_mid]; exact (mem_Ioc.mp s.2).2
    · rw [h, MetrizableJoin.coord_right]; norm_num

private lemma mem_ac_and_compl_of_subCylMinus {p : MetrizableJoin M N}
    (hp : p ∈ cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ)) :
    ∃ (hp_ac : p ∈ approachingCylinderSet φ w),
      (⟨p, hp_ac⟩ : ApproachingCylinder φ w) ∈ (fineShapeSub φ w)ᶜ := by
  have hp_ac : p ∈ approachingCylinderSet φ w := by
    rcases mem_cylMinusUnionCompl_iff.mp hp with ⟨m, s, n, h⟩ | ⟨n, h⟩
    · exact (mem_approachingCylinderSet_iff φ w).mpr
        (Or.inr (Or.inr (Or.inr ⟨m.1, s, n.1, Or.inl ⟨m.2, n.2⟩, h⟩)))
    · exact (mem_approachingCylinderSet_iff φ w).mpr (Or.inr (Or.inl ⟨n.1, h⟩))
  refine ⟨hp_ac, (mem_compl_fineShapeSub_iff φ w).mpr ?_⟩
  rcases mem_cylMinusUnionCompl_iff.mp hp with ⟨m, s, n, h⟩ | ⟨n, h⟩
  · exact Or.inr (Or.inr (Or.inr ⟨m, s, n, h⟩))
  · exact Or.inr (Or.inl ⟨n.1, n.2, h⟩)

private noncomputable def lowerComplHomeomorph [MetrizableSpace M] [MetrizableSpace N] :
    { z : ↥((fineShapeSub φ w)ᶜ) // z.1.toJoin.coord ≤ 0 } ≃ₜ
      MetrizableCylinder (sndComplMap (X := X) (Y := Y)) :=
  let g : { z : ↥((fineShapeSub φ w)ᶜ) // z.1.toJoin.coord ≤ 0 } →
      ↥(cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ)) :=
    fun z ↦ ⟨z.1.1.toJoin, (mem_compl_nonpos_iff φ w).mp z.2⟩
  have hg_emb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp
    (ApproachingCylinder.isEmbedding_toJoin.comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
  have hg_rng : Set.range g = Set.univ := Set.eq_univ_of_forall fun y ↦
    ⟨⟨⟨⟨y.1, (mem_ac_and_compl_of_subCylMinus φ w y.2).1⟩,
      (mem_ac_and_compl_of_subCylMinus φ w y.2).2⟩,
      (mem_compl_nonpos_iff φ w).mpr y.2⟩, rfl⟩
  (hg_emb.toHomeomorph.trans ((Homeomorph.setCongr hg_rng).trans (Homeomorph.Set.univ _))).trans
    (cylMinusUnionHomeomorph X Y)

private lemma fromComplProd_aux {z : ↥((fineShapeSub φ w)ᶜ)} (hz : 0 ≤ z.1.toJoin.coord) :
    (∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1), z.1 = mkUpperAC φ w m.1 s ∧ 0 < z.1.toJoin.coord) ∨
    (∃ (p : ↥(Xᶜ) × ↥(Yᶜ)), z.1.toJoin =
      MetrizableJoin.mid p.1.1 (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) p.2.1) := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, hm, h⟩ | ⟨_, _, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · exact Or.inl ⟨⟨m, hm⟩, ⟨1, zero_lt_one, le_rfl⟩,
      ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h]),
      by rw [h, MetrizableJoin.coord_left]; exact zero_lt_one⟩
  · exfalso; rw [h, MetrizableJoin.coord_right] at hz; linarith
  · refine Or.inl ⟨m, ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩,
      ApproachingCylinder.ext ?_, by rw [h, MetrizableJoin.coord_mid]; exact (mem_Ioo.mp s.2).1⟩
    rw [toJoin_mkUpperAC_of_lt φ w m.1 (mem_Ioo.mp s.2).2, h]; rfl
  · rw [h, MetrizableJoin.coord_mid] at hz
    have hs0 : s = ⟨0, by norm_num, le_rfl⟩ := Subtype.ext (le_antisymm (mem_Ioc.mp s.2).2 hz)
    exact Or.inr ⟨(m, n), by rw [h, hs0]⟩

private noncomputable def fromUpperNonnegFun [MetrizableSpace M] [MetrizableSpace N]
    (z : { z : ↥((fineShapeSub φ w)ᶜ) // 0 ≤ z.1.toJoin.coord }) :
    MetrizableCylinder (graphMap φ) :=
  if hz : 0 < z.1.1.toJoin.coord then
    let p := upperHalfHomeomorph φ w ⟨z.1.1, hz⟩
    MetrizableCylinder.mkCyl ⟨p.1, fun hx ↦ z.1.2 <| by
      have heq := (upperHalfHomeomorph φ w).symm_apply_apply ⟨z.1.1, hz⟩
      rw [← congrArg Subtype.val heq, coe_upperHalfHomeomorph_symm_apply,
        mkUpperAC_mem_fineShapeSub_iff]
      exact hx⟩ p.2
  else
    have hm : ↥(Xᶜ) := match h : z.1.1.toJoin with
      | MetrizableJoin.left a => ⟨a, fun _ ↦ by
          exfalso; apply hz; rw [h, MetrizableJoin.coord_left]; exact zero_lt_one⟩
      | MetrizableJoin.mid a _ _ => ⟨a, fun hx ↦ z.1.2 <|
          (mem_fineShapeSub_of_toJoin_mid φ w h).mpr hx⟩
      | MetrizableJoin.right _ => False.elim <| by
          have h2 := z.2; rw [h, MetrizableJoin.coord_right] at h2; linarith
    MetrizableCylinder.mkBase (hm, MetrizableCylinder.proj ContinuousMap.snd
      (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hz⟩))

private lemma toComplProd_fromUpperNonnegFun [MetrizableSpace M] [MetrizableSpace N]
    (z : { z : ↥((fineShapeSub φ w)ᶜ) // 0 ≤ z.1.toJoin.coord }) :
    toComplProd φ w (fromUpperNonnegFun φ w z) = z.1 := by
  apply Subtype.ext; apply ApproachingCylinder.ext
  rcases fromComplProd_aux φ w z.2 with ⟨m, s, hs, hpos⟩ | ⟨p, hp⟩
  · dsimp only [fromUpperNonnegFun]; rw [dite_eq_left hpos]
    change (toComplProdFun φ w _).1.toJoin = _; rw [toComplProdFun_mkCyl]
    have hp_eq : upperHalfHomeomorph φ w ⟨z.1.1, hpos⟩ = (m.1, s) := by
      apply (upperHalfHomeomorph φ w).symm.injective
      rw [(upperHalfHomeomorph φ w).symm_apply_apply]
      exact Subtype.ext (hs.trans (coe_upperHalfHomeomorph_symm_apply φ w m.1 s).symm)
    change (mkUpperAC φ w (upperHalfHomeomorph φ w ⟨z.1.1, hpos⟩).1
      (upperHalfHomeomorph φ w ⟨z.1.1, hpos⟩).2).toJoin = _
    rw [hp_eq, hs]
  · have hnp : ¬ 0 < z.1.1.toJoin.coord := by rw [hp, MetrizableJoin.coord_mid]; exact lt_irrefl 0
    dsimp only [fromUpperNonnegFun]; rw [dite_eq_right hnp]
    change (toComplProdFun φ w (MetrizableCylinder.mkBase _)).1.toJoin = _
    rw [toComplProdFun_mkBase]
    have hleft : ((cylMinusUnionHomeomorph X Y).symm
        (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩)).1 = z.1.1.toJoin := by
      have happ : lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩ =
          cylMinusUnionHomeomorph X Y
            ⟨z.1.1.toJoin, (mem_compl_nonpos_iff φ w).mp (le_of_not_gt hnp)⟩ := by
        dsimp [lowerComplHomeomorph]; rfl
      rw [happ, (cylMinusUnionHomeomorph X Y).symm_apply_apply]
    have hpr : z.1.1.toJoin.rightProj p.2.1 = (MetrizableCylinder.proj sndComplMap
        (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩) : N) := by
      calc z.1.1.toJoin.rightProj p.2.1
          = ((cylMinusUnionHomeomorph X Y).symm
              (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩)).1.rightProj p.2.1 := by
            rw [hleft]
        _ = _ := cylMinusUnionHomeomorph_symm_rightProj X Y
            (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩) p.2.1
    have h2 : (MetrizableCylinder.proj (sndComplMap (X := X) (Y := Y))
        (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩) : N) = p.2.1 := by
      calc _ = z.1.1.toJoin.rightProj p.2.1 := hpr.symm
        _ = p.2.1 := by rw [hp, MetrizableJoin.rightProj_mid]
    have h1 : ((match h : z.1.1.toJoin with
        | MetrizableJoin.left a => ⟨a, fun _ ↦ False.elim (by
            apply hnp; rw [h, MetrizableJoin.coord_left]; exact zero_lt_one)⟩
        | MetrizableJoin.mid a _ _ => ⟨a, fun hx ↦ z.1.2 <|
            (mem_fineShapeSub_of_toJoin_mid φ w h).mpr hx⟩
        | MetrizableJoin.right _ => False.elim <| by
            have h2 := z.2; rw [h, MetrizableJoin.coord_right] at h2; linarith : ↥(Xᶜ)) : M) =
        p.1.1 := by
      split <;> rename_i h'
      · exact False.elim (MetrizableJoin.left_ne_mid _ _ _ _ (h'.symm.trans hp))
      · exact (MetrizableJoin.mid_inj.mp (h'.symm.trans hp)).1
      · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ (h'.symm.trans hp))
    have hmid : MetrizableJoin.mid
        ((match h : z.1.1.toJoin with
          | MetrizableJoin.left a => ⟨a, fun _ ↦ False.elim (by
              apply hnp; rw [h, MetrizableJoin.coord_left]; exact zero_lt_one)⟩
          | MetrizableJoin.mid a _ _ => ⟨a, fun hx ↦ z.1.2 <|
              (mem_fineShapeSub_of_toJoin_mid φ w h).mpr hx⟩
          | MetrizableJoin.right _ => False.elim <| by
              have h2 := z.2; rw [h, MetrizableJoin.coord_right] at h2; linarith : ↥(Xᶜ)) : M)
        (iocNegToIoo ⟨0, by norm_num, le_rfl⟩)
        (MetrizableCylinder.proj (sndComplMap (X := X) (Y := Y))
          (lowerComplHomeomorph φ w ⟨z.1, le_of_not_gt hnp⟩) : N) =
        MetrizableJoin.mid p.1.1 (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) p.2.1 :=
      congrArg₂ (fun a b ↦ MetrizableJoin.mid a (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) b) h1 h2
    exact hmid.trans hp.symm

private lemma continuous_fromUpperNonnegFun [MetrizableSpace M] [MetrizableSpace N] :
    Continuous (fromUpperNonnegFun φ w) := SeqContinuous.continuous fun u z hu ↦ by
  let f (k : ℕ) := fromUpperNonnegFun φ w (u k)
  have hzJ : Tendsto (fun k ↦ (u k).1.1.toJoin) atTop (𝓝 z.1.1.toJoin) :=
    (ApproachingCylinder.isEmbedding_toJoin.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).continuousAt.tendsto.comp hu
  have hht_eq (k : ℕ) : ((f k).height : ℝ) = (u k).1.1.toJoin.coord := by
    have hk := congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦ x.1.toJoin.coord)
      (toComplProd_fromUpperNonnegFun φ w (u k))
    change (toComplProdFun φ w (f k)).1.toJoin.coord = _ at hk
    rwa [(toComplProdFun_props φ w _).1] at hk
  have hht := (MetrizableJoin.continuous_coord.continuousAt.tendsto.comp hzJ).congr
    fun k ↦ (hht_eq k).symm
  have mk_eq {c : MetrizableCylinder (graphMap φ)} (hc : toComplProd φ w c = z.1) :
      fromUpperNonnegFun φ w z = c :=
    toComplProdFun_injective φ w ((toComplProd_fromUpperNonnegFun φ w z).trans hc.symm)
  rcases fromComplProd_aux φ w z.2 with ⟨m, s, hs, hpos⟩ | ⟨p, hp⟩
  · rw [mk_eq (Subtype.ext (ApproachingCylinder.ext (by
      change (toComplProdFun φ w _).1.toJoin = _; rw [toComplProdFun_mkCyl, hs])))]
    have hpos_ev : ∀ᶠ k in atTop, 0 < (u k).1.1.toJoin.coord :=
      (MetrizableJoin.continuous_coord.continuousAt.tendsto.comp hzJ).eventually
        (Ioi_mem_nhds hpos)
    let q : ℕ → { a : ApproachingCylinder φ w // 0 < a.toJoin.coord } := fun k ↦
      if hk : 0 < (u k).1.1.toJoin.coord then ⟨(u k).1.1, hk⟩ else ⟨z.1.1, hpos⟩
    have hq_lim : Tendsto q atTop (𝓝 ⟨z.1.1, hpos⟩) := tendsto_subtype_rng.mpr
      (((continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp
        hu).congr' (hpos_ev.mono fun k hk ↦ by dsimp [q]; rw [dite_eq_left hk]))
    have hp_lim := (upperHalfHomeomorph φ w).continuous.continuousAt.tendsto.comp hq_lim
    have hp_eq : upperHalfHomeomorph φ w ⟨z.1.1, hpos⟩ = (m.1, s) := by
      apply (upperHalfHomeomorph φ w).symm.injective
      rw [(upperHalfHomeomorph φ w).symm_apply_apply]
      exact Subtype.ext (hs.trans (coe_upperHalfHomeomorph_symm_apply φ w m.1 s).symm)
    rw [Function.comp_def, hp_eq] at hp_lim
    let pSeq : ℕ → ↥(Xᶜ) × Set.Ioc (0 : ℝ) 1 := fun k ↦
      (⟨(upperHalfHomeomorph φ w (q k)).1, fun hx ↦ by
        by_cases hk : 0 < (u k).1.1.toJoin.coord
        · have hq_k : q k = ⟨(u k).1.1, hk⟩ := dite_eq_left hk
          rw [hq_k] at hx; apply (u k).1.2
          have hm2 := (mkUpperAC_mem_fineShapeSub_iff φ w _
            (upperHalfHomeomorph φ w ⟨(u k).1.1, hk⟩).2).mpr hx
          rwa [← coe_upperHalfHomeomorph_symm_apply,
            congrArg Subtype.val ((upperHalfHomeomorph φ w).symm_apply_apply ⟨(u k).1.1, hk⟩)]
            at hm2
        · exact m.2 (by
            have hq_k : q k = ⟨z.1.1, hpos⟩ := dite_eq_right hk; rwa [hq_k, hp_eq] at hx)⟩,
        (upperHalfHomeomorph φ w (q k)).2)
    have hp_seq_lim : Tendsto pSeq atTop (𝓝 (m, s)) := by
      rw [nhds_prod_eq]
      exact (tendsto_subtype_rng.mpr (continuous_fst.continuousAt.tendsto.comp hp_lim)).prodMk
        (continuous_snd.continuousAt.tendsto.comp hp_lim)
    have hp_cyl : Tendsto (fun k ↦ MetrizableCylinder.cylOpen (graphMap φ) (pSeq k))
        atTop (𝓝 (MetrizableCylinder.mkCyl (f := graphMap φ) m s)) := by
      simpa only [Function.comp_def, MetrizableCylinder.cylOpen_apply] using
        (MetrizableCylinder.isOpenEmbedding_cylOpen
          (graphMap φ)).continuous.continuousAt.tendsto.comp hp_seq_lim
    refine hp_cyl.congr' (hpos_ev.mono fun k hk ↦ ?_)
    change MetrizableCylinder.cylOpen (graphMap φ) (pSeq k) = fromUpperNonnegFun φ w (u k)
    dsimp only [fromUpperNonnegFun, pSeq]; rw [dite_eq_left hk, MetrizableCylinder.cylOpen_apply]
    have hq_k : q k = ⟨(u k).1.1, hk⟩ := dite_eq_left hk
    exact congrArg₂ (fun x y ↦ MetrizableCylinder.mkCyl (f := graphMap φ) x y)
      (Subtype.ext (congrArg (fun a ↦ ((upperHalfHomeomorph φ w a).1)) hq_k))
      (congrArg (fun a ↦ ((upperHalfHomeomorph φ w a).2)) hq_k)
  · rw [mk_eq (Subtype.ext (ApproachingCylinder.ext (by
      change (toComplProdFun φ w _).1.toJoin = _; rw [toComplProdFun_mkBase, hp]))),
      MetrizableCylinder.tendsto_mkBase_iff_seq]
    rw [hp] at hzJ; have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp hzJ
    have hht0 : Tendsto (fun k ↦ ((f k).height : ℝ)) atTop (𝓝 0) := by
      simpa [hp] using hht
    have hlt1 := hht0.eventually (Iio_mem_nhds zero_lt_one)
    refine ⟨hht0, ?_⟩; rw [nhds_prod_eq, tendsto_prod_iff']
    have hp1 : Tendsto (fun k ↦ (MetrizableCylinder.proj (graphMap φ) (f k)).1) atTop (𝓝 p.1) :=
      tendsto_subtype_rng.mpr (hseq.2.1.congr' (hlt1.mono fun k hk ↦ by
        have hk2 := congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦ x.1.toJoin.leftProj p.1.1)
          (toComplProd_fromUpperNonnegFun φ w (u k))
        change (toComplProdFun φ w _).1.toJoin.leftProj p.1.1 = _ at hk2
        rw [(toComplProdFun_props φ w _).2.1 p.1.1 hk] at hk2; exact hk2.symm))
    refine ⟨hp1, tendsto_subtype_rng.mpr ?_⟩
    have hr_prop (k : ℕ) (hk1 : ((f k).height : ℝ) < 1) :
        (u k).1.1.toJoin.rightProj p.2.1 =
          if hpos : 0 < ((f k).height : ℝ) then
            (φ ⟨w.homotopy ((MetrizableCylinder.proj (graphMap φ) (f k)).1.1, (f k).height),
              w.notMem_of_pos _ _ hpos⟩).1
          else ((MetrizableCylinder.proj (graphMap φ) (f k)).2 : N) := by
      have hk2 := congrArg (fun x : ↥((fineShapeSub φ w)ᶜ) ↦ x.1.toJoin.rightProj p.2.1)
        (toComplProd_fromUpperNonnegFun φ w (u k))
      change (toComplProdFun φ w _).1.toJoin.rightProj p.2.1 = _ at hk2
      rw [(toComplProdFun_props φ w _).2.2 p.2.1 hk1] at hk2; exact hk2.symm
    by_cases hφp : (φ p.1 : N) = p.2.1
    · have hφ1 : Tendsto (fun k ↦ (φ (MetrizableCylinder.proj (graphMap φ) (f k)).1 : N))
          atTop (𝓝 p.2.1) := by
        have h := (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp hp1
        dsimp [Function.comp_apply] at h; rwa [hφp] at h
      refine (tendsto_ite_nhds (P := fun k ↦ 0 < ((f k).height : ℝ))
        hφ1 hseq.2.2).congr' (hlt1.mono fun k hk1 ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases hpos : 0 < ((f k).height : ℝ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]
        rcases MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase
            ((MetrizableCylinder.height_eq_zero_iff (f k)).not.mp (ne_of_gt hpos)) with
          ⟨m', s', hfk⟩
        have hfk' : fromUpperNonnegFun φ w (u k) = MetrizableCylinder.mkCyl m' s' := hfk
        rw [hfk, hfk', MetrizableCylinder.proj_mkCyl, graphMap_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h)), hr_prop k hk1,
          dite_eq_right hpos]
    · obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation hφp
      have hz_U := (tendsto_φ_push_zero φ w hp1 hht0).eventually (hU.mem_nhds hpU)
      have hr_V := hseq.2.2.eventually (hV.mem_nhds hpV)
      refine hseq.2.2.congr' ((hlt1.and (hz_U.and hr_V)).mono fun k ⟨hk1, hkU, hkV⟩ ↦ ?_)
      have hnpos : ¬ 0 < ((f k).height : ℝ) := fun hpos ↦ by
        have heq := hr_prop k hk1; rw [dite_eq_left hpos] at heq
        rw [dite_eq_left hpos, ← heq] at hkU; exact Set.disjoint_left.mp hUV hkU hkV
      have heq := hr_prop k hk1; rw [dite_eq_right hnpos] at heq; exact heq

private lemma toComplProd_coord_nonneg [MetrizableSpace M] [MetrizableSpace N]
    (c : MetrizableCylinder (graphMap φ)) :
    0 ≤ (toComplProd φ w c).1.toJoin.coord := by
  change 0 ≤ (toComplProdFun φ w c).1.toJoin.coord
  rw [(toComplProdFun_props φ w c).1]
  exact c.height.2.1

private noncomputable def toComplProdHomeomorph [MetrizableSpace M] [MetrizableSpace N] :
    MetrizableCylinder (graphMap φ) ≃ₜ
      { z : ↥((fineShapeSub φ w)ᶜ) // 0 ≤ z.1.toJoin.coord } where
  toFun c := ⟨toComplProd φ w c, toComplProd_coord_nonneg φ w c⟩
  invFun := fromUpperNonnegFun φ w
  left_inv _ := toComplProdFun_injective φ w (toComplProd_fromUpperNonnegFun φ w _)
  right_inv z := Subtype.ext (toComplProd_fromUpperNonnegFun φ w z)
  continuous_toFun := (toComplProd φ w).continuous.subtype_mk _
  continuous_invFun := continuous_fromUpperNonnegFun φ w

private noncomputable def closedGluingHomeomorph {Z L M₁ M₂ : Type*}
    [TopologicalSpace Z] [TopologicalSpace L] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (A B : Set Z) (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ)
    {i₁ : L → M₁} {i₂ : L → M₂} (e₁ : ↥A ≃ₜ M₁) (e₂ : ↥B ≃ₜ M₂) (eL : ↥(A ∩ B) ≃ₜ L)
    (h1 : ∀ x : ↥(A ∩ B), e₁ ⟨x.1, x.2.1⟩ = i₁ (eL x))
    (h2 : ∀ x : ↥(A ∩ B), e₂ ⟨x.1, x.2.2⟩ = i₂ (eL x)) : Z ≃ₜ ClosedGluing i₁ i₂ := by
  classical
  have hcov_mem (z : Z) : z ∈ A ∨ z ∈ B := by rw [← mem_union, hcov]; trivial
  let toFun : Z → ClosedGluing i₁ i₂ := fun z ↦
    if hz : z ∈ A then ClosedGluing.inl (e₁ ⟨z, hz⟩)
    else ClosedGluing.inr (e₂ ⟨z, (hcov_mem z).resolve_left hz⟩)
  have hto_A (z : Z) (hz : z ∈ A) : toFun z = ClosedGluing.inl (e₁ ⟨z, hz⟩) := dite_eq_left hz
  have hto_B (z : Z) (hz : z ∈ B) : toFun z = ClosedGluing.inr (e₂ ⟨z, hz⟩) := by
    dsimp [toFun]; by_cases hzA : z ∈ A
    · rw [dite_eq_left hzA, h1 ⟨z, hzA, hz⟩, h2 ⟨z, hzA, hz⟩, ClosedGluing.inl_apply_eq_inr_apply]
    · rw [dite_eq_right hzA]
  let f₁ : C(M₁, Z) := ⟨fun m ↦ (e₁.symm m).1, continuous_subtype_val.comp e₁.symm.continuous⟩
  let f₂ : C(M₂, Z) := ⟨fun m ↦ (e₂.symm m).1, continuous_subtype_val.comp e₂.symm.continuous⟩
  let invCont : C(ClosedGluing i₁ i₂, Z) := ClosedGluing.lift f₁ f₂ fun l ↦ by
    have hL1 : e₁.symm (i₁ l) = ⟨(eL.symm l).1, (eL.symm l).2.1⟩ :=
      e₁.injective (by rw [e₁.apply_symm_apply, h1 (eL.symm l), eL.apply_symm_apply])
    have hL2 : e₂.symm (i₂ l) = ⟨(eL.symm l).1, (eL.symm l).2.2⟩ :=
      e₂.injective (by rw [e₂.apply_symm_apply, h2 (eL.symm l), eL.apply_symm_apply])
    change (e₁.symm (i₁ l)).1 = (e₂.symm (i₂ l)).1; rw [hL1, hL2]
  refine ⟨⟨toFun, invCont, fun z ↦ ?_, fun q ↦ ?_⟩, ?_, invCont.continuous⟩
  · rcases hcov_mem z with hz | hz
    · rw [hto_A z hz]; dsimp only [invCont]; rw [ClosedGluing.lift_inl]; dsimp [f₁]
      rw [e₁.symm_apply_apply]
    · rw [hto_B z hz]; dsimp only [invCont]; rw [ClosedGluing.lift_inr]; dsimp [f₂]
      rw [e₂.symm_apply_apply]
  · induction q using ClosedGluing.ind with
    | h₁ m =>
      dsimp only [invCont]; rw [ClosedGluing.lift_inl]; dsimp [f₁]
      rw [hto_A _ (e₁.symm m).2, Subtype.coe_eta, e₁.apply_symm_apply]
    | h₂ m =>
      dsimp only [invCont]; rw [ClosedGluing.lift_inr]; dsimp [f₂]
      rw [hto_B _ (e₂.symm m).2, Subtype.coe_eta, e₂.apply_symm_apply]
  · rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · exact (ClosedGluing.continuous_inl.comp e₁.continuous).congr fun z ↦ (hto_A z.1 z.2).symm
    · exact (ClosedGluing.continuous_inr.comp e₂.continuous).congr fun z ↦ (hto_B z.1 z.2).symm

private lemma lowerComplHomeomorph_symm_mkTop [MetrizableSpace M] [MetrizableSpace N]
    (p : ↥(Xᶜ) × ↥(Yᶜ)) :
    ((lowerComplHomeomorph φ w).symm (MetrizableCylinder.mkTop p)).1 =
      ⟨mkLowerAC φ w p.1.1 ⟨0, by norm_num, le_rfl⟩ p.2.1 (Or.inl ⟨p.1.2, p.2.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w p.1 _ p.2⟩ := by
  let z : { z : ↥((fineShapeSub φ w)ᶜ) // z.1.toJoin.coord ≤ 0 } :=
    ⟨⟨mkLowerAC φ w p.1.1 ⟨0, by norm_num, le_rfl⟩ p.2.1 (Or.inl ⟨p.1.2, p.2.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w p.1 _ p.2⟩, by simp⟩
  suffices h : (lowerComplHomeomorph φ w).symm (MetrizableCylinder.mkTop p) = z from
    congrArg Subtype.val h
  apply (lowerComplHomeomorph φ w).injective; rw [(lowerComplHomeomorph φ w).apply_symm_apply]
  have htop : (lowerComplHomeomorph φ w) z =
      cylMinusUnionHomeomorph X Y ⟨z.1.1.toJoin, (mem_compl_nonpos_iff φ w).mp z.2⟩ := by
    dsimp [lowerComplHomeomorph]; rfl
  rw [htop, cylMinusUnionHomeomorph_apply_mid
      (m := p.1) (s := ⟨0, by norm_num, le_rfl⟩) (n := p.2) (toJoin_mkLowerAC _ _ _ _ _ _),
    MetrizableCylinder.mkCyl_of_eq_one p (by norm_num)]

/-- **Proposition 6.3(1b), product gluing** (`fSh_frac.tex:1626-1632`): $AC(\phi, H) \setminus
FC(\phi, H)$ is homeomorphic to $MC(p) \cup_{(M \setminus X) \times (N \setminus Y)} MC(q)$. -/
noncomputable def complHomeomorphGluingProd [MetrizableSpace M] [MetrizableSpace N] :
    ↥((fineShapeSub φ w)ᶜ) ≃ₜ
      ClosedGluing (MetrizableCylinder.mkBase (f := graphMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap)) :=
  let A : Set ↥((fineShapeSub φ w)ᶜ) := { z | 0 ≤ z.1.toJoin.coord }
  let B : Set ↥((fineShapeSub φ w)ᶜ) := { z | z.1.toJoin.coord ≤ 0 }
  have hc : Continuous (fun z : ↥((fineShapeSub φ w)ᶜ) ↦ z.1.toJoin.coord) :=
    MetrizableJoin.continuous_coord.comp
      (ApproachingCylinder.isEmbedding_toJoin.continuous.comp continuous_subtype_val)
  let fP : ↥(Xᶜ) × ↥(Yᶜ) → ↥((fineShapeSub φ w)ᶜ) := fun p ↦
    ((lowerComplHomeomorph φ w).symm (MetrizableCylinder.mkTop p)).1
  have hinter : A ∩ B = Set.range fP := by
    ext z; simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_range]
    refine ⟨?_, fun ⟨p, h⟩ ↦ by
      have hp : z = ⟨mkLowerAC φ w p.1.1 ⟨0, by norm_num, le_rfl⟩ p.2.1 (Or.inl ⟨p.1.2, p.2.2⟩),
          mem_compl_fineShapeSub_of_mkLower φ w p.1 _ p.2⟩ :=
        h.symm.trans (lowerComplHomeomorph_symm_mkTop φ w p)
      exact ⟨by simp [hp], by simp [hp]⟩⟩
    rintro ⟨h0, h1⟩; have hcoord0 : z.1.toJoin.coord = 0 := le_antisymm h1 h0
    rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, s, h⟩ | ⟨m, s, n, h⟩
    · exfalso; rw [h, MetrizableJoin.coord_left] at hcoord0; linarith
    · exfalso; rw [h, MetrizableJoin.coord_right] at hcoord0; linarith
    · exfalso; rw [h, MetrizableJoin.coord_mid] at hcoord0
      have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
      linarith
    · have hs0 : s = ⟨0, by norm_num, le_rfl⟩ := by
        rw [h, MetrizableJoin.coord_mid] at hcoord0; exact Subtype.ext hcoord0
      exact ⟨(m, n), (lowerComplHomeomorph_symm_mkTop φ w (m, n)).trans
        (Subtype.ext (ApproachingCylinder.ext (by rw [h, hs0, toJoin_mkLowerAC])))⟩
  have hfP_emb : IsEmbedding fP := IsEmbedding.subtypeVal.comp
    ((lowerComplHomeomorph φ w).symm.isEmbedding.comp
      MetrizableCylinder.isClosedEmbedding_mkTop.isEmbedding)
  let eL : ↥(A ∩ B) ≃ₜ ↥(Xᶜ) × ↥(Yᶜ) :=
    (Homeomorph.setCongr hinter).trans hfP_emb.toHomeomorph.symm
  closedGluingHomeomorph A B (isClosed_le continuous_const hc) (isClosed_le hc continuous_const)
    (Set.eq_univ_of_forall fun z ↦ le_total 0 z.1.toJoin.coord) (toComplProdHomeomorph φ w).symm
    (lowerComplHomeomorph φ w) eL
    (fun ⟨z, hzA, hzB⟩ ↦ by
      have hze : fP (eL ⟨z, hzA, hzB⟩) = z := congrArg Subtype.val
        (hfP_emb.toHomeomorph.apply_symm_apply ⟨z, hinter ▸ ⟨hzA, hzB⟩⟩)
      apply (toComplProdHomeomorph φ w).injective
      rw [(toComplProdHomeomorph φ w).apply_symm_apply]; apply Subtype.ext
      change z = toComplProd φ w (MetrizableCylinder.mkBase (eL ⟨z, hzA, hzB⟩))
      have hbase : toComplProd φ w (MetrizableCylinder.mkBase (eL ⟨z, hzA, hzB⟩)) =
          fP (eL ⟨z, hzA, hzB⟩) := by
        dsimp only [fP]; rw [lowerComplHomeomorph_symm_mkTop]; apply Subtype.ext
        apply ApproachingCylinder.ext; change (toComplProdFun φ w _).1.toJoin = _
        rw [toComplProdFun_mkBase, toJoin_mkLowerAC]
      rw [hbase]; exact hze.symm)
    (fun ⟨z, hzA, hzB⟩ ↦ by
      have hze : fP (eL ⟨z, hzA, hzB⟩) = z := congrArg Subtype.val
        (hfP_emb.toHomeomorph.apply_symm_apply ⟨z, hinter ▸ ⟨hzA, hzB⟩⟩)
      apply (lowerComplHomeomorph φ w).symm.injective
      rw [(lowerComplHomeomorph φ w).symm_apply_apply]; ext1; exact hze.symm)

private lemma closedGluingHomeomorph_symm_inl {Z L M₁ M₂ : Type*}
    [TopologicalSpace Z] [TopologicalSpace L] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (A B : Set Z) (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ)
    {i₁ : L → M₁} {i₂ : L → M₂} (e₁ : ↥A ≃ₜ M₁) (e₂ : ↥B ≃ₜ M₂) (eL : ↥(A ∩ B) ≃ₜ L)
    (h1 : ∀ x : ↥(A ∩ B), e₁ ⟨x.1, x.2.1⟩ = i₁ (eL x))
    (h2 : ∀ x : ↥(A ∩ B), e₂ ⟨x.1, x.2.2⟩ = i₂ (eL x)) (m : M₁) :
    ((closedGluingHomeomorph A B hA hB hcov e₁ e₂ eL h1 h2).symm (ClosedGluing.inl m)) =
      (e₁.symm m).1 := by
  classical
  apply (closedGluingHomeomorph A B hA hB hcov e₁ e₂ eL h1 h2).injective
  rw [Homeomorph.apply_symm_apply]; symm
  change (if hz : (e₁.symm m).1 ∈ A then ClosedGluing.inl (e₁ ⟨(e₁.symm m).1, hz⟩) else _) = _
  rw [dite_eq_left (e₁.symm m).2, Subtype.coe_eta, e₁.apply_symm_apply]

private lemma closedGluingHomeomorph_symm_inr {Z L M₁ M₂ : Type*}
    [TopologicalSpace Z] [TopologicalSpace L] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (A B : Set Z) (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ)
    {i₁ : L → M₁} {i₂ : L → M₂} (e₁ : ↥A ≃ₜ M₁) (e₂ : ↥B ≃ₜ M₂) (eL : ↥(A ∩ B) ≃ₜ L)
    (h1 : ∀ x : ↥(A ∩ B), e₁ ⟨x.1, x.2.1⟩ = i₁ (eL x))
    (h2 : ∀ x : ↥(A ∩ B), e₂ ⟨x.1, x.2.2⟩ = i₂ (eL x)) (m : M₂) :
    ((closedGluingHomeomorph A B hA hB hcov e₁ e₂ eL h1 h2).symm (ClosedGluing.inr m)) =
      (e₂.symm m).1 := by
  classical
  apply (closedGluingHomeomorph A B hA hB hcov e₁ e₂ eL h1 h2).injective
  rw [Homeomorph.apply_symm_apply]; symm
  change (if hz : (e₂.symm m).1 ∈ A then ClosedGluing.inl (e₁ ⟨(e₂.symm m).1, hz⟩)
    else ClosedGluing.inr (e₂ ⟨(e₂.symm m).1, _⟩)) = _
  by_cases hz : (e₂.symm m).1 ∈ A
  · rw [dite_eq_left hz, h1 ⟨_, hz, (e₂.symm m).2⟩, ClosedGluing.inl_apply_eq_inr_apply,
      ← h2 ⟨_, hz, (e₂.symm m).2⟩, Subtype.coe_eta, e₂.apply_symm_apply]
  · rw [dite_eq_right hz, Subtype.coe_eta, e₂.apply_symm_apply]

/-- Value of `(complHomeomorphGluingProd φ w).symm` on `ClosedGluing.inl (mkCyl m s)`. -/
@[simp] theorem complHomeomorphGluingProd_symm_inl_mkCyl [MetrizableSpace M] [MetrizableSpace N]
    (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    ((complHomeomorphGluingProd φ w).symm
      (ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s))).1 =
      mkUpperAC φ w m.1 s := by
  rw [complHomeomorphGluingProd, closedGluingHomeomorph_symm_inl]
  change (toComplProdFun φ w (MetrizableCylinder.mkCyl (f := graphMap φ) m s)).1 = _
  rw [toComplProdFun_mkCyl]

/-- Value of `(complHomeomorphGluingProd φ w).symm` on `ClosedGluing.inl (mkTop m)`. -/
@[simp] theorem complHomeomorphGluingProd_symm_inl_mkTop [MetrizableSpace M] [MetrizableSpace N]
    (m : ↥(Xᶜ)) :
    ((complHomeomorphGluingProd φ w).symm
      (ClosedGluing.inl (MetrizableCylinder.mkTop (f := graphMap φ) m))).1 =
      inclDomAC φ w m.1 := by
  rw [(MetrizableCylinder.mkCyl_of_eq_one m rfl :
    MetrizableCylinder.mkCyl m ⟨1, zero_lt_one, le_rfl⟩ = _).symm,
    complHomeomorphGluingProd_symm_inl_mkCyl, mkUpperAC_one]

private lemma complHomeomorphGluingProd_symm_inr_aux [MetrizableSpace M] [MetrizableSpace N]
    (d : MetrizableCylinder (sndComplMap (X := X) (Y := Y))) :
    ((complHomeomorphGluingProd φ w).symm (ClosedGluing.inr d)).1.toJoin =
      ((cylMinusUnionHomeomorph X Y).symm d).1 := by
  rw [complHomeomorphGluingProd, closedGluingHomeomorph_symm_inr]
  have happ := (lowerComplHomeomorph φ w).apply_symm_apply d
  have hsub : (cylMinusUnionHomeomorph X Y).symm ((lowerComplHomeomorph φ w)
      ((lowerComplHomeomorph φ w).symm d)) =
      ⟨((lowerComplHomeomorph φ w).symm d).1.1.toJoin,
        (mem_compl_nonpos_iff φ w).mp ((lowerComplHomeomorph φ w).symm d).2⟩ :=
    (cylMinusUnionHomeomorph X Y).left_inv _
  rw [happ] at hsub; exact (congrArg Subtype.val hsub).symm

/-- Value of `(complHomeomorphGluingProd φ w).symm` on `ClosedGluing.inr (mkCyl p s)`. -/
@[simp] theorem complHomeomorphGluingProd_symm_inr_mkCyl [MetrizableSpace M] [MetrizableSpace N]
    (p : ↥(Xᶜ) × ↥(Yᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    ((complHomeomorphGluingProd φ w).symm
      (ClosedGluing.inr (MetrizableCylinder.mkCyl (f := sndComplMap) p s))).1 =
      mkLowerAC φ w p.1.1 ⟨s.1 - 1, by linarith [(mem_Ioc.mp s.2).1],
        by linarith [(mem_Ioc.mp s.2).2]⟩ p.2.1 (Or.inl ⟨p.1.2, p.2.2⟩) := by
  apply ApproachingCylinder.ext
  rw [complHomeomorphGluingProd_symm_inr_aux, cylMinusUnionHomeomorph_symm_mkCyl,
    toJoin_mkLowerAC]

/-- Value of `(complHomeomorphGluingProd φ w).symm` on `ClosedGluing.inr (mkBase n)`. -/
@[simp] theorem complHomeomorphGluingProd_symm_inr_mkBase [MetrizableSpace M] [MetrizableSpace N]
    (n : ↥(Yᶜ)) :
    ((complHomeomorphGluingProd φ w).symm
      (ClosedGluing.inr (MetrizableCylinder.mkBase (f := sndComplMap) n))).1 =
      inclCodAC φ w n.1 := by
  apply ApproachingCylinder.ext
  rw [complHomeomorphGluingProd_symm_inr_aux, cylMinusUnionHomeomorph_symm_mkBase,
    toJoin_inclCodAC]

private noncomputable def gluingGraphEquivProd [MetrizableSpace M] [MetrizableSpace N] :
    ClosedGluing (MetrizableCylinder.mkBase (f := graphSubMap φ))
      (MetrizableCylinder.mkTop (f := sndComplMap) ∘ Subtype.val) ≃ₜ
    ClosedGluing (MetrizableCylinder.mkBase (f := graphMap φ))
      (MetrizableCylinder.mkTop (f := sndComplMap)) := by
  classical
  let inclRange : C(↥(Set.range (graphMap φ)), ↥(Xᶜ) × ↥(Yᶜ)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let hsq : inclRange.comp (graphSubMap φ) = (graphMap φ).comp (ContinuousMap.id ↥(Xᶜ)) := by
    ext m
    · simp [inclRange]
    · simp [inclRange]
  let mapCyl := MetrizableCylinder.map (ContinuousMap.id ↥(Xᶜ)) inclRange hsq
  have hmap_emb : IsClosedEmbedding mapCyl := MetrizableCylinder.isClosedEmbedding_map
    hsq IsClosedEmbedding.id (isClosed_range_graphMap φ).isClosedEmbedding_subtypeVal
  let f₁_α : C(MetrizableCylinder (graphSubMap φ),
      ClosedGluing (MetrizableCylinder.mkBase (f := graphMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap))) :=
    ⟨ClosedGluing.inl ∘ mapCyl, ClosedGluing.continuous_inl.comp mapCyl.continuous⟩
  let hα_eq : ∀ g, f₁_α (MetrizableCylinder.mkBase g) =
      ClosedGluing.inr (MetrizableCylinder.mkTop g.1) := fun g ↦ by
    change ClosedGluing.inl (mapCyl (MetrizableCylinder.mkBase g)) = _
    rw [MetrizableCylinder.map_mkBase, ClosedGluing.inl_apply_eq_inr_apply]; rfl
  let α := ClosedGluing.lift f₁_α ⟨ClosedGluing.inr, ClosedGluing.continuous_inr⟩ hα_eq
  let β_left : MetrizableCylinder (graphMap φ) →
      ClosedGluing (MetrizableCylinder.mkBase (f := graphSubMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap) ∘ Subtype.val) := fun c ↦
    if hc : c ∈ Set.range mapCyl then ClosedGluing.inl (Classical.choose hc)
    else ClosedGluing.inr (MetrizableCylinder.mkTop (MetrizableCylinder.proj (graphMap φ) c))
  have hβ_map (c₀ : MetrizableCylinder (graphSubMap φ)) :
      β_left (mapCyl c₀) = ClosedGluing.inl c₀ := by
    have hc : mapCyl c₀ ∈ Set.range mapCyl := ⟨c₀, rfl⟩
    dsimp [β_left]; rw [dite_eq_left hc, hmap_emb.injective (Classical.choose_spec hc)]
  have hβ_base (p : ↥(Xᶜ) × ↥(Yᶜ)) :
      β_left (MetrizableCylinder.mkBase p) = ClosedGluing.inr (MetrizableCylinder.mkTop p) := by
    by_cases hc : MetrizableCylinder.mkBase (f := graphMap φ) p ∈ Set.range mapCyl
    · rcases hc with ⟨c₀, hc₀⟩; induction c₀ using MetrizableCylinder.ind with
      | cyl _ _ =>
        exfalso; dsimp [mapCyl] at hc₀; rw [MetrizableCylinder.map_mkCyl] at hc₀
        exact MetrizableCylinder.mkCyl_ne_mkBase _ _ _ hc₀
      | base g =>
        have hg : g.1 = p := MetrizableCylinder.mkBase_inj.mp (by
          dsimp [mapCyl] at hc₀; rwa [MetrizableCylinder.map_mkBase] at hc₀)
        rw [← hc₀, hβ_map]; change ClosedGluing.inl (MetrizableCylinder.mkBase g) = _
        rw [ClosedGluing.inl_apply_eq_inr_apply]; simp [hg]
    · dsimp [β_left]; rw [dite_eq_right hc, MetrizableCylinder.proj_mkBase]
  have hβ_cont : Continuous β_left := by
    rw [← continuousOn_univ]
    have hcov : Set.range mapCyl ∪ Set.range (MetrizableCylinder.mkBase (f := graphMap φ)) =
        Set.univ := Set.eq_univ_of_forall fun c ↦ by
      induction c using MetrizableCylinder.ind with
      | cyl m s =>
        exact Or.inl ⟨MetrizableCylinder.mkCyl m s, by
          dsimp [mapCyl]; rw [MetrizableCylinder.map_mkCyl]; rfl⟩
      | base p => exact Or.inr ⟨p, rfl⟩
    rw [← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hmap_emb.isClosed_range
      MetrizableCylinder.isClosedEmbedding_mkBase.isClosed_range <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · have h_eq : (Set.range mapCyl).domRestrict β_left =
          ClosedGluing.inl ∘ hmap_emb.isEmbedding.toHomeomorph.symm := by
        ext ⟨c, c₀, hc⟩; subst hc; dsimp [Set.domRestrict, Function.comp_apply]
        have hs : hmap_emb.isEmbedding.toHomeomorph.symm ⟨mapCyl c₀, ⟨c₀, rfl⟩⟩ = c₀ :=
          hmap_emb.isEmbedding.toHomeomorph.symm_apply_apply c₀
        exact (hβ_map c₀).trans (congrArg ClosedGluing.inl hs.symm)
      rw [h_eq]; exact ClosedGluing.continuous_inl.comp
        hmap_emb.isEmbedding.toHomeomorph.symm.continuous
    · have h_eq : (Set.range (MetrizableCylinder.mkBase (f := graphMap φ))).domRestrict β_left =
          fun x ↦ ClosedGluing.inr
            (MetrizableCylinder.mkTop (MetrizableCylinder.proj (graphMap φ) x.1)) := by
        ext ⟨c, p, hp⟩; subst hp; dsimp [Set.domRestrict]
        rw [hβ_base, MetrizableCylinder.proj_mkBase]
      rw [h_eq]; exact ClosedGluing.continuous_inr.comp
        (MetrizableCylinder.isClosedEmbedding_mkTop.continuous.comp
          ((MetrizableCylinder.proj (graphMap φ)).continuous.comp continuous_subtype_val))
  let β := ClosedGluing.lift ⟨β_left, hβ_cont⟩
    ⟨ClosedGluing.inr, ClosedGluing.continuous_inr⟩ hβ_base
  refine ⟨⟨α, β, fun q ↦ ?_, fun q ↦ ?_⟩, α.continuous, β.continuous⟩
  · induction q using ClosedGluing.ind with
    | h₁ c₀ =>
      exact (congrArg β (ClosedGluing.lift_inl _ _ hα_eq c₀)).trans
        ((ClosedGluing.lift_inl _ _ hβ_base (mapCyl c₀)).trans (hβ_map c₀))
    | h₂ d =>
      exact (congrArg β (ClosedGluing.lift_inr _ _ hα_eq d)).trans
        (ClosedGluing.lift_inr _ _ hβ_base d)
  · induction q using ClosedGluing.ind with
    | h₁ c => induction c using MetrizableCylinder.ind with
      | cyl m s =>
        have hc : MetrizableCylinder.mkCyl (f := graphMap φ) m s =
            mapCyl (MetrizableCylinder.mkCyl m s) := by
          dsimp [mapCyl]; rw [MetrizableCylinder.map_mkCyl]; rfl
        have hstep : β (ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s)) =
            ClosedGluing.inl (MetrizableCylinder.mkCyl m s) := by
          rw [ClosedGluing.lift_inl]; change β_left _ = _; rw [hc, hβ_map]
        rw [hstep, ClosedGluing.lift_inl]; change ClosedGluing.inl (mapCyl _) = _; rw [← hc]
      | base p =>
        have hstep : β (ClosedGluing.inl (MetrizableCylinder.mkBase (f := graphMap φ) p)) =
            ClosedGluing.inr (MetrizableCylinder.mkTop p) := by
          rw [ClosedGluing.lift_inl]; exact hβ_base p
        rw [hstep, ClosedGluing.lift_inr]; change ClosedGluing.inr _ = _
        rw [← ClosedGluing.inl_apply_eq_inr_apply]
    | h₂ d =>
      exact (congrArg α (ClosedGluing.lift_inr _ _ hβ_base d)).trans
        (ClosedGluing.lift_inr _ _ hα_eq d)

/-- **Proposition 6.3(1b), graph gluing** (`fSh_frac.tex:1626-1632`): $AC(\phi, H) \setminus
FC(\phi, H)$ is homeomorphic to $MC(p_\Gamma) \cup_{\Gamma_\phi} MC(q)$ along closed
embeddings into both cylinders. -/
noncomputable def complHomeomorphGluingGraph [MetrizableSpace M] [MetrizableSpace N] :
    ↥((fineShapeSub φ w)ᶜ) ≃ₜ
      ClosedGluing (MetrizableCylinder.mkBase (f := graphSubMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap) ∘ Subtype.val) :=
  (complHomeomorphGluingProd φ w).trans (gluingGraphEquivProd φ).symm

/-- **Hybrid-gluing counterexample** (`fSh_frac.tex:1626-1632`): gluing $MC(p)$ and $MC(q)$ along
the graph $\Gamma_\phi$ (`Set.range (graphMap φ)`) rather than along all of
$(M \setminus X) \times (N \setminus Y)$ fails in general to be homeomorphic to
$AC(\phi, H) \setminus FC(\phi, H)$. -/
theorem hybrid_gluing_not_homeomorph_compl :
    let M := unitInterval
    let X : Set M := {0}
    let N := Bool × unitInterval
    let Y : Set N := Set.univ ×ˢ {0}
    let φ : C(↥(Xᶜ), ↥(Yᶜ)) :=
      ⟨fun m ↦ ⟨(false, m.1), fun h ↦ m.2 h.2⟩,
        (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    let w : AdditiveNegligibleWitness X :=
      AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible
        isAdditiveDeformationNegligible_singleton_zero_unitInterval
    IsEmpty (↥((fineShapeSub φ w)ᶜ) ≃ₜ
      ClosedGluing
        (fun g : ↥(Set.range (graphMap φ)) ↦ MetrizableCylinder.mkBase (f := graphMap φ) g.1)
        (fun g : ↥(Set.range (graphMap φ)) ↦
          MetrizableCylinder.mkTop (f := sndComplMap) g.1)) := by
  intro M X N Y φ w; refine ⟨fun e ↦ ?_⟩
  let f₁ : C(MetrizableCylinder (graphMap φ), Fin 3) :=
    ⟨fun c ↦ if (MetrizableCylinder.proj (graphMap φ) c).2.1.1 then 0 else 2,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (0 : Fin 3) else 2)).comp
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
          (MetrizableCylinder.proj (graphMap φ)).continuous)))⟩
  let f₂ : C(MetrizableCylinder (sndComplMap (X := X) (Y := Y)), Fin 3) :=
    ⟨fun c ↦ if (MetrizableCylinder.proj sndComplMap c).1.1 then 1 else 2,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : Fin 3) else 2)).comp
        (continuous_fst.comp (continuous_subtype_val.comp
          (MetrizableCylinder.proj sndComplMap).continuous))⟩
  let F := ClosedGluing.lift
    (i₁ := fun g : ↥(Set.range (graphMap φ)) ↦ MetrizableCylinder.mkBase (f := graphMap φ) g.1)
    (i₂ := fun g : ↥(Set.range (graphMap φ)) ↦ MetrizableCylinder.mkTop (f := sndComplMap) g.1)
    f₁ f₂ fun g ↦ by
      rcases g.2 with ⟨m, hm⟩
      have hg2 : g.1.2.1.1 = false := by rw [← hm, graphMap_apply]; rfl
      dsimp [f₁, f₂]
      rw [MetrizableCylinder.proj_mkBase, MetrizableCylinder.proj_mkTop, sndComplMap_apply, hg2]
      rfl
  let g : ↥((fineShapeSub φ w)ᶜ) → Fin 3 := F ∘ e
  have hg_cont : Continuous g := F.continuous.comp e.continuous
  let m₀ : ↥(Xᶜ) := ⟨1, by simp [X]⟩
  let pF : ↥(Xᶜ) × ↥(Yᶜ) := (m₀, ⟨(false, 1), fun h ↦ one_ne_zero (mem_singleton_iff.mp h.2)⟩)
  let pT : ↥(Xᶜ) × ↥(Yᶜ) := (m₀, ⟨(true, 1), fun h ↦ one_ne_zero (mem_singleton_iff.mp h.2)⟩)
  let z₀ := e.symm (ClosedGluing.inl (MetrizableCylinder.mkBase pT))
  let z₁ := e.symm (ClosedGluing.inr (MetrizableCylinder.mkTop pT))
  let z₂ := e.symm (ClosedGluing.inl (MetrizableCylinder.mkBase pF))
  have hz0 : g z₀ = 0 := by
    dsimp [g, z₀]; rw [e.apply_symm_apply, ClosedGluing.lift_inl]; dsimp [f₁]
    rw [MetrizableCylinder.proj_mkBase]; rfl
  have hz1 : g z₁ = 1 := by
    dsimp [g, z₁]; rw [e.apply_symm_apply, ClosedGluing.lift_inr]; dsimp [f₂]
    rw [MetrizableCylinder.proj_mkTop]; rfl
  have hz2 : g z₂ = 2 := by
    dsimp [g, z₂]; rw [e.apply_symm_apply, ClosedGluing.lift_inl]; dsimp [f₁]
    rw [MetrizableCylinder.proj_mkBase]; rfl
  let eProd := complHomeomorphGluingProd φ w
  let S (b : Bool) : Set ↥((fineShapeSub φ w)ᶜ) := eProd ⁻¹' (ClosedGluing.inr ''
    { c : MetrizableCylinder (sndComplMap (X := X) (Y := Y)) |
      (MetrizableCylinder.proj sndComplMap c).1.1 = b })
  let S_up : Set ↥((fineShapeSub φ w)ᶜ) := (fun p : ↥(Xᶜ) × unitInterval ↦
    eProd.symm (ClosedGluing.inl (MetrizableCylinder.mkPair p.1 p.2))) '' Set.univ
  let eIoc : Set.Ioc (0 : ℝ) 1 ≃ₜ ↥(Xᶜ) :=
    { toFun := fun s ↦ ⟨⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩,
        fun h ↦ (mem_Ioc.mp s.2).1.ne' (congrArg Subtype.val h)⟩
      invFun := fun m ↦
        ⟨m.1.1, lt_of_le_of_ne m.1.2.1 (fun h ↦ m.2 (Subtype.ext h.symm)), m.1.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have h_Ioc_pre : _root_.IsPreconnected (Set.univ : Set (Set.Ioc (0 : ℝ) 1)) :=
    IsInducing.subtypeVal.isPreconnected_image.mp
      (by rw [Set.image_univ, Subtype.range_coe]; exact isPreconnected_Ioc)
  have h_Icc_pre : _root_.IsPreconnected (Set.univ : Set unitInterval) :=
    IsInducing.subtypeVal.isPreconnected_image.mp
      (by rw [Set.image_univ, Subtype.range_coe]; exact isPreconnected_Icc)
  have hXc : _root_.IsPreconnected (Set.univ : Set ↥(Xᶜ)) := by
    rw [← eIoc.surjective.range_eq, ← Set.image_univ]
    exact h_Ioc_pre.image _ eIoc.continuous.continuousOn
  have hS_pre (b : Bool) : _root_.IsPreconnected (S b) := by
    let inclB_snd : C(Set.Ioc (0 : ℝ) 1, ↥(Yᶜ)) :=
      ⟨fun s ↦ ⟨(b, (eIoc s).1), fun h ↦ (eIoc s).2 h.2⟩,
        ((continuous_const (y := b)).prodMk
          (continuous_subtype_val.comp eIoc.continuous)).subtype_mk _⟩
    let inclB := (ContinuousMap.id ↥(Xᶜ)).prodMap inclB_snd
    let mapB : (↥(Xᶜ) × Set.Ioc (0 : ℝ) 1) × unitInterval → ↥((fineShapeSub φ w)ᶜ) := fun q ↦
      eProd.symm (ClosedGluing.inr (MetrizableCylinder.mkPair (inclB q.1) q.2))
    have hSb_eq : S b = mapB '' Set.univ := by
      ext z; simp only [S, mapB, mem_preimage, mem_image, mem_ofPred_eq, mem_univ, true_and]
      refine ⟨?_, fun ⟨⟨p, t⟩, h⟩ ↦ h ▸ ⟨MetrizableCylinder.mkPair (inclB p) t,
        by rw [MetrizableCylinder.proj_mkPair, sndComplMap_apply]; rfl,
        (eProd.apply_symm_apply _).symm⟩⟩
      rintro ⟨c, hc, hcz⟩
      have hz : z = eProd.symm (ClosedGluing.inr c) :=
        eProd.injective (by rw [eProd.apply_symm_apply, hcz])
      induction c using MetrizableCylinder.ind with
      | cyl pk sk =>
        rw [MetrizableCylinder.proj_mkCyl, sndComplMap_apply] at hc
        refine ⟨((pk.1, eIoc.symm ⟨pk.2.1.2, fun h ↦ pk.2.2 ⟨trivial, h⟩⟩), iocPosToIcc sk), ?_⟩
        have hpk : inclB (pk.1, eIoc.symm ⟨pk.2.1.2, fun h ↦ pk.2.2 ⟨trivial, h⟩⟩) = pk :=
          Prod.ext rfl (Subtype.ext (Prod.ext hc.symm rfl))
        change eProd.symm (ClosedGluing.inr (MetrizableCylinder.mkPair (inclB _) _)) = z
        rw [hpk, MetrizableCylinder.mkPair_of_pos _ (mem_Ioc.mp sk.2).1,
          show (⟨(iocPosToIcc sk : ℝ), (mem_Ioc.mp sk.2).1, (iocPosToIcc sk).2.2⟩ :
            Set.Ioc (0 : ℝ) 1) = sk from Subtype.ext rfl, ← hz]
      | base nk =>
        rw [MetrizableCylinder.proj_mkBase] at hc
        refine ⟨((m₀, eIoc.symm ⟨nk.1.2, fun h ↦ nk.2 ⟨trivial, h⟩⟩), 0), ?_⟩
        have hnk : (inclB (m₀, eIoc.symm ⟨nk.1.2, fun h ↦ nk.2 ⟨trivial, h⟩⟩)).2 = nk :=
          Subtype.ext (Prod.ext hc.symm rfl)
        dsimp only; rw [MetrizableCylinder.mkPair_zero, sndComplMap_apply, hnk, ← hz]
    rw [hSb_eq]
    exact (by simpa [Set.univ_prod_univ] using (hXc.prod h_Ioc_pre).prod h_Icc_pre :
      _root_.IsPreconnected (Set.univ : Set ((↥(Xᶜ) × Set.Ioc (0 : ℝ) 1) × unitInterval))).image
      mapB (eProd.symm.continuous.comp (ClosedGluing.continuous_inr.comp
        (MetrizableCylinder.continuous_mkPair.comp
          ((inclB.continuous.comp continuous_fst).prodMk continuous_snd)))).continuousOn
  have hSup_pre : _root_.IsPreconnected S_up :=
    (by simpa [Set.univ_prod_univ] using hXc.prod h_Icc_pre :
      _root_.IsPreconnected (Set.univ : Set (↥(Xᶜ) × unitInterval))).image _
      (eProd.symm.continuous.comp
        (ClosedGluing.continuous_inl.comp MetrizableCylinder.continuous_mkPair)).continuousOn
  let q_join := eProd.symm (ClosedGluing.inl (MetrizableCylinder.mkBase (graphMap φ m₀)))
  let P₀ : Set ↥((fineShapeSub φ w)ᶜ) := S false ∪ S_up
  have hP₀_pre : _root_.IsPreconnected P₀ := (hS_pre false).union q_join
    ⟨MetrizableCylinder.mkTop (graphMap φ m₀),
      by change (MetrizableCylinder.proj sndComplMap
            (MetrizableCylinder.mkTop (graphMap φ m₀))).1.1 = false
         rw [MetrizableCylinder.proj_mkTop, sndComplMap_apply, graphMap_apply]; rfl,
      by dsimp [q_join]; rw [eProd.apply_symm_apply, ClosedGluing.inl_apply_eq_inr_apply]⟩
    ⟨(m₀, 0), mem_univ _, by dsimp only; rw [MetrizableCylinder.mkPair_zero]⟩ hSup_pre
  have hz_mem (z : ↥((fineShapeSub φ w)ᶜ)) : z ∈ P₀ ∨ z ∈ S true := by
    have hq_mem : (∃ c, eProd z = ClosedGluing.inl c) ∨ (∃ c, eProd z = ClosedGluing.inr c) :=
      ClosedGluing.ind (fun c ↦ Or.inl ⟨c, rfl⟩) (fun c ↦ Or.inr ⟨c, rfl⟩) (eProd z)
    rcases hq_mem with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hz : z = eProd.symm (ClosedGluing.inl c) :=
        eProd.injective (by rw [eProd.apply_symm_apply, hc])
      induction c using MetrizableCylinder.ind with
      | cyl m s =>
        refine Or.inl (Or.inr ⟨(m, iocPosToIcc s), mem_univ _, ?_⟩)
        change eProd.symm (ClosedGluing.inl (MetrizableCylinder.mkPair m (iocPosToIcc s))) = z
        rw [MetrizableCylinder.mkPair_of_pos _ (mem_Ioc.mp s.2).1,
          show (⟨(iocPosToIcc s : ℝ), (mem_Ioc.mp s.2).1, (iocPosToIcc s).2.2⟩ :
            Set.Ioc (0 : ℝ) 1) = s from Subtype.ext rfl, ← hz]
      | base p =>
        have hz' : ClosedGluing.inr (MetrizableCylinder.mkTop p) = eProd z := by
          rw [hc, ClosedGluing.inl_apply_eq_inr_apply]
        cases hp : p.2.1.1
        · exact Or.inl (Or.inl ⟨MetrizableCylinder.mkTop p, by
            change (MetrizableCylinder.proj sndComplMap (MetrizableCylinder.mkTop p)).1.1 = false
            rw [MetrizableCylinder.proj_mkTop, sndComplMap_apply]; exact hp, hz'⟩)
        · exact Or.inr ⟨MetrizableCylinder.mkTop p, by
            change (MetrizableCylinder.proj sndComplMap (MetrizableCylinder.mkTop p)).1.1 = true
            rw [MetrizableCylinder.proj_mkTop, sndComplMap_apply]; exact hp, hz'⟩
    · cases hb : (MetrizableCylinder.proj sndComplMap c).1.1
      · exact Or.inl (Or.inl ⟨c, hb, hc.symm⟩)
      · exact Or.inr ⟨c, hb, hc.symm⟩
  have hne {x y} (hxy : g x ≠ g y) (hx : x ∈ P₀) (hy : y ∈ P₀) : False :=
    hxy (hP₀_pre.constant hg_cont.continuousOn hx hy)
  have hne₁ {x y} (hxy : g x ≠ g y) (hx : x ∈ S true) (hy : y ∈ S true) : False :=
    hxy ((hS_pre true).constant hg_cont.continuousOn hx hy)
  have h01 : g z₀ ≠ g z₁ := by rw [hz0, hz1]; decide
  have h02 : g z₀ ≠ g z₂ := by rw [hz0, hz2]; decide
  have h12 : g z₁ ≠ g z₂ := by rw [hz1, hz2]; decide
  rcases hz_mem z₀ with h0 | h0 <;> rcases hz_mem z₁ with h1 | h1 <;>
    rcases hz_mem z₂ with h2 | h2
  all_goals first
    | exact hne h01 h0 h1 | exact hne h02 h0 h2 | exact hne h12 h1 h2
    | exact hne₁ h01 h0 h1 | exact hne₁ h02 h0 h2 | exact hne₁ h12 h1 h2

end Prop62Part1Gluing

end Papers.arxiv_2311_11624
