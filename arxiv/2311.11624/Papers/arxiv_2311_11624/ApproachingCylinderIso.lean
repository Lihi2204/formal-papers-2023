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
public import Papers.arxiv_2311_11624.ApproachingCylinderProps
public import Papers.arxiv_2311_11624.FineShape

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Independence of Homotopy Witness and AR Property of Cylinders (Proposition 6.3(3)–(4))

Formalization of Proposition 6.3(3)–(4) of Vladislav Zemlyanoy, *Fine
shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex:1638-1643, 1718-1746`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `approachingCylinderObj`: bundle `(AC(φ, w), FC(φ, w))` as an object of `ApproachingCat`.
- **Proposition 6.3(3)**: `approachingCylinderHomeomorphCompl`,
  `isApproachingMap_approachingCylinderCompl`, and `approachingCylinderIso` in `ApproachingCat`.
- **Proposition 6.3(4)**: `isAbsoluteRetract_approachingCylinder` and `fineShapeCylinderIso` in
  `FineShapeCat`.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. Approaching Category Object and Independence of Witness (Proposition 6.3(3)) -/

section Prop62Part3

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

/-- Bundle `(AC(φ, w), FC(φ, w))` as an object of `ApproachingCat`. -/
noncomputable def approachingCylinderObj {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : ApproachingCat.{u} where
  ambient := ApproachingCylinder φ.toContinuousMap w
  sub := fineShapeSub φ.toContinuousMap w
  negligible := isDeformationNegligible_fineShapeSub φ.toContinuousMap w B.negligible

/-- Unapplied definitional equation for `approachingCylinderObj`. -/
theorem approachingCylinderObj_def {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) :
    approachingCylinderObj φ w =
      ⟨ApproachingCylinder φ.toContinuousMap w, fineShapeSub φ.toContinuousMap w,
        isDeformationNegligible_fineShapeSub φ.toContinuousMap w B.negligible⟩ := by rfl

/-- Canonical homeomorphism $AC(\phi, H_1) \setminus FC(\phi, H_1) \simeq_t
AC(\phi, H_2) \setminus FC(\phi, H_2)$ (`fSh_frac.tex:1638-1639, 1721-1722`) obtained from the
product gluing representations of Proposition 6.3(1b). -/
noncomputable def approachingCylinderHomeomorphCompl [MetrizableSpace M] [MetrizableSpace N]
    (w₁ w₂ : AdditiveNegligibleWitness X) :
    ↥((fineShapeSub φ w₁)ᶜ) ≃ₜ ↥((fineShapeSub φ w₂)ᶜ) :=
  (complHomeomorphGluingProd φ w₁).trans (complHomeomorphGluingProd φ w₂).symm

/-- `inclCodAC` lands outside `fineShapeSub φ w` whenever `n ∉ Y`. -/
theorem mem_compl_fineShapeSub_of_inclCodAC [MetrizableSpace M] [MetrizableSpace N]
    (w : AdditiveNegligibleWitness X) {n : N} (hn : n ∈ Yᶜ) :
    inclCodAC φ w n ∈ (fineShapeSub φ w)ᶜ :=
  (mem_compl_fineShapeSub_iff φ w).mpr (Or.inr (Or.inl ⟨n, hn, toJoin_inclCodAC φ w n⟩))

/-- On `M \ X`, `approachingCylinderHomeomorphCompl φ w₁ w₂` commutes with `inclDomAC`. -/
@[simp] theorem approachingCylinderHomeomorphCompl_inclDomAC [MetrizableSpace M]
    [MetrizableSpace N] (w₁ w₂ : AdditiveNegligibleWitness X) (m : ↥(Xᶜ)) :
    approachingCylinderHomeomorphCompl φ w₁ w₂
        ⟨inclDomAC φ w₁ m.1, mem_compl_fineShapeSub_of_inclDomAC φ w₁ m.2⟩ =
      ⟨inclDomAC φ w₂ m.1, mem_compl_fineShapeSub_of_inclDomAC φ w₂ m.2⟩ := by
  change (complHomeomorphGluingProd φ w₂).symm (complHomeomorphGluingProd φ w₁
      ⟨inclDomAC φ w₁ m.1, mem_compl_fineShapeSub_of_inclDomAC φ w₁ m.2⟩) = _
  have h1 : complHomeomorphGluingProd φ w₁
      ⟨inclDomAC φ w₁ m.1, mem_compl_fineShapeSub_of_inclDomAC φ w₁ m.2⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkTop (f := graphMap φ) m) := by
    apply (complHomeomorphGluingProd φ w₁).symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkTop φ w₁ m).symm
  rw [h1]
  exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkTop φ w₂ m)

/-- On `N \ Y`, `approachingCylinderHomeomorphCompl φ w₁ w₂` commutes with `inclCodAC`. -/
@[simp] theorem approachingCylinderHomeomorphCompl_inclCodAC [MetrizableSpace M]
    [MetrizableSpace N] (w₁ w₂ : AdditiveNegligibleWitness X) (n : ↥(Yᶜ)) :
    approachingCylinderHomeomorphCompl φ w₁ w₂
        ⟨inclCodAC φ w₁ n.1, mem_compl_fineShapeSub_of_inclCodAC φ w₁ n.2⟩ =
      ⟨inclCodAC φ w₂ n.1, mem_compl_fineShapeSub_of_inclCodAC φ w₂ n.2⟩ := by
  change (complHomeomorphGluingProd φ w₂).symm (complHomeomorphGluingProd φ w₁
      ⟨inclCodAC φ w₁ n.1, mem_compl_fineShapeSub_of_inclCodAC φ w₁ n.2⟩) = _
  have h1 : complHomeomorphGluingProd φ w₁
      ⟨inclCodAC φ w₁ n.1, mem_compl_fineShapeSub_of_inclCodAC φ w₁ n.2⟩ =
      ClosedGluing.inr (MetrizableCylinder.mkBase (f := sndComplMap) n) := by
    apply (complHomeomorphGluingProd φ w₁).symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w₁ n).symm
  rw [h1]
  exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w₂ n)

/-- Symmetry of `approachingCylinderHomeomorphCompl` under `.symm`. -/
@[simp] theorem approachingCylinderHomeomorphCompl_symm [MetrizableSpace M] [MetrizableSpace N]
    (w₁ w₂ : AdditiveNegligibleWitness X) :
    (approachingCylinderHomeomorphCompl φ w₁ w₂).symm =
      approachingCylinderHomeomorphCompl φ w₂ w₁ := by
  ext z; rfl

private lemma approachingCylinderHomeomorphCompl_mkUpper_of_lt [MetrizableSpace M]
    [MetrizableSpace N] (w₁ w₂ : AdditiveNegligibleWitness X) (m : ↥(Xᶜ))
    (s : Set.Ioc (0 : ℝ) 1) :
    (approachingCylinderHomeomorphCompl φ w₁ w₂
      ⟨mkUpperAC φ w₁ m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w₁⟩).1 =
      mkUpperAC φ w₂ m.1 s := by
  change ((complHomeomorphGluingProd φ w₂).symm (complHomeomorphGluingProd φ w₁
      ⟨mkUpperAC φ w₁ m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w₁⟩)).1 = _
  have h1 : complHomeomorphGluingProd φ w₁
      ⟨mkUpperAC φ w₁ m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w₁⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s) := by
    apply (complHomeomorphGluingProd φ w₁).symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkCyl φ w₁ m s).symm
  rw [h1]
  exact complHomeomorphGluingProd_symm_inl_mkCyl φ w₂ m s

private lemma approachingCylinderHomeomorphCompl_mkLower [MetrizableSpace M] [MetrizableSpace N]
    (w₁ w₂ : AdditiveNegligibleWitness X) (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)) :
    (approachingCylinderHomeomorphCompl φ w₁ w₂
      ⟨mkLowerAC φ w₁ m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w₁ m s n⟩).1 =
      mkLowerAC φ w₂ m.1 s n.1 (Or.inl ⟨m.2, n.2⟩) := by
  change ((complHomeomorphGluingProd φ w₂).symm (complHomeomorphGluingProd φ w₁
      ⟨mkLowerAC φ w₁ m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w₁ m s n⟩)).1 = _
  let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1],
    by linarith [(mem_Ioc.mp s.2).2]⟩
  have h1 : complHomeomorphGluingProd φ w₁
      ⟨mkLowerAC φ w₁ m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w₁ m s n⟩ =
      ClosedGluing.inr (MetrizableCylinder.mkCyl (f := sndComplMap) (m, n) s') := by
    apply (complHomeomorphGluingProd φ w₁).symm.injective
    rw [Homeomorph.symm_apply_apply]
    refine Subtype.ext (ApproachingCylinder.ext ?_)
    rw [complHomeomorphGluingProd_symm_inr_mkCyl, toJoin_mkLowerAC, toJoin_mkLowerAC]
    congr 1; exact Subtype.ext (by dsimp [s']; ring)
  rw [h1, complHomeomorphGluingProd_symm_inr_mkCyl]
  apply ApproachingCylinder.ext
  rw [toJoin_mkLowerAC, toJoin_mkLowerAC]
  congr 1; exact Subtype.ext (by dsimp [s']; ring)

private lemma approachingCylinderHomeomorphCompl_coord_nonpos_eq [MetrizableSpace M]
    [MetrizableSpace N] (w₁ w₂ : AdditiveNegligibleWitness X)
    {z : ↥((fineShapeSub φ w₁)ᶜ)} (hz : z.1.toJoin.coord ≤ 0) :
    (approachingCylinderHomeomorphCompl φ w₁ w₂ z).1.toJoin = z.1.toJoin := by
  rcases (mem_compl_fineShapeSub_iff φ w₁).mp z.2 with
    ⟨_, _, h⟩ | ⟨n, hn, h⟩ | ⟨_, s, h⟩ | ⟨m, s, n, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz; linarith
  · have hz_eq : z = ⟨inclCodAC φ w₁ n, mem_compl_fineShapeSub_of_inclCodAC φ w₁ hn⟩ :=
      Subtype.ext (ApproachingCylinder.ext (by rw [h, toJoin_inclCodAC]))
    have hval := approachingCylinderHomeomorphCompl_inclCodAC φ w₁ w₂ ⟨n, hn⟩
    rw [← hz_eq] at hval
    rw [hval, toJoin_inclCodAC, h]
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · have hz_eq : z = ⟨mkLowerAC φ w₁ m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w₁ m s n⟩ :=
      Subtype.ext (ApproachingCylinder.ext (by rw [h, toJoin_mkLowerAC]))
    have hval := approachingCylinderHomeomorphCompl_mkLower φ w₁ w₂ m s n
    rw [← hz_eq] at hval
    rw [hval, toJoin_mkLowerAC, h]

private lemma approachingCylinderHomeomorphCompl_eq_self_of_pos [MetrizableSpace M]
    [MetrizableSpace N] (w₁ w₂ : AdditiveNegligibleWitness X)
    {z : ↥((fineShapeSub φ w₁)ᶜ)} (hz : 0 < z.1.toJoin.coord) :
    ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
      z.1 = mkUpperAC φ w₁ m.1 s ∧
        (approachingCylinderHomeomorphCompl φ w₁ w₂ z).1 = mkUpperAC φ w₂ m.1 s := by
  rcases (mem_compl_fineShapeSub_iff φ w₁).mp z.2 with
    ⟨m, hm, h⟩ | ⟨_, _, h⟩ | ⟨m, s, h⟩ | ⟨_, s, _, h⟩
  · let oneIoc : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    refine ⟨⟨m, hm⟩, oneIoc, ?_, ?_⟩
    · exact ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h])
    · have hz_eq : z = ⟨mkUpperAC φ w₁ m oneIoc,
          mem_compl_fineShapeSub_of_mkUpper φ w₁ (m := ⟨m, hm⟩)⟩ :=
        Subtype.ext (ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h]))
      rw [hz_eq]
      exact approachingCylinderHomeomorphCompl_mkUpper_of_lt φ w₁ w₂ ⟨m, hm⟩ oneIoc
  · exfalso; rw [h, MetrizableJoin.coord_right] at hz; linarith
  · let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    refine ⟨m, s', ?_, ?_⟩
    · exact ApproachingCylinder.ext
        (by rw [toJoin_mkUpperAC_of_lt φ w₁ m.1 (mem_Ioo.mp s.2).2, h]; rfl)
    · have hz_eq : z = ⟨mkUpperAC φ w₁ m.1 s', mem_compl_fineShapeSub_of_mkUpper φ w₁⟩ :=
        Subtype.ext (ApproachingCylinder.ext
          (by rw [toJoin_mkUpperAC_of_lt φ w₁ m.1 (mem_Ioo.mp s.2).2, h]; rfl))
      rw [hz_eq]
      exact approachingCylinderHomeomorphCompl_mkUpper_of_lt φ w₁ w₂ m s'
  · exfalso; rw [h, MetrizableJoin.coord_mid, coe_iocNegToIoo] at hz
    linarith [(mem_Ioc.mp s.2).2]

/-- **Proposition 6.3(3), approaching part** (`fSh_frac.tex:1638-1639, 1722-1734`): when `φ` is
`X`-`Y`-approaching and `M, N` are metrizable, `approachingCylinderHomeomorphCompl φ w₁ w₂` is
`FC(φ, w₁)`-`FC(φ, w₂)`-approaching. -/
theorem isApproachingMap_approachingCylinderCompl [MetrizableSpace M] [MetrizableSpace N]
    (hφ : IsApproachingMap X Y φ) (w₁ w₂ : AdditiveNegligibleWitness X) :
    IsApproachingMap (fineShapeSub φ w₁) (fineShapeSub φ w₂)
      (approachingCylinderHomeomorphCompl φ w₁ w₂ :
        C(↥((fineShapeSub φ w₁)ᶜ), ↥((fineShapeSub φ w₂)ᶜ))) := by
  rw [isApproachingMap_iff]
  intro u z hz hu_lim
  have huz : Tendsto (fun k ↦ (u k).1.toJoin) atTop (𝓝 z.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp hu_lim
  have hfreq_nonpos_or_pos :
      (∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k, (u (ns k)).1.toJoin.coord ≤ 0) ∨
        ∀ᶠ k in atTop, 0 < (u k).1.toJoin.coord := by
    by_cases hfreq : ∃ᶠ k in atTop, (u k).1.toJoin.coord ≤ 0
    · obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop hfreq
      exact Or.inl ⟨ns, hns, hle⟩
    · rw [not_frequently] at hfreq
      exact Or.inr (hfreq.mono fun _ hk ↦ lt_of_not_ge hk)
  rcases hfreq_nonpos_or_pos with ⟨ns, hns, hle⟩ | hpos_ev
  · have h_val (k : ℕ) : (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (ns k))).1.toJoin =
        (u (ns k)).1.toJoin :=
      approachingCylinderHomeomorphCompl_coord_nonpos_eq φ w₁ w₂ (hle k)
    rcases (mem_fineShapeSub_iff φ w₁).mp hz with
      ⟨x, hx, h⟩ | ⟨y, hy, h⟩ | ⟨x, s, h⟩ | ⟨x, s, y, h⟩
    · exfalso
      have hc : Tendsto (fun k ↦ (u (ns k)).1.toJoin.coord) atTop (𝓝 1) := by
        have h' := MetrizableJoin.continuous_coord.continuousAt.tendsto.comp
          (huz.comp hns.tendsto_atTop)
        rw [h, MetrizableJoin.coord_left] at h'; exact h'
      exact absurd (hc.eventually (Ioi_mem_nhds zero_lt_one)) (fun hev ↦ by
        obtain ⟨k, hk⟩ := hev.exists; linarith [hle k])
    · let z' : ApproachingCylinder φ w₂ := ⟨MetrizableJoin.right y,
        (mem_approachingCylinderSet_iff φ w₂).mpr (Or.inr (Or.inl ⟨y, rfl⟩))⟩
      refine ⟨z', (mem_fineShapeSub_of_toJoin_right φ w₂ rfl).mpr hy, ns, hns, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff]
      refine (h ▸ huz.comp hns.tendsto_atTop).congr fun k ↦ (h_val k).symm
    · exfalso
      have hpos : 0 < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
      have hc : Tendsto (fun k ↦ (u (ns k)).1.toJoin.coord) atTop
          (𝓝 (iooPosToIoo (by norm_num) le_rfl s).1) := by
        have h' := MetrizableJoin.continuous_coord.continuousAt.tendsto.comp
          (huz.comp hns.tendsto_atTop)
        rw [h, MetrizableJoin.coord_mid] at h'; exact h'
      exact absurd (hc.eventually (Ioi_mem_nhds hpos)) (fun hev ↦ by
        obtain ⟨k, hk⟩ := hev.exists; linarith [hle k])
    · let z' : ApproachingCylinder φ w₂ := mkLowerAC φ w₂ x.1 s y.1 (Or.inr ⟨x.2, y.2⟩)
      refine ⟨z', (mkLowerAC_mem_fineShapeSub_iff φ w₂ x.1 s y.1 _).mpr x.2, ns, hns, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC]
      exact (h ▸ huz.comp hns.tendsto_atTop).congr fun k ↦ (h_val k).symm
  · obtain ⟨K, hK⟩ := eventually_atTop.mp hpos_ev
    let shift : ℕ → ℕ := fun k ↦ k + K
    have hshift : StrictMono shift := fun _ _ h ↦ Nat.add_lt_add_right h K
    have hpos_shift : ∀ k, 0 < (u (shift k)).1.toJoin.coord := fun k ↦ hK _ (Nat.le_add_left K k)
    let mSeq : ℕ → ↥(Xᶜ) := fun k ↦
      (approachingCylinderHomeomorphCompl_eq_self_of_pos φ w₁ w₂ (hpos_shift k)).choose
    let sSeq : ℕ → Set.Ioc (0 : ℝ) 1 := fun k ↦
      (approachingCylinderHomeomorphCompl_eq_self_of_pos φ w₁ w₂ (hpos_shift k)).choose_spec.choose
    have hu1 (k : ℕ) : (u (shift k)).1 = mkUpperAC φ w₁ (mSeq k).1 (sSeq k) :=
      (approachingCylinderHomeomorphCompl_eq_self_of_pos φ w₁ w₂
        (hpos_shift k)).choose_spec.choose_spec.1
    have hu2 (k : ℕ) : (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1 =
        mkUpperAC φ w₂ (mSeq k).1 (sSeq k) :=
      (approachingCylinderHomeomorphCompl_eq_self_of_pos φ w₁ w₂
        (hpos_shift k)).choose_spec.choose_spec.2
    rcases (mem_fineShapeSub_iff φ w₁).mp hz with
      ⟨x, hx, h⟩ | ⟨y, _, h⟩ | ⟨x, s, h⟩ | ⟨x, s, y, h⟩
    · have hseq := MetrizableJoin.tendsto_left_iff_seq.mp (h ▸ huz.comp hshift.tendsto_atTop)
      have hm_lim : Tendsto (fun k ↦ (mSeq k).1) atTop (𝓝 x) := hseq.2.congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hu1 k, toJoin_mkUpperAC_leftProj]
      have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 1) := hseq.1.congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hu1 k, toJoin_mkUpperAC_coord]
      refine ⟨inclDomAC φ w₂ x, by
          rw [← mem_preimage, preimage_inclDomAC_fineShapeSub (φ := φ) (w := w₂)]; exact hx,
        shift, hshift, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_inclDomAC,
        MetrizableJoin.tendsto_left_iff_seq]
      exact ⟨hs_lim.congr fun k ↦ by
          change _ = (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1.toJoin.coord
          rw [hu2 k, toJoin_mkUpperAC_coord],
        hm_lim.congr fun k ↦ by
          change _ =
            (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1.toJoin.leftProj x
          rw [hu2 k, toJoin_mkUpperAC_leftProj]⟩
    · exfalso
      have hc : Tendsto (fun k ↦ (u (shift k)).1.toJoin.coord) atTop (𝓝 (-1 : ℝ)) := by
        have h' := MetrizableJoin.continuous_coord.continuousAt.tendsto.comp
          (huz.comp hshift.tendsto_atTop)
        rw [h, MetrizableJoin.coord_right] at h'; exact h'
      exact absurd (hc.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))) (fun hev ↦ by
        obtain ⟨k, hk⟩ := hev.exists; linarith [hpos_shift k])
    · have hlt : (s : ℝ) < 1 := (mem_Ioo.mp s.2).2
      have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp (h ▸ huz.comp hshift.tendsto_atTop)
      have hm_lim : Tendsto (fun k ↦ (mSeq k).1) atTop (𝓝 x.1) := hseq.2.1.congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hu1 k, toJoin_mkUpperAC_leftProj]
      have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s.1) := by
        have h1 : Tendsto (fun k ↦ (u (shift k)).1.toJoin.coord) atTop
            (𝓝 (iooPosToIoo (by norm_num) le_rfl s).1) := hseq.1
        rw [coe_iooPosToIoo] at h1
        exact h1.congr fun k ↦ by
          rw [hu1 k, toJoin_mkUpperAC_coord]
      let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, hlt.le⟩
      have hs_lt1_ev : ∀ᶠ k in atTop, (sSeq k : ℝ) < 1 := hs_lim.eventually (Iio_mem_nhds hlt)
      have hH_lim : Tendsto (fun k ↦ w₂.homotopy ((mSeq k).1, iocPosToIcc (sSeq k))) atTop
          (𝓝 (w₂.homotopy (x.1, iocPosToIcc s'))) :=
        w₂.homotopy.continuous.continuousAt.tendsto.comp
          (by rw [nhds_prod_eq]; exact hm_lim.prodMk (tendsto_subtype_rng.mpr hs_lim))
      have hφ_lim : Tendsto (fun k ↦ (φ ⟨w₂.homotopy ((mSeq k).1, iocPosToIcc (sSeq k)),
          w₂.notMem_of_pos _ _ (mem_Ioc.mp (sSeq k).2).1⟩ : N)) atTop
          (𝓝 (φ ⟨w₂.homotopy (x.1, iocPosToIcc s'),
            w₂.notMem_of_pos _ _ (mem_Ioc.mp s'.2).1⟩ : N)) :=
        (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr hH_lim)
      refine ⟨mkUpperAC φ w₂ x.1 s', (mkUpperAC_mem_fineShapeSub_iff φ w₂ x.1 s').mpr x.2,
        shift, hshift, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff,
        toJoin_mkUpperAC_of_lt φ w₂ x.1 hlt, MetrizableJoin.tendsto_mid_iff_seq]
      refine ⟨hs_lim.congr fun k ↦ by
          change _ = (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1.toJoin.coord
          rw [hu2 k, toJoin_mkUpperAC_coord],
        hm_lim.congr fun k ↦ by
          change _ =
            (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1.toJoin.leftProj x.1
          rw [hu2 k, toJoin_mkUpperAC_leftProj],
        hφ_lim.congr' (hs_lt1_ev.mono fun k hk1 ↦ ?_)⟩
      change _ = (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift k))).1.toJoin.rightProj _
      rw [hu2 k, toJoin_mkUpperAC_of_lt φ w₂ _ hk1, MetrizableJoin.rightProj_mid]
    · have hs0 : s.1 = 0 := by
        have hc : Tendsto (fun k ↦ (u (shift k)).1.toJoin.coord) atTop (𝓝 s.1) := by
          have h' := MetrizableJoin.continuous_coord.continuousAt.tendsto.comp
            (huz.comp hshift.tendsto_atTop)
          rw [h, MetrizableJoin.coord_mid, coe_iocNegToIoo] at h'; exact h'
        exact le_antisymm (mem_Ioc.mp s.2).2
          (ge_of_tendsto hc (Eventually.of_forall fun k ↦ (hpos_shift k).le))
      have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp (h ▸ huz.comp hshift.tendsto_atTop)
      have hm_lim : Tendsto (fun k ↦ (mSeq k).1) atTop (𝓝 x.1) := hseq.2.1.congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hu1 k, toJoin_mkUpperAC_leftProj]
      have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ (u (shift k)).1.toJoin.coord) atTop (𝓝 (iocNegToIoo s).1) :=
          hseq.1
        rw [coe_iocNegToIoo, hs0] at h1
        exact h1.congr fun k ↦ by
          rw [hu1 k, toJoin_mkUpperAC_coord]
      have hH2_lim : Tendsto (fun k ↦ w₂.homotopy ((mSeq k).1, iocPosToIcc (sSeq k))) atTop
          (𝓝 x.1) := by
        have hpair : Tendsto (fun k ↦ ((mSeq k).1, iocPosToIcc (sSeq k))) atTop (𝓝 (x.1, 0)) := by
          rw [nhds_prod_eq]; exact hm_lim.prodMk (tendsto_subtype_rng.mpr (by simpa using hs_lim))
        have h0 := w₂.homotopy.continuous.continuousAt.tendsto.comp hpair
        change Tendsto _ atTop (𝓝 (w₂.homotopy (x.1, 0))) at h0; rwa [w₂.apply_zero] at h0
      let xSeq : ℕ → ↥(Xᶜ) := fun k ↦ ⟨w₂.homotopy ((mSeq k).1, iocPosToIcc (sSeq k)),
        w₂.notMem_of_pos _ _ (mem_Ioc.mp (sSeq k).2).1⟩
      obtain ⟨y', hy', ns₂, hns₂, hy'_lim⟩ :=
        (isApproachingMap_iff X Y φ).mp hφ xSeq x.1 x.2 hH2_lim
      have hs_lt1_ev : ∀ᶠ k in atTop, (sSeq (ns₂ k) : ℝ) < 1 :=
        (hs_lim.comp hns₂.tendsto_atTop).eventually (Iio_mem_nhds zero_lt_one)
      let z' : ApproachingCylinder φ w₂ :=
        mkLowerAC φ w₂ x.1 ⟨0, by norm_num, le_rfl⟩ y' (Or.inr ⟨x.2, hy'⟩)
      refine ⟨z', (mkLowerAC_mem_fineShapeSub_iff φ w₂ x.1 _ y' _).mpr x.2,
        shift ∘ ns₂, hshift.comp hns₂, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
        MetrizableJoin.tendsto_mid_iff_seq]
      refine ⟨(hs_lim.comp hns₂.tendsto_atTop).congr fun k ↦ ?_,
        (hm_lim.comp hns₂.tendsto_atTop).congr fun k ↦ ?_,
        hy'_lim.congr' (hs_lt1_ev.mono fun k hk1 ↦ ?_)⟩
      · change (sSeq (ns₂ k) : ℝ) =
          (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift (ns₂ k)))).1.toJoin.coord
        rw [hu2 (ns₂ k), toJoin_mkUpperAC_coord]
      · change (mSeq (ns₂ k)).1 =
          (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift (ns₂ k)))).1.toJoin.leftProj x.1
        rw [hu2 (ns₂ k), toJoin_mkUpperAC_leftProj]
      · change _ =
          (approachingCylinderHomeomorphCompl φ w₁ w₂ (u (shift (ns₂ k)))).1.toJoin.rightProj y'
        rw [hu2 (ns₂ k), toJoin_mkUpperAC_of_lt φ w₂ _ hk1, MetrizableJoin.rightProj_mid]

/-- **Proposition 6.3(3)** (`fSh_frac.tex:1638-1639, 1718-1734`): the isomorphism class of
`(AC(φ, w), FC(φ, w))` in `ApproachingCat` is independent of the choice of additive pushing
homotopy witness `w`. -/
noncomputable def approachingCylinderIso {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w₁ w₂ : AdditiveNegligibleWitness A.sub) :
    approachingCylinderObj φ w₁ ≅ approachingCylinderObj φ w₂ where
  hom := ⟨(approachingCylinderHomeomorphCompl φ.toContinuousMap w₁ w₂ :
      C(↥((fineShapeSub φ.toContinuousMap w₁)ᶜ), ↥((fineShapeSub φ.toContinuousMap w₂)ᶜ))),
    isApproachingMap_approachingCylinderCompl φ.toContinuousMap φ.approaching w₁ w₂⟩
  inv := ⟨((approachingCylinderHomeomorphCompl φ.toContinuousMap w₁ w₂).symm :
      C(↥((fineShapeSub φ.toContinuousMap w₂)ᶜ), ↥((fineShapeSub φ.toContinuousMap w₁)ᶜ))),
    isApproachingMap_approachingCylinderCompl φ.toContinuousMap φ.approaching w₂ w₁⟩
  hom_inv_id := by
    apply ApproachingHom.ext; ext m
    rw [ApproachingObj.comp_toContinuousMap, ContinuousMap.comp_apply,
      ApproachingObj.id_toContinuousMap, ContinuousMap.id_apply]
    exact congrArg Subtype.val
      ((approachingCylinderHomeomorphCompl φ.toContinuousMap w₁ w₂).symm_apply_apply m)
  inv_hom_id := by
    apply ApproachingHom.ext; ext m
    rw [ApproachingObj.comp_toContinuousMap, ContinuousMap.comp_apply,
      ApproachingObj.id_toContinuousMap, ContinuousMap.id_apply]
    exact congrArg Subtype.val
      ((approachingCylinderHomeomorphCompl φ.toContinuousMap w₁ w₂).apply_symm_apply m)

end Prop62Part3

/-! ### 2. AR Property of `AC(φ, w)` and Fine Shape Independence of `FC(φ, w)` (Prop. 6.3(4)) -/

section Prop62Part4

/-- **Proposition 6.3(4a)** (`fSh_frac.tex:1641-1642, 1736-1743`): if `M` and `N` are ARs and
`Y` is deformation-negligible in `N`, then `ApproachingCylinder φ w` is an AR. -/
theorem isAbsoluteRetract_approachingCylinder {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsAbsoluteRetractForMetrizable M)
    (hN : IsAbsoluteRetractForMetrizable N) {X : Set M} {Y : Set N}
    (hY : IsDeformationNegligible Y) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) :
    IsAbsoluteRetractForMetrizable (ApproachingCylinder φ w) := by
  have : MetrizableSpace M := hM.metrizableSpace
  have : MetrizableSpace N := hN.metrizableSpace
  have hXc : IsAbsoluteRetractForMetrizable ↥(Xᶜ) :=
    hM.compl_of_isDeformationNegligible w.isDeformationNegligible
  have hYc : IsAbsoluteRetractForMetrizable ↥(Yᶜ) := hN.compl_of_isDeformationNegligible hY
  have hG_ar : IsAbsoluteRetractForMetrizable ↥(Set.range (graphMap φ)) :=
    hXc.of_homeomorph (graphRangeHomeomorph φ)
  have hMCp_ar : IsAbsoluteRetractForMetrizable (MetrizableCylinder (graphSubMap φ)) :=
    MetrizableCylinder.isAbsoluteRetractForMetrizable hXc hG_ar (graphSubMap φ)
  have hMCq_ar :
      IsAbsoluteRetractForMetrizable (MetrizableCylinder (sndComplMap (X := X) (Y := Y))) :=
    MetrizableCylinder.isAbsoluteRetractForMetrizable (hXc.prod hYc) hYc sndComplMap
  have hGluing_ar : IsAbsoluteRetractForMetrizable
      (ClosedGluing (MetrizableCylinder.mkBase (f := graphSubMap φ))
        (MetrizableCylinder.mkTop (f := sndComplMap) ∘ Subtype.val)) :=
    ClosedGluing.isAbsoluteRetractForMetrizable
      MetrizableCylinder.isClosedEmbedding_mkBase
      (MetrizableCylinder.isClosedEmbedding_mkTop.comp
        (isClosed_range_graphMap φ).isClosedEmbedding_subtypeVal)
      hG_ar hMCp_ar hMCq_ar
  have hCompl_ar : IsAbsoluteRetractForMetrizable ↥((fineShapeSub φ w)ᶜ) :=
    hGluing_ar.of_homeomorph (complHomeomorphGluingGraph φ w).symm
  exact isAbsoluteRetractForMetrizable_of_compl_of_isDeformationNegligible
    (isDeformationNegligible_fineShapeSub φ w hY) hCompl_ar

private lemma isApproachingMap_setCongr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X₁ X₂ : Set M} (hX : X₁ = X₂) {Y₁ Y₂ : Set N} (hY : Y₁ = Y₂)
    {φ : C(↥(X₁ᶜ), ↥(Y₁ᶜ))} (hφ : IsApproachingMap X₁ Y₁ φ) :
    IsApproachingMap X₂ Y₂
      ((Homeomorph.setCongr (congrArg compl hY) : C(↥(Y₁ᶜ), ↥(Y₂ᶜ))).comp
        (φ.comp (Homeomorph.setCongr (congrArg compl hX.symm) : C(↥(X₂ᶜ), ↥(X₁ᶜ))))) := by
  subst hX; subst hY; exact hφ

/-- **Proposition 6.3(4b)** (`fSh_frac.tex:1642-1643, 1743-1745`): when `M` and `N` are ARs,
the fine shape class of `FineShapeCylinder φ w` in `FineShapeCat` is independent of the choice
of additive pushing homotopy witness `w`. -/
noncomputable def fineShapeCylinderIso {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    {X : Set M} {Y : Set N} (hY : IsDeformationNegligible Y) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (hφ : IsApproachingMap X Y φ) (w₁ w₂ : AdditiveNegligibleWitness X) :
    let : MetrizableSpace M := hM.metrizableSpace
    let : MetrizableSpace N := hN.metrizableSpace
    FineShapeCat.of (FineShapeCylinder φ w₁) ≅ FineShapeCat.of (FineShapeCylinder φ w₂) :=
  let : MetrizableSpace M := hM.metrizableSpace
  let : MetrizableSpace N := hN.metrizableSpace
  let e1 : AmbientArEmbedding (FineShapeCylinder φ w₁) :=
    { ambient := ApproachingCylinder φ w₁
      isAr := isAbsoluteRetract_approachingCylinder hM hN hY φ w₁
      incl := ⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩
      isClosedEmbedding_incl :=
        ⟨FineShapeCylinder.isEmbedding_toAC, by
          dsimp only [ContinuousMap.coe_mk]; rw [FineShapeCylinder.range_toAC]
          exact isClosed_fineShapeSub φ w₁ hY.isClosed⟩
      negligible := by
        dsimp only [ContinuousMap.coe_mk]; rw [FineShapeCylinder.range_toAC]
        exact isDeformationNegligible_fineShapeSub φ w₁ hY }
  let e2 : AmbientArEmbedding (FineShapeCylinder φ w₂) :=
    { ambient := ApproachingCylinder φ w₂
      isAr := isAbsoluteRetract_approachingCylinder hM hN hY φ w₂
      incl := ⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩
      isClosedEmbedding_incl :=
        ⟨FineShapeCylinder.isEmbedding_toAC, by
          dsimp only [ContinuousMap.coe_mk]; rw [FineShapeCylinder.range_toAC]
          exact isClosed_fineShapeSub φ w₂ hY.isClosed⟩
      negligible := by
        dsimp only [ContinuousMap.coe_mk]; rw [FineShapeCylinder.range_toAC]
        exact isDeformationNegligible_fineShapeSub φ w₂ hY }
  have hr1 : Set.range e1.incl = fineShapeSub φ w₁ := FineShapeCylinder.range_toAC
  have hr2 : Set.range e2.incl = fineShapeSub φ w₂ := FineShapeCylinder.range_toAC
  let c12 : C(e1.compl, e2.compl) :=
    (Homeomorph.setCongr (congrArg compl hr2.symm) : C(↥((fineShapeSub φ w₂)ᶜ), e2.compl)).comp
      ((approachingCylinderHomeomorphCompl φ w₁ w₂ :
          C(↥((fineShapeSub φ w₁)ᶜ), ↥((fineShapeSub φ w₂)ᶜ))).comp
        (Homeomorph.setCongr (congrArg compl hr1) : C(e1.compl, ↥((fineShapeSub φ w₁)ᶜ))))
  let c21 : C(e2.compl, e1.compl) :=
    (Homeomorph.setCongr (congrArg compl hr1.symm) : C(↥((fineShapeSub φ w₁)ᶜ), e1.compl)).comp
      ((approachingCylinderHomeomorphCompl φ w₂ w₁ :
          C(↥((fineShapeSub φ w₂)ᶜ), ↥((fineShapeSub φ w₁)ᶜ))).comp
        (Homeomorph.setCongr (congrArg compl hr2) : C(e2.compl, ↥((fineShapeSub φ w₂)ᶜ))))
  have hc12 : IsApproachingMap (Set.range e1.incl) (Set.range e2.incl) c12 :=
    isApproachingMap_setCongr hr1.symm hr2.symm
      (isApproachingMap_approachingCylinderCompl φ hφ w₁ w₂)
  have hc21 : IsApproachingMap (Set.range e2.incl) (Set.range e1.incl) c21 :=
    isApproachingMap_setCongr hr2.symm hr1.symm
      (isApproachingMap_approachingCylinderCompl φ hφ w₂ w₁)
  { hom := FineShapeHom.mk ⟨e1, e2, c12, hc12⟩
    inv := FineShapeHom.mk ⟨e2, e1, c21, hc21⟩
    hom_inv_id := by
      change FineShapeHom.comp (FineShapeHom.mk ⟨e2, e1, c21, hc21⟩)
          (FineShapeHom.mk ⟨e1, e2, c12, hc12⟩) = FineShapeHom.id (FineShapeCylinder φ w₁)
      rw [FineShapeHom.comp_mk_same_mid, ← FineShapeHom.mk_id_compl e1,
        FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff]
      have hcomp : c21.comp c12 = ContinuousMap.id e1.compl := by
        ext1 m; apply Subtype.ext; apply ApproachingCylinder.ext
        dsimp [c12, c21]
        have h1 : (approachingCylinderHomeomorphCompl φ w₂ w₁
            (approachingCylinderHomeomorphCompl φ w₁ w₂ ⟨m.1, (hr1 ▸ m.2)⟩)).1 = m.1 := by
          rw [← approachingCylinderHomeomorphCompl_symm φ w₁ w₂, Homeomorph.symm_apply_apply]
        exact congrArg ApproachingCylinder.toJoin h1
      rw [hcomp]
      exact ApproachingHomotopic.refl (isApproachingMap_id _)
    inv_hom_id := by
      change FineShapeHom.comp (FineShapeHom.mk ⟨e1, e2, c12, hc12⟩)
          (FineShapeHom.mk ⟨e2, e1, c21, hc21⟩) = FineShapeHom.id (FineShapeCylinder φ w₂)
      rw [FineShapeHom.comp_mk_same_mid, ← FineShapeHom.mk_id_compl e2,
        FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff]
      have hcomp : c12.comp c21 = ContinuousMap.id e2.compl := by
        ext1 m; apply Subtype.ext; apply ApproachingCylinder.ext
        dsimp [c12, c21]
        have h1 : (approachingCylinderHomeomorphCompl φ w₁ w₂
            (approachingCylinderHomeomorphCompl φ w₂ w₁ ⟨m.1, (hr2 ▸ m.2)⟩)).1 = m.1 := by
          rw [← approachingCylinderHomeomorphCompl_symm φ w₂ w₁, Homeomorph.symm_apply_apply]
        exact congrArg ApproachingCylinder.toJoin h1
      rw [hcomp]
      exact ApproachingHomotopic.refl (isApproachingMap_id _) }

end Prop62Part4

end Papers.arxiv_2311_11624
