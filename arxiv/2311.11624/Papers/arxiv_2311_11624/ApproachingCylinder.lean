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

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetractGluing
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.Join
public import PaperLib.Topology.Metrizable.MappingCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Approaching and Fine Shape Mapping Cylinders

Formalization of Definition 6.1, the default convention, and Proposition 6.3(1a) of Vladislav
Zemlyanoy, *Fine shape of metrizable
spaces as a left fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex:1568-1660, 1757-1765`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `AdditiveNegligibleWitness`, `cylPlusSet`, `cylPlusZeroSet`, `cylMinusSet`, `cylMinusZeroSet`,
  `cylMinusUnionHomeomorph`, `cylMinusZeroUnionHomeomorph`, `approachingCylinderSet`,
  `ApproachingCylinder`, `fineShapeSub`, `FineShapeCylinder`, `inclDomAC`, `inclCodAC`,
  `inclDomFC`, `inclCodFC`, `mkUpperAC`, `mkLowerAC`, `ApproachingCylinderDefault`,
  `FineShapeCylinderDefault`.
- `upperHalfHomeomorph`, `graphMap`, `graphSubMap`, `sndComplMap`, `isClosed_range_graphMap`,
  and `graphRangeHomeomorph`.

The complement-gluing homeomorphisms (`complHomeomorphGluingProd`, `complHomeomorphGluingGraph`)
and hybrid-gluing counterexample are formalized in
`Papers.arxiv_2311_11624.ApproachingCylinderGluing`.
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Function Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. Additive Negligibility Witness and Cylinder Constructions (Definition 6.1) -/

section DefinitionACFC

/-- Bundled witness that `X ⊆ M` is closed and additively deformation-negligible via an explicit
additive pushing homotopy `homotopy : C(M × unitInterval, M)`. -/
structure AdditiveNegligibleWitness {M : Type*} [TopologicalSpace M] (X : Set M) where
  /-- Closedness of `X` in `M`. -/
  isClosed : IsClosed X
  /-- Pushing homotopy starting at the identity and moving into `Xᶜ` for `t > 0`. -/
  homotopy : C(M × unitInterval, M)
  /-- Additivity of `homotopy`. -/
  additive : IsAdditiveHomotopy homotopy
  /-- Boundary condition at `t = 0`. -/
  apply_zero : ∀ m : M, homotopy (m, 0) = m
  /-- Pushing off `X` for positive time `t > 0`. -/
  notMem_of_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → homotopy (m, t) ∉ X

/-- Project an `AdditiveNegligibleWitness X` to `IsAdditiveDeformationNegligible X`. -/
theorem AdditiveNegligibleWitness.isAdditiveDeformationNegligible {M : Type*} [TopologicalSpace M]
    {X : Set M} (w : AdditiveNegligibleWitness X) : IsAdditiveDeformationNegligible X :=
  (isAdditiveDeformationNegligible_iff X).mpr
    ⟨w.isClosed, w.homotopy, w.additive, w.apply_zero, w.notMem_of_pos⟩

/-- Project an `AdditiveNegligibleWitness X` to `IsDeformationNegligible X`. -/
theorem AdditiveNegligibleWitness.isDeformationNegligible {M : Type*} [TopologicalSpace M]
    {X : Set M} (w : AdditiveNegligibleWitness X) : IsDeformationNegligible X :=
  w.isAdditiveDeformationNegligible.isDeformationNegligible

/-- Noncomputably extract an `AdditiveNegligibleWitness X` from
`hX : IsAdditiveDeformationNegligible X`. -/
noncomputable def AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible {M : Type*}
    [TopologicalSpace M] {X : Set M} (hX : IsAdditiveDeformationNegligible X) :
    AdditiveNegligibleWitness X where
  isClosed := hX.isClosed
  homotopy := Classical.choose hX.exists_homotopy
  additive := (Classical.choose_spec hX.exists_homotopy).1
  apply_zero := (Classical.choose_spec hX.exists_homotopy).2.1
  notMem_of_pos := (Classical.choose_spec hX.exists_homotopy).2.2

section Cylinders

/-- Embed `Set.Ioo a b` into `Set.Ioo (-1 : ℝ) 1` when `-1 ≤ a` and `b ≤ 1`. -/
@[expose] def iooPosToIoo {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (s : Set.Ioo a b) :
    Set.Ioo (-1 : ℝ) 1 :=
  ⟨s.1, ⟨lt_of_le_of_lt ha (mem_Ioo.mp s.2).1, lt_of_lt_of_le (mem_Ioo.mp s.2).2 hb⟩⟩

/-- Embed `Set.Ioc (-1 : ℝ) 0` into `Set.Ioo (-1 : ℝ) 1`. -/
@[expose] def iocNegToIoo (s : Set.Ioc (-1 : ℝ) 0) : Set.Ioo (-1 : ℝ) 1 :=
  ⟨s.1, ⟨(mem_Ioc.mp s.2).1, lt_of_le_of_lt (mem_Ioc.mp s.2).2 zero_lt_one⟩⟩

/-- Underlying real value of `iocNegToIoo s`. -/
@[simp] theorem coe_iocNegToIoo (s : Set.Ioc (-1 : ℝ) 0) : (iocNegToIoo s : ℝ) = s.1 := rfl

/-- Underlying real value of `iooPosToIoo ha hb s`. -/
@[simp] theorem coe_iooPosToIoo {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (s : Set.Ioo a b) :
    (iooPosToIoo ha hb s : ℝ) = s.1 := rfl

/-- Embed `Set.Ioc (0 : ℝ) 1` into `unitInterval`. -/
@[expose] def iocPosToIcc (s : Set.Ioc (0 : ℝ) 1) : unitInterval :=
  ⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩

/-- Underlying real value of `iocPosToIcc s`. -/
@[simp] theorem coe_iocPosToIcc (s : Set.Ioc (0 : ℝ) 1) : (iocPosToIcc s : ℝ) = s.1 := rfl

/-- Embed `Set.Ioo (0 : ℝ) 1` into `unitInterval`. -/
@[expose] def iooPosToIcc (s : Set.Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨s.1, (mem_Ioo.mp s.2).1.le, (mem_Ioo.mp s.2).2.le⟩

/-- Underlying real value of `iooPosToIcc s`. -/
@[simp] theorem coe_iooPosToIcc (s : Set.Ioo (0 : ℝ) 1) : (iooPosToIcc s : ℝ) = s.1 := rfl

variable {M : Type u} {N : Type v}

/-- The lower regular cylinder subset $C_-(\phi) \subseteq M \star N$. -/
def cylMinusSet (X : Set M) (Y : Set N) : Set (MetrizableJoin M N) :=
  { p | ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)),
    p = MetrizableJoin.mid m.1 (iocNegToIoo s) n.1 }

/-- Definitional equation for `cylMinusSet`. -/
theorem cylMinusSet_def (X : Set M) (Y : Set N) :
    cylMinusSet X Y = { p | ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)),
      p = MetrizableJoin.mid m.1 (iocNegToIoo s) n.1 } := by rfl

/-- The lower singular cylinder subset $C_{-,0}(\phi) \subseteq M \star N$. -/
def cylMinusZeroSet (X : Set M) (Y : Set N) : Set (MetrizableJoin M N) :=
  { p | ∃ (x : ↥X) (s : Set.Ioc (-1 : ℝ) 0) (y : ↥Y),
    p = MetrizableJoin.mid x.1 (iocNegToIoo s) y.1 }

/-- Definitional equation for `cylMinusZeroSet`. -/
theorem cylMinusZeroSet_def (X : Set M) (Y : Set N) :
    cylMinusZeroSet X Y = { p | ∃ (x : ↥X) (s : Set.Ioc (-1 : ℝ) 0) (y : ↥Y),
      p = MetrizableJoin.mid x.1 (iocNegToIoo s) y.1 } := by rfl

private def subCylMinusSet (A : Set M) (B : Set N) : Set (MetrizableJoin M N) :=
  { p | ∃ (a : A) (s : Set.Ioc (-1 : ℝ) 0) (b : B),
    p = MetrizableJoin.mid a.1 (iocNegToIoo s) b.1 } ∪
    ((MetrizableJoin.right : N → MetrizableJoin M N) '' B)

private lemma mem_subCylMinusSet_iff {A : Set M} {B : Set N} {p : MetrizableJoin M N} :
    p ∈ subCylMinusSet A B ↔
      (∃ (a : A) (s : Set.Ioc (-1 : ℝ) 0) (b : B),
        p = MetrizableJoin.mid a.1 (iocNegToIoo s) b.1) ∨
      ∃ b : B, p = MetrizableJoin.right b.1 := by
  simp only [subCylMinusSet, mem_union, mem_ofPred_eq, mem_image]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨b, hb, h⟩ ↦ Or.inr ⟨⟨b, hb⟩, h.symm⟩,
    fun h ↦ h.elim Or.inl fun ⟨b, h⟩ ↦ Or.inr ⟨b.1, b.2, h.symm⟩⟩

section CylMinusTop
variable [TopologicalSpace M] [TopologicalSpace N]

private noncomputable def subCylMinusToMCFun {A : Set M} {B : Set N}
    (z : ↥(subCylMinusSet A B)) : MetrizableCylinder (ContinuousMap.snd : C(A × B, B)) :=
  match hz : z.1 with
  | MetrizableJoin.left m => False.elim <| by
      rcases mem_subCylMinusSet_iff.mp (hz ▸ z.2) with ⟨_, _, _, h⟩ | ⟨_, h⟩
      · exact MetrizableJoin.left_ne_mid m _ _ _ h
      · exact MetrizableJoin.left_ne_right m _ h
  | MetrizableJoin.mid m s n =>
    have hmns : m ∈ A ∧ s.1 ≤ 0 ∧ n ∈ B := by
      rcases mem_subCylMinusSet_iff.mp (hz ▸ z.2) with ⟨a, s', b, h⟩ | ⟨_, h⟩
      · obtain ⟨rfl, rfl, rfl⟩ := MetrizableJoin.mid_inj.mp h
        exact ⟨a.2, (mem_Ioc.mp s'.2).2, b.2⟩
      · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ h.symm)
    MetrizableCylinder.mkCyl (⟨m, hmns.1⟩, ⟨n, hmns.2.2⟩)
      ⟨s.1 + 1, by linarith [(mem_Ioo.mp s.2).1], by linarith [hmns.2.1]⟩
  | MetrizableJoin.right n =>
    MetrizableCylinder.mkBase ⟨n, by
      rcases mem_subCylMinusSet_iff.mp (hz ▸ z.2) with ⟨_, _, _, h⟩ | ⟨b, h⟩
      · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ h)
      · exact MetrizableJoin.right_inj.mp h ▸ b.2⟩

private noncomputable def subCylMinusFromMCFun {A : Set M} {B : Set N}
    (w : MetrizableCylinder (ContinuousMap.snd : C(A × B, B))) : ↥(subCylMinusSet A B) :=
  match w.toJoin with
  | MetrizableJoin.left p =>
    ⟨MetrizableJoin.mid p.1.1 (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) p.2.1,
      mem_subCylMinusSet_iff.mpr (Or.inl ⟨p.1, ⟨0, by norm_num, le_rfl⟩, p.2, rfl⟩)⟩
  | MetrizableJoin.mid p s _ =>
    ⟨MetrizableJoin.mid p.1.1 (iocNegToIoo ⟨(s.1 - 1) / 2, by linarith [(mem_Ioo.mp s.2).1],
        by linarith [(mem_Ioo.mp s.2).2]⟩) p.2.1,
      mem_subCylMinusSet_iff.mpr (Or.inl ⟨p.1, _, p.2, rfl⟩)⟩
  | MetrizableJoin.right b =>
    ⟨MetrizableJoin.right b.1, mem_subCylMinusSet_iff.mpr (Or.inr ⟨b, rfl⟩)⟩

private lemma subCylMinusToMCFun_of_mid {A : Set M} {B : Set N} {z : ↥(subCylMinusSet A B)}
    {a : A} {s : Set.Ioc (-1 : ℝ) 0} {b : B}
    (hz : z.1 = MetrizableJoin.mid a.1 (iocNegToIoo s) b.1) :
    subCylMinusToMCFun z = MetrizableCylinder.mkCyl (f := ContinuousMap.snd) (a, b)
      ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1], by linarith [(mem_Ioc.mp s.2).2]⟩ :=
  (Subtype.ext hz : z = ⟨_, hz ▸ z.2⟩) ▸ rfl

private lemma subCylMinusFromMCFun_mkCyl {A : Set M} {B : Set N} (a : A) (b : B)
    (s : Set.Ioc (0 : ℝ) 1) :
    (subCylMinusFromMCFun (MetrizableCylinder.mkCyl (f := ContinuousMap.snd) (a, b) s)).1 =
      MetrizableJoin.mid a.1 (iocNegToIoo ⟨s.1 - 1, by linarith [(mem_Ioc.mp s.2).1],
        by linarith [(mem_Ioc.mp s.2).2]⟩) b.1 := by
  by_cases hs : s.1 = 1
  · rw [MetrizableCylinder.mkCyl_of_eq_one _ hs]
    change (subCylMinusFromMCFun (MetrizableCylinder.mkTop (a, b))).1 = _
    dsimp [subCylMinusFromMCFun]; rw [MetrizableCylinder.toJoin_mkTop]; simp [iocNegToIoo, hs]
  · dsimp [subCylMinusFromMCFun]
    rw [MetrizableCylinder.toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs)]
    dsimp [iocNegToIoo]; congr 1; ext; dsimp; ring

private lemma subCylMinusFromMCFun_mkBase {A : Set M} {B : Set N} (b : B) :
    (subCylMinusFromMCFun (A := A) (B := B)
      (MetrizableCylinder.mkBase (f := (ContinuousMap.snd : C(A × B, B))) b)).1 =
      MetrizableJoin.right b.1 := by
  dsimp [subCylMinusFromMCFun]; rw [MetrizableCylinder.toJoin_mkBase]

private lemma subCylMinusFromMCFun_props {A : Set M} {B : Set N}
    (w : MetrizableCylinder (ContinuousMap.snd : C(A × B, B))) :
    (subCylMinusFromMCFun w).1.coord = (w.height : ℝ) - 1 ∧
      (∀ (b₀ : N) [MetrizableSpace M] [MetrizableSpace N],
        (subCylMinusFromMCFun w).1.rightProj b₀ =
          (MetrizableCylinder.proj (ContinuousMap.snd : C(A × B, B)) w : N)) ∧
      (∀ (p : A × B), 0 < (w.height : ℝ) →
        ((subCylMinusFromMCFun w).1.leftProj p.1.1, (subCylMinusFromMCFun w).1.rightProj p.2.1) =
          ((w.toJoin.leftProj p).1.1, (w.toJoin.leftProj p).2.1)) := by
  induction w using MetrizableCylinder.ind with
  | cyl pk sk =>
    exact ⟨by rw [subCylMinusFromMCFun_mkCyl, MetrizableJoin.coord_mid,
        MetrizableCylinder.height_mkCyl]; rfl,
      fun _ _ _ ↦ by rw [subCylMinusFromMCFun_mkCyl, MetrizableJoin.rightProj_mid,
        MetrizableCylinder.proj_mkCyl]; rfl,
      fun p _ ↦ by rw [subCylMinusFromMCFun_mkCyl, MetrizableCylinder.leftProj_mkCyl,
        MetrizableJoin.leftProj_mid, MetrizableJoin.rightProj_mid]⟩
  | base bk =>
    exact ⟨by rw [subCylMinusFromMCFun_mkBase, MetrizableJoin.coord_right,
        MetrizableCylinder.height_mkBase]; norm_num,
      fun _ _ _ ↦ by rw [subCylMinusFromMCFun_mkBase, MetrizableJoin.rightProj_right,
        MetrizableCylinder.proj_mkBase],
      fun _ hw ↦ False.elim (by
        rw [MetrizableCylinder.height_mkBase, Icc.coe_zero] at hw; exact hw.ne' rfl)⟩

private noncomputable def subCylMinusHomeomorph [MetrizableSpace M] [MetrizableSpace N]
    (A : Set M) (B : Set N) :
    ↥(subCylMinusSet A B) ≃ₜ MetrizableCylinder (ContinuousMap.snd : C(A × B, B)) :=
  have hleft : LeftInverse (@subCylMinusFromMCFun M N _ _ A B) subCylMinusToMCFun := fun z ↦ by
    rcases mem_subCylMinusSet_iff.mp z.2 with ⟨a, s, b, hz⟩ | ⟨b, hz⟩
    · rw [subCylMinusToMCFun_of_mid hz]; ext1; rw [subCylMinusFromMCFun_mkCyl, hz]
      congr 1; ext; dsimp [iocNegToIoo]; ring
    · exact Subtype.ext (((Subtype.ext hz : z = ⟨_, hz ▸ z.2⟩) ▸ rfl :
        subCylMinusToMCFun z = MetrizableCylinder.mkBase b) ▸
        (subCylMinusFromMCFun_mkBase b).trans hz.symm)
  { toFun := subCylMinusToMCFun, invFun := subCylMinusFromMCFun, left_inv := hleft
    right_inv := fun w ↦ by
      induction w using MetrizableCylinder.ind with
      | cyl p s =>
        rw [subCylMinusToMCFun_of_mid (subCylMinusFromMCFun_mkCyl p.1 p.2 s)]
        congr 1; ext; dsimp; ring
      | base b =>
        exact (Subtype.ext (subCylMinusFromMCFun_mkBase b) :
          (subCylMinusFromMCFun (A := A) (B := B) (MetrizableCylinder.mkBase b)) =
            ⟨MetrizableJoin.right b.1,
              (mem_subCylMinusSet_iff (A := A) (B := B)).mpr (Or.inr ⟨b, rfl⟩)⟩) ▸ rfl
    continuous_toFun := SeqContinuous.continuous fun u z hu ↦ by
      have huz := continuous_subtype_val.continuousAt.tendsto.comp hu
      have hpr (k : ℕ) := subCylMinusFromMCFun_props (subCylMinusToMCFun (u k))
      have hht : Tendsto (fun k ↦ ((subCylMinusToMCFun (u k)).height : ℝ)) atTop
          (𝓝 (z.1.coord + 1)) :=
        ((MetrizableJoin.continuous_coord.continuousAt.tendsto.comp huz).add
          tendsto_const_nhds).congr fun k ↦ by
            have h := (hpr k).1; rw [hleft] at h; exact (eq_add_of_sub_eq h.symm).symm
      rcases mem_subCylMinusSet_iff.mp z.2 with ⟨a, s, b, hz⟩ | ⟨b, hz⟩
      · rw [hz] at huz hht; rw [MetrizableJoin.coord_mid] at hht
        have hht' : Tendsto (fun k ↦ ((subCylMinusToMCFun (u k)).height : ℝ)) atTop
            (𝓝 (s.1 + 1)) := hht
        rw [subCylMinusToMCFun_of_mid hz]
        have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp huz
        have hpos := hht'.eventually
          (Ioi_mem_nhds (by linarith [(mem_Ioc.mp s.2).1] : (0 : ℝ) < s.1 + 1))
        have hleft_lim : Tendsto (fun k ↦ (subCylMinusToMCFun (u k)).toJoin.leftProj (a, b))
            atTop (𝓝 (a, b)) := by
          rw [nhds_prod_eq, tendsto_prod_iff']
          exact ⟨tendsto_subtype_rng.mpr (hseq.2.1.congr' (hpos.mono fun k hk ↦ by
              have h := (hpr k).2.2 (a, b) hk; rw [hleft] at h; exact congrArg Prod.fst h)),
            tendsto_subtype_rng.mpr (hseq.2.2.congr' (hpos.mono fun k hk ↦ by
              have h := (hpr k).2.2 (a, b) hk; rw [hleft] at h; exact congrArg Prod.snd h))⟩
        by_cases hs0 : s.1 = 0
        · have hs1 : (⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1],
              by linarith [(mem_Ioc.mp s.2).2]⟩ : Set.Ioc (0 : ℝ) 1) =
              ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext (by simp [hs0])
          rw [hs1, MetrizableCylinder.mkCyl_of_eq_one _ rfl,
            MetrizableCylinder.tendsto_mkTop_iff_seq]
          exact ⟨by simpa [hs0] using hht', hleft_lim⟩
        · exact (MetrizableCylinder.tendsto_mkCyl_iff_seq
            (lt_of_le_of_ne (by linarith [(mem_Ioc.mp s.2).2]) (by simpa using hs0))).mpr
            ⟨hht', hleft_lim⟩
      · rw [hz] at huz hht; rw [MetrizableJoin.coord_right] at hht
        have hsub : subCylMinusToMCFun z = MetrizableCylinder.mkBase b :=
          (Subtype.ext hz : z = ⟨_, hz ▸ z.2⟩) ▸ rfl
        rw [hsub, MetrizableCylinder.tendsto_mkBase_iff_seq]
        exact ⟨by simpa using hht, tendsto_subtype_rng.mpr
          ((MetrizableJoin.tendsto_right_iff_seq.mp huz).2.congr fun k ↦ by
            have h := (hpr k).2.1 b.1; rw [hleft] at h; exact h)⟩
    continuous_invFun := SeqContinuous.continuous fun u w hu ↦ by
      rw [tendsto_subtype_rng]
      induction w using MetrizableCylinder.ind with
      | cyl p s =>
        rw [subCylMinusFromMCFun_mkCyl]
        have hseq : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.1) ∧
            Tendsto (fun k ↦ (u k).toJoin.leftProj p) atTop (𝓝 p) := by
          by_cases hs1 : s.1 = 1
          · rw [MetrizableCylinder.mkCyl_of_eq_one p hs1] at hu
            simpa [hs1] using MetrizableCylinder.tendsto_mkTop_iff_seq.mp hu
          · exact (MetrizableCylinder.tendsto_mkCyl_iff_seq
              (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs1)).mp hu
        have hpos := hseq.1.eventually (Ioi_mem_nhds (mem_Ioc.mp s.2).1)
        exact MetrizableJoin.tendsto_mid_iff_seq.mpr
          ⟨(hseq.1.sub tendsto_const_nhds).congr fun k ↦
              (subCylMinusFromMCFun_props (u k)).1.symm,
            ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hseq.2).congr'
              (hpos.mono fun k hk ↦
                (congrArg Prod.fst ((subCylMinusFromMCFun_props (u k)).2.2 p hk)).symm),
            ((continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hseq.2).congr'
              (hpos.mono fun k hk ↦
                (congrArg Prod.snd ((subCylMinusFromMCFun_props (u k)).2.2 p hk)).symm)⟩
      | base b =>
        rw [subCylMinusFromMCFun_mkBase]
        have hseq := MetrizableCylinder.tendsto_mkBase_iff_seq.mp hu
        exact MetrizableJoin.tendsto_right_iff_seq.mpr
          ⟨by simpa using (hseq.1.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr fun k ↦
              (subCylMinusFromMCFun_props (u k)).1.symm,
            (continuous_subtype_val.continuousAt.tendsto.comp hseq.2).congr fun k ↦
              ((subCylMinusFromMCFun_props (u k)).2.1 b.1).symm⟩ }

/-- Homeomorphism identifying $C_-(\phi) \cup \mathrm{right}(N \setminus Y)$ with the metrizable
mapping cylinder $MC(\mathrm{snd} : (M \setminus X) \times (N \setminus Y) \to N \setminus Y)$. -/
noncomputable def cylMinusUnionHomeomorph [MetrizableSpace M] [MetrizableSpace N]
    (X : Set M) (Y : Set N) :
    ↥(cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ)) ≃ₜ
      MetrizableCylinder (ContinuousMap.snd : C(↥(Xᶜ) × ↥(Yᶜ), ↥(Yᶜ))) :=
  subCylMinusHomeomorph Xᶜ Yᶜ

/-- Homeomorphism identifying $C_{-,0}(\phi) \cup \mathrm{right}(Y)$ with the metrizable mapping
cylinder $MC(\mathrm{snd} : X \times Y \to Y)$. -/
noncomputable def cylMinusZeroUnionHomeomorph [MetrizableSpace M] [MetrizableSpace N]
    (X : Set M) (Y : Set N) :
    ↥(cylMinusZeroSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Y)) ≃ₜ
      MetrizableCylinder (ContinuousMap.snd : C(↥X × ↥Y, ↥Y)) :=
  subCylMinusHomeomorph X Y

end CylMinusTop

/-- Membership in `cylMinusSet X Y ∪ (MetrizableJoin.right '' Yᶜ)`. -/
theorem mem_cylMinusUnionCompl_iff {X : Set M} {Y : Set N} {p : MetrizableJoin M N} :
    p ∈ cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ) ↔
      (∃ (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)),
        p = MetrizableJoin.mid m.1 (iocNegToIoo s) n.1) ∨
      ∃ n : ↥(Yᶜ), p = MetrizableJoin.right n.1 :=
  mem_subCylMinusSet_iff

section CylMinusTopAPI
variable [TopologicalSpace M] [TopologicalSpace N]

/-- Evaluation of `cylMinusUnionHomeomorph` on a join midpoint. -/
theorem cylMinusUnionHomeomorph_apply_mid [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N}
    {z : ↥(cylMinusSet X Y ∪ ((MetrizableJoin.right : N → MetrizableJoin M N) '' Yᶜ))}
    {m : ↥(Xᶜ)} {s : Set.Ioc (-1 : ℝ) 0} {n : ↥(Yᶜ)}
    (hz : z.1 = MetrizableJoin.mid m.1 (iocNegToIoo s) n.1) :
    cylMinusUnionHomeomorph X Y z = MetrizableCylinder.mkCyl (f := ContinuousMap.snd) (m, n)
      ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1], by linarith [(mem_Ioc.mp s.2).2]⟩ :=
  subCylMinusToMCFun_of_mid hz

/-- Value of `(cylMinusUnionHomeomorph X Y).symm` on `mkCyl (m, n) s`. -/
@[simp] theorem cylMinusUnionHomeomorph_symm_mkCyl [MetrizableSpace M] [MetrizableSpace N]
    (X : Set M) (Y : Set N) (m : ↥(Xᶜ)) (n : ↥(Yᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    ((cylMinusUnionHomeomorph X Y).symm
      (MetrizableCylinder.mkCyl (f := ContinuousMap.snd) (m, n) s)).1 =
      MetrizableJoin.mid m.1 (iocNegToIoo ⟨s.1 - 1, by linarith [(mem_Ioc.mp s.2).1],
        by linarith [(mem_Ioc.mp s.2).2]⟩) n.1 :=
  subCylMinusFromMCFun_mkCyl m n s

/-- Value of `(cylMinusUnionHomeomorph X Y).symm` on `mkBase n`. -/
@[simp] theorem cylMinusUnionHomeomorph_symm_mkBase [MetrizableSpace M] [MetrizableSpace N]
    (X : Set M) (Y : Set N) (n : ↥(Yᶜ)) :
    ((cylMinusUnionHomeomorph X Y).symm
      (MetrizableCylinder.mkBase (f := (ContinuousMap.snd : C(↥(Xᶜ) × ↥(Yᶜ), ↥(Yᶜ)))) n)).1 =
      MetrizableJoin.right n.1 :=
  subCylMinusFromMCFun_mkBase n

/-- Right projection of `(cylMinusUnionHomeomorph X Y).symm d`. -/
theorem cylMinusUnionHomeomorph_symm_rightProj [MetrizableSpace M] [MetrizableSpace N]
    (X : Set M) (Y : Set N)
    (d : MetrizableCylinder (ContinuousMap.snd : C(↥(Xᶜ) × ↥(Yᶜ), ↥(Yᶜ)))) (n₀ : N) :
    ((cylMinusUnionHomeomorph X Y).symm d).1.rightProj n₀ =
      (MetrizableCylinder.proj (ContinuousMap.snd : C(↥(Xᶜ) × ↥(Yᶜ), ↥(Yᶜ))) d : N) :=
  (subCylMinusFromMCFun_props d).2.1 n₀

end CylMinusTopAPI

section PlusAndTotal

variable [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

/-- The upper regular cylinder subset $C_+(\phi, H) \subseteq M \star N$. -/
def cylPlusSet (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Set (MetrizableJoin M N) :=
  { p | ∃ (m : ↥(Xᶜ)) (s : Set.Ioo (0 : ℝ) 1),
    p = MetrizableJoin.mid m.1 (iooPosToIoo (by norm_num) le_rfl s)
      (φ ⟨w.homotopy (m.1, iooPosToIcc s), w.notMem_of_pos m.1 _ (mem_Ioo.mp s.2).1⟩).1 }

/-- Definitional equation for `cylPlusSet`. -/
theorem cylPlusSet_def :
    cylPlusSet φ w = { p | ∃ (m : ↥(Xᶜ)) (s : Set.Ioo (0 : ℝ) 1),
      p = MetrizableJoin.mid m.1 (iooPosToIoo (by norm_num) le_rfl s)
        (φ ⟨w.homotopy (m.1, iooPosToIcc s), w.notMem_of_pos m.1 _ (mem_Ioo.mp s.2).1⟩).1 } :=
  by rfl

/-- The upper singular cylinder subset $C_{+,0}(\phi, H) \subseteq M \star N$. -/
def cylPlusZeroSet (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Set (MetrizableJoin M N) :=
  { p | ∃ (x : ↥X) (s : Set.Ioo (0 : ℝ) 1),
    p = MetrizableJoin.mid x.1 (iooPosToIoo (by norm_num) le_rfl s)
      (φ ⟨w.homotopy (x.1, iooPosToIcc s), w.notMem_of_pos x.1 _ (mem_Ioo.mp s.2).1⟩).1 }

/-- Definitional equation for `cylPlusZeroSet`. -/
theorem cylPlusZeroSet_def :
    cylPlusZeroSet φ w = { p | ∃ (x : ↥X) (s : Set.Ioo (0 : ℝ) 1),
      p = MetrizableJoin.mid x.1 (iooPosToIoo (by norm_num) le_rfl s)
        (φ ⟨w.homotopy (x.1, iooPosToIcc s), w.notMem_of_pos x.1 _ (mem_Ioo.mp s.2).1⟩).1 } :=
  by rfl

/-- The approaching cylinder subset $AC(\phi, H) \subseteq M \star N$. -/
def approachingCylinderSet (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Set (MetrizableJoin M N) :=
  Set.range MetrizableJoin.left ∪ cylPlusSet φ w ∪ cylPlusZeroSet φ w ∪
    cylMinusSet X Y ∪ cylMinusZeroSet X Y ∪ Set.range MetrizableJoin.right

/-- Definitional equation for `approachingCylinderSet`. -/
theorem approachingCylinderSet_def :
    approachingCylinderSet φ w =
      Set.range MetrizableJoin.left ∪ cylPlusSet φ w ∪ cylPlusZeroSet φ w ∪
        cylMinusSet X Y ∪ cylMinusZeroSet X Y ∪ Set.range MetrizableJoin.right := by rfl

/-- Characterization of membership in `approachingCylinderSet φ w`. -/
@[simp] theorem mem_approachingCylinderSet_iff {p : MetrizableJoin M N} :
    p ∈ approachingCylinderSet φ w ↔
      (∃ m : M, p = MetrizableJoin.left m) ∨ (∃ n : N, p = MetrizableJoin.right n) ∨
      (∃ (m : M) (s : Set.Ioo (0 : ℝ) 1),
        p = MetrizableJoin.mid m (iooPosToIoo (by norm_num) le_rfl s)
          (φ ⟨w.homotopy (m, iooPosToIcc s), w.notMem_of_pos m _ (mem_Ioo.mp s.2).1⟩).1) ∨
      (∃ (m : M) (s : Set.Ioc (-1 : ℝ) 0) (n : N),
        ((m ∈ Xᶜ ∧ n ∈ Yᶜ) ∨ (m ∈ X ∧ n ∈ Y)) ∧ p = MetrizableJoin.mid m (iocNegToIoo s) n) := by
  simp only [approachingCylinderSet, mem_union, mem_range, cylPlusSet, cylPlusZeroSet,
    cylMinusSet, cylMinusZeroSet, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (((((⟨m, rfl⟩ | ⟨m, s, h⟩) | ⟨x, s, h⟩) | ⟨m, s, n, h⟩) | ⟨x, s, y, h⟩) | ⟨n, rfl⟩)
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨m.1, s, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x.1, s, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m.1, s, n.1, Or.inl ⟨m.2, n.2⟩, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x.1, s, y.1, Or.inr ⟨x.2, y.2⟩, h⟩))
    · exact Or.inr (Or.inl ⟨n, rfl⟩)
  · rintro (⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨m, s, h⟩ | ⟨m, s, n, (⟨hm, hn⟩ | ⟨hx, hy⟩), h⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨m, rfl⟩))))
    · exact Or.inr ⟨n, rfl⟩
    · by_cases hm : m ∈ X
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨m, hm⟩, s, h⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨m, hm⟩, s, h⟩))))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨m, hm⟩, s, ⟨n, hn⟩, h⟩))
    · exact Or.inl (Or.inr ⟨⟨m, hx⟩, s, ⟨n, hy⟩, h⟩)

/-- The **approaching cylinder** $AC(\phi, H)$ realized as `approachingCylinderSet φ w`. -/
@[expose] def ApproachingCylinder {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) : Type max u v :=
  ↥(approachingCylinderSet φ w)

namespace ApproachingCylinder

/-- Subspace topology on `ApproachingCylinder φ w`. -/
@[no_expose] instance instTopologicalSpace {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {w : AdditiveNegligibleWitness X} : TopologicalSpace (ApproachingCylinder φ w) :=
  inferInstanceAs (TopologicalSpace ↥(approachingCylinderSet φ w))

/-- Metrizability of `ApproachingCylinder φ w` when `M` and `N` are metrizable. -/
instance instMetrizableSpace [MetrizableSpace M] [MetrizableSpace N]
    {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    MetrizableSpace (ApproachingCylinder φ w) :=
  inferInstanceAs (MetrizableSpace ↥(approachingCylinderSet φ w))

/-- Canonical inclusion `ApproachingCylinder φ w → MetrizableJoin M N`. -/
@[expose] def toJoin {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : ApproachingCylinder φ w) : MetrizableJoin M N := z.1

/-- Definitional equation for `ApproachingCylinder.toJoin`. -/
theorem toJoin_def {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : ApproachingCylinder φ w) : z.toJoin = z.1 := by rfl

/-- Membership of `z.toJoin` in `approachingCylinderSet φ w`. -/
theorem toJoin_mem {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : ApproachingCylinder φ w) : z.toJoin ∈ approachingCylinderSet φ w := z.2

/-- Extensionality for `ApproachingCylinder φ w` via `toJoin`. -/
@[ext] theorem ext {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    {z₁ z₂ : ApproachingCylinder φ w} (h : z₁.toJoin = z₂.toJoin) : z₁ = z₂ := Subtype.ext h

/-- Injectivity of `ApproachingCylinder.toJoin`. -/
theorem toJoin_injective {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    Injective (toJoin (φ := φ) (w := w)) := Subtype.val_injective

/-- `ApproachingCylinder.toJoin` is a topological embedding. -/
theorem isEmbedding_toJoin {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    IsEmbedding (toJoin (φ := φ) (w := w)) := IsEmbedding.subtypeVal

end ApproachingCylinder

/-- The **fine shape cylinder** subset $FC(\phi, H) \subseteq AC(\phi, H)$. -/
def fineShapeSub (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Set (ApproachingCylinder φ w) :=
  { z | z.toJoin ∈ (MetrizableJoin.left '' X) ∪ cylPlusZeroSet φ w ∪
    cylMinusZeroSet X Y ∪ (MetrizableJoin.right '' Y) }

/-- Definitional equation for `fineShapeSub`. -/
theorem fineShapeSub_def :
    fineShapeSub φ w = { z : ApproachingCylinder φ w |
      z.toJoin ∈ (MetrizableJoin.left '' X) ∪ cylPlusZeroSet φ w ∪
        cylMinusZeroSet X Y ∪ (MetrizableJoin.right '' Y) } := by rfl

/-- Characterization of membership in `fineShapeSub φ w`. -/
theorem mem_fineShapeSub_iff {z : ApproachingCylinder φ w} :
    z ∈ fineShapeSub φ w ↔
      (∃ x ∈ X, z.toJoin = MetrizableJoin.left x) ∨
      (∃ y ∈ Y, z.toJoin = MetrizableJoin.right y) ∨
      (∃ (x : ↥X) (s : Set.Ioo (0 : ℝ) 1),
        z.toJoin = MetrizableJoin.mid x.1 (iooPosToIoo (by norm_num) le_rfl s)
          (φ ⟨w.homotopy (x.1, iooPosToIcc s), w.notMem_of_pos x.1 _ (mem_Ioo.mp s.2).1⟩).1) ∨
      (∃ (x : ↥X) (s : Set.Ioc (-1 : ℝ) 0) (y : ↥Y),
        z.toJoin = MetrizableJoin.mid x.1 (iocNegToIoo s) y.1) := by
  simp only [fineShapeSub, mem_ofPred_eq, mem_union, mem_image, cylPlusZeroSet, cylMinusZeroSet]
  refine ⟨?_, ?_⟩
  · rintro (((⟨x, hx, h⟩ | ⟨x, s, h⟩) | ⟨x, s, y, h⟩) | ⟨y, hy, h⟩)
    · exact Or.inl ⟨x, hx, h.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x, s, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, s, y, h⟩))
    · exact Or.inr (Or.inl ⟨y, hy, h.symm⟩)
  · rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩ | ⟨x, s, h⟩ | ⟨x, s, y, h⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨x, hx, h.symm⟩))
    · exact Or.inr ⟨y, hy, h.symm⟩
    · exact Or.inl (Or.inl (Or.inr ⟨x, s, h⟩))
    · exact Or.inl (Or.inr ⟨x, s, y, h⟩)

/-- Membership in `fineShapeSub φ w` at a left join point. -/
theorem mem_fineShapeSub_of_toJoin_left {z : ApproachingCylinder φ w} {m : M}
    (h : z.toJoin = MetrizableJoin.left m) : z ∈ fineShapeSub φ w ↔ m ∈ X := by
  simp only [mem_fineShapeSub_iff, h]; refine ⟨?_, fun hm ↦ Or.inl ⟨m, hm, rfl⟩⟩
  rintro (⟨x, hx, h1⟩ | ⟨y, _, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩)
  · exact MetrizableJoin.left_inj.mp h1 ▸ hx
  · exact False.elim (MetrizableJoin.left_ne_right m y h1)
  · exact False.elim (MetrizableJoin.left_ne_mid m x.1 _ _ h1)
  · exact False.elim (MetrizableJoin.left_ne_mid m x.1 _ _ h1)

/-- Membership in `fineShapeSub φ w` at a right join point. -/
theorem mem_fineShapeSub_of_toJoin_right {z : ApproachingCylinder φ w} {n : N}
    (h : z.toJoin = MetrizableJoin.right n) : z ∈ fineShapeSub φ w ↔ n ∈ Y := by
  simp only [mem_fineShapeSub_iff, h]; refine ⟨?_, fun hn ↦ Or.inr (Or.inl ⟨n, hn, rfl⟩)⟩
  rintro (⟨x, _, h1⟩ | ⟨y, hy, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩)
  · exact False.elim (MetrizableJoin.left_ne_right x n h1.symm)
  · exact MetrizableJoin.right_inj.mp h1 ▸ hy
  · exact False.elim (MetrizableJoin.right_ne_mid n x.1 _ _ h1)
  · exact False.elim (MetrizableJoin.right_ne_mid n x.1 _ _ h1)

/-- Membership in `fineShapeSub φ w` at an interior join point. -/
theorem mem_fineShapeSub_of_toJoin_mid {z : ApproachingCylinder φ w} {m : M}
    {s : Set.Ioo (-1 : ℝ) 1} {n : N} (h : z.toJoin = MetrizableJoin.mid m s n) :
    z ∈ fineShapeSub φ w ↔ m ∈ X := by
  refine ⟨fun hz ↦ ?_, fun hm ↦ ?_⟩
  · rcases (mem_fineShapeSub_iff φ w).mp hz with
      ⟨x, _, h1⟩ | ⟨y, _, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩
    · exact False.elim (MetrizableJoin.left_ne_mid x m _ _ (h1.symm.trans h))
    · exact False.elim (MetrizableJoin.right_ne_mid y m _ _ (h1.symm.trans h))
    · exact (MetrizableJoin.mid_inj.mp (h.symm.trans h1)).1 ▸ x.2
    · exact (MetrizableJoin.mid_inj.mp (h.symm.trans h1)).1 ▸ x.2
  · have hmem := z.toJoin_mem; rw [h] at hmem
    rcases (mem_approachingCylinderSet_iff φ w).mp hmem with
      ⟨m', h1⟩ | ⟨n', h1⟩ | ⟨m', s', h1⟩ | ⟨m', s', n', (⟨hm', _⟩ | ⟨_, hy'⟩), h1⟩
    · exact False.elim (MetrizableJoin.left_ne_mid m' m _ _ h1.symm)
    · exact False.elim (MetrizableJoin.right_ne_mid n' m _ _ h1.symm)
    · obtain ⟨rfl, hs', hn'⟩ := MetrizableJoin.mid_inj.mp h1
      exact (mem_fineShapeSub_iff φ w).mpr
        (Or.inr (Or.inr (Or.inl ⟨⟨m, hm⟩, s', h.trans (by rw [hs', hn'])⟩)))
    · exact False.elim (hm' ((MetrizableJoin.mid_inj.mp h1).1 ▸ hm))
    · obtain ⟨rfl, hs', rfl⟩ := MetrizableJoin.mid_inj.mp h1
      exact (mem_fineShapeSub_iff φ w).mpr
        (Or.inr (Or.inr (Or.inr ⟨⟨m, hm⟩, s', ⟨n, hy'⟩, h.trans (by rw [hs'])⟩)))

/-- Characterization of membership in `(fineShapeSub φ w)ᶜ`. -/
theorem mem_compl_fineShapeSub_iff {z : ApproachingCylinder φ w} :
    z ∈ (fineShapeSub φ w)ᶜ ↔
      (∃ m ∈ Xᶜ, z.toJoin = MetrizableJoin.left m) ∨
      (∃ n ∈ Yᶜ, z.toJoin = MetrizableJoin.right n) ∨
      (∃ (m : ↥(Xᶜ)) (s : Set.Ioo (0 : ℝ) 1),
        z.toJoin = MetrizableJoin.mid m.1 (iooPosToIoo (by norm_num) le_rfl s)
          (φ ⟨w.homotopy (m.1, iooPosToIcc s),
            w.notMem_of_pos m.1 _ (mem_Ioo.mp s.2).1⟩).1) ∨
      (∃ (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)),
        z.toJoin = MetrizableJoin.mid m.1 (iocNegToIoo s) n.1) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rw [mem_compl_iff] at hz
    rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
      ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, (⟨hm, hn⟩ | ⟨hx, _⟩), h⟩
    · exact Or.inl ⟨m, (mem_fineShapeSub_of_toJoin_left φ w h).not.mp hz, h⟩
    · exact Or.inr (Or.inl ⟨n, (mem_fineShapeSub_of_toJoin_right φ w h).not.mp hz, h⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨⟨m, (mem_fineShapeSub_of_toJoin_mid φ w h).not.mp hz⟩, s, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨m, hm⟩, s, ⟨n, hn⟩, h⟩))
    · exact False.elim (hz ((mem_fineShapeSub_of_toJoin_mid φ w h).mpr hx))
  · rintro (⟨m, hm, h⟩ | ⟨n, hn, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩)
    · rwa [mem_compl_iff, mem_fineShapeSub_of_toJoin_left φ w h]
    · rwa [mem_compl_iff, mem_fineShapeSub_of_toJoin_right φ w h]
    · rw [mem_compl_iff, mem_fineShapeSub_of_toJoin_mid φ w h]; exact m.2
    · rw [mem_compl_iff, mem_fineShapeSub_of_toJoin_mid φ w h]; exact m.2

/-- The **fine shape cylinder** $FC(\phi, H)$ as a subspace of `ApproachingCylinder φ w`. -/
@[expose] def FineShapeCylinder {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) : Type max u v :=
  ↥(fineShapeSub φ w)

namespace FineShapeCylinder

/-- Subspace topology on `FineShapeCylinder φ w`. -/
@[no_expose] instance instTopologicalSpace {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {w : AdditiveNegligibleWitness X} : TopologicalSpace (FineShapeCylinder φ w) :=
  inferInstanceAs (TopologicalSpace ↥(fineShapeSub φ w))

/-- Metrizability of `FineShapeCylinder φ w` when `M` and `N` are metrizable. -/
instance instMetrizableSpace [MetrizableSpace M] [MetrizableSpace N]
    {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    MetrizableSpace (FineShapeCylinder φ w) :=
  inferInstanceAs (MetrizableSpace ↥(fineShapeSub φ w))

/-- Inclusion of `FineShapeCylinder φ w` into `ApproachingCylinder φ w` is an embedding. -/
theorem isEmbedding_val {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    IsEmbedding (Subtype.val : FineShapeCylinder φ w → ApproachingCylinder φ w) :=
  IsEmbedding.subtypeVal

/-- Canonical inclusion `FineShapeCylinder φ w → ApproachingCylinder φ w`. -/
@[expose] def toAC {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : FineShapeCylinder φ w) : ApproachingCylinder φ w := z.1

/-- Definitional equation for `FineShapeCylinder.toAC`. -/
theorem toAC_def {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : FineShapeCylinder φ w) : z.toAC = z.1 := by rfl

/-- Membership of `z.toAC` in `fineShapeSub φ w`. -/
theorem toAC_mem {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    (z : FineShapeCylinder φ w) : z.toAC ∈ fineShapeSub φ w := z.2

/-- Extensionality for `FineShapeCylinder φ w` via `toAC`. -/
@[ext] theorem ext {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    {z₁ z₂ : FineShapeCylinder φ w} (h : z₁.toAC = z₂.toAC) : z₁ = z₂ := Subtype.ext h

/-- Injectivity of `FineShapeCylinder.toAC`. -/
theorem toAC_injective {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    Injective (toAC (φ := φ) (w := w)) := Subtype.val_injective

/-- Range of `FineShapeCylinder.toAC` in `ApproachingCylinder φ w`. -/
@[simp] theorem range_toAC {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    Set.range (toAC (φ := φ) (w := w)) = fineShapeSub φ w := Subtype.range_coe

/-- `FineShapeCylinder.toAC` is a topological embedding. -/
theorem isEmbedding_toAC {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X} :
    IsEmbedding (toAC (φ := φ) (w := w)) := IsEmbedding.subtypeVal

end FineShapeCylinder

/-- Upper constructor `(m, s) ↦ AC(φ, w)` for `s ∈ (0, 1]`. -/
noncomputable def mkUpperAC (m : M) (s : Set.Ioc (0 : ℝ) 1) : ApproachingCylinder φ w :=
  ⟨if hs : s.1 = 1 then MetrizableJoin.left m
    else MetrizableJoin.mid m (iooPosToIoo (by norm_num) le_rfl
      ⟨s.1, (mem_Ioc.mp s.2).1, lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs⟩)
      (φ ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩).1, by
    split_ifs with hs
    · exact (mem_approachingCylinderSet_iff φ w).mpr (Or.inl ⟨m, rfl⟩)
    · exact (mem_approachingCylinderSet_iff φ w).mpr (Or.inr (Or.inr (Or.inl
        ⟨m, ⟨s.1, (mem_Ioc.mp s.2).1, lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs⟩, rfl⟩)))⟩

/-- Join representation of `mkUpperAC` at `s = 1`. -/
@[simp] theorem toJoin_mkUpperAC_one (m : M) :
    (mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩).toJoin = MetrizableJoin.left m := by
  dsimp [mkUpperAC, ApproachingCylinder.toJoin]; simp

/-- Join representation of `mkUpperAC` for `s < 1`. -/
theorem toJoin_mkUpperAC_of_lt (m : M) {s : Set.Ioc (0 : ℝ) 1} (hs : s.1 < 1) :
    (mkUpperAC φ w m s).toJoin = MetrizableJoin.mid m
      (iooPosToIoo (by norm_num) le_rfl ⟨s.1, (mem_Ioc.mp s.2).1, hs⟩)
      (φ ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩).1 := by
  dsimp [mkUpperAC, ApproachingCylinder.toJoin]; exact dite_eq_right hs.ne

/-- Membership of `mkUpperAC φ w m s` in `fineShapeSub φ w`. -/
@[simp] theorem mkUpperAC_mem_fineShapeSub_iff (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    mkUpperAC φ w m s ∈ fineShapeSub φ w ↔ m ∈ X := by
  by_cases hs : s.1 = 1
  · rw [show s = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hs]
    exact mem_fineShapeSub_of_toJoin_left φ w (toJoin_mkUpperAC_one φ w m)
  · exact mem_fineShapeSub_of_toJoin_mid φ w
      (toJoin_mkUpperAC_of_lt φ w m (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs))

/-- Lower constructor `(m, s, n) ↦ AC(φ, w)` for `s ∈ (-1, 0]` and compatible `(m, n)`. -/
def mkLowerAC (m : M) (s : Set.Ioc (-1 : ℝ) 0) (n : N)
    (hmn : (m ∈ Xᶜ ∧ n ∈ Yᶜ) ∨ (m ∈ X ∧ n ∈ Y)) : ApproachingCylinder φ w :=
  ⟨MetrizableJoin.mid m (iocNegToIoo s) n,
    (mem_approachingCylinderSet_iff φ w).mpr (Or.inr (Or.inr (Or.inr ⟨m, s, n, hmn, rfl⟩)))⟩

/-- Join representation of `mkLowerAC`. -/
@[simp] theorem toJoin_mkLowerAC (m : M) (s : Set.Ioc (-1 : ℝ) 0) (n : N)
    (hmn : (m ∈ Xᶜ ∧ n ∈ Yᶜ) ∨ (m ∈ X ∧ n ∈ Y)) :
    (mkLowerAC φ w m s n hmn).toJoin = MetrizableJoin.mid m (iocNegToIoo s) n := by rfl

/-- Membership of `mkLowerAC` in `fineShapeSub φ w`. -/
@[simp] theorem mkLowerAC_mem_fineShapeSub_iff (m : M) (s : Set.Ioc (-1 : ℝ) 0) (n : N)
    (hmn : (m ∈ Xᶜ ∧ n ∈ Yᶜ) ∨ (m ∈ X ∧ n ∈ Y)) :
    mkLowerAC φ w m s n hmn ∈ fineShapeSub φ w ↔ m ∈ X :=
  mem_fineShapeSub_of_toJoin_mid φ w (toJoin_mkLowerAC φ w m s n hmn)

/-- Standard inclusion `M → ApproachingCylinder φ w` sending `m` to `left m`. -/
noncomputable def inclDomAC [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) : C(M, ApproachingCylinder φ w) where
  toFun m := ⟨MetrizableJoin.left m, (mem_approachingCylinderSet_iff φ w).mpr (Or.inl ⟨m, rfl⟩)⟩
  continuous_toFun := ApproachingCylinder.isEmbedding_toJoin.continuous_iff.mpr
    MetrizableJoin.isClosedEmbedding_left.continuous

/-- Join representation of `inclDomAC`. -/
@[simp] theorem toJoin_inclDomAC [MetrizableSpace M] [MetrizableSpace N] (m : M) :
    (inclDomAC φ w m).toJoin = MetrizableJoin.left m := by rfl

/-- `inclDomAC` agrees with `mkUpperAC φ w m 1`. -/
@[simp] theorem mkUpperAC_one [MetrizableSpace M] [MetrizableSpace N] (m : M) :
    mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩ = inclDomAC φ w m :=
  ApproachingCylinder.ext (toJoin_mkUpperAC_one φ w m)

private lemma isClosedEmbedding_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} {g : B → C} (hg : IsEmbedding g)
    (hgf : IsClosedEmbedding (g ∘ f)) : IsClosedEmbedding f := by
  refine ⟨hg.of_comp_iff.mp hgf.isEmbedding, ?_⟩
  have hr : Set.range f = g ⁻¹' Set.range (g ∘ f) := by
    ext b; simp only [mem_range, mem_preimage, comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ rfl⟩, fun ⟨a, ha⟩ ↦ ⟨a, hg.injective ha⟩⟩
  rw [hr]; exact hgf.isClosed_range.preimage hg.continuous

/-- `inclDomAC` is a closed topological embedding. -/
theorem isClosedEmbedding_inclDomAC [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (inclDomAC φ w) :=
  isClosedEmbedding_of_comp ApproachingCylinder.isEmbedding_toJoin
    MetrizableJoin.isClosedEmbedding_left

/-- Standard inclusion `N → ApproachingCylinder φ w` sending `n` to `right n`. -/
noncomputable def inclCodAC [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) : C(N, ApproachingCylinder φ w) where
  toFun n :=
    ⟨MetrizableJoin.right n, (mem_approachingCylinderSet_iff φ w).mpr (Or.inr (Or.inl ⟨n, rfl⟩))⟩
  continuous_toFun := ApproachingCylinder.isEmbedding_toJoin.continuous_iff.mpr
    MetrizableJoin.isClosedEmbedding_right.continuous

/-- Join representation of `inclCodAC`. -/
@[simp] theorem toJoin_inclCodAC [MetrizableSpace M] [MetrizableSpace N] (n : N) :
    (inclCodAC φ w n).toJoin = MetrizableJoin.right n := by rfl

/-- `inclCodAC` is a closed topological embedding. -/
theorem isClosedEmbedding_inclCodAC [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (inclCodAC φ w) :=
  isClosedEmbedding_of_comp ApproachingCylinder.isEmbedding_toJoin
    MetrizableJoin.isClosedEmbedding_right

/-- Preimage of `fineShapeSub φ w` under `inclDomAC φ w` is `X`. -/
@[simp] theorem preimage_inclDomAC_fineShapeSub [MetrizableSpace M] [MetrizableSpace N] :
    inclDomAC φ w ⁻¹' fineShapeSub φ w = X :=
  Set.ext fun m ↦ mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w m)

/-- Preimage of `fineShapeSub φ w` under `inclCodAC φ w` is `Y`. -/
@[simp] theorem preimage_inclCodAC_fineShapeSub [MetrizableSpace M] [MetrizableSpace N] :
    inclCodAC φ w ⁻¹' fineShapeSub φ w = Y :=
  Set.ext fun n ↦ mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w n)

/-- Standard inclusion `↥X → FineShapeCylinder φ w`. -/
noncomputable def inclDomFC [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) : C(↥X, FineShapeCylinder φ w) where
  toFun x := ⟨inclDomAC φ w x.1, by
    rw [← mem_preimage, preimage_inclDomAC_fineShapeSub (φ := φ) (w := w)]; exact x.2⟩
  continuous_toFun := FineShapeCylinder.isEmbedding_val.continuous_iff.mpr
    ((inclDomAC φ w).continuous.comp continuous_subtype_val)

/-- Commutation of `inclDomFC` with `inclDomAC` in `ApproachingCylinder φ w`. -/
@[simp] theorem coe_inclDomFC [MetrizableSpace M] [MetrizableSpace N] (x : ↥X) :
    (inclDomFC φ w x).1 = inclDomAC φ w x.1 := by rfl

/-- Variant of `coe_inclDomFC` for `m ∈ X`. -/
theorem inclDomAC_eq_coe_inclDomFC [MetrizableSpace M] [MetrizableSpace N]
    (m : M) (hm : m ∈ X) : inclDomAC φ w m = (inclDomFC φ w ⟨m, hm⟩).1 := by rfl

/-- Standard inclusion `↥Y → FineShapeCylinder φ w`. -/
noncomputable def inclCodFC [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) : C(↥Y, FineShapeCylinder φ w) where
  toFun y := ⟨inclCodAC φ w y.1, by
    rw [← mem_preimage, preimage_inclCodAC_fineShapeSub (φ := φ) (w := w)]; exact y.2⟩
  continuous_toFun := FineShapeCylinder.isEmbedding_val.continuous_iff.mpr
    ((inclCodAC φ w).continuous.comp continuous_subtype_val)

/-- Commutation of `inclCodFC` with `inclCodAC` in `ApproachingCylinder φ w`. -/
@[simp] theorem coe_inclCodFC [MetrizableSpace M] [MetrizableSpace N] (y : ↥Y) :
    (inclCodFC φ w y).1 = inclCodAC φ w y.1 := by rfl

/-- Variant of `coe_inclCodFC` for `n ∈ Y`. -/
theorem inclCodAC_eq_coe_inclCodFC [MetrizableSpace M] [MetrizableSpace N]
    (n : N) (hn : n ∈ Y) : inclCodAC φ w n = (inclCodFC φ w ⟨n, hn⟩).1 := by rfl

/-- `inclDomFC` is a closed topological embedding whenever `X` is closed in `M`. -/
theorem isClosedEmbedding_inclDomFC [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (inclDomFC φ w) :=
  isClosedEmbedding_of_comp FineShapeCylinder.isEmbedding_val
    ((isClosedEmbedding_inclDomAC φ w).comp w.isClosed.isClosedEmbedding_subtypeVal)

/-- `inclCodFC` is a closed topological embedding whenever `Y` is closed in `N`. -/
theorem isClosedEmbedding_inclCodFC [MetrizableSpace M] [MetrizableSpace N] (hY : IsClosed Y) :
    IsClosedEmbedding (inclCodFC φ w) :=
  isClosedEmbedding_of_comp FineShapeCylinder.isEmbedding_val
    ((isClosedEmbedding_inclCodAC φ w).comp hY.isClosedEmbedding_subtypeVal)

/-- Disjointness of the images of `M` and `N` in `ApproachingCylinder φ w`. -/
@[simp] theorem range_inclDomAC_inter_range_inclCodAC [MetrizableSpace M] [MetrizableSpace N] :
    Set.range (inclDomAC φ w) ∩ Set.range (inclCodAC φ w) = ∅ := by
  ext z; simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨m, rfl⟩ ⟨n, hn⟩
  exact MetrizableJoin.left_ne_right m n (congrArg ApproachingCylinder.toJoin hn).symm

/-- Disjointness of the images of `X` and `Y` in `FineShapeCylinder φ w`. -/
@[simp] theorem range_inclDomFC_inter_range_inclCodFC [MetrizableSpace M] [MetrizableSpace N] :
    Set.range (inclDomFC φ w) ∩ Set.range (inclCodFC φ w) = ∅ := by
  ext z; simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, rfl⟩ ⟨y, hy⟩
  exact MetrizableJoin.left_ne_right x.1 y.1
    (congrArg (fun k : FineShapeCylinder φ w ↦ k.1.toJoin) hy).symm


/-- `mkUpperAC` lies outside `fineShapeSub φ w` when `m ∈ Xᶜ`. -/
theorem mem_compl_fineShapeSub_of_mkUpper {m : ↥(Xᶜ)} {s : Set.Ioc (0 : ℝ) 1} :
    mkUpperAC φ w m.1 s ∈ (fineShapeSub φ w)ᶜ :=
  fun h ↦ m.2 ((mkUpperAC_mem_fineShapeSub_iff φ w m.1 s).mp h)

/-- `mkLowerAC` lies outside `fineShapeSub φ w` when `m ∈ Xᶜ` and `n ∈ Yᶜ`. -/
theorem mem_compl_fineShapeSub_of_mkLower (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)) :
    mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩) ∈ (fineShapeSub φ w)ᶜ :=
  fun h ↦ m.2 ((mkLowerAC_mem_fineShapeSub_iff φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩)).mp h)

end PlusAndTotal

/-- Default approaching cylinder $AC(\phi)$ (`fSh_frac.tex:1757-1765`). -/
noncomputable abbrev ApproachingCylinderDefault {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (hX : IsAdditiveDeformationNegligible X) : Type max u v :=
  ApproachingCylinder φ (AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hX)

/-- Default fine shape cylinder $FC(\phi)$ (`fSh_frac.tex:1757-1765`). -/
noncomputable abbrev FineShapeCylinderDefault {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (hX : IsAdditiveDeformationNegligible X) : Type max u v :=
  FineShapeCylinder φ (AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hX)

end Cylinders
end DefinitionACFC

/-! ### 2. Upper Half and Complement Gluing (Proposition 6.3(1)) -/

section Prop62Part1

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

private lemma upperHalf_props (m : M) (s : Set.Ioc (0 : ℝ) 1) (m₀ : M) :
    0 < (mkUpperAC φ w m s).toJoin.coord ∧
      (mkUpperAC φ w m s).toJoin.leftProj m₀ = m ∧ (mkUpperAC φ w m s).toJoin.coord = s.1 := by
  by_cases hs : s.1 = 1
  · rw [show s = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hs, toJoin_mkUpperAC_one,
      MetrizableJoin.coord_left, MetrizableJoin.leftProj_left]
    exact ⟨zero_lt_one, rfl, by simp⟩
  · rw [toJoin_mkUpperAC_of_lt φ w m (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs),
      MetrizableJoin.coord_mid, MetrizableJoin.leftProj_mid]
    exact ⟨(mem_Ioc.mp s.2).1, rfl, rfl⟩

private noncomputable def upperHalfToProdFun
    (z : { z : ApproachingCylinder φ w // 0 < z.toJoin.coord }) : M × Set.Ioc (0 : ℝ) 1 :=
  (match hz : z.1.toJoin with
    | MetrizableJoin.left m => m
    | MetrizableJoin.mid m _ _ => m
    | MetrizableJoin.right _ => False.elim (by
        have hpos := z.2; rw [hz, MetrizableJoin.coord_right] at hpos; linarith),
    ⟨z.1.toJoin.coord, z.2, z.1.toJoin.coord_le_one⟩)

private lemma upperHalfToProdFun_fst
    (z : { z : ApproachingCylinder φ w // 0 < z.toJoin.coord }) (m₀ : M) :
    (upperHalfToProdFun φ w z).1 = z.1.toJoin.leftProj m₀ := by
  dsimp [upperHalfToProdFun]; split <;> rename_i hz
  · rw [hz, MetrizableJoin.leftProj_left]
  · rw [hz, MetrizableJoin.leftProj_mid]
  · exfalso; have hp := z.2; rw [hz, MetrizableJoin.coord_right] at hp; linarith

private lemma eq_mkUpperAC_of_coord_pos {z : ApproachingCylinder φ w} (hz : 0 < z.toJoin.coord) :
    ∃ (m : M) (s : Set.Ioc (0 : ℝ) 1), z = mkUpperAC φ w m s := by
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨_, h⟩ | ⟨m, s, h⟩ | ⟨_, s, _, _, h⟩
  · exact ⟨m, ⟨1, zero_lt_one, le_rfl⟩, ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h])⟩
  · exfalso; rw [h, MetrizableJoin.coord_right] at hz; linarith
  · refine ⟨m, ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩, ApproachingCylinder.ext ?_⟩
    rw [toJoin_mkUpperAC_of_lt φ w m (mem_Ioo.mp s.2).2, h]; rfl
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
    dsimp [iocNegToIoo] at hz; linarith [(mem_Ioc.mp s.2).2]

/-- **Proposition 6.3(1a)** (`fSh_frac.tex:1625-1626, 1646-1660`): homeomorphism identifying
the upper half $M \cup C_+(\phi, H) \cup C_{+,0}(\phi, H)$ of `ApproachingCylinder φ w`
with $M \times (0, 1]$. -/
noncomputable def upperHalfHomeomorph [MetrizableSpace M] [MetrizableSpace N] :
    { z : ApproachingCylinder φ w // 0 < z.toJoin.coord } ≃ₜ M × Set.Ioc (0 : ℝ) 1 where
  toFun := upperHalfToProdFun φ w
  invFun p := ⟨mkUpperAC φ w p.1 p.2, (upperHalf_props φ w p.1 p.2 p.1).1⟩
  left_inv z := by
    obtain ⟨m, s, hzm⟩ := eq_mkUpperAC_of_coord_pos φ w z.2
    have h1 : (upperHalfToProdFun φ w z).1 = m := by
      rw [upperHalfToProdFun_fst φ w z m, hzm, (upperHalf_props φ w m s m).2.1]
    have h2 : (upperHalfToProdFun φ w z).2 = s := Subtype.ext <| by
      dsimp [upperHalfToProdFun]; rw [hzm, (upperHalf_props φ w m s m).2.2]
    exact Subtype.ext (by dsimp only; rw [h1, h2, ← hzm])
  right_inv p := by
    ext1
    · rw [upperHalfToProdFun_fst φ w _ p.1, (upperHalf_props φ w p.1 p.2 p.1).2.1]
    · ext; dsimp [upperHalfToProdFun]; rw [(upperHalf_props φ w p.1 p.2 p.1).2.2]
  continuous_toFun := SeqContinuous.continuous fun u z hu ↦ by
    have hz := ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu)
    obtain ⟨m, s, hzm⟩ := eq_mkUpperAC_of_coord_pos φ w z.2
    have hseq : Tendsto (fun k ↦ (u k).1.toJoin.coord) atTop (𝓝 s.1) ∧
        Tendsto (fun k ↦ (u k).1.toJoin.leftProj m) atTop (𝓝 m) := by
      rw [hzm] at hz
      by_cases hs1 : s.1 = 1
      · rw [show s = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hs1, toJoin_mkUpperAC_one,
          MetrizableJoin.tendsto_left_iff_seq] at hz; simpa [hs1] using hz
      · rw [toJoin_mkUpperAC_of_lt φ w m (lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs1),
          MetrizableJoin.tendsto_mid_iff_seq] at hz; exact ⟨hz.1, hz.2.1⟩
    rw [nhds_prod_eq, tendsto_prod_iff']
    exact ⟨by simpa [upperHalfToProdFun_fst φ w z m, hzm,
        (upperHalf_props φ w m s m).2.1] using
        hseq.2.congr fun k ↦ (upperHalfToProdFun_fst φ w (u k) m).symm,
      by rw [tendsto_subtype_rng]; simpa [upperHalfToProdFun, hzm,
        (upperHalf_props φ w m s m).2.2] using hseq.1⟩
  continuous_invFun := SeqContinuous.continuous fun u p hu ↦ by
    rw [tendsto_subtype_rng, ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff]
    rw [nhds_prod_eq, tendsto_prod_iff'] at hu
    have hu2 : Tendsto (fun k ↦ ((u k).2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hu.2
    have hH : Tendsto (fun k ↦ w.homotopy ((u k).1, iocPosToIcc (u k).2)) atTop
        (𝓝 (w.homotopy (p.1, iocPosToIcc p.2))) :=
      w.homotopy.continuous.continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hu.1.prodMk (tendsto_subtype_rng.mpr hu2))
    by_cases hp1 : p.2.1 = 1
    · rw [show p.2 = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hp1, toJoin_mkUpperAC_one,
        MetrizableJoin.tendsto_left_iff_seq]
      exact ⟨(hp1 ▸ hu2).congr fun k ↦ (upperHalf_props φ w (u k).1 (u k).2 p.1).2.2.symm,
        hu.1.congr fun k ↦ (upperHalf_props φ w (u k).1 (u k).2 p.1).2.1.symm⟩
    · have hlt : p.2.1 < 1 := lt_of_le_of_ne (mem_Ioc.mp p.2.2).2 hp1
      rw [toJoin_mkUpperAC_of_lt φ w p.1 hlt, MetrizableJoin.tendsto_mid_iff_seq]
      have hev := hu2.eventually (Iio_mem_nhds hlt)
      let xSeq : ℕ → ↥(Xᶜ) := fun k ↦
        ⟨w.homotopy ((u k).1, iocPosToIcc (u k).2), w.notMem_of_pos _ _ (mem_Ioc.mp (u k).2.2).1⟩
      refine ⟨hu2.congr' (hev.mono fun k _ ↦
          (upperHalf_props φ w (u k).1 (u k).2 p.1).2.2.symm),
        hu.1.congr fun k ↦ (upperHalf_props φ w (u k).1 (u k).2 p.1).2.1.symm,
        ((continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr hH : Tendsto xSeq atTop _)).congr' (hev.mono fun k hk ↦ ?_)⟩
      dsimp [Function.comp_apply, xSeq]
      rw [toJoin_mkUpperAC_of_lt φ w (u k).1 hk, MetrizableJoin.rightProj_mid]


/-- Join coordinate of `mkUpperAC φ w m s`. -/
@[simp] theorem toJoin_mkUpperAC_coord (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    (mkUpperAC φ w m s).toJoin.coord = s.1 :=
  (upperHalf_props φ w m s m).2.2

/-- Left projection of `mkUpperAC φ w m s`. -/
@[simp] theorem toJoin_mkUpperAC_leftProj (m m₀ : M) (s : Set.Ioc (0 : ℝ) 1) :
    (mkUpperAC φ w m s).toJoin.leftProj m₀ = m :=
  (upperHalf_props φ w m s m₀).2.1

/-- Inverse of `upperHalfHomeomorph` sends `(m, s)` to `mkUpperAC φ w m s`. -/
@[simp] theorem coe_upperHalfHomeomorph_symm_apply [MetrizableSpace M] [MetrizableSpace N]
    (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    ((upperHalfHomeomorph φ w).symm (m, s)).1 = mkUpperAC φ w m s := by
  dsimp only [upperHalfHomeomorph]; rfl

/-- Graph map $p : M \setminus X \to (M \setminus X) \times (N \setminus Y)$,
$m \mapsto (m, \phi(m))$. -/
@[expose] def graphMap : C(↥(Xᶜ), ↥(Xᶜ) × ↥(Yᶜ)) := (ContinuousMap.id ↥(Xᶜ)).prodMk φ

/-- Definitional equation for `graphMap`. -/
@[simp] theorem graphMap_apply (m : ↥(Xᶜ)) : graphMap φ m = (m, φ m) := by rfl

/-- Graph range $\Gamma_\phi \subseteq (M \setminus X) \times (N \setminus Y)$ is closed when
`N` is $T_2$. -/
theorem isClosed_range_graphMap [T2Space N] : IsClosed (Set.range (graphMap φ)) := by
  have heq : Set.range (graphMap φ) = { p : ↥(Xᶜ) × ↥(Yᶜ) | φ p.1 = p.2 } := by
    ext ⟨m, n⟩; simp only [mem_range, mem_ofPred_eq, graphMap_apply, Prod.mk.injEq]
    exact ⟨fun ⟨a, ha, hφ⟩ ↦ ha ▸ hφ, fun h ↦ ⟨m, rfl, h⟩⟩
  rw [heq]; exact isClosed_eq (φ.continuous.comp continuous_fst) continuous_snd

/-- Graph map restricted to its range $p_\Gamma : M \setminus X \to \Gamma_\phi$. -/
@[expose] def graphSubMap : C(↥(Xᶜ), ↥(Set.range (graphMap φ))) where
  toFun m := ⟨graphMap φ m, mem_range_self m⟩
  continuous_toFun := (graphMap φ).continuous.subtype_mk _

/-- Evaluation of `graphSubMap`. -/
@[simp] theorem coe_graphSubMap_apply (m : ↥(Xᶜ)) :
    (graphSubMap φ m : ↥(Xᶜ) × ↥(Yᶜ)) = (m, φ m) := by rfl

/-- Homeomorphism $M \setminus X \simeq_t \Gamma_\phi$ induced by `graphSubMap φ`. -/
def graphRangeHomeomorph : ↥(Xᶜ) ≃ₜ ↥(Set.range (graphMap φ)) where
  toFun := graphSubMap φ
  invFun g := g.1.1
  left_inv _ := rfl
  right_inv g := Subtype.ext (by
    rcases g.2 with ⟨m, hm⟩
    have hm1 : g.1.1 = m := (congrArg Prod.fst hm).symm
    change graphMap φ g.1.1 = g.1; rw [hm1, hm])
  continuous_toFun := (graphSubMap φ).continuous
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- Second projection $q : (M \setminus X) \times (N \setminus Y) \to N \setminus Y$. -/
abbrev sndComplMap : C(↥(Xᶜ) × ↥(Yᶜ), ↥(Yᶜ)) := ContinuousMap.snd

/-- Evaluation of `sndComplMap`. -/
@[simp] theorem sndComplMap_apply (p : ↥(Xᶜ) × ↥(Yᶜ)) : sndComplMap p = p.2 := by rfl

/-- `inclDomAC` lands outside `fineShapeSub φ w` whenever `m ∉ X`. -/
theorem mem_compl_fineShapeSub_of_inclDomAC [MetrizableSpace M] [MetrizableSpace N]
    {m : M} (hm : m ∈ Xᶜ) : inclDomAC φ w m ∈ (fineShapeSub φ w)ᶜ :=
  (mem_compl_fineShapeSub_iff φ w).mpr (Or.inl ⟨m, hm, toJoin_inclDomAC φ w m⟩)

end Prop62Part1

end Papers.arxiv_2311_11624
