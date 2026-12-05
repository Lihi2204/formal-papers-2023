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

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetractGluing
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.MappingCylinder
public import PaperLib.Topology.Metrizable.RelativeCylinder
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.FineShape
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FdrComposition

import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cylinder Boundary FDR-Embeddings and Relative Mapping Cylinder Product SDRs

This module formalizes §3 Part 2a (Epigraph AR Lemma, Lemma 3.12 `T_fdr`, Remark 3.13
`fdr_nontrivial`, and Corollary 3.14 `II_fdr`) of Vladislav Zemlyanoy, *Fine shape of metrizable
spaces as a left fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Epigraph AR Lemma** (`epigraphSet`, `epigraphRetraction`,
   `epigraphSet_isAbsoluteRetractForMetrizable`, `exists_epigraph_ar_homotopy`): closed epigraph
   of `h : C(M', I)` (`h⁻¹(0) = A`) is an AR strong deformation retract of `M' × I`.
2. **Relative mapping cylinder product approaching SDRs**
   (`exists_approachingSDR_relCyl_complProd_{zero,one}`,
   `exists_approachingSDR_relCyl_prod_{zero,one}`): approaching SDRs of `(MC(f|A) \ X) × I` onto
   `(L \ A) × I ∪ (MC(f|A) \ X) × {0}` and `{1}`.
3. **Cylinder boundaries** (`isFdrEmbedding_cylinder_top_zero`,
   `not_isSubsetRetract_cylTopZero_cantorSeq`, `isFdrEmbedding_cylinder_boundary`):
   `A × I ∪ X × {0} ⊆ X × I` is an FDR-embedding for any closed `A ⊆ X`, and
   `A × I ∪ X × {0, 1} ⊆ X × I` is an FDR-embedding whenever `A ↪ X` is.

## Source correspondence

- `fSh_frac.tex:1178-1194`: `epigraphSet`, `epigraphRetraction`,
  `epigraphSet_isAbsoluteRetractForMetrizable`, `exists_epigraph_ar_homotopy`
- `fSh_frac.tex:1196-1241, 1318-1322, 1358-1362`:
  `exists_approachingSDR_relCyl_complProd_{zero,one}`,
  `exists_approachingSDR_relCyl_prod_{zero,one}`, `cylTopZeroSet`, `inclCylTopZero`,
  `isFdrEmbedding_cylinder_top_zero`, `not_isSubsetRetract_cylTopZero_cantorSeq`
- `fSh_frac.tex:1243-1269`: `cylBoundarySet`, `inclCylBoundary`,
  `isFdrEmbedding_cylinder_boundary`
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Function Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. Epigraph AR Lemma (`fSh_frac.tex:1178-1194`) -/

/-- The epigraph subset `{(m, s) ∈ M × [0, 1] | h m ≤ s}` of a scale `h : C(M, [0, 1])`. -/
def epigraphSet {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    Set (M × unitInterval) := {p | h p.1 ≤ p.2}

/-- Unapplied definitional equation for `epigraphSet`. -/
theorem epigraphSet_def {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    epigraphSet h = {p : M × unitInterval | h p.1 ≤ p.2} := by rfl

/-- Membership characterization for `epigraphSet`. -/
@[simp, grind =]
theorem mem_epigraphSet_iff {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval))
    (p : M × unitInterval) : p ∈ epigraphSet h ↔ h p.1 ≤ p.2 := Iff.rfl

/-- The epigraph of a continuous scale `h : C(M, [0, 1])` is closed in `M × [0, 1]`. -/
theorem isClosed_epigraphSet {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    IsClosed (epigraphSet h) := isClosed_le (h.continuous.comp continuous_fst) continuous_snd

/-- Canonical retraction `M × [0, 1] → epigraphSet h` sending `(m, s)` to `(m, max s (h m))`. -/
def epigraphRetraction {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    C(M × unitInterval, ↥(epigraphSet h)) where
  toFun p := ⟨(p.1, max p.2 (h p.1)), (mem_epigraphSet_iff h _).mpr (le_max_right _ _)⟩
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_snd.max (h.continuous.comp continuous_fst))).subtype_mk _

/-- Unapplied definitional equation for `epigraphRetraction`. -/
theorem epigraphRetraction_def {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    ⇑(epigraphRetraction h) = fun p : M × unitInterval ↦ (⟨(p.1, max p.2 (h p.1)),
      (mem_epigraphSet_iff h _).mpr (le_max_right _ _)⟩ : ↥(epigraphSet h)) := by rfl

/-- Ambient evaluation of `epigraphRetraction`. -/
@[simp]
theorem epigraphRetraction_apply_coe {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval))
    (p : M × unitInterval) :
    (epigraphRetraction h p : M × unitInterval) = (p.1, max p.2 (h p.1)) := by rfl

/-- `epigraphSet h` is a subset retract of `M × [0, 1]`. -/
theorem isSubsetRetract_epigraphSet {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    IsSubsetRetract (epigraphSet h) :=
  isSubsetRetract_iff.mpr ⟨epigraphRetraction h, fun ⟨⟨_, _⟩, hms⟩ ↦
    Subtype.ext (Prod.ext rfl (max_eq_left ((mem_epigraphSet_iff h _).mp hms)))⟩

/-- If `M` is an absolute retract for metrizable spaces, then `epigraphSet h` is an absolute
retract for metrizable spaces. -/
theorem epigraphSet_isAbsoluteRetractForMetrizable {M : Type u} [TopologicalSpace M]
    (hM : IsAbsoluteRetractForMetrizable M) (h : C(M, unitInterval)) :
    IsAbsoluteRetractForMetrizable ↥(epigraphSet h) :=
  (hM.prod isAbsoluteRetractForMetrizable_unitInterval).of_retract
    (isSubsetRetract_epigraphSet h).isRetract

/-- Linear deformation retraction homotopy `(m, s, t) ↦ (m, (1 - t) * s + t * max s (h m))`
exhibiting `epigraphSet h` as a strong deformation retract of `M × [0, 1]`. -/
def epigraphDeformation {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval)) :
    C((M × unitInterval) × unitInterval, M × unitInterval) where
  toFun z := (z.1.1, ⟨(1 - (z.2 : ℝ)) * (z.1.2 : ℝ) + (z.2 : ℝ) * (max z.1.2 (h z.1.1) : ℝ),
    ⟨add_nonneg (mul_nonneg (one_sub_nonneg z.2) z.1.2.2.1)
      (mul_nonneg z.2.2.1 (max z.1.2 (h z.1.1)).2.1),
     by nlinarith [z.2.2.1, z.2.2.2, z.1.2.2.2, max_le z.1.2.2.2 (h z.1.1).2.2]⟩⟩)
  continuous_toFun :=
    (continuous_fst.comp continuous_fst).prodMk (Continuous.subtype_mk (by fun_prop) _)

/-- At `t = 0`, `epigraphDeformation h` is the identity. -/
@[simp]
theorem epigraphDeformation_zero {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval))
    (p : M × unitInterval) : epigraphDeformation h (p, 0) = p := by
  ext <;> simp [epigraphDeformation]

/-- At `t = 1`, `epigraphDeformation h` lands in `epigraphSet h`. -/
theorem epigraphDeformation_one_mem {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval))
    (p : M × unitInterval) : epigraphDeformation h (p, 1) ∈ epigraphSet h := by
  rw [mem_epigraphSet_iff, ← Subtype.coe_le_coe]; simp [epigraphDeformation]

/-- `epigraphDeformation h` fixes `epigraphSet h` pointwise at all times `t`. -/
theorem epigraphDeformation_fixed {M : Type*} [TopologicalSpace M] (h : C(M, unitInterval))
    {p : M × unitInterval} (hp : p ∈ epigraphSet h) (t : unitInterval) :
    epigraphDeformation h (p, t) = p := by
  have hm : max (p.2 : ℝ) (h p.1 : ℝ) = p.2 :=
    max_eq_left (Subtype.coe_le_coe.mpr ((mem_epigraphSet_iff h p).mp hp))
  ext; · rfl
  · change (1 - (t : ℝ)) * (p.2 : ℝ) + (t : ℝ) * max (p.2 : ℝ) (h p.1 : ℝ) = p.2; rw [hm]; ring

/-- Unnumbered Epigraph AR Lemma (`fSh_frac.tex:1178-1194`): for any closed embedding
`i : C(A, X)` of metrizable spaces, there exist an AR `M`, a closed embedding `inclX : C(X, M)`,
a closed AR subset `L ⊆ M` (in fact a strong deformation retract of `M`) with
`L ∩ Set.range inclX = Set.range (inclX.comp i)`, and a pushing homotopy `H : C(M × I, M)` with
`H(m, 0) = m`, `H(m, t) ∉ Set.range inclX` for `t > 0`, and `H(l, t) ∈ L` for `l ∈ L`. -/
theorem exists_epigraph_ar_homotopy {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace X] {i : C(A, X)} (hi : Topology.IsClosedEmbedding i) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : MetrizableSpace M) (inclX : C(X, M))
      (L : Set M) (H : C(M × unitInterval, M)),
      IsAbsoluteRetractForMetrizable M ∧ Topology.IsClosedEmbedding inclX ∧ IsClosed L ∧
      IsAbsoluteRetractForMetrizable ↥L ∧
      (∃ D : C(M × unitInterval, M), (∀ m : M, D (m, 0) = m) ∧ (∀ m : M, D (m, 1) ∈ L) ∧
        (∀ (l : M) (t : unitInterval), l ∈ L → D (l, t) = l)) ∧
      L ∩ Set.range inclX = Set.range (inclX.comp i) ∧ (∀ m : M, H (m, 0) = m) ∧
      (∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ Set.range inclX) ∧
      (∀ (l : ↥L) (t : unitInterval), H (l.1, t) ∈ L) := by
  obtain ⟨E⟩ := AmbientArEmbedding.exists X
  obtain ⟨h, hh⟩ :=
    exists_continuous_eq_zero_iff_of_isClosed (E.isClosedEmbedding_incl.comp hi).isClosed_range
  let inclX : C(X, E.ambient × unitInterval) :=
    ⟨fun x ↦ (E.incl x, 0), E.incl.continuous.prodMk continuous_const⟩
  let H : C((E.ambient × unitInterval) × unitInterval, E.ambient × unitInterval) :=
    ⟨fun p ↦ (p.1.1, unitIntervalShiftHomotopy (p.1.2, p.2)),
      (continuous_fst.comp continuous_fst).prodMk (by fun_prop)⟩
  refine ⟨_, inferInstance, inferInstance, inclX, epigraphSet h, H,
    E.isAr.prod isAbsoluteRetractForMetrizable_unitInterval, (isClosedEmbedding_of_comp_eq_id
      (i := (ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))
      (r := ContinuousMap.fst) rfl).comp E.isClosedEmbedding_incl,
    isClosed_epigraphSet h, epigraphSet_isAbsoluteRetractForMetrizable E.isAr h,
    ⟨epigraphDeformation h, epigraphDeformation_zero h, epigraphDeformation_one_mem h,
      fun _ t hl ↦ epigraphDeformation_fixed h hl t⟩, ?_,
    fun ⟨m, s⟩ ↦ by ext <;> simp [H, unitIntervalShiftHomotopy_apply, s.2.2],
    fun ⟨m, s⟩ t ht ⟨x, hx⟩ ↦ ?_, fun ⟨⟨m, s⟩, hm_le⟩ t ↦ ?_⟩
  · ext ⟨m, s⟩; simp only [mem_inter_iff, mem_range, ContinuousMap.coe_mk, inclX]; constructor
    · rintro ⟨hm_le, x, hx⟩; have hs0 : s = 0 := (Prod.ext_iff.mp hx).2.symm
      obtain ⟨a, ha⟩ := (hh m).mp (le_antisymm (hs0 ▸ hm_le) (h m).2.1)
      exact ⟨a, Prod.ext ha hs0.symm⟩
    · rintro ⟨a, ha⟩; obtain ⟨ha1, ha2⟩ := Prod.ext_iff.mp ha
      exact ⟨by rw [mem_epigraphSet_iff, (hh m).mpr ⟨a, ha1⟩, ← ha2]; rfl, i a, ha⟩
  · have hs0 : ((unitIntervalShiftHomotopy (s, t) : unitInterval) : ℝ) = 0 :=
      (congrArg Subtype.val (Prod.ext_iff.mp hx).2).symm
    rw [coe_unitIntervalShiftHomotopy_apply, min_eq_iff] at hs0
    rcases hs0 with ⟨_, _⟩ | ⟨h1, _⟩ <;> [linarith [s.2.1]; norm_num at h1]
  · change (m, unitIntervalShiftHomotopy (s, t)) ∈ epigraphSet h
    rw [mem_epigraphSet_iff, ← Subtype.coe_le_coe, coe_unitIntervalShiftHomotopy_apply]
    exact le_min ((Subtype.coe_le_coe.mpr hm_le).trans (le_add_of_nonneg_right t.2.1)) (h m).2.2

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j, μ j ∈ S :=
  let hex (N : ℕ) := hS.exists_gt N
  let μ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  ⟨μ, strictMono_nat_of_lt_succ fun j ↦
      (Nat.lt_succ_self (μ j)).trans (hex (μ j + 1)).choose_spec.2,
    fun j ↦ by cases j <;> exact (hex _).choose_spec.1⟩

/-! ### 2. Reusable Relative Mapping Cylinder Product Approaching SDRs -/

section RelCylProdSDR

section Helpers
open ScaledRelativeCylinder hiding ext
variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
  {f : C(L, M)} {h : C(L, unitInterval)}

private lemma scaledRelCyl_notMem_range_mkBase {z : ScaledRelativeCylinder f h}
    (hz : z ∉ Set.range (mkBase (f := f) (h := h))) :
    ∃ (l : L) (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)), z = mkCyl s hs := by
  induction z using ind with
  | cyl l s hs => exact ⟨l, s, hs, rfl⟩
  | base n => exact (hz ⟨n, rfl⟩).elim

private noncomputable def scaledCylLeft (z : ScaledRelativeCylinder f h) : Option L :=
  match z.toCylinder.toJoin with
  | MetrizableJoin.right _ => none
  | MetrizableJoin.left l => some l | MetrizableJoin.mid l _ _ => some l
private lemma scaledCylLeft_mkBase (n : M) :
    scaledCylLeft (mkBase (f := f) (h := h) n) = none := by
  simp [scaledCylLeft, MetrizableCylinder.toJoin_mkBase]
private lemma scaledCylLeft_mkCyl {l : L} (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)) :
    scaledCylLeft (mkCyl (f := f) (h := h) s hs) = some l := by
  dsimp [scaledCylLeft]; rw [toCylinder_mkCyl]
  by_cases hs1 : s.1 < 1
  · rw [MetrizableCylinder.toJoin_mkCyl_of_lt hs1]
  · rw [MetrizableCylinder.mkCyl_of_eq_one l (le_antisymm (mem_Ioc.mp s.2).2 (not_lt.mp hs1)),
      MetrizableCylinder.toJoin_mkTop]

private noncomputable def scaledRatio (z : ScaledRelativeCylinder f h) : unitInterval :=
  (scaledCylLeft z).elim 0 fun l ↦ ⟨min ((z.toCylinder.height : ℝ) / (h l : ℝ)) 1,
    le_min (div_nonneg z.toCylinder.height.2.1 (h l).2.1) zero_le_one, min_le_right _ _⟩
private lemma scaledRatio_mkBase (n : M) : scaledRatio (mkBase (f := f) (h := h) n) = 0 := by
  rw [scaledRatio, scaledCylLeft_mkBase]; rfl
private lemma scaledRatio_mkCyl {l : L} (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)) :
    have hp : 0 < (h l : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs
    scaledRatio (mkCyl (f := f) (h := h) s hs) =
      ⟨s.1 / (h l : ℝ), div_nonneg (mem_Ioc.mp s.2).1.le hp.le, (div_le_one hp).mpr hs⟩ := by
  intro hp; rw [scaledRatio, scaledCylLeft_mkCyl]
  exact Subtype.ext (by simp [min_eq_left ((div_le_one hp).mpr hs)])
private lemma scaledRelCyl_mkPair_scaledRatio {l : L} (s : Set.Ioc (0 : ℝ) 1)
    (hs : s.1 ≤ (h l : ℝ)) :
    mkPair (f := f) (h := h) l (scaledRatio (mkCyl (f := f) (h := h) s hs)) = mkCyl s hs := by
  have hm : ((scaledRatio (mkCyl (f := f) (h := h) s hs) * h l : unitInterval) : ℝ) = s.1 := by
    rw [Icc.coe_mul, scaledRatio_mkCyl]; exact div_mul_cancel₀ _ (lt_of_lt_of_le s.2.1 hs).ne'
  exact ScaledRelativeCylinder.ext <| by
    rw [toCylinder_mkPair, toCylinder_mkCyl,
      MetrizableCylinder.mkPair_of_pos l (hm.symm ▸ (mem_Ioc.mp s.2).1)]
    exact congrArg (MetrizableCylinder.mkCyl l) (Subtype.ext hm)

private noncomputable def phiRelCylRaw (z : ScaledRelativeCylinder f h) (t u : unitInterval) :
    ScaledRelativeCylinder f h × unitInterval :=
  (scaledCylLeft z).elim (z, σ u * t) fun l ↦
    let q := unitSquareCornerDeformation ((scaledRatio z, t), u)
    (mkPair l q.1, q.2)
private lemma phiRelCylRaw_mkBase (n : M) (t u : unitInterval) :
    phiRelCylRaw (mkBase (f := f) (h := h) n) t u = (mkBase n, σ u * t) := by
  rw [phiRelCylRaw, scaledCylLeft_mkBase]; rfl
private lemma phiRelCylRaw_mkCyl {l : L} (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)) (t u) :
    let q := unitSquareCornerDeformation ((scaledRatio (mkCyl (f := f) (h := h) s hs), t), u)
    phiRelCylRaw (mkCyl (f := f) (h := h) s hs) t u = (mkPair l q.1, q.2) := by
  rw [phiRelCylRaw, scaledCylLeft_mkCyl]; rfl
private lemma phiRelCylRaw_snd (z : ScaledRelativeCylinder f h) (t u : unitInterval) :
    (phiRelCylRaw z t u).2 = (unitSquareCornerDeformation ((scaledRatio z, t), u)).2 := by
  induction z using ind with
  | base n => rw [phiRelCylRaw_mkBase, scaledRatio_mkBase, unitSquareCornerDeformation_zero_left]
  | cyl l s hs => rw [phiRelCylRaw_mkCyl]
private lemma phiRelCylRaw_fst_eq_self (z : ScaledRelativeCylinder f h) (t u : unitInterval)
    (hfst : (unitSquareCornerDeformation ((scaledRatio z, t), u)).1 = scaledRatio z) :
    (phiRelCylRaw z t u).1 = z := by
  induction z using ind with
  | base n => rw [phiRelCylRaw_mkBase]
  | cyl l s hs => rw [phiRelCylRaw_mkCyl]; dsimp only; rw [hfst, scaledRelCyl_mkPair_scaledRatio]

private lemma unitSquareCornerDeformation_fst_le_two_mul (s t u : unitInterval) :
    ((unitSquareCornerDeformation ((s, t), u)).1 : ℝ) ≤ 2 * (s : ℝ) := by
  by_cases hle : 2 * (s : ℝ) + (t : ℝ) ≤ 2
  · have hc := congrArg Prod.fst (coe_unitSquareCornerDeformation_of_le (u := u) hle)
    dsimp only at hc; rw [hc]
    have : 2 * (s : ℝ) / (2 - (t : ℝ)) ≤ 2 * (s : ℝ) :=
      div_le_self (by linarith [s.2.1]) (by linarith [t.2.2])
    nlinarith [u.2.1, u.2.2, s.2.1]
  · exact ((unitSquareCornerDeformation ((s, t), u)).1).2.2.trans (by linarith [t.2.2])

variable [MetrizableSpace L] [MetrizableSpace M]

private lemma phiRelCylRaw_proj_and_height (z : ScaledRelativeCylinder f h) (t u : unitInterval) :
    proj f h (phiRelCylRaw z t u).1 = proj f h z ∧
    (height f h (phiRelCylRaw z t u).1 : ℝ) ≤ 2 * (height f h z : ℝ) := by
  induction z using ind with
  | base n => simp [phiRelCylRaw_mkBase]
  | cyl l s hs =>
    simp only [phiRelCylRaw_mkCyl, proj_mkPair, proj_mkCyl, height_mkPair, coe_height_mkCyl,
      Icc.coe_mul, scaledRatio_mkCyl]
    exact ⟨trivial, (mul_le_mul_of_nonneg_right (unitSquareCornerDeformation_fst_le_two_mul _ t u)
      (h l).2.1).trans_eq (by field_simp [(lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs).ne'])⟩

private lemma phiRelCylRaw_mem_compl (X : Set M) {z : ScaledRelativeCylinder f h}
    (hz : z ∈ (mkBase (f := f) (h := h) '' X)ᶜ) (t u : unitInterval) :
    (phiRelCylRaw z t u).1 ∈ (mkBase (f := f) (h := h) '' X)ᶜ := by
  induction z using ind with
  | base n => rw [phiRelCylRaw_mkBase]; exact hz
  | cyl l s hs =>
    rw [phiRelCylRaw_mkCyl]; rintro ⟨y, -, heq⟩; dsimp only at heq
    have hht := congrArg (height f h) heq.symm
    rw [height_mkPair, height_mkBase, mul_eq_zero, unitSquareCornerDeformation_fst_eq_zero_iff]
      at hht
    have hp : 0 < (h l : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs
    simp only [Subtype.ext_iff, scaledRatio_mkCyl, Icc.coe_zero] at hht
    exact hht.elim (fun h0 ↦ (div_pos (mem_Ioc.mp s.2).1 hp).ne' h0) fun h0 ↦ hp.ne' h0

private lemma tendsto_phiRelCylRaw_fst_mkBase {w : ℕ → ScaledRelativeCylinder f h}
    (t u : ℕ → unitInterval) {n : M} (hw : Tendsto w atTop (𝓝 (mkBase n))) :
    Tendsto (fun k ↦ (phiRelCylRaw (w k) (t k) (u k)).1) atTop (𝓝 (mkBase n)) := by
  rw [isEmbedding_toCylinder.tendsto_nhds_iff, toCylinder_mkBase,
    MetrizableCylinder.tendsto_mkBase_iff_seq] at hw ⊢
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hw.1)
      (fun k ↦ ((phiRelCylRaw (w k) (t k) (u k)).1.toCylinder.height).2.1)
      (fun k ↦ by simpa [height_apply] using (phiRelCylRaw_proj_and_height (w k) (t k) (u k)).2),
    hw.2.congr fun k ↦ by
      simpa [proj_apply] using (phiRelCylRaw_proj_and_height (w k) (t k) (u k)).1.symm⟩

private lemma continuous_phiRelCylRaw (f : C(L, M)) {A : Set L} {X : Set M}
    (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)} (hh : IsCoerciveScale f A h) :
    let X_R : Set (ScaledRelativeCylinder f h) := mkBase '' X
    Continuous fun q : (↥(X_Rᶜ) × unitInterval) × unitInterval ↦
      phiRelCylRaw q.1.1.1 q.1.2 q.2 := by
  refine SeqContinuous.continuous fun seq ⟨⟨⟨z, hz⟩, t₀⟩, u₀⟩ hseq ↦ ?_
  rw [nhds_prod_eq] at hseq
  have h1 := hseq.fst; rw [nhds_prod_eq] at h1
  have hw := continuous_subtype_val.continuousAt.tendsto.comp h1.fst
  have ht := h1.snd; have hv := hseq.snd
  induction z using ind with
  | base n =>
    have hn : n ∉ X := fun hx ↦ hz ⟨n, hx, rfl⟩
    rw [phiRelCylRaw_mkBase]; refine (tendsto_phiRelCylRaw_fst_mkBase _ _ hw).prodMk_nhds ?_
    have hα0 : Tendsto (fun k ↦ scaledRatio (seq k).1.1.1) atTop (𝓝 0) := by
      rw [tendsto_subtype_rng, Icc.coe_zero]; by_contra hnot
      rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hex⟩ := hnot
      obtain ⟨ns, hns, hge⟩ := exists_strictMono_mem_of_infinite
        (S := {k | ε ≤ (scaledRatio (seq k).1.1.1 : ℝ)}) (Set.infinite_iff_exists_gt.mpr fun N ↦
          let ⟨k, hk, hd⟩ := hex (N + 1)
          ⟨k, by rwa [Real.dist_0_eq_abs, abs_of_nonneg (scaledRatio _).2.1] at hd, hk⟩)
      have hcyl : ∀ j, ∃ (l : L) (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)),
          (seq (ns j)).1.1.1 = mkCyl s hs := fun j ↦ scaledRelCyl_notMem_range_mkBase
        fun ⟨_, hn'⟩ ↦ by have hgj : ε ≤ (scaledRatio _ : ℝ) := hge j
                          rw [← hn', scaledRatio_mkBase, Icc.coe_zero] at hgj; linarith
      choose l s hs hseq_eq using hcyl
      have hpair := (isEmbedding_toCylinder.tendsto_nhds_iff.mp hw).comp hns.tendsto_atTop
      rw [Function.comp_def, toCylinder_mkBase,
        MetrizableCylinder.tendsto_mkBase_iff_seq] at hpair
      have hs_lim : Tendsto (fun j ↦ (s j).1) atTop (𝓝 (0 : ℝ)) :=
        hpair.1.congr fun j ↦ by simp [hseq_eq j]
      have hfl_lim : Tendsto (fun j ↦ f (l j)) atTop (𝓝 n) :=
        hpair.2.congr fun j ↦ by simp [hseq_eq j]
      have hh_lim : Tendsto (fun j ↦ h (l j)) atTop (𝓝 0) := tendsto_subtype_rng.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hs_lim.div_const ε) (fun j ↦ (h (l j)).2.1) fun j ↦ by
        have hj : ε ≤ (scaledRatio (seq (ns j)).1.1.1 : ℝ) := hge j
        rw [hseq_eq j, scaledRatio_mkCyl,
          le_div_iff₀ (lt_of_lt_of_le (mem_Ioc.mp (s j).2).1 (hs j))] at hj
        exact (le_div_iff₀ hε).mpr (by linarith)
      obtain ⟨a, _, ms, hms, hla⟩ := (isCoerciveScale_iff.mp hh).2 l n hh_lim hfl_lim
      exact hn ((tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp hla)
        (hfl_lim.comp hms.tendsto_atTop)) ▸ (show a ∈ f ⁻¹' X by rwa [hpre]))
    have hdeform := (continuous_snd.comp unitSquareCornerDeformation.continuous).continuousAt
      |>.tendsto.comp ((hα0.prodMk_nhds ht).prodMk_nhds hv)
    rw [Function.comp_apply, unitSquareCornerDeformation_zero_left] at hdeform
    exact hdeform.congr fun k ↦ (phiRelCylRaw_snd _ _ _).symm
  | cyl l s hs =>
    rw [phiRelCylRaw_mkCyl]
    have hw' := isEmbedding_toCylinder.tendsto_nhds_iff.mp hw; rw [toCylinder_mkCyl] at hw'
    have ⟨hht, hleft⟩ :
        Tendsto (fun k ↦ ((seq k).1.1.1.toCylinder.height : ℝ)) atTop (𝓝 s.1) ∧
        Tendsto (fun k ↦ (seq k).1.1.1.toCylinder.toJoin.leftProj l) atTop (𝓝 l) :=
      (eq_or_lt_of_le (mem_Ioc.mp s.2).2).elim
        (fun h1 ↦ by rw [MetrizableCylinder.mkCyl_of_eq_one l h1] at hw'; rw [h1]
                     exact MetrizableCylinder.tendsto_mkTop_iff_seq.mp hw')
        fun h1 ↦ (MetrizableCylinder.tendsto_mkCyl_iff_seq h1).mp hw'
    have hev : ∀ᶠ k in atTop, ∃ (m' : L) (sk : Set.Ioc (0 : ℝ) 1) (hsk : sk.1 ≤ (h m' : ℝ)),
        (seq k).1.1.1 = mkCyl sk hsk :=
      (hht.eventually (Ioi_mem_nhds (mem_Ioc.mp s.2).1)).mono fun k hk ↦
        scaledRelCyl_notMem_range_mkBase fun ⟨_, hn'⟩ ↦ by
          rw [← hn', toCylinder_mkBase, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
          linarith
    have hα_lim : Tendsto (fun k ↦ scaledRatio (seq k).1.1.1) atTop
        (𝓝 (scaledRatio (mkCyl (f := f) (h := h) s hs))) := by
      rw [tendsto_subtype_rng, scaledRatio_mkCyl]
      exact (hht.div ((continuous_subtype_val.comp h.continuous).continuousAt.tendsto.comp hleft)
        (lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs).ne').congr'
        (hev.mono fun k ⟨m', sk, hsk, hseq_eq⟩ ↦ by simp [hseq_eq, scaledRatio_mkCyl])
    have hq_lim := unitSquareCornerDeformation.continuous.continuousAt.tendsto.comp
      ((hα_lim.prodMk_nhds ht).prodMk_nhds hv)
    exact (((continuous_mkPair (f := f) (h := h)).continuousAt.tendsto.comp
      (hleft.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hq_lim))).prodMk_nhds
      (continuous_snd.continuousAt.tendsto.comp hq_lim)).congr'
      (hev.mono fun k ⟨m', sk, hsk, hseq_eq⟩ ↦ by simp [hseq_eq, phiRelCylRaw_mkCyl])
end Helpers

/-- Reusable approaching strong deformation retraction (`fSh_frac.tex:1234-1240, 1318-1322`) of
`(MC(f|A) \ X) × [0, 1]` onto `(L \ A) × [0, 1] ∪ (MC(f|A) \ X) × {0}`. -/
theorem exists_approachingSDR_relCyl_complProd_zero {L : Type u} {M : Type v}
    [TopologicalSpace L] [TopologicalSpace M] [MetrizableSpace L] [MetrizableSpace M]
    (f : C(L, M)) {A : Set L} {X : Set M} (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)}
    (hh : IsCoerciveScale f A h) :
    let R := ScaledRelativeCylinder f h
    let X_R : Set R := ScaledRelativeCylinder.mkBase (f := f) (h := h) '' X
    let L_R : Set R := Set.range (ScaledRelativeCylinder.inclDom f h)
    ∃ Φ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval),
      (∀ p : ↥(X_Rᶜ) × unitInterval, Φ (p, 0) = p) ∧
      (∀ p : ↥(X_Rᶜ) × unitInterval, (Φ (p, 1)).1.1 ∈ L_R ∨ (Φ (p, 1)).2 = 0) ∧
      (∀ (p : ↥(X_Rᶜ) × unitInterval) (u : unitInterval),
        (p.1.1 ∈ L_R ∨ p.2 = 0) → Φ (p, u) = p) ∧
      (∀ (w : ℕ → ↥(X_Rᶜ)) (t u : ℕ → unitInterval) (x₀ : R), x₀ ∈ X_R →
        Tendsto (fun k ↦ (w k : R)) atTop (𝓝 x₀) →
        ∃ y₀ ∈ X_R, ∃ s₀ : unitInterval, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ ((Φ ((w (ns k), t (ns k)), u (ns k))).1 : R)) atTop (𝓝 y₀) ∧
          Tendsto (fun k ↦ (Φ ((w (ns k), t (ns k)), u (ns k))).2) atTop (𝓝 s₀)) := by
  intro R X_R L_R; have hcont := continuous_phiRelCylRaw f hpre hh
  let Φ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval) :=
    ⟨fun q ↦ (⟨(phiRelCylRaw q.1.1.1 q.1.2 q.2).1, phiRelCylRaw_mem_compl X q.1.1.2 q.1.2 q.2⟩,
        (phiRelCylRaw q.1.1.1 q.1.2 q.2).2),
      ((continuous_fst.comp hcont).subtype_mk _).prodMk (continuous_snd.comp hcont)⟩
  refine ⟨Φ, fun ⟨⟨z, _⟩, t⟩ ↦ Prod.ext
      (Subtype.ext (phiRelCylRaw_fst_eq_self z t 0 (by rw [unitSquareCornerDeformation_zero])))
      ((phiRelCylRaw_snd z t 0).trans (congrArg Prod.snd (unitSquareCornerDeformation_zero _))),
    fun ⟨⟨z, _⟩, t⟩ ↦ by
      change (phiRelCylRaw z t 1).1 ∈ L_R ∨ (phiRelCylRaw z t 1).2 = 0
      induction z using ScaledRelativeCylinder.ind with
      | base n => right; rw [phiRelCylRaw_mkBase, symm_one, zero_mul]
      | cyl l s hs =>
        rw [phiRelCylRaw_mkCyl]
        exact (unitSquareCornerDeformation_one_mem _).elim (fun h1 ↦ Or.inl ⟨l,
          ScaledRelativeCylinder.ext (by rw [ScaledRelativeCylinder.toCylinder_inclDom,
            ScaledRelativeCylinder.toCylinder_mkPair, Set.mem_ofPred_eq.mp h1, one_mul])⟩) Or.inr,
    fun ⟨⟨z, hz⟩, t⟩ u hp ↦ by
      dsimp only at hp
      have hU : unitSquareCornerDeformation ((scaledRatio z, t), u) = (scaledRatio z, t) := by
        rcases hp with ⟨l, hl⟩ | rfl
        · have hlA : l ∉ A := fun hx ↦ hz <| by
            rw [← hl, ScaledRelativeCylinder.inclDom_of_mem hh hx]
            exact ⟨f l, by rwa [← mem_preimage, hpre], rfl⟩
          have hrat : scaledRatio z = 1 := Subtype.ext <| by
            rw [hl.symm.trans (ScaledRelativeCylinder.inclDom_of_notMem hh hlA),
              scaledRatio_mkCyl]
            exact div_self ((hh.pos_iff l).mpr hlA).ne'
          rw [hrat, unitSquareCornerDeformation_one_left]
        · rw [unitSquareCornerDeformation_zero_right]
      exact Prod.ext (Subtype.ext (phiRelCylRaw_fst_eq_self z t u (congrArg Prod.fst hU)))
        ((phiRelCylRaw_snd z t u).trans (congrArg Prod.snd hU)),
    fun w t u x₀ hx₀ hw ↦ by
      obtain ⟨x, hxX, rfl⟩ := hx₀
      obtain ⟨s₀, ns, hns, hs₀⟩ := CompactSpace.tendsto_subseq fun k ↦ (Φ ((w k, t k), u k)).2
      exact ⟨_, ⟨x, hxX, rfl⟩, s₀, ns, hns,
        (tendsto_phiRelCylRaw_fst_mkBase t u hw).comp hns.tendsto_atTop, hs₀⟩⟩

/-- Time-reversed `{1}` variant of `exists_approachingSDR_relCyl_complProd_zero`
(`fSh_frac.tex:1358-1362`): approaching strong deformation retraction of
`(MC(f|A) \ X) × [0, 1]` onto `(L \ A) × [0, 1] ∪ (MC(f|A) \ X) × {1}`. -/
theorem exists_approachingSDR_relCyl_complProd_one {L : Type u} {M : Type v}
    [TopologicalSpace L] [TopologicalSpace M] [MetrizableSpace L] [MetrizableSpace M]
    (f : C(L, M)) {A : Set L} {X : Set M} (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)}
    (hh : IsCoerciveScale f A h) :
    let R := ScaledRelativeCylinder f h
    let X_R : Set R := ScaledRelativeCylinder.mkBase (f := f) (h := h) '' X
    let L_R : Set R := Set.range (ScaledRelativeCylinder.inclDom f h)
    ∃ Φ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval),
      (∀ p : ↥(X_Rᶜ) × unitInterval, Φ (p, 0) = p) ∧
      (∀ p : ↥(X_Rᶜ) × unitInterval, (Φ (p, 1)).1.1 ∈ L_R ∨ (Φ (p, 1)).2 = 1) ∧
      (∀ (p : ↥(X_Rᶜ) × unitInterval) (u : unitInterval),
        (p.1.1 ∈ L_R ∨ p.2 = 1) → Φ (p, u) = p) ∧
      (∀ (w : ℕ → ↥(X_Rᶜ)) (t u : ℕ → unitInterval) (x₀ : R), x₀ ∈ X_R →
        Tendsto (fun k ↦ (w k : R)) atTop (𝓝 x₀) →
        ∃ y₀ ∈ X_R, ∃ s₀ : unitInterval, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ ((Φ ((w (ns k), t (ns k)), u (ns k))).1 : R)) atTop (𝓝 y₀) ∧
          Tendsto (fun k ↦ (Φ ((w (ns k), t (ns k)), u (ns k))).2) atTop (𝓝 s₀)) := by
  intro R X_R L_R
  obtain ⟨Φ₀, h0, h1, hfix, happr⟩ := exists_approachingSDR_relCyl_complProd_zero f hpre hh
  let conj : C(↥(X_Rᶜ) × unitInterval, ↥(X_Rᶜ) × unitInterval) :=
    (ContinuousMap.id _).prodMap (symmHomeomorph : C(unitInterval, unitInterval))
  refine ⟨conj.comp (Φ₀.comp (conj.prodMap (ContinuousMap.id _))),
    fun ⟨w, t⟩ ↦ by simp [conj, h0],
    fun ⟨w, t⟩ ↦ (h1 (w, σ t)).elim Or.inl fun hz ↦
      Or.inr (by change σ (Φ₀ ((w, σ t), 1)).2 = 1; rw [hz, symm_zero]),
    fun ⟨w, t⟩ u hp ↦ by
      change conj (Φ₀ ((w, σ t), u)) = (w, t)
      rw [hfix (w, σ t) u (hp.imp_right fun h ↦ by dsimp only at h ⊢; rw [h, symm_one])]
      exact Prod.ext rfl (symm_symm t),
    fun w t u x₀ hx₀ hw ↦
      let ⟨y₀, hy₀, s₀, ns, hns, hw_lim, hs_lim⟩ := happr w (fun k ↦ σ (t k)) u x₀ hx₀ hw
      ⟨y₀, hy₀, σ s₀, ns, hns, hw_lim, continuous_symm.continuousAt.tendsto.comp hs_lim⟩⟩

private def SeqSubconvProd {M α : Type*} [TopologicalSpace M] (X : Set M)
    (f : ℕ → α × unitInterval) (coeM : α → M) : Prop :=
  ∃ y₀ ∈ X, ∃ s₀ : unitInterval, ∃ ns : ℕ → ℕ, StrictMono ns ∧
    Tendsto (fun k ↦ coeM (f (ns k)).1) atTop (𝓝 y₀) ∧
    Tendsto (fun k ↦ (f (ns k)).2) atTop (𝓝 s₀)

private noncomputable def prodSdrMap {R : Type*} [TopologicalSpace R] (X_R : Set R)
    (Φ₀ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval)) :
    C(↥((X_R ×ˢ (Set.univ : Set unitInterval))ᶜ) × unitInterval,
      ↥((X_R ×ˢ (Set.univ : Set unitInterval))ᶜ)) :=
  let e := complProdUnivHomeomorph X_R
  (e : C(↥(X_Rᶜ) × unitInterval, _)).comp
    (Φ₀.comp ((e.symm : C(_, ↥(X_Rᶜ) × unitInterval)).prodMap (ContinuousMap.id _)))

private lemma prod_sdr_of_complProd {R : Type*} [TopologicalSpace R] {X_R L_R : Set R}
    {T : Set unitInterval}
    (Φ₀ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval))
    (h0 : ∀ p : ↥(X_Rᶜ) × unitInterval, Φ₀ (p, 0) = p)
    (h1 : ∀ p : ↥(X_Rᶜ) × unitInterval, (Φ₀ (p, 1)).1.1 ∈ L_R ∨ (Φ₀ (p, 1)).2 ∈ T)
    (hfix : ∀ (p : ↥(X_Rᶜ) × unitInterval) (u : unitInterval),
      (p.1.1 ∈ L_R ∨ p.2 ∈ T) → Φ₀ (p, u) = p)
    (happr : ∀ (w : ℕ → ↥(X_Rᶜ)) (t u : ℕ → unitInterval) (x₀ : R), x₀ ∈ X_R →
      Tendsto (fun k ↦ (w k : R)) atTop (𝓝 x₀) →
      SeqSubconvProd X_R (fun k ↦ Φ₀ ((w k, t k), u k)) Subtype.val) :
    let X' : Set (R × unitInterval) := X_R ×ˢ Set.univ
    let L' : Set (R × unitInterval) := L_R ×ˢ Set.univ ∪ Set.univ ×ˢ T
    let Φ : C(↥(X'ᶜ) × unitInterval, ↥(X'ᶜ)) := prodSdrMap X_R Φ₀
    IsApproachingMap (X' ×ˢ (Set.univ : Set unitInterval)) X'
      (Φ.comp ((complProdUnivHomeomorph X').symm : C(_, _))) ∧
    (∀ p : ↥(X'ᶜ), Φ (p, 0) = p) ∧ (∀ p : ↥(X'ᶜ), (Φ (p, 1)).1 ∈ L') ∧
    (∀ (p : ↥(X'ᶜ)) (u : unitInterval), p.1 ∈ L' → Φ (p, u) = p) := by
  intro X' L' Φ; let e := complProdUnivHomeomorph X_R
  refine ⟨?_, fun p ↦ by change e (Φ₀ (e.symm p, 0)) = p; rw [h0, e.apply_symm_apply],
    fun p ↦ by
      change (e (Φ₀ (e.symm p, 1)) : R × unitInterval) ∈ L'
      rw [complProdUnivHomeomorph_apply_coe]
      exact (h1 (e.symm p)).elim (fun hL ↦ Or.inl ⟨hL, mem_univ _⟩)
        fun hz ↦ Or.inr ⟨mem_univ _, hz⟩,
    fun p u hp ↦ by
      change e (Φ₀ (e.symm p, u)) = p
      rw [hfix (e.symm p) u (by
        rw [complProdUnivHomeomorph_symm_apply_fst_coe, complProdUnivHomeomorph_symm_apply_snd]
        exact hp.elim (fun ⟨hl, _⟩ ↦ Or.inl hl) fun ⟨_, hb'⟩ ↦ Or.inr hb'), e.apply_symm_apply]⟩
  rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]; intro p u x₀ hx₀ hp
  obtain ⟨y₀, hy₀, s₀, ns, hns, hy_lim, hs_lim⟩ := happr (fun k ↦ (e.symm (p k)).1)
    (fun k ↦ (e.symm (p k)).2) u x₀.1 hx₀.1 ((continuous_fst.continuousAt.tendsto.comp hp).congr
      fun k ↦ (complProdUnivHomeomorph_symm_apply_fst_coe X_R (p k)).symm)
  refine ⟨(y₀, s₀), ⟨hy₀, mem_univ _⟩, ns, hns, ?_⟩; rw [nhds_prod_eq]
  exact (hy_lim.prodMk hs_lim).congr fun k ↦ (complProdUnivHomeomorph_apply_coe X_R _).symm

/-- Product-complement form of `exists_approachingSDR_relCyl_complProd_zero` for `FdrWitness`
construction (`fSh_frac.tex:1234-1240`). -/
theorem exists_approachingSDR_relCyl_prod_zero {L : Type u} {M : Type v}
    [TopologicalSpace L] [TopologicalSpace M] [MetrizableSpace L] [MetrizableSpace M]
    (f : C(L, M)) {A : Set L} {X : Set M} (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)}
    (hh : IsCoerciveScale f A h) :
    let R := ScaledRelativeCylinder f h
    let X_R : Set R := ScaledRelativeCylinder.mkBase (f := f) (h := h) '' X
    let L_R : Set R := Set.range (ScaledRelativeCylinder.inclDom f h)
    let X' : Set (R × unitInterval) := X_R ×ˢ (Set.univ : Set unitInterval)
    let L' : Set (R × unitInterval) :=
      L_R ×ˢ (Set.univ : Set unitInterval) ∪ (Set.univ : Set R) ×ˢ {(0 : unitInterval)}
    ∃ Φ : C(↥(X'ᶜ) × unitInterval, ↥(X'ᶜ)),
      IsApproachingMap (X' ×ˢ (Set.univ : Set unitInterval)) X'
        (Φ.comp ((complProdUnivHomeomorph X').symm :
          C(↥((X' ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(X'ᶜ) × unitInterval))) ∧
      (∀ p : ↥(X'ᶜ), Φ (p, 0) = p) ∧ (∀ p : ↥(X'ᶜ), (Φ (p, 1)).1 ∈ L') ∧
      (∀ (p : ↥(X'ᶜ)) (u : unitInterval), p.1 ∈ L' → Φ (p, u) = p) := by
  obtain ⟨Φ₀, h0, h1, hfix, happr⟩ := exists_approachingSDR_relCyl_complProd_zero f hpre hh
  exact ⟨prodSdrMap _ Φ₀, prod_sdr_of_complProd (T := {(0 : unitInterval)}) Φ₀ h0
    (fun p ↦ (h1 p).imp_right mem_singleton_iff.mpr)
    (fun p u hp ↦ hfix p u (hp.imp_right mem_singleton_iff.mp)) happr⟩

/-- Product-complement `{1}` variant of `exists_approachingSDR_relCyl_prod_zero`. -/
theorem exists_approachingSDR_relCyl_prod_one {L : Type u} {M : Type v}
    [TopologicalSpace L] [TopologicalSpace M] [MetrizableSpace L] [MetrizableSpace M]
    (f : C(L, M)) {A : Set L} {X : Set M} (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)}
    (hh : IsCoerciveScale f A h) :
    let R := ScaledRelativeCylinder f h
    let X_R : Set R := ScaledRelativeCylinder.mkBase (f := f) (h := h) '' X
    let L_R : Set R := Set.range (ScaledRelativeCylinder.inclDom f h)
    let X' : Set (R × unitInterval) := X_R ×ˢ (Set.univ : Set unitInterval)
    let L' : Set (R × unitInterval) :=
      L_R ×ˢ (Set.univ : Set unitInterval) ∪ (Set.univ : Set R) ×ˢ {(1 : unitInterval)}
    ∃ Φ : C(↥(X'ᶜ) × unitInterval, ↥(X'ᶜ)),
      IsApproachingMap (X' ×ˢ (Set.univ : Set unitInterval)) X'
        (Φ.comp ((complProdUnivHomeomorph X').symm :
          C(↥((X' ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(X'ᶜ) × unitInterval))) ∧
      (∀ p : ↥(X'ᶜ), Φ (p, 0) = p) ∧ (∀ p : ↥(X'ᶜ), (Φ (p, 1)).1 ∈ L') ∧
      (∀ (p : ↥(X'ᶜ)) (u : unitInterval), p.1 ∈ L' → Φ (p, u) = p) := by
  obtain ⟨Φ₀, h0, h1, hfix, happr⟩ := exists_approachingSDR_relCyl_complProd_one f hpre hh
  exact ⟨prodSdrMap _ Φ₀, prod_sdr_of_complProd (T := {(1 : unitInterval)}) Φ₀ h0
    (fun p ↦ (h1 p).imp_right mem_singleton_iff.mpr)
    (fun p u hp ↦ hfix p u (hp.imp_right mem_singleton_iff.mp)) happr⟩

end RelCylProdSDR

/-! ### 3. Lemma 3.12 (`T_fdr`) and Remark 3.13 (`fdr_nontrivial`) -/

/-- Lower cylinder boundary `A × [0, 1] ∪ X × {0}` inside `X × [0, 1]`. -/
def cylTopZeroSet {X : Type*} (A : Set X) : Set (X × unitInterval) :=
  A ×ˢ (Set.univ : Set unitInterval) ∪ (Set.univ : Set X) ×ˢ {(0 : unitInterval)}

/-- Unapplied definitional equation for `cylTopZeroSet`. -/
theorem cylTopZeroSet_def {X : Type*} (A : Set X) :
    cylTopZeroSet A = A ×ˢ (Set.univ : Set unitInterval) ∪
      (Set.univ : Set X) ×ˢ {(0 : unitInterval)} := by rfl

/-- Membership characterization for `cylTopZeroSet`. -/
@[simp, grind =]
theorem mem_cylTopZeroSet_iff {X : Type*} (A : Set X) (p : X × unitInterval) :
    p ∈ cylTopZeroSet A ↔ p.1 ∈ A ∨ p.2 = 0 := by simp [cylTopZeroSet]

/-- When `A` is closed in `X`, `cylTopZeroSet A` is closed in `X × [0, 1]`. -/
theorem isClosed_cylTopZeroSet {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    IsClosed (cylTopZeroSet A) :=
  (hA.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton)

/-- Inclusion map `A × [0, 1] ∪ X × {0} ↪ X × [0, 1]`. -/
def inclCylTopZero {X : Type*} [TopologicalSpace X] (A : Set X) :
    C(↥(cylTopZeroSet A), X × unitInterval) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Unapplied definitional equation for `inclCylTopZero`. -/
theorem inclCylTopZero_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    ⇑(inclCylTopZero A) = Subtype.val := by rfl

/-- Application lemma for `inclCylTopZero`. -/
@[simp]
theorem inclCylTopZero_apply {X : Type*} [TopologicalSpace X] (A : Set X)
    (p : ↥(cylTopZeroSet A)) : inclCylTopZero A p = p.1 := by rfl

/-- For closed `A ⊆ X`, `inclCylTopZero A` is a closed embedding. -/
theorem isClosedEmbedding_inclCylTopZero {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) : Topology.IsClosedEmbedding (inclCylTopZero A) :=
  (isClosed_cylTopZeroSet hA).isClosedEmbedding_subtypeVal

private def complCongr {α : Type*} [TopologicalSpace α] {S T : Set α} (h : S = T) :
    ↥(Sᶜ) ≃ₜ ↥(Tᶜ) := Homeomorph.setCongr (congrArg compl h)

private lemma isDeformationNegligible_prod_subAr {M : Type*} [TopologicalSpace M]
    {L X_M : Set M} {T : Set unitInterval} {subAr : Set (M × unitInterval)}
    (hsub_eq : subAr = L ×ˢ Set.univ ∪ Set.univ ×ˢ T) {U : Set ↥subAr} (hU_cl : IsClosed U)
    (hU_sub : ∀ p : ↥subAr, p ∈ U → p.1.1 ∈ X_M) (G : C(M × unitInterval, M))
    (hG0 : ∀ m, G (m, 0) = m) (hGpos : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → G (m, t) ∉ X_M)
    (hGL : ∀ (l : ↥L) (t : unitInterval), G (l.1, t) ∈ L) : IsDeformationNegligible U :=
  (isDeformationNegligible_iff _).mpr ⟨hU_cl, ⟨fun p ↦ ⟨(G (p.1.1.1, p.2), p.1.1.2), by
    subst hsub_eq; exact p.1.2.elim (fun ⟨hl, _⟩ ↦ Or.inl ⟨hGL ⟨_, hl⟩ p.2, mem_univ _⟩)
      fun ⟨_, hs⟩ ↦ Or.inr ⟨mem_univ _, hs⟩⟩, by fun_prop⟩,
    fun p ↦ Subtype.ext (Prod.ext (hG0 _) rfl), fun p t ht hm ↦ hGpos p.1.1 t ht (hU_sub _ hm)⟩

private lemma isAr_prod_union_slice {R : Type u} [TopologicalSpace R]
    (hR : IsAbsoluteRetractForMetrizable R) {L : Set R} (hL_cl : IsClosed L)
    (hL_ar : IsAbsoluteRetractForMetrizable ↥L) {T₀ : Set unitInterval} (hT₀_cl : IsClosed T₀)
    (b : unitInterval) (hb : b ∉ T₀)
    (hS₀_ar : IsAbsoluteRetractForMetrizable ↥(L ×ˢ Set.univ ∪ Set.univ ×ˢ T₀)) :
    IsAbsoluteRetractForMetrizable ↥(L ×ˢ Set.univ ∪ Set.univ ×ˢ insert b T₀) := by
  have : MetrizableSpace R := hR.metrizableSpace
  let S₀ : Set (R × unitInterval) := L ×ˢ Set.univ ∪ Set.univ ×ˢ T₀
  let S : Set (R × unitInterval) := L ×ˢ Set.univ ∪ Set.univ ×ˢ insert b T₀
  let M₁ : Set ↥S := Subtype.val ⁻¹' S₀; let M₂ : Set ↥S := Subtype.val ⁻¹' (Set.univ ×ˢ {b})
  let e₁ : ↥M₁ ≃ₜ ↥S₀ := ⟨⟨fun q ↦ ⟨q.1.1, q.2⟩, fun q ↦ ⟨⟨q.1, q.2.elim Or.inl fun ⟨hr, hs⟩ ↦
    Or.inr ⟨hr, Or.inr hs⟩⟩, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
  let e₂ : ↥M₂ ≃ₜ R := ⟨⟨fun q ↦ q.1.1.1, fun r ↦ ⟨⟨(r, b), Or.inr ⟨mem_univ _, Or.inl rfl⟩⟩,
    ⟨mem_univ _, rfl⟩⟩, fun q ↦ Subtype.ext (Subtype.ext (Prod.ext rfl
    (mem_singleton_iff.mp q.2.2).symm)), fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
  let e₁₂ : ↥(M₁ ∩ M₂) ≃ₜ ↥L := ⟨⟨fun q ↦ ⟨q.1.1.1, q.2.1.elim And.left fun ⟨_, hs⟩ ↦
    absurd (mem_singleton_iff.mp q.2.2.2 ▸ hs) hb⟩, fun l ↦ ⟨⟨(l.1, b), Or.inl ⟨l.2, mem_univ _⟩⟩,
    ⟨Or.inl ⟨l.2, mem_univ _⟩, ⟨mem_univ _, rfl⟩⟩⟩, fun q ↦ Subtype.ext (Subtype.ext (Prod.ext rfl
    (mem_singleton_iff.mp q.2.2.2).symm)), fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
  refine isAbsoluteRetractForMetrizable_of_isClosed_union
    (((hL_cl.prod isClosed_univ).union (isClosed_univ.prod hT₀_cl)).preimage
      continuous_subtype_val)
    ((isClosed_univ.prod isClosed_singleton).preimage continuous_subtype_val)
    (by ext ⟨⟨r, s⟩, hm⟩; simp at hm ⊢; tauto)
    (hS₀_ar.of_homeomorph e₁.symm) (hR.of_homeomorph e₂.symm) (hL_ar.of_homeomorph e₁₂.symm)

private lemma isAr_prod_union_zero {R : Type u} [TopologicalSpace R]
    (hR : IsAbsoluteRetractForMetrizable R) {L : Set R} (hL_cl : IsClosed L)
    (hL_ar : IsAbsoluteRetractForMetrizable ↥L) :
    IsAbsoluteRetractForMetrizable ↥(L ×ˢ Set.univ ∪ Set.univ ×ˢ {(0 : unitInterval)}) :=
  (show ({(0 : unitInterval)} : Set unitInterval) = insert 0 ∅ from by simp) ▸
    isAr_prod_union_slice hR hL_cl hL_ar isClosed_empty 0 (notMem_empty _)
      ((hL_ar.prod isAbsoluteRetractForMetrizable_unitInterval).of_homeomorph
        ((Homeomorph.setCongr (by simp)).trans ((Homeomorph.Set.prod L Set.univ).trans
          ((Homeomorph.refl ↥L).prodCongr (Homeomorph.Set.univ unitInterval)))).symm)

private lemma isAr_prod_union_zero_one {R : Type u} [TopologicalSpace R]
    (hR : IsAbsoluteRetractForMetrizable R) {L : Set R} (hL_cl : IsClosed L)
    (hL_ar : IsAbsoluteRetractForMetrizable ↥L) :
    IsAbsoluteRetractForMetrizable ↥(L ×ˢ Set.univ ∪ Set.univ ×ˢ {(0 : unitInterval), 1}) :=
  Set.pair_comm (0 : unitInterval) 1 ▸ isAr_prod_union_slice hR hL_cl hL_ar isClosed_singleton 1
    (by simp) (isAr_prod_union_zero hR hL_cl hL_ar)

private lemma isFdrEmbedding_of_prodSdr {A X M : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace M] {j : C(A, X × unitInterval)} (hj : Topology.IsClosedEmbedding j)
    (hM_ar : IsAbsoluteRetractForMetrizable M) {inclX' : C(X × unitInterval, M × unitInterval)}
    (hiX' : Topology.IsClosedEmbedding inclX') {X_M : Set M} {subAr : Set (M × unitInterval)}
    (hrange : Set.range inclX' = X_M ×ˢ (Set.univ : Set unitInterval))
    (hX_M_neg : IsDeformationNegligible X_M) (hsub_cl : IsClosed subAr)
    (hsub_ar : IsAbsoluteRetractForMetrizable ↥subAr)
    (hinter : subAr ∩ Set.range inclX' = Set.range (inclX'.comp j))
    (hnegA : IsDeformationNegligible (Subtype.val ⁻¹' Set.range (inclX'.comp j) : Set ↥subAr))
    {Φ₀ : C(↥((X_M ×ˢ (Set.univ : Set unitInterval))ᶜ) × unitInterval,
      ↥((X_M ×ˢ (Set.univ : Set unitInterval))ᶜ))}
    (hΦ₀_appr : IsApproachingMap
      ((X_M ×ˢ (Set.univ : Set unitInterval)) ×ˢ (Set.univ : Set unitInterval))
      (X_M ×ˢ (Set.univ : Set unitInterval))
      (Φ₀.comp ((complProdUnivHomeomorph (X_M ×ˢ (Set.univ : Set unitInterval))).symm : C(_, _))))
    (hΦ₀_zero : ∀ p, Φ₀ (p, 0) = p) (hΦ₀_one : ∀ p, (Φ₀ (p, 1)).1 ∈ subAr)
    (hΦ₀_fix : ∀ p u, p.1 ∈ subAr → Φ₀ (p, u) = p) : IsFdrEmbedding j := by
  have : MetrizableSpace M := hM_ar.metrizableSpace
  let eX := complCongr hrange
  refine (isFdrEmbedding_iff j).mpr ⟨hj, ⟨
    { ambient := M × unitInterval, isAr := hM_ar.prod isAbsoluteRetractForMetrizable_unitInterval
      inclX := inclX', isClosedEmbedding_inclX := hiX'
      negX := hrange ▸ hX_M_neg.prod_unitInterval
      subAr := subAr, isClosed_subAr := hsub_cl, isAr_subAr := hsub_ar
      subAr_inter_range := hinter, negA := hnegA
      Phi := (eX.symm : C(_, _)).comp (Φ₀.comp ((eX : C(_, _)).prodMap (ContinuousMap.id _)))
      approaching_Phi := by
        rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]; intro p u x₀ hx₀ hp
        obtain ⟨y₀, hy₀, ns, hns, hy_lim⟩ :=
          (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff Φ₀).mp hΦ₀_appr
            (fun k ↦ eX (p k)) u x₀ (hrange ▸ hx₀) hp
        exact ⟨y₀, hrange.symm ▸ hy₀, ns, hns, hy_lim⟩
      Phi_zero := fun p ↦ by change eX.symm (Φ₀ (eX p, 0)) = p; rw [hΦ₀_zero, eX.symm_apply_apply]
      Phi_one_mem_subAr := fun p ↦ hΦ₀_one (eX p)
      Phi_fixed := fun p u hp ↦ by
        change eX.symm (Φ₀ (eX p, u)) = p; rw [hΦ₀_fix (eX p) u hp, eX.symm_apply_apply] }⟩⟩

/-- Lemma 3.12 (`T_fdr`, `fSh_frac.tex:1196-1241`): for any closed subset `A` of a metrizable
space `X`, the inclusion of `A × [0, 1] ∪ X × {0}` into `X × [0, 1]` is an FDR-embedding. -/
theorem isFdrEmbedding_cylinder_top_zero {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    {A : Set X} (hA : IsClosed A) : IsFdrEmbedding (inclCylTopZero A) := by
  obtain ⟨M, _, _, inclX, L, H, hM_ar, hiX, hL_cl, hL_ar, -, hinter, hH0, hHpos, hHL⟩ :=
    exists_epigraph_ar_homotopy (i := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))
      hA.isClosedEmbedding_subtypeVal
  let f : C(↥L, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let X_M : Set M := Set.range inclX; let A_L : Set ↥L := f ⁻¹' X_M
  have hA_L_cl : IsClosed A_L := hiX.isClosed_range.preimage f.continuous
  have hf_prop : IsProperMap (A_L.domRestrict f) :=
    (hL_cl.isClosedEmbedding_subtypeVal.comp hA_L_cl.isClosedEmbedding_subtypeVal).isProperMap
  let hScale := canonicalScale f hA_L_cl hf_prop
  have hh := isCoerciveScale_canonicalScale f hA_L_cl hf_prop
  let R := ScaledRelativeCylinder f hScale
  have hR_ar : IsAbsoluteRetractForMetrizable R :=
    (MetrizableCylinder.isAbsoluteRetractForMetrizable hL_ar hM_ar f).of_retract
      (ScaledRelativeCylinder.isRetract_scaledRelativeCylinder f hScale)
  have : MetrizableSpace R := hR_ar.metrizableSpace
  let mkBaseC : C(M, R) := ⟨_, ScaledRelativeCylinder.isClosedEmbedding_mkBase.continuous⟩
  let inclX' : C(X × unitInterval, R × unitInterval) :=
    (mkBaseC.comp inclX).prodMap (ContinuousMap.id unitInterval)
  have hiX' : Topology.IsClosedEmbedding inclX' :=
    (ScaledRelativeCylinder.isClosedEmbedding_mkBase.comp hiX).prodMap .id
  let X_R : Set R := ScaledRelativeCylinder.mkBase (f := f) (h := hScale) '' X_M
  let L_R : Set R := Set.range (ScaledRelativeCylinder.inclDom f hScale)
  have hrange_inclX' : Set.range inclX' = X_R ×ˢ (Set.univ : Set unitInterval) := by
    ext ⟨r, s⟩; simp [inclX', mkBaseC, X_R, X_M]
  have hX_R_neg : IsDeformationNegligible X_R :=
    ScaledRelativeCylinder.isDeformationNegligible_image_mkBase
      ((isDeformationNegligible_iff _).mpr ⟨hiX.isClosed_range, H, hH0, hHpos⟩) rfl hh.eq_zero_iff
  have hi_inclDom := ScaledRelativeCylinder.isClosedEmbedding_inclDom hh
    fun _ _ _ _ h ↦ Subtype.ext h
  let subAr : Set (R × unitInterval) := L_R ×ˢ Set.univ ∪ Set.univ ×ˢ {(0 : unitInterval)}
  have hinter' : subAr ∩ Set.range inclX' = Set.range (inclX'.comp (inclCylTopZero A)) := by
    rw [hrange_inclX']; ext ⟨r, s⟩; constructor
    · rintro ⟨⟨⟨l, hl_eq⟩, -⟩ | ⟨-, hs0⟩, ⟨m, ⟨x, rfl⟩, rfl⟩, -⟩
      · obtain ⟨l', hl'A, hl'eq⟩ :=
          (ScaledRelativeCylinder.range_inclDom_inter_image_mkBase_eq_image hh rfl).subset
            ⟨⟨l, rfl⟩, hl_eq ▸ ⟨inclX x, ⟨x, rfl⟩, rfl⟩⟩
        have hl'_eq :=
          ((ScaledRelativeCylinder.inclDom_of_mem hh hl'A).symm.trans hl'eq).trans hl_eq
        obtain ⟨a, ha⟩ := hinter.subset
          ⟨ScaledRelativeCylinder.mkBase_inj.mp hl'_eq ▸ l'.2, ⟨x, rfl⟩⟩
        exact ⟨⟨(a.1, s), Or.inl ⟨a.2, mem_univ s⟩⟩, Prod.ext (congrArg mkBaseC ha) rfl⟩
      · exact ⟨⟨(x, 0), Or.inr ⟨mem_univ x, rfl⟩⟩, Prod.ext rfl (mem_singleton_iff.mp hs0).symm⟩
    · rintro ⟨⟨⟨x, s'⟩, hxs'⟩, hxs⟩; rw [← hxs]; rcases hxs' with hxA | hs0
      · have hax := hinter.symm.subset ⟨⟨x, hxA.1⟩, rfl⟩
        exact ⟨Or.inl ⟨⟨⟨inclX x, hax.1⟩, ScaledRelativeCylinder.inclDom_of_mem hh
          (m := ⟨inclX x, hax.1⟩) ⟨x, rfl⟩⟩, mem_univ _⟩, ⟨inclX x, ⟨x, rfl⟩, rfl⟩, mem_univ _⟩
      · exact ⟨Or.inr ⟨mem_univ _, hs0.2⟩, ⟨inclX x, ⟨x, rfl⟩, rfl⟩, mem_univ _⟩
  have hnegA' : IsDeformationNegligible
      (Subtype.val ⁻¹' Set.range (inclX'.comp (inclCylTopZero A)) : Set ↥subAr) := by
    obtain ⟨H_R, hHR0, hHRpos⟩ := hX_R_neg.exists_homotopy
    let eL := hi_inclDom.isEmbedding.toHomeomorph
    let G_L : C(↥L_R × unitInterval, ↥L_R) :=
      ⟨fun p ↦ eL ⟨H ((eL.symm p.1).1, p.2), hHL (eL.symm p.1) p.2⟩, by fun_prop⟩
    obtain ⟨G, hG0, hGpos, hGL⟩ := h_extend_homotopy hR_ar hi_inclDom.isClosed_range H_R hHR0
      hHRpos G_L (fun l ↦ by simp [G_L, hH0]) fun l t ht hlX ↦ hHpos _ t ht
        ((ScaledRelativeCylinder.inclDom_preimage_image_mkBase hh (Y := X_M) rfl).subset hlX.2)
    exact isDeformationNegligible_prod_subAr rfl ((hiX'.comp
      (isClosedEmbedding_inclCylTopZero hA)).isClosed_range.preimage continuous_subtype_val)
      (fun p hp ↦ (hrange_inclX' ▸ (hinter' ▸ hp).2).1) G hG0 hGpos
      (fun l t ↦ hGL l t ▸ (G_L _).2)
  obtain ⟨Φ₀, hΦ₀_appr, hΦ₀_zero, hΦ₀_one, hΦ₀_fix⟩ :=
    exists_approachingSDR_relCyl_prod_zero f (rfl : f ⁻¹' X_M = A_L) hh
  exact isFdrEmbedding_of_prodSdr (isClosedEmbedding_inclCylTopZero hA) hR_ar hiX' hrange_inclX'
    hX_R_neg ((hi_inclDom.isClosed_range.prod isClosed_univ).union
      (isClosed_univ.prod isClosed_singleton)) (isAr_prod_union_zero hR_ar
        hi_inclDom.isClosed_range (hL_ar.of_homeomorph hi_inclDom.isEmbedding.toHomeomorph))
    hinter' hnegA' hΦ₀_appr hΦ₀_zero hΦ₀_one hΦ₀_fix

/-- The closed Cantor sequence `{0} ∪ {1 / (n + 1) | n : ℕ}` in `ℝ` (Remark 3.13 witness). -/
noncomputable def cantorSeqSet : Set ℝ :=
  insert (0 : ℝ) (Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)))

/-- Membership characterization for `cantorSeqSet`. -/
@[simp]
theorem mem_cantorSeqSet_iff (x : ℝ) :
    x ∈ cantorSeqSet ↔ x = 0 ∨ ∃ n : ℕ, 1 / ((n : ℝ) + 1) = x := by simp [cantorSeqSet]

/-- `cantorSeqSet` is closed in `ℝ`. -/
theorem isClosed_cantorSeqSet : IsClosed cantorSeqSet :=
  tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range.isClosed

/-- Remark 3.13 (`fdr_nontrivial`, `fSh_frac.tex:1202-1209`): even though `inclCylTopZero` of a
closed subset is always an FDR-embedding by `isFdrEmbedding_cylinder_top_zero`, `cylTopZeroSet`
need not be a retract of `X × [0, 1]` (equivalently `A ⊆ X` need not be a cofibration). -/
theorem not_isSubsetRetract_cylTopZero_cantorSeq :
    ¬ IsSubsetRetract (cylTopZeroSet cantorSeqSet) := by
  intro hret; obtain ⟨r, hr_fix⟩ := isSubsetRetract_iff.mp hret
  let g : C(ℝ × unitInterval, ℝ) := ⟨fun q ↦ ((r q).1.2 : ℝ), by fun_prop⟩
  have hg_pos : (0 : ℝ) < g (0, 1) := by
    have h0 := hr_fix ⟨(0, 1), Or.inl ⟨Or.inl rfl, mem_univ _⟩⟩; dsimp only at h0; simp [g, h0]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((isOpen_lt continuous_const g.continuous).mem_nhds hg_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let a : ℝ := 1 / ((n : ℝ) + 2); let b : ℝ := 1 / ((n : ℝ) + 1); let m : ℝ := (a + b) / 2
  have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hfa : (r (a, 1)).1.1 = a := congrArg (fun p ↦ p.1.1)
    (hr_fix ⟨(a, 1), Or.inl ⟨Or.inr ⟨n + 1, by push_cast; dsimp [a]; ring⟩, mem_univ _⟩⟩)
  have hfb : (r (b, 1)).1.1 = b := congrArg (fun p ↦ p.1.1)
    (hr_fix ⟨(b, 1), Or.inl ⟨(mem_cantorSeqSet_iff b).mpr (Or.inr ⟨n, rfl⟩), mem_univ _⟩⟩)
  obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc hab.le (by fun_prop : Continuous fun x : ℝ ↦
    (r (x, 1)).1.1).continuousOn (by rw [hfa, hfb]; exact ⟨show a ≤ m by dsimp [m]; linarith,
      show m ≤ b by dsimp [m]; linarith⟩)
  have ha_pos : 0 < a := by positivity
  have hgx_pos : 0 < ((r (x, 1)).1.2 : ℝ) := hUV ⟨hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (ha_pos.trans_le hx_Icc.1)]
    exact lt_of_le_of_lt hx_Icc.2 hn, mem_of_mem_nhds hV⟩
  rcases (mem_cantorSeqSet_iff m).mp (((mem_cylTopZeroSet_iff cantorSeqSet _).mp
    (r (x, 1)).2).elim (fun hA ↦ (show (r (x, 1)).1.1 = m from hfx) ▸ hA)
    fun hs0 ↦ False.elim (by rw [hs0, Icc.coe_zero] at hgx_pos; exact lt_irrefl 0 hgx_pos))
    with hm0 | ⟨k, hk⟩
  · exact absurd hm0 (by dsimp [a, b, m]; positivity)
  · by_cases hkn : k ≤ n
    · have : b ≤ m := hk ▸ one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkn 1); dsimp [m] at this; linarith
    · have : m ≤ a := hk ▸ one_div_le_one_div_of_le (by positivity) (by
        have := (Nat.cast_le (α := ℝ)).mpr (Nat.lt_of_not_ge hkn); push_cast at this; linarith)
      dsimp [m] at this; linarith

/-! ### 4. Corollary 3.14 (`II_fdr`, `fSh_frac.tex:1243-1269`) -/

/-- Full cylinder boundary `A × [0, 1] ∪ X × {0, 1}` inside `X × [0, 1]`. -/
def cylBoundarySet {X : Type*} (A : Set X) : Set (X × unitInterval) :=
  A ×ˢ (Set.univ : Set unitInterval) ∪
    (Set.univ : Set X) ×ˢ ({(0 : unitInterval), 1} : Set unitInterval)

/-- Unapplied definitional equation for `cylBoundarySet`. -/
theorem cylBoundarySet_def {X : Type*} (A : Set X) :
    cylBoundarySet A = A ×ˢ (Set.univ : Set unitInterval) ∪
      (Set.univ : Set X) ×ˢ ({(0 : unitInterval), 1} : Set unitInterval) := by rfl

/-- Membership characterization for `cylBoundarySet`. -/
@[simp, grind =]
theorem mem_cylBoundarySet_iff {X : Type*} (A : Set X) (p : X × unitInterval) :
    p ∈ cylBoundarySet A ↔ p.1 ∈ A ∨ p.2 = 0 ∨ p.2 = 1 := by simp [cylBoundarySet]

/-- When `A` is closed in `X`, `cylBoundarySet A` is closed in `X × [0, 1]`. -/
theorem isClosed_cylBoundarySet {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    IsClosed (cylBoundarySet A) :=
  (hA.prod isClosed_univ).union
    (isClosed_univ.prod isDeformationNegligible_pair_zero_one_unitInterval.isClosed)

/-- Inclusion map `A × [0, 1] ∪ X × {0, 1} ↪ X × [0, 1]`. -/
def inclCylBoundary {X : Type*} [TopologicalSpace X] (A : Set X) :
    C(↥(cylBoundarySet A), X × unitInterval) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Unapplied definitional equation for `inclCylBoundary`. -/
theorem inclCylBoundary_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    ⇑(inclCylBoundary A) = Subtype.val := by rfl

/-- Application lemma for `inclCylBoundary`. -/
@[simp]
theorem inclCylBoundary_apply {X : Type*} [TopologicalSpace X] (A : Set X)
    (p : ↥(cylBoundarySet A)) : inclCylBoundary A p = p.1 := by rfl

/-- For closed `A ⊆ X`, `inclCylBoundary A` is a closed embedding. -/
theorem isClosedEmbedding_inclCylBoundary {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) : Topology.IsClosedEmbedding (inclCylBoundary A) :=
  (isClosed_cylBoundarySet hA).isClosedEmbedding_subtypeVal

private lemma infinite_le_or_gt_half (α : ℕ → unitInterval) :
    (∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j, (α (μ j) : ℝ) ≤ 1 / 2) ∨
    (∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j, 1 / 2 < (α (μ j) : ℝ)) :=
  (Set.infinite_union.mp (by rw [show {k | (α k : ℝ) ≤ 1 / 2} ∪ {k | 1 / 2 < (α k : ℝ)} =
    Set.univ from by ext k; simp [le_or_gt]]; exact Set.infinite_univ)).elim
    (Or.inl ∘ exists_strictMono_mem_of_infinite) (Or.inr ∘ exists_strictMono_mem_of_infinite)

private lemma exists_doubleHalfCyl_sdr {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    {X_M L : Set M} (hL_cl : IsClosed L) (Φ : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)))
    (hΦ_appr : IsApproachingMap (X_M ×ˢ (Set.univ : Set unitInterval)) X_M
      (Φ.comp ((complProdUnivHomeomorph X_M).symm : C(_, _))))
    (hΦ_zero : ∀ m : ↥(X_Mᶜ), Φ (m, 0) = m) (hΦ_one : ∀ m : ↥(X_Mᶜ), (Φ (m, 1) : M) ∈ L)
    (hΦ_fix : ∀ (m : ↥(X_Mᶜ)) (t : unitInterval), (m : M) ∈ L → Φ (m, t) = m) :
    let K : Set (↥(X_Mᶜ) × unitInterval) := {p | (p.2 : ℝ) = 1 / 2 → (p.1 : M) ∈ L}
    ∃ Φ₂ : C(↥K × unitInterval, ↥(X_Mᶜ) × unitInterval), (∀ p : ↥K, Φ₂ (p, 0) = p.1) ∧
      (∀ p : ↥K, (Φ₂ (p, 1)).1.1 ∈ L ∨ (Φ₂ (p, 1)).2 = 0 ∨ (Φ₂ (p, 1)).2 = 1) ∧
      (∀ (p : ↥K) (u : unitInterval), ((p.1.1 : M) ∈ L ∨ p.1.2 = 0 ∨ p.1.2 = 1) →
        Φ₂ (p, u) = p.1) ∧ (∀ (q : ℕ → ↥K) (u : ℕ → unitInterval) (y₁ : M), y₁ ∈ X_M →
        Tendsto (fun k ↦ (q k).1.1.1) atTop (𝓝 y₁) →
        SeqSubconvProd X_M (fun k ↦ Φ₂ (q k, u k)) Subtype.val) := by
  intro K; rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff] at hΦ_appr
  obtain ⟨h, hh⟩ := exists_continuous_eq_zero_iff_of_isClosed hL_cl
  let rFun : (↥(X_Mᶜ) × unitInterval) × unitInterval → unitInterval := fun q ↦
    ⟨max ((q.1.2 : ℝ) - (q.2 : ℝ) * (h q.1.1.1 : ℝ) / 2) 0, le_max_right _ _,
      max_le (by linarith [q.1.2.2.2, mul_nonneg q.2.2.1 (h q.1.1.1).2.1]) zero_le_one⟩
  let tFun : (↥(X_Mᶜ) × unitInterval) × unitInterval → unitInterval := fun q ↦
    ⟨(q.2 : ℝ) * min (2 * (q.1.2 : ℝ) / (h q.1.1.1 : ℝ)) 1, mul_nonneg q.2.2.1
      (le_min (div_nonneg (by linarith [q.1.2.2.1]) (h q.1.1.1).2.1) zero_le_one),
      (mul_le_of_le_one_right q.2.2.1 (min_le_right _ _)).trans q.2.2.2⟩
  have ht_cont_fst : Continuous fun q : (↥(X_Mᶜ) × unitInterval) × unitInterval ↦
      Φ (q.1.1, tFun q) := continuous_iff_continuousAt.mpr fun q₀ ↦ by
    by_cases hm0 : h q₀.1.1.1 = 0
    · have hmL : (q₀.1.1 : M) ∈ L := (hh q₀.1.1.1).mp hm0
      rw [ContinuousAt, tendsto_nhds]; intro W₀ hW₀ hm₀W; rw [hΦ_fix _ _ hmL] at hm₀W
      obtain ⟨V, _, hV_open, _, hmV, hUV, hprod⟩ := generalized_tube_lemma
        (isCompact_singleton (x := q₀.1.1)) isCompact_univ (hW₀.preimage Φ.continuous)
        fun ⟨m, t⟩ ⟨hm_eq, _⟩ ↦ by
          obtain rfl : m = q₀.1.1 := hm_eq; rwa [mem_preimage, hΦ_fix _ t hmL]
      filter_upwards [(hV_open.preimage (continuous_fst.comp continuous_fst)).mem_nhds
        (hmV (mem_singleton _))] with q hqV using hprod ⟨hqV, hUV (mem_univ _)⟩
    · refine Φ.continuous.continuousAt.comp ((by fun_prop : ContinuousAt _ q₀).prodMk ?_)
      rw [ContinuousAt, tendsto_subtype_rng]; dsimp only [tFun]
      exact (by fun_prop (disch := exact Subtype.coe_ne_coe.mpr hm0) : ContinuousAt _ q₀).tendsto
  let Ψ₀ : C((↥(X_Mᶜ) × unitInterval) × unitInterval, ↥(X_Mᶜ) × unitInterval) :=
    ⟨fun q ↦ (Φ (q.1.1, tFun q), rFun q), ht_cont_fst.prodMk (by fun_prop)⟩
  have hΨ₀_zero (p : ↥(X_Mᶜ) × unitInterval) : Ψ₀ (p, 0) = p := Prod.ext
    (by change Φ (p.1, tFun (p, 0)) = p.1
        rw [show tFun (p, 0) = 0 from Subtype.ext (by simp [tFun]), hΦ_zero])
    (Subtype.ext (by change (rFun (p, 0) : ℝ) = p.2; simp [rFun, p.2.2.1]))
  have hΨ₀_one (m : ↥(X_Mᶜ)) (s : unitInterval) :
      (Ψ₀ ((m, s), 1)).1.1 ∈ L ∨ (Ψ₀ ((m, s), 1)).2 = 0 := by
    by_cases hle : (h m.1 : ℝ) ≤ 2 * (s : ℝ)
    · left; by_cases hm0 : h m.1 = 0
      · dsimp [Ψ₀]; rw [hΦ_fix _ _ ((hh m.1).mp hm0)]; exact (hh m.1).mp hm0
      · dsimp [Ψ₀]; rw [show tFun ((m, s), 1) = 1 from Subtype.ext (by simp [tFun, min_eq_right
          ((one_le_div (lt_of_le_of_ne (h m.1).2.1 (Subtype.coe_ne_coe.mpr hm0).symm)).mpr hle)])]
        exact hΦ_one m
    · right; exact Subtype.ext (by simp [Ψ₀, rFun]; linarith)
  have hΨ₀_fix (m : ↥(X_Mᶜ)) (s u : unitInterval) (hp : (m : M) ∈ L ∨ s = 0) :
      Ψ₀ ((m, s), u) = (m, s) := Prod.ext
    (by dsimp [Ψ₀]; rw [show tFun ((m, s), u) = 0 from Subtype.ext <| hp.elim
          (fun hmL ↦ by simp [tFun, (hh m.1).mpr hmL]) fun hs0 ↦ by simp [tFun, hs0], hΦ_zero])
    (Subtype.ext <| hp.elim (fun hmL ↦ by simp [Ψ₀, rFun, (hh m.1).mpr hmL, s.2.1])
      fun hs0 ↦ by subst hs0; simp [Ψ₀, rFun]; have := mul_nonneg u.2.1 (h m.1).2.1; linarith)
  have hΨ₀_appr (m : ℕ → ↥(X_Mᶜ)) (s u : ℕ → unitInterval) (x₀ : M) (hx₀ : x₀ ∈ X_M)
      (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x₀)) :
      SeqSubconvProd X_M (fun k ↦ Ψ₀ ((m k, s k), u k)) Subtype.val := by
    obtain ⟨y₀, hy₀, ns₁, hns₁, hy⟩ := hΦ_appr m (fun k ↦ tFun ((m k, s k), u k)) x₀ hx₀ hm
    obtain ⟨s₀, ns₂, hns₂, hs⟩ :=
      CompactSpace.tendsto_subseq fun k ↦ rFun ((m (ns₁ k), s (ns₁ k)), u (ns₁ k))
    exact ⟨y₀, hy₀, s₀, ns₁ ∘ ns₂, hns₁.comp hns₂, hy.comp hns₂.tendsto_atTop, hs⟩
  let phi2Fun : ↥K × unitInterval → ↥(X_Mᶜ) × unitInterval := fun q ↦
    if (q.1.1.2 : ℝ) ≤ 1 / 2 then Ψ₀ (q.1.1, q.2)
    else let p := Ψ₀ ((q.1.1.1, σ q.1.1.2), q.2); (p.1, σ p.2)
  refine ⟨⟨phi2Fun, (by fun_prop : Continuous fun q : ↥K × unitInterval ↦ Ψ₀ (q.1.1, q.2)).if_le
      (by fun_prop) (by fun_prop) continuous_const fun q hs_half ↦ by
        simp [hΨ₀_fix _ _ _ (Or.inl (q.1.2 hs_half)), symm_symm]⟩,
    fun p ↦ by dsimp [phi2Fun]; split_ifs <;> simp [hΨ₀_zero, symm_symm],
    fun p ↦ by
      dsimp [phi2Fun]; split_ifs
      · exact (hΨ₀_one p.1.1 p.1.2).elim Or.inl (Or.inr ∘ Or.inl)
      · exact (hΨ₀_one p.1.1 (σ p.1.2)).elim Or.inl fun hs0 ↦ Or.inr (Or.inr (by simp [hs0])),
    fun p u hp ↦ by
      dsimp [phi2Fun]; split_ifs with hle
      · exact hΨ₀_fix p.1.1 p.1.2 u <| hp.elim Or.inl fun hs ↦
          Or.inr (hs.resolve_right fun h1 ↦ by norm_num [h1] at hle)
      · simp [hΨ₀_fix p.1.1 (σ p.1.2) u <| hp.elim Or.inl fun hs ↦
          Or.inr (by rw [hs.resolve_left fun h0 ↦ by norm_num [h0] at hle, symm_one]), symm_symm],
    fun q u y₁ hy₁ hq ↦ ?_⟩
  rcases infinite_le_or_gt_half (fun k ↦ (q k).1.2) with ⟨ν, hν, hνT⟩ | ⟨ν, hν, hνT⟩
  · obtain ⟨y₀, hy₀, s₀, ns, hns, hy, hs⟩ := hΨ₀_appr (fun k ↦ (q (ν k)).1.1)
      (fun k ↦ (q (ν k)).1.2) (fun k ↦ u (ν k)) y₁ hy₁ (hq.comp hν.tendsto_atTop)
    refine ⟨y₀, hy₀, s₀, ν ∘ ns, hν.comp hns, hy.congr fun k ↦ ?_, hs.congr fun k ↦ ?_⟩
    all_goals dsimp only [Function.comp_apply, ContinuousMap.coe_mk, phi2Fun]
    all_goals rw [ite_eq_left_iff.mpr fun h ↦ absurd (hνT (ns k)) h]
  · obtain ⟨y₀, hy₀, s₀, ns, hns, hy, hs⟩ := hΨ₀_appr (fun k ↦ (q (ν k)).1.1)
      (fun k ↦ σ (q (ν k)).1.2) (fun k ↦ u (ν k)) y₁ hy₁ (hq.comp hν.tendsto_atTop)
    refine ⟨y₀, hy₀, σ s₀, ν ∘ ns, hν.comp hns, hy.congr fun k ↦ ?_,
      (continuous_symm.continuousAt.tendsto.comp hs).congr fun k ↦ ?_⟩
    all_goals dsimp only [Function.comp_apply, ContinuousMap.coe_mk, phi2Fun]
    all_goals rw [ite_eq_right_iff.mpr fun h ↦ absurd (hνT (ns k)) (not_lt.mpr h)]

/-- Corollary 3.14 (`II_fdr`, `fSh_frac.tex:1243-1269`): if `i : C(A, X)` is an FDR-embedding,
then the inclusion of `(Set.range i) × [0, 1] ∪ X × {0, 1}` into `X × [0, 1]` is an
FDR-embedding. -/
theorem isFdrEmbedding_cylinder_boundary {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {i : C(A, X)} (hi : IsFdrEmbedding i) :
    IsFdrEmbedding (inclCylBoundary (Set.range i)) := by
  obtain ⟨hi_cl, ⟨w⟩⟩ := (isFdrEmbedding_iff i).mp hi
  have : MetrizableSpace w.ambient := w.isAr.metrizableSpace
  have : MetrizableSpace X := w.isClosedEmbedding_inclX.isEmbedding.metrizableSpace
  let M := w.ambient; let X_M : Set M := Set.range w.inclX; let L : Set M := w.subAr
  let inclX' : C(X × unitInterval, M × unitInterval) := w.inclX.prodMap (ContinuousMap.id _)
  have hiX' : Topology.IsClosedEmbedding inclX' := w.isClosedEmbedding_inclX.prodMap .id
  have hrange_inclX' : Set.range inclX' = X_M ×ˢ Set.univ := by ext ⟨m, s⟩; simp [inclX', X_M]
  let subAr' : Set (M × unitInterval) := L ×ˢ Set.univ ∪ Set.univ ×ˢ {(0 : unitInterval), 1}
  have hinter' : subAr' ∩ Set.range inclX' =
      Set.range (inclX'.comp (inclCylBoundary (Set.range i))) := by
    rw [hrange_inclX']; ext ⟨m, s⟩; constructor
    · rintro ⟨⟨hmL, -⟩ | ⟨-, hs⟩, ⟨x, rfl⟩, -⟩
      · obtain ⟨a, ha⟩ := w.subAr_inter_range.subset ⟨hmL, ⟨x, rfl⟩⟩
        exact ⟨⟨(i a, s), Or.inl ⟨⟨a, rfl⟩, mem_univ _⟩⟩, Prod.ext ha rfl⟩
      · exact ⟨⟨(x, s), Or.inr ⟨mem_univ _, by simpa using hs⟩⟩, rfl⟩
    · rintro ⟨⟨⟨x, s'⟩, hxs'⟩, hxs⟩; rw [← hxs]; rcases hxs' with hx | hs
      · obtain ⟨a, rfl⟩ := hx.1
        exact ⟨Or.inl ⟨w.inclX_comp_mem_subAr a, mem_univ _⟩, ⟨i a, rfl⟩, mem_univ _⟩
      · exact ⟨Or.inr ⟨mem_univ _, hs.2⟩, ⟨x, rfl⟩, mem_univ _⟩
  have hnegA' : IsDeformationNegligible (Subtype.val ⁻¹'
      Set.range (inclX'.comp (inclCylBoundary (Set.range i))) : Set ↥subAr') := by
    obtain ⟨H, hH0, hHpos, hHL⟩ := w.exists_joint_homotopy
    exact isDeformationNegligible_prod_subAr rfl ((hiX'.comp
      (isClosedEmbedding_inclCylBoundary hi_cl.isClosed_range)).isClosed_range.preimage
      continuous_subtype_val) (fun p hp ↦ (hrange_inclX' ▸ (hinter' ▸ hp).2).1) H hH0 hHpos hHL
  let τ : C((↥(X_Mᶜ) × unitInterval) × unitInterval, unitInterval) := ⟨fun q ↦
    ⟨(1 - |2 * (q.1.2 : ℝ) - 1|) * (q.2 : ℝ), mul_nonneg (sub_nonneg.mpr (abs_le.mpr
      ⟨by linarith [q.1.2.2.1], by linarith [q.1.2.2.2]⟩)) q.2.2.1, (mul_le_of_le_one_left q.2.2.1
      (by linarith [abs_nonneg (2 * (q.1.2 : ℝ) - 1)])).trans q.2.2.2⟩, by fun_prop⟩
  let Φ₁ : C((↥(X_Mᶜ) × unitInterval) × unitInterval, ↥(X_Mᶜ) × unitInterval) :=
    ⟨fun q ↦ (w.Phi (q.1.1, τ q), q.1.2), by fun_prop⟩
  let K : Set (↥(X_Mᶜ) × unitInterval) := {p | (p.2 : ℝ) = 1 / 2 → (p.1 : M) ∈ L}
  obtain ⟨Φ₂, hΦ₂_zero, hΦ₂_one, hΦ₂_fix, hΦ₂_appr⟩ := exists_doubleHalfCyl_sdr w.isClosed_subAr
    w.Phi w.approaching_Phi w.Phi_zero w.Phi_one_mem_subAr w.Phi_fixed
  have hΦ₁_K (p) : Φ₁ (p, 1) ∈ K := fun hs_half ↦ by
    dsimp [Φ₁] at hs_half; change (w.Phi (p.1, τ (p, 1)) : M) ∈ L
    rw [show τ (p, 1) = 1 from Subtype.ext (by simp [τ, hs_half])]; exact w.Phi_one_mem_subAr p.1
  let uHalf : C(unitInterval, unitInterval) := ⟨fun u ↦ ⟨min (2 * (u : ℝ)) 1,
    le_min (by linarith [u.2.1]) zero_le_one, min_le_right _ _⟩, by fun_prop⟩
  let uTail : C(unitInterval, unitInterval) := ⟨fun u ↦ ⟨max (2 * (u : ℝ) - 1) 0,
    le_max_right _ _, max_le (by linarith [u.2.2]) zero_le_one⟩, by fun_prop⟩
  let PhiTilde0 : C((↥(X_Mᶜ) × unitInterval) × unitInterval, ↥(X_Mᶜ) × unitInterval) :=
    ⟨fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then Φ₁ (q.1, uHalf q.2)
        else Φ₂ (⟨Φ₁ (q.1, 1), hΦ₁_K q.1⟩, uTail q.2),
      (by fun_prop : Continuous fun q : (↥(X_Mᶜ) × unitInterval) × unitInterval ↦
        Φ₁ (q.1, uHalf q.2)).if_le (by fun_prop) (by fun_prop) continuous_const fun q hh ↦ by
        rw [show uHalf q.2 = 1 from Subtype.ext (by simp [uHalf, show (q.2 : ℝ) = 1 / 2 from hh]),
          show uTail q.2 = 0 from Subtype.ext (by simp [uTail, show (q.2 : ℝ) = 1 / 2 from hh]),
          hΦ₂_zero]⟩
  have hphi_le p (v : unitInterval) (h : (v : ℝ) ≤ 1 / 2) :
      PhiTilde0 (p, v) = Φ₁ (p, uHalf v) := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hphi_gt p (v : unitInterval) (h : 1 / 2 < (v : ℝ)) :
      PhiTilde0 (p, v) = Φ₂ (⟨Φ₁ (p, 1), hΦ₁_K p⟩, uTail v) :=
    ite_eq_right_iff.mpr fun hn ↦ absurd h (not_lt.mpr hn)
  obtain ⟨hΦ₀_appr, hΦ₀_zero, hΦ₀_one, hΦ₀_fix⟩ :=
    prod_sdr_of_complProd (T := {(0 : unitInterval), 1}) PhiTilde0
      (fun p ↦ by
        rw [hphi_le _ _ (by norm_num), show uHalf 0 = 0 from Subtype.ext (by simp [uHalf])]
        ext <;> simp [Φ₁, τ, w.Phi_zero])
      (fun p ↦ by
        rw [hphi_gt _ _ (by norm_num),
          show uTail 1 = 1 from Subtype.ext (by simp [uTail]; norm_num)]
        exact (hΦ₂_one _).imp_right fun h ↦ by simpa using h)
      (fun p u hp ↦ by
        have hep : p.1.1 ∈ L ∨ p.2 = 0 ∨ p.2 = 1 := hp.imp_right fun h ↦ by simpa using h
        have hΦ₁_fix (v) : Φ₁ (p, v) = p := hep.elim (fun hl ↦ Prod.ext (w.Phi_fixed _ _ hl) rfl)
          fun hs ↦ Prod.ext (by dsimp [Φ₁]; rw [show τ (p, v) = 0 from Subtype.ext (hs.elim
            (fun h0 ↦ by simp [τ, h0]) fun h1 ↦ by simp [τ, h1]; norm_num), w.Phi_zero]) rfl
        have hp_K : p ∈ K := fun h ↦ hep.elim id fun hs ↦ by
          rcases hs with h0 | h1 <;> [rw [h0] at h; rw [h1] at h] <;> norm_num at h
        dsimp [PhiTilde0]; split_ifs
        · exact hΦ₁_fix _
        · rw [show (⟨Φ₁ (p, 1), hΦ₁_K p⟩ : ↥K) = ⟨p, hp_K⟩ from Subtype.ext (hΦ₁_fix 1)]
          exact hΦ₂_fix ⟨p, hp_K⟩ _ hep)
      (fun m s u x₀ hx₀ hm_lim ↦ by
        have hw_appr := (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp
          w.approaching_Phi
        rcases infinite_le_or_gt_half u with ⟨μ, hμ, hμS⟩ | ⟨μ, hμ, hμS⟩
        · obtain ⟨y₀, hy₀, ns₁, hns₁, hy⟩ := hw_appr (m ∘ μ) (fun j ↦ τ ((m (μ j), s (μ j)),
            uHalf (u (μ j)))) x₀ hx₀ (hm_lim.comp hμ.tendsto_atTop)
          obtain ⟨s₀, ns₂, hns₂, hs⟩ := CompactSpace.tendsto_subseq fun j ↦ s (μ (ns₁ j))
          exact ⟨y₀, hy₀, s₀, μ ∘ ns₁ ∘ ns₂, hμ.comp (hns₁.comp hns₂),
            (hy.comp hns₂.tendsto_atTop).congr fun j ↦ by simp [hphi_le _ _ (hμS _), Φ₁],
            hs.congr fun j ↦ by simp [hphi_le _ _ (hμS _), Φ₁]⟩
        · obtain ⟨y₁, hy₁, ns₁, hns₁, hy₁_lim⟩ := hw_appr (m ∘ μ)
            (fun j ↦ τ ((m (μ j), s (μ j)), 1)) x₀ hx₀ (hm_lim.comp hμ.tendsto_atTop)
          obtain ⟨y₀, hy₀, s₀, ns₂, hns₂, hy, hs⟩ := hΦ₂_appr
            (fun j ↦ ⟨Φ₁ ((m (μ (ns₁ j)), s (μ (ns₁ j))), 1), hΦ₁_K _⟩)
            (fun j ↦ uTail (u (μ (ns₁ j)))) y₁ hy₁ hy₁_lim
          exact ⟨y₀, hy₀, s₀, μ ∘ ns₁ ∘ ns₂, hμ.comp (hns₁.comp hns₂),
            hy.congr fun j ↦ congrArg (fun p ↦ (p.1 : M)) (hphi_gt _ _ (hμS _)).symm,
            hs.congr fun j ↦ congrArg Prod.snd (hphi_gt _ _ (hμS _)).symm⟩)
  exact isFdrEmbedding_of_prodSdr (isClosedEmbedding_inclCylBoundary hi_cl.isClosed_range) w.isAr
    hiX' hrange_inclX' w.negX ((w.isClosed_subAr.prod isClosed_univ).union
      (isClosed_univ.prod isDeformationNegligible_pair_zero_one_unitInterval.isClosed))
    (isAr_prod_union_zero_one w.isAr w.isClosed_subAr w.isAr_subAr) hinter' hnegA'
    hΦ₀_appr hΦ₀_zero hΦ₀_one hΦ₀_fix

end Papers.arxiv_2311_11624
