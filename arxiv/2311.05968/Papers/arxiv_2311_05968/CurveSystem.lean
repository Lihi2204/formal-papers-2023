module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
public import Papers.arxiv_2311_05968.CircleOrder

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import Mathlib.Topology.Subpath
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Curve Systems in the Unit Disk, Jordan Separation, and Transversality

Formalizes Section 2 of Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.ProperDiskCurve`: a continuous injective curve $I \to
  \overline{\mathbb{D}^2}$ whose endpoints lie on $\partial \mathbb{D}^2$ and whose interior maps
  into $\mathbb{D}^2$.
- `Papers.arxiv_2311_05968.CurveSystem`: a family $\mathcal{C}$ of properly embedded disk curves
  satisfying `(C1)–(C3)` with trace-equality uniqueness, together with canonical selectors `line`,
  `curveThrough`, `curveFrom`, `projPt`, `seg`, `openSeg`, `closedRay`, `halfOpenRay`, singleton
  intersection `inter_subsingleton_of_image_ne`, and `(C5)` (`property_C5`).
- `Papers.arxiv_2311_05968.ProperDiskCurve.cwSide`, `ProperDiskCurve.ccwSide`: Jordan separation
  of $\mathbb{D}^2 \setminus c$ into two disjoint nonempty open path-connected components via
  `TauCeti.IsThetaTriad` and `TauCeti.exists_homeomorph_closedBall_crosscut_rel_boundary`.
- `Papers.arxiv_2311_05968.IntersectsTransversely`, `CurveSystem.property_C4`,
  `CurveSystem.inter_diskTrace_nonempty_iff_alternatingOnCircle`: transversality `(C4)` and the
  alternating-endpoints characterization of interior intersections.
- `Papers.arxiv_2311_05968.euclideanCurveSystem`, `CurveSystem.mapHomeomorph`: concrete models
  given by Euclidean chords in $\mathbb{D}^2$ and pushforward under boundary-preserving disk
  homeomorphisms.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### Properly Embedded Curves in the Unit Disk -/

/-- A continuous injective curve $c : [0, 1] \to \overline{\mathbb{D}^2}$ with endpoints on
$\partial \mathbb{D}^2$ and interior $(0, 1)$ mapped into $\mathbb{D}^2$. -/
structure ProperDiskCurve where
  /-- Parametrization on the unit interval. -/
  toFun : I → ℂ
  /-- Continuity of the parametrization. -/
  continuous_toFun : Continuous toFun
  /-- Injectivity of the parametrization. -/
  injective_toFun : Function.Injective toFun
  /-- The starting endpoint lies on $\partial \mathbb{D}^2$. -/
  start_mem_circle : toFun 0 ∈ Circle2D
  /-- The ending endpoint lies on $\partial \mathbb{D}^2$. -/
  end_mem_circle : toFun 1 ∈ Circle2D
  /-- Every interior parameter maps into the open disk $\mathbb{D}^2$. -/
  interior_mem_disk : ∀ t : I, t ≠ 0 → t ≠ 1 → toFun t ∈ Disk2D

namespace ProperDiskCurve

/-- The starting boundary point $c(0) \in \partial \mathbb{D}^2$. -/
@[expose] def startPt (c : ProperDiskCurve) : CirclePt := ⟨c.toFun 0, c.start_mem_circle⟩

/-- The ending boundary point $c(1) \in \partial \mathbb{D}^2$. -/
@[expose] def endPt (c : ProperDiskCurve) : CirclePt := ⟨c.toFun 1, c.end_mem_circle⟩

@[simp]
theorem coe_startPt (c : ProperDiskCurve) : (c.startPt : ℂ) = c.toFun 0 := by rfl

@[simp]
theorem coe_endPt (c : ProperDiskCurve) : (c.endPt : ℂ) = c.toFun 1 := by rfl

theorem startPt_ne_endPt (c : ProperDiskCurve) : c.startPt ≠ c.endPt := fun h ↦ by
  have h01 : (0 : I) = 1 := c.injective_toFun (congrArg Subtype.val h)
  exact zero_ne_one (congrArg Subtype.val h01)

/-- The curve viewed as a `Path` in `ℂ` between its boundary endpoints. -/
@[expose] def toPath (c : ProperDiskCurve) : Path c.startPt.1 c.endPt.1 :=
  ⟨⟨c.toFun, c.continuous_toFun⟩, rfl, rfl⟩

@[simp]
theorem toPath_apply (c : ProperDiskCurve) (t : I) : c.toPath t = c.toFun t := by rfl

theorem injective_toPath (c : ProperDiskCurve) : Function.Injective c.toPath := by
  exact c.injective_toFun

/-- The full closed trace $c([0, 1]) \subset \overline{\mathbb{D}^2}$. -/
@[expose] def image (c : ProperDiskCurve) : Set ℂ := Set.range c.toFun

theorem image_def (c : ProperDiskCurve) : c.image = Set.range c.toFun := by rfl

@[simp]
theorem range_toPath (c : ProperDiskCurve) : Set.range c.toPath = c.image := by rfl

/-- The open interior trace $c([0, 1]) \cap \mathbb{D}^2$. -/
@[expose] noncomputable def diskTrace (c : ProperDiskCurve) : Set ℂ := c.image ∩ Disk2D

theorem diskTrace_def (c : ProperDiskCurve) : c.diskTrace = c.image ∩ Disk2D := by rfl

/-- The unordered pair of boundary endpoints $\{c(0), c(1)\} \subset \partial \mathbb{D}^2$. -/
@[expose] def endpoints (c : ProperDiskCurve) : Set CirclePt := {c.startPt, c.endPt}

theorem endpoints_def (c : ProperDiskCurve) : c.endpoints = {c.startPt, c.endPt} := by rfl

@[simp]
theorem mem_endpoints_iff (c : ProperDiskCurve) {ξ : CirclePt} :
    ξ ∈ c.endpoints ↔ ξ = c.startPt ∨ ξ = c.endPt := by
  exact (Iff.rfl : ξ ∈ c.endpoints ↔ ξ = c.startPt ∨ ξ = c.endPt)

theorem startPt_mem_endpoints (c : ProperDiskCurve) : c.startPt ∈ c.endpoints := by
  rw [c.endpoints_def]; exact Or.inl rfl

theorem endPt_mem_endpoints (c : ProperDiskCurve) : c.endPt ∈ c.endpoints := by
  rw [c.endpoints_def]; exact Or.inr rfl

theorem startPt_mem_image (c : ProperDiskCurve) : c.startPt.1 ∈ c.image := by exact ⟨0, rfl⟩

theorem endPt_mem_image (c : ProperDiskCurve) : c.endPt.1 ∈ c.image := by exact ⟨1, rfl⟩

theorem mem_image_of_mem_diskTrace {c : ProperDiskCurve} {z : ℂ} (hz : z ∈ c.diskTrace) :
    z ∈ c.image := hz.1

theorem mem_disk_of_mem_diskTrace {c : ProperDiskCurve} {z : ℂ} (hz : z ∈ c.diskTrace) :
    z ∈ Disk2D := hz.2

theorem toFun_mem_disk_of_mem_Ioo (c : ProperDiskCurve) {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    c.toFun t ∈ Disk2D :=
  c.interior_mem_disk t (ne_of_gt ht.1) (ne_of_lt ht.2)

theorem toFun_mem_closedDisk (c : ProperDiskCurve) (t : I) : c.toFun t ∈ ClosedDisk2D := by
  by_cases h0 : t = 0
  · subst h0; exact Metric.sphere_subset_closedBall c.start_mem_circle
  · by_cases h1 : t = 1
    · subst h1; exact Metric.sphere_subset_closedBall c.end_mem_circle
    · exact Metric.ball_subset_closedBall (c.interior_mem_disk t h0 h1)

theorem image_subset_closedDisk (c : ProperDiskCurve) : c.image ⊆ ClosedDisk2D := by
  rintro _ ⟨t, rfl⟩; exact c.toFun_mem_closedDisk t

theorem toFun_mem_disk_iff (c : ProperDiskCurve) (t : I) :
    c.toFun t ∈ Disk2D ↔ t ∈ Ioo (0 : I) 1 := by
  refine ⟨fun h ↦ ?_, c.toFun_mem_disk_of_mem_Ioo⟩
  have hlt : ‖c.toFun t‖ < 1 := mem_ball_zero_iff.mp h
  have h0 : t ≠ 0 := by
    rintro rfl
    have h1 : ‖c.toFun 0‖ = 1 := mem_sphere_zero_iff_norm.mp c.start_mem_circle
    linarith
  have h1 : t ≠ 1 := by
    rintro rfl
    have h1 : ‖c.toFun 1‖ = 1 := mem_sphere_zero_iff_norm.mp c.end_mem_circle
    linarith
  exact ⟨lt_of_le_of_ne t.2.1 (fun he ↦ h0 he.symm),
    lt_of_le_of_ne t.2.2 (fun he ↦ h1 he)⟩

theorem toFun_mem_circle_iff (c : ProperDiskCurve) (t : I) :
    c.toFun t ∈ Circle2D ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hd : ‖c.toFun t‖ < 1 := mem_ball_zero_iff.mp (c.interior_mem_disk t hnot.1 hnot.2)
    have hs : ‖c.toFun t‖ = 1 := mem_sphere_zero_iff_norm.mp h
    linarith
  · rintro (rfl | rfl)
    · exact c.start_mem_circle
    · exact c.end_mem_circle

theorem diskTrace_eq_image_Ioo (c : ProperDiskCurve) :
    c.diskTrace = c.toFun '' Ioo (0 : I) 1 := by
  ext z
  simp only [diskTrace_def, image_def, mem_inter_iff, mem_range, mem_image]
  constructor
  · rintro ⟨⟨t, rfl⟩, hd⟩
    exact ⟨t, (c.toFun_mem_disk_iff t).mp hd, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ht⟩

theorem image_inter_circle (c : ProperDiskCurve) :
    c.image ∩ Circle2D = {c.startPt.1, c.endPt.1} := by
  ext z
  simp only [image_def, mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff,
    coe_startPt, coe_endPt]
  constructor
  · rintro ⟨⟨t, rfl⟩, hc⟩
    rcases (c.toFun_mem_circle_iff t).mp hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, c.start_mem_circle⟩
    · exact ⟨⟨1, rfl⟩, c.end_mem_circle⟩

theorem mem_image_circle_iff (c : ProperDiskCurve) {ξ : CirclePt} :
    ξ.1 ∈ c.image ↔ ξ ∈ c.endpoints := by
  have h := Set.ext_iff.mp c.image_inter_circle ξ.1
  simp only [mem_inter_iff, ξ.2, and_true, mem_insert_iff, mem_singleton_iff] at h
  rw [h, mem_endpoints_iff]
  simp [Subtype.ext_iff]

theorem endpoints_eq_of_image_eq {c₁ c₂ : ProperDiskCurve} (h : c₁.image = c₂.image) :
    c₁.endpoints = c₂.endpoints := by
  ext ξ
  rw [← c₁.mem_image_circle_iff, ← c₂.mem_image_circle_iff, h]

theorem diskTrace_eq_of_image_eq {c₁ c₂ : ProperDiskCurve} (h : c₁.image = c₂.image) :
    c₁.diskTrace = c₂.diskTrace := by
  rw [diskTrace_def, diskTrace_def, h]

theorem isClosedEmbedding (c : ProperDiskCurve) : IsClosedEmbedding c.toFun :=
  c.continuous_toFun.isClosedEmbedding c.injective_toFun

theorem isCompact_image (c : ProperDiskCurve) : IsCompact c.image :=
  isCompact_range c.continuous_toFun

theorem isClosed_image (c : ProperDiskCurve) : IsClosed c.image :=
  c.isCompact_image.isClosed

theorem isConnected_image (c : ProperDiskCurve) : IsConnected c.image :=
  isConnected_range c.continuous_toFun

theorem isPathConnected_image (c : ProperDiskCurve) : IsPathConnected c.image := by
  refine ⟨c.toFun 0, ⟨0, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hy
  have hp : JoinedIn (Icc (0 : ℝ) 1) (0 : ℝ) t.1 :=
    (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩ |>.joinedIn
      (0 : ℝ) (left_mem_Icc.mpr zero_le_one) t.1 t.2
  obtain ⟨γ, hγ⟩ := hp
  refine ⟨⟨⟨fun s ↦ c.toFun ⟨γ s, hγ s⟩,
      c.continuous_toFun.comp (γ.continuous.subtype_mk _)⟩,
      congrArg c.toFun (Subtype.ext γ.source), congrArg c.toFun (Subtype.ext γ.target)⟩,
    fun s ↦ ⟨⟨γ s, hγ s⟩, rfl⟩⟩

theorem isConnected_diskTrace (c : ProperDiskCurve) : IsConnected c.diskTrace := by
  rw [diskTrace_eq_image_Ioo]
  have hne : (Ioo (0 : I) 1).Nonempty := ⟨⟨1 / 2, by norm_num, by norm_num⟩, by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num⟩
  have hconn : IsConnected (Ioo (0 : I) 1) := isConnected_Ioo (by
    change (0 : ℝ) < 1; norm_num)
  exact hconn.image c.toFun c.continuous_toFun.continuousOn

theorem diskTrace_nonempty (c : ProperDiskCurve) : c.diskTrace.Nonempty :=
  c.isConnected_diskTrace.nonempty

/-- Reversing the orientation of a `ProperDiskCurve` via $t \mapsto 1 - t$. -/
def reverse (c : ProperDiskCurve) : ProperDiskCurve where
  toFun t := c.toFun (σ t)
  continuous_toFun := c.continuous_toFun.comp unitInterval.continuous_symm
  injective_toFun _ _ h := unitInterval.symm_bijective.injective (c.injective_toFun h)
  start_mem_circle := by simpa using c.end_mem_circle
  end_mem_circle := by simpa using c.start_mem_circle
  interior_mem_disk t h0 h1 := by
    refine c.interior_mem_disk (σ t) ?_ ?_
    · intro hs; exact h1 (by simpa using congrArg σ hs)
    · intro hs; exact h0 (by simpa using congrArg σ hs)

@[simp]
theorem reverse_apply (c : ProperDiskCurve) (t : I) : c.reverse.toFun t = c.toFun (σ t) := by rfl

@[simp]
theorem startPt_reverse (c : ProperDiskCurve) : c.reverse.startPt = c.endPt := by
  apply Subtype.ext; change c.toFun (σ 0) = c.toFun 1; simp

@[simp]
theorem endPt_reverse (c : ProperDiskCurve) : c.reverse.endPt = c.startPt := by
  apply Subtype.ext; change c.toFun (σ 1) = c.toFun 0; simp

@[simp]
theorem image_reverse (c : ProperDiskCurve) : c.reverse.image = c.image := by
  ext z
  simp only [image_def, mem_range, reverse_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simpa using ht⟩⟩

@[simp]
theorem diskTrace_reverse (c : ProperDiskCurve) : c.reverse.diskTrace = c.diskTrace :=
  diskTrace_eq_of_image_eq c.image_reverse

@[simp]
theorem endpoints_reverse (c : ProperDiskCurve) : c.reverse.endpoints = c.endpoints := by
  rw [c.reverse.endpoints_def, c.endpoints_def, c.startPt_reverse, c.endPt_reverse, pair_comm]

theorem reverse_reverse (c : ProperDiskCurve) : c.reverse.reverse = c := by
  cases c; simp [reverse]

/-- The closed subsegment of `c` between parameters `s` and `t`. -/
@[expose] def subsegment (c : ProperDiskCurve) (s t : I) : Set ℂ := c.toFun '' uIcc s t

theorem subsegment_def (c : ProperDiskCurve) (s t : I) :
    c.subsegment s t = c.toFun '' uIcc s t := by rfl

/-- The open subsegment of `c` strictly between parameters `s` and `t`. -/
@[expose] noncomputable def openSubsegment (c : ProperDiskCurve) (s t : I) : Set ℂ :=
  c.toFun '' uIoo s t

theorem openSubsegment_def (c : ProperDiskCurve) (s t : I) :
    c.openSubsegment s t = c.toFun '' uIoo s t := by rfl

/-- The closed subray from `c.toFun 0` to `c.toFun t`. -/
@[expose] def subrayToStart (c : ProperDiskCurve) (t : I) : Set ℂ := c.toFun '' Icc 0 t

theorem subrayToStart_def (c : ProperDiskCurve) (t : I) :
    c.subrayToStart t = c.toFun '' Icc 0 t := by rfl

/-- The closed subray from `c.toFun t` to `c.toFun 1`. -/
@[expose] def subrayToEnd (c : ProperDiskCurve) (t : I) : Set ℂ := c.toFun '' Icc t 1

theorem subrayToEnd_def (c : ProperDiskCurve) (t : I) :
    c.subrayToEnd t = c.toFun '' Icc t 1 := by rfl

/-- The half-open subray $(0, t]$ from `c.toFun t` toward `c.startPt`, in $\mathbb{D}^2$. -/
@[expose] def halfOpenSubrayToStart (c : ProperDiskCurve) (t : I) : Set ℂ := c.toFun '' Ioc 0 t

theorem halfOpenSubrayToStart_def (c : ProperDiskCurve) (t : I) :
    c.halfOpenSubrayToStart t = c.toFun '' Ioc 0 t := by rfl

/-- The half-open subray $[t, 1)$ from `c.toFun t` toward `c.endPt`, contained in $\mathbb{D}^2$. -/
@[expose] def halfOpenSubrayToEnd (c : ProperDiskCurve) (t : I) : Set ℂ := c.toFun '' Ico t 1

theorem halfOpenSubrayToEnd_def (c : ProperDiskCurve) (t : I) :
    c.halfOpenSubrayToEnd t = c.toFun '' Ico t 1 := by rfl

private lemma reparam_exists_strictMono_of_image_eq_same_start {c₁ c₂ : ProperDiskCurve}
    (himg : c₁.image = c₂.image) (hstart : c₁.startPt = c₂.startPt) :
    ∃ φ : I ≃ₜ I, StrictMono φ ∧ ∀ t : I, c₁.toFun (φ t) = c₂.toFun t := by
  have hend : c₁.endPt = c₂.endPt := by
    have he := endpoints_eq_of_image_eq himg
    have hmem : c₂.endPt ∈ c₁.endpoints := he.symm ▸ c₂.endPt_mem_endpoints
    rcases hmem with h1 | h2
    · exfalso; exact c₂.startPt_ne_endPt (hstart.symm.trans h1.symm)
    · exact h2.symm
  let p₂ : Path c₁.startPt.1 c₁.endPt.1 :=
    c₂.toPath.cast (congrArg Subtype.val hstart) (congrArg Subtype.val hend)
  have hp₂_inj : Function.Injective p₂ := fun a b h ↦ by
    apply c₂.injective_toPath
    exact h
  have hr : Set.range c₁.toPath = Set.range p₂ := by
    change c₁.image = Set.range c₂.toFun
    exact himg
  refine ⟨Path.arcReparamHomeomorph c₁.injective_toPath hp₂_inj hr,
    Path.strictMono_arcReparamHomeomorph c₁.injective_toPath hp₂_inj hr, fun t ↦ ?_⟩
  exact Path.apply_arcReparamHomeomorph c₁.injective_toPath hp₂_inj hr t

theorem subsegment_eq_of_image_eq {c₁ c₂ : ProperDiskCurve} (himg : c₁.image = c₂.image)
    {s₁ t₁ s₂ t₂ : I} (hs : c₁.toFun s₁ = c₂.toFun s₂) (ht : c₁.toFun t₁ = c₂.toFun t₂) :
    c₁.subsegment s₁ t₁ = c₂.subsegment s₂ t₂ := by
  have haux : ∀ {d₁ d₂ : ProperDiskCurve}, d₁.image = d₂.image → d₁.startPt = d₂.startPt →
      ∀ {a₁ b₁ a₂ b₂ : I}, d₁.toFun a₁ = d₂.toFun a₂ → d₁.toFun b₁ = d₂.toFun b₂ →
        d₁.subsegment a₁ b₁ = d₂.subsegment a₂ b₂ := by
    intro d₁ d₂ hI hS a₁ b₁ a₂ b₂ ha hb
    obtain ⟨φ, hφ_mono, hφ⟩ := reparam_exists_strictMono_of_image_eq_same_start hI hS
    have hφa : φ a₂ = a₁ := d₁.injective_toFun ((hφ a₂).trans ha.symm)
    have hφb : φ b₂ = b₁ := d₁.injective_toFun ((hφ b₂).trans hb.symm)
    ext z
    simp only [subsegment_def, mem_image, mem_uIcc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨φ.symm u, ?_, by rw [← hφ, φ.apply_symm_apply]⟩
      rw [← hφa, ← hφb] at hu
      have hsub : ∀ {p q : I}, φ p ≤ u ∧ u ≤ φ q → p ≤ φ.symm u ∧ φ.symm u ≤ q :=
        fun {p q} hpq ↦
          ⟨hφ_mono.le_iff_le.mp (by simpa [φ.apply_symm_apply] using hpq.1),
           hφ_mono.le_iff_le.mp (by simpa [φ.apply_symm_apply] using hpq.2)⟩
      rcases hu with h12 | h21
      · exact Or.inl (hsub h12)
      · exact Or.inr (hsub h21)
    · rintro ⟨v, hv, rfl⟩
      refine ⟨φ v, ?_, hφ v⟩
      rw [← hφa, ← hφb]
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hφ_mono.monotone h1, hφ_mono.monotone h2⟩
      · exact Or.inr ⟨hφ_mono.monotone h1, hφ_mono.monotone h2⟩
  have hmem : c₂.startPt ∈ c₁.endpoints :=
    (endpoints_eq_of_image_eq himg).symm ▸ c₂.startPt_mem_endpoints
  rcases hmem with hS | hE
  · exact haux himg hS.symm hs ht
  · have hS' : c₁.startPt = c₂.reverse.startPt := by
      have he := endpoints_eq_of_image_eq himg
      have h1 : c₁.startPt ∈ c₂.endpoints := he ▸ c₁.startPt_mem_endpoints
      rcases h1 with h1 | h1
      · exfalso; exact c₁.startPt_ne_endPt (h1.trans hE)
      · simpa using h1
    have hrev := haux (himg.trans c₂.image_reverse.symm) hS' (a₂ := σ s₂) (b₂ := σ t₂)
      (by simpa using hs) (by simpa using ht)
    rw [hrev]
    ext z
    simp only [subsegment_def, mem_image, reverse_apply, mem_uIcc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨σ u, ?_, rfl⟩
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨unitInterval.symm_le_symm.mp (by simpa using h2),
          unitInterval.symm_le_symm.mp (by simpa using h1)⟩
      · exact Or.inl ⟨unitInterval.symm_le_symm.mp (by simpa using h2),
          unitInterval.symm_le_symm.mp (by simpa using h1)⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨σ v, ?_, by simp⟩
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨unitInterval.symm_le_symm.mp (by simpa using h2),
          unitInterval.symm_le_symm.mp (by simpa using h1)⟩
      · exact Or.inl ⟨unitInterval.symm_le_symm.mp (by simpa using h2),
          unitInterval.symm_le_symm.mp (by simpa using h1)⟩

theorem openSubsegment_eq_subsegment_sdiff (c : ProperDiskCurve) (s t : I) :
    c.openSubsegment s t = c.subsegment s t \ {c.toFun s, c.toFun t} := by
  ext z
  simp only [openSubsegment_def, subsegment_def, Set.mem_sdiff, mem_image, Set.uIoo_eq_union,
    mem_union, mem_Ioo, mem_uIcc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, ?_, rfl⟩, ?_⟩
    · rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr ⟨h1.le, h2.le⟩
    · rintro (h1 | h2)
      · have := c.injective_toFun h1; subst this
        rcases hu with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h.false
      · have := c.injective_toFun h2; subst this
        rcases hu with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h.false
  · rintro ⟨⟨u, hu, rfl⟩, hne⟩
    have hne' : c.toFun u ≠ c.toFun s ∧ c.toFun u ≠ c.toFun t := by
      simpa [not_or] using hne
    have hns : u ≠ s := fun h ↦ hne'.1 (congrArg c.toFun h)
    have hnt : u ≠ t := fun h ↦ hne'.2 (congrArg c.toFun h)
    refine ⟨u, ?_, rfl⟩
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨lt_of_le_of_ne h1 hns.symm, lt_of_le_of_ne h2 hnt⟩
    · exact Or.inr ⟨lt_of_le_of_ne h1 hnt.symm, lt_of_le_of_ne h2 hns⟩

theorem openSubsegment_eq_of_image_eq {c₁ c₂ : ProperDiskCurve} (himg : c₁.image = c₂.image)
    {s₁ t₁ s₂ t₂ : I} (hs : c₁.toFun s₁ = c₂.toFun s₂) (ht : c₁.toFun t₁ = c₂.toFun t₂) :
    c₁.openSubsegment s₁ t₁ = c₂.openSubsegment s₂ t₂ := by
  rw [openSubsegment_eq_subsegment_sdiff, openSubsegment_eq_subsegment_sdiff,
    subsegment_eq_of_image_eq himg hs ht, hs, ht]

end ProperDiskCurve

/-! ### Curve Systems Satisfying `(C1)–(C3)` and Canonical Selectors -/

/-- A family $\mathcal{C}$ of properly embedded curves in $\overline{\mathbb{D}^2}$ satisfying
properties `(C1)–(C3)` from Section 2 of `arXiv:2311.05968`, with uniqueness up to trace equality.
-/
structure CurveSystem where
  /-- The underlying set of properly embedded curves. -/
  curves : Set ProperDiskCurve
  /-- `(C1)` existence: two distinct interior points lie on some curve in $\mathcal{C}$. -/
  exists_of_disk : ∀ {x y : ℂ}, x ∈ Disk2D → y ∈ Disk2D → x ≠ y →
    ∃ c ∈ curves, x ∈ c.image ∧ y ∈ c.image
  /-- `(C1)` uniqueness: two curves in $\mathcal{C}$ sharing two distinct interior points have
  the same trace. -/
  unique_of_disk : ∀ {c₁ c₂ : ProperDiskCurve}, c₁ ∈ curves → c₂ ∈ curves →
    ∀ {x y : ℂ}, x ∈ Disk2D → y ∈ Disk2D → x ≠ y →
      x ∈ c₁.image → y ∈ c₁.image → x ∈ c₂.image → y ∈ c₂.image → c₁.image = c₂.image
  /-- `(C2)` existence: two distinct boundary points are the endpoints of some curve in
  $\mathcal{C}$. -/
  exists_of_circle : ∀ {ξ η : CirclePt}, ξ ≠ η → ∃ c ∈ curves, c.endpoints = {ξ, η}
  /-- `(C2)` uniqueness: two curves in $\mathcal{C}$ with the same endpoints have the same
  trace. -/
  unique_of_circle : ∀ {c₁ c₂ : ProperDiskCurve}, c₁ ∈ curves → c₂ ∈ curves →
    ∀ {ξ η : CirclePt}, ξ ≠ η → c₁.endpoints = {ξ, η} → c₂.endpoints = {ξ, η} →
      c₁.image = c₂.image
  /-- `(C3)` existence: an interior point and a boundary point determine a curve in
  $\mathcal{C}$. -/
  exists_of_disk_circle : ∀ {x : ℂ} {ξ : CirclePt}, x ∈ Disk2D →
    ∃ c ∈ curves, x ∈ c.image ∧ ξ ∈ c.endpoints
  /-- `(C3)` uniqueness: two curves in $\mathcal{C}$ sharing an interior point and a boundary
  endpoint have the same trace. -/
  unique_of_disk_circle : ∀ {c₁ c₂ : ProperDiskCurve}, c₁ ∈ curves → c₂ ∈ curves →
    ∀ {x : ℂ} {ξ : CirclePt}, x ∈ Disk2D →
      x ∈ c₁.image → ξ ∈ c₁.endpoints → x ∈ c₂.image → ξ ∈ c₂.endpoints → c₁.image = c₂.image

namespace CurveSystem

/-- A curve `c` represents a geometric line of `𝒞` if its trace equals that of some curve in
`𝒞.curves`. This is invariant under orientation reversal and reparametrization. -/
@[expose] def Represents (𝒞 : CurveSystem) (c : ProperDiskCurve) : Prop :=
  ∃ c₀ ∈ 𝒞.curves, c.image = c₀.image

theorem represents_def (𝒞 : CurveSystem) (c : ProperDiskCurve) :
    𝒞.Represents c ↔ ∃ c₀ ∈ 𝒞.curves, c.image = c₀.image := by
  exact (Iff.rfl : 𝒞.Represents c ↔ ∃ c₀ ∈ 𝒞.curves, c.image = c₀.image)

theorem represents_of_mem {𝒞 : CurveSystem} {c : ProperDiskCurve} (hc : c ∈ 𝒞.curves) :
    𝒞.Represents c := ⟨c, hc, rfl⟩

theorem Represents.reverse {𝒞 : CurveSystem} {c : ProperDiskCurve} (hc : 𝒞.Represents c) :
    𝒞.Represents c.reverse := by
  obtain ⟨c₀, hc₀, himg⟩ := hc
  exact ⟨c₀, hc₀, c.image_reverse.trans himg⟩

theorem Represents.of_image_eq {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (himg : c₂.image = c₁.image) : 𝒞.Represents c₂ := by
  obtain ⟨c₀, hc₀, h₀⟩ := h₁
  exact ⟨c₀, hc₀, himg.trans h₀⟩

theorem unique_of_disk' {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (h₂ : 𝒞.Represents c₂) {x y : ℂ}
    (hx : x ∈ Disk2D) (hy : y ∈ Disk2D) (hxy : x ≠ y)
    (hx₁ : x ∈ c₁.image) (hy₁ : y ∈ c₁.image) (hx₂ : x ∈ c₂.image) (hy₂ : y ∈ c₂.image) :
    c₁.image = c₂.image := by
  obtain ⟨a₁, ha₁, he₁⟩ := h₁
  obtain ⟨a₂, ha₂, he₂⟩ := h₂
  rw [he₁, he₂]
  exact 𝒞.unique_of_disk ha₁ ha₂ hx hy hxy (he₁ ▸ hx₁) (he₁ ▸ hy₁) (he₂ ▸ hx₂) (he₂ ▸ hy₂)

theorem unique_of_circle' {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (h₂ : 𝒞.Represents c₂) {ξ η : CirclePt} (hξη : ξ ≠ η)
    (he₁ : c₁.endpoints = {ξ, η}) (he₂ : c₂.endpoints = {ξ, η}) : c₁.image = c₂.image := by
  obtain ⟨a₁, ha₁, hi₁⟩ := h₁
  obtain ⟨a₂, ha₂, hi₂⟩ := h₂
  rw [hi₁, hi₂]
  exact 𝒞.unique_of_circle ha₁ ha₂ hξη
    ((ProperDiskCurve.endpoints_eq_of_image_eq hi₁).symm.trans he₁)
    ((ProperDiskCurve.endpoints_eq_of_image_eq hi₂).symm.trans he₂)

theorem unique_of_disk_circle' {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (h₂ : 𝒞.Represents c₂) {x : ℂ} {ξ : CirclePt} (hx : x ∈ Disk2D)
    (hx₁ : x ∈ c₁.image) (hξ₁ : ξ ∈ c₁.endpoints) (hx₂ : x ∈ c₂.image) (hξ₂ : ξ ∈ c₂.endpoints) :
    c₁.image = c₂.image := by
  obtain ⟨a₁, ha₁, hi₁⟩ := h₁
  obtain ⟨a₂, ha₂, hi₂⟩ := h₂
  rw [hi₁, hi₂]
  exact 𝒞.unique_of_disk_circle ha₁ ha₂ hx (hi₁ ▸ hx₁)
    ((ProperDiskCurve.endpoints_eq_of_image_eq hi₁) ▸ hξ₁) (hi₂ ▸ hx₂)
    ((ProperDiskCurve.endpoints_eq_of_image_eq hi₂) ▸ hξ₂)

/-- Two curves in `𝒞` with distinct traces intersect in at most one point in
$\overline{\mathbb{D}^2}$. -/
theorem inter_subsingleton_of_image_ne {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (h₂ : 𝒞.Represents c₂) (hne : c₁.image ≠ c₂.image) :
    (c₁.image ∩ c₂.image).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hcase : ∀ z ∈ c₁.image, z ∈ Disk2D ∨ z ∈ Circle2D := fun z hz ↦ by
    obtain ⟨t, rfl⟩ := hz
    by_cases h0 : t = 0
    · right; subst h0; exact c₁.start_mem_circle
    · by_cases h1 : t = 1
      · right; subst h1; exact c₁.end_mem_circle
      · left; exact c₁.interior_mem_disk t h0 h1
  rcases hcase a ha.1 with haD | haC <;> rcases hcase b hb.1 with hbD | hbC
  · exact hne (𝒞.unique_of_disk' h₁ h₂ haD hbD hab ha.1 hb.1 ha.2 hb.2)
  · exact hne (𝒞.unique_of_disk_circle' h₁ h₂ haD ha.1
      (c₁.mem_image_circle_iff.mp (show (⟨b, hbC⟩ : CirclePt).1 ∈ c₁.image from hb.1))
      ha.2 (c₂.mem_image_circle_iff.mp (show (⟨b, hbC⟩ : CirclePt).1 ∈ c₂.image from hb.2)))
  · exact hne (𝒞.unique_of_disk_circle' h₁ h₂ hbD hb.1
      (c₁.mem_image_circle_iff.mp (show (⟨a, haC⟩ : CirclePt).1 ∈ c₁.image from ha.1))
      hb.2 (c₂.mem_image_circle_iff.mp (show (⟨a, haC⟩ : CirclePt).1 ∈ c₂.image from ha.2)))
  · let ξ : CirclePt := ⟨a, haC⟩
    let η : CirclePt := ⟨b, hbC⟩
    have hξη : ξ ≠ η := fun h ↦ hab (congrArg Subtype.val h)
    have heq_end : ∀ c : ProperDiskCurve, ξ ∈ c.endpoints → η ∈ c.endpoints →
        c.endpoints = {ξ, η} := fun c hξ hη ↦ by
      rcases hξ with hξ | hξ <;> rcases hη with hη | hη
      · exact (hξη (hξ.trans hη.symm)).elim
      · rw [ProperDiskCurve.endpoints_def, ← hξ, ← hη]
      · rw [ProperDiskCurve.endpoints_def, ← hξ, ← hη, pair_comm]
      · exact (hξη (hξ.trans hη.symm)).elim
    exact hne (𝒞.unique_of_circle' h₁ h₂ hξη
      (heq_end c₁ (c₁.mem_image_circle_iff.mp ha.1) (c₁.mem_image_circle_iff.mp hb.1))
      (heq_end c₂ (c₂.mem_image_circle_iff.mp ha.2) (c₂.mem_image_circle_iff.mp hb.2)))

theorem inter_diskTrace_subsingleton_of_image_ne {𝒞 : CurveSystem} {c₁ c₂ : ProperDiskCurve}
    (h₁ : 𝒞.Represents c₁) (h₂ : 𝒞.Represents c₂) (hne : c₁.image ≠ c₂.image) :
    (c₁.diskTrace ∩ c₂.diskTrace).Subsingleton :=
  (𝒞.inter_subsingleton_of_image_ne h₁ h₂ hne).anti fun _ hz ↦ ⟨hz.1.1, hz.2.1⟩

/-- The canonical line $(\xi, \eta)$ in `𝒞` oriented from `ξ` to `η`. -/
noncomputable def line (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) : ProperDiskCurve := by
  classical
  let c := Classical.choose (𝒞.exists_of_circle h)
  exact if c.startPt = ξ then c else c.reverse

theorem line_represents (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) :
    𝒞.Represents (𝒞.line h) := by
  classical
  have hc := (Classical.choose_spec (𝒞.exists_of_circle h)).1
  unfold line
  dsimp only
  split_ifs
  · exact represents_of_mem hc
  · exact (represents_of_mem hc).reverse

@[simp]
theorem line_startPt (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) :
    (𝒞.line h).startPt = ξ := by
  classical
  have hend := (Classical.choose_spec (𝒞.exists_of_circle h)).2
  unfold line
  dsimp only
  split_ifs with hs
  · exact hs
  · simp only [ProperDiskCurve.startPt_reverse]
    have hmem : ξ ∈ (Classical.choose (𝒞.exists_of_circle h)).endpoints := by
      rw [hend]; exact Or.inl rfl
    rcases hmem with h1 | h2
    · exact (hs h1.symm).elim
    · exact h2.symm

@[simp]
theorem line_endPt (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) :
    (𝒞.line h).endPt = η := by
  classical
  have hend := (Classical.choose_spec (𝒞.exists_of_circle h)).2
  have hmem : η ∈ (𝒞.line h).endpoints := by
    have heq : (𝒞.line h).endpoints = (Classical.choose (𝒞.exists_of_circle h)).endpoints := by
      unfold line; dsimp only; split_ifs <;> simp
    rw [heq, hend]; exact Or.inr rfl
  rcases hmem with h1 | h2
  · rw [line_startPt] at h1; exact (h h1.symm).elim
  · exact h2.symm

@[simp]
theorem line_endpoints (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) :
    (𝒞.line h).endpoints = {ξ, η} := by
  rw [ProperDiskCurve.endpoints_def, line_startPt, line_endPt]

theorem line_image_symm (𝒞 : CurveSystem) {ξ η : CirclePt} (h : ξ ≠ η) :
    (𝒞.line h).image = (𝒞.line h.symm).image :=
  𝒞.unique_of_circle' (𝒞.line_represents h) (𝒞.line_represents h.symm) h
    (𝒞.line_endpoints h) (by rw [line_endpoints, pair_comm])

/-- Property `(C5)`: distinct lines sharing a boundary endpoint $\theta$ have disjoint interior
traces and intersect only at $\theta$. -/
theorem property_C5 (𝒞 : CurveSystem) {θ θ₁ θ₂ : CirclePt} (h₁ : θ ≠ θ₁) (h₂ : θ ≠ θ₂)
    (h₁₂ : θ₁ ≠ θ₂) :
    (𝒞.line h₁).diskTrace ∩ (𝒞.line h₂).diskTrace = ∅ ∧
      (𝒞.line h₁).image ∩ (𝒞.line h₂).image = {θ.1} := by
  have hne : (𝒞.line h₁).image ≠ (𝒞.line h₂).image := fun himg ↦ by
    have he := ProperDiskCurve.endpoints_eq_of_image_eq himg
    rw [line_endpoints, line_endpoints] at he
    have hmem : θ₁ ∈ ({θ, θ₂} : Set CirclePt) := he ▸ Or.inr rfl
    rcases hmem with h1 | h2
    · exact h₁ h1.symm
    · exact h₁₂ h2
  have hsub := 𝒞.inter_subsingleton_of_image_ne (𝒞.line_represents h₁) (𝒞.line_represents h₂) hne
  have hθ : θ.1 ∈ (𝒞.line h₁).image ∩ (𝒞.line h₂).image :=
    ⟨(𝒞.line h₁).mem_image_circle_iff.mpr (by rw [line_endpoints]; exact Or.inl rfl),
     (𝒞.line h₂).mem_image_circle_iff.mpr (by rw [line_endpoints]; exact Or.inl rfl)⟩
  have himg_inter : (𝒞.line h₁).image ∩ (𝒞.line h₂).image = {θ.1} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hθ, fun z hz ↦ hsub hz hθ⟩
  refine ⟨?_, himg_inter⟩
  ext z
  simp only [ProperDiskCurve.diskTrace_def, mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hz₁, hzD⟩, ⟨hz₂, _⟩⟩
  have hzeq : z = θ.1 := mem_singleton_iff.mp (himg_inter ▸ ⟨hz₁, hz₂⟩)
  subst hzeq
  have h1 : ‖θ.1‖ = 1 := circlePt_norm θ
  have h2 : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp hzD
  linarith

/-- A canonical curve in `𝒞` containing two distinct interior points `x, y ∈ Disk2D`. -/
noncomputable def curveThrough (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) : ProperDiskCurve :=
  Classical.choose (𝒞.exists_of_disk x.2 y.2 (Subtype.coe_ne_coe.mpr h))

theorem curveThrough_mem (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) :
    𝒞.curveThrough h ∈ 𝒞.curves :=
  (Classical.choose_spec (𝒞.exists_of_disk x.2 y.2 (Subtype.coe_ne_coe.mpr h))).1

theorem curveThrough_represents (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) :
    𝒞.Represents (𝒞.curveThrough h) := represents_of_mem (𝒞.curveThrough_mem h)

theorem left_mem_curveThrough (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) :
    x.1 ∈ (𝒞.curveThrough h).image :=
  (Classical.choose_spec (𝒞.exists_of_disk x.2 y.2 (Subtype.coe_ne_coe.mpr h))).2.1

theorem right_mem_curveThrough (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) :
    y.1 ∈ (𝒞.curveThrough h).image :=
  (Classical.choose_spec (𝒞.exists_of_disk x.2 y.2 (Subtype.coe_ne_coe.mpr h))).2.2

theorem curveThrough_image_symm (𝒞 : CurveSystem) {x y : DiskPt} (h : x ≠ y) :
    (𝒞.curveThrough h).image = (𝒞.curveThrough h.symm).image :=
  𝒞.unique_of_disk' (𝒞.curveThrough_represents h) (𝒞.curveThrough_represents h.symm)
    x.2 y.2 (Subtype.coe_ne_coe.mpr h) (𝒞.left_mem_curveThrough h) (𝒞.right_mem_curveThrough h)
    (𝒞.right_mem_curveThrough h.symm) (𝒞.left_mem_curveThrough h.symm)

/-- The canonical curve $c_{x\theta}$ in `𝒞` passing through `x ∈ Disk2D` and oriented with
`startPt = θ`. -/
noncomputable def curveFrom (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) : ProperDiskCurve := by
  classical
  let c := Classical.choose (𝒞.exists_of_disk_circle (ξ := θ) x.2)
  exact if c.startPt = θ then c else c.reverse

theorem curveFrom_represents (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    𝒞.Represents (𝒞.curveFrom x θ) := by
  classical
  have hc := (Classical.choose_spec (𝒞.exists_of_disk_circle (ξ := θ) x.2)).1
  unfold curveFrom
  dsimp only
  split_ifs
  · exact represents_of_mem hc
  · exact (represents_of_mem hc).reverse

@[simp]
theorem curveFrom_startPt (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    (𝒞.curveFrom x θ).startPt = θ := by
  classical
  have hθ := (Classical.choose_spec (𝒞.exists_of_disk_circle (ξ := θ) x.2)).2.2
  unfold curveFrom
  dsimp only
  split_ifs with hs
  · exact hs
  · simp only [ProperDiskCurve.startPt_reverse]
    rcases hθ with h1 | h2
    · exact (hs h1.symm).elim
    · exact h2.symm

theorem mem_curveFrom (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    x.1 ∈ (𝒞.curveFrom x θ).image := by
  classical
  have hx := (Classical.choose_spec (𝒞.exists_of_disk_circle (ξ := θ) x.2)).2.1
  unfold curveFrom
  dsimp only
  split_ifs
  · exact hx
  · simpa using hx

/-- The boundary projection $f(x, \theta) = x_\theta \in \partial \mathbb{D}^2$: the endpoint of
$c_{x\theta}$ opposite $\theta$. -/
@[expose] noncomputable def projPt (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) : CirclePt :=
  (𝒞.curveFrom x θ).endPt

theorem projPt_def (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    𝒞.projPt x θ = (𝒞.curveFrom x θ).endPt := by rfl

theorem projPt_ne_self (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    𝒞.projPt x θ ≠ θ := by
  rw [projPt_def]
  have hne := (𝒞.curveFrom x θ).startPt_ne_endPt.symm
  rwa [𝒞.curveFrom_startPt x θ] at hne

theorem projPt_eq_of_represents {𝒞 : CurveSystem} {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    {x : DiskPt} {θ η : CirclePt} (hx : x.1 ∈ c.image) (he : c.endpoints = {θ, η}) :
    𝒞.projPt x θ = η := by
  have hstart : θ ∈ (𝒞.curveFrom x θ).endpoints := by
    have hm := (𝒞.curveFrom x θ).startPt_mem_endpoints
    rwa [𝒞.curveFrom_startPt x θ] at hm
  have himg : (𝒞.curveFrom x θ).image = c.image :=
    𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x θ) hc x.2 (𝒞.mem_curveFrom x θ)
      hstart hx (by rw [he]; exact Or.inl rfl)
  have hend := ProperDiskCurve.endpoints_eq_of_image_eq himg
  rw [he] at hend
  have hmem : 𝒞.projPt x θ ∈ ({θ, η} : Set CirclePt) := hend ▸ (𝒞.curveFrom x θ).endPt_mem_endpoints
  rcases hmem with h1 | h2
  · exact (𝒞.projPt_ne_self x θ h1).elim
  · exact h2

@[simp]
theorem projPt_involutive (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    𝒞.projPt x (𝒞.projPt x θ) = θ := by
  refine 𝒞.projPt_eq_of_represents (𝒞.curveFrom_represents x θ) (𝒞.mem_curveFrom x θ) ?_
  rw [ProperDiskCurve.endpoints_def, curveFrom_startPt, ← projPt_def, pair_comm]

theorem curveFrom_image_eq_line (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    (𝒞.curveFrom x θ).image = (𝒞.line (𝒞.projPt_ne_self x θ).symm).image :=
  𝒞.unique_of_circle' (𝒞.curveFrom_represents x θ)
    (𝒞.line_represents (𝒞.projPt_ne_self x θ).symm) (𝒞.projPt_ne_self x θ).symm
    (by rw [ProperDiskCurve.endpoints_def, curveFrom_startPt, projPt_def]) (by simp)

/-- The closed segment $[x, y]$ along the unique curve in `𝒞` joining `x` and `y`
(and $\{x\}$ when $x = y$). -/
noncomputable def seg (𝒞 : CurveSystem) (x y : DiskPt) : Set ℂ := by
  classical
  exact if h : x = y then {x.1} else
    (𝒞.curveThrough h).subsegment
      (Classical.choose (𝒞.left_mem_curveThrough h))
      (Classical.choose (𝒞.right_mem_curveThrough h))

/-- The open segment $(x, y)$ strictly between `x` and `y` along `𝒞` (empty when $x = y$). -/
noncomputable def openSeg (𝒞 : CurveSystem) (x y : DiskPt) : Set ℂ := by
  classical
  exact if h : x = y then ∅ else
    (𝒞.curveThrough h).openSubsegment
      (Classical.choose (𝒞.left_mem_curveThrough h))
      (Classical.choose (𝒞.right_mem_curveThrough h))

@[simp]
theorem seg_self (𝒞 : CurveSystem) (x : DiskPt) : 𝒞.seg x x = {x.1} := by
  classical simp [seg]

@[simp]
theorem openSeg_self (𝒞 : CurveSystem) (x : DiskPt) : 𝒞.openSeg x x = ∅ := by
  classical simp [openSeg]

theorem seg_eq_subsegment_of_represents {𝒞 : CurveSystem} {c : ProperDiskCurve}
    (hc : 𝒞.Represents c) {x y : DiskPt} {s t : I} (hs : c.toFun s = x.1) (ht : c.toFun t = y.1) :
    𝒞.seg x y = c.subsegment s t := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have hst : s = t := c.injective_toFun (hs.trans ht.symm)
    subst hst
    simp [seg, ProperDiskCurve.subsegment_def, hs]
  · rw [seg, dite_eq_right_of_eq_false (eq_false hxy)]
    have himg : (𝒞.curveThrough hxy).image = c.image :=
      𝒞.unique_of_disk' (𝒞.curveThrough_represents hxy) hc x.2 y.2
        (Subtype.coe_ne_coe.mpr hxy) (𝒞.left_mem_curveThrough hxy) (𝒞.right_mem_curveThrough hxy)
        ⟨s, hs⟩ ⟨t, ht⟩
    exact ProperDiskCurve.subsegment_eq_of_image_eq himg
      ((Classical.choose_spec (𝒞.left_mem_curveThrough hxy)).trans hs.symm)
      ((Classical.choose_spec (𝒞.right_mem_curveThrough hxy)).trans ht.symm)

theorem openSeg_eq_openSubsegment_of_represents {𝒞 : CurveSystem} {c : ProperDiskCurve}
    (hc : 𝒞.Represents c) {x y : DiskPt} {s t : I} (hs : c.toFun s = x.1) (ht : c.toFun t = y.1) :
    𝒞.openSeg x y = c.openSubsegment s t := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have hst : s = t := c.injective_toFun (hs.trans ht.symm)
    subst hst
    simp [openSeg, ProperDiskCurve.openSubsegment_def]
  · rw [openSeg, dite_eq_right_of_eq_false (eq_false hxy)]
    have himg : (𝒞.curveThrough hxy).image = c.image :=
      𝒞.unique_of_disk' (𝒞.curveThrough_represents hxy) hc x.2 y.2
        (Subtype.coe_ne_coe.mpr hxy) (𝒞.left_mem_curveThrough hxy) (𝒞.right_mem_curveThrough hxy)
        ⟨s, hs⟩ ⟨t, ht⟩
    exact ProperDiskCurve.openSubsegment_eq_of_image_eq himg
      ((Classical.choose_spec (𝒞.left_mem_curveThrough hxy)).trans hs.symm)
      ((Classical.choose_spec (𝒞.right_mem_curveThrough hxy)).trans ht.symm)

theorem seg_symm (𝒞 : CurveSystem) (x y : DiskPt) : 𝒞.seg x y = 𝒞.seg y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht,
      𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) ht hs,
      ProperDiskCurve.subsegment_def, ProperDiskCurve.subsegment_def, uIcc_comm]

theorem openSeg_symm (𝒞 : CurveSystem) (x y : DiskPt) : 𝒞.openSeg x y = 𝒞.openSeg y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.openSeg_eq_openSubsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht,
      𝒞.openSeg_eq_openSubsegment_of_represents (𝒞.curveThrough_represents hxy) ht hs,
      ProperDiskCurve.openSubsegment_def, ProperDiskCurve.openSubsegment_def, uIoo_comm]

theorem left_mem_seg (𝒞 : CurveSystem) (x y : DiskPt) : x.1 ∈ 𝒞.seg x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht]
    exact ⟨s, left_mem_uIcc, hs⟩

theorem right_mem_seg (𝒞 : CurveSystem) (x y : DiskPt) : y.1 ∈ 𝒞.seg x y := by
  rw [seg_symm]; exact 𝒞.left_mem_seg y x

theorem seg_subset_disk (𝒞 : CurveSystem) (x y : DiskPt) : 𝒞.seg x y ⊆ Disk2D := by
  by_cases hxy : x = y
  · subst hxy; simp [x.2]
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht]
    have hs_ioo : s ∈ Ioo (0 : I) 1 :=
      ((𝒞.curveThrough hxy).toFun_mem_disk_iff s).mp (hs ▸ x.2)
    have ht_ioo : t ∈ Ioo (0 : I) 1 :=
      ((𝒞.curveThrough hxy).toFun_mem_disk_iff t).mp (ht ▸ y.2)
    rintro _ ⟨u, hu, rfl⟩
    apply (𝒞.curveThrough hxy).toFun_mem_disk_of_mem_Ioo
    exact ⟨lt_of_lt_of_le (lt_min hs_ioo.1 ht_ioo.1) hu.1,
      lt_of_le_of_lt hu.2 (max_lt hs_ioo.2 ht_ioo.2)⟩

theorem openSeg_subset_seg (𝒞 : CurveSystem) (x y : DiskPt) : 𝒞.openSeg x y ⊆ 𝒞.seg x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.openSeg_eq_openSubsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht,
      𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht,
      ProperDiskCurve.openSubsegment_eq_subsegment_sdiff]
    exact Set.sdiff_subset

theorem isCompact_seg (𝒞 : CurveSystem) (x y : DiskPt) : IsCompact (𝒞.seg x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht]
    exact isCompact_uIcc.image (𝒞.curveThrough hxy).continuous_toFun

theorem isConnected_seg (𝒞 : CurveSystem) (x y : DiskPt) : IsConnected (𝒞.seg x y) := by
  by_cases hxy : x = y
  · subst hxy; simp [isConnected_singleton]
  · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy) hs ht,
      ProperDiskCurve.subsegment_def, uIcc]
    exact (isConnected_Icc (min_le_max : min s t ≤ max s t)).image _
      (𝒞.curveThrough hxy).continuous_toFun.continuousOn

/-- The closed ray $[x, \xi] \subset \overline{\mathbb{D}^2}$ from `x ∈ Disk2D` to
`ξ ∈ CirclePt` along $c_{x\xi}$. -/
@[expose] noncomputable def closedRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) : Set ℂ :=
  (𝒞.curveFrom x ξ).subrayToStart (Classical.choose (𝒞.mem_curveFrom x ξ))

/-- The half-open ray $[x, \xi) \subset \mathbb{D}^2$ from `x` to `ξ` excluding `ξ`. -/
@[expose] noncomputable def halfOpenRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) : Set ℂ :=
  (𝒞.curveFrom x ξ).halfOpenSubrayToStart (Classical.choose (𝒞.mem_curveFrom x ξ))

theorem closedRay_eq_subsegment_of_represents {𝒞 : CurveSystem} {c : ProperDiskCurve}
    (hc : 𝒞.Represents c) {x : DiskPt} {ξ : CirclePt} {s t : I}
    (hs : c.toFun s = ξ.1) (ht : c.toFun t = x.1) :
    𝒞.closedRay x ξ = c.subsegment s t := by
  have hξ : ξ ∈ c.endpoints := c.mem_image_circle_iff.mp ⟨s, hs⟩
  have hstart : ξ ∈ (𝒞.curveFrom x ξ).endpoints := by
    have hm := (𝒞.curveFrom x ξ).startPt_mem_endpoints
    rwa [𝒞.curveFrom_startPt x ξ] at hm
  have himg : (𝒞.curveFrom x ξ).image = c.image :=
    𝒞.unique_of_disk_circle' (𝒞.curveFrom_represents x ξ) hc x.2 (𝒞.mem_curveFrom x ξ)
      hstart ⟨t, ht⟩ hξ
  have hsub : 𝒞.closedRay x ξ =
      (𝒞.curveFrom x ξ).subsegment 0 (Classical.choose (𝒞.mem_curveFrom x ξ)) := by
    change (𝒞.curveFrom x ξ).toFun '' Icc 0 (Classical.choose (𝒞.mem_curveFrom x ξ)) =
      (𝒞.curveFrom x ξ).toFun '' uIcc 0 (Classical.choose (𝒞.mem_curveFrom x ξ))
    rw [uIcc_of_le (show (0 : I) ≤ _ from unitInterval.nonneg _)]
  rw [hsub]
  refine ProperDiskCurve.subsegment_eq_of_image_eq himg ?_ ?_
  · rw [← ProperDiskCurve.coe_startPt, curveFrom_startPt, hs]
  · exact (Classical.choose_spec (𝒞.mem_curveFrom x ξ)).trans ht.symm

theorem halfOpenRay_eq_closedRay_sdiff (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    𝒞.halfOpenRay x ξ = 𝒞.closedRay x ξ \ {ξ.1} := by
  let c := 𝒞.curveFrom x ξ
  let t := Classical.choose (𝒞.mem_curveFrom x ξ)
  change c.halfOpenSubrayToStart t = c.subrayToStart t \ {ξ.1}
  have h0 : c.toFun 0 = ξ.1 := by rw [← ProperDiskCurve.coe_startPt, curveFrom_startPt]
  ext z
  simp only [ProperDiskCurve.halfOpenSubrayToStart_def, ProperDiskCurve.subrayToStart_def,
    Set.mem_sdiff, mem_image, mem_Ioc, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
    exact ⟨⟨u, ⟨hu0.le, hut⟩, rfl⟩, fun h ↦ hu0.ne' (c.injective_toFun (h.trans h0.symm))⟩
  · rintro ⟨⟨u, ⟨hu0, hut⟩, rfl⟩, hne⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu0 (fun h ↦ hne ?_), hut⟩, rfl⟩
    rw [← h, h0]

theorem self_mem_closedRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    x.1 ∈ 𝒞.closedRay x ξ :=
  ⟨Classical.choose (𝒞.mem_curveFrom x ξ), ⟨unitInterval.nonneg _, le_rfl⟩,
    Classical.choose_spec (𝒞.mem_curveFrom x ξ)⟩

theorem endpoint_mem_closedRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    ξ.1 ∈ 𝒞.closedRay x ξ :=
  ⟨0, ⟨le_rfl, unitInterval.nonneg _⟩, by rw [← ProperDiskCurve.coe_startPt, curveFrom_startPt]⟩

theorem self_mem_halfOpenRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    x.1 ∈ 𝒞.halfOpenRay x ξ := by
  rw [halfOpenRay_eq_closedRay_sdiff]
  refine ⟨𝒞.self_mem_closedRay x ξ, fun h ↦ ?_⟩
  have h1 : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
  have h2 : ‖x.1‖ = 1 := by rw [mem_singleton_iff.mp h]; exact circlePt_norm ξ
  linarith

theorem halfOpenRay_subset_closedRay (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    𝒞.halfOpenRay x ξ ⊆ 𝒞.closedRay x ξ := by
  rw [halfOpenRay_eq_closedRay_sdiff]; exact Set.sdiff_subset

theorem halfOpenRay_subset_disk (𝒞 : CurveSystem) (x : DiskPt) (ξ : CirclePt) :
    𝒞.halfOpenRay x ξ ⊆ Disk2D := by
  let c := 𝒞.curveFrom x ξ
  let t := Classical.choose (𝒞.mem_curveFrom x ξ)
  have ht : t ∈ Ioo (0 : I) 1 :=
    (c.toFun_mem_disk_iff t).mp ((Classical.choose_spec (𝒞.mem_curveFrom x ξ)).symm ▸ x.2)
  rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩
  exact c.toFun_mem_disk_of_mem_Ioo ⟨hu0, lt_of_le_of_lt hut ht.2⟩

theorem curveFrom_image_eq_union_closedRays (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    (𝒞.curveFrom x θ).image = 𝒞.closedRay x θ ∪ 𝒞.closedRay x (𝒞.projPt x θ) := by
  let c := 𝒞.curveFrom x θ
  let t := Classical.choose (𝒞.mem_curveFrom x θ)
  have ht : c.toFun t = x.1 := Classical.choose_spec (𝒞.mem_curveFrom x θ)
  have h1 : 𝒞.closedRay x θ = c.toFun '' Icc 0 t := rfl
  have h2 : 𝒞.closedRay x (𝒞.projPt x θ) = c.toFun '' Icc t 1 := by
    rw [𝒞.closedRay_eq_subsegment_of_represents (𝒞.curveFrom_represents x θ) (s := 1) (t := t)
      rfl ht, ProperDiskCurve.subsegment_def, uIcc_comm]
    change c.toFun '' uIcc t 1 = c.toFun '' Icc t 1
    rw [uIcc_of_le (show t ≤ (1 : I) from unitInterval.le_one t)]
  rw [h1, h2, ← image_union]
  have hunion : Icc (0 : I) t ∪ Icc t 1 = univ := by
    ext u
    simp only [mem_union, mem_Icc, mem_univ, iff_true]
    rcases le_total u t with h | h
    · exact Or.inl ⟨unitInterval.nonneg u, h⟩
    · exact Or.inr ⟨h, unitInterval.le_one u⟩
  rw [hunion, image_univ]; rfl

theorem closedRay_inter_opposite (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    𝒞.closedRay x θ ∩ 𝒞.closedRay x (𝒞.projPt x θ) = {x.1} := by
  let c := 𝒞.curveFrom x θ
  let t := Classical.choose (𝒞.mem_curveFrom x θ)
  have ht : c.toFun t = x.1 := Classical.choose_spec (𝒞.mem_curveFrom x θ)
  have h1 : 𝒞.closedRay x θ = c.toFun '' Icc 0 t := rfl
  have h2 : 𝒞.closedRay x (𝒞.projPt x θ) = c.toFun '' Icc t 1 := by
    rw [𝒞.closedRay_eq_subsegment_of_represents (𝒞.curveFrom_represents x θ) (s := 1) (t := t)
      rfl ht, ProperDiskCurve.subsegment_def, uIcc_comm]
    change c.toFun '' uIcc t 1 = c.toFun '' Icc t 1
    rw [uIcc_of_le (show t ≤ (1 : I) from unitInterval.le_one t)]
  rw [h1, h2, ← image_inter c.injective_toFun]
  have hinter : Icc (0 : I) t ∩ Icc t 1 = {t} := by
    ext u; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2, fun h ↦ by
      subst h
      exact ⟨⟨show (0 : I) ≤ t from unitInterval.nonneg t, le_rfl⟩,
        ⟨le_rfl, show t ≤ (1 : I) from unitInterval.le_one t⟩⟩⟩
  rw [hinter, image_singleton, ht]

/-- A subset $X \subseteq \mathbb{D}^2$ is convex with respect to `𝒞` if for any $x, y \in X$,
the segment $[x, y]$ is contained in $X$. -/
@[expose] def IsConvex (𝒞 : CurveSystem) (X : Set ℂ) : Prop :=
  X ⊆ Disk2D ∧ ∀ x y : DiskPt, x.1 ∈ X → y.1 ∈ X → 𝒞.seg x y ⊆ X

theorem isConvex_def (𝒞 : CurveSystem) (X : Set ℂ) :
    𝒞.IsConvex X ↔ X ⊆ Disk2D ∧ ∀ x y : DiskPt, x.1 ∈ X → y.1 ∈ X → 𝒞.seg x y ⊆ X := Iff.rfl

end CurveSystem

end Papers.arxiv_2311_05968
