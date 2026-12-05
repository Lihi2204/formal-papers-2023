module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import Papers.arxiv_2312_01982.ReebSpace

import Mathlib.Topology.UniformSpace.Compact

/-!
# Metric Fields, Field Gromov–Hausdorff Distances, and Filtration Decorations

This module formalizes bundled $M$-metric fields, $(r, s)$-correspondences and the field
Gromov–Hausdorff pseudometric $d_{\mathrm{GH}}$, filtration decorations $D_f$ valued in
$\mathbb{R}$-metric fields, and $(r, s, t)$-correspondences with the multiscale distance
$\hat{d}_{\mathrm{GH}}$ from Curry, Mio, Needham, Okutan, and Russold, *Stability and
Approximations for Decorated Reeb Spaces* (`arXiv:2312.01982`), in Lean with standard axioms.

## Main declarations

- `MetricField`, `MetricField.ofMap`: bundled $M$-metric fields $(X, f) \in \mathcal{MF}_M$.
- `IsFieldCorrespondence`, `MetricField.IsCorrespondence`, `fieldEGHDist`, `fieldGHDist`,
  `MetricField.eghDist`, `MetricField.ghDist`, `fieldGHDist_eq_ghDist_of_subsingleton`:
  $(r, s)$-correspondences, extended and real field Gromov–Hausdorff distances, pseudometric laws,
  finiteness criteria, and reduction to `GromovHausdorff.ghDist` over a singleton codomain.
- `filtrationDecoration`, `IsTripleCorrespondence`, `hatEGHDist`, `hatGHDist`:
  filtration decoration $D_f : R_f \to \mathcal{MF}_{\mathbb{R}}$, $(r, s, t)$-correspondences,
  and the distance $\hat{d}_{\mathrm{GH}}$.

## Source correspondence

In `socg_submission.tex` (`arXiv:2312.01982`):
- Section 2.4, Definition 7 (, lines 322–328, 379–380):
  `filtrationDecoration`, `filtrationDecoration_reebQuotientMap`,
  `filtrationDecoration_reebQuotientMap_map_eq_top`.
- Section 3.1, Definitions 10, 11 & 12 (, lines 354–390):
  `MetricField`, `IsFieldCorrespondence`, `fieldEGHDist`, `fieldGHDist`,
  `fieldGHDist_eq_ghDist_of_subsingleton`, `IsTripleCorrespondence`, `hatEGHDist`, `hatGHDist`
  (clarifying the typographical notation on line 387 so each $(a, b) \in S$ admits an
  $(s, t)$-correspondence between $D_A(a)$ and $D_B(b)$, matching line 443).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology
open scoped NNReal ENNReal

universe u u₁ u₂ u₃ u₄ u₅ u₆ v

namespace Papers.arxiv_2312_01982

/-! ### 1. Bundled $M$-Metric Fields -/

/-- A bundled $M$-metric field $(X, f) \in \mathcal{MF}_M$, consisting of a metric space $X$ and a
map $f : X \to M$. -/
structure MetricField.{u', v'} (M : Type v') : Type (max (u' + 1) v') where
  /-- The underlying metric space carrier $X$. -/
  carrier : Type u'
  /-- The metric space structure on `carrier`. -/
  [instMetricSpace : MetricSpace carrier]
  /-- The field map $f : X \to M$. -/
  map : carrier → M

attribute [local instance] MetricField.instMetricSpace

/-- Construct a bundled `MetricField M` from a map $f : X \to M$ on a metric space $X$. -/
def MetricField.ofMap {X : Type u} [MetricSpace X] {M : Type v} (f : X → M) :
    MetricField.{u, v} M := ⟨X, f⟩

@[simp, grind =] theorem MetricField.ofMap_carrier {X : Type u} [MetricSpace X] {M : Type v}
    (f : X → M) : (MetricField.ofMap f).carrier = X := rfl
@[simp, grind =] theorem MetricField.ofMap_map {X : Type u} [MetricSpace X] {M : Type v}
    (f : X → M) : (MetricField.ofMap f).map = f := rfl

/-! ### 2. $(r, s)$-Correspondences and Field Gromov–Hausdorff Distance -/

section FieldCorrespondence

/-- The diagonal relation on $X$ is a metric correspondence. -/
theorem isMetricCorrespondence_diagonal (X : Type u₁) :
    GromovHausdorff.IsMetricCorrespondence {p : X × X | p.1 = p.2} :=
  GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun x ↦ ⟨x, rfl⟩, fun x ↦ ⟨x, rfl⟩⟩

private theorem isMetricCorrespondence_comp {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (h₁ : GromovHausdorff.IsMetricCorrespondence R₁)
    (h₂ : GromovHausdorff.IsMetricCorrespondence R₂) :
    GromovHausdorff.IsMetricCorrespondence
      {p : X × Z | ∃ y : Y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} := by
  rcases GromovHausdorff.isMetricCorrespondence_iff.mp h₁ with ⟨h₁L, h₁R⟩
  rcases GromovHausdorff.isMetricCorrespondence_iff.mp h₂ with ⟨h₂L, h₂R⟩
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, hxy⟩ := h₁L x; obtain ⟨z, hyz⟩ := h₂L y; exact ⟨z, y, hxy, hyz⟩
  · obtain ⟨y, hyz⟩ := h₂R z; obtain ⟨x, hxy⟩ := h₁R y; exact ⟨x, y, hxy, hyz⟩

private theorem eghInf_witness {P : ℝ → Prop} (hmono : ∀ {r₁ r₂}, r₁ ≤ r₂ → P r₁ → P r₂)
    (hfin : (⨅ (r : ℝ) (_ : P r), ENNReal.ofReal r) ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    P ((⨅ (r : ℝ) (_ : P r), ENNReal.ofReal r).toReal + δ) := by
  set E := ⨅ (r : ℝ) (_ : P r), ENNReal.ofReal r
  have hpos : 0 < E.toReal + δ := by positivity
  have hlt : E < ENNReal.ofReal (E.toReal + δ) :=
    lt_of_eq_of_lt (ENNReal.ofReal_toReal hfin).symm
      ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right _ hδ))
  rw [iInf_lt_iff] at hlt; obtain ⟨r, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hrP, hr⟩ := hlt
  refine hmono ?_ hrP
  by_contra! hgt; exact not_le_of_gt hr (ENNReal.ofReal_le_ofReal hgt.le)

private theorem eghInf_triangle {P₁ P₂ P₃ : ℝ → Prop}
    (hmono₁ : ∀ {r₁ r₂}, r₁ ≤ r₂ → P₁ r₁ → P₁ r₂)
    (hmono₂ : ∀ {r₁ r₂}, r₁ ≤ r₂ → P₂ r₁ → P₂ r₂)
    (hadd : ∀ {r₁ r₂}, P₁ r₁ → P₂ r₂ → P₃ (r₁ + r₂)) :
    (⨅ (r : ℝ) (_ : P₃ r), ENNReal.ofReal r) ≤
      (⨅ (r : ℝ) (_ : P₁ r), ENNReal.ofReal r) + (⨅ (r : ℝ) (_ : P₂ r), ENNReal.ofReal r) := by
  set E₁ := ⨅ (r : ℝ) (_ : P₁ r), ENNReal.ofReal r
  set E₂ := ⨅ (r : ℝ) (_ : P₂ r), ENNReal.ofReal r
  by_cases h₁ : E₁ = ⊤
  · simp [h₁]
  by_cases h₂ : E₂ = ⊤
  · simp [h₂]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hδ_top : δ = ⊤
  · simp [hδ_top]
  have hη : 0 < δ.toReal / 2 := half_pos (ENNReal.toReal_pos hδ.ne' hδ_top)
  have hP₃ := hadd (eghInf_witness hmono₁ h₁ hη) (eghInf_witness hmono₂ h₂ hη)
  have hsum : (E₁.toReal + δ.toReal / 2) + (E₂.toReal + δ.toReal / 2) =
      E₁.toReal + E₂.toReal + δ.toReal := by ring
  rw [hsum] at hP₃
  calc
    (⨅ (r : ℝ) (_ : P₃ r), ENNReal.ofReal r) ≤ ENNReal.ofReal (E₁.toReal + E₂.toReal + δ.toReal) :=
      iInf₂_le _ hP₃
    _ = ENNReal.ofReal E₁.toReal + ENNReal.ofReal E₂.toReal + ENNReal.ofReal δ.toReal := by
      rw [ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    _ = E₁ + E₂ + δ := by
      rw [ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂, ENNReal.ofReal_toReal hδ_top]

private theorem univ_abs_dist_sub_le {X : Type u₁} {Y : Type u₂}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : Bornology.IsBounded (univ : Set X)) (hY : Bornology.IsBounded (univ : Set Y))
    (p q : X × Y) :
    |dist p.1 q.1 - dist p.2 q.2| ≤
      2 * (Metric.diam (univ : Set X) + Metric.diam (univ : Set Y)) := by
  have hx := Metric.dist_le_diam_of_mem hX (mem_univ p.1) (mem_univ q.1)
  have hy := Metric.dist_le_diam_of_mem hY (mem_univ p.2) (mem_univ q.2)
  have hdx := Metric.diam_nonneg (s := (univ : Set X))
  have hdy := Metric.diam_nonneg (s := (univ : Set Y))
  exact abs_le.mpr ⟨by linarith [dist_nonneg (x := p.1) (y := q.1)],
    by linarith [dist_nonneg (x := p.2) (y := q.2)]⟩

section PseudoEMetricCodomain

variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃} {M : Type v}
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoEMetricSpace M]

/-- A relation $R \subseteq X \times Y$ is an $(r, s)$-correspondence between maps $f : X \to M$ and
$g : Y \to M$ when $r, s \ge 0$, $R$ is a metric correspondence, pairwise distances are distorted
by at most $2r$ on $R$, and $\mathrm{edist}(f(x), g(y)) \le s$ for all $(x, y) \in R$. -/
def IsFieldCorrespondence (r s : ℝ) (f : X → M) (g : Y → M) (R : Set (X × Y)) : Prop :=
  0 ≤ r ∧ 0 ≤ s ∧ GromovHausdorff.IsMetricCorrespondence R ∧
    (∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
    (∀ p ∈ R, edist (f p.1) (g p.2) ≤ ENNReal.ofReal s)

theorem isFieldCorrespondence_def (r s : ℝ) (f : X → M) (g : Y → M) (R : Set (X × Y)) :
    IsFieldCorrespondence r s f g R =
      (0 ≤ r ∧ 0 ≤ s ∧ GromovHausdorff.IsMetricCorrespondence R ∧
        (∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
        (∀ p ∈ R, edist (f p.1) (g p.2) ≤ ENNReal.ofReal s)) := rfl

@[grind =] theorem isFieldCorrespondence_iff {r s : ℝ} {f : X → M} {g : Y → M} {R : Set (X × Y)} :
    IsFieldCorrespondence r s f g R ↔
      0 ≤ r ∧ 0 ≤ s ∧ GromovHausdorff.IsMetricCorrespondence R ∧
        (∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
        (∀ p ∈ R, edist (f p.1) (g p.2) ≤ ENNReal.ofReal s) := Iff.rfl

/-- Monotonicity of `IsFieldCorrespondence` in both distortion parameters. -/
theorem IsFieldCorrespondence.mono {r₁ r₂ s₁ s₂ : ℝ} {f : X → M} {g : Y → M} {R : Set (X × Y)}
    (h : IsFieldCorrespondence r₁ s₁ f g R) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    IsFieldCorrespondence r₂ s₂ f g R :=
  ⟨h.1.trans hr, h.2.1.trans hs, h.2.2.1,
    fun p hp q hq ↦ (h.2.2.2.1 p hp q hq).trans (by linarith),
    fun p hp ↦ (h.2.2.2.2 p hp).trans (ENNReal.ofReal_le_ofReal hs)⟩

/-- The diagonal relation $\{(x, x) \mid x \in X\}$ is a $(0, 0)$-correspondence from $f$ to $f$. -/
theorem isFieldCorrespondence_diagonal (f : X → M) :
    IsFieldCorrespondence 0 0 f f {p : X × X | p.1 = p.2} := by
  refine ⟨le_rfl, le_rfl, isMetricCorrespondence_diagonal X, ?_, ?_⟩
  · intro p hp q hq; change p.1 = p.2 at hp; change q.1 = q.2 at hq; simp [hp, hq]
  · intro p hp; change p.1 = p.2 at hp; simp [hp]

/-- Swapping coordinates sends an $(r, s)$-correspondence between $f$ and $g$ to one between $g$
and $f$. -/
theorem IsFieldCorrespondence.swap {r s : ℝ} {f : X → M} {g : Y → M} {R : Set (X × Y)}
    (h : IsFieldCorrespondence r s f g R) :
    IsFieldCorrespondence r s g f (Prod.swap ⁻¹' R) := by
  refine ⟨h.1, h.2.1, h.2.2.1.swap, ?_, ?_⟩
  · intro p hp q hq; rw [abs_sub_comm]; exact h.2.2.2.1 p.swap hp q.swap hq
  · intro p hp; rw [edist_comm]; exact h.2.2.2.2 p.swap hp

/-- Relational composition of $(r_1, s_1)$- and $(r_2, s_2)$-correspondences yields an
$(r_1 + r_2, s_1 + s_2)$-correspondence. -/
theorem IsFieldCorrespondence.comp {r₁ s₁ r₂ s₂ : ℝ} {f : X → M} {g : Y → M} {h : Z → M}
    {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (h₁ : IsFieldCorrespondence r₁ s₁ f g R₁) (h₂ : IsFieldCorrespondence r₂ s₂ g h R₂) :
    IsFieldCorrespondence (r₁ + r₂) (s₁ + s₂) f h
      {p : X × Z | ∃ y : Y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} := by
  refine ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2.1 h₂.2.1,
    isMetricCorrespondence_comp h₁.2.2.1 h₂.2.2.1, ?_, ?_⟩
  · rintro p ⟨y₁, hp₁, hp₂⟩ q ⟨y₂, hq₁, hq₂⟩
    have hd₁ := h₁.2.2.2.1 (p.1, y₁) hp₁ (q.1, y₂) hq₁
    have hd₂ := h₂.2.2.2.1 (y₁, p.2) hp₂ (y₂, q.2) hq₂
    have hsplit : dist p.1 q.1 - dist p.2 q.2 =
        (dist p.1 q.1 - dist y₁ y₂) + (dist y₁ y₂ - dist p.2 q.2) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  · rintro p ⟨y, hp₁, hp₂⟩
    calc
      edist (f p.1) (h p.2) ≤ edist (f p.1) (g y) + edist (g y) (h p.2) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal s₁ + ENNReal.ofReal s₂ :=
        add_le_add (h₁.2.2.2.2 (p.1, y) hp₁) (h₂.2.2.2.2 (y, p.2) hp₂)
      _ = ENNReal.ofReal (s₁ + s₂) := (ENNReal.ofReal_add h₁.2.1 h₂.2.1).symm

/-- Extended Gromov–Hausdorff distance in $[0, \infty]$ between maps $f : X \to M$ and
$g : Y \to M$, infimizing $\mathrm{ofReal}(r)$ over all $(r, r)$-correspondences. -/
noncomputable def fieldEGHDist (f : X → M) (g : Y → M) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : ∃ R, IsFieldCorrespondence r r f g R), ENNReal.ofReal r

theorem fieldEGHDist_def (f : X → M) (g : Y → M) :
    fieldEGHDist f g =
      ⨅ (r : ℝ) (_ : ∃ R, IsFieldCorrespondence r r f g R), ENNReal.ofReal r := rfl

/-- Real-valued Gromov–Hausdorff distance $d_{\mathrm{GH}}((X, f), (Y, g))$, defined as
`(fieldEGHDist f g).toReal`. -/
noncomputable def fieldGHDist (f : X → M) (g : Y → M) : ℝ := (fieldEGHDist f g).toReal

theorem fieldGHDist_def (f : X → M) (g : Y → M) : fieldGHDist f g = (fieldEGHDist f g).toReal :=
  rfl

/-- Any $(r, r)$-correspondence bounds `fieldEGHDist f g` above by `ENNReal.ofReal r`. -/
theorem fieldEGHDist_le_of_isFieldCorrespondence {r : ℝ} {f : X → M} {g : Y → M}
    {R : Set (X × Y)} (h : IsFieldCorrespondence r r f g R) :
    fieldEGHDist f g ≤ ENNReal.ofReal r := iInf₂_le r ⟨R, h⟩

/-- Existence of any $(r, s)$-correspondence implies `fieldEGHDist f g ≠ ⊤`. -/
theorem fieldEGHDist_ne_top_of_isFieldCorrespondence {r s : ℝ} {f : X → M} {g : Y → M}
    {R : Set (X × Y)} (h : IsFieldCorrespondence r s f g R) : fieldEGHDist f g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fieldEGHDist_le_of_isFieldCorrespondence (h.mono (le_max_left r s) (le_max_right r s)))

/-- Unconditional real upper bound: any $(r, r)$-correspondence implies `fieldGHDist f g ≤ r`. -/
theorem fieldGHDist_le_of_isFieldCorrespondence {r : ℝ} {f : X → M} {g : Y → M}
    {R : Set (X × Y)} (h : IsFieldCorrespondence r r f g R) : fieldGHDist f g ≤ r := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (fieldEGHDist_le_of_isFieldCorrespondence h)
  rwa [ENNReal.toReal_ofReal h.1] at hle

/-- Any $(r, s)$-correspondence bounds `fieldGHDist f g` above by `max r s`. -/
theorem fieldGHDist_le_max_of_isFieldCorrespondence {r s : ℝ} {f : X → M} {g : Y → M}
    {R : Set (X × Y)} (h : IsFieldCorrespondence r s f g R) : fieldGHDist f g ≤ max r s :=
  fieldGHDist_le_of_isFieldCorrespondence (h.mono (le_max_left r s) (le_max_right r s))

theorem fieldGHDist_nonneg (f : X → M) (g : Y → M) : 0 ≤ fieldGHDist f g := ENNReal.toReal_nonneg
@[simp, grind =] theorem fieldEGHDist_self (f : X → M) : fieldEGHDist f f = 0 :=
  le_antisymm
    ((fieldEGHDist_le_of_isFieldCorrespondence (isFieldCorrespondence_diagonal f)).trans_eq
      ENNReal.ofReal_zero) zero_le
@[simp, grind =] theorem fieldGHDist_self (f : X → M) : fieldGHDist f f = 0 := by simp [fieldGHDist]
theorem fieldEGHDist_comm (f : X → M) (g : Y → M) : fieldEGHDist f g = fieldEGHDist g f :=
  le_antisymm (le_iInf₂ fun _ ⟨_, hR⟩ ↦ fieldEGHDist_le_of_isFieldCorrespondence hR.swap)
    (le_iInf₂ fun _ ⟨_, hR⟩ ↦ fieldEGHDist_le_of_isFieldCorrespondence hR.swap)
theorem fieldGHDist_comm (f : X → M) (g : Y → M) : fieldGHDist f g = fieldGHDist g f := by
  rw [fieldGHDist, fieldGHDist, fieldEGHDist_comm]

/-- When `fieldEGHDist f g ≠ ⊤` and `0 < δ`, there exists an $(r, r)$-correspondence with
`r = fieldGHDist f g + δ`. -/
theorem exists_isFieldCorrespondence_of_pos {f : X → M} {g : Y → M}
    (hfin : fieldEGHDist f g ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : Set (X × Y),
      IsFieldCorrespondence (fieldGHDist f g + δ) (fieldGHDist f g + δ) f g R :=
  eghInf_witness (fun hle ⟨R, hR⟩ ↦ ⟨R, hR.mono hle hle⟩) hfin hδ

/-- Triangle inequality for `fieldEGHDist`. -/
theorem fieldEGHDist_triangle (f : X → M) (g : Y → M) (h : Z → M) :
    fieldEGHDist f h ≤ fieldEGHDist f g + fieldEGHDist g h :=
  eghInf_triangle (fun hle ⟨R, hR⟩ ↦ ⟨R, hR.mono hle hle⟩)
    (fun hle ⟨R, hR⟩ ↦ ⟨R, hR.mono hle hle⟩)
    (fun ⟨_, hR₁⟩ ⟨_, hR₂⟩ ↦ ⟨_, hR₁.comp hR₂⟩)

/-- Real triangle inequality for `fieldGHDist` when intermediate extended distances are finite. -/
theorem fieldGHDist_triangle {f : X → M} {g : Y → M} {h : Z → M}
    (hfg : fieldEGHDist f g ≠ ⊤) (hgh : fieldEGHDist g h ≠ ⊤) :
    fieldGHDist f h ≤ fieldGHDist f g + fieldGHDist g h := by
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg, hgh⟩)
    (fieldEGHDist_triangle f g h)
  rwa [ENNReal.toReal_add hfg hgh, ← fieldGHDist_def, ← fieldGHDist_def, ← fieldGHDist_def] at htri

end PseudoEMetricCodomain

/-- Bundled $(r, s)$-correspondence predicate between $M$-metric fields $F$ and $G$. -/
def MetricField.IsCorrespondence {M : Type v} [PseudoEMetricSpace M] (r s : ℝ)
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M)
    (R : Set (F.carrier × G.carrier)) : Prop :=
  IsFieldCorrespondence r s F.map G.map R

theorem MetricField.isCorrespondence_def {M : Type v} [PseudoEMetricSpace M] (r s : ℝ)
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M)
    (R : Set (F.carrier × G.carrier)) :
    MetricField.IsCorrespondence r s F G R = IsFieldCorrespondence r s F.map G.map R := rfl
@[grind =] theorem MetricField.isCorrespondence_iff {M : Type v} [PseudoEMetricSpace M] {r s : ℝ}
    {F : MetricField.{u₁, v} M} {G : MetricField.{u₂, v} M}
    {R : Set (F.carrier × G.carrier)} :
    MetricField.IsCorrespondence r s F G R ↔ IsFieldCorrespondence r s F.map G.map R := Iff.rfl
@[simp, grind =] theorem MetricField.isCorrespondence_ofMap {X : Type u₁} {Y : Type u₂} {M : Type v}
    [MetricSpace X] [MetricSpace Y] [PseudoEMetricSpace M]
    (r s : ℝ) (f : X → M) (g : Y → M) (R : Set (X × Y)) :
    MetricField.IsCorrespondence r s (MetricField.ofMap f) (MetricField.ofMap g) R ↔
      IsFieldCorrespondence r s f g R := Iff.rfl

/-- Extended Gromov–Hausdorff distance on bundled `MetricField` objects. -/
noncomputable def MetricField.eghDist {M : Type v} [PseudoEMetricSpace M]
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M) : ℝ≥0∞ := fieldEGHDist F.map G.map

theorem MetricField.eghDist_def {M : Type v} [PseudoEMetricSpace M]
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M) :
    MetricField.eghDist F G = fieldEGHDist F.map G.map := rfl
@[simp, grind =] theorem MetricField.eghDist_ofMap {X : Type u₁} {Y : Type u₂} {M : Type v}
    [MetricSpace X] [MetricSpace Y] [PseudoEMetricSpace M] (f : X → M) (g : Y → M) :
    MetricField.eghDist (MetricField.ofMap f) (MetricField.ofMap g) = fieldEGHDist f g := rfl

/-- Real Gromov–Hausdorff distance on bundled `MetricField` objects. -/
noncomputable def MetricField.ghDist {M : Type v} [PseudoEMetricSpace M]
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M) : ℝ := fieldGHDist F.map G.map

theorem MetricField.ghDist_def {M : Type v} [PseudoEMetricSpace M]
    (F : MetricField.{u₁, v} M) (G : MetricField.{u₂, v} M) :
    MetricField.ghDist F G = fieldGHDist F.map G.map := rfl
@[simp, grind =] theorem MetricField.ghDist_ofMap {X : Type u₁} {Y : Type u₂} {M : Type v}
    [MetricSpace X] [MetricSpace Y] [PseudoEMetricSpace M] (f : X → M) (g : Y → M) :
    MetricField.ghDist (MetricField.ofMap f) (MetricField.ofMap g) = fieldGHDist f g := rfl

section PseudoMetricCodomain

variable {X : Type u₁} {Y : Type u₂} {M : Type v}
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace M]

/-- When $M$ is a pseudometric space, `IsFieldCorrespondence` rewrites
$\mathrm{edist}(f(x), g(y)) \le \mathrm{ofReal}(s)$ to $d_M(f(x), g(y)) \le s$. -/
@[simp] theorem isFieldCorrespondence_iff_dist {r s : ℝ} {f : X → M} {g : Y → M}
    {R : Set (X × Y)} :
    IsFieldCorrespondence r s f g R ↔
      0 ≤ r ∧ 0 ≤ s ∧ GromovHausdorff.IsMetricCorrespondence R ∧
        (∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
        (∀ p ∈ R, dist (f p.1) (g p.2) ≤ s) := by
  rw [isFieldCorrespondence_iff]
  refine ⟨fun ⟨hr, hs, hR, hd, he⟩ ↦ ⟨hr, hs, hR, hd, fun p hp ↦ ?_⟩,
    fun ⟨hr, hs, hR, hd, hval⟩ ↦ ⟨hr, hs, hR, hd, fun p hp ↦ ?_⟩⟩
  · have h := he p hp; rw [edist_dist] at h; exact (ENNReal.ofReal_le_ofReal_iff hs).mp h
  · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hval p hp)

/-- On a pseudometric codomain, any $(r, s)$-correspondence gives $d_M(f(p_1), g(p_2)) \le s$. -/
theorem IsFieldCorrespondence.dist_map_le {r s : ℝ} {f : X → M} {g : Y → M} {R : Set (X × Y)}
    (h : IsFieldCorrespondence r s f g R) {p : X × Y} (hp : p ∈ R) : dist (f p.1) (g p.2) ≤ s :=
  (isFieldCorrespondence_iff_dist.mp h).2.2.2.2 p hp

/-- On nonempty bounded pseudometric spaces with bounded images in $M$, `fieldEGHDist f g ≠ ⊤`. -/
theorem fieldEGHDist_ne_top_of_isBounded [Nonempty X] [Nonempty Y] {f : X → M} {g : Y → M}
    (hX : Bornology.IsBounded (univ : Set X)) (hY : Bornology.IsBounded (univ : Set Y))
    (hf : Bornology.IsBounded (range f)) (hg : Bornology.IsBounded (range g)) :
    fieldEGHDist f g ≠ ⊤ := by
  have hfg : Bornology.IsBounded (range f ∪ range g) := hf.union hg
  refine fieldEGHDist_ne_top_of_isFieldCorrespondence (r := Metric.diam (univ : Set X) +
    Metric.diam (univ : Set Y)) (s := Metric.diam (range f ∪ range g)) (R := univ) ?_
  rw [isFieldCorrespondence_iff_dist]
  exact ⟨add_nonneg Metric.diam_nonneg Metric.diam_nonneg, Metric.diam_nonneg,
    GromovHausdorff.isMetricCorrespondence_univ,
    fun p _ q _ ↦ univ_abs_dist_sub_le hX hY p q,
    fun p _ ↦ Metric.dist_le_diam_of_mem hfg (Or.inl (mem_range_self p.1))
      (Or.inr (mem_range_self p.2))⟩

/-- On nonempty compact pseudometric spaces with continuous maps into $M$,
`fieldEGHDist f g ≠ ⊤`. -/
theorem fieldEGHDist_ne_top [CompactSpace X] [Nonempty X] [CompactSpace Y] [Nonempty Y]
    {f : X → M} {g : Y → M} (hf : Continuous f) (hg : Continuous g) : fieldEGHDist f g ≠ ⊤ :=
  fieldEGHDist_ne_top_of_isBounded isCompact_univ.isBounded isCompact_univ.isBounded
    (isCompact_range hf).isBounded (isCompact_range hg).isBounded

/-- On nonempty finite pseudometric spaces with arbitrary maps into $M$, `fieldEGHDist f g ≠ ⊤`. -/
theorem fieldEGHDist_ne_top_of_finite [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (f : X → M) (g : Y → M) : fieldEGHDist f g ≠ ⊤ :=
  fieldEGHDist_ne_top_of_isBounded finite_univ.isBounded finite_univ.isBounded
    (finite_range f).isBounded (finite_range g).isBounded

end PseudoMetricCodomain

/-- Over a subsingleton extended pseudometric codomain $M$, `fieldEGHDist f g ≠ ⊤` on nonempty
compact pseudometric spaces. -/
theorem fieldEGHDist_ne_top_of_subsingleton {X : Type u₁} {Y : Type u₂} {M : Type v}
    [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [PseudoEMetricSpace M] [Subsingleton M] (f : X → M) (g : Y → M) : fieldEGHDist f g ≠ ⊤ :=
  fieldEGHDist_ne_top_of_isFieldCorrespondence
    (r := Metric.diam (univ : Set X) + Metric.diam (univ : Set Y)) (s := 0) (R := univ)
    ⟨add_nonneg Metric.diam_nonneg Metric.diam_nonneg, le_rfl,
      GromovHausdorff.isMetricCorrespondence_univ,
      fun p _ q _ ↦ univ_abs_dist_sub_le isCompact_univ.isBounded isCompact_univ.isBounded p q,
      fun p _ ↦ by rw [Subsingleton.elim (f p.1) (g p.2), edist_self, ENNReal.ofReal_zero]⟩

/-- Any positive margin above `2 * GromovHausdorff.ghDist X Y` is witnessed by a metric
correspondence with strictly smaller distortion. -/
theorem exists_correspondenceDistortion_lt {X : Type u₁} {Y : Type u₂}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {η : ℝ} (hη : 0 < η) :
    ∃ R : Set (X × Y), GromovHausdorff.IsMetricCorrespondence R ∧
      GromovHausdorff.correspondenceDistortion R < 2 * (GromovHausdorff.ghDist X Y + η) := by
  set S := GromovHausdorff.correspondenceDistortion ''
    {R : Set (X × Y) | GromovHausdorff.IsMetricCorrespondence R}
  have hS_ne : S.Nonempty := ⟨_, univ, GromovHausdorff.isMetricCorrespondence_univ, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨R, _, rfl⟩; exact GromovHausdorff.correspondenceDistortion_nonneg R⟩
  have hgh_eq := GromovHausdorff.ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)
  obtain ⟨_, ⟨R, hR, rfl⟩, hdis_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
    (show sInf S < 2 * (GromovHausdorff.ghDist X Y + η) by linarith)
  exact ⟨R, hR, hdis_lt⟩

/-- When the codomain $M$ is a subsingleton, the field Gromov–Hausdorff distance between nonempty
compact metric spaces $(X, f)$ and $(Y, g)$ coincides with `GromovHausdorff.ghDist X Y`. -/
theorem fieldGHDist_eq_ghDist_of_subsingleton {X : Type u₁} {Y : Type u₂} {M : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [PseudoEMetricSpace M] [Subsingleton M] (f : X → M) (g : Y → M) :
    fieldGHDist f g = GromovHausdorff.ghDist X Y := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · obtain ⟨R, hR, hdis_lt⟩ := exists_correspondenceDistortion_lt (X := X) (Y := Y) hδ
    have hdis_nn := GromovHausdorff.correspondenceDistortion_nonneg R
    have hr_nn : 0 ≤ GromovHausdorff.ghDist X Y + δ := by linarith
    have hfinR := GromovHausdorff.correspondenceEDistortion_ne_top R
    refine fieldGHDist_le_of_isFieldCorrespondence ⟨hr_nn, hr_nn, hR, fun p hp q hq ↦ ?_, ?_⟩
    · exact (GromovHausdorff.abs_dist_sub_le_correspondenceDistortion hfinR hp hq).trans hdis_lt.le
    · intro p _; rw [Subsingleton.elim (f p.1) (g p.2), edist_self]; exact zero_le
  · obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos
      (fieldEGHDist_ne_top_of_subsingleton f g) hδ
    exact GromovHausdorff.ghDist_le_of_isMetricCorrespondence hR.2.2.1 hR.2.2.2.1

end FieldCorrespondence

/-! ### 3. Filtration Decoration, $(r, s, t)$-Correspondences, and $\hat{d}_{\mathrm{GH}}$ -/

section FiltrationDecorationAndTripleGH

private theorem reebRadius_eq_zero_of_reebRel {X : Type u} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    {f : C(X, M)} {x y : X} (hxy : reebRel f x y) : reebRadius f x y = 0 := by
  have hexists_path : ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y, pathReebCost f γ ≤ ε := fun ε hε ↦ by
    let V : Set X := f ⁻¹' Metric.ball (f x) ε
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage f.continuous
    have hsub : f ⁻¹' {f x} ⊆ V := fun z hz ↦ by change f z = f x at hz; simpa [V, hz] using hε
    have hxV : x ∈ V := hsub rfl
    have hyV : y ∈ connectedComponentIn V x := connectedComponentIn_mono x hsub hxy
    rw [connectedComponentIn_eq_image hxV] at hyV
    obtain ⟨⟨y', _⟩, hcomp, rfl⟩ := hyV
    have : LocallyPathConnectedSpace V := hV_open.locallyPathConnectedSpace
    rw [← pathComponent_eq_connectedComponent] at hcomp
    obtain ⟨γV⟩ := hcomp
    refine ⟨γV.map continuous_subtype_val, (pathReebCost_le_iff f _).mpr fun t ↦ ?_⟩
    rw [dist_comm]; exact ((γV t).2).le
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨γ, hγ⟩ := hexists_path ε hε; simpa using (reebRadius_le_pathReebCost f γ).trans hγ
  · obtain ⟨γ₀, _⟩ := hexists_path 1 zero_lt_one
    have : Nonempty (Path x y) := ⟨γ₀⟩
    rw [reebRadius_def]
    exact le_csInf (range_nonempty _) (by rintro _ ⟨γ, rfl⟩; exact pathReebCost_nonneg f γ)

/-- Congruence of `reebRadius` across Reeb equivalence classes on connected locally
path-connected domains without compactness. -/
theorem reebRadius_congr_of_pseudoMetric {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) {x x' y y' : X}
    (hx : reebQuotientMap f x = reebQuotientMap f x')
    (hy : reebQuotientMap f y = reebQuotientMap f y') :
    reebRadius f x y = reebRadius f x' y' := by
  have hxx' := reebRadius_eq_zero_of_reebRel ((reebQuotientMap_eq_iff f).mp hx)
  have hx'x := reebRadius_eq_zero_of_reebRel (reebRel_symm ((reebQuotientMap_eq_iff f).mp hx))
  have hyy' := reebRadius_eq_zero_of_reebRel ((reebQuotientMap_eq_iff f).mp hy)
  have hy'y := reebRadius_eq_zero_of_reebRel (reebRel_symm ((reebQuotientMap_eq_iff f).mp hy))
  refine le_antisymm ?_ ?_
  · have h1 := reebRadius_triangle f x x' y; have h2 := reebRadius_triangle f x' y' y; linarith
  · have h1 := reebRadius_triangle f x' x y'; have h2 := reebRadius_triangle f x y y'; linarith

/-- The metric filtration decoration $D_f : R_f \to \mathcal{MF}_{\mathbb{R}}$ sending $[x] \in R_f$
to the bundled $\mathbb{R}$-metric field $(X, \rho_f(x, \cdot))$. -/
noncomputable def filtrationDecoration {X : Type u} [MetricSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M] (f : C(X, M)) :
    ReebSpace f → MetricField.{u, 0} ℝ :=
  Quotient.lift (fun x : X ↦ MetricField.ofMap (reebRadius f x))
    fun _ _ h ↦ by congr 1; ext y; exact reebRadius_congr_of_pseudoMetric f (Quotient.sound h) rfl

@[simp, grind =] theorem filtrationDecoration_reebQuotientMap {X : Type u} [MetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (x : X) :
    filtrationDecoration f (reebQuotientMap f x) = MetricField.ofMap (reebRadius f x) := rfl
@[simp, grind =] theorem filtrationDecoration_carrier {X : Type u} [MetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (q : ReebSpace f) : (filtrationDecoration f q).carrier = X := by
  induction q using ReebSpace.ind with | h _ => rfl

/-- Carrier compatibility between `filtrationDecoration` and `filtrationDecorationTop`. -/
theorem filtrationDecoration_carrier_eq_top {X : Type u} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    (f : C(X, M)) (q : ReebSpace f) :
    (filtrationDecoration f q).carrier = (filtrationDecorationTop f q).carrier := by
  rw [filtrationDecoration_carrier, filtrationDecorationTop_carrier]

/-- Map compatibility between `filtrationDecoration` and `filtrationDecorationTop` on `[x]`. -/
theorem filtrationDecoration_reebQuotientMap_map_eq_top {X : Type u} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    (f : C(X, M)) (x : X) :
    (filtrationDecoration f (reebQuotientMap f x)).map =
      ⇑(filtrationDecorationTop f (reebQuotientMap f x)).map := rfl

section TripleCorrespondenceAPI

variable {A : Type u₁} {B : Type u₂} {C : Type u₅} {M : Type v}
  [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace C] [PseudoEMetricSpace M]

/-- A relation $S \subseteq A \times B$ is an $(r, s, t)$-correspondence between $D_A$ and $D_B$
when $r, s, t \ge 0$, $S$ is a metric correspondence with distortion at most $2r$, and every
$(a, b) \in S$ admits an $(s, t)$-correspondence between $D_A(a)$ and $D_B(b)$. -/
def IsTripleCorrespondence (r s t : ℝ) (D_A : A → MetricField.{u₃, v} M)
    (D_B : B → MetricField.{u₄, v} M) (S : Set (A × B)) : Prop :=
  0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ GromovHausdorff.IsMetricCorrespondence S ∧
    (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
    (∀ p ∈ S, ∃ R, IsFieldCorrespondence s t (D_A p.1).map (D_B p.2).map R)

theorem isTripleCorrespondence_def (r s t : ℝ) (D_A : A → MetricField.{u₃, v} M)
    (D_B : B → MetricField.{u₄, v} M) (S : Set (A × B)) :
    IsTripleCorrespondence r s t D_A D_B S =
      (0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ GromovHausdorff.IsMetricCorrespondence S ∧
        (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
        (∀ p ∈ S, ∃ R, IsFieldCorrespondence s t (D_A p.1).map (D_B p.2).map R)) := rfl
@[grind =] theorem isTripleCorrespondence_iff {r s t : ℝ} {D_A : A → MetricField.{u₃, v} M}
    {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)} :
    IsTripleCorrespondence r s t D_A D_B S ↔
      0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ GromovHausdorff.IsMetricCorrespondence S ∧
        (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) ∧
        (∀ p ∈ S, ∃ R, IsFieldCorrespondence s t (D_A p.1).map (D_B p.2).map R) := Iff.rfl

/-- Monotonicity of `IsTripleCorrespondence` in all three distortion parameters. -/
theorem IsTripleCorrespondence.mono {r₁ r₂ s₁ s₂ t₁ t₂ : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r₁ s₁ t₁ D_A D_B S)
    (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    IsTripleCorrespondence r₂ s₂ t₂ D_A D_B S := by
  refine ⟨h.1.trans hr, h.2.1.trans hs, h.2.2.1.trans ht, h.2.2.2.1,
    fun p hp q hq ↦ (h.2.2.2.2.1 p hp q hq).trans (by linarith), fun p hp ↦ ?_⟩
  obtain ⟨R, hR⟩ := h.2.2.2.2.2 p hp; exact ⟨R, hR.mono hs ht⟩

/-- The diagonal relation on $A$ is a $(0, 0, 0)$-correspondence from $D_A$ to itself. -/
theorem isTripleCorrespondence_diagonal (D_A : A → MetricField.{u₃, v} M) :
    IsTripleCorrespondence 0 0 0 D_A D_A {p : A × A | p.1 = p.2} := by
  refine ⟨le_rfl, le_rfl, le_rfl, isMetricCorrespondence_diagonal A, ?_, ?_⟩
  · intro p hp q hq; change p.1 = p.2 at hp; change q.1 = q.2 at hq; simp [hp, hq]
  · rintro ⟨a, a'⟩ (rfl : a = a')
    exact ⟨{q | q.1 = q.2}, isFieldCorrespondence_diagonal (D_A a).map⟩

/-- Swapping coordinates sends an $(r, s, t)$-correspondence between $D_A$ and $D_B$ to one between
$D_B$ and $D_A$. -/
theorem IsTripleCorrespondence.swap {r s t : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r s t D_A D_B S) :
    IsTripleCorrespondence r s t D_B D_A (Prod.swap ⁻¹' S) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.swap, ?_, ?_⟩
  · intro p hp q hq; rw [abs_sub_comm]; exact h.2.2.2.2.1 p.swap hp q.swap hq
  · intro p hp; obtain ⟨R, hR⟩ := h.2.2.2.2.2 p.swap hp; exact ⟨Prod.swap ⁻¹' R, hR.swap⟩

/-- Relational composition of $(r_1, s_1, t_1)$- and $(r_2, s_2, t_2)$-correspondences yields an
$(r_1 + r_2, s_1 + s_2, t_1 + t_2)$-correspondence. -/
theorem IsTripleCorrespondence.comp {r₁ s₁ t₁ r₂ s₂ t₂ : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M}
    {D_C : C → MetricField.{u₆, v} M} {S₁ : Set (A × B)} {S₂ : Set (B × C)}
    (h₁ : IsTripleCorrespondence r₁ s₁ t₁ D_A D_B S₁)
    (h₂ : IsTripleCorrespondence r₂ s₂ t₂ D_B D_C S₂) :
    IsTripleCorrespondence (r₁ + r₂) (s₁ + s₂) (t₁ + t₂) D_A D_C
      {p : A × C | ∃ b : B, (p.1, b) ∈ S₁ ∧ (b, p.2) ∈ S₂} := by
  refine ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2.1 h₂.2.1, add_nonneg h₁.2.2.1 h₂.2.2.1,
    isMetricCorrespondence_comp h₁.2.2.2.1 h₂.2.2.2.1, ?_, ?_⟩
  · rintro p ⟨b₁, hp₁, hp₂⟩ q ⟨b₂, hq₁, hq₂⟩
    have hd₁ := h₁.2.2.2.2.1 (p.1, b₁) hp₁ (q.1, b₂) hq₁
    have hd₂ := h₂.2.2.2.2.1 (b₁, p.2) hp₂ (b₂, q.2) hq₂
    have hsplit : dist p.1 q.1 - dist p.2 q.2 =
        (dist p.1 q.1 - dist b₁ b₂) + (dist b₁ b₂ - dist p.2 q.2) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  · rintro p ⟨b, hp₁, hp₂⟩
    obtain ⟨R₁, hR₁⟩ := h₁.2.2.2.2.2 (p.1, b) hp₁
    obtain ⟨R₂, hR₂⟩ := h₂.2.2.2.2.2 (b, p.2) hp₂
    exact ⟨_, hR₁.comp hR₂⟩

/-- Extended multiscale Gromov–Hausdorff distance $\hat{d}_{\mathrm{GH}}$ in $[0, \infty]$ between
$D_A$ and $D_B$, infimizing over $(r, r, r)$-correspondences. -/
noncomputable def hatEGHDist (D_A : A → MetricField.{u₃, v} M)
    (D_B : B → MetricField.{u₄, v} M) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : ∃ S, IsTripleCorrespondence r r r D_A D_B S), ENNReal.ofReal r

theorem hatEGHDist_def (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M) :
    hatEGHDist D_A D_B =
      ⨅ (r : ℝ) (_ : ∃ S, IsTripleCorrespondence r r r D_A D_B S), ENNReal.ofReal r := rfl

/-- Real multiscale Gromov–Hausdorff distance $\hat{d}_{\mathrm{GH}}((A, D_A), (B, D_B))$, defined
as `(hatEGHDist D_A D_B).toReal`. -/
noncomputable def hatGHDist (D_A : A → MetricField.{u₃, v} M)
    (D_B : B → MetricField.{u₄, v} M) : ℝ := (hatEGHDist D_A D_B).toReal

theorem hatGHDist_def (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M) :
    hatGHDist D_A D_B = (hatEGHDist D_A D_B).toReal := rfl

/-- Any $(r, r, r)$-correspondence bounds `hatEGHDist D_A D_B` above by `ENNReal.ofReal r`. -/
theorem hatEGHDist_le_of_isTripleCorrespondence {r : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r r r D_A D_B S) :
    hatEGHDist D_A D_B ≤ ENNReal.ofReal r := iInf₂_le r ⟨S, h⟩

/-- Existence of any $(r, s, t)$-correspondence implies `hatEGHDist D_A D_B ≠ ⊤`. -/
theorem hatEGHDist_ne_top_of_isTripleCorrespondence {r s t : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r s t D_A D_B S) : hatEGHDist D_A D_B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hatEGHDist_le_of_isTripleCorrespondence (h.mono
      ((le_max_left r s).trans (le_max_left _ t))
      ((le_max_right r s).trans (le_max_left _ t)) (le_max_right _ t)))

/-- Unconditional real upper bound: any $(r, r, r)$-correspondence gives `hatGHDist D_A D_B ≤ r`. -/
theorem hatGHDist_le_of_isTripleCorrespondence {r : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r r r D_A D_B S) : hatGHDist D_A D_B ≤ r := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hatEGHDist_le_of_isTripleCorrespondence h)
  rwa [ENNReal.toReal_ofReal h.1] at hle

/-- Any $(r, s, t)$-correspondence bounds `hatGHDist D_A D_B` above by `max (max r s) t`. -/
theorem hatGHDist_le_max_of_isTripleCorrespondence {r s t : ℝ}
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M} {S : Set (A × B)}
    (h : IsTripleCorrespondence r s t D_A D_B S) : hatGHDist D_A D_B ≤ max (max r s) t :=
  hatGHDist_le_of_isTripleCorrespondence (h.mono
    ((le_max_left r s).trans (le_max_left _ t))
    ((le_max_right r s).trans (le_max_left _ t)) (le_max_right _ t))

theorem hatGHDist_nonneg (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M) :
    0 ≤ hatGHDist D_A D_B := ENNReal.toReal_nonneg
@[simp, grind =] theorem hatEGHDist_self (D_A : A → MetricField.{u₃, v} M) :
    hatEGHDist D_A D_A = 0 :=
  le_antisymm ((hatEGHDist_le_of_isTripleCorrespondence
    (isTripleCorrespondence_diagonal D_A)).trans_eq ENNReal.ofReal_zero) zero_le
@[simp, grind =] theorem hatGHDist_self (D_A : A → MetricField.{u₃, v} M) :
    hatGHDist D_A D_A = 0 := by simp [hatGHDist]
theorem hatEGHDist_comm (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M) :
    hatEGHDist D_A D_B = hatEGHDist D_B D_A :=
  le_antisymm (le_iInf₂ fun _ ⟨_, hS⟩ ↦ hatEGHDist_le_of_isTripleCorrespondence hS.swap)
    (le_iInf₂ fun _ ⟨_, hS⟩ ↦ hatEGHDist_le_of_isTripleCorrespondence hS.swap)
theorem hatGHDist_comm (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M) :
    hatGHDist D_A D_B = hatGHDist D_B D_A := by rw [hatGHDist, hatGHDist, hatEGHDist_comm]

/-- When `hatEGHDist D_A D_B ≠ ⊤` and `0 < δ`, there exists an $(r, r, r)$-correspondence with
`r = hatGHDist D_A D_B + δ`. -/
theorem exists_isTripleCorrespondence_of_pos
    {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M}
    (hfin : hatEGHDist D_A D_B ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (A × B), IsTripleCorrespondence
      (hatGHDist D_A D_B + δ) (hatGHDist D_A D_B + δ) (hatGHDist D_A D_B + δ) D_A D_B S :=
  eghInf_witness (fun hle ⟨S, hS⟩ ↦ ⟨S, hS.mono hle hle hle⟩) hfin hδ

/-- Triangle inequality for `hatEGHDist`. -/
theorem hatEGHDist_triangle (D_A : A → MetricField.{u₃, v} M) (D_B : B → MetricField.{u₄, v} M)
    (D_C : C → MetricField.{u₆, v} M) :
    hatEGHDist D_A D_C ≤ hatEGHDist D_A D_B + hatEGHDist D_B D_C :=
  eghInf_triangle (fun hle ⟨S, hS⟩ ↦ ⟨S, hS.mono hle hle hle⟩)
    (fun hle ⟨S, hS⟩ ↦ ⟨S, hS.mono hle hle hle⟩)
    (fun ⟨_, hS₁⟩ ⟨_, hS₂⟩ ↦ ⟨_, hS₁.comp hS₂⟩)

/-- Real triangle inequality for `hatGHDist` when intermediate extended distances are finite. -/
theorem hatGHDist_triangle {D_A : A → MetricField.{u₃, v} M} {D_B : B → MetricField.{u₄, v} M}
    {D_C : C → MetricField.{u₆, v} M}
    (hAB : hatEGHDist D_A D_B ≠ ⊤) (hBC : hatEGHDist D_B D_C ≠ ⊤) :
    hatGHDist D_A D_C ≤ hatGHDist D_A D_B + hatGHDist D_B D_C := by
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAB, hBC⟩)
    (hatEGHDist_triangle D_A D_B D_C)
  rwa [ENNReal.toReal_add hAB hBC, ← hatGHDist_def, ← hatGHDist_def, ← hatGHDist_def] at htri

end TripleCorrespondenceAPI

end FiltrationDecorationAndTripleGH

end Papers.arxiv_2312_01982
