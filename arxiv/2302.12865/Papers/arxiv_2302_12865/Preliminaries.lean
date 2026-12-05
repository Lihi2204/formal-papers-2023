module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikhrov A. Anton, "Density of generic
   metric spaces in the Gromov--Hausdorff class", arXiv:2302.12865,
   https://arxiv.org/abs/2302.12865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Topology.MetricSpace.Generic

/-!
# Preliminaries on Hausdorff Distance, Gromov–Hausdorff Realizations, and Metrically Convex Maps

This module formalizes Section 2 and Subsection 2.3 of Vikhrov A. Anton's preprint
*Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865`).

## Main declarations

- `Papers.arxiv_2302_12865.hausdorffEDist_eq_iInf_thickening_nonneg`,
  `Papers.arxiv_2302_12865.hausdorffDist_eq_sInf_thickening`: open-neighborhood
  characterizations of the extended and real Hausdorff distances via `Metric.thickening`.
- `Papers.arxiv_2302_12865.functionalCorrespondence`,
  `Papers.arxiv_2302_12865.isCorrespondence_functionalCorrespondence_iff`,
  `Papers.arxiv_2302_12865.edistortion_functionalCorrespondence`,
  `Papers.arxiv_2302_12865.distortion_functionalCorrespondence`,
  `Papers.arxiv_2302_12865.distortion_eq_mapEDistortion_of_functional`: functional
  correspondences and their distortion formulas.
- `Papers.arxiv_2302_12865.two_mul_ghDist_eq_sInf_distortion`: correspondence formula
  $2\,\mathrm{d}_{\mathrm{GH}}(A, B) = \inf_{R \in \mathcal{R}(A, B)} \mathrm{dis}(R)$.
- `Papers.arxiv_2302_12865.ghIsometrySetoid`, `Papers.arxiv_2302_12865.GHClass`,
  `Papers.arxiv_2302_12865.ghClassEDist`,
  `Papers.arxiv_2302_12865.instPseudoEMetricSpaceGHClass`,
  `Papers.arxiv_2302_12865.ghZeroClassEDist`,
  `Papers.arxiv_2302_12865.instEMetricSpaceGHZeroClass`: generalized pseudometric structure on
  the Gromov–Hausdorff class $\mathcal{GH}$ up to isometry and metric structure modulo zero
  Gromov–Hausdorff distance.
- `Papers.arxiv_2302_12865.Simplex`,
  `Papers.arxiv_2302_12865.two_mul_correspondenceEGHDist_simplex_one_eq_ediam`,
  `Papers.arxiv_2302_12865.two_mul_ghDist_simplex_one_eq_diam`: the $n$-point simplex
  $\triangle_n$ and the identity $2\,\mathrm{d}_{\mathrm{GH}}(\triangle_1, X) = \mathrm{diam}(X)$.
- `Papers.arxiv_2302_12865.uniformNormOn`, `Papers.arxiv_2302_12865.eUniformNormOn`,
  `Papers.arxiv_2302_12865.two_mul_correspondenceEGHDist_metricallyConvexSpace_le`,
  `Papers.arxiv_2302_12865.two_mul_ghDist_metricallyConvexSpace_le`: uniform norms on subsets
  of $\mathbb{R}_{\ge 0}$ and the Gromov–Hausdorff bound between $X$ and $f(X)$.

## Source correspondence

- Section 2 (`comm_metr_space_dense_eng.tex`, lines 126–194):
  - Hausdorff distance via $\varepsilon$-neighborhoods:
    `hausdorffEDist_eq_iInf_thickening_nonneg`, `hausdorffDist_eq_sInf_thickening`.
  - Realizations, correspondences, and distortion: `Metric.GHRealization`,
    `Metric.realizationEGHDist`, `Metric.IsCorrespondence`, `Metric.edistortion`,
    `Metric.distortion`, `functionalCorrespondence`,
    `isCorrespondence_functionalCorrespondence_iff`, `edistortion_functionalCorrespondence`,
    `distortion_functionalCorrespondence`, `distortion_eq_mapEDistortion_of_functional`.
  - Proposition `\label{theorem:main_formula}`:
    `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`, `two_mul_ghDist_eq_sInf_distortion`.
  - Gromov–Hausdorff class $\mathcal{GH}$: `ghIsometrySetoid`, `GHClass`, `ghClassEDist`,
    `instPseudoEMetricSpaceGHClass`, `Metric.GHZeroClass`, `ghZeroClassEDist`,
    `instEMetricSpaceGHZeroClass`.
  - Simplex $\triangle_n$ and Proposition `\label{lemma:dist_to_smplx}`: `Simplex`,
    `two_mul_correspondenceEGHDist_simplex_one_eq_ediam`,
    `two_mul_ghDist_simplex_one_eq_diam`, `not_isGeneric_simplex_two`.
  - Rigidity invariants and generic spaces: `Metric.sepRadius`, `Metric.triangleDefect`,
    `Metric.autDistortion`, `Metric.IsGeneric`.
- Subsection 2.3 (`comm_metr_space_dense_eng.tex`, lines 257–302):
  - Metrically convex functions and calculus: `Metric.IsMetricallyConvex`,
    `Metric.IsMetricallyConvex.monotone`, `Metric.IsMetricallyConvex.comp`,
    `Metric.IsMetricallyConvex.eq_zero_iff`, `Metric.MetricallyConvexSpace`.
  - Proposition `\label{sent: is_metric_open}` (repaired with non-constancy):
    `Metric.isMetricallyConvex_iff_add_le_of_monotone`.
  - Lemma `\label{lemma: dist_to_image}`:
    `two_mul_correspondenceEGHDist_metricallyConvexSpace_le`,
    `two_mul_ghDist_metricallyConvexSpace_le`.

## Formalization Notes

- Proposition `\label{sent: is_metric_open}` (`comm_metr_space_dense_eng.tex`, lines 282–288) omits
  the non-constancy requirement from the definition of metrically convex functions (lines 258–260):
  the constant zero function $f \equiv 0$ is non-decreasing, satisfies $f(0) = 0$, and satisfies
  $f(b + c) \le f(b) + f(c)$ for all $b, c > 0$, yet is not metrically convex. Here
  `Metric.isMetricallyConvex_iff_add_le_of_monotone` includes
  `¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c`.
- Theorem `\label{lemma:base}` (`comm_metr_space_dense_eng.tex`, lines 347–349) assumes only
  non-negativity $\delta, c \ge 0$, which fails at $\delta = 0, c = 0$ (e.g. on $[0, 1]$ and
  $\triangle_2$) and at $\delta = 0, c > 0$ (e.g. on $\triangle_2$ with $c = 1/8$).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ENNReal NNReal

universe u v w

namespace Papers.arxiv_2302_12865

section HausdorffNeighborhood

/-- For nonempty subsets `A` and `B` of a pseudometric space `Z`, the extended Hausdorff distance
equals the infimum over `r ≥ 0` such that `A ⊆ Metric.thickening r B` and
`B ⊆ Metric.thickening r A`. -/
theorem hausdorffEDist_eq_iInf_thickening_nonneg {Z : Type*} [PseudoMetricSpace Z]
    {A B : Set Z} (hA : A.Nonempty) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 ≤ r)
        (_ : A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A),
        ENNReal.ofReal r := by
  rw [Metric.hausdorffEDist_eq_iInf_thickening]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun r hr0 ↦ le_iInf fun hAB ↦ ?_
    rcases lt_or_eq_of_le hr0 with hr_pos | rfl
    · exact iInf₂_le_of_le r hr_pos (iInf_le _ hAB)
    · obtain ⟨a, ha⟩ := hA
      rcases Metric.mem_thickening_iff.mp (hAB.1 ha) with ⟨z, _, hlt⟩
      exact absurd hlt (not_lt_of_ge dist_nonneg)
  · exact le_iInf₂ fun r hr_pos ↦ le_iInf fun hAB ↦ iInf₂_le_of_le r hr_pos.le (iInf_le _ hAB)

/-- For nonempty subsets `A` and `B` of a pseudometric space `Z` at finite Hausdorff distance,
`Metric.hausdorffDist A B` equals the infimum of all `r ≥ 0` with `A ⊆ Metric.thickening r B` and
`B ⊆ Metric.thickening r A`. -/
theorem hausdorffDist_eq_sInf_thickening {Z : Type*} [PseudoMetricSpace Z]
    {A B : Set Z} (hA : A.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 ≤ r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A} := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A}
  have hbdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  have hS_ne : S.Nonempty := by
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal (Metric.hausdorffDist A B + 1) := by
      have hhd : ENNReal.ofReal (Metric.hausdorffDist A B) = Metric.hausdorffEDist A B :=
        ENNReal.ofReal_toReal hfin
      rw [← hhd]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg zero_lt_one)).mpr
        (lt_add_one _)
    rw [hausdorffEDist_eq_iInf_thickening_nonneg hA, iInf_lt_iff] at hlt
    obtain ⟨r, hr⟩ := hlt
    rw [iInf_lt_iff] at hr
    obtain ⟨hr0, hr⟩ := hr
    rw [iInf_lt_iff] at hr
    obtain ⟨hAB, _⟩ := hr
    exact ⟨r, hr0, hAB⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r hr ↦ ?_
    have hle : Metric.hausdorffEDist A B ≤ ENNReal.ofReal r := by
      rw [hausdorffEDist_eq_iInf_thickening_nonneg hA]
      exact iInf₂_le_of_le r hr.1 (iInf_le _ hr.2)
    exact ENNReal.toReal_le_of_le_ofReal hr.1 hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal (Metric.hausdorffDist A B + ε) := by
      have hhd : ENNReal.ofReal (Metric.hausdorffDist A B) = Metric.hausdorffEDist A B :=
        ENNReal.ofReal_toReal hfin
      rw [← hhd]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg hε)).mpr (lt_add_of_pos_right _ hε)
    rw [hausdorffEDist_eq_iInf_thickening_nonneg hA, iInf_lt_iff] at hlt
    obtain ⟨r, hr⟩ := hlt
    rw [iInf_lt_iff] at hr
    obtain ⟨hr0, hr⟩ := hr
    rw [iInf_lt_iff] at hr
    obtain ⟨hAB, hrlt⟩ := hr
    have hrle : r ≤ Metric.hausdorffDist A B + ε :=
      (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg hε)).mp hrlt |>.le
    exact (csInf_le hbdd ⟨hr0, hAB⟩).trans hrle

end HausdorffNeighborhood

section CorrespondencesAndGHClass

/-- Functional correspondence `{(x, f x) | x ∈ X} ⊆ X × Y` induced by a map `f : X → Y`. -/
def functionalCorrespondence {X Y : Type*} (f : X → Y) : Set (X × Y) :=
  {p | p.2 = f p.1}

/-- Equational unfolding of `functionalCorrespondence`. -/
theorem functionalCorrespondence_def {X Y : Type*} (f : X → Y) :
    functionalCorrespondence f = {p | p.2 = f p.1} := rfl

/-- Membership characterization for `functionalCorrespondence`. -/
@[simp, grind =]
theorem mem_functionalCorrespondence_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ functionalCorrespondence f ↔ p.2 = f p.1 := Iff.rfl

/-- A functional relation `functionalCorrespondence f` is a correspondence if and only if `f` is
surjective. -/
theorem isCorrespondence_functionalCorrespondence_iff {X Y : Type*} (f : X → Y) :
    Metric.IsCorrespondence (functionalCorrespondence f) ↔ Function.Surjective f := by
  simp only [Metric.isCorrespondence_iff, mem_functionalCorrespondence_iff]
  exact ⟨fun ⟨_, h2⟩ y ↦ let ⟨x, hx⟩ := h2 y; ⟨x, hx.symm⟩,
    fun hsurj ↦ ⟨fun x ↦ ⟨f x, rfl⟩, fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, hx.symm⟩⟩⟩

/-- Every surjective map `f : X → Y` induces a metric correspondence via its graph. -/
theorem isCorrespondence_functionalCorrespondence_of_surjective {X Y : Type*}
    {f : X → Y} (hf : Function.Surjective f) :
    Metric.IsCorrespondence (functionalCorrespondence f) :=
  (isCorrespondence_functionalCorrespondence_iff f).mpr hf

/-- The extended distortion of a functional correspondence equals `Metric.mapEDistortion f`. -/
@[simp]
theorem edistortion_functionalCorrespondence {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    Metric.edistortion (functionalCorrespondence f) = Metric.mapEDistortion f := by
  refine le_antisymm ?_ ?_
  · rw [Metric.edistortion_le_iff]
    rintro ⟨x, x'⟩ (hx : x' = f x) ⟨y, y'⟩ (hy : y' = f y)
    subst hx hy
    exact Metric.edist_dist_le_mapEDistortion f x y
  · rw [Metric.mapEDistortion_le_iff]
    intro x y
    exact Metric.edist_dist_le_edistortion (R := functionalCorrespondence f)
      (p := (x, f x)) (q := (y, f y)) rfl rfl

/-- The real distortion of a functional correspondence equals `(Metric.mapEDistortion f).toReal`. -/
theorem distortion_functionalCorrespondence {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    Metric.distortion (functionalCorrespondence f) = (Metric.mapEDistortion f).toReal := by
  rw [Metric.distortion_def, edistortion_functionalCorrespondence]

/-- Any relation `R` characterized by `(x, y) ∈ R ↔ y = f x` has real distortion
`(Metric.mapEDistortion f).toReal`. -/
theorem distortion_eq_mapEDistortion_of_functional {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} {f : X → Y}
    (hR : ∀ x y, (x, y) ∈ R ↔ y = f x) :
    Metric.distortion R = (Metric.mapEDistortion f).toReal := by
  have hEq : R = functionalCorrespondence f := by
    ext ⟨x, y⟩
    exact hR x y
  rw [hEq, distortion_functionalCorrespondence]

/-- Real-valued correspondence formula for metric spaces at finite Gromov–Hausdorff distance:
$2\,\mathrm{d}_{\mathrm{GH}}(A, B) = \inf_{R \in \mathcal{R}(A, B)} \mathrm{dis}(R)$. -/
theorem two_mul_ghDist_eq_sInf_distortion {A : Type u} {B : Type v}
    [MetricSpace A] [MetricSpace B] (hfin : Metric.correspondenceEGHDist A B ≠ ⊤) :
    2 * (Metric.realizationEGHDist A B).toReal =
      sInf {r : ℝ | ∃ R : Set (A × B),
        Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = r} := by
  let S : Set ℝ := {r : ℝ | ∃ R : Set (A × B),
    Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = r}
  have h2ne : 2 * Metric.correspondenceEGHDist A B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  have hS_ne : S.Nonempty := by
    have hlt : (⨅ (R : Set (A × B)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) < ⊤ := by
      rw [← Metric.two_mul_realizationEGHDist_eq_iInf_edistortion,
        Metric.realizationEGHDist_eq_correspondenceEGHDist]
      exact h2ne.lt_top
    rw [iInf_lt_iff] at hlt
    obtain ⟨R, hR⟩ := hlt
    rw [iInf_lt_iff] at hR
    obtain ⟨hcorr, hed⟩ := hR
    exact ⟨Metric.distortion R, R, hcorr, hed.ne, rfl⟩
  have hbdd : BddBelow S :=
    ⟨0, fun _ ⟨R, _, _, hr⟩ ↦ hr ▸ Metric.distortion_nonneg R⟩
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨R, hcorr, hed, hr⟩
    rw [← hr]
    have hle : 2 * Metric.correspondenceEGHDist A B ≤ Metric.edistortion R := by
      rw [Metric.correspondenceEGHDist_def, mul_comm,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact iInf₂_le R hcorr
    have htoReal := ENNReal.toReal_mono hed hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Metric.distortion_def] at htoReal
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : 2 * Metric.correspondenceEGHDist A B <
        ENNReal.ofReal (2 * (Metric.correspondenceEGHDist A B).toReal + ε) := by
      have h2eq : ENNReal.ofReal (2 * (Metric.correspondenceEGHDist A B).toReal) =
          2 * Metric.correspondenceEGHDist A B := by
        rw [← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_mul, ENNReal.ofReal_toReal h2ne]
      rw [← h2eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
        (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hε)).mpr (lt_add_of_pos_right _ hε)
    rw [Metric.correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, iInf_lt_iff] at hlt
    obtain ⟨R, hR⟩ := hlt
    rw [iInf_lt_iff] at hR
    obtain ⟨hcorr, hed_lt⟩ := hR
    have hed_ne : Metric.edistortion R ≠ ⊤ := (hed_lt.trans_le le_top).ne
    have hdis_le : Metric.distortion R ≤ 2 * (Metric.correspondenceEGHDist A B).toReal + ε :=
      ENNReal.toReal_le_of_le_ofReal
        (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hε).le hed_lt.le
    exact (csInf_le hbdd ⟨R, hcorr, hed_ne, rfl⟩).trans hdis_le

/-- Setoid on `Metric.NonemptyMetricSpace.{u}` identifying isometric metric spaces. -/
def ghIsometrySetoid : Setoid Metric.NonemptyMetricSpace.{u} where
  r X Y := Nonempty (X.Carrier ≃ᵢ Y.Carrier)
  iseqv :=
    ⟨fun X ↦ ⟨IsometryEquiv.refl X.Carrier⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The Gromov–Hausdorff class $\mathcal{GH}$ in universe `u` of nonempty metric spaces up to
isometry. -/
def GHClass : Type (u + 1) := Quotient ghIsometrySetoid.{u}

/-- `GHClass` is inhabited by the isometry class of `ULift PUnit`. -/
instance instInhabitedGHClass : Inhabited GHClass.{u} :=
  ⟨Quotient.mk ghIsometrySetoid.{u} ⟨ULift.{u} PUnit⟩⟩

/-- Extended Gromov–Hausdorff distance on the Gromov–Hausdorff class `GHClass.{u}`. -/
noncomputable def ghClassEDist : GHClass.{u} → GHClass.{u} → ℝ≥0∞ :=
  Quotient.lift₂ (s₁ := ghIsometrySetoid.{u}) (s₂ := ghIsometrySetoid.{u})
    (fun X Y : Metric.NonemptyMetricSpace.{u} ↦ Metric.correspondenceEGHDist X.Carrier Y.Carrier)
    fun _ _ _ _ ⟨eX⟩ ⟨eY⟩ ↦ by
      rw [Metric.correspondenceEGHDist_isometryEquiv_left eX,
        Metric.correspondenceEGHDist_isometryEquiv_right eY]

/-- Equational unfolding of `ghClassEDist`. -/
theorem ghClassEDist_def (x y : GHClass.{u}) :
    ghClassEDist x y =
      Quotient.lift₂ (s₁ := ghIsometrySetoid.{u}) (s₂ := ghIsometrySetoid.{u})
        (fun X Y : Metric.NonemptyMetricSpace.{u} ↦
          Metric.correspondenceEGHDist X.Carrier Y.Carrier)
        (fun _ _ _ _ ⟨eX⟩ ⟨eY⟩ ↦ by
          rw [Metric.correspondenceEGHDist_isometryEquiv_left eX,
            Metric.correspondenceEGHDist_isometryEquiv_right eY])
        x y := rfl

@[simp, grind =]
theorem ghClassEDist_mk (X Y : Metric.NonemptyMetricSpace.{u}) :
    ghClassEDist (Quotient.mk ghIsometrySetoid.{u} X)
      (Quotient.mk ghIsometrySetoid.{u} Y) =
      Metric.correspondenceEGHDist X.Carrier Y.Carrier := rfl

/-- Reflexivity of `ghClassEDist`. -/
@[simp]
theorem ghClassEDist_self (x : GHClass.{u}) : ghClassEDist x x = 0 :=
  Quotient.inductionOn x fun X ↦ Metric.correspondenceEGHDist_self X.Carrier

/-- Symmetry of `ghClassEDist`. -/
theorem ghClassEDist_comm (x y : GHClass.{u}) :
    ghClassEDist x y = ghClassEDist y x :=
  Quotient.inductionOn₂ x y fun X Y ↦ Metric.correspondenceEGHDist_comm X.Carrier Y.Carrier

/-- Triangle inequality for `ghClassEDist`. -/
theorem ghClassEDist_triangle (x y z : GHClass.{u}) :
    ghClassEDist x z ≤ ghClassEDist x y + ghClassEDist y z :=
  Quotient.inductionOn₃ x y z fun X Y Z ↦
    Metric.correspondenceEGHDist_triangle X.Carrier Y.Carrier Z.Carrier

/-- Generalized pseudometric space structure on `GHClass.{u}` induced by the Gromov–Hausdorff
distance. -/
@[instance_reducible]
noncomputable instance instPseudoEMetricSpaceGHClass :
    PseudoEMetricSpace GHClass.{u} where
  edist := ghClassEDist
  edist_self := ghClassEDist_self
  edist_comm := ghClassEDist_comm
  edist_triangle := ghClassEDist_triangle

/-- Extended Gromov–Hausdorff distance on `Metric.GHZeroClass.{u}`. -/
noncomputable def ghZeroClassEDist : Metric.GHZeroClass.{u} → Metric.GHZeroClass.{u} → ℝ≥0∞ :=
  Quotient.lift₂ (s₁ := Metric.ghZeroSetoid.{u}) (s₂ := Metric.ghZeroSetoid.{u})
    (fun X Y : Metric.NonemptyMetricSpace.{u} ↦ Metric.correspondenceEGHDist X.Carrier Y.Carrier)
    fun _ _ _ _ hX hY ↦ by
      rw [Metric.correspondenceEGHDist_eq_of_zero_left hX,
        Metric.correspondenceEGHDist_eq_of_zero_right hY]

/-- Equational unfolding of `ghZeroClassEDist`. -/
theorem ghZeroClassEDist_def (x y : Metric.GHZeroClass.{u}) :
    ghZeroClassEDist x y =
      Quotient.lift₂ (s₁ := Metric.ghZeroSetoid.{u}) (s₂ := Metric.ghZeroSetoid.{u})
        (fun X Y : Metric.NonemptyMetricSpace.{u} ↦
          Metric.correspondenceEGHDist X.Carrier Y.Carrier)
        (fun _ _ _ _ hX hY ↦ by
          rw [Metric.correspondenceEGHDist_eq_of_zero_left hX,
            Metric.correspondenceEGHDist_eq_of_zero_right hY])
        x y := rfl

@[simp, grind =]
theorem ghZeroClassEDist_mk (X Y : Metric.NonemptyMetricSpace.{u}) :
    ghZeroClassEDist (Quotient.mk Metric.ghZeroSetoid.{u} X)
      (Quotient.mk Metric.ghZeroSetoid.{u} Y) =
      Metric.correspondenceEGHDist X.Carrier Y.Carrier := rfl

/-- Reflexivity of `ghZeroClassEDist`. -/
@[simp]
theorem ghZeroClassEDist_self (x : Metric.GHZeroClass.{u}) : ghZeroClassEDist x x = 0 :=
  Quotient.inductionOn x fun X ↦ Metric.correspondenceEGHDist_self X.Carrier

/-- Symmetry of `ghZeroClassEDist`. -/
theorem ghZeroClassEDist_comm (x y : Metric.GHZeroClass.{u}) :
    ghZeroClassEDist x y = ghZeroClassEDist y x :=
  Quotient.inductionOn₂ x y fun X Y ↦ Metric.correspondenceEGHDist_comm X.Carrier Y.Carrier

/-- Triangle inequality for `ghZeroClassEDist`. -/
theorem ghZeroClassEDist_triangle (x y z : Metric.GHZeroClass.{u}) :
    ghZeroClassEDist x z ≤ ghZeroClassEDist x y + ghZeroClassEDist y z :=
  Quotient.inductionOn₃ x y z fun X Y Z ↦
    Metric.correspondenceEGHDist_triangle X.Carrier Y.Carrier Z.Carrier

/-- Zero-distance characterization for `ghZeroClassEDist`. -/
@[simp]
theorem ghZeroClassEDist_eq_zero_iff {x y : Metric.GHZeroClass.{u}} :
    ghZeroClassEDist x y = 0 ↔ x = y :=
  Quotient.inductionOn₂ x y fun X Y ↦ by
    change Metric.correspondenceEGHDist X.Carrier Y.Carrier = 0 ↔
      Quotient.mk Metric.ghZeroSetoid.{u} X = Quotient.mk Metric.ghZeroSetoid.{u} Y
    rw [Quotient.eq (r := Metric.ghZeroSetoid.{u})]
    rfl

/-- Extended metric space structure on `Metric.GHZeroClass.{u}` induced by the Gromov–Hausdorff
distance. -/
@[instance_reducible]
noncomputable scoped instance instEMetricSpaceGHZeroClass :
    EMetricSpace Metric.GHZeroClass.{u} where
  edist := ghZeroClassEDist
  edist_self := ghZeroClassEDist_self
  edist_comm := ghZeroClassEDist_comm
  edist_triangle := ghZeroClassEDist_triangle
  eq_of_edist_eq_zero := ghZeroClassEDist_eq_zero_iff.mp

end CorrespondencesAndGHClass

section SimplexAndRigidity

/-- The $n$-point simplex $\triangle_n$: a discrete metric space of cardinality $n$ whose distinct
points lie at mutual distance $1$. -/
@[ext]
structure Simplex (n : ℕ) where
  /-- Coordinate in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- Canonical bijection between `Fin n` and `Simplex n`. -/
def toSimplex (n : ℕ) : Fin n ≃ Simplex n where
  toFun := Simplex.mk
  invFun := Simplex.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equational unfolding of `toSimplex`. -/
theorem toSimplex_def (n : ℕ) (i : Fin n) : toSimplex n i = ⟨i⟩ := rfl

@[simp, grind =]
theorem toSimplex_val (n : ℕ) (i : Fin n) : (toSimplex n i).val = i := rfl

@[simp, grind =]
theorem toSimplex_symm_apply (n : ℕ) (x : Simplex n) : (toSimplex n).symm x = x.val := rfl

/-- `Simplex 1` has a unique element. -/
instance instUniqueSimplexOne : Unique (Simplex 1) where
  default := ⟨0⟩
  uniq x := Simplex.ext (Fin.eq_zero x.val)

/-- Metric space structure on `Simplex n` assigning unit distance between distinct points. -/
@[instance_reducible]
instance instMetricSpaceSimplex (n : ℕ) : MetricSpace (Simplex n) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Distance between distinct points in `Simplex n` equals `1`. -/
@[simp]
theorem dist_simplex_of_ne {n : ℕ} {x y : Simplex n} (h : x ≠ y) : dist x y = 1 := by
  change (if x = y then (0 : ℝ) else 1) = 1
  simp [h]

/-- Canonical isometric equivalence between the one-point simplex `Simplex 1` and `PUnit`. -/
def simplexOneIsometryEquivPUnit : Simplex 1 ≃ᵢ PUnit.{w + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨0⟩
  left_inv x := Subsingleton.elim _ x
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Subsingleton.elim x y, dist_self, dist_self]

/-- Extended diameter formula for the one-point simplex:
$2\,\mathrm{ed}_{\mathrm{GH}}(\triangle_1, X) = \mathrm{ediam}(X)$ for every nonempty metric space
`X`. -/
theorem two_mul_correspondenceEGHDist_simplex_one_eq_ediam (X : Type*) [MetricSpace X]
    [Nonempty X] :
    2 * Metric.correspondenceEGHDist (Simplex 1) X = Metric.ediam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_isometryEquiv_left simplexOneIsometryEquivPUnit.{0},
    Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_punit_eq_ediam_div_two,
    mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Diameter formula for the one-point simplex:
$2\,\mathrm{d}_{\mathrm{GH}}(\triangle_1, X) = \mathrm{diam}(X)$ for every nonempty metric space
`X`. -/
theorem two_mul_ghDist_simplex_one_eq_diam (X : Type*) [MetricSpace X] [Nonempty X] :
    2 * (Metric.correspondenceEGHDist (Simplex 1) X).toReal = Metric.diam (Set.univ : Set X) := by
  rw [← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_mul,
    two_mul_correspondenceEGHDist_simplex_one_eq_ediam, Metric.diam]

/-- The two-point simplex `Simplex 2` has zero automorphism distortion and is therefore not
generic. -/
theorem not_isGeneric_simplex_two : ¬ Metric.IsGeneric (Simplex 2) := by
  rintro ⟨_, _, he⟩
  have h0 : Metric.autDistortion (Simplex 2) = 0 := by
    refine Metric.autDistortion_eq_zero_of_edist_le_triangleDefect
      (a := (⟨0⟩ : Simplex 2)) (b := (⟨1⟩ : Simplex 2))
      (fun h ↦ absurd (congrArg Simplex.val h) (by decide)) ?_
    rw [Metric.triangleDefect_of_card_le_two]
    · exact le_top
    · rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  exact he.ne' h0

end SimplexAndRigidity

section MetricallyConvexAndUniformNorm

/-- Uniform supremum norm $\|g\|_A = \sup_{x \in A} |g(x)| \in \mathbb{R}$ of a real-valued
function `g : ℝ≥0 → ℝ` on `A : Set ℝ≥0`. -/
noncomputable def uniformNormOn (g : ℝ≥0 → ℝ) (A : Set ℝ≥0) : ℝ :=
  sSup ((fun x : ℝ≥0 ↦ |g x|) '' A)

/-- Equational unfolding of `uniformNormOn`. -/
theorem uniformNormOn_def (g : ℝ≥0 → ℝ) (A : Set ℝ≥0) :
    uniformNormOn g A = sSup ((fun x : ℝ≥0 ↦ |g x|) '' A) := rfl

/-- Extended uniform supremum norm $\sup_{x \in A} \mathrm{edist}(g(x), 0) \in [0, \infty]$ of
`g : ℝ≥0 → ℝ` on `A : Set ℝ≥0`. -/
noncomputable def eUniformNormOn (g : ℝ≥0 → ℝ) (A : Set ℝ≥0) : ℝ≥0∞ :=
  ⨆ x : ℝ≥0, ⨆ (_ : x ∈ A), edist (g x) 0

/-- Equational unfolding of `eUniformNormOn`. -/
theorem eUniformNormOn_def (g : ℝ≥0 → ℝ) (A : Set ℝ≥0) :
    eUniformNormOn g A = ⨆ x : ℝ≥0, ⨆ (_ : x ∈ A), edist (g x) 0 := rfl

/-- Extended Gromov–Hausdorff bound between `X` and `Metric.MetricallyConvexSpace f X`:
$2\,\mathrm{ed}_{\mathrm{GH}}(X, f(X)) \le \sup_{r \in A(X)} \mathrm{edist}(r - f(r), 0)$. -/
theorem two_mul_correspondenceEGHDist_metricallyConvexSpace_le (f : ℝ≥0 → ℝ≥0)
    [Metric.IsMetricallyConvex f] (X : Type*) [MetricSpace X] :
    2 * Metric.correspondenceEGHDist X (Metric.MetricallyConvexSpace f X) ≤
      eUniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X) := by
  refine (Metric.correspondenceEGHDist_metricallyConvexSpace_le f X).trans ?_
  rw [eUniformNormOn_def]
  refine iSup₂_le fun r hr ↦ ?_
  refine le_iSup₂_of_le r hr ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero]

/-- Real Gromov–Hausdorff bound between `X` and `Metric.MetricallyConvexSpace f X` whenever
`|r - f r|` is bounded above on `Metric.metricDistRange X`:
$2\,\mathrm{d}_{\mathrm{GH}}(X, f(X)) \le \|x - f(x)\|_{A(X)}$. -/
theorem two_mul_ghDist_metricallyConvexSpace_le (f : ℝ≥0 → ℝ≥0) [Metric.IsMetricallyConvex f]
    (X : Type*) [MetricSpace X]
    (hbdd : BddAbove ((fun r : ℝ≥0 ↦ |(r : ℝ) - (f r : ℝ)|) '' Metric.metricDistRange X)) :
    2 * (Metric.correspondenceEGHDist X (Metric.MetricallyConvexSpace f X)).toReal ≤
      uniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X) := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hr₀ : nndist x y ∈ Metric.metricDistRange X := Metric.nndist_mem_metricDistRange hxy
    have hnorm_nn :
        0 ≤ uniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X) :=
      (abs_nonneg _).trans (le_csSup hbdd ⟨nndist x y, hr₀, rfl⟩)
    have he_le :
        eUniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X) ≤
          ENNReal.ofReal
            (uniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X)) := by
      rw [eUniformNormOn_def]
      refine iSup₂_le fun r hr ↦ ?_
      rw [edist_dist, Real.dist_eq, sub_zero]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨r, hr, rfl⟩)
    have h2le :
        2 * Metric.correspondenceEGHDist X (Metric.MetricallyConvexSpace f X) ≤
          ENNReal.ofReal
            (uniformNormOn (fun r : ℝ≥0 ↦ (r : ℝ) - (f r : ℝ)) (Metric.metricDistRange X)) :=
      (two_mul_correspondenceEGHDist_metricallyConvexSpace_le f X).trans he_le
    have htoReal := ENNReal.toReal_le_of_le_ofReal hnorm_nn h2le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsubT : Subsingleton (Metric.MetricallyConvexSpace f X) :=
      (Metric.toMetricallyConvexSpace f X).symm.injective.subsingleton
    have h0 : Metric.correspondenceEGHDist X (Metric.MetricallyConvexSpace f X) = 0 := by
      rw [← nonpos_iff_eq_zero, Metric.correspondenceEGHDist_def]
      have huniv :
          Metric.IsCorrespondence (Set.univ : Set (X × Metric.MetricallyConvexSpace f X)) :=
        ⟨fun x ↦ ⟨⟨x⟩, trivial⟩, fun y ↦ ⟨y.val, trivial⟩⟩
      have hed :
          Metric.edistortion (Set.univ : Set (X × Metric.MetricallyConvexSpace f X)) = 0 := by
        rw [← nonpos_iff_eq_zero, Metric.edistortion_le_iff]
        rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ -
        rw [Subsingleton.elim x₁ x₂, Subsingleton.elim y₁ y₂, dist_self, dist_self, edist_self]
      calc
        (⨅ (R : Set (X × Metric.MetricallyConvexSpace f X)) (_ : Metric.IsCorrespondence R),
            Metric.edistortion R) / 2
          ≤ Metric.edistortion (Set.univ : Set (X × Metric.MetricallyConvexSpace f X)) / 2 := by
            gcongr
            exact iInf₂_le Set.univ huniv
        _ = 0 := by rw [hed, ENNReal.zero_div]
    have hrange : Metric.metricDistRange X = ∅ := by
      ext r
      simp only [Metric.mem_metricDistRange_iff, Metric.sepRadius_of_subsingleton, top_le_iff,
        ENNReal.coe_ne_top, false_and, Set.mem_empty_iff_false]
    rw [h0, ENNReal.toReal_zero, mul_zero, uniformNormOn_def, hrange, Set.image_empty,
      Real.sSup_empty]

end MetricallyConvexAndUniformNorm

end Papers.arxiv_2302_12865
