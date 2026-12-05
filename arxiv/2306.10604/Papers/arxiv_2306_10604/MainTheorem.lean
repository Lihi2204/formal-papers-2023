module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.BoxGapSpectrum
public import Papers.arxiv_2306_10604.MatrixLowerBound
public import Papers.arxiv_2306_10604.MatrixUpperBound
public import Papers.arxiv_2306_10604.ToroidalPointSpectrum
public import Papers.arxiv_2306_10604.UpperBound

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterization of the Generalized Spectrum in 3D (`arXiv:2306.10604`, Theorem 2.1)

This module formalizes Theorem 2.1 (`\label{t1}`) of Ivana Pultarova,
*Generalized spectrum of second order differential operators: 3D problems* (`arXiv:2306.10604`),
for both general symmetric / uniformly elliptic SPD `3 × 3` matrix conductivities and the diagonal
specialization.

Given a bounded connected open domain `Ω ⊆ ℝ³` (`EuclideanSpace ℝ (Fin 3)`) and a measurable,
essentially bounded pointwise symmetric `3 × 3` matrix conductivity
`K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` that is continuous on `closure Ω`, the complex spectrum
of the Laplacian-preconditioned second-order operator `ℒ⁻¹ 𝒜` equals the convex hull of the union
of the pointwise eigenvalue images (equivalently, the convex hull of the union of the pointwise real
spectra) over `closure Ω`:
`sp(ℒ⁻¹ 𝒜) = Conv(⋃_{i=1}^3 λ_i(closure Ω)) = Conv(⋃_{x ∈ closure Ω} sp(K(x)))`.
We also deduce the uniformly elliptic and continuous positive-definite specializations, as well as
the diagonal specialization `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)`.

We provide explicit intended-domain instantiations on the open unit cube `(0, 1)³` for both an
anisotropic continuous diagonal conductivity `K(x) = diag(1 + x₁, 4 + x₂, 8 + x₃)` (spectrum
`[1, 9]`) and a non-diagonal uniformly elliptic rotated SPD matrix conductivity (spectrum `[2, 8]`).

## Main declarations

* `Papers.«arxiv-2306.10604».spectrum_preconditionedOpC_eq_convexHull_image_closure`:
  diagonal specialization of Theorem 2.1 (`\label{t1}`).
* `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_eq_convexHull_image_closure`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_eq_convexHull_spectrum`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_of_continuousOn`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_subset_Icc_of_uniformlyEllipticOn`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_of_uniformlyEllipticOn`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_of_posDef`:
  general symmetric, uniformly elliptic, and continuous SPD matrix versions of Theorem 2.1.
* `Papers.«arxiv-2306.10604».unitCubeOpen`,
  `Papers.«arxiv-2306.10604».anisotropicLinearCoeff`,
  `Papers.«arxiv-2306.10604».spectrum_unitCube_anisotropicLinearCoeff`,
  `Papers.«arxiv-2306.10604».orthRot01`,
  `Papers.«arxiv-2306.10604».rotatedDiagCoeff`,
  `Papers.«arxiv-2306.10604».rotatedSPDMatrix`,
  `Papers.«arxiv-2306.10604».spectrum_unitCube_rotatedSPDMatrix`:
  explicit intended-domain verifications on `(0, 1)³`.

## Source correspondence

* `main.tex` lines 195–210 (`Theorem~\ref{t1}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

private theorem isClosed_realSpectrum
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) :
    IsClosed {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ T} :=
  IsClosed.preimage Complex.continuous_ofReal (spectrum.isClosed T)

private theorem convexHull_eq_Icc_of_isCompact_nonempty {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    convexHull ℝ S = Icc (sInf S) (sSup S) := by
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min
      (fun x hx ↦ ⟨csInf_le hS_comp.bddBelow hx, le_csSup hS_comp.bddAbove hx⟩) ?_
    exact convex_Icc (sInf S) (sSup S)
  · exact (convex_convexHull ℝ S).ordConnected.out
      (subset_convexHull ℝ S (hS_comp.sInf_mem hS_ne))
      (subset_convexHull ℝ S (hS_comp.sSup_mem hS_ne))

private theorem image_closure_subset_realSpectrum
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (hcont : ∀ i : Fin 3, ContinuousOn (κ i) (closure (Ω : Set Euclid3))) (i : Fin 3) :
    κ i '' closure (Ω : Set Euclid3) ⊆
      {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ)} := by
  have hopen_sub : κ i '' (Ω : Set Euclid3) ⊆
      {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ)} := by
    rintro _ ⟨x, hx, rfl⟩
    have hcat : ContinuousAt (κ i) x :=
      (hcont i).continuousAt (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)
    exact diagCoeff_mem_spectrum_of_continuousAt Ω hΩ hκ i hx hcat
  exact ((hcont i).image_closure).trans
    (closure_minimal hopen_sub (isClosed_realSpectrum (preconditionedOpC Ω hΩ hκ)))

private theorem convexHull_image_closure_subset_spectrum
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (hcont : ∀ i : Fin 3, ContinuousOn (κ i) (closure (Ω : Set Euclid3))) :
    algebraMap ℝ ℂ '' convexHull ℝ (⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)) ⊆
      spectrum ℂ (preconditionedOpC Ω hΩ_bdd hκ) := by
  let realSpec : Set ℝ := {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ_bdd hκ)}
  let S : Set ℝ := ⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)
  have hS_sub : S ⊆ realSpec := iUnion_subset fun i ↦
    image_closure_subset_realSpectrum Ω hΩ_bdd hκ hcont i
  have hcl_comp : IsCompact (closure (Ω : Set Euclid3)) := hΩ_bdd.isCompact_closure
  have hcl_conn : IsConnected (closure (Ω : Set Euclid3)) := hΩ_conn.closure
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦ hcl_comp.image_of_continuousOn (hcont i)
  have hS_ne : S.Nonempty := Set.nonempty_iUnion.mpr ⟨0, hcl_conn.nonempty.image (κ 0)⟩
  rw [convexHull_eq_Icc_of_isCompact_nonempty hS_comp hS_ne]
  rintro _ ⟨r, hr_Icc, rfl⟩
  by_cases hrS : r ∈ S
  · exact hS_sub hrS
  · have hinf_lt : sInf S < r :=
      lt_of_le_of_ne hr_Icc.1 (fun h ↦ hrS (h ▸ hS_comp.sInf_mem hS_ne))
    have hlt_sup : r < sSup S :=
      lt_of_le_of_ne hr_Icc.2 (fun h ↦ hrS (h ▸ hS_comp.sSup_mem hS_ne))
    let S_lo : Set ℝ := S ∩ Iic r
    let S_hi : Set ℝ := S ∩ Ici r
    have hlo_comp : IsCompact S_lo := hS_comp.inter_right isClosed_Iic
    have hhi_comp : IsCompact S_hi := hS_comp.inter_right isClosed_Ici
    have hlo_ne : S_lo.Nonempty := ⟨sInf S, hS_comp.sInf_mem hS_ne, hinf_lt.le⟩
    have hhi_ne : S_hi.Nonempty := ⟨sSup S, hS_comp.sSup_mem hS_ne, hlt_sup.le⟩
    let a : ℝ := sSup S_lo
    let b : ℝ := sInf S_hi
    have ha_mem : a ∈ S_lo := hlo_comp.sSup_mem hlo_ne
    have hb_mem : b ∈ S_hi := hhi_comp.sInf_mem hhi_ne
    have har : a < r := lt_of_le_of_ne ha_mem.2 (fun h ↦ hrS (h ▸ ha_mem.1))
    have hrb : r < b := lt_of_le_of_ne hb_mem.2 (fun h ↦ hrS (h ▸ hb_mem.1))
    have hab : a < b := har.trans hrb
    have hno_gap : ∀ y ∈ S, y ∉ Ioo a b := by
      intro y hyS hy_oo
      rcases le_or_gt y r with hyr | hry
      · exact not_lt_of_ge (le_csSup hlo_comp.bddAbove ⟨hyS, hyr⟩) hy_oo.1
      · exact not_lt_of_ge (csInf_le hhi_comp.bddBelow ⟨hyS, hry.le⟩) hy_oo.2
    obtain ⟨j, haj⟩ := mem_iUnion.mp ha_mem.1
    obtain ⟨m, hbm⟩ := mem_iUnion.mp hb_mem.1
    have hSj_conn : IsConnected (κ j '' closure (Ω : Set Euclid3)) :=
      hcl_conn.image (κ j) (hcont j)
    have hSm_conn : IsConnected (κ m '' closure (Ω : Set Euclid3)) :=
      hcl_conn.image (κ m) (hcont m)
    have hmid_not : (a + b) / 2 ∉ S := fun hmidS ↦
      hno_gap _ hmidS ⟨by linarith, by linarith⟩
    have hj_le_a : ∀ y ∈ κ j '' closure (Ω : Set Euclid3), y ≤ a := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hmid_mem : (a + b) / 2 ∈ Icc a y :=
        ⟨by linarith, by
          have hyb : b ≤ y := by
            by_contra hyb_lt
            push Not at hyb_lt
            exact hno_gap y (mem_iUnion.mpr ⟨j, hy⟩) ⟨hlt, hyb_lt⟩
          linarith⟩
      exact hmid_not (mem_iUnion.mpr ⟨j, hSj_conn.isPreconnected.ordConnected.out haj hy hmid_mem⟩)
    have hb_le_m : ∀ y ∈ κ m '' closure (Ω : Set Euclid3), b ≤ y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hmid_mem : (a + b) / 2 ∈ Icc y b :=
        ⟨by
          have hya : y ≤ a := by
            by_contra hya_lt
            push Not at hya_lt
            exact hno_gap y (mem_iUnion.mpr ⟨m, hy⟩) ⟨hya_lt, hlt⟩
          linarith, by linarith⟩
      exact hmid_not (mem_iUnion.mpr ⟨m, hSm_conn.isPreconnected.ordConnected.out hy hbm hmid_mem⟩)
    have hj_sup_le : sSup (κ j '' (Ω : Set Euclid3)) ≤ a := by
      refine csSup_le (hΩ_conn.nonempty.image (κ j)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hj_le_a (κ j x) ⟨x, subset_closure hx, rfl⟩
    have hm_inf_ge : b ≤ sInf (κ m '' (Ω : Set Euclid3)) := by
      refine le_csInf (hΩ_conn.nonempty.image (κ m)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hb_le_m (κ m x) ⟨x, subset_closure hx, rfl⟩
    have hjm : j ≠ m := by
      rintro rfl
      obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
      have h1 := hj_le_a (κ j x₀) ⟨x₀, subset_closure hx₀, rfl⟩
      have h2 := hb_le_m (κ j x₀) ⟨x₀, subset_closure hx₀, rfl⟩
      linarith
    have hj_bdd : BddAbove (κ j '' (Ω : Set Euclid3)) :=
      ⟨sSup S, by
        rintro _ ⟨x, hx, rfl⟩
        exact le_csSup hS_comp.bddAbove (mem_iUnion.mpr ⟨j, x, subset_closure hx, rfl⟩)⟩
    have hm_bdd : BddBelow (κ m '' (Ω : Set Euclid3)) :=
      ⟨sInf S, by
        rintro _ ⟨x, hx, rfl⟩
        exact csInf_le hS_comp.bddBelow (mem_iUnion.mpr ⟨m, x, subset_closure hx, rfl⟩)⟩
    obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
    exact Icc_sup_inf_subset_spectrum_of_continuousAt Ω hΩ_bdd hκ hx₀
      (fun i ↦ (hcont i).continuousAt
        (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx₀) subset_closure))
      hjm hj_bdd hm_bdd (lt_of_le_of_lt hj_sup_le (hab.trans_le hm_inf_ge))
      r ⟨hj_sup_le.trans har.le, hrb.le.trans hm_inf_ge⟩

/-- **Generalized Spectrum Characterization in 3D** (Theorem 2.1, `\label{t1}` of
`arXiv:2306.10604`): for any bounded connected open domain `Ω ⊆ ℝ³` and any diagonal conductivity
`K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` whose diagonal entries `κ i` are continuous on `closure Ω`,
the complex spectrum of the Laplacian-preconditioned operator `ℒ⁻¹ 𝒜` equals the convex hull of
the union of the images `κ_i(closure Ω)`:
`sp(ℒ⁻¹ 𝒜) = Conv(⋃_{i=1}^3 κ_i(closure Ω))`. -/
theorem spectrum_preconditionedOpC_eq_convexHull_image_closure
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (hcont : ∀ i : Fin 3, ContinuousOn (κ i) (closure (Ω : Set Euclid3))) :
    spectrum ℂ (preconditionedOpC Ω hΩ_bdd hκ) =
      algebraMap ℝ ℂ '' convexHull ℝ (⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)) :=
  Subset.antisymm
    (spectrum_subset_convexHull_image_closure Ω hΩ_bdd hκ hcont)
    (convexHull_image_closure_subset_spectrum Ω hΩ_bdd hΩ_conn hκ hcont)

/-! ### Intended-Domain Non-Vacuity Verification -/

/-- The open unit cube `(0, 1)³ ⊆ ℝ³`. -/
def unitCubeOpen : Opens Euclid3 where
  carrier := {x : Euclid3 | ∀ i : Fin 3, x i ∈ Ioo (0 : ℝ) 1}
  is_open' := by
    have heq : {x : Euclid3 | ∀ i : Fin 3, x i ∈ Ioo (0 : ℝ) 1} =
        ⋂ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ioo (0 : ℝ) 1 := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Anisotropic continuous diagonal conductivity `K(x) = diag(1 + x₀, 4 + x₁, 8 + x₂)` on `ℝ³`. -/
def anisotropicLinearCoeff (i : Fin 3) (x : Euclid3) : ℝ :=
  match i with
  | 0 => 1 + x 0
  | 1 => 4 + x 1
  | 2 => 8 + x 2

/-- Boundedness of the open unit cube `(0, 1)³`. -/
theorem unitCubeOpen_isBounded : Bornology.IsBounded (unitCubeOpen : Set Euclid3) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_euclid3_le_two_mul_of_coord_le x zero_le_one fun i ↦ ?_).trans_eq (mul_one 2)
  have hi := hx i
  rw [abs_le]
  exact ⟨by linarith [hi.1], hi.2.le⟩

/-- Connectedness of the open unit cube `(0, 1)³`. -/
theorem unitCubeOpen_isConnected : IsConnected (unitCubeOpen : Set Euclid3) := by
  have hconv : Convex ℝ (unitCubeOpen : Set Euclid3) := by
    intro x hx y hy a b ha hb hab i
    change a * x i + b * y i ∈ Ioo (0 : ℝ) 1
    have hxi : x i ∈ Ioo (0 : ℝ) 1 := hx i
    have hyi : y i ∈ Ioo (0 : ℝ) 1 := hy i
    constructor
    · by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hyi.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hxi.1, hyi.1]
    · by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hyi.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hax : a * x i < a * 1 := mul_lt_mul_of_pos_left hxi.2 ha_pos
        have hby : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left hyi.2.le hb
        linarith
  refine hconv.isConnected ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ)), fun i ↦ ?_⟩
  change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
  constructor <;> norm_num

private theorem anisotropicLinearCoeff_continuous (i : Fin 3) :
    Continuous (anisotropicLinearCoeff i) := by
  fin_cases i <;> dsimp [anisotropicLinearCoeff] <;>
    exact continuous_const.add ((EuclideanSpace.proj _).continuous)

/-- Essential boundedness of `anisotropicLinearCoeff` on `(0, 1)³`. -/
theorem anisotropicLinearCoeff_essBounded :
    IsEssBoundedDiagCoeff unitCubeOpen anisotropicLinearCoeff := by
  rw [isEssBoundedDiagCoeff_iff]
  intro i
  have hcl_comp : IsCompact (closure (unitCubeOpen : Set Euclid3)) :=
    unitCubeOpen_isBounded.isCompact_closure
  obtain ⟨C, hC⟩ :=
    hcl_comp.exists_bound_of_continuousOn (anisotropicLinearCoeff_continuous i).continuousOn
  have : IsFiniteMeasure (volume.restrict (unitCubeOpen : Set Euclid3)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hcl_comp.measure_lt_top⟩
  refine MemLp.of_bound (anisotropicLinearCoeff_continuous i).aestronglyMeasurable.restrict
    (max C 0) ?_
  filter_upwards [ae_restrict_mem unitCubeOpen.isOpen.measurableSet] with x hx
  exact (hC x (subset_closure hx)).trans (le_max_left _ _)

/-- Concrete intended-domain instantiation of Theorem 2.1 on `(0, 1)³` with
`K(x) = diag(1 + x₀, 4 + x₁, 8 + x₂)`, yielding `sp(ℒ⁻¹ 𝒜) = [1, 9]`. -/
theorem spectrum_unitCube_anisotropicLinearCoeff :
    spectrum ℂ
      (preconditionedOpC unitCubeOpen unitCubeOpen_isBounded anisotropicLinearCoeff_essBounded) =
    algebraMap ℝ ℂ '' Icc (1 : ℝ) 9 := by
  rw [spectrum_preconditionedOpC_eq_convexHull_image_closure
    unitCubeOpen unitCubeOpen_isBounded unitCubeOpen_isConnected
    anisotropicLinearCoeff_essBounded (fun i ↦ (anisotropicLinearCoeff_continuous i).continuousOn)]
  congr 1
  let S : Set ℝ := ⋃ i : Fin 3, anisotropicLinearCoeff i '' closure (unitCubeOpen : Set Euclid3)
  have hcl_comp : IsCompact (closure (unitCubeOpen : Set Euclid3)) :=
    unitCubeOpen_isBounded.isCompact_closure
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦
      hcl_comp.image_of_continuousOn (anisotropicLinearCoeff_continuous i).continuousOn
  have hp0 : WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)) ∈ closure (unitCubeOpen : Set Euclid3) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ δ), fun i ↦ ?_, ?_⟩
    · change δ ∈ Ioo (0 : ℝ) 1
      exact ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    · rw [dist_eq_norm]
      have hle : ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 3 ↦ δ)‖ ≤ 2 * δ :=
        norm_euclid3_le_two_mul_of_coord_le _ hδ_pos.le fun i ↦ by
          simp [abs_of_nonneg hδ_pos.le]
      have h2δ : 2 * δ ≤ ε / 2 := by nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      linarith
  have hp1 : WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ closure (unitCubeOpen : Set Euclid3) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ 1 - δ), fun i ↦ ?_, ?_⟩
    · change 1 - δ ∈ Ioo (0 : ℝ) 1
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm]
      have hle : ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 3 ↦ 1 - δ)‖ ≤ 2 * δ :=
        norm_euclid3_le_two_mul_of_coord_le _ hδ_pos.le fun i ↦ by
          simp [abs_of_nonneg hδ_pos.le]
      have h2δ : 2 * δ ≤ ε / 2 := by nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      linarith
  have h1_mem : (1 : ℝ) ∈ S :=
    mem_iUnion.mpr ⟨0, WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)), hp0, by
      simp [anisotropicLinearCoeff]⟩
  have h9_mem : (9 : ℝ) ∈ S :=
    mem_iUnion.mpr ⟨2, WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)), hp1, by
      simp [anisotropicLinearCoeff]; norm_num⟩
  have hS_sub : S ⊆ Icc (1 : ℝ) 9 := by
    rintro _ ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩
    have hx_coord : ∀ k : Fin 3, x k ∈ Icc (0 : ℝ) 1 := by
      intro k
      exact closure_minimal (t := (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Icc (0 : ℝ) 1)
        (fun y (hy : y ∈ (unitCubeOpen : Set Euclid3)) ↦ Ioo_subset_Icc_self (hy k))
        (isClosed_Icc.preimage (EuclideanSpace.proj k).continuous) hx
    fin_cases i <;> simp only [anisotropicLinearCoeff, mem_Icc] <;>
      [have := hx_coord 0; have := hx_coord 1; have := hx_coord 2] <;>
      constructor <;> linarith [this.1, this.2]
  rw [convexHull_eq_Icc_of_isCompact_nonempty hS_comp ⟨1, h1_mem⟩]
  refine Subset.antisymm
    (Icc_subset_Icc (le_csInf ⟨1, h1_mem⟩ fun _ hy ↦ (hS_sub hy).1)
      (csSup_le ⟨9, h9_mem⟩ fun _ hy ↦ (hS_sub hy).2))
    (Icc_subset_Icc (csInf_le hS_comp.bddBelow h1_mem) (le_csSup hS_comp.bddAbove h9_mem))

/-! ### Theorem 2.1 for General Symmetric and Uniformly Elliptic Matrix Conductivities -/

private theorem matrix_image_closure_subset_realSpectrum
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) (i : Fin 3) :
    matrixEigenvalue K i '' closure (Ω : Set Euclid3) ⊆
      {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK)} := by
  have hopen_sub : matrixEigenvalue K i '' (Ω : Set Euclid3) ⊆
      {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK)} := by
    rintro _ ⟨x, hx, rfl⟩
    have hcat : ContinuousAt K x :=
      hcont.continuousAt (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)
    exact matrixEigenvalue_mem_spectrum_of_continuousAt Ω hΩ hK hx (hK_symm x hx) hcat i
  exact (continuousOn_matrixEigenvalue hcont i).image_closure.trans
    (closure_minimal hopen_sub (isClosed_realSpectrum (preconditionedMatrixOpC Ω hΩ hK)))

private theorem convexHull_matrix_image_closure_subset_spectrum
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    algebraMap ℝ ℂ '' convexHull ℝ
        (⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)) ⊆
      spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) := by
  let realSpec : Set ℝ :=
    {r : ℝ | algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK)}
  let S : Set ℝ := ⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)
  have hS_sub : S ⊆ realSpec := iUnion_subset fun i ↦
    matrix_image_closure_subset_realSpectrum Ω hΩ_bdd hK hK_symm hcont i
  have hcl_comp : IsCompact (closure (Ω : Set Euclid3)) := hΩ_bdd.isCompact_closure
  have hcl_conn : IsConnected (closure (Ω : Set Euclid3)) := hΩ_conn.closure
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦ hcl_comp.image_of_continuousOn (continuousOn_matrixEigenvalue hcont i)
  have hS_ne : S.Nonempty :=
    Set.nonempty_iUnion.mpr ⟨0, hcl_conn.nonempty.image (matrixEigenvalue K 0)⟩
  rw [convexHull_eq_Icc_of_isCompact_nonempty hS_comp hS_ne]
  rintro _ ⟨r, hr_Icc, rfl⟩
  by_cases hrS : r ∈ S
  · exact hS_sub hrS
  · have hinf_lt : sInf S < r :=
      lt_of_le_of_ne hr_Icc.1 (fun h ↦ hrS (h ▸ hS_comp.sInf_mem hS_ne))
    have hlt_sup : r < sSup S :=
      lt_of_le_of_ne hr_Icc.2 (fun h ↦ hrS (h ▸ hS_comp.sSup_mem hS_ne))
    let S_lo : Set ℝ := S ∩ Iic r
    let S_hi : Set ℝ := S ∩ Ici r
    have hlo_comp : IsCompact S_lo := hS_comp.inter_right isClosed_Iic
    have hhi_comp : IsCompact S_hi := hS_comp.inter_right isClosed_Ici
    have hlo_ne : S_lo.Nonempty := ⟨sInf S, hS_comp.sInf_mem hS_ne, hinf_lt.le⟩
    have hhi_ne : S_hi.Nonempty := ⟨sSup S, hS_comp.sSup_mem hS_ne, hlt_sup.le⟩
    let a : ℝ := sSup S_lo
    let b : ℝ := sInf S_hi
    have ha_mem : a ∈ S_lo := hlo_comp.sSup_mem hlo_ne
    have hb_mem : b ∈ S_hi := hhi_comp.sInf_mem hhi_ne
    have har : a < r := lt_of_le_of_ne ha_mem.2 (fun h ↦ hrS (h ▸ ha_mem.1))
    have hrb : r < b := lt_of_le_of_ne hb_mem.2 (fun h ↦ hrS (h ▸ hb_mem.1))
    have hab : a < b := har.trans hrb
    have hno_gap : ∀ y ∈ S, y ∉ Ioo a b := by
      intro y hyS hy_oo
      rcases le_or_gt y r with hyr | hry
      · exact not_lt_of_ge (le_csSup hlo_comp.bddAbove ⟨hyS, hyr⟩) hy_oo.1
      · exact not_lt_of_ge (csInf_le hhi_comp.bddBelow ⟨hyS, hry.le⟩) hy_oo.2
    obtain ⟨j, haj⟩ := mem_iUnion.mp ha_mem.1
    obtain ⟨m, hbm⟩ := mem_iUnion.mp hb_mem.1
    have hSj_conn : IsConnected (matrixEigenvalue K j '' closure (Ω : Set Euclid3)) :=
      hcl_conn.image (matrixEigenvalue K j) (continuousOn_matrixEigenvalue hcont j)
    have hSm_conn : IsConnected (matrixEigenvalue K m '' closure (Ω : Set Euclid3)) :=
      hcl_conn.image (matrixEigenvalue K m) (continuousOn_matrixEigenvalue hcont m)
    have hmid_not : (a + b) / 2 ∉ S := fun hmidS ↦
      hno_gap _ hmidS ⟨by linarith, by linarith⟩
    have hj_le_a : ∀ y ∈ matrixEigenvalue K j '' closure (Ω : Set Euclid3), y ≤ a := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hmid_mem : (a + b) / 2 ∈ Icc a y :=
        ⟨by linarith, by
          have hyb : b ≤ y := by
            by_contra hyb_lt
            push Not at hyb_lt
            exact hno_gap y (mem_iUnion.mpr ⟨j, hy⟩) ⟨hlt, hyb_lt⟩
          linarith⟩
      exact hmid_not (mem_iUnion.mpr ⟨j, hSj_conn.isPreconnected.ordConnected.out haj hy hmid_mem⟩)
    have hb_le_m : ∀ y ∈ matrixEigenvalue K m '' closure (Ω : Set Euclid3), b ≤ y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hmid_mem : (a + b) / 2 ∈ Icc y b :=
        ⟨by
          have hya : y ≤ a := by
            by_contra hya_lt
            push Not at hya_lt
            exact hno_gap y (mem_iUnion.mpr ⟨m, hy⟩) ⟨hya_lt, hlt⟩
          linarith, by linarith⟩
      exact hmid_not (mem_iUnion.mpr ⟨m, hSm_conn.isPreconnected.ordConnected.out hy hbm hmid_mem⟩)
    have hj_sup_le : sSup (matrixEigenvalue K j '' (Ω : Set Euclid3)) ≤ a := by
      refine csSup_le (hΩ_conn.nonempty.image (matrixEigenvalue K j)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hj_le_a (matrixEigenvalue K j x) ⟨x, subset_closure hx, rfl⟩
    have hm_inf_ge : b ≤ sInf (matrixEigenvalue K m '' (Ω : Set Euclid3)) := by
      refine le_csInf (hΩ_conn.nonempty.image (matrixEigenvalue K m)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hb_le_m (matrixEigenvalue K m x) ⟨x, subset_closure hx, rfl⟩
    have hjm : j ≠ m := by
      rintro rfl
      obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
      have h1 := hj_le_a (matrixEigenvalue K j x₀) ⟨x₀, subset_closure hx₀, rfl⟩
      have h2 := hb_le_m (matrixEigenvalue K j x₀) ⟨x₀, subset_closure hx₀, rfl⟩
      linarith
    have hj_bdd : BddAbove (matrixEigenvalue K j '' (Ω : Set Euclid3)) :=
      ⟨sSup S, by
        rintro _ ⟨x, hx, rfl⟩
        exact le_csSup hS_comp.bddAbove (mem_iUnion.mpr ⟨j, x, subset_closure hx, rfl⟩)⟩
    have hm_bdd : BddBelow (matrixEigenvalue K m '' (Ω : Set Euclid3)) :=
      ⟨sInf S, by
        rintro _ ⟨x, hx, rfl⟩
        exact csInf_le hS_comp.bddBelow (mem_iUnion.mpr ⟨m, x, subset_closure hx, rfl⟩)⟩
    obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
    exact Icc_sup_inf_matrixEigenvalue_subset_spectrum_of_continuousAt Ω hΩ_bdd hK hx₀
      (hK_symm x₀ hx₀)
      (hcont.continuousAt (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx₀) subset_closure))
      hjm hj_bdd hm_bdd (lt_of_le_of_lt hj_sup_le (hab.trans_le hm_inf_ge))
      r ⟨hj_sup_le.trans har.le, hrb.le.trans hm_inf_ge⟩

/-- **Generalized Spectrum Characterization in 3D for Symmetric Matrix Conductivities**
(Theorem 2.1, `\label{t1}` of `arXiv:2306.10604`): for any bounded connected open domain `Ω ⊆ ℝ³`
and any essentially bounded pointwise symmetric `3 × 3` matrix conductivity `K` that is continuous
on `closure Ω`, the complex spectrum `sp(ℒ⁻¹ 𝒜)` equals the convex hull of the union of the
pointwise eigenvalue images `λ_i(closure Ω)`. -/
theorem spectrum_preconditionedMatrixOpC_eq_convexHull_image_closure
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) =
      algebraMap ℝ ℂ '' convexHull ℝ
        (⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)) :=
  Subset.antisymm
    (spectrum_matrix_subset_convexHull_closure Ω hΩ_bdd hK hK_symm hcont)
    (convexHull_matrix_image_closure_subset_spectrum Ω hΩ_bdd hΩ_conn hK hK_symm hcont)

/-- Pointwise-spectrum formulation of Theorem 2.1: for a bounded connected open domain `Ω ⊆ ℝ³`
and a symmetric matrix conductivity `K` continuous on `closure Ω`,
`sp(ℒ⁻¹ 𝒜) = Conv(⋃_{x ∈ closure Ω} sp(K(x)))`. -/
theorem spectrum_preconditionedMatrixOpC_eq_convexHull_spectrum
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) =
      algebraMap ℝ ℂ '' convexHull ℝ
        {r : ℝ | ∃ x ∈ closure (Ω : Set Euclid3), r ∈ spectrum ℝ (K x)} := by
  rw [spectrum_preconditionedMatrixOpC_eq_convexHull_image_closure
      Ω hΩ_bdd hΩ_conn hK hK_symm hcont,
    iUnion_matrixEigenvalue_image_eq_spectrum (isSymm_closure_of_isSymm_open hK_symm hcont)]

/-- Specialization of Theorem 2.1 deriving `IsEssBoundedMatrixCoeff` directly from continuity of
`K` on `closure Ω`. -/
theorem spectrum_preconditionedMatrixOpC_of_continuousOn
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    spectrum ℂ
      (preconditionedMatrixOpC Ω hΩ_bdd
        (isEssBoundedMatrixCoeff_of_continuousOn hΩ_bdd hcont)) =
      algebraMap ℝ ℂ '' convexHull ℝ
        (⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)) :=
  spectrum_preconditionedMatrixOpC_eq_convexHull_image_closure Ω hΩ_bdd hΩ_conn
    (isEssBoundedMatrixCoeff_of_continuousOn hΩ_bdd hcont) hK_symm hcont

/-- Uniform-ellipticity spectral enclosure: if `K` is symmetric and uniformly elliptic on `Ω` with
constants `(lam, Lam)`, then `sp(ℒ⁻¹ 𝒜) ⊆ [lam, Lam]`. -/
theorem spectrum_preconditionedMatrixOpC_subset_Icc_of_uniformlyEllipticOn
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) K lam Lam)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hK : IsEssBoundedMatrixCoeff Ω K) :
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) ⊆
      algebraMap ℝ ℂ '' Set.Icc lam Lam :=
  spectrum_matrix_subset_Icc Ω hΩ_bdd hK hK_symm
    (fun x hx i ↦ (matrixEigenvalue_bounds_of_uniformlyEllipticOn hEll hx (hK_symm x hx) i).1)
    (fun x hx i ↦ (matrixEigenvalue_bounds_of_uniformlyEllipticOn hEll hx (hK_symm x hx) i).2)

/-- Theorem 2.1 for uniformly elliptic symmetric matrix conductivities continuous on `closure Ω`. -/
theorem spectrum_preconditionedMatrixOpC_of_uniformlyEllipticOn
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) K lam Lam)
    (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    let hK := isEssBoundedMatrixCoeff_of_uniformlyEllipticOn hΩ_bdd hEll
      (fun i j ↦ ((continuous_apply_apply i j).comp_continuousOn
        (hcont.mono subset_closure)).aestronglyMeasurable Ω.isOpen.measurableSet)
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) =
      algebraMap ℝ ℂ '' convexHull ℝ
        (⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)) := by
  intro hK
  exact spectrum_preconditionedMatrixOpC_eq_convexHull_image_closure
    Ω hΩ_bdd hΩ_conn hK hK_symm hcont

/-- Theorem 2.1 for continuous pointwise positive-definite (SPD) matrix conductivities on
`closure Ω`, yielding both the exact spectral characterization and positive uniform ellipticity
constants `(lam, Lam)` with `sp(ℒ⁻¹ 𝒜) ⊆ [lam, Lam]`. -/
theorem spectrum_preconditionedMatrixOpC_of_posDef
    (Ω : Opens Euclid3) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3))
    (hΩ_conn : IsConnected (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_posDef : ∀ x ∈ closure (Ω : Set Euclid3), (K x).PosDef)
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    let hK := isEssBoundedMatrixCoeff_of_continuousOn hΩ_bdd hcont
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) =
      algebraMap ℝ ℂ '' convexHull ℝ
        (⋃ i : Fin 3, matrixEigenvalue K i '' closure (Ω : Set Euclid3)) ∧
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      TauCeti.PDE.UniformlyEllipticOn (closure (Ω : Set Euclid3)) K lam Lam ∧
      spectrum ℂ (preconditionedMatrixOpC Ω hΩ_bdd hK) ⊆
        algebraMap ℝ ℂ '' Set.Icc lam Lam := by
  intro hK
  have hK_symm_cl : ∀ x ∈ closure (Ω : Set Euclid3), (K x).IsSymm := fun x hx ↦
    Matrix.isHermitian_iff_isSymm.mp (hK_posDef x hx).isHermitian
  have hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm := fun x hx ↦
    hK_symm_cl x (subset_closure hx)
  refine ⟨spectrum_preconditionedMatrixOpC_of_continuousOn Ω hΩ_bdd hΩ_conn hK_symm hcont, ?_⟩
  obtain ⟨lam, Lam, hlam, hlamLam, hEll_cl⟩ :=
    uniformlyEllipticOn_closure_of_posDef_continuousOn hΩ_bdd hΩ_conn.nonempty hK_symm_cl
      hK_posDef hcont
  exact ⟨lam, Lam, hlam, hlamLam, hEll_cl,
    spectrum_preconditionedMatrixOpC_subset_Icc_of_uniformlyEllipticOn Ω hΩ_bdd
      (hEll_cl.mono_set subset_closure) hK_symm hK⟩

/-! ### Non-Diagonal Uniformly Elliptic SPD Witness on `(0, 1)³` -/

/-- Orthogonal rotation matrix in the `(0, 1)`-coordinate plane by `(3/5, 4/5)`. -/
def orthRot01 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, -(4 / 5), 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

/-- Eigenvalue profile `λ₀(x) = 2 + x₀`, `λ₁(x) = 4 + x₁`, `λ₂(x) = 7 + x₂` for the rotated SPD
conductivity witness on `(0, 1)³`. -/
def rotatedDiagCoeff (i : Fin 3) (x : Euclid3) : ℝ :=
  match i with
  | 0 => 2 + x 0
  | 1 => 4 + x 1
  | 2 => 7 + x 2

/-- Non-diagonal uniformly elliptic SPD conductivity `K(x) = orthRot01 * diag(λ(x)) * orthRot01ᵀ`
on `ℝ³`. -/
def rotatedSPDMatrix (x : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthRot01 * diagMatrix rotatedDiagCoeff x * orthRot01ᵀ

private theorem orthRot01_transpose_mul_self : orthRot01ᵀ * orthRot01 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthRot01, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem orthRot01_mul_transpose : orthRot01 * orthRot01ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthRot01, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem rotatedDiagCoeff_continuous (i : Fin 3) : Continuous (rotatedDiagCoeff i) := by
  fin_cases i <;> dsimp [rotatedDiagCoeff] <;>
    exact continuous_const.add ((EuclideanSpace.proj _).continuous)

private theorem rotatedSPDMatrix_continuous : Continuous rotatedSPDMatrix := by
  have hdiag : Continuous (diagMatrix rotatedDiagCoeff) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [diagMatrix_apply] using rotatedDiagCoeff_continuous i
    · simpa [diagMatrix_apply, hij] using continuous_const
  exact (continuous_const.mul hdiag).mul continuous_const

/-- `rotatedSPDMatrix` has a nonzero off-diagonal `(0, 1)` entry at the center `(1/2, 1/2, 1/2)`. -/
theorem rotatedSPDMatrix_nonDiag :
    rotatedSPDMatrix (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) 0 1 ≠ 0 := by
  simp only [rotatedSPDMatrix, orthRot01, Matrix.mul_apply, Matrix.transpose_apply,
    diagMatrix_apply, rotatedDiagCoeff, Fin.sum_univ_three, Fin.isValue]
  norm_num

/-- `rotatedSPDMatrix x` is symmetric at every point `x : Euclid3`. -/
theorem rotatedSPDMatrix_isSymm (x : Euclid3) : (rotatedSPDMatrix x).IsSymm := by
  rw [Matrix.IsSymm, rotatedSPDMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (diagMatrix_isSymm rotatedDiagCoeff x).eq, Matrix.mul_assoc]

private theorem unitCubeOpen_closure_coord_mem_Icc {x : Euclid3}
    (hx : x ∈ closure (unitCubeOpen : Set Euclid3)) (k : Fin 3) :
    x k ∈ Icc (0 : ℝ) 1 :=
  closure_minimal (t := (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Icc (0 : ℝ) 1)
    (fun y (hy : y ∈ (unitCubeOpen : Set Euclid3)) ↦ Ioo_subset_Icc_self (hy k))
    (isClosed_Icc.preimage (EuclideanSpace.proj k).continuous) hx

private theorem rotatedDiagCoeff_bounds_of_mem_closure {x : Euclid3}
    (hx : x ∈ closure (unitCubeOpen : Set Euclid3)) (i : Fin 3) :
    2 ≤ rotatedDiagCoeff i x ∧ rotatedDiagCoeff i x ≤ 8 := by
  have hc := unitCubeOpen_closure_coord_mem_Icc hx
  fin_cases i <;> simp only [rotatedDiagCoeff] <;>
    [have h := hc 0; have h := hc 1; have h := hc 2] <;>
    constructor <;> linarith [h.1, h.2]

private theorem diagMatrix_mulVec_apply (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3)
    (w : Fin 3 → ℝ) (i : Fin 3) :
    (diagMatrix κ x *ᵥ w) i = κ i x * w i := by
  simp only [Matrix.mulVec, dotProduct, diagMatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem rotatedSPDMatrix_uniformlyEllipticOn_closure :
    TauCeti.PDE.UniformlyEllipticOn (closure (unitCubeOpen : Set Euclid3))
      rotatedSPDMatrix 2 8 := by
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds (by norm_num) (by norm_num) ?_ ?_
  · intro x hx ξ
    have hb := rotatedDiagCoeff_bounds_of_mem_closure hx
    let v : Euclid3 := orthMap orthRot01ᵀ ξ
    have hv_norm : ‖v‖ = ‖ξ‖ :=
      (orthEquiv orthRot01 orthRot01_transpose_mul_self).symm.norm_map ξ
    have hquad : (rotatedSPDMatrix x).toQuadraticForm' ξ =
        ∑ i : Fin 3, rotatedDiagCoeff i x * v i ^ 2 := by
      rw [← TauCeti.PDE.matrixBilinearForm_self, TauCeti.PDE.matrixBilinearForm_apply]
      change ξ.ofLp ⬝ᵥ ((orthRot01 * diagMatrix rotatedDiagCoeff x * orthRot01ᵀ) *ᵥ ξ.ofLp) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hv_eq : ∀ i : Fin 3, v.ofLp i = (orthRot01ᵀ *ᵥ ξ.ofLp) i := fun _ ↦ rfl
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagMatrix_mulVec_apply, hv_eq i]
      ring
    have hv_sq : ‖ξ‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
      rw [← hv_norm, EuclideanSpace.norm_sq_eq v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hquad, hv_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hb i).1 (sq_nonneg (v i))
  · intro x hx η ξ
    have hb := rotatedDiagCoeff_bounds_of_mem_closure hx
    let u : Euclid3 := orthMap orthRot01ᵀ η
    let v : Euclid3 := orthMap orthRot01ᵀ ξ
    let w : Euclid3 := WithLp.toLp 2 (fun i ↦ rotatedDiagCoeff i x * v i)
    have hu_norm : ‖u‖ = ‖η‖ :=
      (orthEquiv orthRot01 orthRot01_transpose_mul_self).symm.norm_map η
    have hv_norm : ‖v‖ = ‖ξ‖ :=
      (orthEquiv orthRot01 orthRot01_transpose_mul_self).symm.norm_map ξ
    have hdot : η.ofLp ⬝ᵥ (rotatedSPDMatrix x *ᵥ ξ.ofLp) = ⟪u, w⟫_ℝ := by
      change η.ofLp ⬝ᵥ ((orthRot01 * diagMatrix rotatedDiagCoeff x * orthRot01ᵀ) *ᵥ ξ.ofLp) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hu_eq : ∀ i : Fin 3, u.ofLp i = (orthRot01ᵀ *ᵥ η.ofLp) i := fun _ ↦ rfl
      have hv_eq : ∀ i : Fin 3, v.ofLp i = (orthRot01ᵀ *ᵥ ξ.ofLp) i := fun _ ↦ rfl
      simp only [star_trivial, dotProduct, w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagMatrix_mulVec_apply, hu_eq i, hv_eq i]
      ring
    have hw_norm : ‖w‖ ≤ 8 * ‖ξ‖ := by
      have hw_sq : ‖w‖ ^ 2 ≤ (8 * ‖ξ‖) ^ 2 := by
        rw [← hv_norm, mul_pow, EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq v,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [w, Real.norm_eq_abs, sq_abs]
        have hsq_le : rotatedDiagCoeff i x ^ 2 ≤ 8 ^ 2 := by nlinarith [(hb i).1, (hb i).2]
        calc
          (rotatedDiagCoeff i x * v.ofLp i) ^ 2 = rotatedDiagCoeff i x ^ 2 * v.ofLp i ^ 2 := by
            ring
          _ ≤ 8 ^ 2 * v.ofLp i ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      nlinarith [norm_nonneg w, norm_nonneg ξ]
    calc
      |η.ofLp ⬝ᵥ (rotatedSPDMatrix x *ᵥ ξ.ofLp)| = |⟪u, w⟫_ℝ| := by rw [hdot]
      _ ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
      _ = ‖η‖ * ‖w‖ := by rw [hu_norm]
      _ ≤ ‖η‖ * (8 * ‖ξ‖) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg η)
      _ = 8 * ‖η‖ * ‖ξ‖ := by ring

/-- `rotatedSPDMatrix` is uniformly elliptic on `unitCubeOpen` with constants `(2, 8)`. -/
theorem rotatedSPDMatrix_uniformlyEllipticOn :
    TauCeti.PDE.UniformlyEllipticOn (unitCubeOpen : Set Euclid3) rotatedSPDMatrix 2 8 :=
  rotatedSPDMatrix_uniformlyEllipticOn_closure.mono_set subset_closure

/-- `rotatedSPDMatrix x` is symmetric positive-definite at every point
`x ∈ closure unitCubeOpen`. -/
theorem rotatedSPDMatrix_posDef :
    ∀ x ∈ closure (unitCubeOpen : Set Euclid3), (rotatedSPDMatrix x).PosDef :=
  fun x hx ↦ rotatedSPDMatrix_uniformlyEllipticOn_closure.posDef hx (rotatedSPDMatrix_isSymm x)

/-- Essential boundedness of `rotatedSPDMatrix` on `(0, 1)³`. -/
theorem rotatedSPDMatrix_essBounded :
    IsEssBoundedMatrixCoeff unitCubeOpen rotatedSPDMatrix :=
  isEssBoundedMatrixCoeff_of_continuousOn unitCubeOpen_isBounded
    rotatedSPDMatrix_continuous.continuousOn

private def orthRot01AlgEquiv :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun A := orthRot01 * A * orthRot01ᵀ
  invFun B := orthRot01ᵀ * B * orthRot01
  left_inv A := by
    calc
      orthRot01ᵀ * (orthRot01 * A * orthRot01ᵀ) * orthRot01
        = (orthRot01ᵀ * orthRot01) * A * (orthRot01ᵀ * orthRot01) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [orthRot01_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    calc
      orthRot01 * (orthRot01ᵀ * B * orthRot01) * orthRot01ᵀ
        = (orthRot01 * orthRot01ᵀ) * B * (orthRot01 * orthRot01ᵀ) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [orthRot01_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    calc
      orthRot01 * (A * B) * orthRot01ᵀ
        = orthRot01 * A * (orthRot01ᵀ * orthRot01) * B * orthRot01ᵀ := by
            rw [orthRot01_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (orthRot01 * A * orthRot01ᵀ) * (orthRot01 * B * orthRot01ᵀ) := by
            simp only [Matrix.mul_assoc]
  map_add' A B := by
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      orthRot01_mul_transpose]

private theorem spectrum_real_diagMatrix_eq (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) (r : ℝ) :
    r ∈ spectrum ℝ (diagMatrix κ x) ↔ ∃ i : Fin 3, κ i x = r := by
  have hsub : algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) r - diagMatrix κ x =
      Matrix.diagonal (fun i ↦ r - κ i x) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [spectrum.mem_iff, hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    not_ne_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, eq_comm]

/-- Concrete intended-domain instantiation of Theorem 2.1 on `(0, 1)³` with the non-diagonal
uniformly elliptic SPD matrix conductivity `rotatedSPDMatrix`, yielding `sp(ℒ⁻¹ 𝒜) = [2, 8]`. -/
theorem spectrum_unitCube_rotatedSPDMatrix :
    spectrum ℂ (preconditionedMatrixOpC unitCubeOpen unitCubeOpen_isBounded
      rotatedSPDMatrix_essBounded) =
    algebraMap ℝ ℂ '' Icc (2 : ℝ) 8 := by
  rw [spectrum_preconditionedMatrixOpC_eq_convexHull_spectrum unitCubeOpen unitCubeOpen_isBounded
    unitCubeOpen_isConnected rotatedSPDMatrix_essBounded
    (fun x _ ↦ rotatedSPDMatrix_isSymm x) rotatedSPDMatrix_continuous.continuousOn]
  congr 1
  have hspec_pt : ∀ x : Euclid3,
      spectrum ℝ (rotatedSPDMatrix x) = spectrum ℝ (diagMatrix rotatedDiagCoeff x) := fun x ↦ by
    change spectrum ℝ (orthRot01AlgEquiv (diagMatrix rotatedDiagCoeff x)) =
      spectrum ℝ (diagMatrix rotatedDiagCoeff x)
    exact AlgEquiv.spectrum_eq orthRot01AlgEquiv (diagMatrix rotatedDiagCoeff x)
  have hspec_eq :
      {r : ℝ | ∃ x ∈ closure (unitCubeOpen : Set Euclid3), r ∈ spectrum ℝ (rotatedSPDMatrix x)} =
        ⋃ i : Fin 3, rotatedDiagCoeff i '' closure (unitCubeOpen : Set Euclid3) := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨x, hx, hr⟩
      rw [hspec_pt x] at hr
      obtain ⟨i, hi⟩ := (spectrum_real_diagMatrix_eq rotatedDiagCoeff x r).mp hr
      exact ⟨i, x, hx, hi⟩
    · rintro ⟨i, x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [hspec_pt x]
      exact (spectrum_real_diagMatrix_eq rotatedDiagCoeff x (rotatedDiagCoeff i x)).mpr ⟨i, rfl⟩
  rw [hspec_eq]
  let S : Set ℝ := ⋃ i : Fin 3, rotatedDiagCoeff i '' closure (unitCubeOpen : Set Euclid3)
  have hcl_comp : IsCompact (closure (unitCubeOpen : Set Euclid3)) :=
    unitCubeOpen_isBounded.isCompact_closure
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦
      hcl_comp.image_of_continuousOn (rotatedDiagCoeff_continuous i).continuousOn
  have hp0 : WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)) ∈ closure (unitCubeOpen : Set Euclid3) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ δ), fun i ↦ ?_, ?_⟩
    · change δ ∈ Ioo (0 : ℝ) 1
      exact ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    · rw [dist_eq_norm]
      have hle : ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 3 ↦ δ)‖ ≤ 2 * δ :=
        norm_euclid3_le_two_mul_of_coord_le _ hδ_pos.le fun i ↦ by
          simp [abs_of_nonneg hδ_pos.le]
      have h2δ : 2 * δ ≤ ε / 2 := by nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      linarith
  have hp1 : WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ closure (unitCubeOpen : Set Euclid3) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ 1 - δ), fun i ↦ ?_, ?_⟩
    · change 1 - δ ∈ Ioo (0 : ℝ) 1
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm]
      have hle : ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 3 ↦ 1 - δ)‖ ≤ 2 * δ :=
        norm_euclid3_le_two_mul_of_coord_le _ hδ_pos.le fun i ↦ by
          simp [abs_of_nonneg hδ_pos.le]
      have h2δ : 2 * δ ≤ ε / 2 := by nlinarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      linarith
  have h2_mem : (2 : ℝ) ∈ S :=
    mem_iUnion.mpr ⟨0, WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ)), hp0, by
      simp [rotatedDiagCoeff]⟩
  have h8_mem : (8 : ℝ) ∈ S :=
    mem_iUnion.mpr ⟨2, WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)), hp1, by
      simp [rotatedDiagCoeff]; norm_num⟩
  have hS_sub : S ⊆ Icc (2 : ℝ) 8 := by
    rintro _ ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩
    exact rotatedDiagCoeff_bounds_of_mem_closure hx i
  rw [convexHull_eq_Icc_of_isCompact_nonempty hS_comp ⟨2, h2_mem⟩]
  refine Subset.antisymm
    (Icc_subset_Icc (le_csInf ⟨2, h2_mem⟩ fun _ hy ↦ (hS_sub hy).1)
      (csSup_le ⟨8, h8_mem⟩ fun _ hy ↦ (hS_sub hy).2))
    (Icc_subset_Icc (csInf_le hS_comp.bddBelow h2_mem) (le_csSup hS_comp.bddAbove h8_mem))

end Papers.arxiv_2306_10604

end
