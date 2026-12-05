module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderMorseGeometry
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Morse Analysis of Interior and 1-Leg Fold Strata (`arXiv:2301.09314v1`)

This module formalizes the second Fréchet derivative of `hookeEnergy`, chart transfer for
`spiderHookeEnergy`, the interior minimum analysis (Morse index `0`), and the 1-leg fold boundary
saddle analysis (Morse index `1`) from Section 2.5 Proposition 3 of Giorgi Khimshiashvili and Dirk
Siersma, *"Hooke and Coulomb Energy of Tripod Spiders"* (`arXiv:2301.09314v1`,
`Spider3Leg_Jan12.tex`, lines 233–265).

## Main declarations

- `Papers.arxiv_2301_09314.fderiv_fderiv_hookeEnergy`: exact second Fréchet derivative of
  `hookeEnergy A B C`.
- `Papers.arxiv_2301_09314.chart_morse_transfer`: chart-coordinate transfer for criticality,
  nondegeneracy, and Morse index of `spiderHookeEnergy`.
- `Papers.arxiv_2301_09314.interior_morse`,
  `Papers.arxiv_2301_09314.spiderHookeEnergy_centroid_morse`: exact classification and index-`0`
  nondegeneracy on the interior stratum.
- `Papers.arxiv_2301_09314.foldLeg1_morse`, `Papers.arxiv_2301_09314.foldLeg2_morse`,
  `Papers.arxiv_2301_09314.foldLeg3_morse`,
  `Papers.arxiv_2301_09314.spiderHookeEnergy_smoothBoundary_morse`: exact classification and
  index-`1` nondegeneracy on the 1-leg fold boundary strata.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 233–265, Proposition 3): centroid minimum (index 0)
  and smooth boundary saddle points (index 1) of $H \circ \pi$ on $\mathcal{C}$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2301_09314

/-! ### Section 1: 2D Hessian Helpers and Orientation Reflection Equivalence -/

section HessianHelpers

private lemma r_lt_R_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |a - b| < a + b := by
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

private noncomputable def orientReflectCLE (b : Bool) : Plane ≃L[ℝ] Plane :=
  { toFun := orientReflect b
    invFun := orientReflect b
    left_inv := orientReflect_orientReflect b
    right_inv := orientReflect_orientReflect b
    map_add' := orientReflect_add b
    map_smul' := orientReflect_smul b
    continuous_toFun := (contDiff_orientReflect b).continuous
    continuous_invFun := (contDiff_orientReflect b).continuous }

private lemma orientReflectCLE_apply (b : Bool) (v : Plane) :
    orientReflectCLE b v = orientReflect b v :=
  rfl

private lemma fderiv_orientReflect_isInvertible (b : Bool) (y : Plane) :
    (fderiv ℝ (orientReflect b) y).IsInvertible := by
  refine ⟨orientReflectCLE b, ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [show orientReflect b = (orientReflectCLE b).toContinuousLinearMap from
      funext fun z ↦ (orientReflectCLE_apply b z).symm,
    (orientReflectCLE b).toContinuousLinearMap.hasFDerivAt.fderiv]

private lemma plane_coord_eq (v : Plane) :
    v = v 0 • planeBasisVec0 + v 1 • planeBasisVec1 := by
  ext i
  fin_cases i <;> simp

/-- Exact second Fréchet derivative of `hookeEnergy A B C`:
$D^2 H(x)(v_1, v_2) = 6 \langle v_1, v_2 \rangle$. -/
theorem fderiv_fderiv_hookeEnergy (A B C x v₁ v₂ : Plane) :
    fderiv ℝ (fderiv ℝ (hookeEnergy A B C)) x v₁ v₂ = 6 * ⟪v₁, v₂⟫ := by
  have hfd : fderiv ℝ (hookeEnergy A B C) =
      fun y ↦ (6 : ℝ) • innerSL ℝ (y - centroid A B C) := by
    ext y w
    rw [(hasFDerivAt_hookeEnergy A B C y).fderiv]
  rw [hfd]
  have hlin : HasFDerivAt (fun y : Plane ↦ (6 : ℝ) • innerSL ℝ (y - centroid A B C))
      ((6 : ℝ) • innerSL ℝ) x := by
    have hsub : HasFDerivAt (fun y : Plane ↦ y - centroid A B C)
        (ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).sub_const (centroid A B C)
    have hinner : HasFDerivAt (fun u : Plane ↦ innerSL ℝ u)
        (innerSL ℝ) (x - centroid A B C) :=
      (innerSL ℝ).hasFDerivAt
    exact (hinner.comp x hsub).const_smul (6 : ℝ)
  rw [hlin.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rfl

private lemma indefinite_saddle_2d {g : Plane → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hcrit : fderiv ℝ g 0 = 0)
    (hdet : fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec0 *
        fderiv ℝ (fderiv ℝ g) 0 planeBasisVec1 planeBasisVec1 -
      (fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec1) ^ 2 < 0) :
    TauCeti.IsNondegenerateCriticalPoint g 0 ∧ TauCeti.morseIndex g 0 = 1 := by
  set H := fderiv ℝ (fderiv ℝ g) 0
  set a := H planeBasisVec0 planeBasisVec0
  set b := H planeBasisVec0 planeBasisVec1
  set c := H planeBasisVec1 planeBasisVec1
  have hsym : ∀ v w : Plane, H v w = H w v := hg.isSymmSndFDerivAt (by norm_num)
  have hform : ∀ v w : Plane,
      H v w = a * (v 0 * w 0) + b * (v 0 * w 1 + v 1 * w 0) + c * (v 1 * w 1) := by
    intro v w
    conv_lhs => rw [plane_coord_eq v, plane_coord_eq w]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hba : H planeBasisVec1 planeBasisVec0 = b := hsym planeBasisVec1 planeBasisVec0
    rw [hba]
    ring
  have hsep : H.toBilinForm.SeparatingLeft := by
    intro v hv
    have hv0 : a * v 0 + b * v 1 = 0 := by
      have h := hv planeBasisVec0
      simp only [ContinuousLinearMap.toBilinForm_apply] at h
      rw [hform] at h
      simpa using h
    have hv1 : b * v 0 + c * v 1 = 0 := by
      have h := hv planeBasisVec1
      simp only [ContinuousLinearMap.toBilinForm_apply] at h
      rw [hform] at h
      simpa using h
    have hdne : a * c - b ^ 2 ≠ 0 := hdet.ne
    have hx0 : (a * c - b ^ 2) * v 0 = 0 := by linear_combination c * hv0 - b * hv1
    have hx1 : (a * c - b ^ 2) * v 1 = 0 := by linear_combination a * hv1 - b * hv0
    have h0 : v 0 = 0 := (mul_eq_zero.mp hx0).resolve_left hdne
    have h1 : v 1 = 0 := (mul_eq_zero.mp hx1).resolve_left hdne
    ext i
    fin_cases i <;> assumption
  have hnd : TauCeti.IsNondegenerateCriticalPoint g 0 :=
    TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft.mpr ⟨hg, hcrit, hsep⟩
  have hsum := hnd.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
  rw [finrank_euclideanSpace_fin] at hsum
  have hQ : ∀ v : Plane,
      TauCeti.hessianQuadraticForm g 0 v =
        a * (v 0) ^ 2 + 2 * b * (v 0 * v 1) + c * (v 1) ^ 2 := fun v ↦ by
    rw [TauCeti.hessianQuadraticForm_apply]
    change H v v = _
    rw [hform v v]
    ring
  have hpos_ex : ∃ v : Plane, 0 < TauCeti.hessianQuadraticForm g 0 v := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · refine ⟨(-b) • planeBasisVec0 + a • planeBasisVec1, ?_⟩
      rw [hQ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec0_apply,
        planeBasisVec1_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add]
      nlinarith
    · have hb : b ≠ 0 := by
        intro hz
        rw [ha, hz] at hdet
        norm_num at hdet
      refine ⟨((1 - c) / (2 * b)) • planeBasisVec0 + planeBasisVec1, ?_⟩
      rw [hQ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec0_apply,
        planeBasisVec1_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add]
      rw [ha, zero_mul, zero_add, one_pow, mul_one,
        show 2 * b * ((1 - c) / (2 * b)) = 1 - c from by field_simp [hb]]
      linarith
    · refine ⟨planeBasisVec0, ?_⟩
      rw [hQ]
      simp [ha]
  have hneg_ex : ∃ v : Plane, TauCeti.hessianQuadraticForm g 0 v < 0 := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · refine ⟨planeBasisVec0, ?_⟩
      rw [hQ]
      simp [ha]
    · have hb : b ≠ 0 := by
        intro hz
        rw [ha, hz] at hdet
        norm_num at hdet
      refine ⟨((-1 - c) / (2 * b)) • planeBasisVec0 + planeBasisVec1, ?_⟩
      rw [hQ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec0_apply,
        planeBasisVec1_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add]
      rw [ha, zero_mul, zero_add, one_pow, mul_one,
        show 2 * b * ((-1 - c) / (2 * b)) = -1 - c from by field_simp [hb]]
      linarith
    · refine ⟨(-b) • planeBasisVec0 + a • planeBasisVec1, ?_⟩
      rw [hQ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec0_apply,
        planeBasisVec1_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add]
      nlinarith
  have hsigPos_ne : sigPos (TauCeti.hessianQuadraticForm g 0) ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hpos_ex
    have hle := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr h0 v
    linarith
  have hmorse_ne : TauCeti.morseIndex g 0 ≠ 0 := by
    intro h0
    rw [TauCeti.morseIndex_def] at h0
    obtain ⟨v, hv⟩ := hneg_ex
    have hge := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mpr h0 v
    linarith
  exact ⟨hnd, by omega⟩

end HessianHelpers

/-! ### Section 2: Chart Transfer and $C_3$ Rotation Bridge -/

section ChartTransfer

/-- Transfer criticality, nondegeneracy, and Morse index of `spiderHookeEnergy` to the chart
coordinate expression `hookeEnergy A B C ∘ gProj` for any chart in the smooth maximal atlas. -/
theorem chart_morse_transfer (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    {e : OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞
      (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃))
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} (hc : c ∈ e.source)
    {gProj : Plane → Plane}
    (hproj : EqOn (spiderProj ∘ (e.extend 𝓘(ℝ, Plane)).symm) gProj e.target) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    let y := e c
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ↔
      fderiv ℝ (hookeEnergy A B C ∘ gProj) y = 0) ∧
    (TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ↔
      TauCeti.IsNondegenerateCriticalPoint (hookeEnergy A B C ∘ gProj) y) ∧
    (mvfderiv 𝓘(ℝ, Plane) f c = 0 →
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c =
        TauCeti.morseIndex (hookeEnergy A B C ∘ gProj) y) := by
  intro f y
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) 1
      (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have he2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) 2
      (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have hext : e.extend 𝓘(ℝ, Plane) c = y := by
    simp [y]
  have hev : f ∘ (e.extend 𝓘(ℝ, Plane)).symm =ᶠ[𝓝 y] hookeEnergy A B C ∘ gProj := by
    refine Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.map_source hc)) ?_
    intro z hz
    simp only [Function.comp_def, f, spiderHookeEnergy_def]
    exact congrArg (hookeEnergy A B C) (hproj hz)
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.mem_criticalPoints,
      TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero he1 hc, hext, hev.fderiv_eq]
  · rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he2 hc, hext]
    exact ⟨fun h ↦ h.congr_of_eventuallyEq hev, fun h ↦ h.congr_of_eventuallyEq hev.symm⟩
  · intro hcrit
    have hf2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ) 2 f c :=
      (contMDiff_spiderHookeEnergy A B C a₁ b₁ a₂ b₂ a₃ b₃ c).of_le (by norm_num)
    rw [TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he2 hc hf2 hcrit, hext,
      TauCeti.morseIndex_congr_of_eventuallyEq hev]

end ChartTransfer

/-! ### Section 3: Interior Stratum Critical Points (Index 0) -/

section InteriorStratum

/-- On the interior stratum, a configuration is critical for `spiderHookeEnergy` if and only if
`c.X = centroid A B C`, in which case it is nondegenerate of Morse index `0`. -/
theorem interior_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (hint : IsInteriorConfig c) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ↔ c.X = centroid A B C) ∧
    (c.X = centroid A B C →
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 0) := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  have hint' := isInteriorConfig_iff.mp hint
  let s₁ := crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A))
  let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  let flip := xor s₁ (xor s₂ s₃)
  let e := interiorChart A B C h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
    h.a₃_pos.le h.b₃_pos.le s₁ s₂ s₃
  have hc_src : c ∈ e.source := by
    simp only [e, interiorChart_source, Set.mem_ofPred_eq]
    exact ⟨mul_crossSignBool_pos hint'.1, mul_crossSignBool_pos hint'.2.1,
      mul_crossSignBool_pos hint'.2.2⟩
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (interiorChart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) hc_src
    (spiderProj_comp_extend_symm_eqOn_interiorChart h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le
      h.b₂_pos.le h.a₃_pos.le h.b₃_pos.le s₁ s₂ s₃)
  have hec : orientReflect flip (e c) = c.X := by
    simp [e, flip]
  have hφ : ContDiffAt ℝ 2 (orientReflect flip) (e c) :=
    (contDiff_orientReflect flip).contDiffAt.of_le (by norm_num)
  have hinv : (fderiv ℝ (orientReflect flip) (e c)).IsInvertible :=
    fderiv_orientReflect_isInvertible flip (e c)
  have hf_diff : DifferentiableAt ℝ (hookeEnergy A B C) c.X :=
    (contDiff_hookeEnergy A B C).differentiable (by norm_num) c.X
  refine ⟨?_, ?_⟩
  · rw [htr.1, TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible (hec ▸ hf_diff) hinv, hec,
      fderiv_hookeEnergy_eq_zero_iff]
  · intro hcZ
    have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f := by
      rw [htr.1, TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible (hec ▸ hf_diff) hinv, hec,
        fderiv_hookeEnergy_eq_zero_iff]
      exact hcZ
    have hnd_pt : TauCeti.IsNondegenerateCriticalPoint
        (hookeEnergy A B C) (orientReflect flip (e c)) := by
      rw [hec, hcZ]
      exact hookeEnergy_isNondegenerateCriticalPoint_centroid A B C
    have hnd := htr.2.1.mpr (hnd_pt.comp hφ hinv)
    have hidx : TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 0 := by
      rw [htr.2.2 (TauCeti.mem_criticalPoints.mp hc_crit),
        TauCeti.morseIndex_comp (hec ▸ (contDiff_hookeEnergy A B C).contDiffAt.of_le (by norm_num))
          hφ (by rw [hec, hcZ, fderiv_hookeEnergy_eq_zero_iff]) hinv,
        hec, hcZ, hookeEnergy_morseIndex_centroid]
    exact ⟨hnd, hidx⟩

/-- Every configuration projecting to `centroid A B C` is a nondegenerate critical point of
`spiderHookeEnergy` with Morse index `0`. -/
theorem spiderHookeEnergy_centroid_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} (hcZ : c.X = centroid A B C) :
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) ∧
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c = 0 := by
  have hint : IsInteriorConfig c := by
    rw [isInteriorConfig_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hcr
      rcases boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P hcr with h1 | h1 <;>
        rw [hcZ] at h1 <;> linarith [h.centroid_A]
    · intro hcr
      rcases boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q hcr with h2 | h2 <;>
        rw [hcZ] at h2 <;> linarith [h.centroid_B]
    · intro hcr
      rcases boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R hcr with h3 | h3 <;>
        rw [hcZ] at h3 <;> linarith [h.centroid_C]
  have hm := interior_morse h c hint
  exact ⟨hm.1.mpr hcZ, hm.2 hcZ⟩

end InteriorStratum

/-! ### Section 4: 1-Leg Fold Stratum Critical Points (Saddles, Index 1) -/

section FoldStratum

private lemma foldLeg1_plane_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0) :
    let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
    let u₁ := a₁⁻¹ • (c.P - A)
    let ε₁ := decide (dist c.X A = |a₁ - b₁|)
    let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
    let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
    ∃ hu₁ : ‖u₁‖ = 1,
      let e := foldLeg1Chart A B C h.a₁_pos h.b₁_pos h.a₂_pos.le h.b₂_pos.le
        h.a₃_pos.le h.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃
      c ∈ e.source ∧
      (fderiv ℝ (hookeEnergy A B C ∘ foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)))
          (e c) = 0 ↔
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2) ∧
      (fderiv ℝ (hookeEnergy A B C ∘ foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)))
          (e c) = 0 →
        TauCeti.IsNondegenerateCriticalPoint
          (hookeEnergy A B C ∘ foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)))
          (e c) ∧
        TauCeti.morseIndex
          (hookeEnergy A B C ∘ foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)))
          (e c) = 1) := by
  classical
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  have hbnd := boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P h1
  let u₁ : Plane := a₁⁻¹ • (c.P - A)
  obtain ⟨hu₁, hPA, hdirs⟩ := fold_unit_dir_of_boundary h.a₁_pos h.b₁_pos c.dist_P_A c.dist_X_P hbnd
  let ε₁ : Bool := decide (dist c.X A = |a₁ - b₁|)
  let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  let flip := !(xor s₂ s₃)
  let u₂ := signBool ε₁ • u₁
  have hXP : c.X - c.P = b₁ • u₂ := by
    rcases hdirs with ⟨hadd, heq⟩ | ⟨hsub, heq⟩
    · have hne : dist c.X A ≠ |a₁ - b₁| := fun he ↦ by
        have : (a₁ - b₁) ^ 2 = (a₁ + b₁) ^ 2 := by rw [← sq_abs, ← he, hadd]
        nlinarith [h.a₁_pos, h.b₁_pos]
      simpa only [u₂, ε₁, decide_eq_false hne, signBool_false, one_smul] using heq
    · simpa only [u₂, ε₁, decide_eq_true hsub, signBool_true, neg_one_smul, smul_neg,
        ← neg_smul] using heq
  have hu₂ : ‖u₂‖ = 1 := by
    rw [show u₂ = signBool ε₁ • u₁ from rfl, norm_smul, Real.norm_eq_abs]
    cases ε₁
    · simp only [signBool_false, abs_one, one_mul]; exact hu₁
    · simp only [signBool_true, abs_neg, abs_one, one_mul]; exact hu₁
  have hc1 : 0 < ⟪c.P - A, u₁⟫ := by
    rw [hPA, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one]
    exact h.a₁_pos
  have hc2 : 0 < ⟪c.X - c.P, u₂⟫ := by
    rw [hXP, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
    exact h.b₁_pos
  let e := foldLeg1Chart A B C h.a₁_pos h.b₁_pos h.a₂_pos.le h.b₂_pos.le
    h.a₃_pos.le h.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃
  have hc_src : c ∈ e.source := by
    simp only [e, foldLeg1Chart_source, Set.mem_ofPred_eq]
    exact ⟨hc1, hc2, mul_crossSignBool_pos h2, mul_crossSignBool_pos h3⟩
  have hec0 : e c = 0 := by
    have hp0 : ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ = 0 := by
      rw [hPA, real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero]
    have hx0 : ⟪c.X - c.P, EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫ = 0 := by
      rw [hXP, show u₂ = signBool ε₁ • u₁ from rfl, real_inner_smul_left,
        EuclideanGeometry.inner_self_rot90, mul_zero]
    simp [e, foldLeg1Chart_apply, hp0, hx0]
  let φ := foldProj A u₁ u₂ a₁ b₁ flip
  have hφ0 : φ 0 = c.X := by
    have hinv := congrArg spiderProj (e.left_inv hc_src)
    rw [hec0, spiderProj_def, spiderProj_def,
      foldLeg1Chart_symm_X A B C h.a₁_pos h.b₁_pos h.a₂_pos.le h.b₂_pos.le
        h.a₃_pos.le h.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃ (hec0 ▸ e.map_source hc_src)] at hinv
    exact hinv
  have hφ_cont : ContDiffAt ℝ ∞ φ 0 := by
    have heq : φ = fun z ↦ circleArcPoint A u₁ a₁ ((proj0CLM.comp (orientReflectCLM flip)) z) +
        circleArcPoint 0 u₂ b₁ ((proj1CLM.comp (orientReflectCLM flip)) z) :=
      funext fun z ↦ by simp [φ, foldProj_eq_add]
    rw [heq]
    exact (contDiffAt_circleArc_coord A u₁ _ (by simpa using h.a₁_pos)).add
      (contDiffAt_circleArc_coord 0 u₂ _ (by simpa using h.b₁_pos))
  let g := hookeEnergy A B C ∘ φ
  have hg_cont : ContDiffAt ℝ 2 g 0 :=
    ((contDiff_hookeEnergy A B C).contDiffAt.comp 0 hφ_cont).of_le (by norm_num)
  have hZ_ne : centroid A B C ≠ A :=
    dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  set Z := centroid A B C
  set ρ := a₁ + signBool ε₁ * b₁
  have hρ_ne : ρ ≠ 0 := by
    rcases hε : ε₁ with _ | _
    · dsimp only [ρ]; rw [hε, signBool_false, one_mul]; linarith [h.a₁_pos, h.b₁_pos]
    · dsimp only [ρ]; rw [hε, signBool_true, neg_one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr h.a₁_ne_b₁
  have hcXA_eq : c.X - A = ρ • u₁ := by
    calc
      c.X - A = (c.X - c.P) + (c.P - A) := by abel
      _ = b₁ • (signBool ε₁ • u₁) + a₁ • u₁ := congrArg₂ (· + ·) hXP hPA
      _ = ρ • u₁ := by simp only [ρ]; module
  have hdφ0 : ∀ v : Plane,
      fderiv ℝ φ 0 v = (v 0 + signBool flip * signBool ε₁ * v 1) • EuclideanGeometry.rot90 u₁ :=
    fun v ↦ by
      rw [fderiv_foldProj_zero A u₁ u₂ h.a₁_pos h.b₁_pos flip v]
      simp only [u₂, EuclideanGeometry.rot90_smul]
      module
  have hdg0 : ∀ v : Plane,
      fderiv ℝ g 0 v =
        (6 * (v 0 + signBool flip * signBool ε₁ * v 1)) * ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ :=
    fun v ↦ by
      have hch := ((hasFDerivAt_hookeEnergy A B C (φ 0)).comp 0
        (hφ_cont.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [hch, ContinuousLinearMap.comp_apply, hdφ0, hφ0]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_right]
      ring
  have hcW : c.X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
    rw [← range_spiderProj_eq_threeHoleWorkspace h.a₁_pos.le h.b₁_pos.le h.a₂_pos.le h.b₂_pos.le
      h.a₃_pos.le h.b₃_pos.le h.a₁_ne_b₁ h.a₂_ne_b₂ h.a₃_ne_b₃]
    exact ⟨c, spiderProj_def c⟩
  have hcrit_iff_inner :
      fderiv ℝ g 0 = 0 ↔ ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ = 0 := by
    constructor
    · intro h0
      have hv := DFunLike.congr_fun h0 planeBasisVec0
      rw [hdg0] at hv
      simp only [planeBasisVec0_apply, ↓reduceIte, one_ne_zero, mul_zero, add_zero, mul_one,
        zero_apply] at hv
      exact (mul_eq_zero.mp hv).resolve_left (by norm_num)
    · intro hin
      ext v
      rw [hdg0, hin, mul_zero]
      simp
  have hinner_iff_sb :
      ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ = 0 ↔
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2 := by
    have hin_Z : ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ = -⟪Z - A, EuclideanGeometry.rot90 u₁⟫ := by
      rw [show c.X - Z = (c.X - A) - (Z - A) by abel, hcXA_eq, inner_sub_left,
        real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero, zero_sub]
    constructor
    · intro h0
      rw [hin_Z, neg_eq_zero] at h0
      have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu₁ (Z - A)
      rw [h0, zero_smul, add_zero] at hdec
      have hsq : ⟪Z - A, u₁⟫ ^ 2 = dist Z A ^ 2 := by
        calc
          ⟪Z - A, u₁⟫ ^ 2 = ‖⟪Z - A, u₁⟫ • u₁‖ ^ 2 := by
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu₁, one_pow, mul_one]
          _ = ‖Z - A‖ ^ 2 := by rw [← hdec]
          _ = dist Z A ^ 2 := by rw [dist_eq_norm]
      have hdpos : dist Z A ≠ 0 := dist_ne_zero.mpr hZ_ne
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have hu1_eq : u₁ = (dist Z A)⁻¹ • (Z - A) := by
          calc
            u₁ = (dist Z A)⁻¹ • (dist Z A • u₁) := by
              rw [smul_smul, inv_mul_cancel₀ hdpos, one_smul]
            _ = (dist Z A)⁻¹ • (Z - A) := by rw [← hpos, ← hdec]
        have hcX_eq : c.X = A + (ρ / dist Z A) • (Z - A) := by
          calc
            c.X = A + (c.X - A) := by abel
            _ = A + (ρ / dist Z A) • (Z - A) := by rw [hcXA_eq, hu1_eq, smul_smul, div_eq_mul_inv]
        rcases hε : ε₁ with _ | _
        · left
          simpa [smoothBoundaryPoint_def, circleRayPoint_def, ρ, hε] using hcX_eq
        · rcases le_or_gt b₁ a₁ with hba | hab
          · right; left
            have habs : |a₁ - b₁| = a₁ - b₁ := abs_of_nonneg (sub_nonneg.mpr hba)
            simpa [smoothBoundaryPoint_def, circleRayPoint_def, ρ, hε, habs,
              ← sub_eq_add_neg] using hcX_eq
          · right; right
            have habs : |a₁ - b₁| = -(a₁ - b₁) := abs_of_neg (sub_neg.mpr hab)
            have hneg_eq : ρ = -|a₁ - b₁| := by simp [ρ, hε, habs]; ring
            rw [hneg_eq, neg_div, neg_smul, ← sub_eq_add_neg] at hcX_eq
            simpa [smoothBoundaryPoint_def, circleOppRayPoint_def] using hcX_eq
      · have hu1_eq : u₁ = -(dist Z A)⁻¹ • (Z - A) := by
          calc
            u₁ = -(dist Z A)⁻¹ • (-(dist Z A) • u₁) := by
              rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hdpos, one_smul]
            _ = -(dist Z A)⁻¹ • (Z - A) := by rw [← hneg, ← hdec]
        have hcX_eq : c.X = A - (ρ / dist Z A) • (Z - A) := by
          calc
            c.X = A + (c.X - A) := by abel
            _ = A - (ρ / dist Z A) • (Z - A) := by
              rw [hcXA_eq, hu1_eq, smul_smul, show ρ * -(dist Z A)⁻¹ = -(ρ / dist Z A) by ring,
                neg_smul, ← sub_eq_add_neg]
        rcases hε : ε₁ with _ | _
        · exfalso
          have hopp : c.X = circleOppRayPoint A Z (a₁ + b₁) := by
            simpa [circleOppRayPoint_def, ρ, hε] using hcX_eq
          exact h.outer_opp_A_notMem (hopp ▸ hcW)
        · rcases le_or_gt b₁ a₁ with hba | hab
          · right; right
            have habs : |a₁ - b₁| = a₁ - b₁ := abs_of_nonneg (sub_nonneg.mpr hba)
            simpa [smoothBoundaryPoint_def, circleOppRayPoint_def, ρ, hε, habs,
              ← sub_eq_add_neg] using hcX_eq
          · right; left
            have habs : |a₁ - b₁| = -(a₁ - b₁) := abs_of_neg (sub_neg.mpr hab)
            have hneg_eq : ρ = -|a₁ - b₁| := by simp [ρ, hε, habs]; ring
            rw [hneg_eq, neg_div, neg_smul, sub_neg_eq_add] at hcX_eq
            simpa [smoothBoundaryPoint_def, circleRayPoint_def] using hcX_eq
    · intro hs
      have hZA_col : ∃ t : ℝ, t ≠ 0 ∧ c.X - A = t • (Z - A) := by
        have hdne : dist Z A ≠ 0 := dist_ne_zero.mpr hZ_ne
        have hRpos : 0 < a₁ + b₁ := add_pos h.a₁_pos h.b₁_pos
        have hrpos : 0 < |a₁ - b₁| := abs_pos.mpr (sub_ne_zero.mpr h.a₁_ne_b₁)
        rcases hs with hs0 | hs1 | hs2
        · refine ⟨(a₁ + b₁) / dist Z A, div_ne_zero hRpos.ne' hdne, ?_⟩
          rw [hs0]; simp [smoothBoundaryPoint_def, circleRayPoint_def, Z]
        · refine ⟨|a₁ - b₁| / dist Z A, div_ne_zero hrpos.ne' hdne, ?_⟩
          rw [hs1]; simp [smoothBoundaryPoint_def, circleRayPoint_def, Z]
        · refine ⟨-(|a₁ - b₁| / dist Z A), neg_ne_zero.mpr (div_ne_zero hrpos.ne' hdne), ?_⟩
          rw [hs2]; simp [smoothBoundaryPoint_def, circleOppRayPoint_def, Z, neg_smul]
      obtain ⟨t, ht, hXA_t⟩ := hZA_col
      have hZA_u : Z - A = (t⁻¹ * ρ) • u₁ := by
        calc
          Z - A = t⁻¹ • (t • (Z - A)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = t⁻¹ • (c.X - A) := by rw [hXA_t]
          _ = (t⁻¹ * ρ) • u₁ := by rw [hcXA_eq, smul_smul]
      rw [hin_Z, hZA_u, real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero,
        neg_zero]
  refine ⟨hu₁, hc_src, ?_, ?_⟩
  · change fderiv ℝ g (e c) = 0 ↔ _
    rw [hec0]
    exact hcrit_iff_inner.trans hinner_iff_sb
  · intro hcrit
    change fderiv ℝ g (e c) = 0 at hcrit
    rw [hec0] at hcrit
    change TauCeti.IsNondegenerateCriticalPoint g (e c) ∧ TauCeti.morseIndex g (e c) = 1
    rw [hec0]
    have hsb : c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ∨
        c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2 :=
      (hcrit_iff_inner.trans hinner_iff_sb).mp hcrit
    have hin_rot : ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ = 0 := hcrit_iff_inner.mp hcrit
    have hZA_rot : ⟪Z - A, EuclideanGeometry.rot90 u₁⟫ = 0 := by
      have hin_Z : ⟪c.X - Z, EuclideanGeometry.rot90 u₁⟫ =
          -⟪Z - A, EuclideanGeometry.rot90 u₁⟫ := by
        rw [show c.X - Z = (c.X - A) - (Z - A) by abel, hcXA_eq, inner_sub_left,
          real_inner_smul_left, EuclideanGeometry.inner_self_rot90, mul_zero, zero_sub]
      linarith
    set α := ⟪c.X - Z, u₁⟫
    have hhess : ∀ v w : Plane,
        fderiv ℝ (fderiv ℝ g) 0 v w =
          6 * ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ +
            6 * ⟪c.X - Z, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := fun v w ↦ by
      rw [TauCeti.fderiv_fderiv_comp_apply
        ((contDiff_hookeEnergy A B C).contDiffAt.of_le (by norm_num))
        (hφ_cont.of_le (by norm_num)) v w, hφ0, fderiv_fderiv_hookeEnergy,
        (hasFDerivAt_hookeEnergy A B C c.X).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Z]
    have hu₁' : ‖u₁‖ = 1 := hu₁
    have ha_h : fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec0 = 6 - 6 * a₁⁻¹ * α := by
      rw [hhess, hdφ0, fderiv_fderiv_foldProj_zero A u₁ u₂ h.a₁_pos h.b₁_pos flip]
      simp only [planeBasisVec0_apply, ↓reduceIte, one_ne_zero, mul_zero, add_zero, one_mul,
        zero_mul, zero_smul, sub_zero, one_smul, real_inner_self_eq_norm_sq,
        EuclideanGeometry.norm_rot90, hu₁', one_pow, mul_one, inner_smul_right]
      dsimp only [α]
      ring
    have hb_h : fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec1 =
        6 * (signBool flip * signBool ε₁) := by
      rw [hhess, hdφ0, hdφ0, fderiv_fderiv_foldProj_zero A u₁ u₂ h.a₁_pos h.b₁_pos flip]
      simp only [planeBasisVec0_apply, planeBasisVec1_apply, ↓reduceIte, one_ne_zero, mul_zero,
        add_zero, zero_add, mul_one, zero_mul, zero_smul, sub_zero, one_smul,
        inner_smul_right, real_inner_self_eq_norm_sq, EuclideanGeometry.norm_rot90,
        hu₁', one_pow]
      ring
    have hc_h : fderiv ℝ (fderiv ℝ g) 0 planeBasisVec1 planeBasisVec1 =
        6 - 6 * signBool ε₁ * b₁⁻¹ * α := by
      rw [hhess, hdφ0, fderiv_fderiv_foldProj_zero A u₁ u₂ h.a₁_pos h.b₁_pos flip]
      simp only [planeBasisVec1_apply, ↓reduceIte, one_ne_zero, mul_zero, zero_add, one_mul,
        mul_one, zero_mul, neg_zero, zero_smul, zero_sub, u₂, smul_smul, inner_neg_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanGeometry.norm_rot90,
        conj_trivial, hu₁', one_pow]
      have hsf := signBool_sq flip
      have hse := signBool_sq ε₁
      dsimp only [α]
      rw [show signBool flip * signBool ε₁ * (signBool flip * signBool ε₁) = 1 from by
        linear_combination (signBool ε₁) ^ 2 * hsf + hse]
      ring
    have hdet_eq :
        fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec0 *
          fderiv ℝ (fderiv ℝ g) 0 planeBasisVec1 planeBasisVec1 -
          (fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec1) ^ 2 =
          (36 / (a₁ * b₁)) * (signBool ε₁ * α * (α - ρ)) := by
      rw [ha_h, hb_h, hc_h]
      have ha₁ : a₁ ≠ 0 := h.a₁_pos.ne'
      have hb₁ : b₁ ≠ 0 := h.b₁_pos.ne'
      dsimp only [ρ]
      field_simp
      rcases Bool.eq_false_or_eq_true flip with hf | hf <;>
        rcases Bool.eq_false_or_eq_true ε₁ with he | he <;>
        simp [hf, he] <;> ring
    have hα_sub : α - ρ = -⟪Z - A, u₁⟫ := by
      have hdiff : c.X - Z = ρ • u₁ - (Z - A) := by rw [← hcXA_eq]; abel
      dsimp only [α]
      rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, one_pow,
        mul_one]
      ring
    have hsign_prod : signBool ε₁ * α * (α - ρ) < 0 := by
      rcases hε : ε₁ with _ | _
      · have hcX0 : c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 := by
          rcases hsb with h0 | h1 | h2
          · exact h0
          · exfalso
            have hlt := h.inner_ray_A_strict.1
            have hdA : dist c.X A = a₁ + b₁ := by
              by_contra hne
              simp only [ε₁, decide_eq_false_iff_not] at hε
              rcases hbnd with h' | h'
              · exact absurd h' hε
              · exact hne h'
            rw [h1] at hdA
            simp [smoothBoundaryPoint_def] at hdA
            linarith [r_lt_R_of_pos h.a₁_pos h.b₁_pos]
          · exfalso
            have hlt := h.inner_opp_A_strict.1
            have hdA : dist c.X A = a₁ + b₁ := by
              by_contra hne
              simp only [ε₁, decide_eq_false_iff_not] at hε
              rcases hbnd with h' | h'
              · exact absurd h' hε
              · exact hne h'
            rw [h2] at hdA
            simp [smoothBoundaryPoint_def] at hdA
            linarith [r_lt_R_of_pos h.a₁_pos h.b₁_pos]
        have hXA_r : c.X - A = ((a₁ + b₁) / dist Z A) • (Z - A) := by
          rw [hcX0]; simp [smoothBoundaryPoint_def, circleRayPoint_def, Z]
        have hρ_eq : ρ = a₁ + b₁ := by simp [ρ, hε]
        have hRpos : 0 < a₁ + b₁ := add_pos h.a₁_pos h.b₁_pos
        have hu1_eq : u₁ = (dist Z A)⁻¹ • (Z - A) := by
          calc
            u₁ = (a₁ + b₁)⁻¹ • ((a₁ + b₁) • u₁) := by
              rw [smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
            _ = (a₁ + b₁)⁻¹ • (c.X - A) := by rw [hcXA_eq, hρ_eq]
            _ = (dist Z A)⁻¹ • (Z - A) := by
              rw [hXA_r, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hRpos.ne',
                one_mul]
        have hZ_in : ⟪Z - A, u₁⟫ = dist Z A := by
          rw [hu1_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm,
            dist_comm Z A]
          field_simp [dist_ne_zero.mpr hZ_ne]
        have hα_pos : 0 < α := by linarith [h.centroid_A.2]
        have hα_sub_neg : α - ρ < 0 := by
          rw [hα_sub, hZ_in]
          exact neg_lt_zero.mpr (dist_pos.mpr hZ_ne)
        simp only [signBool_false, one_mul]
        exact mul_neg_of_pos_of_neg hα_pos hα_sub_neg
      · have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu₁ (Z - A)
        rw [hZA_rot, zero_smul, add_zero] at hdec
        have hsq : (α - ρ) ^ 2 = dist Z A ^ 2 := by
          rw [hα_sub, neg_sq]
          calc
            ⟪Z - A, u₁⟫ ^ 2 = ‖⟪Z - A, u₁⟫ • u₁‖ ^ 2 := by
              rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu₁, one_pow, mul_one]
            _ = ‖Z - A‖ ^ 2 := by rw [← hdec]
            _ = dist Z A ^ 2 := by rw [dist_eq_norm]
        have hρ_sq : ρ ^ 2 < (α - ρ) ^ 2 := by
          rw [hsq]
          have hρ_eq : ρ = a₁ - b₁ := by simp [ρ, hε]; ring
          rw [hρ_eq, ← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (a₁ - b₁), h.centroid_A.1]) h.centroid_A.1
        have hpos_prod : 0 < α * (α - ρ) := by
          have habs_lt : |ρ| < |α - ρ| := sq_lt_sq.mp hρ_sq
          have hmul_le : |ρ * (α - ρ)| < (α - ρ) ^ 2 := by
            rw [abs_mul, ← sq_abs (α - ρ), sq]
            exact mul_lt_mul_of_pos_right habs_lt (lt_of_le_of_lt (abs_nonneg _) habs_lt)
          have h1 : -(α - ρ) ^ 2 < ρ * (α - ρ) := (abs_lt.mp hmul_le).1
          nlinarith
        simp only [signBool_true]
        linarith
    have hdet :
        fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec0 *
          fderiv ℝ (fderiv ℝ g) 0 planeBasisVec1 planeBasisVec1 -
          (fderiv ℝ (fderiv ℝ g) 0 planeBasisVec0 planeBasisVec1) ^ 2 < 0 := by
      rw [hdet_eq]
      exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (mul_pos h.a₁_pos h.b₁_pos)) hsign_prod
    exact indefinite_saddle_2d hg_cont hcrit hdet

/-- Classification and Morse index `1` on the leg-1 fold stratum. -/
theorem foldLeg1_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ↔
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2) ∧
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f →
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 1) := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  obtain ⟨hu₁, hc_src, hcrit_iff, hnd_idx⟩ := foldLeg1_plane_morse h c h1 h2 h3
  let u₁ := a₁⁻¹ • (c.P - A)
  let ε₁ := decide (dist c.X A = |a₁ - b₁|)
  let s₂ := crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (foldLeg1Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ ε₁ s₂ s₃) hc_src
    (spiderProj_comp_extend_symm_eqOn_foldLeg1Chart h.a₁_pos h.b₁_pos h.a₂_pos.le h.b₂_pos.le
      h.a₃_pos.le h.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃)
  refine ⟨htr.1.trans hcrit_iff, fun hc ↦ ?_⟩
  obtain ⟨hnd_p, hidx_p⟩ := hnd_idx (htr.1.mp hc)
  exact ⟨htr.2.1.mpr hnd_p, (htr.2.2 (TauCeti.mem_criticalPoints.mp hc)).trans hidx_p⟩

/-- Classification and Morse index `1` on the leg-2 fold stratum. -/
theorem foldLeg2_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ↔
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 3 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 4 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 5) ∧
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f →
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 1) := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  let : Nonempty (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) := ⟨rotateConfig c⟩
  obtain ⟨hu₁, hc_src, hcrit_iff, hnd_idx⟩ := foldLeg1_plane_morse h.rotate (rotateConfig c)
    (by simpa [rotateConfig_X, rotateConfig_P] using h2)
    (by simpa [rotateConfig_X, rotateConfig_Q] using h3)
    (by simpa [rotateConfig_X, rotateConfig_R] using h1)
  let u₁ := a₂⁻¹ • ((rotateConfig c).P - B)
  let ε₁ := decide (dist (rotateConfig c).X B = |a₂ - b₂|)
  let s₂ := crossSignBool (EuclideanGeometry.planarCross ((rotateConfig c).X - C)
    ((rotateConfig c).Q - C))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross ((rotateConfig c).X - A)
    ((rotateConfig c).R - A))
  let e₀ := foldLeg1Chart B C A h.rotate.a₁_pos h.rotate.b₁_pos h.rotate.a₂_pos.le
    h.rotate.b₂_pos.le h.rotate.a₃_pos.le h.rotate.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃
  have hproj : EqOn (spiderProj ∘ ((rotateChart e₀).extend 𝓘(ℝ, Plane)).symm)
      (foldProj B u₁ (signBool ε₁ • u₁) a₂ b₂ (!(xor s₂ s₃))) (rotateChart e₀).target := by
    rw [spiderProj_comp_extend_symm_rotateChart, rotateChart_target]
    exact spiderProj_comp_extend_symm_eqOn_foldLeg1Chart h.rotate.a₁_pos h.rotate.b₁_pos
      h.rotate.a₂_pos.le h.rotate.b₂_pos.le h.rotate.a₃_pos.le h.rotate.b₃_pos.le
      u₁ hu₁ ε₁ s₂ s₃
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (rotateChart_foldLeg1Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃ u₁ hu₁ ε₁ s₂ s₃)
    (by simpa only [rotateChart_source, Set.mem_preimage] using hc_src) hproj
  have hrot_fun :
      hookeEnergy B C A ∘ foldProj B u₁ (signBool ε₁ • u₁) a₂ b₂ (!(xor s₂ s₃)) =
        hookeEnergy A B C ∘ foldProj B u₁ (signBool ε₁ • u₁) a₂ b₂ (!(xor s₂ s₃)) :=
    funext fun x ↦ hookeEnergy_rotate A B C _
  have hZ : centroid B C A = centroid A B C := by
    simp only [centroid_def]; congr 1; abel
  have hsb : ((rotateConfig c).X = smoothBoundaryPoint B C A a₂ b₂ a₃ b₃ a₁ b₁ 0 ∨
      (rotateConfig c).X = smoothBoundaryPoint B C A a₂ b₂ a₃ b₃ a₁ b₁ 1 ∨
      (rotateConfig c).X = smoothBoundaryPoint B C A a₂ b₂ a₃ b₃ a₁ b₁ 2) ↔
      (c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 3 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 4 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 5) := by
    simp [smoothBoundaryPoint_def, hZ, rotateConfig_X]
  rw [rotateChart_apply] at htr
  dsimp only [u₁, ε₁, s₂, s₃] at htr hrot_fun
  rw [hrot_fun, hsb] at hcrit_iff
  rw [hrot_fun] at hnd_idx
  refine ⟨htr.1.trans hcrit_iff, fun hc ↦ ?_⟩
  obtain ⟨hnd_p, hidx_p⟩ := hnd_idx (htr.1.mp hc)
  exact ⟨htr.2.1.mpr hnd_p, (htr.2.2 (TauCeti.mem_criticalPoints.mp hc)).trans hidx_p⟩

/-- Classification and Morse index `1` on the leg-3 fold stratum. -/
theorem foldLeg3_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0)
    (h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0)
    (h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0) :
    let f := spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
      (a₃ := a₃) (b₃ := b₃)
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f ↔
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 6 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 7 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 8) ∧
    (c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) f →
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane) f c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane) f c = 1) := by
  intro f
  let : Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) := ⟨c⟩
  let : Nonempty (SpiderConfiguration C A B a₃ b₃ a₁ b₁ a₂ b₂) :=
    ⟨rotateConfig (rotateConfig c)⟩
  obtain ⟨hu₁, hc_src, hcrit_iff, hnd_idx⟩ :=
    foldLeg1_plane_morse h.rotate.rotate (rotateConfig (rotateConfig c))
      (by simpa [rotateConfig_X, rotateConfig_P] using h3)
      (by simpa [rotateConfig_X, rotateConfig_Q] using h1)
      (by simpa [rotateConfig_X, rotateConfig_R] using h2)
  let u₁ := a₃⁻¹ • ((rotateConfig (rotateConfig c)).P - C)
  let ε₁ := decide (dist (rotateConfig (rotateConfig c)).X C = |a₃ - b₃|)
  let s₂ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig (rotateConfig c)).X - A) ((rotateConfig (rotateConfig c)).Q - A))
  let s₃ := crossSignBool (EuclideanGeometry.planarCross
    ((rotateConfig (rotateConfig c)).X - B) ((rotateConfig (rotateConfig c)).R - B))
  let e₀ := foldLeg1Chart C A B h.rotate.rotate.a₁_pos h.rotate.rotate.b₁_pos
    h.rotate.rotate.a₂_pos.le h.rotate.rotate.b₂_pos.le h.rotate.rotate.a₃_pos.le
    h.rotate.rotate.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃
  have hproj : EqOn (spiderProj ∘ ((rotateChart (rotateChart e₀)).extend 𝓘(ℝ, Plane)).symm)
      (foldProj C u₁ (signBool ε₁ • u₁) a₃ b₃ (!(xor s₂ s₃)))
      (rotateChart (rotateChart e₀)).target := by
    rw [spiderProj_comp_extend_symm_rotateChart, spiderProj_comp_extend_symm_rotateChart,
      rotateChart_target, rotateChart_target]
    exact spiderProj_comp_extend_symm_eqOn_foldLeg1Chart h.rotate.rotate.a₁_pos
      h.rotate.rotate.b₁_pos h.rotate.rotate.a₂_pos.le h.rotate.rotate.b₂_pos.le
      h.rotate.rotate.a₃_pos.le h.rotate.rotate.b₃_pos.le u₁ hu₁ ε₁ s₂ s₃
  have htr := chart_morse_transfer A B C a₁ b₁ a₂ b₂ a₃ b₃
    (rotateChart_rotateChart_foldLeg1Chart_mem_maximalAtlas A B C a₁ b₁ a₂ b₂ a₃ b₃
      u₁ hu₁ ε₁ s₂ s₃)
    (by simpa only [rotateChart_source, Set.mem_preimage] using hc_src) hproj
  have hrot_fun :
      hookeEnergy C A B ∘ foldProj C u₁ (signBool ε₁ • u₁) a₃ b₃ (!(xor s₂ s₃)) =
        hookeEnergy A B C ∘ foldProj C u₁ (signBool ε₁ • u₁) a₃ b₃ (!(xor s₂ s₃)) :=
    funext fun x ↦ by
      dsimp only [Function.comp_def]
      rw [hookeEnergy_rotate B C A, hookeEnergy_rotate A B C]
  have hZ : centroid C A B = centroid A B C := by
    simp only [centroid_def]; congr 1; abel
  have hsb : ((rotateConfig (rotateConfig c)).X = smoothBoundaryPoint C A B a₃ b₃ a₁ b₁ a₂ b₂ 0 ∨
      (rotateConfig (rotateConfig c)).X = smoothBoundaryPoint C A B a₃ b₃ a₁ b₁ a₂ b₂ 1 ∨
      (rotateConfig (rotateConfig c)).X = smoothBoundaryPoint C A B a₃ b₃ a₁ b₁ a₂ b₂ 2) ↔
      (c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 6 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 7 ∨
      c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 8) := by
    simp [smoothBoundaryPoint_def, hZ, rotateConfig_X]
  rw [rotateChart_apply, rotateChart_apply] at htr
  dsimp only [u₁, ε₁, s₂, s₃] at htr hrot_fun
  rw [hrot_fun, hsb] at hcrit_iff
  rw [hrot_fun] at hnd_idx
  refine ⟨htr.1.trans hcrit_iff, fun hc ↦ ?_⟩
  obtain ⟨hnd_p, hidx_p⟩ := hnd_idx (htr.1.mp hc)
  exact ⟨htr.2.1.mpr hnd_p, (htr.2.2 (TauCeti.mem_criticalPoints.mp hc)).trans hidx_p⟩

private lemma smoothBoundary_index_cases {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 9) :
    let X := smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i
    ((dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) → i = 0 ∨ i = 1 ∨ i = 2) ∧
    ((dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) → i = 3 ∨ i = 4 ∨ i = 5) ∧
    ((dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) → i = 6 ∨ i = 7 ∨ i = 8) := by
  have h0 := h.outer_ray_A_strict
  have h1 := h.inner_ray_A_strict
  have h2 := h.inner_opp_A_strict
  have h3 := h.rotate.outer_ray_A_strict
  have h4 := h.rotate.inner_ray_A_strict
  have h5 := h.rotate.inner_opp_A_strict
  have h6 := h.rotate.rotate.outer_ray_A_strict
  have h7 := h.rotate.rotate.inner_ray_A_strict
  have h8 := h.rotate.rotate.inner_opp_A_strict
  have hc1 : centroid B C A = centroid A B C := by simp only [centroid_def]; congr 1; abel
  have hc2 : centroid C A B = centroid A B C := by simp only [centroid_def]; congr 1; abel
  rw [hc1] at h3 h4 h5
  rw [hc2] at h6 h7 h8
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 0 =
        circleRayPoint A (centroid A B C) (a₁ + b₁) := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun _ ↦ Or.inl rfl,
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h0.2.1, h0.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h0.2.2.2.1, h0.2.2.2.2]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 =
        circleRayPoint A (centroid A B C) |a₁ - b₁| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h1.2.1, h1.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h1.2.2.2.1, h1.2.2.2.2]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2 =
        circleOppRayPoint A (centroid A B C) |a₁ - b₁| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun _ ↦ Or.inr (Or.inr rfl),
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h2.2.1, h2.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h2.2.2.2.1, h2.2.2.2.2]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 3 =
        circleRayPoint B (centroid A B C) (a₂ + b₂) := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h3.2.2.2.1, h3.2.2.2.2],
      fun _ ↦ Or.inl rfl,
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h3.2.1, h3.2.2.1]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 4 =
        circleRayPoint B (centroid A B C) |a₂ - b₂| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h4.2.2.2.1, h4.2.2.2.2],
      fun _ ↦ Or.inr (Or.inl rfl),
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h4.2.1, h4.2.2.1]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 5 =
        circleOppRayPoint B (centroid A B C) |a₂ - b₂| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h5.2.2.2.1, h5.2.2.2.2],
      fun _ ↦ Or.inr (Or.inr rfl),
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h5.2.1, h5.2.2.1]⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 6 =
        circleRayPoint C (centroid A B C) (a₃ + b₃) := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h6.2.1, h6.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h6.2.2.2.1, h6.2.2.2.2],
      fun _ ↦ Or.inl rfl⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 7 =
        circleRayPoint C (centroid A B C) |a₃ - b₃| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h7.2.1, h7.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h7.2.2.2.1, h7.2.2.2.2],
      fun _ ↦ Or.inr (Or.inl rfl)⟩
  · have hX : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 8 =
        circleOppRayPoint C (centroid A B C) |a₃ - b₃| := by simp [smoothBoundaryPoint_def]
    dsimp only; rw [hX]
    exact ⟨fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h8.2.1, h8.2.2.1],
      fun h' ↦ by exfalso; rcases h' with h' | h' <;> linarith [h8.2.2.2.1, h8.2.2.2.2],
      fun _ ↦ Or.inr (Or.inr rfl)⟩

/-- Every configuration projecting to one of the 9 smooth boundary points is a nondegenerate
critical point of `spiderHookeEnergy` with Morse index `1`. -/
theorem spiderHookeEnergy_smoothBoundary_morse {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} {i : Fin 9}
    (hci : c.X = smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i) :
    c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) ∧
      TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c ∧
      TauCeti.manifoldMorseIndex 𝓘(ℝ, Plane)
        (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
          (a₃ := a₃) (b₃ := b₃)) c = 1 := by
  have hst := smoothBoundaryPoint_stratum h i
  rw [← hci] at hst
  rcases hst with ⟨hA, ⟨hBl, hBh⟩, ⟨hCl, hCh⟩⟩ | ⟨hB, ⟨hCl, hCh⟩, ⟨hAl, hAh⟩⟩ |
      ⟨hC, ⟨hAl, hAh⟩, ⟨hBl, hBh⟩⟩
  · have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) = 0 := by
      by_contra hnz
      have hs := annulus_strict_of_planarCross_ne_zero c.dist_P_A c.dist_X_P hnz
      rcases hA with hA' | hA' <;> linarith
    have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q hz with h' | h' <;> linarith
    have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R hz with h' | h' <;> linarith
    have hm := foldLeg1_morse h c h1 h2 h3
    have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) _ := hm.1.mpr (by
      rcases (smoothBoundary_index_cases h i).1 (hci ▸ hA) with rfl | rfl | rfl
      · exact Or.inl hci
      · exact Or.inr (Or.inl hci)
      · exact Or.inr (Or.inr hci))
    exact ⟨hc_crit, hm.2 hc_crit⟩
  · have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) = 0 := by
      by_contra hnz
      have hs := annulus_strict_of_planarCross_ne_zero c.dist_Q_B c.dist_X_Q hnz
      rcases hB with hB' | hB' <;> linarith
    have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_R_C c.dist_X_R hz with h' | h' <;> linarith
    have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P hz with h' | h' <;> linarith
    have hm := foldLeg2_morse h c h1 h2 h3
    have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) _ := hm.1.mpr (by
      rcases (smoothBoundary_index_cases h i).2.1 (hci ▸ hB) with rfl | rfl | rfl
      · exact Or.inl hci
      · exact Or.inr (Or.inl hci)
      · exact Or.inr (Or.inr hci))
    exact ⟨hc_crit, hm.2 hc_crit⟩
  · have h3 : EuclideanGeometry.planarCross (c.X - C) (c.R - C) = 0 := by
      by_contra hnz
      have hs := annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R hnz
      rcases hC with hC' | hC' <;> linarith
    have h1 : EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_P_A c.dist_X_P hz with h' | h' <;> linarith
    have h2 : EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0 := fun hz ↦ by
      rcases boundary_of_planarCross_eq_zero c.dist_Q_B c.dist_X_Q hz with h' | h' <;> linarith
    have hm := foldLeg3_morse h c h1 h2 h3
    have hc_crit : c ∈ TauCeti.criticalPoints 𝓘(ℝ, Plane) _ := hm.1.mpr (by
      rcases (smoothBoundary_index_cases h i).2.2 (hci ▸ hC) with rfl | rfl | rfl
      · exact Or.inl hci
      · exact Or.inr (Or.inl hci)
      · exact Or.inr (Or.inr hci))
    exact ⟨hc_crit, hm.2 hc_crit⟩

end FoldStratum

end Papers.arxiv_2301_09314
