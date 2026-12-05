module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhi Chen, Weihao Sun, Yingzhen Li,
   Adrian Weller, "Scalable Infomin Learning", arXiv:2302.10701 (v1),
   https://arxiv.org/abs/2302.10701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10701.JointCCA
public import Papers.arxiv_2302_10701.SlicedIndependence

/-!
# Concrete Non-Degenerate Domain Witnesses

Intended-domain sanity checks and concrete non-degenerate random vector witnesses in
`EuclideanSpace ℝ (Fin 2)` for Yanzhi Chen, Weihao Sun, Yingzhen Li, and Adrian Weller,
*"Scalable Infomin Learning"* (`arXiv:2302.10701v1`):

1. **Independent 2D Rademacher Random Vectors (`radVecFst`, `radVecSnd`)**:
   Under the product probability measure `fairBoolMeasure.prod fairBoolMeasure` on `Bool × Bool`,
   the two-dimensional vectors `(rademacherBool p.1, -rademacherBool p.1)` and
   `(rademacherBool p.2, rademacherBool p.2)` are statistically independent and satisfy
   `slicedRenyiCorr radVecFst radVecSnd = 0` and `renyiMaxCorr radVecFst radVecSnd = 0`.
2. **Dependent 2D Rademacher Random Vector (`radVecDiag`)**:
   Under `fairBoolMeasure` on `Bool`, the diagonal Rademacher vector
   `(rademacherBool b, rademacherBool b)` satisfies `slicedRenyiCorr radVecDiag radVecDiag = 1`,
   `renyiMaxCorr radVecDiag radVecDiag = 1`, and `¬ (radVecDiag ⟂ᵢ[fairBoolMeasure] radVecDiag)`.
3. **Orthogonal Multi-Slice Separation Witness (`radVecMixed`, `radVecTarget`)**:
   Under `fairBoolMeasure.prod fairBoolMeasure`, `(rademacherBool p.1, rademacherBool p.2)` and
   `(rademacherBool p.2, rademacherBool p.2)` have zero correlation along the first coordinate
   slice `e₀` yet unit sliced Rényi correlation (`slicedRenyiCorr = 1`) detected along the
   second coordinate slice `e₁`, illustrating the necessity of multi-slice testing.

## Main declarations

* `Papers.arxiv_2302_10701.radProdMeasure`: uniform probability measure on `Bool × Bool`.
* `Papers.arxiv_2302_10701.radVecFst`, `Papers.arxiv_2302_10701.radVecSnd`: independent
  two-dimensional Rademacher random vectors.
* `Papers.arxiv_2302_10701.slicedRenyiCorr_radVecFst_radVecSnd_eq_zero`: vanishing of sliced
  Rényi correlation for independent 2D vectors.
* `Papers.arxiv_2302_10701.radVecDiag`,
  `Papers.arxiv_2302_10701.slicedRenyiCorr_radVecDiag_eq_one`,
  `Papers.arxiv_2302_10701.not_indepFun_radVecDiag`: extremal correlation `1` and non-independence
  for dependent 2D Rademacher vectors.
* `Papers.arxiv_2302_10701.radVecMixed`, `Papers.arxiv_2302_10701.radVecTarget`,
  `Papers.arxiv_2302_10701.slicedRenyiCorr_radVecMixed_radVecTarget_eq_one`: multi-slice
  dependence detection witness.

## Source correspondence

* `sections/methodology.tex` (Theorem 1, Eqs. (3)–(6)) and `sections/experiments.tex` (Eq. (9)):
  joint satisfiability and non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_10701

/-! ### 1. Independent 2D Rademacher Random Vectors -/

/-- Uniform product probability measure `fairBoolMeasure.prod fairBoolMeasure` on `Bool × Bool`. -/
@[expose] def radProdMeasure : Measure (Bool × Bool) :=
  fairBoolMeasure.prod fairBoolMeasure

/-- `radProdMeasure` is a probability measure on `Bool × Bool`. -/
scoped instance instIsProbabilityMeasureRadProdMeasure :
    IsProbabilityMeasure radProdMeasure :=
  Measure.prod.instIsProbabilityMeasure fairBoolMeasure fairBoolMeasure

/-- First two-dimensional Rademacher random vector `p ↦ (rademacherBool p.1, -rademacherBool p.1)`
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def radVecFst (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool p.1 else -rademacherBool p.1)

/-- Second two-dimensional Rademacher random vector
`p ↦ (rademacherBool p.2, rademacherBool p.2)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def radVecSnd (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool p.2 else rademacherBool p.2)

/-- `radVecFst` and `radVecSnd` are statistically independent under `radProdMeasure`. -/
theorem indepFun_radVecFst_radVecSnd :
    radVecFst ⟂ᵢ[radProdMeasure] radVecSnd := by
  let φ₁ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool b else -rademacherBool b)
  let φ₂ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool b else rademacherBool b)
  have hbase : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[radProdMeasure] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  exact hbase.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)

/-- The independent 2D Rademacher random vectors `radVecFst` and `radVecSnd` satisfy
`slicedRenyiCorr radVecFst radVecSnd radProdMeasure = 0`. -/
theorem slicedRenyiCorr_radVecFst_radVecSnd_eq_zero :
    slicedRenyiCorr radVecFst radVecSnd radProdMeasure = 0 :=
  (theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun
    (measurable_of_finite radVecFst).aemeasurable
    (measurable_of_finite radVecSnd).aemeasurable).mpr indepFun_radVecFst_radVecSnd

/-- The independent 2D Rademacher random vectors `radVecFst` and `radVecSnd` satisfy
`renyiMaxCorr radVecFst radVecSnd radProdMeasure = 0`. -/
theorem renyiMaxCorr_radVecFst_radVecSnd_eq_zero :
    renyiMaxCorr radVecFst radVecSnd radProdMeasure = 0 :=
  (renyiMaxCorr_eq_zero_iff_indepFun
    (measurable_of_finite radVecFst).aemeasurable
    (measurable_of_finite radVecSnd).aemeasurable).mpr indepFun_radVecFst_radVecSnd

/-! ### 2. Dependent 2D Rademacher Witness -/

/-- Diagonal two-dimensional Rademacher random vector
`b ↦ (rademacherBool b, rademacherBool b)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def radVecDiag (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool b else rademacherBool b)

/-- Inner product of the first standard basis vector `EuclideanSpace.single 0 1` with
`radVecDiag b` equals `rademacherBool b`. -/
theorem inner_single_zero_radVecDiag (b : Bool) :
    inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (radVecDiag b) =
      rademacherBool b := by
  rw [PiLp.inner_apply]
  simp [radVecDiag, EuclideanSpace.single, PiLp.single_apply]

/-- For the dependent diagonal 2D Rademacher vector `radVecDiag`, `slicedRenyiCorr` attains its
maximum value `1`. -/
theorem slicedRenyiCorr_radVecDiag_eq_one :
    slicedRenyiCorr radVecDiag radVecDiag fairBoolMeasure = 1 := by
  refine le_antisymm (slicedRenyiCorr_le_one radVecDiag radVecDiag) ?_
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hid_nc : IsNonconstant (id : ℝ → ℝ) := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp at h0 h1
    linarith
  have heq : (fun b : Bool ↦ (id : ℝ → ℝ) (inner ℝ θ₀ (radVecDiag b))) = rademacherBool := by
    ext b
    exact inner_single_zero_radVecDiag b
  have hmem : pearsonCorr (fun b ↦ (id : ℝ → ℝ) (inner ℝ θ₀ (radVecDiag b)))
      (fun b ↦ (id : ℝ → ℝ) (inner ℝ θ₀ (radVecDiag b))) fairBoolMeasure ∈
      slicedRenyiCorrSet radVecDiag radVecDiag fairBoolMeasure := by
    refine mem_slicedRenyiCorrSet_iff.mpr
      ⟨θ₀, θ₀, id, id, hθ₀, hθ₀, measurable_id, measurable_id, hid_nc, hid_nc, ?_, ?_, rfl⟩
    · rw [heq]
      exact memLp_rademacherBool
    · rw [heq]
      exact memLp_rademacherBool
  have hle := le_csSup (bddAbove_slicedRenyiCorrSet radVecDiag radVecDiag) hmem
  rw [heq, pearsonCorr_rademacherBool_self] at hle
  exact hle

/-- Because `slicedRenyiCorr radVecDiag radVecDiag fairBoolMeasure = 1 ≠ 0`, `radVecDiag` is not
statistically independent of itself under `fairBoolMeasure`. -/
theorem not_indepFun_radVecDiag :
    ¬ (radVecDiag ⟂ᵢ[fairBoolMeasure] radVecDiag) := by
  intro hind
  have h0 := (theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun
    (measurable_of_finite radVecDiag).aemeasurable
    (measurable_of_finite radVecDiag).aemeasurable).mpr hind
  rw [slicedRenyiCorr_radVecDiag_eq_one] at h0
  exact one_ne_zero h0

/-! ### 3. Multi-Slice Orthogonal Separation Witness -/

/-- Mixed two-dimensional Rademacher vector `p ↦ (rademacherBool p.1, rademacherBool p.2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def radVecMixed (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool p.1 else rademacherBool p.2)

/-- Target two-dimensional Rademacher vector `p ↦ (rademacherBool p.2, rademacherBool p.2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def radVecTarget (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then rademacherBool p.2 else rademacherBool p.2)

/-- Along the first basis slice `EuclideanSpace.single 0 1`, `radVecMixed` and `radVecTarget`
have zero Pearson correlation, whereas along the second basis slice `EuclideanSpace.single 1 1`
they coincide identically and yield
`slicedRenyiCorr radVecMixed radVecTarget radProdMeasure = 1`. -/
theorem slicedRenyiCorr_radVecMixed_radVecTarget_eq_one :
    slicedRenyiCorr radVecMixed radVecTarget radProdMeasure = 1 := by
  refine le_antisymm (slicedRenyiCorr_le_one radVecMixed radVecTarget) ?_
  let θ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hθ₁ : θ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 1 (1 : ℝ)).trans norm_one
  have hid_nc : IsNonconstant (id : ℝ → ℝ) := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp at h0 h1
    linarith
  have heq1 : (fun p : Bool × Bool ↦ (id : ℝ → ℝ) (inner ℝ θ₁ (radVecMixed p))) =
      fun p ↦ rademacherBool p.2 := by
    ext p
    rw [PiLp.inner_apply]
    simp [θ₁, radVecMixed, EuclideanSpace.single, PiLp.single_apply]
  have heq2 : (fun p : Bool × Bool ↦ (id : ℝ → ℝ) (inner ℝ θ₁ (radVecTarget p))) =
      fun p ↦ rademacherBool p.2 := by
    ext p
    rw [PiLp.inner_apply]
    simp [θ₁, radVecTarget, EuclideanSpace.single, PiLp.single_apply]
  have hmemLp : MemLp (fun p : Bool × Bool ↦ rademacherBool p.2) 2 radProdMeasure :=
    memLp_rademacherBool.comp_snd fairBoolMeasure
  have hvar : 0 < Var[fun p : Bool × Bool ↦ rademacherBool p.2; radProdMeasure] := by
    have hmap : Measure.map (Prod.snd : Bool × Bool → Bool) radProdMeasure = fairBoolMeasure :=
      measurePreserving_snd.map_eq
    change 0 < Var[rademacherBool ∘ Prod.snd; radProdMeasure]
    rw [← variance_map (measurable_of_finite rademacherBool).aemeasurable
      measurable_snd.aemeasurable, hmap]
    exact variance_rademacherBool_pos
  have hmem : pearsonCorr (fun p ↦ (id : ℝ → ℝ) (inner ℝ θ₁ (radVecMixed p)))
      (fun p ↦ (id : ℝ → ℝ) (inner ℝ θ₁ (radVecTarget p))) radProdMeasure ∈
      slicedRenyiCorrSet radVecMixed radVecTarget radProdMeasure := by
    refine mem_slicedRenyiCorrSet_iff.mpr
      ⟨θ₁, θ₁, id, id, hθ₁, hθ₁, measurable_id, measurable_id, hid_nc, hid_nc, ?_, ?_, rfl⟩
    · rwa [heq1]
    · rwa [heq2]
  have hle := le_csSup (bddAbove_slicedRenyiCorrSet radVecMixed radVecTarget) hmem
  rw [heq1, heq2, pearsonCorr_self hmemLp hvar] at hle
  exact hle

end Papers.arxiv_2302_10701
