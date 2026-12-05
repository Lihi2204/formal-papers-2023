module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Hauch, Claudia Redenbach,
   "Mathematical morphology on directional data", arXiv:2311.10639 (v1),
   https://arxiv.org/abs/2311.10639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10639.MultiscaleMorphology

import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Pseudo Morphological Multi-Scale Operators for Directional Images

Formalization of Section 4.2 and Section 5.2 of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms,
building on the directional multi-scale structuring functions and truncated rotations in
`Papers.arxiv_2311_10639.MultiscaleMorphology`.

## Main declarations

* **Depth-level and explicit $\mathcal{S}^2$-valued multi-scale directional operators**:
  `multiscaleErosionDepth`, `multiscaleDilationDepth`, `dirMultiscaleErosion`,
  `dirMultiscaleDilation`, `dirMultiscaleOpening`, `dirMultiscaleClosing`,
  `dirMultiscaleGradient`, `dirMultiscaleShockFilter`, `dirMultiscaleGradient_bounds`,
  `dirMultiscaleShockFilter_depth_sandwich`, `dirMultiscaleOperators_const`.
* **Morphological lattice, duality, scale-monotonicity, and semigroup laws**: $[0, 1]$-boundedness,
  $h$-adjunction (`multiscaleDilationDepth_adjunction`, `dirMultiscaleDilation_adjunction`),
  $h$-idempotence, five-term $h$-ordering chain (`multiscaleOperators_order_chain`), antipodal
  $h$-duality, scale monotonicity, and continuous full-space semigroup laws on $\mathbb{R}^q$
  (`multiscaleDilationDepth_comp_univ`, `multiscaleErosionDepth_comp_univ`).
* **Small-scale integer-grid identity**: `multiscaleDepth_eq_self_on_intGrid` and
  `dirMultiscale_eq_self_on_intGrid` for `0 ≤ t ≤ 1 / π` (including `t = 1 / 10`).

## Source correspondence

* Section 4.2 (`templateArxiv.tex`, lines 924--945): `multiscaleErosionDepth`,
  `multiscaleDilationDepth`, `dirMultiscaleErosion`, `dirMultiscaleDilation`,
  `dirMultiscaleOpening`, `dirMultiscaleClosing`, `dirMultiscaleGradient`,
  `dirMultiscaleShockFilter`, `dirMultiscaleGradient_bounds`,
  `dirMultiscaleShockFilter_depth_sandwich`, `dirMultiscaleOperators_const`,
  `multiscaleDilationDepth_adjunction`, `multiscaleOperators_order_chain`,
  `multiscaleDilationDepth_comp_univ`, `multiscaleErosionDepth_comp_univ`.
* Section 5.2 (`templateArxiv.tex`, lines 1143--1245, Figure 6(a)):
  `multiscaleDepth_eq_self_on_intGrid`, `dirMultiscale_eq_self_on_intGrid`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_10639

/-! ### 4. Pseudo Morphological Multi-Scale Operators & Section 5.2 Small-Scale Identity -/

/-- Depth-level multi-scale directional erosion
`sInf ((fun j ↦ D_μ^{proj}(I j - b_t(j - i))) '' E)` on `E : Set (EuclideanSpace ℝ (Fin q))`
for `2 ≤ d`. -/
@[expose] noncomputable def multiscaleErosionDepth {d q : ℕ} (hd : 2 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sInf ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i))) '' E)

/-- Definitional unfolding of `multiscaleErosionDepth`. -/
theorem multiscaleErosionDepth_def {d q : ℕ} (hd : 2 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleErosionDepth hd E μ t I i =
      sInf ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i))) '' E) := by rfl

/-- Depth-level multi-scale directional dilation
`sSup ((fun j ↦ D_μ^{proj}(I j + b_t(j - i))) '' E)` on `E : Set (EuclideanSpace ℝ (Fin q))`
for `2 ≤ d`. -/
@[expose] noncomputable def multiscaleDilationDepth {d q : ℕ} (hd : 2 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sSup ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E)

/-- Definitional unfolding of `multiscaleDilationDepth`. -/
theorem multiscaleDilationDepth_def {d q : ℕ} (hd : 2 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleDilationDepth hd E μ t I i =
      sSup ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E) := by rfl

/-- Lexicographic tie-breaking code `(D_μ^{proj}(y), rotatedLongitude R y)` for multi-scale
erosion on `UnitSphere 3`. -/
@[expose] noncomputable def msEroCode (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (y : UnitSphere 3) : ℝ ×ₗ ℝ :=
  toLex (angularProjDepth μ y, longitude (soSphereAct R y))

/-- Definitional unfolding of `msEroCode`. -/
theorem msEroCode_def (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (y : UnitSphere 3) :
    msEroCode μ R y = toLex (angularProjDepth μ y, longitude (soSphereAct R y)) := rfl

/-- Lexicographic tie-breaking code `(-D_μ^{proj}(y), rotatedLongitude R y)` for multi-scale
dilation on `UnitSphere 3`. -/
@[expose] noncomputable def msDilCode (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (y : UnitSphere 3) : ℝ ×ₗ ℝ :=
  toLex (-angularProjDepth μ y, longitude (soSphereAct R y))

/-- Definitional unfolding of `msDilCode`. -/
theorem msDilCode_def (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (y : UnitSphere 3) :
    msDilCode μ R y = toLex (-angularProjDepth μ y, longitude (soSphereAct R y)) := rfl

/-- Explicit `UnitSphere 3`-valued multi-scale directional erosion `ε_{b_t}(I)(i)` on a finite
domain `E : Finset (EuclideanSpace ℝ (Fin q))`, minimizing `angularProjDepth μ` over the rotated
candidates `I(j) - b_t(j - i)` (`j ∈ E`) and breaking depth ties by smallest rotated longitude
`longitude (soSphereAct R ·)`. -/
@[expose] noncomputable def dirMultiscaleErosion {q : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    UnitSphere 3 :=
  @dite _ E.Nonempty (Classical.propDecidable _)
    (fun hE ↦ dirRotMinus (by decide) μ
      (I (Classical.choose (Finset.exists_mem_eq_inf' hE
        (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))))) t
      (Classical.choose (Finset.exists_mem_eq_inf' hE
        (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))) - i))
    (fun _ ↦ I i)

/-- Definitional unfolding of `dirMultiscaleErosion`. -/
theorem dirMultiscaleErosion_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    dirMultiscaleErosion E μ R t I i =
      @dite _ E.Nonempty (Classical.propDecidable _)
        (fun hE ↦ dirRotMinus (by decide) μ
          (I (Classical.choose (Finset.exists_mem_eq_inf' hE
            (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))))) t
          (Classical.choose (Finset.exists_mem_eq_inf' hE
            (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))) - i))
        (fun _ ↦ I i) := rfl

/-- Explicit `UnitSphere 3`-valued multi-scale directional dilation `δ_{b_t}(I)(i)` on a finite
domain `E : Finset (EuclideanSpace ℝ (Fin q))`, maximizing `angularProjDepth μ` over the rotated
candidates `I(j) + b_t(j - i)` (`j ∈ E`) and breaking depth ties by smallest rotated longitude
`longitude (soSphereAct R ·)`. -/
@[expose] noncomputable def dirMultiscaleDilation {q : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    UnitSphere 3 :=
  @dite _ E.Nonempty (Classical.propDecidable _)
    (fun hE ↦ dirRotPlus (by decide) μ
      (I (Classical.choose (Finset.exists_mem_eq_inf' hE
        (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))))) t
      (Classical.choose (Finset.exists_mem_eq_inf' hE
        (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))) - i))
    (fun _ ↦ I i)

/-- Definitional unfolding of `dirMultiscaleDilation`. -/
theorem dirMultiscaleDilation_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    dirMultiscaleDilation E μ R t I i =
      @dite _ E.Nonempty (Classical.propDecidable _)
        (fun hE ↦ dirRotPlus (by decide) μ
          (I (Classical.choose (Finset.exists_mem_eq_inf' hE
            (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))))) t
          (Classical.choose (Finset.exists_mem_eq_inf' hE
            (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))) - i))
        (fun _ ↦ I i) := rfl

/-- Multi-scale directional opening `γ_{b_t}(I) = δ_{b_t}(ε_{b_t}(I))`. -/
@[expose] noncomputable def dirMultiscaleOpening {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) :
    EuclideanSpace ℝ (Fin q) → UnitSphere 3 :=
  dirMultiscaleDilation E μ R t (dirMultiscaleErosion E μ R t I)

/-- Multi-scale directional closing `φ_{b_t}(I) = ε_{b_t}(δ_{b_t}(I))`. -/
@[expose] noncomputable def dirMultiscaleClosing {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) :
    EuclideanSpace ℝ (Fin q) → UnitSphere 3 :=
  dirMultiscaleErosion E μ R t (dirMultiscaleDilation E μ R t I)

/-- Multi-scale directional morphological gradient
`g_{D_μ^{proj}, b_t}(I)(i) = D_μ^{proj}(δ_{b_t}(I)(i)) - D_μ^{proj}(ε_{b_t}(I)(i))`. -/
@[expose] noncomputable def dirMultiscaleGradient {q : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) : ℝ :=
  angularProjDepth μ (dirMultiscaleDilation E μ R t I i) -
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i)

/-- Definitional unfolding of `dirMultiscaleGradient`. -/
theorem dirMultiscaleGradient_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    dirMultiscaleGradient E μ R t I i =
      angularProjDepth μ (dirMultiscaleDilation E μ R t I i) -
        angularProjDepth μ (dirMultiscaleErosion E μ R t I i) := rfl

/-- Multi-scale directional shock filter `sf_{D_μ^{proj}, b_t}(I)(i)`, eroding where the
multi-scale morphological Laplacian is negative, dilating where positive, and preserving `I i`
where zero. -/
@[expose] noncomputable def dirMultiscaleShockFilter {q : ℕ}
    (E : Finset (EuclideanSpace ℝ (Fin q))) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    UnitSphere 3 :=
  let Δ := (angularProjDepth μ (dirMultiscaleDilation E μ R t I i) - angularProjDepth μ (I i)) -
    (angularProjDepth μ (I i) - angularProjDepth μ (dirMultiscaleErosion E μ R t I i))
  if Δ < 0 then dirMultiscaleErosion E μ R t I i
  else if 0 < Δ then dirMultiscaleDilation E μ R t I i
  else I i

/-- Definitional unfolding of `dirMultiscaleShockFilter`. -/
theorem dirMultiscaleShockFilter_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    dirMultiscaleShockFilter E μ R t I i =
      let Δ := (angularProjDepth μ (dirMultiscaleDilation E μ R t I i) - angularProjDepth μ (I i)) -
        (angularProjDepth μ (I i) - angularProjDepth μ (dirMultiscaleErosion E μ R t I i))
      if Δ < 0 then dirMultiscaleErosion E μ R t I i
      else if 0 < Δ then dirMultiscaleDilation E μ R t I i
      else I i := rfl

/-- Definitional unfolding of `dirMultiscaleOpening`. -/
theorem dirMultiscaleOpening_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) :
    dirMultiscaleOpening E μ R t I =
      dirMultiscaleDilation E μ R t (dirMultiscaleErosion E μ R t I) := by rfl

/-- Definitional unfolding of `dirMultiscaleClosing`. -/
theorem dirMultiscaleClosing_def {q : ℕ} (E : Finset (EuclideanSpace ℝ (Fin q)))
    (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) :
    dirMultiscaleClosing E μ R t I =
      dirMultiscaleErosion E μ R t (dirMultiscaleDilation E μ R t I) := by rfl

/-- Candidate selection for `dirMultiscaleErosion` when `E.Nonempty`. -/
theorem dirMultiscaleErosion_mem {q : ℕ} {E : Finset (EuclideanSpace ℝ (Fin q))}
    (hE : E.Nonempty) (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    ∃ j ∈ E, dirMultiscaleErosion E μ R t I i = dirRotMinus (by decide) μ (I j) t (j - i) := by
  have hdef : dirMultiscaleErosion E μ R t I i =
      dirRotMinus (by decide) μ
        (I (Classical.choose (Finset.exists_mem_eq_inf' hE
          (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))))) t
        (Classical.choose (Finset.exists_mem_eq_inf' hE
          (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)))) - i) := by
    rw [dirMultiscaleErosion_def, dite_eq_left hE]
  obtain ⟨hj, _⟩ := Classical.choose_spec
    (Finset.exists_mem_eq_inf' hE
      (fun j ↦ msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i))))
  exact ⟨_, hj, hdef⟩

/-- Candidate selection for `dirMultiscaleDilation` when `E.Nonempty`. -/
theorem dirMultiscaleDilation_mem {q : ℕ} {E : Finset (EuclideanSpace ℝ (Fin q))}
    (hE : E.Nonempty) (μ : UnitSphere 3) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    ∃ j ∈ E, dirMultiscaleDilation E μ R t I i = dirRotPlus (by decide) μ (I j) t (j - i) := by
  have hdef : dirMultiscaleDilation E μ R t I i =
      dirRotPlus (by decide) μ
        (I (Classical.choose (Finset.exists_mem_eq_inf' hE
          (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))))) t
        (Classical.choose (Finset.exists_mem_eq_inf' hE
          (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)))) - i) := by
    rw [dirMultiscaleDilation_def, dite_eq_left hE]
  obtain ⟨hj, _⟩ := Classical.choose_spec
    (Finset.exists_mem_eq_inf' hE
      (fun j ↦ msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i))))
  exact ⟨_, hj, hdef⟩

private theorem msEroCode_dirMultiscaleErosion_le {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i j : EuclideanSpace ℝ (Fin q)}
    (hj : j ∈ E) :
    msEroCode μ R (dirMultiscaleErosion E μ R t I i) ≤
      msEroCode μ R (dirRotMinus (by decide) μ (I j) t (j - i)) := by
  have hE : E.Nonempty := ⟨j, hj⟩
  let f : EuclideanSpace ℝ (Fin q) → ℝ ×ₗ ℝ :=
    fun k ↦ msEroCode μ R (dirRotMinus (by decide) μ (I k) t (k - i))
  have hex := Finset.exists_mem_eq_inf' hE f
  have hdef : dirMultiscaleErosion E μ R t I i =
      dirRotMinus (by decide) μ (I (Classical.choose hex)) t (Classical.choose hex - i) := by
    rw [dirMultiscaleErosion_def, dite_eq_left hE]
  have hval : E.inf' hE f = f (Classical.choose hex) := (Classical.choose_spec hex).2
  change msEroCode μ R (dirMultiscaleErosion E μ R t I i) ≤ f j
  rw [hdef]
  change f (Classical.choose hex) ≤ f j
  rw [← hval]
  exact Finset.inf'_le f hj

private theorem msDilCode_dirMultiscaleDilation_le {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q))
    {j : EuclideanSpace ℝ (Fin q)} (hj : j ∈ E) :
    msDilCode μ R (dirMultiscaleDilation E μ R t I i) ≤
      msDilCode μ R (dirRotPlus (by decide) μ (I j) t (j - i)) := by
  have hE : E.Nonempty := ⟨j, hj⟩
  let f : EuclideanSpace ℝ (Fin q) → ℝ ×ₗ ℝ :=
    fun k ↦ msDilCode μ R (dirRotPlus (by decide) μ (I k) t (k - i))
  have hex := Finset.exists_mem_eq_inf' hE f
  have hdef : dirMultiscaleDilation E μ R t I i =
      dirRotPlus (by decide) μ (I (Classical.choose hex)) t (Classical.choose hex - i) := by
    rw [dirMultiscaleDilation_def, dite_eq_left hE]
  have hval : E.inf' hE f = f (Classical.choose hex) := (Classical.choose_spec hex).2
  change msDilCode μ R (dirMultiscaleDilation E μ R t I i) ≤ f j
  rw [hdef]
  change f (Classical.choose hex) ≤ f j
  rw [← hval]
  exact Finset.inf'_le f hj

/-- Depth minimality of `dirMultiscaleErosion` over every candidate `j ∈ E`. -/
theorem angularProjDepth_dirMultiscaleErosion_le {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i j : EuclideanSpace ℝ (Fin q)}
    (hj : j ∈ E) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
      angularProjDepth μ (dirRotMinus (by decide) μ (I j) t (j - i)) :=
  Prod.Lex.monotone_fst _ _ (msEroCode_dirMultiscaleErosion_le μ R t I hj)

/-- Depth maximality of `dirMultiscaleDilation` over every candidate `j ∈ E`. -/
theorem le_angularProjDepth_dirMultiscaleDilation {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i j : EuclideanSpace ℝ (Fin q)}
    (hj : j ∈ E) :
    angularProjDepth μ (dirRotPlus (by decide) μ (I j) t (j - i)) ≤
      angularProjDepth μ (dirMultiscaleDilation E μ R t I i) := by
  have hfst : -angularProjDepth μ (dirMultiscaleDilation E μ R t I i) ≤
      -angularProjDepth μ (dirRotPlus (by decide) μ (I j) t (j - i)) :=
    Prod.Lex.monotone_fst _ _ (msDilCode_dirMultiscaleDilation_le μ R t I i hj)
  linarith

/-- Tie-breaking longitude optimality for `dirMultiscaleErosion`. -/
theorem longitude_dirMultiscaleErosion_le {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i j : EuclideanSpace ℝ (Fin q)}
    (hj : j ∈ E)
    (heq : angularProjDepth μ (dirRotMinus (by decide) μ (I j) t (j - i)) =
      angularProjDepth μ (dirMultiscaleErosion E μ R t I i)) :
    longitude (soSphereAct R (dirMultiscaleErosion E μ R t I i)) ≤
      longitude (soSphereAct R (dirRotMinus (by decide) μ (I j) t (j - i))) := by
  have hle := msEroCode_dirMultiscaleErosion_le μ R t I (i := i) hj
  rw [msEroCode, msEroCode, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨_, hlon⟩
  · linarith
  · exact hlon

/-- Tie-breaking longitude optimality for `dirMultiscaleDilation`. -/
theorem longitude_dirMultiscaleDilation_le {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i j : EuclideanSpace ℝ (Fin q)}
    (hj : j ∈ E)
    (heq : angularProjDepth μ (dirRotPlus (by decide) μ (I j) t (j - i)) =
      angularProjDepth μ (dirMultiscaleDilation E μ R t I i)) :
    longitude (soSphereAct R (dirMultiscaleDilation E μ R t I i)) ≤
      longitude (soSphereAct R (dirRotPlus (by decide) μ (I j) t (j - i))) := by
  have hle := msDilCode_dirMultiscaleDilation_le μ R t I i hj
  rw [msDilCode, msDilCode, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨_, hlon⟩
  · linarith
  · exact hlon

/-- Exact implicit multi-scale erosion depth identity:
`D_μ^{proj}(ε_{b_t}(I)(i)) = inf_{j ∈ E} D_μ^{proj}(I(j) - b_t(j - i))`. -/
theorem angularProjDepth_dirMultiscaleErosion {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i) =
      multiscaleErosionDepth (by decide) (E : Set _) μ t I i := by
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := dirMultiscaleErosion_mem hE μ R t I i
  rw [multiscaleErosionDepth_def]
  have hne : ((fun j ↦ angularProjDepth μ (dirRotMinus (by decide) μ (I j) t (j - i))) ''
      (E : Set (EuclideanSpace ℝ (Fin q)))).Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hbdd : BddBelow
      ((fun j ↦ angularProjDepth μ (dirRotMinus (by decide) μ (I j) t (j - i))) ''
        (E : Set (EuclideanSpace ℝ (Fin q)))) :=
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨j, hj, rfl⟩; exact angularProjDepth_dirMultiscaleErosion_le μ R t I hj
  · rw [hj₀_eq]; exact csInf_le hbdd ⟨j₀, hj₀, rfl⟩

/-- Exact implicit multi-scale dilation depth identity:
`D_μ^{proj}(δ_{b_t}(I)(i)) = sup_{j ∈ E} D_μ^{proj}(I(j) + b_t(j - i))`. -/
theorem angularProjDepth_dirMultiscaleDilation {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (dirMultiscaleDilation E μ R t I i) =
      multiscaleDilationDepth (by decide) (E : Set _) μ t I i := by
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := dirMultiscaleDilation_mem hE μ R t I i
  rw [multiscaleDilationDepth_def]
  have hne : ((fun j ↦ angularProjDepth μ (dirRotPlus (by decide) μ (I j) t (j - i))) ''
      (E : Set (EuclideanSpace ℝ (Fin q)))).Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hbdd : BddAbove
      ((fun j ↦ angularProjDepth μ (dirRotPlus (by decide) μ (I j) t (j - i))) ''
        (E : Set (EuclideanSpace ℝ (Fin q)))) :=
    ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one _ _⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [hj₀_eq]; exact le_csSup hbdd ⟨j₀, hj₀, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩; exact le_angularProjDepth_dirMultiscaleDilation μ R t I hj

/-- Boundedness in `[0, 1]` and $h$-extensivity / anti-extensivity for `multiscaleErosionDepth` and
`multiscaleDilationDepth` at `i ∈ E`. -/
theorem multiscaleErosion_dilation_bounds {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    0 ≤ multiscaleErosionDepth hd E μ t I i ∧
      multiscaleErosionDepth hd E μ t I i ≤ angularProjDepth μ (I i) ∧
      angularProjDepth μ (I i) ≤ multiscaleDilationDepth hd E μ t I i ∧
      multiscaleDilationDepth hd E μ t I i ≤ 1 := by
  have hne_ero : ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i))) '' E).Nonempty :=
    ⟨_, i, hi, rfl⟩
  have hbdd_ero : BddBelow
      ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i))) '' E) :=
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
  have hne_dil : ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E).Nonempty :=
    ⟨_, i, hi, rfl⟩
  have hbdd_dil : BddAbove
      ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E) :=
    ⟨1, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one _ _⟩
  have h0_ero : 0 ≤ multiscaleErosionDepth hd E μ t I i := by
    rw [multiscaleErosionDepth_def]
    refine le_csInf hne_ero ?_
    rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg _ _
  have hero_le : multiscaleErosionDepth hd E μ t I i ≤ angularProjDepth μ (I i) := by
    rw [multiscaleErosionDepth_def]
    have hmem : angularProjDepth μ (I i) ∈
        (fun j ↦ angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i))) '' E := by
      refine ⟨i, hi, ?_⟩
      dsimp only; rw [sub_self, (dirRot_zero hd μ (I i) t).2.1]
    exact csInf_le hbdd_ero hmem
  have hle_dil : angularProjDepth μ (I i) ≤ multiscaleDilationDepth hd E μ t I i := by
    rw [multiscaleDilationDepth_def]
    have hmem : angularProjDepth μ (I i) ∈
        (fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E := by
      refine ⟨i, hi, ?_⟩
      dsimp only; rw [sub_self, (dirRot_zero hd μ (I i) t).1]
    exact le_csSup hbdd_dil hmem
  have hdil_1 : multiscaleDilationDepth hd E μ t I i ≤ 1 := by
    rw [multiscaleDilationDepth_def]
    refine csSup_le hne_dil ?_
    rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_le_one _ _
  exact ⟨h0_ero, hero_le, hle_dil, hdil_1⟩

/-- Pointwise depth-level adjunction helper on spherical distances:
`D_μ(I j + b_t(j - i)) ≤ D_μ(J i) ↔ D_μ(I j) ≤ D_μ(J i - b_t(i - j))`. -/
private theorem angularProjDepth_dirRotPlus_le_iff_le_dirRotMinus {d q : ℕ} (hd : 2 ≤ d)
    (μ x y : UnitSphere d) (t : ℝ) (u : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (dirRotPlus hd μ x t u) ≤ angularProjDepth μ y ↔
      angularProjDepth μ x ≤ angularProjDepth μ (dirRotMinus hd μ y t (-u)) := by
  rw [angularProjDepth_le_iff_sphericalDist_le, angularProjDepth_le_iff_sphericalDist_le,
    sphericalDist_dirRotPlus, sphericalDist_dirRotMinus, alphaPlus_def, alphaMinus_def]
  have hsym : multiscaleAngle t (-u) = multiscaleAngle t u :=
    isSymmetricFun_iff.mp (isSymmetricFun_multiscaleAngle (q := q) t) u
  rw [hsym]
  set θx := Metric.sphericalDist 1 μ x
  set θy := Metric.sphericalDist 1 μ y
  set α := multiscaleAngle t u
  have hθy_pi : θy ≤ Real.pi := by
    change Metric.sphericalDist 1 μ y ≤ Real.pi
    simpa using sphericalDist_le_mul_pi zero_le_one μ y
  have hθx_nn : 0 ≤ θx := sphericalDist_nonneg zero_le_one μ x
  constructor <;> intro h
  · rcases le_or_gt α θy with ha2 | ha2
    · rw [min_eq_left ha2]
      rcases le_or_gt α (Real.pi - θx) with ha1 | ha1
      · rw [min_eq_left ha1] at h; linarith
      · linarith
    · rw [min_eq_right ha2.le, sub_self]; exact hθx_nn
  · rcases le_or_gt α (Real.pi - θx) with ha1 | ha1
    · rw [min_eq_left ha1]
      rcases le_or_gt α θy with ha2 | ha2
      · rw [min_eq_left ha2] at h; linarith
      · linarith
    · rw [min_eq_right ha1.le]; linarith

/-- Exact depth-level Galois adjunction for multi-scale directional dilation and erosion on any
domain `E` and dimension `2 ≤ d`:
`(∀ i ∈ E, multiscaleDilationDepth hd E μ t I i ≤ D_μ(J i)) ↔
  (∀ i ∈ E, D_μ(I i) ≤ multiscaleErosionDepth hd E μ t J i)`. -/
theorem multiscaleDilationDepth_adjunction {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere d) (t : ℝ)
    (I J : EuclideanSpace ℝ (Fin q) → UnitSphere d) :
    (∀ i ∈ E, multiscaleDilationDepth hd E μ t I i ≤ angularProjDepth μ (J i)) ↔
      (∀ i ∈ E, angularProjDepth μ (I i) ≤ multiscaleErosionDepth hd E μ t J i) := by
  constructor
  · intro h j hj
    rw [multiscaleErosionDepth_def]
    have hne : ((fun i ↦ angularProjDepth μ (dirRotMinus hd μ (J i) t (i - j))) '' E).Nonempty :=
      ⟨_, j, hj, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨i, hi, rfl⟩
    have hbdd : BddAbove
        ((fun k ↦ angularProjDepth μ (dirRotPlus hd μ (I k) t (k - i))) '' E) :=
      ⟨1, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_le_one _ _⟩
    have hle_sup : angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i)) ≤
        angularProjDepth μ (J i) :=
      (le_csSup hbdd ⟨j, hj, rfl⟩).trans (h i hi)
    have hneg : -(j - i) = i - j := by abel
    have hadj := (angularProjDepth_dirRotPlus_le_iff_le_dirRotMinus hd μ (I j) (J i) t
      (j - i)).mp hle_sup
    rwa [hneg] at hadj
  · intro h i hi
    rw [multiscaleDilationDepth_def]
    have hne : ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E).Nonempty :=
      ⟨_, i, hi, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨j, hj, rfl⟩
    have hbdd : BddBelow
        ((fun k ↦ angularProjDepth μ (dirRotMinus hd μ (J k) t (k - j))) '' E) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
    have hle_inf : angularProjDepth μ (I j) ≤
        angularProjDepth μ (dirRotMinus hd μ (J i) t (i - j)) :=
      (h j hj).trans (csInf_le hbdd ⟨i, hi, rfl⟩)
    have hneg : -(j - i) = i - j := by abel
    exact (angularProjDepth_dirRotPlus_le_iff_le_dirRotMinus hd μ (I j) (J i) t (j - i)).mpr
      (by rwa [hneg])

/-- Depth-level monotonicity of multi-scale erosion and dilation under pointwise depth ordering on
`E`. -/
theorem multiscaleErosion_dilation_mono {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere d) (t : ℝ)
    {I I' : EuclideanSpace ℝ (Fin q) → UnitSphere d}
    (hle : ∀ j ∈ E, angularProjDepth μ (I j) ≤ angularProjDepth μ (I' j))
    {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    multiscaleErosionDepth hd E μ t I i ≤ multiscaleErosionDepth hd E μ t I' i ∧
      multiscaleDilationDepth hd E μ t I i ≤ multiscaleDilationDepth hd E μ t I' i := by
  have hpoint : ∀ (j : EuclideanSpace ℝ (Fin q)), j ∈ E →
      angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i)) ≤
        angularProjDepth μ (dirRotMinus hd μ (I' j) t (j - i)) ∧
      angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i)) ≤
        angularProjDepth μ (dirRotPlus hd μ (I' j) t (j - i)) := by
    intro j hj
    have hd_le : Metric.sphericalDist 1 μ (I' j) ≤ Metric.sphericalDist 1 μ (I j) :=
      (angularProjDepth_le_iff_sphericalDist_le μ (I j) (I' j)).mp (hle j hj)
    rw [angularProjDepth_le_iff_sphericalDist_le, angularProjDepth_le_iff_sphericalDist_le,
      sphericalDist_dirRotMinus, sphericalDist_dirRotMinus, sphericalDist_dirRotPlus,
      sphericalDist_dirRotPlus, alphaMinus_def, alphaMinus_def, alphaPlus_def, alphaPlus_def]
    set θ1 := Metric.sphericalDist 1 μ (I' j)
    set θ0 := Metric.sphericalDist 1 μ (I j)
    set α := multiscaleAngle t (j - i)
    constructor
    · rcases le_or_gt α θ1 with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans hd_le)]; linarith
      · rw [min_eq_right h1.le, sub_self]
        exact sub_nonneg.mpr (min_le_right _ _)
    · rcases le_or_gt α (Real.pi - θ0) with h0 | h0
      · rw [min_eq_left h0, min_eq_left (h0.trans (by linarith))]; linarith
      · rw [min_eq_right h0.le]
        have : θ1 + min α (Real.pi - θ1) ≤ Real.pi := by linarith [min_le_right α (Real.pi - θ1)]
        linarith
  constructor
  · rw [multiscaleErosionDepth_def, multiscaleErosionDepth_def]
    refine le_csInf ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hbdd : BddBelow
        ((fun k ↦ angularProjDepth μ (dirRotMinus hd μ (I k) t (k - i))) '' E) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
    exact (csInf_le hbdd ⟨j, hj, rfl⟩).trans (hpoint j hj).1
  · rw [multiscaleDilationDepth_def, multiscaleDilationDepth_def]
    refine csSup_le ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hbdd : BddAbove
        ((fun k ↦ angularProjDepth μ (dirRotPlus hd μ (I' k) t (k - i))) '' E) :=
      ⟨1, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_le_one _ _⟩
    exact (hpoint j hj).2.trans (le_csSup hbdd ⟨j, hj, rfl⟩)

/-- Exact finite-domain $h$-Galois adjunction between `dirMultiscaleDilation` and
`dirMultiscaleErosion`:
`(∀ i ∈ E, D_μ(δ_{b_t}(I)(i)) ≤ D_μ(J(i))) ↔ (∀ i ∈ E, D_μ(I(i)) ≤ D_μ(ε_{b_t}(J)(i)))`. -/
theorem dirMultiscaleDilation_adjunction {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I J : EuclideanSpace ℝ (Fin q) → UnitSphere 3) :
    (∀ i ∈ E, angularProjDepth μ (dirMultiscaleDilation E μ R t I i) ≤
        angularProjDepth μ (J i)) ↔
      (∀ i ∈ E, angularProjDepth μ (I i) ≤
        angularProjDepth μ (dirMultiscaleErosion E μ R t J i)) := by
  have h1 : ∀ i ∈ E, angularProjDepth μ (dirMultiscaleDilation E μ R t I i) =
      multiscaleDilationDepth (by decide) (E : Set _) μ t I i := fun i _ ↦
    angularProjDepth_dirMultiscaleDilation hE μ R t I i
  have h2 : ∀ i ∈ E, angularProjDepth μ (dirMultiscaleErosion E μ R t J i) =
      multiscaleErosionDepth (by decide) (E : Set _) μ t J i := fun i _ ↦
    angularProjDepth_dirMultiscaleErosion hE μ R t J i
  have hadj := multiscaleDilationDepth_adjunction (by decide) (E := (E : Set _)) μ t I J
  constructor
  · intro h i hi
    rw [h2 i (Finset.mem_coe.mp hi)]
    exact hadj.mp (fun k hk ↦ by rw [← h1 k hk]; exact h k hk) i hi
  · intro h i hi
    rw [h1 i hi]
    exact hadj.mpr (fun k hk ↦ by rw [← h2 k hk]; exact h k hk) i hi

/-- $h$-anti-extensivity of `dirMultiscaleOpening` and $h$-extensivity of `dirMultiscaleClosing`.
-/
theorem dirMultiscaleOpening_closing_extensivity {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleOpening E μ R t I i) ≤ angularProjDepth μ (I i) ∧
      angularProjDepth μ (I i) ≤ angularProjDepth μ (dirMultiscaleClosing E μ R t I i) :=
  ⟨(dirMultiscaleDilation_adjunction hE μ R t (dirMultiscaleErosion E μ R t I) I).mpr
      (fun _ _ ↦ le_rfl) i hi,
   (dirMultiscaleDilation_adjunction hE μ R t I (dirMultiscaleDilation E μ R t I)).mp
      (fun _ _ ↦ le_rfl) i hi⟩

/-- $h$-monotonicity of `dirMultiscaleErosion` and `dirMultiscaleDilation` on finite domains. -/
theorem dirMultiscaleErosion_dilation_mono {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    {I I' : EuclideanSpace ℝ (Fin q) → UnitSphere 3}
    (hle : ∀ j ∈ E, angularProjDepth μ (I j) ≤ angularProjDepth μ (I' j))
    {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleErosion E μ R t I' i) ∧
      angularProjDepth μ (dirMultiscaleDilation E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleDilation E μ R t I' i) := by
  rw [angularProjDepth_dirMultiscaleErosion hE, angularProjDepth_dirMultiscaleErosion hE,
    angularProjDepth_dirMultiscaleDilation hE, angularProjDepth_dirMultiscaleDilation hE]
  exact multiscaleErosion_dilation_mono (by decide) μ t hle hi

/-- $h$-idempotence of `dirMultiscaleOpening` and `dirMultiscaleClosing` on finite domains. -/
theorem dirMultiscaleOpening_closing_idempotent {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleOpening E μ R t (dirMultiscaleOpening E μ R t I) i) =
        angularProjDepth μ (dirMultiscaleOpening E μ R t I i) ∧
      angularProjDepth μ (dirMultiscaleClosing E μ R t (dirMultiscaleClosing E μ R t I) i) =
        angularProjDepth μ (dirMultiscaleClosing E μ R t I i) := by
  have h1 := dirMultiscaleOpening_closing_extensivity hE μ R t
    (dirMultiscaleOpening E μ R t I) hi
  have h2 := dirMultiscaleOpening_closing_extensivity hE μ R t
    (dirMultiscaleClosing E μ R t I) hi
  have h3 := (dirMultiscaleErosion_dilation_mono hE μ R t (fun j hj ↦
    (dirMultiscaleOpening_closing_extensivity hE μ R t
      (dirMultiscaleErosion E μ R t I) hj).2) hi).2
  have h4 := (dirMultiscaleErosion_dilation_mono hE μ R t (fun j hj ↦
    (dirMultiscaleOpening_closing_extensivity hE μ R t
      (dirMultiscaleDilation E μ R t I) hj).1) hi).1
  exact ⟨le_antisymm h1.1 h3, le_antisymm h4 h2.2⟩

/-- Five-term $h$-ordering chain on finite domains for multi-scale directional morphology:
`ε_{b_t}(I) ≤_μ γ_{b_t}(I) ≤_μ I ≤_μ φ_{b_t}(I) ≤_μ δ_{b_t}(I)`. -/
theorem multiscaleOperators_order_chain {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleOpening E μ R t I i) ∧
      angularProjDepth μ (dirMultiscaleOpening E μ R t I i) ≤ angularProjDepth μ (I i) ∧
      angularProjDepth μ (I i) ≤ angularProjDepth μ (dirMultiscaleClosing E μ R t I i) ∧
      angularProjDepth μ (dirMultiscaleClosing E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleDilation E μ R t I i) := by
  have hext := dirMultiscaleOpening_closing_extensivity hE μ R t I hi
  have h_eo : angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
      angularProjDepth μ (dirMultiscaleOpening E μ R t I i) := by
    rw [angularProjDepth_dirMultiscaleErosion hE, dirMultiscaleOpening_def,
      angularProjDepth_dirMultiscaleDilation hE]
    have hlo : angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
        multiscaleDilationDepth (by decide) (E : Set _) μ t (dirMultiscaleErosion E μ R t I) i :=
      (multiscaleErosion_dilation_bounds (by decide) μ t
        (dirMultiscaleErosion E μ R t I) hi).2.2.1
    rwa [← angularProjDepth_dirMultiscaleErosion hE μ R t I i]
  have h_cd : angularProjDepth μ (dirMultiscaleClosing E μ R t I i) ≤
      angularProjDepth μ (dirMultiscaleDilation E μ R t I i) := by
    rw [dirMultiscaleClosing_def, angularProjDepth_dirMultiscaleErosion hE]
    exact (multiscaleErosion_dilation_bounds (by decide) μ t
      (dirMultiscaleDilation E μ R t I) hi).2.1
  exact ⟨h_eo, hext.1, hext.2, h_cd⟩

/-- The multi-scale directional morphological gradient at `i ∈ E` takes values in `[0, 1]`. -/
theorem dirMultiscaleGradient_bounds {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    0 ≤ dirMultiscaleGradient E μ R t I i ∧ dirMultiscaleGradient E μ R t I i ≤ 1 := by
  have hE : E.Nonempty := ⟨i, hi⟩
  have hbds := multiscaleErosion_dilation_bounds (by decide) μ t I hi
  rw [← angularProjDepth_dirMultiscaleErosion hE μ R t I i,
    ← angularProjDepth_dirMultiscaleDilation hE μ R t I i] at hbds
  rw [dirMultiscaleGradient_def]
  exact ⟨by linarith [hbds.2.1, hbds.2.2.1], by linarith [hbds.1, hbds.2.2.2]⟩

/-- Depth sandwich for the multi-scale directional shock filter at `i ∈ E`:
`D_μ^{proj}(ε_{b_t}(I)(i)) ≤ D_μ^{proj}(sf(I)(i)) ≤ D_μ^{proj}(δ_{b_t}(I)(i))`. -/
theorem dirMultiscaleShockFilter_depth_sandwich {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleShockFilter E μ R t I i) ∧
      angularProjDepth μ (dirMultiscaleShockFilter E μ R t I i) ≤
        angularProjDepth μ (dirMultiscaleDilation E μ R t I i) := by
  have hE : E.Nonempty := ⟨i, hi⟩
  have hbds := multiscaleErosion_dilation_bounds (by decide) μ t I hi
  rw [← angularProjDepth_dirMultiscaleErosion hE μ R t I i,
    ← angularProjDepth_dirMultiscaleDilation hE μ R t I i] at hbds
  rw [dirMultiscaleShockFilter_def]
  dsimp only
  split_ifs
  · exact ⟨le_rfl, hbds.2.1.trans hbds.2.2.1⟩
  · exact ⟨hbds.2.1.trans hbds.2.2.1, le_rfl⟩
  · exact ⟨hbds.2.1, hbds.2.2.1⟩

/-- Behavior of the finite-domain multi-scale directional operators on a constant image `fun _ ↦ c`
at `i ∈ E`: erosion and dilation preserve `D_μ^{proj}(c)`, the gradient vanishes, and the shock
filter returns `c`. -/
theorem dirMultiscaleOperators_const {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ)
    (c : UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    angularProjDepth μ (dirMultiscaleErosion E μ R t (fun _ ↦ c) i) = angularProjDepth μ c ∧
      angularProjDepth μ (dirMultiscaleDilation E μ R t (fun _ ↦ c) i) = angularProjDepth μ c ∧
      dirMultiscaleGradient E μ R t (fun _ ↦ c) i = 0 ∧
      dirMultiscaleShockFilter E μ R t (fun _ ↦ c) i = c := by
  have hE : E.Nonempty := ⟨i, hi⟩
  have hbds := multiscaleErosion_dilation_bounds (by decide) μ t (fun _ ↦ c) hi
  have hero : angularProjDepth μ (dirMultiscaleErosion E μ R t (fun _ ↦ c) i) =
      angularProjDepth μ c := by
    rw [angularProjDepth_dirMultiscaleErosion hE]
    refine le_antisymm hbds.2.1 ?_
    rw [multiscaleErosionDepth_def]
    refine le_csInf ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, _, rfl⟩
    exact (angularProjDepth_dirRotPlus_le_le_dirRotMinus (by decide) μ c t (j - i)).2
  have hdil : angularProjDepth μ (dirMultiscaleDilation E μ R t (fun _ ↦ c) i) =
      angularProjDepth μ c := by
    rw [angularProjDepth_dirMultiscaleDilation hE]
    refine le_antisymm ?_ hbds.2.2.1
    rw [multiscaleDilationDepth_def]
    refine csSup_le ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, _, rfl⟩
    exact (angularProjDepth_dirRotPlus_le_le_dirRotMinus (by decide) μ c t (j - i)).1
  have hgrad : dirMultiscaleGradient E μ R t (fun _ ↦ c) i = 0 := by
    rw [dirMultiscaleGradient_def, hero, hdil, sub_self]
  have hsf : dirMultiscaleShockFilter E μ R t (fun _ ↦ c) i = c := by
    rw [dirMultiscaleShockFilter_def]
    dsimp only
    rw [hero, hdil, sub_self]
    simp
  exact ⟨hero, hdil, hgrad, hsf⟩

/-- Antipodal $h$-duality for `dirRotPlus` and `dirRotMinus`:
`D_μ(-((x) - b_t(i))) = D_μ((-x) + b_t(i))`. -/
theorem angularProjDepth_neg_dirRotMinus {d q : ℕ} (hd : 2 ≤ d) (μ x : UnitSphere d) (t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) :
    angularProjDepth μ (-(dirRotMinus hd μ x t i)) =
      angularProjDepth μ (dirRotPlus hd μ (-x) t i) := by
  have hneg : Metric.sphericalDist 1 μ (-x) = Real.pi - Metric.sphericalDist 1 μ x := by
    rw [sphericalDist_unitSphere_eq_arccos_inner, sphericalDist_unitSphere_eq_arccos_inner,
      coe_neg_sphere, inner_neg_right, Real.arccos_neg]
  rw [angularProjDepth_neg_right, angularProjDepth_eq_cos_sphericalDist,
    angularProjDepth_eq_cos_sphericalDist, sphericalDist_dirRotMinus, sphericalDist_dirRotPlus,
    alphaMinus_def, alphaPlus_def, hneg, sub_sub_cancel]
  have hpi : Metric.sphericalDist 1 μ x - min (multiscaleAngle t i) (Metric.sphericalDist 1 μ x) =
      Real.pi - (Real.pi - Metric.sphericalDist 1 μ x +
        min (multiscaleAngle t i) (Metric.sphericalDist 1 μ x)) := by ring
  rw [hpi, Real.cos_pi_sub]; ring

/-- Antipodal $h$-duality for multi-scale dilation and erosion:
`D_μ(δ_{b_t}(I)(i)) = 1 - D_μ(ε_{b_t}(-I)(i))`. -/
theorem multiscaleDilationDepth_eq_one_sub_erosion {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (hE : E.Nonempty) (μ : UnitSphere d) (t : ℝ)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleDilationDepth hd E μ t I i =
      1 - multiscaleErosionDepth hd E μ t (fun j ↦ -I j) i := by
  obtain ⟨i₀, hi₀⟩ := hE
  rw [multiscaleDilationDepth_def, multiscaleErosionDepth_def]
  have hS : (fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' E =
      (fun y : ℝ ↦ 1 - y) ''
        ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (-I j) t (j - i))) '' E) := by
    ext z; constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨angularProjDepth μ (dirRotMinus hd μ (-I j) t (j - i)), ⟨j, hj, rfl⟩, ?_⟩
      have h := angularProjDepth_neg_dirRotMinus hd μ (-I j) t (j - i)
      rw [neg_neg, angularProjDepth_neg_right] at h
      linarith
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      have h := angularProjDepth_neg_dirRotMinus hd μ (-I j) t (j - i)
      rw [neg_neg, angularProjDepth_neg_right] at h
      linarith
  have hne : ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (-I j) t (j - i))) '' E).Nonempty :=
    ⟨_, i₀, hi₀, rfl⟩
  have hbdd : BddBelow
      ((fun j ↦ angularProjDepth μ (dirRotMinus hd μ (-I j) t (j - i))) '' E) :=
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
  rw [hS]
  let T := (fun j ↦ angularProjDepth μ (dirRotMinus hd μ (-I j) t (j - i))) '' E
  change sSup ((fun y ↦ 1 - y) '' T) = 1 - sInf T
  have hT_ne : T.Nonempty := hne
  have hT_bdd : BddBelow T := hbdd
  refine le_antisymm (csSup_le (hT_ne.image _) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; linarith [csInf_le hT_bdd hy]
  · have hbdd_up : BddAbove ((fun y ↦ 1 - y) '' T) := by
      obtain ⟨b, hb⟩ := hT_bdd
      exact ⟨1 - b, by rintro _ ⟨y, hy, rfl⟩; linarith [hb hy]⟩
    have hlow : 1 - sSup ((fun y ↦ 1 - y) '' T) ≤ sInf T := by
      refine le_csInf hT_ne fun y hy ↦ ?_
      have hle := le_csSup hbdd_up ⟨y, hy, rfl⟩
      linarith
    linarith

/-- Scale monotonicity of multi-scale erosion and dilation: for `0 ≤ s ≤ t`,
`multiscaleErosionDepth t ≤ multiscaleErosionDepth s` and
`multiscaleDilationDepth s ≤ multiscaleDilationDepth t` at every `i ∈ E`. -/
theorem multiscaleErosion_dilation_scale_mono {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    multiscaleErosionDepth hd E μ t I i ≤ multiscaleErosionDepth hd E μ s I i ∧
      multiscaleDilationDepth hd E μ s I i ≤ multiscaleDilationDepth hd E μ t I i := by
  have hpoint : ∀ j ∈ E,
      angularProjDepth μ (dirRotMinus hd μ (I j) t (j - i)) ≤
        angularProjDepth μ (dirRotMinus hd μ (I j) s (j - i)) ∧
      angularProjDepth μ (dirRotPlus hd μ (I j) s (j - i)) ≤
        angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i)) := by
    intro j _
    rw [angularProjDepth_le_iff_sphericalDist_le, angularProjDepth_le_iff_sphericalDist_le,
      sphericalDist_dirRotMinus, sphericalDist_dirRotMinus, sphericalDist_dirRotPlus,
      sphericalDist_dirRotPlus, alphaMinus_def, alphaMinus_def, alphaPlus_def, alphaPlus_def]
    have hα := multiscaleAngle_anti_scale hs hst (j - i)
    exact ⟨by linarith [min_le_min hα (le_refl (Metric.sphericalDist 1 μ (I j)))],
      by linarith [min_le_min hα (le_refl (Real.pi - Metric.sphericalDist 1 μ (I j)))]⟩
  constructor
  · rw [multiscaleErosionDepth_def, multiscaleErosionDepth_def]
    refine le_csInf ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hbdd : BddBelow
        ((fun k ↦ angularProjDepth μ (dirRotMinus hd μ (I k) t (k - i))) '' E) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_nonneg _ _⟩
    exact (csInf_le hbdd ⟨j, hj, rfl⟩).trans (hpoint j hj).1
  · rw [multiscaleDilationDepth_def, multiscaleDilationDepth_def]
    refine csSup_le ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hbdd : BddAbove
        ((fun k ↦ angularProjDepth μ (dirRotPlus hd μ (I k) t (k - i))) '' E) :=
      ⟨1, by rintro _ ⟨k, _, rfl⟩; exact angularProjDepth_le_one _ _⟩
    exact (hpoint j hj).2.trans (le_csSup hbdd ⟨j, hj, rfl⟩)

private theorem multiscaleDilationDepth_eq_cos_sInf {d q : ℕ} (hd : 2 ≤ d)
    (μ : UnitSphere d) (t : ℝ) (I : EuclideanSpace ℝ (Fin q) → UnitSphere d)
    (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleDilationDepth hd Set.univ μ t I i =
      (1 + Real.cos (sInf (Set.range fun j ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i))))) / 2 := by
  let S : Set ℝ := Set.range fun j ↦ Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i))
  have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨j, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _⟩
  have hS_mem : sInf S ∈ Icc 0 Real.pi := by
    refine ⟨le_csInf hS_ne ?_, (csInf_le hS_bdd ⟨0, rfl⟩).trans ?_⟩
    · rintro _ ⟨j, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _
    · simpa using sphericalDist_le_mul_pi zero_le_one μ _
  have hS_le : ∀ j, sInf S ≤ Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i)) :=
    fun j ↦ csInf_le hS_bdd ⟨j, rfl⟩
  rw [multiscaleDilationDepth_def]
  have him : ((fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) '' Set.univ) =
      Set.range (fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) := by
    ext z; simp
  rw [him]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨j, rfl⟩
    dsimp only
    rw [angularProjDepth_eq_cos_sphericalDist]
    have hj_mem : Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i)) ∈ Icc 0 Real.pi :=
      ⟨sphericalDist_nonneg zero_le_one μ _, by simpa using sphericalDist_le_mul_pi zero_le_one μ _⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn hS_mem hj_mem (hS_le j)
    linarith
  · have hbdd_up : BddAbove (Set.range fun j ↦
        angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact angularProjDepth_le_one _ _⟩
    set M := sSup (Set.range fun j ↦ angularProjDepth μ (dirRotPlus hd μ (I j) t (j - i)))
    have hM_le1 : M ≤ 1 := csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨j, rfl⟩; exact angularProjDepth_le_one _ _)
    have h0_leM : 0 ≤ M := (angularProjDepth_nonneg _ _).trans (le_csSup hbdd_up ⟨0, rfl⟩)
    set φ := Real.arccos (2 * M - 1)
    have hφ_mem : φ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hM_cos : M = (1 + Real.cos φ) / 2 := by
      have hcos : Real.cos φ = 2 * M - 1 := Real.cos_arccos (by linarith) (by linarith)
      linarith
    have hφ_le : φ ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨j, rfl⟩
      have hj_mem : Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i)) ∈ Icc 0 Real.pi :=
        ⟨sphericalDist_nonneg zero_le_one μ _,
          by simpa using sphericalDist_le_mul_pi zero_le_one μ _⟩
      have hdj : (1 + Real.cos (Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i)))) / 2 ≤
          (1 + Real.cos φ) / 2 := by
        rw [← angularProjDepth_eq_cos_sphericalDist, ← hM_cos]
        exact le_csSup hbdd_up ⟨j, rfl⟩
      have hcos : Real.cos (Metric.sphericalDist 1 μ (dirRotPlus hd μ (I j) t (j - i))) ≤
          Real.cos φ := by linarith
      exact (Real.strictAntiOn_cos.le_iff_ge hj_mem hφ_mem).mp hcos
    rw [hM_cos]
    have hcos := Real.strictAntiOn_cos.antitoneOn hφ_mem hS_mem hφ_le
    linarith

private theorem sInf_add_sInf_eq_of_bdd {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : BddBelow (Set.range a)) (hb : BddBelow (Set.range b)) :
    sInf (Set.range a) + sInf (Set.range b) = sInf (Set.range fun p : ι × κ ↦ a p.1 + b p.2) := by
  have hbdd : BddBelow (Set.range fun p : ι × κ ↦ a p.1 + b p.2) := by
    obtain ⟨ma, hma⟩ := ha
    obtain ⟨mb, hmb⟩ := hb
    exact ⟨ma + mb, by rintro _ ⟨p, rfl⟩; exact add_le_add (hma ⟨p.1, rfl⟩) (hmb ⟨p.2, rfl⟩)⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨p, rfl⟩; exact add_le_add (csInf_le ha ⟨p.1, rfl⟩) (csInf_le hb ⟨p.2, rfl⟩)
  · have h1 : sInf (Set.range fun p : ι × κ ↦ a p.1 + b p.2) - sInf (Set.range b) ≤
        sInf (Set.range a) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have h2 : sInf (Set.range fun p : ι × κ ↦ a p.1 + b p.2) - a i ≤ sInf (Set.range b) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨j, rfl⟩
        have hle : sInf (Set.range fun p : ι × κ ↦ a p.1 + b p.2) ≤ a i + b j :=
          csInf_le hbdd ⟨(i, j), rfl⟩
        linarith
      linarith
    linarith

/-- Continuous full-space scale semigroup law for multi-scale dilation on `ℝ^q` (`E = Set.univ`):
when `0 ≤ t` and `0 ≤ s`, iterating `multiscaleDilationDepth` at scales `t` and `s` matches
`multiscaleDilationDepth` at scale `t + s` for any intermediate image `J` satisfying
`D_μ(J k) = multiscaleDilationDepth s I k`. -/
theorem multiscaleDilationDepth_comp_univ {d q : ℕ} (hd : 2 ≤ d) (μ : UnitSphere d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (I J : EuclideanSpace ℝ (Fin q) → UnitSphere d)
    (hJ : ∀ k, angularProjDepth μ (J k) = multiscaleDilationDepth hd Set.univ μ s I k)
    (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleDilationDepth hd Set.univ μ t J i =
      multiscaleDilationDepth hd Set.univ μ (t + s) I i := by
  have hθ_J : ∀ k, Metric.sphericalDist 1 μ (J k) =
      sInf (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) s (l - k))) := by
    intro k
    have hJk := hJ k
    rw [angularProjDepth_eq_cos_sphericalDist, multiscaleDilationDepth_eq_cos_sInf] at hJk
    have hcos_eq : Real.cos (Metric.sphericalDist 1 μ (J k)) =
        Real.cos (sInf (Set.range fun l ↦
          Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) s (l - k)))) := by linarith
    have hk_mem : Metric.sphericalDist 1 μ (J k) ∈ Icc 0 Real.pi :=
      ⟨sphericalDist_nonneg zero_le_one μ _, by simpa using sphericalDist_le_mul_pi zero_le_one μ _⟩
    have hS_ne : (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) s (l - k))).Nonempty := ⟨_, 0, rfl⟩
    have hS_bdd : BddBelow (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) s (l - k))) :=
      ⟨0, by rintro _ ⟨l, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _⟩
    have hS_mem : sInf (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) s (l - k))) ∈ Icc 0 Real.pi :=
      ⟨le_csInf hS_ne (by rintro _ ⟨l, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _),
       (csInf_le hS_bdd ⟨0, rfl⟩).trans (by simpa using sphericalDist_le_mul_pi zero_le_one μ _)⟩
    exact Real.strictAntiOn_cos.injOn hk_mem hS_mem hcos_eq
  have hdist_plus : ∀ (x : UnitSphere d) (r : ℝ) (u : EuclideanSpace ℝ (Fin q)),
      Metric.sphericalDist 1 μ (dirRotPlus hd μ x r u) =
        min (Metric.sphericalDist 1 μ x + multiscaleAngle r u) Real.pi := by
    intro x r u
    rw [sphericalDist_dirRotPlus, alphaPlus_def]
    rcases le_or_gt (multiscaleAngle r u) (Real.pi - Metric.sphericalDist 1 μ x) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h.le, add_sub_cancel, min_eq_right (by linarith)]
  have hmin_add_const_inf : ∀ {ι : Type} [Nonempty ι] (f : ι → ℝ)
      (hfb : BddBelow (Set.range f)) (c : ℝ),
      min (sInf (Set.range f) + c) Real.pi = sInf (Set.range fun l ↦ min (f l + c) Real.pi) := by
    intro ι _ f hfb c
    have hadd : sInf (Set.range f) + c = sInf (Set.range fun l ↦ f l + c) := by
      have h0 := sInf_add_sInf_eq_of_bdd (ι := ι) (κ := Unit) (a := f) (b := fun _ ↦ c) hfb
        ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      have hc_unit : sInf (Set.range fun _ : Unit ↦ c) = c := by
        rw [show (Set.range fun _ : Unit ↦ c) = {c} by ext z; simp, csInf_singleton]
      rw [hc_unit] at h0
      rw [h0]; congr 1; ext z; simp
    have hadd_bdd : BddBelow (Set.range fun l ↦ f l + c) := by
      obtain ⟨m, hm⟩ := hfb
      exact ⟨m + c, by rintro _ ⟨l, rfl⟩; linarith [hm ⟨l, rfl⟩]⟩
    have hmin_bdd : BddBelow (Set.range fun l ↦ min (f l + c) Real.pi) := by
      obtain ⟨m, hm⟩ := hadd_bdd
      exact ⟨min m Real.pi, by rintro _ ⟨l, rfl⟩; exact min_le_min (hm ⟨l, rfl⟩) le_rfl⟩
    refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨l, rfl⟩; exact min_le_min (by rw [hadd]; exact csInf_le hadd_bdd ⟨l, rfl⟩) le_rfl
    · refine le_min ?_ ((csInf_le hmin_bdd ⟨Classical.arbitrary ι, rfl⟩).trans (min_le_right _ _))
      rw [hadd]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨l, rfl⟩
      exact (csInf_le hmin_bdd ⟨l, rfl⟩).trans (min_le_left _ _)
  have hS_eq :
      sInf (Set.range fun k ↦ Metric.sphericalDist 1 μ (dirRotPlus hd μ (J k) t (k - i))) =
      sInf (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) (t + s) (l - i))) := by
    have hLHS_k : ∀ k,
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (J k) t (k - i)) =
          sInf (Set.range fun l ↦
            min (Metric.sphericalDist 1 μ (I l) +
              (multiscaleAngle s (l - k) + multiscaleAngle t (k - i))) Real.pi) := by
      intro k
      rw [hdist_plus, hθ_J k]
      simp_rw [hdist_plus]
      let f : EuclideanSpace ℝ (Fin q) → ℝ := fun l ↦
        min (Metric.sphericalDist 1 μ (I l) + multiscaleAngle s (l - k)) Real.pi
      have hfb : BddBelow (Set.range f) :=
        ⟨0, by rintro _ ⟨l, rfl⟩; exact le_min (add_nonneg (sphericalDist_nonneg zero_le_one μ _)
          (multiscaleAngle_nonneg s _)) Real.pi_pos.le⟩
      have hstep := hmin_add_const_inf f hfb (multiscaleAngle t (k - i))
      change min (sInf (Set.range f) + multiscaleAngle t (k - i)) Real.pi = _
      rw [hstep]
      congr 1; ext z; constructor
      · rintro ⟨l, rfl⟩
        refine ⟨l, ?_⟩
        dsimp only [f]
        rcases le_or_gt (Metric.sphericalDist 1 μ (I l) + multiscaleAngle s (l - k)) Real.pi with
          h1 | h1
        · rw [min_eq_left h1, add_assoc]
        · have hpi1 : Real.pi ≤ Real.pi + multiscaleAngle t (k - i) :=
            le_add_of_nonneg_right (multiscaleAngle_nonneg t _)
          have hpi2 : Real.pi ≤ Metric.sphericalDist 1 μ (I l) +
              (multiscaleAngle s (l - k) + multiscaleAngle t (k - i)) :=
            by linarith [multiscaleAngle_nonneg t (k - i)]
          rw [min_eq_right h1.le, min_eq_right hpi1, min_eq_right hpi2]
      · rintro ⟨l, rfl⟩
        refine ⟨l, ?_⟩
        dsimp only [f]
        rcases le_or_gt (Metric.sphericalDist 1 μ (I l) + multiscaleAngle s (l - k)) Real.pi with
          h1 | h1
        · rw [min_eq_left h1, add_assoc]
        · have hpi1 : Real.pi ≤ Real.pi + multiscaleAngle t (k - i) :=
            le_add_of_nonneg_right (multiscaleAngle_nonneg t _)
          have hpi2 : Real.pi ≤ Metric.sphericalDist 1 μ (I l) +
              (multiscaleAngle s (l - k) + multiscaleAngle t (k - i)) :=
            by linarith [multiscaleAngle_nonneg t (k - i)]
          rw [min_eq_right h1.le, min_eq_right hpi1, min_eq_right hpi2]
    have hRHS_l : ∀ l,
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) (t + s) (l - i)) =
          sInf (Set.range fun k ↦
            min (Metric.sphericalDist 1 μ (I l) +
              (multiscaleAngle s (l - k) + multiscaleAngle t (k - i))) Real.pi) := by
      intro l
      rw [hdist_plus, ← realInfConv_multiscaleAngle ht hs (l - i)]
      have hcomm : realInfConv (multiscaleAngle t) (multiscaleAngle s) (l - i) =
          sInf (Set.range fun k ↦ multiscaleAngle s (l - k) + multiscaleAngle t (k - i)) := by
        rw [realInfConv_def]; congr 1; ext z; constructor
        · rintro ⟨u, rfl⟩
          refine ⟨l - u, ?_⟩
          dsimp only
          have h1 : l - (l - u) = u := by abel
          have h2 : (l - u) - i = (l - i) - u := by abel
          rw [h1, h2, add_comm]
        · rintro ⟨k, rfl⟩
          refine ⟨l - k, ?_⟩
          dsimp only
          have h1 : (l - i) - (l - k) = k - i := by abel
          rw [h1, add_comm]
      rw [hcomm, add_comm (Metric.sphericalDist 1 μ (I l))]
      let g : EuclideanSpace ℝ (Fin q) → ℝ := fun k ↦
        multiscaleAngle s (l - k) + multiscaleAngle t (k - i)
      have hUb : BddBelow (Set.range g) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact add_nonneg (multiscaleAngle_nonneg s (l - k)) (multiscaleAngle_nonneg t (k - i))
      have hstep := hmin_add_const_inf g hUb (Metric.sphericalDist 1 μ (I l))
      change min (sInf (Set.range g) + Metric.sphericalDist 1 μ (I l)) Real.pi = _
      rw [hstep]
      congr 1; ext z; constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by dsimp only [g]; rw [add_comm (Metric.sphericalDist 1 μ (I l))]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, by dsimp only [g]; rw [add_comm (Metric.sphericalDist 1 μ (I l))]⟩
    have hbdd_prod :
        BddBelow (Set.range fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
          min (Metric.sphericalDist 1 μ (I p.1) +
            (multiscaleAngle s (p.1 - p.2) + multiscaleAngle t (p.2 - i))) Real.pi) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact le_min (add_nonneg (sphericalDist_nonneg zero_le_one μ _)
        (add_nonneg (multiscaleAngle_nonneg s _) (multiscaleAngle_nonneg t _))) Real.pi_pos.le⟩
    have hLHS_eq : sInf (Set.range fun k ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (J k) t (k - i))) =
        sInf (Set.range fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
          min (Metric.sphericalDist 1 μ (I p.1) +
            (multiscaleAngle s (p.1 - p.2) + multiscaleAngle t (p.2 - i))) Real.pi) := by
      refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (le_csInf (Set.range_nonempty _) ?_)
      · rintro _ ⟨⟨l, k⟩, rfl⟩
        have hk : sInf (Set.range fun k ↦
            Metric.sphericalDist 1 μ (dirRotPlus hd μ (J k) t (k - i))) ≤
            Metric.sphericalDist 1 μ (dirRotPlus hd μ (J k) t (k - i)) :=
          csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _⟩ ⟨k, rfl⟩
        rw [hLHS_k k] at hk
        exact hk.trans (csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact le_min (add_nonneg
          (sphericalDist_nonneg zero_le_one μ _) (add_nonneg (multiscaleAngle_nonneg s _)
            (multiscaleAngle_nonneg t _))) Real.pi_pos.le⟩ ⟨l, rfl⟩)
      · rintro _ ⟨k, rfl⟩
        dsimp only
        rw [hLHS_k k]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨l, rfl⟩
        exact csInf_le hbdd_prod ⟨(l, k), rfl⟩
    have hRHS_eq : sInf (Set.range fun l ↦
        Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) (t + s) (l - i))) =
        sInf (Set.range fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
          min (Metric.sphericalDist 1 μ (I p.1) +
            (multiscaleAngle s (p.1 - p.2) + multiscaleAngle t (p.2 - i))) Real.pi) := by
      refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (le_csInf (Set.range_nonempty _) ?_)
      · rintro _ ⟨⟨l, k⟩, rfl⟩
        have hl : sInf (Set.range fun l ↦
            Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) (t + s) (l - i))) ≤
            Metric.sphericalDist 1 μ (dirRotPlus hd μ (I l) (t + s) (l - i)) :=
          csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact sphericalDist_nonneg zero_le_one μ _⟩ ⟨l, rfl⟩
        rw [hRHS_l l] at hl
        exact hl.trans (csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact le_min (add_nonneg
          (sphericalDist_nonneg zero_le_one μ _) (add_nonneg (multiscaleAngle_nonneg s _)
            (multiscaleAngle_nonneg t _))) Real.pi_pos.le⟩ ⟨k, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        dsimp only
        rw [hRHS_l l]
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        exact csInf_le hbdd_prod ⟨(l, k), rfl⟩
    exact hLHS_eq.trans hRHS_eq.symm
  rw [multiscaleDilationDepth_eq_cos_sInf, multiscaleDilationDepth_eq_cos_sInf, hS_eq]

/-- Continuous full-space scale semigroup law for multi-scale erosion on `ℝ^q` (`E = Set.univ`),
proved by antipodal $h$-duality from `multiscaleDilationDepth_comp_univ`. -/
theorem multiscaleErosionDepth_comp_univ {d q : ℕ} (hd : 2 ≤ d) (μ : UnitSphere d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (I J : EuclideanSpace ℝ (Fin q) → UnitSphere d)
    (hJ : ∀ k, angularProjDepth μ (J k) = multiscaleErosionDepth hd Set.univ μ s I k)
    (i : EuclideanSpace ℝ (Fin q)) :
    multiscaleErosionDepth hd Set.univ μ t J i =
      multiscaleErosionDepth hd Set.univ μ (t + s) I i := by
  have hnegJ : ∀ k, angularProjDepth μ (-J k) =
      multiscaleDilationDepth hd Set.univ μ s (fun l ↦ -I l) k := fun k ↦ by
    rw [angularProjDepth_neg_right, hJ k,
      multiscaleDilationDepth_eq_one_sub_erosion hd ⟨0, Set.mem_univ _⟩]
    simp only [neg_neg]
  have hcomp := multiscaleDilationDepth_comp_univ hd μ ht hs (fun l ↦ -I l) (fun k ↦ -J k) hnegJ i
  have hL := multiscaleDilationDepth_eq_one_sub_erosion hd ⟨0, Set.mem_univ _⟩ μ t (fun k ↦ -J k) i
  have hR := multiscaleDilationDepth_eq_one_sub_erosion hd ⟨0, Set.mem_univ _⟩ μ (t + s)
    (fun l ↦ -I l) i
  simp only [neg_neg] at hL hR
  linarith

/-- Integer-grid small-scale identity (in depth, general `2 ≤ d`):
on any integer-grid subset `E ⊆ ℤ^q`, if `0 ≤ t ≤ 1 / π` (including `t = 1 / 10`), then for
every `i ∈ E`, `multiscaleDilationDepth` and `multiscaleErosionDepth` equal `D_μ(I i)`. -/
theorem multiscaleDepth_eq_self_on_intGrid {d q : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht_pi : t ≤ 1 / Real.pi)
    (hE : ∀ k ∈ E, ∃ z : Fin q → ℤ, k = WithLp.toLp 2 (fun r ↦ (z r : ℝ)))
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere d) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    multiscaleDilationDepth hd E μ t I i = angularProjDepth μ (I i) ∧
      multiscaleErosionDepth hd E μ t I i = angularProjDepth μ (I i) := by
  have hα_pi : ∀ j ∈ E, j ≠ i → multiscaleAngle t (j - i) = Real.pi := by
    intro j hj hne
    obtain ⟨zj, rfl⟩ := hE j hj
    obtain ⟨zi, hzi⟩ := hE i hi
    subst hzi
    have hnorm1 : 1 ≤ ‖WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
        WithLp.toLp 2 (fun r ↦ (zi r : ℝ))‖ ^ 2 := by
      have hex : ∃ r₀ : Fin q, zj r₀ ≠ zi r₀ := by
        by_contra h
        push Not at h
        apply hne; apply PiLp.ext; intro r; simp [h r]
      obtain ⟨r₀, hr₀⟩ := hex
      have hcoord : (1 : ℝ) ≤ |((zj r₀ : ℝ) - (zi r₀ : ℝ))| := by
        have hdiff : zj r₀ - zi r₀ ≠ 0 := sub_ne_zero.mpr hr₀
        have habs : (1 : ℤ) ≤ |zj r₀ - zi r₀| := Int.one_le_abs hdiff
        exact_mod_cast habs
      have hsq_coord : (1 : ℝ) ≤ ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 := by
        calc (1 : ℝ) = (1 : ℝ) ^ 2 := (one_pow 2).symm
          _ ≤ |((zj r₀ : ℝ) - (zi r₀ : ℝ))| ^ 2 := pow_le_pow_left₀ zero_le_one hcoord 2
          _ = ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 := sq_abs _
      have hsum : ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 ≤
          ‖WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) - WithLp.toLp 2 (fun r ↦ (zi r : ℝ))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsingle : ((WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
            WithLp.toLp 2 (fun r ↦ (zi r : ℝ))).ofLp r₀) ^ 2 ≤
            ∑ r : Fin q, ((WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
              WithLp.toLp 2 (fun r ↦ (zi r : ℝ))).ofLp r) ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsingle
      exact hsq_coord.trans hsum
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [multiscaleAngle_of_nonpos le_rfl, ite_eq_right (sub_ne_zero.mpr hne)]
    · rw [multiscaleAngle_of_pos ht_pos]; apply min_eq_right
      rw [le_div_iff₀ ht_pos]
      have h1 : Real.pi * t ≤ 1 := (mul_le_mul_of_nonneg_left ht_pi Real.pi_pos.le).trans_eq
        (mul_div_cancel₀ 1 Real.pi_pos.ne')
      exact h1.trans hnorm1
  have hbds := multiscaleErosion_dilation_bounds hd μ t I hi
  refine ⟨le_antisymm ?_ hbds.2.2.1, le_antisymm hbds.2.1 ?_⟩
  · rw [multiscaleDilationDepth_def]
    refine csSup_le ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    by_cases hji : j = i
    · subst hji; rw [sub_self, (dirRot_zero hd μ (I j) t).1]
    · have hrot : dirRotPlus hd μ (I j) t (j - i) = -μ := by
        apply dirRotPlus_eq_neg_of_pi_sub_le
        rw [hα_pi j hj hji]
        exact sub_le_self _ (sphericalDist_nonneg zero_le_one μ _)
      rw [hrot, angularProjDepth_neg_self]
      exact angularProjDepth_nonneg μ (I i)
  · rw [multiscaleErosionDepth_def]
    refine le_csInf ⟨_, i, hi, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    by_cases hji : j = i
    · subst hji; rw [sub_self, (dirRot_zero hd μ (I j) t).2.1]
    · have hrot : dirRotMinus hd μ (I j) t (j - i) = μ := by
        apply dirRotMinus_eq_of_sphericalDist_le
        rw [hα_pi j hj hji]
        simpa using sphericalDist_le_mul_pi zero_le_one μ (I j)
      rw [hrot, angularProjDepth_self]
      exact angularProjDepth_le_one μ (I i)

/-- Strict vector-equality identity on finite integer grids:
for `0 ≤ t ≤ 1 / π` (including `t = 1 / 10`), BOTH `dirMultiscaleDilation` and
`dirMultiscaleErosion` equal the input image `I` vector-for-vector at every `i ∈ E`. -/
theorem dirMultiscale_eq_self_on_intGrid {q : ℕ}
    {E : Finset (EuclideanSpace ℝ (Fin q))} (μ : UnitSphere 3)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht_pi : t ≤ 1 / Real.pi)
    (hE : ∀ k ∈ E, ∃ z : Fin q → ℤ, k = WithLp.toLp 2 (fun r ↦ (z r : ℝ)))
    (I : EuclideanSpace ℝ (Fin q) → UnitSphere 3) {i : EuclideanSpace ℝ (Fin q)} (hi : i ∈ E) :
    dirMultiscaleDilation E μ R t I i = I i ∧ dirMultiscaleErosion E μ R t I i = I i := by
  have hE_ne : E.Nonempty := ⟨i, hi⟩
  have hdepth := multiscaleDepth_eq_self_on_intGrid (by decide) μ ht0 ht_pi hE I hi
  have hα_pi : ∀ j ∈ E, j ≠ i → multiscaleAngle t (j - i) = Real.pi := by
    intro j hj hne
    obtain ⟨zj, rfl⟩ := hE j hj
    obtain ⟨zi, hzi⟩ := hE i hi
    subst hzi
    have hnorm1 : 1 ≤ ‖WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
        WithLp.toLp 2 (fun r ↦ (zi r : ℝ))‖ ^ 2 := by
      have hex : ∃ r₀ : Fin q, zj r₀ ≠ zi r₀ := by
        by_contra h
        push Not at h
        apply hne; apply PiLp.ext; intro r; simp [h r]
      obtain ⟨r₀, hr₀⟩ := hex
      have hcoord : (1 : ℝ) ≤ |((zj r₀ : ℝ) - (zi r₀ : ℝ))| := by
        have hdiff : zj r₀ - zi r₀ ≠ 0 := sub_ne_zero.mpr hr₀
        have habs : (1 : ℤ) ≤ |zj r₀ - zi r₀| := Int.one_le_abs hdiff
        exact_mod_cast habs
      have hsq_coord : (1 : ℝ) ≤ ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 := by
        calc (1 : ℝ) = (1 : ℝ) ^ 2 := (one_pow 2).symm
          _ ≤ |((zj r₀ : ℝ) - (zi r₀ : ℝ))| ^ 2 := pow_le_pow_left₀ zero_le_one hcoord 2
          _ = ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 := sq_abs _
      have hsum : ((zj r₀ : ℝ) - (zi r₀ : ℝ)) ^ 2 ≤
          ‖WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) - WithLp.toLp 2 (fun r ↦ (zi r : ℝ))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsingle : ((WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
            WithLp.toLp 2 (fun r ↦ (zi r : ℝ))).ofLp r₀) ^ 2 ≤
            ∑ r : Fin q, ((WithLp.toLp 2 (fun r ↦ (zj r : ℝ)) -
              WithLp.toLp 2 (fun r ↦ (zi r : ℝ))).ofLp r) ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsingle
      exact hsq_coord.trans hsum
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [multiscaleAngle_of_nonpos le_rfl, ite_eq_right (sub_ne_zero.mpr hne)]
    · rw [multiscaleAngle_of_pos ht_pos]; apply min_eq_right
      rw [le_div_iff₀ ht_pos]
      have h1 : Real.pi * t ≤ 1 := (mul_le_mul_of_nonneg_left ht_pi Real.pi_pos.le).trans_eq
        (mul_div_cancel₀ 1 Real.pi_pos.ne')
      exact h1.trans hnorm1
  constructor
  · have hd_eq : angularProjDepth μ (dirMultiscaleDilation E μ R t I i) =
        angularProjDepth μ (I i) := by
      rw [angularProjDepth_dirMultiscaleDilation hE_ne]; exact hdepth.1
    obtain ⟨j, hj, hj_eq⟩ := dirMultiscaleDilation_mem hE_ne μ R t I i
    by_cases hji : j = i
    · subst hji; rw [hj_eq, sub_self, (dirRot_zero (by decide) μ (I j) t).1]
    · have hrot : dirRotPlus (by decide) μ (I j) t (j - i) = -μ := by
        apply dirRotPlus_eq_neg_of_pi_sub_le
        rw [hα_pi j hj hji]
        exact sub_le_self _ (sphericalDist_nonneg zero_le_one μ _)
      rw [hj_eq, hrot] at hd_eq ⊢
      rw [angularProjDepth_neg_self, eq_comm, angularProjDepth_eq_zero_iff] at hd_eq
      exact hd_eq.symm
  · have he_eq : angularProjDepth μ (dirMultiscaleErosion E μ R t I i) =
        angularProjDepth μ (I i) := by
      rw [angularProjDepth_dirMultiscaleErosion hE_ne]; exact hdepth.2
    obtain ⟨j, hj, hj_eq⟩ := dirMultiscaleErosion_mem hE_ne μ R t I i
    by_cases hji : j = i
    · subst hji; rw [hj_eq, sub_self, (dirRot_zero (by decide) μ (I j) t).2.1]
    · have hrot : dirRotMinus (by decide) μ (I j) t (j - i) = μ := by
        apply dirRotMinus_eq_of_sphericalDist_le
        rw [hα_pi j hj hji]
        simpa using sphericalDist_le_mul_pi zero_le_one μ (I j)
      rw [hj_eq, hrot] at he_eq ⊢
      rw [angularProjDepth_self, eq_comm, angularProjDepth_eq_one_iff] at he_eq
      exact he_eq.symm

end Papers.arxiv_2311_10639
end

