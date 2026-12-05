module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v1,
   https://arxiv.org/abs/2311.02671v1 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Papers.arxiv_2311_02671.PolyconvexityExamples

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# $SO(3)$-Haar Averaging and Open-Set Obstructions in 3D Elasticity

This module formalizes Haar-measure symmetrization over $SO(3)$, the convex-hull representation
of $0 \in \mathrm{co}(SO(3))$ (together with the discrepancy note for line 615 of the source
preprint), and the obstruction to open-set finiteness at $\delta = 0$ for
$SO(3)$-left-invariant polyconvex representations.

## Main declarations

- `Papers.arxiv_2311_02671.haarAvgSO3`, `Papers.arxiv_2311_02671.isSO3LeftInvariant_haarAvgSO3`,
  `Papers.arxiv_2311_02671.haarAvgSO3_of_const`, `Papers.arxiv_2311_02671.haarAvgSO3_ne_bot`,
  `Papers.arxiv_2311_02671.convex_epigraph_haarAvgSO3`,
  `Papers.arxiv_2311_02671.exists_so3Invariant_polyconvex_rep`: normalized Haar averaging over
  $SO(3)$ producing an $SO(3)$-left-invariant convex representation of any frame-indifferent
  polyconvex energy.
- `Papers.arxiv_2311_02671.paperRot`, `Papers.arxiv_2311_02671.paper_rot_formula_counterexample`,
  `Papers.arxiv_2311_02671.axisHalfTurn`, `Papers.arxiv_2311_02671.avg_axisHalfTurn_eq_zero`,
  `Papers.arxiv_2311_02671.zero_mem_convexHull_so3`, `Papers.arxiv_2311_02671.so3Invariant_zero_le`,
  `Papers.arxiv_2311_02671.so3Invariant_eq_top_of_zero_eq_top`: discrepancy witness for
  $R_i = -\mathbf{1} + e_i \otimes e_i$, repaired coordinate half-turns
  $R_i = -\mathbf{1} + 2 e_i \otimes e_i \in SO(3)$ averaging with $\mathbf{1}$ to $0$, and
  the resulting bound $\tilde{g}(0, 0, 0) \le \tilde{g}(A, H, 0)$.
- `Papers.arxiv_2311_02671.bounded_near_zero_of_so3Invariant_finite_on_open`,
  `Papers.arxiv_2311_02671.not_blowsUpAsDetTendstoZero_of_so3Invariant_finite_on_open`:
  if an $SO(3)$-left-invariant convex representation $\tilde{g}$ is finite on a nonempty open
  set at $\delta = 0$ and finite on $\delta > 0$, then $\psi$ is bounded near $0$ on
  $M^{3\times 3}_+$ and cannot satisfy $\psi(A) \to \infty$ as $\det A \to 0+$.

## Source correspondence

- Equations (42)–(44): `Papers.arxiv_2311_02671.haarAvgSO3`,
  `Papers.arxiv_2311_02671.exists_so3Invariant_polyconvex_rep`.
- Equation (45): `Papers.arxiv_2311_02671.axisHalfTurn`,
  `Papers.arxiv_2311_02671.zero_mem_convexHull_so3`,
  `Papers.arxiv_2311_02671.so3Invariant_zero_le`,
  `Papers.arxiv_2311_02671.so3Invariant_eq_top_of_zero_eq_top`.
- Section 3 concluding paragraph (obstruction to open-set finiteness at $\delta = 0$):
  `Papers.arxiv_2311_02671.bounded_near_zero_of_so3Invariant_finite_on_open`,
  `Papers.arxiv_2311_02671.not_blowsUpAsDetTendstoZero_of_so3Invariant_finite_on_open`.

## Formalization notes

On line 615 of `main.tex`, the explicit rotations averaging with $\mathbf{1}$ to $0$ are written
as $R_i = -\mathbf{1} + e_i \otimes e_i$ ($i = 1, 2, 3$), omitting a factor of $2$. Those
matrices satisfy $\det R_i = 0$ (hence $R_i \notin SO(3)$) and
$\frac{1}{4}(\mathbf{1} + \sum_{i=1}^3 R_i) = -\frac{1}{4}\mathbf{1} \neq 0$, as proved in
`Papers.arxiv_2311_02671.paper_rot_formula_counterexample`. The repaired half-turns
$R_i = -\mathbf{1} + 2 e_i \otimes e_i \in SO(3)$ (`Papers.arxiv_2311_02671.axisHalfTurn`) satisfy
$\frac{1}{4}(\mathbf{1} + \sum_{i=1}^3 R_i) = 0$
(`Papers.arxiv_2311_02671.avg_axisHalfTurn_eq_zero`).
-/

@[expose] public section

open scoped NNReal ENNReal Matrix.Norms.Frobenius
open MeasureTheory Set

namespace Papers.arxiv_2311_02671

/-! ### 1. Normalized Haar Averaging over $SO(3)$ -/

/-- The $SO(3)$-Haar average of an extended-real-valued function
$g : M^{3\times 3} \times M^{3\times 3} \times \mathbb{R} \to \overline{\mathbb{R}}$,
defined by shifting each $SO(3)$-orbit by its infimum and integrating against the normalized
Haar probability measure `Matrix.SpecialOrthogonalGroup.haarProbMeasure 3`. -/
noncomputable def haarAvgSO3
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) : EReal :=
  let m : EReal :=
    ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p.1, R.1 * p.2.1, p.2.2)
  if m = ⊤ then ⊤
  else if m = ⊥ then ⊥
  else
    (∫⁻ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (m.toReal : EReal)).toENNReal
        ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)).toEReal + (m.toReal : EReal)

/-- Definitional expansion of `haarAvgSO3`. -/
theorem haarAvgSO3_def
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) :
    haarAvgSO3 g p =
      let m : EReal :=
        ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p.1, R.1 * p.2.1, p.2.2)
      if m = ⊤ then ⊤
      else if m = ⊥ then ⊥
      else
        (∫⁻ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (m.toReal : EReal)).toENNReal
            ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)).toEReal + (m.toReal : EReal) :=
  rfl

/-- Unconditional left $SO(3)$-invariance of `haarAvgSO3 g` for any function `g`. -/
theorem isSO3LeftInvariant_haarAvgSO3
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal) :
    IsSO3LeftInvariant (haarAvgSO3 g) := by
  intro Q A H δ _
  have hm :
      (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        g (R.1 * (Q.1 * A), R.1 * (Q.1 * H), δ)) =
      (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * A, R.1 * H, δ)) := by
    have hcomp :
        (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          g (R.1 * (Q.1 * A), R.1 * (Q.1 * H), δ)) =
        fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          g ((Equiv.mulRight Q R).1 * A, (Equiv.mulRight Q R).1 * H, δ) := by
      ext R
      change g (R.1 * (Q.1 * A), R.1 * (Q.1 * H), δ) =
        g ((R * Q).1 * A, (R * Q).1 * H, δ)
      rw [Submonoid.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hcomp]
    exact Equiv.iInf_comp (Equiv.mulRight Q)
      (g := fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ g (R.1 * A, R.1 * H, δ))
  rw [haarAvgSO3_def, haarAvgSO3_def]
  dsimp only
  rw [hm]
  split_ifs with htop hbot
  · rfl
  · rfl
  · congr 2
    let m : EReal :=
      ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * A, R.1 * H, δ)
    let f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ≥0∞ :=
      fun R ↦ (g (R.1 * A, R.1 * H, δ) - (m.toReal : EReal)).toENNReal
    have hf :
        (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          (g (R.1 * (Q.1 * A), R.1 * (Q.1 * H), δ) - (m.toReal : EReal)).toENNReal) =
        fun R ↦ f (R * Q) := by
      ext R
      simp only [f, Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hf]
    exact MeasureTheory.lintegral_mul_right_eq_self f Q

/-- If `g` takes a constant real value `c` along the $SO(3)$-orbit of `p`, then
`haarAvgSO3 g p = c`. -/
theorem haarAvgSO3_of_const
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) (c : ℝ)
    (hconst : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      g (R.1 * p.1, R.1 * p.2.1, p.2.2) = (c : EReal)) :
    haarAvgSO3 g p = (c : EReal) := by
  have hm :
      (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        g (R.1 * p.1, R.1 * p.2.1, p.2.2)) = (c : EReal) := by
    simp_rw [hconst]
    exact ciInf_const
  rw [haarAvgSO3_def]
  dsimp only
  rw [hm]
  simp only [EReal.coe_ne_top, ite_false, EReal.coe_ne_bot, EReal.toReal_coe]
  simp_rw [hconst, EReal.sub_self (EReal.coe_ne_top c) (EReal.coe_ne_bot c), EReal.toENNReal_zero]
  simp

private theorem continuous_so3_orbit
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) :
    Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (R.1 * p.1, R.1 * p.2.1, p.2.2)) :=
  (continuous_subtype_val.mul continuous_const).prodMk
    ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)

private theorem iInf_so3_orbit_attained
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_lsc : LowerSemicontinuous g)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) :
    ∃ R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        g (R.1 * p.1, R.1 * p.2.1, p.2.2)) =
      g (R₀.1 * p.1, R₀.1 * p.2.1, p.2.2) := by
  have hlsc : LowerSemicontinuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      g (R.1 * p.1, R.1 * p.2.1, p.2.2)) :=
    fun R ↦ (hg_lsc _).comp (continuous_so3_orbit p).continuousAt
  obtain ⟨R₀, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ), mem_univ _⟩
    isCompact_univ (hlsc.lowerSemicontinuousOn _)
  refine ⟨R₀, le_antisymm (iInf_le _ R₀) (le_iInf fun R ↦ hmin (mem_univ R))⟩

/-- If `g` is lower semicontinuous and never takes `⊥`, then `haarAvgSO3 g` never takes `⊥`. -/
theorem haarAvgSO3_ne_bot
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_lsc : LowerSemicontinuous g) (hg_bot : ∀ p, g p ≠ ⊥)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) :
    haarAvgSO3 g p ≠ ⊥ := by
  obtain ⟨R₀, hR₀⟩ := iInf_so3_orbit_attained hg_lsc p
  have hm_ne_bot :
      (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        g (R.1 * p.1, R.1 * p.2.1, p.2.2)) ≠ ⊥ := by
    rw [hR₀]
    exact hg_bot _
  rw [haarAvgSO3_def]
  dsimp only
  split_ifs
  · simp
  · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩

private theorem toENNReal_sub_shift {x : EReal} {c₀ d : ℝ} (hx : (c₀ : EReal) ≤ x) (hd : d ≤ c₀) :
    (x - (d : EReal)).toENNReal = (x - (c₀ : EReal)).toENNReal + ENNReal.ofReal (c₀ - d) := by
  induction x using EReal.rec with
  | bot => exact absurd hx (by simp)
  | top =>
    have h1 : (⊤ : EReal) - (d : EReal) = ⊤ := EReal.top_sub_coe d
    have h2 : (⊤ : EReal) - (c₀ : EReal) = ⊤ := EReal.top_sub_coe c₀
    rw [h1, h2, EReal.toENNReal_top, top_add]
  | coe y =>
    have hy : c₀ ≤ y := EReal.coe_le_coe_iff.mp hx
    rw [← EReal.coe_sub, ← EReal.coe_sub,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hy) (sub_nonneg.mpr hd)]
    ring_nf

private theorem toENNReal_sub_le_add_ofReal {x : EReal} {z : ℝ≥0∞} {c d : ℝ}
    (hx : x ≤ z.toEReal + (c : EReal)) (hd : d ≤ c) :
    (x - (d : EReal)).toENNReal ≤ z + ENNReal.ofReal (c - d) := by
  by_cases hz : z = ⊤
  · subst hz
    simp
  · lift z to ℝ≥0 using hz
    have hle : x ≤ (((z : ℝ) + c : ℝ) : EReal) := by
      simpa [EReal.coe_nnreal_eq_coe_real, EReal.coe_add] using hx
    have hsub : x - (d : EReal) ≤ (((z : ℝ) + (c - d) : ℝ) : EReal) := by
      calc
        x - (d : EReal) ≤ (((z : ℝ) + c : ℝ) : EReal) - (d : EReal) :=
          EReal.sub_le_sub hle le_rfl
        _ = (((z : ℝ) + (c - d) : ℝ) : EReal) := by
          rw [← EReal.coe_sub]
          congr 1
          ring
    calc
      (x - (d : EReal)).toENNReal ≤ ((((z : ℝ) + (c - d) : ℝ) : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal hsub
      _ = ENNReal.ofReal ((z : ℝ) + (c - d)) := by
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      _ = (z : ℝ≥0∞) + ENNReal.ofReal (c - d) := by
        rw [ENNReal.ofReal_add z.coe_nonneg (sub_nonneg.mpr hd), ENNReal.ofReal_coe_nnreal]

private theorem measurable_sub_toENNReal (c : ℝ) :
    Measurable (fun x : EReal ↦ (x - (c : EReal)).toENNReal) := by
  have hsub : Continuous (fun x : EReal ↦ x + ((-c : ℝ) : EReal)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot (-c)))
        (Or.inr (EReal.coe_ne_top (-c)))).comp
        (continuous_id.prodMk continuous_const).continuousAt
  have hfn : (fun x : EReal ↦ (x - (c : EReal)).toENNReal) =
      EReal.toENNReal ∘ (fun x : EReal ↦ x + ((-c : ℝ) : EReal)) := by
    ext x
    simp [sub_eq_add_neg, EReal.coe_neg]
  rw [hfn]
  exact (EReal.continuous_toENNReal.comp hsub).measurable

private theorem lintegral_le_of_haarAvgSO3_le
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ} {r : ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_bot : ∀ q, g q ≠ ⊥)
    (hle : haarAvgSO3 g p ≤ (r : EReal)) :
    let m : EReal :=
      ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p.1, R.1 * p.2.1, p.2.2)
    m = (m.toReal : EReal) ∧
      m.toReal ≤ r ∧
      (∫⁻ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (m.toReal : EReal)).toENNReal
          ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)) ≤ ENNReal.ofReal (r - m.toReal) := by
  intro m
  obtain ⟨R₀, hR₀⟩ := iInf_so3_orbit_attained hg_lsc p
  have hm_ne_bot : m ≠ ⊥ := by
    change (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      g (R.1 * p.1, R.1 * p.2.1, p.2.2)) ≠ ⊥
    rw [hR₀]
    exact hg_bot _
  rw [haarAvgSO3_def] at hle
  dsimp only at hle
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    simp [m, htop] at hle
  have hm_eq : m = (m.toReal : EReal) := (EReal.coe_toReal hm_ne_top hm_ne_bot).symm
  have hint_le :
      (∫⁻ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (m.toReal : EReal)).toENNReal
          ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)).toEReal + (m.toReal : EReal) ≤
        (r : EReal) := by
    simpa [m, hm_ne_top, hm_ne_bot] using hle
  set I : ℝ≥0∞ :=
    ∫⁻ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (m.toReal : EReal)).toENNReal
        ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure 3)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hint_le
    exact absurd hint_le (by simp)
  lift I to ℝ≥0 using hI_ne_top with t ht
  rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at hint_le
  refine ⟨hm_eq, by linarith [t.coe_nonneg], ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Convexity of the real epigraph of `haarAvgSO3 g` when `g` is lower semicontinuous, has a
convex real epigraph, and never takes `⊥`. -/
theorem convex_epigraph_haarAvgSO3
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g q.1 ≤ (q.2 : EReal)})
    (hg_bot : ∀ q, g q ≠ ⊥) :
    Convex ℝ {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      haarAvgSO3 g q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨p₁, r₁⟩ h₁ ⟨p₂, r₂⟩ h₂ a b ha hb hab
  change haarAvgSO3 g (a • p₁ + b • p₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  change haarAvgSO3 g p₁ ≤ (r₁ : EReal) at h₁
  change haarAvgSO3 g p₂ ≤ (r₂ : EReal) at h₂
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using h₁
  set μ := Matrix.SpecialOrthogonalGroup.haarProbMeasure 3
  set p := a • p₁ + b • p₂
  set m₁ : EReal :=
    ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2)
  set m₂ : EReal :=
    ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2)
  set m : EReal :=
    ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g (R.1 * p.1, R.1 * p.2.1, p.2.2)
  obtain ⟨hm₁_eq, hm₁_le, hI₁⟩ := lintegral_le_of_haarAvgSO3_le hg_lsc hg_bot h₁
  obtain ⟨hm₂_eq, hm₂_le, hI₂⟩ := lintegral_le_of_haarAvgSO3_le hg_lsc hg_bot h₂
  set c₁ : ℝ := m₁.toReal
  set c₂ : ℝ := m₂.toReal
  set c : ℝ := a * c₁ + b * c₂
  let u₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ≥0∞ :=
    fun R ↦ (g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) - (c₁ : EReal)).toENNReal
  let u₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ≥0∞ :=
    fun R ↦ (g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) - (c₂ : EReal)).toENNReal
  have hu₁_meas : Measurable u₁ :=
    (measurable_sub_toENNReal c₁).comp
      (LowerSemicontinuous.measurable
        (fun R ↦ (hg_lsc _).comp (continuous_so3_orbit p₁).continuousAt))
  have hu₂_meas : Measurable u₂ :=
    (measurable_sub_toENNReal c₂).comp
      (LowerSemicontinuous.measurable
        (fun R ↦ (hg_lsc _).comp (continuous_so3_orbit p₂).continuousAt))
  have hpoint : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      g (R.1 * p.1, R.1 * p.2.1, p.2.2) ≤
        (ENNReal.ofReal a * u₁ R + ENNReal.ofReal b * u₂ R).toEReal + (c : EReal) := by
    intro R
    by_cases ht₁ : g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) = ⊤
    · have hu₁_top : u₁ R = ⊤ := by simp [u₁, ht₁]
      have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha').ne'
      simp [hu₁_top, ENNReal.mul_top ha_ne]
    by_cases ht₂ : g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) = ⊤
    · have hu₂_top : u₂ R = ⊤ := by simp [u₂, ht₂]
      have hb_ne : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb').ne'
      simp [hu₂_top, ENNReal.mul_top hb_ne]
    have hb₁ : g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) ≠ ⊥ := hg_bot _
    have hb₂ : g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) ≠ ⊥ := hg_bot _
    set y₁ : ℝ := (g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2)).toReal
    set y₂ : ℝ := (g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2)).toReal
    have hy₁_eq : g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) = (y₁ : EReal) :=
      (EReal.coe_toReal ht₁ hb₁).symm
    have hy₂_eq : g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) = (y₂ : EReal) :=
      (EReal.coe_toReal ht₂ hb₂).symm
    have hcy₁ : c₁ ≤ y₁ := by
      have : (c₁ : EReal) ≤ (y₁ : EReal) := by
        rw [← hm₁_eq, ← hy₁_eq]
        exact iInf_le _ R
      exact EReal.coe_le_coe_iff.mp this
    have hcy₂ : c₂ ≤ y₂ := by
      have : (c₂ : EReal) ≤ (y₂ : EReal) := by
        rw [← hm₂_eq, ← hy₂_eq]
        exact iInf_le _ R
      exact EReal.coe_le_coe_iff.mp this
    have hcomb :
        (R.1 * p.1, R.1 * p.2.1, p.2.2) =
          a • (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) + b • (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) := by
      ext <;> simp [p, Matrix.mul_add]
    have hmem₁ : ((R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2), y₁) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (R.1 * p₁.1, R.1 * p₁.2.1, p₁.2.2) ≤ (y₁ : EReal)
      rw [hy₁_eq]
    have hmem₂ : ((R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2), y₂) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (R.1 * p₂.1, R.1 * p₂.2.1, p₂.2.2) ≤ (y₂ : EReal)
      rw [hy₂_eq]
    have hconv_pt :
        g (R.1 * p.1, R.1 * p.2.1, p.2.2) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal) := by
      have hmem := hg_conv hmem₁ hmem₂ ha hb hab
      simpa [hcomb] using hmem
    have hu₁_eq : u₁ R = ENNReal.ofReal (y₁ - c₁) := by
      simp only [u₁, hy₁_eq, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have hu₂_eq : u₂ R = ENNReal.ofReal (y₂ - c₂) := by
      simp only [u₂, hy₂_eq, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have hrhs :
        (ENNReal.ofReal a * u₁ R + ENNReal.ofReal b * u₂ R).toEReal + (c : EReal) =
          ((a * y₁ + b * y₂ : ℝ) : EReal) := by
      have hnn : 0 ≤ a * (y₁ - c₁) + b * (y₂ - c₂) := by nlinarith
      rw [hu₁_eq, hu₂_eq, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr hcy₁))
          (mul_nonneg hb (sub_nonneg.mpr hcy₂)),
        EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_add]
      congr 1
      dsimp only [c]
      ring
    rw [hrhs]
    exact hconv_pt
  have hI₁_lt : ∫⁻ R, u₁ R ∂μ < ⊤ := lt_of_le_of_lt hI₁ ENNReal.ofReal_lt_top
  have hI₂_lt : ∫⁻ R, u₂ R ∂μ < ⊤ := lt_of_le_of_lt hI₂ ENNReal.ofReal_lt_top
  have hae₁ : ∀ᵐ R ∂μ, u₁ R < ⊤ := ae_lt_top hu₁_meas hI₁_lt.ne
  have hae₂ : ∀ᵐ R ∂μ, u₂ R < ⊤ := ae_lt_top hu₂_meas hI₂_lt.ne
  obtain ⟨R₀, hR₀₁, hR₀₂⟩ := (hae₁.and hae₂).exists
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    have hle₀ := hpoint R₀
    have htop₀ : g (R₀.1 * p.1, R₀.1 * p.2.1, p.2.2) = ⊤ :=
      top_unique (htop ▸ iInf_le _ R₀)
    rw [htop₀] at hle₀
    have hfin : ENNReal.ofReal a * u₁ R₀ + ENNReal.ofReal b * u₂ R₀ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR₀₁,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR₀₂⟩
    have hlt_top :
        (ENNReal.ofReal a * u₁ R₀ + ENNReal.ofReal b * u₂ R₀).toEReal + (c : EReal) < ⊤ := by
      have hne : (ENNReal.ofReal a * u₁ R₀ + ENNReal.ofReal b * u₂ R₀) ≠ ⊤ := hfin.ne
      lift ENNReal.ofReal a * u₁ R₀ + ENNReal.ofReal b * u₂ R₀ to ℝ≥0 using hne with t ht
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    exact hlt_top.not_ge hle₀
  obtain ⟨Rmin, hRmin⟩ := iInf_so3_orbit_attained hg_lsc p
  have hm_ne_bot : m ≠ ⊥ := by
    change (⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      g (R.1 * p.1, R.1 * p.2.1, p.2.2)) ≠ ⊥
    rw [hRmin]
    exact hg_bot _
  set c₀ : ℝ := m.toReal
  have hm_eq : m = (c₀ : EReal) := (EReal.coe_toReal hm_ne_top hm_ne_bot).symm
  set d : ℝ := min c₀ c
  have hdc₀ : d ≤ c₀ := min_le_left _ _
  have hdc : d ≤ c := min_le_right _ _
  let u : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ≥0∞ :=
    fun R ↦ (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (c₀ : EReal)).toENNReal
  have hshift_eq :
      (∫⁻ R, (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (d : EReal)).toENNReal ∂μ) =
        (∫⁻ R, u R ∂μ) + ENNReal.ofReal (c₀ - d) := by
    have hpt :
        (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (d : EReal)).toENNReal) =
        fun R ↦ u R + ENNReal.ofReal (c₀ - d) := by
      ext R
      have hge : (c₀ : EReal) ≤ g (R.1 * p.1, R.1 * p.2.1, p.2.2) := by
        rw [← hm_eq]
        exact iInf_le _ R
      exact toENNReal_sub_shift hge hdc₀
    rw [hpt, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hpt_le : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (d : EReal)).toENNReal ≤
        ENNReal.ofReal a * u₁ R + ENNReal.ofReal b * u₂ R + ENNReal.ofReal (c - d) :=
    fun R ↦ toENNReal_sub_le_add_ofReal (hpoint R) hdc
  have hint_bound :
      (∫⁻ R, u R ∂μ) + ENNReal.ofReal (c₀ - d) ≤ ENNReal.ofReal (a * r₁ + b * r₂ - d) := by
    calc
      (∫⁻ R, u R ∂μ) + ENNReal.ofReal (c₀ - d)
          = ∫⁻ R, (g (R.1 * p.1, R.1 * p.2.1, p.2.2) - (d : EReal)).toENNReal ∂μ :=
        hshift_eq.symm
      _ ≤ ∫⁻ R, (ENNReal.ofReal a * u₁ R + ENNReal.ofReal b * u₂ R +
            ENNReal.ofReal (c - d)) ∂μ := lintegral_mono hpt_le
      _ = ENNReal.ofReal a * (∫⁻ R, u₁ R ∂μ) + ENNReal.ofReal b * (∫⁻ R, u₂ R ∂μ) +
            ENNReal.ofReal (c - d) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_add_left (hu₁_meas.const_mul _),
          lintegral_const_mul _ hu₁_meas, lintegral_const_mul _ hu₂_meas,
          lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal (r₁ - c₁) +
            ENNReal.ofReal b * ENNReal.ofReal (r₂ - c₂) + ENNReal.ofReal (c - d) := by
        gcongr
      _ = ENNReal.ofReal (a * r₁ + b * r₂ - d) := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr hm₁_le))
            (mul_nonneg hb (sub_nonneg.mpr hm₂_le)),
          ← ENNReal.ofReal_add (by nlinarith) (sub_nonneg.mpr hdc)]
        congr 1
        dsimp only [c]
        ring
  have hIu_ne_top : (∫⁻ R, u R ∂μ) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hint_bound
    exact absurd (lt_of_le_of_lt hint_bound ENNReal.ofReal_lt_top) (lt_irrefl ⊤)
  set Iu : ℝ≥0∞ := ∫⁻ R, u R ∂μ
  lift Iu to ℝ≥0 using hIu_ne_top with t ht
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add t.coe_nonneg (sub_nonneg.mpr hdc₀)] at hint_bound
  have hreal_le : (t : ℝ) + (c₀ - d) ≤ a * r₁ + b * r₂ - d := by
    have hnn : 0 ≤ a * r₁ + b * r₂ - d := by
      have : c ≤ a * r₁ + b * r₂ := by dsimp only [c]; nlinarith
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hint_bound
  have hIu_eq : (∫⁻ R, u R ∂μ) = (t : ℝ≥0∞) := ht.symm
  rw [haarAvgSO3_def]
  dsimp only
  change (if m = ⊤ then ⊤ else if m = ⊥ then ⊥ else
    (∫⁻ R, u R ∂μ).toEReal + (c₀ : EReal)) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  simp only [hm_ne_top, hm_ne_bot, ↓reduceIte, hIu_eq, EReal.coe_nnreal_eq_coe_real,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Any frame-indifferent polyconvex 3D free-energy density with a lower semicontinuous convex
representation admitting no `-∞` values admits an $SO(3)$-left-invariant convex representation
via Haar averaging over $SO(3)$. -/
theorem exists_so3Invariant_polyconvex_rep
    {ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hψ_fi : IsFrameIndifferent3D ψ)
    (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g q.1 ≤ (q.2 : EReal)})
    (hg_bot : ∀ q, g q ≠ ⊥)
    (hg_rep : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
      g (A, cof3 A, A.det) = (ψ A : EReal)) :
    IsSO3LeftInvariant (haarAvgSO3 g) ∧
    Convex ℝ {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      haarAvgSO3 g q.1 ≤ (q.2 : EReal)} ∧
    (∀ q, haarAvgSO3 g q ≠ ⊥) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
      haarAvgSO3 g (A, cof3 A, A.det) = (ψ A : EReal)) := by
  refine ⟨isSO3LeftInvariant_haarAvgSO3 g, convex_epigraph_haarAvgSO3 hg_lsc hg_conv hg_bot,
    haarAvgSO3_ne_bot hg_lsc hg_bot, fun A hA ↦ ?_⟩
  refine haarAvgSO3_of_const g (A, cof3 A, A.det) (ψ A) fun R ↦ ?_
  have hdet : (R.1 * A).det = A.det := by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, one_mul]
  have hpos : 0 < (R.1 * A).det := hdet.symm ▸ hA
  calc
    g (R.1 * A, R.1 * cof3 A, A.det)
        = g (R.1 * A, cof3 (R.1 * A), (R.1 * A).det) := by rw [cof3_mul_so3, hdet]
    _ = (ψ (R.1 * A) : EReal) := hg_rep (R.1 * A) hpos
    _ = (ψ A : EReal) := by rw [hψ_fi R A hA]

/-! ### 2. Zero in the Convex Hull of $SO(3)$ and the Factor-of-2 Discrepancy at Line 615 -/

/-- The unscaled matrix $R_i^{\mathrm{paper}} = -\mathbf{1} + e_i \otimes e_i$ written on line 615
of the source preprint (missing a factor of $2$). -/
def paperRot (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1)

/-- Definitional expansion of `paperRot`. -/
theorem paperRot_def (i : Fin 3) :
    paperRot i =
      -(1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) := rfl

@[simp, grind =]
theorem paperRot_apply (i r c : Fin 3) :
    paperRot i r c = -(1 : Matrix (Fin 3) (Fin 3) ℝ) r c +
      Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ) r *
        Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ) c := rfl

/-- Counterexample witnessing the missing factor of $2$ at line 615 of the source preprint: each
matrix $R_i^{\mathrm{paper}} = -\mathbf{1} + e_i \otimes e_i$ has determinant $0$ (hence does not
lie in $SO(3)$), and
$\frac{1}{4}(\mathbf{1} + \sum_{i=0}^2 R_i^{\mathrm{paper}}) = -\frac{1}{4}\mathbf{1} \neq 0$. -/
theorem paper_rot_formula_counterexample :
    (∀ i : Fin 3, (paperRot i).det = 0) ∧
    (∀ i : Fin 3, paperRot i ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, paperRot i) =
      -(1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, paperRot i) ≠ 0 := by
  have hdet : ∀ i : Fin 3, (paperRot i).det = 0 := by
    intro i
    rw [Matrix.det_fin_three]
    fin_cases i <;>
      simp [paperRot_apply]
  have hnotmem : ∀ i : Fin 3, paperRot i ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    intro i hi
    have h1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hi).2
    rw [hdet i] at h1
    exact zero_ne_one h1
  have havg :
      (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, paperRot i) =
        -(1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext r c
    simp only [Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_three, paperRot_apply,
      Matrix.one_apply, Pi.single_apply, smul_eq_mul]
    fin_cases r <;> fin_cases c <;> norm_num
  have hne :
      (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, paperRot i) ≠ 0 := by
    rw [havg]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp at h00
  exact ⟨hdet, hnotmem, havg, hne⟩

/-- The coordinate half-turn $R_i = -\mathbf{1} + 2 e_i \otimes e_i \in SO(3)$ (rotation by $\pi$
around the $i$-th coordinate axis), repairing the missing factor of $2$ in line 615 of the
source preprint. -/
def axisHalfTurn (i : Fin 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨-(1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (2 : ℝ) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1), by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Unitary.mem_iff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext r c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply,
        Fin.sum_univ_three, smul_eq_mul]
      fin_cases i <;> fin_cases r <;> fin_cases c <;> norm_num
    · ext r c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply,
        Fin.sum_univ_three, smul_eq_mul]
      fin_cases i <;> fin_cases r <;> fin_cases c <;> norm_num
    · rw [Matrix.det_fin_three]
      fin_cases i <;>
        simp [Matrix.vecMulVec_apply] <;> norm_num⟩

/-- Definitional expansion of the underlying matrix of `axisHalfTurn`. -/
theorem axisHalfTurn_def (i : Fin 3) :
    (axisHalfTurn i).1 =
      -(1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) := rfl

@[simp, grind =]
theorem axisHalfTurn_coe_apply (i r c : Fin 3) :
    (axisHalfTurn i).1 r c =
      -(1 : Matrix (Fin 3) (Fin 3) ℝ) r c +
        2 * (Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ) r *
          Pi.single (M := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ) c) := rfl

/-- The identity matrix and the three coordinate half-turns average to $0$:
$\frac{1}{4}(\mathbf{1} + \sum_{i=0}^2 R_i) = 0$. -/
theorem avg_axisHalfTurn_eq_zero :
    (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, (axisHalfTurn i).1) = 0 := by
  ext r c
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
    Fin.sum_univ_three, axisHalfTurn_coe_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
  fin_cases r <;> fin_cases c <;> norm_num

/-- The zero matrix lies in the convex hull of $SO(3)$ in $M^{3\times 3}$. -/
theorem zero_mem_convexHull_so3 :
    (0 : Matrix (Fin 3) (Fin 3) ℝ) ∈
      convexHull ℝ (Set.range (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hmem : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      R.1 ∈ convexHull ℝ (Set.range (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ)) :=
    fun R ↦ subset_convexHull ℝ _ ⟨R, rfl⟩
  have hc := convex_convexHull ℝ
    (Set.range (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ))
  have h01 := hc (hmem 1) (hmem (axisHalfTurn 0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h23 := hc (hmem (axisHalfTurn 1)) (hmem (axisHalfTurn 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hall := hc h01 h23
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [Submonoid.coe_one] at hall
  have heq :
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (1 / 2 : ℝ) • (axisHalfTurn 0).1) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (axisHalfTurn 1).1 +
          (1 / 2 : ℝ) • (axisHalfTurn 2).1) = 0 := by
    calc
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (1 / 2 : ℝ) • (axisHalfTurn 0).1) +
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (axisHalfTurn 1).1 +
            (1 / 2 : ℝ) • (axisHalfTurn 2).1)
          = (1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ i : Fin 3, (axisHalfTurn i).1) := by
        rw [Fin.sum_univ_three]
        simp only [smul_add, smul_smul]
        norm_num
        abel
      _ = 0 := avg_axisHalfTurn_eq_zero
  rwa [heq] at hall

private theorem half_turn_avg_mul_eq_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * M) +
        (1 / 2 : ℝ) • ((axisHalfTurn 0).1 * M)) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((axisHalfTurn 1).1 * M) +
        (1 / 2 : ℝ) • ((axisHalfTurn 2).1 * M)) = 0 := by
  calc
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * M) +
          (1 / 2 : ℝ) • ((axisHalfTurn 0).1 * M)) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((axisHalfTurn 1).1 * M) +
          (1 / 2 : ℝ) • ((axisHalfTurn 2).1 * M))
        = ((1 / 4 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
            ∑ i : Fin 3, (axisHalfTurn i).1)) * M := by
      rw [Fin.sum_univ_three]
      simp only [Submonoid.coe_one, Matrix.smul_mul, Matrix.add_mul, smul_add, smul_smul]
      norm_num
      abel
    _ = 0 := by rw [avg_axisHalfTurn_eq_zero, Matrix.zero_mul]

/-- Any $SO(3)$-left-invariant convex function $g$ never taking `⊥` at $\delta = 0$ achieves its
global minimum on the hyperplane $\delta = 0$ at the origin: $g(0, 0, 0) \le g(A, H, 0)$. -/
theorem so3Invariant_zero_le
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)})
    (hg_inv : IsSO3LeftInvariant g)
    (hg_bot : ∀ A H, g (A, H, 0) ≠ ⊥)
    (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    g (0, 0, 0) ≤ g (A, H, 0) := by
  by_cases htop : g (A, H, 0) = ⊤
  · rw [htop]
    exact le_top
  set r : ℝ := (g (A, H, 0)).toReal
  have hr : g (A, H, 0) = (r : EReal) := (EReal.coe_toReal htop (hg_bot A H)).symm
  have hmem : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ((R.1 * A, R.1 * H, (0 : ℝ)), r) ∈
        {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g p.1 ≤ (p.2 : EReal)} := by
    intro R
    change g (R.1 * A, R.1 * H, 0) ≤ (r : EReal)
    rw [hg_inv R A H 0 le_rfl, hr]
  have h01 := hg_conv (hmem 1) (hmem (axisHalfTurn 0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h23 := hg_conv (hmem (axisHalfTurn 1)) (hmem (axisHalfTurn 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hall := hg_conv h01 h23
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change g _ ≤ _ at hall
  have hpt :
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * A,
            (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * H, (0 : ℝ)) +
          (1 / 2 : ℝ) • ((axisHalfTurn 0).1 * A, (axisHalfTurn 0).1 * H, (0 : ℝ))) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((axisHalfTurn 1).1 * A, (axisHalfTurn 1).1 * H, (0 : ℝ)) +
          (1 / 2 : ℝ) • ((axisHalfTurn 2).1 * A, (axisHalfTurn 2).1 * H, (0 : ℝ))) =
        (0, 0, 0) := by
    refine Prod.ext (half_turn_avg_mul_eq_zero A) (Prod.ext (half_turn_avg_mul_eq_zero H) ?_)
    simp
  have hr_eq :
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r) = r := by
    simp only [smul_eq_mul]
    ring
  have hall' : g ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * A,
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * H, (0 : ℝ)) +
      (1 / 2 : ℝ) • ((axisHalfTurn 0).1 * A, (axisHalfTurn 0).1 * H, (0 : ℝ))) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((axisHalfTurn 1).1 * A, (axisHalfTurn 1).1 * H, (0 : ℝ)) +
      (1 / 2 : ℝ) • ((axisHalfTurn 2).1 * A, (axisHalfTurn 2).1 * H, (0 : ℝ)))) ≤
    (((1 / 2 : ℝ) • ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r) : ℝ) : EReal) := hall
  rw [hpt, hr_eq, ← hr] at hall'
  exact hall'

/-- Consequence of `so3Invariant_zero_le`: if $g(0, 0, 0) = \infty$, then $g(A, H, 0) = \infty$
for all $A, H \in M^{3\times 3}$. -/
theorem so3Invariant_eq_top_of_zero_eq_top
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)})
    (hg_inv : IsSO3LeftInvariant g)
    (hg_bot : ∀ A H, g (A, H, 0) ≠ ⊥)
    (h0 : g (0, 0, 0) = ⊤) (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    g (A, H, 0) = ⊤ :=
  top_unique (h0 ▸ so3Invariant_zero_le hg_conv hg_inv hg_bot A H)

/-! ### 3. Obstruction to Open-Set Finiteness at $\delta = 0$ -/

/-- If an $SO(3)$-left-invariant convex representation $g$ of $\psi$ is finite on a nonempty open
set at $\delta = 0$ and finite on $\delta > 0$, then $\psi$ is bounded above on a neighborhood
of $0$ in $M^{3\times 3}_+$. -/
theorem bounded_near_zero_of_so3Invariant_finite_on_open
    {ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ A H δ, 0 ≤ δ → g (A, H, δ) ≠ ⊥)
    (hg_top_pos : ∀ A H δ, 0 < δ → g (A, H, δ) ≠ ⊤)
    (hg_inv : IsSO3LeftInvariant g)
    (hg_rep : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
      g (A, cof3 A, A.det) = (ψ A : EReal))
    {U : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ)}
    (hU_open : IsOpen U) (hU_nonempty : U.Nonempty)
    (hU_fin : ∀ p ∈ U, g (p.1, p.2, 0) ≠ ⊤) :
    ∃ r > 0, ∃ M : ℝ, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → ‖A‖ < r → ψ A ≤ M := by
  let V : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
    ⋃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        (R⁻¹.1 * p.1, R⁻¹.1 * p.2)) ⁻¹' U
  have hV_open : IsOpen V := by
    refine isOpen_iUnion fun R ↦ hU_open.preimage ?_
    exact (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hV_fin : ∀ p ∈ V, g (p.1, p.2, 0) ≠ ⊤ := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨R, hR⟩
    have hfin := hU_fin _ hR
    rwa [hg_inv R⁻¹ p.1 p.2 0 le_rfl] at hfin
  let W : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) := convexHull ℝ V
  have hW_open : IsOpen W := hV_open.convexHull
  have hW_conv : Convex ℝ W := convex_convexHull ℝ V
  have hS0_conv : Convex ℝ {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
      g (p.1, p.2, 0) ≠ ⊤} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    set r₁ : ℝ := (g (p₁.1, p₁.2, 0)).toReal
    set r₂ : ℝ := (g (p₂.1, p₂.2, 0)).toReal
    have hr₁ : g (p₁.1, p₁.2, 0) = (r₁ : EReal) :=
      (EReal.coe_toReal hp₁ (hg_bot p₁.1 p₁.2 0 le_rfl)).symm
    have hr₂ : g (p₂.1, p₂.2, 0) = (r₂ : EReal) :=
      (EReal.coe_toReal hp₂ (hg_bot p₂.1 p₂.2 0 le_rfl)).symm
    have hmem₁ : ((p₁.1, p₁.2, (0 : ℝ)), r₁) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₁.1, p₁.2, 0) ≤ (r₁ : EReal)
      rw [hr₁]
    have hmem₂ : ((p₂.1, p₂.2, (0 : ℝ)), r₂) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₂.1, p₂.2, 0) ≤ (r₂ : EReal)
      rw [hr₂]
    have hmem := hg_conv hmem₁ hmem₂ ha hb hab
    have hle : g ((a • p₁ + b • p₂).1, (a • p₁ + b • p₂).2, 0) ≤
        ((a * r₁ + b * r₂ : ℝ) : EReal) := by
      simpa using hmem
    intro htop
    rw [htop] at hle
    exact EReal.coe_ne_top (a * r₁ + b * r₂) (top_unique hle)
  have hW_fin : ∀ p ∈ W, g (p.1, p.2, 0) ≠ ⊤ :=
    convexHull_min (fun p hp ↦ hV_fin p hp) hS0_conv
  have h0_mem_W : (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ∈ W := by
    rcases hU_nonempty with ⟨⟨A₀, H₀⟩, hA₀⟩
    have horbit : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, (R.1 * A₀, R.1 * H₀) ∈ W := by
      intro R
      refine subset_convexHull ℝ V (mem_iUnion.mpr ⟨R, ?_⟩)
      change (R⁻¹.1 * (R.1 * A₀), R⁻¹.1 * (R.1 * H₀)) ∈ U
      have hinv : R⁻¹.1 * R.1 = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      simpa [← Matrix.mul_assoc, hinv] using hA₀
    have h01 := hW_conv (horbit 1) (horbit (axisHalfTurn 0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h23 := hW_conv (horbit (axisHalfTurn 1)) (horbit (axisHalfTurn 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hall := hW_conv h01 h23
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq :
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * A₀,
              (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * H₀) +
            (1 / 2 : ℝ) • ((axisHalfTurn 0).1 * A₀, (axisHalfTurn 0).1 * H₀)) +
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((axisHalfTurn 1).1 * A₀, (axisHalfTurn 1).1 * H₀) +
            (1 / 2 : ℝ) • ((axisHalfTurn 2).1 * A₀, (axisHalfTurn 2).1 * H₀)) = 0 :=
      Prod.ext (half_turn_avg_mul_eq_zero A₀) (half_turn_avg_mul_eq_zero H₀)
    rwa [heq] at hall
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0_mem_W
  set ρ : ℝ := ρ' / 2
  have hρ : 0 < ρ := half_pos hρ'
  have hclosed_sub : Metric.closedBall
      (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball
  let f₀ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun p ↦ (g (p.1, p.2, 0)).toReal
  let f₁ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun p ↦ (g (p.1, p.2, 1)).toReal
  have hf₀_conv : ConvexOn ℝ W f₀ := by
    refine ⟨hW_conv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
    have hr₁ : g (p₁.1, p₁.2, 0) = (f₀ p₁ : EReal) :=
      (EReal.coe_toReal (hW_fin p₁ hp₁) (hg_bot p₁.1 p₁.2 0 le_rfl)).symm
    have hr₂ : g (p₂.1, p₂.2, 0) = (f₀ p₂ : EReal) :=
      (EReal.coe_toReal (hW_fin p₂ hp₂) (hg_bot p₂.1 p₂.2 0 le_rfl)).symm
    have hp := hW_conv hp₁ hp₂ ha hb hab
    have hrp : g ((a • p₁ + b • p₂).1, (a • p₁ + b • p₂).2, 0) = (f₀ (a • p₁ + b • p₂) : EReal) :=
      (EReal.coe_toReal (hW_fin _ hp) (hg_bot _ _ 0 le_rfl)).symm
    have hmem₁ : ((p₁.1, p₁.2, (0 : ℝ)), f₀ p₁) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₁.1, p₁.2, 0) ≤ (f₀ p₁ : EReal)
      rw [hr₁]
    have hmem₂ : ((p₂.1, p₂.2, (0 : ℝ)), f₀ p₂) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₂.1, p₂.2, 0) ≤ (f₀ p₂ : EReal)
      rw [hr₂]
    have hmem := hg_conv hmem₁ hmem₂ ha hb hab
    have hle : (f₀ (a • p₁ + b • p₂) : EReal) ≤ ((a * f₀ p₁ + b * f₀ p₂ : ℝ) : EReal) := by
      rw [← hrp]
      simpa using hmem
    simpa [smul_eq_mul] using EReal.coe_le_coe_iff.mp hle
  have hf₁_conv : ConvexOn ℝ univ f₁ := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    have hr₁ : g (p₁.1, p₁.2, 1) = (f₁ p₁ : EReal) :=
      (EReal.coe_toReal (hg_top_pos p₁.1 p₁.2 1 zero_lt_one)
        (hg_bot p₁.1 p₁.2 1 zero_le_one)).symm
    have hr₂ : g (p₂.1, p₂.2, 1) = (f₁ p₂ : EReal) :=
      (EReal.coe_toReal (hg_top_pos p₂.1 p₂.2 1 zero_lt_one)
        (hg_bot p₂.1 p₂.2 1 zero_le_one)).symm
    have hrp : g ((a • p₁ + b • p₂).1, (a • p₁ + b • p₂).2, 1) = (f₁ (a • p₁ + b • p₂) : EReal) :=
      (EReal.coe_toReal (hg_top_pos _ _ 1 zero_lt_one) (hg_bot _ _ 1 zero_le_one)).symm
    have hmem₁ : ((p₁.1, p₁.2, (1 : ℝ)), f₁ p₁) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₁.1, p₁.2, 1) ≤ (f₁ p₁ : EReal)
      rw [hr₁]
    have hmem₂ : ((p₂.1, p₂.2, (1 : ℝ)), f₁ p₂) ∈
        {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g q.1 ≤ (q.2 : EReal)} := by
      change g (p₂.1, p₂.2, 1) ≤ (f₁ p₂ : EReal)
      rw [hr₂]
    have hmem := hg_conv hmem₁ hmem₂ ha hb hab
    have hle : (f₁ (a • p₁ + b • p₂) : EReal) ≤ ((a * f₁ p₁ + b * f₁ p₂ : ℝ) : EReal) := by
      rw [← hrp]
      simpa [hab] using hmem
    simpa [smul_eq_mul] using EReal.coe_le_coe_iff.mp hle
  have hf₀_cont : ContinuousOn f₀
      (Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ) :=
    (hf₀_conv.continuousOn hW_open).mono hclosed_sub
  have hf₁_cont : ContinuousOn f₁
      (Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ) :=
    (hf₁_conv.continuousOn isOpen_univ).mono (subset_univ _)
  have hcomp : IsCompact
      (Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ) :=
    isCompact_closedBall 0 ρ
  have hne_cb : (Metric.closedBall
      (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hρ.le⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hcomp.exists_isMaxOn hne_cb hf₀_cont
  obtain ⟨p₁, _, hp₁_max⟩ := hcomp.exists_isMaxOn hne_cb hf₁_cont
  let M : ℝ := max (f₀ p₀) (f₁ p₁)
  have hmap_cont : Continuous
      (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ((A, cof3 A), A.det)) :=
    (continuous_id.prodMk continuous_cof3).prodMk continuous_id.matrix_det
  have hmap_zero : (((0 : Matrix (Fin 3) (Fin 3) ℝ), cof3 0), (0 : Matrix (Fin 3) (Fin 3) ℝ).det) =
      ((0, 0), 0) := by
    simp [cof3_zero]
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hmap_cont.continuousAt (min ρ 1)
    (lt_min hρ zero_lt_one)
  refine ⟨r, hr, M, fun A hAdet hAnorm ↦ ?_⟩
  have hdist : dist (((A, cof3 A), A.det)) (((0, cof3 (0 : Matrix (Fin 3) (Fin 3) ℝ)),
      (0 : Matrix (Fin 3) (Fin 3) ℝ).det)) < min ρ 1 :=
    hr_ball (by simpa [dist_zero_right] using hAnorm)
  rw [hmap_zero, Prod.dist_eq, max_lt_iff] at hdist
  have hdist2 : ‖A.det‖ < min ρ 1 := by simpa [Real.dist_eq] using hdist.2
  have hpair_cb : (A, cof3 A) ∈
      Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ρ :=
    Metric.mem_closedBall.mpr ((lt_of_lt_of_le hdist.1 (min_le_left ρ 1)).le)
  have hdet_le_one : A.det ≤ 1 := by
    have hlt1 : ‖A.det‖ < 1 := lt_of_lt_of_le hdist2 (min_le_right ρ 1)
    rw [Real.norm_of_nonneg hAdet.le] at hlt1
    exact hlt1.le
  have hg0 : g (A, cof3 A, 0) ≤ (M : EReal) := by
    have heq : g (A, cof3 A, 0) = (f₀ (A, cof3 A) : EReal) :=
      (EReal.coe_toReal (hW_fin _ (hclosed_sub hpair_cb)) (hg_bot A (cof3 A) 0 le_rfl)).symm
    rw [heq, EReal.coe_le_coe_iff]
    exact (hp₀_max hpair_cb).trans (le_max_left _ _)
  have hg1 : g (A, cof3 A, 1) ≤ (M : EReal) := by
    have heq : g (A, cof3 A, 1) = (f₁ (A, cof3 A) : EReal) :=
      (EReal.coe_toReal (hg_top_pos A (cof3 A) 1 zero_lt_one)
        (hg_bot A (cof3 A) 1 zero_le_one)).symm
    rw [heq, EReal.coe_le_coe_iff]
    exact (hp₁_max hpair_cb).trans (le_max_right _ _)
  have hmem0 : ((A, cof3 A, (0 : ℝ)), M) ∈
      {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
        g q.1 ≤ (q.2 : EReal)} := hg0
  have hmem1 : ((A, cof3 A, (1 : ℝ)), M) ∈
      {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
        g q.1 ≤ (q.2 : EReal)} := hg1
  have hcomb := hg_conv hmem0 hmem1 (sub_nonneg.mpr hdet_le_one) hAdet.le (sub_add_cancel 1 A.det)
  have hpt_eq :
      (1 - A.det) • (A, cof3 A, (0 : ℝ)) + A.det • (A, cof3 A, (1 : ℝ)) =
        (A, cof3 A, A.det) := by
    ext <;> simp <;> ring
  have hM_eq : (1 - A.det) • M + A.det • M = M := by
    simp only [smul_eq_mul]
    ring
  have hle : g (A, cof3 A, A.det) ≤ (M : EReal) := by
    have hcomb' : g ((1 - A.det) • (A, cof3 A, (0 : ℝ)) + A.det • (A, cof3 A, (1 : ℝ))) ≤
        (((1 - A.det) • M + A.det • M : ℝ) : EReal) := hcomb
    rwa [hpt_eq, hM_eq] at hcomb'
  rw [hg_rep A hAdet, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Obstruction to open-set finiteness at $\delta = 0$: if an $SO(3)$-left-invariant convex
representation $g$ of $\psi$ is finite on a nonempty open set at $\delta = 0$ and finite on
$\delta > 0$, then $\psi$ cannot blow up as $\det A \to 0+$. -/
theorem not_blowsUpAsDetTendstoZero_of_so3Invariant_finite_on_open
    {ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)})
    (hg_bot : ∀ A H δ, 0 ≤ δ → g (A, H, δ) ≠ ⊥)
    (hg_top_pos : ∀ A H δ, 0 < δ → g (A, H, δ) ≠ ⊤)
    (hg_inv : IsSO3LeftInvariant g)
    (hg_rep : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
      g (A, cof3 A, A.det) = (ψ A : EReal))
    {U : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ)}
    (hU_open : IsOpen U) (hU_nonempty : U.Nonempty)
    (hU_fin : ∀ p ∈ U, g (p.1, p.2, 0) ≠ ⊤) :
    ¬ BlowsUpAsDetTendstoZero ψ := by
  obtain ⟨r, hr, M, hbound⟩ :=
    bounded_near_zero_of_so3Invariant_finite_on_open hg_conv hg_bot hg_top_pos hg_inv hg_rep
      hU_open hU_nonempty hU_fin
  intro hblow
  obtain ⟨δ, hδ, hge⟩ := hblow (M + 1)
  let n1 : ℝ := ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ + 1
  have hn1 : 0 < n1 := by positivity
  let c : ℝ := min (r / (2 * n1)) (min (δ / 2) (1 / 2))
  have hc_pos : 0 < c := lt_min (by positivity) (lt_min (half_pos hδ) (by norm_num))
  have hc_half : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc_δ : c ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_r : c ≤ r / (2 * n1) := min_le_left _ _
  let A : Matrix (Fin 3) (Fin 3) ℝ := c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hAdet : A.det = c ^ 3 := by
    simp [A, Fintype.card_fin]
  have hAdet_pos : 0 < A.det := by rw [hAdet]; positivity
  have hAdet_lt : A.det < δ := by
    rw [hAdet]
    have hsq : c ^ 2 ≤ c := by nlinarith
    have hcube : c ^ 3 ≤ c := by nlinarith
    linarith
  have hAnorm : ‖A‖ < r := by
    rw [show ‖A‖ = c * ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ by
      simp [A, norm_smul, Real.norm_of_nonneg hc_pos.le]]
    have hlt : c * ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ < c * n1 := by
      dsimp only [n1]
      nlinarith
    have hle : c * n1 ≤ r / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * n1)).mp hc_r
      linarith
    linarith
  have hleM := hbound A hAdet_pos hAnorm
  have hgeM := hge A hAdet_pos hAdet_lt
  linarith

end Papers.arxiv_2311_02671

end
