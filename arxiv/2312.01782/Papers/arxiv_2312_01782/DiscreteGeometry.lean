module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.Surface
public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangleEnergy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Metrics, Euclidean Triangle Geometry, and Discrete Gaussian Curvature

Discrete metrics on closed triangulated surfaces, Euclidean triangle area and angle formulas
with first-order angle derivatives, discrete Gaussian curvature, and the discrete Gauss--Bonnet
theorem for Paul Hafemann and Boris Vertman, *Extremals of determinants for Laplacians on
discrete surfaces* (`arXiv:2312.01782`).

## Main declarations

* `IsDiscreteMetric`, `isOpen_isDiscreteMetric`, `isDiscreteMetric_const`,
  `isDiscreteMetric_of_eq_on_edges`
* `triHeronSq`, `triArea`, `triArea_const_eq`, `triAngle`, `triAngle_eq_euclidAngle`,
  `triAngle_pos`, `triAngle_lt_pi`, `triAngle_add_eq_pi`, `cot_triAngle_eq`, `triAngle_const`,
  `eq_of_triAngle_eq_pi_div_three`, `differentiableAt_triAngle`, `differentiableAt_cot_triAngle`,
  `differentiableAt_triArea`, `deriv_triAngle_add_eq_zero`, `deriv_cot_triAngle_eq`
* `faceAngleAt`, `faceAngleAt_triple`, `faceAngleAt_pos`, `faceAngleAt_lt_pi`,
  `sum_faceAngleAt_eq_pi`, `discreteGaussianCurvature`,
  `sum_discreteGaussianCurvature_eq_two_pi_eulerChar`

## Source correspondence (`HafVer-final.tex`)

* Section 2, Definitions 2.1--2.2: `IsDiscreteMetric`, `isOpen_isDiscreteMetric`,
  `isDiscreteMetric_const`, `faceAngleAt`, `discreteGaussianCurvature`,
  `sum_discreteGaussianCurvature_eq_two_pi_eulerChar`.
* Section 5, `\eqref{tsum0}`: `deriv_triAngle_add_eq_zero`, `deriv_cot_triAngle_eq`.

## Formalization Notes

* Section 2, Definition 2.2 omits the factor $2$ in $2\pi - \sum_{t \in T_i} \alpha_i(t)$ on a
  closed triangulation; we use $2\pi$ so discrete Gauss--Bonnet holds.
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology

/-! ### Section 1: Discrete Metrics on Triangulated Surfaces -/

section DiscreteMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A discrete metric on a closed triangulated surface `T` assigns a positive real length `l e`
to every edge `e ∈ T.edges` such that the three edge lengths of every triangular face `f ∈ T.faces`
satisfy the strict Euclidean triangle inequalities. -/
def IsDiscreteMetric (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ T.edges, 0 < l e) ∧ ∀ f ∈ T.faces, ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f,
    i ≠ j → j ≠ k → i ≠ k → l s(i, j) < l s(j, k) + l s(k, i)

/-- Definitional unfolding of `IsDiscreteMetric`. -/
lemma isDiscreteMetric_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    IsDiscreteMetric T l = ((∀ e ∈ T.edges, 0 < l e) ∧ ∀ f ∈ T.faces,
      ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → j ≠ k → i ≠ k → l s(i, j) < l s(j, k) + l s(k, i)) := by
  rfl

/-- Characterization of `IsDiscreteMetric`. -/
@[simp, grind =]
lemma isDiscreteMetric_iff {T : DiscreteConformal.TriangulatedSurface V} {l : Sym2 V → ℝ} :
    IsDiscreteMetric T l ↔ (∀ e ∈ T.edges, 0 < l e) ∧ ∀ f ∈ T.faces,
      ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → j ≠ k → i ≠ k → l s(i, j) < l s(j, k) + l s(k, i) := by
  exact Iff.rfl

/-- Every edge has strictly positive length under a discrete metric. -/
lemma IsDiscreteMetric.edge_pos {T : DiscreteConformal.TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {e : Sym2 V} (he : e ∈ T.edges) : 0 < l e := hl.1 e he

/-- Strict triangle inequality on any face of a triangulated surface under a discrete metric. -/
lemma IsDiscreteMetric.tri_ineq {T : DiscreteConformal.TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) {i j k : V} (hi : i ∈ f)
    (hj : j ∈ f) (hk : k ∈ f) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    l s(i, j) < l s(j, k) + l s(k, i) := hl.2 f hf i hi j hj k hk hij hjk hik

/-- The set of discrete metrics on a finite triangulated surface `T` is open in `Sym2 V → ℝ`. -/
theorem isOpen_isDiscreteMetric (T : DiscreteConformal.TriangulatedSurface V) :
    IsOpen {l : Sym2 V → ℝ | IsDiscreteMetric T l} := by
  let TriIdx := {x : T.faces × V × V × V //
    x.2.1 ∈ x.1.1 ∧ x.2.2.1 ∈ x.1.1 ∧ x.2.2.2 ∈ x.1.1 ∧
    x.2.1 ≠ x.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.2}
  rw [show {l : Sym2 V → ℝ | IsDiscreteMetric T l} =
      (⋂ e : T.edges, {l : Sym2 V → ℝ | 0 < l e.1}) ∩
        (⋂ p : TriIdx, {l : Sym2 V → ℝ |
          l s(p.1.2.1, p.1.2.2.1) < l s(p.1.2.2.1, p.1.2.2.2) + l s(p.1.2.2.2, p.1.2.1)}) from by
    ext l; simp only [Set.mem_ofPred_eq, isDiscreteMetric_iff, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨he, htri⟩ ↦ ⟨fun e ↦ he e.1 e.2, fun p ↦ ?_⟩, fun ⟨he, htri⟩ ↦
      ⟨fun e h ↦ he ⟨e, h⟩, fun f hf i hi j hj k hk hij hjk hik ↦
        htri ⟨(⟨f, hf⟩, i, j, k), hi, hj, hk, hij, hjk, hik⟩⟩⟩
    rcases p with ⟨⟨⟨f, hf⟩, i, j, k⟩, h1, h2, h3, h4, h5, h6⟩
    exact htri f hf i h1 j h2 k h3 h4 h5 h6]
  exact IsOpen.inter
    (isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (continuous_apply e.1))
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply s(p.1.2.1, p.1.2.2.1))
      ((continuous_apply s(p.1.2.2.1, p.1.2.2.2)).add (continuous_apply s(p.1.2.2.2, p.1.2.1))))

/-- Any positive constant edge-length assignment `fun _ ↦ c` (`c > 0`) is a discrete metric. -/
theorem isDiscreteMetric_const (T : DiscreteConformal.TriangulatedSurface V) {c : ℝ}
    (hc : 0 < c) : IsDiscreteMetric T (fun _ ↦ c) := by
  rw [isDiscreteMetric_iff]; exact ⟨fun _ _ ↦ hc, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by linarith⟩

/-- Any edge-length assignment `l` equal to a positive constant `c > 0` on `T.edges` is a
discrete metric on `T`. -/
theorem isDiscreteMetric_of_eq_on_edges (T : DiscreteConformal.TriangulatedSurface V)
    {l : Sym2 V → ℝ} {c : ℝ} (hc : 0 < c) (hl : ∀ e ∈ T.edges, l e = c) :
    IsDiscreteMetric T l := by
  rw [isDiscreteMetric_iff]
  refine ⟨fun e he ↦ hl e he ▸ hc, fun f hf i hi j hj k hk hij hjk hik ↦ ?_⟩
  rw [hl _ (T.edge_mem_of_face f hf i hi j hj hij),
    hl _ (T.edge_mem_of_face f hf j hj k hk hjk),
    hl _ (T.edge_mem_of_face f hf k hk i hi hik.symm)]
  linarith

end DiscreteMetrics

/-! ### Section 2: Euclidean Triangle Geometry and Angle Derivatives -/

section EuclideanTriangles

/-- Heron's squared-area polynomial
$\frac{1}{4}(2 a^2 b^2 + 2 a^2 c^2 + 2 b^2 c^2 - a^4 - b^4 - c^4)$ for side lengths `a, b, c`. -/
noncomputable def triHeronSq (a b c : ℝ) : ℝ :=
  (2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 + 2 * b ^ 2 * c ^ 2 - a ^ 4 - b ^ 4 - c ^ 4) / 4

/-- Definitional unfolding of `triHeronSq`. -/
lemma triHeronSq_def (a b c : ℝ) : triHeronSq a b c =
    (2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 + 2 * b ^ 2 * c ^ 2 - a ^ 4 - b ^ 4 - c ^ 4) / 4 := by
  rfl

/-- Factored form of Heron's polynomial `triHeronSq`. -/
lemma triHeronSq_eq_mul (a b c : ℝ) :
    triHeronSq a b c = (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) / 4 := by
  rw [triHeronSq_def]; ring

/-- Positivity of `triHeronSq` for positive side lengths satisfying the strict triangle
inequalities. -/
lemma triHeronSq_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) : 0 < triHeronSq a b c := by
  rw [triHeronSq_eq_mul]
  have : 0 < (a + b + c) * (b + c - a) := mul_pos (by linarith) (by linarith)
  have : 0 < (c + a - b) * (a + b - c) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Area of a Euclidean triangle with side lengths `a, b, c`, given by Heron's formula
$\frac{1}{2}\sqrt{\mathrm{triHeronSq}(a, b, c)}$. -/
noncomputable def triArea (a b c : ℝ) : ℝ := Real.sqrt (triHeronSq a b c) / 2

/-- Definitional unfolding of `triArea`. -/
lemma triArea_def (a b c : ℝ) : triArea a b c = Real.sqrt (triHeronSq a b c) / 2 := by
  rfl

/-- Symmetry of `triArea a b c` in the second and third side lengths `b` and `c`. -/
lemma triArea_comm_right (a b c : ℝ) : triArea a b c = triArea a c b := by
  simp only [triArea_def, triHeronSq_def]; congr 2; ring

/-- Cyclic symmetry of `triArea a b c` under `(a, b, c) ↦ (b, c, a)`. -/
lemma triArea_cycle (a b c : ℝ) : triArea a b c = triArea b c a := by
  simp only [triArea_def, triHeronSq_def]; congr 2; ring

/-- `triArea` is always nonnegative. -/
lemma triArea_nonneg (a b c : ℝ) : 0 ≤ triArea a b c := by rw [triArea_def]; positivity

/-- Strict positivity of `triArea` for positive side lengths satisfying the strict triangle
inequalities. -/
lemma triArea_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) : 0 < triArea a b c := by
  rw [triArea_def]; exact div_pos (Real.sqrt_pos.mpr (triHeronSq_pos ha hb hc hab hbc hca)) two_pos

/-- Area of an equilateral triangle of side length `c ≥ 0`: $\frac{\sqrt{3}}{4} c^2$. -/
theorem triArea_const_eq {c : ℝ} (hc : 0 ≤ c) : triArea c c c = Real.sqrt 3 / 4 * c ^ 2 := by
  rw [triArea_def, triHeronSq_def,
    show (2 * c ^ 2 * c ^ 2 + 2 * c ^ 2 * c ^ 2 + 2 * c ^ 2 * c ^ 2 -
      c ^ 4 - c ^ 4 - c ^ 4) / 4 = 3 * (c * c / 2) ^ 2 by ring,
    Real.sqrt_mul zero_le_three, Real.sqrt_sq (div_nonneg (mul_nonneg hc hc) zero_le_two)]; ring

/-- Interior Euclidean angle opposite side `a` in a triangle with side lengths `a, b, c`, defined
by the law of cosines $\arccos\bigl(\frac{b^2 + c^2 - a^2}{2bc}\bigr)$. -/
noncomputable def triAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))

/-- Definitional unfolding of `triAngle`. -/
lemma triAngle_def (a b c : ℝ) :
    triAngle a b c = Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) := by
  rfl

/-- Symmetry of `triAngle a b c` in the adjacent side lengths `b` and `c`. -/
lemma triAngle_comm_right (a b c : ℝ) : triAngle a b c = triAngle a c b := by
  rw [triAngle_def, triAngle_def]; congr 1; ring

private lemma vertexScalingAdmissible_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    DiscreteConformal.IsVertexScalingAdmissible ![a, b, c] 0 := by
  rw [DiscreteConformal.isVertexScalingAdmissible_iff_tri]
  refine ⟨fun k ↦ by fin_cases k <;> assumption, fun k ↦ ?_⟩; fin_cases k <;> simp [*]

/-- Bridge between `triAngle` and `DiscreteConformal.euclidAngle` at the unscaled origin `u = 0`
with vertex-scaling weights for side lengths `![a, b, c]`. -/
theorem triAngle_eq_euclidAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    triAngle a b c =
      DiscreteConformal.euclidAngle (fun _ ↦ 0)
        (DiscreteConformal.vertexScalingWeight ![a, b, c]) 0 0 := by
  have hs : ∀ k : Fin 3, 0 ≤ ![a, b, c] k := fun k ↦ by fin_cases k <;> simp [ha.le, hb.le, hc.le]
  rw [DiscreteConformal.euclidAngle_eq_arccos
      (vertexScalingAdmissible_triple ha hb hc hab hbc hca).euclidAdmissible 0]
  simp_rw [DiscreteConformal.euclidEdgeLen_vertexScaling hs]
  simp [triAngle_def, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]

private lemma vertexScalingAngle_eq_triAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    DiscreteConformal.vertexScalingAngle ![a, b, c] 0 0 = triAngle a b c ∧
      DiscreteConformal.vertexScalingAngle ![a, b, c] 0 1 = triAngle b c a ∧
      DiscreteConformal.vertexScalingAngle ![a, b, c] 0 2 = triAngle c a b := by
  let σ1 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let σ2 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  have h1 : ![a, b, c] ∘ σ1 = ![b, c, a] := funext fun k ↦ by fin_cases k <;> rfl
  have h2 : ![a, b, c] ∘ σ2 = ![c, a, b] := funext fun k ↦ by fin_cases k <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [DiscreteConformal.vertexScalingAngle_def,
      ← triAngle_eq_euclidAngle ha hb hc hab hbc hca]
  · have hp := DiscreteConformal.vertexScalingAngle_comp_perm ![a, b, c] 0 σ1 0
    have hz : (0 : Fin 3 → ℝ) ∘ σ1 = 0 := rfl
    rw [h1, hz, DiscreteConformal.vertexScalingAngle_def,
      ← triAngle_eq_euclidAngle hb hc ha hbc hca hab] at hp
    exact hp.symm
  · have hp := DiscreteConformal.vertexScalingAngle_comp_perm ![a, b, c] 0 σ2 0
    have hz : (0 : Fin 3 → ℝ) ∘ σ2 = 0 := rfl
    rw [h2, hz, DiscreteConformal.vertexScalingAngle_def,
      ← triAngle_eq_euclidAngle hc ha hb hca hab hbc] at hp
    exact hp.symm

/-- Every interior angle of a nondegenerate Euclidean triangle is strictly positive. -/
theorem triAngle_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) : 0 < triAngle a b c := by
  rw [triAngle_eq_euclidAngle ha hb hc hab hbc hca, ← DiscreteConformal.vertexScalingAngle_def]
  exact DiscreteConformal.vertexScalingAngle_pos
    (vertexScalingAdmissible_triple ha hb hc hab hbc hca) 0

/-- Every interior angle of a nondegenerate Euclidean triangle is strictly less than $\pi$. -/
theorem triAngle_lt_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) : triAngle a b c < Real.pi := by
  rw [triAngle_eq_euclidAngle ha hb hc hab hbc hca, ← DiscreteConformal.vertexScalingAngle_def]
  exact DiscreteConformal.vertexScalingAngle_lt_pi
    (vertexScalingAdmissible_triple ha hb hc hab hbc hca) 0

/-- The sum of the three interior angles of a nondegenerate Euclidean triangle equals $\pi$. -/
theorem triAngle_add_eq_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    triAngle a b c + triAngle b c a + triAngle c a b = Real.pi := by
  obtain ⟨e0, e1, e2⟩ := vertexScalingAngle_eq_triAngle ha hb hc hab hbc hca
  have hsum := DiscreteConformal.sum_vertexScalingAngle_eq_pi
    (vertexScalingAdmissible_triple ha hb hc hab hbc hca)
  rw [Fin.sum_univ_three, e0, e1, e2] at hsum; exact hsum

/-- Cotangent of an interior Euclidean triangle angle in terms of side lengths and `triHeronSq`:
$\cot \alpha = \frac{b^2 + c^2 - a^2}{2 \sqrt{\mathrm{triHeronSq}(a, b, c)}}$. -/
theorem cot_triAngle_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    Real.cot (triAngle a b c) =
      (b ^ 2 + c ^ 2 - a ^ 2) / (2 * Real.sqrt (triHeronSq a b c)) := by
  have hadm := vertexScalingAdmissible_triple ha hb hc hab hbc hca
  have hs : ∀ k : Fin 3, 0 ≤ ![a, b, c] k := fun k ↦ by fin_cases k <;> simp [ha.le, hb.le, hc.le]
  rw [triAngle_eq_euclidAngle ha hb hc hab hbc hca,
    DiscreteConformal.cot_euclidAngle hadm.euclidAdmissible 0,
    show DiscreteConformal.euclidHeronSq (fun _ ↦ 0)
        (DiscreteConformal.vertexScalingWeight ![a, b, c]) 0 = triHeronSq a b c from by
      rw [DiscreteConformal.euclidHeronSq_eq_mul
        (fun k ↦ (hadm.euclidAdmissible.edgeLenSq_pos k).le), triHeronSq_eq_mul]
      simp_rw [DiscreteConformal.euclidEdgeLen_vertexScaling hs]; simp,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  simp [DiscreteConformal.euclidEdgeLenSq_vertexScaling]

/-- Every interior angle of an equilateral triangle with positive side length equals $\pi / 3$. -/
theorem triAngle_const {c : ℝ} (hc : 0 < c) : triAngle c c c = Real.pi / 3 := by
  rw [triAngle_def,
    show (c ^ 2 + c ^ 2 - c ^ 2) / (2 * c * c) = Real.cos (Real.pi / 3) by
      rw [Real.cos_pi_div_three]; field_simp; ring,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma cosRatio_mem_Ioo {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∈ Set.Ioo (-1) 1 := by
  have : 0 < a + b + c := by linarith
  have : 0 < b + c - a := by linarith
  have : 0 < c + a - b := by linarith
  have : 0 < a + b - c := by linarith
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith),
    (div_lt_one (by positivity)).mpr (by nlinarith)⟩

private lemma cos_triAngle_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    Real.cos (triAngle a b c) = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) :=
  Real.cos_arccos (cosRatio_mem_Ioo ha hb hc hab hbc hca).1.le
    (cosRatio_mem_Ioo ha hb hc hab hbc hca).2.le

/-- A Euclidean triangle with two angles equal to $\pi / 3$ is equilateral. -/
theorem eq_of_triAngle_eq_pi_div_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b)
    (h1 : triAngle a b c = Real.pi / 3) (h2 : triAngle b c a = Real.pi / 3) :
    a = b ∧ b = c := by
  have hc1 : (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) = 1 / 2 := by
    rw [← cos_triAngle_eq ha hb hc hab hbc hca, h1, Real.cos_pi_div_three]
  have hc2 : (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) = 1 / 2 := by
    rw [← cos_triAngle_eq hb hc ha hbc hca hab, h2, Real.cos_pi_div_three]
  have hq1 : a ^ 2 = b ^ 2 - b * c + c ^ 2 := by field_simp at hc1; linarith
  have hq2 : b ^ 2 = c ^ 2 - c * a + a ^ 2 := by field_simp at hc2; linarith
  have hab_eq : a = b := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (a - b) * (2 * (a + b) - c) = 0)).resolve_right
      (by linarith : 0 < 2 * (a + b) - c).ne')
  subst hab_eq
  exact ⟨rfl, (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c * (c - a) = 0)).resolve_left
    hc.ne')).symm⟩

private lemma hasDerivAt_cot_real {x : ℝ} (hsin : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  have hdiv := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin
  rw [show (Real.cos / Real.sin : ℝ → ℝ) = Real.cot from
    funext fun t ↦ (Real.cot_eq_cos_div_sin t).symm] at hdiv
  refine hdiv.congr_deriv ?_
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  field_simp; linarith

/-- Differentiability of `triAngle (a ε) (b ε) (c ε)` along differentiable side-length curves
satisfying the strict triangle inequalities at `ε₀`. -/
theorem differentiableAt_triAngle {a b c : ℝ → ℝ} {ε₀ : ℝ}
    (ha_diff : DifferentiableAt ℝ a ε₀) (hb_diff : DifferentiableAt ℝ b ε₀)
    (hc_diff : DifferentiableAt ℝ c ε₀)
    (ha : 0 < a ε₀) (hb : 0 < b ε₀) (hc : 0 < c ε₀)
    (hab : a ε₀ < b ε₀ + c ε₀) (hbc : b ε₀ < c ε₀ + a ε₀) (hca : c ε₀ < a ε₀ + b ε₀) :
    DifferentiableAt ℝ (fun ε ↦ triAngle (a ε) (b ε) (c ε)) ε₀ := by
  have hden : 2 * b ε₀ * c ε₀ ≠ 0 := by positivity
  exact (Real.hasDerivAt_arccos (cosRatio_mem_Ioo ha hb hc hab hbc hca).1.ne'
    (cosRatio_mem_Ioo ha hb hc hab hbc hca).2.ne).differentiableAt.comp ε₀
    (by fun_prop (disch := assumption) :
      DifferentiableAt ℝ (fun ε ↦ (b ε ^ 2 + c ε ^ 2 - a ε ^ 2) / (2 * b ε * c ε)) ε₀)

/-- Differentiability of `Real.cot (triAngle (a ε) (b ε) (c ε))` along differentiable side-length
curves satisfying the strict triangle inequalities at `ε₀`. -/
theorem differentiableAt_cot_triAngle {a b c : ℝ → ℝ} {ε₀ : ℝ}
    (ha_diff : DifferentiableAt ℝ a ε₀) (hb_diff : DifferentiableAt ℝ b ε₀)
    (hc_diff : DifferentiableAt ℝ c ε₀)
    (ha : 0 < a ε₀) (hb : 0 < b ε₀) (hc : 0 < c ε₀)
    (hab : a ε₀ < b ε₀ + c ε₀) (hbc : b ε₀ < c ε₀ + a ε₀) (hca : c ε₀ < a ε₀ + b ε₀) :
    DifferentiableAt ℝ (fun ε ↦ Real.cot (triAngle (a ε) (b ε) (c ε))) ε₀ := by
  have hθ := differentiableAt_triAngle ha_diff hb_diff hc_diff ha hb hc hab hbc hca
  have hsin : Real.sin (triAngle (a ε₀) (b ε₀) (c ε₀)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (triAngle_pos ha hb hc hab hbc hca)
      (triAngle_lt_pi ha hb hc hab hbc hca)).ne'
  exact ((hasDerivAt_cot_real hsin).comp ε₀ hθ.hasDerivAt).differentiableAt

/-- Differentiability of `triArea (a ε) (b ε) (c ε)` along differentiable side-length curves
satisfying the strict triangle inequalities at `ε₀`. -/
theorem differentiableAt_triArea {a b c : ℝ → ℝ} {ε₀ : ℝ}
    (ha_diff : DifferentiableAt ℝ a ε₀) (hb_diff : DifferentiableAt ℝ b ε₀)
    (hc_diff : DifferentiableAt ℝ c ε₀)
    (ha : 0 < a ε₀) (hb : 0 < b ε₀) (hc : 0 < c ε₀)
    (hab : a ε₀ < b ε₀ + c ε₀) (hbc : b ε₀ < c ε₀ + a ε₀) (hca : c ε₀ < a ε₀ + b ε₀) :
    DifferentiableAt ℝ (fun ε ↦ triArea (a ε) (b ε) (c ε)) ε₀ :=
  ((by simp only [triHeronSq_def]; fun_prop :
    DifferentiableAt ℝ (fun ε ↦ triHeronSq (a ε) (b ε) (c ε)) ε₀).sqrt
    (triHeronSq_pos ha hb hc hab hbc hca).ne').div_const 2

/-- First variation of the angle sum in a nondegenerate Euclidean triangle vanishes identically:
$\dot{\alpha} + \dot{\beta} + \dot{\gamma} = 0$. -/
theorem deriv_triAngle_add_eq_zero {a b c : ℝ → ℝ} {ε₀ : ℝ}
    (ha_diff : DifferentiableAt ℝ a ε₀) (hb_diff : DifferentiableAt ℝ b ε₀)
    (hc_diff : DifferentiableAt ℝ c ε₀)
    (ha : 0 < a ε₀) (hb : 0 < b ε₀) (hc : 0 < c ε₀)
    (hab : a ε₀ < b ε₀ + c ε₀) (hbc : b ε₀ < c ε₀ + a ε₀) (hca : c ε₀ < a ε₀ + b ε₀) :
    deriv (fun ε ↦ triAngle (a ε) (b ε) (c ε)) ε₀ +
      deriv (fun ε ↦ triAngle (b ε) (c ε) (a ε)) ε₀ +
      deriv (fun ε ↦ triAngle (c ε) (a ε) (b ε)) ε₀ = 0 := by
  have hev_lt : ∀ {u v w : ℝ → ℝ}, DifferentiableAt ℝ u ε₀ → DifferentiableAt ℝ v ε₀ →
      DifferentiableAt ℝ w ε₀ → u ε₀ < v ε₀ + w ε₀ → ∀ᶠ ε in 𝓝 ε₀, u ε < v ε + w ε :=
    fun hu hv hw huv ↦ ((hu.continuousAt.fun_sub
      (hv.continuousAt.fun_add hw.continuousAt)).eventually
      (gt_mem_nhds (sub_neg.mpr huv))).mono fun _ ↦ sub_neg.mp
  have hev : (fun _ : ℝ ↦ Real.pi) =ᶠ[𝓝 ε₀]
      fun ε ↦ triAngle (a ε) (b ε) (c ε) + triAngle (b ε) (c ε) (a ε) +
        triAngle (c ε) (a ε) (b ε) := by
    filter_upwards [ha_diff.continuousAt.eventually (lt_mem_nhds ha),
      hb_diff.continuousAt.eventually (lt_mem_nhds hb),
      hc_diff.continuousAt.eventually (lt_mem_nhds hc),
      hev_lt ha_diff hb_diff hc_diff hab, hev_lt hb_diff hc_diff ha_diff hbc,
      hev_lt hc_diff ha_diff hb_diff hca] with ε ha' hb' hc' hab' hbc' hca'
    exact (triAngle_add_eq_pi ha' hb' hc' hab' hbc' hca').symm
  have hd1 := (differentiableAt_triAngle ha_diff hb_diff hc_diff ha hb hc hab hbc hca).hasDerivAt
  have hd2 := (differentiableAt_triAngle hb_diff hc_diff ha_diff hb hc ha hbc hca hab).hasDerivAt
  have hd3 := (differentiableAt_triAngle hc_diff ha_diff hb_diff hc ha hb hca hab hbc).hasDerivAt
  rw [← (((hd1.fun_add hd2).fun_add hd3).congr_of_eventuallyEq hev).deriv, deriv_const]

/-- Linearization of $\cot \alpha(\varepsilon)$ at $\alpha(\varepsilon_0) = \pi / 3$:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon_0} \cot \alpha(\varepsilon) =
-\frac{4}{3} \left.\frac{d}{d\varepsilon}\right|_{\varepsilon_0} \alpha(\varepsilon)$. -/
theorem deriv_cot_triAngle_eq {a b c : ℝ → ℝ} {ε₀ : ℝ}
    (ha_diff : DifferentiableAt ℝ a ε₀) (hb_diff : DifferentiableAt ℝ b ε₀)
    (hc_diff : DifferentiableAt ℝ c ε₀)
    (ha : 0 < a ε₀) (hb : 0 < b ε₀) (hc : 0 < c ε₀)
    (hab : a ε₀ < b ε₀ + c ε₀) (hbc : b ε₀ < c ε₀ + a ε₀) (hca : c ε₀ < a ε₀ + b ε₀)
    (hpi : triAngle (a ε₀) (b ε₀) (c ε₀) = Real.pi / 3) :
    deriv (fun ε ↦ Real.cot (triAngle (a ε) (b ε) (c ε))) ε₀ =
      -(4 / 3 : ℝ) * deriv (fun ε ↦ triAngle (a ε) (b ε) (c ε)) ε₀ := by
  have hθ := (differentiableAt_triAngle ha_diff hb_diff hc_diff ha hb hc hab hbc hca).hasDerivAt
  have hsin_val : Real.sin (triAngle (a ε₀) (b ε₀) (c ε₀)) = Real.sqrt 3 / 2 := by
    rw [hpi, Real.sin_pi_div_three]
  have hcomp := (hasDerivAt_cot_real (by rw [hsin_val]; positivity)).comp ε₀ hθ
  change HasDerivAt (fun ε ↦ Real.cot (triAngle (a ε) (b ε) (c ε))) _ ε₀ at hcomp
  rw [hcomp.deriv, hsin_val, show (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) by
    rw [div_pow, Real.sq_sqrt zero_le_three]; norm_num]; ring

end EuclideanTriangles

/-! ### Section 3: Discrete Gaussian Curvature and Gauss--Bonnet -/

section DiscreteGaussianCurvature

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any three pairwise distinct vertices lying in a face `f ∈ T.faces` determine
`f = {a, b, c}`. -/
lemma triple_eq_of_mem (T : DiscreteConformal.TriangulatedSurface V)
    {f : Finset V} (hf : f ∈ T.faces) {a b c : V}
    (ha : a ∈ f) (hb : b ∈ f) (hc : c ∈ f) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hb
      · rw [Finset.mem_singleton] at hx''; exact hx'' ▸ hc)
    (by rw [T.face_card f hf, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc])).symm

/-- Positivity and strict triangle inequalities for the three edge lengths of a face
`{a, b, c} ∈ T.faces` under a discrete metric `l`. -/
lemma face_metric_triple (T : DiscreteConformal.TriangulatedSurface V)
    {l : Sym2 V → ℝ} (hl : IsDiscreteMetric T l)
    {a b c : V} (hf : ({a, b, c} : Finset V) ∈ T.faces)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 < l s(a, b) ∧ 0 < l s(b, c) ∧ 0 < l s(c, a) ∧
      l s(a, b) < l s(b, c) + l s(c, a) ∧
      l s(b, c) < l s(c, a) + l s(a, b) ∧ l s(c, a) < l s(a, b) + l s(b, c) :=
  ⟨hl.edge_pos (T.edge_mem_of_face _ hf a (by simp) b (by simp) hab),
    hl.edge_pos (T.edge_mem_of_face _ hf b (by simp) c (by simp) hbc),
    hl.edge_pos (T.edge_mem_of_face _ hf c (by simp) a (by simp) hac.symm),
    hl.tri_ineq hf (by simp) (by simp) (by simp) hab hbc hac,
    hl.tri_ineq hf (by simp) (by simp) (by simp) hbc hac.symm hab.symm,
    hl.tri_ineq hf (by simp) (by simp) (by simp) hac.symm hab hbc.symm⟩

/-- Variant of `face_metric_triple` ordered by the edges `s(i, j)`, `s(i, k)`, and `s(j, k)`
incident to and opposite vertex `i`. -/
lemma face_metric_triple' (T : DiscreteConformal.TriangulatedSurface V)
    {l : Sym2 V → ℝ} (hl : IsDiscreteMetric T l)
    {i j k : V} (hf : ({i, j, k} : Finset V) ∈ T.faces)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < l s(i, j) ∧ 0 < l s(i, k) ∧ 0 < l s(j, k) ∧
      l s(i, j) < l s(i, k) + l s(j, k) ∧
      l s(i, k) < l s(j, k) + l s(i, j) ∧ l s(j, k) < l s(i, j) + l s(i, k) := by
  obtain ⟨e1, e2, e3, t1, t2, t3⟩ := face_metric_triple T hl hf hij hik hjk
  rw [@Sym2.eq_swap _ k i] at e3 t1 t2 t3
  exact ⟨e1, e3, e2, add_comm (l s(j, k)) (l s(i, k)) ▸ t1,
    add_comm (l s(i, j)) (l s(j, k)) ▸ t3, add_comm (l s(i, k)) (l s(i, j)) ▸ t2⟩

/-- Interior Euclidean angle at vertex `i` in triangular face `f` of `T` under edge lengths `l`
(returning `0` if `f ∉ T.faces` or `i ∉ f`). -/
noncomputable def faceAngleAt (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (f : Finset V) (i : V) : ℝ :=
  if h : f ∈ T.faces ∧ i ∈ f then
    DiscreteConformal.cornerAngle
      (fun u v w ↦ triAngle (l s(v, w)) (l s(u, v)) (l s(u, w)))
      f (T.face_card f h.1) i h.2
  else 0

/-- Definitional unfolding of `faceAngleAt`. -/
lemma faceAngleAt_def (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (f : Finset V) (i : V) :
    faceAngleAt T l f i =
      if h : f ∈ T.faces ∧ i ∈ f then
        DiscreteConformal.cornerAngle
          (fun u v w ↦ triAngle (l s(v, w)) (l s(u, v)) (l s(u, w)))
          f (T.face_card f h.1) i h.2
      else 0 := by
  rfl

/-- `faceAngleAt` vanishes when `i ∉ f`. -/
lemma faceAngleAt_eq_zero_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) {f : Finset V} {i : V} (hi : i ∉ f) : faceAngleAt T l f i = 0 := by
  rw [faceAngleAt_def, dite_eq_right]; exact fun h ↦ absurd h.2 hi

/-- Explicit evaluation of `faceAngleAt` on an unordered face `{i, j, k} ∈ T.faces` with
pairwise distinct vertices. -/
theorem faceAngleAt_triple (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    {i j k : V} (hf : ({i, j, k} : Finset V) ∈ T.faces)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    faceAngleAt T l {i, j, k} i = triAngle (l s(j, k)) (l s(i, j)) (l s(i, k)) := by
  have hi : i ∈ ({i, j, k} : Finset V) := by simp
  rw [faceAngleAt_def, dite_eq_left ⟨hf, hi⟩]
  refine DiscreteConformal.cornerAngle_triple (fun u v w ↦ ?_) hij hik hjk
    (T.face_card {i, j, k} hf) hi
  rw [Sym2.eq_swap, triAngle_comm_right]

private lemma faceAngleAt_mem_Ioo (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) {i : V} (hi : i ∈ f) :
    faceAngleAt T l f i ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hi, T.face_card f hf])
  have hij : i ≠ j := (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self j {k})).symm
  have hik : i ≠ k :=
    (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).symm
  rcases triple_eq_of_mem T hf hi
    (Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self j {k}))
    (Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)))
    hij hik hjk with rfl
  obtain ⟨e12, e13, e23, t1, t2, t3⟩ := face_metric_triple' T hl hf hij hik hjk
  rw [faceAngleAt_triple T l hf hij hik hjk]
  exact ⟨triAngle_pos e23 e12 e13 t3 t1 t2, triAngle_lt_pi e23 e12 e13 t3 t1 t2⟩

/-- Every interior face angle under a discrete metric is strictly positive. -/
theorem faceAngleAt_pos (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) {i : V} (hi : i ∈ f) :
    0 < faceAngleAt T l f i := (faceAngleAt_mem_Ioo T hl hf hi).1

/-- Every interior face angle under a discrete metric is strictly less than $\pi$. -/
theorem faceAngleAt_lt_pi (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) {i : V} (hi : i ∈ f) :
    faceAngleAt T l f i < Real.pi := (faceAngleAt_mem_Ioo T hl hf hi).2

/-- Explicit cyclic formulas for the three interior angles of a face `{a, b, c} ∈ T.faces`
with pairwise distinct vertices. -/
lemma faceAngleAt_triple_cyclic (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) {a b c : V} (hf : ({a, b, c} : Finset V) ∈ T.faces)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceAngleAt T l {a, b, c} a = triAngle (l s(b, c)) (l s(c, a)) (l s(a, b)) ∧
      faceAngleAt T l {a, b, c} b = triAngle (l s(c, a)) (l s(a, b)) (l s(b, c)) ∧
      faceAngleAt T l {a, b, c} c = triAngle (l s(a, b)) (l s(b, c)) (l s(c, a)) := by
  have hfeq1 : ({a, b, c} : Finset V) = {b, c, a} := by ext x; simp; tauto
  have hfeq2 : ({a, b, c} : Finset V) = {c, a, b} := by ext x; simp; tauto
  exact ⟨by rw [faceAngleAt_triple T l hf hab hac hbc, @Sym2.eq_swap _ a c, triAngle_comm_right],
    by rw [hfeq1, faceAngleAt_triple T l (hfeq1 ▸ hf) hbc hab.symm hac.symm,
      @Sym2.eq_swap _ b a, triAngle_comm_right],
    by rw [hfeq2, faceAngleAt_triple T l (hfeq2 ▸ hf) hac.symm hbc.symm hab,
      @Sym2.eq_swap _ c b, @Sym2.eq_swap _ c a, triAngle_comm_right]⟩

/-- The sum of the three interior angles of any triangular face under a discrete metric equals
$\pi$. -/
theorem sum_faceAngleAt_eq_pi (T : DiscreteConformal.TriangulatedSurface V) {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) :
    ∑ i ∈ f, faceAngleAt T l f i = Real.pi := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.face_card f hf)
  obtain ⟨ha_eq, hb_eq, hc_eq⟩ := faceAngleAt_triple_cyclic T l hf hab hac hbc
  obtain ⟨e1, e2, e3, t1, t2, t3⟩ := face_metric_triple T hl hf hab hac hbc
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ha_eq, hb_eq, hc_eq, ← add_assoc]
  exact triAngle_add_eq_pi e2 e3 e1 t2 t3 t1

/-- Discrete Gaussian curvature $K_i = 2\pi - \sum_{f \in T_i} \alpha_i(f)$ at vertex `i : V`
for a discrete metric `l`. -/
noncomputable def discreteGaussianCurvature (T : DiscreteConformal.TriangulatedSurface V)
    (l : Sym2 V → ℝ) (i : V) : ℝ := 2 * Real.pi - ∑ f ∈ T.facesAt i, faceAngleAt T l f i

/-- Definitional unfolding of `discreteGaussianCurvature`. -/
lemma discreteGaussianCurvature_def (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (i : V) : discreteGaussianCurvature T l i =
    2 * Real.pi - ∑ f ∈ T.facesAt i, faceAngleAt T l f i := by
  rfl

/-- Discrete Gauss--Bonnet theorem: for any discrete metric `l` on a closed connected triangulated
surface `T`, the total discrete Gaussian curvature equals $2\pi \chi(T)$. -/
theorem sum_discreteGaussianCurvature_eq_two_pi_eulerChar
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hl : IsDiscreteMetric T l) :
    ∑ i : V, discreteGaussianCurvature T l i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (T.sum_curvature_eq_two_pi_eulerChar (fun f _ v _ ↦ faceAngleAt T l f v)
      (fun f hf ↦ by rw [Finset.sum_attach]; exact sum_faceAngleAt_eq_pi T hl hf))
  rw [discreteGaussianCurvature_def, T.facesAt_def, Finset.sum_filter, ← Finset.sum_attach]
  refine congrArg (2 * Real.pi - ·) (Finset.sum_congr rfl fun f _ ↦ ?_); split_ifs <;> rfl

end DiscreteGaussianCurvature

end Papers.arxiv_2312_01782
