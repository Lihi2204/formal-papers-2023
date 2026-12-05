module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.Surface
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2309_08901.SingleTriangle

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Surface-Level Generalized Hyperbolic Circle Packings, Polytope $\Omega$, and Jacobian Splitting

Lifts single-triangle generalized hyperbolic three-circle geometry and calculus to closed connected
triangulated surfaces `DiscreteConformal.TriangulatedSurface V` for Te Ba and Chao Zheng,
*Combinatorial curvature flows for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`),
proved under standard Lean axioms.

## Main declarations

* `IsGenHypCirclePackingMetric`, `hypercycleVerts`, `horocycleVerts`, `circleVerts`,
  `isGenHypCirclePackingMetric_canonical`, `IsGenHypCirclePackingMetric.eq_canonical`: generalized
  hyperbolic circle packing metrics and canonical partition uniqueness.
* `genHypEdgeLength` (`_of_mem_left_mem_left`, `_of_mem_circle_mem_circle`,
  `_of_mem_left_mem_circle`, `_of_mem_horocycle`, `_pos`) and `exists_face_threeCircleConfig`:
  extended pseudo-ideal edge lengths in `ENNReal` and $\mathbb{H}^2$ face realizations.
* `faceArcLenOfCurv`, `faceGeodCurvOfCurv`, `faceGeodCurv`, `totalCircleLength`,
  `totalGeodesicCurvatureOfCurv`, `totalGeodesicCurvature`, `faceArea`, `totalArea`: corner/vertex
  geodesic curvatures $L_v = l(v) k(v)$, enclosed areas, positivity, and $C^\infty$ smoothness.
* `facesMeeting`, `curvaturePolytope`, `totalGeodesicCurvature_mem_curvaturePolytope`,
  `literalEqOnePolytope`, `tetrahedron_zero_not_mem_literalEqOnePolytope`,
  `tetrahedron_literal_eq_one_counterexample_singleton`: admissible polytope $\Omega$, necessity,
  and the regular tetrahedron horocycle counterexample to literal Equation (1).
* `edgeWeightB`, `vertWeightA`, `matrixLambdaA`, `matrixLambdaB`, `curvatureJacobian`,
  `curvatureJacobian_eq_neg_lambdaA_add_lambdaB`, `isSymm_curvatureJacobian`,
  `posDef_curvatureJacobian`: weights $B_{ij} < 0, A_i < 0$ and $\Lambda = -\Lambda_A + \Lambda_B$.

## Source correspondence

Read against `paper_0915.tex`:
* Section 1.2 (lines 150–199): metrics, edge lengths,
  $L_v = l(v) k(v)$, and $\Omega$.
* Section 2 (lines 369–444): $B_{ij}, A_i$,
  $\Lambda_A, \Lambda_B, \Lambda$, and $\Lambda = -\Lambda_A + \Lambda_B$.

## Formalization Notes

* Equation (1) (`\label{Eq: key}`, line 196 of `arXiv:2309.08901v1`) prints $\sum_{i=1}^{|V|} L_i <
  \pi |F_I|$ for $I \subset V$ instead of $\sum_{i \in I} L_i < \pi |F_I|$ for nonempty $I \subseteq
  V$. On `tetrahedronSurface` at $k \equiv 1$ ($K \equiv 0$), $L \equiv 3$ has $\sum_{i=1}^4 L_i =
  12 > 3\pi = \pi |F_{\{0\}}|$ (`tetrahedron_literal_eq_one_counterexample_singleton`,
  `tetrahedron_zero_not_mem_literalEqOnePolytope`). `curvaturePolytope` uses $\sum_{i \in I} L_i <
  \pi |F_I|$ for nonempty $I \subseteq V$.
-/

@[expose] public section

open Filter Function Matrix Real Set TauCeti.Hyperboloid
open DiscreteConformal (TriangulatedSurface faceVerts image_faceVerts faceVerts_mem
  faceVerts_equiv_perm sum_faceVerts_attach_eq cornerAngle cornerAngle_triple triVert triVert_apply
  triNext triPrev triNext_ne_self triPrev_ne_self triNext_ne_triPrev tetrahedronSurface
  tetrahedronFaces)
open scoped ContDiff Topology

namespace Papers.arxiv_2309_08901

/-! ### 1. Generalized Hyperbolic Circle Packing Metrics and Extended Edge Lengths -/

section CanonicalPartition
variable {V : Type*} [Fintype V]
/-- Canonical subset of hypercycle vertices `{i : V | k i < 1}` for a curvature map `k`. -/
noncomputable def hypercycleVerts (k : V → ℝ) : Finset V := Finset.univ.filter (fun i ↦ k i < 1)
lemma hypercycleVerts_def (k : V → ℝ) : hypercycleVerts k = Finset.univ.filter (fun i ↦ k i < 1) :=
  rfl
@[simp, grind =] lemma mem_hypercycleVerts_iff {k : V → ℝ} {i : V} :
    i ∈ hypercycleVerts k ↔ k i < 1 := by simp [hypercycleVerts]
/-- Canonical subset of horocycle vertices `{i : V | k i = 1}` for a curvature map `k`. -/
noncomputable def horocycleVerts (k : V → ℝ) : Finset V := Finset.univ.filter (fun i ↦ k i = 1)
lemma horocycleVerts_def (k : V → ℝ) : horocycleVerts k = Finset.univ.filter (fun i ↦ k i = 1) :=
  rfl
@[simp, grind =] lemma mem_horocycleVerts_iff {k : V → ℝ} {i : V} :
    i ∈ horocycleVerts k ↔ k i = 1 := by simp [horocycleVerts]
/-- Canonical subset of ordinary-circle vertices `{i : V | 1 < k i}` for a curvature map `k`. -/
noncomputable def circleVerts (k : V → ℝ) : Finset V := Finset.univ.filter (fun i ↦ 1 < k i)
lemma circleVerts_def (k : V → ℝ) : circleVerts k = Finset.univ.filter (fun i ↦ 1 < k i) := rfl
@[simp, grind =] lemma mem_circleVerts_iff {k : V → ℝ} {i : V} :
    i ∈ circleVerts k ↔ 1 < k i := by simp [circleVerts]
end CanonicalPartition

section EdgeLengthDef
variable {V : Type*} [DecidableEq V]
/-- Extended hyperbolic edge length $d(ij) \in [0, +\infty]$: `⊤` if either endpoint lies in `I₂`,
and otherwise the sum of `artanh (k v)` (on `I₁`) or `arccoth (k v)` (outside `I₁ ∪ I₂`). -/
noncomputable def genHypEdgeLength (I₁ I₂ : Finset V) (k : V → ℝ) (e : Sym2 V) : ENNReal :=
  Sym2.lift ⟨fun i j ↦ if i ∈ I₂ ∨ j ∈ I₂ then ⊤ else ENNReal.ofReal
    ((if i ∈ I₁ then Real.artanh (k i) else arccoth (k i)) +
      (if j ∈ I₁ then Real.artanh (k j) else arccoth (k j))),
    fun _ _ ↦ by simp only [or_comm, add_comm]⟩ e
lemma genHypEdgeLength_def (I₁ I₂ : Finset V) (k : V → ℝ) (i j : V) :
    genHypEdgeLength I₁ I₂ k s(i, j) = if i ∈ I₂ ∨ j ∈ I₂ then ⊤ else ENNReal.ofReal
      ((if i ∈ I₁ then Real.artanh (k i) else arccoth (k i)) +
        (if j ∈ I₁ then Real.artanh (k j) else arccoth (k j))) := rfl
/-- Horocycle edge length formula ($i \in I_2$ or $j \in I_2$): $d(ij) = +\infty$. -/
theorem genHypEdgeLength_of_mem_horocycle (I₁ : Finset V) {I₂ : Finset V} (k : V → ℝ) {i j : V}
    (h : i ∈ I₂ ∨ j ∈ I₂) : genHypEdgeLength I₁ I₂ k s(i, j) = ⊤ := by
  simp [genHypEdgeLength_def, h]
end EdgeLengthDef

section PackingMetric
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- A generalized hyperbolic circle packing metric on `V` partitioned into disjoint `I₁`
(hypercycles, `k i < 1`), `I₂` (horocycles, `k i = 1`), and `V \ (I₁ ∪ I₂)` (circles, `1 < k i`). -/
def IsGenHypCirclePackingMetric (I₁ I₂ : Finset V) (k : V → ℝ) : Prop :=
  Disjoint I₁ I₂ ∧ (∀ i : V, 0 < k i) ∧ (∀ i ∈ I₁, k i < 1) ∧
    (∀ i ∈ I₂, k i = 1) ∧ (∀ i ∈ Finset.univ \ (I₁ ∪ I₂), 1 < k i)
lemma isGenHypCirclePackingMetric_def (I₁ I₂ : Finset V) (k : V → ℝ) :
    IsGenHypCirclePackingMetric I₁ I₂ k =
      (Disjoint I₁ I₂ ∧ (∀ i : V, 0 < k i) ∧ (∀ i ∈ I₁, k i < 1) ∧
        (∀ i ∈ I₂, k i = 1) ∧ (∀ i ∈ Finset.univ \ (I₁ ∪ I₂), 1 < k i)) := rfl
@[simp, grind =] lemma isGenHypCirclePackingMetric_iff {I₁ I₂ : Finset V} {k : V → ℝ} :
    IsGenHypCirclePackingMetric I₁ I₂ k ↔
      Disjoint I₁ I₂ ∧ (∀ i : V, 0 < k i) ∧ (∀ i ∈ I₁, k i < 1) ∧
        (∀ i ∈ I₂, k i = 1) ∧ (∀ i ∈ Finset.univ \ (I₁ ∪ I₂), 1 < k i) := Iff.rfl
/-- Every positive curvature assignment `k : V → ℝ` is a generalized hyperbolic circle packing
metric with respect to `(hypercycleVerts k, horocycleVerts k)`. -/
theorem isGenHypCirclePackingMetric_canonical {k : V → ℝ} (hk : ∀ i : V, 0 < k i) :
    IsGenHypCirclePackingMetric (hypercycleVerts k) (horocycleVerts k) k := by
  refine ⟨Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_, hk,
    fun _ hi ↦ mem_hypercycleVerts_iff.mp hi,
    fun _ hi ↦ mem_horocycleVerts_iff.mp hi, fun i hi ↦ ?_⟩
  · linarith [mem_hypercycleVerts_iff.mp hi₁, mem_horocycleVerts_iff.mp hi₂]
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, mem_hypercycleVerts_iff,
      mem_horocycleVerts_iff, true_and, not_or] at hi
    exact lt_of_le_of_ne (not_lt.mp hi.1) (Ne.symm hi.2)
/-- Uniqueness of the vertex partition `(I₁, I₂, V \ (I₁ ∪ I₂))` for `k`. -/
theorem IsGenHypCirclePackingMetric.eq_canonical {I₁ I₂ : Finset V} {k : V → ℝ}
    (h : IsGenHypCirclePackingMetric I₁ I₂ k) :
    I₁ = hypercycleVerts k ∧ I₂ = horocycleVerts k ∧ Finset.univ \ (I₁ ∪ I₂) = circleVerts k := by
  rcases h with ⟨_, _, h₁, h₂, h₃⟩
  have hI₁ : I₁ = hypercycleVerts k := by
    ext i; rw [mem_hypercycleVerts_iff]; refine ⟨h₁ i, fun hlt ↦ ?_⟩; by_contra hi
    by_cases hi₂ : i ∈ I₂ <;> [linarith [h₂ i hi₂]; linarith [h₃ i (by simp [hi, hi₂])]]
  have hI₂ : I₂ = horocycleVerts k := by
    ext i; rw [mem_horocycleVerts_iff]; refine ⟨h₂ i, fun heq ↦ ?_⟩; by_contra hi₂
    by_cases hi₁ : i ∈ I₁ <;> [linarith [h₁ i hi₁]; linarith [h₃ i (by simp [hi₁, hi₂])]]
  refine ⟨hI₁, hI₂, ?_⟩
  ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, hI₁, hI₂,
    mem_hypercycleVerts_iff, mem_horocycleVerts_iff, mem_circleVerts_iff, true_and, not_or]
  exact ⟨fun ⟨hnlt, hne⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne),
    fun hgt ↦ ⟨by linarith, by linarith⟩⟩
/-- Hypercycle–hypercycle edge length ($i, j \in I_1$): $\mathrm{artanh}(k_i) +
\mathrm{artanh}(k_j)$. -/
theorem genHypEdgeLength_of_mem_left_mem_left {I₁ I₂ : Finset V} {k : V → ℝ}
    (h : IsGenHypCirclePackingMetric I₁ I₂ k) {i j : V} (hi : i ∈ I₁) (hj : j ∈ I₁) :
    genHypEdgeLength I₁ I₂ k s(i, j) = ENNReal.ofReal (Real.artanh (k i) + Real.artanh (k j)) := by
  simp [genHypEdgeLength_def, hi, hj, Finset.disjoint_left.mp h.1 hi,
    Finset.disjoint_left.mp h.1 hj]
/-- Circle–circle edge length ($i, j \in V \setminus (I_1 \cup I_2)$): $\mathrm{arccoth}(k_i) +
\mathrm{arccoth}(k_j)$. -/
theorem genHypEdgeLength_of_mem_circle_mem_circle {I₁ I₂ : Finset V} (k : V → ℝ) {i j : V}
    (hi : i ∈ Finset.univ \ (I₁ ∪ I₂)) (hj : j ∈ Finset.univ \ (I₁ ∪ I₂)) :
    genHypEdgeLength I₁ I₂ k s(i, j) = ENNReal.ofReal (arccoth (k i) + arccoth (k j)) := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hi hj
  simp [genHypEdgeLength_def, hi.1, hi.2, hj.1, hj.2]
/-- Hypercycle–circle edge length ($i \in I_1$, $j \in V \setminus (I_1 \cup I_2)$):
$\mathrm{artanh}(k_i) + \mathrm{arccoth}(k_j)$. -/
theorem genHypEdgeLength_of_mem_left_mem_circle {I₁ I₂ : Finset V} {k : V → ℝ}
    (h : IsGenHypCirclePackingMetric I₁ I₂ k) {i j : V}
    (hi : i ∈ I₁) (hj : j ∈ Finset.univ \ (I₁ ∪ I₂)) :
    genHypEdgeLength I₁ I₂ k s(i, j) = ENNReal.ofReal (Real.artanh (k i) + arccoth (k j)) := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hj
  simp [genHypEdgeLength_def, hi, Finset.disjoint_left.mp h.1 hi, hj.1, hj.2]
/-- Strict positivity of every extended edge length under `IsGenHypCirclePackingMetric`. -/
theorem genHypEdgeLength_pos {I₁ I₂ : Finset V} {k : V → ℝ}
    (h : IsGenHypCirclePackingMetric I₁ I₂ k) (i j : V) : 0 < genHypEdgeLength I₁ I₂ k s(i, j) := by
  rw [genHypEdgeLength_def]
  by_cases h₂ : i ∈ I₂ ∨ j ∈ I₂
  · rw [ite_eq_left h₂]; exact ENNReal.zero_lt_top
  · rw [ite_eq_right h₂, ENNReal.ofReal_pos]; push Not at h₂
    have hterm : ∀ v : V, v ∉ I₂ → 0 < (if v ∈ I₁ then Real.artanh (k v) else arccoth (k v)) :=
      fun v hv₂ ↦ by
        split_ifs with hv₁ <;> [exact Real.artanh_pos ⟨h.2.1 v, h.2.2.1 v hv₁⟩;
          exact arccoth_pos (h.2.2.2.2 v (by simp [hv₁, hv₂]))]
    exact add_pos (hterm i h₂.1) (hterm j h₂.2)

/-- Geometric face-embedding bridge: every face `f ∈ T.faces` indexed by `g : Fin 3 ↪ V` embeds
into a mutually externally tangent three-circle configuration in $\mathbb{H}^2$ whose pairwise
center/axis hyperbolic distances realize `genHypEdgeLength` on all three face edges. -/
theorem exists_face_threeCircleConfig (T : TriangulatedSurface V) {f : Finset V} (hf : f ∈ T.faces)
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) {I₁ I₂ : Finset V} {k : V → ℝ}
    (h : IsGenHypCirclePackingMetric I₁ I₂ k) :
    ∃ cfg : ThreeCircleConfig (triVert g k), ∀ a b : Fin 3, a ≠ b →
      s(g a, g b) ∈ T.edges ∧
        ((g a ∈ I₁ ∧ g b ∈ I₁ → genHypEdgeLength I₁ I₂ k s(g a, g b) =
            ENNReal.ofReal (Real.arcosh (-minkowskiInner (hypercycleNormal (cfg.circle a))
              (hypercycleNormal (cfg.circle b))))) ∧
          (g a ∈ Finset.univ \ (I₁ ∪ I₂) ∧ g b ∈ Finset.univ \ (I₁ ∪ I₂) →
            genHypEdgeLength I₁ I₂ k s(g a, g b) =
              ENNReal.ofReal (Real.arcosh (-minkowskiInner (circleCenter (cfg.circle a))
                (circleCenter (cfg.circle b))))) ∧
          (g a ∈ I₁ ∧ g b ∈ Finset.univ \ (I₁ ∪ I₂) → genHypEdgeLength I₁ I₂ k s(g a, g b) =
            ENNReal.ofReal (Real.arsinh (-minkowskiInner (circleCenter (cfg.circle b))
              (hypercycleNormal (cfg.circle a))))) ∧
          ((g a ∈ I₂ ∨ g b ∈ I₂) → genHypEdgeLength I₁ I₂ k s(g a, g b) = ⊤)) := by
  obtain ⟨cfg⟩ := exists_threeCircleConfig (k := triVert g k) fun a ↦ h.2.1 (g a)
  refine ⟨cfg, fun a b hab ↦ ?_⟩
  have ha_mem : g a ∈ f := hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)
  have hb_mem : g b ∈ f := hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ b)
  have hedge := T.edge_mem_of_face f hf (g a) ha_mem (g b) hb_mem (g.injective.ne hab)
  have htan := cfg.pairwise_tangent a b hab
  have hca : (cfg.circle a).curv = k (g a) := cfg.curv_eq a
  have hcb : (cfg.circle b).curv = k (g b) := cfg.curv_eq b
  refine ⟨hedge, ?_, ?_, ?_, fun h₂ ↦ genHypEdgeLength_of_mem_horocycle I₁ k h₂⟩
  · rintro ⟨ha₁, hb₁⟩
    have hpos : 0 ≤ Real.artanh (k (g a)) + Real.artanh (k (g b)) :=
      (add_pos (Real.artanh_pos ⟨h.2.1 (g a), h.2.2.1 (g a) ha₁⟩)
        (Real.artanh_pos ⟨h.2.1 (g b), h.2.2.1 (g b) hb₁⟩)).le
    rw [genHypEdgeLength_of_mem_left_mem_left h ha₁ hb₁,
      neg_minkowskiInner_hypercycleNormal_eq_cosh htan (hca ▸ h.2.2.1 (g a) ha₁)
        (hcb ▸ h.2.2.1 (g b) hb₁), hca, hcb, Real.arcosh_cosh hpos]
  · rintro ⟨ha₃, hb₃⟩
    have hpos : 0 ≤ arccoth (k (g a)) + arccoth (k (g b)) :=
      (add_pos (arccoth_pos (h.2.2.2.2 (g a) ha₃)) (arccoth_pos (h.2.2.2.2 (g b) hb₃))).le
    rw [genHypEdgeLength_of_mem_circle_mem_circle k ha₃ hb₃,
      neg_minkowskiInner_circleCenter_eq_cosh htan (hca ▸ h.2.2.2.2 (g a) ha₃)
        (hcb ▸ h.2.2.2.2 (g b) hb₃), hca, hcb, Real.arcosh_cosh hpos]
  · rintro ⟨ha₁, hb₃⟩
    rw [genHypEdgeLength_of_mem_left_mem_circle h ha₁ hb₃,
      neg_minkowskiInner_circleCenter_hypercycleNormal_eq_sinh htan (hca ▸ h.2.2.1 (g a) ha₁)
        (hcb ▸ h.2.2.2.2 (g b) hb₃), hca, hcb, Real.arsinh_sinh]
end PackingMetric

/-! ### 2. Face Corners, Vertex Total Geodesic Curvature, and Surface Area -/

section FaceCorners
variable {V : Type*}
private def triVertCLM (g : Fin 3 ↪ V) : (V → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (g a)
private lemma triVertCLM_apply (g : Fin 3 ↪ V) (K : V → ℝ) : triVertCLM g K = triVert g K := rfl
private def tripleEmbedding {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ V where
  toFun | 0 => i | 1 => j | 2 => k
  inj' a b hab := by
    fin_cases a <;> fin_cases b <;> dsimp only at hab
    all_goals first | rfl | exact absurd hab hij | exact absurd hab hik | exact absurd hab hjk |
      exact absurd hab.symm hij | exact absurd hab.symm hik | exact absurd hab.symm hjk
private lemma sum_attach_sub {α : Type*} {s t : Finset α} (hst : t ⊆ s)
    (g : ∀ x ∈ s, ℝ) (hzero : ∀ x (hx : x ∈ s), x ∉ t → g x hx = 0) :
    (∑ x ∈ s.attach, g x.1 x.2) = ∑ x ∈ t.attach, g x.1 (hst x.2) := by
  classical
  let fn : α → ℝ := fun x ↦ if hx : x ∈ s then g x hx else 0
  have h1 : (∑ x ∈ s.attach, g x.1 x.2) = ∑ x ∈ s, fn x := by
    rw [← Finset.sum_attach s fn]; exact Finset.sum_congr rfl fun x _ ↦ (dite_eq_left x.2).symm
  have h2 : (∑ x ∈ t.attach, g x.1 (hst x.2)) = ∑ x ∈ t, fn x := by
    rw [← Finset.sum_attach t fn]
    exact Finset.sum_congr rfl fun x _ ↦ (dite_eq_left (hst x.2)).symm
  rw [h1, h2]; refine (Finset.sum_subset hst fun x hxs hxt ↦ ?_).symm
  dsimp only [fn]; rw [dite_eq_left hxs]; exact hzero x hxs hxt
end FaceCorners

section FaceQuantities
variable {V : Type*} [DecidableEq V]
private lemma triVertCLM_single_of_notMem {f : Finset V} (g : Fin 3 ↪ V)
    (hg : Finset.univ.image g = f) {j : V} (hj : j ∉ f) : triVertCLM g (Pi.single j 1) = 0 := by
  ext a; have hne : g a ≠ j := fun h ↦ hj (h ▸ hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ a))
  simp [triVertCLM_apply, Pi.single_eq_of_ne hne]
private lemma triVertCLM_single_apply (g : Fin 3 ↪ V) (b : Fin 3) :
    triVertCLM g (Pi.single (g b) 1) = Pi.single b 1 := by
  ext a; simp [triVertCLM_apply, Pi.single_apply, g.injective.eq_iff]
private lemma image_tripleEmbedding {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset.univ.image (tripleEmbedding hij hik hjk) = {i, j, k} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]
  change (i = x ∨ j = x ∨ k = x) ↔ x = i ∨ x = j ∨ x = k; simp only [eq_comm]
private lemma distinct_of_triple_card_three {i j k : V} (hcard : ({i, j, k} : Finset V).card = 3) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [Finset.insert_idem] at hcard
    have hle := Finset.card_insert_le i ({k} : Finset V); rw [Finset.card_singleton] at hle; omega
  · subst h; have hset : ({i, j, i} : Finset V) = {i, j} := by ext x; simp; tauto
    rw [hset] at hcard
    have hle := Finset.card_insert_le i ({j} : Finset V); rw [Finset.card_singleton] at hle; omega
  · subst h; have hset : ({i, j, j} : Finset V) = {i, j} := by ext x; simp
    rw [hset] at hcard
    have hle := Finset.card_insert_le i ({j} : Finset V); rw [Finset.card_singleton] at hle; omega

/-- Corner arc length $l_v^f(k)$ on a 3-element face `f` at vertex `v ∈ f`. -/
noncomputable def faceArcLenOfCurv (k : V → ℝ) (f : Finset V) (hf : f.card = 3)
    (v : V) (hv : v ∈ f) : ℝ :=
  cornerAngle (fun a b c ↦ triArcLenCurv (k a) (k b) (k c)) f hf v hv
lemma faceArcLenOfCurv_def (k : V → ℝ) (f : Finset V) (hf : f.card = 3) (v : V) (hv : v ∈ f) :
    faceArcLenOfCurv k f hf v hv =
      cornerAngle (fun a b c ↦ triArcLenCurv (k a) (k b) (k c)) f hf v hv := rfl

/-- Corner geodesic curvature $L_v^f(k) = l_v^f(k)\, k_v$ on a 3-element face `f` at `v ∈ f`. -/
noncomputable def faceGeodCurvOfCurv (k : V → ℝ) (f : Finset V) (hf : f.card = 3)
    (v : V) (hv : v ∈ f) : ℝ :=
  cornerAngle (fun a b c ↦ triGeodCurvOfCurv (k a) (k b) (k c)) f hf v hv
lemma faceGeodCurvOfCurv_def (k : V → ℝ) (f : Finset V) (hf : f.card = 3) (v : V) (hv : v ∈ f) :
    faceGeodCurvOfCurv k f hf v hv =
      cornerAngle (fun a b c ↦ triGeodCurvOfCurv (k a) (k b) (k c)) f hf v hv := rfl

/-- Corner geodesic curvature $L_v^f(K)$ in log-curvature coordinates $K_i = \ln k_i$. -/
noncomputable def faceGeodCurv (K : V → ℝ) (f : Finset V) (hf : f.card = 3)
    (v : V) (hv : v ∈ f) : ℝ :=
  faceGeodCurvOfCurv (fun i ↦ Real.exp (K i)) f hf v hv
lemma faceGeodCurv_def (K : V → ℝ) (f : Finset V) (hf : f.card = 3) (v : V) (hv : v ∈ f) :
    faceGeodCurv K f hf v hv = faceGeodCurvOfCurv (fun i ↦ Real.exp (K i)) f hf v hv := rfl
private lemma face_eq_image_cyclic {f : Finset V} (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (a : Fin 3) : f = {g a, g (triNext a), g (triPrev a)} := by
  rw [← hg]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    have hm : m = a ∨ m = triNext a ∨ m = triPrev a := by revert m; fin_cases a <;> decide
    rcases hm with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> [exact ⟨a, rfl⟩; exact ⟨triNext a, rfl⟩; exact ⟨triPrev a, rfl⟩]
lemma faceArcLenOfCurv_triple (k : V → ℝ) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hf : ({u, v, w} : Finset V).card = 3) (hu : u ∈ ({u, v, w} : Finset V)) :
    faceArcLenOfCurv k {u, v, w} hf u hu = triArcLenCurv (k u) (k v) (k w) :=
  cornerAngle_triple (α := fun a b c ↦ triArcLenCurv (k a) (k b) (k c))
    (fun a b c ↦ triArcLenCurv_comm (k a) (k b) (k c)) huv huw hvw hf hu
lemma faceGeodCurvOfCurv_triple (k : V → ℝ) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hf : ({u, v, w} : Finset V).card = 3) (hu : u ∈ ({u, v, w} : Finset V)) :
    faceGeodCurvOfCurv k {u, v, w} hf u hu = triGeodCurvOfCurv (k u) (k v) (k w) :=
  cornerAngle_triple (α := fun a b c ↦ triGeodCurvOfCurv (k a) (k b) (k c))
    (fun a b c ↦ triGeodCurvOfCurv_comm (k a) (k b) (k c)) huv huw hvw hf hu
private lemma faceGeodCurvOfCurv_image_eq_mul (k : V → ℝ) {f : Finset V} (hf : f.card = 3)
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) (a : Fin 3) (ha : g a ∈ f) :
    faceGeodCurvOfCurv k f hf (g a) ha = faceArcLenOfCurv k f hf (g a) ha * k (g a) := by
  have hfeq := face_eq_image_cyclic g hg a; subst hfeq
  rw [faceGeodCurvOfCurv_triple k (g.injective.ne (triNext_ne_self a).symm)
    (g.injective.ne (triPrev_ne_self a).symm) (g.injective.ne (triNext_ne_triPrev a)) hf ha,
    faceArcLenOfCurv_triple k (g.injective.ne (triNext_ne_self a).symm)
    (g.injective.ne (triPrev_ne_self a).symm) (g.injective.ne (triNext_ne_triPrev a)) hf ha,
    triGeodCurvOfCurv_def, mul_comm]
lemma faceGeodCurvOfCurv_eq_mul_faceArcLenOfCurv (k : V → ℝ) (f : Finset V) (hf : f.card = 3)
    (v : V) (hv : v ∈ f) :
    faceGeodCurvOfCurv k f hf v hv = faceArcLenOfCurv k f hf v hv * k v := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ((image_faceVerts f hf).symm ▸ hv)
  exact faceGeodCurvOfCurv_image_eq_mul k hf (faceVerts f hf) (image_faceVerts f hf) a hv
/-- Evaluation of `faceGeodCurv` on an explicit 3-vertex face `{u, v, w}`. -/
theorem faceGeodCurv_triple (K : V → ℝ) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hf : ({u, v, w} : Finset V).card = 3) (hu : u ∈ ({u, v, w} : Finset V)) :
    faceGeodCurv K {u, v, w} hf u hu =
      triGeodCurvOfCurv (Real.exp (K u)) (Real.exp (K v)) (Real.exp (K w)) :=
  faceGeodCurvOfCurv_triple (fun i ↦ Real.exp (K i)) huv huw hvw hf hu
/-- Agreement of `faceGeodCurv` with `triGeodCurv` under any `g : Fin 3 ↪ V` with image `f`. -/
theorem faceGeodCurv_eq_triGeodCurv (K : V → ℝ) {f : Finset V} (hf : f.card = 3)
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) (a : Fin 3) (ha : g a ∈ f) :
    faceGeodCurv K f hf (g a) ha = triGeodCurv (triVert g K) a := by
  have hfeq := face_eq_image_cyclic g hg a; subst hfeq
  rw [faceGeodCurv_triple K (g.injective.ne (triNext_ne_self a).symm)
    (g.injective.ne (triPrev_ne_self a).symm) (g.injective.ne (triNext_ne_triPrev a)) hf ha]; rfl
lemma faceGeodCurv_pos (K : V → ℝ) {f : Finset V} (hf : f.card = 3) (v : V) (hv : v ∈ f) :
    0 < faceGeodCurv K f hf v hv := by
  let g := faceVerts f hf; have hg := image_faceVerts f hf
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hv)
  rw [faceGeodCurv_eq_triGeodCurv K hf g hg a hv]; exact triGeodCurv_pos _ a
/-- Hyperbolic area $\mathrm{Area}(\Omega_f) = \pi - \sum_{v \in f} L_v^f(K)$ on a face `f`. -/
noncomputable def faceArea (K : V → ℝ) (f : Finset V) (hf : f.card = 3) : ℝ :=
  Real.pi - ∑ v ∈ f.attach, faceGeodCurv K f hf v.1 v.2
lemma faceArea_def (K : V → ℝ) (f : Finset V) (hf : f.card = 3) :
    faceArea K f hf = Real.pi - ∑ v ∈ f.attach, faceGeodCurv K f hf v.1 v.2 := rfl
/-- Gauss–Bonnet formula $\mathrm{Area}(\Omega_f) = \pi - \sum_{v \in f} L_v^f(K)$ on a face `f`. -/
theorem faceArea_eq_pi_sub_sum (K : V → ℝ) (f : Finset V) (hf : f.card = 3) :
    faceArea K f hf = Real.pi - ∑ v ∈ f.attach, faceGeodCurv K f hf v.1 v.2 := rfl
/-- Agreement of `faceArea` with `triArea` under any `g : Fin 3 ↪ V` with image `f`. -/
theorem faceArea_eq_triArea (K : V → ℝ) {f : Finset V} (hf : f.card = 3)
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) : faceArea K f hf = triArea (triVert g K) := by
  let g₀ := faceVerts f hf; have hg₀ := image_faceVerts f hf
  have hsum : ∑ v ∈ f.attach, faceGeodCurv K f hf v.1 v.2 =
      ∑ a : Fin 3, triGeodCurv (triVert g₀ K) a := by
    rw [← sum_faceVerts_attach_eq f hf (fun v hv ↦ faceGeodCurv K f hf v hv)]
    exact Finset.sum_congr rfl fun a _ ↦
      faceGeodCurv_eq_triGeodCurv K hf g₀ hg₀ a (faceVerts_mem f hf a)
  obtain ⟨σ, hσ⟩ := faceVerts_equiv_perm g₀ g hg₀ hg
  have hcomp : triVert g K = triVert g₀ K ∘ σ := by ext a; simp [triVert_apply, hσ a]
  rw [faceArea_def, hsum, ← triArea_def, hcomp, triArea_perm]
/-- Strict positivity $\mathrm{Area}(\Omega_f) > 0$ of the enclosed curvilinear area on `f`. -/
theorem faceArea_pos (K : V → ℝ) {f : Finset V} (hf : f.card = 3) : 0 < faceArea K f hf := by
  rw [faceArea_eq_triArea K hf (faceVerts f hf) (image_faceVerts f hf)]; exact triArea_pos _
end FaceQuantities

section SurfaceQuantities
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma contDiff_faceGeodCurv {f : Finset V} (hf : f.card = 3) (v : V) (hv : v ∈ f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K : V → ℝ ↦ faceGeodCurv K f hf v hv) := by
  let g := faceVerts f hf; have hg := image_faceVerts f hf
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hv)
  have hfun : (fun K : V → ℝ ↦ faceGeodCurv K f hf (g a) hv) =
      fun K ↦ triGeodCurv (triVertCLM g K) a :=
    funext fun K ↦ faceGeodCurv_eq_triGeodCurv K hf g hg a hv
  rw [hfun]; exact (contDiff_triGeodCurv a).comp (triVertCLM g).contDiff
private lemma contDiff_faceArea {f : Finset V} (hf : f.card = 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K : V → ℝ ↦ faceArea K f hf) := by
  let g := faceVerts f hf
  have hfun : (fun K : V → ℝ ↦ faceArea K f hf) = fun K ↦ triArea (triVertCLM g K) :=
    funext fun K ↦ faceArea_eq_triArea K hf g (image_faceVerts f hf)
  rw [hfun]; exact contDiff_triArea.comp (triVertCLM g).contDiff
/-- Total arc length $l(v) = \sum_{f \ni v} l_v^f(k)$ of the circle centered at vertex `v`. -/
noncomputable def totalCircleLength (T : TriangulatedSurface V) (k : V → ℝ) (v : V) : ℝ :=
  ∑ f ∈ T.faces.attach,
    if hv : v ∈ f.1 then faceArcLenOfCurv k f.1 (T.face_card f.1 f.2) v hv else 0
lemma totalCircleLength_def (T : TriangulatedSurface V) (k : V → ℝ) (v : V) :
    totalCircleLength T k v = ∑ f ∈ T.faces.attach,
      if hv : v ∈ f.1 then faceArcLenOfCurv k f.1 (T.face_card f.1 f.2) v hv else 0 := rfl
/-- Total geodesic curvature $L_v(k) = \sum_{f \ni v} L_v^f(k)$ at vertex `v`. -/
noncomputable def totalGeodesicCurvatureOfCurv (T : TriangulatedSurface V) (k : V → ℝ) (v : V) :
    ℝ :=
  ∑ f ∈ T.faces.attach,
    if hv : v ∈ f.1 then faceGeodCurvOfCurv k f.1 (T.face_card f.1 f.2) v hv else 0
lemma totalGeodesicCurvatureOfCurv_def (T : TriangulatedSurface V) (k : V → ℝ) (v : V) :
    totalGeodesicCurvatureOfCurv T k v = ∑ f ∈ T.faces.attach,
      if hv : v ∈ f.1 then faceGeodCurvOfCurv k f.1 (T.face_card f.1 f.2) v hv else 0 := rfl
/-- Total geodesic curvature map $L : \mathbb{R}^V \to \mathbb{R}^V$ in log-coordinates
$K_i = \ln k_i$. -/
noncomputable def totalGeodesicCurvature (T : TriangulatedSurface V) (K : V → ℝ) : V → ℝ :=
  fun v ↦ totalGeodesicCurvatureOfCurv T (fun i ↦ Real.exp (K i)) v
lemma totalGeodesicCurvature_def (T : TriangulatedSurface V) (K : V → ℝ) :
    totalGeodesicCurvature T K =
      fun v ↦ totalGeodesicCurvatureOfCurv T (fun i ↦ Real.exp (K i)) v := rfl
lemma totalGeodesicCurvature_apply (T : TriangulatedSurface V) (K : V → ℝ) (v : V) :
    totalGeodesicCurvature T K v = ∑ f ∈ T.faces.attach,
      if hv : v ∈ f.1 then faceGeodCurv K f.1 (T.face_card f.1 f.2) v hv else 0 := rfl
/-- Identity $L_v = l(v)\, k(v)$ relating vertex total geodesic curvature to circle length. -/
theorem totalGeodesicCurvatureOfCurv_eq_mul_totalCircleLength (T : TriangulatedSurface V)
    (k : V → ℝ) (v : V) : totalGeodesicCurvatureOfCurv T k v = totalCircleLength T k v * k v := by
  rw [totalGeodesicCurvatureOfCurv_def, totalCircleLength_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs with hv
  · exact faceGeodCurvOfCurv_eq_mul_faceArcLenOfCurv k f.1 (T.face_card f.1 f.2) v hv
  · simp
/-- Strict positivity $L_v(K) > 0$ at every vertex `v` of `T`. -/
theorem totalGeodesicCurvature_pos (T : TriangulatedSurface V) (K : V → ℝ) (v : V) :
    0 < totalGeodesicCurvature T K v := by
  rw [totalGeodesicCurvature_apply]; obtain ⟨f₀, hf₀, hv₀⟩ := T.vertex_in_face v
  refine Finset.sum_pos' (fun f _ ↦ ?_) ⟨⟨f₀, hf₀⟩, Finset.mem_attach _ _, ?_⟩
  · split_ifs with hv <;> [exact (faceGeodCurv_pos K (T.face_card f.1 f.2) v hv).le; exact le_rfl]
  · rw [dite_eq_left hv₀]; exact faceGeodCurv_pos K (T.face_card f₀ hf₀) v hv₀
/-- Smoothness ($C^\infty$) of `K ↦ totalGeodesicCurvature T K v`. -/
theorem contDiff_totalGeodesicCurvature_apply (T : TriangulatedSurface V) (v : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ totalGeodesicCurvature T K v) := by
  simp only [totalGeodesicCurvature_apply]; refine ContDiff.sum fun f _ ↦ ?_
  by_cases hv : v ∈ f.1
  · simpa only [dite_eq_left hv] using contDiff_faceGeodCurv (T.face_card f.1 f.2) v hv
  · simpa only [dite_eq_right hv] using contDiff_const
/-- Smoothness ($C^\infty$) of `totalGeodesicCurvature T : (V → ℝ) → (V → ℝ)`. -/
theorem contDiff_totalGeodesicCurvature (T : TriangulatedSurface V) :
    ContDiff ℝ (⊤ : ℕ∞) (totalGeodesicCurvature T) :=
  contDiff_pi.mpr (contDiff_totalGeodesicCurvature_apply T)
/-- Total enclosed curvilinear area $\sum_{f \in F} \mathrm{Area}(\Omega_f)$ across `T`. -/
noncomputable def totalArea (T : TriangulatedSurface V) (K : V → ℝ) : ℝ :=
  ∑ f ∈ T.faces.attach, faceArea K f.1 (T.face_card f.1 f.2)
lemma totalArea_def (T : TriangulatedSurface V) (K : V → ℝ) :
    totalArea T K = ∑ f ∈ T.faces.attach, faceArea K f.1 (T.face_card f.1 f.2) := rfl
/-- Smoothness ($C^\infty$) of `totalArea T` on `V → ℝ`. -/
theorem contDiff_totalArea (T : TriangulatedSurface V) : ContDiff ℝ (⊤ : ℕ∞) (totalArea T) :=
  ContDiff.sum fun f _ ↦ contDiff_faceArea (T.face_card f.1 f.2)
/-- Global Gauss–Bonnet relation $\sum_{v \in V} L_v(K) = |F|\,\pi - \mathrm{Area}(K)$. -/
theorem sum_totalGeodesicCurvature_eq (T : TriangulatedSurface V) (K : V → ℝ) :
    ∑ v : V, totalGeodesicCurvature T K v = (T.faces.card : ℝ) * Real.pi - totalArea T K := by
  simp only [totalGeodesicCurvature_apply, totalArea_def, faceArea_def]
  rw [Finset.sum_comm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    sub_sub_cancel]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let fn : V → ℝ := fun v ↦
    if hv : v ∈ f.1 then faceGeodCurv K f.1 (T.face_card f.1 f.2) v hv else 0
  change (∑ v : V, fn v) = _
  rw [← Finset.sum_subset (Finset.subset_univ f.1) (fun v _ hv ↦ dite_eq_right hv),
    ← Finset.sum_attach f.1 fn]
  exact Finset.sum_congr rfl fun v _ ↦ dite_eq_left v.2

/-! ### 3. Admissible Curvature Polytope $\Omega$ and Tetrahedron Horocycle Counterexample -/

/-- The finite set $F_I$ of triangular faces of `T` having at least one vertex in `I`. -/
def facesMeeting (T : TriangulatedSurface V) (I : Finset V) : Finset (Finset V) :=
  T.faces.filter (fun f ↦ (f ∩ I).Nonempty)
lemma facesMeeting_def (T : TriangulatedSurface V) (I : Finset V) :
    facesMeeting T I = T.faces.filter (fun f ↦ (f ∩ I).Nonempty) := rfl
@[simp, grind =] lemma mem_facesMeeting_iff {T : TriangulatedSurface V} {I f : Finset V} :
    f ∈ facesMeeting T I ↔ f ∈ T.faces ∧ (f ∩ I).Nonempty := by simp [facesMeeting]

/-- Admissible total geodesic curvature polytope $\Omega = \{L \in \mathbb{R}_{>0}^V \mid
\forall I \subseteq V,\, I \ne \emptyset \implies \sum_{i \in I} L_i < \pi |F_I|\}$. -/
def curvaturePolytope (T : TriangulatedSurface V) : Set (V → ℝ) :=
  {L | (∀ i : V, 0 < L i) ∧
    ∀ I : Finset V, I.Nonempty → (∑ i ∈ I, L i) < Real.pi * (facesMeeting T I).card}
lemma curvaturePolytope_def (T : TriangulatedSurface V) :
    curvaturePolytope T = {L | (∀ i : V, 0 < L i) ∧
      ∀ I : Finset V, I.Nonempty → (∑ i ∈ I, L i) < Real.pi * (facesMeeting T I).card} := rfl
@[simp, grind =] lemma mem_curvaturePolytope_iff {T : TriangulatedSurface V} {L : V → ℝ} :
    L ∈ curvaturePolytope T ↔ (∀ i : V, 0 < L i) ∧
      ∀ I : Finset V, I.Nonempty → (∑ i ∈ I, L i) < Real.pi * (facesMeeting T I).card := Iff.rfl

/-- Necessity of the polytope inequalities: `totalGeodesicCurvature T K ∈ curvaturePolytope T`. -/
theorem totalGeodesicCurvature_mem_curvaturePolytope (T : TriangulatedSurface V) (K : V → ℝ) :
    totalGeodesicCurvature T K ∈ curvaturePolytope T := by
  refine ⟨totalGeodesicCurvature_pos T K, fun I hI ↦ ?_⟩
  obtain ⟨v₀, hv₀I⟩ := hI; obtain ⟨f₀, hf₀, hv₀f⟩ := T.vertex_in_face v₀
  have hFM_ne : (facesMeeting T I).Nonempty :=
    ⟨f₀, mem_facesMeeting_iff.mpr ⟨hf₀, ⟨v₀, Finset.mem_inter.mpr ⟨hv₀f, hv₀I⟩⟩⟩⟩
  have hsub : facesMeeting T I ⊆ T.faces := Finset.filter_subset _ _
  have hsum_eq : ∑ i ∈ I, totalGeodesicCurvature T K i =
      ∑ f ∈ (facesMeeting T I).attach, ∑ i ∈ I,
        if hi : i ∈ f.1 then faceGeodCurv K f.1 (T.face_card f.1 (hsub f.2)) i hi else 0 := by
    simp only [totalGeodesicCurvature_apply]; rw [Finset.sum_comm]
    refine sum_attach_sub hsub (fun f hf ↦ ∑ i ∈ I,
      if hi : i ∈ f then faceGeodCurv K f (T.face_card f hf) i hi else 0) fun f hfF hnot ↦ ?_
    have hemp : ¬ (f ∩ I).Nonempty := fun hne ↦ hnot (mem_facesMeeting_iff.mpr ⟨hfF, hne⟩)
    exact Finset.sum_eq_zero fun i hiI ↦
      dite_eq_right fun hif ↦ hemp ⟨i, Finset.mem_inter.mpr ⟨hif, hiI⟩⟩
  rw [hsum_eq]
  have hface_lt : ∀ f ∈ (facesMeeting T I).attach,
      (∑ i ∈ I, if hi : i ∈ f.1 then faceGeodCurv K f.1 (T.face_card f.1 (hsub f.2)) i hi else 0) <
        Real.pi := by
    intro f _
    let hf3 := T.face_card f.1 (hsub f.2)
    let fn : V → ℝ := fun i ↦ if hi : i ∈ f.1 then faceGeodCurv K f.1 hf3 i hi else 0
    have hle : (∑ i ∈ I, fn i) ≤ ∑ v ∈ f.1.attach, faceGeodCurv K f.1 hf3 v.1 v.2 := by
      have h1 : (∑ i ∈ I, fn i) = ∑ i ∈ f.1 ∩ I, fn i :=
        (Finset.sum_subset Finset.inter_subset_right fun i hiI hnot ↦
          dite_eq_right fun hif ↦ hnot (Finset.mem_inter.mpr ⟨hif, hiI⟩)).symm
      have h2 : (∑ v ∈ f.1.attach, faceGeodCurv K f.1 hf3 v.1 v.2) = ∑ i ∈ f.1, fn i := by
        rw [← Finset.sum_attach f.1 fn]
        exact Finset.sum_congr rfl fun v _ ↦ (dite_eq_left v.2).symm
      rw [h1, h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ ↦ ?_
      dsimp only [fn]
      by_cases hif : i ∈ f.1 <;> [rw [dite_eq_left hif]; rw [dite_eq_right hif]]
      exact (faceGeodCurv_pos K hf3 i hif).le
    have hpos := faceArea_pos K hf3; rw [faceArea_def] at hpos; linarith
  calc ∑ f ∈ (facesMeeting T I).attach,
        (∑ i ∈ I, if hi : i ∈ f.1 then faceGeodCurv K f.1 (T.face_card f.1 (hsub f.2)) i hi else 0)
      < ∑ _f ∈ (facesMeeting T I).attach, Real.pi :=
        Finset.sum_lt_sum_of_nonempty (Finset.attach_nonempty_iff.mpr hFM_ne) hface_lt
    _ = Real.pi * (facesMeeting T I).card := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm]
/-- Necessity of the polytope inequalities in curvature coordinates `k : V → ℝ` (`0 < k i`). -/
theorem totalGeodesicCurvatureOfCurv_mem_curvaturePolytope (T : TriangulatedSurface V)
    {k : V → ℝ} (hk : ∀ i : V, 0 < k i) :
    totalGeodesicCurvatureOfCurv T k ∈ curvaturePolytope T := by
  have heq : totalGeodesicCurvatureOfCurv T k =
      totalGeodesicCurvature T (fun i ↦ Real.log (k i)) := by
    ext v; simp only [totalGeodesicCurvature_def]; congr 2; ext i; exact (Real.exp_log (hk i)).symm
  rw [heq]; exact totalGeodesicCurvature_mem_curvaturePolytope T _
/-- Literal transcription of the set printed in the source display for $\Omega$, summing
$\sum_{i \in V} L_i$ over all of `V` for strict subsets `I ⊂ Finset.univ`. -/
def literalEqOnePolytope (T : TriangulatedSurface V) : Set (V → ℝ) :=
  {L | (∀ i : V, 0 < L i) ∧
    ∀ I : Finset V, I ⊂ Finset.univ → (∑ i : V, L i) < Real.pi * (facesMeeting T I).card}
lemma literalEqOnePolytope_def (T : TriangulatedSurface V) :
    literalEqOnePolytope T = {L | (∀ i : V, 0 < L i) ∧
      ∀ I : Finset V, I ⊂ Finset.univ → (∑ i : V, L i) < Real.pi * (facesMeeting T I).card} := rfl
@[simp, grind =] lemma mem_literalEqOnePolytope_iff {T : TriangulatedSurface V} {L : V → ℝ} :
    L ∈ literalEqOnePolytope T ↔ (∀ i : V, 0 < L i) ∧
      ∀ I : Finset V, I ⊂ Finset.univ → (∑ i : V, L i) < Real.pi * (facesMeeting T I).card :=
  Iff.rfl

/-! ### 4. Weights $B_{ij}$, $A_i$, Matrices $\Lambda_A, \Lambda_B, \Lambda$, and Decomposition -/
private lemma fderiv_faceGeodCurv_single_of_notMem (T : TriangulatedSurface V) (K : V → ℝ)
    {f : Finset V} (hf : f ∈ T.faces) (i : V) (hi : i ∈ f) {j : V} (hj : j ∉ f) :
    fderiv ℝ (fun K' ↦ faceGeodCurv K' f (T.face_card f hf) i hi) K (Pi.single j 1) = 0 := by
  let hf3 := T.face_card f hf; let g := faceVerts f hf3; have hg := image_faceVerts f hf3
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hi)
  have hfun : (fun K' : V → ℝ ↦ faceGeodCurv K' f hf3 (g a) hi) =
      (fun x ↦ triGeodCurv x a) ∘ triVertCLM g :=
    funext fun K' ↦ faceGeodCurv_eq_triGeodCurv K' hf3 g hg a hi
  have hfd := (((contDiff_triGeodCurv a).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := triVertCLM g K)).comp K (triVertCLM g).hasFDerivAt
  rw [hfun, hfd.fderiv, ContinuousLinearMap.comp_apply, triVertCLM_single_of_notMem g hg hj,
    map_zero]
private lemma fderiv_faceGeodCurv_single_eq_triPartialGeodCurv (T : TriangulatedSurface V)
    (K : V → ℝ) {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (a b : Fin 3) (ha : g a ∈ f) :
    fderiv ℝ (fun K' ↦ faceGeodCurv K' f (T.face_card f hf) (g a) ha) K (Pi.single (g b) 1) =
      triPartialGeodCurv (triVert g K) a b := by
  have hfun : (fun K' : V → ℝ ↦ faceGeodCurv K' f (T.face_card f hf) (g a) ha) =
      (fun x ↦ triGeodCurv x a) ∘ triVertCLM g :=
    funext fun K' ↦ faceGeodCurv_eq_triGeodCurv K' (T.face_card f hf) g hg a ha
  have hfd := (((contDiff_triGeodCurv a).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := triVertCLM g K)).comp K (triVertCLM g).hasFDerivAt
  rw [hfun, hfd.fderiv, ContinuousLinearMap.comp_apply, triVertCLM_single_apply g b]; rfl
private lemma fderiv_faceArea_single_of_notMem (T : TriangulatedSurface V) (K : V → ℝ)
    {f : Finset V} (hf : f ∈ T.faces) {i : V} (hi : i ∉ f) :
    fderiv ℝ (fun K' ↦ faceArea K' f (T.face_card f hf)) K (Pi.single i 1) = 0 := by
  let hf3 := T.face_card f hf; let g := faceVerts f hf3; have hg := image_faceVerts f hf3
  have hfun : (fun K' : V → ℝ ↦ faceArea K' f hf3) = triArea ∘ triVertCLM g :=
    funext fun K' ↦ faceArea_eq_triArea K' hf3 g hg
  have hfd := ((contDiff_triArea.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := triVertCLM g K)).comp K (triVertCLM g).hasFDerivAt
  rw [hfun, hfd.fderiv, ContinuousLinearMap.comp_apply, triVertCLM_single_of_notMem g hg hi,
    map_zero]
private lemma fderiv_faceArea_single_eq_triPartialArea (T : TriangulatedSurface V) (K : V → ℝ)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) (a : Fin 3) :
    fderiv ℝ (fun K' ↦ faceArea K' f (T.face_card f hf)) K (Pi.single (g a) 1) =
      triPartialArea (triVert g K) a := by
  have hfun : (fun K' : V → ℝ ↦ faceArea K' f (T.face_card f hf)) = triArea ∘ triVertCLM g :=
    funext fun K' ↦ faceArea_eq_triArea K' (T.face_card f hf) g hg
  have hfd := ((contDiff_triArea.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := triVertCLM g K)).comp K (triVertCLM g).hasFDerivAt
  rw [hfun, hfd.fderiv, ContinuousLinearMap.comp_apply, triVertCLM_single_apply g a]; rfl
/-- Edge weight $B_{ij}(K)$: sum of $\frac{\partial L_i^f}{\partial K_j}(K)$ over the two faces
sharing `{i, j} ∈ T.edges`, and `0` otherwise. -/
noncomputable def edgeWeightB (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) : ℝ :=
  if s(i, j) ∈ T.edges then
    ∑ f ∈ T.faces.attach, if hi : i ∈ f.1 then if _hj : j ∈ f.1 then
      fderiv ℝ (fun K' ↦ faceGeodCurv K' f.1 (T.face_card f.1 f.2) i hi) K (Pi.single j 1)
    else 0 else 0
  else 0
lemma edgeWeightB_def (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) :
    edgeWeightB T K i j = if s(i, j) ∈ T.edges then
      ∑ f ∈ T.faces.attach, if hi : i ∈ f.1 then if _hj : j ∈ f.1 then
        fderiv ℝ (fun K' ↦ faceGeodCurv K' f.1 (T.face_card f.1 f.2) i hi) K (Pi.single j 1)
      else 0 else 0
    else 0 := rfl
/-- Vanishing of `edgeWeightB T K i j` when `s(i, j) ∉ T.edges`. -/
theorem edgeWeightB_of_notMem_edges (T : TriangulatedSurface V) (K : V → ℝ) {i j : V}
    (h : s(i, j) ∉ T.edges) : edgeWeightB T K i j = 0 := by
  rw [edgeWeightB_def, ite_eq_right_iff]; exact fun he ↦ False.elim (h he)
/-- Explicit two-face formula $B_{ij} = \frac{\partial L_i^{jk}}{\partial K_j} +
\frac{\partial L_i^{jl}}{\partial K_j}$ for `{i, j} ∈ T.edges` shared by `{i, j, k}` and
`{i, j, l}` (`k ≠ l`). -/
theorem edgeWeightB_eq_add_of_opposite (T : TriangulatedSurface V) (K : V → ℝ) {i j k l : V}
    (he : s(i, j) ∈ T.edges) (hkl : k ≠ l)
    (hfk : ({i, j, k} : Finset V) ∈ T.faces) (hfl : ({i, j, l} : Finset V) ∈ T.faces) :
    edgeWeightB T K i j =
      fderiv ℝ (fun K' ↦ faceGeodCurv K' {i, j, k} (T.face_card _ hfk) i (by simp)) K
        (Pi.single j 1) +
      fderiv ℝ (fun K' ↦ faceGeodCurv K' {i, j, l} (T.face_card _ hfl) i (by simp)) K
        (Pi.single j 1) := by
  rcases distinct_of_triple_card_three (T.face_card _ hfk) with ⟨_, hik, hjk⟩
  have hf_ne : ({i, j, k} : Finset V) ≠ {i, j, l} := fun h ↦ by
    have hk_mem : k ∈ ({i, j, l} : Finset V) := h ▸ by simp
    rcases Finset.mem_insert.mp hk_mem with rfl | hk'
    · exact hik rfl
    · rcases Finset.mem_insert.mp hk' with rfl | hk'' <;>
        [exact hjk rfl; exact hkl (Finset.mem_singleton.mp hk'')]
  have hinc_eq : T.incidentFaces s(i, j) = {{i, j, k}, {i, j, l}} := by
    refine (Finset.eq_of_subset_of_card_le (fun f hf ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact (T.mem_incidentFaces_iff _ _).mpr ⟨hfk, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩
      · rw [Finset.mem_singleton.mp hf']
        exact (T.mem_incidentFaces_iff _ _).mpr ⟨hfl, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩
    · rw [T.card_incidentFaces he, Finset.card_pair hf_ne]
  rw [edgeWeightB_def, ite_eq_left he]
  have hsub : T.incidentFaces s(i, j) ⊆ T.faces := Finset.filter_subset _ _
  let fn : Finset V → ℝ := fun f ↦ if hf : f ∈ T.faces then if hi : i ∈ f then if _hj : j ∈ f then
    fderiv ℝ (fun K' ↦ faceGeodCurv K' f (T.face_card f hf) i hi) K (Pi.single j 1)
    else 0 else 0 else 0
  rw [sum_attach_sub hsub (fun f hf ↦ if hi : i ∈ f then if _hj : j ∈ f then
    fderiv ℝ (fun K' ↦ faceGeodCurv K' f (T.face_card f hf) i hi) K (Pi.single j 1) else 0 else 0)]
  · have hpair : (∑ f ∈ (T.incidentFaces s(i, j)).attach,
        if hi : i ∈ f.1 then if _hj : j ∈ f.1 then
          fderiv ℝ (fun K' ↦ faceGeodCurv K' f.1 (T.face_card f.1 (hsub f.2)) i hi) K
            (Pi.single j 1) else 0 else 0) = ∑ f ∈ T.incidentFaces s(i, j), fn f := by
      rw [← Finset.sum_attach (T.incidentFaces s(i, j)) fn]
      exact Finset.sum_congr rfl fun f _ ↦ by dsimp only [fn]; rw [dite_eq_left (hsub f.2)]
    rw [hpair, hinc_eq, Finset.sum_pair hf_ne]; dsimp only [fn]
    rw [dite_eq_left hfk, dite_eq_left (by simp : i ∈ ({i, j, k} : Finset V)),
      dite_eq_left (by simp : j ∈ ({i, j, k} : Finset V)), dite_eq_left hfl,
      dite_eq_left (by simp : i ∈ ({i, j, l} : Finset V)),
      dite_eq_left (by simp : j ∈ ({i, j, l} : Finset V))]
  · intro f hfF hnot; split_ifs with hi hj
    · exact False.elim (hnot ((T.mem_incidentFaces_iff _ _).mpr ⟨hfF, fun v hv ↦ by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩))
    · rfl
    · rfl
lemma edgeWeightB_eq_triPartialGeodCurv_add_of_opposite (T : TriangulatedSurface V) (K : V → ℝ)
    {i j k l : V} (he : s(i, j) ∈ T.edges) (hkl : k ≠ l)
    (hfk : ({i, j, k} : Finset V) ∈ T.faces) (hfl : ({i, j, l} : Finset V) ∈ T.faces) :
    edgeWeightB T K i j =
      triPartialGeodCurv ![K i, K j, K k] 0 1 + triPartialGeodCurv ![K i, K j, K l] 0 1 := by
  rcases distinct_of_triple_card_three (T.face_card _ hfk) with ⟨hij, hik, hjk⟩
  rcases distinct_of_triple_card_three (T.face_card _ hfl) with ⟨_, hil, hjl⟩
  rw [edgeWeightB_eq_add_of_opposite T K he hkl hfk hfl]
  let gk := tripleEmbedding hij hik hjk; let gl := tripleEmbedding hij hil hjl
  have h1 := fderiv_faceGeodCurv_single_eq_triPartialGeodCurv T K hfk gk
    (image_tripleEmbedding hij hik hjk) 0 1 (Finset.mem_insert_self i _)
  have h2 := fderiv_faceGeodCurv_single_eq_triPartialGeodCurv T K hfl gl
    (image_tripleEmbedding hij hil hjl) 0 1 (Finset.mem_insert_self i _)
  have hvk : triVert gk K = ![K i, K j, K k] := by ext a; fin_cases a <;> rfl
  have hvl : triVert gl K = ![K i, K j, K l] := by ext a; fin_cases a <;> rfl
  rw [hvk] at h1; rw [hvl] at h2; exact congrArg₂ (· + ·) h1 h2
/-- Symmetry $B_{ij} = B_{ji}$ of the edge weights on `T`. -/
theorem edgeWeightB_symm (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) :
    edgeWeightB T K i j = edgeWeightB T K j i := by
  by_cases he : s(i, j) ∈ T.edges
  · have he' : s(j, i) ∈ T.edges := by rwa [Sym2.eq_swap]
    obtain ⟨k, l, hkl, _, _, _, _, hfk, hfl, _⟩ := T.exists_opposite_vertices he
    have hfk' : ({j, i, k} : Finset V) ∈ T.faces := by convert hfk using 1; ext x; simp; tauto
    have hfl' : ({j, i, l} : Finset V) ∈ T.faces := by convert hfl using 1; ext x; simp; tauto
    rw [edgeWeightB_eq_triPartialGeodCurv_add_of_opposite T K he hkl hfk hfl,
      edgeWeightB_eq_triPartialGeodCurv_add_of_opposite T K he' hkl hfk' hfl']
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hswap : ∀ m : V, (![K j, K i, K m] : Fin 3 → ℝ) = ![K i, K j, K m] ∘ σ :=
      fun m ↦ by ext a; fin_cases a <;> rfl
    rw [hswap k, hswap l, triPartialGeodCurv_perm, triPartialGeodCurv_perm]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, triPartialGeodCurv_symm _ 1 0]
  · have he' : s(j, i) ∉ T.edges := by rwa [Sym2.eq_swap]
    rw [edgeWeightB_of_notMem_edges T K he, edgeWeightB_of_notMem_edges T K he']
/-- Strict negativity $B_{ij} < 0$ for every edge `{i, j} ∈ T.edges`. -/
theorem edgeWeightB_neg_of_mem_edges (T : TriangulatedSurface V) (K : V → ℝ) {i j : V}
    (he : s(i, j) ∈ T.edges) : edgeWeightB T K i j < 0 := by
  obtain ⟨k, l, hkl, _, _, _, _, hfk, hfl, _⟩ := T.exists_opposite_vertices he
  rw [edgeWeightB_eq_triPartialGeodCurv_add_of_opposite T K he hkl hfk hfl]
  exact add_neg (triPartialGeodCurv_offDiag_neg _ (by decide))
    (triPartialGeodCurv_offDiag_neg _ (by decide))

/-- Smoothness ($C^\infty$) of `K ↦ edgeWeightB T K i j`. -/
theorem contDiff_edgeWeightB (T : TriangulatedSurface V) (i j : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ edgeWeightB T K i j) := by
  by_cases he : s(i, j) ∈ T.edges
  · simp only [edgeWeightB_def, ite_eq_left he]; refine ContDiff.sum fun f _ ↦ ?_
    by_cases hi : i ∈ f.1
    · by_cases hj : j ∈ f.1
      · simp only [dite_eq_left hi, dite_eq_left hj]
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
          ((contDiff_faceGeodCurv (T.face_card f.1 f.2) i hi).fderiv_right (m := (⊤ : ℕ∞))
            (by simp))
      · simpa only [dite_eq_left hi, dite_eq_right hj] using contDiff_const
    · simpa only [dite_eq_right hi] using contDiff_const
  · simpa only [edgeWeightB_of_notMem_edges T _ he] using contDiff_const

/-- Vertex area-variation weight $A_i(K) = \frac{\partial}{\partial K_i} \mathrm{totalArea}(K)$. -/
noncomputable def vertWeightA (T : TriangulatedSurface V) (K : V → ℝ) (i : V) : ℝ :=
  fderiv ℝ (totalArea T) K (Pi.single i 1)
lemma vertWeightA_def (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    vertWeightA T K i = fderiv ℝ (totalArea T) K (Pi.single i 1) := rfl
/-- Identification of `vertWeightA T K i` with `fderiv ℝ (totalArea T) K (Pi.single i 1)`. -/
theorem vertWeightA_eq_fderiv_totalArea (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    vertWeightA T K i = fderiv ℝ (totalArea T) K (Pi.single i 1) := rfl
lemma vertWeightA_eq_sum (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    vertWeightA T K i = ∑ f ∈ T.faces.attach,
      fderiv ℝ (fun K' ↦ faceArea K' f.1 (T.face_card f.1 f.2)) K (Pi.single i 1) := by
  have hsum : HasFDerivAt (totalArea T) (∑ f ∈ T.faces.attach,
      fderiv ℝ (fun K' ↦ faceArea K' f.1 (T.face_card f.1 f.2)) K) K := by
    have hs := HasFDerivAt.sum (u := T.faces.attach)
      (A := fun f K' ↦ faceArea K' f.1 (T.face_card f.1 f.2))
      (A' := fun f ↦ fderiv ℝ (fun K' ↦ faceArea K' f.1 (T.face_card f.1 f.2)) K) fun f _ ↦
        ((contDiff_faceArea (T.face_card f.1 f.2)).differentiable
          (by simp)).differentiableAt.hasFDerivAt
    convert hs using 1; ext K'; simp [totalArea_def]
  rw [vertWeightA_def, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]

/-- Strict negativity $A_i(K) < 0$ at every vertex `i` of `T`. -/
theorem vertWeightA_neg (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    vertWeightA T K i < 0 := by
  rw [vertWeightA_eq_sum, ← neg_pos, ← Finset.sum_neg_distrib]
  obtain ⟨f₀, hf₀, hi₀⟩ := T.vertex_in_face i
  refine Finset.sum_pos' (fun f _ ↦ ?_) ⟨⟨f₀, hf₀⟩, Finset.mem_attach _ _, ?_⟩
  · by_cases hi : i ∈ f.1
    · let hf3 := T.face_card f.1 f.2; let g := faceVerts f.1 hf3; have hg := image_faceVerts f.1 hf3
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hi)
      rw [fderiv_faceArea_single_eq_triPartialArea T K f.2 g hg a, neg_nonneg]
      exact (triPartialArea_neg _ a).le
    · rw [fderiv_faceArea_single_of_notMem T K f.2 hi, neg_zero]
  · let hf3 := T.face_card f₀ hf₀; let g := faceVerts f₀ hf3; have hg := image_faceVerts f₀ hf3
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hi₀)
    rw [fderiv_faceArea_single_eq_triPartialArea T K hf₀ g hg a, neg_pos]
    exact triPartialArea_neg _ a

/-- Smoothness ($C^\infty$) of `K ↦ vertWeightA T K i`. -/
theorem contDiff_vertWeightA_apply (T : TriangulatedSurface V) (i : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ vertWeightA T K i) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
    ((contDiff_totalArea T).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
/-- Smoothness ($C^\infty$) of `vertWeightA T : (V → ℝ) → (V → ℝ)`. -/
theorem contDiff_vertWeightA (T : TriangulatedSurface V) : ContDiff ℝ (⊤ : ℕ∞) (vertWeightA T) :=
  contDiff_pi.mpr (contDiff_vertWeightA_apply T)

/-- Diagonal vertex-weight matrix $\Lambda_A = \mathrm{diag}(A_i)$. -/
noncomputable def matrixLambdaA (T : TriangulatedSurface V) (K : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (vertWeightA T K)

lemma matrixLambdaA_def (T : TriangulatedSurface V) (K : V → ℝ) :
    matrixLambdaA T K = Matrix.diagonal (vertWeightA T K) := rfl
/-- Graph-Laplacian matrix $\Lambda_B$ built from the negative edge weights $B_{ij}$. -/
noncomputable def matrixLambdaB (T : TriangulatedSurface V) (K : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ if j = i then -∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k
    else if T.graph.Adj i j then edgeWeightB T K i j else 0
lemma matrixLambdaB_def (T : TriangulatedSurface V) (K : V → ℝ) :
    matrixLambdaB T K = fun i j ↦ if j = i then -∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k
      else if T.graph.Adj i j then edgeWeightB T K i j else 0 := rfl
lemma matrixLambdaB_apply (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) :
    matrixLambdaB T K i j = if j = i then -∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k
      else if T.graph.Adj i j then edgeWeightB T K i j else 0 := rfl
private lemma matrixLambdaB_of_ne (T : TriangulatedSurface V) (K : V → ℝ) {i j : V} (hji : j ≠ i) :
    matrixLambdaB T K i j = edgeWeightB T K i j := by
  rw [matrixLambdaB_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
  split_ifs with hadj
  · rfl
  · exact (edgeWeightB_of_notMem_edges T K ((T.graph_adj_iff i j).not.mp hadj)).symm

/-- Symmetry of `matrixLambdaA T K`. -/
theorem isSymm_matrixLambdaA (T : TriangulatedSurface V) (K : V → ℝ) :
    (matrixLambdaA T K).IsSymm := Matrix.isSymm_diagonal _
/-- Positive definiteness of `-matrixLambdaA T K`. -/
theorem posDef_neg_matrixLambdaA (T : TriangulatedSurface V) (K : V → ℝ) :
    (-matrixLambdaA T K).PosDef := by
  have hneg : -matrixLambdaA T K = Matrix.diagonal (fun i ↦ -vertWeightA T K i) := by
    ext i j; by_cases h : i = j <;> simp [matrixLambdaA_def, h]
  rw [hneg]; exact Matrix.PosDef.diagonal fun i ↦ neg_pos.mpr (vertWeightA_neg T K i)
/-- Symmetry of `matrixLambdaB T K`. -/
theorem isSymm_matrixLambdaB (T : TriangulatedSurface V) (K : V → ℝ) :
    (matrixLambdaB T K).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [matrixLambdaB_of_ne T K hij, matrixLambdaB_of_ne T K (Ne.symm hij), edgeWeightB_symm]

private lemma sum_erase_eq_sum_neighborFinset (T : TriangulatedSurface V) (i : V) (g : V → ℝ)
    (hzero : ∀ j : V, j ≠ i → ¬ T.graph.Adj i j → g j = 0) :
    (∑ j ∈ Finset.univ.erase i, g j) = ∑ j ∈ T.graph.neighborFinset i, g j := by
  have hsub : T.graph.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦ Finset.mem_erase.mpr
    ⟨(T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj)).symm,
      Finset.mem_univ j⟩
  refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
  exact hzero j (Finset.ne_of_mem_erase hj)
    (fun ha ↦ hnot ((SimpleGraph.mem_neighborFinset T.graph i j).mpr ha))

/-- Quadratic-form identity $x^T \Lambda_B x = -\frac{1}{2} \sum_{i \in V} \sum_{j \sim i}
B_{ij} (x_i - x_j)^2$. -/
theorem quadForm_matrixLambdaB (T : TriangulatedSurface V) (K : V → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (matrixLambdaB T K *ᵥ x) = -(1 / 2) *
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i - x j) ^ 2 := by
  have hrow : ∀ i : V, x i * (matrixLambdaB T K *ᵥ x) i =
      ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i * x j - x i ^ 2) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      matrixLambdaB_apply, ite_eq_left rfl, mul_add]
    have herase : (∑ j ∈ Finset.univ.erase i, matrixLambdaB T K i j * x j) =
        ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * x j := by
      rw [sum_erase_eq_sum_neighborFinset T i]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [matrixLambdaB_of_ne T K
          (T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj)).symm]
      · intro j hji hna
        rw [matrixLambdaB_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
          ite_eq_right_iff.mpr (fun ha ↦ False.elim (hna ha)), zero_mul]
    have hdiag : x i * ((-∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k) * x i) =
        ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * x i ^ 2) := by
      calc x i * ((-∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k) * x i)
          = (∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j) * (-x i ^ 2) := by ring
        _ = ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * x i ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [herase, Finset.mul_sum, hdiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : x ⬝ᵥ (matrixLambdaB T K *ᵥ x) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i * x j - x i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ hrow i
  have hswap :
      (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i * x j - x i ^ 2)) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x j * x i - x j ^ 2) := by
    have to_univ : ∀ f : V → V → ℝ, (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, f i j) =
        ∑ i : V, ∑ j : V, if T.graph.Adj i j then f i j else 0 := fun f ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
    rw [to_univ, to_univ]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [TriangulatedSurface.graph_adj_iff, Sym2.eq_swap (a := j) (b := i),
      edgeWeightB_symm T K j i]
  have h2 : 2 * (x ⬝ᵥ (matrixLambdaB T K *ᵥ x)) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * (x i - x j) ^ 2) := by
    calc 2 * (x ⬝ᵥ (matrixLambdaB T K *ᵥ x))
        = (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i * x j - x i ^ 2)) +
          (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x j * x i - x j ^ 2)) :=
          by linarith [h1, hswap]
      _ = ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * (x i - x j) ^ 2) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hneg : (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * (x i - x j) ^ 2)) =
      -(∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i - x j) ^ 2) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Positive semidefiniteness of `matrixLambdaB T K`. -/
theorem posSemidef_matrixLambdaB (T : TriangulatedSurface V) (K : V → ℝ) :
    (matrixLambdaB T K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_matrixLambdaB T K)) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (matrixLambdaB T K *ᵥ x); rw [quadForm_matrixLambdaB]
  have hsum_le :
      (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (x i - x j) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg (edgeWeightB_neg_of_mem_edges T K
        ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj))).le
        (sq_nonneg _)
  linarith

/-- Jacobian matrix $\Lambda_{ij}(K) = \frac{\partial L_i}{\partial K_j}(K)$ on `T`. -/
noncomputable def curvatureJacobian (T : TriangulatedSurface V) (K : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' i) K (Pi.single j 1)
lemma curvatureJacobian_def (T : TriangulatedSurface V) (K : V → ℝ) :
    curvatureJacobian T K =
      fun i j ↦ fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' i) K (Pi.single j 1) := rfl
lemma curvatureJacobian_apply (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) :
    curvatureJacobian T K i j =
      fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' i) K (Pi.single j 1) := rfl
private lemma clm_pi_eq_sum_proj (L : (V → ℝ) →L[ℝ] ℝ) :
    L = ∑ j : V, L (Pi.single j 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j := by
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hv : v = ∑ j : V, v j • Pi.single j (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Fréchet derivative of `K' ↦ totalGeodesicCurvature T K' i` via `curvatureJacobian T K`. -/
theorem hasFDerivAt_totalGeodesicCurvature (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    HasFDerivAt (fun K' ↦ totalGeodesicCurvature T K' i)
      (∑ j : V, curvatureJacobian T K i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) K := by
  have hd := ((contDiff_totalGeodesicCurvature_apply T i).differentiable
    (by simp)).differentiableAt.hasFDerivAt (x := K)
  rwa [clm_pi_eq_sum_proj (fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' i) K)] at hd
/-- Smoothness ($C^\infty$) of each entry `K ↦ curvatureJacobian T K i j`. -/
theorem contDiff_curvatureJacobian_apply (T : TriangulatedSurface V) (i j : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ curvatureJacobian T K i j) := by
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    ((contDiff_totalGeodesicCurvature_apply T i).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
/-- Smoothness ($C^\infty$) of `fun K i j ↦ curvatureJacobian T K i j` under the `Pi` norm. -/
theorem contDiff_curvatureJacobian_entries (T : TriangulatedSurface V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K i j ↦ curvatureJacobian T K i j) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_curvatureJacobian_apply T i j
open scoped Matrix.Norms.L2Operator in
/-- Smoothness ($C^\infty$) of `curvatureJacobian T : (V → ℝ) → Matrix V V ℝ`. -/
theorem contDiff_curvatureJacobian (T : TriangulatedSurface V) :
    ContDiff ℝ (⊤ : ℕ∞) (curvatureJacobian T) := by
  let toMatCLM : (V → V → ℝ) →L[ℝ] Matrix V V ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMatCLM.contDiff.comp (contDiff_curvatureJacobian_entries T)

private lemma curvatureJacobian_apply_eq_sum (T : TriangulatedSurface V) (K : V → ℝ) (i j : V) :
    curvatureJacobian T K i j = ∑ f ∈ T.faces.attach, if hi : i ∈ f.1 then
      fderiv ℝ (fun K' ↦ faceGeodCurv K' f.1 (T.face_card f.1 f.2) i hi) K (Pi.single j 1)
    else 0 := by
  let fn : {f // f ∈ T.faces} → (V → ℝ) → ℝ := fun f K' ↦
    if hi : i ∈ f.1 then faceGeodCurv K' f.1 (T.face_card f.1 f.2) i hi else 0
  have hfn_diff : ∀ f ∈ T.faces.attach, DifferentiableAt ℝ (fn f) K := fun f _ ↦ by
    dsimp only [fn]
    by_cases hi : i ∈ f.1
    · simp only [dite_eq_left hi]
      exact ((contDiff_faceGeodCurv (T.face_card f.1 f.2) i hi).differentiable
        (by simp)).differentiableAt
    · simp only [dite_eq_right hi]; exact differentiableAt_const 0
  have hsum := HasFDerivAt.sum (u := T.faces.attach) (A := fn)
    (A' := fun f ↦ fderiv ℝ (fn f) K) fun f hf ↦ (hfn_diff f hf).hasFDerivAt
  have hsum_fn : (∑ f ∈ T.faces.attach, fn f) = fun K' ↦ totalGeodesicCurvature T K' i := by
    ext K'; simp [fn, totalGeodesicCurvature_apply]
  rw [hsum_fn] at hsum; rw [curvatureJacobian_apply, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hi : i ∈ f.1
  · have hfn_eq : fn f = fun K' ↦ faceGeodCurv K' f.1 (T.face_card f.1 f.2) i hi :=
      funext fun _ ↦ dite_eq_left hi
    rw [hfn_eq, dite_eq_left hi]
  · have hfn_eq : fn f = fun _ ↦ 0 := funext fun _ ↦ dite_eq_right hi
    rw [hfn_eq, dite_eq_right hi, (hasFDerivAt_const (0 : ℝ) K).fderiv, zero_apply]
private lemma curvatureJacobian_offDiag (T : TriangulatedSurface V) (K : V → ℝ) {i j : V}
    (hij : i ≠ j) : curvatureJacobian T K i j = edgeWeightB T K i j := by
  rw [curvatureJacobian_apply_eq_sum]
  by_cases he : s(i, j) ∈ T.edges
  · rw [edgeWeightB_def, ite_eq_left he]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hi hj
    · rfl
    · exact fderiv_faceGeodCurv_single_of_notMem T K f.2 i hi hj
    · rfl
  · rw [edgeWeightB_of_notMem_edges T K he]; refine Finset.sum_eq_zero fun f _ ↦ ?_
    split_ifs with hi
    · exact fderiv_faceGeodCurv_single_of_notMem T K f.2 i hi
        (fun hj ↦ he (T.edge_mem_of_face f.1 f.2 i hi j hj hij))
    · rfl

/-- Symmetry $\Lambda^T = \Lambda$ of `curvatureJacobian`. -/
theorem isSymm_curvatureJacobian (T : TriangulatedSurface V) (K : V → ℝ) :
    (curvatureJacobian T K).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [curvatureJacobian_offDiag T K (Ne.symm hij), curvatureJacobian_offDiag T K hij,
      edgeWeightB_symm]

/-- Matrix splitting $\Lambda = -\Lambda_A + \Lambda_B$ of `curvatureJacobian`. -/
theorem curvatureJacobian_eq_neg_lambdaA_add_lambdaB (T : TriangulatedSurface V) (K : V → ℝ) :
    curvatureJacobian T K = -matrixLambdaA T K + matrixLambdaB T K := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum_col : ∑ k : V, curvatureJacobian T K k i = -vertWeightA T K i := by
      have hfd_sum : HasFDerivAt (fun K' ↦ ∑ k : V, totalGeodesicCurvature T K' k)
          (∑ k : V, fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' k) K) K := by
        have hs := HasFDerivAt.sum (u := (Finset.univ : Finset V))
          (A := fun k K' ↦ totalGeodesicCurvature T K' k)
          (A' := fun k ↦ fderiv ℝ (fun K' ↦ totalGeodesicCurvature T K' k) K) fun k _ ↦
            ((contDiff_totalGeodesicCurvature_apply T k).differentiable
              (by simp)).differentiableAt.hasFDerivAt
        convert hs using 1; ext K'; simp
      have hfd_rhs : HasFDerivAt (fun K' ↦ (T.faces.card : ℝ) * Real.pi - totalArea T K')
          (-fderiv ℝ (totalArea T) K) K := by
        have hsub := (hasFDerivAt_const ((T.faces.card : ℝ) * Real.pi) K).sub
          (((contDiff_totalArea T).differentiable (by simp)).differentiableAt.hasFDerivAt)
        exact (hsub.congr_fderiv (zero_sub _)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hfn_eq : (fun K' ↦ ∑ k : V, totalGeodesicCurvature T K' k) =
          fun K' ↦ (T.faces.card : ℝ) * Real.pi - totalArea T K' :=
        funext (sum_totalGeodesicCurvature_eq T)
      rw [hfn_eq] at hfd_sum
      simpa [curvatureJacobian_apply, vertWeightA_def] using
        congrArg (fun L : (V → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (hfd_sum.unique hfd_rhs)
    have hsum_row : ∑ k : V, curvatureJacobian T K i k = -vertWeightA T K i := by
      rw [← hsum_col]
      exact Finset.sum_congr rfl fun k _ ↦ congrFun (congrFun (isSymm_curvatureJacobian T K) k) i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum_row
    have herase : (∑ k ∈ Finset.univ.erase i, curvatureJacobian T K i k) =
        ∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k := by
      rw [sum_erase_eq_sum_neighborFinset T i]
      · refine Finset.sum_congr rfl fun k hk ↦ curvatureJacobian_offDiag T K
          (T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset T.graph i k).mp hk))
      · intro k hki hna
        rw [curvatureJacobian_offDiag T K hki.symm,
          edgeWeightB_of_notMem_edges T K ((T.graph_adj_iff i k).not.mp hna)]
    rw [herase] at hsum_row
    simp only [Matrix.add_apply, Matrix.neg_apply, matrixLambdaA_def, Matrix.diagonal_apply_eq,
      matrixLambdaB_apply, ↓reduceIte]
    linarith
  · simp only [Matrix.add_apply, Matrix.neg_apply, matrixLambdaA_def,
      Matrix.diagonal_apply_ne _ hij, neg_zero, zero_add]
    rw [curvatureJacobian_offDiag T K hij, matrixLambdaB_of_ne T K (Ne.symm hij)]

/-- Strict positive definiteness of `curvatureJacobian T K` on `V → ℝ`. -/
theorem posDef_curvatureJacobian (T : TriangulatedSurface V) (K : V → ℝ) :
    (curvatureJacobian T K).PosDef := by
  rw [curvatureJacobian_eq_neg_lambdaA_add_lambdaB]
  exact (posDef_neg_matrixLambdaA T K).add_posSemidef (posSemidef_matrixLambdaB T K)
end SurfaceQuantities

section TetrahedronCounterexample
/-- On `tetrahedronSurface`, the horocycle metric $k \equiv 1$ ($K \equiv 0$) has $L_v = 3$ at
every vertex. -/
theorem totalGeodesicCurvature_tetrahedron_zero :
    totalGeodesicCurvature tetrahedronSurface 0 = fun _ ↦ 3 := by
  have hcard : ∀ v : Fin 4, (tetrahedronSurface.faces.filter (fun f ↦ v ∈ f)).card = 3 := by decide
  ext v; rw [totalGeodesicCurvature_apply]
  have hcorner : ∀ f (hf : f ∈ tetrahedronSurface.faces) (hv : v ∈ f),
      faceGeodCurv 0 f (tetrahedronSurface.face_card f hf) v hv = 1 := by
    intro f hf hv; let hf3 := tetrahedronSurface.face_card f hf; let g := faceVerts f hf3
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ((image_faceVerts f hf3).symm ▸ hv)
    rw [faceGeodCurv_eq_triGeodCurv 0 hf3 g (image_faceVerts f hf3) a hv]
    simp [triGeodCurv_def, triVert_apply]
  have hsum : (∑ f ∈ tetrahedronSurface.faces.attach, if hv : v ∈ f.1 then
        faceGeodCurv 0 f.1 (tetrahedronSurface.face_card f.1 f.2) v hv else 0) =
      ((tetrahedronSurface.faces.filter (fun f ↦ v ∈ f)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_attach tetrahedronSurface.faces (fun f ↦ ((if v ∈ f then 1 else 0 : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs with hv <;> simp [hcorner]
  rw [hsum, hcard v]; norm_num

/-- Explicit singleton proper-subset counterexample on `tetrahedronSurface`: $k \equiv 1$
($K \equiv 0$) is a valid generalized hyperbolic circle packing metric with $\sum_{i=1}^4 L_i =
12$, whereas $I = \{0\}$ meets $|F_{\{0\}}| = 3$ faces and $12 > 3\pi$. -/
theorem tetrahedron_literal_eq_one_counterexample_singleton :
    let T := tetrahedronSurface
    let I : Finset (Fin 4) := {0}
    let L := totalGeodesicCurvature T 0
    IsGenHypCirclePackingMetric (hypercycleVerts (fun _ : Fin 4 ↦ (1 : ℝ)))
      (horocycleVerts (fun _ : Fin 4 ↦ (1 : ℝ))) (fun _ : Fin 4 ↦ (1 : ℝ)) ∧
      I.Nonempty ∧ I ⊂ Finset.univ ∧ (∑ i : Fin 4, L i) = 12 ∧ (facesMeeting T I).card = 3 ∧
      ¬ ((∑ i : Fin 4, L i) < Real.pi * (facesMeeting T I).card) := by
  dsimp only
  have hsum : (∑ i : Fin 4, totalGeodesicCurvature tetrahedronSurface 0 i) = 12 := by
    rw [totalGeodesicCurvature_tetrahedron_zero]; norm_num
  have hcard : (facesMeeting tetrahedronSurface {0}).card = 3 := by decide
  refine ⟨isGenHypCirclePackingMetric_canonical (fun _ ↦ zero_lt_one),
    Finset.singleton_nonempty 0, by decide, hsum, hcard, ?_⟩
  rw [hsum, hcard, Nat.cast_ofNat]; linarith [Real.pi_lt_four]

/-- The valid horocycle packing $K \equiv 0$ on `tetrahedronSurface` does not belong to
`literalEqOnePolytope tetrahedronSurface`. -/
theorem tetrahedron_zero_not_mem_literalEqOnePolytope :
    totalGeodesicCurvature tetrahedronSurface 0 ∉ literalEqOnePolytope tetrahedronSurface := by
  intro hmem
  rcases tetrahedron_literal_eq_one_counterexample_singleton with ⟨_, _, hssub, _, _, hnotlt⟩
  exact hnotlt (hmem.2 {0} hssub)
end TetrahedronCounterexample

end Papers.arxiv_2309_08901
