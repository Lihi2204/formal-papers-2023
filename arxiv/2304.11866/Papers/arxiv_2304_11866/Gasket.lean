module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Ajay Prajapati, Abhilash
   Sahu, Tanmoy Som, "Some results on Continuous dependence of fractal functions on the
   Sierpi\'nski gasket", arXiv:2304.11866, https://arxiv.org/abs/2304.11866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Sierpiński Gasket Iterated Function System and Vertex Hierarchy

Constructs the Sierpiński gasket $\triangle \subseteq \mathbb{R}^2$ from an equilateral triple
$V_0 = \{x_1, x_2, x_3\}$ via the three contraction maps $u_i(t) = \frac{1}{2}(t + x_i)$
($i \in \mathrm{Fin}\,3$), proves hyperbolicity on `EuclideanSpace ℝ (Fin 2)` using
`PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson`, establishes the vertex sets $V_0$ and
$V_1$ inside $\triangle$, proves the exact pairwise cell-overlap identity
$u_i(\triangle) \cap u_j(\triangle) = \{u_i(x_j)\}$ for $i \ne j$, and provides the standard
equilateral triangle witness $\{(0, 0), (1, 0), (1/2, \sqrt{3}/2)\}$.

## Main declarations

- `Papers.arxiv_2304_11866.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2304_11866.IsEquilateralTriple`: pairwise equal-distance condition on
  $V_0 = \{x_1, x_2, x_3\}$.
- `Papers.arxiv_2304_11866.gasketMap`, `Papers.arxiv_2304_11866.gasketInvMap`: the contraction
  maps $u_i(t) = \frac{1}{2}(t + x_i)$ and their inverses $u_i^{-1}(t) = 2t - x_i$.
- `Papers.arxiv_2304_11866.gasketCompacts`, `Papers.arxiv_2304_11866.gasketSet`: the unique
  nonempty compact Sierpiński gasket $\triangle$ produced by the IFS $\{u_1, u_2, u_3\}$.
- `Papers.arxiv_2304_11866.vertexSet0`, `Papers.arxiv_2304_11866.vertexSet1`: the boundary
  vertices $V_0$ and level-1 vertices $V_1$.
- `Papers.arxiv_2304_11866.gasketMap_image_inter_eq`: exact pairwise overlap identity
  $u_i(\triangle) \cap u_j(\triangle) = \{u_i(x_j)\}$ for $i \ne j$.
- `Papers.arxiv_2304_11866.stdVertices`: standard unit-side equilateral triangle in
  $\mathbb{R}^2$.

## Source correspondence

- Section 2 (`Hokaa.tex`): construction of $V_0$, $u_i$,
  $\triangle = \bigcup_{i=1}^3 u_i(\triangle)$, and $V_1$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11866

open Set TopologicalSpace Metric Filter
open scoped NNReal RealInnerProductSpace Topology

/-- The Euclidean plane $\mathbb{R}^2$ carrying the standard Euclidean distance. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section GasketIFS

/-- A triple of planar points $v_0, v_1, v_2 \in \mathbb{R}^2$ has equal pairwise distances if all
pairs of distinct vertices are at the same Euclidean distance. -/
def IsEquilateralTriple (v : Fin 3 → Plane) : Prop :=
  ∀ i j k l : Fin 3, i ≠ j → k ≠ l → dist (v i) (v j) = dist (v k) (v l)

lemma isEquilateralTriple_def (v : Fin 3 → Plane) :
    IsEquilateralTriple v =
      (∀ i j k l : Fin 3, i ≠ j → k ≠ l → dist (v i) (v j) = dist (v k) (v l)) :=
  rfl

@[simp, grind =]
lemma isEquilateralTriple_iff {v : Fin 3 → Plane} :
    IsEquilateralTriple v ↔
      ∀ i j k l : Fin 3, i ≠ j → k ≠ l → dist (v i) (v j) = dist (v k) (v l) :=
  Iff.rfl

/-- Contraction map $u_i(t) = \frac{1}{2}(t + v_i)$ associated with vertex $v_i$. -/
noncomputable def gasketMap (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) : Plane :=
  (1 / 2 : ℝ) • (t + v i)

lemma gasketMap_def (v : Fin 3 → Plane) (i : Fin 3) :
    gasketMap v i = fun t ↦ (1 / 2 : ℝ) • (t + v i) := rfl

@[grind =]
lemma gasketMap_apply (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) :
    gasketMap v i t = (1 / 2 : ℝ) • (t + v i) := rfl

@[fun_prop]
lemma continuous_gasketMap (v : Fin 3 → Plane) (i : Fin 3) : Continuous (gasketMap v i) := by
  rw [gasketMap_def]; fun_prop

/-- Midpoint symmetry $u_i(v_j) = u_j(v_i)$. -/
lemma gasketMap_vertex_comm (v : Fin 3 → Plane) (i j : Fin 3) :
    gasketMap v i (v j) = gasketMap v j (v i) := by
  simp only [gasketMap_apply, add_comm]

/-- Fixed point identity $u_i(v_i) = v_i$. -/
@[simp]
lemma gasketMap_vertex_self (v : Fin 3 → Plane) (i : Fin 3) :
    gasketMap v i (v i) = v i := by
  simp only [gasketMap_apply, ← two_smul ℝ (v i), smul_smul]
  norm_num

/-- Inverse contraction map $u_i^{-1}(t) = 2t - v_i$. -/
def gasketInvMap (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) : Plane :=
  (2 : ℝ) • t - v i

lemma gasketInvMap_def (v : Fin 3 → Plane) (i : Fin 3) :
    gasketInvMap v i = fun t ↦ (2 : ℝ) • t - v i := rfl

@[grind =]
lemma gasketInvMap_apply (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) :
    gasketInvMap v i t = (2 : ℝ) • t - v i := rfl

@[fun_prop]
lemma continuous_gasketInvMap (v : Fin 3 → Plane) (i : Fin 3) :
    Continuous (gasketInvMap v i) := by
  rw [gasketInvMap_def]; fun_prop

@[simp]
lemma gasketInvMap_gasketMap (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) :
    gasketInvMap v i (gasketMap v i t) = t := by
  simp only [gasketInvMap_apply, gasketMap_apply, smul_add, smul_smul]
  norm_num

@[simp]
lemma gasketMap_gasketInvMap (v : Fin 3 → Plane) (i : Fin 3) (t : Plane) :
    gasketMap v i (gasketInvMap v i t) = t := by
  simp only [gasketMap_apply, gasketInvMap_apply, sub_add_cancel, smul_smul]
  norm_num

/-- Each `gasketMap v i` is a `1 / 2`-contraction on `Plane`. -/
lemma lipschitzWith_gasketMap (v : Fin 3 → Plane) (i : Fin 3) :
    LipschitzWith (1 / 2) (gasketMap v i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, gasketMap_apply, gasketMap_apply, ← smul_sub, add_sub_add_right_eq_sub,
    norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]
  norm_num

/-- Each `gasketMap v i` is strictly contracting with factor `1 / 2`. -/
lemma contractingWith_gasketMap (v : Fin 3 → Plane) (i : Fin 3) :
    ContractingWith (1 / 2) (gasketMap v i) :=
  ⟨by norm_num, lipschitzWith_gasketMap v i⟩

/-- The Sierpiński gasket IFS `{u_1, u_2, u_3}` is hyperbolic on `Plane` with factor `1 / 2`. -/
theorem isHyperbolicIFSWith_gasketMap (v : Fin 3 → Plane) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (gasketMap v) :=
  ⟨by norm_num, lipschitzWith_gasketMap v⟩

/-- The Sierpiński gasket IFS `{u_1, u_2, u_3}` is hyperbolic on `Plane`. -/
theorem isHyperbolicIFS_gasketMap (v : Fin 3 → Plane) :
    Dynamics.IsHyperbolicIFS (gasketMap v) :=
  (isHyperbolicIFSWith_gasketMap v).isHyperbolicIFS

/-- The unique nonempty compact Sierpiński gasket $\triangle \in \mathcal{K}(\mathbb{R}^2)$
generated by `gasketMap v`. -/
noncomputable def gasketCompacts (v : Fin 3 → Plane) : NonemptyCompacts Plane :=
  (isHyperbolicIFSWith_gasketMap v).attractor

lemma gasketCompacts_def (v : Fin 3 → Plane) :
    gasketCompacts v = (isHyperbolicIFSWith_gasketMap v).attractor := rfl

/-- The Sierpiński gasket $\triangle \subseteq \mathbb{R}^2$ as a subset of the plane. -/
noncomputable def gasketSet (v : Fin 3 → Plane) : Set Plane :=
  (gasketCompacts v : Set Plane)

lemma gasketSet_def (v : Fin 3 → Plane) :
    gasketSet v = (gasketCompacts v : Set Plane) := rfl

@[simp, norm_cast, grind =]
lemma coe_gasketCompacts (v : Fin 3 → Plane) :
    (gasketCompacts v : Set Plane) = gasketSet v := rfl

lemma nonempty_gasketSet (v : Fin 3 → Plane) : (gasketSet v).Nonempty :=
  (gasketCompacts v).nonempty

lemma isCompact_gasketSet (v : Fin 3 → Plane) : IsCompact (gasketSet v) :=
  (gasketCompacts v).isCompact

lemma isClosed_gasketSet (v : Fin 3 → Plane) : IsClosed (gasketSet v) :=
  (isCompact_gasketSet v).isClosed

/-- Self-similarity equation $\triangle = \bigcup_{i=1}^3 u_i(\triangle)$. -/
theorem iUnion_gasketMap_gasketSet (v : Fin 3 → Plane) :
    (⋃ i : Fin 3, gasketMap v i '' gasketSet v) = gasketSet v := by
  simpa only [gasketSet_def, gasketCompacts_def, Dynamics.IsHyperbolicIFSWith.attractor_eq] using
    Dynamics.iUnion_image_attractor (isHyperbolicIFS_gasketMap v)

lemma gasketMap_mem_gasketSet (v : Fin 3 → Plane) (i : Fin 3) {t : Plane} (ht : t ∈ gasketSet v) :
    gasketMap v i t ∈ gasketSet v := by
  rw [← iUnion_gasketMap_gasketSet v]
  exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩

lemma gasketInvMap_mem_gasketSet {v : Fin 3 → Plane} {i : Fin 3} {t : Plane}
    (ht : t ∈ gasketMap v i '' gasketSet v) : gasketInvMap v i t ∈ gasketSet v := by
  rcases ht with ⟨s, hs, rfl⟩
  simpa only [gasketInvMap_gasketMap] using hs

end GasketIFS

section VerticesAndOverlap

/-- The boundary vertex set $V_0 = \{v_0, v_1, v_2\}$. -/
def vertexSet0 (v : Fin 3 → Plane) : Set Plane := Set.range v

lemma vertexSet0_def (v : Fin 3 → Plane) : vertexSet0 v = Set.range v := rfl

@[simp, grind =]
lemma mem_vertexSet0_iff {v : Fin 3 → Plane} {p : Plane} :
    p ∈ vertexSet0 v ↔ ∃ i : Fin 3, v i = p := Iff.rfl

lemma vertex_mem_vertexSet0 (v : Fin 3 → Plane) (i : Fin 3) : v i ∈ vertexSet0 v :=
  ⟨i, rfl⟩

/-- Every vertex $v_i \in V_0$ belongs to the Sierpiński gasket $\triangle$. -/
theorem vertex_mem_gasketSet (v : Fin 3 → Plane) (i : Fin 3) : v i ∈ gasketSet v := by
  obtain ⟨t₀, ht₀⟩ := nonempty_gasketSet v
  have hiter : ∀ n : ℕ, (gasketMap v i)^[n] t₀ ∈ gasketSet v := by
    intro n
    induction n with
    | zero => exact ht₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact gasketMap_mem_gasketSet v i ih
  have hfix : Function.IsFixedPt (gasketMap v i) (v i) := gasketMap_vertex_self v i
  have htend : Tendsto (fun n : ℕ ↦ (gasketMap v i)^[n] t₀) atTop (𝓝 (v i)) := by
    rw [(contractingWith_gasketMap v i).fixedPoint_unique hfix]
    exact (contractingWith_gasketMap v i).tendsto_iterate_fixedPoint t₀
  exact (isClosed_gasketSet v).mem_of_tendsto htend (Eventually.of_forall hiter)

theorem vertexSet0_subset_gasketSet (v : Fin 3 → Plane) : vertexSet0 v ⊆ gasketSet v := by
  rintro _ ⟨i, rfl⟩
  exact vertex_mem_gasketSet v i

/-- The level-1 vertex set $V_1 = \{x_1, x_2, x_3, u_1(x_2), u_2(x_3), u_3(x_1)\}$. -/
noncomputable def vertexSet1 (v : Fin 3 → Plane) : Set Plane :=
  {v 0, v 1, v 2, gasketMap v 0 (v 1), gasketMap v 1 (v 2), gasketMap v 2 (v 0)}

lemma vertexSet1_def (v : Fin 3 → Plane) :
    vertexSet1 v =
      {v 0, v 1, v 2, gasketMap v 0 (v 1), gasketMap v 1 (v 2), gasketMap v 2 (v 0)} := rfl

lemma vertexSet0_subset_vertexSet1 (v : Fin 3 → Plane) : vertexSet0 v ⊆ vertexSet1 v := by
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [vertexSet1]

/-- $V_1 = \bigcup_{i=1}^3 u_i(V_0)$. -/
theorem vertexSet1_eq_iUnion_gasketMap (v : Fin 3 → Plane) :
    vertexSet1 v = ⋃ i : Fin 3, gasketMap v i '' vertexSet0 v := by
  ext p
  simp only [vertexSet1_def, mem_insert_iff, mem_singleton_iff, mem_iUnion, mem_image,
    mem_vertexSet0_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, v 0, ⟨0, rfl⟩, gasketMap_vertex_self v 0⟩
    · exact ⟨1, v 1, ⟨1, rfl⟩, gasketMap_vertex_self v 1⟩
    · exact ⟨2, v 2, ⟨2, rfl⟩, gasketMap_vertex_self v 2⟩
    · exact ⟨0, v 1, ⟨1, rfl⟩, rfl⟩
    · exact ⟨1, v 2, ⟨2, rfl⟩, rfl⟩
    · exact ⟨2, v 0, ⟨0, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp
    · exact Or.inl (gasketMap_vertex_self v 0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gasketMap_vertex_comm v 0 2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (gasketMap_vertex_comm v 1 0))))
    · exact Or.inr (Or.inl (gasketMap_vertex_self v 1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (gasketMap_vertex_comm v 2 1)))))
    · exact Or.inr (Or.inr (Or.inl (gasketMap_vertex_self v 2)))

theorem vertexSet1_subset_gasketSet (v : Fin 3 → Plane) : vertexSet1 v ⊆ gasketSet v := by
  rw [vertexSet1_eq_iUnion_gasketMap]
  refine iUnion_subset fun i ↦ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact gasketMap_mem_gasketSet v i (vertexSet0_subset_gasketSet v hp)

private def triangleSet (v : Fin 3 → Plane) : Set Plane :=
  {t : Plane | ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ t = ∑ i, c i • v i}

private lemma gasketSet_subset_triangleSet (v : Fin 3 → Plane) : gasketSet v ⊆ triangleSet v := by
  let S : Set (Fin 3 → ℝ) := {c : Fin 3 → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {c : Fin 3 → ℝ | ∀ i, 0 ≤ c i} := by
      rw [show {c : Fin 3 → ℝ | ∀ i, 0 ≤ c i} = ⋂ i : Fin 3, (fun c : Fin 3 → ℝ ↦ c i) ⁻¹' Ici 0
        by ext c; simp]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {c : Fin 3 → ℝ | ∑ i, c i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun c hc ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hc.1 i)]
    calc c i ≤ ∑ j : Fin 3, c j :=
          Finset.single_le_sum (fun j _ ↦ hc.1 j) (Finset.mem_univ i)
      _ = 1 := hc.2
  have hS_comp : IsCompact S := isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have htri_comp : IsCompact (triangleSet v) := by
    have heq : triangleSet v = (fun c : Fin 3 → ℝ ↦ ∑ i, c i • v i) '' S := by
      ext t
      simp only [triangleSet, S, mem_ofPred_eq, mem_image, and_assoc]
      exact exists_congr fun c ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.symm⟩⟩
    rw [heq]
    exact hS_comp.image (by fun_prop)
  have htri_ne : (triangleSet v).Nonempty := by
    refine ⟨v 0, fun i ↦ if i = 0 then 1 else 0, fun i ↦ ?_, ?_, ?_⟩
    · dsimp; split_ifs <;> norm_num
    · simp
    · simp
  have hmaps : ∀ i : Fin 3, MapsTo (gasketMap v i) (triangleSet v) (triangleSet v) := by
    intro i t ⟨c, hc0, hcsum, hteq⟩
    refine ⟨fun j ↦ (1 / 2 : ℝ) * c j + (if j = i then 1 / 2 else 0), fun j ↦ ?_, ?_, ?_⟩
    · have := hc0 j; dsimp; split_ifs <;> positivity
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcsum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      norm_num
    · rw [hteq]
      simp only [gasketMap_apply, add_smul, smul_add, Finset.sum_add_distrib, ← mul_smul,
        Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simpa only [gasketSet_def, gasketCompacts_def, Dynamics.IsHyperbolicIFSWith.attractor_eq] using
    Dynamics.attractor_subset_of_mapsTo (isHyperbolicIFS_gasketMap v)
      htri_comp.isClosed htri_ne hmaps

private lemma inner_eq_half_sq_of_equilateral {d : ℝ} {e₁ e₂ : Plane}
    (h1 : ‖e₁‖ = d) (h2 : ‖e₂‖ = d) (h12 : ‖e₁ - e₂‖ = d) :
    ⟪e₁, e₂⟫ = d ^ 2 / 2 := by
  have hnorm : ‖e₁ - e₂‖ ^ 2 = ‖e₁‖ ^ 2 - 2 * ⟪e₁, e₂⟫ + ‖e₂‖ ^ 2 := norm_sub_sq_real e₁ e₂
  rw [h1, h2, h12] at hnorm
  linarith

private lemma inner_proj_equilateral {d : ℝ} {e₁ e₂ : Plane}
    (h1 : ‖e₁‖ = d) (h2 : ‖e₂‖ = d) (hinn : ⟪e₁, e₂⟫ = d ^ 2 / 2) (a b : ℝ) :
    ⟪a • e₁ + b • e₂, (2 : ℝ) • e₂ - e₁⟫ = b * (3 / 2 * d ^ 2) := by
  simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real, h1, h2]
  have hcomm : ⟪e₂, e₁⟫ = d ^ 2 / 2 := (real_inner_comm e₁ e₂).trans hinn
  rw [hinn, hcomm]
  ring

private lemma third_fin_three {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact ⟨2, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact ⟨0, by decide, by decide, fun r ↦ by fin_cases r <;> simp⟩
  · exact absurd rfl hij

/-- Exact pairwise cell intersection identity: for an equilateral triple $V_0 = \{v_0, v_1, v_2\}$
and distinct indices $i \ne j$, $u_i(\triangle) \cap u_j(\triangle) = \{u_i(v_j)\}$. -/
theorem gasketMap_image_inter_eq {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    {i j : Fin 3} (hij : i ≠ j) :
    gasketMap v i '' gasketSet v ∩ gasketMap v j '' gasketSet v = {gasketMap v i (v j)} := by
  refine Subset.antisymm ?_ ?_
  · rintro t ⟨⟨s₁, hs₁, hts₁⟩, ⟨s₂, hs₂, hts₂⟩⟩
    rw [mem_singleton_iff]
    by_cases hd0 : dist (v i) (v j) = 0
    · have hconst : ∀ r : Fin 3, v r = v j := fun r ↦ by
        rcases eq_or_ne r j with rfl | hrj
        · rfl
        · exact dist_eq_zero.mp ((hv r j i j hrj hij).trans hd0)
      have htri_sub : ∀ x ∈ triangleSet v, x = v j := by
        rintro x ⟨c, _, hcsum, rfl⟩
        simp only [hconst, ← Finset.sum_smul, hcsum, one_smul]
      have hs1_eq : s₁ = v j := htri_sub s₁ (gasketSet_subset_triangleSet v hs₁)
      rw [← hts₁, hs1_eq]
    · set d := dist (v i) (v j)
      have hd_pos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      obtain ⟨k, hki, hkj, hfin⟩ := third_fin_three hij
      have hs₁_tri := gasketSet_subset_triangleSet v hs₁
      have hs₂_tri := gasketSet_subset_triangleSet v hs₂
      rcases hs₁_tri with ⟨a, ha0, hasum, rfl⟩
      rcases hs₂_tri with ⟨b, hb0, hbsum, rfl⟩
      let c₁ : Fin 3 → ℝ := fun r ↦ (1 / 2 : ℝ) * a r + (if r = i then 1 / 2 else 0)
      let c₂ : Fin 3 → ℝ := fun r ↦ (1 / 2 : ℝ) * b r + (if r = j then 1 / 2 else 0)
      have hc₁_eq : t = ∑ r, c₁ r • v r := by
        rw [← hts₁, gasketMap_apply, smul_add, Finset.smul_sum]
        simp only [c₁, add_smul, Finset.sum_add_distrib, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc₂_eq : t = ∑ r, c₂ r • v r := by
        rw [← hts₂, gasketMap_apply, smul_add, Finset.smul_sum]
        simp only [c₂, add_smul, Finset.sum_add_distrib, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc₁_sum : ∑ r, c₁ r = 1 := by
        simp only [c₁, Finset.sum_add_distrib, ← Finset.mul_sum, hasum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        norm_num
      have hc₂_sum : ∑ r, c₂ r = 1 := by
        simp only [c₂, Finset.sum_add_distrib, ← Finset.mul_sum, hbsum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        norm_num
      have huniv : Finset.univ = ({i, j, k} : Finset (Fin 3)) := by
        ext r; simp [hfin r]
      have hsum_real : ∀ f : Fin 3 → ℝ, ∑ r, f r = f i + f j + f k := fun f ↦ by
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
        · exact Finset.mem_singleton.not.mpr hkj.symm
        · simp [hij, hki.symm]
      have hsum_plane : ∀ f : Fin 3 → Plane, ∑ r, f r = f i + f j + f k := fun f ↦ by
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
        · exact Finset.mem_singleton.not.mpr hkj.symm
        · simp [hij, hki.symm]
      have hdecomp : ∀ c : Fin 3 → ℝ, ∑ r, c r = 1 →
          (∑ r, c r • v r) - v k = c i • (v i - v k) + c j • (v j - v k) := by
        intro c hcsum
        have hsub : (∑ r, c r • v r) - v k = ∑ r, c r • (v r - v k) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum, one_smul]
        rw [hsub, hsum_plane (fun r ↦ c r • (v r - v k))]
        simp only [sub_self, smul_zero, add_zero]
      let e₁ := v i - v k
      let e₂ := v j - v k
      have he₁ : ‖e₁‖ = d := by
        rw [← dist_eq_norm]; exact hv i k i j hki.symm hij
      have he₂ : ‖e₂‖ = d := by
        rw [← dist_eq_norm]; exact hv j k i j hkj.symm hij
      have he₁₂ : ‖e₁ - e₂‖ = d := by
        have : e₁ - e₂ = v i - v j := by simp only [e₁, e₂]; abel
        rw [this, ← dist_eq_norm]
      have hinn : ⟪e₁, e₂⟫ = d ^ 2 / 2 := inner_eq_half_sq_of_equilateral he₁ he₂ he₁₂
      have hc_eq_j : c₁ j = c₂ j := by
        have hlhs : ⟪t - v k, (2 : ℝ) • e₂ - e₁⟫ = c₁ j * (3 / 2 * d ^ 2) := by
          rw [hc₁_eq, hdecomp c₁ hc₁_sum]
          exact inner_proj_equilateral he₁ he₂ hinn (c₁ i) (c₁ j)
        have hrhs : ⟪t - v k, (2 : ℝ) • e₂ - e₁⟫ = c₂ j * (3 / 2 * d ^ 2) := by
          rw [hc₂_eq, hdecomp c₂ hc₂_sum]
          exact inner_proj_equilateral he₁ he₂ hinn (c₂ i) (c₂ j)
        exact mul_right_cancel₀ (by positivity) (hlhs.symm.trans hrhs)
      have hc₁_i : 1 / 2 ≤ c₁ i := by simp [c₁]; linarith [ha0 i]
      have hc₁_j : 1 / 2 ≤ c₁ j := by rw [hc_eq_j]; simp [c₂]; linarith [hb0 j]
      have hc₁_k : 0 ≤ c₁ k := by
        simp only [c₁, hki, ↓reduceIte, add_zero]
        exact mul_nonneg (by norm_num) (ha0 k)
      have hc₁_three : c₁ i + c₁ j + c₁ k = 1 := by rw [← hsum_real c₁, hc₁_sum]
      have hi_eq : c₁ i = 1 / 2 := by linarith
      have hj_eq : c₁ j = 1 / 2 := by linarith
      have hk_eq : c₁ k = 0 := by linarith
      have hsum_t : t = c₁ i • v i + c₁ j • v j + c₁ k • v k := by
        rw [hc₁_eq, hsum_plane (fun r ↦ c₁ r • v r)]
      rw [hsum_t, hi_eq, hj_eq, hk_eq, zero_smul, add_zero, gasketMap_apply, smul_add, add_comm]
  · rw [singleton_subset_iff]
    exact ⟨⟨v j, vertex_mem_gasketSet v j, rfl⟩,
      ⟨v i, vertex_mem_gasketSet v i, gasketMap_vertex_comm v j i⟩⟩

end VerticesAndOverlap

section StandardWitness

/-- Standard unit-side equilateral triangle vertices $(0, 0)$, $(1, 0)$, $(1/2, \sqrt{3}/2)$ in
$\mathbb{R}^2$. -/
noncomputable def stdVertices : Fin 3 → Plane
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

lemma stdVertices_zero : stdVertices 0 = !₂[0, 0] := rfl
lemma stdVertices_one : stdVertices 1 = !₂[1, 0] := rfl
lemma stdVertices_two : stdVertices 2 = !₂[1 / 2, Real.sqrt 3 / 2] := rfl

private lemma dist_stdVertices_of_ne {i j : Fin 3} (hij : i ≠ j) :
    dist (stdVertices i) (stdVertices j) = 1 := by
  have hdist_sq : ∀ x y : Plane, dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq1 : dist (stdVertices i) (stdVertices j) ^ 2 = 1 := by
    fin_cases i <;> fin_cases j <;> dsimp
    · exact absurd rfl hij
    · rw [hdist_sq, stdVertices_zero, stdVertices_one]; simp
    · rw [hdist_sq, stdVertices_zero, stdVertices_two]; simp; linarith
    · rw [hdist_sq, stdVertices_one, stdVertices_zero]; simp
    · exact absurd rfl hij
    · rw [hdist_sq, stdVertices_one, stdVertices_two]; simp; linarith
    · rw [hdist_sq, stdVertices_two, stdVertices_zero]; simp; linarith
    · rw [hdist_sq, stdVertices_two, stdVertices_one]; simp; linarith
    · exact absurd rfl hij
  nlinarith [dist_nonneg (x := stdVertices i) (y := stdVertices j)]

/-- Positive witness: `stdVertices` is a non-degenerate equilateral triple of side length $1$. -/
theorem isEquilateralTriple_stdVertices : IsEquilateralTriple stdVertices :=
  fun i j k l hij hkl ↦ by rw [dist_stdVertices_of_ne hij, dist_stdVertices_of_ne hkl]

end StandardWitness

end Papers.arxiv_2304_11866
