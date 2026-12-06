module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Flexibility Implies At Least Two Angle-Preserving Classes

This file formalizes Propositions 1.2 and 1.3 of Grasegger and Legerský's *Flexibility and
rigidity of frameworks consisting of triangles and parallelograms* (`arXiv:2305.01570v2`):

* `ConstAngleRel` and `equivalence_constAngleRel`: the constant-angle equivalence relation
  on edges along a continuous flex `f : ContinuousFlex G ρ`.
* `triRel_le_constAngleRel` and `parRel_le_constAngleRel`: 3-cycles and opposite edges of
  4-cycles preserve their mutual angle along a flex when induced 4-cycles form non-degenerate
  parallelograms.
* `prop_flexImpliesTwoAPclasses` (Proposition 1.2): a continuously flexible framework on a
  finite connected graph whose induced 4-cycles form non-degenerate parallelograms has at least
  two angle-preserving classes (also proved for arbitrary, possibly infinite, connected graphs
  whenever all induced 4-cycles remain uniformly non-degenerate on a common initial interval
  $[0, \varepsilon')$).
* `InfConstAngleRel` and `equivalence_infConstAngleRel`: the infinitesimal constant-angle
  equivalence relation on edges for an infinitesimal flex `φ`.
* `prop_infFlexImpliesTwoAPclasses` (Proposition 1.3): an infinitesimally flexible framework on
  a connected graph (finite or infinite) whose induced 4-cycles form non-degenerate
  parallelograms and whose 3-cycles form non-degenerate triangles has at least two
  angle-preserving classes.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Auxiliary 2D Algebra and Continuity Lemmas -/

section PlanarAux

/-- Lagrange's identity in $\mathbb{R}^2$:
$\langle u, v \rangle^2 + \det(u, v)^2 = \|u\|^2 \|v\|^2$. -/
private theorem inner_sq_add_det2_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, det2_def, norm_sq_fin2, norm_sq_fin2]
  ring

/-- Expansion of a vector $w \in \mathbb{R}^2$ in the orthogonal frame $(v, R v)$ for $v \neq 0$:
$\|v\|^2 w = \langle v, w \rangle v + \det(v, w) R v$. -/
private theorem norm_sq_smul_eq_inner_add_det2 (v w : EuclideanSpace ℝ (Fin 2)) :
    (‖v‖ ^ 2) • w = ⟪v, w⟫_ℝ • v + det2 v w • EuclideanGeometry.planarRotationMotion v := by
  apply fin2_ext
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, norm_sq_fin2, inner_fin2, det2_def,
      EuclideanGeometry.planarRotationMotion_apply_zero]
    ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, norm_sq_fin2, inner_fin2, det2_def,
      EuclideanGeometry.planarRotationMotion_apply_one]
    ring

/-- Expansion of `⟪v, a • v + b • R v⟫`. -/
private theorem inner_linear_comb_rot (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, a • v + b • EuclideanGeometry.planarRotationMotion v⟫_ℝ = a * ‖v‖ ^ 2 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, inner_planarRotationMotion_right, det2_self, neg_zero, mul_zero,
    add_zero]

/-- A continuous real function on $[0, \varepsilon)$ with constant square is constant on
$[0, \varepsilon)$. -/
private theorem eq_const_of_sq_eq_const_on_Ico {ε : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ico 0 ε)) (hsq : ∀ t ∈ Set.Ico 0 ε, g t ^ 2 = g 0 ^ 2) :
    ∀ t ∈ Set.Ico 0 ε, g t = g 0 := by
  intro t ht
  by_cases hg0 : g 0 = 0
  · have h := hsq t ht
    rw [hg0, zero_pow two_ne_zero] at h
    exact (sq_eq_zero_iff.mp h).trans hg0.symm
  · by_contra hne
    have hneg : g t = -g 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq t ht) with h | h
      · exact (hne h).elim
      · exact h
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 ε := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hcont_cc : ContinuousOn g (Set.Icc 0 t) := hg.mono hsub
    have hzero_mem : (0 : ℝ) ∈ g '' Set.Icc 0 t := by
      rcases lt_or_gt_of_ne hg0 with hlt | hgt
      · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g t) := ⟨hlt.le, by linarith⟩
        exact intermediate_value_Icc ht.1 hcont_cc hmem
      · have hmem : (0 : ℝ) ∈ Set.Icc (g t) (g 0) := ⟨by linarith, hgt.le⟩
        exact intermediate_value_Icc' ht.1 hcont_cc hmem
    rcases hzero_mem with ⟨s, hs, hgs⟩
    have hssq := hsq s (hsub hs)
    rw [hgs, zero_pow two_ne_zero] at hssq
    exact hg0 (sq_eq_zero_iff.mp hssq.symm)

/-- Continuity of `t ↦ path t u - path t v` on `[0, ε)` from product-topology continuity of
`path`. -/
private theorem ContinuousFlex.continuousOn_edgeVec {V : Type*} {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (f : ContinuousFlex G ρ) (u v : V) :
    ContinuousOn (fun t ↦ f.path t u - f.path t v) (Set.Ico 0 f.ε) := by
  have hu : ContinuousOn (fun t ↦ f.path t u) (Set.Ico 0 f.ε) :=
    (continuous_apply u).comp_continuousOn f.continuousOn_path
  have hv : ContinuousOn (fun t ↦ f.path t v) (Set.Ico 0 f.ε) :=
    (continuous_apply v).comp_continuousOn f.continuousOn_path
  exact hu.sub hv

/-- Continuity of `t ↦ det2 (g₁ t) (g₂ t)` on `s`. -/
private theorem continuousOn_det2 {s : Set ℝ} {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContinuousOn g₁ s) (h₂ : ContinuousOn g₂ s) :
    ContinuousOn (fun t ↦ det2 (g₁ t) (g₂ t)) s := by
  simp_rw [det2_def]
  have h10 : ContinuousOn (fun t ↦ g₁ t 0) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn h₁
  have h11 : ContinuousOn (fun t ↦ g₁ t 1) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn h₁
  have h20 : ContinuousOn (fun t ↦ g₂ t 0) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn h₂
  have h21 : ContinuousOn (fun t ↦ g₂ t 1) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn h₂
  exact (h10.mul h21).sub (h11.mul h20)

/-- A continuous real function on `[0, ε)` that is nonzero at `0` stays nonzero on `[0, ε')` for
some `ε' ∈ (0, ε)`. -/
private theorem exists_Ioo_forall_ne_zero_of_ne_zero {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ico 0 ε)) (h0 : g 0 ≠ 0) :
    ∃ ε' ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ico 0 ε', g t ≠ 0 := by
  have hcont0 : ContinuousWithinAt g (Set.Ico 0 ε) 0 := hg 0 ⟨le_rfl, hε⟩
  have hmem : {t : ℝ | g t ≠ 0} ∈ nhdsWithin 0 (Set.Ico 0 ε) :=
    hcont0.eventually_ne h0
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨δ, hδ_pos, hδ⟩
  refine ⟨min (δ / 2) (ε / 2), ⟨lt_min (half_pos hδ_pos) (half_pos hε),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)⟩, fun t ht ↦ ?_⟩
  apply hδ
  refine ⟨?_, ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (half_lt_self hε).le)⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)

/-- Along a continuous flex, every edge vector `f.path t u - f.path t v` has the same nonzero norm
as `ρ u - ρ v`. -/
private theorem ContinuousFlex.edgeVec_norm_eq {V : Type*} {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (f : ContinuousFlex G ρ)
    {u v : V} (hadj : G.Adj u v) {t : ℝ} (ht : t ∈ Set.Ico 0 f.ε) :
    ‖f.path t u - f.path t v‖ = ‖ρ u - ρ v‖ :=
  (f.equivalent t ht hadj).symm

/-- Along a continuous flex, every edge vector at `t = 0` is nonzero. -/
private theorem ContinuousFlex.edgeVec_ne_zero_at_zero {V : Type*} {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (f : ContinuousFlex G ρ)
    {u v : V} (hadj : G.Adj u v) :
    ρ u - ρ v ≠ 0 := by
  have h0 : IsPlacement G (f.path 0) := f.isPlacement 0 ⟨le_rfl, f.ε_pos⟩
  rw [f.path_zero, isPlacement_def] at h0
  exact sub_ne_zero.mpr (h0 hadj)

/-- If four vectors $a, b, c, d \in \mathbb{R}^2$ satisfy $a + b = c + d$, $\|a\| = \|c\|$, and
$\|b\| = \|d\|$, then either $a = c$ (parallelogram) or $\det(a + c, b + d) = 0$
(antiparallelogram / collinear). -/
private theorem parallelogram_or_det2_sum_eq_zero {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hsum : a + b = c + d) (hac : ‖a‖ = ‖c‖) (hbd : ‖b‖ = ‖d‖) :
    a = c ∨ det2 (a + c) (b + d) = 0 := by
  by_cases h : a = c
  · exact Or.inl h
  · right
    have hdiff : a - c ≠ 0 := sub_ne_zero.mpr h
    have h1 : ⟪a - c, a + c⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (real_inner_add_sub_eq_zero_iff a c).mpr hac
    have hdb : d - b = a - c := by
      have h0 : (a + b) - (c + d) = 0 := sub_eq_zero.mpr hsum
      have h1' : (d - b) - (a - c) = -((a + b) - (c + d)) := by abel
      rw [h0, neg_zero] at h1'
      exact sub_eq_zero.mp h1'
    have h2 : ⟪a - c, b + d⟫_ℝ = 0 := by
      rw [← hdb, add_comm b d, real_inner_comm]
      exact (real_inner_add_sub_eq_zero_iff d b).mpr hbd.symm
    rcases (inner_eq_zero_iff_exists_smul_rot hdiff).mp h1 with ⟨α, hα⟩
    rcases (inner_eq_zero_iff_exists_smul_rot hdiff).mp h2 with ⟨β, hβ⟩
    rw [hα, hβ, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]

/-- If $L : \mathbb{R}^2 \to \mathbb{R}^2$ is defined by
$L(x) = \|d_0\|^{-2}(\langle d_0, x\rangle d + \det(d_0, x) R d)$ where $\|d\| = \|d_0\| \neq 0$,
then $L$ is linear and preserves norms. -/
private theorem norm_frameMap_eq {d₀ d x : EuclideanSpace ℝ (Fin 2)}
    (hd₀ : d₀ ≠ 0) (hnorm : ‖d‖ = ‖d₀‖) :
    ‖(‖d₀‖ ^ 2)⁻¹ • (⟪d₀, x⟫_ℝ • d + det2 d₀ x • EuclideanGeometry.planarRotationMotion d)‖ =
      ‖x‖ := by
  have hd₀_pos : 0 < ‖d₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₀)
  have hsq :
      ‖(‖d₀‖ ^ 2)⁻¹ • (⟪d₀, x⟫_ℝ • d +
          det2 d₀ x • EuclideanGeometry.planarRotationMotion d)‖ ^ 2 =
        ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀_pos), mul_pow,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_planarRotationMotion, real_inner_smul_left, real_inner_smul_right,
      inner_planarRotationMotion_right, det2_self, neg_zero, mul_zero, mul_zero, mul_zero,
      add_zero, mul_pow, mul_pow, sq_abs, sq_abs, hnorm]
    have hlag := inner_sq_add_det2_sq d₀ x
    have hfac :
        ⟪d₀, x⟫_ℝ ^ 2 * ‖d₀‖ ^ 2 + det2 d₀ x ^ 2 * ‖d₀‖ ^ 2 =
          (⟪d₀, x⟫_ℝ ^ 2 + det2 d₀ x ^ 2) * ‖d₀‖ ^ 2 := by ring
    rw [hfac, hlag]
    have hne : ‖d₀‖ ^ 2 ≠ 0 := hd₀_pos.ne'
    field_simp [hne]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The frame map `x ↦ ‖d₀‖⁻² • (⟪d₀, x⟫ • d + det2 d₀ x • R d)` is additive. -/
private theorem frameMap_add (d₀ d x y : EuclideanSpace ℝ (Fin 2)) :
    (‖d₀‖ ^ 2)⁻¹ • (⟪d₀, x + y⟫_ℝ • d +
        det2 d₀ (x + y) • EuclideanGeometry.planarRotationMotion d) =
      (‖d₀‖ ^ 2)⁻¹ • (⟪d₀, x⟫_ℝ • d + det2 d₀ x • EuclideanGeometry.planarRotationMotion d) +
      (‖d₀‖ ^ 2)⁻¹ • (⟪d₀, y⟫_ℝ • d + det2 d₀ y • EuclideanGeometry.planarRotationMotion d) := by
  rw [inner_add_right, det2_add_right, add_smul, add_smul, ← smul_add]
  congr 1
  abel

/-- Finite intersection of right-open intervals $[0, \varepsilon_i)$ around $0$. -/
private theorem exists_Ico_const_of_forall_Ioo_finite {ι : Type*} [Finite ι] {ε : ℝ} (hε : 0 < ε)
    {P : ι → ℝ → Prop}
    (hP : ∀ i : ι, ∃ ε' ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ico 0 ε', P i t) :
    ∃ ε' ∈ Set.Ioo 0 ε, ∀ (i : ι), ∀ t ∈ Set.Ico 0 ε', P i t := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose δ hδ_mem hδ using hP
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne δ, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro i _
        exact (hδ_mem i).1
      · rcases hne with ⟨i₀, hi₀⟩
        exact lt_of_le_of_lt (Finset.inf'_le δ hi₀) (hδ_mem i₀).2
    · intro i t ht
      exact hδ i t ⟨ht.1, lt_of_lt_of_le ht.2 (Finset.inf'_le δ (Finset.mem_univ i))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, fun i ↦ ?_⟩
    have : i ∈ (∅ : Finset ι) := hne ▸ Finset.mem_univ i
    exact (Finset.notMem_empty i this).elim

end PlanarAux

/-! ### Proposition 1.2: Continuous Flexibility Implies Two AP-Classes -/

section ContinuousFlexAP

variable {V : Type*}

/-- Symmetric squared inner product of two undirected edges under $\sigma : V \to \mathbb{R}^2$.
Well-defined on `Sym2 V` because negating either difference preserves the square. -/
@[nolint defsWithUnderscore]
noncomputable def edgeInnerSq (σ : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : ℝ :=
  Sym2.lift₂
    ⟨fun u v w z ↦ ⟪σ u - σ v, σ w - σ z⟫_ℝ ^ 2,
      fun u v w z ↦ ⟨by
          dsimp only
          have h : σ v - σ u = -(σ u - σ v) := by abel
          rw [h, inner_neg_left, neg_sq],
        by
          dsimp only
          have h : σ z - σ w = -(σ w - σ z) := by abel
          rw [h, inner_neg_right, neg_sq]⟩⟩
    e₁ e₂

@[simp] theorem edgeInnerSq_mk (σ : V → EuclideanSpace ℝ (Fin 2)) (u v w z : V) :
    edgeInnerSq σ s(u, v) s(w, z) = ⟪σ u - σ v, σ w - σ z⟫_ℝ ^ 2 := by rfl

/-- Two edges $e_1, e_2 \in E_G$ are in relation $\constAngle$ (`ConstAngleRel`) along a
continuous flex $f$ of $(G, \rho)$ if there is $\varepsilon' \in (0, f.\varepsilon)$ such that
the unoriented angle between the lines of $e_1$ and $e_2$ is constant on $[0, \varepsilon')$.
Because edge lengths are constant and nonzero along $f$, constancy of the unoriented angle is
equivalent to constancy of the squared inner product of the edge direction vectors. -/
@[nolint defsWithUnderscore]
def ConstAngleRel (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (f : ContinuousFlex G ρ) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ ε' ∈ Set.Ioo 0 f.ε, ∀ t ∈ Set.Ico 0 ε',
    edgeInnerSq (f.path t) e₁.1 e₂.1 = edgeInnerSq ρ e₁.1 e₂.1

theorem constAngleRel_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (f : ContinuousFlex G ρ) (e₁ e₂ : G.edgeSet) :
    ConstAngleRel G ρ f e₁ e₂ =
      (∃ ε' ∈ Set.Ioo 0 f.ε, ∀ t ∈ Set.Ico 0 ε',
        edgeInnerSq (f.path t) e₁.1 e₂.1 = edgeInnerSq ρ e₁.1 e₂.1) := by rfl

/-- Characterization of `ConstAngleRel` on explicit edge endpoints `s(u, v)` and `s(w, z)`. -/
theorem constAngleRel_mk_iff {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {f : ContinuousFlex G ρ} {u v w z : V}
    (huv : G.Adj u v) (hwz : G.Adj w z) :
    ConstAngleRel G ρ f ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩ ↔
      ∃ ε' ∈ Set.Ioo 0 f.ε, ∀ t ∈ Set.Ico 0 ε',
        ⟪f.path t u - f.path t v, f.path t w - f.path t z⟫_ℝ ^ 2 =
          ⟪ρ u - ρ v, ρ w - ρ z⟫_ℝ ^ 2 := by
  rfl

/-- Core frame-map lemma: if two edge vectors along a continuous flex have constant squared inner
product on $[0, \varepsilon') \subseteq [0, f.\varepsilon)$, then the second edge vector is
determined by the first via the constant frame map from $t = 0$. -/
private theorem frameMap_of_const_innerSq_on_Ico {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ} {u v w z : V}
    (huv : G.Adj u v) (hwz : G.Adj w z) {ε' : ℝ} (hε' : ε' ∈ Set.Ioo 0 f.ε)
    (hsq : ∀ t ∈ Set.Ico 0 ε',
      ⟪f.path t u - f.path t v, f.path t w - f.path t z⟫_ℝ ^ 2 =
        ⟪ρ u - ρ v, ρ w - ρ z⟫_ℝ ^ 2) :
    ∀ t ∈ Set.Ico 0 ε',
      f.path t w - f.path t z =
        (‖ρ u - ρ v‖ ^ 2)⁻¹ •
          (⟪ρ u - ρ v, ρ w - ρ z⟫_ℝ • (f.path t u - f.path t v) +
            det2 (ρ u - ρ v) (ρ w - ρ z) •
              EuclideanGeometry.planarRotationMotion (f.path t u - f.path t v)) := by
  have hsub : Set.Ico 0 ε' ⊆ Set.Ico 0 f.ε := fun t ht ↦ ⟨ht.1, lt_trans ht.2 hε'.2⟩
  let v_ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t u - f.path t v
  let w_ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t w - f.path t z
  have hv_cont : ContinuousOn v_ (Set.Ico 0 ε') := (f.continuousOn_edgeVec u v).mono hsub
  have hw_cont : ContinuousOn w_ (Set.Ico 0 ε') := (f.continuousOn_edgeVec w z).mono hsub
  have hv0 : v_ 0 = ρ u - ρ v := by simp [v_, f.path_zero]
  have hw0 : w_ 0 = ρ w - ρ z := by simp [w_, f.path_zero]
  have hinner_sq : ∀ t ∈ Set.Ico 0 ε', ⟪v_ t, w_ t⟫_ℝ ^ 2 = ⟪v_ 0, w_ 0⟫_ℝ ^ 2 := by
    intro t ht; rw [hv0, hw0]; exact hsq t ht
  have hinner_const : ∀ t ∈ Set.Ico 0 ε', ⟪v_ t, w_ t⟫_ℝ = ⟪v_ 0, w_ 0⟫_ℝ :=
    eq_const_of_sq_eq_const_on_Ico (hv_cont.inner hw_cont) hinner_sq
  have hdet_sq : ∀ t ∈ Set.Ico 0 ε', det2 (v_ t) (w_ t) ^ 2 = det2 (v_ 0) (w_ 0) ^ 2 := by
    intro t ht
    have hL1 := inner_sq_add_det2_sq (v_ t) (w_ t)
    have hL0 := inner_sq_add_det2_sq (v_ 0) (w_ 0)
    have hnv : ‖v_ t‖ = ‖v_ 0‖ := by rw [hv0]; exact f.edgeVec_norm_eq huv (hsub ht)
    have hnw : ‖w_ t‖ = ‖w_ 0‖ := by rw [hw0]; exact f.edgeVec_norm_eq hwz (hsub ht)
    have hprod : ‖v_ t‖ ^ 2 * ‖w_ t‖ ^ 2 = ‖v_ 0‖ ^ 2 * ‖w_ 0‖ ^ 2 := by rw [hnv, hnw]
    have hin := hinner_sq t ht
    linarith
  have hdet_const : ∀ t ∈ Set.Ico 0 ε', det2 (v_ t) (w_ t) = det2 (v_ 0) (w_ 0) :=
    eq_const_of_sq_eq_const_on_Ico (continuousOn_det2 hv_cont hw_cont) hdet_sq
  have hv0_norm_ne : ‖ρ u - ρ v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (f.edgeVec_ne_zero_at_zero huv))
  intro t ht
  have hnv : ‖v_ t‖ ^ 2 = ‖ρ u - ρ v‖ ^ 2 := by rw [f.edgeVec_norm_eq huv (hsub ht)]
  have hexp := norm_sq_smul_eq_inner_add_det2 (v_ t) (w_ t)
  rw [hnv, hinner_const t ht, hdet_const t ht, hv0, hw0] at hexp
  have hmul := congrArg (fun x ↦ (‖ρ u - ρ v‖ ^ 2)⁻¹ • x) hexp
  rwa [inv_smul_smul₀ hv0_norm_ne] at hmul

/-- Constant-angle edge vectors on $[0, \varepsilon')$ satisfy a constant linear-rotation relation
$w(t) = a\, v(t) + b\, R v(t)$ for all $t \in [0, \varepsilon')$. -/
private theorem constAngleRel_iff_exists_linear_comb {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ} {u v w z : V}
    (huv : G.Adj u v) (hwz : G.Adj w z) :
    ConstAngleRel G ρ f ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩ ↔
      ∃ ε' ∈ Set.Ioo 0 f.ε, ∃ a b : ℝ, ∀ t ∈ Set.Ico 0 ε',
        f.path t w - f.path t z =
          a • (f.path t u - f.path t v) +
            b • EuclideanGeometry.planarRotationMotion (f.path t u - f.path t v) := by
  rw [constAngleRel_mk_iff huv hwz]
  constructor
  · rintro ⟨ε', hε', hsq⟩
    have hfm := frameMap_of_const_innerSq_on_Ico huv hwz hε' hsq
    refine ⟨ε', hε', ⟪ρ u - ρ v, ρ w - ρ z⟫_ℝ / ‖ρ u - ρ v‖ ^ 2,
      det2 (ρ u - ρ v) (ρ w - ρ z) / ‖ρ u - ρ v‖ ^ 2, fun t ht ↦ ?_⟩
    rw [hfm t ht, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · rintro ⟨ε', hε', a, b, hlin⟩
    refine ⟨ε', hε', fun t ht ↦ ?_⟩
    have hsub : Set.Ico 0 ε' ⊆ Set.Ico 0 f.ε := fun s hs ↦ ⟨hs.1, lt_trans hs.2 hε'.2⟩
    have h0 : (0 : ℝ) ∈ Set.Ico 0 ε' := ⟨le_rfl, hε'.1⟩
    have hlin0 := hlin 0 h0
    rw [f.path_zero] at hlin0
    rw [hlin t ht, hlin0, inner_linear_comb_rot, inner_linear_comb_rot,
      f.edgeVec_norm_eq huv (hsub ht)]

/-- Explicit frame-map consequence of `ConstAngleRel`. -/
private theorem constAngleRel_frameMap {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {f : ContinuousFlex G ρ} {u v w z : V} (huv : G.Adj u v) (hwz : G.Adj w z)
    (hrel : ConstAngleRel G ρ f ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩) :
    ∃ ε' ∈ Set.Ioo 0 f.ε, ∀ t ∈ Set.Ico 0 ε',
      f.path t w - f.path t z =
        (‖ρ u - ρ v‖ ^ 2)⁻¹ •
          (⟪ρ u - ρ v, ρ w - ρ z⟫_ℝ • (f.path t u - f.path t v) +
            det2 (ρ u - ρ v) (ρ w - ρ z) •
              EuclideanGeometry.planarRotationMotion (f.path t u - f.path t v)) := by
  rw [constAngleRel_mk_iff huv hwz] at hrel
  rcases hrel with ⟨ε', hε', hsq⟩
  exact ⟨ε', hε', frameMap_of_const_innerSq_on_Ico huv hwz hε' hsq⟩

/-- Pointwise composition of two frame-map relations preserves `edgeInnerSq` on `[0, ε')`. -/
private theorem const_innerSq_trans_on_Ico {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {f : ContinuousFlex G ρ} {ε' : ℝ} (hε' : ε' ∈ Set.Ioo 0 f.ε) {e₁ e₂ e₃ : G.edgeSet}
    (h12 : ∀ t ∈ Set.Ico 0 ε', edgeInnerSq (f.path t) e₁.1 e₂.1 = edgeInnerSq ρ e₁.1 e₂.1)
    (h23 : ∀ t ∈ Set.Ico 0 ε', edgeInnerSq (f.path t) e₂.1 e₃.1 = edgeInnerSq ρ e₂.1 e₃.1) :
    ∀ t ∈ Set.Ico 0 ε', edgeInnerSq (f.path t) e₁.1 e₃.1 = edgeInnerSq ρ e₁.1 e₃.1 := by
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  rcases e₃ with ⟨e₃, he₃⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      induction e₃ using Sym2.ind with
      | _ u₃ v₃ =>
        have h1 : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁
        have h2 : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
        have h3 : G.Adj u₃ v₃ := G.mem_edgeSet.mp he₃
        have hf12 := frameMap_of_const_innerSq_on_Ico h1 h2 hε' h12
        have hf23 := frameMap_of_const_innerSq_on_Ico h2 h3 hε' h23
        let a₁ := ⟪ρ u₁ - ρ v₁, ρ u₂ - ρ v₂⟫_ℝ / ‖ρ u₁ - ρ v₁‖ ^ 2
        let b₁ := det2 (ρ u₁ - ρ v₁) (ρ u₂ - ρ v₂) / ‖ρ u₁ - ρ v₁‖ ^ 2
        let a₂ := ⟪ρ u₂ - ρ v₂, ρ u₃ - ρ v₃⟫_ℝ / ‖ρ u₂ - ρ v₂‖ ^ 2
        let b₂ := det2 (ρ u₂ - ρ v₂) (ρ u₃ - ρ v₃) / ‖ρ u₂ - ρ v₂‖ ^ 2
        have hlin : ∀ s ∈ Set.Ico 0 ε',
            f.path s u₃ - f.path s v₃ =
              (a₂ * a₁ - b₂ * b₁) • (f.path s u₁ - f.path s v₁) +
                (a₂ * b₁ + b₂ * a₁) •
                  EuclideanGeometry.planarRotationMotion (f.path s u₁ - f.path s v₁) := by
          intro s hs
          rw [hf23 s hs, hf12 s hs]
          apply fin2_ext <;>
            simp [a₁, b₁, a₂, b₂, EuclideanGeometry.planarRotationMotion_apply_zero,
              EuclideanGeometry.planarRotationMotion_apply_one, div_eq_inv_mul] <;> ring
        have h0 := hlin 0 ⟨le_rfl, hε'.1⟩
        rw [f.path_zero] at h0
        intro t ht
        rw [edgeInnerSq_mk, edgeInnerSq_mk, hlin t ht, h0, inner_linear_comb_rot,
          inner_linear_comb_rot, f.edgeVec_norm_eq h1 ⟨ht.1, lt_trans ht.2 hε'.2⟩]

/-- `ConstAngleRel G ρ f` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_constAngleRel (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (f : ContinuousFlex G ρ) :
    Equivalence (ConstAngleRel G ρ f) where
  refl e := by
    refine ⟨f.ε / 2, ⟨half_pos f.ε_pos, half_lt_self f.ε_pos⟩, fun t ht ↦ ?_⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      have ht' : t ∈ Set.Ico 0 f.ε := ⟨ht.1, lt_trans ht.2 (half_lt_self f.ε_pos)⟩
      rw [edgeInnerSq_mk, edgeInnerSq_mk, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        f.edgeVec_norm_eq hadj ht']
  symm {e₁ e₂} h := by
    rcases h with ⟨ε', hε', hsq⟩
    refine ⟨ε', hε', fun t ht ↦ ?_⟩
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u v =>
      induction e₂ using Sym2.ind with
      | _ w z =>
        have h' := hsq t ht
        rw [edgeInnerSq_mk, edgeInnerSq_mk] at h' ⊢
        rw [real_inner_comm (f.path t u - f.path t v) (f.path t w - f.path t z),
          real_inner_comm (ρ u - ρ v) (ρ w - ρ z)]
        exact h'
  trans {e₁ e₂ e₃} h12 h23 := by
    rcases h12 with ⟨ε₁, hε₁, hs1⟩
    rcases h23 with ⟨ε₂, hε₂, hs2⟩
    have hmin : min ε₁ ε₂ ∈ Set.Ioo 0 f.ε :=
      ⟨lt_min hε₁.1 hε₂.1, lt_of_le_of_lt (min_le_left _ _) hε₁.2⟩
    refine ⟨min ε₁ ε₂, hmin, const_innerSq_trans_on_Ico hmin
      (fun t ht ↦ hs1 t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
      (fun t ht ↦ hs2 t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)⟩

/-- Pointwise inner-product invariance on all of $[0, f.\varepsilon)$ for two edges of a 3-cycle. -/
private theorem triRel_edgeInnerSq_eq {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (f : ContinuousFlex G ρ) {e₁ e₂ : G.edgeSet} (htri : TriRel G e₁ e₂)
    {t : ℝ} (ht : t ∈ Set.Ico 0 f.ε) :
    edgeInnerSq (f.path t) e₁.1 e₂.1 = edgeInnerSq ρ e₁.1 e₂.1 := by
  have hPair : ∀ {u v w : V} (h3 : IsThreeCycle G u v w),
      ⟪f.path t u - f.path t v, f.path t u - f.path t w⟫_ℝ ^ 2 =
        ⟪ρ u - ρ v, ρ u - ρ w⟫_ℝ ^ 2 := by
    intro u v w h3
    rw [isThreeCycle_def] at h3
    have huv := f.edgeVec_norm_eq h3.1 ht
    have hvw := f.edgeVec_norm_eq h3.2.1 ht
    have huw := f.edgeVec_norm_eq h3.2.2.symm ht
    have hsub_t : (f.path t u - f.path t v) - (f.path t u - f.path t w) =
        f.path t w - f.path t v := by abel
    have hsub_0 : (ρ u - ρ v) - (ρ u - ρ w) = ρ w - ρ v := by abel
    have hpol_t := norm_sub_sq_real (f.path t u - f.path t v) (f.path t u - f.path t w)
    have hpol_0 := norm_sub_sq_real (ρ u - ρ v) (ρ u - ρ w)
    rw [hsub_t] at hpol_t
    rw [hsub_0] at hpol_0
    have hvw' : ‖f.path t w - f.path t v‖ = ‖ρ w - ρ v‖ := by
      rw [norm_sub_rev, norm_sub_rev (ρ w)]; exact hvw
    have hin : ⟪f.path t u - f.path t v, f.path t u - f.path t w⟫_ℝ =
        ⟪ρ u - ρ v, ρ u - ρ w⟫_ℝ := by
      linarith [show ‖f.path t u - f.path t v‖ ^ 2 = ‖ρ u - ρ v‖ ^ 2 by rw [huv],
        show ‖f.path t u - f.path t w‖ ^ 2 = ‖ρ u - ρ w‖ ^ 2 by rw [huw],
        show ‖f.path t w - f.path t v‖ ^ 2 = ‖ρ w - ρ v‖ ^ 2 by rw [hvw']]
    rw [hin]
  have hSelf : ∀ {a b : V}, G.Adj a b →
      edgeInnerSq (f.path t) s(a, b) s(a, b) = edgeInnerSq ρ s(a, b) s(a, b) := by
    intro a b hab
    rw [edgeInnerSq_mk, edgeInnerSq_mk, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      f.edgeVec_norm_eq hab ht]
  have hSym : ∀ {x y : Sym2 V},
      edgeInnerSq (f.path t) x y = edgeInnerSq ρ x y →
        edgeInnerSq (f.path t) y x = edgeInnerSq ρ y x := by
    intro x y h
    induction x using Sym2.ind with
    | _ a b =>
      induction y using Sym2.ind with
      | _ c d =>
        rw [edgeInnerSq_mk, edgeInnerSq_mk] at h ⊢
        rw [real_inner_comm (f.path t a - f.path t b) (f.path t c - f.path t d),
          real_inner_comm (ρ a - ρ b) (ρ c - ρ d)]
        exact h
  rw [triRel_def] at htri
  rcases htri with ⟨u, v, w, h3, h1, h2⟩
  have h3' := isThreeCycle_def G u v w ▸ h3
  have h3rot1 : IsThreeCycle G v w u := by rw [isThreeCycle_def]; exact ⟨h3'.2.1, h3'.2.2, h3'.1⟩
  have h3rot2 : IsThreeCycle G w u v := by rw [isThreeCycle_def]; exact ⟨h3'.2.2, h3'.1, h3'.2.1⟩
  have huv_wu : edgeInnerSq (f.path t) s(u, v) s(w, u) = edgeInnerSq ρ s(u, v) s(w, u) := by
    rw [Sym2.eq_swap (a := w) (b := u), edgeInnerSq_mk, edgeInnerSq_mk]; exact hPair h3
  have hvw_uv : edgeInnerSq (f.path t) s(v, w) s(u, v) = edgeInnerSq ρ s(v, w) s(u, v) := by
    rw [Sym2.eq_swap (a := u) (b := v), edgeInnerSq_mk, edgeInnerSq_mk]; exact hPair h3rot1
  have hwu_vw : edgeInnerSq (f.path t) s(w, u) s(v, w) = edgeInnerSq ρ s(w, u) s(v, w) := by
    rw [Sym2.eq_swap (a := v) (b := w), edgeInnerSq_mk, edgeInnerSq_mk]; exact hPair h3rot2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2]
  · exact hSelf h3'.1
  · exact hSym hvw_uv
  · exact huv_wu
  · exact hvw_uv
  · exact hSelf h3'.2.1
  · exact hSym hwu_vw
  · exact hSym huv_wu
  · exact hwu_vw
  · exact hSelf h3'.2.2

/-- All edges of a 3-cycle (whether non-degenerate or collinear) keep their mutual angle along any
continuous flex. -/
theorem triRel_le_constAngleRel {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (f : ContinuousFlex G ρ) {e₁ e₂ : G.edgeSet} (htri : TriRel G e₁ e₂) :
    ConstAngleRel G ρ f e₁ e₂ :=
  ⟨f.ε / 2, ⟨half_pos f.ε_pos, half_lt_self f.ε_pos⟩, fun _ ht ↦
    triRel_edgeInnerSq_eq f htri ⟨ht.1, lt_trans ht.2 (half_lt_self f.ε_pos)⟩⟩

/-- Any transitive relation `R` on `G.edgeSet` that contains `TriRel G` and relates opposite edges
of every *induced* 4-cycle automatically contains `ParRel G` (since any non-induced 4-cycle splits
along a diagonal into two 3-cycles). -/
private theorem parRel_le_of_triRel_and_induced {G : SimpleGraph V}
    (R : G.edgeSet → G.edgeSet → Prop)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hTri : ∀ e₁ e₂, TriRel G e₁ e₂ → R e₁ e₂)
    (hInd : ∀ {u v w z : V} (hind : IsInducedFourCycle G u v w z),
      R ⟨s(u, v), G.mem_edgeSet.mpr ((isFourCycle_def G u v w z ▸
          (isInducedFourCycle_def G u v w z ▸ hind).1).2.2.1)⟩
        ⟨s(w, z), G.mem_edgeSet.mpr ((isFourCycle_def G u v w z ▸
          (isInducedFourCycle_def G u v w z ▸ hind).1).2.2.2.2.1)⟩)
    {e₁ e₂ : G.edgeSet} (hrel : ParRel G e₁ e₂) : R e₁ e₂ := by
  rw [parRel_def] at hrel
  rcases hrel with ⟨u, v, w, z, h4, he₁, he₂⟩
  have h4' := isFourCycle_def G u v w z ▸ h4
  by_cases huw : G.Adj u w
  · let euw : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
    have htri1 : TriRel G e₁ euw := by
      rw [triRel_def]
      exact ⟨u, v, w, isThreeCycle_def G u v w ▸ ⟨h4'.2.2.1, h4'.2.2.2.1, huw.symm⟩,
        Or.inl he₁, Or.inr (Or.inr Sym2.eq_swap)⟩
    have htri2 : TriRel G euw e₂ := by
      rw [triRel_def]
      exact ⟨w, z, u, isThreeCycle_def G w z u ▸ ⟨h4'.2.2.2.2.1, h4'.2.2.2.2.2, huw⟩,
        Or.inr (Or.inr rfl), Or.inl he₂⟩
    exact htrans (hTri _ _ htri1) (hTri _ _ htri2)
  · by_cases hvz : G.Adj v z
    · let evz : G.edgeSet := ⟨s(v, z), G.mem_edgeSet.mpr hvz⟩
      have htri1 : TriRel G e₁ evz := by
        rw [triRel_def]
        exact ⟨u, v, z, isThreeCycle_def G u v z ▸ ⟨h4'.2.2.1, hvz, h4'.2.2.2.2.2⟩,
          Or.inl he₁, Or.inr (Or.inl rfl)⟩
      have htri2 : TriRel G evz e₂ := by
        rw [triRel_def]
        exact ⟨v, w, z, isThreeCycle_def G v w z ▸ ⟨h4'.2.2.2.1, h4'.2.2.2.2.1, hvz.symm⟩,
          Or.inr (Or.inr Sym2.eq_swap), Or.inr (Or.inl he₂)⟩
      exact htrans (hTri _ _ htri1) (hTri _ _ htri2)
    · have hind : IsInducedFourCycle G u v w z := by
        rw [isInducedFourCycle_def]; exact ⟨h4, huw, hvz⟩
      have he1_eq : e₁ = ⟨s(u, v), G.mem_edgeSet.mpr h4'.2.2.1⟩ := Subtype.ext he₁
      have he2_eq : e₂ = ⟨s(w, z), G.mem_edgeSet.mpr h4'.2.2.2.2.1⟩ := Subtype.ext he₂
      rw [he1_eq, he2_eq]
      exact hInd hind

/-- Opposite edges of any 4-cycle keep their mutual angle along any continuous flex whenever every
induced 4-cycle forms a non-degenerate parallelogram under $\rho$. -/
theorem parRel_le_constAngleRel {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z)
    (f : ContinuousFlex G ρ) {e₁ e₂ : G.edgeSet} (hrel : ParRel G e₁ e₂) :
    ConstAngleRel G ρ f e₁ e₂ := by
  refine parRel_le_of_triRel_and_induced (ConstAngleRel G ρ f)
    (equivalence_constAngleRel G ρ f).trans
    (fun _ _ h ↦ triRel_le_constAngleRel f h) (fun {u v w z} hind ↦ ?_) hrel
  have h4' := isFourCycle_def G u v w z ▸ (isInducedFourCycle_def G u v w z ▸ hind).1
  have hndp : IsNonDegenerateParallelogram ρ u v w z := hpar u v w z hind
  have hndp_other : ρ w - ρ v = ρ z - ρ u := hndp.other_sides
  rw [isNonDegenerateParallelogram_def] at hndp
  let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t v - f.path t u
  let b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t w - f.path t v
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t w - f.path t z
  let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f.path t z - f.path t u
  have hcont_ac : ContinuousOn (fun t ↦ a t + c t) (Set.Ico 0 f.ε) :=
    (f.continuousOn_edgeVec v u).add (f.continuousOn_edgeVec w z)
  have hcont_bd : ContinuousOn (fun t ↦ b t + d t) (Set.Ico 0 f.ε) :=
    (f.continuousOn_edgeVec w v).add (f.continuousOn_edgeVec z u)
  have hdet0 : det2 (a 0 + c 0) (b 0 + d 0) ≠ 0 := by
    have ha0 : a 0 = ρ v - ρ u := by simp [a, f.path_zero]
    have hc0 : c 0 = ρ v - ρ u := by simp [c, f.path_zero, hndp.1]
    have hb0 : b 0 = ρ z - ρ u := by simp [b, f.path_zero, hndp_other]
    have hd0 : d 0 = ρ z - ρ u := by simp [d, f.path_zero]
    rw [ha0, hc0, hb0, hd0, ← two_smul ℝ (ρ v - ρ u), ← two_smul ℝ (ρ z - ρ u),
      det2_smul_left, det2_smul_right]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hndp.2)
  rcases exists_Ioo_forall_ne_zero_of_ne_zero f.ε_pos
      (continuousOn_det2 hcont_ac hcont_bd) hdet0 with ⟨ε', hε', hdet_ne⟩
  rw [constAngleRel_mk_iff h4'.2.2.1 h4'.2.2.2.2.1]
  refine ⟨ε', hε', fun t ht ↦ ?_⟩
  have ht' : t ∈ Set.Ico 0 f.ε := ⟨ht.1, lt_trans ht.2 hε'.2⟩
  have hpar_t : a t = c t := by
    have hsum : a t + b t = c t + d t := by simp only [a, b, c, d]; abel
    have hac : ‖a t‖ = ‖c t‖ := by
      rw [f.edgeVec_norm_eq h4'.2.2.1.symm ht', f.edgeVec_norm_eq h4'.2.2.2.2.1 ht', hndp.1]
    have hbd : ‖b t‖ = ‖d t‖ := by
      rw [f.edgeVec_norm_eq h4'.2.2.2.1.symm ht', f.edgeVec_norm_eq h4'.2.2.2.2.2 ht', hndp_other]
    exact (parallelogram_or_det2_sum_eq_zero hsum hac hbd).resolve_right (hdet_ne t ht)
  have hct : f.path t w - f.path t z = -(f.path t u - f.path t v) := by
    change f.path t v - f.path t u = f.path t w - f.path t z at hpar_t
    rw [← hpar_t]; abel
  have hc0 : ρ w - ρ z = -(ρ u - ρ v) := by rw [← hndp.1]; abel
  rw [hct, hc0, inner_neg_right, inner_neg_right, neg_sq, neg_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    f.edgeVec_norm_eq h4'.2.2.1 ht']

/-- Congruence deduced from a uniform frame-map identity on all edges of a connected graph at a
single parameter $t_1 \in (0, f.\varepsilon)$. -/
private theorem areFrameworkCongruent_of_frameMap_on_edges {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ}
    {u₀ v₀ : V} (hadj₀ : G.Adj u₀ v₀) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 f.ε)
    (hedge : ∀ {a b : V}, G.Adj a b →
      f.path t₁ a - f.path t₁ b =
        (‖ρ u₀ - ρ v₀‖ ^ 2)⁻¹ •
          (⟪ρ u₀ - ρ v₀, ρ a - ρ b⟫_ℝ • (f.path t₁ u₀ - f.path t₁ v₀) +
            det2 (ρ u₀ - ρ v₀) (ρ a - ρ b) •
              EuclideanGeometry.planarRotationMotion (f.path t₁ u₀ - f.path t₁ v₀))) :
    EuclideanGeometry.AreFrameworkCongruent ρ (f.path t₁) := by
  let d₀ : EuclideanSpace ℝ (Fin 2) := ρ u₀ - ρ v₀
  let d₁ : EuclideanSpace ℝ (Fin 2) := f.path t₁ u₀ - f.path t₁ v₀
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (‖d₀‖ ^ 2)⁻¹ • (⟪d₀, x⟫_ℝ • d₁ + det2 d₀ x • EuclideanGeometry.planarRotationMotion d₁)
  have hwalk : ∀ {a b : V} (W : G.Walk a b), f.path t₁ a - f.path t₁ b = L (ρ a - ρ b) := by
    intro a b W
    induction W with
    | nil =>
      simp only [sub_self, L, inner_zero_right, zero_smul, det2_zero_right, add_zero, smul_zero]
    | @cons a c b hac W ih =>
      have h1 : f.path t₁ a - f.path t₁ b =
          (f.path t₁ a - f.path t₁ c) + (f.path t₁ c - f.path t₁ b) := by abel
      have h2 : ρ a - ρ b = (ρ a - ρ c) + (ρ c - ρ b) := by abel
      rw [h1, hedge hac, ih, h2]
      exact (frameMap_add d₀ d₁ (ρ a - ρ c) (ρ c - ρ b)).symm
  intro a b
  obtain ⟨W⟩ := hconn a b
  rw [hwalk W]
  exact (norm_frameMap_eq (f.edgeVec_ne_zero_at_zero hadj₀) (f.edgeVec_norm_eq hadj₀ ht₁)).symm

/-- A connected graph carrying a non-trivial continuous flex must have at least one edge. -/
private theorem nonempty_edgeSet_of_isNontrivial {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ} (hnontriv : f.IsNontrivial) :
    Nonempty G.edgeSet := by
  rw [ContinuousFlex.isNontrivial_def] at hnontriv
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hsub : Subsingleton V := ⟨fun u v ↦ by
    by_contra huv
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact huv rfl
    | cons hadj _ => exact hempty.false ⟨s(u, _), G.mem_edgeSet.mpr hadj⟩⟩
  exact hnontriv (f.ε / 2) ⟨half_pos f.ε_pos, half_lt_self f.ε_pos⟩
    (fun u v ↦ by rw [Subsingleton.elim u v, sub_self, sub_self, norm_zero])

/-- **Non-triviality of `ConstAngleRel` (finite graph)**: If a finite connected graph $G$ has a
non-trivial continuous flex $f$, then `ConstAngleRel G ρ f` has at least two equivalence classes. -/
theorem exists_not_constAngleRel_of_isNontrivial [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ}
    (hnontriv : f.IsNontrivial) :
    ∃ e₁ e₂ : G.edgeSet, ¬ConstAngleRel G ρ f e₁ e₂ := by
  by_contra hall
  push Not at hall
  obtain ⟨⟨e₀_val, he₀⟩⟩ := nonempty_edgeSet_of_isNontrivial hconn hnontriv
  induction e₀_val using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeSet.mp he₀
    let e₀' : G.edgeSet := ⟨s(u₀, v₀), G.mem_edgeSet.mpr hadj₀⟩
    have hdir : ∀ p : {p : V × V // G.Adj p.1 p.2},
        ∃ ε' ∈ Set.Ioo 0 f.ε, ∀ t ∈ Set.Ico 0 ε',
          f.path t p.1.1 - f.path t p.1.2 =
            (‖ρ u₀ - ρ v₀‖ ^ 2)⁻¹ •
              (⟪ρ u₀ - ρ v₀, ρ p.1.1 - ρ p.1.2⟫_ℝ • (f.path t u₀ - f.path t v₀) +
                det2 (ρ u₀ - ρ v₀) (ρ p.1.1 - ρ p.1.2) •
                  EuclideanGeometry.planarRotationMotion (f.path t u₀ - f.path t v₀)) := by
      rintro ⟨⟨x, y⟩, hxy⟩
      exact constAngleRel_frameMap hadj₀ hxy (hall e₀' ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩)
    rcases exists_Ico_const_of_forall_Ioo_finite f.ε_pos hdir with ⟨ε', hε', hL_edge⟩
    let t₁ : ℝ := ε' / 2
    have ht₁_Ico : t₁ ∈ Set.Ico 0 ε' := ⟨(half_pos hε'.1).le, half_lt_self hε'.1⟩
    have ht₁_Ioo : t₁ ∈ Set.Ioo 0 f.ε := ⟨half_pos hε'.1, lt_trans (half_lt_self hε'.1) hε'.2⟩
    rw [ContinuousFlex.isNontrivial_def] at hnontriv
    exact hnontriv t₁ ht₁_Ioo
      (areFrameworkCongruent_of_frameMap_on_edges hconn hadj₀ ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩
        (fun hab ↦ hL_edge ⟨(_, _), hab⟩ t₁ ht₁_Ico))

/-- **Uniform-interval continuous flexibility criterion** for arbitrary (possibly infinite)
connected graphs: if a continuous flex $f$ keeps every induced 4-cycle non-degenerate on a common
initial interval $[0, \varepsilon')$, then `f.IsNontrivial` forces `Nontrivial (APClass G)` with
no finiteness assumption on $V$. -/
theorem prop_flexImpliesTwoAPclasses_of_uniform_nondeg {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {f : ContinuousFlex G ρ} (hnontriv : f.IsNontrivial)
    (hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z)
    (hunif : ∃ ε' ∈ Set.Ioo 0 f.ε, ∀ u v w z : V, IsInducedFourCycle G u v w z →
      ∀ t ∈ Set.Ico 0 ε',
        det2 ((f.path t v - f.path t u) + (f.path t w - f.path t z))
          ((f.path t w - f.path t v) + (f.path t z - f.path t u)) ≠ 0) :
    Nontrivial (APClass G) := by
  rcases hunif with ⟨ε', hε', hdet_unif⟩
  let R : G.edgeSet → G.edgeSet → Prop := fun e₁ e₂ ↦
    ∀ t ∈ Set.Ico 0 ε', edgeInnerSq (f.path t) e₁.1 e₂.1 = edgeInnerSq ρ e₁.1 e₂.1
  have hsub : Set.Ico 0 ε' ⊆ Set.Ico 0 f.ε := fun t ht ↦ ⟨ht.1, lt_trans ht.2 hε'.2⟩
  have hR_eqv : Equivalence R := by
    refine ⟨?_, ?_, fun h12 h23 ↦ const_innerSq_trans_on_Ico hε' h12 h23⟩
    · intro e t ht
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp he
        rw [edgeInnerSq_mk, edgeInnerSq_mk, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, f.edgeVec_norm_eq hadj (hsub ht)]
    · intro e₁ e₂ h t ht
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u v =>
        induction e₂ using Sym2.ind with
        | _ w z =>
          have h' := h t ht
          rw [edgeInnerSq_mk, edgeInnerSq_mk] at h' ⊢
          rw [real_inner_comm (f.path t u - f.path t v) (f.path t w - f.path t z),
            real_inner_comm (ρ u - ρ v) (ρ w - ρ z)]
          exact h'
  have hTri : ∀ e₁ e₂, TriRel G e₁ e₂ → R e₁ e₂ :=
    fun _ _ htri _ ht ↦ triRel_edgeInnerSq_eq f htri (hsub ht)
  have hPar : ∀ e₁ e₂, ParRel G e₁ e₂ → R e₁ e₂ := by
    intro e₁ e₂ hrel
    refine parRel_le_of_triRel_and_induced R hR_eqv.trans hTri
      (fun {u v w z} hind t ht ↦ ?_) hrel
    have h4' := isFourCycle_def G u v w z ▸ (isInducedFourCycle_def G u v w z ▸ hind).1
    have hndp := hpar u v w z hind
    have hndp_other := hndp.other_sides
    rw [isNonDegenerateParallelogram_def] at hndp
    rw [edgeInnerSq_mk, edgeInnerSq_mk]
    have ht' := hsub ht
    have hpar_t : f.path t v - f.path t u = f.path t w - f.path t z := by
      have hsum : (f.path t v - f.path t u) + (f.path t w - f.path t v) =
          (f.path t w - f.path t z) + (f.path t z - f.path t u) := by abel
      have hac : ‖f.path t v - f.path t u‖ = ‖f.path t w - f.path t z‖ := by
        rw [f.edgeVec_norm_eq h4'.2.2.1.symm ht', f.edgeVec_norm_eq h4'.2.2.2.2.1 ht', hndp.1]
      have hbd : ‖f.path t w - f.path t v‖ = ‖f.path t z - f.path t u‖ := by
        rw [f.edgeVec_norm_eq h4'.2.2.2.1.symm ht', f.edgeVec_norm_eq h4'.2.2.2.2.2 ht',
          hndp_other]
      exact (parallelogram_or_det2_sum_eq_zero hsum hac hbd).resolve_right
        (hdet_unif u v w z hind t ht)
    have hct : f.path t w - f.path t z = -(f.path t u - f.path t v) := by rw [← hpar_t]; abel
    have hc0 : ρ w - ρ z = -(ρ u - ρ v) := by rw [← hndp.1]; abel
    rw [hct, hc0, inner_neg_right, inner_neg_right, neg_sq, neg_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      f.edgeVec_norm_eq h4'.2.2.1 ht']
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨⟨e₀_val, he₀⟩⟩ := nonempty_edgeSet_of_isNontrivial hconn hnontriv
  induction e₀_val using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeSet.mp he₀
    let e₀' : G.edgeSet := ⟨s(u₀, v₀), G.mem_edgeSet.mpr hadj₀⟩
    let t₁ : ℝ := ε' / 2
    have ht₁_Ico : t₁ ∈ Set.Ico 0 ε' := ⟨(half_pos hε'.1).le, half_lt_self hε'.1⟩
    have ht₁_Ioo : t₁ ∈ Set.Ioo 0 f.ε := ⟨half_pos hε'.1, lt_trans (half_lt_self hε'.1) hε'.2⟩
    rw [ContinuousFlex.isNontrivial_def] at hnontriv
    exact hnontriv t₁ ht₁_Ioo
      (areFrameworkCongruent_of_frameMap_on_edges hconn hadj₀ ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩
        (fun {a b} hab ↦
          let eab : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
          have hRab : R e₀' eab :=
            APRel.le_of_equiv hR_eqv hTri hPar
              (apClassOf_eq_iff.mp (Subsingleton.elim (apClassOf G e₀') (apClassOf G eab)))
          frameMap_of_const_innerSq_on_Ico hadj₀ hab hε' hRab t₁ ht₁_Ico))

/-- If $(G, \rho)$ is a flexible framework on a finite connected graph such that all induced
4-cycles form non-degenerate parallelograms, then $G$ has at least two angle-preserving classes. -/
theorem prop_flexImpliesTwoAPclasses [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hflex : IsFlexible G ρ)
    (hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z) :
    Nontrivial (APClass G) := by
  rw [isFlexible_def] at hflex
  rcases hflex with ⟨f, hnontriv⟩
  rcases exists_not_constAngleRel_of_isNontrivial hconn hnontriv with ⟨e₁, e₂, hnot⟩
  refine ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦ hnot ?_⟩⟩
  have hap : APRel G e₁ e₂ := apClassOf_eq_iff.mp heq
  exact APRel.le_of_equiv (equivalence_constAngleRel G ρ f)
    (fun _ _ ht ↦ triRel_le_constAngleRel f ht)
    (fun _ _ hp ↦ parRel_le_constAngleRel hpar f hp) hap

end ContinuousFlexAP

/-! ### Proposition 1.3: Infinitesimal Flexibility Implies Two AP-Classes -/

section InfinitesimalFlexAP

variable {V : Type*}

/-- The infinitesimal constant-angle relation $\infConstAngle$ on `G.edgeSet` for an
infinitesimal flex $\varphi$ of $(G, \rho)$. -/
private def InfConstAngleVec (v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (det2 v₁ v₂ ≠ 0 ∧
    ∃ α : ℝ, w₁ = α • EuclideanGeometry.planarRotationMotion v₁ ∧
      w₂ = α • EuclideanGeometry.planarRotationMotion v₂) ∨
  (∃ β : ℝ, β ≠ 0 ∧ v₁ = β • v₂ ∧ w₁ = β • w₂)

private theorem infConstAngleVec_neg_left {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} :
    InfConstAngleVec (-v₁) v₂ (-w₁) w₂ ↔ InfConstAngleVec v₁ v₂ w₁ w₂ := by
  constructor
  · rintro (⟨hdet, α, h1, h2⟩ | ⟨β, hβ, hv, hw⟩)
    · left
      refine ⟨by simpa [det2_neg_left] using hdet, α, ?_, h2⟩
      rw [planarRotationMotion_neg, smul_neg] at h1
      exact neg_inj.mp h1
    · right
      refine ⟨-β, neg_ne_zero.mpr hβ, ?_, ?_⟩
      · rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hv
      · rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hw
  · rintro (⟨hdet, α, h1, h2⟩ | ⟨β, hβ, hv, hw⟩)
    · left
      refine ⟨by rw [det2_neg_left]; exact neg_ne_zero.mpr hdet, α, ?_, h2⟩
      rw [planarRotationMotion_neg, smul_neg, h1]
    · right
      refine ⟨-β, neg_ne_zero.mpr hβ, ?_, ?_⟩
      · rw [neg_smul, hv]
      · rw [neg_smul, hw]

private theorem infConstAngleVec_neg_right {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} :
    InfConstAngleVec v₁ (-v₂) w₁ (-w₂) ↔ InfConstAngleVec v₁ v₂ w₁ w₂ := by
  constructor
  · rintro (⟨hdet, α, h1, h2⟩ | ⟨β, hβ, hv, hw⟩)
    · left
      refine ⟨by simpa [det2_neg_right] using hdet, α, h1, ?_⟩
      rw [planarRotationMotion_neg, smul_neg] at h2
      exact neg_inj.mp h2
    · right
      refine ⟨-β, neg_ne_zero.mpr hβ, ?_, ?_⟩
      · rw [smul_neg] at hv; rw [neg_smul]; exact hv
      · rw [smul_neg] at hw; rw [neg_smul]; exact hw
  · rintro (⟨hdet, α, h1, h2⟩ | ⟨β, hβ, hv, hw⟩)
    · left
      refine ⟨by rw [det2_neg_right]; exact neg_ne_zero.mpr hdet, α, h1, ?_⟩
      rw [planarRotationMotion_neg, smul_neg, h2]
    · right
      refine ⟨-β, neg_ne_zero.mpr hβ, ?_, ?_⟩
      · rw [smul_neg, neg_smul, neg_neg, hv]
      · rw [smul_neg, neg_smul, neg_neg, hw]

/-- Two edges $e_1, e_2 \in E_G$ are in relation $\infConstAngle$ (`InfConstAngleRel`) with respect
to $(G, \rho)$ and $\varphi$ if their infinitesimal angle change is zero (either their edge vectors
are linearly independent and share a common angular velocity $\alpha$, or they are nonzero scalar
multiples with matching displacement ratio $\beta \neq 0$). -/
@[nolint defsWithUnderscore]
def InfConstAngleRel (G : SimpleGraph V) (ρ φ : V → EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : G.edgeSet) : Prop :=
  Sym2.lift₂
    ⟨fun u v u' v' ↦ InfConstAngleVec (ρ u - ρ v) (ρ u' - ρ v') (φ u - φ v) (φ u' - φ v'),
      fun u v u' v' ↦ ⟨propext (by
          dsimp only
          have h1 : ρ v - ρ u = -(ρ u - ρ v) := by abel
          have h2 : φ v - φ u = -(φ u - φ v) := by abel
          rw [h1, h2]
          exact infConstAngleVec_neg_left.symm),
        propext (by
          dsimp only
          have h1 : ρ v' - ρ u' = -(ρ u' - ρ v') := by abel
          have h2 : φ v' - φ u' = -(φ u' - φ v') := by abel
          rw [h1, h2]
          exact infConstAngleVec_neg_right.symm)⟩⟩
    e₁.1 e₂.1

/-- Characterization of `InfConstAngleRel` on explicit edge endpoints `s(u, v)` and `s(u', v')`. -/
theorem infConstAngleRel_mk_iff {G : SimpleGraph V} {ρ φ : V → EuclideanSpace ℝ (Fin 2)}
    {u v u' v' : V} (huv : G.Adj u v) (hu'v' : G.Adj u' v') :
    InfConstAngleRel G ρ φ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      ⟨s(u', v'), G.mem_edgeSet.mpr hu'v'⟩ ↔
      (det2 (ρ u - ρ v) (ρ u' - ρ v') ≠ 0 ∧
        ∃ α : ℝ, φ u - φ v = α • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) ∧
          φ u' - φ v' = α • EuclideanGeometry.planarRotationMotion (ρ u' - ρ v')) ∨
      (∃ β : ℝ, β ≠ 0 ∧ ρ u - ρ v = β • (ρ u' - ρ v') ∧ φ u - φ v = β • (φ u' - φ v')) := by
  rfl

/-- For an infinitesimal flex $\varphi$ on a placement $\rho$, every edge $uv$ has a unique
angular velocity $\alpha$ with $\varphi(u) - \varphi(v) = \alpha R(\rho(u) - \rho(v))$. -/
private theorem exists_angVel_of_mem_infinitesimalFlexSubmodule {G : SimpleGraph V}
    {ρ φ : V → EuclideanSpace ℝ (Fin 2)} (hplace : IsPlacement G ρ)
    (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ) {u v : V} (huv : G.Adj u v) :
    ∃ α : ℝ, φ u - φ v = α • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) := by
  rw [isPlacement_def] at hplace
  rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hφ
  exact (inner_eq_zero_iff_exists_smul_rot (sub_ne_zero.mpr (hplace huv))).mp (hφ u v huv)

/-- On a placement $\rho$ with an infinitesimal flex $\varphi$, two edges are in `InfConstAngleRel`
iff they share the same angular velocity $\alpha$:
$\varphi(u) - \varphi(v) = \alpha R(\rho(u) - \rho(v))$ and
$\varphi(u') - \varphi(v') = \alpha R(\rho(u') - \rho(v'))$. -/
theorem infConstAngleRel_mk_iff_same_angVel {G : SimpleGraph V}
    {ρ φ : V → EuclideanSpace ℝ (Fin 2)} (hplace : IsPlacement G ρ)
    (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    {u v u' v' : V} (huv : G.Adj u v) (hu'v' : G.Adj u' v') :
    InfConstAngleRel G ρ φ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      ⟨s(u', v'), G.mem_edgeSet.mpr hu'v'⟩ ↔
      ∃ α : ℝ, φ u - φ v = α • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) ∧
        φ u' - φ v' = α • EuclideanGeometry.planarRotationMotion (ρ u' - ρ v') := by
  rw [infConstAngleRel_mk_iff huv hu'v']
  have hv1 : ρ u - ρ v ≠ 0 := sub_ne_zero.mpr ((isPlacement_def G ρ ▸ hplace) huv)
  have hv2 : ρ u' - ρ v' ≠ 0 := sub_ne_zero.mpr ((isPlacement_def G ρ ▸ hplace) hu'v')
  constructor
  · rintro (⟨_, α, h1, h2⟩ | ⟨β, _, hv, hw⟩)
    · exact ⟨α, h1, h2⟩
    · rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ hu'v' with ⟨α, hα⟩
      refine ⟨α, ?_, hα⟩
      rw [hw, hv, hα, planarRotationMotion_smul, smul_comm]
  · rintro ⟨α, h1, h2⟩
    by_cases hdet : det2 (ρ u - ρ v) (ρ u' - ρ v') = 0
    · right
      rcases (det2_eq_zero_iff_exists_smul hv2).mp hdet with ⟨β, hβ⟩
      have hβ_ne : β ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hβ; exact hv1 hβ
      refine ⟨β, hβ_ne, hβ, ?_⟩
      rw [h1, h2, hβ, planarRotationMotion_smul, smul_comm]
    · exact Or.inl ⟨hdet, α, h1, h2⟩

/-- `InfConstAngleRel G ρ φ` is an equivalence relation on `G.edgeSet` whenever $\rho$ is a
placement of $G$ and $\varphi$ is an infinitesimal flex of $(G, \rho)$. -/
theorem equivalence_infConstAngleRel {G : SimpleGraph V} {ρ φ : V → EuclideanSpace ℝ (Fin 2)}
    (hplace : IsPlacement G ρ) (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ) :
    Equivalence (InfConstAngleRel G ρ φ) where
  refl e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      rw [infConstAngleRel_mk_iff huv huv]
      right
      exact ⟨1, one_ne_zero, (one_smul ℝ _).symm, (one_smul ℝ _).symm⟩
  symm {e₁ e₂} h := by
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u v =>
      induction e₂ using Sym2.ind with
      | _ u' v' =>
        have huv : G.Adj u v := G.mem_edgeSet.mp he₁
        have hu'v' : G.Adj u' v' := G.mem_edgeSet.mp he₂
        rw [infConstAngleRel_mk_iff_same_angVel hplace hφ huv hu'v'] at h
        rw [infConstAngleRel_mk_iff_same_angVel hplace hφ hu'v' huv]
        rcases h with ⟨α, h1, h2⟩
        exact ⟨α, h2, h1⟩
  trans {e₁ e₂ e₃} h12 h23 := by
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    rcases e₃ with ⟨e₃, he₃⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        induction e₃ using Sym2.ind with
        | _ u₃ v₃ =>
          have h1 : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁
          have h2 : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
          have h3 : G.Adj u₃ v₃ := G.mem_edgeSet.mp he₃
          rw [infConstAngleRel_mk_iff_same_angVel hplace hφ h1 h2] at h12
          rw [infConstAngleRel_mk_iff_same_angVel hplace hφ h2 h3] at h23
          rw [infConstAngleRel_mk_iff_same_angVel hplace hφ h1 h3]
          rcases h12 with ⟨α₁, ha1, ha2⟩
          rcases h23 with ⟨α₂, hb2, hb3⟩
          have hRne : EuclideanGeometry.planarRotationMotion (ρ u₂ - ρ v₂) ≠ 0 := by
            intro h0
            exact sub_ne_zero.mpr ((isPlacement_def G ρ ▸ hplace) h2)
              ((planarRotationMotion_eq_zero_iff _).mp h0)
          have hα : α₁ = α₂ := by
            have hsub : (α₁ - α₂) • EuclideanGeometry.planarRotationMotion (ρ u₂ - ρ v₂) = 0 := by
              rw [sub_smul, ← ha2, ← hb2, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hRne)
          exact ⟨α₁, ha1, hα ▸ hb3⟩

/-- All edges of a non-degenerate 3-cycle are in `InfConstAngleRel`. -/
theorem triRel_le_infConstAngleRel {G : SimpleGraph V} {ρ φ : V → EuclideanSpace ℝ (Fin 2)}
    (hplace : IsPlacement G ρ) (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    (htri_nd : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w)
    {e₁ e₂ : G.edgeSet} (htri : TriRel G e₁ e₂) :
    InfConstAngleRel G ρ φ e₁ e₂ := by
  have hPair : ∀ {u v w : V} (h3 : IsThreeCycle G u v w),
      InfConstAngleRel G ρ φ
        ⟨s(u, v), G.mem_edgeSet.mpr ((isThreeCycle_def G u v w ▸ h3).1)⟩
        ⟨s(u, w), G.mem_edgeSet.mpr ((isThreeCycle_def G u v w ▸ h3).2.2.symm)⟩ := by
    intro u v w h3
    have hnd : det2 (ρ v - ρ u) (ρ w - ρ u) ≠ 0 :=
      isNonDegenerateTriangle_def ρ u v w ▸ htri_nd u v w h3
    rw [isThreeCycle_def] at h3
    rw [infConstAngleRel_mk_iff_same_angVel hplace hφ h3.1 h3.2.2.symm]
    rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h3.1 with ⟨α, hα⟩
    rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h3.2.2.symm with ⟨β, hβ⟩
    rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h3.2.1 with ⟨γ, hγ⟩
    have hsum_φ : (φ u - φ v) + (φ v - φ w) = φ u - φ w := by abel
    have hlin : (α - γ) • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) +
        (γ - β) • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) = 0 := by
      have h1 : φ v - φ w =
          γ • EuclideanGeometry.planarRotationMotion ((ρ u - ρ w) - (ρ u - ρ v)) := by
        have : ρ v - ρ w = (ρ u - ρ w) - (ρ u - ρ v) := by abel
        rw [← this]; exact hγ
      rw [planarRotationMotion_sub, smul_sub] at h1
      have h2 : α • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) +
          (γ • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) -
            γ • EuclideanGeometry.planarRotationMotion (ρ u - ρ v)) =
          β • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) := by
        rw [← hα, ← h1, ← hβ]; exact hsum_φ
      have h3' :
          (α - γ) • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) +
            (γ - β) • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) =
          (α • EuclideanGeometry.planarRotationMotion (ρ u - ρ v) +
            (γ • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) -
              γ • EuclideanGeometry.planarRotationMotion (ρ u - ρ v))) -
          β • EuclideanGeometry.planarRotationMotion (ρ u - ρ w) := by
        rw [sub_smul, sub_smul]; abel
      rw [h3', h2, sub_self]
    have hdet_uv_uw : det2 (ρ u - ρ v) (ρ u - ρ w) ≠ 0 := by
      have heq : det2 (ρ u - ρ v) (ρ u - ρ w) = det2 (ρ v - ρ u) (ρ w - ρ u) := by
        simp only [det2_def, PiLp.sub_apply]; ring
      rwa [heq]
    have hdet_R :
        det2 (EuclideanGeometry.planarRotationMotion (ρ u - ρ v))
          (EuclideanGeometry.planarRotationMotion (ρ u - ρ w)) ≠ 0 := by
      have heq : det2 (EuclideanGeometry.planarRotationMotion (ρ u - ρ v))
          (EuclideanGeometry.planarRotationMotion (ρ u - ρ w)) =
          det2 (ρ u - ρ v) (ρ u - ρ w) := by
        simp only [det2_def, EuclideanGeometry.planarRotationMotion_apply_zero,
          EuclideanGeometry.planarRotationMotion_apply_one]
        ring
      rwa [heq]
    have hαγ : α - γ = 0 := by
      have h0 := congrArg
        (fun x ↦ det2 x (EuclideanGeometry.planarRotationMotion (ρ u - ρ w))) hlin
      simp only [det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero,
        det2_zero_left] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdet_R
    have hγβ : γ - β = 0 := by
      have h0 := congrArg
        (fun x ↦ det2 (EuclideanGeometry.planarRotationMotion (ρ u - ρ v)) x) hlin
      simp only [det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add,
        det2_zero_right] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdet_R
    have hαβ : α = β := by linarith
    exact ⟨α, hα, hαβ ▸ hβ⟩
  rw [triRel_def] at htri
  rcases htri with ⟨u, v, w, h3, h1, h2⟩
  have h3' := isThreeCycle_def G u v w ▸ h3
  have heqv := equivalence_infConstAngleRel hplace hφ
  let euv : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h3'.1⟩
  let evw : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr h3'.2.1⟩
  let ewu : G.edgeSet := ⟨s(w, u), G.mem_edgeSet.mpr h3'.2.2⟩
  have huv_wu : InfConstAngleRel G ρ φ euv ewu := by
    have h := hPair h3
    have hsym : (⟨s(u, w), G.mem_edgeSet.mpr h3'.2.2.symm⟩ : G.edgeSet) = ewu :=
      Subtype.ext Sym2.eq_swap
    rwa [hsym] at h
  have hvw_uv : InfConstAngleRel G ρ φ evw euv := by
    have h3rot : IsThreeCycle G v w u := by
      rw [isThreeCycle_def]; exact ⟨h3'.2.1, h3'.2.2, h3'.1⟩
    have h := hPair h3rot
    have hsym : (⟨s(v, u), G.mem_edgeSet.mpr h3'.1.symm⟩ : G.edgeSet) = euv :=
      Subtype.ext Sym2.eq_swap
    rwa [hsym] at h
  have h1' : InfConstAngleRel G ρ φ e₁ euv := by
    rcases h1 with h | h | h
    · have : e₁ = euv := Subtype.ext h; rw [this]; exact heqv.refl _
    · have : e₁ = evw := Subtype.ext h; rw [this]; exact hvw_uv
    · have : e₁ = ewu := Subtype.ext h; rw [this]; exact heqv.symm huv_wu
  have h2' : InfConstAngleRel G ρ φ euv e₂ := by
    rcases h2 with h | h | h
    · have : e₂ = euv := Subtype.ext h; rw [this]; exact heqv.refl _
    · have : e₂ = evw := Subtype.ext h; rw [this]; exact heqv.symm hvw_uv
    · have : e₂ = ewu := Subtype.ext h; rw [this]; exact huv_wu
  exact heqv.trans h1' h2'

/-- Opposite edges of any 4-cycle are in `InfConstAngleRel` when every induced 4-cycle forms a
non-degenerate parallelogram and every 3-cycle forms a non-degenerate triangle. -/
theorem parRel_le_infConstAngleRel {G : SimpleGraph V} {ρ φ : V → EuclideanSpace ℝ (Fin 2)}
    (hplace : IsPlacement G ρ) (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    (hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z)
    (htri_nd : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w)
    {e₁ e₂ : G.edgeSet} (hrel : ParRel G e₁ e₂) :
    InfConstAngleRel G ρ φ e₁ e₂ := by
  refine parRel_le_of_triRel_and_induced (InfConstAngleRel G ρ φ)
    (equivalence_infConstAngleRel hplace hφ).trans
    (fun _ _ h ↦ triRel_le_infConstAngleRel hplace hφ htri_nd h) (fun {u v w z} hind ↦ ?_) hrel
  have h4' := isFourCycle_def G u v w z ▸ (isInducedFourCycle_def G u v w z ▸ hind).1
  have hndp : IsNonDegenerateParallelogram ρ u v w z := hpar u v w z hind
  have hndp_other : ρ w - ρ v = ρ z - ρ u := hndp.other_sides
  rw [isNonDegenerateParallelogram_def] at hndp
  rw [infConstAngleRel_mk_iff_same_angVel hplace hφ h4'.2.2.1 h4'.2.2.2.2.1]
  rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h4'.2.2.1.symm with
    ⟨α₁, hα₁⟩
  rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h4'.2.2.2.2.1 with
    ⟨α₂, hα₂⟩
  rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h4'.2.2.2.1.symm with
    ⟨β₁, hβ₁⟩
  rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ h4'.2.2.2.2.2 with
    ⟨β₂, hβ₂⟩
  have hcyc : (φ v - φ u) + (φ w - φ v) = (φ w - φ z) + (φ z - φ u) := by abel
  rw [hα₁, hβ₁, hα₂, hβ₂, ← hndp.1, hndp_other] at hcyc
  have hlin : (α₁ - α₂) • EuclideanGeometry.planarRotationMotion (ρ v - ρ u) +
      (β₁ - β₂) • EuclideanGeometry.planarRotationMotion (ρ z - ρ u) = 0 := by
    have h :
        (α₁ - α₂) • EuclideanGeometry.planarRotationMotion (ρ v - ρ u) +
          (β₁ - β₂) • EuclideanGeometry.planarRotationMotion (ρ z - ρ u) =
        (α₁ • EuclideanGeometry.planarRotationMotion (ρ v - ρ u) +
          β₁ • EuclideanGeometry.planarRotationMotion (ρ z - ρ u)) -
        (α₂ • EuclideanGeometry.planarRotationMotion (ρ v - ρ u) +
          β₂ • EuclideanGeometry.planarRotationMotion (ρ z - ρ u)) := by
      rw [sub_smul, sub_smul]; abel
    rw [h, hcyc, sub_self]
  have hdet_R :
      det2 (EuclideanGeometry.planarRotationMotion (ρ v - ρ u))
        (EuclideanGeometry.planarRotationMotion (ρ z - ρ u)) ≠ 0 := by
    have heq : det2 (EuclideanGeometry.planarRotationMotion (ρ v - ρ u))
        (EuclideanGeometry.planarRotationMotion (ρ z - ρ u)) =
        det2 (ρ v - ρ u) (ρ z - ρ u) := by
      simp only [det2_def, EuclideanGeometry.planarRotationMotion_apply_zero,
        EuclideanGeometry.planarRotationMotion_apply_one]
      ring
    rw [heq]; exact hndp.2
  have hαeq : α₁ = α₂ := by
    have h0 := congrArg
      (fun x ↦ det2 x (EuclideanGeometry.planarRotationMotion (ρ z - ρ u))) hlin
    simp only [det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero,
      det2_zero_left] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hdet_R)
  refine ⟨α₂, ?_, hα₂⟩
  have hneg1 : φ u - φ v = -(φ v - φ u) := by abel
  have hneg2 : ρ u - ρ v = -(ρ v - ρ u) := by abel
  rw [hneg1, hneg2, planarRotationMotion_neg, smul_neg, hα₁, hαeq]

/-- If a connected framework has a non-trivial infinitesimal flex $\varphi$, then
`InfConstAngleRel G ρ φ` has at least two equivalence classes. -/
theorem exists_not_infConstAngleRel_of_not_mem_trivial {G : SimpleGraph V} (hconn : G.Connected)
    {ρ φ : V → EuclideanSpace ℝ (Fin 2)} (hplace : IsPlacement G ρ)
    (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    (hnontriv : φ ∉ EuclideanGeometry.trivialFlexSubmodule ρ) :
    ∃ e₁ e₂ : G.edgeSet, ¬InfConstAngleRel G ρ φ e₁ e₂ := by
  by_contra hall
  push Not at hall
  have hne_edge : Nonempty G.edgeSet := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton V := ⟨fun u v ↦ by
      by_contra huv
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact huv rfl
      | cons hadj _ => exact hempty.false ⟨s(u, _), G.mem_edgeSet.mpr hadj⟩⟩
    apply hnontriv
    rw [mem_trivialFlexSubmodule_plane_iff]
    obtain ⟨u₀⟩ := hconn.nonempty
    exact ⟨0, φ u₀, fun v ↦ by rw [zero_smul, zero_add, Subsingleton.elim v u₀]⟩
  obtain ⟨e₀⟩ := hne_edge
  rcases e₀ with ⟨e₀_val, he₀⟩
  induction e₀_val using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeSet.mp he₀
    let e₀' : G.edgeSet := ⟨s(u₀, v₀), G.mem_edgeSet.mpr hadj₀⟩
    rcases exists_angVel_of_mem_infinitesimalFlexSubmodule hplace hφ hadj₀ with ⟨α, hα⟩
    have hedge : ∀ {a b : V}, G.Adj a b →
        φ a - φ b = α • EuclideanGeometry.planarRotationMotion (ρ a - ρ b) := by
      intro a b hab
      have hrel := hall e₀' ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
      rw [infConstAngleRel_mk_iff_same_angVel hplace hφ hadj₀ hab] at hrel
      rcases hrel with ⟨α', h1, h2⟩
      have hRne : EuclideanGeometry.planarRotationMotion (ρ u₀ - ρ v₀) ≠ 0 := by
        intro h0
        exact sub_ne_zero.mpr ((isPlacement_def G ρ ▸ hplace) hadj₀)
          ((planarRotationMotion_eq_zero_iff _).mp h0)
      have hαeq : α = α' := by
        have hsub : (α - α') • EuclideanGeometry.planarRotationMotion (ρ u₀ - ρ v₀) = 0 := by
          rw [sub_smul, ← hα, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hRne)
      exact hαeq ▸ h2
    have hwalk : ∀ {a b : V} (W : G.Walk a b),
        φ a - φ b = α • EuclideanGeometry.planarRotationMotion (ρ a - ρ b) := by
      intro a b W
      induction W with
      | nil => simp
      | @cons a c b hac W ih =>
        have h1 : φ a - φ b = (φ a - φ c) + (φ c - φ b) := by abel
        have h2 : ρ a - ρ b = (ρ a - ρ c) + (ρ c - ρ b) := by abel
        rw [h1, hedge hac, ih, h2, planarRotationMotion_add, smul_add]
    apply hnontriv
    rw [mem_trivialFlexSubmodule_plane_iff]
    refine ⟨α, φ u₀ - α • EuclideanGeometry.planarRotationMotion (ρ u₀), fun v ↦ ?_⟩
    obtain ⟨W⟩ := hconn v u₀
    have hdiff := hwalk W
    rw [planarRotationMotion_sub, smul_sub] at hdiff
    have h0 : φ v - (α • EuclideanGeometry.planarRotationMotion (ρ v) +
        (φ u₀ - α • EuclideanGeometry.planarRotationMotion (ρ u₀))) =
        (φ v - φ u₀) - (α • EuclideanGeometry.planarRotationMotion (ρ v) -
          α • EuclideanGeometry.planarRotationMotion (ρ u₀)) := by abel
    rw [hdiff, sub_self] at h0
    exact sub_eq_zero.mp h0

/-- If $(G, \rho)$ is an infinitesimally flexible framework on a connected graph (possibly
infinite) such that all induced 4-cycles form non-degenerate parallelograms and all 3-cycles form
non-degenerate triangles, then $G$ has at least two angle-preserving classes. -/
theorem prop_infFlexImpliesTwoAPclasses {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hplace : IsPlacement G ρ)
    (hinf : IsInfinitesimallyFlexible G ρ)
    (hpar : ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z)
    (htri : ∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) :
    Nontrivial (APClass G) := by
  rw [isInfinitesimallyFlexible_iff_exists] at hinf
  rcases hinf with ⟨φ, hφ_mem, hφ_nontriv⟩
  rcases exists_not_infConstAngleRel_of_not_mem_trivial hconn hplace hφ_mem hφ_nontriv with
    ⟨e₁, e₂, hnot⟩
  refine ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦ hnot ?_⟩⟩
  have hap : APRel G e₁ e₂ := apClassOf_eq_iff.mp heq
  exact APRel.le_of_equiv (equivalence_infConstAngleRel hplace hφ_mem)
    (fun _ _ ht ↦ triRel_le_infConstAngleRel hplace hφ_mem htri ht)
    (fun _ _ hp ↦ parRel_le_infConstAngleRel hplace hφ_mem hpar htri hp) hap

end InfinitesimalFlexAP

end Papers.arxiv_2305_01570
