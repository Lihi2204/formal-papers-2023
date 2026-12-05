module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2309_01928.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Vertex Bundle Projection, Fiber Polytopes, and Continuous Dependence (`arXiv:2309.01928v1`)

This module formalizes the first half of Section 3.2 (*The State Space -- Manifold View*) of
László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum
Mechanics* (`arXiv:2309.01928v1`):

1. **Canonical standard probability simplex $\Lambda$**: `probSimplex Θ` defined via
   `Convexity.StdSimplex ℝ Θ`, inheriting compactness, closedness, and convexity from `Mathlib` and
   `TauCeti` (`isClosed_probSimplex`, `isCompact_probSimplex`, `convex_probSimplex`,
   `isConvexPolyhedron_probSimplex`).
2. **Vertex bundle projection $D$ and fiber $D^{-1}(\vec{Z})$ (Lemma `\label{D-1_politop}`)**:
   `vertexProj`, `continuous_vertexProj`, `vertexProj_convexCombo`, `image_probSimplex_vertexProj`,
   `affineSolSpace`, `vertexFiber`, `isConvexPolyhedron_vertexFiber`, `convex_vertexFiber`,
   `isClosed_vertexFiber`, `isCompact_vertexFiber`, `vertexFiber_nonempty_iff`.
3. **Continuous dependence of $D^{-1}(\vec{Z})$ (Lemma `\label{D-1_folytonos}`)**:
   directional ray interpolation (`mem_vertexFiber_ray`, `infDist_vertexFiber_ray_le`,
   `tendsto_ray_vertexFiber_infDist_left`, `tendsto_ray_vertexFiber_infDist_right`) and topological
   upper/lower hemicontinuity and Hausdorff-distance limits (equations (43)–(44),
   `upperHemicontinuous_vertexFiber`, `lowerHemicontinuous_vertexFiber`,
   `tendsto_vertexFiber_infDist_left`, `tendsto_vertexFiber_infDist_right`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

section ProbSimplex

variable (Θ : Type*)

/-- The standard probability simplex $\Lambda \subseteq \mathbb{R}^{|\Theta|}$ backed by the
canonical `Convexity.StdSimplex ℝ Θ` carrier. -/
def probSimplex : Set (Θ → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ Θ ↦ ⇑t.weights)

variable {Θ}

@[simp, grind =]
lemma mem_probSimplex_iff [Fintype Θ] {lam : Θ → ℝ} :
    lam ∈ probSimplex Θ ↔ (∀ ϑ : Θ, 0 ≤ lam ϑ) ∧ ∑ ϑ : Θ, lam ϑ = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a point in the probability simplex $\Lambda$ is bounded above by $1$. -/
lemma probSimplex_le_one [Finite Θ] {lam : Θ → ℝ} (h : lam ∈ probSimplex Θ) (ϑ : Θ) :
    lam ϑ ≤ 1 := by
  have _ : Fintype Θ := Fintype.ofFinite Θ
  rw [mem_probSimplex_iff] at h
  rw [← h.2]
  exact Finset.single_le_sum (fun ϑ' _ ↦ h.1 ϑ') (Finset.mem_univ ϑ)

variable (Θ)

/-- The probability simplex $\Lambda$ is contained in the unit hypercube $[0, 1]^\Theta$. -/
lemma probSimplex_subset_Icc [Finite Θ] :
    probSimplex Θ ⊆ Set.Icc 0 1 := by
  have _ : Fintype Θ := Fintype.ofFinite Θ
  exact fun _ hlam ↦ ⟨fun ϑ ↦ (mem_probSimplex_iff.1 hlam).1 ϑ, fun ϑ ↦ probSimplex_le_one hlam ϑ⟩

variable {Θ}

/-- The distance between any two points in $\Lambda$ is at most $1$ in the sup metric. -/
lemma dist_le_one_of_mem_probSimplex [Fintype Θ] {lam₁ lam₂ : Θ → ℝ}
    (h₁ : lam₁ ∈ probSimplex Θ) (h₂ : lam₂ ∈ probSimplex Θ) :
    dist lam₁ lam₂ ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro ϑ
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := mem_probSimplex_iff.1 h₁
  have h2 := mem_probSimplex_iff.1 h₂
  constructor <;>
    linarith [h1.1 ϑ, probSimplex_le_one h₁ ϑ, h2.1 ϑ, probSimplex_le_one h₂ ϑ]

private noncomputable def simplexCoordNegAffine (ϑ : Θ) : (Θ → ℝ) →ᴬ[ℝ] ℝ :=
  { toAffineMap :=
      { toFun := fun lam ↦ -lam ϑ
        linear :=
          { toFun := fun lam ↦ -lam ϑ
            map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun r x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
    cont := by fun_prop }

private noncomputable def simplexSumSubOneAffine [Fintype Θ] (c : ℝ) : (Θ → ℝ) →ᴬ[ℝ] ℝ :=
  { toAffineMap :=
      { toFun := fun lam ↦ c * (∑ ϑ : Θ, lam ϑ - 1)
        linear :=
          { toFun := fun lam ↦ c * ∑ ϑ : Θ, lam ϑ
            map_add' := fun x y ↦ by
              simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
            map_smul' := fun r x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
              ring }
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, Pi.add_apply, Finset.sum_add_distrib, LinearMap.coe_mk,
            AddHom.coe_mk]
          ring }
    cont := by fun_prop }

variable (Θ)

/-- The standard probability simplex $\Lambda$ is closed in $\mathbb{R}^{|\Theta|}$. -/
theorem isClosed_probSimplex [Finite Θ] : IsClosed (probSimplex Θ) :=
  (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ Θ).isClosed_range

/-- The standard probability simplex $\Lambda$ is compact in $\mathbb{R}^{|\Theta|}$. -/
theorem isCompact_probSimplex [Finite Θ] : IsCompact (probSimplex Θ) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous

/-- The standard probability simplex $\Lambda$ is convex. -/
theorem convex_probSimplex : Convex ℝ (probSimplex Θ) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Θ

/-- The standard probability simplex $\Lambda$ is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_probSimplex [Finite Θ] :
    TauCeti.IsConvexPolyhedron (probSimplex Θ) := by
  have _ : Fintype Θ := Fintype.ofFinite Θ
  let p1 := TauCeti.isConvexPolyhedron_setOf_forall (fun ϑ : Θ ↦ simplexCoordNegAffine ϑ)
  let p2 := TauCeti.isConvexPolyhedron_setOf_le (simplexSumSubOneAffine (Θ := Θ) 1)
  let p3 := TauCeti.isConvexPolyhedron_setOf_le (simplexSumSubOneAffine (Θ := Θ) (-1))
  have heq : probSimplex Θ =
      { lam : Θ → ℝ | ∀ ϑ : Θ, simplexCoordNegAffine ϑ lam ≤ 0 } ∩
      ({ lam : Θ → ℝ | simplexSumSubOneAffine (Θ := Θ) 1 lam ≤ 0 } ∩
       { lam : Θ → ℝ | simplexSumSubOneAffine (Θ := Θ) (-1) lam ≤ 0 }) := by
    ext lam
    simp only [mem_probSimplex_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      simplexCoordNegAffine, simplexSumSubOneAffine, ContinuousAffineMap.coe_mk,
      AffineMap.coe_mk]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨fun ϑ ↦ by linarith [h0 ϑ], by linarith, by linarith⟩
    · rintro ⟨h0, h1a, h1b⟩
      exact ⟨fun ϑ ↦ by linarith [h0 ϑ], by linarith⟩
  rw [heq]
  exact p1.inter (p2.inter p3)

end ProbSimplex

section SimplexAndBundle

variable {Θ ι : Type*} [Fintype Θ]

/-- The bundle projection
$D(\vec{\lambda}) = \sum_{\vartheta \in \Theta} \lambda_\vartheta \vec{w}_\vartheta$
mapping vertex weights $\vec{\lambda} \in \mathbb{R}^{|\Theta|}$ to a vector in
$\mathbb{R}^\iota$. -/
def vertexProj (w : Θ → (ι → ℝ)) (lam : Θ → ℝ) : ι → ℝ :=
  fun i ↦ ∑ ϑ : Θ, lam ϑ * w ϑ i

lemma vertexProj_def (w : Θ → (ι → ℝ)) (lam : Θ → ℝ) :
    vertexProj w lam = fun i ↦ ∑ ϑ : Θ, lam ϑ * w ϑ i := rfl

@[simp, grind =]
lemma vertexProj_apply (w : Θ → (ι → ℝ)) (lam : Θ → ℝ) (i : ι) :
    vertexProj w lam i = ∑ ϑ : Θ, lam ϑ * w ϑ i := rfl

/-- The bundle projection $D(\vec{\lambda})$ expressed as the vector sum
$\sum_{\vartheta \in \Theta} \lambda_\vartheta \vec{w}_\vartheta$. -/
lemma vertexProj_eq_sum_smul (w : Θ → (ι → ℝ)) (lam : Θ → ℝ) :
    vertexProj w lam = ∑ ϑ : Θ, lam ϑ • w ϑ := by
  ext i; simp [vertexProj]

@[simp]
lemma vertexProj_zero (w : Θ → (ι → ℝ)) : vertexProj w 0 = 0 := by
  ext i; simp [vertexProj]

lemma vertexProj_add (w : Θ → (ι → ℝ)) (lam₁ lam₂ : Θ → ℝ) :
    vertexProj w (lam₁ + lam₂) = vertexProj w lam₁ + vertexProj w lam₂ := by
  ext i; simp [vertexProj, add_mul, Finset.sum_add_distrib]

lemma vertexProj_sub (w : Θ → (ι → ℝ)) (lam₁ lam₂ : Θ → ℝ) :
    vertexProj w (lam₁ - lam₂) = vertexProj w lam₁ - vertexProj w lam₂ := by
  ext i; simp [vertexProj, sub_mul, Finset.sum_sub_distrib]

lemma vertexProj_smul (w : Θ → (ι → ℝ)) (c : ℝ) (lam : Θ → ℝ) :
    vertexProj w (c • lam) = c • vertexProj w lam := by
  ext i; simp [vertexProj, mul_assoc, Finset.mul_sum]

/-- The bundle projection $D$ preserves linear and convex combinations of vertex weight vectors. -/
theorem vertexProj_convexCombo (w : Θ → (ι → ℝ)) (lam₁ lam₂ : Θ → ℝ) (a b : ℝ) :
    vertexProj w (a • lam₁ + b • lam₂) = a • vertexProj w lam₁ + b • vertexProj w lam₂ := by
  rw [vertexProj_add, vertexProj_smul, vertexProj_smul]

/-- The bundle projection $D : \mathbb{R}^{|\Theta|} \to \mathbb{R}^\iota$ is continuous. -/
theorem continuous_vertexProj (w : Θ → (ι → ℝ)) :
    Continuous (vertexProj w) := by
  unfold vertexProj; fun_prop

/-- The image $D(\Lambda)$ of the standard probability simplex under $D$ is the convex hull of
the vertex family $\{\vec{w}_\vartheta\}_{\vartheta \in \Theta}$. -/
theorem image_probSimplex_vertexProj (w : Θ → (ι → ℝ)) :
    vertexProj w '' probSimplex Θ = convexHull ℝ (Set.range w) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨lam, hlam, rfl⟩
    obtain ⟨h_nonneg, h_sum⟩ := mem_probSimplex_iff.1 hlam
    rw [vertexProj_eq_sum_smul, ← Finset.centerMass_eq_of_sum_1 _ _ h_sum]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun ϑ _ ↦ h_nonneg ϑ)
      (by linarith) (fun ϑ _ ↦ Set.mem_range_self ϑ)
  · rintro _ ⟨ϑ₀, rfl⟩
    refine ⟨Pi.single ϑ₀ 1, mem_probSimplex_iff.2 ⟨fun ϑ ↦ by
        by_cases h : ϑ = ϑ₀ <;> simp [h], by simp⟩, ?_⟩
    ext i
    simp only [vertexProj_apply]
    rw [Finset.sum_eq_single ϑ₀]
    · simp
    · intro ϑ _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ ϑ₀)).elim
  · rintro _ ⟨lam₁, h₁, rfl⟩ _ ⟨lam₂, h₂, rfl⟩ a b ha hb hab
    exact ⟨a • lam₁ + b • lam₂, convex_probSimplex Θ h₁ h₂ ha hb hab,
      vertexProj_convexCombo w lam₁ lam₂ a b⟩

/-- The affine solution space
$\mathfrak{a}_{\vec{Z}} = \{ \vec{\lambda} \in \mathbb{R}^{|\Theta|} \mid
D(\vec{\lambda}) = \vec{Z} \}$ of solutions to equations (41)–(42). -/
def affineSolSpace (w : Θ → (ι → ℝ)) (Z : ι → ℝ) : Set (Θ → ℝ) :=
  { lam | vertexProj w lam = Z }

@[simp, grind =]
lemma mem_affineSolSpace_iff {w : Θ → (ι → ℝ)} {Z : ι → ℝ} {lam : Θ → ℝ} :
    lam ∈ affineSolSpace w Z ↔ vertexProj w lam = Z := Iff.rfl

/-- The affine solution space $\mathfrak{a}_{\vec{Z}}$ is closed. -/
theorem isClosed_affineSolSpace (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    IsClosed (affineSolSpace w Z) :=
  isClosed_eq (continuous_vertexProj w) continuous_const

/-- The affine solution space $\mathfrak{a}_{\vec{Z}}$ is convex. -/
theorem convex_affineSolSpace (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    Convex ℝ (affineSolSpace w Z) := by
  intro x hx y hy a b _ _ hab
  rw [mem_affineSolSpace_iff] at hx hy ⊢
  rw [vertexProj_convexCombo, hx, hy, ← add_smul, hab, one_smul]

private noncomputable def affineSolCoordAffine (w : Θ → (ι → ℝ)) (Z : ι → ℝ)
    (i : ι) (c : ℝ) : (Θ → ℝ) →ᴬ[ℝ] ℝ :=
  let L : (Θ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun lam ↦ c * vertexProj w lam i
      map_add' := fun x y ↦ by rw [vertexProj_add, Pi.add_apply, mul_add]
      map_smul' := fun r x ↦ by
        rw [vertexProj_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  { toAffineMap :=
      { toFun := fun lam ↦ c * (vertexProj w lam i - Z i)
        linear := L
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, L, vertexProj_add, Pi.add_apply]
          ring }
    cont := by unfold vertexProj; fun_prop }

/-- For finite $\iota$, the affine solution space $\mathfrak{a}_{\vec{Z}}$ is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_affineSolSpace [Finite ι] (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (affineSolSpace w Z) := by
  let p1 := TauCeti.isConvexPolyhedron_setOf_forall (fun i : ι ↦ affineSolCoordAffine w Z i 1)
  let p2 := TauCeti.isConvexPolyhedron_setOf_forall (fun i : ι ↦ affineSolCoordAffine w Z i (-1))
  have heq : affineSolSpace w Z =
      { lam : Θ → ℝ | ∀ i : ι, affineSolCoordAffine w Z i 1 lam ≤ 0 } ∩
      { lam : Θ → ℝ | ∀ i : ι, affineSolCoordAffine w Z i (-1) lam ≤ 0 } := by
    ext lam
    simp only [mem_affineSolSpace_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      affineSolCoordAffine, ContinuousAffineMap.coe_mk, AffineMap.coe_mk]
    constructor
    · intro h; rw [h]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · rintro ⟨h1, h2⟩; ext i; linarith [h1 i, h2 i]
  rw [heq]
  exact p1.inter p2

/-- The fiber $D^{-1}(\vec{Z}) = \Lambda \cap \mathfrak{a}_{\vec{Z}}$ of probability weights on
$\Theta$ whose convex combination of vertices equals $\vec{Z}$. -/
def vertexFiber (w : Θ → (ι → ℝ)) (Z : ι → ℝ) : Set (Θ → ℝ) :=
  probSimplex Θ ∩ affineSolSpace w Z

lemma vertexFiber_eq_inter_affineSolSpace (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    vertexFiber w Z = probSimplex Θ ∩ affineSolSpace w Z := rfl

@[simp, grind =]
lemma mem_vertexFiber_iff {w : Θ → (ι → ℝ)} {Z : ι → ℝ} {lam : Θ → ℝ} :
    lam ∈ vertexFiber w Z ↔ lam ∈ probSimplex Θ ∧ vertexProj w lam = Z := Iff.rfl

/-- **Lemma**: For finite $\iota$, the fiber
$D^{-1}(\vec{Z}) = \Lambda \cap \mathfrak{a}_{\vec{Z}}$ is a `TauCeti.IsConvexPolyhedron`
contained in the compact simplex $\Lambda$. -/
theorem isConvexPolyhedron_vertexFiber [Finite ι] (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (vertexFiber w Z) :=
  (isConvexPolyhedron_probSimplex Θ).inter (isConvexPolyhedron_affineSolSpace w Z)

/-- The fiber $D^{-1}(\vec{Z})$ is contained in the standard probability simplex $\Lambda$. -/
theorem vertexFiber_subset_probSimplex (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    vertexFiber w Z ⊆ probSimplex Θ :=
  Set.inter_subset_left

/-- The fiber $D^{-1}(\vec{Z}) = \Lambda \cap \mathfrak{a}_{\vec{Z}}$ is convex. -/
theorem convex_vertexFiber (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    Convex ℝ (vertexFiber w Z) :=
  (convex_probSimplex Θ).inter (convex_affineSolSpace w Z)

/-- The fiber $D^{-1}(\vec{Z}) = \Lambda \cap \mathfrak{a}_{\vec{Z}}$ is closed. -/
theorem isClosed_vertexFiber (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    IsClosed (vertexFiber w Z) :=
  (isClosed_probSimplex Θ).inter (isClosed_affineSolSpace w Z)

/-- The fiber $D^{-1}(\vec{Z}) = \Lambda \cap \mathfrak{a}_{\vec{Z}}$ is compact. -/
theorem isCompact_vertexFiber (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    IsCompact (vertexFiber w Z) :=
  (isCompact_probSimplex Θ).of_isClosed_subset (isClosed_vertexFiber w Z)
    (vertexFiber_subset_probSimplex w Z)

/-- The fiber $D^{-1}(\vec{Z})$ is nonempty if and only if $\vec{Z} \in D(\Lambda)$. -/
theorem vertexFiber_nonempty_iff_mem_image (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    (vertexFiber w Z).Nonempty ↔ Z ∈ vertexProj w '' probSimplex Θ := by
  simp [vertexFiber, Set.Nonempty, Set.mem_image]

/-- The fiber $D^{-1}(\vec{Z})$ is nonempty iff $\vec{Z} \in \mathrm{conv}(\mathrm{range}\, w)$. -/
theorem vertexFiber_nonempty_iff (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    (vertexFiber w Z).Nonempty ↔ Z ∈ convexHull ℝ (Set.range w) := by
  rw [vertexFiber_nonempty_iff_mem_image, image_probSimplex_vertexProj]

/-- Convex interpolation between $\vec{\lambda} \in D^{-1}(\vec{Z})$ and
$\vec{\lambda}' \in D^{-1}(\vec{Z} - \Delta\vec{Z})$ produces a point
$(1 - t)\vec{\lambda} + t\vec{\lambda}' \in D^{-1}(\vec{Z} - t\Delta\vec{Z})$ for $t \in [0, 1]$. -/
theorem mem_vertexFiber_ray (w : Θ → (ι → ℝ)) {Z dZ : ι → ℝ}
    {lam lam' : Θ → ℝ} (hlam : lam ∈ vertexFiber w Z)
    (hlam' : lam' ∈ vertexFiber w (Z - dZ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • lam + t • lam' ∈ vertexFiber w (Z - t • dZ) := by
  refine ⟨convex_probSimplex Θ hlam.1 hlam'.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
  change vertexProj w ((1 - t) • lam + t • lam') = Z - t • dZ
  rw [vertexProj_convexCombo, hlam.2, hlam'.2]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For $\vec{\lambda} \in D^{-1}(\vec{Z})$, $\vec{\lambda}' \in D^{-1}(\vec{Z} - \Delta\vec{Z})$,
and $t \in [0, 1]$, $\mathrm{infDist}(\vec{\lambda}, D^{-1}(\vec{Z} - t\Delta\vec{Z})) \le
t\,\mathrm{dist}(\vec{\lambda}', \vec{\lambda})$. -/
theorem infDist_vertexFiber_ray_le (w : Θ → (ι → ℝ)) {Z dZ : ι → ℝ}
    {lam lam' : Θ → ℝ} (hlam : lam ∈ vertexFiber w Z)
    (hlam' : lam' ∈ vertexFiber w (Z - dZ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist lam (vertexFiber w (Z - t • dZ)) ≤ t * dist lam' lam := by
  have hmem := mem_vertexFiber_ray w hlam hlam' ht
  calc
    Metric.infDist lam (vertexFiber w (Z - t • dZ))
      ≤ dist lam ((1 - t) • lam + t • lam') := Metric.infDist_le_dist_of_mem hmem
    _ = ‖lam - ((1 - t) • lam + t • lam')‖ := dist_eq_norm _ _
    _ = ‖t • (lam - lam')‖ := by
      congr 1; ext ϑ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    _ = |t| * ‖lam - lam'‖ := norm_smul t (lam - lam')
    _ = t * dist lam' lam := by rw [abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm]

private lemma iSup_eq_zero_of_isEmpty {α : Sort*} [IsEmpty α] (g : α → ℝ) :
    (⨆ x : α, g x) = 0 := by
  rw [iSup, Set.range_eq_empty g, Real.sSup_empty]

private lemma biSup_nonneg_of_nonneg {α : Type*} (S : Set α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x ∈ S, f x ≤ c) :
    0 ≤ ⨆ x ∈ S, f x ∧ (⨆ x ∈ S, f x) ≤ c := by
  have h_inner_nonneg : ∀ x : α, 0 ≤ ⨆ (_ : x ∈ S), f x := fun x ↦ by
    by_cases hx : x ∈ S
    · have : Nonempty (x ∈ S) := ⟨hx⟩; simpa using hf x hx
    · have : IsEmpty (x ∈ S) := ⟨hx⟩; rw [iSup_eq_zero_of_isEmpty]
  have h_inner_le : ∀ x : α, (⨆ (_ : x ∈ S), f x) ≤ c := fun x ↦ by
    by_cases hx : x ∈ S
    · have : Nonempty (x ∈ S) := ⟨hx⟩; simpa using hle x hx
    · have : IsEmpty (x ∈ S) := ⟨hx⟩; rw [iSup_eq_zero_of_isEmpty]; exact hc
  have h_bdd : BddAbove (Set.range (fun x : α ↦ ⨆ (_ : x ∈ S), f x)) :=
    ⟨c, Set.forall_mem_range.2 h_inner_le⟩
  constructor
  · by_cases hα : Nonempty α
    · obtain ⟨x₀⟩ := hα; exact le_trans (h_inner_nonneg x₀) (le_ciSup h_bdd x₀)
    · have : IsEmpty α := not_nonempty_iff.1 hα; rw [iSup_eq_zero_of_isEmpty]
  · by_cases hα : Nonempty α
    · exact ciSup_le h_inner_le
    · have : IsEmpty α := not_nonempty_iff.1 hα; rw [iSup_eq_zero_of_isEmpty]; exact hc

/-- Ray continuity of the fiber $D^{-1}(\vec{Z})$ from the left (equation (45)). -/
theorem tendsto_ray_vertexFiber_infDist_left (w : Θ → (ι → ℝ)) {Z dZ : ι → ℝ}
    (hZ' : Z - dZ ∈ vertexProj w '' probSimplex Θ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ⨆ lam ∈ vertexFiber w Z, Metric.infDist lam (vertexFiber w (Z - t • dZ)))
      (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
  obtain ⟨lam', hlam'_prob, hlam'_proj⟩ := hZ'
  have hlam' : lam' ∈ vertexFiber w (Z - dZ) := ⟨hlam'_prob, hlam'_proj⟩
  have h_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (⨆ lam ∈ vertexFiber w Z, Metric.infDist lam (vertexFiber w (Z - t • dZ))) ∧
        (⨆ lam ∈ vertexFiber w Z, Metric.infDist lam (vertexFiber w (Z - t • dZ))) ≤ t :=
    fun t ht ↦ biSup_nonneg_of_nonneg (vertexFiber w Z)
      (fun lam ↦ Metric.infDist lam (vertexFiber w (Z - t • dZ)))
      (fun _ _ ↦ Metric.infDist_nonneg) ht.1
      (fun lam hlam ↦ le_trans (infDist_vertexFiber_ray_le w hlam hlam' ht)
        (mul_le_of_le_one_right ht.1 (dist_le_one_of_mem_probSimplex hlam'.1 hlam.1)))
  refine squeeze_zero' (g := fun t : ℝ ↦ t) ?_ ?_ continuous_id.continuousWithinAt
  · exact Filter.eventually_iff_exists_mem.2
      ⟨Set.Icc 0 1, self_mem_nhdsWithin, fun t ht ↦ (h_bound t ht).1⟩
  · exact Filter.eventually_iff_exists_mem.2
      ⟨Set.Icc 0 1, self_mem_nhdsWithin, fun t ht ↦ (h_bound t ht).2⟩

private lemma exists_pos_le_dist_vertexProj_of_isCompact [Fintype ι] (w : Θ → (ι → ℝ))
    (Z : ι → ℝ) {C : Set (Θ → ℝ)} (hC_compact : IsCompact C)
    (hC_ne_Z : ∀ μ ∈ C, vertexProj w μ ≠ Z) :
    ∃ δ > 0, ∀ μ ∈ C, δ ≤ dist (vertexProj w μ) Z := by
  by_cases hC_ne : C.Nonempty
  · obtain ⟨μ₀, hμ₀_C, hμ₀_min⟩ := hC_compact.exists_isMinOn hC_ne
      ((continuous_vertexProj w).dist continuous_const).continuousOn
    exact ⟨dist (vertexProj w μ₀) Z, dist_pos.2 (hC_ne_Z μ₀ hμ₀_C), fun μ hμ ↦ hμ₀_min hμ⟩
  · exact ⟨1, zero_lt_one, fun μ hμ ↦ (hC_ne ⟨μ, hμ⟩).elim⟩

/-- Upper hemicontinuity of the vertex fiber $D^{-1}(\vec{Z})$. -/
theorem upperHemicontinuous_vertexFiber [Fintype ι] (w : Θ → (ι → ℝ))
    (Z : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z' ∈ vertexProj w '' probSimplex Θ, dist Z' Z < δ →
      ∀ lam' ∈ vertexFiber w Z', Metric.infDist lam' (vertexFiber w Z) < ε := by
  let K : Set (Θ → ℝ) :=
    probSimplex Θ ∩ { lam' | ε ≤ Metric.infDist lam' (vertexFiber w Z) }
  have hK_closed : IsClosed K :=
    (isClosed_probSimplex Θ).inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt (vertexFiber w Z)))
  have hK_compact : IsCompact K :=
    (isCompact_probSimplex Θ).of_isClosed_subset hK_closed Set.inter_subset_left
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_dist_vertexProj_of_isCompact w Z hK_compact
    (fun lam₀ hlam₀ h_eq ↦ by
      have h_zero : Metric.infDist lam₀ (vertexFiber w Z) = 0 :=
        Metric.infDist_zero_of_mem ⟨hlam₀.1, h_eq⟩
      have h_ge : ε ≤ Metric.infDist lam₀ (vertexFiber w Z) := hlam₀.2
      linarith)
  refine ⟨δ, hδ_pos, fun Z' _ hZ' lam' hlam' ↦ ?_⟩
  by_contra h_not_lt
  push Not at h_not_lt
  have h_le : δ ≤ dist (vertexProj w lam') Z := hδ lam' ⟨hlam'.1, h_not_lt⟩
  rw [hlam'.2] at h_le
  linarith

/-- Ray continuity of the fiber $D^{-1}(\vec{Z})$ from the right (equation (46)). -/
theorem tendsto_ray_vertexFiber_infDist_right [Finite ι] (w : Θ → (ι → ℝ)) (Z dZ : ι → ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ ⨆ lam ∈ vertexFiber w (Z - t • dZ), Metric.infDist lam (vertexFiber w Z))
      (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := upperHemicontinuous_vertexFiber w Z (half_pos hε)
  have h_cont : Continuous (fun t : ℝ ↦ Z - t • dZ) := by fun_prop
  have h_tendsto : Filter.Tendsto (fun t : ℝ ↦ Z - t • dZ) (nhds 0) (nhds Z) := by
    simpa using h_cont.tendsto 0
  have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Icc 0 1), dist (Z - t • dZ) Z < δ :=
    nhdsWithin_le_nhds (Metric.tendsto_nhds.1 h_tendsto δ hδ_pos)
  filter_upwards [h_ev] with t ht
  have h_bounds := biSup_nonneg_of_nonneg (vertexFiber w (Z - t • dZ))
    (fun lam ↦ Metric.infDist lam (vertexFiber w Z))
    (fun _ _ ↦ Metric.infDist_nonneg) (le_of_lt (half_pos hε))
    (fun lam hlam ↦ le_of_lt (hδ (Z - t • dZ) ⟨lam, hlam.1, hlam.2⟩ ht lam hlam))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_bounds.1]
  linarith [h_bounds.2]

private def sqDist (lam μ : Θ → ℝ) : ℝ :=
  ∑ ϑ : Θ, (μ ϑ - lam ϑ) ^ 2

private lemma continuous_sqDist (lam : Θ → ℝ) : Continuous (sqDist lam) := by
  unfold sqDist; fun_prop

private lemma sqDist_pos_of_ne {lam μ : Θ → ℝ} (hne : μ ≠ lam) : 0 < sqDist lam μ := by
  have h_exists : ∃ ϑ : Θ, μ ϑ ≠ lam ϑ := by
    by_contra h_all; push Not at h_all; exact hne (funext h_all)
  obtain ⟨ϑ₀, hϑ₀⟩ := h_exists
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.2 hϑ₀))
    (Finset.single_le_sum (fun ϑ _ ↦ sq_nonneg (μ ϑ - lam ϑ)) (Finset.mem_univ ϑ₀))

private lemma exists_pos_le_of_neg {α : Type*} [Finite α] (v : α → ℝ) :
    ∃ η > 0, ∀ ϑ : α, v ϑ < 0 → η ≤ -v ϑ := by
  have _ : Fintype α := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ η > 0, ∀ ϑ ∈ s, v ϑ < 0 → η ≤ -v ϑ from
    let ⟨η, hη, h⟩ := this Finset.univ
    ⟨η, hη, fun ϑ ↦ h ϑ (Finset.mem_univ ϑ)⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s _ ih =>
    rcases ih with ⟨η, hη, hs⟩
    by_cases ha : v a < 0
    · refine ⟨min (-v a) η, lt_min (neg_pos.2 ha) hη, fun ϑ hϑ hneg ↦ ?_⟩
      rcases Finset.mem_insert.1 hϑ with rfl | hϑs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hs ϑ hϑs hneg)
    · refine ⟨η, hη, fun ϑ hϑ hneg ↦ ?_⟩
      rcases Finset.mem_insert.1 hϑ with rfl | hϑs
      · exact (ha hneg).elim
      · exact hs ϑ hϑs hneg

private lemma exists_lt_sqDist_near_of_ne (w : Θ → (ι → ℝ)) {Z : ι → ℝ}
    {lam μ₀ : Θ → ℝ} (hlam : lam ∈ vertexFiber w Z) (hμ₀ : μ₀ ∈ vertexFiber w Z)
    (hne : μ₀ ≠ lam) :
    ∃ r > 0, ∀ μ ∈ probSimplex Θ, dist μ μ₀ < r →
      ∃ ν ∈ vertexFiber w (vertexProj w μ), sqDist lam ν < sqDist lam μ := by
  let v : Θ → ℝ := lam - μ₀
  have hv_abs : ∀ ϑ : Θ, |v ϑ| ≤ 1 := fun ϑ ↦ by
    have h_le : dist (lam ϑ) (μ₀ ϑ) ≤ dist lam μ₀ := dist_le_pi_dist lam μ₀ ϑ
    rw [Real.dist_eq] at h_le
    exact le_trans h_le (dist_le_one_of_mem_probSimplex hlam.1 hμ₀.1)
  have hv_sum : ∑ ϑ : Θ, v ϑ = 0 := by
    simp [v, Finset.sum_sub_distrib, (mem_probSimplex_iff.1 hlam.1).2,
      (mem_probSimplex_iff.1 hμ₀.1).2]
  have hv_proj : vertexProj w v = 0 := by
    rw [vertexProj_sub, hlam.2, hμ₀.2, sub_self]
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_le_of_neg v
  let S : ℝ := sqDist lam μ₀
  have hS_pos : 0 < S := sqDist_pos_of_ne hne
  let C : ℝ := (Fintype.card Θ : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  let t : ℝ := min 1 (η / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hη_pos)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_eta : t ≤ η / 2 := min_le_right _ _
  let r : ℝ := min (η / 2) (S / (4 * C))
  have hr_pos : 0 < r := lt_min (half_pos hη_pos) (div_pos hS_pos (by positivity))
  refine ⟨r, hr_pos, fun μ hμ hdist ↦ ?_⟩
  let ν : Θ → ℝ := μ + t • v
  have hμ_simplex := mem_probSimplex_iff.1 hμ
  have hν_mem : ν ∈ vertexFiber w (vertexProj w μ) := by
    refine ⟨mem_probSimplex_iff.2 ⟨fun ϑ ↦ ?_, ?_⟩, ?_⟩
    · change 0 ≤ μ ϑ + t * v ϑ
      by_cases hv : 0 ≤ v ϑ
      · exact add_nonneg (hμ_simplex.1 ϑ) (mul_nonneg (le_of_lt ht_pos) hv)
      · push Not at hv
        have h1 : η ≤ -v ϑ := hη ϑ hv
        have h2 : -v ϑ ≤ μ₀ ϑ := by dsimp [v]; linarith [(mem_probSimplex_iff.1 hlam.1).1 ϑ]
        have h3 : dist (μ ϑ) (μ₀ ϑ) < η / 2 :=
          lt_of_le_of_lt (dist_le_pi_dist μ μ₀ ϑ) (lt_of_lt_of_le hdist (min_le_left _ _))
        rw [Real.dist_eq, abs_sub_lt_iff] at h3
        have h5 : -1 ≤ v ϑ := (abs_le.1 (hv_abs ϑ)).1
        have h6 : -t ≤ t * v ϑ := by nlinarith
        linarith [h3.2]
    · simp only [ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hμ_simplex.2, hv_sum, mul_zero, add_zero]
    · change vertexProj w (μ + t • v) = vertexProj w μ
      rw [vertexProj_add, vertexProj_smul, hv_proj, smul_zero, add_zero]
  refine ⟨ν, hν_mem, ?_⟩
  have h_diff : sqDist lam ν - sqDist lam μ =
      (∑ ϑ : Θ, 2 * t * (v ϑ * (μ ϑ - μ₀ ϑ))) - t * (2 - t) * S := by
    dsimp [sqDist, S, ν, v]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ϑ _ ↦ by ring)
  have h_term_le : ∀ ϑ : Θ, 2 * t * (v ϑ * (μ ϑ - μ₀ ϑ)) ≤ 2 * t * dist μ μ₀ := fun ϑ ↦ by
    have h_prod : v ϑ * (μ ϑ - μ₀ ϑ) ≤ dist μ μ₀ := by
      calc
        v ϑ * (μ ϑ - μ₀ ϑ) ≤ |v ϑ * (μ ϑ - μ₀ ϑ)| := le_abs_self _
        _ = |v ϑ| * |μ ϑ - μ₀ ϑ| := abs_mul _ _
        _ ≤ 1 * dist μ μ₀ :=
          mul_le_mul (hv_abs ϑ) (dist_le_pi_dist μ μ₀ ϑ) (abs_nonneg _) zero_le_one
        _ = dist μ μ₀ := one_mul _
    nlinarith
  have h_card_le : (Fintype.card Θ : ℝ) ≤ C := by dsimp [C]; linarith
  have h_dist_le : dist μ μ₀ ≤ S / (4 * C) := le_trans (le_of_lt hdist) (min_le_right _ _)
  have h_sum_le : (∑ ϑ : Θ, 2 * t * (v ϑ * (μ ϑ - μ₀ ϑ))) ≤ t * (S / 2) := by
    calc
      (∑ ϑ : Θ, 2 * t * (v ϑ * (μ ϑ - μ₀ ϑ)))
        ≤ ∑ _ϑ : Θ, 2 * t * dist μ μ₀ := Finset.sum_le_sum (fun ϑ _ ↦ h_term_le ϑ)
      _ = (Fintype.card Θ : ℝ) * (2 * t * dist μ μ₀) := by simp
      _ ≤ C * (2 * t * (S / (4 * C))) :=
        mul_le_mul h_card_le (mul_le_mul_of_nonneg_left h_dist_le (by positivity))
          (by positivity) (le_of_lt hC_pos)
      _ = t * (S / 2) := by field_simp [ne_of_gt hC_pos]; ring
  have h_ts_pos : 0 < t * S := mul_pos ht_pos hS_pos
  have h_rhs_ge : t * S ≤ t * (2 - t) * S := by
    have h1 : 1 * (t * S) ≤ (2 - t) * (t * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h_ts_pos)
    linarith
  linarith

private lemma pointwise_lowerHemicontinuous_vertexFiber [Fintype ι] (w : Θ → (ι → ℝ))
    {Z : ι → ℝ} {lam : Θ → ℝ} (hlam : lam ∈ vertexFiber w Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z' ∈ vertexProj w '' probSimplex Θ, dist Z' Z < δ →
      Metric.infDist lam (vertexFiber w Z') < ε := by
  let M : Set (Θ → ℝ) :=
    { μ ∈ probSimplex Θ | ∀ ν ∈ vertexFiber w (vertexProj w μ), sqDist lam μ ≤ sqDist lam ν }
  let K : Set (Θ → ℝ) := probSimplex Θ ∩ { μ | ε ≤ dist μ lam }
  let C : Set (Θ → ℝ) := closure M ∩ K
  have hK_closed : IsClosed K :=
    (isClosed_probSimplex Θ).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_compact : IsCompact K :=
    (isCompact_probSimplex Θ).of_isClosed_subset hK_closed Set.inter_subset_left
  have hC_compact : IsCompact C := hK_compact.inter_left isClosed_closure
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_dist_vertexProj_of_isCompact w Z hC_compact
    (fun μ₀ hμ₀ h_eq ↦ by
      have hμ₀_ne : μ₀ ≠ lam := fun h_same ↦ by
        have h_ge : ε ≤ dist μ₀ lam := hμ₀.2.2
        rw [h_same, dist_self] at h_ge; linarith
      obtain ⟨r, hr_pos, hr⟩ := exists_lt_sqDist_near_of_ne w hlam ⟨hμ₀.2.1, h_eq⟩ hμ₀_ne
      obtain ⟨μ, hμ_M, hμ_dist⟩ := Metric.mem_closure_iff.1 hμ₀.1 r hr_pos
      rw [dist_comm] at hμ_dist
      obtain ⟨ν, hν_mem, hν_lt⟩ := hr μ hμ_M.1 hμ_dist
      exact not_le_of_gt hν_lt (hμ_M.2 ν hν_mem))
  refine ⟨δ, hδ_pos, fun Z' hZ' hdist ↦ ?_⟩
  have h_ne : (vertexFiber w Z').Nonempty := (vertexFiber_nonempty_iff_mem_image w Z').2 hZ'
  obtain ⟨μs, hμs_fiber, hμs_min⟩ :=
    (isCompact_vertexFiber w Z').exists_isMinOn h_ne (continuous_sqDist lam).continuousOn
  have hμs_M : μs ∈ M := ⟨hμs_fiber.1, fun ν hν ↦ hμs_min (hμs_fiber.2 ▸ hν)⟩
  have hμs_lt : dist μs lam < ε := by
    by_contra h_not_lt
    push Not at h_not_lt
    have h_le : δ ≤ dist (vertexProj w μs) Z :=
      hδ μs ⟨subset_closure hμs_M, hμs_fiber.1, h_not_lt⟩
    rw [hμs_fiber.2] at h_le; linarith
  calc
    Metric.infDist lam (vertexFiber w Z') ≤ dist lam μs := Metric.infDist_le_dist_of_mem hμs_fiber
    _ = dist μs lam := dist_comm _ _
    _ < ε := hμs_lt

private lemma exists_pos_le_finset {α : Type*} (t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ t, 0 < f x) : ∃ δ > 0, ∀ x ∈ t, δ ≤ f x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s _ ih =>
    have ha : 0 < f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨δ, hδ_pos, hδ⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min (f a) δ, lt_min ha hδ_pos, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hδ x hxs)

/-- Lower hemicontinuity of the vertex fiber $D^{-1}(\vec{Z})$. -/
theorem lowerHemicontinuous_vertexFiber [Fintype ι] (w : Θ → (ι → ℝ))
    (Z : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z' ∈ vertexProj w '' probSimplex Θ, dist Z' Z < δ →
      ∀ lam ∈ vertexFiber w Z, Metric.infDist lam (vertexFiber w Z') < ε := by
  have h_point : ∀ x : vertexFiber w Z,
      ∃ δ > 0, ∀ Z' ∈ vertexProj w '' probSimplex Θ, dist Z' Z < δ →
        Metric.infDist (x : Θ → ℝ) (vertexFiber w Z') < ε / 2 :=
    fun x ↦ pointwise_lowerHemicontinuous_vertexFiber w x.2 (half_pos hε)
  choose δf hδf_pos hδf using h_point
  have h_cover : vertexFiber w Z ⊆
      ⋃ x : vertexFiber w Z, Metric.ball (x : Θ → ℝ) (ε / 2) :=
    fun lam hlam ↦ Set.mem_iUnion.2 ⟨⟨lam, hlam⟩, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨t, ht_cover⟩ := (isCompact_vertexFiber w Z).elim_finite_subcover
    (fun x : vertexFiber w Z ↦ Metric.ball (x : Θ → ℝ) (ε / 2))
    (fun _ ↦ Metric.isOpen_ball) h_cover
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_le_finset t δf (fun x _ ↦ hδf_pos x)
  refine ⟨δ, hδ_pos, fun Z' hZ' hdist lam hlam ↦ ?_⟩
  have h_mem := ht_cover hlam
  simp only [Set.mem_iUnion, Metric.mem_ball] at h_mem
  obtain ⟨x, hx_t, hx_dist⟩ := h_mem
  have h_x_inf : Metric.infDist (x : Θ → ℝ) (vertexFiber w Z') < ε / 2 :=
    hδf x Z' hZ' (lt_of_lt_of_le hdist (hδ_le x hx_t))
  have h_lip : Metric.infDist lam (vertexFiber w Z') ≤
      Metric.infDist (x : Θ → ℝ) (vertexFiber w Z') + dist lam (x : Θ → ℝ) :=
    Metric.infDist_le_infDist_add_dist
  linarith

/-- **Lemma (`\label{D-1_folytonos}`, equation (43))**: As $\vec{Z}' \to \vec{Z}$ within
$D(\Lambda)$, $\sup_{\vec{\lambda} \in D^{-1}(\vec{Z})}
d(\vec{\lambda}, D^{-1}(\vec{Z}')) \to 0$. -/
theorem tendsto_vertexFiber_infDist_left [Finite ι] (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    Filter.Tendsto
      (fun Z' : ι → ℝ ↦ ⨆ lam ∈ vertexFiber w Z, Metric.infDist lam (vertexFiber w Z'))
      (nhdsWithin Z (vertexProj w '' probSimplex Θ)) (nhds 0) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := lowerHemicontinuous_vertexFiber w Z (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds Z hδ_pos] with Z' hdist hZ'
  have h_bounds := biSup_nonneg_of_nonneg (vertexFiber w Z)
    (fun lam ↦ Metric.infDist lam (vertexFiber w Z'))
    (fun _ _ ↦ Metric.infDist_nonneg) (le_of_lt (half_pos hε))
    (fun lam hlam ↦ le_of_lt (hδ Z' hZ' (Metric.mem_ball.1 hdist) lam hlam))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_bounds.1]
  linarith [h_bounds.2]

/-- **Lemma (`\label{D-1_folytonos}`, equation (44))**: As $\vec{Z}' \to \vec{Z}$ within
$D(\Lambda)$, $\sup_{\vec{\lambda}' \in D^{-1}(\vec{Z}')}
d(\vec{\lambda}', D^{-1}(\vec{Z})) \to 0$. -/
theorem tendsto_vertexFiber_infDist_right [Finite ι] (w : Θ → (ι → ℝ)) (Z : ι → ℝ) :
    Filter.Tendsto
      (fun Z' : ι → ℝ ↦ ⨆ lam' ∈ vertexFiber w Z', Metric.infDist lam' (vertexFiber w Z))
      (nhdsWithin Z (vertexProj w '' probSimplex Θ)) (nhds 0) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := upperHemicontinuous_vertexFiber w Z (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds Z hδ_pos] with Z' hdist hZ'
  have h_bounds := biSup_nonneg_of_nonneg (vertexFiber w Z')
    (fun lam' ↦ Metric.infDist lam' (vertexFiber w Z))
    (fun _ _ ↦ Metric.infDist_nonneg) (le_of_lt (half_pos hε))
    (fun lam' hlam' ↦ le_of_lt (hδ Z' hZ' (Metric.mem_ball.1 hdist) lam' hlam'))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_bounds.1]
  linarith [h_bounds.2]

end SimplexAndBundle

end Papers.arxiv_2309_01928
