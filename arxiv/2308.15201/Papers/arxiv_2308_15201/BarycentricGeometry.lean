module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Euclidean.PlanarTriangulation.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement

/-!
# Barycentric Geometry of Planar Triangles and Transversal Edge Directions

Formalization of planar triangle geometry, permutation indexing, global affine barycentric weights,
constant derivative weights, edge parameterizations, the 3D unit simplex map, and transversal edge
direction properties from Section 2 of L. L. Stachó's paper (arXiv:2308.15201).

## Main declarations

- `Papers.arxiv_2308_15201.det2`, `Papers.arxiv_2308_15201.det2_tri_ne_zero`:
  planar $2 \times 2$ determinant $\det[\mathbf{u}, \mathbf{v}] = \langle \mathrm{rot}_{90} u, v
  \rangle$ with skew-symmetry, bilinearity, and nonvanishing on nondegenerate triangle edges.
- `Papers.arxiv_2308_15201.S3`, `Papers.arxiv_2308_15201.S3Plus`,
  `Papers.arxiv_2308_15201.sum_s3`, `Papers.arxiv_2308_15201.sum_s3Plus`:
  exact 3-index permutation sets $S_3$ and $S_3^+$, bridges to `Equiv.Perm (Fin 3)`, and sum
  decompositions.
- `Papers.arxiv_2308_15201.otherTwo`, `Papers.arxiv_2308_15201.baryWeight`,
  `Papers.arxiv_2308_15201.derivWeight`:
  global affine barycentric weights $\lambda_i \colon \mathbb{R}^2 \to \mathbb{R}$ and constant
  Fréchet derivative weights $G_i = \lambda_i' \in \mathcal{L}(\mathbb{R}^2, \mathbb{R})$, vertex
  and difference evaluations, simplex membership characterizations, and affine reproduction.
- `Papers.arxiv_2308_15201.edgePoint`:
  affine edge parameterization $\mathbf{x}_t^k = t \mathbf{p}_i + (1 - t)\mathbf{p}_j$, barycentric
  and difference evaluations, face characterization, and frontier characterization.
- `Papers.arxiv_2308_15201.unitSimplex`, `Papers.arxiv_2308_15201.unitSimplexOpen`,
  `Papers.arxiv_2308_15201.unitSimplexEdge`, `Papers.arxiv_2308_15201.baryTriple`,
  `Papers.arxiv_2308_15201.derivWeight_surjective_sum_zero`:
  the 3D unit simplex $\Delta_3$, barycentric homeomorphism $\mathbf{x} \mapsto (\lambda_0,
  \lambda_1, \lambda_2)(\mathbf{x})$, and surjectivity of $u \mapsto (G_0 u, G_1 u, G_2 u)$
  onto the zero-sum plane.
- `Papers.arxiv_2308_15201.IsNotParallel`, `Papers.arxiv_2308_15201.IsTransversalEdgeDirs`:
  non-parallelism characterizations, transversal edge direction triples, nonvanishing of
  $G_k \mathbf{u}_k$, linear independence, and directional determination of linear functionals.
- `Papers.arxiv_2308_15201.stdPlanarTriangle`, `Papers.arxiv_2308_15201.stdEdgeDirs`:
  canonical nondegenerate reference triangle with vertices $(0,0), (1,0), (0,1)$ and transversal
  edge directions.

## Source correspondence

- `main.tex` (Section 2, lines `450–498`, `593–601`, `662–670`):
  - `det2`, `S3`, `S3Plus`, `baryWeight`, `derivWeight`: lines `454–498`.
  - Vertex, difference, and edge formulas `(2.7)` and `(2.9)`: lines `593–601`, `619–621`.
  - Unit simplex $\Delta_3$ and barycentric homeomorphism: lines `481–490`.
  - Surjectivity of $(G_0, G_1, G_2)$ onto $\{\sum \alpha_k = 0\}$ (Lemma 4.6): lines `1566–1569`.
  - Remark 2.4(c) and Remark 5.2(b, c): lines `569`, `2096–2109`.
  - Transversal edge directions $\mathbf{u}_k \not\parallel \mathbf{p}_i - \mathbf{p}_j$:
    lines `668–670`.

## Formalization Notes

None for the geometric preliminaries in this module.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Planar 2 x 2 Determinant -/

section PlanarDet

/-- The planar $2 \times 2$ determinant $\det[\mathbf{u}, \mathbf{v}] = u_0 v_1 - u_1 v_0$,
defined as $\langle \mathrm{rot}_{90} \mathbf{u}, \mathbf{v} \rangle$. -/
noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (PaperLib.EuclideanGeometry.rot90 u) v

/-- Definitional unfolding of `det2`. -/
theorem det2_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = inner ℝ (PaperLib.EuclideanGeometry.rot90 u) v := rfl

/-- Coordinate expansion of the planar $2 \times 2$ determinant. -/
theorem det2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = u 0 * v 1 - u 1 * v 0 :=
  PaperLib.EuclideanGeometry.inner_rot90_eq_det u v

/-- The planar determinant vanishes on equal vectors. -/
@[simp, grind =]
theorem det2_self (u : EuclideanSpace ℝ (Fin 2)) : det2 u u = 0 := by
  rw [det2_eq, mul_comm (u 0), sub_self]

/-- Skew-symmetry of the planar determinant. -/
theorem det2_skew (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = -det2 v u :=
  PaperLib.EuclideanGeometry.inner_rot90_comm u v

/-- Zero in the left argument of `det2`. -/
@[simp] theorem det2_zero_left (v : EuclideanSpace ℝ (Fin 2)) : det2 0 v = 0 := by simp [det2_eq]
/-- Zero in the right argument of `det2`. -/
@[simp] theorem det2_zero_right (u : EuclideanSpace ℝ (Fin 2)) : det2 u 0 = 0 := by simp [det2_eq]
/-- Negation in the left argument of `det2`. -/
@[simp] theorem det2_neg_left (u v : EuclideanSpace ℝ (Fin 2)) : det2 (-u) v = -det2 u v := by
  simp only [det2_eq, PiLp.neg_apply]; ring
/-- Negation in the right argument of `det2`. -/
@[simp] theorem det2_neg_right (u v : EuclideanSpace ℝ (Fin 2)) : det2 u (-v) = -det2 u v := by
  simp [det2_def]
/-- Left additivity of `det2`. -/
theorem det2_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_eq, PiLp.add_apply]; ring
/-- Right additivity of `det2`. -/
theorem det2_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by simp [det2_def, inner_add_right]
/-- Left subtraction linearity of `det2`. -/
theorem det2_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_eq, PiLp.sub_apply]; ring
/-- Right subtraction linearity of `det2`. -/
theorem det2_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by simp [det2_def, inner_sub_right]
/-- Left scalar linearity of `det2`. -/
theorem det2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (c • u) v = c * det2 u v := by
  simp only [det2_eq, PiLp.smul_apply, smul_eq_mul]; ring
/-- Right scalar linearity of `det2`. -/
theorem det2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u (c • v) = c * det2 u v := by simp [det2_def, real_inner_smul_right]

/-- Cyclic invariance of `det2 (p - q) (p - r)` under cycling `(p, q, r)`. -/
theorem det2_sub_cycle (p q r : EuclideanSpace ℝ (Fin 2)) :
    det2 (q - r) (q - p) = det2 (p - q) (p - r) := by
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Swapping the two subtracted vertices negates `det2 (p - q) (p - r)`. -/
theorem det2_sub_swap (p q r : EuclideanSpace ℝ (Fin 2)) :
    det2 (p - r) (p - q) = -det2 (p - q) (p - r) :=
  det2_skew (p - r) (p - q)

/-- Reversing the base point preserves `det2 (p - q) (p - r) = det2 (q - p) (r - p)`. -/
theorem det2_sub_eq_sub_rev (p q r : EuclideanSpace ℝ (Fin 2)) :
    det2 (p - q) (p - r) = det2 (q - p) (r - p) := by
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Characterization of `det2 u v = 0` via existence of a nontrivial linear dependence. -/
theorem det2_eq_zero_iff_exists_linear_dep (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = 0 ↔ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0 := by
  constructor
  · intro hdet
    rw [det2_eq] at hdet
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        ext c; fin_cases c <;> simp [hu0, hu1]
      · refine ⟨-v 1, u 1, Or.inr hu1, ?_⟩
        rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet
        ext c
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        · simp [hu0, hdet]
        · ring
    · refine ⟨-v 0, u 0, Or.inr hu0, ?_⟩
      ext c
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      · ring
      · linarith
  · rintro ⟨a, b, hab, heq⟩
    have h0 : a * u 0 + b * v 0 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    have h1 : a * u 1 + b * v 1 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
    rw [det2_eq]
    rcases hab with ha | hb
    · exact mul_left_cancel₀ ha (by linear_combination v 1 * h0 - v 0 * h1)
    · exact mul_left_cancel₀ hb (by linear_combination -u 1 * h0 + u 0 * h1)

/-- Two planar vectors have nonzero determinant iff they are linearly independent. -/
theorem det2_ne_zero_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  rw [ne_eq, det2_eq_zero_iff_exists_linear_dep, Fintype.linearIndependent_iff]
  constructor
  · intro hndep g hg
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    refine hndep ⟨g 0, g 1, ?_, by simpa [Fin.sum_univ_two] using hg⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro hli ⟨a, b, hab, heq⟩
    have hz := hli ![a, b] (by simpa [Fin.sum_univ_two] using heq)
    rcases hab with ha | hb
    · exact ha (by simpa using hz 0)
    · exact hb (by simpa using hz 1)

/-- Cramer's expansion in $\mathbb{R}^2$: for any `v w x : EuclideanSpace ℝ (Fin 2)`,
`det2 x w • v + det2 v x • w = det2 v w • x`. -/
theorem det2_cramer (v w x : EuclideanSpace ℝ (Fin 2)) :
    det2 x w • v + det2 v x • w = det2 v w • x := by
  ext c
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_eq] <;> ring

/-- For any nondegenerate triangle `T` and any three distinct indices `i, j, k : Fin 3`,
the edge determinant `det2 (T.points i - T.points j) (T.points i - T.points k)` is nonzero. -/
theorem det2_tri_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det2 (T.points i - T.points j) (T.points i - T.points k) ≠ 0 := by
  rw [det2_sub_eq_sub_rev, det2_ne_zero_iff_linearIndependent]
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points i).mp T.independent
  let f : Fin 2 → {m : Fin 3 // m ≠ i} := ![⟨j, hij.symm⟩, ⟨k, hik.symm⟩]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hjk (congrArg Subtype.val hab))
    · exact False.elim (hjk (congrArg Subtype.val hab).symm)
    · rfl
  have hcomp : ![T.points j - T.points i, T.points k - T.points i] =
      (fun m : {m : Fin 3 // m ≠ i} ↦ T.points m -ᵥ T.points i) ∘ f := by
    ext a c; fin_cases a <;> simp [f, vsub_eq_sub]
  rw [hcomp]
  exact hli.comp f hf

end PlanarDet

/-! ### 2. Exact 3-Element Permutations `S3` and `S3Plus` -/

section Permutations3

/-- The finite set of all 6 permutations `(l, m, n)` of `Fin 3` represented as distinct triples. -/
def S3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1)}

/-- The finite set of the 3 even (cyclic) permutations `(l, m, n)` of `Fin 3`. -/
def S3Plus : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 1, 2), (1, 2, 0), (2, 0, 1)}

/-- Definitional unfolding of `S3`. -/
theorem S3_def :
    S3 = {(0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1)} := rfl

/-- Definitional unfolding of `S3Plus`. -/
theorem S3Plus_def : S3Plus = {(0, 1, 2), (1, 2, 0), (2, 0, 1)} := rfl

/-- A triple `(l, m, n)` belongs to `S3` iff its three coordinates are pairwise distinct. -/
@[simp, grind =]
theorem mem_S3_iff {t : Fin 3 × Fin 3 × Fin 3} :
    t ∈ S3 ↔ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  rcases t with ⟨l, m, n⟩
  fin_cases l <;> fin_cases m <;> fin_cases n <;> decide

/-- A triple `(l, m, n)` belongs to `S3Plus` iff it is one of `(0,1,2), (1,2,0), (2,0,1)`. -/
@[simp, grind =]
theorem mem_S3Plus_iff {t : Fin 3 × Fin 3 × Fin 3} :
    t ∈ S3Plus ↔ t = (0, 1, 2) ∨ t = (1, 2, 0) ∨ t = (2, 0, 1) := by
  rcases t with ⟨l, m, n⟩
  fin_cases l <;> fin_cases m <;> fin_cases n <;> decide

/-- `S3` has cardinality 6. -/
theorem card_S3 : S3.card = 6 := by decide
/-- `S3Plus` has cardinality 3. -/
theorem card_S3Plus : S3Plus.card = 3 := by decide
/-- Every cyclic triple in `S3Plus` belongs to `S3`. -/
theorem S3Plus_subset_S3 : S3Plus ⊆ S3 := by decide

/-- `S3` equals the image of `Equiv.Perm (Fin 3)` under `σ ↦ (σ 0, σ 1, σ 2)`. -/
theorem S3_eq_image_perm :
    S3 = Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) := by
  ext ⟨l, m, n⟩
  simp only [mem_S3_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlm, hmn, hln⟩
    refine ⟨Equiv.ofBijective ![l, m, n] ?_, rfl⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨σ, hσ⟩
    have hl : σ 0 = l := congrArg Prod.fst hσ
    have hm : σ 1 = m := congrArg (fun p ↦ p.2.1) hσ
    have hn : σ 2 = n := congrArg (fun p ↦ p.2.2) hσ
    exact ⟨hl ▸ hm ▸ σ.injective.ne (by decide), hm ▸ hn ▸ σ.injective.ne (by decide),
      hl ▸ hn ▸ σ.injective.ne (by decide)⟩

private lemma perm_tuple_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) := by
  intro σ τ h; apply Equiv.ext; intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg (fun p ↦ p.2.1) h
  · exact congrArg (fun p ↦ p.2.2) h

/-- `S3Plus` equals the image of the even permutations `{σ ∈ Perm (Fin 3) | sign σ = 1}`. -/
theorem S3Plus_eq_image_even_perm :
    S3Plus = (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1)).image
      (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) := by
  ext ⟨l, m, n⟩
  simp only [mem_S3Plus_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h | h)
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
      exact ⟨1, Equiv.Perm.sign_one, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
      exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [Equiv.Perm.sign_mul], by decide⟩
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
      exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by simp [Equiv.Perm.sign_mul], by decide⟩
  · rintro ⟨σ, hsign, hσ⟩
    have hl : σ 0 = l := congrArg Prod.fst hσ
    have hm : σ 1 = m := congrArg (fun p ↦ p.2.1) hσ
    have hn : σ 2 = n := congrArg (fun p ↦ p.2.2) hσ
    have hne : l ≠ m ∧ m ≠ n ∧ l ≠ n := mem_S3_iff.mp
      (by rw [S3_eq_image_perm]; exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ⟩)
    fin_cases l <;> fin_cases m <;> fin_cases n
    all_goals first
      | (exfalso; exact hne.1 rfl) | (exfalso; exact hne.2.1 rfl) | (exfalso; exact hne.2.2 rfl)
      | (left; rfl) | (right; left; rfl) | (right; right; rfl)
      | (exfalso
         have hswap : ∀ τ : Equiv.Perm (Fin 3),
             σ = τ ↔ σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 := fun τ ↦
           ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
            fun ⟨h0, h1, h2⟩ ↦ perm_tuple_injective (Prod.ext h0 (Prod.ext h1 h2))⟩
         have hσ_eq : σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
           simp only [hswap, hl, hm, hn]; decide
         rcases hσ_eq with rfl | rfl | rfl <;> simp at hsign)

/-- Sum of `F l m n` over all 6 triples `(l, m, n) ∈ S3`. -/
def sum_s3 {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) : M :=
  ∑ t ∈ S3, F t.1 t.2.1 t.2.2

/-- Sum of `F l m n` over all 3 cyclic triples `(l, m, n) ∈ S3Plus`. -/
def sum_s3Plus {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) : M :=
  ∑ t ∈ S3Plus, F t.1 t.2.1 t.2.2

/-- Definitional unfolding of `sum_s3`. -/
theorem sum_s3_def {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = ∑ t ∈ S3, F t.1 t.2.1 t.2.2 := rfl

/-- Definitional unfolding of `sum_s3Plus`. -/
theorem sum_s3Plus_def {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3Plus F = ∑ t ∈ S3Plus, F t.1 t.2.1 t.2.2 := rfl

/-- Explicit 6-term expansion of `sum_s3`. -/
theorem sum_s3_eq {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = F 0 1 2 + F 1 0 2 + F 1 2 0 + F 2 1 0 + F 2 0 1 + F 0 2 1 := by
  rw [sum_s3_def, S3_def]; simp [Finset.sum_insert, add_assoc]

/-- Explicit 3-term expansion of `sum_s3Plus`. -/
theorem sum_s3Plus_eq {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3Plus F = F 0 1 2 + F 1 2 0 + F 2 0 1 := by
  rw [sum_s3Plus_def, S3Plus_def]; simp [Finset.sum_insert, add_assoc]

/-- Partitioning the sum over `S3` into cyclic triples `(l, m, n) ∈ S3Plus` paired with their
swaps `(m, l, n)`. -/
theorem sum_s3_eq_sum_s3Plus_add_swap {M : Type*} [AddCommMonoid M]
    (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = sum_s3Plus (fun l m n ↦ F l m n + F m l n) := by
  rw [sum_s3_eq, sum_s3Plus_eq]; abel

/-- Grouping `sum_s3 F` by the third index `n : Fin 3`. -/
theorem sum_s3_eq_sum_third {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = ∑ n : Fin 3, (F (n + 1) (n + 2) n + F (n + 2) (n + 1) n) := by
  rw [sum_s3_eq, Fin.sum_univ_three]
  change _ = (F 1 2 0 + F 2 1 0) + (F 2 0 1 + F 0 2 1) + (F 0 1 2 + F 1 0 2); abel

/-- Grouping `sum_s3 F` by the first index `l : Fin 3`. -/
theorem sum_s3_eq_sum_first {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = ∑ l : Fin 3, (F l (l + 1) (l + 2) + F l (l + 2) (l + 1)) := by
  rw [sum_s3_eq, Fin.sum_univ_three]
  change _ = (F 0 1 2 + F 0 2 1) + (F 1 2 0 + F 1 0 2) + (F 2 0 1 + F 2 1 0); abel

/-- `sum_s3` agrees with summing `F (σ 0) (σ 1) (σ 2)` over all `σ : Equiv.Perm (Fin 3)`. -/
theorem sum_s3_eq_sum_perm {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3 F = ∑ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) := by
  rw [sum_s3_def, S3_eq_image_perm, Finset.sum_image]
  exact fun σ _ τ _ h ↦ perm_tuple_injective h

/-- `sum_s3Plus` agrees with summing `F (σ 0) (σ 1) (σ 2)` over even permutations in
`Equiv.Perm (Fin 3)`. -/
theorem sum_s3Plus_eq_sum_even_perm {M : Type*} [AddCommMonoid M]
    (F : Fin 3 → Fin 3 → Fin 3 → M) :
    sum_s3Plus F =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1),
        F (σ 0) (σ 1) (σ 2) := by
  rw [sum_s3Plus_def, S3Plus_eq_image_even_perm, Finset.sum_image]
  exact fun σ _ τ _ h ↦ perm_tuple_injective h

end Permutations3

/-! ### 3. Global Affine Barycentric Weights and Derivative Weights -/

section BarycentricWeights

/-- The canonical ordered pair `(i + 1, i + 2)` of the remaining two indices in `Fin 3`. -/
def otherTwo (i : Fin 3) : Fin 3 × Fin 3 := (i + 1, i + 2)

/-- Definitional unfolding of `otherTwo`. -/
theorem otherTwo_def (i : Fin 3) : otherTwo i = (i + 1, i + 2) := rfl

/-- The triple `(i, (otherTwo i).1, (otherTwo i).2)` consists of three distinct indices. -/
theorem otherTwo_distinct (i : Fin 3) :
    i ≠ (otherTwo i).1 ∧ (otherTwo i).1 ≠ (otherTwo i).2 ∧ i ≠ (otherTwo i).2 := by
  fin_cases i <;> decide

/-- The triple `(i, (otherTwo i).1, (otherTwo i).2)` always lies in `S3Plus`. -/
theorem otherTwo_mem_S3Plus (i : Fin 3) : (i, (otherTwo i).1, (otherTwo i).2) ∈ S3Plus := by
  fin_cases i <;> decide

/-- Swapping the other two vertices preserves the determinant quotient. -/
theorem det2_ratio_swap (x p q r : EuclideanSpace ℝ (Fin 2)) :
    det2 (x - r) (x - q) / det2 (p - r) (p - q) =
      det2 (x - q) (x - r) / det2 (p - q) (p - r) := by
  rw [det2_skew (x - r) (x - q), det2_skew (p - r) (p - q), neg_div_neg_eq]

/-- For any distinct indices `i, j, k : Fin 3`, the determinant quotient defining the `i`-th
barycentric weight equals the canonical quotient using `otherTwo i`. -/
theorem det2_ratio_eq_otherTwo (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det2 (x - p j) (x - p k) / det2 (p i - p j) (p i - p k) =
      det2 (x - p (otherTwo i).1) (x - p (otherTwo i).2) /
        det2 (p i - p (otherTwo i).1) (p i - p (otherTwo i).2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; exact hij rfl) | (exfalso; exact hjk rfl) | (exfalso; exact hik rfl)
    | rfl | exact det2_ratio_swap x _ _ _

/-- The `i`-th global affine barycentric weight $\lambda_i \colon \mathbb{R}^2 \to \mathbb{R}$
of a planar affine triangle `T`. -/
noncomputable def baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  let j := (otherTwo i).1
  let k := (otherTwo i).2
  let D := det2 (T.points i - T.points j) (T.points i - T.points k)
  { toFun := fun x ↦ det2 (x - T.points j) (x - T.points k) / D
    linear :=
      { toFun := fun v ↦ det2 (T.points k - T.points j) v / D
        map_add' := fun u v ↦ by rw [det2_add_right, add_div]
        map_smul' := fun c u ↦ by simp [det2_smul_right, mul_div_assoc] }
    map_vadd' := fun x v ↦ by
      simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, ← add_div]
      congr 1; simp only [det2_eq, PiLp.add_apply, PiLp.sub_apply]; ring }

/-- Definitional evaluation of `baryWeight`. -/
theorem baryWeight_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight T i x =
      det2 (x - T.points (otherTwo i).1) (x - T.points (otherTwo i).2) /
        det2 (T.points i - T.points (otherTwo i).1) (T.points i - T.points (otherTwo i).2) := rfl

/-- Determinant quotient formula for `baryWeight T i x` for any permutation `(i, j, k)`. -/
theorem baryWeight_eq_det_div (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight T i x =
      det2 (x - T.points j) (x - T.points k) /
        det2 (T.points i - T.points j) (T.points i - T.points k) :=
  (det2_ratio_eq_otherTwo T.points x hij hjk hik).symm

/-- The constant Fréchet derivative weight $G_i = \lambda_i' \in \mathcal{L}(\mathbb{R}^2,
\mathbb{R})$ of the $i$-th barycentric weight of `T`. -/
noncomputable def derivWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (baryWeight T i).linear.toContinuousLinearMap

/-- Definitional unfolding of `derivWeight`. -/
theorem derivWeight_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    derivWeight T i = (baryWeight T i).linear.toContinuousLinearMap := rfl

/-- Evaluation of `derivWeight T i` on a vector `u`. -/
@[grind =]
theorem derivWeight_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (u : EuclideanSpace ℝ (Fin 2)) :
    derivWeight T i u = (baryWeight T i).linear u := rfl

/-- Explicit determinant quotient formula for `derivWeight T i u` for any permutation
`(i, j, k)`. -/
theorem derivWeight_eq_det_div (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u : EuclideanSpace ℝ (Fin 2)) :
    derivWeight T i u =
      det2 (T.points k - T.points j) u /
        det2 (T.points i - T.points j) (T.points i - T.points k) := by
  have hdiff : ∀ (p q r : EuclideanSpace ℝ (Fin 2)),
      det2 (r - q) u / det2 (p - q) (p - r) =
        det2 (q - r) u / det2 (p - r) (p - q) := fun p q r ↦ by
    rw [show q - r = -(r - q) by abel, det2_neg_left, det2_skew (p - r) (p - q), neg_div_neg_eq]
  change det2 (T.points (otherTwo i).2 - T.points (otherTwo i).1) u /
      det2 (T.points i - T.points (otherTwo i).1) (T.points i - T.points (otherTwo i).2) = _
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; exact hij rfl) | (exfalso; exact hjk rfl) | (exfalso; exact hik rfl)
    | rfl | exact (hdiff _ _ _).symm

/-- `baryWeight T i` has constant Fréchet derivative `derivWeight T i` everywhere on
$\mathbb{R}^2$. -/
theorem hasFDerivAt_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (baryWeight T i) (derivWeight T i) x := by
  have heq : (baryWeight T i : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ derivWeight T i y + baryWeight T i 0 := by
    ext y
    simpa [vadd_eq_add, derivWeight_apply] using
      (baryWeight T i).map_vadd (0 : EuclideanSpace ℝ (Fin 2)) y
  rw [heq]; exact (derivWeight T i).hasFDerivAt.add_const (baryWeight T i 0)

/-- `baryWeight T i` is everywhere Fréchet differentiable on $\mathbb{R}^2$. -/
@[fun_prop]
theorem differentiable_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    Differentiable ℝ (baryWeight T i) :=
  fun x ↦ (hasFDerivAt_baryWeight T i x).differentiableAt

/-- `baryWeight T i` is continuous on $\mathbb{R}^2$. -/
@[fun_prop]
theorem continuous_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    Continuous (baryWeight T i) :=
  (differentiable_baryWeight T i).continuous

/-- `fderiv ℝ (baryWeight T i) x = derivWeight T i`. -/
@[simp, grind =]
theorem fderiv_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (baryWeight T i) x = derivWeight T i :=
  (hasFDerivAt_baryWeight T i x).fderiv

/-- `derivWeight T i u = baryWeight T i (x + u) - baryWeight T i x` for every `x` and `u`. -/
theorem derivWeight_eq_diff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    derivWeight T i u = baryWeight T i (x + u) - baryWeight T i x := by
  have hv := (baryWeight T i).map_vadd x u
  rw [vadd_eq_add, vadd_eq_add, add_comm u x] at hv
  rw [derivWeight_apply, hv, add_sub_cancel_right]

/-- Barycentric weights satisfy the Kronecker delta property at vertices:
$\lambda_i(\mathbf{p}_j) = \delta_{ij}$. -/
@[simp, grind =]
theorem baryWeight_vertex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    baryWeight T i (T.points j) = if i = j then 1 else 0 := by
  have hd0 := det2_tri_ne_zero T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hd1 := det2_tri_ne_zero T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have hd2 := det2_tri_ne_zero T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  fin_cases i <;> fin_cases j <;> simp [baryWeight_def, otherTwo_def, hd0, hd1, hd2]

/-- Derivative weights on edge differences: $G_i(\mathbf{p}_j - \mathbf{p}_k) =
\delta_{ij} - \delta_{ik}$. -/
@[grind =]
theorem derivWeight_sub_vertex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k : Fin 3) :
    derivWeight T i (T.points j - T.points k) =
      (if i = j then (1 : ℝ) else 0) - (if i = k then 1 else 0) := by
  rw [derivWeight_eq_diff T i (T.points k), add_sub_cancel, baryWeight_vertex, baryWeight_vertex]

/-- The three barycentric weights sum to `1` identically on $\mathbb{R}^2$. -/
@[simp]
theorem sum_baryWeight_eq_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryWeight T i x = 1 := by
  have hD : det2 (T.points 0 - T.points 1) (T.points 0 - T.points 2) ≠ 0 :=
    det2_tri_ne_zero T (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three,
    baryWeight_eq_det_div T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    baryWeight_eq_det_div T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    baryWeight_eq_det_div T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
    det2_sub_cycle (T.points 0) (T.points 1) (T.points 2),
    det2_sub_cycle (T.points 1) (T.points 2) (T.points 0),
    det2_sub_cycle (T.points 0) (T.points 1) (T.points 2),
    ← add_div, ← add_div, div_eq_one_iff_eq hD]
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Pointwise form of `sum_derivWeight_eq_zero`: `∑ i : Fin 3, derivWeight T i u = 0`. -/
@[simp]
theorem sum_derivWeight_apply_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, derivWeight T i u = 0 := by
  simp_rw [derivWeight_eq_diff T _ 0 u, zero_add, Finset.sum_sub_distrib, sum_baryWeight_eq_one,
    sub_self]

/-- The three derivative weights sum to `0` as continuous linear functionals. -/
@[simp]
theorem sum_derivWeight_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, derivWeight T i = 0 := by
  ext u
  rw [Fin.sum_univ_three]
  simpa [Fin.sum_univ_three] using sum_derivWeight_apply_eq_zero T u

/-- Barycentric reconstruction: `∑ i : Fin 3, baryWeight T i x • T.points i = x` for all
$x \in \mathbb{R}^2$. -/
@[simp]
theorem sum_baryWeight_smul_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryWeight T i x • T.points i = x := by
  have hD : det2 (T.points 0 - T.points 1) (T.points 0 - T.points 2) ≠ 0 :=
    det2_tri_ne_zero T (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three,
    baryWeight_eq_det_div T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    baryWeight_eq_det_div T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    baryWeight_eq_det_div T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
    det2_sub_cycle (T.points 0) (T.points 1) (T.points 2),
    det2_sub_cycle (T.points 1) (T.points 2) (T.points 0),
    det2_sub_cycle (T.points 0) (T.points 1) (T.points 2)]
  ext c
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; simp only [det2_eq, PiLp.sub_apply]; ring

/-- Uniqueness of affine barycentric coordinates: if `∑ i, α i = 1` and
`∑ i, α i • T.points i = x`, then `α i = baryWeight T i x` for all `i : Fin 3`. -/
theorem baryWeight_eq_of_sum_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {α : Fin 3 → ℝ} (hsum : ∑ i : Fin 3, α i = 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 3, α i • T.points i = x) :
    ∀ i : Fin 3, α i = baryWeight T i x :=
  fun i ↦ congrFun (T.barycentric_coords_injective hsum (sum_baryWeight_eq_one T x)
    (hx.trans (sum_baryWeight_smul_points T x).symm)) i

/-- Vertex-centered difference identity: `x - T.points k = ∑ i, baryWeight T i x •
(T.points i - T.points k)`. -/
theorem sub_point_eq_sum_baryWeight_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    x - T.points k = ∑ i : Fin 3, baryWeight T i x • (T.points i - T.points k) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_baryWeight_eq_one,
    one_smul, sum_baryWeight_smul_points]

/-- Derivative weight evaluated on `x - T.points j` equals `baryWeight T k x - δ_{kj}`. -/
@[simp, grind =]
theorem derivWeight_sub_point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    derivWeight T k (x - T.points j) = baryWeight T k x - (if k = j then 1 else 0) := by
  rw [derivWeight_eq_diff T k (T.points j), add_sub_cancel, baryWeight_vertex]

/-- Every affine functional `f : ℝ² →ᵃ[ℝ] ℝ` equals `∑ i, f (T.points i) * baryWeight T i x`. -/
theorem affine_eq_sum_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    f x = ∑ i : Fin 3, f (T.points i) * baryWeight T i x := by
  have hfeq : ∀ y : EuclideanSpace ℝ (Fin 2), f y = f.linear y + f 0 := fun y ↦ by
    simpa [vadd_eq_add] using f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) y
  conv_lhs => rw [← sum_baryWeight_smul_points T x]
  rw [hfeq, map_sum]; simp_rw [map_smul, smul_eq_mul]
  have h0 : f 0 = ∑ i : Fin 3, baryWeight T i x * f 0 := by
    rw [← Finset.sum_mul, sum_baryWeight_eq_one, one_mul]
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfeq (T.points i)]; ring

/-- A point `x ∈ ℝ²` belongs to `T.closedSimplex` iff all three barycentric weights
`baryWeight T i x` are nonnegative. -/
theorem mem_closedSimplex_iff_baryWeight_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.closedSimplex ↔ ∀ i : Fin 3, 0 ≤ baryWeight T i x := by
  rw [T.mem_closedSimplex_iff]
  exact ⟨fun ⟨α, hα0, hα1, hx⟩ i ↦ baryWeight_eq_of_sum_smul T hα1 hx i ▸ hα0 i,
    fun h ↦ ⟨fun i ↦ baryWeight T i x, h, sum_baryWeight_eq_one T x,
      sum_baryWeight_smul_points T x⟩⟩

/-- Every barycentric weight on `T.closedSimplex` lies in `[0, 1]`. -/
theorem baryWeight_mem_Icc_of_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) (i : Fin 3) :
    baryWeight T i x ∈ Set.Icc 0 1 := by
  have hnonneg := (mem_closedSimplex_iff_baryWeight_nonneg T x).mp hx
  exact ⟨hnonneg i, (sum_baryWeight_eq_one T x) ▸
    Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)⟩

/-- Every barycentric weight on `T.closedSimplex` is at most `1`. -/
theorem baryWeight_le_one_of_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) (i : Fin 3) :
    baryWeight T i x ≤ 1 :=
  (baryWeight_mem_Icc_of_mem_closedSimplex T hx i).2

/-- A point `x ∈ ℝ²` belongs to `T.openSimplex` iff all three barycentric weights
`baryWeight T i x` are strictly positive. -/
theorem mem_openSimplex_iff_baryWeight_pos
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.openSimplex ↔ ∀ i : Fin 3, 0 < baryWeight T i x := by
  rw [T.mem_openSimplex_iff]
  constructor
  · rintro ⟨α, hαpos, hαsum, hαx⟩ i
    have hb := baryWeight_eq_of_sum_smul T (Affine.Simplex.sum_coordBarycentric α)
      ((T.coordMap_eq_sum_coordBarycentric α).symm.trans hαx) i
    rw [← hb]
    cases i using Fin.cases with
    | zero => rw [Affine.Simplex.coordBarycentric_zero, sub_pos]; exact hαsum
    | succ j => rw [Affine.Simplex.coordBarycentric_succ]; exact hαpos j
  · intro hpos
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![baryWeight T 1 x, baryWeight T 2 x]
    have hsum1 := sum_baryWeight_eq_one T x; rw [Fin.sum_univ_three] at hsum1
    have hαsum : ∑ j : Fin 2, α j < 1 := by
      rw [Fin.sum_univ_two]; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hpos 0]
    refine ⟨α, fun j ↦ ?_, hαsum, ?_⟩
    · fin_cases j <;> simp [α, hpos 1, hpos 2]
    · rw [T.coordMap_eq_sum_coordBarycentric, Fin.sum_univ_three]
      have hc0 : Affine.Simplex.coordBarycentric α 0 = baryWeight T 0 x := by
        rw [Affine.Simplex.coordBarycentric_zero, Fin.sum_univ_two]
        simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      have hc1 : Affine.Simplex.coordBarycentric α 1 = baryWeight T 1 x := by
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, Affine.Simplex.coordBarycentric_succ]
        simp [α]
      have hc2 : Affine.Simplex.coordBarycentric α 2 = baryWeight T 2 x := by
        rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Affine.Simplex.coordBarycentric_succ]
        simp [α]
      have hs := sum_baryWeight_smul_points T x
      rw [Fin.sum_univ_three] at hs
      rw [hc0, hc1, hc2, hs]

/-- On `T.closedSimplex`, `baryWeight T i x` agrees with `(T.barycentricEquiv.symm x).1 i`. -/
theorem baryWeight_eq_barycentricEquiv_symm
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : T.closedSimplex) (i : Fin 3) :
    baryWeight T i x = (T.barycentricEquiv.symm x).1 i :=
  (baryWeight_eq_of_sum_smul T (T.barycentricEquiv.symm x).2.2
    (T.sum_barycentricEquiv_symm_smul x) i).symm

end BarycentricWeights

/-! ### 4. Edge Parameterization and Frontier Characterization -/

section EdgeParameterization

/-- Generic point $\mathbf{x}_t^k = t \mathbf{p}_i + (1 - t)\mathbf{p}_j$ on the affine line
through vertices $\mathbf{p}_i$ and $\mathbf{p}_j$. -/
def edgePoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  t • T.points i + (1 - t) • T.points j

/-- Definitional unfolding of `edgePoint`. -/
theorem edgePoint_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) (t : ℝ) :
    edgePoint T i j t = t • T.points i + (1 - t) • T.points j := rfl

/-- Evaluating `baryWeight T m` at `edgePoint T i j t`. -/
theorem baryWeight_edgePoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j m : Fin 3) (t : ℝ) :
    baryWeight T m (edgePoint T i j t) =
      (if m = i then t else 0) + (if m = j then 1 - t else 0) := by
  let α : Fin 3 → ℝ := fun r ↦ (if r = i then t else 0) + (if r = j then 1 - t else 0)
  have hsum : ∑ r : Fin 3, α r = 1 := by
    simp only [α, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hx : ∑ r : Fin 3, α r • T.points r = edgePoint T i j t := by
    simp only [α, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, edgePoint_def]
  exact (baryWeight_eq_of_sum_smul T hsum hx m).symm

/-- `baryWeight T i (edgePoint T i j t) = t` for `i ≠ j`. -/
@[simp, grind =]
theorem baryWeight_edgePoint_left (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    baryWeight T i (edgePoint T i j t) = t := by simp [baryWeight_edgePoint, hij]

/-- `baryWeight T j (edgePoint T i j t) = 1 - t` for `i ≠ j`. -/
@[simp, grind =]
theorem baryWeight_edgePoint_right (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    baryWeight T j (edgePoint T i j t) = 1 - t := by simp [baryWeight_edgePoint, hij.symm]

/-- `baryWeight T k (edgePoint T i j t) = 0` for `k ≠ i` and `k ≠ j`. -/
@[simp, grind =]
theorem baryWeight_edgePoint_third (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) :
    baryWeight T k (edgePoint T i j t) = 0 := by simp [baryWeight_edgePoint, hik.symm, hjk.symm]

/-- Vector difference from the first edge endpoint: `edgePoint T i j t - T.points i =
(1 - t) • (T.points j - T.points i)`. -/
theorem edgePoint_sub_left (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) (t : ℝ) :
    edgePoint T i j t - T.points i = (1 - t) • (T.points j - T.points i) := by
  rw [edgePoint_def]; module

/-- Vector difference from the second edge endpoint: `edgePoint T i j t - T.points j =
t • (T.points i - T.points j)`. -/
theorem edgePoint_sub_right (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) (t : ℝ) :
    edgePoint T i j t - T.points j = t • (T.points i - T.points j) := by
  rw [edgePoint_def]; module

/-- Reversing the endpoint order of `edgePoint` substitutes `1 - t` for `t`. -/
theorem edgePoint_symm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) (t : ℝ) :
    edgePoint T j i (1 - t) = edgePoint T i j t := by
  simp only [edgePoint_def, sub_sub_cancel, add_comm]

/-- For `t ∈ [0, 1]`, `edgePoint T i j t` lies in `T.faceSet {i, j}`. -/
theorem edgePoint_mem_faceSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    edgePoint T i j t ∈ T.faceSet {i, j} := by
  rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair]
  exact ⟨t, 1 - t, ht.1, sub_nonneg.mpr ht.2, by ring, (edgePoint_def T i j t).symm⟩

/-- For `t ∈ [0, 1]`, `edgePoint T i j t` lies in `T.closedSimplex`. -/
theorem edgePoint_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    edgePoint T i j t ∈ T.closedSimplex :=
  T.faceSet_subset_closedSimplex {i, j} (edgePoint_mem_faceSet T i j ht)

/-- For distinct `i ≠ j`, `edgePoint T i j t ∈ T.closedSimplex` iff `t ∈ [0, 1]`. -/
theorem edgePoint_mem_closedSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    edgePoint T i j t ∈ T.closedSimplex ↔ t ∈ Set.Icc 0 1 := by
  refine ⟨fun hx ↦ ?_, edgePoint_mem_closedSimplex T i j⟩
  have hnonneg := (mem_closedSimplex_iff_baryWeight_nonneg T _).mp hx
  exact ⟨by simpa [baryWeight_edgePoint_left T hij t] using hnonneg i,
    sub_nonneg.mp (by simpa [baryWeight_edgePoint_right T hij t] using hnonneg j)⟩

/-- For distinct `i ≠ j`, `edgePoint T i j t ∈ T.faceSet {i, j}` iff `t ∈ [0, 1]`. -/
theorem edgePoint_mem_faceSet_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) (t : ℝ) :
    edgePoint T i j t ∈ T.faceSet {i, j} ↔ t ∈ Set.Icc 0 1 :=
  ⟨fun hx ↦ (edgePoint_mem_closedSimplex_iff T hij t).mp
      (T.faceSet_subset_closedSimplex {i, j} hx),
    edgePoint_mem_faceSet T i j⟩

/-- A point `x` belongs to the edge `T.faceSet {i, j}` (`i ≠ j`) iff `x = edgePoint T i j t` for
some `t ∈ [0, 1]`. -/
theorem mem_faceSet_pair_iff_exists_edgePoint
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.faceSet {i, j} ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = edgePoint T i j t := by
  rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, ⟨ha, by linarith⟩, by rw [edgePoint_def, show b = 1 - a by linarith]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, 1 - t, ht.1, sub_nonneg.mpr ht.2, by ring, rfl⟩

/-- A point `x` belongs to the edge `T.faceSet {i, j}` (for distinct `i, j, k`) iff
`x ∈ T.closedSimplex` and `baryWeight T k x = 0`. -/
theorem mem_faceSet_pair_iff_baryWeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.faceSet {i, j} ↔ x ∈ T.closedSimplex ∧ baryWeight T k x = 0 := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := (mem_faceSet_pair_iff_exists_edgePoint T i j x).mp hx
    exact ⟨edgePoint_mem_closedSimplex T i j ht, baryWeight_edgePoint_third T hik hjk t⟩
  · rintro ⟨hx, hk0⟩
    have hsum := sum_baryWeight_eq_one T x; rw [Fin.sum_univ_three] at hsum
    have hpt := sum_baryWeight_smul_points T x; rw [Fin.sum_univ_three] at hpt
    have h01 := baryWeight_mem_Icc_of_mem_closedSimplex T hx i
    have h1mt : baryWeight T j x = 1 - baryWeight T i x := by
      have htri : baryWeight T i x + baryWeight T j x + baryWeight T k x =
          baryWeight T 0 x + baryWeight T 1 x + baryWeight T 2 x := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> first
            | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | ring
      linarith
    have hsum_ij : baryWeight T i x • T.points i + baryWeight T j x • T.points j = x := by
      have htri : baryWeight T i x • T.points i + baryWeight T j x • T.points j +
          baryWeight T k x • T.points k =
          baryWeight T 0 x • T.points 0 + baryWeight T 1 x • T.points 1 +
            baryWeight T 2 x • T.points 2 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> first
            | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | ac_rfl
      calc baryWeight T i x • T.points i + baryWeight T j x • T.points j
          = baryWeight T i x • T.points i + baryWeight T j x • T.points j +
              baryWeight T k x • T.points k := by rw [hk0, zero_smul, add_zero]
        _ = baryWeight T 0 x • T.points 0 + baryWeight T 1 x • T.points 1 +
              baryWeight T 2 x • T.points 2 := htri
        _ = x := hpt
    rw [show x = edgePoint T i j (baryWeight T i x) by rw [edgePoint_def, ← h1mt, hsum_ij]]
    exact edgePoint_mem_faceSet T i j h01

/-- Characterization of the boundary `frontier T.closedSimplex` as the points of `T.closedSimplex`
with at least one vanishing barycentric weight. -/
theorem mem_frontier_closedSimplex_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ frontier T.closedSimplex ↔ x ∈ T.closedSimplex ∧ ∃ k : Fin 3, baryWeight T k x = 0 := by
  rw [frontier, T.isClosed_closedSimplex.closure_eq, Set.mem_sdiff, ← T.openSimplex_def,
    mem_openSimplex_iff_baryWeight_pos]
  constructor
  · rintro ⟨hx, hnot⟩
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    exact ⟨hx, k, le_antisymm hk ((mem_closedSimplex_iff_baryWeight_nonneg T x).mp hx k)⟩
  · rintro ⟨hx, k, hk0⟩
    exact ⟨hx, fun hpos ↦ (hpos k).ne' hk0⟩

/-- The boundary `frontier T.closedSimplex` equals the union of the three edges
`T.faceSet {(otherTwo k).1, (otherTwo k).2}`. -/
theorem frontier_closedSimplex_eq_iUnion_edges
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    frontier T.closedSimplex = ⋃ k : Fin 3, T.faceSet {(otherTwo k).1, (otherTwo k).2} := by
  ext x
  rw [mem_frontier_closedSimplex_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hx, k, hk0⟩
    have hd := otherTwo_distinct k
    exact ⟨k, (mem_faceSet_pair_iff_baryWeight T hd.2.1 hd.1.symm hd.2.2.symm x).mpr ⟨hx, hk0⟩⟩
  · rintro ⟨k, hxk⟩
    have hd := otherTwo_distinct k
    exact ⟨T.faceSet_subset_closedSimplex _ hxk, k,
      ((mem_faceSet_pair_iff_baryWeight T hd.2.1 hd.1.symm hd.2.2.symm x).mp hxk).2⟩

end EdgeParameterization

/-! ### 5. The 3D Unit Simplex and Barycentric Map `baryTriple` -/

section BaryTripleSection

/-- The 3D unit simplex $\Delta_3 = \{ (t_0, t_1, t_2) \in \mathbb{R}_+^3 :
t_0 + t_1 + t_2 = 1 \}$. -/
def unitSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | (∀ i : Fin 3, 0 ≤ t i) ∧ ∑ i : Fin 3, t i = 1}

/-- The relatively open unit simplex $\Delta_3^\circ = \Delta_3 \cap (0, 1)^3$. -/
def unitSimplexOpen : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | (∀ i : Fin 3, 0 < t i) ∧ ∑ i : Fin 3, t i = 1}

/-- The $k$-th boundary edge $\Delta_{3, k} = \{ t \in \Delta_3 : t_k = 0 \}$ of $\Delta_3$. -/
def unitSimplexEdge (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t ∈ unitSimplex | t k = 0}

/-- Definitional unfolding of `unitSimplex`. -/
theorem unitSimplex_def :
    unitSimplex = {t : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := rfl

/-- Definitional unfolding of `unitSimplexOpen`. -/
theorem unitSimplexOpen_def :
    unitSimplexOpen = {t : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 < t i) ∧ ∑ i, t i = 1} := rfl

/-- Definitional unfolding of `unitSimplexEdge`. -/
theorem unitSimplexEdge_def (k : Fin 3) :
    unitSimplexEdge k = {t ∈ unitSimplex | t k = 0} := rfl

/-- Membership characterization of `unitSimplex`. -/
@[simp, grind =] theorem mem_unitSimplex_iff (t : EuclideanSpace ℝ (Fin 3)) :
    t ∈ unitSimplex ↔ (∀ i : Fin 3, 0 ≤ t i) ∧ ∑ i : Fin 3, t i = 1 := Iff.rfl

/-- Membership characterization of `unitSimplexOpen`. -/
@[simp, grind =] theorem mem_unitSimplexOpen_iff (t : EuclideanSpace ℝ (Fin 3)) :
    t ∈ unitSimplexOpen ↔ (∀ i : Fin 3, 0 < t i) ∧ ∑ i : Fin 3, t i = 1 := Iff.rfl

/-- Membership characterization of `unitSimplexEdge`. -/
@[simp, grind =] theorem mem_unitSimplexEdge_iff (k : Fin 3) (t : EuclideanSpace ℝ (Fin 3)) :
    t ∈ unitSimplexEdge k ↔ t ∈ unitSimplex ∧ t k = 0 := Iff.rfl

/-- `unitSimplexOpen` equals `unitSimplex ∩ {t | ∀ i, t i ∈ Set.Ioo 0 1}`. -/
theorem unitSimplexOpen_eq_inter_Ioo :
    unitSimplexOpen = unitSimplex ∩ {t : EuclideanSpace ℝ (Fin 3) | ∀ i, t i ∈ Set.Ioo 0 1} := by
  ext t
  simp only [mem_unitSimplexOpen_iff, Set.mem_inter_iff, mem_unitSimplex_iff, Set.mem_ofPred_eq,
    Set.mem_Ioo]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, fun i ↦ ⟨hpos i, ?_⟩⟩,
    fun ⟨⟨_, hsum⟩, hIoo⟩ ↦ ⟨fun i ↦ (hIoo i).1, hsum⟩⟩
  rw [Fin.sum_univ_three] at hsum
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    linarith [hpos 0, hpos 1, hpos 2]

/-- Every point in `unitSimplexOpen` lies in `unitSimplex`. -/
theorem unitSimplexOpen_subset_unitSimplex : unitSimplexOpen ⊆ unitSimplex := fun _ ⟨hp, hs⟩ ↦
  ⟨fun i ↦ (hp i).le, hs⟩

/-- `unitSimplex \ unitSimplexOpen` equals the union of the three boundary edges
`unitSimplexEdge k`. -/
theorem unitSimplex_diff_unitSimplexOpen :
    unitSimplex \ unitSimplexOpen = ⋃ k : Fin 3, unitSimplexEdge k := by
  ext t
  simp only [Set.mem_sdiff, mem_unitSimplex_iff, mem_unitSimplexOpen_iff, Set.mem_iUnion,
    mem_unitSimplexEdge_iff]
  constructor
  · rintro ⟨⟨hnonneg, hsum⟩, hnot⟩
    have hnotpos : ¬ ∀ i : Fin 3, 0 < t i := fun hp ↦ hnot ⟨hp, hsum⟩
    push Not at hnotpos
    obtain ⟨k, hk⟩ := hnotpos
    exact ⟨k, ⟨hnonneg, hsum⟩, le_antisymm hk (hnonneg k)⟩
  · rintro ⟨k, ⟨hnonneg, hsum⟩, hk0⟩
    exact ⟨⟨hnonneg, hsum⟩, fun ⟨hp, _⟩ ↦ (hp k).ne' hk0⟩

/-- `unitSimplex` is convex. -/
theorem convex_unitSimplex : Convex ℝ unitSimplex := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one]
  exact hab

/-- `unitSimplex` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_unitSimplex : IsClosed unitSimplex := by
  have heq : unitSimplex =
      (⋂ i : Fin 3, {t : EuclideanSpace ℝ (Fin 3) | 0 ≤ t i}) ∩
        {t : EuclideanSpace ℝ (Fin 3) | t 0 + t 1 + t 2 = 1} := by
    ext t; simp [mem_unitSimplex_iff, Fin.sum_univ_three]
  rw [heq]
  have hproj : ∀ i : Fin 3, Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦ t i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (hproj i))
    (isClosed_eq (((hproj 0).add (hproj 1)).add (hproj 2)) continuous_const)

/-- `unitSimplex` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_unitSimplex : IsCompact unitSimplex := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSimplex ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))]
  refine ⟨2, fun t ht ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  have hle1 : ∀ i : Fin 3, t i ≤ 1 := fun i ↦
    ht.2 ▸ Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ i)
  calc ∑ i : Fin 3, ‖t i‖ ^ 2
      ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_of_nonneg (ht.1 i)]; nlinarith [ht.1 i, hle1 i]
    _ ≤ 2 ^ 2 := by norm_num

/-- The affine barycentric coordinate map $x \mapsto [\lambda_0(x), \lambda_1(x), \lambda_2(x)]$
from $\mathbb{R}^2$ into $\mathbb{R}^3$. -/
noncomputable def baryTriple (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![baryWeight T 0 x, baryWeight T 1 x, baryWeight T 2 x]
  linear :=
    { toFun := fun u ↦ WithLp.toLp 2 ![derivWeight T 0 u, derivWeight T 1 u, derivWeight T 2 u]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [derivWeight_apply]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [derivWeight_apply] }
  map_vadd' := fun x u ↦ by
    ext i
    fin_cases i <;>
      simp [vadd_eq_add, derivWeight_eq_diff (T := T) (x := x), add_comm u x]

/-- Definitional evaluation of `baryTriple`. -/
theorem baryTriple_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryTriple T x = WithLp.toLp 2 ![baryWeight T 0 x, baryWeight T 1 x, baryWeight T 2 x] := rfl

/-- Coordinatewise evaluation of `baryTriple T x`. -/
@[simp, grind =]
theorem baryTriple_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    baryTriple T x i = baryWeight T i x := by fin_cases i <;> rfl

/-- Coordinatewise evaluation of `(baryTriple T).linear u`. -/
@[simp, grind =]
theorem baryTriple_linear_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (baryTriple T).linear u i = derivWeight T i u := by fin_cases i <;> rfl

/-- The coordinates of `baryTriple T x` always sum to `1`. -/
theorem sum_baryTriple_eq_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryTriple T x i = 1 := by simp [baryTriple_apply]

/-- `baryTriple T` is injective on $\mathbb{R}^2$. -/
theorem baryTriple_injective (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (baryTriple T) := by
  intro x y hxy
  rw [← sum_baryWeight_smul_points T x, ← sum_baryWeight_smul_points T y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← baryTriple_apply T x i, ← baryTriple_apply T y i, hxy]

/-- `baryTriple T x` lies in `unitSimplex` iff `x` lies in `T.closedSimplex`. -/
@[grind =]
theorem baryTriple_mem_unitSimplex_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryTriple T x ∈ unitSimplex ↔ x ∈ T.closedSimplex := by
  rw [mem_unitSimplex_iff, mem_closedSimplex_iff_baryWeight_nonneg]; simp [baryTriple_apply]

/-- `baryTriple T x` lies in `unitSimplexOpen` iff `x` lies in `T.openSimplex`. -/
@[grind =]
theorem baryTriple_mem_open_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryTriple T x ∈ unitSimplexOpen ↔ x ∈ T.openSimplex := by
  rw [mem_unitSimplexOpen_iff, mem_openSimplex_iff_baryWeight_pos]; simp [baryTriple_apply]

/-- `baryTriple T` maps a linear combination `∑ i, t i • T.points i` with `∑ i, t i = 1` back
to `t`. -/
theorem baryTriple_sum_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {t : EuclideanSpace ℝ (Fin 3)} (ht : ∑ i : Fin 3, t i = 1) :
    baryTriple T (∑ i : Fin 3, t i • T.points i) = t := by
  ext i; rw [baryTriple_apply]; exact (baryWeight_eq_of_sum_smul T ht rfl i).symm

/-- Surjectivity of `baryTriple T` from `T.closedSimplex` onto `unitSimplex`. -/
theorem baryTriple_surjective_unitSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∀ t ∈ unitSimplex, ∃ x ∈ T.closedSimplex, baryTriple T x = t := fun t ht ↦
  ⟨∑ i : Fin 3, t i • T.points i,
    (T.mem_closedSimplex_iff).mpr ⟨fun i ↦ t i, ht.1, ht.2, rfl⟩,
    baryTriple_sum_points T ht.2⟩

/-- The image of `T.closedSimplex` under `baryTriple T` is `unitSimplex`. -/
@[simp, grind =]
theorem image_baryTriple_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    baryTriple T '' T.closedSimplex = unitSimplex := by
  ext t
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (baryTriple_mem_unitSimplex_iff T x).mpr hx,
    baryTriple_surjective_unitSimplex T t⟩

/-- `baryTriple T` gives a bijection between `T.closedSimplex` and `unitSimplex`. -/
theorem bijOn_baryTriple_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.BijOn (baryTriple T) T.closedSimplex unitSimplex :=
  ⟨fun x hx ↦ (baryTriple_mem_unitSimplex_iff T x).mpr hx,
   (baryTriple_injective T).injOn,
   (image_baryTriple_closedSimplex T).ge⟩

/-- `baryTriple T` has constant Fréchet derivative `(baryTriple T).linear.toContinuousLinearMap`
everywhere on $\mathbb{R}^2$. -/
theorem hasFDerivAt_baryTriple (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (baryTriple T) (baryTriple T).linear.toContinuousLinearMap x := by
  have heq : (baryTriple T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) =
      fun y ↦ (baryTriple T).linear.toContinuousLinearMap y + baryTriple T 0 := by
    ext y i
    simpa [vadd_eq_add] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i)
      ((baryTriple T).map_vadd (0 : EuclideanSpace ℝ (Fin 2)) y)
  rw [heq]
  exact (baryTriple T).linear.toContinuousLinearMap.hasFDerivAt.add_const (baryTriple T 0)

/-- `baryTriple T` is everywhere Fréchet differentiable on $\mathbb{R}^2$. -/
@[fun_prop]
theorem differentiable_baryTriple (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Differentiable ℝ (baryTriple T) :=
  fun x ↦ (hasFDerivAt_baryTriple T x).differentiableAt

/-- `baryTriple T` is continuous on $\mathbb{R}^2$. -/
@[fun_prop]
theorem continuous_baryTriple (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Continuous (baryTriple T) :=
  (differentiable_baryTriple T).continuous

/-- The canonical homeomorphism between `T.closedSimplex` and `unitSimplex` given by
`baryTriple T`. -/
noncomputable def baryTripleHomeomorph (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.closedSimplex ≃ₜ unitSimplex where
  toFun x := ⟨baryTriple T x.1, (baryTriple_mem_unitSimplex_iff T x.1).mpr x.2⟩
  invFun t := ⟨∑ i : Fin 3, t.1 i • T.points i,
    (T.mem_closedSimplex_iff).mpr ⟨fun i ↦ t.1 i, t.2.1, t.2.2, rfl⟩⟩
  left_inv x := Subtype.ext (sum_baryWeight_smul_points T x.1)
  right_inv t := Subtype.ext (baryTriple_sum_points T t.2.2)
  continuous_toFun := ((continuous_baryTriple T).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [Fin.sum_univ_three]
    have hp : ∀ i : Fin 3, Continuous (fun t : unitSimplex ↦ t.1 i) :=
      fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (((hp 0).smul continuous_const).add ((hp 1).smul continuous_const)).add
      ((hp 2).smul continuous_const)

/-- Any zero-sum triple `(α 0, α 1, α 2)` arises as `(derivWeight T 0 u, derivWeight T 1 u,
derivWeight T 2 u)` for a vector `u ∈ ℝ²`. -/
theorem exists_derivWeight_eq_of_sum_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {α : Fin 3 → ℝ} (hsum : ∑ i : Fin 3, α i = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 3, derivWeight T i u = α i := by
  refine ⟨α 1 • (T.points 1 - T.points 0) + α 2 • (T.points 2 - T.points 0), fun i ↦ ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, derivWeight_sub_vertex,
    derivWeight_sub_vertex]
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> norm_num; linarith

/-- Surjectivity onto the zero-sum hyperplane:
`{(G₀ u, G₁ u, G₂ u) | u ∈ ℝ²} = {(α₀, α₁, α₂) ∈ ℝ³ | α₀ + α₁ + α₂ = 0}`. -/
theorem derivWeight_surjective_sum_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.range (fun u : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![derivWeight T 0 u, derivWeight T 1 u, derivWeight T 2 u]) =
      {α : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, α i = 0} := by
  ext α
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩
    have h0 := sum_derivWeight_apply_eq_zero T u
    rw [Fin.sum_univ_three] at h0 ⊢; simpa using h0
  · intro hsum
    obtain ⟨u, hu⟩ := exists_derivWeight_eq_of_sum_zero T hsum
    exact ⟨u, by ext i; fin_cases i <;> simp [hu]⟩

end BaryTripleSection

/-! ### 6. Transversal Edge Directions -/

section TransversalDirs

/-- Two vectors `u, v ∈ ℝ²` are non-parallel (`u ∦ v`) if `{0, u, v}` is not collinear. -/
def IsNotParallel (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ Collinear ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsNotParallel`. -/
theorem isNotParallel_def (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel u v = ¬ Collinear ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

private lemma det2_eq_zero_iff_smul (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = 0 → (∃ c : ℝ, u = c • v) ∨ (∃ c : ℝ, v = c • u) := by
  intro hdet
  obtain ⟨a, b, hab, heq⟩ := (det2_eq_zero_iff_exists_linear_dep u v).mp hdet
  rcases hab with ha | hb
  · refine Or.inl ⟨-(b / a), ?_⟩
    have : a • u = -(b • v) := eq_neg_of_add_eq_zero_left heq
    calc u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (-(b • v)) := by rw [this]
      _ = -(b / a) • v := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  · refine Or.inr ⟨-(a / b), ?_⟩
    have : b • v = -(a • u) := eq_neg_of_add_eq_zero_right heq
    calc v = b⁻¹ • (b • v) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = b⁻¹ • (-(a • u)) := by rw [this]
      _ = -(a / b) • u := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring

/-- `IsNotParallel u v` is equivalent to `det2 u v ≠ 0`. -/
theorem isNotParallel_iff_det2_ne_zero (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel u v ↔ det2 u v ≠ 0 := by
  rw [isNotParallel_def, not_iff_not, collinear_iff_of_mem (Set.mem_insert (0 : _) _)]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha⟩ := hw u (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨b, hb⟩ := hw v (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [vadd_eq_add, add_zero] at ha hb
    rw [ha, hb, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  · intro hdet
    rcases det2_eq_zero_iff_smul u v hdet with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨v, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨c, by simp⟩
      · exact ⟨1, by simp⟩
    · refine ⟨u, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨c, by simp⟩

/-- `IsNotParallel u v` is equivalent to `LinearIndependent ℝ ![u, v]`. -/
theorem isNotParallel_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel u v ↔ LinearIndependent ℝ ![u, v] :=
  (isNotParallel_iff_det2_ne_zero u v).trans (det2_ne_zero_iff_linearIndependent u v)

/-- `IsNotParallel u v` is equivalent to neither vector being a scalar multiple of the other. -/
theorem isNotParallel_iff_forall_ne_smul (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel u v ↔ ∀ c : ℝ, u ≠ c • v ∧ v ≠ c • u := by
  rw [isNotParallel_iff_det2_ne_zero]
  constructor
  · intro hdet c
    exact ⟨by rintro rfl; simp [det2_smul_left] at hdet,
      by rintro rfl; simp [det2_smul_right] at hdet⟩
  · intro hne hdet
    rcases det2_eq_zero_iff_smul u v hdet with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact (hne c).1 hc
    · exact (hne c).2 hc

/-- Symmetry of `IsNotParallel`. -/
theorem IsNotParallel.symm {u v : EuclideanSpace ℝ (Fin 2)} (h : IsNotParallel u v) :
    IsNotParallel v u := by
  rw [isNotParallel_iff_det2_ne_zero] at *
  rw [det2_skew]
  exact neg_ne_zero.mpr h

/-- Non-parallel vectors are nonzero. -/
theorem IsNotParallel.ne_zero_left {u v : EuclideanSpace ℝ (Fin 2)} (h : IsNotParallel u v) :
    u ≠ 0 := by
  intro hu
  rw [isNotParallel_iff_det2_ne_zero, hu, det2_zero_left] at h
  exact h rfl

/-- Non-parallel vectors are nonzero. -/
theorem IsNotParallel.ne_zero_right {u v : EuclideanSpace ℝ (Fin 2)} (h : IsNotParallel u v) :
    v ≠ 0 := h.symm.ne_zero_left

/-- Negating the right vector preserves `IsNotParallel`. -/
@[simp] theorem isNotParallel_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel u (-v) ↔ IsNotParallel u v := by simp [isNotParallel_iff_det2_ne_zero]

/-- Negating the left vector preserves `IsNotParallel`. -/
@[simp] theorem isNotParallel_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    IsNotParallel (-u) v ↔ IsNotParallel u v := by simp [isNotParallel_iff_det2_ne_zero]

/-- A triple of directions `u : Fin 3 → EuclideanSpace ℝ (Fin 2)` is transversal to the edges of
`T` if each `u k` is non-parallel to the opposite edge `T.points (k + 1) - T.points (k + 2)`. -/
def IsTransversalEdgeDirs (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k : Fin 3, IsNotParallel (u k) (T.points (k + 1) - T.points (k + 2))

/-- Definitional unfolding of `IsTransversalEdgeDirs`. -/
theorem isTransversalEdgeDirs_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsTransversalEdgeDirs T u =
      ∀ k : Fin 3, IsNotParallel (u k) (T.points (k + 1) - T.points (k + 2)) := rfl

/-- `IsTransversalEdgeDirs T u` is equivalent to `u n ∦ T.points l - T.points m` for every
permutation `(l, m, n) ∈ S3`. -/
theorem isTransversalEdgeDirs_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsTransversalEdgeDirs T u ↔
      ∀ l m n : Fin 3, (l, m, n) ∈ S3 → IsNotParallel (u n) (T.points l - T.points m) := by
  constructor
  · intro hu l m n hmem
    rw [mem_S3_iff] at hmem
    have hk := hu n
    fin_cases n <;> fin_cases l <;> fin_cases m
    all_goals first
      | (exfalso; exact hmem.1 rfl) | (exfalso; exact hmem.2.1 rfl) | (exfalso; exact hmem.2.2 rfl)
      | exact hk
      | exact (isNotParallel_neg_right _ _).mp (by simpa [neg_sub] using hk)
  · intro h k
    fin_cases k
    · exact h 1 2 0 (by decide)
    · exact h 2 0 1 (by decide)
    · exact h 0 1 2 (by decide)

/-- Non-parallelism along any distinct triple `(i, j, k)` from `IsTransversalEdgeDirs`. -/
theorem IsTransversalEdgeDirs.notParallel_edge
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs T u) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsNotParallel (u k) (T.points i - T.points j) :=
  (isTransversalEdgeDirs_iff T u).mp hu i j k (mem_S3_iff.mpr ⟨hij, hjk, hik⟩)

/-- `IsTransversalEdgeDirs T u` holds iff `derivWeight T k (u k) ≠ 0` for all `k : Fin 3`. -/
theorem isTransversalEdgeDirs_iff_derivWeight_ne_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsTransversalEdgeDirs T u ↔ ∀ k : Fin 3, derivWeight T k (u k) ≠ 0 := by
  refine forall_congr' fun k ↦ ?_
  have hdist := otherTwo_distinct k
  have hD : det2 (T.points k - T.points (k + 1)) (T.points k - T.points (k + 2)) ≠ 0 :=
    det2_tri_ne_zero T hdist.1 hdist.2.1 hdist.2.2
  change IsNotParallel (u k) (T.points (k + 1) - T.points (k + 2)) ↔
    det2 (T.points (k + 2) - T.points (k + 1)) (u k) /
      det2 (T.points k - T.points (k + 1)) (T.points k - T.points (k + 2)) ≠ 0
  rw [isNotParallel_iff_det2_ne_zero, div_ne_zero_iff, and_iff_left hD, det2_skew (u k),
    neg_ne_zero, ← neg_sub (T.points (k + 2)) (T.points (k + 1)), det2_neg_left, neg_ne_zero]

/-- For transversal edge directions `u`, `derivWeight T k (u k) ≠ 0` for every `k : Fin 3`. -/
theorem IsTransversalEdgeDirs.derivWeight_ne_zero
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs T u) (k : Fin 3) :
    derivWeight T k (u k) ≠ 0 :=
  (isTransversalEdgeDirs_iff_derivWeight_ne_zero T u).mp hu k

/-- For transversal edge directions `u`, the edge vector `T.points i - T.points j` and `u k` are
linearly independent for any distinct `i, j, k : Fin 3`. -/
theorem IsTransversalEdgeDirs.linearIndependent_edge_and_dir
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs T u) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    LinearIndependent ℝ ![T.points i - T.points j, u k] :=
  (isNotParallel_iff_linearIndependent _ _).mp (hu.notParallel_edge hij hjk hik).symm

/-- Two continuous linear functionals agreeing on an edge vector `T.points i - T.points j` and the
opposite transversal direction `u k` (distinct `i, j, k`) are equal on all of $\mathbb{R}^2$. -/
theorem IsTransversalEdgeDirs.ext_edge_and_dir
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs T u) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hedge : L₁ (T.points i - T.points j) = L₂ (T.points i - T.points j))
    (hdir : L₁ (u k) = L₂ (u k)) :
    L₁ = L₂ := by
  have hdet : det2 (T.points i - T.points j) (u k) ≠ 0 :=
    (isNotParallel_iff_det2_ne_zero _ _).mp (hu.notParallel_edge hij hjk hik).symm
  ext x
  have hc := congrArg (fun z ↦ L₁ z - L₂ z) (det2_cramer (T.points i - T.points j) (u k) x)
  simp only [map_add, map_smul, smul_eq_mul, hedge, hdir] at hc
  have hmul : det2 (T.points i - T.points j) (u k) * (L₁ x - L₂ x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)

/-- A continuous linear functional vanishing on an edge vector `T.points i - T.points j` and the
opposite transversal direction `u k` (distinct `i, j, k`) is identically zero. -/
theorem IsTransversalEdgeDirs.eq_zero_of_edge_and_dir
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs T u) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hedge : L (T.points i - T.points j) = 0) (hdir : L (u k) = 0) :
    L = 0 :=
  hu.ext_edge_and_dir hij hjk hik (by simpa using hedge) (by simpa using hdir)

/-- Every planar affine triangle admits transversal edge directions (e.g., median directions). -/
theorem exists_isTransversalEdgeDirs (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ u : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTransversalEdgeDirs T u := by
  refine ⟨fun k ↦ T.points k - (1 / 2 : ℝ) • (T.points (k + 1) + T.points (k + 2)), ?_⟩
  rw [isTransversalEdgeDirs_iff_derivWeight_ne_zero]
  intro k
  have heq : T.points k - (1 / 2 : ℝ) • (T.points (k + 1) + T.points (k + 2)) =
      (1 / 2 : ℝ) • (T.points k - T.points (k + 1)) +
        (1 / 2 : ℝ) • (T.points k - T.points (k + 2)) := by module
  rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, derivWeight_sub_vertex,
    derivWeight_sub_vertex]
  simp

end TransversalDirs

/-! ### 7. Canonical Nondegenerate Planar Triangle Witness -/

section StandardWitness

/-- Vertices `(0, 0)`, `(1, 0)`, `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdPlanarVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `stdPlanarVertices`. -/
theorem stdPlanarVertices_def :
    stdPlanarVertices =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := rfl

/-- Linear independence of the edge vectors `stdPlanarVertices i.succ - stdPlanarVertices 0`. -/
theorem linearIndependent_stdPlanarVertices :
    LinearIndependent ℝ (fun i : Fin 2 ↦ stdPlanarVertices i.succ - stdPlanarVertices 0) :=
  SimplexSpline.linearIndependent_sub_zero_fin2 stdPlanarVertices (by simp [stdPlanarVertices_def])

/-- The canonical nondegenerate planar triangle with vertices `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
noncomputable def stdPlanarTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.ofLinearIndependentSubZero stdPlanarVertices linearIndependent_stdPlanarVertices

/-- Definitional unfolding of `stdPlanarTriangle`. -/
theorem stdPlanarTriangle_def :
    stdPlanarTriangle = Affine.Simplex.ofLinearIndependentSubZero stdPlanarVertices
      linearIndependent_stdPlanarVertices := rfl
/-- Zeroth vertex `(0, 0)` of `stdPlanarTriangle`. -/
@[simp] theorem stdPlanarTriangle_points_zero :
    stdPlanarTriangle.points 0 = WithLp.toLp 2 ![0, 0] := rfl
/-- First vertex `(1, 0)` of `stdPlanarTriangle`. -/
@[simp] theorem stdPlanarTriangle_points_one :
    stdPlanarTriangle.points 1 = WithLp.toLp 2 ![1, 0] := rfl
/-- Second vertex `(0, 1)` of `stdPlanarTriangle`. -/
@[simp] theorem stdPlanarTriangle_points_two :
    stdPlanarTriangle.points 2 = WithLp.toLp 2 ![0, 1] := rfl

/-- Explicit formula for `baryWeight stdPlanarTriangle 0 x`. -/
@[simp] theorem baryWeight_stdPlanarTriangle_zero (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight stdPlanarTriangle 0 x = 1 - x 0 - x 1 := by
  simp [baryWeight_def, otherTwo_def, det2_eq]; ring
/-- Explicit formula for `baryWeight stdPlanarTriangle 1 x`. -/
@[simp] theorem baryWeight_stdPlanarTriangle_one (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight stdPlanarTriangle 1 x = x 0 := by
  simp [baryWeight_def, otherTwo_def, det2_eq]; ring
/-- Explicit formula for `baryWeight stdPlanarTriangle 2 x`. -/
@[simp] theorem baryWeight_stdPlanarTriangle_two (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight stdPlanarTriangle 2 x = x 1 := by
  simp [baryWeight_def, otherTwo_def, det2_eq]; ring

/-- Canonical outward normal transversal directions `(1, 1)`, `(-1, 0)`, `(0, -1)` for
`stdPlanarTriangle`. -/
noncomputable def stdEdgeDirs : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]]
/-- Definitional unfolding of `stdEdgeDirs`. -/
theorem stdEdgeDirs_def :
    stdEdgeDirs = ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]] := rfl
/-- `stdEdgeDirs` is transversal to the edges of `stdPlanarTriangle`. -/
theorem isTransversalEdgeDirs_stdEdgeDirs :
    IsTransversalEdgeDirs stdPlanarTriangle stdEdgeDirs := by
  intro k; rw [isNotParallel_iff_det2_ne_zero]
  fin_cases k <;> simp [stdEdgeDirs_def, det2_eq]; norm_num

/-- Canonical inward transversal directions `(-1, -1)`, `(1, 0)`, `(0, 1)` for
`stdPlanarTriangle`. -/
noncomputable def stdInwardEdgeDirs : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ -stdEdgeDirs k
/-- `stdInwardEdgeDirs` is transversal to the edges of `stdPlanarTriangle`. -/
theorem isTransversalEdgeDirs_stdInwardEdgeDirs :
    IsTransversalEdgeDirs stdPlanarTriangle stdInwardEdgeDirs := fun k ↦ by
  rw [stdInwardEdgeDirs, isNotParallel_neg_left]; exact isTransversalEdgeDirs_stdEdgeDirs k

end StandardWitness
end Papers.arxiv_2308_15201
