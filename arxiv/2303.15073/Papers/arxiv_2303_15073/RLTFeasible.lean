module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.Defs

/-!
# RLT Feasible Polyhedron, Recession Cone, and Optimal Value

This module defines the Reformulation-Linearization Technique `(RLT)` constraint matrices,
feasible polyhedron $\mathcal{F} \subseteq \mathbb{R}^n \times \mathbb{S}^n$, recession cone
$\mathcal{F}_\infty$, extended-real optimal value $\ell_R^*$, and exactness predicate
$\ell_R^* = \ell^*$, and establishes their `TauCeti.polyhedron` presentation, convexity,
closedness, rank-one and midpoint feasibility lifts, and lower-bound inequality
$\ell_R^* \le \ell^*$.

## Main declarations

- `Papers.arxiv_2303_15073.rltQuadLin`, `Papers.arxiv_2303_15073.rltQuadMat`,
  `Papers.arxiv_2303_15073.rltFeasible`, `Papers.arxiv_2303_15073.rltConstraintFun`,
  `Papers.arxiv_2303_15073.rltConstraintBound`, `Papers.arxiv_2303_15073.rltRecession`:
  lifted RLT quadratic constraint matrices, feasible region $\mathcal{F}$, `TauCeti.polyhedron`
  presentation, and recession cone $\mathcal{F}_\infty$.
- `Papers.arxiv_2303_15073.symmOuter_mem_rltFeasible`,
  `Papers.arxiv_2303_15073.symmCross_mem_rltFeasible`,
  `Papers.arxiv_2303_15073.rltQuadMat_eq_residual`: rank-one and midpoint lifts into $\mathcal{F}$
  and residual form of the quadratic RLT matrix.
- `Papers.arxiv_2303_15073.rltOptVal`, `Papers.arxiv_2303_15073.IsRLTExact`,
  `Papers.arxiv_2303_15073.rltOptVal_le_qpOptVal`: extended-real RLT optimal value, exactness
  predicate, and relaxation lower bound.

## Source correspondence

Formalizes RLT relaxation foundations from `arXiv:2303.15073` (Section 3.1, Section 3.2, and
Section 4 residual identity):
- `\eqref{def_cF}`, `\eqref{rlt-lb}`: `rltQuadMat`, `rltFeasible`, `symmOuter_mem_rltFeasible`,
  `rltOptVal`, `IsRLTExact`, `rltOptVal_le_qpOptVal`.
- `\eqref{def_cDinf}`, `\eqref{rec_dir_imp}`: `rltQuadLin`, `rltRecession`,
  `recessionCone_rltFeasible_eq`, `fst_mem_qpRecession_of_mem_rltRecession`.
- `\eqref{prod_ineq}`: `rltQuadMat_symmCross`, `symmCross_mem_rltFeasible`.
- `\eqref{opt_cs2}` residual identity: `rltQuadMat_eq_residual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Private polyhedral and matrix helpers -/

section PrivateHelpers

private lemma isConvexPolyhedron_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [Finite ι]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (TauCeti.polyhedron f c) := by
  let g : ι → (E →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousAffineMap.const ℝ E (c i) -
      (ContinuousLinearMap.mk (f i) (f i).continuous_of_finiteDimensional).toContinuousAffineMap
  have hcarrier : TauCeti.polyhedron f c = {x : E | ∀ i, g i x ≤ 0} := by
    ext x; simp [g, TauCeti.mem_polyhedron]
  rw [hcarrier]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isClosed_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    IsClosed (TauCeti.polyhedron f c) := by
  have hcarrier : TauCeti.polyhedron f c = ⋂ i : ι, {x : E | c i ≤ f i x} := by
    ext x; simp [TauCeti.mem_polyhedron]
  rw [hcarrier]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (f i).continuous_of_finiteDimensional

private lemma recessionCone_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) (hne : (TauCeti.polyhedron f c).Nonempty) :
    (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) = {v : E | ∀ i, 0 ≤ f i v} := by
  let g : ι → (E →ᵃ[ℝ] ℝ) := fun i ↦ AffineMap.const ℝ E (c i) - (f i).toAffineMap
  have hcarrier : TauCeti.polyhedron f c = {x : E | ∀ i, g i x ≤ 0} := by
    ext x; simp [g, TauCeti.mem_polyhedron]
  rw [hcarrier, Set.recessionCone_setOf_forall_eq g (hcarrier ▸ hne)]
  ext v; simp [g]

private lemma transpose_mul_vecMulVec {n p : Type*} [Fintype n]
    (A : Matrix n p ℝ) (u v : n → ℝ) :
    Aᵀ * Matrix.vecMulVec u v = Matrix.vecMulVec (Aᵀ *ᵥ u) v := by
  ext k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma transpose_mul_vecMulVec_mul {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (u v : n → ℝ) :
    Gᵀ * Matrix.vecMulVec u v * G = Matrix.vecMulVec (Gᵀ *ᵥ u) (Gᵀ *ᵥ v) := by
  rw [transpose_mul_vecMulVec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end PrivateHelpers

/-! ### RLT quadratic constraint matrix, feasible polyhedron, and recession cone -/

section RLTFeasible
variable {n m p : Type*} [Fintype n]

/-- Homogeneous linear part $G^\top D G - (G^\top d) g^\top - g (G^\top d)^\top$ of the RLT
lifted quadratic inequality matrix. -/
def rltQuadLin (G : Matrix n m ℝ) (g : m → ℝ) (d : n → ℝ) (D : Matrix.SymmFrobenius n) :
    Matrix m m ℝ :=
  Gᵀ * D.toMatrix * G - Matrix.vecMulVec (Gᵀ *ᵥ d) g - Matrix.vecMulVec g (Gᵀ *ᵥ d)

lemma rltQuadLin_def (G : Matrix n m ℝ) (g : m → ℝ) (d : n → ℝ) (D : Matrix.SymmFrobenius n) :
    rltQuadLin G g d D =
      Gᵀ * D.toMatrix * G - Matrix.vecMulVec (Gᵀ *ᵥ d) g - Matrix.vecMulVec g (Gᵀ *ᵥ d) := rfl

@[simp, grind =] lemma rltQuadLin_apply (G : Matrix n m ℝ) (g : m → ℝ) (d : n → ℝ)
    (D : Matrix.SymmFrobenius n) (i j : m) :
    rltQuadLin G g d D i j =
      (Gᵀ * D.toMatrix * G) i j - (Gᵀ *ᵥ d) i * g j - g i * (Gᵀ *ᵥ d) j := rfl

/-- `rltQuadLin G g d D` is a symmetric `m × m` matrix. -/
theorem isSymm_rltQuadLin (G : Matrix n m ℝ) (g : m → ℝ) (d : n → ℝ)
    (D : Matrix.SymmFrobenius n) : (rltQuadLin G g d D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, rltQuadLin_apply]
  have htr : (Gᵀ * D.toMatrix * G)ᵀ = Gᵀ * D.toMatrix * G := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      D.transpose_toMatrix, Matrix.mul_assoc]
  have hsym : (Gᵀ * D.toMatrix * G) j i = (Gᵀ * D.toMatrix * G) i j :=
    congrFun (congrFun htr i) j
  rw [hsym]; ring

@[simp, grind =] lemma rltQuadLin_zero (G : Matrix n m ℝ) (g : m → ℝ) :
    rltQuadLin G g 0 0 = 0 := by ext i j; simp

lemma rltQuadLin_add (G : Matrix n m ℝ) (g : m → ℝ) (d₁ d₂ : n → ℝ)
    (D₁ D₂ : Matrix.SymmFrobenius n) :
    rltQuadLin G g (d₁ + d₂) (D₁ + D₂) = rltQuadLin G g d₁ D₁ + rltQuadLin G g d₂ D₂ := by
  ext i j
  simp only [rltQuadLin_apply, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.mulVec_add,
    Matrix.add_apply, Pi.add_apply]; ring

lemma rltQuadLin_smul (G : Matrix n m ℝ) (g : m → ℝ) (t : ℝ) (d : n → ℝ)
    (D : Matrix.SymmFrobenius n) :
    rltQuadLin G g (t • d) (t • D) = t • rltQuadLin G g d D := by
  ext i j
  simp only [rltQuadLin_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mulVec_smul,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- RLT lifted quadratic constraint matrix
$G^\top X G - (G^\top x) g^\top - g (G^\top x)^\top + g g^\top$. -/
def rltQuadMat (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n) :
    Matrix m m ℝ :=
  Gᵀ * X.toMatrix * G - Matrix.vecMulVec (Gᵀ *ᵥ x) g - Matrix.vecMulVec g (Gᵀ *ᵥ x) +
    Matrix.vecMulVec g g

lemma rltQuadMat_def (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n) :
    rltQuadMat G g x X =
      Gᵀ * X.toMatrix * G - Matrix.vecMulVec (Gᵀ *ᵥ x) g - Matrix.vecMulVec g (Gᵀ *ᵥ x) +
        Matrix.vecMulVec g g := rfl

/-- Decomposition of `rltQuadMat` into its linear part `rltQuadLin` plus the constant `g gᵀ`. -/
theorem rltQuadMat_eq_add_const (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) :
    rltQuadMat G g x X = rltQuadLin G g x X + Matrix.vecMulVec g g := rfl

@[simp, grind =] lemma rltQuadMat_apply (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) (i j : m) :
    rltQuadMat G g x X i j =
      (Gᵀ * X.toMatrix * G) i j - (Gᵀ *ᵥ x) i * g j - g i * (Gᵀ *ᵥ x) j + g i * g j := rfl

/-- `rltQuadMat G g x X` is a symmetric `m × m` matrix. -/
theorem isSymm_rltQuadMat (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) : (rltQuadMat G g x X).IsSymm := by
  rw [rltQuadMat_eq_add_const]
  exact (isSymm_rltQuadLin G g x X).add (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])

/-- Affine shift identity `rltQuadMat G g (x + t • d) (X + t • D) = rltQuadMat + t • rltQuadLin`. -/
theorem rltQuadMat_add_smul (G : Matrix n m ℝ) (g : m → ℝ) (x d : n → ℝ)
    (X D : Matrix.SymmFrobenius n) (t : ℝ) :
    rltQuadMat G g (x + t • d) (X + t • D) = rltQuadMat G g x X + t • rltQuadLin G g d D := by
  rw [rltQuadMat_eq_add_const, rltQuadLin_add, rltQuadLin_smul, rltQuadMat_eq_add_const]; abel

/-- Residual form of `rltQuadMat` in terms of $r = g - G^\top x$:
$G^\top X G + r g^\top + g r^\top - g g^\top$. -/
theorem rltQuadMat_eq_residual (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) :
    rltQuadMat G g x X =
      Gᵀ * X.toMatrix * G + Matrix.vecMulVec (g - Gᵀ *ᵥ x) g +
        Matrix.vecMulVec g (g - Gᵀ *ᵥ x) - Matrix.vecMulVec g g := by
  ext i j
  simp only [rltQuadMat_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply]; ring

/-- On a rank-one lift `(x, symmOuter x)`, `rltQuadMat` factors as `(g - Gᵀ *ᵥ x)(g - Gᵀ *ᵥ x)ᵀ`. -/
theorem rltQuadMat_symmOuter (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) :
    rltQuadMat G g x (symmOuter x) = Matrix.vecMulVec (g - Gᵀ *ᵥ x) (g - Gᵀ *ᵥ x) := by
  have hmul : Gᵀ * (symmOuter x).toMatrix * G = Matrix.vecMulVec (Gᵀ *ᵥ x) (Gᵀ *ᵥ x) := by
    rw [symmOuter_def, transpose_mul_vecMulVec_mul]
  ext i j; simp only [rltQuadMat_apply, hmul, Matrix.vecMulVec_apply, Pi.sub_apply]; ring

/-- On a midpoint cross lift `((1/2) • (v₁ + v₂), symmCross v₁ v₂)`, `rltQuadMat` equals
`(1 / 2) • (r₁ r₂ᵀ + r₂ r₁ᵀ)` where `rₖ = g - Gᵀ *ᵥ vₖ`. -/
theorem rltQuadMat_symmCross (G : Matrix n m ℝ) (g : m → ℝ) (v₁ v₂ : n → ℝ) :
    rltQuadMat G g ((1 / 2 : ℝ) • (v₁ + v₂)) (symmCross v₁ v₂) =
      (1 / 2 : ℝ) •
        (Matrix.vecMulVec (g - Gᵀ *ᵥ v₁) (g - Gᵀ *ᵥ v₂) +
          Matrix.vecMulVec (g - Gᵀ *ᵥ v₂) (g - Gᵀ *ᵥ v₁)) := by
  have hmul : Gᵀ * (symmCross v₁ v₂).toMatrix * G =
      (1 / 2 : ℝ) •
        (Matrix.vecMulVec (Gᵀ *ᵥ v₁) (Gᵀ *ᵥ v₂) + Matrix.vecMulVec (Gᵀ *ᵥ v₂) (Gᵀ *ᵥ v₁)) := by
    rw [symmCross_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      transpose_mul_vecMulVec_mul, transpose_mul_vecMulVec_mul]
  ext i j
  simp only [rltQuadMat_apply, hmul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul]; ring

/-- Feasible polyhedron $\mathcal{F} \subseteq \mathbb{R}^n \times \mathbb{S}^n$ of the RLT
relaxation. -/
def rltFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Set ((n → ℝ) × Matrix.SymmFrobenius n) :=
  {z | Gᵀ *ᵥ z.1 ≤ g ∧ Hᵀ *ᵥ z.1 = h ∧ Hᵀ * z.2.toMatrix = Matrix.vecMulVec h z.1 ∧
    ∀ i j, 0 ≤ rltQuadMat G g z.1 z.2 i j}

lemma rltFeasible_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltFeasible G g H h =
      {z | Gᵀ *ᵥ z.1 ≤ g ∧ Hᵀ *ᵥ z.1 = h ∧ Hᵀ * z.2.toMatrix = Matrix.vecMulVec h z.1 ∧
        ∀ i j, 0 ≤ rltQuadMat G g z.1 z.2 i j} := rfl

@[simp, grind =] lemma mem_rltFeasible_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} {z : (n → ℝ) × Matrix.SymmFrobenius n} :
    z ∈ rltFeasible G g H h ↔
      Gᵀ *ᵥ z.1 ≤ g ∧ Hᵀ *ᵥ z.1 = h ∧ Hᵀ * z.2.toMatrix = Matrix.vecMulVec h z.1 ∧
        ∀ i j, 0 ≤ rltQuadMat G g z.1 z.2 i j := Iff.rfl

/-- Every feasible point `x ∈ qpFeasible` lifts to `(x, symmOuter x) ∈ rltFeasible`. -/
theorem symmOuter_mem_rltFeasible {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    (x, symmOuter x) ∈ rltFeasible G g H h := by
  refine ⟨hx.1, hx.2, by rw [symmOuter_def, transpose_mul_vecMulVec, hx.2], fun i j ↦ ?_⟩
  rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply]
  exact mul_nonneg (sub_nonneg.mpr (hx.1 i)) (sub_nonneg.mpr (hx.1 j))

/-- For any two QP-feasible points `v₁, v₂`, the midpoint cross lift
`((1/2) • (v₁ + v₂), symmCross v₁ v₂)` lies in `rltFeasible`. -/
theorem symmCross_mem_rltFeasible {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ} (hv₁ : v₁ ∈ qpFeasible G g H h) (hv₂ : v₂ ∈ qpFeasible G g H h) :
    ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) ∈ rltFeasible G g H h := by
  refine ⟨fun i ↦ ?_, ?_, ?_, fun i j ↦ ?_⟩
  · simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith [hv₁.1 i, hv₂.1 i]
  · ext k
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      congrFun hv₁.2 k, congrFun hv₂.2 k]; ring
  · rw [symmCross_def, Matrix.mul_smul, Matrix.mul_add, transpose_mul_vecMulVec,
      transpose_mul_vecMulVec, hv₁.2, hv₂.2]
    ext k j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]; ring
  · rw [rltQuadMat_symmCross]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      smul_eq_mul]
    have h₁ : 0 ≤ (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) :=
      mul_nonneg (sub_nonneg.mpr (hv₁.1 i)) (sub_nonneg.mpr (hv₂.1 j))
    have h₂ : 0 ≤ (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) :=
      mul_nonneg (sub_nonneg.mpr (hv₂.1 i)) (sub_nonneg.mpr (hv₁.1 j))
    linarith

/-- Projecting a point of `rltFeasible` onto its first coordinate yields a point of `qpFeasible`. -/
theorem fst_mem_qpFeasible_of_mem_rltFeasible {G : Matrix n m ℝ} {g : m → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible G g H h) : z.1 ∈ qpFeasible G g H h := ⟨hz.1, hz.2.1⟩

/-- The projection of `rltFeasible` onto `n → ℝ` equals `qpFeasible`. -/
theorem image_fst_rltFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Prod.fst '' rltFeasible G g H h = qpFeasible G g H h := by
  ext x
  exact ⟨fun ⟨_, hz, hx⟩ ↦ hx ▸ fst_mem_qpFeasible_of_mem_rltFeasible hz,
    fun hx ↦ ⟨(x, symmOuter x), symmOuter_mem_rltFeasible hx, rfl⟩⟩

/-- `rltFeasible` is nonempty if and only if `qpFeasible` is nonempty. -/
theorem nonempty_rltFeasible_iff (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    (rltFeasible G g H h).Nonempty ↔ (qpFeasible G g H h).Nonempty := by
  rw [← image_fst_rltFeasible G g H h, Set.image_nonempty]

/-- Linear constraint functionals indexing the `TauCeti.polyhedron` presentation of
`rltFeasible`. -/
def rltConstraintFun (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    m ⊕ (p ⊕ p) ⊕ ((p × n) ⊕ (p × n)) ⊕ (m × m) →
      Module.Dual ℝ ((n → ℝ) × Matrix.SymmFrobenius n)
  | Sum.inl i =>
      { toFun := fun z ↦ -(Gᵀ *ᵥ z.1) i
        map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Matrix.mulVec_add, Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  | Sum.inr (Sum.inl (Sum.inl k)) =>
      { toFun := fun z ↦ -(Hᵀ *ᵥ z.1) k
        map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Matrix.mulVec_add, Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  | Sum.inr (Sum.inl (Sum.inr k)) =>
      { toFun := fun z ↦ (Hᵀ *ᵥ z.1) k
        map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, j)))) =>
      { toFun := fun z ↦ -((Hᵀ * z.2.toMatrix) k j - h k * z.1 j)
        map_add' := fun _ _ ↦ by
          simp only [Prod.snd_add, Prod.fst_add, map_add, Matrix.mul_add, Matrix.add_apply,
            Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          simp only [Prod.smul_snd, Prod.smul_fst, map_smul, Matrix.mul_smul, Matrix.smul_apply,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (k, j)))) =>
      { toFun := fun z ↦ (Hᵀ * z.2.toMatrix) k j - h k * z.1 j
        map_add' := fun _ _ ↦ by
          simp only [Prod.snd_add, Prod.fst_add, map_add, Matrix.mul_add, Matrix.add_apply,
            Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          simp only [Prod.smul_snd, Prod.smul_fst, map_smul, Matrix.mul_smul, Matrix.smul_apply,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | Sum.inr (Sum.inr (Sum.inr (i, j))) =>
      { toFun := fun z ↦ rltQuadLin G g z.1 z.2 i j
        map_add' := fun z₁ z₂ ↦ by
          change rltQuadLin G g (z₁.1 + z₂.1) (z₁.2 + z₂.2) i j = _
          rw [rltQuadLin_add, Matrix.add_apply]
        map_smul' := fun t z ↦ by
          change rltQuadLin G g (t • z.1) (t • z.2) i j = _
          rw [rltQuadLin_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply] }

@[simp, grind =] lemma rltConstraintFun_inl (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ)
    (h : p → ℝ) (i : m) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inl i) z = -(Gᵀ *ᵥ z.1) i := rfl
@[simp, grind =] lemma rltConstraintFun_inr_inl_inl (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) (k : p) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inr (Sum.inl (Sum.inl k))) z = -(Hᵀ *ᵥ z.1) k := rfl
@[simp, grind =] lemma rltConstraintFun_inr_inl_inr (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) (k : p) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inr (Sum.inl (Sum.inr k))) z = (Hᵀ *ᵥ z.1) k := rfl
@[simp, grind =] lemma rltConstraintFun_inr_inr_inl_inl (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) (k : p) (j : n) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, j))))) z =
      -((Hᵀ * z.2.toMatrix) k j - h k * z.1 j) := rfl
@[simp, grind =] lemma rltConstraintFun_inr_inr_inl_inr (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) (k : p) (j : n) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inr (Sum.inr (Sum.inl (Sum.inr (k, j))))) z =
      (Hᵀ * z.2.toMatrix) k j - h k * z.1 j := rfl
@[simp, grind =] lemma rltConstraintFun_inr_inr_inr (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) (i j : m) (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltConstraintFun G g H h (Sum.inr (Sum.inr (Sum.inr (i, j)))) z =
      rltQuadLin G g z.1 z.2 i j := rfl

/-- Lower-bound vector for the `TauCeti.polyhedron` presentation of `rltFeasible`. -/
def rltConstraintBound (n : Type*) (g : m → ℝ) (h : p → ℝ) :
    m ⊕ (p ⊕ p) ⊕ ((p × n) ⊕ (p × n)) ⊕ (m × m) → ℝ
  | Sum.inl i => -g i
  | Sum.inr (Sum.inl (Sum.inl k)) => -h k
  | Sum.inr (Sum.inl (Sum.inr k)) => h k
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (i, j))) => -(g i * g j)

@[simp, grind =] lemma rltConstraintBound_inl (n : Type*) (g : m → ℝ) (h : p → ℝ) (i : m) :
    rltConstraintBound n g h (Sum.inl i) = -g i := rfl
@[simp, grind =] lemma rltConstraintBound_inr_inl_inl (n : Type*) (g : m → ℝ) (h : p → ℝ) (k : p) :
    rltConstraintBound n g h (Sum.inr (Sum.inl (Sum.inl k))) = -h k := rfl
@[simp, grind =] lemma rltConstraintBound_inr_inl_inr (n : Type*) (g : m → ℝ) (h : p → ℝ) (k : p) :
    rltConstraintBound n g h (Sum.inr (Sum.inl (Sum.inr k))) = h k := rfl
@[simp, grind =] lemma rltConstraintBound_inr_inr_inl_inl (n : Type*) (g : m → ℝ) (h : p → ℝ)
    (k : p) (j : n) :
    rltConstraintBound n g h (Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, j))))) = 0 := rfl
@[simp, grind =] lemma rltConstraintBound_inr_inr_inl_inr (n : Type*) (g : m → ℝ) (h : p → ℝ)
    (k : p) (j : n) :
    rltConstraintBound n g h (Sum.inr (Sum.inr (Sum.inl (Sum.inr (k, j))))) = 0 := rfl
@[simp, grind =] lemma rltConstraintBound_inr_inr_inr (n : Type*) (g : m → ℝ) (h : p → ℝ)
    (i j : m) :
    rltConstraintBound n g h (Sum.inr (Sum.inr (Sum.inr (i, j)))) = -(g i * g j) := rfl

/-- `rltFeasible G g H h` coincides with `TauCeti.polyhedron` for `rltConstraintFun` and
`rltConstraintBound`. -/
theorem rltFeasible_eq_polyhedron (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltFeasible G g H h =
      TauCeti.polyhedron (rltConstraintFun G g H h) (rltConstraintBound n g h) := by
  ext z
  simp only [mem_rltFeasible_iff, TauCeti.mem_polyhedron, Sum.forall, Prod.forall,
    rltConstraintFun_inl, rltConstraintFun_inr_inl_inl, rltConstraintFun_inr_inl_inr,
    rltConstraintFun_inr_inr_inl_inl, rltConstraintFun_inr_inr_inl_inr,
    rltConstraintFun_inr_inr_inr, rltConstraintBound_inl, rltConstraintBound_inr_inl_inl,
    rltConstraintBound_inr_inl_inr, rltConstraintBound_inr_inr_inl_inl,
    rltConstraintBound_inr_inr_inl_inr, rltConstraintBound_inr_inr_inr,
    Pi.le_def, funext_iff, neg_le_neg_iff]
  constructor
  · rintro ⟨hG, hH, hHX, hQ⟩
    refine ⟨hG, ⟨fun k ↦ (hH k).le, fun k ↦ (hH k).ge⟩,
      ⟨fun k j ↦ ?_, fun k j ↦ ?_⟩, fun i j ↦ ?_⟩
    · have hkj := congrFun (congrFun hHX k) j; rw [Matrix.vecMulVec_apply] at hkj; linarith
    · have hkj := congrFun (congrFun hHX k) j; rw [Matrix.vecMulVec_apply] at hkj; linarith
    · have hq := hQ i j
      rw [rltQuadMat_eq_add_const, Matrix.add_apply, Matrix.vecMulVec_apply] at hq; linarith
  · rintro ⟨hG, ⟨hH₁, hH₂⟩, ⟨hHX₁, hHX₂⟩, hQ⟩
    refine ⟨hG, fun k ↦ le_antisymm (hH₁ k) (hH₂ k), ?_, fun i j ↦ ?_⟩
    · ext k j; rw [Matrix.vecMulVec_apply]; linarith [hHX₁ k j, hHX₂ k j]
    · rw [rltQuadMat_eq_add_const, Matrix.add_apply, Matrix.vecMulVec_apply]; linarith [hQ i j]

/-- `rltFeasible G g H h` is convex. -/
theorem convex_rltFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Convex ℝ (rltFeasible G g H h) := by
  rw [rltFeasible_eq_polyhedron]; exact TauCeti.convex_polyhedron

/-- `rltFeasible G g H h` is closed in `(n → ℝ) × Matrix.SymmFrobenius n`. -/
theorem isClosed_rltFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    IsClosed (rltFeasible G g H h) := by
  rw [rltFeasible_eq_polyhedron]; exact isClosed_of_polyhedron _ _

/-- For finite constraint index types `m` and `p`, `rltFeasible G g H h` is a convex polyhedron. -/
theorem isConvexPolyhedron_rltFeasible [Finite m] [Finite p]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    TauCeti.IsConvexPolyhedron (rltFeasible G g H h) := by
  rw [rltFeasible_eq_polyhedron]; exact isConvexPolyhedron_of_polyhedron _ _

/-- Active-constraint kernel characterization of extreme points of `rltFeasible G g H h`. -/
theorem mem_extremePoints_rltFeasible_iff [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} :
    (x, X) ∈ Set.extremePoints ℝ (rltFeasible G g H h) ↔
      (x, X) ∈ rltFeasible G g H h ∧
        ∀ (d : n → ℝ) (D : Matrix.SymmFrobenius n),
          (∀ i : m, (Gᵀ *ᵥ x) i = g i → (Gᵀ *ᵥ d) i = 0) →
          Hᵀ *ᵥ d = 0 →
          Hᵀ * D.toMatrix = Matrix.vecMulVec h d →
          (∀ i j : m, rltQuadMat G g x X i j = 0 → rltQuadLin G g d D i j = 0) →
          d = 0 ∧ D = 0 := by
  rw [rltFeasible_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff,
    ← rltFeasible_eq_polyhedron]
  refine and_congr_right fun hx ↦ ?_
  rw [Prod.forall]
  refine forall_congr' fun d ↦ forall_congr' fun D ↦ ?_
  have hcond :
      (∀ idx ∈ TauCeti.activeSet (rltConstraintFun G g H h) (rltConstraintBound n g h) (x, X),
        rltConstraintFun G g H h idx (d, D) = 0) ↔
      (∀ i : m, (Gᵀ *ᵥ x) i = g i → (Gᵀ *ᵥ d) i = 0) ∧
        Hᵀ *ᵥ d = 0 ∧
        Hᵀ * D.toMatrix = Matrix.vecMulVec h d ∧
        (∀ i j : m, rltQuadMat G g x X i j = 0 → rltQuadLin G g d D i j = 0) := by
    simp only [TauCeti.mem_activeSet, Sum.forall, Prod.forall,
      rltConstraintFun_inl, rltConstraintFun_inr_inl_inl, rltConstraintFun_inr_inl_inr,
      rltConstraintFun_inr_inr_inl_inl, rltConstraintFun_inr_inr_inl_inr,
      rltConstraintFun_inr_inr_inr, rltConstraintBound_inl, rltConstraintBound_inr_inl_inl,
      rltConstraintBound_inr_inl_inr, rltConstraintBound_inr_inr_inl_inl,
      rltConstraintBound_inr_inr_inl_inr, rltConstraintBound_inr_inr_inr,
      neg_inj, neg_eq_zero, sub_eq_zero, funext_iff]
    have hqeq (i j : m) :
        rltQuadLin G g x X i j = -(g i * g j) ↔ rltQuadMat G g x X i j = 0 := by
      rw [rltQuadMat_eq_add_const, Matrix.add_apply, Matrix.vecMulVec_apply]
      constructor <;> intro hq <;> linarith
    simp only [hqeq]
    constructor
    · rintro ⟨hG, ⟨hH₁, _⟩, ⟨hHX₁, _⟩, hQ⟩
      refine ⟨hG, fun k ↦ hH₁ k (congrFun hx.2.1 k), ?_, hQ⟩
      ext k j; rw [Matrix.vecMulVec_apply]
      exact hHX₁ k j (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hx.2.2.1 k) j)
    · rintro ⟨hG, hH, hHX, hQ⟩
      have hHX' (k : p) (j : n) : (Hᵀ * D.toMatrix) k j = h k * d j := by
        simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hHX k) j
      exact ⟨hG, ⟨fun k _ ↦ hH k, fun k _ ↦ hH k⟩,
        ⟨fun k j _ ↦ hHX' k j, fun k j _ ↦ hHX' k j⟩, hQ⟩
  rw [hcond, Prod.mk_eq_zero]
  tauto

/-- Recession cone $\mathcal{F}_\infty \subseteq \mathbb{R}^n \times \mathbb{S}^n$ of the RLT
relaxation. -/
def rltRecession (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Set ((n → ℝ) × Matrix.SymmFrobenius n) :=
  {z | Gᵀ *ᵥ z.1 ≤ 0 ∧ Hᵀ *ᵥ z.1 = 0 ∧ Hᵀ * z.2.toMatrix - Matrix.vecMulVec h z.1 = 0 ∧
    ∀ i j, 0 ≤ rltQuadLin G g z.1 z.2 i j}

lemma rltRecession_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltRecession G g H h =
      {z | Gᵀ *ᵥ z.1 ≤ 0 ∧ Hᵀ *ᵥ z.1 = 0 ∧ Hᵀ * z.2.toMatrix - Matrix.vecMulVec h z.1 = 0 ∧
        ∀ i j, 0 ≤ rltQuadLin G g z.1 z.2 i j} := rfl

@[simp, grind =] lemma mem_rltRecession_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} {z : (n → ℝ) × Matrix.SymmFrobenius n} :
    z ∈ rltRecession G g H h ↔
      Gᵀ *ᵥ z.1 ≤ 0 ∧ Hᵀ *ᵥ z.1 = 0 ∧ Hᵀ * z.2.toMatrix - Matrix.vecMulVec h z.1 = 0 ∧
        ∀ i j, 0 ≤ rltQuadLin G g z.1 z.2 i j := Iff.rfl

/-- For a nonempty RLT feasible region, its `Set.recessionCone` equals `rltRecession G g H h`. -/
theorem recessionCone_rltFeasible_eq {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} (hne : (rltFeasible G g H h).Nonempty) :
    (Set.recessionCone ℝ (rltFeasible G g H h) : Set ((n → ℝ) × Matrix.SymmFrobenius n)) =
      rltRecession G g H h := by
  rw [rltFeasible_eq_polyhedron,
    recessionCone_of_polyhedron _ _ (rltFeasible_eq_polyhedron G g H h ▸ hne)]
  ext z
  simp only [Set.mem_ofPred_eq, mem_rltRecession_iff, Sum.forall, Prod.forall,
    rltConstraintFun_inl, rltConstraintFun_inr_inl_inl, rltConstraintFun_inr_inl_inr,
    rltConstraintFun_inr_inr_inl_inl, rltConstraintFun_inr_inr_inl_inr,
    rltConstraintFun_inr_inr_inr, Pi.le_def, Pi.zero_apply, funext_iff, neg_nonneg]
  constructor
  · rintro ⟨hG, ⟨hH₁, hH₂⟩, ⟨hHX₁, hHX₂⟩, hQ⟩
    refine ⟨hG, fun k ↦ le_antisymm (hH₁ k) (hH₂ k), ?_, hQ⟩
    ext k j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    linarith [hHX₁ k j, hHX₂ k j]
  · rintro ⟨hG, hH, hHX, hQ⟩
    have hHX' (k : p) (j : n) : (Hᵀ * z.2.toMatrix) k j - h k * z.1 j = 0 := by
      simpa [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] using
        congrFun (congrFun hHX k) j
    exact ⟨hG, ⟨fun k ↦ (hH k).le, fun k ↦ (hH k).ge⟩,
      ⟨fun k j ↦ by linarith [hHX' k j], fun k j ↦ by linarith [hHX' k j]⟩, hQ⟩

/-- Projecting a recession direction of `rltFeasible` onto `n → ℝ` yields a recession direction of
`qpFeasible`. -/
theorem fst_mem_qpRecession_of_mem_rltRecession {G : Matrix n m ℝ} {g : m → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltRecession G g H h) : z.1 ∈ qpRecession G H := ⟨hz.1, hz.2.1⟩

/-- The zero pair `(0, 0)` belongs to `rltRecession G g H h`. -/
theorem zero_mem_rltRecession (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ)
    (h : p → ℝ) : (0 : (n → ℝ) × Matrix.SymmFrobenius n) ∈ rltRecession G g H h :=
  ⟨by simp, by simp, by ext k j; simp, by simp⟩

/-- `rltRecession G g H h` is closed under addition. -/
theorem add_mem_rltRecession {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {w₁ w₂ : (n → ℝ) × Matrix.SymmFrobenius n}
    (hw₁ : w₁ ∈ rltRecession G g H h) (hw₂ : w₂ ∈ rltRecession G g H h) :
    w₁ + w₂ ∈ rltRecession G g H h := by
  refine ⟨by rw [Prod.fst_add, Matrix.mulVec_add]; exact add_nonpos hw₁.1 hw₂.1,
    by rw [Prod.fst_add, Matrix.mulVec_add, hw₁.2.1, hw₂.2.1, add_zero], ?_, fun i j ↦ ?_⟩
  · ext k j
    have h₁ := congrFun (congrFun hw₁.2.2.1 k) j
    have h₂ := congrFun (congrFun hw₂.2.2.1 k) j
    simp only [Prod.snd_add, Prod.fst_add, map_add, Matrix.mul_add, Matrix.sub_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Matrix.zero_apply] at h₁ h₂ ⊢
    linarith
  · rw [Prod.fst_add, Prod.snd_add, rltQuadLin_add, Matrix.add_apply]
    exact add_nonneg (hw₁.2.2.2 i j) (hw₂.2.2.2 i j)

/-- `rltRecession G g H h` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_rltRecession {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {t : ℝ} {w : (n → ℝ) × Matrix.SymmFrobenius n} (ht : 0 ≤ t) (hw : w ∈ rltRecession G g H h) :
    t • w ∈ rltRecession G g H h := by
  refine ⟨by rw [Prod.smul_fst, Matrix.mulVec_smul]; exact fun i ↦
      mul_nonpos_of_nonneg_of_nonpos ht (hw.1 i),
    by rw [Prod.smul_fst, Matrix.mulVec_smul, hw.2.1, smul_zero], ?_, fun i j ↦ ?_⟩
  · ext k j
    have h1 := congrFun (congrFun hw.2.2.1 k) j
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h1 ⊢
    linear_combination t * h1
  · rw [Prod.smul_fst, Prod.smul_snd, rltQuadLin_smul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg ht (hw.2.2.2 i j)

/-- Translating an RLT-feasible point by a nonnegative multiple of an RLT recession direction stays
in `rltFeasible`. -/
theorem add_smul_mem_rltFeasible {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {z w : (n → ℝ) × Matrix.SymmFrobenius n} {t : ℝ}
    (hz : z ∈ rltFeasible G g H h) (hw : w ∈ rltRecession G g H h) (ht : 0 ≤ t) :
    z + t • w ∈ rltFeasible G g H h := by
  have hrec : w ∈ Set.recessionCone ℝ (rltFeasible G g H h) := by
    change w ∈ (Set.recessionCone ℝ (rltFeasible G g H h) : Set _)
    rw [recessionCone_rltFeasible_eq ⟨z, hz⟩]; exact hw
  exact Set.mem_recessionCone.mp hrec z hz t ht

/-! ### Extended-real RLT optimal value and exactness -/

/-- Extended-real optimal value $\ell_R^* \in \mathrm{EReal}$ of `(RLT)`, equal to `⊤` if
infeasible and `⊥` if unbounded below. -/
noncomputable def rltOptVal (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) : EReal :=
  sInf ((fun z ↦ (rltObj Q c z : EReal)) '' rltFeasible G g H h)

lemma rltOptVal_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h = sInf ((fun z ↦ (rltObj Q c z : EReal)) '' rltFeasible G g H h) := rfl

/-- Exactness predicate for the RLT relaxation: $\ell_R^* = \ell^*$. -/
def IsRLTExact (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) : Prop :=
  rltOptVal Q c G g H h = qpOptVal Q c G g H h

lemma isRLTExact_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    IsRLTExact Q c G g H h = (rltOptVal Q c G g H h = qpOptVal Q c G g H h) := rfl

@[simp, grind =] lemma isRLTExact_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} :
    IsRLTExact Q c G g H h ↔ rltOptVal Q c G g H h = qpOptVal Q c G g H h := Iff.rfl

/-- Relaxation lower bound: $\ell_R^* \le \ell^*$. -/
theorem rltOptVal_le_qpOptVal (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h ≤ qpOptVal Q c G g H h := by
  refine sInf_le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(x, symmOuter x), symmOuter_mem_rltFeasible hx, by simp⟩

/-- `rltOptVal` equals `⊤` if and only if `rltFeasible` is empty. -/
theorem rltOptVal_eq_top_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h = ⊤ ↔ rltFeasible G g H h = ∅ := by
  rw [rltOptVal_def]
  refine ⟨fun htop ↦ ?_, fun hemp ↦ by simp [hemp]⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle : sInf ((fun w ↦ (rltObj Q c w : EReal)) '' rltFeasible G g H h) ≤
      (rltObj Q c z : EReal) := sInf_le ⟨z, hz, rfl⟩
  rw [htop] at hle
  exact (EReal.coe_lt_top (rltObj Q c z)).not_ge hle

/-- `rltOptVal` equals `⊥` if and only if `rltObj` takes arbitrarily small values on
`rltFeasible`. -/
theorem rltOptVal_eq_bot_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h = ⊥ ↔ ∀ M : ℝ, ∃ z ∈ rltFeasible G g H h, rltObj Q c z < M := by
  rw [rltOptVal_def]
  constructor
  · intro hbot M
    have hlt : sInf ((fun w ↦ (rltObj Q c w : EReal)) '' rltFeasible G g H h) < (M : EReal) :=
      hbot ▸ EReal.bot_lt_coe M
    obtain ⟨_, ⟨z, hz, rfl⟩, hfz⟩ := sInf_lt_iff.mp hlt
    exact ⟨z, hz, EReal.coe_lt_coe_iff.mp hfz⟩
  · intro hall
    refine (EReal.eq_bot_iff_forall_lt _).mpr fun M ↦ ?_
    obtain ⟨z, hz, hfz⟩ := hall M
    exact (sInf_le ⟨z, hz, rfl⟩ : sInf ((fun w ↦ (rltObj Q c w : EReal)) '' rltFeasible G g H h) ≤
      (rltObj Q c z : EReal)).trans_lt (EReal.coe_lt_coe_iff.mpr hfz)

/-- Every feasible point of `(RLT)` gives an upper bound on `rltOptVal`. -/
theorem rltOptVal_le_of_mem {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {z : (n → ℝ) × Matrix.SymmFrobenius n} (hz : z ∈ rltFeasible G g H h) :
    rltOptVal Q c G g H h ≤ (rltObj Q c z : EReal) :=
  sInf_le ⟨z, hz, rfl⟩

/-- A real number `r` lower-bounds `rltOptVal` iff it lower-bounds `rltObj` on `rltFeasible`. -/
theorem le_rltOptVal_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {r : ℝ} :
    (r : EReal) ≤ rltOptVal Q c G g H h ↔ ∀ z ∈ rltFeasible G g H h, r ≤ rltObj Q c z := by
  simp only [rltOptVal_def, le_sInf_iff, Set.forall_mem_image, EReal.coe_le_coe_iff]

/-- A feasible point `z ∈ rltFeasible` minimizes `rltObj` on `rltFeasible` iff its objective value
equals `rltOptVal`. -/
theorem isMinOn_iff_rltObj_eq_rltOptVal {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {z : (n → ℝ) × Matrix.SymmFrobenius n} (hz : z ∈ rltFeasible G g H h) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) z ↔
      (rltObj Q c z : EReal) = rltOptVal Q c G g H h := by
  refine ⟨fun hmin ↦ le_antisymm ((le_rltOptVal_iff).mpr fun w hw ↦ hmin hw)
    (rltOptVal_le_of_mem hz), fun heq w hw ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (heq ▸ rltOptVal_le_of_mem hw)

/-- `rltOptVal` is finite (`≠ ⊤` and `≠ ⊥`) iff `rltFeasible` is nonempty and `rltObj` is bounded
below on it. -/
theorem rltOptVal_ne_top_and_ne_bot_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltOptVal Q c G g H h ≠ ⊤ ∧ rltOptVal Q c G g H h ≠ ⊥ ↔
      (rltFeasible G g H h).Nonempty ∧ BddBelow (rltObj Q c '' rltFeasible G g H h) := by
  rw [ne_eq, rltOptVal_eq_top_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty,
    ne_eq, rltOptVal_eq_bot_iff]
  refine and_congr_right fun _ ↦ ?_
  push Not
  simp only [BddBelow, Set.Nonempty, lowerBounds, Set.forall_mem_image, Set.mem_ofPred_eq]

end RLTFeasible

end Papers.arxiv_2303_15073
