module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Hilbert–Schmidt Inner Product, Gram Matrices, and Finite-Dimensional Convex Hulls

Foundational linear-algebraic and convex-geometric results for `arXiv:2305.05795v1`:

1. **Hilbert–Schmidt inner product and Kronecker multiplicativity**: `hsInner` on
   `CStarMatrix m n ℂ`, isometric embedding `hsToEuclidean` into `EuclideanSpace ℂ (m × n)`,
   and multiplicativity `hsInner_kronecker` under Kronecker products.
2. **Gram matrices and Kronecker products**: invertibility characterization of linear
   independence (`linearIndependent_iff_isUnit_gram`), Kronecker product formula for Gram matrices
   of Kronecker-product families (`gram_hsToEuclidean_kronecker`), and linear independence of
   Kronecker products of vector families (`linearIndependent_kronecker`,
   `linearIndependent_kronecker_iff`).
3. **Minkowski–Krein–Milman theorem in finite dimensions**: every compact convex subset of a
   finite-dimensional complex normed space equals the convex hull of its extreme points
   (`convexHull_extremePoints_eq_of_isCompact`).

## Main declarations

- `hsInner`, `hsToEuclidean`, `inner_hsToEuclidean`, `hsInner_kronecker`.
- `linearIndependent_iff_isUnit_gram`, `gram_hsToEuclidean_kronecker`,
  `linearIndependent_kronecker`, `linearIndependent_kronecker_iff`.
- `convexHull_extremePoints_eq_of_isCompact`.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 2.1 and Section 2.2:
- `\label{equation: HS multiplicativity}`: `hsInner_kronecker`.
- `\label{lemma: gram matrix}`: `linearIndependent_iff_isUnit_gram`.
- `\label{lemma: Gram tensor}`: `gram_hsToEuclidean_kronecker`.
- `\label{lemma: tensor of l.i. vectors}`: `linearIndependent_kronecker`,
  `linearIndependent_kronecker_iff`.
- `\label{theorem: convex hull}`: `convexHull_extremePoints_eq_of_isCompact`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2305_05795

/-! ### Hilbert–Schmidt inner product and Euclidean embedding -/

section HilbertSchmidt

/-- The Hilbert–Schmidt inner product $\langle A, B \rangle = \mathrm{tr}(A^\dagger B)$ on
`CStarMatrix m n ℂ`, antilinear in the first argument and linear in the second. -/
def hsInner {m n : Type*} [Fintype m] [Fintype n]
    (A B : CStarMatrix m n ℂ) : ℂ :=
  CStarMatrix.trace (A.conjTranspose * B)

/-- Definitional unfolding of `hsInner`. -/
theorem hsInner_def {m n : Type*} [Fintype m] [Fintype n]
    (A B : CStarMatrix m n ℂ) :
    hsInner A B = CStarMatrix.trace (A.conjTranspose * B) := rfl

/-- Entrywise expansion of `hsInner A B`. -/
theorem hsInner_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A B : CStarMatrix m n ℂ) :
    hsInner A B = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
  rw [hsInner_def, CStarMatrix.trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    CStarMatrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- Canonical `ℂ`-linear equivalence from `CStarMatrix m n ℂ` to `EuclideanSpace ℂ (m × n)`
carrying `hsInner` to the standard Euclidean inner product. -/
def hsToEuclidean (m n : Type*) :
    CStarMatrix m n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × n) where
  toFun A := WithLp.toLp 2 fun p : m × n ↦ A p.1 p.2
  invFun v := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v (i, j))
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl

/-- Pointwise evaluation of `hsToEuclidean`. -/
@[simp, grind =] theorem hsToEuclidean_apply {m n : Type*}
    (A : CStarMatrix m n ℂ) (p : m × n) :
    hsToEuclidean m n A p = A p.1 p.2 := rfl

/-- Pointwise evaluation of `(hsToEuclidean m n).symm`. -/
@[simp, grind =] theorem hsToEuclidean_symm_apply {m n : Type*}
    (v : EuclideanSpace ℂ (m × n)) (i : m) (j : n) :
    (hsToEuclidean m n).symm v i j = v (i, j) := rfl

/-- The Euclidean inner product on `hsToEuclidean` equals `hsInner`. -/
@[simp] theorem inner_hsToEuclidean {m n : Type*} [Fintype m] [Fintype n]
    (A B : CStarMatrix m n ℂ) :
    ⟪hsToEuclidean m n A, hsToEuclidean m n B⟫_ℂ = hsInner A B := by
  rw [PiLp.inner_apply, hsInner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Multiplicativity of the Hilbert–Schmidt inner product under Kronecker products
(`\label{equation: HS multiplicativity}`):
$\langle A \otimes B, A' \otimes B' \rangle = \langle A, A' \rangle \langle B, B' \rangle$. -/
theorem hsInner_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A A' : Matrix m₁ n₁ ℂ) (B B' : Matrix m₂ n₂ ℂ) :
    hsInner (CStarMatrix.ofMatrix (A ⊗ₖ B)) (CStarMatrix.ofMatrix (A' ⊗ₖ B')) =
      hsInner (CStarMatrix.ofMatrix A) (CStarMatrix.ofMatrix A') *
        hsInner (CStarMatrix.ofMatrix B) (CStarMatrix.ofMatrix B') := by
  simp only [hsInner_def, CStarMatrix.trace_def]
  change ((A ⊗ₖ B)ᴴ * (A' ⊗ₖ B')).trace = (Aᴴ * A').trace * (Bᴴ * B').trace
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

end HilbertSchmidt

/-! ### Gram matrices and linear independence of Kronecker products -/

section GramKronecker

/-- Lemma 2.1 (`\label{lemma: gram matrix}`): in a complex inner product space, a finite family of
vectors is linearly independent if and only if its Gram matrix is invertible. -/
theorem linearIndependent_iff_isUnit_gram {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) :
    LinearIndependent ℂ v ↔ IsUnit (Matrix.gram ℂ v) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Lemma 2.2 (`\label{lemma: Gram tensor}`): the Gram matrix of a Kronecker-product family
$(A_i \otimes B_j)_{(i,j)}$ is the Kronecker product of the Gram matrices of $(A_i)_i$ and
$(B_j)_j$. -/
theorem gram_hsToEuclidean_kronecker {m₁ n₁ m₂ n₂ ι κ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (v : ι → CStarMatrix m₁ n₁ ℂ) (w : κ → CStarMatrix m₂ n₂ ℂ) :
    Matrix.gram ℂ (fun p : ι × κ ↦ hsToEuclidean (m₁ × m₂) (n₁ × n₂)
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (v p.1) ⊗ₖ
        CStarMatrix.ofMatrix.symm (w p.2)))) =
      Matrix.gram ℂ (hsToEuclidean m₁ n₁ ∘ v) ⊗ₖ Matrix.gram ℂ (hsToEuclidean m₂ n₂ ∘ w) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.gram_apply, Matrix.kronecker_apply, Function.comp_apply,
    inner_hsToEuclidean]
  exact hsInner_kronecker (CStarMatrix.ofMatrix.symm (v i)) (CStarMatrix.ofMatrix.symm (v i'))
    (CStarMatrix.ofMatrix.symm (w j)) (CStarMatrix.ofMatrix.symm (w j'))

/-- Forward direction of Lemma 2.3 (`\label{lemma: tensor of l.i. vectors}`): the Kronecker
product of two linearly independent finite families of matrices is linearly independent. -/
theorem linearIndependent_kronecker {m₁ n₁ m₂ n₂ ι κ : Type*}
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] [Finite ι] [Finite κ]
    {v : ι → CStarMatrix m₁ n₁ ℂ} {w : κ → CStarMatrix m₂ n₂ ℂ}
    (hv : LinearIndependent ℂ v) (hw : LinearIndependent ℂ w) :
    LinearIndependent ℂ (fun p : ι × κ ↦ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (v p.1) ⊗ₖ CStarMatrix.ofMatrix.symm (w p.2))) := by
  classical
  have := Fintype.ofFinite m₁
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n₂
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hv' : LinearIndependent ℂ (hsToEuclidean m₁ n₁ ∘ v) :=
    ((hsToEuclidean m₁ n₁).toLinearMap.linearIndependent_iff (hsToEuclidean m₁ n₁).ker).mpr hv
  have hw' : LinearIndependent ℂ (hsToEuclidean m₂ n₂ ∘ w) :=
    ((hsToEuclidean m₂ n₂).toLinearMap.linearIndependent_iff (hsToEuclidean m₂ n₂).ker).mpr hw
  rw [← (hsToEuclidean (m₁ × m₂) (n₁ × n₂)).toLinearMap.linearIndependent_iff
      (hsToEuclidean (m₁ × m₂) (n₁ × n₂)).ker,
    ← Matrix.det_gram_ne_zero_iff_linearIndependent]
  change (Matrix.gram ℂ (fun p : ι × κ ↦ hsToEuclidean (m₁ × m₂) (n₁ × n₂)
    (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (v p.1) ⊗ₖ
      CStarMatrix.ofMatrix.symm (w p.2))))).det ≠ 0
  rw [gram_hsToEuclidean_kronecker, Matrix.det_kronecker]
  exact mul_ne_zero
    (pow_ne_zero _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv'))
    (pow_ne_zero _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hw'))

/-- Lemma 2.3 (`\label{lemma: tensor of l.i. vectors}`): for nonempty finite index sets, the
Kronecker product family $(v_i \otimes w_j)_{i,j}$ is linearly independent if and only if both
$(v_i)_i$ and $(w_j)_j$ are linearly independent. -/
theorem linearIndependent_kronecker_iff {m₁ n₁ m₂ n₂ ι κ : Type*}
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
    (v : ι → CStarMatrix m₁ n₁ ℂ) (w : κ → CStarMatrix m₂ n₂ ℂ) :
    LinearIndependent ℂ (fun p : ι × κ ↦ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (v p.1) ⊗ₖ CStarMatrix.ofMatrix.symm (w p.2))) ↔
      LinearIndependent ℂ v ∧ LinearIndependent ℂ w := by
  classical
  have := Fintype.ofFinite m₁
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n₂
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine ⟨fun hvw ↦ ?_, fun ⟨hv, hw⟩ ↦ linearIndependent_kronecker hv hw⟩
  rw [← (hsToEuclidean (m₁ × m₂) (n₁ × n₂)).toLinearMap.linearIndependent_iff
      (hsToEuclidean (m₁ × m₂) (n₁ × n₂)).ker,
    ← Matrix.det_gram_ne_zero_iff_linearIndependent] at hvw
  change (Matrix.gram ℂ (fun p : ι × κ ↦ hsToEuclidean (m₁ × m₂) (n₁ × n₂)
    (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (v p.1) ⊗ₖ
      CStarMatrix.ofMatrix.symm (w p.2))))).det ≠ 0 at hvw
  rw [gram_hsToEuclidean_kronecker, Matrix.det_kronecker, mul_ne_zero_iff] at hvw
  rw [← (hsToEuclidean m₁ n₁).toLinearMap.linearIndependent_iff (hsToEuclidean m₁ n₁).ker,
    ← (hsToEuclidean m₂ n₂).toLinearMap.linearIndependent_iff (hsToEuclidean m₂ n₂).ker,
    ← Matrix.det_gram_ne_zero_iff_linearIndependent,
    ← Matrix.det_gram_ne_zero_iff_linearIndependent]
  refine ⟨fun h0 ↦ hvw.1 ?_, fun h0 ↦ hvw.2 ?_⟩
  · have hpow : (0 : ℂ) ^ Fintype.card κ = 0 := zero_pow Fintype.card_ne_zero
    exact h0 ▸ hpow
  · have hpow : (0 : ℂ) ^ Fintype.card ι = 0 := zero_pow Fintype.card_ne_zero
    exact h0 ▸ hpow

end GramKronecker

/-! ### Finite-dimensional Krein–Milman / Minkowski convex hull theorem -/

section FiniteDimConvexHull

private lemma nonempty_interior_of_span_eq_top
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {C : Set W} (hC_conv : Convex ℝ C) (h0C : (0 : W) ∈ C)
    (hspan : Submodule.span ℝ C = ⊤) :
    (interior C).Nonempty := by
  have hvec : vectorSpan ℝ C = ⊤ := by
    rw [← hspan]
    refine le_antisymm ?_
      (Submodule.span_le.mpr fun a ha ↦ by simpa using vsub_mem_vectorSpan ℝ ha h0C)
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have haff : affineSpan ℝ C = ⊤ :=
    AffineSubspace.ext_of_direction_eq
      (by rw [direction_affineSpan, hvec, AffineSubspace.direction_top])
      ⟨0, subset_affineSpan ℝ C h0C, AffineSubspace.mem_top ℝ W 0⟩
  obtain ⟨w₀, hw₀⟩ := Set.Nonempty.intrinsicInterior hC_conv ⟨0, h0C⟩
  obtain ⟨q₀, hq₀_int, rfl⟩ := mem_intrinsicInterior.mp hw₀
  let f : W → affineSpan ℝ C := fun w ↦ ⟨w, haff ▸ AffineSubspace.mem_top ℝ W w⟩
  have hf_cont : Continuous f :=
    continuous_id.subtype_mk fun w ↦ haff ▸ AffineSubspace.mem_top ℝ W w
  have hopen_pre : IsOpen (f ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C))) :=
    isOpen_interior.preimage hf_cont
  have hsub : f ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ⊆ C :=
    fun w hw ↦ interior_subset (s := ((↑) ⁻¹' C : Set (affineSpan ℝ C))) hw
  refine ⟨(q₀ : W), interior_maximal hsub hopen_pre ?_⟩
  simpa [f] using hq₀_int

private lemma exists_exposed_face_lt_of_zero_not_mem_interior
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {C : Set W} (hC_conv : Convex ℝ C) (hspan : Submodule.span ℝ C = ⊤) (h0C : (0 : W) ∈ C)
    (h0_nint : (0 : W) ∉ interior C) :
    ∃ F : Set W, IsExposed ℝ C F ∧ (0 : W) ∈ F ∧
      Module.finrank ℝ (Submodule.span ℝ F) < Module.finrank ℝ W := by
  obtain ⟨f, hfu_lt⟩ :=
    geometric_hahn_banach_open_point hC_conv.interior isOpen_interior h0_nint
  have hf0 : f 0 = 0 := map_zero f
  have hint_ne : (interior C).Nonempty := nonempty_interior_of_span_eq_top hC_conv h0C hspan
  have hcl : closure (interior C) = closure C :=
    hC_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne
  have hle0 : ∀ y ∈ C, f y ≤ 0 := by
    intro y hyC
    have hy_cl : y ∈ closure (interior C) := hcl ▸ subset_closure hyC
    have hfy_le : f y ≤ f 0 :=
      (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
        (fun z hz ↦ (hfu_lt z hz).le) hy_cl
    exact hf0 ▸ hfy_le
  let F : Set W := {y ∈ C | ∀ z ∈ C, f z ≤ f y}
  have hF_exp : IsExposed ℝ C F := fun _ ↦ ⟨f, rfl⟩
  have h0F : (0 : W) ∈ F := ⟨h0C, fun z hz ↦ (hle0 z hz).trans (by simp [hf0])⟩
  have hF_ker : Submodule.span ℝ F ≤ LinearMap.ker f.toLinearMap := by
    refine Submodule.span_le.mpr fun y hyF ↦ ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact le_antisymm (hle0 y hyF.1) (by simpa [hf0] using hyF.2 0 h0C)
  have hker_lt : LinearMap.ker f.toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hf_zero : ∀ w : W, f w = 0 := fun w ↦ by
      have hw : w ∈ LinearMap.ker f.toLinearMap := htop ▸ Submodule.mem_top
      simpa using hw
    obtain ⟨w₀, hw₀⟩ := hint_ne
    have hlt := hfu_lt w₀ hw₀
    rw [hf_zero w₀, hf0] at hlt
    exact lt_irrefl _ hlt
  refine ⟨F, hF_exp, h0F, ?_⟩
  calc Module.finrank ℝ (Submodule.span ℝ F)
      ≤ Module.finrank ℝ (LinearMap.ker f.toLinearMap) := Submodule.finrank_mono hF_ker
    _ < Module.finrank ℝ (⊤ : Submodule ℝ W) := Submodule.finrank_lt_finrank_of_lt hker_lt
    _ = Module.finrank ℝ W := finrank_top ℝ W

private lemma affineEquiv_image_extremePoints
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ᵃ[ℝ] V) (s : Set V) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  simp only [Set.mem_image, mem_extremePoints]
  constructor
  · rintro ⟨x, ⟨hxS, hxExt⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
    have h1 : AffineMap.lineMap x₁ x₂ b = a • x₁ + b • x₂ := by
      rw [AffineMap.lineMap_apply_module, ← hab]; module
    have h2 : AffineMap.lineMap (e.toAffineMap x₁) (e.toAffineMap x₂) b =
        a • e x₁ + b • e x₂ := by
      rw [AffineMap.lineMap_apply_module, ← hab]; simp [AffineEquiv.coe_toAffineMap]
    have hmix' : a • x₁ + b • x₂ = x := e.injective (by
      rw [← h1]
      change e.toAffineMap (AffineMap.lineMap x₁ x₂ b) = e.toAffineMap x
      rw [e.toAffineMap.apply_lineMap, h2, hmix]
      rfl)
    obtain ⟨rfl, rfl⟩ := hxExt x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix'⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hyExt⟩
    refine ⟨x, ⟨hxS, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩, rfl⟩
    have h1 : AffineMap.lineMap x₁ x₂ b = a • x₁ + b • x₂ := by
      rw [AffineMap.lineMap_apply_module, ← hab]; module
    have h2 : AffineMap.lineMap (e.toAffineMap x₁) (e.toAffineMap x₂) b =
        a • e x₁ + b • e x₂ := by
      rw [AffineMap.lineMap_apply_module, ← hab]; simp [AffineEquiv.coe_toAffineMap]
    have hmix' : a • e x₁ + b • e x₂ = e x := by
      rw [← h2]
      change AffineMap.lineMap (e.toAffineMap x₁) (e.toAffineMap x₂) b = e.toAffineMap x
      rw [← e.toAffineMap.apply_lineMap, h1, hmix]
    obtain ⟨h1', h2'⟩ := hyExt (e x₁) ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩
      ⟨a, b, ha, hb, hab, hmix'⟩
    exact ⟨e.injective h1', e.injective h2'⟩

private lemma mem_convexHull_extremePoints_of_finrank_le :
    ∀ (d : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {C : Set V}, Convex ℝ C → IsCompact C → Module.finrank ℝ (Submodule.span ℝ C) ≤ d →
      (0 : V) ∈ C → ∀ x ∈ C, x ∈ convexHull ℝ (C.extremePoints ℝ)
  | 0, V, _, _, _, C, hC_conv, _, hdim, h0C, x, hxC => by
      have h0 : Module.finrank ℝ (Submodule.span ℝ C) = 0 := Nat.le_zero.mp hdim
      have hbot : Submodule.span ℝ C = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hC_sub : C ⊆ {0} := fun y hyC ↦ by
        have hy_bot : y ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.subset_span hyC
        rw [Submodule.mem_bot] at hy_bot
        exact Set.mem_singleton_iff.mpr hy_bot
      have hx0 : x = 0 := Set.mem_singleton_iff.mp (hC_sub hxC)
      have h0_ext : (0 : V) ∈ C.extremePoints ℝ := by
        refine mem_extremePoints.mpr ⟨h0C, fun y hyC z hzC _ ↦ ?_⟩
        exact ⟨Set.mem_singleton_iff.mp (hC_sub hyC), Set.mem_singleton_iff.mp (hC_sub hzC)⟩
      exact hx0 ▸ subset_convexHull ℝ _ h0_ext
  | d + 1, V, _, _, _, C, hC_conv, hC_comp, hdim, h0C, x, hxC => by
      let W : Submodule ℝ V := Submodule.span ℝ C
      let C_W : Set W := (↑) ⁻¹' C
      have hCW_conv : Convex ℝ C_W := hC_conv.linear_preimage W.subtype
      have hCW_comp : IsCompact C_W :=
        W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hC_comp
      have h0CW : (0 : W) ∈ C_W := h0C
      have hxCW : (⟨x, Submodule.subset_span hxC⟩ : W) ∈ C_W := hxC
      have hCW_span : Submodule.span ℝ C_W = ⊤ := by
        refine eq_top_iff.mpr fun w _ ↦ ?_
        have hw : (w : V) ∈ Submodule.span ℝ C := w.2
        rw [Submodule.mem_span_set] at hw ⊢
        obtain ⟨c, hc_supp, hc_sum⟩ := hw
        refine ⟨c.comapDomain Subtype.val Subtype.val_injective.injOn, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hu
          exact hc_supp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hu))
        · apply Subtype.ext
          rw [← hc_sum]
          simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul]
          refine Finset.sum_bij (fun u _ ↦ (u : V)) ?_ ?_ ?_ ?_
          · intro u hu
            rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hu
            exact Finsupp.mem_support_iff.mpr hu
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro v hv
            have hvC : v ∈ C := hc_supp (Finset.mem_coe.mpr hv)
            refine ⟨⟨v, Submodule.subset_span hvC⟩, ?_, rfl⟩
            rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
            exact Finsupp.mem_support_iff.mp hv
          · intro u _; rfl
      have h_frontier : ∀ y ∈ C_W, y ∉ interior C_W →
          y ∈ convexHull ℝ (C_W.extremePoints ℝ) := by
        intro y hyCW hy_nint
        let e : W ≃ᵃ[ℝ] W := AffineEquiv.vaddConst ℝ (-y)
        let T : Set W := e '' C_W
        have hT_eq_trans : T = (fun z : W ↦ -y + z) '' C_W := by
          ext z; simp [T, e, add_comm]
        have hT_conv : Convex ℝ T := hT_eq_trans ▸ hCW_conv.translate (-y)
        have hT_comp : IsCompact T :=
          hT_eq_trans ▸ hCW_comp.image (continuous_const.add continuous_id)
        have h0T : (0 : W) ∈ T := ⟨y, hyCW, by simp [e]⟩
        have h0_nintT : (0 : W) ∉ interior T := by
          intro h0_int
          have heqT : T = Homeomorph.addLeft (-y) '' C_W := hT_eq_trans
          rw [heqT, ← Homeomorph.image_interior] at h0_int
          obtain ⟨z, hz_int, hzy⟩ := h0_int
          have : z = y := eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hzy)
          exact hy_nint (this ▸ hz_int)
        have hT_span : Submodule.span ℝ T = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hy_mem : -y ∈ Submodule.span ℝ T := by
            have h0y : e 0 ∈ T := ⟨0, h0CW, rfl⟩
            have hyT : -y ∈ T := by simpa [e] using h0y
            exact Submodule.subset_span hyT
          have hwy : w + y ∈ Submodule.span ℝ C_W := hCW_span ▸ Submodule.mem_top
          rw [Submodule.mem_span_set (R := ℝ) (M := W)] at hwy
          obtain ⟨c, hc_supp, hc_sum⟩ := hwy
          have heq_w : w = (c.sum fun (z : W) (r : ℝ) ↦ (r • (-y + z) : W)) +
              (1 - c.sum fun (_ : W) (r : ℝ) ↦ r) • (-y) := by
            simp only [Finsupp.sum, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
              sub_smul, one_smul] at hc_sum ⊢
            rw [hc_sum]
            abel
          rw [heq_w]
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun z hz ↦ ?_)
            (Submodule.smul_mem _ _ hy_mem)
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨z, hc_supp (Finset.mem_coe.mpr hz), by simp [e, add_comm]⟩
        obtain ⟨F_T, hFT_exp, h0FT, hFT_lt⟩ :=
          exists_exposed_face_lt_of_zero_not_mem_interior hT_conv hT_span h0T h0_nintT
        have hFT_ext : IsExtreme ℝ T F_T := hFT_exp.isExtreme
        have hFT_conv : Convex ℝ F_T := by
          obtain ⟨f, rfl⟩ := hFT_exp ⟨0, h0FT⟩
          refine fun a ha b hb u v hu hv huv ↦
            ⟨hT_conv ha.1 hb.1 hu hv huv, fun z hz ↦ ?_⟩
          simp only [map_add, map_smul, smul_eq_mul]
          have h1 : u * f z ≤ u * f a := mul_le_mul_of_nonneg_left (ha.2 z hz) hu
          have h2 : v * f z ≤ v * f b := mul_le_mul_of_nonneg_left (hb.2 z hz) hv
          have h3 : (u + v) * f z = f z := by rw [huv, one_mul]
          linarith
        have hFT_comp : IsCompact F_T := hFT_exp.isCompact hT_comp
        have hdimW : Module.finrank ℝ W ≤ d + 1 := by
          simpa [W] using hdim
        have h0_hull_FT : (0 : W) ∈ convexHull ℝ (F_T.extremePoints ℝ) :=
          mem_convexHull_extremePoints_of_finrank_le d hFT_conv hFT_comp
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le hFT_lt hdimW)) h0FT (0 : W) h0FT
        have h0_hull_T : (0 : W) ∈ convexHull ℝ (T.extremePoints ℝ) :=
          convexHull_mono hFT_ext.extremePoints_subset_extremePoints h0_hull_FT
        dsimp only [T] at h0_hull_T
        rw [← affineEquiv_image_extremePoints e, ← AffineEquiv.coe_toAffineMap,
          ← e.toAffineMap.image_convexHull] at h0_hull_T
        obtain ⟨z, hz_hull, hzy⟩ := h0_hull_T
        have hzy_eq : z = y := by
          have : z + (-y) = 0 := hzy
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
        exact hzy_eq ▸ hz_hull
      have h_transfer : ∀ y ∈ convexHull ℝ (C_W.extremePoints ℝ),
          (y : V) ∈ convexHull ℝ (C.extremePoints ℝ) := by
        intro y hy
        have himg : (y : V) ∈ W.subtype '' convexHull ℝ (C_W.extremePoints ℝ) := ⟨y, hy, rfl⟩
        rw [W.subtype.image_convexHull] at himg
        refine convexHull_mono (fun z hz ↦ ?_) himg
        obtain ⟨w, hw_ext, rfl⟩ := hz
        refine (TauCeti.mem_extremePoints_iff_linearMap_mem_extremePoints w
          (IsExtreme.rfl (A := C)) W.subtype Subtype.val_injective
          (fun u ↦ Iff.rfl) (fun u hu ↦ hu) ?_).mp hw_ext
        intro u huC
        exact ⟨⟨u, Submodule.subset_span huC⟩, rfl⟩
      by_cases hx_int : (⟨x, Submodule.subset_span hxC⟩ : W) ∈ interior C_W
      · by_cases hdim0 : Module.finrank ℝ W = 0
        · exact mem_convexHull_extremePoints_of_finrank_le 0 hC_conv hC_comp
            (by simpa [W] using hdim0.le) h0C x hxC
        · have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hdim0)
          obtain ⟨v, hv0⟩ := exists_ne (0 : W)
          let p₀ : W := ⟨x, Submodule.subset_span hxC⟩
          let S₁ : Set ℝ := {t : ℝ | p₀ + t • v ∈ C_W}
          let S₂ : Set ℝ := {t : ℝ | p₀ - t • v ∈ C_W}
          have hS₁_comp : IsCompact S₁ := by
            refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
            · exact hCW_comp.isClosed.preimage
                (continuous_const.add (continuous_id.smul continuous_const))
            · obtain ⟨R, hR⟩ := hCW_comp.isBounded.subset_closedBall 0
              rw [isBounded_iff_forall_norm_le]
              refine ⟨(R + ‖p₀‖) / ‖v‖, fun t ht ↦ ?_⟩
              have hxR : ‖p₀ + t • v‖ ≤ R := by simpa using hR ht
              have htv : ‖t‖ * ‖v‖ ≤ R + ‖p₀‖ := by
                rw [← norm_smul]
                calc ‖t • v‖ = ‖(p₀ + t • v) - p₀‖ := by rw [add_sub_cancel_left]
                  _ ≤ ‖p₀ + t • v‖ + ‖p₀‖ := norm_sub_le _ _
                  _ ≤ R + ‖p₀‖ := by linarith
              exact (le_div_iff₀ (norm_pos_iff.mpr hv0)).mpr htv
          have hS₂_comp : IsCompact S₂ := by
            refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
            · exact hCW_comp.isClosed.preimage
                (continuous_const.sub (continuous_id.smul continuous_const))
            · obtain ⟨R, hR⟩ := hCW_comp.isBounded.subset_closedBall 0
              rw [isBounded_iff_forall_norm_le]
              refine ⟨(R + ‖p₀‖) / ‖v‖, fun t ht ↦ ?_⟩
              have hxR : ‖p₀ - t • v‖ ≤ R := by simpa using hR ht
              have htv : ‖t‖ * ‖v‖ ≤ R + ‖p₀‖ := by
                rw [← norm_smul]
                calc ‖t • v‖ = ‖p₀ - (p₀ - t • v)‖ := by rw [sub_sub_cancel]
                  _ ≤ ‖p₀‖ + ‖p₀ - t • v‖ := norm_sub_le _ _
                  _ ≤ R + ‖p₀‖ := by linarith
              exact (le_div_iff₀ (norm_pos_iff.mpr hv0)).mpr htv
          have hp₀CW : p₀ ∈ C_W := hxCW
          have h0_S₁ : (0 : ℝ) ∈ S₁ := by simp [S₁, hp₀CW]
          have h0_S₂ : (0 : ℝ) ∈ S₂ := by simp [S₂, hp₀CW]
          set t₁ := sSup S₁
          set t₂ := sSup S₂
          have ht₁_mem : t₁ ∈ S₁ := hS₁_comp.sSup_mem ⟨0, h0_S₁⟩
          have ht₂_mem : t₂ ∈ S₂ := hS₂_comp.sSup_mem ⟨0, h0_S₂⟩
          have ht₁_nonneg : 0 ≤ t₁ := le_csSup hS₁_comp.bddAbove h0_S₁
          have ht₂_nonneg : 0 ≤ t₂ := le_csSup hS₂_comp.bddAbove h0_S₂
          set x₁ := p₀ + t₁ • v
          set x₂ := p₀ - t₂ • v
          have hx₁_nint : x₁ ∉ interior C_W := by
            intro hx₁_int
            have hopen : IsOpen {t : ℝ | x₁ + t • v ∈ interior C_W} :=
              isOpen_interior.preimage
                (continuous_const.add (continuous_id.smul continuous_const))
            have h0_open : (0 : ℝ) ∈ {t : ℝ | x₁ + t • v ∈ interior C_W} := by
              simpa using hx₁_int
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_open
            have hhalf : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
              linarith
            have hmemC : x₁ + (δ / 2) • v ∈ C_W := interior_subset (hδ_sub hhalf)
            have heq_pt : x₁ + (δ / 2) • v = p₀ + (t₁ + δ / 2) • v := by
              dsimp only [x₁]; rw [add_smul]; abel
            rw [heq_pt] at hmemC
            linarith [le_csSup hS₁_comp.bddAbove hmemC]
          have hx₂_nint : x₂ ∉ interior C_W := by
            intro hx₂_int
            have hopen : IsOpen {t : ℝ | x₂ - t • v ∈ interior C_W} :=
              isOpen_interior.preimage
                (continuous_const.sub (continuous_id.smul continuous_const))
            have h0_open : (0 : ℝ) ∈ {t : ℝ | x₂ - t • v ∈ interior C_W} := by
              simpa using hx₂_int
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_open
            have hhalf : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
              linarith
            have hmemC : x₂ - (δ / 2) • v ∈ C_W := interior_subset (hδ_sub hhalf)
            have heq_pt : x₂ - (δ / 2) • v = p₀ - (t₂ + δ / 2) • v := by
              dsimp only [x₂]; rw [add_smul]; abel
            rw [heq_pt] at hmemC
            linarith [le_csSup hS₂_comp.bddAbove hmemC]
          have hx₁_hull : x₁ ∈ convexHull ℝ (C_W.extremePoints ℝ) :=
            h_frontier x₁ ht₁_mem hx₁_nint
          have hx₂_hull : x₂ ∈ convexHull ℝ (C_W.extremePoints ℝ) :=
            h_frontier x₂ ht₂_mem hx₂_nint
          have hp₀_hull : p₀ ∈ convexHull ℝ (C_W.extremePoints ℝ) := by
            by_cases hsum : t₁ + t₂ = 0
            · have ht₁0 : t₁ = 0 := by linarith
              have hp_eq : p₀ = x₁ := by simp [x₁, ht₁0]
              exact hp_eq ▸ hx₁_hull
            · have hsum_pos : 0 < t₁ + t₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
              have hcomb : (t₂ / (t₁ + t₂)) • x₁ + (t₁ / (t₁ + t₂)) • x₂ = p₀ := by
                dsimp only [x₁, x₂]
                rw [smul_add, smul_sub, ← mul_smul, ← mul_smul]
                have h1 : (t₂ / (t₁ + t₂)) • p₀ + (t₁ / (t₁ + t₂)) • p₀ = p₀ := by
                  rw [← add_smul, ← add_div, add_comm t₂ t₁, div_self hsum_pos.ne', one_smul]
                have h2 : (t₂ / (t₁ + t₂) * t₁) • v - (t₁ / (t₁ + t₂) * t₂) • v = 0 := by
                  rw [← sub_smul]
                  have : t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 := by ring
                  rw [this, zero_smul]
                calc (t₂ / (t₁ + t₂)) • p₀ + (t₂ / (t₁ + t₂) * t₁) • v +
                      ((t₁ / (t₁ + t₂)) • p₀ - (t₁ / (t₁ + t₂) * t₂) • v)
                    = ((t₂ / (t₁ + t₂)) • p₀ + (t₁ / (t₁ + t₂)) • p₀) +
                        ((t₂ / (t₁ + t₂) * t₁) • v - (t₁ / (t₁ + t₂) * t₂) • v) := by abel
                  _ = p₀ + 0 := by rw [h1, h2]
                  _ = p₀ := add_zero p₀
              rw [← hcomb]
              exact (convex_convexHull ℝ (C_W.extremePoints ℝ)) hx₁_hull hx₂_hull
                (div_nonneg ht₂_nonneg hsum_pos.le) (div_nonneg ht₁_nonneg hsum_pos.le)
                (by rw [← add_div, add_comm t₂ t₁, div_self hsum_pos.ne'])
          exact h_transfer p₀ hp₀_hull
      · exact h_transfer ⟨x, Submodule.subset_span hxC⟩ (h_frontier _ hxCW hx_int)

/-- Theorem 2.4 (`\label{theorem: convex hull}`): every compact convex subset `C` of a
finite-dimensional normed space equals the real convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_comp : IsCompact C) :
    convexHull ℝ (C.extremePoints ℝ) = C := by
  refine Set.Subset.antisymm (convexHull_min extremePoints_subset hC_conv) fun x hxC ↦ ?_
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (-x)
  let T : Set E := e '' C
  have hT_eq_trans : T = (fun y : E ↦ -x + y) '' C := by ext z; simp [T, e, add_comm]
  have hT_conv : Convex ℝ T := hT_eq_trans ▸ hC_conv.translate (-x)
  have hT_comp : IsCompact T := hT_eq_trans ▸ hC_comp.image (continuous_const.add continuous_id)
  have h0T : (0 : E) ∈ T := ⟨x, hxC, by simp [e]⟩
  have h0_hull : (0 : E) ∈ convexHull ℝ (T.extremePoints ℝ) :=
    mem_convexHull_extremePoints_of_finrank_le (Module.finrank ℝ (Submodule.span ℝ T))
      hT_conv hT_comp le_rfl h0T 0 h0T
  dsimp only [T] at h0_hull
  rw [← affineEquiv_image_extremePoints e, ← AffineEquiv.coe_toAffineMap,
    ← e.toAffineMap.image_convexHull] at h0_hull
  obtain ⟨y, hy_hull, hyx⟩ := h0_hull
  have hy_eq : y = x := by
    have : y + (-x) = 0 := hyx
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
  exact hy_eq ▸ hy_hull

end FiniteDimConvexHull

end Papers.arxiv_2305_05795
