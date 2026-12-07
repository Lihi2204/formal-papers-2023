module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Christoph Brune, Jelmer M.
   Wolterink, "SE(3) symmetry lets graph neural networks learn arterial velocity estimation from
   small datasets", arXiv:2302.08780 (v3), https://arxiv.org/abs/2302.08780, DOI:
   https://doi.org/10.1007/978-3-031-35302-4_46. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2302_08780.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# $\mathrm{SE}(3)$ Symmetry, Nearest-Neighbor Descriptors, and Input Features

Formalizes Sections 3.1, 3.2, Corollary 1 (`\label{cor:se3}`), and the Appendix proof of
Corollary 1 of Suk, Brune, and Wolterink (`arXiv:2302.08780v3`) under standard Lean axioms.

* Scoped `E3` and `SE3` actions on `Vec3`, Mathlib's `O3`/`SO3` actions, and
  `isEquivariant_restrict_se3` bridging to `MulAction.IsEquivariant`.
* `kappaMesh` ($\kappa_{\mathcal{P}}$), `metricProjSet_e3`/`_se3`, and
  `hasUniqueNearestPoint_e3_iff`/`_se3_iff`.
* `vertexFeatureTriple_*`, `featureMatrix`, `blockDiagRot9`, `featureMatrix_se3_row`,
  `featureMatrix_se3` (Corollary 1), and the 4-vertex witness `sampleBifurcationMesh`.
-/

public section

namespace Papers.arxiv_2302_08780

open Matrix
open scoped RealInnerProductSpace Pointwise

/-! ### Section 3.1: Euclidean Group Actions on $\mathbb{R}^3$ and Equivariance -/

/-- Construct a 3D Euclidean vector from Cartesian coordinates $(x, y, z) \in \mathbb{R}^3$. -/
@[expose]
def vec3Mk (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

theorem vec3Mk_def (x y z : ℝ) : vec3Mk x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp] theorem vec3Mk_zero_coord (x y z : ℝ) : vec3Mk x y z 0 = x := rfl
@[simp] theorem vec3Mk_one_coord (x y z : ℝ) : vec3Mk x y z 1 = y := rfl
@[simp] theorem vec3Mk_two_coord (x y z : ℝ) : vec3Mk x y z 2 = z := rfl

@[simp]
theorem vec3Mk_zero : vec3Mk 0 0 0 = (0 : Vec3) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem so3ToO3_coe (r : SO3) : (so3ToO3 r).1 = r.1 := rfl

private theorem so3_det (r : SO3) : r.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp r.2).2

/-- Scoped affine action of $\mathrm{E}(3)$ on $\mathbb{R}^3$. -/
noncomputable scoped instance instMulActionE3Vec3 : MulAction E3 Vec3 where
  smul g p := g p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Scoped affine action of $\mathrm{SE}(3)$ on $\mathbb{R}^3$ via `se3ToE3`. -/
noncomputable scoped instance instMulActionSE3Vec3 : MulAction SE3 Vec3 :=
  MulAction.compHom Vec3 se3ToE3

open scoped _root_.Papers.arxiv_2302_08780

theorem e3_smul_apply (g : E3) (p : Vec3) : g • p = g p := rfl
theorem se3_smul_apply (g : SE3) (p : Vec3) : g • p = se3Act g p := rfl
@[simp] theorem se3ToE3_smul (g : SE3) (p : Vec3) : (se3ToE3 g) • p = g • p := rfl
@[simp] theorem so3ToO3_smul (r : SO3) (v : Vec3) : (so3ToO3 r) • v = r • v := rfl
@[scoped simp] theorem o3_smul_apply (R : O3) (v : Vec3) (i : Fin 3) :
    (R • v) i = (R.1 *ᵥ v.ofLp) i := rfl
@[scoped simp] theorem so3_smul_apply (r : SO3) (v : Vec3) (i : Fin 3) :
    (r • v) i = (r.1 *ᵥ v.ofLp) i := rfl

theorem o3_smul_def (R : O3) (v : Vec3) : R • v = o3Act R v := by
  ext i
  change (R • v) i = NeuralNetwork.vecOrthogonalRep 3 R v i
  simp only [o3_smul_apply, NeuralNetwork.vecOrthogonalRep_apply,
    Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply]

theorem so3_smul_def (r : SO3) (v : Vec3) : r • v = so3Act r v := by
  change r • v = o3Act (so3ToO3 r) v
  rw [← o3_smul_def, so3ToO3_smul]

private lemma so3_toLIE_eq (r : SO3) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv r =
      Matrix.OrthogonalGroup.toLinearIsometryEquiv (so3ToO3 r) := by
  ext v i
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply,
    Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply]
  rfl

/-- Orthogonal part of an embedded $\mathrm{SE}(3)$ transformation. -/
@[simp]
theorem e3OrthPart_se3ToE3 (g : SE3) : e3OrthPart (se3ToE3 g) = so3ToO3 (se3RotPart g) := by
  change NeuralNetwork.affineOrthPart 3 (se3ToE3 g) = so3ToO3 g.right
  rw [NeuralNetwork.affineOrthPart_apply]
  have hpg : AffineIsometryEquiv.linearPartHom (se3ToE3 g) =
      Matrix.OrthogonalGroup.toLinearIsometryEquiv (so3ToO3 g.right) := by
    ext v i
    have hv := (se3ToE3 g).map_vadd 0 v
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    have hsub : (se3ToE3 g).linearIsometryEquiv v = se3ToE3 g v - se3ToE3 g 0 :=
      eq_sub_iff_add_eq.mpr hv.symm
    change (AffineIsometryEquiv.linearPartHom (se3ToE3 g) v) i = _
    rw [AffineIsometryEquiv.linearPartHom_apply, hsub]
    change (Matrix.SpecialOrthogonalGroup.specialEuclideanHom 3 g v -
      Matrix.SpecialOrthogonalGroup.specialEuclideanHom 3 g 0) i = _
    rw [Matrix.SpecialOrthogonalGroup.specialEuclideanHom_apply,
      Matrix.SpecialOrthogonalGroup.specialEuclideanHom_apply, map_zero, add_zero,
      add_sub_cancel_left, so3_toLIE_eq]
  rw [hpg, NeuralNetwork.orthOfLinearIsometryEquiv_toLinearIsometryEquiv]

@[simp]
theorem e3OfTrans_smul (t p : Vec3) : e3OfTrans t • p = p + t := by
  rw [e3_smul_apply]
  change AffineIsometryEquiv.constVAdd ℝ Vec3 t p = p + t
  dsimp only [AffineIsometryEquiv.coe_constVAdd]
  rw [vadd_eq_add, add_comm]

@[simp]
theorem e3OfOrth_smul (R : O3) (p : Vec3) : e3OfOrth R • p = R • p := by
  rw [e3_smul_apply, o3_smul_def]
  change NeuralNetwork.vecOrthogonalRep 3 R p =
    Matrix.OrthogonalGroup.toLinearIsometryEquiv R p
  rw [NeuralNetwork.vecOrthogonalRep_apply]

@[simp]
theorem se3OfTrans_smul (t p : Vec3) : se3OfTrans t • p = p + t := by
  change Matrix.SpecialOrthogonalGroup.specialEuclideanHom 3
    (SemidirectProduct.inl (Multiplicative.ofAdd t)) p = p + t
  rw [Matrix.SpecialOrthogonalGroup.specialEuclideanHom_apply, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, toAdd_ofAdd, map_one, LinearIsometryEquiv.coe_one, id_eq,
    add_comm]

@[simp]
theorem se3OfRot_smul (r : SO3) (p : Vec3) : se3OfRot r • p = r • p := by
  change Matrix.SpecialOrthogonalGroup.specialEuclideanHom 3 (SemidirectProduct.inr r) p = r • p
  rw [Matrix.SpecialOrthogonalGroup.specialEuclideanHom_apply, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, toAdd_one, zero_add, so3_toLIE_eq, so3_smul_def]
  change Matrix.OrthogonalGroup.toLinearIsometryEquiv (so3ToO3 r) p =
    NeuralNetwork.vecOrthogonalRep 3 (so3ToO3 r) p
  rw [NeuralNetwork.vecOrthogonalRep_apply]

@[simp]
theorem se3OfTrans_mul_se3OfRot (g : SE3) :
    se3OfTrans (se3TransPart g) * se3OfRot (se3RotPart g) = g := by
  refine SemidirectProduct.ext ?_ ?_
  · change (SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) *
      SemidirectProduct.inr g.right).left = g.left
    simp
  · change (SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) *
      SemidirectProduct.inr g.right).right = g.right
    simp

theorem e3_smul_sub_smul (g : E3) (p q : Vec3) : (g • p) - (g • q) = e3OrthPart g • (p - q) := by
  rw [e3_smul_apply, e3_smul_apply, o3_smul_def]
  change g p - g q = NeuralNetwork.vecOrthogonalRep 3 (NeuralNetwork.affineOrthPart 3 g) (p - q)
  exact NeuralNetwork.affineIsometryEquiv_sub_eq_vecOrthogonalRep g p q

theorem se3_smul_sub_smul (g : SE3) (p q : Vec3) : (g • p) - (g • q) = se3RotPart g • (p - q) := by
  rw [← se3ToE3_smul, ← se3ToE3_smul, e3_smul_sub_smul, e3OrthPart_se3ToE3, so3ToO3_smul]

@[scoped simp]
theorem norm_e3_smul_sub_smul (g : E3) (p q : Vec3) : ‖(g • p) - (g • q)‖ = ‖p - q‖ := by
  rw [e3_smul_apply, e3_smul_apply, ← dist_eq_norm, ← dist_eq_norm]
  exact g.toIsometryEquiv.dist_eq p q

@[scoped simp]
theorem norm_se3_smul_sub_smul (g : SE3) (p q : Vec3) : ‖(g • p) - (g • q)‖ = ‖p - q‖ :=
  norm_e3_smul_sub_smul (se3ToE3 g) p q

theorem o3_smul_sub (R : O3) (u v : Vec3) : R • (u - v) = R • u - R • v := smul_sub R u v
theorem so3_smul_sub (r : SO3) (u v : Vec3) : r • (u - v) = r • u - r • v := smul_sub r u v

/-- Any $\mathrm{E}(3)$-equivariant operator restricts along `se3ToE3` to an
$\mathrm{SE}(3)$-equivariant operator (Section 3.1, line 106; Section 3.3, line 137). -/
theorem isEquivariant_restrict_se3 {X Y : Type*}
    [SMul E3 X] [SMul E3 Y] [SMul SE3 X] [SMul SE3 Y]
    (hX : ∀ (g : SE3) (x : X), g • x = (se3ToE3 g) • x)
    (hY : ∀ (g : SE3) (y : Y), g • y = (se3ToE3 g) • y)
    {f : X → Y} (hf : MulAction.IsEquivariant E3 f) :
    MulAction.IsEquivariant SE3 f := by
  rw [MulAction.isEquivariant_iff] at hf ⊢
  intro g x
  rw [hX, hY, hf (se3ToE3 g) x]

/-- Composition closure for `MulAction.IsEquivariant` under $\mathrm{SE}(3)$ (Section 3.1). -/
theorem isEquivariant_comp_se3 {X Y Z : Type*} [SMul SE3 X] [SMul SE3 Y] [SMul SE3 Z]
    {g : Y → Z} {f : X → Y}
    (hg : MulAction.IsEquivariant SE3 g) (hf : MulAction.IsEquivariant SE3 f) :
    MulAction.IsEquivariant SE3 (g ∘ f) :=
  MulAction.IsEquivariant.comp hg hf

/-! ### `ArteryMesh` Group Action Simp Lemmas -/

namespace ArteryMesh

@[simp] theorem e3_smul_pos_fn {n : ℕ} (g : E3) (M : ArteryMesh n) :
    (g • M).pos = fun i ↦ g • M.pos i := rfl
@[simp] theorem e3_smul_pos {n : ℕ} (g : E3) (M : ArteryMesh n) (i : Fin n) :
    (g • M).pos i = g • M.pos i := rfl
@[simp] theorem e3_smul_inlet {n : ℕ} (g : E3) (M : ArteryMesh n) : (g • M).inlet = M.inlet := rfl
@[simp] theorem e3_smul_wall {n : ℕ} (g : E3) (M : ArteryMesh n) : (g • M).wall = M.wall := rfl
@[simp] theorem e3_smul_outlets {n : ℕ} (g : E3) (M : ArteryMesh n) :
    (g • M).outlets = M.outlets := rfl
@[simp] theorem se3_smul_pos_fn {n : ℕ} (g : SE3) (M : ArteryMesh n) :
    (g • M).pos = fun i ↦ g • M.pos i := rfl
@[simp] theorem se3_smul_pos {n : ℕ} (g : SE3) (M : ArteryMesh n) (i : Fin n) :
    (g • M).pos i = g • M.pos i := rfl
@[simp] theorem se3_smul_inlet {n : ℕ} (g : SE3) (M : ArteryMesh n) :
    (g • M).inlet = M.inlet := rfl
@[simp] theorem se3_smul_wall {n : ℕ} (g : SE3) (M : ArteryMesh n) : (g • M).wall = M.wall := rfl
@[simp] theorem se3_smul_outlets {n : ℕ} (g : SE3) (M : ArteryMesh n) :
    (g • M).outlets = M.outlets := rfl
@[simp] theorem toE3_smul {n : ℕ} (g : SE3) (M : ArteryMesh n) : (se3ToE3 g) • M = g • M := rfl

end ArteryMesh

/-! ### Section 3.2 & Appendix: Nearest-Neighbor Operator $\kappa_{\mathcal{P}}$ -/

private lemma e3_smul_set_eq_image (g : E3) (P : Set Vec3) : g • P = g '' P := by
  rw [← Set.image_smul]; rfl

private lemma se3_smul_set_eq_image (g : SE3) (P : Set Vec3) : g • P = (se3ToE3 g) • P := by
  rw [← Set.image_smul, ← Set.image_smul]; rfl

@[scoped simp]
theorem metricProjSet_e3 (g : E3) (P : Set Vec3) (p : Vec3) :
    Metric.metricProjSet (g • P) (g • p) = g • Metric.metricProjSet P p := by
  rw [e3_smul_set_eq_image, e3_smul_set_eq_image, e3_smul_apply]
  exact Metric.metricProjSet_affineIsometryEquiv g P p

@[scoped simp]
theorem metricProjSet_se3 (g : SE3) (P : Set Vec3) (p : Vec3) :
    Metric.metricProjSet (g • P) (g • p) = g • Metric.metricProjSet P p := by
  rw [se3_smul_set_eq_image, se3_smul_set_eq_image, ← se3ToE3_smul]
  exact metricProjSet_e3 (se3ToE3 g) P p

theorem hasUniqueNearestPoint_e3_iff (g : E3) (P : Set Vec3) (p : Vec3) :
    Metric.HasUniqueNearestPoint (g • P) (g • p) ↔ Metric.HasUniqueNearestPoint P p := by
  rw [e3_smul_set_eq_image, e3_smul_apply]
  exact Metric.hasUniqueNearestPoint_affineIsometryEquiv_iff g P p

theorem hasUniqueNearestPoint_se3_iff (g : SE3) (P : Set Vec3) (p : Vec3) :
    Metric.HasUniqueNearestPoint (g • P) (g • p) ↔ Metric.HasUniqueNearestPoint P p := by
  rw [se3_smul_set_eq_image, ← se3ToE3_smul]
  exact hasUniqueNearestPoint_e3_iff (se3ToE3 g) P p

/-- Indexed $1$-nearest-neighbor operator
$\kappa_{\mathcal{P}}(x) = \mathrm{arg\,min}_{q \in \mathcal{P}} \Vert x - q \Vert_2$ on a finite
mesh, backed by `EuclideanGeometry.nearestPointVal`. -/
noncomputable def kappaMesh {n : ℕ} (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) : Vec3 :=
  EuclideanGeometry.nearestPointVal p P hP x

theorem kappaMesh_def {n : ℕ} (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) : kappaMesh p P hP x = EuclideanGeometry.nearestPointVal p P hP x := by
  rw [kappaMesh]

theorem kappaMesh_mem_metricProjSet {n : ℕ} (p : Fin n → Vec3) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : Vec3) :
    kappaMesh p P hP x ∈ Metric.metricProjSet (p '' (P : Set (Fin n))) x := by
  rw [kappaMesh_def]; exact EuclideanGeometry.nearestPointVal_mem_metricProjSet p P hP x

@[simp]
theorem kappaMesh_e3 {n : ℕ} (g : E3) (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) : kappaMesh (fun i ↦ g • p i) P hP (g • x) = g • kappaMesh p P hP x := by
  simp only [kappaMesh_def, e3_smul_apply]
  exact EuclideanGeometry.nearestPointVal_map_isometryEquiv g.toIsometryEquiv p P hP x

@[simp]
theorem kappaMesh_se3 {n : ℕ} (g : SE3) (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) : kappaMesh (fun i ↦ g • p i) P hP (g • x) = g • kappaMesh p P hP x := by
  simp only [← se3ToE3_smul]; exact kappaMesh_e3 (se3ToE3 g) p P hP x

@[simp]
theorem kappaMesh_rotate {n : ℕ} (r : SO3) (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) : kappaMesh (fun i ↦ r • p i) P hP (r • x) = r • kappaMesh p P hP x := by
  have h := kappaMesh_se3 (se3OfRot r) p P hP x
  simpa only [se3OfRot_smul] using h

@[simp]
theorem kappaMesh_translate {n : ℕ} (t : Vec3) (p : Fin n → Vec3) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : Vec3) :
    kappaMesh (fun i ↦ p i + t) P hP (x + t) = kappaMesh p P hP x + t := by
  have h := kappaMesh_se3 (se3OfTrans t) p P hP x
  simpa only [se3OfTrans_smul] using h

theorem kappaMesh_sub_e3 {n : ℕ} (g : E3) (p : Fin n → Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) :
    kappaMesh (fun i ↦ g • p i) P hP (g • x) - g • x =
      e3OrthPart g • (kappaMesh p P hP x - x) := by
  rw [kappaMesh_e3, e3_smul_sub_smul]

theorem kappaMesh_sub_se3 {n : ℕ} (g : SE3) (p : Fin n →
    Vec3) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : Vec3) :
    kappaMesh (fun i ↦ g • p i) P hP (g • x) - g • x =
      se3RotPart g • (kappaMesh p P hP x - x) := by
  rw [kappaMesh_se3, se3_smul_sub_smul]

theorem kappaMesh_sub_translate {n : ℕ} (t : Vec3) (p : Fin n → Vec3) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : Vec3) :
    kappaMesh (fun i ↦ p i + t) P hP (x + t) - (x + t) = kappaMesh p P hP x - x := by
  rw [kappaMesh_translate, add_sub_add_right_eq_sub]

theorem kappaMesh_sub_rotate {n : ℕ} (r : SO3) (p : Fin n → Vec3) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : Vec3) :
    kappaMesh (fun i ↦ r • p i) P hP (r • x) - r • x = r • (kappaMesh p P hP x - x) := by
  rw [kappaMesh_rotate, ← so3_smul_sub]

/-! ### Section 3.2 & Appendix: Corollary 1 (`\label{cor:se3}`) -/

private theorem vertexFeatureTriple_eq_kappaMesh {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple M i =
      (kappaMesh M.pos M.inlet M.inlet_nonempty (M.pos i) - M.pos i,
       kappaMesh M.pos M.wall M.wall_nonempty (M.pos i) - M.pos i,
       kappaMesh M.pos M.outlets M.outlets_nonempty (M.pos i) - M.pos i) := by
  simp only [kappaMesh_def]; rfl

/-- **Corollary 1 (Translation invariance of $f^i$, Appendix line 220)**. -/
theorem vertexFeatureTriple_translate {n : ℕ} (t : Vec3) (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple (se3OfTrans t • M) i = vertexFeatureTriple M i := by
  simp only [vertexFeatureTriple_eq_kappaMesh, ArteryMesh.se3_smul_pos_fn,
    ArteryMesh.se3_smul_inlet, ArteryMesh.se3_smul_wall, ArteryMesh.se3_smul_outlets,
    se3OfTrans_smul, kappaMesh_sub_translate]

/-- **Corollary 1 (Rotation equivariance of $f^i$, Appendix line 230)**. -/
theorem vertexFeatureTriple_rotate {n : ℕ} (r : SO3) (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple (se3OfRot r • M) i =
      (r • (vertexFeatureTriple M i).1, r • (vertexFeatureTriple M i).2.1,
       r • (vertexFeatureTriple M i).2.2) := by
  simp only [vertexFeatureTriple_eq_kappaMesh, ArteryMesh.se3_smul_pos_fn,
    ArteryMesh.se3_smul_inlet, ArteryMesh.se3_smul_wall, ArteryMesh.se3_smul_outlets,
    se3OfRot_smul, kappaMesh_sub_rotate]

/-- **Corollary 1 (Full $\mathrm{SE}(3)$-equivariance of $f^i$)**. -/
@[simp]
theorem vertexFeatureTriple_se3 {n : ℕ} (g : SE3) (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple (g • M) i =
      (se3RotPart g • (vertexFeatureTriple M i).1, se3RotPart g • (vertexFeatureTriple M i).2.1,
       se3RotPart g • (vertexFeatureTriple M i).2.2) := by
  simp only [vertexFeatureTriple_eq_kappaMesh, ArteryMesh.se3_smul_pos_fn,
    ArteryMesh.se3_smul_inlet, ArteryMesh.se3_smul_wall, ArteryMesh.se3_smul_outlets,
    kappaMesh_sub_se3]

/-- Full $\mathrm{E}(3)$-equivariance of the vertex feature triple $f^i$. -/
@[simp]
theorem vertexFeatureTriple_e3 {n : ℕ} (g : E3) (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureTriple (g • M) i =
      (e3OrthPart g • (vertexFeatureTriple M i).1, e3OrthPart g • (vertexFeatureTriple M i).2.1,
       e3OrthPart g • (vertexFeatureTriple M i).2.2) := by
  simp only [vertexFeatureTriple_eq_kappaMesh, ArteryMesh.e3_smul_pos_fn,
    ArteryMesh.e3_smul_inlet, ArteryMesh.e3_smul_wall, ArteryMesh.e3_smul_outlets,
    kappaMesh_sub_e3]

/-- Index equivalence $\mathrm{Fin}\,9 \simeq \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$. -/
@[expose]
def fin9BlockEquiv : Fin 9 ≃ Fin 3 × Fin 3 :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 3) (Fin 3))

private def tripleComponent (t : Vec3 × Vec3 × Vec3) : Fin 3 → Vec3
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private theorem tripleComponent_so3_smul (r : SO3) (t : Vec3 × Vec3 × Vec3) (k : Fin 3) :
    tripleComponent (r • t.1, r • t.2.1, r • t.2.2) k = r • tripleComponent t k := by
  fin_cases k <;> rfl

/-- Flattens a 9D triple of 3D displacement vectors into $\mathbb{R}^9$. -/
def flattenTriple (t : Vec3 × Vec3 × Vec3) (idx : Fin 9) : ℝ :=
  tripleComponent t (fin9BlockEquiv idx).2 (fin9BlockEquiv idx).1

/-- Stacked 9D feature row $f^i \in \mathbb{R}^9$ of vertex $i$ (Section 3.2, line 111). -/
noncomputable def vertexFeatureRow {n : ℕ} (M : ArteryMesh n) (i : Fin n) : Fin 9 → ℝ :=
  flattenTriple (vertexFeatureTriple M i)

theorem vertexFeatureRow_def {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i = flattenTriple (vertexFeatureTriple M i) := by
  rw [vertexFeatureRow]

private theorem flattenTriple_coord (t : Vec3 × Vec3 × Vec3) (idx : Fin 9) :
    flattenTriple t idx = tripleComponent t (fin9BlockEquiv idx).2 (fin9BlockEquiv idx).1 := by
  rw [flattenTriple]

private lemma vfr_coord {n : ℕ} (M : ArteryMesh n) (i : Fin n) (idx : Fin 9) :
    vertexFeatureRow M i idx =
      tripleComponent (vertexFeatureTriple M i)
        ((finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 3) (Fin 3))) idx).2
        ((finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 3) (Fin 3))) idx).1 := by
  rw [vertexFeatureRow_def, flattenTriple_coord, fin9BlockEquiv]

@[simp] theorem vertexFeatureRow_zero {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 0 = (vertexFeatureTriple M i).1 0 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_one {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 1 = (vertexFeatureTriple M i).1 1 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_two {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 2 = (vertexFeatureTriple M i).1 2 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_three {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 3 = (vertexFeatureTriple M i).2.1 0 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_four {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 4 = (vertexFeatureTriple M i).2.1 1 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_five {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 5 = (vertexFeatureTriple M i).2.1 2 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_six {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 6 = (vertexFeatureTriple M i).2.2 0 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_seven {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 7 = (vertexFeatureTriple M i).2.2 1 := by simp [vfr_coord]; rfl
@[simp] theorem vertexFeatureRow_eight {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    vertexFeatureRow M i 8 = (vertexFeatureTriple M i).2.2 2 := by simp [vfr_coord]; rfl

/-- Stacked vertex feature matrix $X \in \mathbb{R}^{n \times 9}$ (Section 3.2, lines 115–123). -/
noncomputable def featureMatrix {n : ℕ} (M : ArteryMesh n) : Matrix (Fin n) (Fin 9) ℝ :=
  Matrix.of (fun i ↦ vertexFeatureRow M i)

@[simp]
theorem featureMatrix_apply {n : ℕ} (M : ArteryMesh n) (i : Fin n) (j : Fin 9) :
    featureMatrix M i j = vertexFeatureRow M i j := by
  rw [featureMatrix, Matrix.of_apply]

/-- **Corollary 1 (Translation invariance of $X$)**: $X((I, t) \cdot M) = X(M)$. -/
@[simp]
theorem featureMatrix_translate {n : ℕ} (t : Vec3) (M : ArteryMesh n) :
    featureMatrix (se3OfTrans t • M) = featureMatrix M := by
  ext i j
  simp only [featureMatrix_apply, vertexFeatureRow_def, vertexFeatureTriple_translate]

/-- $9 \times 9$ block-diagonal matrix $\mathrm{diag}(R, R, R)$ for $r \in \mathrm{SO}(3)$. -/
def blockDiagRot9 (r : SO3) : Matrix (Fin 9) (Fin 9) ℝ :=
  (Matrix.blockDiagonal (fun _ : Fin 3 ↦ r.1)).submatrix fin9BlockEquiv fin9BlockEquiv

@[simp]
theorem blockDiagRot9_one : blockDiagRot9 1 = (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
  change (Matrix.blockDiagonal (1 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)).submatrix
    fin9BlockEquiv fin9BlockEquiv = 1
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

@[simp]
theorem blockDiagRot9_mul (r₁ r₂ : SO3) :
    blockDiagRot9 (r₁ * r₂) = blockDiagRot9 r₁ * blockDiagRot9 r₂ := by
  simp only [blockDiagRot9, Submonoid.coe_mul, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

@[simp]
theorem blockDiagRot9_transpose (r : SO3) : (blockDiagRot9 r)ᵀ = blockDiagRot9 r⁻¹ := by
  simp only [blockDiagRot9, Matrix.transpose_submatrix, Matrix.blockDiagonal_transpose]; rfl

/-- $\mathrm{diag}(R, R, R)$ belongs to $\mathrm{SO}(9)$. -/
theorem blockDiagRot9_mem_specialOrthogonalGroup (r : SO3) :
    blockDiagRot9 r ∈ Matrix.specialOrthogonalGroup (Fin 9) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [blockDiagRot9_transpose, ← blockDiagRot9_mul, mul_inv_cancel, blockDiagRot9_one]
  · simp only [blockDiagRot9, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
      so3_det r, Finset.prod_const_one]

private theorem blockDiagRot9_mulVec_flattenTriple (r : SO3) (t : Vec3 × Vec3 × Vec3) :
    blockDiagRot9 r *ᵥ flattenTriple t = flattenTriple (r • t.1, r • t.2.1, r • t.2.2) := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, blockDiagRot9, Matrix.submatrix_apply, flattenTriple]
  rw [← fin9BlockEquiv.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tripleComponent_so3_smul,
    so3_smul_apply, Matrix.mulVec, dotProduct]

/-- **Corollary 1 (Row-wise $\mathrm{SE}(3)$-equivariance of $X$, `\label{cor:se3}`)**:
each row $f^i \in \mathbb{R}^9$ rotates by $\mathrm{diag}(R, R, R)$. -/
@[simp]
theorem featureMatrix_se3_row {n : ℕ} (g : SE3) (M : ArteryMesh n) (i : Fin n) :
    featureMatrix (g • M) i = blockDiagRot9 (se3RotPart g) *ᵥ featureMatrix M i := by
  have hrow (A : ArteryMesh n) : featureMatrix A i = flattenTriple (vertexFeatureTriple A i) := by
    ext j; simp only [featureMatrix_apply, vertexFeatureRow_def]
  rw [hrow (g • M), hrow M, vertexFeatureTriple_se3, blockDiagRot9_mulVec_flattenTriple]

/-- **Corollary 1 (Matrix form of $\mathrm{SE}(3)$-equivariance of $X$, `\label{cor:se3}`)**:
$X(g \cdot M) = X(M) \, \mathrm{diag}(R, R, R)^\mathsf{T}$. -/
theorem featureMatrix_se3 {n : ℕ} (g : SE3) (M : ArteryMesh n) :
    featureMatrix (g • M) = featureMatrix M * (blockDiagRot9 (se3RotPart g))ᵀ := by
  ext i j
  rw [featureMatrix_se3_row, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

/-! ### Non-Vacuity Witness: 3D Bifurcating Coronary Artery Mesh -/

/-- Vertex coordinates of the 4-vertex bifurcating coronary artery witness. -/
@[expose]
noncomputable def sampleBifurcationPos : Fin 4 → Vec3
  | 0 => vec3Mk 0 0 0
  | 1 => vec3Mk 0 1 0
  | 2 => vec3Mk 1 2 0
  | 3 => vec3Mk (-1) 2 0

/-- Non-vacuity witness `ArteryMesh 4` modeling a bifurcating coronary artery. -/
@[expose]
noncomputable def sampleBifurcationMesh : ArteryMesh 4 where
  pos := sampleBifurcationPos
  inlet := {0}
  inlet_nonempty := Finset.singleton_nonempty 0
  wall := {1}
  wall_nonempty := Finset.singleton_nonempty 1
  outlets := {2, 3}
  outlets_nonempty := ⟨2, by simp⟩

/-- All four vertices of `sampleBifurcationMesh` are distinct. -/
theorem sampleBifurcationMesh_pos_injective :
    Function.Injective sampleBifurcationMesh.pos := by
  intro i j hij
  have h0 := congr_fun (congr_arg WithLp.ofLp hij) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp hij) 1
  fin_cases i <;> fin_cases j <;>
    simp [sampleBifurcationMesh, sampleBifurcationPos, vec3Mk] at h0 h1 ⊢ <;> norm_num at h0

/-- At inlet vertex $0$, the wall displacement feature in `sampleBifurcationMesh` is nonzero. -/
theorem sampleBifurcationMesh_wall_feature_ne_zero :
    (vertexFeatureTriple sampleBifurcationMesh 0).2.1 ≠ 0 := by
  have hidx : EuclideanGeometry.nearestIndexVal sampleBifurcationMesh.pos
      sampleBifurcationMesh.wall sampleBifurcationMesh.wall_nonempty
      (sampleBifurcationMesh.pos 0) = 1 := by
    simpa [sampleBifurcationMesh] using EuclideanGeometry.nearestIndexVal_mem
      sampleBifurcationMesh.pos sampleBifurcationMesh.wall sampleBifurcationMesh.wall_nonempty
      (sampleBifurcationMesh.pos 0)
  intro hzero
  rw [vertexFeatureTriple_eq_kappaMesh] at hzero
  dsimp only at hzero
  rw [kappaMesh_def, EuclideanGeometry.nearestPointVal_def, hidx] at hzero
  have hc := congr_fun (congr_arg WithLp.ofLp hzero) 1
  simp [sampleBifurcationMesh, sampleBifurcationPos] at hc

/-- Corollary 1 instantiated on `sampleBifurcationMesh`. -/
theorem sampleBifurcationMesh_featureMatrix_se3 (g : SE3) :
    featureMatrix (g • sampleBifurcationMesh) =
      featureMatrix sampleBifurcationMesh * (blockDiagRot9 (se3RotPart g))ᵀ :=
  featureMatrix_se3 g sampleBifurcationMesh

end Papers.arxiv_2302_08780
