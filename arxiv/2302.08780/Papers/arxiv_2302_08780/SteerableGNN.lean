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

public import Papers.arxiv_2302_08780.Defs
public import Papers.arxiv_2302_08780.SymmetryAndFeatures
public import Papers.arxiv_2302_08780.EvaluationMetrics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steerable $\mathrm{E}(3)$-Equivariant GNN Layers and Multi-Scale FPS Pooling

Section 3.3 (steerable $\mathrm{O}(3)$ representations, Clebsch–Gordan products,
position-dependent neighborhoods, geometric `NeuralNetwork.SteerableMPNNLayer` instances, and
$\mathrm{E}(3)$/$\mathrm{SE}(3)$ equivariance) and Section 3.3.1 (FPS hierarchy, mean pooling,
copy-back extension, and skip concatenation) of `arXiv:2302.08780v3` under standard Lean axioms.

## Source correspondence
* Section 3.3: `scalarO3Rep`, `vecO3Rep`, `scalarVecO3Rep`, `harmonicO3Rep`, `directSumO3Rep`,
  `scalarVecTensorProd`, `vecScalarTensorProd`, `innerProdTensorProd`, `mixedScalarVecAttrProd`,
  `gatedTripleTensorProd`, `normMixedTripleTensorProd`, `mixedOutLayer1`, `mixedOutLayer2`,
  `sqEuclideanDist`, `scaleBallNeighbors`, `mixedResNetSEGNNLayer`, `mixedSkipSEGNNLayer`,
  `mpnnLayer_e3`, `mpnnLayer_se3`, `mpnnLayer_translate`.
* Section 3.3.1 & Figure 1 (`\label{fig:segnn}`): `fpsScaleHierarchy`, `poolingTargetIdx`,
  `poolingCluster`, `meanPool`, `copyBackExtend`, `copyAndCat`, `meanPool_copyBackExtend`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2302_08780

open scoped RealInnerProductSpace BigOperators _root_.Papers.arxiv_2302_08780

/-! ### Section 3.3: Steerable $\mathrm{O}(3)$ Representations and Clebsch–Gordan Products -/

/-- Trivial $\ell = 0$ scalar representation of $\mathrm{O}(3)$ on $\mathbb{R}$. -/
abbrev scalarO3Rep : Representation ℝ O3 ℝ := Representation.trivial ℝ O3 ℝ
/-- Canonical $\ell = 1$ vector representation of $\mathrm{O}(3)$ on $\mathbb{R}^3$. -/
noncomputable abbrev vecO3Rep : Representation ℝ O3 Vec3 := NeuralNetwork.vecOrthogonalRep 3
/-- Mixed $\ell = 0 \oplus \ell = 1$ steerable representation of $\mathrm{O}(3)$. -/
noncomputable abbrev scalarVecO3Rep : Representation ℝ O3 (ℝ × Vec3) := scalarO3Rep.prod vecO3Rep
/-- Input 9D feature triple representation $(\ell = 1)^{\oplus 3}$ of $\mathrm{O}(3)$. -/
noncomputable abbrev tripleVecO3Rep : Representation ℝ O3 (Vec3 × Vec3 × Vec3) :=
  vecO3Rep.prod (vecO3Rep.prod vecO3Rep)
/-- Degree-$\ell$ spherical harmonic irreducible representation of $\mathrm{O}(3)$. -/
noncomputable abbrev harmonicO3Rep (l : ℕ) :
    Representation ℝ O3 (MvPolynomial.harmonicSubmodule (Fin 3) ℝ l) :=
  NeuralNetwork.harmonicOrthogonalRep 3 l
/-- Direct sum of spherical harmonic $\mathrm{O}(3)$ representations indexed by `l : ι → ℕ`. -/
noncomputable abbrev directSumO3Rep {ι : Type*} (l : ι → ℕ) :
    Representation ℝ O3 (DirectSum ι fun i ↦ MvPolynomial.harmonicSubmodule (Fin 3) ℝ (l i)) :=
  Representation.directSum (fun i ↦ harmonicO3Rep (l i))

theorem vecO3Rep_norm (R : O3) (v : Vec3) : ‖vecO3Rep R v‖ = ‖v‖ := by
  rw [NeuralNetwork.vecOrthogonalRep_apply, LinearIsometryEquiv.norm_map]
theorem vecO3Rep_inner (R : O3) (u v : Vec3) : ⟪vecO3Rep R u, vecO3Rep R v⟫ = ⟪u, v⟫ := by
  simp only [NeuralNetwork.vecOrthogonalRep_apply, LinearIsometryEquiv.inner_map_map]
theorem scalarVecO3Rep_apply (R : O3) (x : ℝ × Vec3) :
    scalarVecO3Rep R x = (x.1, vecO3Rep R x.2) := by rfl
/-- Residual connections $x \mapsto x + \phi(x)$ preserve $\mathrm{O}(3)$-equivariance. -/
theorem isRepEquivariant_resNet_o3 {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ρ : Representation ℝ O3 F) {φ : F → F} (hφ : NeuralNetwork.IsRepEquivariant ρ ρ φ) :
    NeuralNetwork.IsRepEquivariant ρ ρ (fun x ↦ x + φ x) := NeuralNetwork.isRepEquivariant_resNet hφ

/-- Clebsch–Gordan $\ell = 0 \otimes \ell = 1 \to \ell = 1$ intertwining map. -/
noncomputable def scalarVecTensorProd : (scalarO3Rep.tprod vecO3Rep).IntertwiningMap vecO3Rep :=
  NeuralNetwork.scalarVecClebschGordan vecO3Rep
@[simp] theorem scalarVecTensorProd_apply (s : ℝ) (v : Vec3) :
    scalarVecTensorProd (s ⊗ₜ[ℝ] v) = s • v := by rfl
/-- Clebsch–Gordan $\ell = 1 \otimes \ell = 0 \to \ell = 1$ intertwining map. -/
noncomputable def vecScalarTensorProd : (vecO3Rep.tprod scalarO3Rep).IntertwiningMap vecO3Rep :=
  NeuralNetwork.vecScalarClebschGordan vecO3Rep
@[simp] theorem vecScalarTensorProd_apply (v : Vec3) (s : ℝ) :
    vecScalarTensorProd (v ⊗ₜ[ℝ] s) = s • v := by rfl
/-- Clebsch–Gordan $\ell = 1 \otimes \ell = 1 \to \ell = 0$ Euclidean inner contraction. -/
noncomputable def innerProdTensorProd : (vecO3Rep.tprod vecO3Rep).IntertwiningMap scalarO3Rep :=
  NeuralNetwork.vecInnerClebschGordan 3
@[simp] theorem innerProdTensorProd_apply (u v : Vec3) :
    innerProdTensorProd (u ⊗ₜ[ℝ] v) = ⟪u, v⟫ := by rfl
/-- Non-degeneracy witness for `innerProdTensorProd`. -/
theorem exists_innerProdTensorProd_nontrivial :
    ∃ u : Vec3, innerProdTensorProd (u ⊗ₜ[ℝ] u) = 1 :=
  NeuralNetwork.exists_vecInnerClebschGordan_nontrivial

/-- Mixed $(\ell = 0 \oplus \ell = 1) \otimes (\ell = 1) \to (\ell = 0 \oplus \ell = 1)$
Clebsch–Gordan product $((s, v), a) \mapsto (w_s \langle v, a \rangle, (w_v s) \cdot a)$. -/
noncomputable def mixedScalarVecAttrProd (wScalar wVec : ℝ) :
    (scalarVecO3Rep.tprod vecO3Rep).IntertwiningMap scalarVecO3Rep :=
  NeuralNetwork.bilinearIntertwiningMap scalarVecO3Rep vecO3Rep scalarVecO3Rep
    { toFun sv :=
        { toFun a := (wScalar * ⟪sv.2, a⟫, (wVec * sv.1) • a)
          map_add' a₁ a₂ := Prod.ext (by dsimp; rw [inner_add_right, mul_add]) (smul_add _ a₁ a₂)
          map_smul' c a := Prod.ext (by dsimp; rw [inner_smul_right]; ring) (smul_comm _ c a) }
      map_add' sv₁ sv₂ := by
        ext a : 1
        exact Prod.ext (by dsimp; rw [inner_add_left, mul_add]) (by dsimp; rw [mul_add, add_smul])
      map_smul' c sv := by
        ext a : 1
        exact Prod.ext (by dsimp; simp [inner_smul_left]; ring)
          (by dsimp; rw [mul_left_comm, mul_smul]) }
    fun R sv a ↦ Prod.ext
      (by simp only [scalarVecO3Rep_apply, LinearMap.coe_mk, AddHom.coe_mk, vecO3Rep_inner])
      (by simp only [scalarVecO3Rep_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul])
@[simp] theorem mixedScalarVecAttrProd_apply (wS wV s : ℝ) (v a : Vec3) :
    mixedScalarVecAttrProd wS wV ((s, v) ⊗ₜ[ℝ] a) = (wS * ⟪v, a⟫, (wV * s) • a) := by rfl
/-- $\mathrm{O}(3)$-equivariance of `mixedScalarVecAttrProd` on pure tensors. -/
theorem mixedScalarVecAttrProd_equivariant (wS wV : ℝ) (R : O3) (sv : ℝ × Vec3) (a : Vec3) :
    mixedScalarVecAttrProd wS wV ((scalarVecO3Rep R sv) ⊗ₜ[ℝ] (vecO3Rep R a)) =
      scalarVecO3Rep R (mixedScalarVecAttrProd wS wV (sv ⊗ₜ[ℝ] a)) :=
  NeuralNetwork.bilinearIntertwiningMap_equivariant
    scalarVecO3Rep vecO3Rep scalarVecO3Rep (mixedScalarVecAttrProd wS wV) R sv a
/-- Non-degeneracy witness for `mixedScalarVecAttrProd`. -/
theorem exists_mixedScalarVecAttrProd_nontrivial {wS wV : ℝ} (hS : wS ≠ 0) (hV : wV ≠ 0) :
    ∃ (s : ℝ) (v a : Vec3),
      (mixedScalarVecAttrProd wS wV ((s, v) ⊗ₜ[ℝ] a)).1 ≠ 0 ∧
        (mixedScalarVecAttrProd wS wV ((s, v) ⊗ₜ[ℝ] a)).2 ≠ 0 := by
  refine ⟨1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, by simp [hS], ?_⟩
  intro hz; have h0 := congrArg (fun x : Vec3 ↦ x 0) hz; simp [hV] at h0

/-- Linear $\mathrm{O}(3)$-equivariant tensor product $w_1 f_1 + w_2 f_2 + w_3 f_3$. -/
noncomputable def gatedTripleTensorProd (w₁ w₂ w₃ : ℝ) (f : Vec3 × Vec3 × Vec3) : Vec3 :=
  w₁ • f.1 + w₂ • f.2.1 + w₃ • f.2.2
@[simp] theorem gatedTripleTensorProd_apply (w₁ w₂ w₃ : ℝ) (f : Vec3 × Vec3 × Vec3) :
    gatedTripleTensorProd w₁ w₂ w₃ f = w₁ • f.1 + w₂ • f.2.1 + w₃ • f.2.2 := by rfl
/-- `gatedTripleTensorProd` is $\mathrm{O}(3)$-equivariant. -/
theorem isRepEquivariant_gatedTripleTensorProd (w₁ w₂ w₃ : ℝ) :
    NeuralNetwork.IsRepEquivariant tripleVecO3Rep vecO3Rep (gatedTripleTensorProd w₁ w₂ w₃) := by
  intro R t; simp only [gatedTripleTensorProd_apply, tripleVecO3Rep, map_add, map_smul]; rfl

/-- Nonlinear $\mathrm{O}(3)$-equivariant input tensor product into `ℝ × Vec3`. -/
noncomputable def normMixedTripleTensorProd (c₀ w₁ w₂ w₃ : ℝ) (t : Vec3 × Vec3 × Vec3) :
    ℝ × Vec3 :=
  (c₀ * (‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2), w₁ • t.1 + w₂ • t.2.1 + w₃ • t.2.2)
@[simp] theorem normMixedTripleTensorProd_apply (c₀ w₁ w₂ w₃ : ℝ) (t : Vec3 × Vec3 × Vec3) :
    normMixedTripleTensorProd c₀ w₁ w₂ w₃ t =
      (c₀ * (‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2), w₁ • t.1 + w₂ • t.2.1 + w₃ • t.2.2) := by rfl
/-- `normMixedTripleTensorProd` is $\mathrm{O}(3)$-equivariant. -/
theorem isRepEquivariant_normMixedTripleTensorProd (c₀ w₁ w₂ w₃ : ℝ) :
    NeuralNetwork.IsRepEquivariant tripleVecO3Rep scalarVecO3Rep
      (normMixedTripleTensorProd c₀ w₁ w₂ w₃) := by
  intro R t
  change (c₀ * (‖vecO3Rep R t.1‖ ^ 2 + ‖vecO3Rep R t.2.1‖ ^ 2),
      w₁ • vecO3Rep R t.1 + w₂ • vecO3Rep R t.2.1 + w₃ • vecO3Rep R t.2.2) =
    (c₀ * (‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2), vecO3Rep R (w₁ • t.1 + w₂ • t.2.1 + w₃ • t.2.2))
  simp only [vecO3Rep_norm, map_add, map_smul]

/-- First steerable output tensor-product layer on mixed $\ell = 0 \oplus \ell = 1$ features. -/
noncomputable def mixedOutLayer1 (aScalar bInner aVec bGated : ℝ) (x : ℝ × Vec3) : ℝ × Vec3 :=
  (aScalar * x.1 + bInner * ‖x.2‖ ^ 2, aVec • x.2 + (bGated * x.1) • x.2)
@[simp] theorem mixedOutLayer1_apply (a₀ b₀ a₁ b₁ : ℝ) (x : ℝ × Vec3) :
    mixedOutLayer1 a₀ b₀ a₁ b₁ x =
      (a₀ * x.1 + b₀ * ‖x.2‖ ^ 2, a₁ • x.2 + (b₁ * x.1) • x.2) := by rfl
/-- `mixedOutLayer1` is $\mathrm{O}(3)$-equivariant on `scalarVecO3Rep`. -/
theorem isRepEquivariant_mixedOutLayer1 (a₀ b₀ a₁ b₁ : ℝ) :
    NeuralNetwork.IsRepEquivariant scalarVecO3Rep scalarVecO3Rep
      (mixedOutLayer1 a₀ b₀ a₁ b₁) := by
  intro R x
  simp only [mixedOutLayer1_apply, scalarVecO3Rep_apply, vecO3Rep_norm, map_add, map_smul]

/-- Second steerable output tensor-product layer $(s, v) \mapsto (c_{\mathrm{scale}} s) \cdot v
+ c_{\mathrm{lin}} v$. -/
noncomputable def mixedOutLayer2 (cScale cLin : ℝ) (x : ℝ × Vec3) : Vec3 :=
  (cScale * x.1) • x.2 + cLin • x.2
@[simp] theorem mixedOutLayer2_apply (cS cL : ℝ) (x : ℝ × Vec3) :
    mixedOutLayer2 cS cL x = (cS * x.1) • x.2 + cL • x.2 := by rfl
/-- `mixedOutLayer2` is $\mathrm{O}(3)$-equivariant from `scalarVecO3Rep` to `vecO3Rep`. -/
theorem isRepEquivariant_mixedOutLayer2 (cS cL : ℝ) :
    NeuralNetwork.IsRepEquivariant scalarVecO3Rep vecO3Rep (mixedOutLayer2 cS cL) := by
  intro R x; simp only [mixedOutLayer2_apply, scalarVecO3Rep_apply, map_add, map_smul]

/-! ### Section 3.3: Neighborhoods, Attributes, and SEGNN Message-Passing Layers -/

/-- Squared Euclidean distance $\Vert q - p \Vert_2^2$. -/
noncomputable def sqEuclideanDist (p q : Vec3) : ℝ := ‖q - p‖ ^ 2
theorem sqEuclideanDist_def (p q : Vec3) : sqEuclideanDist p q = ‖q - p‖ ^ 2 := by rfl
theorem sqEuclideanDist_nonneg (p q : Vec3) : 0 ≤ sqEuclideanDist p q := sq_nonneg ‖q - p‖
@[simp] theorem sqEuclideanDist_self (p : Vec3) : sqEuclideanDist p p = 0 := by
  simp [sqEuclideanDist]
theorem sqEuclideanDist_comm (p q : Vec3) : sqEuclideanDist p q = sqEuclideanDist q p := by
  simp only [sqEuclideanDist, norm_sub_rev]
/-- $\mathrm{E}(3)$ invariance of squared Euclidean distance. -/
@[simp] theorem sqEuclideanDist_e3 (g : E3) (p q : Vec3) :
    sqEuclideanDist (g p) (g q) = sqEuclideanDist p q := by
  rw [sqEuclideanDist, ← e3_smul_apply g p, ← e3_smul_apply g q, norm_e3_smul_sub_smul]; rfl
/-- $\mathrm{SE}(3)$ invariance of squared Euclidean distance. -/
theorem sqEuclideanDist_se3 (g : SE3) (p q : Vec3) :
    sqEuclideanDist (g • p) (g • q) = sqEuclideanDist p q := by
  simp only [sqEuclideanDist, norm_se3_smul_sub_smul]

section Neighborhoods

variable {n : ℕ}

/-- Position-dependent punctured metric ball neighborhood within scale subset `S p`. -/
noncomputable def scaleBallNeighbors (S : (Fin n → Vec3) → Finset (Fin n)) (r : ℝ)
    (p : Fin n → Vec3) (i : Fin n) : Finset (Fin n) :=
  (NeuralNetwork.ballNeighbors r p i).filter (· ∈ S p)
theorem scaleBallNeighbors_def (S : (Fin n → Vec3) → Finset (Fin n)) (r : ℝ)
    (p : Fin n → Vec3) (i : Fin n) :
    scaleBallNeighbors S r p i = (NeuralNetwork.ballNeighbors r p i).filter (· ∈ S p) := by rfl
@[simp] theorem mem_scaleBallNeighbors_iff {S : (Fin n → Vec3) → Finset (Fin n)} {r : ℝ}
    {p : Fin n → Vec3} {i j : Fin n} :
    j ∈ scaleBallNeighbors S r p i ↔ j ∈ S p ∧ j ≠ i ∧ dist (p j) (p i) ≤ r := by
  simp only [scaleBallNeighbors, Finset.mem_filter, NeuralNetwork.mem_ballNeighbors_iff, and_comm,
    and_left_comm]
theorem scaleBallNeighbors_subset (S : (Fin n → Vec3) → Finset (Fin n)) (r : ℝ)
    (p : Fin n → Vec3) (i : Fin n) : scaleBallNeighbors S r p i ⊆ S p :=
  fun _ hj ↦ (mem_scaleBallNeighbors_iff.mp hj).1
/-- $\mathrm{E}(3)$ invariance of `scaleBallNeighbors` when `S` is $\mathrm{E}(3)$-invariant. -/
theorem scaleBallNeighbors_e3 (S : (Fin n → Vec3) → Finset (Fin n))
    (hS : ∀ (g : E3) (p : Fin n → Vec3), S (fun k ↦ g (p k)) = S p)
    (r : ℝ) (g : E3) (p : Fin n → Vec3) (i : Fin n) :
    scaleBallNeighbors S r (fun k ↦ g (p k)) i = scaleBallNeighbors S r p i := by
  simp only [scaleBallNeighbors, hS g p, NeuralNetwork.ballNeighbors_affineIsometryEquiv]

/-- Relative edge displacement vector $a^{ij}(p) = p^j - p^i \in \mathbb{R}^3$. -/
noncomputable def relEdgeAttr (p : Fin n → Vec3) (i j : Fin n) : Vec3 := p j - p i
theorem relEdgeAttr_def (p : Fin n → Vec3) (i j : Fin n) : relEdgeAttr p i j = p j - p i := by rfl
/-- $\mathrm{E}(3)$-equivariance of `relEdgeAttr`. -/
@[simp] theorem relEdgeAttr_e3 (g : E3) (p : Fin n → Vec3) (i j : Fin n) :
    relEdgeAttr (fun k ↦ g (p k)) i j = vecO3Rep (e3OrthPart g) (relEdgeAttr p i j) :=
  NeuralNetwork.affineIsometryEquiv_sub_eq_vecOrthogonalRep g (p j) (p i)

/-- Mean neighbor displacement vertex attribute
$a^i(p) = |\mathcal{N}(i)|^{-1} \sum_{j \in \mathcal{N}(i)} (p^j - p^i)$. -/
noncomputable def scaleMeanDispAttr (nbrs : (Fin n → Vec3) → Fin n → Finset (Fin n))
    (p : Fin n → Vec3) (i : Fin n) : Vec3 :=
  ((nbrs p i).card : ℝ)⁻¹ • ∑ j ∈ nbrs p i, (p j - p i)
theorem scaleMeanDispAttr_def (nbrs : (Fin n → Vec3) → Fin n → Finset (Fin n))
    (p : Fin n → Vec3) (i : Fin n) :
    scaleMeanDispAttr nbrs p i = ((nbrs p i).card : ℝ)⁻¹ • ∑ j ∈ nbrs p i, (p j - p i) := by rfl
/-- $\mathrm{E}(3)$-equivariance of `scaleMeanDispAttr` when `nbrs` is $\mathrm{E}(3)$-invariant. -/
theorem scaleMeanDispAttr_e3 (nbrs : (Fin n → Vec3) → Fin n → Finset (Fin n))
    (hnbrs : ∀ (g : E3) (p : Fin n → Vec3) (i : Fin n), nbrs (fun k ↦ g (p k)) i = nbrs p i)
    (g : E3) (p : Fin n → Vec3) (i : Fin n) :
    scaleMeanDispAttr nbrs (fun k ↦ g (p k)) i =
      vecO3Rep (e3OrthPart g) (scaleMeanDispAttr nbrs p i) := by
  simp only [scaleMeanDispAttr, hnbrs g p i,
    NeuralNetwork.affineIsometryEquiv_sub_eq_vecOrthogonalRep, map_smul, map_sum]; rfl

end Neighborhoods

section MixedResNet

variable {n : ℕ} (S : (Fin n → Vec3) → Finset (Fin n))
  (hS : ∀ (g : E3) (p : Fin n → Vec3), S (fun k ↦ g (p k)) = S p) (r α β γ wS wV : ℝ)

/-- Concrete geometric `NeuralNetwork.SteerableMPNNLayer` on mixed $\ell = 0 \oplus \ell = 1$
features with radial distance decay $\exp(-\Vert p^j - p^i \Vert^2)$ in $\phi_m$,
`mixedScalarVecAttrProd`, and ResNet updates. -/
noncomputable def mixedResNetSEGNNLayer :
    NeuralNetwork.SteerableMPNNLayer 3 n
      scalarVecO3Rep scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep where
  neighbors := scaleBallNeighbors S r
  neighbors_equivariant := scaleBallNeighbors_e3 S hS r
  edgeAttr := relEdgeAttr
  edgeAttr_equivariant := relEdgeAttr_e3
  vertAttr := scaleMeanDispAttr (scaleBallNeighbors S r)
  vertAttr_equivariant := scaleMeanDispAttr_e3 (scaleBallNeighbors S r)
    (scaleBallNeighbors_e3 S hS r)
  phiM fi fj d2 aij :=
    (Real.exp (-d2) * (α * fi.1 + β * fj.1 + γ * ⟪fi.2, aij⟫),
      Real.exp (-d2) • (α • fi.2 + β • fj.2 + γ • aij))
  phiM_equivariant R fi fj d2 aij := by
    simp only [scalarVecO3Rep_apply, vecO3Rep_inner, map_smul, map_add]
  attrProd := mixedScalarVecAttrProd wS wV
  phiF fi agg := fi + agg
  phiF_equivariant R fi agg := (map_add (scalarVecO3Rep R) fi agg).symm

@[simp] theorem mixedResNetSEGNNLayer_neighbors :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).neighbors = scaleBallNeighbors S r := by rfl
@[simp] theorem mixedResNetSEGNNLayer_edgeAttr :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).edgeAttr = relEdgeAttr := by rfl
@[simp] theorem mixedResNetSEGNNLayer_vertAttr :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).vertAttr =
      scaleMeanDispAttr (scaleBallNeighbors S r) := by rfl
@[simp] theorem mixedResNetSEGNNLayer_phiM (fi fj : ℝ × Vec3) (d2 : ℝ) (aij : Vec3) :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).phiM fi fj d2 aij =
      (Real.exp (-d2) * (α * fi.1 + β * fj.1 + γ * ⟪fi.2, aij⟫),
        Real.exp (-d2) • (α • fi.2 + β • fj.2 + γ • aij)) := by rfl
@[simp] theorem mixedResNetSEGNNLayer_attrProd :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).attrProd = mixedScalarVecAttrProd wS wV := by rfl
@[simp] theorem mixedResNetSEGNNLayer_phiF (fi agg : ℝ × Vec3) :
    (mixedResNetSEGNNLayer S hS r α β γ wS wV).phiF fi agg = fi + agg := by rfl

end MixedResNet

section MixedSkip

variable {n : ℕ} (S : (Fin n → Vec3) → Finset (Fin n))
  (hS : ∀ (g : E3) (p : Fin n → Vec3), S (fun k ↦ g (p k)) = S p) (r ws wc α γ wS wV : ℝ)

/-- Concrete decoder `NeuralNetwork.SteerableMPNNLayer` taking `copy & cat` skip-concatenated
features and combining skip, coarse, and Clebsch–Gordan message aggregation. -/
noncomputable def mixedSkipSEGNNLayer :
    NeuralNetwork.SteerableMPNNLayer 3 n
      (scalarVecO3Rep.prod scalarVecO3Rep) scalarVecO3Rep vecO3Rep vecO3Rep scalarVecO3Rep where
  neighbors := scaleBallNeighbors S r
  neighbors_equivariant := scaleBallNeighbors_e3 S hS r
  edgeAttr := relEdgeAttr
  edgeAttr_equivariant := relEdgeAttr_e3
  vertAttr := scaleMeanDispAttr (scaleBallNeighbors S r)
  vertAttr_equivariant := scaleMeanDispAttr_e3 (scaleBallNeighbors S r)
    (scaleBallNeighbors_e3 S hS r)
  phiM fi fj d2 aij :=
    (Real.exp (-d2) * (α * (fi.1.1 + fj.2.1) + γ * ⟪fi.1.2, aij⟫),
      Real.exp (-d2) • (α • fi.1.2 + γ • aij))
  phiM_equivariant R fi fj d2 aij := by
    change (Real.exp (-d2) * (α * (fi.1.1 + fj.2.1) + γ * ⟪vecO3Rep R fi.1.2, vecO3Rep R aij⟫),
      Real.exp (-d2) • (α • vecO3Rep R fi.1.2 + γ • vecO3Rep R aij)) = _
    simp only [scalarVecO3Rep_apply, vecO3Rep_inner, map_smul, map_add]
  attrProd := mixedScalarVecAttrProd wS wV
  phiF fi agg := ws • fi.1 + wc • fi.2 + agg
  phiF_equivariant R fi agg := by
    change ws • (scalarVecO3Rep R fi.1) + wc • (scalarVecO3Rep R fi.2) +
        scalarVecO3Rep R agg = scalarVecO3Rep R (ws • fi.1 + wc • fi.2 + agg)
    simp only [map_add, map_smul]

@[simp] theorem mixedSkipSEGNNLayer_neighbors :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).neighbors = scaleBallNeighbors S r := by rfl
@[simp] theorem mixedSkipSEGNNLayer_edgeAttr :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).edgeAttr = relEdgeAttr := by rfl
@[simp] theorem mixedSkipSEGNNLayer_vertAttr :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).vertAttr =
      scaleMeanDispAttr (scaleBallNeighbors S r) := by rfl
@[simp] theorem mixedSkipSEGNNLayer_phiM (fi fj : (ℝ × Vec3) × (ℝ × Vec3)) (d2 : ℝ)
    (aij : Vec3) :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).phiM fi fj d2 aij =
      (Real.exp (-d2) * (α * (fi.1.1 + fj.2.1) + γ * ⟪fi.1.2, aij⟫),
        Real.exp (-d2) • (α • fi.1.2 + γ • aij)) := by rfl
@[simp] theorem mixedSkipSEGNNLayer_attrProd :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).attrProd = mixedScalarVecAttrProd wS wV := by rfl
@[simp] theorem mixedSkipSEGNNLayer_phiF (fi : (ℝ × Vec3) × (ℝ × Vec3)) (agg : ℝ × Vec3) :
    (mixedSkipSEGNNLayer S hS r ws wc α γ wS wV).phiF fi agg = ws • fi.1 + wc • fi.2 + agg := by
  rfl

end MixedSkip

section MPNNLayerBridge

variable {n : ℕ} {F Fm Aedge Avert Fout : Type*} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup Fm] [Module ℝ Fm] [AddCommGroup Aedge] [Module ℝ Aedge]
  [AddCommGroup Avert] [Module ℝ Avert] [AddCommGroup Fout] [Module ℝ Fout]
  {ρF : Representation ℝ O3 F} {ρFm : Representation ℝ O3 Fm}
  {ρAedge : Representation ℝ O3 Aedge} {ρAvert : Representation ℝ O3 Avert}
  {ρFout : Representation ℝ O3 Fout}

/-- $\mathrm{E}(3)$-equivariance of `NeuralNetwork.SteerableMPNNLayer.forward`. -/
theorem mpnnLayer_e3 (L : NeuralNetwork.SteerableMPNNLayer 3 n ρF ρFm ρAedge ρAvert ρFout)
    (g : E3) (p : Fin n → Vec3) (f : Fin n → F) (i : Fin n) :
    L.forward (fun k ↦ g (p k)) (fun k ↦ ρF (e3OrthPart g) (f k)) i =
      ρFout (e3OrthPart g) (L.forward p f i) := L.forward_affineIsometryEquiv g p f i
/-- $\mathrm{SE}(3)$-equivariance of `NeuralNetwork.SteerableMPNNLayer.forward`. -/
theorem mpnnLayer_se3 (L : NeuralNetwork.SteerableMPNNLayer 3 n ρF ρFm ρAedge ρAvert ρFout)
    (g : SE3) (p : Fin n → Vec3) (f : Fin n → F) (i : Fin n) :
    L.forward (fun k ↦ g • p k) (fun k ↦ ρF (so3ToO3 (se3RotPart g)) (f k)) i =
      ρFout (so3ToO3 (se3RotPart g)) (L.forward p f i) := by
  have hpos : (fun k ↦ g • p k) = fun k ↦ (se3ToE3 g) (p k) := rfl
  rw [hpos, ← e3OrthPart_se3ToE3 g]; exact mpnnLayer_e3 L (se3ToE3 g) p f i
/-- Uniform 3D translation invariance of `NeuralNetwork.SteerableMPNNLayer.forward`. -/
theorem mpnnLayer_translate (L : NeuralNetwork.SteerableMPNNLayer 3 n ρF ρFm ρAedge ρAvert ρFout)
    (t : Vec3) (p : Fin n → Vec3) (f : Fin n → F) (i : Fin n) :
    L.forward (fun k ↦ p k + t) f i = L.forward p f i := by
  have h := mpnnLayer_e3 L (e3OfTrans t) p f i
  have hpos : (fun k ↦ e3OfTrans t (p k)) = fun k ↦ p k + t := by
    ext k c
    simpa only [e3_smul_apply] using congrFun (congrArg WithLp.ofLp (e3OfTrans_smul t (p k))) c
  have horth : e3OrthPart (e3OfTrans t) = 1 := NeuralNetwork.affineOrthPart_constVAdd t
  have hf : (fun k ↦ ρF (e3OrthPart (e3OfTrans t)) (f k)) = f := by
    ext k; rw [horth, map_one]; rfl
  have h1 : ρFout (e3OrthPart (e3OfTrans t)) (L.forward p f i) = L.forward p f i := by
    rw [horth, map_one]; rfl
  rw [hpos, hf, h1] at h
  exact h

end MPNNLayerBridge

/-! ### Section 3.3.1: FPS Scale Hierarchy, Mean Pooling, and Copy-Back Extension -/

section FPSScale

variable (n k₁ k₂ : ℕ) (i₀ : Fin n) (hk₂ : 1 ≤ k₂) (hk₁ : k₂ ≤ k₁)

/-- Nested 3-scale vertex hierarchy constructed via `EuclideanGeometry.fpsSubset`. -/
noncomputable def fpsScaleHierarchy : ScaleHierarchy n where
  V0 _ := Finset.univ
  V1 p := EuclideanGeometry.fpsSubset p i₀ k₁
  V2 p := EuclideanGeometry.fpsSubset p i₀ k₂
  hV0 _ := rfl
  hV2_sub_V1 p := EuclideanGeometry.fpsSubset_mono p i₀ hk₁
  hV1_sub_V0 _ := Finset.subset_univ _
  V1_nonempty p := EuclideanGeometry.fpsSubset_nonempty p i₀ (hk₂.trans hk₁)
  V2_nonempty p := EuclideanGeometry.fpsSubset_nonempty p i₀ hk₂
  V1_e3 g p := EuclideanGeometry.fpsSubset_map_isometryEquiv g.toIsometryEquiv p i₀ k₁
  V2_e3 g p := EuclideanGeometry.fpsSubset_map_isometryEquiv g.toIsometryEquiv p i₀ k₂

@[simp] theorem fpsScaleHierarchy_V0 (p : Fin n → Vec3) :
    (fpsScaleHierarchy n k₁ k₂ i₀ hk₂ hk₁).V0 p = Finset.univ := by rfl
@[simp] theorem fpsScaleHierarchy_V1 (p : Fin n → Vec3) :
    (fpsScaleHierarchy n k₁ k₂ i₀ hk₂ hk₁).V1 p = EuclideanGeometry.fpsSubset p i₀ k₁ := by rfl
@[simp] theorem fpsScaleHierarchy_V2 (p : Fin n → Vec3) :
    (fpsScaleHierarchy n k₁ k₂ i₀ hk₂ hk₁).V2 p = EuclideanGeometry.fpsSubset p i₀ k₂ := by rfl
theorem fpsScaleHierarchy_V1_card (p : Fin n → Vec3) :
    ((fpsScaleHierarchy n k₁ k₂ i₀ hk₂ hk₁).V1 p).card = min k₁ n :=
  EuclideanGeometry.fpsSubset_card_eq_min p i₀ k₁
theorem fpsScaleHierarchy_V2_card (p : Fin n → Vec3) :
    ((fpsScaleHierarchy n k₁ k₂ i₀ hk₂ hk₁).V2 p).card = min k₂ n :=
  EuclideanGeometry.fpsSubset_card_eq_min p i₀ k₂

end FPSScale

section Pooling

variable {n : ℕ}

/-- Nearest-neighbor pooling target index in `S_coarse` for vertex `i`. -/
noncomputable def poolingTargetIdx (p : Fin n → Vec3) (S_coarse : Finset (Fin n))
    (hCoarse : S_coarse.Nonempty) (i : Fin n) : Fin n :=
  EuclideanGeometry.nearestIndexVal p S_coarse hCoarse (p i)
theorem poolingTargetIdx_def (p : Fin n → Vec3) (C : Finset (Fin n)) (hC : C.Nonempty) (i : Fin n) :
    poolingTargetIdx p C hC i = EuclideanGeometry.nearestIndexVal p C hC (p i) := by rfl
theorem poolingTargetIdx_mem (p : Fin n → Vec3) (C : Finset (Fin n)) (hC : C.Nonempty) (i : Fin n) :
    poolingTargetIdx p C hC i ∈ C := EuclideanGeometry.nearestIndexVal_mem p C hC (p i)
/-- $\mathrm{E}(3)$ invariance of `poolingTargetIdx`. -/
@[simp] theorem poolingTargetIdx_e3 (g : E3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (i : Fin n) :
    poolingTargetIdx (fun k ↦ g (p k)) C hC i = poolingTargetIdx p C hC i :=
  EuclideanGeometry.nearestIndexVal_map_isometryEquiv g.toIsometryEquiv p C hC (p i)
/-- $\mathrm{SE}(3)$ invariance of `poolingTargetIdx`. -/
theorem poolingTargetIdx_se3 (g : SE3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (i : Fin n) :
    poolingTargetIdx (fun k ↦ g • p k) C hC i = poolingTargetIdx p C hC i :=
  poolingTargetIdx_e3 (se3ToE3 g) p C hC i
/-- On injective `C`, every coarse vertex is its own pooling target. -/
theorem poolingTargetIdx_self_of_injOn {p : Fin n → Vec3} {C : Finset (Fin n)} (hC : C.Nonempty)
    (hInj : Set.InjOn p (C : Set (Fin n))) {q : Fin n} (hq : q ∈ C) :
    poolingTargetIdx p C hC q = q :=
  EuclideanGeometry.nearestIndexVal_self_of_injOn hC hInj hq

/-- Source pooling cluster in `S_fine` assigned to coarse target vertex `q`. -/
noncomputable def poolingCluster (p : Fin n → Vec3) (S_fine S_coarse : Finset (Fin n))
    (hCoarse : S_coarse.Nonempty) (q : Fin n) : Finset (Fin n) :=
  S_fine.filter (fun i ↦ poolingTargetIdx p S_coarse hCoarse i = q)
theorem poolingCluster_def (p : Fin n → Vec3) (S C : Finset (Fin n)) (hC : C.Nonempty) (q : Fin n) :
    poolingCluster p S C hC q = S.filter (fun i ↦ poolingTargetIdx p C hC i = q) := by rfl
@[simp] theorem mem_poolingCluster_iff {p : Fin n → Vec3} {S C : Finset (Fin n)}
    {hC : C.Nonempty} {q i : Fin n} :
    i ∈ poolingCluster p S C hC q ↔ i ∈ S ∧ poolingTargetIdx p C hC i = q := Finset.mem_filter
/-- $\mathrm{E}(3)$ invariance of pooling clusters. -/
@[simp] theorem poolingCluster_e3 (g : E3) (p : Fin n → Vec3) (S C : Finset (Fin n))
    (hC : C.Nonempty) (q : Fin n) :
    poolingCluster (fun k ↦ g (p k)) S C hC q = poolingCluster p S C hC q := by
  ext i; simp only [mem_poolingCluster_iff, poolingTargetIdx_e3]
/-- $\mathrm{SE}(3)$ invariance of pooling clusters. -/
theorem poolingCluster_se3 (g : SE3) (p : Fin n → Vec3) (S C : Finset (Fin n))
    (hC : C.Nonempty) (q : Fin n) :
    poolingCluster (fun k ↦ g • p k) S C hC q = poolingCluster p S C hC q :=
  poolingCluster_e3 (se3ToE3 g) p S C hC q
theorem self_mem_poolingCluster_of_injOn {p : Fin n → Vec3} {S C : Finset (Fin n)}
    (hC : C.Nonempty) (hInj : Set.InjOn p (C : Set (Fin n))) {q : Fin n}
    (hqS : q ∈ S) (hqC : q ∈ C) : q ∈ poolingCluster p S C hC q :=
  mem_poolingCluster_iff.mpr ⟨hqS, poolingTargetIdx_self_of_injOn hC hInj hqC⟩

/-- Mean pooling from `S_fine` to coarse target `q ∈ S_coarse`. -/
noncomputable def meanPool {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : Fin n → Vec3) (S_fine S_coarse : Finset (Fin n)) (hCoarse : S_coarse.Nonempty)
    (f : Fin n → F) (q : Fin n) : F :=
  NeuralNetwork.steerableMeanPool (fun p' i ↦ poolingTargetIdx p' S_coarse hCoarse i) S_fine p f q
theorem meanPool_eq_sum {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Fin n → Vec3)
    (S C : Finset (Fin n)) (hC : C.Nonempty) (f : Fin n → F) (q : Fin n) :
    meanPool p S C hC f q =
      ((poolingCluster p S C hC q).card : ℝ)⁻¹ • ∑ i ∈ poolingCluster p S C hC q, f i := by rfl
/-- $\mathrm{E}(3)$-equivariance of mean pooling. -/
theorem meanPool_e3 {F : Type*} [AddCommGroup F] [Module ℝ F] (ρ : Representation ℝ O3 F)
    (g : E3) (p : Fin n → Vec3) (S C : Finset (Fin n)) (hC : C.Nonempty) (f : Fin n → F)
    (q : Fin n) :
    meanPool (fun k ↦ g (p k)) S C hC (fun i ↦ ρ (e3OrthPart g) (f i)) q =
      ρ (e3OrthPart g) (meanPool p S C hC f q) :=
  NeuralNetwork.steerableMeanPool_affineIsometryEquiv ρ
    (fun p' i ↦ poolingTargetIdx p' C hC i)
    (fun g' p' ↦ funext fun i ↦ poolingTargetIdx_e3 g' p' C hC i) S g p f q
/-- $\mathrm{SE}(3)$-equivariance of mean pooling. -/
theorem meanPool_se3 {F : Type*} [AddCommGroup F] [Module ℝ F] (ρ : Representation ℝ O3 F)
    (g : SE3) (p : Fin n → Vec3) (S C : Finset (Fin n)) (hC : C.Nonempty) (f : Fin n → F)
    (q : Fin n) :
    meanPool (fun k ↦ g • p k) S C hC (fun i ↦ ρ (so3ToO3 (se3RotPart g)) (f i)) q =
      ρ (so3ToO3 (se3RotPart g)) (meanPool p S C hC f q) := by
  have hpos : (fun k ↦ g • p k) = fun k ↦ (se3ToE3 g) (p k) := rfl
  rw [hpos, ← e3OrthPart_se3ToE3 g]; exact meanPool_e3 ρ (se3ToE3 g) p S C hC f q
theorem meanPool_congr_sets {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Fin n → Vec3)
    {S₁ S₂ C₁ C₂ : Finset (Fin n)} (hf : S₁ = S₂) (hc : C₁ = C₂)
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (f : Fin n → F) (q : Fin n) :
    meanPool p S₁ C₁ h1 f q = meanPool p S₂ C₂ h2 f q := by subst hf; subst hc; rfl

/-- Copy-back unpooling extension from `S_coarse` to fine vertices. -/
noncomputable def copyBackExtend {F : Type*} (p : Fin n → Vec3) (S_coarse : Finset (Fin n))
    (hCoarse : S_coarse.Nonempty) (f_coarse : Fin n → F) (i : Fin n) : F :=
  NeuralNetwork.steerableCopyBack (fun p' i' ↦ poolingTargetIdx p' S_coarse hCoarse i') p f_coarse i
@[simp] theorem copyBackExtend_apply {F : Type*} (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fc : Fin n → F) (i : Fin n) :
    copyBackExtend p C hC fc i = fc (poolingTargetIdx p C hC i) := by rfl
/-- $\mathrm{E}(3)$-equivariance of copy-back extension. -/
theorem copyBackExtend_e3 {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (ρ : Representation ℝ O3 F) (g : E3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fc : Fin n → F) (i : Fin n) :
    copyBackExtend (fun k ↦ g (p k)) C hC (fun q ↦ ρ (e3OrthPart g) (fc q)) i =
      ρ (e3OrthPart g) (copyBackExtend p C hC fc i) :=
  NeuralNetwork.steerableCopyBack_affineIsometryEquiv ρ
    (fun p' i' ↦ poolingTargetIdx p' C hC i')
    (fun g' p' ↦ funext fun i' ↦ poolingTargetIdx_e3 g' p' C hC i') g p fc i
/-- $\mathrm{SE}(3)$-equivariance of copy-back extension. -/
theorem copyBackExtend_se3 {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (ρ : Representation ℝ O3 F) (g : SE3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fc : Fin n → F) (i : Fin n) :
    copyBackExtend (fun k ↦ g • p k) C hC (fun q ↦ ρ (so3ToO3 (se3RotPart g)) (fc q)) i =
      ρ (so3ToO3 (se3RotPart g)) (copyBackExtend p C hC fc i) := by
  have hpos : (fun k ↦ g • p k) = fun k ↦ (se3ToE3 g) (p k) := rfl
  rw [hpos, ← e3OrthPart_se3ToE3 g]; exact copyBackExtend_e3 ρ (se3ToE3 g) p C hC fc i
theorem copyBackExtend_congr_set {F : Type*} (p : Fin n → Vec3) {C₁ C₂ : Finset (Fin n)}
    (hc : C₁ = C₂) (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (fc : Fin n → F) (i : Fin n) :
    copyBackExtend p C₁ h1 fc i = copyBackExtend p C₂ h2 fc i := by subst hc; rfl

/-- Mean pooling after copy-back extension recovers `fc q` on every nonempty cluster. -/
theorem meanPool_copyBackExtend {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : Fin n → Vec3) (S C : Finset (Fin n)) (hC : C.Nonempty) (fc : Fin n → F) {q : Fin n}
    (hCluster : (poolingCluster p S C hC q).Nonempty) :
    meanPool p S C hC (copyBackExtend p C hC fc) q = fc q :=
  NeuralNetwork.steerableMeanPool_steerableCopyBack
    (fun p' i ↦ poolingTargetIdx p' C hC i) S p fc q hCluster
/-- Left-inverse consistency on nested scales `C ⊆ S` with `p` injective on `C`. -/
theorem meanPool_copyBackExtend_of_injOn {F : Type*} [AddCommGroup F] [Module ℝ F]
    {p : Fin n → Vec3} {S C : Finset (Fin n)} (hC : C.Nonempty) (hSub : C ⊆ S)
    (hInj : Set.InjOn p (C : Set (Fin n))) (fc : Fin n → F) {q : Fin n} (hq : q ∈ C) :
    meanPool p S C hC (copyBackExtend p C hC fc) q = fc q :=
  meanPool_copyBackExtend p S C hC fc ⟨q, self_mem_poolingCluster_of_injOn hC hInj (hSub hq) hq⟩

/-- Skip concatenation (`copy & cat`) pairing fine skip and extended coarse features. -/
noncomputable def copyAndCat {F₁ F₂ : Type*} (p : Fin n → Vec3) (S_coarse : Finset (Fin n))
    (hCoarse : S_coarse.Nonempty) (f_skip : Fin n → F₁) (f_coarse : Fin n → F₂) (i : Fin n) :
    F₁ × F₂ :=
  (f_skip i, copyBackExtend p S_coarse hCoarse f_coarse i)
@[simp] theorem copyAndCat_apply {F₁ F₂ : Type*} (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fs : Fin n → F₁) (fc : Fin n → F₂) (i : Fin n) :
    copyAndCat p C hC fs fc i = (fs i, fc (poolingTargetIdx p C hC i)) := by rfl
/-- $\mathrm{E}(3)$-equivariance of `copyAndCat`. -/
theorem copyAndCat_e3 {F₁ F₂ : Type*} [AddCommMonoid F₁] [Module ℝ F₁]
    [AddCommMonoid F₂] [Module ℝ F₂] (ρ₁ : Representation ℝ O3 F₁)
    (ρ₂ : Representation ℝ O3 F₂) (g : E3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fs : Fin n → F₁) (fc : Fin n → F₂) (i : Fin n) :
    copyAndCat (fun k ↦ g (p k)) C hC (fun k ↦ ρ₁ (e3OrthPart g) (fs k))
        (fun q ↦ ρ₂ (e3OrthPart g) (fc q)) i =
      (ρ₁.prod ρ₂) (e3OrthPart g) (copyAndCat p C hC fs fc i) :=
  Prod.ext rfl (copyBackExtend_e3 ρ₂ g p C hC fc i)
/-- $\mathrm{SE}(3)$-equivariance of `copyAndCat`. -/
theorem copyAndCat_se3 {F₁ F₂ : Type*} [AddCommMonoid F₁] [Module ℝ F₁]
    [AddCommMonoid F₂] [Module ℝ F₂] (ρ₁ : Representation ℝ O3 F₁)
    (ρ₂ : Representation ℝ O3 F₂) (g : SE3) (p : Fin n → Vec3) (C : Finset (Fin n))
    (hC : C.Nonempty) (fs : Fin n → F₁) (fc : Fin n → F₂) (i : Fin n) :
    copyAndCat (fun k ↦ g • p k) C hC (fun k ↦ ρ₁ (so3ToO3 (se3RotPart g)) (fs k))
        (fun q ↦ ρ₂ (so3ToO3 (se3RotPart g)) (fc q)) i =
      (ρ₁.prod ρ₂) (so3ToO3 (se3RotPart g)) (copyAndCat p C hC fs fc i) := by
  have hpos : (fun k ↦ g • p k) = fun k ↦ (se3ToE3 g) (p k) := rfl
  rw [hpos, ← e3OrthPart_se3ToE3 g]; exact copyAndCat_e3 ρ₁ ρ₂ (se3ToE3 g) p C hC fs fc i
theorem copyAndCat_congr_set {F₁ F₂ : Type*} (p : Fin n → Vec3) {C₁ C₂ : Finset (Fin n)}
    (hc : C₁ = C₂) (h1 : C₁.Nonempty) (h2 : C₂.Nonempty)
    (fs : Fin n → F₁) (fc : Fin n → F₂) (i : Fin n) :
    copyAndCat p C₁ h1 fs fc i = copyAndCat p C₂ h2 fs fc i := by subst hc; rfl

end Pooling

end Papers.arxiv_2302_08780
