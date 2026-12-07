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

public import PaperLib.Analysis.InnerProductSpace.CosineSimilarity
public import PaperLib.Analysis.Normed.AffineTopology
public import PaperLib.Geometry.Euclidean.NearestPointEquivariance
public import PaperLib.NumericalAnalysis.NeuralNetwork.GraphNormalization
public import PaperLib.NumericalAnalysis.NeuralNetwork.SteerableMessagePassing

/-!
# Core Definitions and Canonical Carriers for `arXiv:2302.08780v3`

Defines the canonical group carriers ($\mathrm{O}(3)$, $\mathrm{SO}(3)$, $\mathrm{E}(3)$,
$\mathrm{SE}(3)$), arterial mesh (`ArteryMesh`), 9D nearest-neighbor geometry descriptor
(`vertexFeatureTriple`), multi-scale vertex hierarchy (`ScaleHierarchy`), and the multi-scale
SEGNN architecture (`MultiScaleSEGNN`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08780

open scoped RealInnerProductSpace

/-- 3D Euclidean space $\mathbb{R}^3$ equipped with the canonical $L^2$ inner product. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- 3D orthogonal group
$\mathrm{O}(3) = \{R \in \mathbb{R}^{3 \times 3} \mid R^\mathsf{T} R = I\}$. -/
abbrev O3 : Type := Matrix.orthogonalGroup (Fin 3) ℝ

/-- 3D special orthogonal group $\mathrm{SO}(3) = \{R \in \mathrm{O}(3) \mid \det R = 1\}$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- 3D Euclidean group $\mathrm{E}(3) \cong \mathbb{R}^3 \rtimes \mathrm{O}(3)$. -/
abbrev E3 : Type := Vec3 ≃ᵃⁱ[ℝ] Vec3

/-- 3D special Euclidean group $\mathrm{SE}(3) = \mathbb{R}^3 \rtimes \mathrm{SO}(3)$. -/
abbrev SE3 : Type :=
  Multiplicative Vec3 ⋊[Matrix.SpecialOrthogonalGroup.specialEuclideanAction 3] SO3

/-- Subgroup inclusion homomorphism $\mathrm{SO}(3) \hookrightarrow \mathrm{O}(3)$. -/
def so3ToO3 : SO3 →* O3 :=
  Submonoid.inclusion (fun _ h ↦ (Matrix.mem_specialOrthogonalGroup_iff.mp h).1)

/-- Group homomorphism embedding $\mathrm{SE}(3) \hookrightarrow \mathrm{E}(3)$. -/
noncomputable def se3ToE3 : SE3 →* E3 :=
  Matrix.SpecialOrthogonalGroup.specialEuclideanHom 3

/-- Orthogonal linear part $g \mapsto R \in \mathrm{O}(3)$ of an $\mathrm{E}(3)$ isometry. -/
noncomputable def e3OrthPart : E3 →* O3 := NeuralNetwork.affineOrthPart 3

/-- Translation part $g \mapsto g(0) \in \mathbb{R}^3$ of an $\mathrm{E}(3)$ isometry. -/
noncomputable def e3TransPart (g : E3) : Vec3 := g 0

/-- Pure translation element $(I, t) \in \mathrm{E}(3)$. -/
noncomputable def e3OfTrans (t : Vec3) : E3 := AffineIsometryEquiv.constVAdd ℝ Vec3 t

/-- Pure orthogonal element $(R, 0) \in \mathrm{E}(3)$. -/
noncomputable def e3OfOrth (R : O3) : E3 :=
  (Matrix.OrthogonalGroup.toLinearIsometryEquiv R).toAffineIsometryEquiv

/-- Rotation component $r \in \mathrm{SO}(3)$ of $g \in \mathrm{SE}(3)$. -/
noncomputable def se3RotPart : SE3 →* SO3 := SemidirectProduct.rightHom

/-- Translation component $t \in \mathbb{R}^3$ of $g \in \mathrm{SE}(3)$. -/
noncomputable def se3TransPart (g : SE3) : Vec3 := Multiplicative.toAdd g.left

/-- Pure translation element $(I, t) \in \mathrm{SE}(3)$. -/
noncomputable def se3OfTrans (t : Vec3) : SE3 := SemidirectProduct.inl (Multiplicative.ofAdd t)

/-- Pure rotation element $(r, 0) \in \mathrm{SE}(3)$. -/
noncomputable def se3OfRot (r : SO3) : SE3 := SemidirectProduct.inr r

/-- Linear action of $R \in \mathrm{O}(3)$ on $\mathbb{R}^3$. -/
noncomputable def o3Act (R : O3) (v : Vec3) : Vec3 := NeuralNetwork.vecOrthogonalRep 3 R v

/-- Linear action of $r \in \mathrm{SO}(3)$ on $\mathbb{R}^3$. -/
noncomputable def so3Act (r : SO3) (v : Vec3) : Vec3 := o3Act (so3ToO3 r) v

/-- Affine action of $g \in \mathrm{SE}(3)$ on $\mathbb{R}^3$. -/
noncomputable def se3Act (g : SE3) (p : Vec3) : Vec3 := se3ToE3 g p

/-- A 3D artery mesh with $n$ vertices $\mathcal{V} = \{p^1, \dots, p^n\}$ and nonempty boundary
subsets $\mathcal{P}_{\text{inlet}}$, $\mathcal{P}_{\text{wall}}$, $\mathcal{P}_{\text{outlets}}$
(Section 3.2, lines 108–113). -/
@[ext]
structure ArteryMesh (n : ℕ) where
  /-- 3D Cartesian coordinates of the mesh vertices $\mathcal{V} = \{p^1, \dots, p^n\}$. -/
  pos : Fin n → Vec3
  /-- Artery inlet vertex index subset $\mathcal{P}_{\text{inlet}}$. -/
  inlet : Finset (Fin n)
  /-- Nonemptiness of $\mathcal{P}_{\text{inlet}}$. -/
  inlet_nonempty : inlet.Nonempty
  /-- Artery wall vertex index subset $\mathcal{P}_{\text{wall}}$. -/
  wall : Finset (Fin n)
  /-- Nonemptiness of $\mathcal{P}_{\text{wall}}$. -/
  wall_nonempty : wall.Nonempty
  /-- Artery outlets vertex index subset $\mathcal{P}_{\text{outlets}}$. -/
  outlets : Finset (Fin n)
  /-- Nonemptiness of $\mathcal{P}_{\text{outlets}}$. -/
  outlets_nonempty : outlets.Nonempty

namespace ArteryMesh

noncomputable instance instMulActionE3 {n : ℕ} : MulAction E3 (ArteryMesh n) where
  smul g M :=
    { pos := fun i ↦ g (M.pos i)
      inlet := M.inlet
      inlet_nonempty := M.inlet_nonempty
      wall := M.wall
      wall_nonempty := M.wall_nonempty
      outlets := M.outlets
      outlets_nonempty := M.outlets_nonempty }
  one_smul _ := ArteryMesh.ext rfl rfl rfl rfl
  mul_smul _ _ _ := ArteryMesh.ext rfl rfl rfl rfl

noncomputable instance instMulActionSE3 {n : ℕ} : MulAction SE3 (ArteryMesh n) :=
  MulAction.compHom (ArteryMesh n) se3ToE3

end ArteryMesh

/-- 9D input feature triple
$f^i = (\kappa_{\mathcal{P}_{\text{inlet}}}(p^i) - p^i,\;
\kappa_{\mathcal{P}_{\text{wall}}}(p^i) - p^i,\;
\kappa_{\mathcal{P}_{\text{outlets}}}(p^i) - p^i) \in (\mathbb{R}^3)^3$
at vertex $i$ built on `EuclideanGeometry.nearestPointVal` (Section 3.2, line 111). -/
noncomputable def vertexFeatureTriple {n : ℕ} (M : ArteryMesh n) (i : Fin n) :
    Vec3 × Vec3 × Vec3 :=
  (EuclideanGeometry.nearestPointVal M.pos M.inlet M.inlet_nonempty (M.pos i) - M.pos i,
   EuclideanGeometry.nearestPointVal M.pos M.wall M.wall_nonempty (M.pos i) - M.pos i,
   EuclideanGeometry.nearestPointVal M.pos M.outlets M.outlets_nonempty (M.pos i) - M.pos i)

/-- Three-level nested vertex hierarchy $\mathcal{V} = \mathcal{V}^0 \supset \mathcal{V}^1
\supset \mathcal{V}^2$ on an $n$-vertex mesh (Section 3.3.1 & Figure 1), supporting
position-dependent $\mathrm{E}(3)$-invariant sampling such as farthest point sampling. -/
@[ext]
structure ScaleHierarchy (n : ℕ) where
  /-- Finest vertex subset $\mathcal{V}^0(p) = \mathcal{V}$. -/
  V0 : (Fin n → Vec3) → Finset (Fin n)
  /-- Intermediate pooled subset $\mathcal{V}^1(p) \subseteq \mathcal{V}^0(p)$. -/
  V1 : (Fin n → Vec3) → Finset (Fin n)
  /-- Coarsest bottleneck subset $\mathcal{V}^2(p) \subseteq \mathcal{V}^1(p)$. -/
  V2 : (Fin n → Vec3) → Finset (Fin n)
  /-- Finest scale covers all vertices. -/
  hV0 : ∀ p, V0 p = Finset.univ
  /-- Nesting $\mathcal{V}^2(p) \subseteq \mathcal{V}^1(p)$. -/
  hV2_sub_V1 : ∀ p, V2 p ⊆ V1 p
  /-- Nesting $\mathcal{V}^1(p) \subseteq \mathcal{V}^0(p)$. -/
  hV1_sub_V0 : ∀ p, V1 p ⊆ V0 p
  /-- Nonemptiness of $\mathcal{V}^1(p)$. -/
  V1_nonempty : ∀ p, (V1 p).Nonempty
  /-- Nonemptiness of $\mathcal{V}^2(p)$. -/
  V2_nonempty : ∀ p, (V2 p).Nonempty
  /-- $\mathrm{E}(3)$-invariance of $\mathcal{V}^1$. -/
  V1_e3 : ∀ (g : E3) (p : Fin n → Vec3), V1 (fun k ↦ g (p k)) = V1 p
  /-- $\mathrm{E}(3)$-invariance of $\mathcal{V}^2$. -/
  V2_e3 : ∀ (g : E3) (p : Fin n → Vec3), V2 (fun k ↦ g (p k)) = V2 p

/-- Complete Figure 1 (`\label{fig:segnn}`) multi-scale Steerable $\mathrm{E}(3)$-Equivariant GNN
parameterized by an $\mathrm{O}(3)$ representation `ρ : Representation ℝ O3 F`. -/
structure MultiScaleSEGNN (n : ℕ) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ρ : Representation ℝ O3 F) where
  /-- Three-level vertex hierarchy $\mathcal{V} = \mathcal{V}^0 \supset \mathcal{V}^1 \supset
  \mathcal{V}^2$. -/
  hierarchy : ScaleHierarchy n
  /-- Initial $\mathrm{O}(3)$ tensor product layer on the 9D input feature triple. -/
  inTensorProd : (Vec3 × Vec3 × Vec3) → F
  /-- $\mathrm{O}(3)$-equivariance of `inTensorProd`. -/
  inTensorProd_equivariant :
    NeuralNetwork.IsRepEquivariant
      ((NeuralNetwork.vecOrthogonalRep 3).prod
        ((NeuralNetwork.vecOrthogonalRep 3).prod (NeuralNetwork.vecOrthogonalRep 3)))
      ρ inTensorProd
  /-- Encoder SEGNN layer at finest scale $\mathcal{V}^0$. -/
  encLayer0 :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- Encoder SEGNN layer at intermediate scale $\mathcal{V}^1$. -/
  encLayer1 :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- First bottleneck SEGNN layer at coarsest scale $\mathcal{V}^2$. -/
  botLayer1 :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- Second bottleneck SEGNN layer at coarsest scale $\mathcal{V}^2$. -/
  botLayer2 :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- Third bottleneck SEGNN layer at coarsest scale $\mathcal{V}^2$. -/
  botLayer3 :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- Decoder SEGNN layer at scale $\mathcal{V}^1$ receiving `copy & cat` skip features. -/
  decLayer1 :
    NeuralNetwork.SteerableMPNNLayer 3 n (ρ.prod ρ) ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- First decoder SEGNN layer at scale $\mathcal{V}^0$ receiving `copy & cat` skip features. -/
  decLayer0a :
    NeuralNetwork.SteerableMPNNLayer 3 n (ρ.prod ρ) ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- Second decoder SEGNN layer at scale $\mathcal{V}^0$. -/
  decLayer0b :
    NeuralNetwork.SteerableMPNNLayer 3 n ρ ρ
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ
  /-- First output $\mathrm{O}(3)$ tensor product layer at scale $\mathcal{V}^0$. -/
  outTensorProd1 : F → F
  /-- $\mathrm{O}(3)$-equivariance of `outTensorProd1`. -/
  outTensorProd1_equivariant : NeuralNetwork.IsRepEquivariant ρ ρ outTensorProd1
  /-- Final output $\mathrm{O}(3)$ tensor product layer projecting to a 3D velocity vector. -/
  outTensorProd2 : F → Vec3
  /-- $\mathrm{O}(3)$-equivariance of `outTensorProd2`. -/
  outTensorProd2_equivariant :
    NeuralNetwork.IsRepEquivariant ρ (NeuralNetwork.vecOrthogonalRep 3) outTensorProd2

end Papers.arxiv_2302_08780
