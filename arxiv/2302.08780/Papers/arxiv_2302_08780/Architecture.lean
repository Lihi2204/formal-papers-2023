module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Christoph Brune, Jelmer M.
   Wolterink, "SE(3) symmetry lets graph neural networks learn arterial velocity estimation from
   small datasets", arXiv:2302.08780 (v1), https://arxiv.org/abs/2302.08780, DOI:
   https://doi.org/10.1007/978-3-031-35302-4_46. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08780.Defs
public import Papers.arxiv_2302_08780.SymmetryAndFeatures
public import Papers.arxiv_2302_08780.EvaluationMetrics
public import Papers.arxiv_2302_08780.SteerableGNN

/-!
# Multi-Scale U-Net SEGNN Architecture, End-to-End Equivariance, and Witness

Formalizes the Figure 1 (`\label{fig:segnn}`), Section 3.3, Section 3.3.1, and Section 4.1
multi-scale steerable SEGNN pipeline for `arXiv:2302.08780v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_08780

open Matrix
open scoped RealInnerProductSpace BigOperators _root_.Papers.arxiv_2302_08780

/-! ### Stagewise Evaluation of `MultiScaleSEGNN` (Figure 1 & Section 3.3.1) -/

namespace MultiScaleSEGNN

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] {ρ : Representation ℝ O3 F}

/-- Initial steerable vertex features from `inTensorProd` on `vertexFeatureTriple`. -/
noncomputable def initFeatures (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.inTensorProd (vertexFeatureTriple M i)
theorem initFeatures_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.initFeatures M = fun i ↦ G.inTensorProd (vertexFeatureTriple M i) := by rfl
@[simp] theorem initFeatures_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.initFeatures M i = G.inTensorProd (vertexFeatureTriple M i) := by rfl
/-- Encoder features at finest scale $\mathcal{V}^0$. -/
noncomputable def enc0Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.encLayer0.forward M.pos (G.initFeatures M) i
theorem enc0Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.enc0Features M = fun i ↦ G.encLayer0.forward M.pos (G.initFeatures M) i := by rfl
@[simp] theorem enc0Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.enc0Features M i = G.encLayer0.forward M.pos (G.initFeatures M) i := by rfl
/-- Mean-pooled features from $\mathcal{V}^0$ to intermediate scale $\mathcal{V}^1$. -/
noncomputable def pool1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  meanPool M.pos (G.hierarchy.V0 M.pos) (G.hierarchy.V1 M.pos)
    (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M)
theorem pool1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.pool1Features M = meanPool M.pos (G.hierarchy.V0 M.pos) (G.hierarchy.V1 M.pos)
      (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M) := by rfl
@[simp] theorem pool1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (q : Fin n) :
    G.pool1Features M q = meanPool M.pos (G.hierarchy.V0 M.pos) (G.hierarchy.V1 M.pos)
      (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M) q := by rfl
theorem pool1Features_congr {G₁ G₂ : MultiScaleSEGNN n ρ} {M₁ M₂ : ArteryMesh n}
    (hpos : M₁.pos = M₂.pos) (hV1 : G₁.hierarchy.V1 M₁.pos = G₂.hierarchy.V1 M₂.pos)
    (henc : G₁.enc0Features M₁ = G₂.enc0Features M₂) (q : Fin n) :
    G₁.pool1Features M₁ q = G₂.pool1Features M₂ q := by
  have hV0 : G₁.hierarchy.V0 M₁.pos = G₂.hierarchy.V0 M₂.pos := by
    rw [G₁.hierarchy.hV0, G₂.hierarchy.hV0]
  rw [pool1Features_apply, pool1Features_apply,
    meanPool_congr_sets M₁.pos hV0 hV1 _ _ (G₁.enc0Features M₁) q, hpos, henc]
/-- Encoder features at intermediate scale $\mathcal{V}^1$. -/
noncomputable def enc1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.encLayer1.forward M.pos (G.pool1Features M) i
theorem enc1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.enc1Features M = fun i ↦ G.encLayer1.forward M.pos (G.pool1Features M) i := by rfl
@[simp] theorem enc1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.enc1Features M i = G.encLayer1.forward M.pos (G.pool1Features M) i := by rfl
/-- Mean-pooled features from $\mathcal{V}^1$ to coarsest scale $\mathcal{V}^2$. -/
noncomputable def pool2Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  meanPool M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V2 M.pos)
    (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M)
theorem pool2Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.pool2Features M = meanPool M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V2 M.pos)
      (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M) := by rfl
@[simp] theorem pool2Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (q : Fin n) :
    G.pool2Features M q = meanPool M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V2 M.pos)
      (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M) q := by rfl
theorem pool2Features_congr {G₁ G₂ : MultiScaleSEGNN n ρ} {M₁ M₂ : ArteryMesh n}
    (hpos : M₁.pos = M₂.pos) (hV1 : G₁.hierarchy.V1 M₁.pos = G₂.hierarchy.V1 M₂.pos)
    (hV2 : G₁.hierarchy.V2 M₁.pos = G₂.hierarchy.V2 M₂.pos)
    (henc : G₁.enc1Features M₁ = G₂.enc1Features M₂) (q : Fin n) :
    G₁.pool2Features M₁ q = G₂.pool2Features M₂ q := by
  rw [pool2Features_apply, pool2Features_apply,
    meanPool_congr_sets M₁.pos hV1 hV2 _ _ (G₁.enc1Features M₁) q, hpos, henc]
/-- First bottleneck layer features at coarsest scale $\mathcal{V}^2$. -/
noncomputable def bot1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.botLayer1.forward M.pos (G.pool2Features M) i
theorem bot1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.bot1Features M = fun i ↦ G.botLayer1.forward M.pos (G.pool2Features M) i := by rfl
@[simp] theorem bot1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.bot1Features M i = G.botLayer1.forward M.pos (G.pool2Features M) i := by rfl
/-- Second bottleneck layer features at coarsest scale $\mathcal{V}^2$. -/
noncomputable def bot2Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.botLayer2.forward M.pos (G.bot1Features M) i
theorem bot2Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.bot2Features M = fun i ↦ G.botLayer2.forward M.pos (G.bot1Features M) i := by rfl
@[simp] theorem bot2Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.bot2Features M i = G.botLayer2.forward M.pos (G.bot1Features M) i := by rfl
/-- Third bottleneck layer features at coarsest scale $\mathcal{V}^2$. -/
noncomputable def botFeatures (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.botLayer3.forward M.pos (G.bot2Features M) i
theorem botFeatures_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.botFeatures M = fun i ↦ G.botLayer3.forward M.pos (G.bot2Features M) i := by rfl
@[simp] theorem botFeatures_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.botFeatures M i = G.botLayer3.forward M.pos (G.bot2Features M) i := by rfl
/-- Copy-back extension and skip concatenation from $\mathcal{V}^2$ to $\mathcal{V}^1$. -/
noncomputable def up1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F × F :=
  copyAndCat M.pos (G.hierarchy.V2 M.pos) (G.hierarchy.V2_nonempty M.pos)
    (G.enc1Features M) (G.botFeatures M)
theorem up1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.up1Features M = copyAndCat M.pos (G.hierarchy.V2 M.pos)
      (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M) (G.botFeatures M) := by rfl
@[simp] theorem up1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.up1Features M i = copyAndCat M.pos (G.hierarchy.V2 M.pos)
      (G.hierarchy.V2_nonempty M.pos) (G.enc1Features M) (G.botFeatures M) i := by rfl
theorem up1Features_congr {G₁ G₂ : MultiScaleSEGNN n ρ} {M₁ M₂ : ArteryMesh n}
    (hpos : M₁.pos = M₂.pos) (hV2 : G₁.hierarchy.V2 M₁.pos = G₂.hierarchy.V2 M₂.pos)
    (henc : G₁.enc1Features M₁ = G₂.enc1Features M₂)
    (hbot : G₁.botFeatures M₁ = G₂.botFeatures M₂) (i : Fin n) :
    G₁.up1Features M₁ i = G₂.up1Features M₂ i := by
  rw [up1Features_apply, up1Features_apply,
    copyAndCat_congr_set M₁.pos hV2 _ _ (G₁.enc1Features M₁) (G₁.botFeatures M₁) i,
    hpos, henc, hbot]
/-- Decoder features at intermediate scale $\mathcal{V}^1$. -/
noncomputable def dec1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.decLayer1.forward M.pos (G.up1Features M) i
theorem dec1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.dec1Features M = fun i ↦ G.decLayer1.forward M.pos (G.up1Features M) i := by rfl
@[simp] theorem dec1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.dec1Features M i = G.decLayer1.forward M.pos (G.up1Features M) i := by rfl
/-- Copy-back extension and skip concatenation from $\mathcal{V}^1$ to $\mathcal{V}^0$. -/
noncomputable def up0Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F × F :=
  copyAndCat M.pos (G.hierarchy.V1 M.pos) (G.hierarchy.V1_nonempty M.pos)
    (G.enc0Features M) (G.dec1Features M)
theorem up0Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.up0Features M = copyAndCat M.pos (G.hierarchy.V1 M.pos)
      (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M) (G.dec1Features M) := by rfl
@[simp] theorem up0Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.up0Features M i = copyAndCat M.pos (G.hierarchy.V1 M.pos)
      (G.hierarchy.V1_nonempty M.pos) (G.enc0Features M) (G.dec1Features M) i := by rfl
theorem up0Features_congr {G₁ G₂ : MultiScaleSEGNN n ρ} {M₁ M₂ : ArteryMesh n}
    (hpos : M₁.pos = M₂.pos) (hV1 : G₁.hierarchy.V1 M₁.pos = G₂.hierarchy.V1 M₂.pos)
    (henc : G₁.enc0Features M₁ = G₂.enc0Features M₂)
    (hdec : G₁.dec1Features M₁ = G₂.dec1Features M₂) (i : Fin n) :
    G₁.up0Features M₁ i = G₂.up0Features M₂ i := by
  rw [up0Features_apply, up0Features_apply,
    copyAndCat_congr_set M₁.pos hV1 _ _ (G₁.enc0Features M₁) (G₁.dec1Features M₁) i,
    hpos, henc, hdec]
/-- First decoder layer features at finest scale $\mathcal{V}^0$. -/
noncomputable def dec0aFeatures (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.decLayer0a.forward M.pos (G.up0Features M) i
theorem dec0aFeatures_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.dec0aFeatures M = fun i ↦ G.decLayer0a.forward M.pos (G.up0Features M) i := by rfl
@[simp] theorem dec0aFeatures_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.dec0aFeatures M i = G.decLayer0a.forward M.pos (G.up0Features M) i := by rfl
/-- Second decoder layer features at finest scale $\mathcal{V}^0$. -/
noncomputable def dec0bFeatures (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.decLayer0b.forward M.pos (G.dec0aFeatures M) i
theorem dec0bFeatures_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.dec0bFeatures M = fun i ↦ G.decLayer0b.forward M.pos (G.dec0aFeatures M) i := by rfl
@[simp] theorem dec0bFeatures_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.dec0bFeatures M i = G.decLayer0b.forward M.pos (G.dec0aFeatures M) i := by rfl
/-- First output $\mathrm{O}(3)$ tensor-product layer features at scale $\mathcal{V}^0$. -/
noncomputable def out1Features (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → F :=
  fun i ↦ G.outTensorProd1 (G.dec0bFeatures M i)
theorem out1Features_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.out1Features M = fun i ↦ G.outTensorProd1 (G.dec0bFeatures M i) := by rfl
@[simp] theorem out1Features_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.out1Features M i = G.outTensorProd1 (G.dec0bFeatures M i) := by rfl
/-- Predicted 3D arterial velocity field $Y \in (\mathbb{R}^3)^n$. -/
noncomputable def predict (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) : Fin n → Vec3 :=
  fun i ↦ G.outTensorProd2 (G.out1Features M i)
theorem predict_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.predict M = fun i ↦ G.outTensorProd2 (G.out1Features M i) := by rfl
@[simp] theorem predict_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) (i : Fin n) :
    G.predict M i = G.outTensorProd2 (G.out1Features M i) := by rfl
/-- Predicted velocity field as a stacked $n \times 3$ matrix $Y \in \mathbb{R}^{n \times 3}$. -/
noncomputable def predictMatrix (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    Matrix (Fin n) (Fin 3) ℝ := velocityFieldToMatrix (G.predict M)
theorem predictMatrix_def (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n) :
    G.predictMatrix M = velocityFieldToMatrix (G.predict M) := by rfl
@[simp] theorem predictMatrix_apply (G : MultiScaleSEGNN n ρ) (M : ArteryMesh n)
    (i : Fin n) (c : Fin 3) : G.predictMatrix M i c = G.predict M i c := by rfl

/-! ### End-to-End $\mathrm{E}(3)$ / $\mathrm{SE}(3)$ Equivariance & Metric Invariance -/

private lemma layer_e3_aux {F1 F2 : Type*} [AddCommGroup F1] [Module ℝ F1]
    [AddCommGroup F2] [Module ℝ F2] {ρ1 : Representation ℝ O3 F1} {ρ2 : Representation ℝ O3 F2}
    (L : NeuralNetwork.SteerableMPNNLayer 3 n ρ1 ρ2
      (NeuralNetwork.vecOrthogonalRep 3) (NeuralNetwork.vecOrthogonalRep 3) ρ2)
    {f : ArteryMesh n → Fin n → F1} (g : E3) (M : ArteryMesh n)
    (hf : ∀ k, f (g • M) k = ρ1 (e3OrthPart g) (f M k)) (i : Fin n) :
    L.forward (g • M).pos (f (g • M)) i = ρ2 (e3OrthPart g) (L.forward M.pos (f M) i) := by
  have h1 : (g • M).pos = fun k ↦ g (M.pos k) := rfl
  rw [h1, funext hf]; exact mpnnLayer_e3 L g M.pos (f M) i
private lemma pool_e3_aux (S C : (Fin n → Vec3) → Finset (Fin n)) (hC : ∀ p, (C p).Nonempty)
    (f : ArteryMesh n → Fin n → F) (g : E3) (M : ArteryMesh n)
    (hS : S (fun k ↦ g (M.pos k)) = S M.pos) (hC_eq : C (fun k ↦ g (M.pos k)) = C M.pos)
    (hf : ∀ k, f (g • M) k = ρ (e3OrthPart g) (f M k)) (q : Fin n) :
    meanPool (g • M).pos (S (g • M).pos) (C (g • M).pos) (hC _) (f (g • M)) q =
      ρ (e3OrthPart g) (meanPool M.pos (S M.pos) (C M.pos) (hC _) (f M) q) := by
  have hpos : (g • M).pos = fun k ↦ g (M.pos k) := rfl
  rw [hpos, funext hf, meanPool_congr_sets (fun k ↦ g (M.pos k)) hS hC_eq _ _ _ q]
  exact meanPool_e3 ρ g M.pos (S M.pos) (C M.pos) (hC M.pos) (f M) q
private lemma copyAndCat_e3_aux (C : (Fin n → Vec3) → Finset (Fin n)) (hC : ∀ p, (C p).Nonempty)
    (fs fc : ArteryMesh n → Fin n → F) (g : E3) (M : ArteryMesh n)
    (hC_eq : C (fun k ↦ g (M.pos k)) = C M.pos)
    (hfs : ∀ k, fs (g • M) k = ρ (e3OrthPart g) (fs M k))
    (hfc : ∀ k, fc (g • M) k = ρ (e3OrthPart g) (fc M k)) (i : Fin n) :
    copyAndCat (g • M).pos (C (g • M).pos) (hC _) (fs (g • M)) (fc (g • M)) i =
      (ρ.prod ρ) (e3OrthPart g) (copyAndCat M.pos (C M.pos) (hC _) (fs M) (fc M) i) := by
  have hpos : (g • M).pos = fun k ↦ g (M.pos k) := rfl
  rw [hpos, funext hfs, funext hfc, copyAndCat_congr_set (fun k ↦ g (M.pos k)) hC_eq _ _ _ _ i]
  exact copyAndCat_e3 ρ ρ g M.pos (C M.pos) (hC M.pos) (fs M) (fc M) i

theorem initFeatures_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.initFeatures (g • M) i = ρ (e3OrthPart g) (G.initFeatures M i) := by
  rw [initFeatures_apply, initFeatures_apply, vertexFeatureTriple_e3]
  have ht : (e3OrthPart g • (vertexFeatureTriple M i).1,
      e3OrthPart g • (vertexFeatureTriple M i).2.1,
      e3OrthPart g • (vertexFeatureTriple M i).2.2) =
      ((NeuralNetwork.vecOrthogonalRep 3).prod
        ((NeuralNetwork.vecOrthogonalRep 3).prod (NeuralNetwork.vecOrthogonalRep 3)))
        (e3OrthPart g) (vertexFeatureTriple M i) := by simp only [o3_smul_def]; rfl
  rw [ht]; exact G.inTensorProd_equivariant (e3OrthPart g) (vertexFeatureTriple M i)
theorem enc0Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.enc0Features (g • M) i = ρ (e3OrthPart g) (G.enc0Features M i) :=
  layer_e3_aux G.encLayer0 g M (G.initFeatures_e3 g M) i
theorem pool1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (q : Fin n) :
    G.pool1Features (g • M) q = ρ (e3OrthPart g) (G.pool1Features M q) :=
  pool_e3_aux G.hierarchy.V0 G.hierarchy.V1 G.hierarchy.V1_nonempty G.enc0Features g M
    (by rw [G.hierarchy.hV0, G.hierarchy.hV0]) (G.hierarchy.V1_e3 g M.pos)
    (G.enc0Features_e3 g M) q
theorem enc1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.enc1Features (g • M) i = ρ (e3OrthPart g) (G.enc1Features M i) :=
  layer_e3_aux G.encLayer1 g M (G.pool1Features_e3 g M) i
theorem pool2Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (q : Fin n) :
    G.pool2Features (g • M) q = ρ (e3OrthPart g) (G.pool2Features M q) :=
  pool_e3_aux G.hierarchy.V1 G.hierarchy.V2 G.hierarchy.V2_nonempty G.enc1Features g M
    (G.hierarchy.V1_e3 g M.pos) (G.hierarchy.V2_e3 g M.pos) (G.enc1Features_e3 g M) q
theorem bot1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.bot1Features (g • M) i = ρ (e3OrthPart g) (G.bot1Features M i) :=
  layer_e3_aux G.botLayer1 g M (G.pool2Features_e3 g M) i
theorem bot2Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.bot2Features (g • M) i = ρ (e3OrthPart g) (G.bot2Features M i) :=
  layer_e3_aux G.botLayer2 g M (G.bot1Features_e3 g M) i
theorem botFeatures_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.botFeatures (g • M) i = ρ (e3OrthPart g) (G.botFeatures M i) :=
  layer_e3_aux G.botLayer3 g M (G.bot2Features_e3 g M) i
theorem up1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.up1Features (g • M) i = (ρ.prod ρ) (e3OrthPart g) (G.up1Features M i) :=
  copyAndCat_e3_aux G.hierarchy.V2 G.hierarchy.V2_nonempty G.enc1Features G.botFeatures g M
    (G.hierarchy.V2_e3 g M.pos) (G.enc1Features_e3 g M) (G.botFeatures_e3 g M) i
theorem dec1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.dec1Features (g • M) i = ρ (e3OrthPart g) (G.dec1Features M i) :=
  layer_e3_aux G.decLayer1 g M (G.up1Features_e3 g M) i
theorem up0Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.up0Features (g • M) i = (ρ.prod ρ) (e3OrthPart g) (G.up0Features M i) :=
  copyAndCat_e3_aux G.hierarchy.V1 G.hierarchy.V1_nonempty G.enc0Features G.dec1Features g M
    (G.hierarchy.V1_e3 g M.pos) (G.enc0Features_e3 g M) (G.dec1Features_e3 g M) i
theorem dec0aFeatures_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.dec0aFeatures (g • M) i = ρ (e3OrthPart g) (G.dec0aFeatures M i) :=
  layer_e3_aux G.decLayer0a g M (G.up0Features_e3 g M) i
theorem dec0bFeatures_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.dec0bFeatures (g • M) i = ρ (e3OrthPart g) (G.dec0bFeatures M i) :=
  layer_e3_aux G.decLayer0b g M (G.dec0aFeatures_e3 g M) i
theorem out1Features_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.out1Features (g • M) i = ρ (e3OrthPart g) (G.out1Features M i) := by
  rw [out1Features_apply, out1Features_apply, G.dec0bFeatures_e3 g M i]
  exact G.outTensorProd1_equivariant (e3OrthPart g) (G.dec0bFeatures M i)
/-- End-to-end $\mathrm{E}(3)$-equivariance of `MultiScaleSEGNN.predict`. -/
theorem predict_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (i : Fin n) :
    G.predict (g • M) i = e3OrthPart g • G.predict M i := by
  rw [predict_apply, predict_apply, G.out1Features_e3 g M i,
    G.outTensorProd2_equivariant (e3OrthPart g) (G.out1Features M i), o3_smul_def]; rfl
/-- End-to-end $\mathrm{SE}(3)$-equivariance of `MultiScaleSEGNN.predict` (Figure 1, §3.3). -/
theorem predict_se3 (G : MultiScaleSEGNN n ρ) (g : SE3) (M : ArteryMesh n) (i : Fin n) :
    G.predict (g • M) i = se3RotPart g • G.predict M i := by
  rw [← ArteryMesh.toE3_smul, G.predict_e3 (se3ToE3 g) M i, e3OrthPart_se3ToE3, so3ToO3_smul]
private lemma se3RotPart_se3OfTrans (t : Vec3) : se3RotPart (se3OfTrans t) = 1 :=
  SemidirectProduct.rightHom_inl _
private lemma se3RotPart_se3OfRot (r : SO3) : se3RotPart (se3OfRot r) = r :=
  SemidirectProduct.rightHom_inr r
theorem predict_translate (G : MultiScaleSEGNN n ρ) (t : Vec3) (M : ArteryMesh n) :
    G.predict (se3OfTrans t • M) = G.predict M := by
  ext i c; rw [G.predict_se3 (se3OfTrans t) M i, se3RotPart_se3OfTrans, one_smul]
theorem predict_rotate (G : MultiScaleSEGNN n ρ) (r : SO3) (M : ArteryMesh n) (i : Fin n) :
    G.predict (se3OfRot r • M) i = r • G.predict M i := by
  rw [G.predict_se3 (se3OfRot r) M i, se3RotPart_se3OfRot]
theorem predictMatrix_translate (G : MultiScaleSEGNN n ρ) (t : Vec3) (M : ArteryMesh n) :
    G.predictMatrix (se3OfTrans t • M) = G.predictMatrix M := by
  rw [predictMatrix_def, predictMatrix_def, G.predict_translate]
theorem predictMatrix_se3_row (G : MultiScaleSEGNN n ρ) (g : SE3) (M : ArteryMesh n) (i : Fin n) :
    G.predictMatrix (g • M) i = (se3RotPart g).1 *ᵥ G.predictMatrix M i := by
  ext c; rw [predictMatrix_apply, G.predict_se3 g M i, so3_smul_apply]; rfl
/-- Matrix-form $\mathrm{SE}(3)$-equivariance: $Y(g \cdot M) = Y(M)\, R^\mathsf{T}$. -/
theorem predictMatrix_se3 (G : MultiScaleSEGNN n ρ) (g : SE3) (M : ArteryMesh n) :
    G.predictMatrix (g • M) = G.predictMatrix M * (se3RotPart g).1ᵀ := by
  ext i c; rw [G.predictMatrix_se3_row g M i, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, mul_comm]

private lemma o3_smul_eq_toLI (R : O3) (v : Vec3) :
    R • v = (Matrix.OrthogonalGroup.toLinearIsometryEquiv R).toLinearIsometry v := by
  rw [o3_smul_def]; rfl
private lemma metrics_e3_aux (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    approxError (fun j ↦ e3OrthPart g • V j) (G.predict (g • M)) = approxError V (G.predict M) ∧
      meanCosineSimilarity (fun j ↦ e3OrthPart g • V j) (G.predict (g • M)) =
        meanCosineSimilarity V (G.predict M) := by
  have h := equivariant_predictor_preserves_metrics (fun _ M' ↦ g • M') (fun M' ↦ G.predict M')
    (Matrix.OrthogonalGroup.toLinearIsometryEquiv (e3OrthPart g)).toLinearIsometry M V
    (funext fun j ↦ by rw [G.predict_e3 g M j, o3_smul_eq_toLI])
  simpa only [← o3_smul_eq_toLI] using h
theorem approxError_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n) (V : Fin n → Vec3) :
    approxError (fun j ↦ e3OrthPart g • V j) (G.predict (g • M)) =
      approxError V (G.predict M) := (G.metrics_e3_aux g M V).1
theorem approxError_se3 (G : MultiScaleSEGNN n ρ) (g : SE3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    approxError (fun j ↦ se3RotPart g • V j) (G.predict (g • M)) =
      approxError V (G.predict M) := by
  simpa only [ArteryMesh.toE3_smul, e3OrthPart_se3ToE3, so3ToO3_smul] using
    G.approxError_e3 (se3ToE3 g) M V
theorem approxError_rotate (G : MultiScaleSEGNN n ρ) (r : SO3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    approxError (fun j ↦ r • V j) (G.predict (se3OfRot r • M)) = approxError V (G.predict M) := by
  simpa only [se3RotPart_se3OfRot] using G.approxError_se3 (se3OfRot r) M V
theorem meanCosineSimilarity_e3 (G : MultiScaleSEGNN n ρ) (g : E3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    meanCosineSimilarity (fun j ↦ e3OrthPart g • V j) (G.predict (g • M)) =
      meanCosineSimilarity V (G.predict M) := (G.metrics_e3_aux g M V).2
theorem meanCosineSimilarity_se3 (G : MultiScaleSEGNN n ρ) (g : SE3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    meanCosineSimilarity (fun j ↦ se3RotPart g • V j) (G.predict (g • M)) =
      meanCosineSimilarity V (G.predict M) := by
  simpa only [ArteryMesh.toE3_smul, e3OrthPart_se3ToE3, so3ToO3_smul] using
    G.meanCosineSimilarity_e3 (se3ToE3 g) M V
theorem meanCosineSimilarity_rotate (G : MultiScaleSEGNN n ρ) (r : SO3) (M : ArteryMesh n)
    (V : Fin n → Vec3) :
    meanCosineSimilarity (fun j ↦ r • V j) (G.predict (se3OfRot r • M)) =
      meanCosineSimilarity V (G.predict M) := by
  simpa only [se3RotPart_se3OfRot] using G.meanCosineSimilarity_se3 (se3OfRot r) M V
theorem nmaeVar_e3 {m : ℕ} {size : Fin m → ℕ} (G : ∀ k : Fin m, MultiScaleSEGNN (size k) ρ)
    (g : Fin m → E3) (M : ∀ k : Fin m, ArteryMesh (size k))
    (V : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) :
    nmaeVar (fun k j ↦ e3OrthPart (g k) • V k j) (fun k ↦ (G k).predict (g k • M k)) i =
      nmaeVar V (fun k ↦ (G k).predict (M k)) i := by
  have h := nmaeVar_map_isometry
    (fun k ↦ (Matrix.OrthogonalGroup.toLinearIsometryEquiv (e3OrthPart (g k))).toLinearIsometry)
    V (fun k ↦ (G k).predict (M k)) i
  simpa only [← o3_smul_eq_toLI, ← predict_e3] using h
theorem nmaeVar_se3 {m : ℕ} {size : Fin m → ℕ} (G : ∀ k : Fin m, MultiScaleSEGNN (size k) ρ)
    (g : Fin m → SE3) (M : ∀ k : Fin m, ArteryMesh (size k))
    (V : ∀ k : Fin m, Fin (size k) → Vec3) (i : Fin m) :
    nmaeVar (fun k j ↦ se3RotPart (g k) • V k j) (fun k ↦ (G k).predict (g k • M k)) i =
      nmaeVar V (fun k ↦ (G k).predict (M k)) i := by
  simpa only [ArteryMesh.toE3_smul, e3OrthPart_se3ToE3, so3ToO3_smul] using
    nmaeVar_e3 G (fun k ↦ se3ToE3 (g k)) M V i
theorem nmae_e3 (G : MultiScaleSEGNN n ρ) {m : ℕ} (g : Fin m → E3) (M : Fin m → ArteryMesh n)
    (V : Fin m → Fin n → Vec3) (i : Fin m) :
    nmae (fun k j ↦ e3OrthPart (g k) • V k j) (fun k ↦ G.predict (g k • M k)) i =
      nmae V (fun k ↦ G.predict (M k)) i := by
  have h := nmae_map_isometry
    (fun k ↦ (Matrix.OrthogonalGroup.toLinearIsometryEquiv (e3OrthPart (g k))).toLinearIsometry)
    V (fun k ↦ G.predict (M k)) i
  simpa only [← o3_smul_eq_toLI, ← predict_e3] using h
theorem nmae_se3 (G : MultiScaleSEGNN n ρ) {m : ℕ} (g : Fin m → SE3) (M : Fin m → ArteryMesh n)
    (V : Fin m → Fin n → Vec3) (i : Fin m) :
    nmae (fun k j ↦ se3RotPart (g k) • V k j) (fun k ↦ G.predict (g k • M k)) i =
      nmae V (fun k ↦ G.predict (M k)) i := by
  simpa only [ArteryMesh.toE3_smul, e3OrthPart_se3ToE3, so3ToO3_smul] using
    G.nmae_e3 (fun k ↦ se3ToE3 (g k)) M V i

end MultiScaleSEGNN

/-! ### Non-Degenerate End-to-End FPS + Clebsch–Gordan `MultiScaleSEGNN` Witness -/

/-- Three-level farthest-point sampling hierarchy (`4 → 3 → 2`) on `sampleBifurcationMesh`. -/
noncomputable def sampleBifurcationHierarchy : ScaleHierarchy 4 :=
  fpsScaleHierarchy 4 3 2 0 (by decide) (by decide)
theorem sampleBifurcationHierarchy_def :
    sampleBifurcationHierarchy = fpsScaleHierarchy 4 3 2 0 (by decide) (by decide) := by rfl
@[simp] theorem sampleBifurcationHierarchy_V0 (p : Fin 4 → Vec3) :
    sampleBifurcationHierarchy.V0 p = Finset.univ := by
  rw [sampleBifurcationHierarchy_def, fpsScaleHierarchy_V0]
@[simp] theorem sampleBifurcationHierarchy_V1 (p : Fin 4 → Vec3) :
    sampleBifurcationHierarchy.V1 p = EuclideanGeometry.fpsSubset p 0 3 := by
  rw [sampleBifurcationHierarchy_def, fpsScaleHierarchy_V1]
@[simp] theorem sampleBifurcationHierarchy_V2 (p : Fin 4 → Vec3) :
    sampleBifurcationHierarchy.V2 p = EuclideanGeometry.fpsSubset p 0 2 := by
  rw [sampleBifurcationHierarchy_def, fpsScaleHierarchy_V2]
theorem sampleBifurcationHierarchy_V0_card :
    (sampleBifurcationHierarchy.V0 sampleBifurcationPos).card = 4 := by
  rw [sampleBifurcationHierarchy_V0, Finset.card_univ, Fintype.card_fin]
theorem sampleBifurcationHierarchy_V1_card :
    (sampleBifurcationHierarchy.V1 sampleBifurcationPos).card = 3 := by
  rw [sampleBifurcationHierarchy_def, fpsScaleHierarchy_V1_card]; decide
theorem sampleBifurcationHierarchy_V2_card :
    (sampleBifurcationHierarchy.V2 sampleBifurcationPos).card = 2 := by
  rw [sampleBifurcationHierarchy_def, fpsScaleHierarchy_V2_card]; decide

/-- Non-degenerate Figure 1 `MultiScaleSEGNN` witness on `scalarVecO3Rep` parameterized by `wc`. -/
noncomputable def sampleBifurcationSEGNN (wc : ℝ) : MultiScaleSEGNN 4 scalarVecO3Rep where
  hierarchy := sampleBifurcationHierarchy
  inTensorProd := normMixedTripleTensorProd 100 1 1 1
  inTensorProd_equivariant := isRepEquivariant_normMixedTripleTensorProd 100 1 1 1
  encLayer0 := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V0
    (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
    3 1 1 1 (1 / 10000) (1 / 100000)
  encLayer1 := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V1 sampleBifurcationHierarchy.V1_e3
    3 1 1 1 (1 / 10000) (1 / 100000)
  botLayer1 := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2 sampleBifurcationHierarchy.V2_e3
    3 1 1 1 (1 / 10000) (1 / 100000)
  botLayer2 := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2 sampleBifurcationHierarchy.V2_e3
    3 1 1 1 (1 / 10000) (1 / 100000)
  botLayer3 := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2 sampleBifurcationHierarchy.V2_e3
    3 1 1 1 (1 / 10000) (1 / 100000)
  decLayer1 := mixedSkipSEGNNLayer sampleBifurcationHierarchy.V1 sampleBifurcationHierarchy.V1_e3
    3 1 wc 1 1 (1 / 10000) (1 / 100000)
  decLayer0a := mixedSkipSEGNNLayer sampleBifurcationHierarchy.V0
    (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
    3 1 1 1 1 (1 / 10000) (1 / 100000)
  decLayer0b := mixedResNetSEGNNLayer sampleBifurcationHierarchy.V0
    (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
    3 1 1 1 (1 / 10000) (1 / 100000)
  outTensorProd1 := mixedOutLayer1 1 0 1 1
  outTensorProd1_equivariant := isRepEquivariant_mixedOutLayer1 1 0 1 1
  outTensorProd2 := mixedOutLayer2 1 1
  outTensorProd2_equivariant := isRepEquivariant_mixedOutLayer2 1 1

@[simp] theorem sampleBifurcationSEGNN_hierarchy (wc : ℝ) :
    (sampleBifurcationSEGNN wc).hierarchy = sampleBifurcationHierarchy := by rfl
@[simp] theorem sampleBifurcationSEGNN_inTensorProd (wc : ℝ) :
    (sampleBifurcationSEGNN wc).inTensorProd = normMixedTripleTensorProd 100 1 1 1 := by rfl
@[simp] theorem sampleBifurcationSEGNN_encLayer0 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).encLayer0 = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V0
      (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
      3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_encLayer1 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).encLayer1 = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V1
      sampleBifurcationHierarchy.V1_e3 3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_botLayer1 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).botLayer1 = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2
      sampleBifurcationHierarchy.V2_e3 3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_botLayer2 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).botLayer2 = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2
      sampleBifurcationHierarchy.V2_e3 3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_botLayer3 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).botLayer3 = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V2
      sampleBifurcationHierarchy.V2_e3 3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_decLayer1 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).decLayer1 = mixedSkipSEGNNLayer sampleBifurcationHierarchy.V1
      sampleBifurcationHierarchy.V1_e3 3 1 wc 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_decLayer0a (wc : ℝ) :
    (sampleBifurcationSEGNN wc).decLayer0a = mixedSkipSEGNNLayer sampleBifurcationHierarchy.V0
      (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
      3 1 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_decLayer0b (wc : ℝ) :
    (sampleBifurcationSEGNN wc).decLayer0b = mixedResNetSEGNNLayer sampleBifurcationHierarchy.V0
      (fun _ _ ↦ by rw [sampleBifurcationHierarchy.hV0, sampleBifurcationHierarchy.hV0])
      3 1 1 1 (1 / 10000) (1 / 100000) := by rfl
@[simp] theorem sampleBifurcationSEGNN_outTensorProd1 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).outTensorProd1 = mixedOutLayer1 1 0 1 1 := by rfl
@[simp] theorem sampleBifurcationSEGNN_outTensorProd2 (wc : ℝ) :
    (sampleBifurcationSEGNN wc).outTensorProd2 = mixedOutLayer2 1 1 := by rfl

/-- $\mathrm{SE}(3)$-equivariance instantiated on `sampleBifurcationSEGNN 1` and
`sampleBifurcationMesh`. -/
theorem sampleBifurcationSEGNN_predict_se3 (g : SE3) (i : Fin 4) :
    (sampleBifurcationSEGNN 1).predict (g • sampleBifurcationMesh) i =
      se3RotPart g • (sampleBifurcationSEGNN 1).predict sampleBifurcationMesh i :=
  (sampleBifurcationSEGNN 1).predict_se3 g sampleBifurcationMesh i

end Papers.arxiv_2302_08780
