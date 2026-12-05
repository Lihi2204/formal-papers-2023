module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, Azin Shahiri, "The tilted
   CHSH games: an operator algebraic classification", arXiv:2302.08475 (v1),
   https://arxiv.org/abs/2302.08475. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.OperatorAlgebraClassification.K0Liftable
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2302_08475.DihedralAlgebra
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# Binary-Input Binary-Output Games and Real Bias Polynomials

This module formalizes Section 2 (`Binary-games.tex`: general binary-input binary-output game
representation reduction at lines 5–99 and Proposition `Real polynomials: binary game` at
lines 107–195) of Alexander Frei and Azin Shahiri, *The tilted CHSH games: an operator algebraic
classification*, `arXiv:2302.08475v1`, verified under standard Lean axioms.

## Main declarations

- `TwoPlayerCStarAlgebra`, `twoPlayerTmul`, `gameGenUA`, `gameGenVA`, `gameGenUB`, `gameGenVB`:
  the two-player $C^*$-algebra $C^*(u^2 = 1 = v^2) \otimes_{\min} C^*(u^2 = 1 = v^2)$ and its
  four involutive generators (`Binary-games.tex:8`).
- `twoPlayerEmbedding`, `twoPlayerEmbedding_injective`, `twoPlayerEmbedding_isometry`,
  `norm_twoPlayer_eq_iSup_fiber`, `norm_twoPlayer_eq_sSup_fiber`: faithful embedding into
  $C([-1, 1] \times [-1, 1], M_2(\mathbb{C}) \otimes M_2(\mathbb{C}))$ and operator norm
  reduction (`Binary-games.tex:30–75`).
- `specProjPlus`, `specProjMinus`, `one_add_tmul_involutions`, `one_sub_tmul_involutions`,
  `one_add_tmul_left_involution`, `one_sub_tmul_left_involution`,
  `one_add_tmul_right_involution`, `one_sub_tmul_right_involution`: spectral projection recovery
  identities (`Binary-games.tex:128–147`).
- `realBiasPolynomial`, `binaryGameWinningProj`, `nonlocalGameOperator`,
  `realPolynomial_to_nonlocalGame`, `realPolynomial_optimal_state_iff`: Proposition
  `Real polynomials: binary game` (`Binary-games.tex:160–172`).
-/

public noncomputable section

namespace Papers.arxiv_2302_08475

open CStarAlgebra Complex Matrix
open scoped CStarAlgebra ComplexConjugate Kronecker Matrix.Norms.L2Operator TensorProduct Topology
universe u
private abbrev DihedralAlg := CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)
private lemma dense_induction {X : Type*} [TopologicalSpace X] {S : Set X} (hd : Dense S)
    {P : X → Prop} (hclosed : IsClosed {x | P x}) (hS : ∀ y ∈ S, P y) (x : X) : P x :=
  (hd.closure_eq ▸ hclosed.closure_subset_iff.mpr hS) (Set.mem_univ x)
private lemma coe_sum_completion {M : Type*} [NormedAddCommGroup M]
    {ι : Type*} (s : Finset ι) (f : ι → M) : (((∑ i ∈ s, f i : M) : UniformSpace.Completion M)) =
      ∑ i ∈ s, ((f i : M) : UniformSpace.Completion M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, UniformSpace.Completion.coe_add, ih]
private lemma ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
private lemma sq_le_of_nonneg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith [hb, h]
private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith [ha, hb, h]

/-! ### Section 1: Two-Player Binary-Input Binary-Output $C^*$-Algebra -/

/-- Underlying two-player $C^*$-algebra for binary-input binary-output nonlocal games
(`Binary-games.tex:8`):
$\mathrm{C}^*(\text{twoplayer}) = \mathrm{C}^*(u^2 = 1 = v^2) \otimes_{\min}
\mathrm{C}^*(u^2 = 1 = v^2)$. -/
abbrev TwoPlayerCStarAlgebra := CStarAlgebra.SpatialTensorProduct
    (CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0))
    (CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0))
/-- Target continuous matrix-valued function space
$C([-1, 1] \times [-1, 1], M_2(\mathbb{C}) \otimes M_2(\mathbb{C}))$ (`Binary-games.tex:45`). -/
abbrev TwoPlayerFiberSpace :=
  C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
/-- Elementary tensor $a \otimes b$ in `TwoPlayerCStarAlgebra`. -/
def twoPlayerTmul (a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    TwoPlayerCStarAlgebra := CStarAlgebra.SpatialTensorProduct.tmul _ _ a b
@[simp] lemma twoPlayerTmul_add_left (a₁ a₂ b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul (a₁ + a₂) b = twoPlayerTmul a₁ b + twoPlayerTmul a₂ b :=
  LinearMap.congr_fun ((CStarAlgebra.SpatialTensorProduct.tmul _ _).map_add a₁ a₂) b
@[simp] lemma twoPlayerTmul_add_right (a b₁ b₂ : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul a (b₁ + b₂) = twoPlayerTmul a b₁ + twoPlayerTmul a b₂ :=
  (CStarAlgebra.SpatialTensorProduct.tmul _ _ a).map_add b₁ b₂
@[simp] lemma twoPlayerTmul_smul_left (c : ℂ)
    (a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul (c • a) b = c • twoPlayerTmul a b :=
  LinearMap.congr_fun ((CStarAlgebra.SpatialTensorProduct.tmul _ _).map_smul c a) b
@[simp] lemma twoPlayerTmul_smul_right (c : ℂ)
    (a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul a (c • b) = c • twoPlayerTmul a b :=
  (CStarAlgebra.SpatialTensorProduct.tmul _ _ a).map_smul c b
@[simp] lemma twoPlayerTmul_sub_left (a₁ a₂ b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul (a₁ - a₂) b = twoPlayerTmul a₁ b - twoPlayerTmul a₂ b :=
  LinearMap.congr_fun ((CStarAlgebra.SpatialTensorProduct.tmul _ _).map_sub a₁ a₂) b
@[simp] lemma twoPlayerTmul_sub_right (a b₁ b₂ : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul a (b₁ - b₂) = twoPlayerTmul a b₁ - twoPlayerTmul a b₂ :=
  (CStarAlgebra.SpatialTensorProduct.tmul _ _ a).map_sub b₁ b₂
@[simp] lemma twoPlayerTmul_zero_left (b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 0 b = 0 :=
  LinearMap.congr_fun ((CStarAlgebra.SpatialTensorProduct.tmul _ _).map_zero) b
@[simp] lemma twoPlayerTmul_zero_right (a : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul a 0 = 0 := (CStarAlgebra.SpatialTensorProduct.tmul _ _ a).map_zero
@[simp] lemma twoPlayerTmul_mul_tmul
    (a₁ a₂ b₁ b₂ : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul a₁ b₁ * twoPlayerTmul a₂ b₂ = twoPlayerTmul (a₁ * a₂) (b₁ * b₂) :=
  CStarAlgebra.SpatialTensorProduct.ext <| CStarAlgebra.spatialElemOp_mul _ _ a₁ a₂ b₁ b₂
@[simp] lemma star_twoPlayerTmul (a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    star (twoPlayerTmul a b) = twoPlayerTmul (star a) (star b) :=
  CStarAlgebra.SpatialTensorProduct.ext <| CStarAlgebra.spatialElemOp_star _ _ a b
lemma twoPlayerTmul_isSelfAdjoint {a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsSelfAdjoint (twoPlayerTmul a b) := by
  simp [IsSelfAdjoint, ha.star_eq, hb.star_eq]
private lemma twoPlayer_dense_span : Dense (Submodule.span ℂ {t : TwoPlayerCStarAlgebra |
      ∃ (a b : DihedralAlg), t = twoPlayerTmul a b} : Set TwoPlayerCStarAlgebra) :=
  (CStarAlgebra.isSpatialCStarTensorProduct_spatialTensorProduct DihedralAlg DihedralAlg).1
private lemma twoPlayerTmul_one_one_mul (x : TwoPlayerCStarAlgebra) : twoPlayerTmul 1 1 * x = x :=
  dense_induction twoPlayer_dense_span (isClosed_eq (continuous_const.mul continuous_id)
    continuous_id) (fun _ hy ↦ Submodule.span_induction (p := fun z _ ↦ twoPlayerTmul 1 1 * z = z)
      (by rintro _ ⟨a, b, rfl⟩; simp) (by simp) (fun _ _ _ _ hu hv ↦ by rw [mul_add, hu, hv])
      (fun _ _ _ hu ↦ by rw [mul_smul_comm, hu]) hy) x
/-- Scoped multiplicative identity `1 = twoPlayerTmul 1 1` on `TwoPlayerCStarAlgebra`. -/
scoped instance instOneTwoPlayer : One TwoPlayerCStarAlgebra := ⟨twoPlayerTmul 1 1⟩
@[simp] lemma twoPlayerTmul_one_one : twoPlayerTmul 1 1 = (1 : TwoPlayerCStarAlgebra) := rfl
/-- First Alice generator $u \otimes 1$ in `TwoPlayerCStarAlgebra`. -/
def gameGenUA : TwoPlayerCStarAlgebra :=
  twoPlayerTmul (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 0)) 1
/-- Second Alice generator $v \otimes 1$ in `TwoPlayerCStarAlgebra`. -/
def gameGenVA : TwoPlayerCStarAlgebra :=
  twoPlayerTmul (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 1)) 1
/-- First Bob generator $1 \otimes u$ in `TwoPlayerCStarAlgebra`. -/
def gameGenUB : TwoPlayerCStarAlgebra :=
  twoPlayerTmul 1 (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 0))
/-- Second Bob generator $1 \otimes v$ in `TwoPlayerCStarAlgebra`. -/
def gameGenVB : TwoPlayerCStarAlgebra :=
  twoPlayerTmul 1 (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 1))
private lemma ofGroup_sr_mul_self (k : ZMod 0) :
    (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr k) : DihedralAlg) *
      (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr k) :
        DihedralAlg) = 1 := congrArg Subtype.val (by
    rw [← map_mul, DihedralGroup.sr_mul_self, map_one] :
      CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr k) *
        CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr k) = 1)
private lemma ofGroup_sr_isSelfAdjoint (k : ZMod 0) : IsSelfAdjoint
    (CStarAlgebra.GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr k) : DihedralAlg) :=
  congrArg Subtype.val ((Unitary.star_eq_inv (CStarAlgebra.GroupCStarAlgebra.ofGroup
    (DihedralGroup 0) (DihedralGroup.sr k))).trans (inv_eq_of_mul_eq_one_right
    (Subtype.ext (ofGroup_sr_mul_self k))))
lemma gameGenUA_isSelfAdjoint : IsSelfAdjoint gameGenUA := by
  simp [IsSelfAdjoint, gameGenUA, (ofGroup_sr_isSelfAdjoint 0).star_eq]
lemma gameGenVA_isSelfAdjoint : IsSelfAdjoint gameGenVA := by
  simp [IsSelfAdjoint, gameGenVA, (ofGroup_sr_isSelfAdjoint 1).star_eq]
lemma gameGenUB_isSelfAdjoint : IsSelfAdjoint gameGenUB := by
  simp [IsSelfAdjoint, gameGenUB, (ofGroup_sr_isSelfAdjoint 0).star_eq]
lemma gameGenVB_isSelfAdjoint : IsSelfAdjoint gameGenVB := by
  simp [IsSelfAdjoint, gameGenVB, (ofGroup_sr_isSelfAdjoint 1).star_eq]
lemma gameGenUA_mul_self : gameGenUA * gameGenUA = 1 := by simp [gameGenUA, ofGroup_sr_mul_self]
lemma gameGenVA_mul_self : gameGenVA * gameGenVA = 1 := by simp [gameGenVA, ofGroup_sr_mul_self]
lemma gameGenUB_mul_self : gameGenUB * gameGenUB = 1 := by simp [gameGenUB, ofGroup_sr_mul_self]
lemma gameGenVB_mul_self : gameGenVB * gameGenVB = 1 := by simp [gameGenVB, ofGroup_sr_mul_self]
lemma commute_gameGenUA_gameGenUB : Commute gameGenUA gameGenUB := by
  simp [Commute, SemiconjBy, gameGenUA, gameGenUB]
lemma commute_gameGenUA_gameGenVB : Commute gameGenUA gameGenVB := by
  simp [Commute, SemiconjBy, gameGenUA, gameGenVB]
lemma commute_gameGenVA_gameGenUB : Commute gameGenVA gameGenUB := by
  simp [Commute, SemiconjBy, gameGenVA, gameGenUB]
lemma commute_gameGenVA_gameGenVB : Commute gameGenVA gameGenVB := by
  simp [Commute, SemiconjBy, gameGenVA, gameGenVB]

/-! ### Section 2: Faithful Embedding and Fiber Supremum Norm Identity (`Binary-games.tex:30–75`) -/
section Embedding
private abbrev ParamSpace := Set.Icc (-1 : ℝ) 1
private abbrev H2 := EuclideanSpace ℂ (Fin 2)
private abbrev H4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev PairList := List (DihedralAlg × DihedralAlg)
private abbrev Vec2 (H : Type*) := WithLp 2 (Fin 2 → H)
private noncomputable abbrev GNSRep := CStarAlgebra.nonUnitalSpectralGNSRep DihedralAlg
private abbrev ComplTensor (E F : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := UniformSpace.Completion (E ⊗[ℂ] F)
private noncomputable abbrev extMapL {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) : ComplTensor E F →L[ℂ] ComplTensor E F :=
  CStarAlgebra.extendTensorOp (TensorProduct.mapL A B)
private lemma norm_withLp_le_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (w : ι → E) : ‖WithLp.toLp 2 w‖ ≤ ∑ i : ι, ‖w i‖ :=
  sq_le_of_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by
    classical
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
private def fiberElem (a b : DihedralAlg) : TwoPlayerFiberSpace where
  toFun p := canonicalRepresentation a p.1 ⊗ₖ canonicalRepresentation b p.2
  continuous_toFun := continuous_pi fun ⟨i₁, i₂⟩ ↦ continuous_pi fun ⟨j₁, j₂⟩ ↦
    ((continuous_apply j₁).comp ((continuous_apply i₁).comp
      ((canonicalRepresentation a).continuous.comp continuous_fst))).mul ((continuous_apply j₂).comp
      ((continuous_apply i₂).comp ((canonicalRepresentation b).continuous.comp continuous_snd)))
@[simp] private lemma fiberElem_apply (a b : DihedralAlg) (p : ParamSpace × ParamSpace) :
    fiberElem a b p = canonicalRepresentation a p.1 ⊗ₖ canonicalRepresentation b p.2 := rfl
private def blockOpHom (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : CStarMatrix (Fin d) (Fin d) (H →L[ℂ] H) →⋆ₙₐ[ℂ]
      (WithLp 2 (Fin d → H) →L[ℂ] WithLp 2 (Fin d → H)) where
  toFun M := LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, M i j (v.ofLp j)
      map_add' := fun _ _ ↦ by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [Finset.smul_sum] }
    (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖)
    fun v ↦ (norm_withLp_le_sum fun i : Fin d ↦ ∑ j : Fin d, M i j (v.ofLp j)).trans (by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ ((M i j).le_opNorm (v.ofLp j)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)))
  map_zero' := by ext v i; simp
  map_add' _ _ := by ext v i; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext v i; simp [Finset.smul_sum]
  map_mul' _ _ := by
    ext v i; simp only [CStarMatrix.mul_apply, mul_apply_eq_comp, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, sum_apply, map_sum]; rw [Finset.sum_comm]
  map_star' _ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; simp only [PiLp.inner_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply,
      ContinuousLinearMap.star_eq_adjoint, sum_inner, inner_sum,
      ContinuousLinearMap.adjoint_inner_left]; rw [Finset.sum_comm]
private lemma norm_blockOpHom (d : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : CStarMatrix (Fin d) (Fin d) (H →L[ℂ] H)) :
    ‖blockOpHom d H M‖ = ‖M‖ := by
  simpa using (NonUnitalStarAlgHom.isometry (blockOpHom d H) fun M N hMN ↦ by
    ext i j x; simpa [blockOpHom, apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ] using
      congrArg (fun T : WithLp 2 (Fin d → H) →L[ℂ] WithLp 2 (Fin d → H) ↦
        (T (WithLp.toLp 2 (Pi.single j x))).ofLp i) hMN).norm_map_of_map_zero (map_zero _) M
private noncomputable def mat2Op : Mat2 →⋆ₐ[ℂ] (H2 →L[ℂ] H2) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom
private noncomputable def mat4Op : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →⋆ₐ[ℂ] (H4 →L[ℂ] H4) :=
  (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)).toStarAlgHom
private def equivH2H2ToH4 : Vec2 H2 ≃ₗᵢ[ℂ] H4 where
  toFun v := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ (v.ofLp p.1).ofLp p.2
  invFun w := WithLp.toLp 2 fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ w.ofLp (i, j)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' v := eq_of_sq_eq_of_nonneg (norm_nonneg _) (norm_nonneg v) (by
    change ‖(WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ (v.ofLp p.1).ofLp p.2 : H4)‖ ^ 2 = ‖v‖ ^ 2
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type])
@[simp] private lemma equivH2H2ToH4_apply (v : Vec2 H2) (p : Fin 2 × Fin 2) :
    (equivH2H2ToH4 v).ofLp p = (v.ofLp p.1).ofLp p.2 := rfl
private lemma norm_kronecker_list_eq_blockOp (l : List (Mat2 × Mat2)) :
    ‖(l.map fun p ↦ p.1 ⊗ₖ p.2).sum‖ = ‖blockOpHom 2 H2
      (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (l.map fun p ↦ (p.1 i j) • mat2Op p.2).sum)‖ := by
  change ‖mat4Op (l.map fun p ↦ p.1 ⊗ₖ p.2).sum‖ = _
  have hconj (l₀ : List (Mat2 × Mat2)) (v : Vec2 H2) : equivH2H2ToH4 (blockOpHom 2 H2
      (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (l₀.map fun p ↦ (p.1 i j) • mat2Op p.2).sum) v) =
      mat4Op (l₀.map fun p ↦ p.1 ⊗ₖ p.2).sum (equivH2H2ToH4 v) := by
    refine PiLp.ext fun ⟨i₁, i₂⟩ ↦ ?_
    have hstep (hd : Mat2 × Mat2) : (equivH2H2ToH4 (blockOpHom 2 H2
        (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (hd.1 i j) • mat2Op hd.2) v)).ofLp (i₁, i₂) =
        (mat4Op (hd.1 ⊗ₖ hd.2) (equivH2H2ToH4 v)).ofLp (i₁, i₂) := by
      simp only [equivH2H2ToH4_apply, blockOpHom, mat4Op, mat2Op,
        StarAlgEquiv.toStarAlgHom_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
      change (((hd.1 i₁ 0 • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) hd.2) (v.ofLp 0) +
        (hd.1 i₁ 1 • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) hd.2) (v.ofLp 1)).ofLp i₂) = _
      simp only [WithLp.ofLp_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        WithLp.ofLp_smul, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; ring
    induction l₀ with
    | nil => simp [show (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (0 : H2 →L[ℂ] H2)) = 0 by ext; rfl]
    | cons hd tl ih =>
      have hmat : (CStarMatrix.ofMatrix fun i j : Fin 2 ↦
          ((hd :: tl).map fun p ↦ (p.1 i j) • mat2Op p.2).sum) =
          (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (hd.1 i j) • mat2Op hd.2) +
          (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (tl.map fun p ↦ (p.1 i j) • mat2Op p.2).sum) := by
        ext i j; simp only [CStarMatrix.add_apply]; rfl
      rw [hmat, map_add, add_apply, map_add, WithLp.ofLp_add, Pi.add_apply, hstep hd, ih]
      simp only [List.map_cons, List.sum_cons, map_add, add_apply, WithLp.ofLp_add, Pi.add_apply]
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      rw [← equivH2H2ToH4.apply_symm_apply w, ← hconj l, equivH2H2ToH4.norm_map,
        ← equivH2H2ToH4.symm.norm_map]; exact ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      rw [← equivH2H2ToH4.norm_map, hconj l]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [equivH2H2ToH4.norm_map]))
private lemma single_H2_inner (i j : Fin 2) : inner ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : H2)
      (WithLp.toLp 2 (Pi.single j (1 : ℂ)) : H2) = if i = j then 1 else 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
private lemma blockOp_eq_tensor_rep {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (κ : DihedralAlg →⋆ₐ[ℂ] Mat2)
    (ψ : DihedralAlg →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (l : PairList) :
    ‖blockOpHom 2 H (CStarMatrix.ofMatrix fun i j : Fin 2 ↦
      (l.map fun p ↦ (κ p.1 i j) • ψ p.2).sum)‖ =
      ‖(l.map fun p ↦ extMapL (ψ p.2) (mat2Op (κ p.1))).sum‖ := by
  let B : CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
    CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (l.map fun p ↦ (κ p.1 i j) • ψ p.2).sum
  let T := (l.map fun p ↦ extMapL (ψ p.2) (mat2Op (κ p.1))).sum
  let e : Fin 2 → H2 := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℂ))
  let embed (v : Vec2 H) : ComplTensor H H2 :=
    ∑ j : Fin 2, ((v.ofLp j ⊗ₜ[ℂ] e j : H ⊗[ℂ] H2) : ComplTensor H H2)
  have hembed_norm (v : Vec2 H) : ‖embed v‖ = ‖v‖ :=
    eq_of_sq_eq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by
      rw [← Complex.ofReal_inj, ofReal_norm_sq, ofReal_norm_sq]
      simp only [embed, sum_inner, inner_sum, UniformSpace.Completion.inner_coe,
        TensorProduct.inner_tmul, e, single_H2_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← ofReal_norm_sq,
        PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum])
  have he_act (a : DihedralAlg) (j : Fin 2) :
      mat2Op (κ a) (e j) = ∑ i : Fin 2, (κ a i j) • e i := by
    ext k; fin_cases j <;> fin_cases k <;>
      simp [mat2Op, e, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have haction (v : Vec2 H) : T (embed v) = embed (blockOpHom 2 H B v) := by
    induction l with
    | nil =>
      simp only [T, B, List.map_nil, List.sum_nil, zero_apply,
        show (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (0 : H →L[ℂ] H)) = 0 by ext; rfl, map_zero]
      simp [embed]
    | cons hd tl ih =>
      have hB : B = (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (κ hd.1 i j) • ψ hd.2) +
          (CStarMatrix.ofMatrix fun i j : Fin 2 ↦ (tl.map fun p ↦ (κ p.1 i j) • ψ p.2).sum) := by
        ext i j; simp only [B, CStarMatrix.add_apply]; rfl
      have hemb_add (u w : Vec2 H) : embed (u + w) = embed u + embed w := by
        simp only [embed, WithLp.ofLp_add, Pi.add_apply, TensorProduct.add_tmul,
          UniformSpace.Completion.coe_add, Finset.sum_add_distrib]
      simp only [T, List.map_cons, List.sum_cons, add_apply] at ih ⊢
      rw [ih, hB, map_add, add_apply, hemb_add]; congr 1
      simp only [embed, map_sum, CStarAlgebra.extendTensorOp_coe, TensorProduct.mapL_tmul, he_act,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, coe_sum_completion,
        UniformSpace.Completion.coe_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsmul (j : Fin 2) : κ hd.1 i j •
          (((ψ hd.2 (v.ofLp j) ⊗ₜ[ℂ] e i : H ⊗[ℂ] H2) : ComplTensor H H2)) =
          (((κ hd.1 i j • ψ hd.2 (v.ofLp j)) ⊗ₜ[ℂ] e i : H ⊗[ℂ] H2) : ComplTensor H H2) := by
        rw [← UniformSpace.Completion.coe_smul, TensorProduct.smul_tmul']
      simp_rw [hsmul]
      rw [← coe_sum_completion, ← TensorProduct.sum_tmul]; rfl
  have hembed_surj : ∀ x : H ⊗[ℂ] H2, ∃ v : Vec2 H, (x : ComplTensor H H2) = embed v := fun x ↦
    TensorProduct.inductionOn (motive := fun z ↦ ∃ v : Vec2 H, (z : ComplTensor H H2) = embed v) x
      (fun ξ y ↦ ⟨WithLp.toLp 2 fun j ↦ y.ofLp j • ξ, by
        have hy : y = y.ofLp 0 • e 0 + y.ofLp 1 • e 1 := by ext k; fin_cases k <;> simp [e]
        conv_lhs => rw [hy]
        simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul,
          UniformSpace.Completion.coe_add, embed, Fin.sum_univ_two, e, ← TensorProduct.smul_tmul']⟩)
      (fun _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ⟨v₁ + v₂, by
        simp only [UniformSpace.Completion.coe_add, hv₁, hv₂, embed, Fin.sum_univ_two,
          TensorProduct.add_tmul, WithLp.ofLp_add, Pi.add_apply]; abel⟩)
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by
      rw [← hembed_norm (blockOpHom 2 H B v), ← haction v, ← hembed_norm v]; exact T.le_opNorm _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (blockOpHom 2 H B)) fun ζ ↦
      UniformSpace.Completion.induction_on ζ
        (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm))
        fun x ↦ by obtain ⟨v, hv⟩ := hembed_surj x; rw [hv, haction v, hembed_norm, hembed_norm]
                   exact (blockOpHom 2 H B).le_opNorm v)
private def swapCommLI {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : (E ⊗[ℂ] F) →ₗᵢ[ℂ] (F ⊗[ℂ] E) where
  toLinearMap := (TensorProduct.comm ℂ E F).toLinearMap; norm_map' x :=
    eq_of_sq_eq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by
      rw [← Complex.ofReal_inj, ofReal_norm_sq, ofReal_norm_sq]
      refine TensorProduct.inductionOn (motive := fun z ↦
        inner ℂ ((TensorProduct.comm ℂ E F) z) ((TensorProduct.comm ℂ E F) z) = inner ℂ z z)
        x (fun _ _ ↦ by simp [mul_comm]) fun z₁ z₂ hz₁ hz₂ ↦ ?_
      have hcross : inner ℂ ((TensorProduct.comm ℂ E F) z₁) ((TensorProduct.comm ℂ E F) z₂) =
          inner ℂ z₁ z₂ := TensorProduct.inductionOn (motive := fun u ↦
          inner ℂ ((TensorProduct.comm ℂ E F) u) ((TensorProduct.comm ℂ E F) z₂) = inner ℂ u z₂)
          z₁ (fun ξ₁ η₁ ↦ TensorProduct.inductionOn (motive := fun v ↦
            inner ℂ ((TensorProduct.comm ℂ E F) (ξ₁ ⊗ₜ[ℂ] η₁))
              ((TensorProduct.comm ℂ E F) v) = inner ℂ (ξ₁ ⊗ₜ[ℂ] η₁) v) z₂
            (fun _ _ ↦ by simp [TensorProduct.inner_tmul, mul_comm])
            (fun _ _ hv₁ hv₂ ↦ by simp only [map_add, inner_add_right] at hv₁ hv₂ ⊢; rw [hv₁, hv₂]))
          (fun _ _ hu₁ hu₂ ↦ by simp only [map_add, inner_add_left] at hu₁ hu₂ ⊢; rw [hu₁, hu₂])
      simp only [map_add, inner_add_left, inner_add_right, hz₁, hz₂, hcross,
        show inner ℂ ((TensorProduct.comm ℂ E F) z₂) ((TensorProduct.comm ℂ E F) z₁) =
          inner ℂ z₂ z₁ by rw [← inner_conj_symm, hcross, inner_conj_symm]])
private def coeCompletionLM (M : Type u) [NormedAddCommGroup M] [NormedSpace ℂ M] :
    M →ₗ[ℂ] UniformSpace.Completion M where
  toFun := (↑); map_add' _ _ := UniformSpace.Completion.coe_add _ _
  map_smul' _ _ := UniformSpace.Completion.coe_smul _ _
private def swapCompletionTensor {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    ComplTensor E F →L[ℂ] ComplTensor F E :=
  ((coeCompletionLM (F ⊗[ℂ] E)).comp (swapCommLI (E := E) (F := F)).toLinearMap).extendOfNorm
    (coeCompletionLM (E ⊗[ℂ] F))
private lemma swapCompletionTensor_coe {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ξ : E) (η : F) :
    swapCompletionTensor (((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : ComplTensor E F)) =
      ((η ⊗ₜ[ℂ] ξ : F ⊗[ℂ] E) : ComplTensor F E) :=
  LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
    ⟨1, fun x ↦ by simp [coeCompletionLM, UniformSpace.Completion.norm_coe]⟩ (ξ ⊗ₜ[ℂ] η)
private lemma norm_extendTensorOp_swap {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (l : List ((E →L[ℂ] E) × (F →L[ℂ] F))) :
    ‖(l.map fun p ↦ extMapL p.1 p.2).sum‖ = ‖(l.map fun p ↦ extMapL p.2 p.1).sum‖ := by
  let T1 := (l.map fun p ↦ extMapL p.1 p.2).sum; let T2 := (l.map fun p ↦ extMapL p.2 p.1).sum
  have hsymm {A B : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] (ζ : ComplTensor A B) :
      swapCompletionTensor (swapCompletionTensor ζ) = ζ :=
    UniformSpace.Completion.induction_on ζ
      (isClosed_eq (swapCompletionTensor.continuous.comp swapCompletionTensor.continuous)
        continuous_id) fun x ↦ TensorProduct.inductionOn (motive := fun z ↦
        swapCompletionTensor (swapCompletionTensor (z : ComplTensor A B)) = z) x
        (fun _ _ ↦ by simp [swapCompletionTensor_coe])
        (fun _ _ hx₁ hx₂ ↦ by simp [UniformSpace.Completion.coe_add, hx₁, hx₂])
  have hnorm {A B : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] (ζ : ComplTensor A B) :
      ‖swapCompletionTensor ζ‖ ≤ ‖ζ‖ := by
    simpa [swapCompletionTensor, coeCompletionLM] using
      LinearMap.norm_extendOfNorm_apply_le UniformSpace.Completion.denseRange_coe 1
        (fun x ↦ by simp [UniformSpace.Completion.norm_coe]) ζ
  have hconj (ζ : ComplTensor E F) : swapCompletionTensor (T1 ζ) = T2 (swapCompletionTensor ζ) :=
    UniformSpace.Completion.induction_on ζ
      (isClosed_eq (swapCompletionTensor.continuous.comp T1.continuous)
        (T2.continuous.comp swapCompletionTensor.continuous))
      fun x ↦ TensorProduct.inductionOn (motive := fun z ↦
        swapCompletionTensor (T1 (z : ComplTensor E F)) =
          T2 (swapCompletionTensor (z : ComplTensor E F))) x
        (fun ξ η ↦ by induction l with | nil => simp [T1, T2] | cons hd tl ih =>
          simp only [T1, T2, List.map_cons, List.sum_cons, add_apply, map_add] at ih ⊢
          rw [ih]; congr 1; simp [swapCompletionTensor_coe, CStarAlgebra.extendTensorOp_coe])
        (fun _ _ hx₁ hx₂ ↦ by simp only [UniformSpace.Completion.coe_add, map_add, hx₁, hx₂])
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T2) fun ζ ↦ by
      rw [← hsymm (T1 ζ), hconj]; exact (hnorm (T2 (swapCompletionTensor ζ))).trans
        ((T2.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm ζ) (norm_nonneg T2))))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T1) fun ζ ↦ by
      rw [show T2 ζ = swapCompletionTensor (T1 (swapCompletionTensor ζ)) from
        calc T2 ζ = T2 (swapCompletionTensor (swapCompletionTensor ζ)) := by rw [hsymm]
          _ = swapCompletionTensor (T1 (swapCompletionTensor ζ)) := (hconj _).symm]
      exact (hnorm (T1 (swapCompletionTensor ζ))).trans
        ((T1.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm ζ) (norm_nonneg T1))))
private lemma norm_extendTensorOp_swap_pair {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : DihedralAlg →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : DihedralAlg →⋆ₙₐ[ℂ] (F →L[ℂ] F))
    (l : PairList) : ‖(l.map fun p ↦ extMapL (f p.1) (g p.2)).sum‖ =
      ‖(l.map fun p ↦ extMapL (g p.2) (f p.1)).sum‖ := by
  simpa [Function.comp_def] using norm_extendTensorOp_swap (l.map fun p ↦ (f p.1, g p.2))
private lemma norm_op_le_of_selfAdjoint_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v : H, ‖inner ℂ v (T v)‖ ≤ C * ‖v‖ ^ 2) : ‖T‖ ≤ C := by
  have hre (v : H) : |(inner ℂ v (T v)).re| ≤ C * ‖v‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans (hbound v)
  refine ContinuousLinearMap.opNorm_le_bound T hC fun v ↦ ?_; by_cases hv : T v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hC (norm_nonneg v)
  · by_cases hv0 : v = 0; · rw [hv0, map_zero, norm_zero, mul_zero]
    · have ht_pos : 0 < ‖T v‖ := norm_pos_iff.mpr hv; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t : ℝ := Real.sqrt (‖T v‖ / ‖v‖)
      have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos ht_pos hv_pos)
      let u : H := (t : ℂ) • v; let w : H := ((t⁻¹ : ℝ) : ℂ) • T v
      have hT_adj : T.adjoint = T := (ContinuousLinearMap.star_eq_adjoint T).symm.trans hT.star_eq
      have hpol : 4 * ‖T v‖ ^ 2 ≤
          (inner ℂ (u + w) (T (u + w))).re - (inner ℂ (u - w) (T (u - w))).re := by
        have hid : inner ℂ (u + w) (T (u + w)) - inner ℂ (u - w) (T (u - w)) =
            (2 : ℂ) * (inner ℂ u (T w) + inner ℂ w (T u)) := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right]; ring
        have hsym : inner ℂ w (T u) = star (inner ℂ u (T w)) := by
          rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hT_adj, RCLike.star_def]
        have huTw : inner ℂ u (T w) = inner ℂ (T v) (T v) := by
          simp only [u, w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          have hmul : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht0.ne'
          rw [← mul_assoc, mul_comm ((t⁻¹ : ℝ) : ℂ), hmul, one_mul,
            ← ContinuousLinearMap.adjoint_inner_left, hT_adj]
        have hre_id := congrArg Complex.re hid
        rw [Complex.sub_re, hsym, huTw, ← ofReal_norm_sq] at hre_id
        simp only [Complex.star_def, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.add_re, Complex.conj_re, Complex.ofReal_re, zero_mul, sub_zero] at hre_id
        linarith
      have h4 : 4 * ‖T v‖ ^ 2 ≤ C * (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) := by
        have h2 := add_le_add ((le_abs_self _).trans (hre (u + w)))
          ((neg_le_abs _).trans (hre (u - w)))
        rw [← mul_add, parallelogram_law_with_norm ℂ u w] at h2; linarith
      have hsum_uw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 2 * (‖T v‖ * ‖v‖) := by
        simp only [u, w, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), mul_pow, inv_pow, t,
          Real.sq_sqrt (div_nonneg ht_pos.le hv_pos.le)]
        field_simp [ht_pos.ne', hv_pos.ne']; ring
      rw [hsum_uw] at h4; nlinarith
private lemma sum_map_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with | nil => simp | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (tl.length + 1) ↦ f (hd :: tl)[i]).symm
private lemma sum_flatMap_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → α → M) :
    (l.flatMap fun p ↦ l.map fun q ↦ g p q).sum =
      ∑ i : Fin l.length, ∑ j : Fin l.length, g l[i] l[j] := by
  have hflat : ∀ (L : List α) (h : α → List M), (L.flatMap h).sum = (L.map fun x ↦ (h x).sum).sum :=
    fun L h ↦ by induction L with | nil => simp | cons hd tl ih => simp [ih]
  rw [hflat, sum_map_eq_fin_sum]; exact Finset.sum_congr rfl fun i _ ↦ sum_map_eq_fin_sum l (g l[i])
private lemma sum_map_flatMap_eq_fin_sum {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → α → β) (f : β → M) :
    ((l.flatMap fun p ↦ l.map fun q ↦ g p q).map f).sum =
      ∑ i : Fin l.length, ∑ j : Fin l.length, f (g l[i] l[j]) := by
  have hflat : ∀ (L : List α), ((L.flatMap fun p ↦ l.map fun q ↦ g p q).map f).sum =
      (L.flatMap fun p ↦ l.map fun q ↦ f (g p q)).sum := fun L ↦ by
    induction L with | nil => simp | cons hd tl ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, ih]
  rw [hflat l, sum_flatMap_eq_fin_sum]
private def listMulStar (l : PairList) : PairList :=
  l.flatMap fun p ↦ l.map fun q ↦ (star p.1 * q.1, star p.2 * q.2)
private abbrev TensorRepOp {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ρ : DihedralAlg →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ψ : DihedralAlg →⋆ₙₐ[ℂ] (F →L[ℂ] F))
    (l : PairList) : ComplTensor E F →L[ℂ] ComplTensor E F :=
  (l.map fun p ↦ extMapL (ρ p.1) (ψ p.2)).sum
private lemma exists_fin_sum_tmul {E F : Type u} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (x : E ⊗[ℂ] F) :
    ∃ (r : ℕ) (ξ : Fin r → E) (η : Fin r → F), x = ∑ k : Fin r, ξ k ⊗ₜ[ℂ] η k :=
  TensorProduct.inductionOn
    (motive := fun z ↦ ∃ (r : ℕ) (ξ : Fin r → E) (η : Fin r → F), z = ∑ k : Fin r, ξ k ⊗ₜ[ℂ] η k) x
    (fun ξ η ↦ ⟨1, fun _ ↦ ξ, fun _ ↦ η, by simp⟩) (fun _ _ ⟨r₁, ξ₁, η₁, hx₁⟩ ⟨r₂, ξ₂, η₂, hx₂⟩ ↦
      ⟨r₁ + r₂, Fin.append ξ₁ ξ₂, Fin.append η₁ η₂, by
        rw [hx₁, hx₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩)
private lemma linearMap_map_tmul_list {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : DihedralAlg ⊗[ℂ] DihedralAlg →ₗ[ℂ] M) (l : PairList) :
    f (l.map fun p ↦ p.1 ⊗ₜ[ℂ] p.2).sum = (l.map fun p ↦ f (p.1 ⊗ₜ[ℂ] p.2)).sum := by
  induction l with | nil => simp | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
private lemma clm_adjoint_eq_of_tmul {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T₁ T₂ : ComplTensor E F →L[ℂ] ComplTensor E F)
    (h : ∀ (ξ₁ ξ₂ : E) (η₁ η₂ : F),
      inner ℂ (((ξ₁ ⊗ₜ[ℂ] η₁ : E ⊗[ℂ] F) : ComplTensor E F))
        (T₁ (((ξ₂ ⊗ₜ[ℂ] η₂ : E ⊗[ℂ] F) : ComplTensor E F))) =
      inner ℂ (T₂ (((ξ₁ ⊗ₜ[ℂ] η₁ : E ⊗[ℂ] F) : ComplTensor E F)))
        (((ξ₂ ⊗ₜ[ℂ] η₂ : E ⊗[ℂ] F) : ComplTensor E F))) : star T₁ = T₂ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun ζ₁ ↦ ext_inner_right ℂ fun ζ₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; refine UniformSpace.Completion.induction_on ζ₁
    (isClosed_eq (Continuous.inner continuous_id continuous_const)
      (Continuous.inner T₂.continuous continuous_const)) fun x ↦
    UniformSpace.Completion.induction_on ζ₂ (isClosed_eq (Continuous.inner continuous_const
      T₁.continuous) (Continuous.inner continuous_const continuous_id)) fun y ↦
      TensorProduct.inductionOn (motive := fun z ↦ inner ℂ (z : ComplTensor E F)
        (T₁ (y : ComplTensor E F)) = inner ℂ (T₂ (z : ComplTensor E F)) (y : ComplTensor E F)) x
        (fun ξ₁ η₁ ↦ TensorProduct.inductionOn (motive := fun w ↦ inner ℂ (((ξ₁ ⊗ₜ[ℂ] η₁ :
          E ⊗[ℂ] F) : ComplTensor E F)) (T₁ (w : ComplTensor E F)) = inner ℂ (T₂ (((ξ₁ ⊗ₜ[ℂ] η₁ :
            E ⊗[ℂ] F) : ComplTensor E F))) (w : ComplTensor E F)) y (fun ξ₂ η₂ ↦ h ξ₁ ξ₂ η₁ η₂)
          (fun _ _ hy₁ hy₂ ↦ by
            simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, hy₁, hy₂]))
        (fun _ _ hx₁ hx₂ ↦ by
          simp only [UniformSpace.Completion.coe_add, map_add, inner_add_left, hx₁, hx₂])
private lemma extendTensorOp_listMulStar {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ρ : DihedralAlg →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ψ : DihedralAlg →⋆ₙₐ[ℂ] (F →L[ℂ] F))
    (l : PairList) :
    star (TensorRepOp ρ ψ l) * TensorRepOp ρ ψ l = TensorRepOp ρ ψ (listMulStar l) := by
  let f (p : DihedralAlg × DihedralAlg) := extMapL (ρ p.1) (ψ p.2)
  change star (l.map f).sum * (l.map f).sum = ((listMulStar l).map f).sum
  rw [listMulStar, sum_map_flatMap_eq_fin_sum, sum_map_eq_fin_sum, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hst : star (f l[i]) = f (star l[i].1, star l[i].2) :=
    clm_adjoint_eq_of_tmul (f l[i]) (f (star l[i].1, star l[i].2)) fun _ _ _ _ ↦ by
      simp only [f, extMapL, CStarAlgebra.extendTensorOp_coe, TensorProduct.mapL_tmul,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [hst]; exact CStarAlgebra.extendTensorOp_ext fun _ _ ↦ by
    simp [f, extMapL, mul_apply_eq_comp, CStarAlgebra.extendTensorOp_coe, map_mul]
private lemma norm_tensor_rep_le_of_injective {H₁ H₂' H : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']
    [CompleteSpace H₂'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ₁ : DihedralAlg →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ₂ : DihedralAlg →⋆ₙₐ[ℂ] (H₂' →L[ℂ] H₂'))
    (hρ₂ : Function.Injective ρ₂) (ψ : DihedralAlg →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (l : PairList) :
    ‖TensorRepOp ρ₁ ψ l‖ ≤ ‖TensorRepOp ρ₂ ψ l‖ := by
  by_contra hlt; have hall_not : ¬ ∀ ζ : ComplTensor H₁ H,
      ‖TensorRepOp ρ₁ ψ l ζ‖ ≤ ‖TensorRepOp ρ₂ ψ l‖ * ‖ζ‖ :=
    fun hall ↦ hlt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (TensorRepOp ρ₂ ψ l)) hall)
  push Not at hall_not; obtain ⟨ζ₀, hζ₀⟩ := hall_not
  obtain ⟨_, hx₀, x₀, rfl⟩ := UniformSpace.Completion.denseRange_coe.inter_open_nonempty _
    (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_norm.comp (TensorRepOp ρ₁ ψ l).continuous)) ⟨ζ₀, hζ₀⟩
  let x : ComplTensor H₁ H := x₀; have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
    dsimp only [x] at h0; simp [h0] at hx₀
  obtain ⟨m, ξ, η, hx₀_eq⟩ := exists_fin_sum_tmul x₀
  let V : Submodule ℂ H₁ := Submodule.span ℂ (Set.range ξ)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ξ)
  let d : ℕ := Module.finrank ℂ V; let b : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let η' : Fin d → H := fun j ↦ ∑ k : Fin m, b.repr ⟨ξ k, Submodule.subset_span ⟨k, rfl⟩⟩ j • η k
  have hx_orth : x₀ = ∑ j : Fin d, (b j : H₁) ⊗ₜ[ℂ] η' j := by
    rw [hx₀_eq]; have hξk (k : Fin m) : ξ k = ∑ j : Fin d,
        b.repr ⟨ξ k, Submodule.subset_span ⟨k, rfl⟩⟩ j • (b j : H₁) :=
      (congrArg Subtype.val (b.sum_repr ⟨ξ k, Submodule.subset_span ⟨k, rfl⟩⟩)).symm.trans (by simp)
    conv_lhs => arg 2; ext k; rw [hξk k]
    simp only [TensorProduct.sum_tmul, η', TensorProduct.tmul_sum, TensorProduct.smul_tmul]
    rw [Finset.sum_comm]
  have hb_inner (i j : Fin d) : inner ℂ (b i : H₁) (b j : H₁) = if i = j then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal) i j
  have hx_norm_sq : ‖x‖ ^ 2 = ∑ j : Fin d, ‖η' j‖ ^ 2 := by
    change ‖(x₀ : ComplTensor H₁ H)‖ ^ 2 = _
    rw [← Complex.ofReal_inj, ofReal_norm_sq, UniformSpace.Completion.inner_coe, hx_orth]
    simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, hb_inner, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← ofReal_norm_sq,
      Complex.ofReal_sum]
  have hsingle_fixed (l₀ : PairList) :
      ‖TensorRepOp ρ₁ ψ l₀ x‖ ≤ (d : ℝ) * ‖TensorRepOp ρ₂ ψ l₀‖ * ‖x‖ := by
    let entry (i j : Fin d) : DihedralAlg :=
      ((listMulStar l₀).map fun q ↦ inner ℂ (η' i) (ψ q.2 (η' j)) • q.1).sum
    let X : CStarMatrix (Fin d) (Fin d) DihedralAlg := CStarMatrix.ofMatrix entry
    have hX_sa : IsSelfAdjoint X := by
      change star X = X; ext i j
      rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply]
      change star (entry j i) = entry i j; dsimp only [entry, listMulStar]
      rw [sum_map_flatMap_eq_fin_sum l₀, sum_map_flatMap_eq_fin_sum l₀]
      simp only [star_sum, star_smul, star_mul, star_star, RCLike.star_def, inner_conj_symm,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]; rw [Finset.sum_comm]
    have hquad {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (ρ : DihedralAlg →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (u : Fin d → H₀) :
        ((‖TensorRepOp ρ ψ l₀ (∑ j : Fin d, ((u j ⊗ₜ[ℂ] η' j : H₀ ⊗[ℂ] H) :
          ComplTensor H₀ H))‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin d, ∑ j : Fin d, inner ℂ (u i) (ρ (entry i j) (u j)) := by
      rw [ofReal_norm_sq, show TensorRepOp ρ ψ l₀ (∑ j : Fin d, ((u j ⊗ₜ[ℂ] η' j : H₀ ⊗[ℂ] H) :
          ComplTensor H₀ H)) = ∑ j : Fin d, ∑ k : Fin l₀.length,
            ((ρ l₀[k].1 (u j) ⊗ₜ[ℂ] ψ l₀[k].2 (η' j) : H₀ ⊗[ℂ] H) : ComplTensor H₀ H) by
          simp only [TensorRepOp, extMapL, sum_map_eq_fin_sum, map_sum, sum_apply,
            CStarAlgebra.extendTensorOp_coe, TensorProduct.mapL_tmul]]
      have hsum_entry (i j : Fin d) :
          ((listMulStar l₀).map fun q ↦ inner ℂ (η' i) (ψ q.2 (η' j)) • q.1).sum =
            ∑ k₁ : Fin l₀.length, ∑ k₂ : Fin l₀.length,
              inner ℂ (η' i) (ψ (star l₀[k₁].2 * l₀[k₂].2) (η' j)) • (star l₀[k₁].1 * l₀[k₂].1) :=
        sum_map_flatMap_eq_fin_sum l₀ (fun p q ↦ (star p.1 * q.1, star p.2 * q.2))
          (fun q ↦ inner ℂ (η' i) (ψ q.2 (η' j)) • q.1)
      have hρ_sum (i j : Fin d) : ρ (∑ k₁ : Fin l₀.length, ∑ k₂ : Fin l₀.length,
              inner ℂ (η' i) (ψ (star l₀[k₁].2 * l₀[k₂].2) (η' j)) • (star l₀[k₁].1 * l₀[k₂].1)) =
            ∑ k₁ : Fin l₀.length, ∑ k₂ : Fin l₀.length,
              inner ℂ (η' i) (ψ (star l₀[k₁].2 * l₀[k₂].2) (η' j)) •
                (ρ (star l₀[k₁].1) * ρ l₀[k₂].1) := by simp only [map_sum, map_smul, map_mul]
      dsimp only [entry]; simp_rw [hsum_entry, hρ_sum]
      simp only [sum_inner, inner_sum, UniformSpace.Completion.inner_coe,
        TensorProduct.inner_tmul, sum_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [smul_apply, mul_apply_eq_comp, inner_smul_right, map_star, map_mul,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      ring
    have hT1_inner : ((‖TensorRepOp ρ₁ ψ l₀ x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d, inner ℂ (b i : H₁) (ρ₁ (X i j) (b j : H₁)) := by
      rw [show x = ∑ j : Fin d, (((b j : H₁) ⊗ₜ[ℂ] η' j : H₁ ⊗[ℂ] H) : ComplTensor H₁ H) by
        change (x₀ : ComplTensor H₁ H) = _; rw [hx_orth, coe_sum_completion]]
      exact hquad ρ₁ (fun j ↦ (b j : H₁))
    let mapρ₂ : CStarMatrix (Fin d) (Fin d) DihedralAlg →⋆ₙₐ[ℂ]
        CStarMatrix (Fin d) (Fin d) (H₂' →L[ℂ] H₂') :=
      { toFun := fun M ↦ M.map ρ₂, map_zero' := by ext i j; simp
        map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun _ _ ↦ by ext i j; simp
        map_mul' := fun _ _ ↦ by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
        map_star' := fun _ ↦ by ext i j; simp [CStarMatrix.star_eq_conjTranspose, map_star] }
    let Op2 := blockOpHom d H₂' (mapρ₂ X)
    have hT1_le_Op2 : ‖TensorRepOp ρ₁ ψ l₀ x‖ ^ 2 ≤ (d : ℝ) ^ 2 * ‖Op2‖ := by
      rw [← Real.norm_of_nonneg (sq_nonneg ‖TensorRepOp ρ₁ ψ l₀ x‖), ← Complex.norm_real, hT1_inner]
      refine (norm_sum_le _ _).trans ?_; have hiso2 := NonUnitalStarAlgHom.isometry ρ₂ hρ₂
      have hb_norm (k : Fin d) : ‖(b k : H₁)‖ = 1 := b.orthonormal.1 k
      have hrow (i : Fin d) :
          ‖∑ j : Fin d, inner ℂ (b i : H₁) (ρ₁ (X i j) (b j : H₁))‖ ≤ (d : ℝ) * ‖Op2‖ := by
        have hentry (j : Fin d) : ‖inner ℂ (b i : H₁) (ρ₁ (X i j) (b j : H₁))‖ ≤ ‖Op2‖ := by
          refine (norm_inner_le_norm _ _).trans ?_; rw [hb_norm i, one_mul]
          refine ((ρ₁ (X i j)).le_opNorm _).trans ?_; rw [hb_norm j, mul_one]
          exact ((NonUnitalStarAlgHom.norm_apply_le ρ₁ (X i j)).trans
            (le_of_eq (hiso2.norm_map_of_map_zero (map_zero _) (X i j)).symm)).trans
            ((CStarMatrix.norm_entry_le_norm (M := mapρ₂ X) (i := i) (j := j)).trans
              (le_of_eq (norm_blockOpHom d H₂' (mapρ₂ X)).symm))
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hentry j).trans (le_of_eq ?_))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans (le_of_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hOp2_le : ‖Op2‖ ≤ ‖TensorRepOp ρ₂ ψ l₀‖ ^ 2 * ‖x‖ ^ 2 := by
      refine norm_op_le_of_selfAdjoint_inner Op2 (by
        change star (blockOpHom d H₂' (mapρ₂ X)) = blockOpHom d H₂' (mapρ₂ X)
        rw [← map_star, ← map_star, hX_sa.star_eq])
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun v ↦ ?_
      let w : ComplTensor H₂' H :=
        ∑ j : Fin d, ((v.ofLp j ⊗ₜ[ℂ] η' j : H₂' ⊗[ℂ] H) : ComplTensor H₂' H)
      have hinner_w : inner ℂ v (Op2 v) = ((‖TensorRepOp ρ₂ ψ l₀ w‖ ^ 2 : ℝ) : ℂ) := by
        rw [hquad ρ₂ (fun j ↦ v.ofLp j)]
        simp only [Op2, blockOpHom, mapρ₂, NonUnitalStarAlgHom.coe_mk, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, inner_sum]; rfl
      have hw_norm : ‖w‖ ≤ ‖v‖ * ‖x‖ := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun j : Fin d ↦ ‖v.ofLp j‖) (fun j : Fin d ↦ ‖η' j‖)
        rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg v),
          ← hx_norm_sq, Real.sqrt_sq (norm_nonneg x)] at hcs
        exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul])).trans hcs
      rw [hinner_w, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((TensorRepOp ρ₂ ψ l₀).le_opNorm w) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      nlinarith [sq_nonneg ‖TensorRepOp ρ₂ ψ l₀‖, sq_nonneg ‖v‖, sq_nonneg ‖x‖]
    refine sq_le_of_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (norm_nonneg (TensorRepOp ρ₂ ψ l₀))) (norm_nonneg x)) ?_
    rw [show ((d : ℝ) * ‖TensorRepOp ρ₂ ψ l₀‖ * ‖x‖) ^ 2 =
      (d : ℝ) ^ 2 * (‖TensorRepOp ρ₂ ψ l₀‖ ^ 2 * ‖x‖ ^ 2) by ring]
    exact hT1_le_Op2.trans (mul_le_mul_of_nonneg_left hOp2_le (sq_nonneg _))
  have h2_pos : 0 < ‖TensorRepOp ρ₂ ψ l‖ := by
    by_contra h2_le; have h2_zero : ‖TensorRepOp ρ₂ ψ l‖ = 0 :=
      le_antisymm (not_lt.mp h2_le) (norm_nonneg _)
    have h1_le := hsingle_fixed l; rw [h2_zero, mul_zero, zero_mul] at h1_le
    change ‖TensorRepOp ρ₂ ψ l‖ * ‖x‖ < ‖TensorRepOp ρ₁ ψ l x‖ at hx₀
    rw [h2_zero, zero_mul] at hx₀; linarith
  let lIter : ℕ → PairList := Nat.rec l (fun _ acc ↦ listMulStar acc)
  have hiter_norm (n : ℕ) : ‖TensorRepOp ρ₁ ψ (lIter n)‖ = ‖TensorRepOp ρ₁ ψ l‖ ^ (2 ^ n) ∧
        ‖TensorRepOp ρ₂ ψ (lIter n)‖ = ‖TensorRepOp ρ₂ ψ l‖ ^ (2 ^ n) := by
    induction n with | zero => simp [lIter] | succ n ih =>
      have hstep {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
          (ρ : DihedralAlg →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
          (h_ih : ‖TensorRepOp ρ ψ (lIter n)‖ = ‖TensorRepOp ρ ψ l‖ ^ (2 ^ n)) :
          ‖TensorRepOp ρ ψ (lIter (n + 1))‖ = ‖TensorRepOp ρ ψ l‖ ^ (2 ^ (n + 1)) := by
        change ‖TensorRepOp ρ ψ (listMulStar (lIter n))‖ = _
        rw [← extendTensorOp_listMulStar, CStarRing.norm_star_mul_self, h_ih, ← sq, ← pow_mul]
        rw [mul_comm (2 ^ n) 2, ← pow_succ']
      exact ⟨hstep ρ₁ ih.1, hstep ρ₂ ih.2⟩
  have hvec_pow (n : ℕ) :
      ‖TensorRepOp ρ₁ ψ l x‖ ^ (2 ^ n) ≤ ‖TensorRepOp ρ₁ ψ (lIter n) x‖ * ‖x‖ ^ (2 ^ n - 1) := by
    induction n with | zero => simp [lIter] | succ n ih =>
      have hcs (T : ComplTensor H₁ H →L[ℂ] ComplTensor H₁ H) :
          ‖T x‖ ^ 2 ≤ ‖(star T * T) x‖ * ‖x‖ := by
        have hre := congrArg Complex.re (show ((‖T x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x ((star T * T) x) by
          rw [ofReal_norm_sq, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
            ContinuousLinearMap.adjoint_inner_right])
        simp only [Complex.ofReal_re] at hre
        exact (hre ▸ Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [mul_comm]))
      have hexp_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2).trans ?_
      rw [mul_pow]; refine (mul_le_mul_of_nonneg_right (hcs _) (sq_nonneg _)).trans (le_of_eq ?_)
      simp only [lIter, ← extendTensorOp_listMulStar]
      have hexp_eq : ‖x‖ * (‖x‖ ^ (2 ^ n - 1)) ^ 2 = ‖x‖ ^ (2 ^ n * 2 - 1) := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      rw [mul_assoc, hexp_eq]
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div (mul_pos h2_pos hx_pos)).mpr hx₀)).eventually_gt_atTop (d : ℝ))
  have hbound_k : (‖TensorRepOp ρ₁ ψ l x‖ / (‖TensorRepOp ρ₂ ψ l‖ * ‖x‖)) ^ (2 ^ k) ≤ (d : ℝ) := by
    have hk_le := (hvec_pow k).trans
      (mul_le_mul_of_nonneg_right (hsingle_fixed (lIter k)) (pow_nonneg (norm_nonneg x) _))
    rw [(hiter_norm k).2] at hk_le
    have hmul_x : ‖x‖ * ‖x‖ ^ (2 ^ k - 1) = ‖x‖ ^ (2 ^ k) := by
      conv_rhs => rw [← Nat.add_sub_of_le (Nat.one_le_two_pow (n := k)), pow_add, pow_one]
    rw [div_pow]; refine (div_le_iff₀ (pow_pos (mul_pos h2_pos hx_pos) _)).mpr ?_
    calc ‖TensorRepOp ρ₁ ψ l x‖ ^ (2 ^ k)
        ≤ (d : ℝ) * ‖TensorRepOp ρ₂ ψ l‖ ^ (2 ^ k) * (‖x‖ * ‖x‖ ^ (2 ^ k - 1)) := by linarith
      _ = (d : ℝ) * (‖TensorRepOp ρ₂ ψ l‖ * ‖x‖) ^ (2 ^ k) := by rw [hmul_x, mul_pow, mul_assoc]
  dsimp only [Function.comp_def, x] at hk; linarith [hk (2 ^ k) (Nat.le_of_lt Nat.lt_two_pow_self)]
private lemma norm_tensor_rep_right_le_of_injective {H₁ H₂' H : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']
    [CompleteSpace H₂'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : DihedralAlg →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ₁ : DihedralAlg →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (ρ₂ : DihedralAlg →⋆ₙₐ[ℂ] (H₂' →L[ℂ] H₂')) (hρ₂ : Function.Injective ρ₂) (l : PairList) :
    ‖TensorRepOp ψ ρ₁ l‖ ≤ ‖TensorRepOp ψ ρ₂ l‖ := by
  rw [norm_extendTensorOp_swap_pair ψ ρ₁ l, norm_extendTensorOp_swap_pair ψ ρ₂ l]
  simpa [TensorRepOp, Function.comp_def] using
    norm_tensor_rep_le_of_injective ρ₁ ρ₂ hρ₂ ψ (l.map fun p ↦ (p.2, p.1))
private lemma norm_twoPlayerTmul_list_eq_gns (l : PairList) :
    ‖(l.map fun p ↦ twoPlayerTmul p.1 p.2).sum‖ = ‖TensorRepOp GNSRep GNSRep l‖ :=
  congrArg norm (show ((l.map fun p ↦ twoPlayerTmul p.1 p.2).sum).1 = TensorRepOp GNSRep GNSRep l by
    induction l with | nil => rfl | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, TensorRepOp]
      exact congrArg (extMapL (GNSRep hd.1) (GNSRep hd.2) + ·) ih)
private lemma spatial_norm_bound_mat2 (κ₁ κ₂ : DihedralAlg →⋆ₐ[ℂ] Mat2) (l : PairList) :
    ‖(l.map fun p ↦ κ₁ p.1 ⊗ₖ κ₂ p.2).sum‖ ≤ ‖(l.map fun p ↦ twoPlayerTmul p.1 p.2).sum‖ := by
  let ρ₁ := mat2Op.toNonUnitalStarAlgHom.comp κ₁.toNonUnitalStarAlgHom
  let ρ₂ := mat2Op.toNonUnitalStarAlgHom.comp κ₂.toNonUnitalStarAlgHom
  have h1 : ‖(l.map fun p ↦ κ₁ p.1 ⊗ₖ κ₂ p.2).sum‖ = ‖TensorRepOp ρ₁ ρ₂ l‖ := by
    rw [show (l.map fun p ↦ κ₁ p.1 ⊗ₖ κ₂ p.2).sum = ((l.map fun p ↦ (κ₁ p.1, κ₂ p.2)).map
      fun q ↦ q.1 ⊗ₖ q.2).sum by simp [Function.comp_def], norm_kronecker_list_eq_blockOp]
    simp only [List.map_map, Function.comp_def]
    change ‖blockOpHom 2 H2 (CStarMatrix.ofMatrix fun i j : Fin 2 ↦
      (l.map fun p ↦ (κ₁ p.1 i j) • ρ₂ p.2).sum)‖ = _
    rw [blockOp_eq_tensor_rep κ₁ ρ₂ l, norm_extendTensorOp_swap_pair ρ₁ ρ₂ l]; rfl
  rw [h1, norm_twoPlayerTmul_list_eq_gns l]
  exact (norm_tensor_rep_right_le_of_injective ρ₁ ρ₂ GNSRep
    (CStarAlgebra.injective_spectralGNSRep DihedralAlg) l).trans (norm_tensor_rep_le_of_injective
      ρ₁ GNSRep (CStarAlgebra.injective_spectralGNSRep DihedralAlg) GNSRep l)
private def algTensorToTwoPlayer : DihedralAlg ⊗[ℂ] DihedralAlg →ₗ[ℂ] TwoPlayerCStarAlgebra :=
  TensorProduct.lift (CStarAlgebra.SpatialTensorProduct.tmul DihedralAlg DihedralAlg)
private def algTensorToFiber : DihedralAlg ⊗[ℂ] DihedralAlg →ₗ[ℂ] TwoPlayerFiberSpace :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ fiberElem a b
          map_add' := fun _ _ ↦ by
            ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [ContinuousMap.add_apply, fiberElem_apply,
              Matrix.kroneckerMap_apply, map_add, Matrix.add_apply, mul_add]
          map_smul' := fun _ _ ↦ by
            ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [ContinuousMap.smul_apply, fiberElem_apply,
              Matrix.kroneckerMap_apply, map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
              RingHom.id_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.add_apply, fiberElem_apply, Matrix.kroneckerMap_apply, map_add,
          Matrix.add_apply, add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.smul_apply, fiberElem_apply, Matrix.kroneckerMap_apply, map_smul,
          Matrix.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply] }
private lemma norm_algTensorToFiber_le_algTensorToTwoPlayer
    (z : DihedralAlg ⊗[ℂ] DihedralAlg) : ‖algTensorToFiber z‖ ≤ ‖algTensorToTwoPlayer z‖ := by
  obtain ⟨l, rfl⟩ : ∃ l : PairList, z = (l.map fun p ↦ p.1 ⊗ₜ[ℂ] p.2).sum :=
    TensorProduct.inductionOn (motive := fun w ↦ ∃ l : PairList,
      w = (l.map fun p ↦ p.1 ⊗ₜ[ℂ] p.2).sum) z (fun a b ↦ ⟨[(a, b)], by simp⟩)
      (fun _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [hl₁, hl₂]⟩)
  rw [linearMap_map_tmul_list algTensorToFiber l, linearMap_map_tmul_list algTensorToTwoPlayer l,
    ContinuousMap.norm_le _ (norm_nonneg _)]
  intro p; rw [show (l.map fun q ↦ algTensorToFiber (q.1 ⊗ₜ[ℂ] q.2)).sum p =
      (l.map fun q ↦ canonicalRepresentation q.1 p.1 ⊗ₖ canonicalRepresentation q.2 p.2).sum by
    induction l with | nil => simp | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, ContinuousMap.add_apply, ih]; rfl]
  exact spatial_norm_bound_mat2 ((evalPointStarAlgHom p.1).comp canonicalRepresentation)
    ((evalPointStarAlgHom p.2).comp canonicalRepresentation) l
private lemma algTensorToFiber_eq_of_twoPlayer_eq (z₁ z₂ : DihedralAlg ⊗[ℂ] DihedralAlg)
    (h : algTensorToTwoPlayer z₁ = algTensorToTwoPlayer z₂) :
    algTensorToFiber z₁ = algTensorToFiber z₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by
  simpa [map_sub, h] using norm_algTensorToFiber_le_algTensorToTwoPlayer (z₁ - z₂)))
private def algRangeToFiber : LinearMap.range algTensorToTwoPlayer →ₗ[ℂ] TwoPlayerFiberSpace where
  toFun y := algTensorToFiber y.2.choose
  map_add' y₁ y₂ := (algTensorToFiber_eq_of_twoPlayer_eq (y₁ + y₂).2.choose
    (y₁.2.choose + y₂.2.choose)
    ((y₁ + y₂).2.choose_spec.trans ((Submodule.coe_add y₁ y₂).trans
      ((congr_arg₂ (· + ·) y₁.2.choose_spec.symm y₂.2.choose_spec.symm).trans
        (map_add algTensorToTwoPlayer _ _).symm)))).trans (map_add algTensorToFiber _ _)
  map_smul' c y := (algTensorToFiber_eq_of_twoPlayer_eq (c • y).2.choose (c • y.2.choose)
    ((c • y).2.choose_spec.trans ((Submodule.coe_smul c y).trans
      ((congr_arg (c • ·) y.2.choose_spec.symm).trans
        (map_smul algTensorToTwoPlayer c _).symm)))).trans (map_smul algTensorToFiber c _)
private lemma denseRange_algTensorToTwoPlayer :
    DenseRange (Submodule.subtype (LinearMap.range algTensorToTwoPlayer)) :=
  (twoPlayer_dense_span.mono fun _ hx ↦ Submodule.span_induction
    (p := fun y _ ↦ y ∈ LinearMap.range algTensorToTwoPlayer)
    (by rintro _ ⟨a, b, rfl⟩; exact ⟨a ⊗ₜ[ℂ] b, rfl⟩) (zero_mem _)
    (fun _ _ _ _ hu hv ↦ add_mem hu hv) (fun c _ _ hu ↦ Submodule.smul_mem _ c hu)
    hx).denseRange_val
private def twoPlayerEmbeddingCLM : TwoPlayerCStarAlgebra →L[ℂ] TwoPlayerFiberSpace :=
  algRangeToFiber.extendOfNorm (Submodule.subtype (LinearMap.range algTensorToTwoPlayer))
private lemma twoPlayerEmbeddingCLM_tmul (a b : DihedralAlg) :
    twoPlayerEmbeddingCLM (twoPlayerTmul a b) = fiberElem a b := by
  let y : LinearMap.range algTensorToTwoPlayer := ⟨twoPlayerTmul a b, ⟨a ⊗ₜ[ℂ] b, rfl⟩⟩
  change twoPlayerEmbeddingCLM (Submodule.subtype (LinearMap.range algTensorToTwoPlayer) y) =
    fiberElem a b
  dsimp only [twoPlayerEmbeddingCLM]
  rw [LinearMap.extendOfNorm_eq denseRange_algTensorToTwoPlayer ⟨1, fun u ↦ by
    rw [one_mul, Submodule.coe_subtype, ← u.2.choose_spec]
    exact norm_algTensorToFiber_le_algTensorToTwoPlayer u.2.choose⟩ y]
  exact algTensorToFiber_eq_of_twoPlayer_eq y.2.choose (a ⊗ₜ[ℂ] b) y.2.choose_spec
private lemma twoPlayer_lin_induction (P : TwoPlayerCStarAlgebra → Prop)
    (hclosed : IsClosed {x | P x}) (htmul : ∀ a b, P (twoPlayerTmul a b)) (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (x : TwoPlayerCStarAlgebra) : P x :=
  dense_induction twoPlayer_dense_span hclosed (fun _ hz ↦ Submodule.span_induction
    (p := fun u _ ↦ P u) (by rintro _ ⟨a, b, rfl⟩; exact htmul a b) hzero
    (fun _ _ _ _ hu hv ↦ hadd _ _ hu hv) (fun c _ _ hu ↦ hsmul c _ hu) hz) x
/-- Canonical $C^*$-homomorphism embedding the two-player algebra
$C^*(u^2 = 1 = v^2) \otimes_{\min} C^*(u^2 = 1 = v^2)$ into
$C([-1, 1] \times [-1, 1], M_2(\mathbb{C}) \otimes M_2(\mathbb{C}))$ (`Binary-games.tex:35–46`). -/
def twoPlayerEmbedding : TwoPlayerCStarAlgebra →⋆ₙₐ[ℂ] TwoPlayerFiberSpace where
  toFun := twoPlayerEmbeddingCLM; map_zero' := map_zero twoPlayerEmbeddingCLM
  map_add' := map_add twoPlayerEmbeddingCLM; map_smul' := map_smul twoPlayerEmbeddingCLM
  map_mul' x y := twoPlayer_lin_induction
    (fun u ↦ twoPlayerEmbeddingCLM (u * y) = twoPlayerEmbeddingCLM u * twoPlayerEmbeddingCLM y)
    (isClosed_eq (twoPlayerEmbeddingCLM.continuous.comp (continuous_id.mul continuous_const))
      (twoPlayerEmbeddingCLM.continuous.mul continuous_const))
    (fun a b ↦ twoPlayer_lin_induction
      (fun w ↦ twoPlayerEmbeddingCLM (twoPlayerTmul a b * w) =
        twoPlayerEmbeddingCLM (twoPlayerTmul a b) * twoPlayerEmbeddingCLM w)
      (isClosed_eq (twoPlayerEmbeddingCLM.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul twoPlayerEmbeddingCLM.continuous))
      (fun c d ↦ by
        simp only [twoPlayerTmul_mul_tmul, twoPlayerEmbeddingCLM_tmul]
        ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [ContinuousMap.mul_apply, fiberElem_apply, map_mul,
          Matrix.mul_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
        ring) (by simp) (fun _ _ hu hv ↦ by simp [mul_add, hu, hv])
      (fun _ _ hu ↦ by rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hu]) y)
    (by simp) (fun _ _ hu hv ↦ by simp [add_mul, hu, hv])
    (fun _ _ hu ↦ by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hu]) x
  map_star' x := twoPlayer_lin_induction
    (fun u ↦ twoPlayerEmbeddingCLM (star u) = star (twoPlayerEmbeddingCLM u))
    (isClosed_eq (twoPlayerEmbeddingCLM.continuous.comp continuous_star)
      (continuous_star.comp twoPlayerEmbeddingCLM.continuous))
    (fun a b ↦ by
      simp only [star_twoPlayerTmul, twoPlayerEmbeddingCLM_tmul]
      ext p ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [ContinuousMap.star_apply, fiberElem_apply,
        map_star, Matrix.star_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm])
    (by simp) (fun _ _ hu hv ↦ by simp [star_add, hu, hv])
    (fun _ _ hu ↦ by rw [star_smul, map_smul, map_smul, star_smul, hu]) x
@[simp] lemma twoPlayerEmbedding_tmul (a b : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0))
    (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) : twoPlayerEmbedding (twoPlayerTmul a b) p =
      canonicalRepresentation a p.1 ⊗ₖ canonicalRepresentation b p.2 :=
  fiberElem_apply a b p ▸
    congrArg (fun f : TwoPlayerFiberSpace ↦ f p) (twoPlayerEmbeddingCLM_tmul a b)
@[simp] lemma twoPlayerEmbedding_one (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding 1 p = 1 := by
  rw [← twoPlayerTmul_one_one, twoPlayerEmbedding_tmul, map_one canonicalRepresentation]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [ContinuousMap.one_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, h1, h2]
private lemma canonicalRepresentation_sr_zero :
    canonicalRepresentation (GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 0)) =
      canonicalGenU := groupCStarAlgebraLiftInvolutions_sr_zero _ _ _ _
private lemma canonicalRepresentation_sr_one :
    canonicalRepresentation (GroupCStarAlgebra.ofGroup (DihedralGroup 0) (DihedralGroup.sr 1)) =
      canonicalGenV := groupCStarAlgebraLiftInvolutions_sr_one _ _ _ _
@[simp] lemma twoPlayerEmbedding_gameGenUA (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenUA p = canonicalGenU p.1 ⊗ₖ 1 := by
  rw [gameGenUA, twoPlayerEmbedding_tmul, canonicalRepresentation_sr_zero,
    map_one canonicalRepresentation, ContinuousMap.one_apply]
@[simp] lemma twoPlayerEmbedding_gameGenVA (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenVA p = canonicalGenV p.1 ⊗ₖ 1 := by
  rw [gameGenVA, twoPlayerEmbedding_tmul, canonicalRepresentation_sr_one,
    map_one canonicalRepresentation, ContinuousMap.one_apply]
@[simp] lemma twoPlayerEmbedding_gameGenUB (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenUB p = 1 ⊗ₖ canonicalGenU p.2 := by
  rw [gameGenUB, twoPlayerEmbedding_tmul, map_one canonicalRepresentation,
    ContinuousMap.one_apply, canonicalRepresentation_sr_zero]
@[simp] lemma twoPlayerEmbedding_gameGenVB (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenVB p = 1 ⊗ₖ canonicalGenV p.2 := by
  rw [gameGenVB, twoPlayerEmbedding_tmul, map_one canonicalRepresentation,
    ContinuousMap.one_apply, canonicalRepresentation_sr_one]
private instance instNonemptyParamSpace : Nonempty ParamSpace := ⟨⟨0, by norm_num⟩⟩
private def denseParamSeq : ℕ → ParamSpace := (TopologicalSpace.exists_dense_seq ParamSpace).choose
private lemma denseRange_denseParamSeq : DenseRange denseParamSeq :=
  (TopologicalSpace.exists_dense_seq ParamSpace).choose_spec
private abbrev CanRepHilbert := lp (fun _ : ℕ ↦ H2) 2
private abbrev CanRepTensor := ComplTensor CanRepHilbert CanRepHilbert
private lemma canRep_seq_norm_le (a : DihedralAlg) (ξ : CanRepHilbert) (n : ℕ) :
    ‖mat2Op (canonicalRepresentation a (denseParamSeq n)) (ξ n)‖ ≤ ‖a‖ * ‖ξ n‖ :=
  ((mat2Op (canonicalRepresentation a (denseParamSeq n))).le_opNorm (ξ n)).trans
    (mul_le_mul_of_nonneg_right ((ContinuousMap.norm_coe_le_norm (canonicalRepresentation a)
      (denseParamSeq n)).trans (NonUnitalStarAlgHom.norm_apply_le
        canonicalRepresentation.toNonUnitalStarAlgHom a)) (norm_nonneg _))
private def canRepCLM (a : DihedralAlg) : CanRepHilbert →L[ℂ] CanRepHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        ⟨fun n : ℕ ↦ mat2Op (canonicalRepresentation a (denseParamSeq n)) (ξ n),
          memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun n ↦ by simpa [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
              using pow_le_pow_left₀ (norm_nonneg _) (canRep_seq_norm_le a ξ n) 2)
            (((lp.memℓp ξ).summable (by norm_num)).mul_left (‖a‖ ^ 2)))⟩
      map_add' := fun _ _ ↦ by ext ξ; simp [map_add]; rfl
      map_smul' := fun _ _ ↦ by ext ξ n; simp [lp.coeFn_smul, map_smul] } ‖a‖ fun ξ ↦ by
    refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg (norm_nonneg a) (norm_nonneg ξ)) ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h1 (n : ℕ) : ‖mat2Op (canonicalRepresentation a (denseParamSeq n)) (ξ n)‖ ^ 2 ≤
        (‖a‖ * ‖ξ n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (canRep_seq_norm_le a ξ n) 2
    have h2 : Summable (fun n : ℕ ↦ (‖a‖ * ‖ξ n‖) ^ 2) := by
      simpa [mul_pow] using ((lp.memℓp ξ).summable (by norm_num)).mul_left (‖a‖ ^ 2)
    refine (Summable.tsum_le_tsum h1
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h1 h2) h2).trans ?_
    have hnorm_lp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_lp
    simp only [mul_pow, tsum_mul_left, ← hnorm_lp]; rfl
@[simp] private lemma canRepCLM_apply (a : DihedralAlg) (ξ : CanRepHilbert) (n : ℕ) :
    canRepCLM a ξ n = mat2Op (canonicalRepresentation a (denseParamSeq n)) (ξ n) := rfl
private def canRepOp : DihedralAlg →⋆ₐ[ℂ] (CanRepHilbert →L[ℂ] CanRepHilbert) where
  toFun := canRepCLM
  map_one' := by ext ξ n; simp [ContinuousMap.one_apply]
  map_mul' _ _ := by ext ξ n; simp [ContinuousMap.mul_apply]
  map_zero' := by ext ξ n; simp
  map_add' _ _ := by ext ξ n; simp [ContinuousMap.add_apply]
  commutes' _ := by ext ξ n; simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_; simp only [canRepCLM_apply, map_star, ContinuousMap.star_apply,
      ContinuousLinearMap.star_eq_adjoint]; rw [ContinuousLinearMap.adjoint_inner_left]
private noncomputable abbrev canRepHom := canRepOp.toNonUnitalStarAlgHom
private lemma canRepOp_injective : Function.Injective canRepHom := by
  intro a b hab; apply canonicalRepresentation_injective; refine ContinuousMap.ext fun s ↦ ?_
  have hagree (n : ℕ) : canonicalRepresentation a (denseParamSeq n) =
      canonicalRepresentation b (denseParamSeq n) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective (ContinuousLinearMap.ext fun y ↦ by
      have h := congrArg (fun T : CanRepHilbert →L[ℂ] CanRepHilbert ↦ (T (lp.single 2 n y)) n) hab
      change canRepCLM a (lp.single 2 n y) n = canRepCLM b (lp.single 2 n y) n at h
      simp only [canRepCLM_apply, lp.coeFn_single, Pi.single_eq_same] at h; exact h)
  have hcomp : (canonicalRepresentation a : ParamSpace → Mat2) ∘ denseParamSeq =
      (canonicalRepresentation b : ParamSpace → Mat2) ∘ denseParamSeq := funext hagree
  exact congrFun (denseRange_denseParamSeq.equalizer (canonicalRepresentation a).continuous
    (canonicalRepresentation b).continuous hcomp) s
private lemma summable_norm_inner_lp (f g : CanRepHilbert) :
    Summable fun n : ℕ ↦ ‖inner ℂ (f n) (g n)‖ :=
  (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) f g).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_inner_le_norm _ _)
private lemma norm_sq_sum_tmul_lp {ι : Type*} [Fintype ι] (ξ η : ι → CanRepHilbert) :
    Summable (fun p : ℕ × ℕ ↦ ‖∑ k : ι, (ξ k p.1) ⊗ₜ[ℂ] (η k p.2)‖ ^ 2) ∧
      ‖((∑ k : ι, ξ k ⊗ₜ[ℂ] η k : CanRepHilbert ⊗[ℂ] CanRepHilbert) : CanRepTensor)‖ ^ 2 =
        ∑' p : ℕ × ℕ, ‖∑ k : ι, (ξ k p.1) ⊗ₜ[ℂ] (η k p.2)‖ ^ 2 := by
  have hterm (p : ℕ × ℕ) : ((‖∑ k : ι, (ξ k p.1) ⊗ₜ[ℂ] (η k p.2)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ : ι, ∑ k₂ : ι, inner ℂ (ξ k₁ p.1) (ξ k₂ p.1) * inner ℂ (η k₁ p.2) (η k₂ p.2) := by
    rw [ofReal_norm_sq]; simp only [sum_inner, inner_sum, TensorProduct.inner_tmul]
    exact Finset.sum_comm
  have hsum_k (k₁ k₂ : ι) : Summable (fun p : ℕ × ℕ ↦
      inner ℂ (ξ k₁ p.1) (ξ k₂ p.1) * inner ℂ (η k₁ p.2) (η k₂ p.2)) :=
    summable_mul_of_summable_norm
      (summable_norm_inner_lp (ξ k₁) (ξ k₂)) (summable_norm_inner_lp (η k₁) (η k₂))
  refine ⟨(Complex.reCLM.summable
      (summable_sum fun k₁ _ ↦ summable_sum fun k₂ _ ↦ hsum_k k₁ k₂)).congr fun p ↦ by
      have hre := congrArg Complex.re (hterm p); simp only [Complex.ofReal_re] at hre
      exact hre.symm, ?_⟩
  rw [← Complex.ofReal_inj, ofReal_norm_sq, UniformSpace.Completion.inner_coe]
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, Complex.ofReal_tsum]
  rw [Finset.sum_comm]; have hprod (k₁ k₂ : ι) : inner ℂ (ξ k₁) (ξ k₂) * inner ℂ (η k₁) (η k₂) =
      ∑' p : ℕ × ℕ, inner ℂ (ξ k₁ p.1) (ξ k₂ p.1) * inner ℂ (η k₁ p.2) (η k₂ p.2) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; exact tsum_mul_tsum_of_summable_norm
      (summable_norm_inner_lp (ξ k₁) (ξ k₂)) (summable_norm_inner_lp (η k₁) (η k₂))
  simp_rw [hprod, ← Summable.tsum_finsetSum fun k₂ _ ↦ hsum_k _ k₂,
    ← Summable.tsum_finsetSum fun k₁ _ ↦ summable_sum fun k₂ _ ↦ hsum_k k₁ k₂]
  exact tsum_congr fun p ↦ (hterm p).symm
private noncomputable def pointRep (s : ParamSpace) : DihedralAlg →⋆ₙₐ[ℂ] (H2 →L[ℂ] H2) :=
  mat2Op.toNonUnitalStarAlgHom.comp
    ((evalPointStarAlgHom s).comp canonicalRepresentation).toNonUnitalStarAlgHom
private lemma norm_point_fiber_op_le (s t : ParamSpace) (l : PairList) :
    ‖TensorRepOp (pointRep s) (pointRep t) l‖ ≤
      ‖(l.map fun q ↦ twoPlayerEmbedding (twoPlayerTmul q.1 q.2)).sum‖ := by
  let κs := (evalPointStarAlgHom s).comp canonicalRepresentation
  have hpt_eq :
      (l.map fun q ↦ κs q.1 ⊗ₖ canonicalRepresentation q.2 t).sum =
      (l.map fun q ↦ twoPlayerEmbedding (twoPlayerTmul q.1 q.2)).sum (s, t) := by
    induction l with | nil => simp | cons hd tl ih => rw [List.map_cons, List.sum_cons, ih,
      List.map_cons, List.sum_cons, ContinuousMap.add_apply, twoPlayerEmbedding_tmul]; rfl
  have hnorm_swap : ‖TensorRepOp (pointRep s) (pointRep t) l‖ =
      ‖(l.map fun p ↦ extMapL (pointRep t p.2) (mat2Op (κs p.1))).sum‖ :=
    norm_extendTensorOp_swap_pair (pointRep s) (pointRep t) l
  have hpt_t : ∀ b : DihedralAlg, pointRep t b = mat2Op (canonicalRepresentation b t) :=
    fun _ ↦ rfl
  have hkron := norm_kronecker_list_eq_blockOp
    (l.map fun p ↦ (κs p.1, canonicalRepresentation p.2 t))
  simp only [List.map_map, Function.comp_def] at hkron
  rw [hnorm_swap, ← blockOp_eq_tensor_rep κs (pointRep t) l]
  simp_rw [hpt_t]
  rw [← hkron, hpt_eq]
  exact ContinuousMap.norm_coe_le_norm _ (s, t)
private lemma tensorRepOp_fin_sum_tmul {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ρ : DihedralAlg →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ψ : DihedralAlg →⋆ₙₐ[ℂ] (F →L[ℂ] F))
    (l : PairList) {r : ℕ} (ξ : Fin r → E) (η : Fin r → F) :
    TensorRepOp ρ ψ l ((∑ k : Fin r, ξ k ⊗ₜ[ℂ] η k : E ⊗[ℂ] F) : ComplTensor E F) =
      ((∑ kl : Fin r × Fin l.length, ρ l[kl.2].1 (ξ kl.1) ⊗ₜ[ℂ] ψ l[kl.2].2 (η kl.1) :
        E ⊗[ℂ] F) : ComplTensor E F) := by
  simp only [TensorRepOp, extMapL, sum_map_eq_fin_sum, sum_apply, Fintype.sum_prod_type]
  have hterm (j : Fin l.length) :
      CStarAlgebra.extendTensorOp (TensorProduct.mapL (ρ l[j].1) (ψ l[j].2))
        ((∑ k : Fin r, ξ k ⊗ₜ[ℂ] η k : E ⊗[ℂ] F) : ComplTensor E F) =
      ∑ k : Fin r, ((ρ l[j].1 (ξ k) ⊗ₜ[ℂ] ψ l[j].2 (η k) : E ⊗[ℂ] F) : ComplTensor E F) := by
    rw [coe_sum_completion (M := E ⊗[ℂ] F) (s := Finset.univ) (f := fun k ↦ ξ k ⊗ₜ[ℂ] η k),
      map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      CStarAlgebra.extendTensorOp_coe (TensorProduct.mapL (ρ l[j].1) (ψ l[j].2)) (ξ k ⊗ₜ[ℂ] η k)
  simp_rw [hterm]; conv_lhs => rw [Finset.sum_comm]
  rw [coe_sum_completion (M := E ⊗[ℂ] F) (s := Finset.univ)
    (f := fun k : Fin r ↦ ∑ j : Fin l.length, ρ l[j].1 (ξ k) ⊗ₜ[ℂ] ψ l[j].2 (η k))]
  exact Finset.sum_congr rfl fun k _ ↦ (coe_sum_completion (M := E ⊗[ℂ] F) (s := Finset.univ)
    (f := fun j : Fin l.length ↦ ρ l[j].1 (ξ k) ⊗ₜ[ℂ] ψ l[j].2 (η k))).symm
private lemma norm_canRepOp_tensor_le (l : PairList) : ‖TensorRepOp canRepHom canRepHom l‖ ≤
    ‖(l.map fun p ↦ twoPlayerEmbedding (twoPlayerTmul p.1 p.2)).sum‖ := by
  let T := TensorRepOp canRepHom canRepHom l
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun ζ ↦
    UniformSpace.Completion.induction_on ζ
      (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm))
      fun x ↦ ?_
  obtain ⟨r, ξ, η, rfl⟩ := exists_fin_sum_tmul x; have h1 := norm_sq_sum_tmul_lp (ι := Fin r) ξ η
  let ξ' : Fin r × Fin l.length → CanRepHilbert := fun kl ↦ canRepHom l[kl.2].1 (ξ kl.1)
  let η' : Fin r × Fin l.length → CanRepHilbert := fun kl ↦ canRepHom l[kl.2].2 (η kl.1)
  let z0 : CanRepTensor :=
    ((∑ k : Fin r, ξ k ⊗ₜ[ℂ] η k : CanRepHilbert ⊗[ℂ] CanRepHilbert) : CanRepTensor)
  have hTx : T z0 = ((∑ kl : Fin r × Fin l.length, ξ' kl ⊗ₜ[ℂ] η' kl :
      CanRepHilbert ⊗[ℂ] CanRepHilbert) : CanRepTensor) :=
    tensorRepOp_fin_sum_tmul canRepHom canRepHom l ξ η
  have h2 := norm_sq_sum_tmul_lp (ι := Fin r × Fin l.length) ξ' η'
  have hpt (p : ℕ × ℕ) : ‖∑ kl : Fin r × Fin l.length, (ξ' kl p.1) ⊗ₜ[ℂ] (η' kl p.2)‖ ≤
      ‖(l.map fun q ↦ twoPlayerEmbedding (twoPlayerTmul q.1 q.2)).sum‖ *
        ‖∑ k : Fin r, (ξ k p.1) ⊗ₜ[ℂ] (η k p.2)‖ := by
    let v0 : ComplTensor H2 H2 :=
      ((∑ k : Fin r, (ξ k p.1) ⊗ₜ[ℂ] (η k p.2) : H2 ⊗[ℂ] H2) : ComplTensor H2 H2)
    have hact_eq : ((∑ kl : Fin r × Fin l.length, (ξ' kl p.1) ⊗ₜ[ℂ] (η' kl p.2) : H2 ⊗[ℂ] H2) :
        ComplTensor H2 H2) = TensorRepOp (pointRep (denseParamSeq p.1))
          (pointRep (denseParamSeq p.2)) l v0 := by
      simp only [ξ', η']
      exact (tensorRepOp_fin_sum_tmul (pointRep (denseParamSeq p.1))
        (pointRep (denseParamSeq p.2)) l (fun k ↦ ξ k p.1) (fun k ↦ η k p.2)).symm
    conv_lhs => rw [← UniformSpace.Completion.norm_coe, hact_eq]
    conv_rhs => rw [← UniformSpace.Completion.norm_coe (E := H2 ⊗[ℂ] H2)]
    exact ((TensorRepOp (pointRep (denseParamSeq p.1)) (pointRep (denseParamSeq p.2)) l).le_opNorm
      v0).trans (mul_le_mul_of_nonneg_right
        (norm_point_fiber_op_le (denseParamSeq p.1) (denseParamSeq p.2) l) (norm_nonneg v0))
  refine sq_le_of_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg z0)) ?_
  rw [hTx, h2.2, mul_pow, h1.2, ← tsum_mul_left]; exact (h2.1).tsum_le_tsum (fun p ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2) (h1.1.mul_left _)
private lemma norm_le_twoPlayerEmbedding (z : TwoPlayerCStarAlgebra) :
    ‖z‖ ≤ ‖twoPlayerEmbedding z‖ := by
  refine dense_induction twoPlayer_dense_span
    (isClosed_le continuous_norm (continuous_norm.comp twoPlayerEmbeddingCLM.continuous))
    (fun y hy ↦ ?_) z
  have hmul_list (c : ℂ) (l₀ : PairList) : c • (l₀.map fun p ↦ twoPlayerTmul p.1 p.2).sum =
      ((l₀.map fun p ↦ (c • p.1, p.2)).map fun p ↦ twoPlayerTmul p.1 p.2).sum := by
    induction l₀ with | nil => simp | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, twoPlayerTmul_smul_left, ih]
  obtain ⟨l, rfl⟩ : ∃ l : PairList, y = (l.map fun p ↦ twoPlayerTmul p.1 p.2).sum :=
    Submodule.span_induction (p := fun u _ ↦
      ∃ l : PairList, u = (l.map fun p ↦ twoPlayerTmul p.1 p.2).sum)
      (by rintro _ ⟨a, b, rfl⟩; exact ⟨[(a, b)], by simp⟩) ⟨[], by simp⟩
      (fun _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [hl₁, hl₂]⟩)
      (fun c _ _ ⟨l, hl⟩ ↦ ⟨l.map fun p ↦ (c • p.1, p.2), by rw [hl, hmul_list]⟩) hy
  have hmap_sum (l₀ : PairList) : twoPlayerEmbedding (l₀.map fun p ↦ twoPlayerTmul p.1 p.2).sum =
      (l₀.map fun p ↦ twoPlayerEmbedding (twoPlayerTmul p.1 p.2)).sum := by
    induction l₀ with | nil => simp | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
  change ‖(l.map fun p ↦ twoPlayerTmul p.1 p.2).sum‖ ≤
    ‖twoPlayerEmbedding (l.map fun p ↦ twoPlayerTmul p.1 p.2).sum‖
  rw [norm_twoPlayerTmul_list_eq_gns l, hmap_sum l]
  exact (norm_tensor_rep_le_of_injective GNSRep canRepHom canRepOp_injective GNSRep l).trans
    ((norm_tensor_rep_right_le_of_injective canRepHom GNSRep canRepHom canRepOp_injective l).trans
      (norm_canRepOp_tensor_le l))
/-- `twoPlayerEmbedding` is injective (`Binary-games.tex:35–46`). -/
theorem twoPlayerEmbedding_injective : Function.Injective twoPlayerEmbedding := fun x y hxy ↦
  sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa [map_sub, hxy] using norm_le_twoPlayerEmbedding (x - y)))
/-- `twoPlayerEmbedding` is an isometry onto its image (`Binary-games.tex:35–46`). -/
theorem twoPlayerEmbedding_isometry : Isometry twoPlayerEmbedding :=
  NonUnitalStarAlgHom.isometry twoPlayerEmbedding twoPlayerEmbedding_injective
@[simp] lemma norm_twoPlayerEmbedding (game : TwoPlayerCStarAlgebra) :
    ‖twoPlayerEmbedding game‖ = ‖game‖ := by
  simpa using twoPlayerEmbedding_isometry.norm_map_of_map_zero (map_zero _) game
/-- **Operator norm reduction (`Binary-games.tex:32, 50`)**: for any two-player game element
`game : TwoPlayerCStarAlgebra`, its operator norm equals the supremum of fiber matrix norms over
anticommutation parameters $(s, t) \in [-1, 1] \times [-1, 1]$. -/
theorem norm_twoPlayer_eq_iSup_fiber (game : TwoPlayerCStarAlgebra) : ‖game‖ =
    ⨆ p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, ‖twoPlayerEmbedding game p‖ := by
  rw [← norm_twoPlayerEmbedding game, ContinuousMap.norm_eq_iSup_norm]
/-- `sSup` form of the operator norm reduction (`Binary-games.tex:32, 50`). -/
theorem norm_twoPlayer_eq_sSup_fiber (game : TwoPlayerCStarAlgebra) : ‖game‖ =
    sSup (Set.range fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      ‖twoPlayerEmbedding game p‖) := by rw [norm_twoPlayer_eq_iSup_fiber, iSup]
/-- Left fiber anticommutation relation
$\{u(s) \otimes 1, v(s) \otimes 1\} = 2s \cdot (1 \otimes 1)$ (`Binary-games.tex:51`). -/
theorem fiber_anticomm_left (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenUA p * twoPlayerEmbedding gameGenVA p +
      twoPlayerEmbedding gameGenVA p * twoPlayerEmbedding gameGenUA p =
      ((2 * (p.1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  simp only [twoPlayerEmbedding_gameGenUA, twoPlayerEmbedding_gameGenVA, ← Matrix.mul_kronecker_mul,
    mul_one, ← Matrix.add_kronecker, canonicalGenU_anticomm_canonicalGenV]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.kroneckerMap_apply, h1, h2]
/-- Right fiber anticommutation relation
$\{1 \otimes u(t), 1 \otimes v(t)\} = 2t \cdot (1 \otimes 1)$ (`Binary-games.tex:51`). -/
theorem fiber_anticomm_right (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenUB p * twoPlayerEmbedding gameGenVB p +
      twoPlayerEmbedding gameGenVB p * twoPlayerEmbedding gameGenUB p =
      ((2 * (p.2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  simp only [twoPlayerEmbedding_gameGenUB, twoPlayerEmbedding_gameGenVB, ← Matrix.mul_kronecker_mul,
    one_mul, ← Matrix.kronecker_add, canonicalGenU_anticomm_canonicalGenV]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.kroneckerMap_apply, h1, h2]
/-- Order-two word reduction $v u = -u v + 2s$ in the left fiber (`Binary-games.tex:55`). -/
theorem fiber_va_mul_ua (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    twoPlayerEmbedding gameGenVA p * twoPlayerEmbedding gameGenUA p =
      -(twoPlayerEmbedding gameGenUA p * twoPlayerEmbedding gameGenVA p) +
        ((2 * (p.1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  eq_neg_add_of_add_eq (fiber_anticomm_left p)
end Embedding

/-! ### Section 3: Spectral Projection Recovery Identities (`Binary-games.tex:128–147`) -/

/-- $+1$-spectral projection $p = \frac{1}{2}(1 + u)$ of a self-adjoint involution $u$. -/
def specProjPlus {R : Type*} [Ring R] [Module ℂ R] (u : R) : R := ((2 : ℂ)⁻¹) • (1 + u)
/-- $-1$-spectral projection $q = \frac{1}{2}(1 - u)$ of a self-adjoint involution $u$. -/
def specProjMinus {R : Type*} [Ring R] [Module ℂ R] (u : R) : R := ((2 : ℂ)⁻¹) • (1 - u)
@[simp] lemma specProjPlus_one (R : Type*) [Ring R] [Module ℂ R] : specProjPlus (1 : R) = 1 := by
  simp only [specProjPlus, ← two_smul ℂ (1 : R), smul_smul]; norm_num
@[simp] lemma specProjMinus_one (R : Type*) [Ring R] [Module ℂ R] : specProjMinus (1 : R) = 0 := by
  simp [specProjMinus]
lemma specProjPlus_add_specProjMinus {R : Type*} [Ring R] [Module ℂ R] (u : R) :
    specProjPlus u + specProjMinus u = 1 := by
  simp only [specProjPlus, specProjMinus, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : R),
    smul_smul]; norm_num
lemma specProjPlus_sub_specProjMinus {R : Type*} [Ring R] [Module ℂ R] (u : R) :
    specProjPlus u - specProjMinus u = u := by
  simp only [specProjPlus, specProjMinus, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ u,
    smul_smul]; norm_num
lemma specProjPlus_isSelfAdjoint {R : Type*} [Ring R] [StarRing R] [Module ℂ R] [StarModule ℂ R]
    {u : R} (hu : IsSelfAdjoint u) : IsSelfAdjoint (specProjPlus u) := by
  simp [IsSelfAdjoint, specProjPlus, star_smul, hu.star_eq]
lemma specProjMinus_isSelfAdjoint {R : Type*} [Ring R] [StarRing R] [Module ℂ R] [StarModule ℂ R]
    {u : R} (hu : IsSelfAdjoint u) : IsSelfAdjoint (specProjMinus u) := by
  simp [IsSelfAdjoint, specProjMinus, star_smul, hu.star_eq]
lemma specProjPlus_mul_self {R : Type*} [Ring R] [Algebra ℂ R] {u : R} (hu : u * u = 1) :
    specProjPlus u * specProjPlus u = specProjPlus u := by
  have h1 : (1 + u) * (1 + u) = (2 : ℂ) • (1 + u) := by
    rw [show (1 + u) * (1 + u) = 1 + u + u + u * u by noncomm_ring, hu, two_smul]; abel
  simp only [specProjPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, h1]; norm_num
lemma specProjMinus_mul_self {R : Type*} [Ring R] [Algebra ℂ R] {u : R} (hu : u * u = 1) :
    specProjMinus u * specProjMinus u = specProjMinus u := by
  have h1 : (1 - u) * (1 - u) = (2 : ℂ) • (1 - u) := by
    rw [show (1 - u) * (1 - u) = 1 - u - u + u * u by noncomm_ring, hu, two_smul]; abel
  simp only [specProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, h1]; norm_num
lemma specProjPlus_mul_specProjMinus {R : Type*} [Ring R] [Algebra ℂ R] {u : R} (hu : u * u = 1) :
    specProjPlus u * specProjMinus u = 0 := by
  have h1 : (1 + u) * (1 - u) = 0 := by
    rw [show (1 + u) * (1 - u) = 1 - u * u by noncomm_ring, hu, sub_self]
  simp only [specProjPlus, specProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1,
    smul_zero]
lemma specProjMinus_mul_specProjPlus {R : Type*} [Ring R] [Algebra ℂ R] {u : R} (hu : u * u = 1) :
    specProjMinus u * specProjPlus u = 0 := by
  have h1 : (1 - u) * (1 + u) = 0 := by
    rw [show (1 - u) * (1 + u) = 1 - u * u by noncomm_ring, hu, sub_self]
  simp only [specProjPlus, specProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1,
    smul_zero]
/-- Spectral decomposition of $u \otimes u'$ (`Binary-games.tex:132`):
$u \otimes u' = (p \otimes p' + q \otimes q') - (p \otimes q' + q \otimes p')$. -/
theorem tmul_involutions_spectral_decomp (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul u u' = (twoPlayerTmul (specProjPlus u) (specProjPlus u') +
        twoPlayerTmul (specProjMinus u) (specProjMinus u')) -
      (twoPlayerTmul (specProjPlus u) (specProjMinus u') +
        twoPlayerTmul (specProjMinus u) (specProjPlus u')) := by
  conv_lhs => rw [← specProjPlus_sub_specProjMinus u, ← specProjPlus_sub_specProjMinus u']
  simp only [twoPlayerTmul_sub_left, twoPlayerTmul_sub_right]; abel
private lemma one_one_tmul_spectral_sum (u u' : DihedralAlg) :
    twoPlayerTmul 1 1 = (twoPlayerTmul (specProjPlus u) (specProjPlus u') +
        twoPlayerTmul (specProjMinus u) (specProjMinus u')) +
      (twoPlayerTmul (specProjPlus u) (specProjMinus u') +
        twoPlayerTmul (specProjMinus u) (specProjPlus u')) := by
  rw [congr_arg₂ twoPlayerTmul (specProjPlus_add_specProjMinus u).symm
    (specProjPlus_add_specProjMinus u').symm,
    twoPlayerTmul_add_left, twoPlayerTmul_add_right, twoPlayerTmul_add_right]; abel
/-- First spectral projection recovery identity (`Binary-games.tex:136–137`):
$1 \otimes 1 + u \otimes u' = 2(p \otimes p' + q \otimes q')$. -/
theorem one_add_tmul_involutions (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 + twoPlayerTmul u u' = (2 : ℂ) • (twoPlayerTmul (specProjPlus u)
      (specProjPlus u') + twoPlayerTmul (specProjMinus u) (specProjMinus u')) := by
  rw [one_one_tmul_spectral_sum u u', tmul_involutions_spectral_decomp u u', two_smul]; abel
/-- Second spectral projection recovery identity (`Binary-games.tex:138–139`):
$1 \otimes 1 - u \otimes u' = 2(p \otimes q' + q \otimes p')$. -/
theorem one_sub_tmul_involutions (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 - twoPlayerTmul u u' = (2 : ℂ) • (twoPlayerTmul (specProjPlus u)
      (specProjMinus u') + twoPlayerTmul (specProjMinus u) (specProjPlus u')) := by
  rw [one_one_tmul_spectral_sum u u', tmul_involutions_spectral_decomp u u', two_smul]; abel
/-- Degenerate left $+1$ recovery (`Binary-games.tex:143`):
$1 \otimes 1 + u \otimes 1 = 2 p \otimes (p' + q')$. -/
theorem one_add_tmul_left_involution (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 + twoPlayerTmul u 1 = (2 : ℂ) • twoPlayerTmul (specProjPlus u)
      (specProjPlus u' + specProjMinus u') := by
  simpa [specProjPlus_add_specProjMinus] using one_add_tmul_involutions u 1
/-- Degenerate left $-1$ recovery (`Binary-games.tex:145`):
$1 \otimes 1 - u \otimes 1 = 2 q \otimes (p' + q')$. -/
theorem one_sub_tmul_left_involution (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 - twoPlayerTmul u 1 = (2 : ℂ) • twoPlayerTmul (specProjMinus u)
      (specProjPlus u' + specProjMinus u') := by
  simpa [specProjPlus_add_specProjMinus] using one_sub_tmul_involutions u 1
/-- Degenerate right $+1$ recovery (`Binary-games.tex:147`):
$1 \otimes 1 + 1 \otimes u' = 2 (p + q) \otimes p'$. -/
theorem one_add_tmul_right_involution (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 + twoPlayerTmul 1 u' = (2 : ℂ) • twoPlayerTmul
      (specProjPlus u + specProjMinus u) (specProjPlus u') := by
  simpa [specProjPlus_add_specProjMinus] using one_add_tmul_involutions 1 u'
/-- Degenerate right $-1$ recovery (`Binary-games.tex:147`):
$1 \otimes 1 - 1 \otimes u' = 2 (p + q) \otimes q'$. -/
theorem one_sub_tmul_right_involution (u u' : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) :
    twoPlayerTmul 1 1 - twoPlayerTmul 1 u' = (2 : ℂ) • twoPlayerTmul
      (specProjPlus u + specProjMinus u) (specProjMinus u') := by
  simpa [specProjPlus_add_specProjMinus] using one_sub_tmul_involutions 1 u'
/-- Kronecker-product $+1$ spectral projection recovery (`Binary-games.tex:136–137`). -/
theorem kronecker_one_add_involutions (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 + u ⊗ₖ u' =
      (2 : ℂ) • (specProjPlus u ⊗ₖ specProjPlus u' + specProjMinus u ⊗ₖ specProjMinus u') := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [specProjPlus, specProjMinus, Matrix.kroneckerMap_apply, h1, h2] <;> ring
/-- Kronecker-product $-1$ spectral projection recovery (`Binary-games.tex:138–139`). -/
theorem kronecker_one_sub_involutions (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 - u ⊗ₖ u' =
      (2 : ℂ) • (specProjPlus u ⊗ₖ specProjMinus u' + specProjMinus u ⊗ₖ specProjPlus u') := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [specProjPlus, specProjMinus, Matrix.kroneckerMap_apply, h1, h2] <;> ring
/-- Kronecker-product degenerate left $+1$ recovery (`Binary-games.tex:143`). -/
theorem kronecker_one_add_left_involution (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 + u ⊗ₖ 1 =
      (2 : ℂ) • (specProjPlus u ⊗ₖ (specProjPlus u' + specProjMinus u')) := by
  simpa [specProjPlus_add_specProjMinus] using kronecker_one_add_involutions u 1
/-- Kronecker-product degenerate left $-1$ recovery (`Binary-games.tex:145`). -/
theorem kronecker_one_sub_left_involution (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 - u ⊗ₖ 1 =
      (2 : ℂ) • (specProjMinus u ⊗ₖ (specProjPlus u' + specProjMinus u')) := by
  simpa [specProjPlus_add_specProjMinus] using kronecker_one_sub_involutions u 1
/-- Kronecker-product degenerate right $+1$ recovery (`Binary-games.tex:147`). -/
theorem kronecker_one_add_right_involution (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 + 1 ⊗ₖ u' =
      (2 : ℂ) • ((specProjPlus u + specProjMinus u) ⊗ₖ specProjPlus u') := by
  simpa [specProjPlus_add_specProjMinus] using kronecker_one_add_involutions 1 u'
/-- Kronecker-product degenerate right $-1$ recovery (`Binary-games.tex:147`). -/
theorem kronecker_one_sub_right_involution (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 - 1 ⊗ₖ u' =
      (2 : ℂ) • ((specProjPlus u + specProjMinus u) ⊗ₖ specProjMinus u') := by
  simpa [specProjPlus_add_specProjMinus] using kronecker_one_sub_involutions 1 u'

/-! ### Section 4: Proposition `Real polynomials: binary game` (`Binary-games.tex:160–172`) -/

/-- Order-two bias polynomial $\mathrm{bias} = \sum_{i, j} \lambda(i, j) (u_i \otimes v_j)$ with
real coefficients (`Binary-games.tex:163–164`). -/
def realBiasPolynomial {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    (u : Fin (m + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0))
    (v : Fin (n + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) : TwoPlayerCStarAlgebra :=
  ∑ ij : Fin (m + 1) × Fin (n + 1), (lam ij : ℂ) • twoPlayerTmul (u ij.1) (v ij.2)
/-- Binary-output winning projection $W_{i, j}$ associated to a coefficient $c = \lambda(i, j)$
and self-adjoint involutions $u_i, v_j$ (`Binary-games.tex:136–147`):
$p_i \otimes p'_j + q_i \otimes q'_j$ if $c \ge 0$, and $p_i \otimes q'_j + q_i \otimes p'_j$
if $c < 0$. -/
def binaryGameWinningProj (c : ℝ)
    (u v : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) : TwoPlayerCStarAlgebra :=
  if 0 ≤ c then
    twoPlayerTmul (specProjPlus u) (specProjPlus v) +
      twoPlayerTmul (specProjMinus u) (specProjMinus v)
  else
    twoPlayerTmul (specProjPlus u) (specProjMinus v) +
      twoPlayerTmul (specProjMinus u) (specProjPlus v)
lemma binaryGameWinningProj_isSelfAdjoint (c : ℝ)
    {u v : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v) :
    IsSelfAdjoint (binaryGameWinningProj c u v) := by
  have h1 : star (1 : TwoPlayerCStarAlgebra) = 1 := by
    change star (twoPlayerTmul 1 1) = twoPlayerTmul 1 1; rw [star_twoPlayerTmul, star_one]
  unfold binaryGameWinningProj; split_ifs <;>
    simp [IsSelfAdjoint, specProjPlus, specProjMinus, hu.star_eq, hv.star_eq, h1]
lemma binaryGameWinningProj_mul_self (c : ℝ)
    {u v : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)} (hu : u * u = 1) (hv : v * v = 1) :
    binaryGameWinningProj c u v * binaryGameWinningProj c u v = binaryGameWinningProj c u v := by
  unfold binaryGameWinningProj; split_ifs <;>
    simp only [add_mul, mul_add, twoPlayerTmul_mul_tmul, specProjPlus_mul_self hu,
      specProjMinus_mul_self hu, specProjPlus_mul_self hv, specProjMinus_mul_self hv,
      specProjPlus_mul_specProjMinus hu, specProjMinus_mul_specProjPlus hu,
      specProjPlus_mul_specProjMinus hv, specProjMinus_mul_specProjPlus hv,
      twoPlayerTmul_zero_right, add_zero, zero_add]
lemma binaryGameWinningProj_one_right (c : ℝ)
    (u : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) : binaryGameWinningProj c u 1 =
      if 0 ≤ c then twoPlayerTmul (specProjPlus u) 1 else twoPlayerTmul (specProjMinus u) 1 := by
  simp [binaryGameWinningProj]
lemma binaryGameWinningProj_one_left (c : ℝ)
    (v : CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) : binaryGameWinningProj c 1 v =
      if 0 ≤ c then twoPlayerTmul 1 (specProjPlus v) else twoPlayerTmul 1 (specProjMinus v) := by
  simp [binaryGameWinningProj]
private lemma abs_smul_one_add_smul_tmul (c : ℝ) (u v : DihedralAlg) :
    ((abs c : ℝ) : ℂ) • twoPlayerTmul 1 1 + (c : ℂ) • twoPlayerTmul u v =
      ((2 * abs c : ℝ) : ℂ) • binaryGameWinningProj c u v := by
  by_cases hc : 0 ≤ c
  · simp only [binaryGameWinningProj, ite_eq_left_iff.mpr (fun h ↦ absurd hc h), abs_of_nonneg hc]
    rw [← smul_add, one_add_tmul_involutions u v, smul_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_comm]
  · simp only [binaryGameWinningProj, ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      abs_of_neg (lt_of_not_ge hc), Complex.ofReal_neg]
    rw [show -(c : ℂ) • twoPlayerTmul 1 1 + (c : ℂ) • twoPlayerTmul u v =
      -(c : ℂ) • (twoPlayerTmul 1 1 - twoPlayerTmul u v) by module, one_sub_tmul_involutions u v,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 1; push_cast; ring
/-- Scalar shift $C = -\lambda(0, 0) + \sum_{(i, j) \ne (0, 0)} |\lambda(i, j)|$ converting
$\mathrm{bias}$ into a nonnegative multiple of a binary-output game (`Binary-games.tex:168–171`). -/
def realBiasShift {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ) : ℝ :=
  -lam (0, 0) + ∑ ij ∈ Finset.univ.erase (0, 0), abs (lam ij)
/-- Total normalization weight $Z = 2 \sum_{(i, j) \ne (0, 0)} |\lambda(i, j)| \ge 0$
(`Binary-games.tex:166–171`). -/
def realBiasNormFactor {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ) : ℝ :=
  2 * ∑ ij ∈ Finset.univ.erase (0, 0), abs (lam ij)
lemma realBiasNormFactor_nonneg {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ) :
    0 ≤ realBiasNormFactor lam :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- Normalized non-uniform question distribution $\pi(i, j)$ over $(i, j) \ne (0, 0)$
(`Binary-games.tex:166–170`). -/
def nonlocalGameWeight {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    (ij : Fin (m + 1) × Fin (n + 1)) : ℝ :=
  if ij = (0, 0) then 0 else abs (lam ij) / ∑ kl ∈ Finset.univ.erase (0, 0), abs (lam kl)
lemma nonlocalGameWeight_nonneg {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    (ij : Fin (m + 1) × Fin (n + 1)) : 0 ≤ nonlocalGameWeight lam ij := by
  unfold nonlocalGameWeight; split_ifs
  exacts [le_rfl, div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
lemma sum_nonlocalGameWeight_eq_one {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    (hpos : 0 < realBiasNormFactor lam) :
    ∑ ij ∈ Finset.univ.erase (0, 0), nonlocalGameWeight lam ij = 1 := by
  have hsum_pos : 0 < ∑ kl ∈ Finset.univ.erase (0, 0), abs (lam kl) := by
    unfold realBiasNormFactor at hpos; linarith
  have hterm : ∑ ij ∈ Finset.univ.erase (0, 0), nonlocalGameWeight lam ij = ∑ ij ∈
      Finset.univ.erase (0, 0), abs (lam ij) / ∑ kl ∈ Finset.univ.erase (0, 0), abs (lam kl) :=
    Finset.sum_congr rfl fun ij hij ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hij)
  rw [hterm, ← Finset.sum_div, div_self hsum_pos.ne']
/-- Associated binary-output nonlocal game operator
$G = \sum_{(i, j) \ne (0, 0)} \pi(i, j) W_{i, j}$ (`Binary-games.tex:166–171`). -/
def nonlocalGameOperator {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    (u : Fin (m + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0))
    (v : Fin (n + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)) : TwoPlayerCStarAlgebra :=
  ∑ ij ∈ Finset.univ.erase (0, 0),
    (nonlocalGameWeight lam ij : ℂ) • binaryGameWinningProj (lam ij) (u ij.1) (v ij.2)
/-- **Proposition (`Real polynomials: binary game`, `Binary-games.tex:160–172`)**:
shifting $\mathrm{bias} = \sum_{i, j} \lambda(i, j) (u_i \otimes v_j)$ by
$C = -\lambda(0, 0) + \sum_{(i, j) \ne (0, 0)} |\lambda(i, j)|$ yields $Z \cdot G$ with
$Z = 2 \sum_{(i, j) \ne (0, 0)} |\lambda(i, j)| \ge 0$ and normalized binary-output game
$G = \sum_{(i, j) \ne (0, 0)} \pi(i, j) W_{i, j}$ ($\pi(i, j) \ge 0$, $\sum \pi(i, j) = 1$ for
$Z > 0$). -/
theorem realPolynomial_to_nonlocalGame {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    {u : Fin (m + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    {v : Fin (n + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    (hu0 : u 0 = 1) (hv0 : v 0 = 1) : 0 ≤ realBiasNormFactor lam ∧
      (∀ ij, 0 ≤ nonlocalGameWeight lam ij) ∧
      (0 < realBiasNormFactor lam →
        ∑ ij ∈ Finset.univ.erase (0, 0), nonlocalGameWeight lam ij = 1) ∧
      realBiasPolynomial lam u v + (realBiasShift lam : ℂ) • twoPlayerTmul 1 1 =
        (realBiasNormFactor lam : ℂ) • nonlocalGameOperator lam u v := by
  refine ⟨realBiasNormFactor_nonneg lam, nonlocalGameWeight_nonneg lam,
    sum_nonlocalGameWeight_eq_one lam, ?_⟩
  let S : Finset (Fin (m + 1) × Fin (n + 1)) := Finset.univ.erase (0, 0)
  have hbias_split : realBiasPolynomial lam u v = (lam (0, 0) : ℂ) • twoPlayerTmul 1 1 +
      ∑ ij ∈ S, (lam ij : ℂ) • twoPlayerTmul (u ij.1) (v ij.2) := by
    unfold realBiasPolynomial
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0, 0))]; simp [hu0, hv0, S]
  by_cases hsum0 : ∑ kl ∈ S, abs (lam kl) = 0
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0
    rw [hbias_split, show realBiasShift lam = -lam (0, 0) by simp [realBiasShift, S, hsum0],
      show realBiasNormFactor lam = 0 by simp [realBiasNormFactor, S, hsum0],
      Finset.sum_eq_zero fun ij hij ↦ by simp [abs_eq_zero.mp (hzero ij hij)], add_zero,
      Complex.ofReal_neg, neg_smul, add_neg_cancel, Complex.ofReal_zero, zero_smul]
  · rw [hbias_split, show (realBiasShift lam : ℂ) • twoPlayerTmul 1 1 =
        (-(lam (0, 0) : ℂ)) • twoPlayerTmul 1 1 +
          ∑ ij ∈ S, ((abs (lam ij) : ℝ) : ℂ) • twoPlayerTmul 1 1 by
        simp only [realBiasShift, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum,
          add_smul, Finset.sum_smul, S],
      add_add_add_comm, neg_smul, add_neg_cancel, zero_add, ← Finset.sum_add_distrib,
      nonlocalGameOperator, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [add_comm, abs_smul_one_add_smul_tmul, smul_smul]; congr 1
    exact_mod_cast (show 2 * abs (lam ij) = realBiasNormFactor lam * nonlocalGameWeight lam ij by
      simp only [realBiasNormFactor, nonlocalGameWeight,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hij))]
      rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hsum0])
private lemma norm_twoPlayerTmul_one_one : ‖(twoPlayerTmul 1 1 : TwoPlayerCStarAlgebra)‖ = 1 := by
  rw [← norm_twoPlayerEmbedding, ContinuousMap.norm_eq_iSup_norm]
  simp only [twoPlayerTmul_one_one, twoPlayerEmbedding_one, norm_one]; exact ciSup_const
open scoped ComplexOrder in
private lemma state_twoPlayerTmul_one_one_eq_one
    {ω : WeakDual ℂ TwoPlayerCStarAlgebra} (hω : ω ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra) :
    ω (twoPlayerTmul 1 1) = 1 := by
  let e : TwoPlayerCStarAlgebra := twoPlayerTmul 1 1
  have hprod : star e * e = e := by
    dsimp only [e]; rw [star_twoPlayerTmul, star_one, twoPlayerTmul_mul_tmul, one_mul]
  have hωe_nonneg : 0 ≤ ω e :=
    TauCeti.map_nonneg_of_mem_stateSpace hω (by rw [← hprod]; exact star_mul_self_nonneg e)
  have hωe_le_one : (ω e).re ≤ 1 := (Complex.re_le_norm (ω e)).trans
    (norm_twoPlayerTmul_one_one ▸ TauCeti.norm_apply_le_of_mem_stateSpace hω e)
  let ψ := TauCeti.StarPositiveFunctional.ofPositiveLinearMap
    (.mk₀ (WeakDual.toStrongDual ω : TwoPlayerCStarAlgebra →ₗ[ℂ] ℂ)
      fun _ ↦ TauCeti.map_nonneg_of_mem_stateSpace hω)
  have hop_le : ‖WeakDual.toStrongDual ω‖ ≤ Real.sqrt (ω e).re := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (ψ.toPreGNS e) (ψ.toPreGNS x)
    rw [ψ.inner_toPreGNS, show star e = e by dsimp only [e]; rw [star_twoPlayerTmul, star_one],
      twoPlayerTmul_one_one_mul, TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply] at hcs
    change ‖ω x‖ ≤ ‖ψ.toPreGNS e‖ * ‖ψ.toPreGNS x‖ at hcs
    have he_norm : ‖ψ.toPreGNS e‖ ^ 2 = (ω e).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ψ.inner_toPreGNS, hprod,
        TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply]; rfl
    have hx_norm : ‖ψ.toPreGNS x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ψ.inner_toPreGNS,
        TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply, sq,
        ← CStarRing.norm_star_mul_self]
      exact (Complex.re_le_norm _).trans (TauCeti.norm_apply_le_of_mem_stateSpace hω _)
    have hcs_sq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    refine sq_le_of_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) ?_
    rw [mul_pow, he_norm] at hcs_sq; rw [mul_pow, Real.sq_sqrt hωe_nonneg.1]
    change ‖ω x‖ ^ 2 ≤ (ω e).re * ‖x‖ ^ 2; nlinarith [hωe_nonneg.1, sq_nonneg ‖ψ.toPreGNS x‖]
  rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hω] at hop_le
  exact Complex.ext (le_antisymm hωe_le_one (by
    have hsq := pow_le_pow_left₀ zero_le_one hop_le 2
    rw [one_pow, Real.sq_sqrt hωe_nonneg.1] at hsq; exact hsq)) hωe_nonneg.2.symm
/-- **Optimality equivalence (`Binary-games.tex:166–172`)**: when $Z > 0$, a state $\phi$ on
`TwoPlayerCStarAlgebra` maximizes the real bias polynomial $\mathrm{bias}$ if and only if it
maximizes the associated normalized binary-output nonlocal game operator $G$. -/
theorem realPolynomial_optimal_state_iff {m n : ℕ} (lam : Fin (m + 1) × Fin (n + 1) → ℝ)
    {u : Fin (m + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    {v : Fin (n + 1) → CStarAlgebra.GroupCStarAlgebra (DihedralGroup 0)}
    (hu0 : u 0 = 1) (hv0 : v 0 = 1) (hpos : 0 < realBiasNormFactor lam)
    {φ : WeakDual ℂ TwoPlayerCStarAlgebra} (hφ : φ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra) :
    (∀ ψ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra,
        (ψ (realBiasPolynomial lam u v)).re ≤ (φ (realBiasPolynomial lam u v)).re) ↔
      (∀ ψ ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra,
        (ψ (nonlocalGameOperator lam u v)).re ≤ (φ (nonlocalGameOperator lam u v)).re) := by
  have hrel {ω} (hω : ω ∈ TauCeti.stateSpace TwoPlayerCStarAlgebra) :
      (ω (realBiasPolynomial lam u v)).re + realBiasShift lam =
        realBiasNormFactor lam * (ω (nonlocalGameOperator lam u v)).re := by
    simpa only [map_add, map_smul, state_twoPlayerTmul_one_one_eq_one hω, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg (fun x : TwoPlayerCStarAlgebra ↦ (ω x).re)
        (realPolynomial_to_nonlocalGame lam hu0 hv0).2.2.2
  constructor <;> intro hmax ψ hψ <;>
    have := hrel hψ <;> have := hrel hφ <;> have := hmax ψ hψ <;> nlinarith
end Papers.arxiv_2302_08475
