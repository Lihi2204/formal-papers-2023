module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.SpectralFilter
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction-Based Invertible Residual Networks for Inverse Problem Regularization

Formalizes the contraction-theoretic framework and convergence analysis for invertible residual
network (iResNet) regularization of linear inverse problems $\tilde{A} x = y$ between real Hilbert
spaces $X$ and $Y$, following Sections 2, 3 (before Subsection 3.1), and (4.1) of
Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel (*Invertible residual networks in
the context of regularization theory for linear inverse problems*, `arXiv:2306.01335`):

1. **Residual operator inversion (`iResNetPhi`, `iResNetPhiEquiv`, `iResNetInv`)**:
   for any `L`-Lipschitz residual `f : X → X` with `L < 1` on a complete normed additive
   commutative group `X`, $\varphi(x) = x - f(x)$ is `(L + 1)`-Lipschitz and bijective, with
   `(1 - L)⁻¹`-Lipschitz inverse $\varphi^{-1}$ computable by Banach fixed-point iteration
   $x^{k+1} = f(x^k) + z$.
2. **Normal-equation reconstruction (`gramOp`,
   `iResNetReconstruct`)**:
   for any bounded linear operator `Atilde : X →L[ℝ] Y`, the reconstruction operator
   $T = \varphi^{-1} \circ \tilde{A}^* : Y \to X$ is well-defined and Lipschitz continuous with
   constant `‖Atilde‖ / (1 - L)`.
3. **Local approximation property and approximation property set
   (`HasLocalApproxProperty`, `approxPropertySet`)**:
   the asymptotic condition `‖(gramOp Atilde) x - iResNetPhi (f L) x‖ = O((1 - L) * ψ (1 - L))`
   as `L → 1⁻` for an index function `ψ`, plus range invariance forcing
   `approxPropertySet ⊆ (ker Atilde)ᗮ`.
4. **Convergence, rates, linear datasets, and uniqueness**:
   quantitative stability-approximation bound, convergence `T_{L(δ)}(y^δ) → x†` as `δ → 0⁺`,
   Hölder convergence rates `O(δ^(ε/(1+ε)))`, the weaker fixed-point approximation condition,
   linear-network dataset bounds, uniqueness of solutions inside `approxPropertySet`, and the
   empirical approximation training loss `approxTrainingLoss`.

## Main declarations

* `iResNetPhi`, `iResNetPhi_def`, `iResNetPhi_apply`, `lipschitzWith_iResNetPhi`,
  `contractingWith_add_const`, `iResNetPhiEquiv`, `iResNetInv`, `iResNetInv_def`,
  `iResNetPhiEquiv_apply_symm_apply`, `iResNetPhiEquiv_symm_apply_apply`,
  `iResNetPhi_iResNetInv`, `iResNetInv_iResNetPhi`, `bijective_iResNetPhi`,
  `iResNetInv_eq_invFun`, `norm_iResNetInv_sub_le`, `lipschitzWith_iResNetInv`,
  `tendsto_iResNet_iterate`.
* `gramOp`, `gramOp_def`,
  `gramOp_apply`, `gramOp_adjoint`,
  `iResNetReconstruct`, `iResNetReconstruct_def`,
  `iResNetReconstruct_apply`,
  `existsUnique_iResNetPhi_eq_adjoint`,
  `lipschitzWith_iResNetReconstruct`,
  `lipschitzWith_iResNetReconstruct_of_opNorm_le_one`.
* `HasLocalApproxProperty`,
  `hasLocalApproxProperty_def`,
  `hasLocalApproxProperty_iff`,
  `hasLocalApproxProperty_iff_exists_bound`,
  `approxPropertySet`, `approxPropertySet_def`,
  `mem_approxPropertySet_iff`,
  `approxPropertySet_subset_orthogonal_ker_of_range`.
* `norm_iResNetReconstruct_sub_le`,
  `norm_iResNetReconstruct_sub_le_of_opNorm_le_one`,
  `tendsto_iResNetReconstruct_of_hasLocalApproxProperty`,
  `isBigO_iResNetReconstruct_rpow`,
  `tendsto_iResNetInv_gram_of_hasLocalApproxProperty`,
  `tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram`,
  `norm_gramOp_sub_linear_dataset_le`,
  `tendsto_iResNetReconstruct_of_linear_dataset`,
  `eq_of_mem_approxPropertySet`.
* `approxTrainingLoss`, `approxTrainingLoss_def`,
  `approxTrainingLoss_nonneg`,
  `approxTrainingLoss_eq_zero_iff`.

## Source correspondence

Corresponds to `main_1.tex`:
- Section 2: `iResNetPhi`, `contractingWith_add_const`;
  `\label{lemma:props_iResNet}` (`lipschitzWith_iResNetPhi`, `iResNetPhiEquiv`, `iResNetInv`,
  `lipschitzWith_iResNetInv`, `norm_iResNetInv_sub_le`, `tendsto_iResNet_iterate`).
- Section 3 (`\label{sec:local_approx_property}`, before `\label{sec:diagonal_architecture}`):
  - `gramOp`, `iResNetReconstruct`, Lemma 3.1
    (`existsUnique_iResNetPhi_eq_adjoint`,
    `lipschitzWith_iResNetReconstruct`,
    `lipschitzWith_iResNetReconstruct_of_opNorm_le_one`).
  - `\label{eq:conv_trainingproperty_ass}` & approximation property set:
    `HasLocalApproxProperty`,
    `hasLocalApproxProperty_iff_exists_bound`,
    `approxPropertySet`,
    `approxPropertySet_subset_orthogonal_ker_of_range`.
  - `\label{thm:convergence}` & `\label{eq:convprop_auxil1}`:
    `norm_iResNetReconstruct_sub_le`,
    `norm_iResNetReconstruct_sub_le_of_opNorm_le_one`,
    `tendsto_iResNetReconstruct_of_hasLocalApproxProperty`.
  - Remark 3.1: `isBigO_iResNetReconstruct_rpow`.
  - `\label{rem:weaker_approx_property}`:
    `tendsto_iResNetInv_gram_of_hasLocalApproxProperty`,
    `tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram`.
  - Remark 3.3 (linear networks on finite datasets):
    `norm_gramOp_sub_linear_dataset_le`,
    `tendsto_iResNetReconstruct_of_linear_dataset`.
  - Lemma 3.2: `eq_of_mem_approxPropertySet`.
- Section 4: `approxTrainingLoss`,
  `approxTrainingLoss_nonneg`,
  `approxTrainingLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right coe_coe eq_adjoint_iff
  opNorm_le_bound id_apply sub_apply comp_apply)
open scoped InnerProductSpace NNReal

/-! ### 1. General Properties of Invertible Residual Operators -/

section Phi

variable {X : Type*}

/-- Residual block map `x ↦ x - f x` associated with a residual mapping `f : X → X`. -/
def iResNetPhi [Sub X] (f : X → X) (x : X) : X :=
  x - f x

/-- Definitional formula for `iResNetPhi`. -/
theorem iResNetPhi_def [Sub X] (f : X → X) : iResNetPhi f = fun x ↦ x - f x :=
  rfl

/-- Evaluation formula for `iResNetPhi`. -/
@[simp, grind =]
theorem iResNetPhi_apply [Sub X] (f : X → X) (x : X) : iResNetPhi f x = x - f x :=
  rfl

end Phi

section Contraction

variable {X : Type*} [NormedAddCommGroup X]

/-- If `f : X → X` is `L`-Lipschitz, then `iResNetPhi f` is `(L + 1)`-Lipschitz. -/
theorem lipschitzWith_iResNetPhi {f : X → X} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith (L + 1) (iResNetPhi f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [iResNetPhi_apply, iResNetPhi_apply, dist_eq_norm, dist_eq_norm]
  have hsub : x - f x - (y - f y) = (x - y) - (f x - f y) := by abel
  rw [hsub]
  calc
    ‖(x - y) - (f x - f y)‖ ≤ ‖x - y‖ + ‖f x - f y‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + (L : ℝ) * ‖x - y‖ := by
      gcongr
      simpa only [dist_eq_norm] using hf.dist_le_mul x y
    _ = ((L + 1 : ℝ≥0) : ℝ) * ‖x - y‖ := by
      push_cast
      ring

/-- For any `L < 1` and `L`-Lipschitz `f : X → X`, the shifted map `x ↦ f x + z` is
`L`-contracting. -/
theorem contractingWith_add_const {f : X → X} {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (z : X) : ContractingWith L (fun x ↦ f x + z) := by
  refine ⟨hL, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hf.dist_le_mul x y

section Complete

variable [CompleteSpace X]

/-- Equivalence `X ≃ X` given by `iResNetPhi f` when `f : X → X` is `L`-Lipschitz with `L < 1`
on a complete normed additive commutative group `X`, with inverse given by Banach fixed points of
`x ↦ f x + z`. -/
noncomputable def iResNetPhiEquiv (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) : X ≃ X where
  toFun := iResNetPhi f
  invFun z := (contractingWith_add_const hL hf z).fixedPoint (fun x ↦ f x + z)
  left_inv x := by
    have hfix : Function.IsFixedPt (fun w ↦ f w + iResNetPhi f x) x := by
      simp [Function.IsFixedPt]
    exact ((contractingWith_add_const hL hf (iResNetPhi f x)).fixedPoint_unique hfix).symm
  right_inv z := by
    dsimp only [iResNetPhi_apply]
    have hfix : f ((contractingWith_add_const hL hf z).fixedPoint (fun x ↦ f x + z)) + z =
        (contractingWith_add_const hL hf z).fixedPoint (fun x ↦ f x + z) :=
      (contractingWith_add_const hL hf z).fixedPoint_isFixedPt
    nth_rw 1 [← hfix]
    abel

/-- Evaluation formula for `iResNetPhiEquiv`. -/
theorem iResNetPhiEquiv_apply (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (x : X) : iResNetPhiEquiv f hL hf x = iResNetPhi f x :=
  rfl

/-- Inverse map `φ⁻¹ : X → X` of `iResNetPhi f` for `L`-Lipschitz `f` with `L < 1`. -/
noncomputable def iResNetInv (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    X → X :=
  (iResNetPhiEquiv f hL hf).symm

/-- Definitional formula for `iResNetInv`. -/
theorem iResNetInv_def (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    iResNetInv f hL hf = (iResNetPhiEquiv f hL hf).symm :=
  rfl

/-- Right-inverse identity for `iResNetPhiEquiv` and `iResNetInv`. -/
@[simp]
theorem iResNetPhiEquiv_apply_symm_apply (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (z : X) :
    iResNetPhiEquiv f hL hf (iResNetInv f hL hf z) = z :=
  (iResNetPhiEquiv f hL hf).apply_symm_apply z

/-- Left-inverse identity for `iResNetPhiEquiv` and `iResNetInv`. -/
@[simp]
theorem iResNetPhiEquiv_symm_apply_apply (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (x : X) :
    iResNetInv f hL hf (iResNetPhiEquiv f hL hf x) = x :=
  (iResNetPhiEquiv f hL hf).symm_apply_apply x

/-- Right-inverse identity for `iResNetPhi` and `iResNetInv`. -/
theorem iResNetPhi_iResNetInv (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (z : X) : iResNetPhi f (iResNetInv f hL hf z) = z :=
  (iResNetPhiEquiv f hL hf).apply_symm_apply z

/-- Left-inverse identity for `iResNetInv` and `iResNetPhi`. -/
theorem iResNetInv_iResNetPhi (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (x : X) : iResNetInv f hL hf (iResNetPhi f x) = x :=
  (iResNetPhiEquiv f hL hf).symm_apply_apply x

/-- Simp-normal left-inverse identity `iResNetInv f hL hf (x - f x) = x`. -/
@[simp]
theorem iResNetInv_sub (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (x : X) : iResNetInv f hL hf (x - f x) = x :=
  iResNetInv_iResNetPhi f hL hf x

/-- `iResNetPhi f` is bijective whenever `f` is `L`-Lipschitz with `L < 1`. -/
theorem bijective_iResNetPhi {f : X → X} {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    Function.Bijective (iResNetPhi f) :=
  (iResNetPhiEquiv f hL hf).bijective

/-- `iResNetInv f hL hf` agrees pointwise with `Function.invFun (iResNetPhi f)`. -/
theorem iResNetInv_eq_invFun (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    iResNetInv f hL hf = Function.invFun (iResNetPhi f) := by
  ext z
  have hmem : ∃ a : X, iResNetPhi f a = z := ⟨iResNetInv f hL hf z, iResNetPhi_iResNetInv f hL hf z⟩
  have hinv := Function.invFun_eq hmem
  exact (iResNetPhiEquiv f hL hf).injective ((iResNetPhi_iResNetInv f hL hf z).trans hinv.symm)

/-- Quantitative Lipschitz estimate for `iResNetInv`:
`‖iResNetInv f hL hf z₁ - iResNetInv f hL hf z₂‖ ≤ (1 - L)⁻¹ * ‖z₁ - z₂‖`. -/
theorem norm_iResNetInv_sub_le {f : X → X} {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (z₁ z₂ : X) :
    ‖iResNetInv f hL hf z₁ - iResNetInv f hL hf z₂‖ ≤ (1 - (L : ℝ))⁻¹ * ‖z₁ - z₂‖ := by
  set x₁ := iResNetInv f hL hf z₁
  set x₂ := iResNetInv f hL hf z₂
  have hx₁ : x₁ - f x₁ = z₁ := iResNetPhi_iResNetInv f hL hf z₁
  have hx₂ : x₂ - f x₂ = z₂ := iResNetPhi_iResNetInv f hL hf z₂
  have hdiff : x₁ - x₂ = (z₁ - z₂) + (f x₁ - f x₂) := by
    rw [← hx₁, ← hx₂]
    abel
  have htri : ‖x₁ - x₂‖ ≤ ‖z₁ - z₂‖ + (L : ℝ) * ‖x₁ - x₂‖ := by
    calc
      ‖x₁ - x₂‖ = ‖(z₁ - z₂) + (f x₁ - f x₂)‖ := by rw [hdiff]
      _ ≤ ‖z₁ - z₂‖ + ‖f x₁ - f x₂‖ := norm_add_le _ _
      _ ≤ ‖z₁ - z₂‖ + (L : ℝ) * ‖x₁ - x₂‖ := by
        gcongr
        simpa only [dist_eq_norm] using hf.dist_le_mul x₁ x₂
  have hmul : (1 - (L : ℝ)) * ‖x₁ - x₂‖ ≤ ‖z₁ - z₂‖ := by linarith
  have hpos : (0 : ℝ) < 1 - (L : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hL)
  rw [← le_div_iff₀' hpos, div_eq_inv_mul] at hmul
  exact hmul

/-- `iResNetInv f hL hf` is Lipschitz continuous with constant `(1 - L)⁻¹`. -/
theorem lipschitzWith_iResNetInv (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    LipschitzWith ⟨(1 - (L : ℝ))⁻¹, inv_nonneg.mpr (sub_pos.mpr (NNReal.coe_lt_one.mpr hL)).le⟩
      (iResNetInv f hL hf) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_iResNetInv_sub_le hL hf z₁ z₂

/-- Fixed-point iteration `x^{k+1} = f(x^k) + z` converges to `iResNetInv f hL hf z` from any
initial point `x₀ : X`. -/
theorem tendsto_iResNet_iterate (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (z x₀ : X) :
    Tendsto (fun k ↦ (fun x ↦ f x + z)^[k] x₀) atTop (𝓝 (iResNetInv f hL hf z)) :=
  (contractingWith_add_const hL hf z).tendsto_iterate_fixedPoint x₀

end Complete

end Contraction


/-! ### 2. Normal-Equation Operator, Reconstruction, and Stability -/

section Reconstruction

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Normal-equation Gram operator `Atilde.adjoint ∘L Atilde : X →L[ℝ] X`. -/
noncomputable def gramOp (Atilde : X →L[ℝ] Y) : X →L[ℝ] X :=
  Atilde.adjoint ∘L Atilde

/-- Definitional formula for `gramOp`. -/
theorem gramOp_def (Atilde : X →L[ℝ] Y) : (gramOp Atilde) = Atilde.adjoint ∘L Atilde :=
  rfl

/-- Evaluation formula for `gramOp`. -/
@[simp, grind =]
theorem gramOp_apply (Atilde : X →L[ℝ] Y) (x : X) :
    (gramOp Atilde) x = Atilde.adjoint (Atilde x) :=
  rfl

/-- The Gram operator `(gramOp Atilde)` is self-adjoint. -/
@[simp]
theorem gramOp_adjoint (Atilde : X →L[ℝ] Y) : (gramOp Atilde).adjoint = (gramOp Atilde) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  rw [gramOp_apply, gramOp_apply, adjoint_inner_left, adjoint_inner_right]

/-- The iResNet reconstruction operator `y ↦ iResNetInv f hL hf (Atilde.adjoint y)` from `Y`
to `X`. -/
noncomputable def iResNetReconstruct (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) (y : Y) : X :=
  iResNetInv f hL hf (Atilde.adjoint y)

/-- Definitional formula for `iResNetReconstruct`. -/
theorem iResNetReconstruct_def (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) :
    iResNetReconstruct Atilde f hL hf = fun y ↦ iResNetInv f hL hf (Atilde.adjoint y) :=
  rfl

/-- Evaluation formula for `iResNetReconstruct`. -/
@[simp, grind =]
theorem iResNetReconstruct_apply (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0} (hL : L < 1)
    (hf : LipschitzWith L f) (y : Y) :
    iResNetReconstruct Atilde f hL hf y = iResNetInv f hL hf (Atilde.adjoint y) :=
  rfl

/-- Well-definedness of `iResNetReconstruct`: for every `y : Y`, there is a unique `xbar : X`
satisfying `iResNetPhi f xbar = Atilde.adjoint y`. -/
theorem existsUnique_iResNetPhi_eq_adjoint (Atilde : X →L[ℝ] Y) {f : X → X} {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) :
    ∀ y : Y, ∃! xbar : X, iResNetPhi f xbar = Atilde.adjoint y :=
  fun y ↦ (bijective_iResNetPhi hL hf).existsUnique (Atilde.adjoint y)

/-- Quantitative stability bound for `iResNetReconstruct`. -/
theorem norm_iResNetReconstruct_sub_apply_le (Atilde : X →L[ℝ] Y) {f : X → X} {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) (y₁ y₂ : Y) :
    ‖iResNetReconstruct Atilde f hL hf y₁ - iResNetReconstruct Atilde f hL hf y₂‖ ≤
      ‖Atilde‖ / (1 - (L : ℝ)) * ‖y₁ - y₂‖ := by
  have hpos : (0 : ℝ) < 1 - (L : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hL)
  calc
    ‖iResNetReconstruct Atilde f hL hf y₁ - iResNetReconstruct Atilde f hL hf y₂‖
      ≤ (1 - (L : ℝ))⁻¹ * ‖Atilde.adjoint y₁ - Atilde.adjoint y₂‖ :=
        norm_iResNetInv_sub_le hL hf _ _
    _ = (1 - (L : ℝ))⁻¹ * ‖Atilde.adjoint (y₁ - y₂)‖ := by rw [← map_sub]
    _ ≤ (1 - (L : ℝ))⁻¹ * (‖Atilde.adjoint‖ * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left (Atilde.adjoint.le_opNorm _) (inv_nonneg.mpr hpos.le)
    _ = ‖Atilde‖ / (1 - (L : ℝ)) * ‖y₁ - y₂‖ := by
        rw [LinearIsometryEquiv.norm_map]
        ring

/-- Stability of `iResNetReconstruct`: `iResNetReconstruct Atilde f hL hf` is Lipschitz
continuous with constant `‖Atilde‖ / (1 - L)`. -/
theorem lipschitzWith_iResNetReconstruct (Atilde : X →L[ℝ] Y) (f : X → X) {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) :
    LipschitzWith
      ⟨‖Atilde‖ / (1 - (L : ℝ)),
        div_nonneg (norm_nonneg Atilde) (sub_pos.mpr (NNReal.coe_lt_one.mpr hL)).le⟩
      (iResNetReconstruct Atilde f hL hf) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_iResNetReconstruct_sub_apply_le Atilde hL hf y₁ y₂

/-- When `‖Atilde‖ ≤ 1`, `iResNetReconstruct Atilde f hL hf` is Lipschitz continuous with
constant `(1 - L)⁻¹`. -/
theorem lipschitzWith_iResNetReconstruct_of_opNorm_le_one (Atilde : X →L[ℝ] Y)
    (hnorm : ‖Atilde‖ ≤ 1) (f : X → X) {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f) :
    LipschitzWith ⟨(1 - (L : ℝ))⁻¹, inv_nonneg.mpr (sub_pos.mpr (NNReal.coe_lt_one.mpr hL)).le⟩
      (iResNetReconstruct Atilde f hL hf) := by
  refine (lipschitzWith_iResNetReconstruct Atilde f hL hf).weaken ?_
  change ‖Atilde‖ / (1 - (L : ℝ)) ≤ (1 - (L : ℝ))⁻¹
  have hpos : (0 : ℝ) < 1 - (L : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hL)
  rw [← one_div]
  exact div_le_div_of_nonneg_right hnorm hpos.le

end Reconstruction

/-! ### 3. Local Approximation Property and Approximation Property Set -/

section LocalApproxProperty

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The local approximation property at `x : X` with respect to an index function `ψ`:
`‖(gramOp Atilde) x - iResNetPhi (f L) x‖ = O((1 - L) * ψ (1 - L))` as `L → 1⁻`. -/
def HasLocalApproxProperty (Atilde : X →L[ℝ] Y) (f : ℝ → X → X) (ψ : ℝ → ℝ)
    (x : X) : Prop :=
  Real.IsIndexFunction ψ ∧
    ((fun L : ℝ ↦ (gramOp Atilde) x - iResNetPhi (f L) x) =O[𝓝[<] 1]
      fun L : ℝ ↦ (1 - L) * ψ (1 - L))

/-- Definitional formula for `HasLocalApproxProperty`. -/
theorem hasLocalApproxProperty_def (Atilde : X →L[ℝ] Y) (f : ℝ → X → X) (ψ : ℝ → ℝ)
    (x : X) :
    HasLocalApproxProperty Atilde f ψ x =
      (Real.IsIndexFunction ψ ∧
        ((fun L : ℝ ↦ (gramOp Atilde) x - iResNetPhi (f L) x) =O[𝓝[<] 1]
          fun L : ℝ ↦ (1 - L) * ψ (1 - L))) :=
  rfl

/-- Logical characterization of `HasLocalApproxProperty`. -/
theorem hasLocalApproxProperty_iff {Atilde : X →L[ℝ] Y} {f : ℝ → X → X} {ψ : ℝ → ℝ}
    {x : X} :
    HasLocalApproxProperty Atilde f ψ x ↔
      Real.IsIndexFunction ψ ∧
        ((fun L : ℝ ↦ (gramOp Atilde) x - iResNetPhi (f L) x) =O[𝓝[<] 1]
          fun L : ℝ ↦ (1 - L) * ψ (1 - L)) :=
  Iff.rfl

/-- Explicit eventually-bounded characterization of `HasLocalApproxProperty`. -/
theorem hasLocalApproxProperty_iff_exists_bound (Atilde : X →L[ℝ] Y) (f : ℝ → X → X)
    (ψ : ℝ → ℝ) (x : X) :
    HasLocalApproxProperty Atilde f ψ x ↔
      Real.IsIndexFunction ψ ∧
        ∃ C ≥ 0, ∀ᶠ L in 𝓝[<] 1,
          ‖(gramOp Atilde) x - iResNetPhi (f L) x‖ ≤ C * ((1 - L) * ψ (1 - L)) := by
  constructor
  · rintro ⟨hψ, hO⟩
    obtain ⟨C, hC⟩ := hO.bound
    refine ⟨hψ, max C 0, le_max_right C 0, ?_⟩
    filter_upwards [hC, eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L hCL (hL : L < 1)
    have hpos : 0 < (1 - L) * ψ (1 - L) :=
      mul_pos (sub_pos.mpr hL) (hψ.pos (sub_pos.mpr hL))
    rw [Real.norm_eq_abs, abs_of_pos hpos] at hCL
    exact hCL.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpos.le)
  · rintro ⟨hψ, C, _, hC⟩
    refine ⟨hψ, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [hC, eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L hCL (hL : L < 1)
    have hpos : 0 < (1 - L) * ψ (1 - L) :=
      mul_pos (sub_pos.mpr hL) (hψ.pos (sub_pos.mpr hL))
    simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hCL

/-- Under `HasLocalApproxProperty`, `(1 - L)⁻¹ * ‖(gramOp Atilde) x - iResNetPhi (f L) x‖ → 0`
as `L → 1⁻`. -/
theorem HasLocalApproxProperty.tendsto_norm_gramOp_sub_div {Atilde : X →L[ℝ] Y}
    {f : ℝ → X → X} {ψ : ℝ → ℝ} {x : X} (happrox : HasLocalApproxProperty Atilde f ψ x) :
    Tendsto (fun L : ℝ ↦ (1 - L)⁻¹ * ‖(gramOp Atilde) x - iResNetPhi (f L) x‖) (𝓝[<] 1)
      (𝓝 0) := by
  obtain ⟨hψ, C, _, hC⟩ := (hasLocalApproxProperty_iff_exists_bound Atilde f ψ x).mp happrox
  have hlim : Tendsto (fun L : ℝ ↦ C * ψ (1 - L)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using hψ.tendsto_sub_one_nhdsLT.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · refine eventually_nhdsWithin_of_forall fun L (hL : L < 1) ↦ ?_
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hL).le) (norm_nonneg _)
  · filter_upwards [hC, eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L hCL (hL : L < 1)
    have hpos : 0 < 1 - L := sub_pos.mpr hL
    calc
      (1 - L)⁻¹ * ‖(gramOp Atilde) x - iResNetPhi (f L) x‖
        ≤ (1 - L)⁻¹ * (C * ((1 - L) * ψ (1 - L))) :=
          mul_le_mul_of_nonneg_left hCL (inv_nonneg.mpr hpos.le)
      _ = C * ψ (1 - L) := by
          field_simp [hpos.ne']

/-- Under `HasLocalApproxProperty`, `(gramOp Atilde) x - iResNetPhi (f L) x → 0` as `L → 1⁻`. -/
theorem HasLocalApproxProperty.tendsto_gramOp_sub {Atilde : X →L[ℝ] Y} {f : ℝ → X → X}
    {ψ : ℝ → ℝ} {x : X} (happrox : HasLocalApproxProperty Atilde f ψ x) :
    Tendsto (fun L : ℝ ↦ (gramOp Atilde) x - iResNetPhi (f L) x) (𝓝[<] 1) (𝓝 0) := by
  have hlim : Tendsto (fun L : ℝ ↦ (1 - L) * ψ (1 - L)) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝[<] 1) (𝓝 0) := by
      have hc : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hsub.mul happrox.1.tendsto_sub_one_nhdsLT
  exact happrox.2.trans_tendsto hlim

/-- The approximation property set of points `x : X` satisfying `HasLocalApproxProperty Atilde`
for some index function `ψ`. -/
def approxPropertySet (Atilde : X →L[ℝ] Y) (f : ℝ → X → X) : Set X :=
  {x | ∃ ψ, HasLocalApproxProperty Atilde f ψ x}

/-- Definitional formula for `approxPropertySet`. -/
theorem approxPropertySet_def (Atilde : X →L[ℝ] Y) (f : ℝ → X → X) :
    approxPropertySet Atilde f = {x | ∃ ψ, HasLocalApproxProperty Atilde f ψ x} :=
  rfl

/-- Membership characterization for `approxPropertySet`. -/
@[simp]
theorem mem_approxPropertySet_iff {Atilde : X →L[ℝ] Y} {f : ℝ → X → X} {x : X} :
    x ∈ approxPropertySet Atilde f ↔ ∃ ψ, HasLocalApproxProperty Atilde f ψ x :=
  Iff.rfl

/-- If `f L x ∈ (ker Atilde)ᗮ` for all `x` eventually as `L → 1⁻`, then every point in
`approxPropertySet Atilde f` lies in `(ker Atilde)ᗮ` (the minimum-norm solution subspace). -/
theorem approxPropertySet_subset_orthogonal_ker_of_range (Atilde : X →L[ℝ] Y) (f : ℝ → X → X)
    (hf : ∀ᶠ L in 𝓝[<] 1, ∀ x, f L x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    approxPropertySet Atilde f ⊆ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
  intro x hx
  obtain ⟨ψ, happrox⟩ := mem_approxPropertySet_iff.mp hx
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro k hk
  have hAk : Atilde k = 0 := hk
  have hinner_ev :
      ∀ᶠ L in 𝓝[<] 1, |⟪k, x⟫_ℝ| ≤ ‖(gramOp Atilde) x - iResNetPhi (f L) x‖ * ‖k‖ := by
    filter_upwards [hf] with L hL
    have hk_orth : ⟪f L x, k⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (hL x) k hk
    have hgram_orth : ⟪(gramOp Atilde) x, k⟫_ℝ = 0 := by
      rw [gramOp_apply, adjoint_inner_left, hAk, inner_zero_right]
    have hdiff : ⟪(gramOp Atilde) x - iResNetPhi (f L) x, k⟫_ℝ = -⟪k, x⟫_ℝ := by
      rw [inner_sub_left, iResNetPhi_apply, inner_sub_left, hgram_orth, hk_orth, sub_zero,
        zero_sub, real_inner_comm]
    calc
      |⟪k, x⟫_ℝ| = |⟪(gramOp Atilde) x - iResNetPhi (f L) x, k⟫_ℝ| := by
          rw [hdiff, abs_neg]
      _ ≤ ‖(gramOp Atilde) x - iResNetPhi (f L) x‖ * ‖k‖ := abs_real_inner_le_norm _ _
  have hlim :
      Tendsto (fun L : ℝ ↦ ‖(gramOp Atilde) x - iResNetPhi (f L) x‖ * ‖k‖) (𝓝[<] 1) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using happrox.tendsto_gramOp_sub.norm.mul_const ‖k‖
  have hle : |⟪k, x⟫_ℝ| ≤ 0 := ge_of_tendsto hlim hinner_ev
  exact abs_nonpos_iff.mp hle

end LocalApproxProperty

/-! ### 4. Convergence, Convergence Rates, Linear Datasets, and Uniqueness -/

section Convergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem tendsto_nhdsLT_one_of_tendsto_nhdsGT {L : ℝ → ℝ}
    (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1) (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1)) :
    Tendsto L (𝓝[>] 0) (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨hL_lim, eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ (hL_mem δ hδ).2⟩

/-- Basic noise-plus-approximation error estimate for `iResNetReconstruct`. -/
theorem norm_iResNetReconstruct_sub_le (Atilde : X →L[ℝ] Y) {f : X → X} {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) (x : X) {yδ : Y} {δ : ℝ}
    (hy : ‖yδ - Atilde x‖ ≤ δ) :
    ‖iResNetReconstruct Atilde f hL hf yδ - x‖ ≤
      ‖Atilde‖ * δ / (1 - (L : ℝ)) +
        (1 - (L : ℝ))⁻¹ * ‖(gramOp Atilde) x - iResNetPhi f x‖ := by
  have hpos : (0 : ℝ) < 1 - (L : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hL)
  have hnoise :
      ‖iResNetReconstruct Atilde f hL hf yδ - iResNetReconstruct Atilde f hL hf (Atilde x)‖ ≤
        ‖Atilde‖ * δ / (1 - (L : ℝ)) := by
    calc
      ‖iResNetReconstruct Atilde f hL hf yδ - iResNetReconstruct Atilde f hL hf (Atilde x)‖
        ≤ ‖Atilde‖ / (1 - (L : ℝ)) * ‖yδ - Atilde x‖ :=
          norm_iResNetReconstruct_sub_apply_le Atilde hL hf yδ (Atilde x)
      _ ≤ ‖Atilde‖ / (1 - (L : ℝ)) * δ :=
          mul_le_mul_of_nonneg_left hy (div_nonneg (norm_nonneg Atilde) hpos.le)
      _ = ‖Atilde‖ * δ / (1 - (L : ℝ)) := by ring
  have happrox :
      ‖iResNetReconstruct Atilde f hL hf (Atilde x) - x‖ ≤
        (1 - (L : ℝ))⁻¹ * ‖(gramOp Atilde) x - iResNetPhi f x‖ := by
    have hsub :
        iResNetReconstruct Atilde f hL hf (Atilde x) - x =
          iResNetInv f hL hf ((gramOp Atilde) x) - iResNetInv f hL hf (iResNetPhi f x) := by
      rw [iResNetReconstruct_apply, ← gramOp_apply, iResNetInv_iResNetPhi]
    rw [hsub]
    exact norm_iResNetInv_sub_le hL hf ((gramOp Atilde) x) (iResNetPhi f x)
  calc
    ‖iResNetReconstruct Atilde f hL hf yδ - x‖
      ≤ ‖iResNetReconstruct Atilde f hL hf yδ - iResNetReconstruct Atilde f hL hf (Atilde x)‖ +
          ‖iResNetReconstruct Atilde f hL hf (Atilde x) - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖Atilde‖ * δ / (1 - (L : ℝ)) +
          (1 - (L : ℝ))⁻¹ * ‖(gramOp Atilde) x - iResNetPhi f x‖ :=
        add_le_add hnoise happrox

/-- Specialization of `norm_iResNetReconstruct_sub_le` under `‖Atilde‖ ≤ 1`. -/
theorem norm_iResNetReconstruct_sub_le_of_opNorm_le_one (Atilde : X →L[ℝ] Y)
    (hnorm : ‖Atilde‖ ≤ 1) {f : X → X} {L : ℝ≥0} (hL : L < 1) (hf : LipschitzWith L f)
    (x : X) {yδ : Y} {δ : ℝ} (hy : ‖yδ - Atilde x‖ ≤ δ) :
    ‖iResNetReconstruct Atilde f hL hf yδ - x‖ ≤
      δ / (1 - (L : ℝ)) + (1 - (L : ℝ))⁻¹ * ‖(gramOp Atilde) x - iResNetPhi f x‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hy
  have hpos : (0 : ℝ) < 1 - (L : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hL)
  refine (norm_iResNetReconstruct_sub_le Atilde hL hf x hy).trans ?_
  gcongr
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm hδ

/-- The local approximation property implies the weaker inverse-approximation condition
`‖iResNetInv (f L) _ _ ((gramOp Atilde) x) - x‖ → 0` as `L → 1⁻`. -/
theorem tendsto_iResNetInv_gram_of_hasLocalApproxProperty (Atilde : X →L[ℝ] Y) (f : ℝ → X → X)
    (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    {ψ : ℝ → ℝ} {x : X} (happrox : HasLocalApproxProperty Atilde f ψ x) :
    Tendsto
      (fun M ↦ if hM : M ∈ Set.Ico (0 : ℝ) 1 then
        iResNetInv (f M) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) ((gramOp Atilde) x)
      else x)
      (𝓝[<] 1) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    happrox.tendsto_norm_gramOp_sub_div
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with M hM
  rw [dite_eq_left hM]
  have hcoe : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal M hM.1
  calc
    ‖iResNetInv (f M) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) ((gramOp Atilde) x) - x‖
      = ‖iResNetInv (f M) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) ((gramOp Atilde) x) -
          iResNetInv (f M) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) (iResNetPhi (f M) x)‖ := by
        rw [iResNetInv_iResNetPhi]
    _ ≤ (1 - ((Real.toNNReal M : ℝ≥0) : ℝ))⁻¹ * ‖(gramOp Atilde) x - iResNetPhi (f M) x‖ :=
        norm_iResNetInv_sub_le (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) _ _
    _ = (1 - M)⁻¹ * ‖(gramOp Atilde) x - iResNetPhi (f M) x‖ := by rw [hcoe]

/-- Convergence of `iResNetReconstruct` under the weaker inverse-approximation condition
`iResNetInv (f M) _ _ ((gramOp Atilde) x†) → x†` as `M → 1⁻`. -/
theorem tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram (Atilde : X →L[ℝ] Y)
    {xdag : X} {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {f : ℝ → X → X} (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    (hweaker : Tendsto
      (fun M ↦ if hM : M ∈ Set.Ico (0 : ℝ) 1 then
        iResNetInv (f M) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip M hM) ((gramOp Atilde) xdag)
      else xdag)
      (𝓝[<] 1) (𝓝 xdag))
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (hf_lip (L δ) (hL_mem δ hδ)) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hL_lt := tendsto_nhdsLT_one_of_tendsto_nhdsGT hL_mem hL_lim
  have hnoise_lim : Tendsto (fun δ : ℝ ↦ ‖Atilde‖ * (δ / (1 - L δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hL_rate.const_mul ‖Atilde‖
  have hweaker_norm :
      Tendsto
        (fun δ ↦ ‖(if hM : L δ ∈ Set.Ico (0 : ℝ) 1 then
          iResNetInv (f (L δ)) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip (L δ) hM)
            ((gramOp Atilde) xdag)
        else xdag) - xdag‖)
        (𝓝[>] 0) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hweaker).comp hL_lt
  have hsum_lim :
      Tendsto
        (fun δ ↦ ‖Atilde‖ * (δ / (1 - L δ)) +
          ‖(if hM : L δ ∈ Set.Ico (0 : ℝ) 1 then
            iResNetInv (f (L δ)) (Real.toNNReal_lt_one.mpr hM.2) (hf_lip (L δ) hM)
              ((gramOp Atilde) xdag)
          else xdag) - xdag‖)
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hnoise_lim.add hweaker_norm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_
  have hLδ := hL_mem δ hδ
  rw [dite_eq_left hδ, dite_eq_left hLδ]
  have hcoe : ((Real.toNNReal (L δ) : ℝ≥0) : ℝ) = L δ := Real.coe_toNNReal (L δ) hLδ.1
  have hpos : (0 : ℝ) < 1 - L δ := sub_pos.mpr hLδ.2
  let hlt := Real.toNNReal_lt_one.mpr hLδ.2
  let recδ := iResNetReconstruct Atilde (f (L δ)) hlt (hf_lip (L δ) hLδ)
  have hnoise : ‖recδ (yd δ) - recδ y‖ ≤ ‖Atilde‖ * (δ / (1 - L δ)) := by
    calc
      ‖recδ (yd δ) - recδ y‖
        ≤ ‖Atilde‖ / (1 - ((Real.toNNReal (L δ) : ℝ≥0) : ℝ)) * ‖yd δ - y‖ :=
          norm_iResNetReconstruct_sub_apply_le Atilde hlt (hf_lip (L δ) hLδ) (yd δ) y
      _ ≤ ‖Atilde‖ / (1 - L δ) * δ := by
          rw [hcoe]
          exact mul_le_mul_of_nonneg_left (hyd δ hδ) (div_nonneg (norm_nonneg Atilde) hpos.le)
      _ = ‖Atilde‖ * (δ / (1 - L δ)) := by ring
  have hrec_y : recδ y = iResNetInv (f (L δ)) hlt (hf_lip (L δ) hLδ) ((gramOp Atilde) xdag) := by
    dsimp only [recδ]
    rw [iResNetReconstruct_apply, ← hx, gramOp_apply]
  calc
    ‖recδ (yd δ) - xdag‖
      ≤ ‖recδ (yd δ) - recδ y‖ + ‖recδ y - xdag‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖Atilde‖ * (δ / (1 - L δ)) + ‖recδ y - xdag‖ := add_le_add hnoise le_rfl
    _ = ‖Atilde‖ * (δ / (1 - L δ)) +
          ‖iResNetInv (f (L δ)) hlt (hf_lip (L δ) hLδ) ((gramOp Atilde) xdag) - xdag‖ := by
        rw [hrec_y]

/-- **Main Convergence Theorem**: for any bounded linear operator `Atilde : X →L[ℝ] Y`,
if `x†` solves `Atilde x† = y`, `‖yd δ - y‖ ≤ δ`, `f M` is `M`-Lipschitz for `M ∈ [0, 1)`,
`HasLocalApproxProperty Atilde f ψ x†` holds for some index function `ψ`, and `L : ℝ → ℝ`
satisfies `L δ ∈ [0, 1)`, `L δ → 1`, and `δ / (1 - L δ) → 0` as `δ → 0⁺`, then
`iResNetReconstruct Atilde (f (L δ)) _ _ (yd δ) → x†` as `δ → 0⁺`. -/
theorem tendsto_iResNetReconstruct_of_hasLocalApproxProperty (Atilde : X →L[ℝ] Y)
    {xdag : X} {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {f : ℝ → X → X} (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    {ψ : ℝ → ℝ} (happrox : HasLocalApproxProperty Atilde f ψ xdag)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (hf_lip (L δ) (hL_mem δ hδ)) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) :=
  tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram Atilde hx hyd hf_lip
    (tendsto_iResNetInv_gram_of_hasLocalApproxProperty Atilde f hf_lip happrox)
    hL_mem hL_lim hL_rate

/-- **Hölder Convergence Rate**: if `HasLocalApproxProperty Atilde` holds with index function
`ψ(t) = t ^ ε` (`0 < ε`) and the parameter choice satisfies `1 - L δ = Θ(δ ^ (1 / (1 + ε)))` as
`δ → 0⁺`, then the reconstruction error is `O(δ ^ (ε / (1 + ε)))` as `δ → 0⁺`. -/
theorem isBigO_iResNetReconstruct_rpow (Atilde : X →L[ℝ] Y)
    {xdag : X} {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {f : ℝ → X → X} (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    {ε : ℝ} (hε : 0 < ε)
    (happrox : HasLocalApproxProperty Atilde f (fun t : ℝ ↦ t ^ ε) xdag)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_theta : (fun δ : ℝ ↦ 1 - L δ) =Θ[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (1 / (1 + ε))) :
    (fun δ ↦
      (if hδ : 0 < δ then
        iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (hf_lip (L δ) (hL_mem δ hδ)) (yd δ)
      else xdag) - xdag) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (ε / (1 + ε)) := by
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hexp_pos : 0 < 1 / (1 + ε) := div_pos zero_lt_one h1ε_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Asymptotics.isBigO_iff'.mp hL_theta.1
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := Asymptotics.isBigO_iff'.mp hL_theta.2
  obtain ⟨_, C₃, hC₃_nonneg, hC₃⟩ :=
    (hasLocalApproxProperty_iff_exists_bound Atilde f (fun t : ℝ ↦ t ^ ε) xdag).mp happrox
  have hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have hsub_zero : Tendsto (fun δ : ℝ ↦ 1 - L δ) (𝓝[>] 0) (𝓝 0) := by
      have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (1 / (1 + ε))) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const hexp_pos.le).tendsto 0
        rw [Real.zero_rpow hexp_pos.ne'] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      exact hL_theta.1.trans_tendsto hrpow
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
  have hL_lt := tendsto_nhdsLT_one_of_tendsto_nhdsGT hL_mem hL_lim
  have hC₃_ev :
      ∀ᶠ δ in 𝓝[>] 0,
        ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖ ≤
          C₃ * ((1 - L δ) * (1 - L δ) ^ ε) :=
    hL_lt.eventually hC₃
  refine Asymptotics.IsBigO.of_bound (‖Atilde‖ * C₂ + C₃ * C₁ ^ ε) ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ, hC₁, hC₂, hC₃_ev] with
    δ (hδ : 0 < δ) h1 h2 h3
  have hLδ := hL_mem δ hδ
  have hpos_1L : 0 < 1 - L δ := sub_pos.mpr hLδ.2
  have hcoe : ((Real.toNNReal (L δ) : ℝ≥0) : ℝ) = L δ := Real.coe_toNNReal (L δ) hLδ.1
  have hrpow1_nonneg : 0 ≤ δ ^ (1 / (1 + ε)) := Real.rpow_nonneg hδ.le _
  have hrpow2_nonneg : 0 ≤ δ ^ (ε / (1 + ε)) := Real.rpow_nonneg hδ.le _
  simp only [Real.norm_eq_abs, abs_of_pos hpos_1L, abs_of_nonneg hrpow1_nonneg] at h1 h2
  have hterm1 : δ / (1 - L δ) ≤ C₂ * δ ^ (ε / (1 + ε)) := by
    have hdiv : δ ^ (1 / (1 + ε)) / (1 - L δ) ≤ C₂ := (div_le_iff₀ hpos_1L).mpr h2
    have hsub_exp : 1 - 1 / (1 + ε) = ε / (1 + ε) := by field_simp [h1ε_pos.ne']; ring
    have hrpow1_ne : δ ^ (1 / (1 + ε)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
    calc
      δ / (1 - L δ) = (δ / δ ^ (1 / (1 + ε))) * (δ ^ (1 / (1 + ε)) / (1 - L δ)) := by
          field_simp [hrpow1_ne]
      _ ≤ (δ / δ ^ (1 / (1 + ε))) * C₂ :=
          mul_le_mul_of_nonneg_left hdiv (div_nonneg hδ.le hrpow1_nonneg)
      _ = C₂ * δ ^ (ε / (1 + ε)) := by
          rw [mul_comm, ← hsub_exp, Real.rpow_sub hδ, Real.rpow_one]
  have hterm2 :
      (1 - L δ)⁻¹ * ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖ ≤
        C₃ * C₁ ^ ε * δ ^ (ε / (1 + ε)) := by
    have hpow_le : (1 - L δ) ^ ε ≤ (C₁ * δ ^ (1 / (1 + ε))) ^ ε :=
      Real.rpow_le_rpow hpos_1L.le h1 hε.le
    have hpow_eq : (C₁ * δ ^ (1 / (1 + ε))) ^ ε = C₁ ^ ε * δ ^ (ε / (1 + ε)) := by
      rw [Real.mul_rpow hC₁_pos.le hrpow1_nonneg, ← Real.rpow_mul hδ.le]
      congr 2; ring
    calc
      (1 - L δ)⁻¹ * ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖
        ≤ (1 - L δ)⁻¹ * (C₃ * ((1 - L δ) * (1 - L δ) ^ ε)) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hpos_1L.le)
      _ = C₃ * (1 - L δ) ^ ε := by field_simp [hpos_1L.ne']
      _ ≤ C₃ * (C₁ ^ ε * δ ^ (ε / (1 + ε))) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq) hC₃_nonneg
      _ = C₃ * C₁ ^ ε * δ ^ (ε / (1 + ε)) := by ring
  have hrec := norm_iResNetReconstruct_sub_le Atilde (Real.toNNReal_lt_one.mpr hLδ.2)
    (hf_lip (L δ) hLδ) xdag (hx ▸ hyd δ hδ)
  rw [hcoe] at hrec
  rw [dite_eq_left hδ, Real.norm_eq_abs, abs_of_nonneg hrpow2_nonneg]
  calc
    ‖iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr hLδ.2)
        (hf_lip (L δ) hLδ) (yd δ) - xdag‖
      ≤ ‖Atilde‖ * (δ / (1 - L δ)) +
          (1 - L δ)⁻¹ * ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖ := by
        simpa only [mul_div_assoc] using hrec
    _ ≤ ‖Atilde‖ * (C₂ * δ ^ (ε / (1 + ε))) + C₃ * C₁ ^ ε * δ ^ (ε / (1 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 (norm_nonneg Atilde)) hterm2
    _ = (‖Atilde‖ * C₂ + C₃ * C₁ ^ ε) * δ ^ (ε / (1 + ε)) := by ring

/-- Residual approximation bound for a linear residual network `iResNetPhi f` at a linear
combination `∑ i, t i • xData i` of dataset samples with noisy labels `yData i`. -/
theorem norm_gramOp_sub_linear_dataset_le {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (hf_lin : IsLinearMap ℝ (iResNetPhi f)) (xData : Fin N → X) (yData : Fin N → Y)
    {δ ζ : ℝ} (hy : ∀ i, ‖Atilde (xData i) - yData i‖ ≤ δ)
    (hpred : ∀ i, ‖iResNetPhi f (xData i) - Atilde.adjoint (yData i)‖ ≤ ζ)
    (t : Fin N → ℝ) :
    ‖(gramOp Atilde) (∑ i, t i • xData i) - iResNetPhi f (∑ i, t i • xData i)‖ ≤
      (∑ i, |t i|) * (‖Atilde‖ * δ + ζ) := by
  let φ : X →ₗ[ℝ] X := hf_lin.mk' (iResNetPhi f)
  have hsum_eq :
      (gramOp Atilde) (∑ i, t i • xData i) - iResNetPhi f (∑ i, t i • xData i) =
        ∑ i, t i • ((gramOp Atilde) (xData i) - iResNetPhi f (xData i)) := by
    have hφ : iResNetPhi f (∑ i, t i • xData i) = ∑ i, t i • iResNetPhi f (xData i) := by
      change φ (∑ i, t i • xData i) = ∑ i, t i • φ (xData i)
      simp only [map_sum, map_smul]
    rw [map_sum, hφ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_sub]
  rw [hsum_eq]
  calc
    ‖∑ i, t i • ((gramOp Atilde) (xData i) - iResNetPhi f (xData i))‖
      ≤ ∑ i, ‖t i • ((gramOp Atilde) (xData i) - iResNetPhi f (xData i))‖ := norm_sum_le _ _
    _ = ∑ i, |t i| * ‖(gramOp Atilde) (xData i) - iResNetPhi f (xData i)‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, |t i| * (‖Atilde‖ * δ + ζ) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg (t i))
        have h1 : ‖(gramOp Atilde) (xData i) - Atilde.adjoint (yData i)‖ ≤ ‖Atilde‖ * δ := by
          rw [gramOp_apply, ← map_sub]
          calc
            ‖Atilde.adjoint (Atilde (xData i) - yData i)‖
              ≤ ‖Atilde.adjoint‖ * ‖Atilde (xData i) - yData i‖ := Atilde.adjoint.le_opNorm _
            _ ≤ ‖Atilde‖ * δ := by
                rw [LinearIsometryEquiv.norm_map]
                exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg Atilde)
        have h2 : ‖Atilde.adjoint (yData i) - iResNetPhi f (xData i)‖ ≤ ζ := by
          rw [norm_sub_rev]; exact hpred i
        calc
          ‖(gramOp Atilde) (xData i) - iResNetPhi f (xData i)‖
            ≤ ‖(gramOp Atilde) (xData i) - Atilde.adjoint (yData i)‖ +
                ‖Atilde.adjoint (yData i) - iResNetPhi f (xData i)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖Atilde‖ * δ + ζ := add_le_add h1 h2
    _ = (∑ i, |t i|) * (‖Atilde‖ * δ + ζ) := (Finset.sum_mul _ _ _).symm

/-- Convergence of `iResNetReconstruct` for linear iResNets trained on noisy dataset samples
`(xData i, yData δ i)` when `xdag` lies in `span {xData i}` and both `δ / (1 - L δ) → 0` and
`(δ + ζ δ) / (1 - L δ) → 0` as `δ → 0⁺`. -/
theorem tendsto_iResNetReconstruct_of_linear_dataset {N : ℕ} (Atilde : X →L[ℝ] Y)
    (xData : Fin N → X) (yData : ℝ → Fin N → Y)
    (hyd_data : ∀ δ > 0, ∀ i, ‖Atilde (xData i) - yData δ i‖ ≤ δ)
    (t : Fin N → ℝ) {xdag : X} (hxdag : xdag = ∑ i, t i • xData i)
    {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {f : ℝ → X → X} (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    (hf_lin : ∀ M ∈ Set.Ico (0 : ℝ) 1, IsLinearMap ℝ (iResNetPhi (f M)))
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    {ζ : ℝ → ℝ}
    (hpred : ∀ δ > 0, ∀ i, ‖iResNetPhi (f (L δ)) (xData i) - Atilde.adjoint (yData δ i)‖ ≤ ζ δ)
    (hδ_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0))
    (hζ_rate : Tendsto (fun δ ↦ (δ + ζ δ) / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (hf_lip (L δ) (hL_mem δ hδ)) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let T : ℝ := ∑ i, |t i|
  have h1_lim : Tendsto (fun δ : ℝ ↦ ‖Atilde‖ * (δ / (1 - L δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hδ_rate.const_mul ‖Atilde‖
  have h2_lim :
      Tendsto (fun δ : ℝ ↦ T * ((‖Atilde‖ - 1) * (δ / (1 - L δ)) + (δ + ζ δ) / (1 - L δ)))
        (𝓝[>] 0) (𝓝 0) := by
    have hinner :
        Tendsto (fun δ : ℝ ↦ (‖Atilde‖ - 1) * (δ / (1 - L δ)) + (δ + ζ δ) / (1 - L δ))
          (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hδ_rate.const_mul (‖Atilde‖ - 1)).add hζ_rate
    simpa only [mul_zero] using hinner.const_mul T
  have hsum_lim :
      Tendsto (fun δ ↦
        ‖Atilde‖ * (δ / (1 - L δ)) +
          T * ((‖Atilde‖ - 1) * (δ / (1 - L δ)) + (δ + ζ δ) / (1 - L δ)))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h1_lim.add h2_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_
  have hLδ := hL_mem δ hδ
  have hcoe : ((Real.toNNReal (L δ) : ℝ≥0) : ℝ) = L δ := Real.coe_toNNReal (L δ) hLδ.1
  have hpos : (0 : ℝ) < 1 - L δ := sub_pos.mpr hLδ.2
  have hrec := norm_iResNetReconstruct_sub_le Atilde (Real.toNNReal_lt_one.mpr hLδ.2)
    (hf_lip (L δ) hLδ) xdag (hx ▸ hyd δ hδ)
  have hgram : ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖ ≤ T * (‖Atilde‖ * δ + ζ δ) := by
    rw [hxdag]
    exact norm_gramOp_sub_linear_dataset_le Atilde (f (L δ)) (hf_lin (L δ) hLδ) xData (yData δ)
      (hyd_data δ hδ) (hpred δ hδ) t
  have hid :
      (1 - L δ)⁻¹ * (T * (‖Atilde‖ * δ + ζ δ)) =
        T * ((‖Atilde‖ - 1) * (δ / (1 - L δ)) + (δ + ζ δ) / (1 - L δ)) := by
    field_simp [hpos.ne']; ring
  rw [dite_eq_left hδ]
  rw [hcoe] at hrec
  calc
    ‖iResNetReconstruct Atilde (f (L δ)) (Real.toNNReal_lt_one.mpr hLδ.2)
        (hf_lip (L δ) hLδ) (yd δ) - xdag‖
      ≤ ‖Atilde‖ * (δ / (1 - L δ)) +
          (1 - L δ)⁻¹ * ‖(gramOp Atilde) xdag - iResNetPhi (f (L δ)) xdag‖ := by
        simpa only [mul_div_assoc] using hrec
    _ ≤ ‖Atilde‖ * (δ / (1 - L δ)) + (1 - L δ)⁻¹ * (T * (‖Atilde‖ * δ + ζ δ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgram (inv_nonneg.mpr hpos.le)) _
    _ = ‖Atilde‖ * (δ / (1 - L δ)) +
          T * ((‖Atilde‖ - 1) * (δ / (1 - L δ)) + (δ + ζ δ) / (1 - L δ)) := by rw [hid]

/-- Uniqueness in the approximation property set: any two solutions
`x₁, x₂ ∈ approxPropertySet Atilde f` of `Atilde x₁ = Atilde x₂` coincide (`x₁ = x₂`). -/
theorem eq_of_mem_approxPropertySet (Atilde : X →L[ℝ] Y) {f : ℝ → X → X}
    (hf_lip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (f M))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ approxPropertySet Atilde f)
    (hx₂ : x₂ ∈ approxPropertySet Atilde f) (heq : Atilde x₁ = Atilde x₂) : x₁ = x₂ := by
  obtain ⟨ψ₁, h₁⟩ := mem_approxPropertySet_iff.mp hx₁
  obtain ⟨ψ₂, h₂⟩ := mem_approxPropertySet_iff.mp hx₂
  obtain ⟨hψ₁, C₁, hC₁, hb₁⟩ := (hasLocalApproxProperty_iff_exists_bound Atilde f ψ₁ x₁).mp h₁
  obtain ⟨hψ₂, C₂, hC₂, hb₂⟩ := (hasLocalApproxProperty_iff_exists_bound Atilde f ψ₂ x₂).mp h₂
  let ψ : ℝ → ℝ := fun t ↦ max (ψ₁ t) (ψ₂ t)
  have hψ : Real.IsIndexFunction ψ := hψ₁.max hψ₂
  have hgram : (gramOp Atilde) x₁ = (gramOp Atilde) x₂ := by
    rw [gramOp_apply, gramOp_apply, heq]
  have hbound : ∀ᶠ M in 𝓝[<] 1, ‖x₁ - x₂‖ ≤ (C₁ + C₂) * ψ (1 - M) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one, hb₁, hb₂] with M hM hM₁ hM₂
    have hpos : 0 < 1 - M := sub_pos.mpr hM.2
    have hsplit :
        x₁ - x₂ =
          (iResNetPhi (f M) x₁ - (gramOp Atilde) x₁) + (f M x₁ - f M x₂) +
            ((gramOp Atilde) x₂ - iResNetPhi (f M) x₂) := by
      rw [iResNetPhi_apply, iResNetPhi_apply, hgram]; abel
    have hlip : ‖f M x₁ - f M x₂‖ ≤ M * ‖x₁ - x₂‖ := by
      have hcoe : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal M hM.1
      simpa only [dist_eq_norm, hcoe] using (hf_lip M hM).dist_le_mul x₁ x₂
    have htri :
        ‖x₁ - x₂‖ ≤
          ‖(gramOp Atilde) x₁ - iResNetPhi (f M) x₁‖ + M * ‖x₁ - x₂‖ +
            ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖ := by
      calc
        ‖x₁ - x₂‖
          = ‖(iResNetPhi (f M) x₁ - (gramOp Atilde) x₁) + (f M x₁ - f M x₂) +
              ((gramOp Atilde) x₂ - iResNetPhi (f M) x₂)‖ := by rw [hsplit]
        _ ≤ ‖iResNetPhi (f M) x₁ - (gramOp Atilde) x₁‖ + ‖f M x₁ - f M x₂‖ +
              ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖ := by grw [norm_add_le, norm_add_le]
        _ ≤ ‖(gramOp Atilde) x₁ - iResNetPhi (f M) x₁‖ + M * ‖x₁ - x₂‖ +
              ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖ := by
            rw [norm_sub_rev (iResNetPhi (f M) x₁)]; gcongr
    have hmul :
        (1 - M) * ‖x₁ - x₂‖ ≤
          ‖(gramOp Atilde) x₁ - iResNetPhi (f M) x₁‖ +
            ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖ := by linarith
    have hmax :
        ‖(gramOp Atilde) x₁ - iResNetPhi (f M) x₁‖ +
            ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖ ≤
          (1 - M) * ((C₁ + C₂) * ψ (1 - M)) := by
      calc
        ‖(gramOp Atilde) x₁ - iResNetPhi (f M) x₁‖ +
            ‖(gramOp Atilde) x₂ - iResNetPhi (f M) x₂‖
          ≤ C₁ * ((1 - M) * ψ₁ (1 - M)) + C₂ * ((1 - M) * ψ₂ (1 - M)) := add_le_add hM₁ hM₂
        _ ≤ C₁ * ((1 - M) * ψ (1 - M)) + C₂ * ((1 - M) * ψ (1 - M)) := by
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = (1 - M) * ((C₁ + C₂) * ψ (1 - M)) := by ring
    exact le_of_mul_le_mul_left (hmul.trans hmax) hpos
  have hlim : Tendsto (fun M : ℝ ↦ (C₁ + C₂) * ψ (1 - M)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using hψ.tendsto_sub_one_nhdsLT.const_mul (C₁ + C₂)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim hbound))

end Convergence

/-! ### 5. Approximation Training Loss -/

section TrainingLoss

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Empirical approximation training loss
`N⁻¹ * ∑ i, ‖iResNetPhi f (xData i) - (gramOp Atilde) (xData i)‖ ^ 2` on a finite dataset
`xData : Fin N → X`. -/
noncomputable def approxTrainingLoss {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖iResNetPhi f (xData i) - (gramOp Atilde) (xData i)‖ ^ 2

/-- Definitional formula for `approxTrainingLoss`. -/
theorem approxTrainingLoss_def {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) :
    approxTrainingLoss Atilde f xData =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖iResNetPhi f (xData i) - (gramOp Atilde) (xData i)‖ ^ 2 :=
  rfl

/-- The empirical approximation training loss is always nonnegative. -/
theorem approxTrainingLoss_nonneg {N : ℕ} (Atilde : X →L[ℝ] Y) (f : X → X)
    (xData : Fin N → X) : 0 ≤ approxTrainingLoss Atilde f xData :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `N ≠ 0`, `approxTrainingLoss Atilde f xData = 0` holds if and only if
`iResNetPhi f (xData i) = (gramOp Atilde) (xData i)` for every training sample `i`. -/
theorem approxTrainingLoss_eq_zero_iff {N : ℕ} [NeZero N] (Atilde : X →L[ℝ] Y)
    (f : X → X) (xData : Fin N → X) :
    approxTrainingLoss Atilde f xData = 0 ↔
      ∀ i : Fin N, iResNetPhi f (xData i) = (gramOp Atilde) (xData i) := by
  have hN : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [approxTrainingLoss_def, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, forall_true_left]

end TrainingLoss

end Papers.arxiv_2306_01335
