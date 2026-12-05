module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Liu, Peng Luo, Yan Ke, Dang Qian, Zhang
   Minqing, Mu Dejun, "Hiding Functions within Functions: Steganography by Implicit Neural
   Representations", arXiv:2312.04743, https://arxiv.org/abs/2312.04743. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.StochasticGradientDescent
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2312_04743.Expansion
public import Papers.arxiv_2312_04743.INR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Masked Partial Optimization, End-to-End StegaINR Recovery, Zero BER, and Fidelity

This module formalizes the masked gradient descent training procedure, its exact equivalence to
projected online/stochastic gradient descent (`Cslib.MachineLearning.OnlineLearning.OCO.ogd` and
`Cslib.MachineLearning.sgd`), end-to-end lossless secret function recovery and message extraction,
zero parameter bit error rate (BER), smooth descent on the masked subspace, and the clean-vs-stego
fidelity comparison from Sections IV-A, V-C, V-D, V-E, VI-B-2, and VI-B-3 of
Liu–Luo–Ke–Dang–Zhang–Mu (`arXiv:2312.04743`).

## Main definitions

* `Papers.arxiv_2312_04743.ParamSpace`: Euclidean parameter space
  `EuclideanSpace ℝ M.ParameterIndex` of an MLP specification `M`.
* `Papers.arxiv_2312_04743.stegoFeasibleSet`: affine subspace of stego parameter vectors whose
  secret coordinates equal `θ`.
* `Papers.arxiv_2312_04743.stegoProj`: orthogonal coordinate projection onto
  `stegoFeasibleSet k θ`.
* `Papers.arxiv_2312_04743.maskGrad`, `maskedGDStep`, `maskedGD`, and `maskedSGD`:
  mask-based partial optimization `φ ← φ - v^k ⊙ η ∇_φ L_c` (Eq. (15), `main.tex:277`).
* `Papers.arxiv_2312_04743.stegoTrainGD` and `stegoTrainSGD`: end-to-end stego model training
  on `S.Parameters` (Eq. (6), `main.tex:169`).
* `Papers.arxiv_2312_04743.paramErrorRate` and `bitErrorRate`: parameter and bit error rates
  via `hammingDist` (Section VI-B-2, Table 1, `main.tex:353-375`).

## Main results

* `Papers.arxiv_2312_04743.isPythagoreanProjection_stegoProj`: `stegoProj k θ` is a
  `Cslib.MachineLearning.OnlineLearning.OCO.IsPythagoreanProjection` onto `stegoFeasibleSet k θ`.
* `Papers.arxiv_2312_04743.maskedGD_eq_ogd` and `maskedSGD_eq_sgd`: masked gradient descent
  (Eq. (15)) coincides iterate-for-iterate with projected OGD (`OCO.ogd`) and projected SGD
  (`Cslib.MachineLearning.sgd`) onto `stegoFeasibleSet k θ`.
* `Papers.arxiv_2312_04743.maskedGD_regret_le`: OGD regret bound for convex Lipschitz cover
  losses on the stego feasible set, obtained directly from `OCO.ogd_regret_le_fixed_of_norm_sub_le`.
* `Papers.arxiv_2312_04743.smooth_maskedGDStep_le`: descent lemma for `L`-smooth cover losses
  along the masked gradient direction `v^k ⊙ g`.
* `Papers.arxiv_2312_04743.recoverParams_stegoTrainGD`, `recoverParams_stegoTrainSGD`,
  `inrSample_recover_stegoTrainGD`, and `bitErrorRate_recover_stegoTrainGD`: exact lossless
  end-to-end secret function recovery, identical secret message extraction at every resolution,
  and `BER = 0` (Eqs. (4)–(8), (14)–(18), Table 1).
* `Papers.arxiv_2312_04743.sInf_cleanLoss_le_sInf_stegoLoss`: optimal clean-model loss is at
  most optimal stego-model loss (Section VI-B-3, `main.tex:378, 390`).
-/

public section

open Finset TauCeti.Neuromanifold Cslib.MachineLearning.OnlineLearning.OCO
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_04743

/-- Euclidean parameter space `ℝ^{N}` of an MLP specification `M`, indexed by
`M.ParameterIndex`. -/
abbrev ParamSpace {L : ℕ} (M : MLPSpec ℝ L) : Type :=
  EuclideanSpace ℝ M.ParameterIndex

/-- Convert structured affine parameters `M.Parameters` to a Euclidean vector in
`ParamSpace M`. -/
def toParamSpace {L : ℕ} (M : MLPSpec ℝ L) (φ : M.Parameters) : ParamSpace M :=
  WithLp.toLp 2 (M.parameterEquiv.symm φ)

/-- Convert a Euclidean vector in `ParamSpace M` back to structured affine parameters
`M.Parameters`. -/
def ofParamSpace {L : ℕ} (M : MLPSpec ℝ L) (v : ParamSpace M) : M.Parameters :=
  M.parameterEquiv v.ofLp

/-- Round-trip `ofParamSpace (toParamSpace φ) = φ`. -/
@[simp]
theorem ofParamSpace_toParamSpace {L : ℕ} (M : MLPSpec ℝ L) (φ : M.Parameters) :
    ofParamSpace M (toParamSpace M φ) = φ := by
  unfold ofParamSpace toParamSpace
  exact M.parameterEquiv.apply_symm_apply φ

/-- Round-trip `toParamSpace (ofParamSpace v) = v`. -/
@[simp]
theorem toParamSpace_ofParamSpace {L : ℕ} (M : MLPSpec ℝ L) (v : ParamSpace M) :
    toParamSpace M (ofParamSpace M v) = v := by
  unfold ofParamSpace toParamSpace
  ext p
  exact congrFun (M.parameterEquiv.symm_apply_apply v.ofLp) p

/-- Coordinate evaluation of `toParamSpace`. -/
@[simp]
theorem toParamSpace_apply {L : ℕ} (M : MLPSpec ℝ L) (φ : M.Parameters) (p : M.ParameterIndex) :
    (toParamSpace M φ).ofLp p = M.parameterEquiv.symm φ p := by
  rfl

section MaskedOptimization

variable {Ls Lc : ℕ} {A : MLPSpec ℝ Ls} {S : MLPSpec ℝ Lc}

/-- The affine feasible set of stego parameter vectors whose secret coordinates under key `k`
match `θ` (Section V-C, `main.tex:262`). -/
def stegoFeasibleSet (k : CardanKey A S) (θ : A.Parameters) : Set (ParamSpace S) :=
  { v | ∀ q : A.ParameterIndex, v.ofLp (k.paramEmb q) = A.parameterEquiv.symm θ q }

/-- Membership in `stegoFeasibleSet k θ` is equivalent to exact recovery `recoverParams k φ = θ`. -/
theorem mem_stegoFeasibleSet_iff_recoverParams (k : CardanKey A S) (θ : A.Parameters)
    (v : ParamSpace S) :
    v ∈ stegoFeasibleSet k θ ↔ k.recoverParams (ofParamSpace S v) = θ := by
  unfold stegoFeasibleSet ofParamSpace
  rw [Set.mem_ofPred_eq, k.recoverParams_eq_iff, Equiv.symm_apply_apply]

/-- Hiding `θ` inside any initialization `φ₀` produces a vector in `stegoFeasibleSet k θ`. -/
theorem toParamSpace_hideParams_mem (k : CardanKey A S) (θ : A.Parameters) (φ₀ : S.Parameters) :
    toParamSpace S (k.hideParams θ φ₀) ∈ stegoFeasibleSet k θ := by
  rw [mem_stegoFeasibleSet_iff_recoverParams, ofParamSpace_toParamSpace]
  exact k.recoverParams_hideParams θ φ₀

/-- The feasible stego parameter set is always nonempty. -/
theorem stegoFeasibleSet_nonempty (k : CardanKey A S) (θ : A.Parameters) :
    (stegoFeasibleSet k θ).Nonempty :=
  ⟨toParamSpace S (k.hideParams θ (ofParamSpace S 0)), toParamSpace_hideParams_mem k θ _⟩

/-- The feasible stego parameter set is convex (in fact an affine subspace). -/
theorem convex_stegoFeasibleSet (k : CardanKey A S) (θ : A.Parameters) :
    Convex ℝ (stegoFeasibleSet k θ) := by
  intro x hx y hy a b _ _ hab q
  have hxq := hx q
  have hyq := hy q
  change a * x.ofLp (k.paramEmb q) + b * y.ofLp (k.paramEmb q) = A.parameterEquiv.symm θ q
  rw [hxq, hyq, ← add_mul, hab, one_mul]

/-- Coordinatewise orthogonal projection onto `stegoFeasibleSet k θ`: overwrites secret
coordinates with `θ` and leaves all expanded coordinates unchanged. -/
noncomputable def stegoProj (k : CardanKey A S) (θ : A.Parameters) (v : ParamSpace S) :
    ParamSpace S :=
  toParamSpace S (k.hideParams θ (ofParamSpace S v))

/-- `stegoProj k θ` always lands in `stegoFeasibleSet k θ`. -/
theorem stegoProj_mem (k : CardanKey A S) (θ : A.Parameters) (v : ParamSpace S) :
    stegoProj k θ v ∈ stegoFeasibleSet k θ :=
  toParamSpace_hideParams_mem k θ (ofParamSpace S v)

/-- On secret coordinates, `stegoProj k θ v` equals `θ`. -/
@[simp]
theorem stegoProj_apply_paramEmb (k : CardanKey A S) (θ : A.Parameters) (v : ParamSpace S)
    (q : A.ParameterIndex) :
    (stegoProj k θ v).ofLp (k.paramEmb q) = A.parameterEquiv.symm θ q :=
  stegoProj_mem k θ v q

/-- On expanded coordinates, `stegoProj k θ v` preserves `v`. -/
theorem stegoProj_apply_of_not_mem (k : CardanKey A S) (θ : A.Parameters) (v : ParamSpace S)
    {p : S.ParameterIndex} (hp : p ∉ Set.range k.paramEmb) :
    (stegoProj k θ v).ofLp p = v.ofLp p := by
  unfold stegoProj toParamSpace ofParamSpace
  rw [WithLp.ofLp_toLp, k.hideParams_param_of_not_mem θ _ hp, Equiv.symm_apply_apply]

/-- `stegoProj k θ` is a Pythagorean projection onto `stegoFeasibleSet k θ`
(`Cslib.MachineLearning.OnlineLearning.OCO.IsPythagoreanProjection`). -/
theorem isPythagoreanProjection_stegoProj (k : CardanKey A S) (θ : A.Parameters) :
    IsPythagoreanProjection (stegoFeasibleSet k θ) (stegoProj k θ) := by
  classical
  refine ⟨stegoProj_mem k θ, fun y z hz ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  by_cases hp : p ∈ Set.range k.paramEmb
  · rcases hp with ⟨q, rfl⟩
    change ((stegoProj k θ y).ofLp (k.paramEmb q) - z.ofLp (k.paramEmb q)) ^ 2 ≤
      (y.ofLp (k.paramEmb q) - z.ofLp (k.paramEmb q)) ^ 2
    rw [stegoProj_apply_paramEmb, hz q, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · change ((stegoProj k θ y).ofLp p - z.ofLp p) ^ 2 ≤ (y.ofLp p - z.ofLp p) ^ 2
    rw [stegoProj_apply_of_not_mem k θ y hp]

/-- Hadamard masking `v^k ⊙ g` of a parameter gradient `g` using the binary mask `v^k` from
Eq. (14) (`main.tex:265-277`). -/
def maskGrad (k : CardanKey A S) (g : ParamSpace S) : ParamSpace S :=
  WithLp.toLp 2 (fun p ↦ k.maskVec p * g.ofLp p)

/-- Coordinate evaluation of `maskGrad`. -/
@[simp]
theorem maskGrad_apply (k : CardanKey A S) (g : ParamSpace S) (p : S.ParameterIndex) :
    (maskGrad k g).ofLp p = k.maskVec p * g.ofLp p := by
  rfl

/-- Because `v^k` is a `0`/`1` coordinate projection, `⟪g, v^k ⊙ g⟫ = ‖v^k ⊙ g‖₂²`. -/
theorem inner_maskGrad_self (k : CardanKey A S) (g : ParamSpace S) :
    ⟪g, maskGrad k g⟫ = ‖maskGrad k g‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, maskGrad_apply, Real.norm_eq_abs, sq_abs]
  have hid := k.maskVec_mul_self p
  calc
    k.maskVec p * g.ofLp p * g.ofLp p = (k.maskVec p * k.maskVec p) * (g.ofLp p * g.ofLp p) := by
      rw [hid]; ring
    _ = (k.maskVec p * g.ofLp p) ^ 2 := by ring

/-- One step of masked gradient descent `φ - v^k ⊙ (η g)` (Eq. (15), `main.tex:277`). -/
def maskedGDStep (k : CardanKey A S) (η : ℝ) (g : ParamSpace S) (φ : ParamSpace S) :
    ParamSpace S :=
  φ - η • maskGrad k g

/-- Coordinate evaluation of one masked gradient descent step (Eq. (15)). -/
theorem maskedGDStep_apply (k : CardanKey A S) (η : ℝ) (g φ : ParamSpace S)
    (p : S.ParameterIndex) :
    (maskedGDStep k η g φ).ofLp p = φ.ofLp p - k.maskVec p * (η * g.ofLp p) := by
  unfold maskedGDStep
  change φ.ofLp p - η * (k.maskVec p * g.ofLp p) = φ.ofLp p - k.maskVec p * (η * g.ofLp p)
  ring

/-- On any feasible stego vector `φ ∈ stegoFeasibleSet k θ`, one step of masked gradient descent
(Eq. (15)) equals one step of projected gradient descent onto `stegoFeasibleSet k θ`. -/
theorem maskedGDStep_eq_stegoProj (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters)
    {φ : ParamSpace S} (hφ : φ ∈ stegoFeasibleSet k θ) (η : ℝ) (g : ParamSpace S) :
    maskedGDStep k η g φ = stegoProj k θ (φ - η • g) := by
  ext p
  rw [maskedGDStep_apply]
  by_cases hp : p ∈ Set.range k.paramEmb
  · rcases hp with ⟨q, rfl⟩
    rw [k.maskVec_paramEmb hpos q, zero_mul, sub_zero, hφ q, stegoProj_apply_paramEmb]
  · rw [k.maskVec_of_not_mem_range hpos hp, one_mul, stegoProj_apply_of_not_mem k θ _ hp]
    rfl

/-- Iterated masked gradient descent `φ_{t+1} = φ_t - v^k ⊙ η_t grad_t(φ_t)`
(Eq. (15), `main.tex:277`). -/
def maskedGD (k : CardanKey A S) (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S)
    (φ₀ : ParamSpace S) : ℕ → ParamSpace S
  | 0 => φ₀
  | t + 1 => maskedGDStep k (η t) (grad t (maskedGD k η grad φ₀ t)) (maskedGD k η grad φ₀ t)

/-- Zeroth iterate of `maskedGD` is `φ₀`. -/
@[simp]
theorem maskedGD_zero (k : CardanKey A S) (η : ℕ → ℝ)
    (grad : ℕ → ParamSpace S → ParamSpace S) (φ₀ : ParamSpace S) :
    maskedGD k η grad φ₀ 0 = φ₀ := by
  rfl

/-- Step recurrence of `maskedGD`. -/
theorem maskedGD_succ (k : CardanKey A S) (η : ℕ → ℝ)
    (grad : ℕ → ParamSpace S → ParamSpace S) (φ₀ : ParamSpace S) (t : ℕ) :
    maskedGD k η grad φ₀ (t + 1) =
      maskedGDStep k (η t) (grad t (maskedGD k η grad φ₀ t)) (maskedGD k η grad φ₀ t) := by
  rfl

/-- Iterated masked stochastic gradient descent on a sample `sample : Fin T → Z`
(Section V-C & VI-A, `main.tex:277, 319, 321`). -/
def maskedSGD {T : ℕ} {Z : Type*} (k : CardanKey A S) (η : ℕ → ℝ)
    (g : ParamSpace S → Z → ParamSpace S) (φ₀ : ParamSpace S) (sample : Fin T → Z) :
    ℕ → ParamSpace S :=
  maskedGD k η (fun t x ↦ if h : t < T then g x (sample ⟨t, h⟩) else 0) φ₀

/-- Masked gradient descent (Eq. (15)) coincides iterate-for-iterate with projected online
gradient descent (`Cslib.MachineLearning.OnlineLearning.OCO.ogd`) onto
`stegoFeasibleSet k θ`. -/
theorem maskedGD_eq_ogd (k : CardanKey A S) (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc)
    (θ : A.Parameters) (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S)
    {φ₀ : ParamSpace S} (hφ₀ : φ₀ ∈ stegoFeasibleSet k θ) (t : ℕ) :
    maskedGD k η grad φ₀ t = ogd (stegoProj k θ) η grad φ₀ t := by
  induction t with
  | zero => rw [maskedGD_zero, ogd_zero]
  | succ t ih =>
    rw [maskedGD_succ, ogd_succ, ih]
    exact maskedGDStep_eq_stegoProj k hpos θ
      (ogd_mem (isPythagoreanProjection_stegoProj k θ) hφ₀ t) (η t) _

/-- Masked stochastic gradient descent coincides iterate-for-iterate with projected SGD
(`Cslib.MachineLearning.sgd`) onto `stegoFeasibleSet k θ`. -/
theorem maskedSGD_eq_sgd {T : ℕ} {Z : Type*} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (η : ℕ → ℝ)
    (g : ParamSpace S → Z → ParamSpace S) {φ₀ : ParamSpace S}
    (hφ₀ : φ₀ ∈ stegoFeasibleSet k θ) (sample : Fin T → Z) (t : ℕ) :
    maskedSGD k η g φ₀ sample t =
      Cslib.MachineLearning.sgd (stegoProj k θ) η g φ₀ sample t := by
  unfold maskedSGD
  rw [Cslib.MachineLearning.sgd_def]
  exact maskedGD_eq_ogd k hpos θ η _ hφ₀ t

/-- Every iterate of masked gradient descent preserves the secret parameters `θ`
(`main.tex:262, 284`). -/
theorem maskedGD_mem_stegoFeasibleSet (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (η : ℕ → ℝ)
    (grad : ℕ → ParamSpace S → ParamSpace S) {φ₀ : ParamSpace S}
    (hφ₀ : φ₀ ∈ stegoFeasibleSet k θ) (t : ℕ) :
    maskedGD k η grad φ₀ t ∈ stegoFeasibleSet k θ := by
  rw [maskedGD_eq_ogd k hpos θ η grad hφ₀ t]
  exact ogd_mem (isPythagoreanProjection_stegoProj k θ) hφ₀ t

/-- Every iterate of masked stochastic gradient descent preserves the secret parameters `θ`. -/
theorem maskedSGD_mem_stegoFeasibleSet {T : ℕ} {Z : Type*} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (η : ℕ → ℝ)
    (g : ParamSpace S → Z → ParamSpace S) {φ₀ : ParamSpace S}
    (hφ₀ : φ₀ ∈ stegoFeasibleSet k θ) (sample : Fin T → Z) (t : ℕ) :
    maskedSGD k η g φ₀ sample t ∈ stegoFeasibleSet k θ := by
  rw [maskedSGD_eq_sgd k hpos θ η g hφ₀ sample t]
  exact Cslib.MachineLearning.sgd_mem (isPythagoreanProjection_stegoProj k θ) η g hφ₀ sample t

/-- Regret guarantee for masked gradient descent on convex Lipschitz cover losses, deduced
directly from `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_fixed_of_norm_sub_le`. -/
theorem maskedGD_regret_le (k : CardanKey A S) (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc)
    (θ : A.Parameters) {f : ℕ → ParamSpace S → ℝ}
    {grad : ℕ → ParamSpace S → ParamSpace S} {φ₀ u : ParamSpace S}
    (hφ₀ : φ₀ ∈ stegoFeasibleSet k θ) (hu : u ∈ stegoFeasibleSet k θ)
    {B G : ℝ} (hB0 : 0 < B) (hG0 : 0 < G)
    (hG : ∀ t, ∀ x ∈ stegoFeasibleSet k θ, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ stegoFeasibleSet k θ, ∀ y ∈ stegoFeasibleSet k θ,
      f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    (hφ₀u : ‖φ₀ - u‖ ≤ B) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T,
        (f t (maskedGD k (fun _ ↦ B / (G * Real.sqrt T)) grad φ₀ t) - f t u) ≤
      G * B * Real.sqrt T := by
  have hsum :
      ∑ t ∈ range T,
          (f t (maskedGD k (fun _ ↦ B / (G * Real.sqrt T)) grad φ₀ t) - f t u) =
        ∑ t ∈ range T,
          (f t (ogd (stegoProj k θ) (fun _ ↦ B / (G * Real.sqrt T)) grad φ₀ t) - f t u) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [maskedGD_eq_ogd k hpos θ _ grad hφ₀ t]
  rw [hsum]
  exact ogd_regret_le_fixed_of_norm_sub_le (isPythagoreanProjection_stegoProj k θ) hφ₀
    hB0 hG0 hG hsub hu hφ₀u hT

/-- Masked Subspace Descent Lemma: if a cover loss `L_c` satisfies the `L`-smoothness quadratic
upper bound at `φ` with gradient `g`, then one masked gradient descent step (Eq. (15)) satisfies
`L_c(φ - v^k ⊙ η g) ≤ L_c(φ) - η (1 - L η / 2) ‖v^k ⊙ g‖₂²`. -/
theorem smooth_maskedGDStep_le (k : CardanKey A S) (Lc_loss : ParamSpace S → ℝ)
    {φ g : ParamSpace S} {L_lip η : ℝ}
    (hsmooth : Lc_loss (maskedGDStep k η g φ) ≤
      Lc_loss φ + ⟪g, maskedGDStep k η g φ - φ⟫ +
        (L_lip / 2) * ‖maskedGDStep k η g φ - φ‖ ^ 2) :
    Lc_loss (maskedGDStep k η g φ) ≤
      Lc_loss φ - η * (1 - L_lip * η / 2) * ‖maskGrad k g‖ ^ 2 := by
  have hdiff : maskedGDStep k η g φ - φ = -(η • maskGrad k g) := by
    unfold maskedGDStep
    abel
  rw [hdiff, inner_neg_right, inner_smul_right, inner_maskGrad_self,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsmooth
  linarith

/-- For an `L`-smooth cover loss and step size `0 ≤ η` with `L η ≤ 2`, every masked gradient
descent step (Eq. (15)) is non-increasing in the cover loss. -/
theorem smooth_maskedGDStep_monotone (k : CardanKey A S) (Lc_loss : ParamSpace S → ℝ)
    {φ g : ParamSpace S} {L_lip η : ℝ} (hη : 0 ≤ η) (hstep : L_lip * η ≤ 2)
    (hsmooth : Lc_loss (maskedGDStep k η g φ) ≤
      Lc_loss φ + ⟪g, maskedGDStep k η g φ - φ⟫ +
        (L_lip / 2) * ‖maskedGDStep k η g φ - φ‖ ^ 2) :
    Lc_loss (maskedGDStep k η g φ) ≤ Lc_loss φ := by
  have hdec := smooth_maskedGDStep_le k Lc_loss hsmooth
  have hterm : 0 ≤ η * (1 - L_lip * η / 2) * ‖maskGrad k g‖ ^ 2 := by
    have h1 : 0 ≤ 1 - L_lip * η / 2 := by linarith
    positivity
  linarith

/-! ### End-to-End StegaINR Training, Recovery, Extraction, and Zero BER -/

/-- End-to-end stego parameter training (`INR_p(c, f_φ)`, Eq. (6), `main.tex:169`) by `T` steps
of masked gradient descent (Eq. (15), `main.tex:277`). -/
def stegoTrainGD (k : CardanKey A S) (η : ℕ → ℝ)
    (grad : ℕ → ParamSpace S → ParamSpace S) (φ₀ : S.Parameters) (T : ℕ) : S.Parameters :=
  ofParamSpace S (maskedGD k η grad (toParamSpace S φ₀) T)

/-- In `ParamSpace S`, `stegoTrainGD` equals `T` iterates of `maskedGD`. -/
@[simp]
theorem toParamSpace_stegoTrainGD (k : CardanKey A S) (η : ℕ → ℝ)
    (grad : ℕ → ParamSpace S → ParamSpace S) (φ₀ : S.Parameters) (T : ℕ) :
    toParamSpace S (stegoTrainGD k η grad φ₀ T) =
      maskedGD k η grad (toParamSpace S φ₀) T := by
  unfold stegoTrainGD
  exact toParamSpace_ofParamSpace S _

/-- End-to-end stego parameter training by `T` steps of masked stochastic gradient descent
(Section VI-A, `main.tex:319, 321`). -/
def stegoTrainSGD {M : ℕ} {Z : Type*} (k : CardanKey A S) (η : ℕ → ℝ)
    (g : ParamSpace S → Z → ParamSpace S) (φ₀ : S.Parameters) (sample : Fin M → Z)
    (T : ℕ) : S.Parameters :=
  ofParamSpace S (maskedSGD k η g (toParamSpace S φ₀) sample T)

/-- **End-to-End Lossless Secret Function Recovery (GD)**: for every secret MLP `θ`, every
valid Cardan-grille key `k` (horizontal, vertical, or mixed), every background initialization
`φ₀`, every learning-rate schedule `η`, every gradient sequence `grad`, and any number of
training steps `T`, `Recover(Train_T(Hide(θ, φ₀, k)), k) = θ`
(Eqs. (5)–(7), (14)–(16), `main.tex:284`). -/
theorem recoverParams_stegoTrainGD (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ) :
    k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T) = θ := by
  unfold stegoTrainGD
  rw [← mem_stegoFeasibleSet_iff_recoverParams]
  exact maskedGD_mem_stegoFeasibleSet k hpos θ η grad (toParamSpace_hideParams_mem k θ φ₀) T

/-- **End-to-End Lossless Secret Function Recovery (SGD)**: exact lossless recovery holds after
any number of masked SGD steps on any cover sample. -/
theorem recoverParams_stegoTrainSGD {M : ℕ} {Z : Type*} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (g : ParamSpace S → Z → ParamSpace S) (sample : Fin M → Z) (T : ℕ) :
    k.recoverParams (stegoTrainSGD k η g (k.hideParams θ φ₀) sample T) = θ := by
  unfold stegoTrainSGD
  rw [← mem_stegoFeasibleSet_iff_recoverParams]
  exact maskedSGD_mem_stegoFeasibleSet k hpos θ η g (toParamSpace_hideParams_mem k θ φ₀) sample T

/-- **End-to-End Lossless Secret Message Extraction (Eqs. (4)–(8), (18))**: sampling the
recovered secret function on any finite coordinate set `{x_i}_{i=1}^n` (of arbitrary resolution
`n`) produces the exact same outputs as the original secret function `f_θ^m`
(`main.tex:181, 308`). -/
theorem inrSample_recover_stegoTrainGD {n : ℕ} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ)
    (coords : Fin n → Fin (A.width 0) → ℝ) :
    inrSample A (k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) coords =
      inrSample A θ coords :=
  inrSample_congr A (recoverParams_stegoTrainGD k hpos θ φ₀ η grad T) coords

/-- **End-to-End Lossless RFF Secret Message Extraction**: identical extraction holds when inputs
are encoded via Random Fourier Features `γ_B` (Eq. (3), Eq. (18), `main.tex:151, 308`). -/
theorem inrSampleRFF_recover_stegoTrainGD {m d n : ℕ} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (h₀ : A.width 0 = 2 * m)
    (B : Matrix (Fin m) (Fin d) ℝ) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ)
    (coords : Fin n → Fin d → ℝ) :
    inrSampleRFF A h₀ B (k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) coords =
      inrSampleRFF A h₀ B θ coords :=
  inrSampleRFF_congr A h₀ B (recoverParams_stegoTrainGD k hpos θ φ₀ η grad T) coords

/-- Coordinatewise parameter error rate between two parameter tuples of `A`, defined via
Mathlib's `hammingDist`. -/
noncomputable def paramErrorRate (A : MLPSpec ℝ Ls) (θ₁ θ₂ : A.Parameters) : ℝ :=
  (hammingDist (A.parameterEquiv.symm θ₁) (A.parameterEquiv.symm θ₂) : ℝ) / (paramCount A : ℝ)

/-- Bit Error Rate (BER) between two parameter tuples of `A` under any `b`-bit per-parameter
binary representation `enc : ℝ → Fin b → Bool` (Section VI-B-2, Table 1, `main.tex:353-375`). -/
noncomputable def bitErrorRate {b : ℕ} (enc : ℝ → Fin b → Bool) (A : MLPSpec ℝ Ls)
    (θ₁ θ₂ : A.Parameters) : ℝ :=
  (hammingDist
    (fun p : A.ParameterIndex × Fin b ↦ enc (A.parameterEquiv.symm θ₁ p.1) p.2)
    (fun p : A.ParameterIndex × Fin b ↦ enc (A.parameterEquiv.symm θ₂ p.1) p.2) : ℝ) /
      ((paramCount A * b : ℕ) : ℝ)

/-- Parameter error rate is nonnegative. -/
theorem paramErrorRate_nonneg (A : MLPSpec ℝ Ls) (θ₁ θ₂ : A.Parameters) :
    0 ≤ paramErrorRate A θ₁ θ₂ := by
  unfold paramErrorRate
  positivity

/-- Parameter error rate is at most `1`. -/
theorem paramErrorRate_le_one (A : MLPSpec ℝ Ls) (θ₁ θ₂ : A.Parameters) :
    paramErrorRate A θ₁ θ₂ ≤ 1 := by
  unfold paramErrorRate
  rw [paramCount_eq_sum, ← A.card_parameterIndex]
  rcases Nat.eq_zero_or_pos (Fintype.card A.ParameterIndex) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast hammingDist_le_card_fintype

/-- **Zero Parameter Error Rate**: after arbitrary masked gradient descent training, the
parameter error rate between `θ` and the recovered secret model is identically `0`. -/
theorem paramErrorRate_recover_stegoTrainGD (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ) :
    paramErrorRate A θ (k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) = 0 := by
  rw [recoverParams_stegoTrainGD k hpos θ φ₀ η grad T]
  unfold paramErrorRate
  simp

/-- **Zero Bit Error Rate (Table 1, `main.tex:353-375`)**: for every bit-width `b` and every
bit-level serialization `enc : ℝ → Fin b → Bool`, the BER between the original secret model `θ`
and the recovered secret model after arbitrary masked gradient descent training is `0`. -/
theorem bitErrorRate_recover_stegoTrainGD {b : ℕ} (enc : ℝ → Fin b → Bool) (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ) :
    bitErrorRate enc A θ (k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) = 0 := by
  rw [recoverParams_stegoTrainGD k hpos θ φ₀ η grad T]
  unfold bitErrorRate
  simp

/-- **Zero Bit Error Rate under SGD**: identical `BER = 0` holds after arbitrary masked SGD
training. -/
theorem bitErrorRate_recover_stegoTrainSGD {b M : ℕ} {Z : Type*} (enc : ℝ → Fin b → Bool)
    (k : CardanKey A S) (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters)
    (φ₀ : S.Parameters) (η : ℕ → ℝ) (g : ParamSpace S → Z → ParamSpace S)
    (sample : Fin M → Z) (T : ℕ) :
    bitErrorRate enc A θ
      (k.recoverParams (stegoTrainSGD k η g (k.hideParams θ φ₀) sample T)) = 0 := by
  rw [recoverParams_stegoTrainSGD k hpos θ φ₀ η g sample T]
  unfold bitErrorRate
  simp

/-! ### Clean vs. Stego Cover Fidelity Inequality (Section VI-B-3, `main.tex:378, 390`) -/

/-- **Clean vs. Stego Optimal Loss Comparison (Section VI-B-3, `main.tex:378, 390`)**: fixing
the secret parameters `θ` restricts the feasible parameter domain of the stego network `S` to a
nonempty subset of the unconstrained clean parameter space of `S`, so the infimal clean loss is
at most the infimal stego loss. -/
theorem sInf_cleanLoss_le_sInf_stegoLoss (k : CardanKey A S) (θ : A.Parameters)
    (loss : S.Parameters → ℝ) (hbdd : BddBelow (loss '' Set.univ)) :
    sInf (loss '' Set.univ) ≤ sInf (loss '' { φ : S.Parameters | k.recoverParams φ = θ }) := by
  refine csInf_le_csInf hbdd ?_ ?_
  · exact ⟨loss (k.hideParams θ (ofParamSpace S 0)), k.hideParams θ (ofParamSpace S 0),
      k.recoverParams_hideParams θ _, rfl⟩
  · exact Set.image_mono (Set.subset_univ _)

/-- Any trained stego model achieves cover squared-error loss at least the infimal clean-model
cover squared-error loss on the same architecture `S` (Eq. (2), Section VI-B-3). -/
theorem sInf_cleanCoverLoss_le_stegoCoverLoss {n : ℕ} (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (θ : A.Parameters) (φ₀ : S.Parameters)
    (η : ℕ → ℝ) (grad : ℕ → ParamSpace S → ParamSpace S) (T : ℕ)
    (cover : CoordinateDataset (S.width 0) (S.width (Fin.last Lc)) n) :
    sInf ((fun φ : S.Parameters ↦ squaredErrorLoss (S.realize φ) cover) '' Set.univ) ≤
      squaredErrorLoss (S.realize (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) cover := by
  have hbdd :
      BddBelow ((fun φ : S.Parameters ↦ squaredErrorLoss (S.realize φ) cover) '' Set.univ) :=
    ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact squaredErrorLoss_nonneg (S.realize φ) cover⟩
  have hmem :
      squaredErrorLoss (S.realize (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) cover ∈
        (fun φ : S.Parameters ↦ squaredErrorLoss (S.realize φ) cover) ''
          { φ : S.Parameters | k.recoverParams φ = θ } :=
    ⟨stegoTrainGD k η grad (k.hideParams θ φ₀) T,
      recoverParams_stegoTrainGD k hpos θ φ₀ η grad T, rfl⟩
  exact (sInf_cleanLoss_le_sInf_stegoLoss k θ _ hbdd).trans
    (csInf_le (hbdd.mono (Set.image_mono (Set.subset_univ _))) hmem)

end MaskedOptimization

end Papers.arxiv_2312_04743
