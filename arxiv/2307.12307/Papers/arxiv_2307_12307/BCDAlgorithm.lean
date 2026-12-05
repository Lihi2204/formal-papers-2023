module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.WMMSEProblem
public import PaperLib.Optimization.Nonconvex.WMMSE.HermitianForms

/-!
# Block Coordinate Descent Algorithm and Problem (P4)

Formalization of the block coordinate descent (BCD) auxiliary parameter condensation, reformulated
problem `(P4)`, equivalence with `(P3)`, convexity and minimizer existence for `(P4.1)`–`(P4.3)`,
and monotone objective convergence of Algorithm 1 from `arXiv:2307.12307v1` (Section III.C, Eqs.
(20a)–(23)).

## Main declarations

- **Instances**: `AddCommGroup`, `Module ℝ`, `ContinuousAdd`, `ContinuousSMul ℝ` on
  `PowerAllocation K`, `RISPrecoder N K`, `CommonRateAllocation K`.
- **BCD coefficients (Eqs. (20a)–(20d))**: `BCDStreamCoeffs`, `BCDCoeffs`, `computeBCDStreamCoeffs`,
  `computeBCDStreamCoeffs_def`, `computeBCDCoeffs`, `computeBCDCoeffs_def`,
  `posSemidef_psiBar_common`, `posSemidef_psiBar_priv`, `tBar_nonneg_common`, `tBar_nonneg_priv`,
  `mmse_thetaBar_common_inner_nonneg`, `mmse_thetaBar_priv_inner_nonneg`.
- **Problem `(P4)` & equivalence with `(P3)` (Eqs. (21a)–(21d))**: `hermitianQuad`,
  `hermitianQuad_def`, `lambdaTerm`, `lambdaTerm_def`, `muCommonTerm`, `muCommonTerm_def`,
  `muPrivateTerm`, `muPrivateTerm_def`, `p4CommonLHS`, `p4CommonLHS_def`, `p4PrivateLHS`,
  `p4PrivateLHS_def`, `IsP4Feasible`, `isP4Feasible_def`, `isP4Feasible_iff`, `p4Objective`,
  `p4Objective_def`, `p4CommonLHS_eq_saaCommonWMSE`, `p4PrivateLHS_eq_saaPrivateWMSE`,
  `isP4Feasible_iff_isP3Feasible`, `p4Objective_eq_p3Objective`.
- **Subproblems `(P4.1)`–`(P4.3)`**: `convexOn_p4Objective_in_p`, `convex_p4Feasible_in_p`,
  `exists_p4_step_p_minimizer`, `convexOn_p4Objective_in_F`, `convex_p4Feasible_in_F`,
  `exists_p4_step_F_minimizer`, `convexOn_p4Objective_in_c`, `convex_p4Feasible_in_c`,
  `exists_p4_step_c_minimizer`.
- **Algorithm 1 convergence (Eqs. (22a)–(23))**: `exists_innerBCD_step`, `IsAlgorithm1Step`,
  `isAlgorithm1Step_def`, `isAlgorithm1Step_iff`, `IsAlgorithm1Seq`, `isAlgorithm1Seq_def`,
  `isAlgorithm1Seq_iff`, `algorithm1_step_p3_feasible`, `algorithm1_step_antitone`,
  `algorithm1_antitone`, `algorithm1_tendsto`, `exists_algorithm1Seq`,
  `exists_nondegenerate_bcd_step`.

## Source correspondence

- `arXiv:2307.12307v1`, Sec. III.C, Eqs. (20a)–(20d): `BCDStreamCoeffs`, `BCDCoeffs`,
  `computeBCDStreamCoeffs`, `computeBCDCoeffs`.
- `arXiv:2307.12307v1`, Sec. III.C, Eqs. (21a)–(21d) (`(P4)`): `hermitianQuad`, `lambdaTerm`,
  `muCommonTerm`, `muPrivateTerm`, `p4CommonLHS`, `p4PrivateLHS`, `IsP4Feasible`, `p4Objective`,
  `p4CommonLHS_eq_saaCommonWMSE`, `p4PrivateLHS_eq_saaPrivateWMSE`,
  `isP4Feasible_iff_isP3Feasible`, `p4Objective_eq_p3Objective`.
- `arXiv:2307.12307v1`, Sec. III.C, `(P4.1)`–`(P4.3)`: `convexOn_p4Objective_in_p`,
  `convex_p4Feasible_in_p`, `exists_p4_step_p_minimizer`, `convexOn_p4Objective_in_F`,
  `convex_p4Feasible_in_F`, `exists_p4_step_F_minimizer`, `convexOn_p4Objective_in_c`,
  `convex_p4Feasible_in_c`, `exists_p4_step_c_minimizer`.
- `arXiv:2307.12307v1`, Sec. III.C, Algorithm 1 & Eqs. (22a)–(23): `exists_innerBCD_step`,
  `IsAlgorithm1Step`, `IsAlgorithm1Seq`, `algorithm1_step_antitone`, `algorithm1_antitone`,
  `algorithm1_tendsto`, `exists_algorithm1Seq`.

## Formalization Notes

1. **Nonnegative inner-product condition for Subproblem `(P4.1)` convexity in $\mathbf{p}$**:
   `arXiv:2307.12307v1` (Sec. III.C, following Eq. (21d)) states unconditionally that `(P4)` is
   convex in $\mathbf{p}$ when $(\mathbf{F}, \mathbf{c}, \mathbf{G}, \mathbf{\Omega})$ are fixed.
   Because Eq. (21) contains $-2\mu_{c,k} = -2\sqrt{p_c}\,\mathrm{Re}\{\bar{\boldsymbol{
   \theta}}_{c,k}\mathbf{f}_c\}$ and $-2\mu_{p,k} = -2\sqrt{p_k}\,\mathrm{Re}\{\bar{\boldsymbol{
   \theta}}_{p,k}\mathbf{f}_k\}$, convexity on $p_c, p_k \ge 0$ requires $\mathrm{Re}\{\langle
   \bar{\boldsymbol{\theta}}_{c,k}, \mathbf{f}_c \rangle\} \ge 0$ and $\mathrm{Re}\{\langle
   \bar{\boldsymbol{\theta}}_{p,k}, \mathbf{f}_k \rangle\} \ge 0$ (when negative, $-2 c
   \sqrt{p_i}$ is strictly concave; see `Optimization.not_convexOn_linear_sub_sqrt`). At the MMSE
   updates $\mathbf{G}^{\mathrm{MSE}}, \mathbf{\Omega}^{\mathrm{MSE}}$ of Algorithm 1, conjugate
   alignment gives $\langle \bar{\boldsymbol{\theta}}_{c,k}, \mathbf{f}_c \rangle \in
   \mathbb{R}_{\ge 0}$ and $\langle \bar{\boldsymbol{\theta}}_{p,k}, \mathbf{f}_k \rangle \in
   \mathbb{R}_{\ge 0}$ (`mmse_thetaBar_common_inner_nonneg`, `mmse_thetaBar_priv_inner_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

open PaperLib
open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

/-! ### Vector Space and Topological Module Instances -/

section VectorSpaceInstances

instance instAddCommGroupPowerAllocation (K : ℕ) : AddCommGroup (PowerAllocation K) :=
  let z : Zero (PowerAllocation K) := ⟨⟨0, fun _ ↦ 0⟩⟩
  let a : Add (PowerAllocation K) := ⟨fun p q ↦ ⟨p.common + q.common, fun k ↦ p.priv k + q.priv k⟩⟩
  let n : Neg (PowerAllocation K) := ⟨fun p ↦ ⟨-p.common, fun k ↦ -p.priv k⟩⟩
  { add := a.add, zero := z.zero, neg := n.neg, nsmul := @nsmulRec _ z a,
    sub := fun p q ↦ ⟨p.common - q.common, fun k ↦ p.priv k - q.priv k⟩,
    zsmul := @zsmulRec _ z a n (@nsmulRec _ z a),
    add_assoc := fun _ _ _ ↦ by ext x <;> exact add_assoc _ _ _,
    zero_add := fun _ ↦ by ext x <;> exact zero_add _,
    add_zero := fun _ ↦ by ext x <;> exact add_zero _,
    sub_eq_add_neg := fun _ _ ↦ by ext x <;> exact sub_eq_add_neg _ _,
    neg_add_cancel := fun _ ↦ by ext x <;> exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext x <;> exact add_comm _ _ }

instance instModuleRealPowerAllocation (K : ℕ) : Module ℝ (PowerAllocation K) :=
  { smul := fun r p ↦ ⟨r * p.common, fun k ↦ r * p.priv k⟩,
    one_smul := fun _ ↦ by ext x <;> exact one_mul _,
    mul_smul := fun _ _ _ ↦ by ext x <;> exact mul_assoc _ _ _,
    smul_zero := fun _ ↦ by ext x <;> exact mul_zero _,
    smul_add := fun _ _ _ ↦ by ext x <;> exact mul_add _ _ _,
    add_smul := fun _ _ _ ↦ by ext x <;> exact add_mul _ _ _,
    zero_smul := fun _ ↦ by ext x <;> exact zero_mul _ }

instance instContinuousAddPowerAllocation (K : ℕ) : ContinuousAdd (PowerAllocation K) :=
  ⟨continuous_induced_rng.2 <| ((PowerAllocation.continuous_common.comp continuous_fst).add
    (PowerAllocation.continuous_common.comp continuous_snd)).prodMk (continuous_pi fun k ↦
    ((PowerAllocation.continuous_priv k).comp continuous_fst).add
      ((PowerAllocation.continuous_priv k).comp continuous_snd))⟩

instance instContinuousSMulRealPowerAllocation (K : ℕ) : ContinuousSMul ℝ (PowerAllocation K) :=
  ⟨continuous_induced_rng.2 <| (continuous_fst.mul (PowerAllocation.continuous_common.comp
    continuous_snd)).prodMk (continuous_pi fun k ↦ continuous_fst.mul
    ((PowerAllocation.continuous_priv k).comp continuous_snd))⟩

@[simp] theorem PowerAllocation.add_common {K : ℕ} (p q : PowerAllocation K) :
    (p + q).common = p.common + q.common := rfl
@[simp] theorem PowerAllocation.add_priv {K : ℕ} (p q : PowerAllocation K) (k : Fin K) :
    (p + q).priv k = p.priv k + q.priv k := rfl
@[simp] theorem PowerAllocation.smul_common {K : ℕ} (r : ℝ) (p : PowerAllocation K) :
    (r • p).common = r * p.common := rfl
@[simp] theorem PowerAllocation.smul_priv {K : ℕ} (r : ℝ) (p : PowerAllocation K) (k : Fin K) :
    (r • p).priv k = r * p.priv k := rfl
@[simp] theorem PowerAllocation.zero_common {K : ℕ} : (0 : PowerAllocation K).common = 0 := rfl
@[simp] theorem PowerAllocation.zero_priv {K : ℕ} (k : Fin K) :
    (0 : PowerAllocation K).priv k = 0 := rfl

instance instAddCommGroupRISPrecoder (N K : ℕ) : AddCommGroup (RISPrecoder N K) :=
  let z : Zero (RISPrecoder N K) := ⟨⟨0, fun _ ↦ 0⟩⟩
  let a : Add (RISPrecoder N K) := ⟨fun F G ↦ ⟨F.common + G.common, fun k ↦ F.priv k + G.priv k⟩⟩
  let n : Neg (RISPrecoder N K) := ⟨fun F ↦ ⟨-F.common, fun k ↦ -F.priv k⟩⟩
  { add := a.add, add_assoc := fun _ _ _ ↦ by ext x <;> exact add_assoc _ _ _,
    zero := z.zero, zero_add := fun _ ↦ by ext x <;> exact zero_add _,
    add_zero := fun _ ↦ by ext x <;> exact add_zero _, nsmul := @nsmulRec _ z a, neg := n.neg,
    sub := fun F G ↦ ⟨F.common - G.common, fun k ↦ F.priv k - G.priv k⟩,
    sub_eq_add_neg := fun _ _ ↦ by ext x <;> exact sub_eq_add_neg _ _,
    zsmul := @zsmulRec _ z a n (@nsmulRec _ z a),
    neg_add_cancel := fun _ ↦ by ext x <;> exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext x <;> exact add_comm _ _ }

instance instModuleRealRISPrecoder (N K : ℕ) : Module ℝ (RISPrecoder N K) :=
  { smul := fun r F ↦ ⟨r • F.common, fun k ↦ r • F.priv k⟩,
    one_smul := fun _ ↦ by ext x <;> exact one_smul ℝ _,
    mul_smul := fun r s _ ↦ by ext x <;> exact mul_smul r s _,
    smul_zero := fun r ↦ by ext x <;> exact smul_zero r,
    smul_add := fun r _ _ ↦ by ext x <;> exact smul_add r _ _,
    add_smul := fun r s _ ↦ by ext x <;> exact add_smul r s _,
    zero_smul := fun _ ↦ by ext x <;> exact zero_smul ℝ _ }

instance instContinuousAddRISPrecoder (N K : ℕ) : ContinuousAdd (RISPrecoder N K) :=
  ⟨by let e := EuclideanSpace.equiv (Fin N) ℂ
      exact continuous_induced_rng.2 <| (e.continuous.comp ((RISPrecoder.continuous_common.comp
        continuous_fst).add (RISPrecoder.continuous_common.comp continuous_snd))).prodMk
        (continuous_pi fun k ↦ e.continuous.comp (((RISPrecoder.continuous_priv k).comp
          continuous_fst).add ((RISPrecoder.continuous_priv k).comp continuous_snd)))⟩

instance instContinuousSMulRealRISPrecoder (N K : ℕ) : ContinuousSMul ℝ (RISPrecoder N K) :=
  ⟨by let e := EuclideanSpace.equiv (Fin N) ℂ
      exact continuous_induced_rng.2 <| (e.continuous.comp (continuous_fst.smul
        (RISPrecoder.continuous_common.comp continuous_snd))).prodMk (continuous_pi fun k ↦
        e.continuous.comp (continuous_fst.smul ((RISPrecoder.continuous_priv k).comp
          continuous_snd)))⟩

@[simp] theorem RISPrecoder.add_common {N K : ℕ} (F G : RISPrecoder N K) :
    (F + G).common = F.common + G.common := rfl
@[simp] theorem RISPrecoder.add_priv {N K : ℕ} (F G : RISPrecoder N K) (k : Fin K) :
    (F + G).priv k = F.priv k + G.priv k := rfl
@[simp] theorem RISPrecoder.smul_common {N K : ℕ} (r : ℝ) (F : RISPrecoder N K) :
    (r • F).common = r • F.common := rfl
@[simp] theorem RISPrecoder.smul_priv {N K : ℕ} (r : ℝ) (F : RISPrecoder N K) (k : Fin K) :
    (r • F).priv k = r • F.priv k := rfl
@[simp] theorem RISPrecoder.zero_common {N K : ℕ} : (0 : RISPrecoder N K).common = 0 := rfl
@[simp] theorem RISPrecoder.zero_priv {N K} (k : Fin K) : (0 : RISPrecoder N K).priv k = 0 := rfl

instance instAddCommGroupCommonRateAllocation (K : ℕ) : AddCommGroup (CommonRateAllocation K) :=
  let z : Zero (CommonRateAllocation K) := ⟨⟨fun _ ↦ 0⟩⟩
  let a : Add (CommonRateAllocation K) := ⟨fun c d ↦ ⟨fun k ↦ c.rate k + d.rate k⟩⟩
  let n : Neg (CommonRateAllocation K) := ⟨fun c ↦ ⟨fun k ↦ -c.rate k⟩⟩
  { add := a.add, add_assoc := fun _ _ _ ↦ by ext x; exact add_assoc _ _ _,
    zero := z.zero, zero_add := fun _ ↦ by ext x; exact zero_add _,
    add_zero := fun _ ↦ by ext x; exact add_zero _, nsmul := @nsmulRec _ z a, neg := n.neg,
    sub := fun c d ↦ ⟨fun k ↦ c.rate k - d.rate k⟩,
    sub_eq_add_neg := fun _ _ ↦ by ext x; exact sub_eq_add_neg _ _,
    zsmul := @zsmulRec _ z a n (@nsmulRec _ z a),
    neg_add_cancel := fun _ ↦ by ext x; exact neg_add_cancel _,
    add_comm := fun _ _ ↦ by ext x; exact add_comm _ _ }

instance instModuleRealCommonRateAllocation (K : ℕ) : Module ℝ (CommonRateAllocation K) :=
  { smul := fun r c ↦ ⟨fun k ↦ r * c.rate k⟩, one_smul := fun _ ↦ by ext x; exact one_mul _,
    mul_smul := fun _ _ _ ↦ by ext x; exact mul_assoc _ _ _,
    smul_zero := fun _ ↦ by ext x; exact mul_zero _,
    smul_add := fun _ _ _ ↦ by ext x; exact mul_add _ _ _,
    add_smul := fun _ _ _ ↦ by ext x; exact add_mul _ _ _,
    zero_smul := fun _ ↦ by ext x; exact zero_mul _ }

instance instContinuousAddCommonRateAllocation (K : ℕ) : ContinuousAdd (CommonRateAllocation K) :=
  ⟨continuous_induced_rng.2 <| continuous_pi fun k ↦
    ((CommonRateAllocation.continuous_rate k).comp continuous_fst).add
      ((CommonRateAllocation.continuous_rate k).comp continuous_snd)⟩

instance instContinuousSMulRealCommonRateAllocation (K : ℕ) :
    ContinuousSMul ℝ (CommonRateAllocation K) :=
  ⟨continuous_induced_rng.2 <| continuous_pi fun k ↦
    continuous_fst.mul ((CommonRateAllocation.continuous_rate k).comp continuous_snd)⟩

@[simp] theorem CommonRateAllocation.add_rate {K : ℕ} (c d : CommonRateAllocation K) (k : Fin K) :
    (c + d).rate k = c.rate k + d.rate k := rfl
@[simp] theorem CommonRateAllocation.smul_rate {K : ℕ} (r : ℝ) (c : CommonRateAllocation K)
    (k : Fin K) : (r • c).rate k = r * c.rate k := rfl
@[simp] theorem CommonRateAllocation.zero_rate {K} (k : Fin K) :
    (0 : CommonRateAllocation K).rate k = 0 := rfl

end VectorSpaceInstances

/-! ### BCD Auxiliary Coefficients -/

section BCDCoefficients

/-- Condensed sample-averaged auxiliary coefficients `(\bar{t}_{i,k}, \bar{\Psi}_{i,k},
\bar{\theta}_{i,k}, \bar{v}_{i,k})` for a single stream and user in the BCD subproblems. -/
@[ext] structure BCDStreamCoeffs (N : ℕ) where
  /-- Sample-averaged weighted equalizer energy `\bar{t}_{i,k}`. -/
  tBar : ℝ
  /-- Sample-averaged weighted channel outer-product matrix `\bar{\Psi}_{i,k}`. -/
  psiBar : Matrix (Fin N) (Fin N) ℂ
  /-- Sample-averaged weighted conjugate-equalized channel vector `\bar{\theta}_{i,k}`. -/
  thetaBar : EuclideanSpace ℂ (Fin N)
  /-- Sample-averaged normalized bit-unit logarithmic weight offset `\bar{v}_{i,k}`. -/
  vBar : ℝ

/-- Collection of condensed BCD auxiliary coefficients across common and private streams. -/
@[ext] structure BCDCoeffs (N K : ℕ) where
  /-- Common-stream condensed coefficients for each user `k`. -/
  common : Fin K → BCDStreamCoeffs N
  /-- Private-stream condensed coefficients for each user `k`. -/
  priv : Fin K → BCDStreamCoeffs N

/-- Compute condensed BCD coefficients `(\bar{t}, \bar{\Psi}, \bar{\theta}, \bar{v})` for a
stream from `M` channel realizations `h_k`, equalizers `g`, and weights `ω`. -/
def computeBCDStreamCoeffs {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) : BCDStreamCoeffs N where
  tBar := (M : ℝ)⁻¹ * ∑ m : Fin M, ω m * Complex.normSq (g m)
  psiBar := Optimization.weightedHermitianAvg (fun m ↦ ω m * Complex.normSq (g m)) h_k
  thetaBar := (M : ℂ)⁻¹ • ∑ m : Fin M, ((ω m : ℂ) * star (g m)) • h_k m
  vBar := (M : ℝ)⁻¹ * ∑ m : Fin M, ((ω m - 1) / Real.log 2 - Real.logb 2 (ω m) + 1)

/-- Definitional equality for `computeBCDStreamCoeffs`. -/
theorem computeBCDStreamCoeffs_def {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) : computeBCDStreamCoeffs h_k g ω =
    ⟨(M : ℝ)⁻¹ * ∑ m : Fin M, ω m * Complex.normSq (g m),
    Optimization.weightedHermitianAvg (fun m ↦ ω m * Complex.normSq (g m)) h_k,
    (M : ℂ)⁻¹ • ∑ m : Fin M, ((ω m : ℂ) * star (g m)) • h_k m,
    (M : ℝ)⁻¹ * ∑ m : Fin M, ((ω m - 1) / Real.log 2 - Real.logb 2 (ω m) + 1)⟩ := rfl

@[simp] theorem computeBCDStreamCoeffs_tBar {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) :
    (computeBCDStreamCoeffs h_k g ω).tBar = (M : ℝ)⁻¹ * ∑ m : Fin M, ω m * Complex.normSq (g m) :=
    rfl
@[simp] theorem computeBCDStreamCoeffs_psiBar {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) : (computeBCDStreamCoeffs h_k g ω).psiBar =
    Optimization.weightedHermitianAvg (fun m ↦ ω m * Complex.normSq (g m)) h_k := rfl
@[simp] theorem computeBCDStreamCoeffs_thetaBar {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) : (computeBCDStreamCoeffs h_k g ω).thetaBar =
    (M : ℂ)⁻¹ • ∑ m : Fin M, ((ω m : ℂ) * star (g m)) • h_k m := rfl
@[simp] theorem computeBCDStreamCoeffs_vBar {N M : ℕ} (h_k : Fin M → EuclideanSpace ℂ (Fin N))
    (g : Fin M → ℂ) (ω : Fin M → ℝ) : (computeBCDStreamCoeffs h_k g ω).vBar =
    (M : ℝ)⁻¹ * ∑ m : Fin M, ((ω m - 1) / Real.log 2 - Real.logb 2 (ω m) + 1) := rfl

/-- Compute condensed BCD coefficients across all `K` users. -/
def computeBCDCoeffs {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) : BCDCoeffs N K where
  common k := computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.common m k) (fun m ↦ Ω.common m k)
  priv k := computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.priv m k) (fun m ↦ Ω.priv m k)

/-- Definitional equality for `computeBCDCoeffs`. -/
theorem computeBCDCoeffs_def {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) : computeBCDCoeffs h G Ω =
    ⟨fun k ↦ computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.common m k)
    (fun m ↦ Ω.common m k), fun k ↦ computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.priv m k)
    (fun m ↦ Ω.priv m k)⟩ := rfl

@[simp] theorem computeBCDCoeffs_common {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) :
    (computeBCDCoeffs h G Ω).common k =
    computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.common m k) (fun m ↦ Ω.common m k) := rfl
@[simp] theorem computeBCDCoeffs_priv {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) :
    (computeBCDCoeffs h G Ω).priv k =
    computeBCDStreamCoeffs (fun m ↦ h m k) (fun m ↦ G.priv m k) (fun m ↦ Ω.priv m k) := rfl

/-- Positive semidefiniteness of `\bar{\Psi}_{c,k}` under positive weights `Ω.IsPos`. -/
theorem posSemidef_psiBar_common {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) (k : Fin K) :
    ((computeBCDCoeffs h G Ω).common k).psiBar.PosSemidef :=
  Optimization.posSemidef_weightedHermitianAvg
    (fun m ↦ mul_nonneg (hΩ.1 m k).le (Complex.normSq_nonneg _)) _

/-- Positive semidefiniteness of `\bar{\Psi}_{p,k}` under positive weights `Ω.IsPos`. -/
theorem posSemidef_psiBar_priv {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) (k : Fin K) :
    ((computeBCDCoeffs h G Ω).priv k).psiBar.PosSemidef :=
  Optimization.posSemidef_weightedHermitianAvg
    (fun m ↦ mul_nonneg (hΩ.2 m k).le (Complex.normSq_nonneg _)) _

/-- Nonnegativity of `\bar{t}_{c,k} ≥ 0` under positive weights `Ω.IsPos`. -/
theorem tBar_nonneg_common {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) (k : Fin K) :
    0 ≤ ((computeBCDCoeffs h G Ω).common k).tBar :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ.1 m k).le (Complex.normSq_nonneg _))

/-- Nonnegativity of `\bar{t}_{p,k} ≥ 0` under positive weights `Ω.IsPos`. -/
theorem tBar_nonneg_priv {N K M : ℕ} (h : Fin M → ChannelEnsemble N K)
    (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M} (hΩ : Ω.IsPos) (k : Fin K) :
    0 ≤ ((computeBCDCoeffs h G Ω).priv k).tBar := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ.2 m k).le (Complex.normSq_nonneg _))

private lemma inner_computeBCDStreamCoeffs_thetaBar {N M : ℕ}
    (h_k : Fin M → EuclideanSpace ℂ (Fin N)) (g : Fin M → ℂ) (ω : Fin M → ℝ)
    (f : EuclideanSpace ℂ (Fin N)) : ⟪(computeBCDStreamCoeffs h_k g ω).thetaBar, f⟫_ℂ =
    (M : ℂ)⁻¹ * ∑ m : Fin M, (ω m : ℂ) * g m * ⟪h_k m, f⟫_ℂ := by
  rw [computeBCDStreamCoeffs_thetaBar, inner_smul_left, sum_inner]
  simp only [inner_smul_left, map_inv₀, map_natCast, map_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj, mul_assoc, Finset.mul_sum]

private lemma re_inner_computeBCDStreamCoeffs_thetaBar {N M : ℕ}
    (h_k : Fin M → EuclideanSpace ℂ (Fin N)) (g : Fin M → ℂ) (ω : Fin M → ℝ)
    (f : EuclideanSpace ℂ (Fin N)) : (⟪(computeBCDStreamCoeffs h_k g ω).thetaBar, f⟫_ℂ).re =
    (M : ℝ)⁻¹ * ∑ m : Fin M, ω m * (g m * ⟪h_k m, f⟫_ℂ).re := by
  rw [inner_computeBCDStreamCoeffs_thetaBar, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum]
  exact congrArg ((M : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul])

private lemma thetaBar_inner_nonneg_of_mmse_form {N M : ℕ}
    (h_k : Fin M → EuclideanSpace ℂ (Fin N)) (f : EuclideanSpace ℂ (Fin N))
    (ω : Fin M → ℝ) (g : Fin M → ℂ) (r : ℝ) (T : Fin M → ℝ)
    (hω : ∀ m, 0 ≤ ω m) (hr : 0 ≤ r) (hT : ∀ m, 0 ≤ T m)
    (hg : ∀ m, g m = (r : ℂ) * star ⟪h_k m, f⟫_ℂ / (T m : ℂ)) :
    0 ≤ (⟪(computeBCDStreamCoeffs h_k g ω).thetaBar, f⟫_ℂ).re ∧
    (⟪(computeBCDStreamCoeffs h_k g ω).thetaBar, f⟫_ℂ).im = 0 := by
  have hinner : ⟪(computeBCDStreamCoeffs h_k g ω).thetaBar, f⟫_ℂ =
      (((M : ℝ)⁻¹ * ∑ m : Fin M, ω m * (r * Complex.normSq ⟪h_k m, f⟫_ℂ / T m) : ℝ) : ℂ) := by
    rw [inner_computeBCDStreamCoeffs_thetaBar]; push_cast
    refine congrArg ((M : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [hg m, show (ω m : ℂ) * ((r : ℂ) * star ⟪h_k m, f⟫_ℂ / (T m : ℂ)) * ⟪h_k m, f⟫_ℂ =
      (ω m : ℂ) * ((r : ℂ) * (star ⟪h_k m, f⟫_ℂ * ⟪h_k m, f⟫_ℂ) / (T m : ℂ)) by ring,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [hinner, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hω m) (div_nonneg (mul_nonneg hr (Complex.normSq_nonneg _)) (hT m))), rfl⟩

/-- At the MMSE equalizer and weight updates, `⟪\bar{\theta}_{c,k}, f_c⟫` is purely real and
nonnegative. -/
theorem mmse_thetaBar_common_inner_nonneg {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ (⟪((computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F)
    (mmseWeightEnsemble σ2 h p F)).common k).thetaBar, F.common⟫_ℂ).re ∧
    (⟪((computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F)
    (mmseWeightEnsemble σ2 h p F)).common k).thetaBar, F.common⟫_ℂ).im = 0 :=
  thetaBar_inner_nonneg_of_mmse_form (fun m ↦ h m k) F.common
    (fun m ↦ mmseCommonWeight σ2 (h m k) p F) (fun m ↦ mmseCommonEqualizer σ2 (h m k) p F)
    (Real.sqrt p.common) (fun m ↦ totalCommonPower σ2 (h m k) p F)
    (fun m ↦ (mmseCommonWeight_pos hσ (h m k) hp_c hp F).le) (Real.sqrt_nonneg _)
    (fun m ↦ (totalCommonPower_pos hσ (h m k) hp_c hp F).le)
    (fun m ↦ mmseCommonEqualizer_def σ2 (h m k) p F)

/-- At the MMSE equalizer and weight updates, `⟪\bar{\theta}_{p,k}, f_k⟫` is purely real and
nonnegative. -/
theorem mmse_thetaBar_priv_inner_nonneg {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ (⟪((computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F)
    (mmseWeightEnsemble σ2 h p F)).priv k).thetaBar, F.priv k⟫_ℂ).re ∧
    (⟪((computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F)
    (mmseWeightEnsemble σ2 h p F)).priv k).thetaBar, F.priv k⟫_ℂ).im = 0 :=
  thetaBar_inner_nonneg_of_mmse_form (fun m ↦ h m k) (F.priv k)
    (fun m ↦ mmsePrivateWeight σ2 (h m k) p F k) (fun m ↦ mmsePrivateEqualizer σ2 (h m k) p F k)
    (Real.sqrt (p.priv k)) (fun m ↦ totalPrivatePower σ2 (h m k) p F)
    (fun m ↦ (mmsePrivateWeight_pos hσ (h m k) hp F k).le) (Real.sqrt_nonneg _)
    (fun m ↦ (totalPrivatePower_pos hσ (h m k) hp F).le)
    (fun m ↦ mmsePrivateEqualizer_def σ2 (h m k) p F k)

end BCDCoefficients

/-! ### Reformulated Problem (P4) and Equivalence with (P3) -/

section ProblemP4

/-- Real Hermitian quadratic form `\mathrm{Re}(f^H A f)`. -/
def hermitianQuad {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : EuclideanSpace ℂ (Fin N)) : ℝ :=
    RCLike.re (star f.ofLp ⬝ᵥ (A *ᵥ f.ofLp))

/-- Definitional equality for `hermitianQuad`. -/
theorem hermitianQuad_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : EuclideanSpace ℂ (Fin N)) :
    hermitianQuad A f = RCLike.re (star f.ofLp ⬝ᵥ (A *ᵥ f.ofLp)) := rfl

/-- Private-stream interference quadratic sum `\Lambda_{i,k}`. -/
def lambdaTerm {N K : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ) (p : PowerAllocation K)
    (F : RISPrecoder N K) : ℝ := ∑ k' : Fin K, p.priv k' * hermitianQuad Ψ (F.priv k')

/-- Definitional equality for `lambdaTerm`. -/
theorem lambdaTerm_def {N K : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ) (p : PowerAllocation K)
    (F : RISPrecoder N K) :
    lambdaTerm Ψ p F = ∑ k' : Fin K, p.priv k' * hermitianQuad Ψ (F.priv k') := rfl

/-- Common-stream bilinear inner-product term `\mu_{c,k}`. -/
def muCommonTerm {N K : ℕ} (θ : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) : ℝ := Real.sqrt p.common * (⟪θ, F.common⟫_ℂ).re

/-- Definitional equality for `muCommonTerm`. -/
theorem muCommonTerm_def {N K : ℕ} (θ : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) :
    muCommonTerm θ p F = Real.sqrt p.common * (⟪θ, F.common⟫_ℂ).re := rfl

/-- Private-stream bilinear inner-product term `\mu_{p,k}`. -/
def muPrivateTerm {N K : ℕ} (θ : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
    Real.sqrt (p.priv k) * (⟪θ, F.priv k⟫_ℂ).re

/-- Definitional equality for `muPrivateTerm`. -/
theorem muPrivateTerm_def {N K : ℕ} (θ : EuclideanSpace ℂ (Fin N))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    muPrivateTerm θ p F k = Real.sqrt (p.priv k) * (⟪θ, F.priv k⟫_ℂ).re := rfl

/-- Condensed common-stream WMSE expression in `(P4)` for user `k`. -/
def p4CommonLHS {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (p.common * hermitianQuad (coeffs.common k).psiBar F.common +
    lambdaTerm (coeffs.common k).psiBar p F + (coeffs.common k).tBar * σ2 -
    2 * muCommonTerm (coeffs.common k).thetaBar p F) / Real.log 2 + (coeffs.common k).vBar

/-- Definitional equality for `p4CommonLHS`. -/
theorem p4CommonLHS_def {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : p4CommonLHS σ2 coeffs p F k =
    (p.common * hermitianQuad (coeffs.common k).psiBar F.common +
    lambdaTerm (coeffs.common k).psiBar p F + (coeffs.common k).tBar * σ2 -
    2 * muCommonTerm (coeffs.common k).thetaBar p F) / Real.log 2 + (coeffs.common k).vBar := rfl

/-- Condensed private-stream WMSE expression in `(P4)` for user `k`. -/
def p4PrivateLHS {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (lambdaTerm (coeffs.priv k).psiBar p F + (coeffs.priv k).tBar * σ2 -
    2 * muPrivateTerm (coeffs.priv k).thetaBar p F k) / Real.log 2 + (coeffs.priv k).vBar

/-- Definitional equality for `p4PrivateLHS`. -/
theorem p4PrivateLHS_def {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : p4PrivateLHS σ2 coeffs p F k =
    (lambdaTerm (coeffs.priv k).psiBar p F + (coeffs.priv k).tBar * σ2 -
    2 * muPrivateTerm (coeffs.priv k).thetaBar p F k) / Real.log 2 + (coeffs.priv k).vBar := rfl

/-- Feasibility predicate for the condensed BCD problem `(P4)` over `(p, F, c)`. -/
def IsP4Feasible {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : Prop :=
  (∀ k : Fin K, p4CommonLHS σ2 coeffs p F k + c.total ≤ 1) ∧
    (∀ k : Fin K, p4PrivateLHS σ2 coeffs p F k - c.rate k ≤ 1 - R_th k) ∧
    c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus

/-- Definitional equality for `IsP4Feasible`. -/
theorem isP4Feasible_def {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    IsP4Feasible σ2 P_t R_th coeffs p F c =
    ((∀ k : Fin K, p4CommonLHS σ2 coeffs p F k + c.total ≤ 1) ∧
    (∀ k : Fin K, p4PrivateLHS σ2 coeffs p F k - c.rate k ≤ 1 - R_th k) ∧
    c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus) := rfl

/-- Logical equivalence unfolding `IsP4Feasible`. -/
@[simp] theorem isP4Feasible_iff {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (coeffs : BCDCoeffs N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) : IsP4Feasible σ2 P_t R_th coeffs p F c ↔
    (∀ k : Fin K, p4CommonLHS σ2 coeffs p F k + c.total ≤ 1) ∧
    (∀ k : Fin K, p4PrivateLHS σ2 coeffs p F k - c.rate k ≤ 1 - R_th k) ∧
    c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus := Iff.rfl

/-- Objective function of the condensed BCD problem `(P4)` over `(p, F, c)`. -/
def p4Objective {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
    ∑ k : Fin K, u k * (p4PrivateLHS σ2 coeffs p F k - c.rate k)

/-- Definitional equality for `p4Objective`. -/
theorem p4Objective_def {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    p4Objective σ2 u coeffs p F c =
    ∑ k : Fin K, u k * (p4PrivateLHS σ2 coeffs p F k - c.rate k) := rfl

private lemma lambdaTerm_weightedHermitianAvg {N K M : ℕ} (w : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℂ (Fin N)) (p : PowerAllocation K) (F : RISPrecoder N K) :
    lambdaTerm (Optimization.weightedHermitianAvg w v) p F = (M : ℝ)⁻¹ * ∑ m : Fin M, w m *
    ∑ k' : Fin K, p.priv k' * Complex.normSq ⟪v m, F.priv k'⟫_ℂ := by
  rw [lambdaTerm_def]
  simp_rw [hermitianQuad_def, Optimization.re_quadForm_weightedHermitianAvg,
    ← mul_assoc _ (M : ℝ)⁻¹, mul_comm _ (M : ℝ)⁻¹, mul_assoc (M : ℝ)⁻¹]
  rw [← Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring

private lemma inv_nat_scale {M : ℕ} (a : ℝ) (f : Fin M → ℝ) :
    a * ((M : ℝ)⁻¹ * ∑ m : Fin M, f m) = (M : ℝ)⁻¹ * ∑ m : Fin M, a * f m := by
  rw [← mul_assoc, mul_comm a, mul_assoc, Finset.mul_sum]

private lemma p4_wmse_num_rearrange {M : ℕ} (w A B off : Fin M → ℝ) (σ2 s : ℝ) :
    ((M : ℝ)⁻¹ * ∑ m : Fin M, w m * A m + ((M : ℝ)⁻¹ * ∑ m : Fin M, w m) * σ2 -
    2 * (s * ((M : ℝ)⁻¹ * ∑ m : Fin M, B m))) / Real.log 2 + (M : ℝ)⁻¹ * ∑ m : Fin M, off m =
    (∑ m : Fin M, ((w m * (A m + σ2) - 2 * (s * B m)) / Real.log 2 + off m)) / M := by
  rw [mul_assoc (M : ℝ)⁻¹, Finset.sum_mul, inv_nat_scale s, inv_nat_scale 2, ← mul_add, ← mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, div_eq_inv_mul, ← mul_assoc,
    mul_comm (Real.log 2)⁻¹, mul_assoc]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]; simp_rw [← mul_add]
  rw [← Finset.mul_sum, inv_mul_eq_div]
  exact congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun m _ ↦ by ring)

/-- Exact equivalence between `p4CommonLHS` and `saaCommonWMSE`. -/
theorem p4CommonLHS_eq_saaCommonWMSE {N K M : ℕ} (σ2 : ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) :
    p4CommonLHS σ2 (computeBCDCoeffs h G Ω) p F k = saaCommonWMSE σ2 h p F G Ω k := by
  rw [p4CommonLHS_def, saaCommonWMSE_def, computeBCDCoeffs_common]
  simp only [computeBCDStreamCoeffs_tBar, computeBCDStreamCoeffs_psiBar,
    computeBCDStreamCoeffs_vBar]
  rw [hermitianQuad_def, Optimization.re_quadForm_weightedHermitianAvg,
    lambdaTerm_weightedHermitianAvg, muCommonTerm_def, re_inner_computeBCDStreamCoeffs_thetaBar,
    inv_nat_scale p.common, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : (M : ℝ)⁻¹ * ∑ m : Fin M, (p.common * ((Ω.common m k * Complex.normSq (G.common m k)) *
      Complex.normSq ⟪h m k, F.common⟫_ℂ) + (Ω.common m k * Complex.normSq (G.common m k)) *
      ∑ k' : Fin K, p.priv k' * Complex.normSq ⟪h m k, F.priv k'⟫_ℂ) = (M : ℝ)⁻¹ * ∑ m : Fin M,
      (Ω.common m k * Complex.normSq (G.common m k)) *
      (p.common * Complex.normSq ⟪h m k, F.common⟫_ℂ +
      ∑ k' : Fin K, p.priv k' * Complex.normSq ⟪h m k, F.priv k'⟫_ℂ) :=
    congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
  rw [hsum, p4_wmse_num_rearrange]
  refine congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [commonWMSE_def, Optimization.bitWMSE_def, commonMSE_def, totalCommonPower_def,
    commonSignalPower_def, interfCommonPower_def, mul_assoc (Real.sqrt p.common : ℂ),
    Complex.re_ofReal_mul]; ring

/-- Exact equivalence between `p4PrivateLHS` and `saaPrivateWMSE`. -/
theorem p4PrivateLHS_eq_saaPrivateWMSE {N K M : ℕ} (σ2 : ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) (k : Fin K) :
    p4PrivateLHS σ2 (computeBCDCoeffs h G Ω) p F k = saaPrivateWMSE σ2 h p F G Ω k := by
  rw [p4PrivateLHS_def, saaPrivateWMSE_def, computeBCDCoeffs_priv]
  simp only [computeBCDStreamCoeffs_tBar, computeBCDStreamCoeffs_psiBar,
    computeBCDStreamCoeffs_vBar]
  rw [lambdaTerm_weightedHermitianAvg, muPrivateTerm_def, re_inner_computeBCDStreamCoeffs_thetaBar,
    p4_wmse_num_rearrange]
  refine congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [privateWMSE_def, Optimization.bitWMSE_def, privateMSE_def, totalPrivatePower_def,
    interfCommonPower_def, mul_assoc (Real.sqrt (p.priv k) : ℂ), Complex.re_ofReal_mul]; ring

/-- Equivalence of feasibility between `(P4)` and `(P3)` for any positive weights `Ω`. -/
theorem isP4Feasible_iff_isP3Feasible {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M) {Ω : WeightEnsemble K M}
    (hΩ : Ω.IsPos) : IsP4Feasible σ2 P_t R_th (computeBCDCoeffs h G Ω) p F c ↔
    IsP3Feasible σ2 P_t R_th h p F c G Ω := by
  rw [isP4Feasible_iff, isP3Feasible_iff]
  simp_rw [p4CommonLHS_eq_saaCommonWMSE, p4PrivateLHS_eq_saaPrivateWMSE]; tauto

/-- Equivalence of objectives between `p4Objective` and `p3Objective`. -/
theorem p4Objective_eq_p3Objective {N K M : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (G : EqualizerEnsemble K M) (Ω : WeightEnsemble K M) :
    p4Objective σ2 u (computeBCDCoeffs h G Ω) p F c = p3Objective σ2 u h p F c G Ω := by
  rw [p4Objective_def, p3Objective_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [p4PrivateLHS_eq_saaPrivateWMSE]

end ProblemP4

/-! ### Convexity and Minimizer Existence for Subproblems (P4.1), (P4.2), (P4.3) -/

section SubproblemConvexity

private lemma convexOn_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f g : E → ℝ} (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun x ↦ f x + g x) := ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hf.2 hx hy ha hb hab; have h2 := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢; linarith⟩

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact convexOn_add (hf i (Finset.mem_insert_self i I))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma const_affine_eq (c u v : ℝ) (h : u + v = 1) : c = u * c + v * c := by
  rw [← add_mul, h, one_mul]

private lemma convex_affine_shift_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) (d : E → ℝ)
    (hd : ∀ x y a b, a + b = 1 → d (a • x + b • y) = a * d x + b * d y)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : f x + d x ≤ r) (h2 : f y + d y ≤ r) :
    f (a • x + b • y) + d (a • x + b • y) ≤ r := by
  have h := hf.2 hx hy ha hb hab
  have ha1 := mul_le_mul_of_nonneg_left h1 ha; have hb1 := mul_le_mul_of_nonneg_left h2 hb
  have hr : a * r + b * r = r := by linear_combination r * hab
  simp only [smul_eq_mul] at h; rw [hd x y a b hab]; linarith

private lemma convex_affine_sub_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) (d : E → ℝ)
    (hd : ∀ x y a b, a + b = 1 → d (a • x + b • y) = a * d x + b * d y)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : f x - d x ≤ r) (h2 : f y - d y ≤ r) :
    f (a • x + b • y) - d (a • x + b • y) ≤ r := by
  simp_rw [sub_eq_add_neg] at h1 h2 ⊢
  exact convex_affine_shift_le hf (fun x ↦ -d x) (fun x y a b hab ↦ by rw [hd x y a b hab]; ring)
    hx hy ha hb hab h1 h2

private lemma sum_mul_div_log2 {K : ℕ} (I : Finset (Fin K)) (a b : Fin K → ℝ) :
    (∑ k' ∈ I, a k' * b k') / Real.log 2 = ∑ k' ∈ I, (b k' / Real.log 2) * a k' := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k' _ ↦ by ring

private lemma isClosed_const_prop {E : Type*} [TopologicalSpace E] (P : Prop) :
    IsClosed (Set.ofPred fun _ : E ↦ P) := by by_cases h : P <;> simp [h]

private lemma continuous_finset_sum_c {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

@[continuity, fun_prop]
private lemma continuous_hermitianQuad {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun f : EuclideanSpace ℂ (Fin N) ↦ hermitianQuad A f) := by
  simp only [hermitianQuad_def]; have hofLp := (EuclideanSpace.equiv (Fin N) ℂ).continuous
  have hstar : Continuous (fun v : Fin N → ℂ ↦ star v) :=
    continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)
  have hmulVec : Continuous (fun v : Fin N → ℂ ↦ A *ᵥ v) := continuous_pi fun i ↦
    continuous_finset_sum_c Finset.univ (fun j (v : Fin N → ℂ) ↦ A i j * v j)
      fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hdot : Continuous (fun v : Fin N → ℂ ↦ star v ⬝ᵥ (A *ᵥ v)) :=
    continuous_finset_sum_c Finset.univ (fun i (v : Fin N → ℂ) ↦ star v i * (A *ᵥ v) i)
      fun i _ ↦ ((continuous_apply i).comp hstar).mul ((continuous_apply i).comp hmulVec)
  exact Complex.reCLM.continuous.comp (hdot.comp hofLp)

private lemma convex_nonnegPowerSet (K : ℕ) :
    Convex ℝ {p : PowerAllocation K | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j} :=
  fun p hp q hq a b ha hb _ ↦
    ⟨by rw [PowerAllocation.add_common, PowerAllocation.smul_common, PowerAllocation.smul_common]
        exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
     fun j ↦ by rw [PowerAllocation.add_priv, PowerAllocation.smul_priv, PowerAllocation.smul_priv]
                exact add_nonneg (mul_nonneg ha (hp.2 j)) (mul_nonneg hb (hq.2 j))⟩

private lemma convexOn_powerLinearSubSqrtSum {K : ℕ} (get : PowerAllocation K → ℝ)
    (hget_nonneg : ∀ p : PowerAllocation K, 0 ≤ p.common ∧ (∀ j, 0 ≤ p.priv j) → 0 ≤ get p)
    (hget_affine : ∀ p q : PowerAllocation K, ∀ a b : ℝ,
    get (a • p + b • q) = a * get p + b * get q)
    (a b c : ℝ) (hb : 0 ≤ b) (I : Finset (Fin K)) (d : Fin K → ℝ) :
    ConvexOn ℝ {p : PowerAllocation K | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j}
    (fun p ↦ (a * get p - 2 * b * Real.sqrt (get p) + c) + ∑ k' ∈ I, d k' * p.priv k') := by
  set S : Set (PowerAllocation K) := {p | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j}
  have hS := convex_nonnegPowerSet K
  have hsqrt := Optimization.convexOn_linear_sub_sqrt (a := a) (c := c) hb
  refine convexOn_add ⟨hS, fun p hp q hq u v hu hv huv ↦ ?_⟩
    (convexOn_finset_sum hS I (fun k' p ↦ d k' * p.priv k') fun k' _ ↦
      ⟨hS, fun p _ q _ u v _ _ _ ↦ by
        change d k' * (u • p + v • q).priv k' ≤ u • (d k' * p.priv k') + v • (d k' * q.priv k')
        rw [PowerAllocation.add_priv, PowerAllocation.smul_priv, PowerAllocation.smul_priv]
        exact le_of_eq (by ring)⟩)
  dsimp only; rw [hget_affine]; exact hsqrt.2 (hget_nonneg p hp) (hget_nonneg q hq) hu hv huv

private lemma convexOn_p4CommonLHS_in_p {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (F : RISPrecoder N K) (k : Fin K) (hθ : 0 ≤ (⟪(coeffs.common k).thetaBar, F.common⟫_ℂ).re) :
    ConvexOn ℝ {p : PowerAllocation K | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j}
    (fun p ↦ p4CommonLHS σ2 coeffs p F k) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [show (fun p : PowerAllocation K ↦ p4CommonLHS σ2 coeffs p F k) =
      fun p ↦ (hermitianQuad (coeffs.common k).psiBar F.common / Real.log 2 * p.common -
        2 * ((⟪(coeffs.common k).thetaBar, F.common⟫_ℂ).re / Real.log 2) * Real.sqrt p.common +
        ((coeffs.common k).tBar * σ2 / Real.log 2 + (coeffs.common k).vBar)) + ∑ k' : Fin K,
          (hermitianQuad (coeffs.common k).psiBar (F.priv k') / Real.log 2) * p.priv k' by
    ext p; rw [p4CommonLHS_def, lambdaTerm_def, muCommonTerm_def]
    simp only [add_div, sub_div, sum_mul_div_log2, mul_div_assoc]; ring]
  exact convexOn_powerLinearSubSqrtSum (fun p ↦ p.common) (fun _ hp ↦ hp.1)
    (fun p q a b ↦ by rw [PowerAllocation.add_common, PowerAllocation.smul_common,
      PowerAllocation.smul_common]) _ _ _ (div_nonneg hθ hlog) Finset.univ _

private lemma convexOn_p4PrivateLHS_in_p {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (F : RISPrecoder N K) (k : Fin K) (hθ : 0 ≤ (⟪(coeffs.priv k).thetaBar, F.priv k⟫_ℂ).re) :
    ConvexOn ℝ {p : PowerAllocation K | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j}
    (fun p ↦ p4PrivateLHS σ2 coeffs p F k) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [show (fun p : PowerAllocation K ↦ p4PrivateLHS σ2 coeffs p F k) =
      fun p ↦ (hermitianQuad (coeffs.priv k).psiBar (F.priv k) / Real.log 2 * p.priv k -
        2 * ((⟪(coeffs.priv k).thetaBar, F.priv k⟫_ℂ).re / Real.log 2) * Real.sqrt (p.priv k) +
        ((coeffs.priv k).tBar * σ2 / Real.log 2 + (coeffs.priv k).vBar)) +
        ∑ k' ∈ Finset.univ.erase k,
          (hermitianQuad (coeffs.priv k).psiBar (F.priv k') / Real.log 2) * p.priv k' by
    ext p; rw [p4PrivateLHS_def, lambdaTerm_def, muPrivateTerm_def]
    rw [← Finset.add_sum_erase Finset.univ
      (fun k' : Fin K ↦ p.priv k' * hermitianQuad (coeffs.priv k).psiBar (F.priv k'))
      (Finset.mem_univ k)]
    simp only [add_div, sub_div, sum_mul_div_log2, mul_div_assoc]; ring]
  exact convexOn_powerLinearSubSqrtSum (fun p ↦ p.priv k) (fun _ hp ↦ hp.2 k)
    (fun p q a b ↦ by rw [PowerAllocation.add_priv, PowerAllocation.smul_priv,
      PowerAllocation.smul_priv]) _ _ _ (div_nonneg hθ hlog) (Finset.univ.erase k) _

private lemma convexOn_weightedPrivateSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : ℕ} {S : Set E} (hS : Convex ℝ S) {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (f : E → Fin K → ℝ) (hf : ∀ k, ConvexOn ℝ S (fun x ↦ f x k)) (c : CommonRateAllocation K) :
    ConvexOn ℝ S (fun x ↦ ∑ k : Fin K, u k * (f x k - c.rate k)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h := (hf k).2 hx hy ha hb hab; simp only [smul_eq_mul] at h
  have hrhs : a * (u k * (f x k - c.rate k)) + b * (u k * (f y k - c.rate k)) =
      u k * (a * f x k + b * f y k - c.rate k) := by linear_combination -u k * c.rate k * hab
  rw [hrhs]; exact mul_le_mul_of_nonneg_left (by linarith) (hu k)

/-- Convexity of the Subproblem `(P4.1)` objective in `p` when `u_k ≥ 0` and
`Re(⟪\bar{\theta}_{p,k}, f_k⟫) ≥ 0`. -/
theorem convexOn_p4Objective_in_p {N K : ℕ} (σ2 : ℝ) {u : Fin K → ℝ}
    (hu : ∀ k, 0 ≤ u k) {coeffs : BCDCoeffs N K} {F : RISPrecoder N K}
    (hθ : ∀ k, 0 ≤ (⟪(coeffs.priv k).thetaBar, F.priv k⟫_ℂ).re) (c : CommonRateAllocation K) :
    ConvexOn ℝ {p : PowerAllocation K | 0 ≤ p.common ∧ ∀ j, 0 ≤ p.priv j}
    (fun p ↦ p4Objective σ2 u coeffs p F c) :=
  convexOn_weightedPrivateSum (convex_nonnegPowerSet K) hu
    (fun p k ↦ p4PrivateLHS σ2 coeffs p F k)
    (fun k ↦ convexOn_p4PrivateLHS_in_p σ2 coeffs F k (hθ k)) c

/-- Convexity of the Subproblem `(P4.1)` feasible power set when
`Re(⟪\bar{\theta}_{c,k}, f_c⟫) ≥ 0` and `Re(⟪\bar{\theta}_{p,k}, f_k⟫) ≥ 0`. -/
theorem convex_p4Feasible_in_p {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    {coeffs : BCDCoeffs N K} {F : RISPrecoder N K}
    (hθ : ∀ k, 0 ≤ (⟪(coeffs.common k).thetaBar, F.common⟫_ℂ).re ∧
    0 ≤ (⟪(coeffs.priv k).thetaBar, F.priv k⟫_ℂ).re) (c : CommonRateAllocation K) :
    Convex ℝ {p : PowerAllocation K | IsP4Feasible σ2 P_t R_th coeffs p F c} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, isP4Feasible_iff, PowerAllocation.isFeasible_iff] at hp hq ⊢
  refine ⟨fun k ↦ convex_affine_shift_le (convexOn_p4CommonLHS_in_p σ2 coeffs F k (hθ k).1)
      (fun _ ↦ c.total) (fun _ _ u v h ↦ const_affine_eq _ u v h)
      ⟨hp.2.2.2.1.1, hp.2.2.2.1.2.1⟩ ⟨hq.2.2.2.1.1, hq.2.2.2.1.2.1⟩ ha hb hab (hp.1 k) (hq.1 k),
    fun k ↦ convex_affine_sub_le (convexOn_p4PrivateLHS_in_p σ2 coeffs F k (hθ k).2)
      (fun _ ↦ c.rate k) (fun _ _ u v h ↦ const_affine_eq _ u v h)
      ⟨hp.2.2.2.1.1, hp.2.2.2.1.2.1⟩ ⟨hq.2.2.2.1.1, hq.2.2.2.1.2.1⟩ ha hb hab (hp.2.1 k) (hq.2.1 k),
    hp.2.2.1, ⟨?_, fun j ↦ ?_, ?_⟩, hp.2.2.2.2⟩
  · rw [PowerAllocation.add_common, PowerAllocation.smul_common, PowerAllocation.smul_common]
    exact add_nonneg (mul_nonneg ha hp.2.2.2.1.1) (mul_nonneg hb hq.2.2.2.1.1)
  · rw [PowerAllocation.add_priv, PowerAllocation.smul_priv, PowerAllocation.smul_priv]
    exact add_nonneg (mul_nonneg ha (hp.2.2.2.1.2.1 j)) (mul_nonneg hb (hq.2.2.2.1.2.1 j))
  · have hpriv : ∑ k : Fin K, (a • p + b • q).priv k = ∑ k : Fin K, (a * p.priv k + b * q.priv k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [PowerAllocation.add_priv, PowerAllocation.smul_priv, PowerAllocation.smul_priv]
    rw [PowerAllocation.add_common, PowerAllocation.smul_common, PowerAllocation.smul_common, hpriv,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hp.2.2.2.1.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hq.2.2.2.1.2.2 hb
    have hrhs : a * P_t + b * P_t = P_t := by linear_combination P_t * hab
    linarith

@[fun_prop]
private lemma continuous_p4CommonLHS_in_p {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (F : RISPrecoder N K) (k : Fin K) :
    Continuous (fun p : PowerAllocation K ↦ p4CommonLHS σ2 coeffs p F k) := by
  simp only [p4CommonLHS_def, lambdaTerm_def, muCommonTerm_def]; fun_prop

@[fun_prop]
private lemma continuous_p4PrivateLHS_in_p {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (F : RISPrecoder N K) (k : Fin K) :
    Continuous (fun p : PowerAllocation K ↦ p4PrivateLHS σ2 coeffs p F k) := by
  simp only [p4PrivateLHS_def, lambdaTerm_def, muPrivateTerm_def]; fun_prop

private lemma exists_p4_minimizer {E : Type*} [TopologicalSpace E] {K : ℕ}
    (L₁ L₂ : E → Fin K → ℝ) (hL₁ : ∀ k, Continuous (fun x ↦ L₁ x k))
    (hL₂ : ∀ k, Continuous (fun x ↦ L₂ x k)) (c1 : E → ℝ) (hc1 : Continuous c1)
    (c2 : Fin K → E → ℝ) (hc2 : ∀ k, Continuous (c2 k)) (R_th : Fin K → ℝ)
    {P : E → Prop} (hPclosed : IsClosed {x | P x}) {Kset : Set E} (hK : IsCompact Kset)
    (hsub : ∀ x, (∀ k, L₁ x k + c1 x ≤ 1) → P x → x ∈ Kset)
    {Q : Prop} {x₀ : E} (hx₀ : (∀ k, L₁ x₀ k + c1 x₀ ≤ 1) ∧
    (∀ k, L₂ x₀ k - c2 k x₀ ≤ 1 - R_th k) ∧ P x₀ ∧ Q) {obj : E → ℝ} (hobj : Continuous obj) :
    ∃ x₁, ((∀ k, L₁ x₁ k + c1 x₁ ≤ 1) ∧ (∀ k, L₂ x₁ k - c2 k x₁ ≤ 1 - R_th k) ∧ P x₁ ∧ Q) ∧
    ∀ x, ((∀ k, L₁ x k + c1 x ≤ 1) ∧
    (∀ k, L₂ x k - c2 k x ≤ 1 - R_th k) ∧ P x ∧ Q) → obj x₁ ≤ obj x := by
  let S : Set E := {x | (∀ k, L₁ x k + c1 x ≤ 1) ∧ (∀ k, L₂ x k - c2 k x ≤ 1 - R_th k) ∧ P x ∧ Q}
  have hclosed : IsClosed S := by
    rw [show S = ((⋂ k : Fin K, {x : E | L₁ x k + c1 x ≤ 1}) ∩
        (⋂ k : Fin K, {x : E | L₂ x k - c2 k x ≤ 1 - R_th k})) ∩ {x | P x} ∩
        (Set.ofPred fun _ : E ↦ Q) by
      ext x; simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto]
    exact (((isClosed_iInter fun k ↦ isClosed_le ((hL₁ k).add hc1) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_le ((hL₂ k).sub (hc2 k)) continuous_const)).inter
      hPclosed).inter (isClosed_const_prop _)
  obtain ⟨x₁, hx₁, hmin⟩ := (hK.of_isClosed_subset hclosed
    fun x hx ↦ hsub x hx.1 hx.2.2.1).exists_isMinOn ⟨x₀, hx₀⟩ hobj.continuousOn
  exact ⟨x₁, hx₁, fun x hx ↦ isMinOn_iff.mp hmin x hx⟩

/-- Existence of an optimal power allocation `p₁` solving Subproblem `(P4.1)`. -/
theorem exists_p4_step_p_minimizer {N K : ℕ} (σ2 P_t : ℝ)
    (R_th : Fin K → ℝ) (u : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    {p₀ : PowerAllocation K} (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (hp₀ : IsP4Feasible σ2 P_t R_th coeffs p₀ F c) :
    ∃ p₁, IsP4Feasible σ2 P_t R_th coeffs p₁ F c ∧ ∀ p, IsP4Feasible σ2 P_t R_th coeffs p F c →
    p4Objective σ2 u coeffs p₁ F c ≤ p4Objective σ2 u coeffs p F c := by
  have hPclosed : IsClosed {p : PowerAllocation K | p.IsFeasible P_t} := by
    rw [show {p : PowerAllocation K | p.IsFeasible P_t} = {p : PowerAllocation K | 0 ≤ p.common} ∩
        (⋂ j : Fin K, {p : PowerAllocation K | 0 ≤ p.priv j}) ∩
        {p : PowerAllocation K | p.common + ∑ j : Fin K, p.priv j ≤ P_t} by
      ext p; simp only [PowerAllocation.isFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]; tauto]
    have hbud : Continuous (fun p : PowerAllocation K ↦ p.common + ∑ j : Fin K, p.priv j) := by
      fun_prop
    exact ((isClosed_le continuous_const PowerAllocation.continuous_common).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const
        (PowerAllocation.continuous_priv j))).inter (isClosed_le hbud continuous_const)
  have hcont : Continuous (fun p : PowerAllocation K ↦ p4Objective σ2 u coeffs p F c) := by
    simp only [p4Objective_def]; fun_prop
  obtain ⟨p₁, ⟨h1, h2, hP, hQ1, hQ2⟩, hmin⟩ := exists_p4_minimizer
    (p4CommonLHS σ2 coeffs · F) (p4PrivateLHS σ2 coeffs · F) (by fun_prop) (by fun_prop)
    (fun _ ↦ c.total) continuous_const (fun k _ ↦ c.rate k) (fun _ ↦ continuous_const) R_th
    hPclosed (isCompact_powerFeasibleSet P_t) (fun _ _ hp ↦ hp)
    (Q := c.IsNonneg ∧ F.IsUnitModulus)
    ⟨hp₀.1, hp₀.2.1, hp₀.2.2.2.1, hp₀.2.2.1, hp₀.2.2.2.2⟩ hcont
  exact ⟨p₁, ⟨h1, h2, hQ1, hP, hQ2⟩, fun p hp ↦
    hmin p ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2⟩⟩

private lemma convexOn_hermitianQuad_comp {N K : ℕ}
    (get : RISPrecoder N K → EuclideanSpace ℂ (Fin N)) (hadd : ∀ F G, get (F + G) = get F + get G)
    (hsmul : ∀ (r : ℝ) (F : RISPrecoder N K), get (r • F) = r • get F)
    {Ψ : Matrix (Fin N) (Fin N) ℂ} (hΨ : Ψ.PosSemidef) (α : ℝ) (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (fun F : RISPrecoder N K ↦ α * hermitianQuad Ψ (get F)) := by
  have hq := Optimization.convexOn_re_hermitianQuadForm hΨ convex_univ
  refine ⟨convex_univ, fun F _ G _ a b ha hb hab ↦ ?_⟩
  change α * hermitianQuad Ψ (get (a • F + b • G)) ≤
    a • (α * hermitianQuad Ψ (get F)) + b • (α * hermitianQuad Ψ (get G))
  rw [hadd, hsmul, hsmul]; have h := hq.2 (Set.mem_univ (get F)) (Set.mem_univ (get G)) ha hb hab
  simp only [hermitianQuad_def, smul_eq_mul] at h ⊢; nlinarith

private lemma convexOn_precoderQuadLinear {N K : ℕ}
    {Ψ : Matrix (Fin N) (Fin N) ℂ} (hΨ : Ψ.PosSemidef)
    (α_c : ℝ) (hα_c : 0 ≤ α_c) (α_p : Fin K → ℝ) (hα_p : ∀ k', 0 ≤ α_p k')
    (β : ℝ) (getθ : RISPrecoder N K → EuclideanSpace ℂ (Fin N))
    (hadd : ∀ F G, getθ (F + G) = getθ F + getθ G)
    (hsmul : ∀ (r : ℝ) (F : RISPrecoder N K), getθ (r • F) = (r : ℂ) • getθ F)
    (θ : EuclideanSpace ℂ (Fin N)) (γ : ℝ) : ConvexOn ℝ Set.univ (fun F : RISPrecoder N K ↦
    (α_c * hermitianQuad Ψ F.common + ∑ k' : Fin K, α_p k' * hermitianQuad Ψ (F.priv k') -
    β * (⟪θ, getθ F⟫_ℂ).re) + γ) := by
  have hc := convexOn_hermitianQuad_comp (RISPrecoder.common (K := K))
    RISPrecoder.add_common RISPrecoder.smul_common hΨ α_c hα_c
  have hp := convexOn_finset_sum convex_univ (Finset.univ : Finset (Fin K))
    (fun k' (F : RISPrecoder N K) ↦ α_p k' * hermitianQuad Ψ (F.priv k'))
    fun k' _ ↦ convexOn_hermitianQuad_comp (fun F ↦ F.priv k')
      (fun F G ↦ RISPrecoder.add_priv F G k') (fun r F ↦ RISPrecoder.smul_priv r F k')
      hΨ (α_p k') (hα_p k')
  have hlin : ConvexOn ℝ Set.univ (fun F : RISPrecoder N K ↦ -(β * (⟪θ, getθ F⟫_ℂ).re)) :=
    ⟨convex_univ, fun F _ G _ a b _ _ _ ↦ by
      have hmap : (⟪θ, getθ (a • F + b • G)⟫_ℂ).re =
          a * (⟪θ, getθ F⟫_ℂ).re + b * (⟪θ, getθ G⟫_ℂ).re := by
        rw [hadd, hsmul, hsmul, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      simp only [smul_eq_mul]; rw [hmap]; linarith⟩
  rw [show (fun F : RISPrecoder N K ↦
      (α_c * hermitianQuad Ψ F.common + ∑ k' : Fin K, α_p k' * hermitianQuad Ψ (F.priv k') -
        β * (⟪θ, getθ F⟫_ℂ).re) + γ) = fun F ↦ (α_c * hermitianQuad Ψ F.common +
        ∑ k' : Fin K, α_p k' * hermitianQuad Ψ (F.priv k') +
        (-(β * (⟪θ, getθ F⟫_ℂ).re))) + γ by ext F; ring]
  exact convexOn_add (convexOn_add (convexOn_add hc hp) hlin) (convexOn_const γ convex_univ)

private lemma convexOn_p4CommonLHS_in_F {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (k : Fin K) (hΨ : (coeffs.common k).psiBar.PosSemidef)
    {p : PowerAllocation K} (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) :
    ConvexOn ℝ Set.univ (fun F : RISPrecoder N K ↦ p4CommonLHS σ2 coeffs p F k) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [show (fun F : RISPrecoder N K ↦ p4CommonLHS σ2 coeffs p F k) =
      fun F ↦ ((p.common / Real.log 2) * hermitianQuad (coeffs.common k).psiBar F.common +
        ∑ k' : Fin K, (p.priv k' / Real.log 2) *
          hermitianQuad (coeffs.common k).psiBar (F.priv k') -
        (2 * Real.sqrt p.common / Real.log 2) * (⟪(coeffs.common k).thetaBar, F.common⟫_ℂ).re) +
        ((coeffs.common k).tBar * σ2 / Real.log 2 + (coeffs.common k).vBar) by
    ext F; rw [p4CommonLHS_def, lambdaTerm_def, muCommonTerm_def]
    simp only [add_div, sub_div, Finset.sum_div, mul_div_right_comm]; ring]
  exact convexOn_precoderQuadLinear hΨ (p.common / Real.log 2) (div_nonneg hp_c hlog)
    (fun k' ↦ p.priv k' / Real.log 2) (fun k' ↦ div_nonneg (hp k') hlog)
    (2 * Real.sqrt p.common / Real.log 2) (fun F ↦ F.common) RISPrecoder.add_common
    (fun r F ↦ by rw [RISPrecoder.smul_common]; rfl) (coeffs.common k).thetaBar _

private lemma convexOn_p4PrivateLHS_in_F {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (k : Fin K) (hΨ : (coeffs.priv k).psiBar.PosSemidef)
    {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j) :
    ConvexOn ℝ Set.univ (fun F : RISPrecoder N K ↦ p4PrivateLHS σ2 coeffs p F k) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [show (fun F : RISPrecoder N K ↦ p4PrivateLHS σ2 coeffs p F k) =
      fun F ↦ (0 * hermitianQuad (coeffs.priv k).psiBar F.common +
        ∑ k' : Fin K, (p.priv k' / Real.log 2) *
          hermitianQuad (coeffs.priv k).psiBar (F.priv k') -
        (2 * Real.sqrt (p.priv k) / Real.log 2) * (⟪(coeffs.priv k).thetaBar, F.priv k⟫_ℂ).re) +
        ((coeffs.priv k).tBar * σ2 / Real.log 2 + (coeffs.priv k).vBar) by
    ext F; rw [p4PrivateLHS_def, lambdaTerm_def, muPrivateTerm_def]
    simp only [add_div, sub_div, Finset.sum_div, mul_div_right_comm]; ring]
  exact convexOn_precoderQuadLinear hΨ 0 le_rfl
    (fun k' ↦ p.priv k' / Real.log 2) (fun k' ↦ div_nonneg (hp k') hlog)
    (2 * Real.sqrt (p.priv k) / Real.log 2) (fun F ↦ F.priv k)
    (fun F G ↦ RISPrecoder.add_priv F G k)
    (fun r F ↦ by rw [RISPrecoder.smul_priv]; rfl) (coeffs.priv k).thetaBar _

/-- Convexity of the Subproblem `(P4.2)` objective in `F` when `u_k ≥ 0`, `p_j ≥ 0`, and
`\bar{\Psi}_{p,k} ≽ 0`. -/
theorem convexOn_p4Objective_in_F {N K : ℕ} (σ2 : ℝ) {u : Fin K → ℝ}
    (hu : ∀ k, 0 ≤ u k) {coeffs : BCDCoeffs N K} (hΨ : ∀ k, (coeffs.priv k).psiBar.PosSemidef)
    {p : PowerAllocation K} (hp : ∀ j, 0 ≤ p.priv j)
    (c : CommonRateAllocation K) : ConvexOn ℝ Set.univ (fun F ↦ p4Objective σ2 u coeffs p F c) :=
  convexOn_weightedPrivateSum convex_univ hu
    (fun F k ↦ p4PrivateLHS σ2 coeffs p F k)
    (fun k ↦ convexOn_p4PrivateLHS_in_F σ2 coeffs k (hΨ k) hp) c

private lemma norm_convex_comb_le_one {x y : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(a : ℂ) * x + (b : ℂ) * y‖ ≤ 1 := by
  calc ‖(a : ℂ) * x + (b : ℂ) * y‖ ≤ ‖(a : ℂ) * x‖ + ‖(b : ℂ) * y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by simp [Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- Convexity of the Subproblem `(P4.2)` feasible precoder set when `p_c ≥ 0`, `p_j ≥ 0`,
`\bar{\Psi}_{c,k} ≽ 0`, and `\bar{\Psi}_{p,k} ≽ 0`. -/
theorem convex_p4Feasible_in_F {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ) {coeffs : BCDCoeffs N K}
    (hΨ : ∀ k, (coeffs.common k).psiBar.PosSemidef ∧ (coeffs.priv k).psiBar.PosSemidef)
    {p : PowerAllocation K} (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j)
    (c : CommonRateAllocation K) :
    Convex ℝ {F : RISPrecoder N K | IsP4Feasible σ2 P_t R_th coeffs p F c} := by
  intro F hF G hG a b ha hb hab
  simp only [Set.mem_ofPred_eq, isP4Feasible_iff, RISPrecoder.isUnitModulus_iff] at hF hG ⊢
  refine ⟨fun k ↦ convex_affine_shift_le
      (convexOn_p4CommonLHS_in_F σ2 coeffs k (hΨ k).1 hp_c hp)
      (fun _ ↦ c.total) (fun _ _ u v h ↦ const_affine_eq _ u v h)
      (Set.mem_univ F) (Set.mem_univ G) ha hb hab (hF.1 k) (hG.1 k),
    fun k ↦ convex_affine_sub_le (convexOn_p4PrivateLHS_in_F σ2 coeffs k (hΨ k).2 hp)
      (fun _ ↦ c.rate k) (fun _ _ u v h ↦ const_affine_eq _ u v h)
      (Set.mem_univ F) (Set.mem_univ G) ha hb hab (hF.2.1 k) (hG.2.1 k),
    hF.2.2.1, hF.2.2.2.1, fun n ↦ ?_, fun k n ↦ ?_⟩
  · have hnorm : (a • F + b • G).common n = (a : ℂ) * F.common n + (b : ℂ) * G.common n := by
      rw [RISPrecoder.add_common, RISPrecoder.smul_common, RISPrecoder.smul_common]; rfl
    rw [hnorm]; exact norm_convex_comb_le_one ha hb hab (hF.2.2.2.2.1 n) (hG.2.2.2.2.1 n)
  · have hnorm : (a • F + b • G).priv k n = (a : ℂ) * F.priv k n + (b : ℂ) * G.priv k n := by
      rw [RISPrecoder.add_priv, RISPrecoder.smul_priv, RISPrecoder.smul_priv]; rfl
    rw [hnorm]; exact norm_convex_comb_le_one ha hb hab (hF.2.2.2.2.2 k n) (hG.2.2.2.2.2 k n)

@[fun_prop]
private lemma continuous_p4CommonLHS_in_F {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (k : Fin K) :
    Continuous (fun F : RISPrecoder N K ↦ p4CommonLHS σ2 coeffs p F k) := by
  simp only [p4CommonLHS_def, lambdaTerm_def, muCommonTerm_def]; fun_prop

@[fun_prop]
private lemma continuous_p4PrivateLHS_in_F {N K : ℕ} (σ2 : ℝ) (coeffs : BCDCoeffs N K)
    (p : PowerAllocation K) (k : Fin K) :
    Continuous (fun F : RISPrecoder N K ↦ p4PrivateLHS σ2 coeffs p F k) := by
  simp only [p4PrivateLHS_def, lambdaTerm_def, muPrivateTerm_def]; fun_prop

/-- Existence of an optimal RIS precoder `F₁` solving Subproblem `(P4.2)`. -/
theorem exists_p4_step_F_minimizer {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (u : Fin K → ℝ) (coeffs : BCDCoeffs N K) (p : PowerAllocation K)
    {F₀ : RISPrecoder N K} (c : CommonRateAllocation K)
    (hF₀ : IsP4Feasible σ2 P_t R_th coeffs p F₀ c) :
    ∃ F₁, IsP4Feasible σ2 P_t R_th coeffs p F₁ c ∧ ∀ F, IsP4Feasible σ2 P_t R_th coeffs p F c →
    p4Objective σ2 u coeffs p F₁ c ≤ p4Objective σ2 u coeffs p F c := by
  have hPclosed : IsClosed {F : RISPrecoder N K | F.IsUnitModulus} := by
    rw [show {F : RISPrecoder N K | F.IsUnitModulus} =
        (⋂ n : Fin N, {F : RISPrecoder N K | ‖F.common n‖ ≤ 1}) ∩
        (⋂ k : Fin K, ⋂ n : Fin N, {F : RISPrecoder N K | ‖F.priv k n‖ ≤ 1}) by
      ext F; simp only [RISPrecoder.isUnitModulus_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]]
    exact (isClosed_iInter fun n ↦ isClosed_le ((continuous_apply n).comp
      (EuclideanSpace.equiv (Fin N) ℂ).continuous |>.comp RISPrecoder.continuous_common |>.norm)
      continuous_const).inter (isClosed_iInter fun k ↦ isClosed_iInter fun n ↦ isClosed_le
      ((continuous_apply n).comp (EuclideanSpace.equiv (Fin N) ℂ).continuous |>.comp
        (RISPrecoder.continuous_priv k) |>.norm) continuous_const)
  have hcont : Continuous (fun F : RISPrecoder N K ↦ p4Objective σ2 u coeffs p F c) := by
    simp only [p4Objective_def]; fun_prop
  obtain ⟨F₁, ⟨h1, h2, hP, hQ1, hQ2⟩, hmin⟩ := exists_p4_minimizer
    (p4CommonLHS σ2 coeffs p) (p4PrivateLHS σ2 coeffs p) (by fun_prop) (by fun_prop)
    (fun _ ↦ c.total) continuous_const (fun k _ ↦ c.rate k) (fun _ ↦ continuous_const) R_th
    hPclosed (isCompact_unitModulusSet N K) (fun _ _ hF ↦ hF)
    (Q := c.IsNonneg ∧ p.IsFeasible P_t)
    ⟨hF₀.1, hF₀.2.1, hF₀.2.2.2.2, hF₀.2.2.1, hF₀.2.2.2.1⟩ hcont
  exact ⟨F₁, ⟨h1, h2, hQ1, hQ2, hP⟩, fun F hF ↦
    hmin F ⟨hF.1, hF.2.1, hF.2.2.2.2, hF.2.2.1, hF.2.2.2.1⟩⟩

/-- Convexity of the Subproblem `(P4.3)` objective in `c`. -/
theorem convexOn_p4Objective_in_c {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (coeffs : BCDCoeffs N K) (p : PowerAllocation K) (F : RISPrecoder N K) :
    ConvexOn ℝ Set.univ (fun c ↦ p4Objective σ2 u coeffs p F c) := by
  refine ⟨convex_univ, fun c _ d _ a b _ _ hab ↦ ?_⟩
  simp only [p4Objective_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [CommonRateAllocation.add_rate, CommonRateAllocation.smul_rate,
    CommonRateAllocation.smul_rate]
  have h1 : a * (u k * (p4PrivateLHS σ2 coeffs p F k - c.rate k)) +
      b * (u k * (p4PrivateLHS σ2 coeffs p F k - d.rate k)) =
      u k * ((a + b) * p4PrivateLHS σ2 coeffs p F k - (a * c.rate k + b * d.rate k)) := by ring
  rw [h1, hab, one_mul]

/-- Convexity of the Subproblem `(P4.3)` feasible common-rate set. -/
theorem convex_p4Feasible_in_c {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (coeffs : BCDCoeffs N K) (p : PowerAllocation K) (F : RISPrecoder N K) :
    Convex ℝ {c : CommonRateAllocation K | IsP4Feasible σ2 P_t R_th coeffs p F c} := by
  intro c hc d hd a b ha hb hab
  simp only [Set.mem_ofPred_eq, isP4Feasible_iff, CommonRateAllocation.isNonneg_iff] at hc hd ⊢
  have htot : ∀ x y : CommonRateAllocation K, ∀ u v : ℝ,
      u + v = 1 → (u • x + v • y).total = u * x.total + v * y.total := fun x y u v _ ↦ by
    simp only [CommonRateAllocation.total_def]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [CommonRateAllocation.add_rate, CommonRateAllocation.smul_rate,
        CommonRateAllocation.smul_rate]
  refine ⟨fun k ↦ convex_affine_shift_le (convexOn_const _ convex_univ) CommonRateAllocation.total
      htot (Set.mem_univ c) (Set.mem_univ d) ha hb hab (hc.1 k) (hd.1 k),
    fun k ↦ convex_affine_sub_le (convexOn_const _ convex_univ) (fun c ↦ c.rate k)
      (fun x y u v _ ↦ by
        rw [CommonRateAllocation.add_rate, CommonRateAllocation.smul_rate,
          CommonRateAllocation.smul_rate])
      (Set.mem_univ c) (Set.mem_univ d) ha hb hab (hc.2.1 k) (hd.2.1 k), fun k ↦ by
      rw [CommonRateAllocation.add_rate, CommonRateAllocation.smul_rate,
        CommonRateAllocation.smul_rate]
      exact add_nonneg (mul_nonneg ha (hc.2.2.1 k)) (mul_nonneg hb (hd.2.2.1 k)),
    hc.2.2.2.1, hc.2.2.2.2⟩

/-- Existence of an optimal common-rate allocation `c₁` solving Subproblem `(P4.3)`. -/
theorem exists_p4_step_c_minimizer {N K : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (u : Fin K → ℝ) (coeffs : BCDCoeffs N K) (p : PowerAllocation K)
    (F : RISPrecoder N K) {c₀ : CommonRateAllocation K}
    (hc₀ : IsP4Feasible σ2 P_t R_th coeffs p F c₀) :
    ∃ c₁, IsP4Feasible σ2 P_t R_th coeffs p F c₁ ∧ ∀ c, IsP4Feasible σ2 P_t R_th coeffs p F c →
    p4Objective σ2 u coeffs p F c₁ ≤ p4Objective σ2 u coeffs p F c := by
  let Kset : Set (CommonRateAllocation K) := (CommonRateAllocation.homeomorphFun K) ⁻¹'
    (Set.univ.pi fun k ↦ Set.Icc 0 (1 - p4CommonLHS σ2 coeffs p F k))
  have hK : IsCompact Kset := (CommonRateAllocation.homeomorphFun K).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hPclosed : IsClosed {c : CommonRateAllocation K | c.IsNonneg} := by
    rw [show {c : CommonRateAllocation K | c.IsNonneg} =
        ⋂ k : Fin K, {c : CommonRateAllocation K | 0 ≤ c.rate k} by
      ext c; simp only [CommonRateAllocation.isNonneg_iff, Set.mem_iInter, Set.mem_ofPred_eq]]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const
      (CommonRateAllocation.continuous_rate k)
  have hsub : ∀ c : CommonRateAllocation K,
      (∀ k, p4CommonLHS σ2 coeffs p F k + c.total ≤ 1) → c.IsNonneg → c ∈ Kset := by
    intro c h1 h2
    simp only [Kset, Set.mem_preimage, CommonRateAllocation.coe_homeomorphFun,
      CommonRateAllocation.equivFun_apply, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    intro k
    have hk_le_tot : c.rate k ≤ c.total := by
      rw [CommonRateAllocation.total_def]
      exact Finset.single_le_sum (fun j _ ↦ h2 j) (Finset.mem_univ k)
    exact ⟨h2 k, by linarith [h1 k]⟩
  have hcont : Continuous (fun c : CommonRateAllocation K ↦ p4Objective σ2 u coeffs p F c) := by
    simp only [p4Objective_def]; fun_prop
  simpa only [isP4Feasible_iff, Set.mem_ofPred_eq, and_assoc] using
    exists_p4_minimizer (fun _ ↦ p4CommonLHS σ2 coeffs p F) (fun _ ↦ p4PrivateLHS σ2 coeffs p F)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) CommonRateAllocation.total (by fun_prop)
      (fun k c ↦ c.rate k) CommonRateAllocation.continuous_rate R_th hPclosed hK hsub hc₀ hcont

end SubproblemConvexity

/-! ### BCD Cycle Monotonicity and Algorithm Convergence -/

section BCDConvergence

/-- Existence of a full three-block coordinate descent step `(p, F, c) ↦ (p', F', c')` for
fixed condensed parameters `coeffs`. -/
theorem exists_innerBCD_step {N K : ℕ} (σ2 P_t : ℝ)
    (R_th u : Fin K → ℝ) (coeffs : BCDCoeffs N K)
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    (hfeas : IsP4Feasible σ2 P_t R_th coeffs p F c) :
    ∃ p' F' c', Optimization.IsThreeBlockBCDStep (fun x y z ↦ p4Objective σ2 u coeffs x y z)
    (fun x y z ↦ IsP4Feasible σ2 P_t R_th coeffs x y z) p F c p' F' c' := by
  obtain ⟨p', hp', hp_min⟩ := exists_p4_step_p_minimizer σ2 P_t R_th u coeffs F c hfeas
  obtain ⟨F', hF', hF_min⟩ := exists_p4_step_F_minimizer σ2 P_t R_th u coeffs p' c hp'
  obtain ⟨c', hc', hc_min⟩ := exists_p4_step_c_minimizer σ2 P_t R_th u coeffs p' F' hF'
  exact ⟨p', F', c', Optimization.isThreeBlockBCDStep_iff.mpr
    ⟨hfeas, hp', hp_min, hF', hF_min, hc', hc_min⟩⟩

/-- One outer iteration of Algorithm 1 advancing `(p, F, c)` to `(p', F', c')`. -/
def IsAlgorithm1Step {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (p' : PowerAllocation K) (F' : RISPrecoder N K) (c' : CommonRateAllocation K) : Prop :=
  let G := mmseEqualizerEnsemble σ2 h p F; let Ω := mmseWeightEnsemble σ2 h p F
  let coeffs := computeBCDCoeffs h G Ω
  IsP3Feasible σ2 P_t R_th h p F c G Ω ∧ Optimization.IsThreeBlockBCDStep
      (fun x y z ↦ p4Objective σ2 u coeffs x y z)
      (fun x y z ↦ IsP4Feasible σ2 P_t R_th coeffs x y z) p F c p' F' c'

/-- Definitional equality for `IsAlgorithm1Step`. -/
theorem isAlgorithm1Step_def {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (p' : PowerAllocation K) (F' : RISPrecoder N K) (c' : CommonRateAllocation K) :
    IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c' = (IsP3Feasible σ2 P_t R_th h p F c
    (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) ∧
    Optimization.IsThreeBlockBCDStep (fun x y z ↦ p4Objective σ2 u
    (computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)) x y z)
    (fun x y z ↦ IsP4Feasible σ2 P_t R_th
    (computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)) x y z)
    p F c p' F' c') := rfl

/-- Logical equivalence unfolding `IsAlgorithm1Step`. -/
@[simp] theorem isAlgorithm1Step_iff {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) (p' : PowerAllocation K) (F' : RISPrecoder N K)
    (c' : CommonRateAllocation K) : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c' ↔
    IsP3Feasible σ2 P_t R_th h p F c
    (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) ∧
    Optimization.IsThreeBlockBCDStep (fun x y z ↦ p4Objective σ2 u
    (computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)) x y z)
    (fun x y z ↦ IsP4Feasible σ2 P_t R_th
    (computeBCDCoeffs h (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)) x y z)
    p F c p' F' c' := Iff.rfl

/-- An infinite outer trajectory `(p, F, c)` generated by Algorithm 1. -/
def IsAlgorithm1Seq {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : ℕ → PowerAllocation K) (F : ℕ → RISPrecoder N K)
    (c : ℕ → CommonRateAllocation K) : Prop :=
    ∀ n : ℕ, IsAlgorithm1Step σ2 P_t R_th u h (p n) (F n) (c n) (p (n + 1)) (F (n + 1)) (c (n + 1))

/-- Definitional equality for `IsAlgorithm1Seq`. -/
theorem isAlgorithm1Seq_def {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : ℕ → PowerAllocation K) (F : ℕ → RISPrecoder N K)
    (c : ℕ → CommonRateAllocation K) : IsAlgorithm1Seq σ2 P_t R_th u h p F c = ∀ n : ℕ,
    IsAlgorithm1Step σ2 P_t R_th u h (p n) (F n) (c n) (p (n + 1)) (F (n + 1)) (c (n + 1)) := rfl

/-- Logical equivalence unfolding `IsAlgorithm1Seq`. -/
@[simp] theorem isAlgorithm1Seq_iff {N K M : ℕ} (σ2 P_t : ℝ) (R_th u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : ℕ → PowerAllocation K) (F : ℕ → RISPrecoder N K)
    (c : ℕ → CommonRateAllocation K) : IsAlgorithm1Seq σ2 P_t R_th u h p F c ↔ ∀ n : ℕ,
    IsAlgorithm1Step σ2 P_t R_th u h (p n) (F n) (c n) (p (n + 1)) (F (n + 1)) (c (n + 1)) :=
    Iff.rfl

/-- Preservation of `(P3)` feasibility across an outer Algorithm 1 step. -/
theorem algorithm1_step_p3_feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    IsP3Feasible σ2 P_t R_th h p' F' c'
    (mmseEqualizerEnsemble σ2 h p' F') (mmseWeightEnsemble σ2 h p' F') := by
  rcases hstep with ⟨hp3, hbcd⟩
  have hΩ := mmseWeightEnsemble_isPos hσ h hp3.2.2.2.1.1 hp3.2.2.2.1.2.1 F
  have hp3' := (isP4Feasible_iff_isP3Feasible σ2 P_t R_th h p' F' c' _ hΩ).mp
    (Optimization.isThreeBlockBCDStep_iff.mp hbcd).2.2.2.2.2.1
  rcases rate_feasible_of_p3_feasible hM hσ hp3' with ⟨hc', hp', hF', hcomm', hqos'⟩
  exact p3_feasible_of_rate_feasible hM hσ R_th h hc' hp' hF' hcomm' hqos'

/-- Monotone descent of the WMMSE objective across one outer Algorithm 1 step. -/
theorem algorithm1_step_antitone {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    p3Objective σ2 u h p' F' c' (mmseEqualizerEnsemble σ2 h p' F') (mmseWeightEnsemble σ2 h p' F') ≤
    p3Objective σ2 u h p F c (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) := by
  rcases hstep with ⟨hp3, hbcd⟩
  have hΩ := mmseWeightEnsemble_isPos hσ h hp3.2.2.2.1.1 hp3.2.2.2.1.2.1 F
  have hp4' := (Optimization.isThreeBlockBCDStep_iff.mp hbcd).2.2.2.2.2.1
  have hge := p3Objective_ge_at_mmse hM hσ hu h hp4'.2.2.2.1.2.1 F' c'
    (mmseEqualizerEnsemble σ2 h p F) hΩ
  have hle := hbcd.le; rw [p4Objective_eq_p3Objective, p4Objective_eq_p3Objective] at hle
  exact hge.trans hle

/-- Monotone nonincreasing property of the WMMSE objective along any infinite Algorithm 1
sequence. -/
theorem algorithm1_antitone {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    Antitone (fun n ↦ p3Objective σ2 u h (p n) (F n) (c n)
    (mmseEqualizerEnsemble σ2 h (p n) (F n)) (mmseWeightEnsemble σ2 h (p n) (F n))) :=
    antitone_nat_of_succ_le fun n ↦ algorithm1_step_antitone hM hσ hu (hseq n)

private lemma p3Objective_bddBelow_on_p3Feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ}
    (hσ : 0 < σ2) (R_th : Fin K → ℝ) {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (h : Fin M → ChannelEnsemble N K) : ∃ L : ℝ, ∀ p F c, IsP3Feasible σ2 P_t R_th h p F c
    (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) → L ≤ p3Objective σ2 u h p F c
    (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) := by
  let B : Fin K → ℝ := fun k ↦ (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M
  refine ⟨(∑ k : Fin K, u k) - ∑ k : Fin K, u k * (2 * B k), fun p F c hp3 ↦ ?_⟩
  rcases rate_feasible_of_p3_feasible hM hσ hp3 with ⟨hc, hp, hF, hcomm, _⟩
  rw [p3Objective_eq_at_mmse hM hσ u h hp.2.1 F c]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hswap : (∑ m : Fin M, weightedSumRate σ2 u (h m) p F c) / M =
      ∑ k : Fin K, u k * (c.rate k + (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M) := by
    simp_rw [weightedSumRate_def, userSumRate_def]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : (∑ _m : Fin M, u k * c.rate k) / (M : ℝ) = u k * c.rate k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
    simp_rw [mul_add, Finset.sum_add_distrib, add_div, hconst, ← Finset.mul_sum, mul_div_assoc]
  have hwsr : (∑ m : Fin M, weightedSumRate σ2 u (h m) p F c) / M ≤
      ∑ k : Fin K, u k * (2 * B k) := by
    rw [hswap]; refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hu k)
    have hk_tot : c.rate k ≤ c.total := by
      rw [CommonRateAllocation.total_def]
      exact Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ k)
    have hcomm_le : (∑ m : Fin M, commonRate σ2 (h m k) p F) / M ≤ B k :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ commonRate_le_logb_bound hσ (h m k) hp hF) hMpos.le
    have hpriv_le : (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M ≤ B k :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ privateRate_le_logb_bound hσ (h m k) hp hF k) hMpos.le
    linarith [hk_tot.trans ((hcomm k).trans hcomm_le)]
  linarith

/-- Convergence of the WMMSE objective sequence along any infinite Algorithm 1 trajectory to its
infimum. -/
theorem algorithm1_tendsto {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    Filter.Tendsto (fun n ↦ p3Objective σ2 u h (p n) (F n) (c n)
    (mmseEqualizerEnsemble σ2 h (p n) (F n)) (mmseWeightEnsemble σ2 h (p n) (F n)))
    Filter.atTop (nhds (⨅ n, p3Objective σ2 u h (p n) (F n) (c n)
    (mmseEqualizerEnsemble σ2 h (p n) (F n)) (mmseWeightEnsemble σ2 h (p n) (F n)))) := by
  obtain ⟨L, hL⟩ := p3Objective_bddBelow_on_p3Feasible hM hσ R_th hu h
  have hbdd : BddBelow (Set.range fun n ↦ p3Objective σ2 u h (p n) (F n) (c n)
      (mmseEqualizerEnsemble σ2 h (p n) (F n)) (mmseWeightEnsemble σ2 h (p n) (F n))) :=
    ⟨L, by rintro _ ⟨n, rfl⟩; exact hL (p n) (F n) (c n) (hseq n).1⟩
  exact tendsto_atTop_ciInf (algorithm1_antitone hM hσ hu hseq) hbdd

/-- Existence of an infinite Algorithm 1 trajectory starting from any initial feasible point. -/
theorem exists_algorithm1Seq {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (R_th u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p₀ : PowerAllocation K) (F₀ : RISPrecoder N K) (c₀ : CommonRateAllocation K)
    (hinit : IsP3Feasible σ2 P_t R_th h p₀ F₀ c₀
    (mmseEqualizerEnsemble σ2 h p₀ F₀) (mmseWeightEnsemble σ2 h p₀ F₀)) :
    ∃ p F c, p 0 = p₀ ∧ F 0 = F₀ ∧ c 0 = c₀ ∧ IsAlgorithm1Seq σ2 P_t R_th u h p F c := by
  let State := {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K //
    IsP3Feasible σ2 P_t R_th h q.1 q.2.1 q.2.2
      (mmseEqualizerEnsemble σ2 h q.1 q.2.1) (mmseWeightEnsemble σ2 h q.1 q.2.1)}
  have hnext : ∀ s : State, ∃ s' : State,
      IsAlgorithm1Step σ2 P_t R_th u h s.1.1 s.1.2.1 s.1.2.2 s'.1.1 s'.1.2.1 s'.1.2.2 := by
    rintro ⟨⟨p, F, c⟩, hp3⟩
    have hΩ := mmseWeightEnsemble_isPos hσ h hp3.2.2.2.1.1 hp3.2.2.2.1.2.1 F
    have hp4 := (isP4Feasible_iff_isP3Feasible σ2 P_t R_th h p F c _ hΩ).mpr hp3
    obtain ⟨p', F', c', hbcd⟩ := exists_innerBCD_step σ2 P_t R_th u _ hp4
    have hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c' := ⟨hp3, hbcd⟩
    exact ⟨⟨(p', F', c'), algorithm1_step_p3_feasible hM hσ hstep⟩, hstep⟩
  choose step hstep using hnext; let traj : ℕ → State := fun n ↦ step^[n] ⟨(p₀, F₀, c₀), hinit⟩
  refine ⟨fun n ↦ (traj n).1.1, fun n ↦ (traj n).1.2.1, fun n ↦ (traj n).1.2.2,
    rfl, rfl, rfl, fun n ↦ ?_⟩
  have hsucc : traj (n + 1) = step (traj n) :=
    Function.iterate_succ_apply' step n ⟨(p₀, F₀, c₀), hinit⟩
  change IsAlgorithm1Step σ2 P_t R_th u h (traj n).1.1 (traj n).1.2.1 (traj n).1.2.2
    (traj (n + 1)).1.1 (traj (n + 1)).1.2.1 (traj (n + 1)).1.2.2
  rw [hsucc]; exact hstep (traj n)

/-- Non-vacuity witness instantiating `computeBCDCoeffs`, `IsP4Feasible`, subproblem convexity
hypotheses, and `IsAlgorithm1Step` with strict objective decrease and strict WASR increase on a
non-degenerate `2`-subarray, `2`-user, `2`-sample system (`N = 2`, `K = 2`, `M = 2`, `σ^2 = 1`,
`P_t = 2`, `R_k^{th} = 1 / 2`). -/
theorem exists_nondegenerate_bcd_step :
    ∃ (h : Fin 2 → ChannelEnsemble 2 2) (p₀ : PowerAllocation 2) (F₀ : RISPrecoder 2 2)
    (c₀ : CommonRateAllocation 2) (p₁ : PowerAllocation 2) (F₁ : RISPrecoder 2 2)
    (c₁ : CommonRateAllocation 2),
    let G₀ := mmseEqualizerEnsemble (1 : ℝ) h p₀ F₀
    let Ω₀ := mmseWeightEnsemble (1 : ℝ) h p₀ F₀
    let G₁ := mmseEqualizerEnsemble (1 : ℝ) h p₁ F₁
    let Ω₁ := mmseWeightEnsemble (1 : ℝ) h p₁ F₁
    let coeffs := computeBCDCoeffs h G₀ Ω₀
    (∀ k, (coeffs.common k).psiBar.PosSemidef ∧ (coeffs.priv k).psiBar.PosSemidef) ∧
    (∀ k, 0 ≤ (⟪(coeffs.common k).thetaBar, F₀.common⟫_ℂ).re ∧
      0 ≤ (⟪(coeffs.priv k).thetaBar, F₀.priv k⟫_ℂ).re) ∧
    IsAlgorithm1Step (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ))
      h p₀ F₀ c₀ p₁ F₁ c₁ ∧
    p3Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p₁ F₁ c₁ G₁ Ω₁ <
      p3Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p₀ F₀ c₀ G₀ Ω₀ ∧
    (∑ m : Fin 2, weightedSumRate (1 : ℝ) (fun _ ↦ (1 : ℝ)) (h m) p₀ F₀ c₀) / 2 <
      (∑ m : Fin 2, weightedSumRate (1 : ℝ) (fun _ ↦ (1 : ℝ)) (h m) p₁ F₁ c₁) / 2 := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun n ↦ if n = k then 1 else 0)
  let h : Fin 2 → ChannelEnsemble 2 2 := fun _ ↦ e
  let p₀ : PowerAllocation 2 := ⟨0, fun _ ↦ 1 / 2⟩
  let p' : PowerAllocation 2 := ⟨0, fun _ ↦ 1⟩
  let F₀ : RISPrecoder 2 2 := ⟨e 0, e⟩
  let c₀ : CommonRateAllocation 2 := ⟨fun _ ↦ 0⟩
  have hinner : ∀ j k : Fin 2, ⟪e j, e k⟫_ℂ = if j = k then 1 else 0 := fun j k ↦ by
    rw [PiLp.inner_apply]; fin_cases j <;> fin_cases k <;> simp [e]
  have hpriv : ∀ (m k : Fin 2), privateRate (1 : ℝ) (h m k) p₀ F₀ k = Real.logb 2 (3 / 2) := by
    intro m k
    rw [privateRate_def, privateSINR_def, privateSignalPower_def, interfPrivatePower_def]
    have hself : ⟪h m k, F₀.priv k⟫_ℂ = 1 := by change ⟪e k, e k⟫_ℂ = 1; rw [hinner]; simp
    have herase : ∑ j ∈ Finset.univ.erase k,
        p₀.priv j * Complex.normSq ⟪h m k, F₀.priv j⟫_ℂ = 0 := by
      fin_cases k <;> simp [h, p₀, F₀, hinner]
    rw [hself, herase]; simp [p₀]; norm_num
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_half : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
    have hsq : Real.log 2 < Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at hsq
    rw [Real.logb]; exact (lt_div_iff₀ h2pos).mpr (by linarith)
  have hp₀_feas : p₀.IsFeasible 2 := ⟨le_rfl, fun _ ↦ by norm_num [p₀], by simp [p₀]⟩
  have hp'_feas : p'.IsFeasible 2 := ⟨le_rfl, fun _ ↦ zero_le_one, by simp [p']⟩
  have hF₀_unit : F₀.IsUnitModulus :=
    ⟨fun n ↦ by fin_cases n <;> simp [F₀, e],
     fun k n ↦ by fin_cases k <;> fin_cases n <;> simp [F₀, e]⟩
  have hp3₀ : IsP3Feasible (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) h p₀ F₀ c₀
      (mmseEqualizerEnsemble (1 : ℝ) h p₀ F₀) (mmseWeightEnsemble (1 : ℝ) h p₀ F₀) := by
    refine p3_feasible_of_rate_feasible (by norm_num) zero_lt_one _ h (fun _ ↦ le_rfl) hp₀_feas
      hF₀_unit (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [CommonRateAllocation.total_def]; simp only [c₀, Finset.sum_const_zero]
      exact div_nonneg (Finset.sum_nonneg fun m _ ↦
        commonRate_nonneg zero_le_one (h m k) le_rfl (fun _ ↦ by norm_num [p₀]) F₀)
        (by norm_num)
    · simp only [c₀, hpriv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  have hΩ₀ := mmseWeightEnsemble_isPos zero_lt_one h hp₀_feas.1 hp₀_feas.2.1 F₀
  have hp4₀ := (isP4Feasible_iff_isP3Feasible (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ))
    h p₀ F₀ c₀ _ hΩ₀).mpr hp3₀
  obtain ⟨p₁, F₁, c₁, hbcd⟩ := exists_innerBCD_step (1 : ℝ) (2 : ℝ)
    (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) _ hp4₀
  let G₀ := mmseEqualizerEnsemble (1 : ℝ) h p₀ F₀
  let Ω₀ := mmseWeightEnsemble (1 : ℝ) h p₀ F₀
  have hG₀_comm : ∀ m k, G₀.common m k = 0 := fun m k ↦ by
    simp [G₀, mmseEqualizerEnsemble_def, mmseCommonEqualizer_def, p₀]
  have hΩ₀_comm : ∀ m k, Ω₀.common m k = 1 := fun m k ↦ by
    have hmse0 : commonMSE (1 : ℝ) (h m k) p₀ F₀ 0 = 1 := by simp [commonMSE_def]
    simp only [Ω₀, mmseWeightEnsemble_def, mmseCommonWeight_def]
    change (commonMSE (1 : ℝ) (h m k) p₀ F₀ (G₀.common m k))⁻¹ = 1
    rw [hG₀_comm m k, hmse0, inv_one]
  have hcomm_p' : ∀ k : Fin 2, saaCommonWMSE (1 : ℝ) h p' F₀ G₀ Ω₀ k = 1 := fun k ↦ by
    rw [saaCommonWMSE_def]
    have hterm : ∀ m : Fin 2, commonWMSE (1 : ℝ) (h m k) p' F₀ (G₀.common m k) (Ω₀.common m k) =
        1 := fun m ↦ by
      rw [commonWMSE_def, hG₀_comm m k, hΩ₀_comm m k]
      have hmse1 : commonMSE (1 : ℝ) (h m k) p' F₀ 0 = 1 := by simp [commonMSE_def]
      simp [Optimization.bitWMSE_def, hmse1]
    simp_rw [hterm]
    norm_num
  have hinterf_p0 : ∀ m k, interfPrivatePower (1 : ℝ) (h m k) p₀ F₀ k = 1 := fun m k ↦ by
    rw [interfPrivatePower_def]
    fin_cases k <;> simp [h, p₀, F₀, hinner]
  have htot_p0 : ∀ m k, totalPrivatePower (1 : ℝ) (h m k) p₀ F₀ = 3 / 2 := fun m k ↦ by
    have hsub := interfPrivatePower_eq_totalPrivatePower_sub (1 : ℝ) (h m k) p₀ F₀ k
    have hsig : privateSignalPower (h m k) p₀ F₀ k = 1 / 2 := by
      rw [privateSignalPower_def]
      have hself : ⟪h m k, F₀.priv k⟫_ℂ = 1 := by change ⟪e k, e k⟫_ℂ = 1; rw [hinner]; simp
      rw [hself, Complex.normSq_one]
      norm_num [p₀]
    linarith [hinterf_p0 m k]
  have hG₀_priv : ∀ m k, G₀.priv m k = (((2 / 3) * Real.sqrt (1 / 2) : ℝ) : ℂ) := fun m k ↦ by
    have hself : ⟪h m k, F₀.priv k⟫_ℂ = 1 := by change ⟪e k, e k⟫_ℂ = 1; rw [hinner]; simp
    simp only [G₀, mmseEqualizerEnsemble_def, mmsePrivateEqualizer_def, hself, htot_p0 m k]
    have hp_val : p₀.priv k = 1 / 2 := rfl
    rw [hp_val, star_one, mul_one]
    push_cast
    ring
  have hΩ₀_priv : ∀ m k, Ω₀.priv m k = 3 / 2 := fun m k ↦ by
    have hmse : privateMSE (1 : ℝ) (h m k) p₀ F₀ k (G₀.priv m k) = 2 / 3 := by
      change privateMSE (1 : ℝ) (h m k) p₀ F₀ k (mmsePrivateEqualizer (1 : ℝ) (h m k) p₀ F₀ k) =
        2 / 3
      rw [privateMSE_mmse_eq zero_lt_one (h m k) hp₀_feas.2.1 F₀ k, hinterf_p0 m k, htot_p0 m k]
      norm_num
    simp only [Ω₀, mmseWeightEnsemble_def, mmsePrivateWeight_def]
    change (privateMSE (1 : ℝ) (h m k) p₀ F₀ k (G₀.priv m k))⁻¹ = 3 / 2
    rw [hmse]
    norm_num
  have hinterf_p' : ∀ m k, interfPrivatePower (1 : ℝ) (h m k) p' F₀ k = 1 := fun m k ↦ by
    rw [interfPrivatePower_def]
    fin_cases k <;> simp [h, p', F₀, hinner]
  have htot_p' : ∀ m k, totalPrivatePower (1 : ℝ) (h m k) p' F₀ = 2 := fun m k ↦ by
    have hsub := interfPrivatePower_eq_totalPrivatePower_sub (1 : ℝ) (h m k) p' F₀ k
    have hsig : privateSignalPower (h m k) p' F₀ k = 1 := by
      rw [privateSignalPower_def]
      have hself : ⟪h m k, F₀.priv k⟫_ℂ = 1 := by change ⟪e k, e k⟫_ℂ = 1; rw [hinner]; simp
      rw [hself, Complex.normSq_one]
      norm_num [p']
    linarith [hinterf_p' m k]
  have hmse_lt : ∀ m k,
      privateMSE (1 : ℝ) (h m k) p' F₀ k (G₀.priv m k) <
        privateMSE (1 : ℝ) (h m k) p₀ F₀ k (G₀.priv m k) := by
    intro m k
    have hself : ⟪h m k, F₀.priv k⟫_ℂ = 1 := by change ⟪e k, e k⟫_ℂ = 1; rw [hinner]; simp
    have hmse0 : privateMSE (1 : ℝ) (h m k) p₀ F₀ k (G₀.priv m k) = 2 / 3 := by
      change privateMSE (1 : ℝ) (h m k) p₀ F₀ k (mmsePrivateEqualizer (1 : ℝ) (h m k) p₀ F₀ k) =
        2 / 3
      rw [privateMSE_mmse_eq zero_lt_one (h m k) hp₀_feas.2.1 F₀ k, hinterf_p0 m k, htot_p0 m k]
      norm_num
    have hmse' : privateMSE (1 : ℝ) (h m k) p' F₀ k (G₀.priv m k) =
        13 / 9 - (4 / 3) * Real.sqrt (1 / 2) := by
      rw [privateMSE_def, htot_p' m k, hself, hG₀_priv m k]
      have hp_val : p'.priv k = 1 := rfl
      rw [hp_val, Real.sqrt_one, Complex.normSq_ofReal]
      have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
      simp only [Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_re]
      linarith [hsq]
    have hsqrt_gt : (7 / 12 : ℝ) < Real.sqrt (1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hmse0, hmse']
    linarith
  have hpriv_lt : ∀ k : Fin 2,
      saaPrivateWMSE (1 : ℝ) h p' F₀ G₀ Ω₀ k < saaPrivateWMSE (1 : ℝ) h p₀ F₀ G₀ Ω₀ k := by
    intro k
    rw [saaPrivateWMSE_def, saaPrivateWMSE_def]
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun m _ ↦ le_of_lt ?_)
      ⟨0, Finset.mem_univ _, ?_⟩) (by norm_num)
    · rw [privateWMSE_def, privateWMSE_def, Optimization.bitWMSE_def, Optimization.bitWMSE_def,
        hΩ₀_priv]
      linarith [div_lt_div_of_pos_right (by linarith [hmse_lt m k] :
        (3 / 2 : ℝ) * privateMSE (1 : ℝ) (h m k) p' F₀ k (G₀.priv m k) - 1 <
        (3 / 2 : ℝ) * privateMSE (1 : ℝ) (h m k) p₀ F₀ k (G₀.priv m k) - 1) h2pos]
    · rw [privateWMSE_def, privateWMSE_def, Optimization.bitWMSE_def, Optimization.bitWMSE_def,
        hΩ₀_priv]
      linarith [div_lt_div_of_pos_right (by linarith [hmse_lt 0 k] :
        (3 / 2 : ℝ) * privateMSE (1 : ℝ) (h 0 k) p' F₀ k (G₀.priv 0 k) - 1 <
        (3 / 2 : ℝ) * privateMSE (1 : ℝ) (h 0 k) p₀ F₀ k (G₀.priv 0 k) - 1) h2pos]
  have hpriv_p0 : ∀ k : Fin 2, saaPrivateWMSE (1 : ℝ) h p₀ F₀ G₀ Ω₀ k =
      1 - Real.logb 2 (3 / 2) := fun k ↦ by
    dsimp only [G₀, Ω₀]
    rw [saaPrivateWMSE_mmse_eq (by norm_num) zero_lt_one h hp₀_feas.2.1 F₀ k]
    simp_rw [hpriv]
    norm_num
  have hp3' : IsP3Feasible (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) h p' F₀ c₀ G₀ Ω₀ := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ le_rfl, hp'_feas, hF₀_unit, hΩ₀⟩
    · rw [hcomm_p' k, CommonRateAllocation.total_def]
      simp [c₀]
    · simp only [c₀]
      linarith [hpriv_lt k, hpriv_p0 k, hlog_half]
  have hp4' : IsP4Feasible (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ))
      (computeBCDCoeffs h G₀ Ω₀) p' F₀ c₀ :=
    (isP4Feasible_iff_isP3Feasible (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ))
      h p' F₀ c₀ G₀ hΩ₀).mpr hp3'
  have hp4_lt :
      p4Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) (computeBCDCoeffs h G₀ Ω₀) p' F₀ c₀ <
      p4Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) (computeBCDCoeffs h G₀ Ω₀) p₀ F₀ c₀ := by
    rw [p4Objective_eq_p3Objective, p4Objective_eq_p3Objective, p3Objective_def, p3Objective_def]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · simp only [one_mul, c₀]
      linarith [hpriv_lt k]
    · simp only [one_mul, c₀]
      linarith [hpriv_lt 0]
  have hbcd' := Optimization.isThreeBlockBCDStep_iff.mp hbcd
  have hp4_strict :
      p4Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) (computeBCDCoeffs h G₀ Ω₀) p₁ F₁ c₁ <
      p4Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) (computeBCDCoeffs h G₀ Ω₀) p₀ F₀ c₀ :=
    (hbcd.step3_le.trans hbcd.step2_le).trans_lt ((hbcd'.2.2.1 p' hp4').trans_lt hp4_lt)
  have hp₁_priv : ∀ j, 0 ≤ p₁.priv j := hbcd'.2.2.2.2.2.1.2.2.2.1.2.1
  have hp3_strict :
      p3Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p₁ F₁ c₁
        (mmseEqualizerEnsemble (1 : ℝ) h p₁ F₁) (mmseWeightEnsemble (1 : ℝ) h p₁ F₁) <
      p3Objective (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p₀ F₀ c₀ G₀ Ω₀ := by
    have hge := p3Objective_ge_at_mmse (by norm_num) zero_lt_one (fun _ ↦ zero_le_one) h
      hp₁_priv F₁ c₁ G₀ hΩ₀
    rw [p4Objective_eq_p3Objective, p4Objective_eq_p3Objective] at hp4_strict
    exact hge.trans_lt hp4_strict
  have hwasr_strict :
      (∑ m : Fin 2, weightedSumRate (1 : ℝ) (fun _ ↦ (1 : ℝ)) (h m) p₀ F₀ c₀) / 2 <
      (∑ m : Fin 2, weightedSumRate (1 : ℝ) (fun _ ↦ (1 : ℝ)) (h m) p₁ F₁ c₁) / 2 := by
    have h0 := hp3_strict
    rw [p3Objective_eq_at_mmse (by norm_num) zero_lt_one (fun _ ↦ (1 : ℝ)) h hp₁_priv F₁ c₁,
      p3Objective_eq_at_mmse (by norm_num) zero_lt_one (fun _ ↦ (1 : ℝ)) h
        hp₀_feas.2.1 F₀ c₀] at h0
    linarith
  exact ⟨h, p₀, F₀, c₀, p₁, F₁, c₁,
    fun k ↦ ⟨posSemidef_psiBar_common h _ hΩ₀ k, posSemidef_psiBar_priv h _ hΩ₀ k⟩,
    fun k ↦ ⟨(mmse_thetaBar_common_inner_nonneg zero_lt_one h hp₀_feas.1 hp₀_feas.2.1 F₀ k).1,
      (mmse_thetaBar_priv_inner_nonneg zero_lt_one h hp₀_feas.2.1 F₀ k).1⟩,
    ⟨hp3₀, hbcd⟩, hp3_strict, hwasr_strict⟩

end BCDConvergence

end

end Papers.arxiv_2307_12307
