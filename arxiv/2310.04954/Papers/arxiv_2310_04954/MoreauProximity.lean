module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import PaperLib.Optimization.SparseSphere.Basic
import Mathlib.Data.EReal.Operations

/-!
# Moreau Envelopes, Proximity Operators, and Sparsity-Inducing Regularizers

Formalization under standard Lean axioms of Section 2.1 (Moreau envelopes, proximity operators,
$\ell_1$ soft-thresholding, and sparsity-inducing regularizers) of Zhi-Yong Wang and Hing Cheung So,
*A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion*
(`arXiv:2310.04954v1`).

## Main declarations

* **Moreau envelopes and proximity operators**: `moreauObj`, `moreauEnv`, `IsProxMinimizer`,
  together with real-valued counterparts `moreauObjReal`, `moreauEnvReal`, `IsProxMinimizerReal`,
  minimizer-value characterizations, `EReal` coercion bridges, and canonical bridges
  `moreauEnv_eq_mul_moreauYosida`, `isProxMinimizer_iff_mem_moreauYosidaResolvent`, and
  `moreauEnvReal_eq_mul_moreauEnvelope`.
* **Soft-thresholding and sparsity-inducing regularizers (SIRs)**: bias identity
  `sub_softThreshold_of_le`, sign-magnitude Eq. (3) representation `softThreshold_eq_sign_mul_max`,
  global proximal optimality `isMinOn_moreauObjReal_abs`, and uniqueness
  `isProxMinimizerReal_abs_iff` for `abs` via `Real.softThreshold`; predicates
  `IsSparsityInducing` and `IsSparsityInducingReg` with proofs `softThreshold_isSparsityInducing`
  and `abs_isSparsityInducingReg`.

## Source correspondence

Corresponds to Section 2.1 (`\label{sec:pro-for}`, Eqs. (1)–(3)) of
`ICASSP2024_2.tex`:
* Eq. `\label{Def_Pro}`: `moreauObj`, `moreauEnv`, `moreauObjReal`, `moreauEnvReal`.
* Eq. `\label{R-LSp}`: `IsProxMinimizer`, `IsProxMinimizerReal`.
* Eq. `\label{Pro-L1}`: `Real.softThreshold`, `softThreshold_eq_sign_mul_max`,
  `isMinOn_moreauObjReal_abs`, `isProxMinimizerReal_abs_iff`.
* SIR definition and $\ell_1$ SIR property: `IsSparsityInducing`, `IsSparsityInducingReg`,
  `softThreshold_isSparsityInducing`, `abs_isSparsityInducingReg`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04954

/-! ### 1. Moreau Envelopes and Proximity Operators -/

section MoreauProximity

/-- Extended-real Moreau proximal objective `(x - y) ^ 2 / 2 + lam * φ y` for regularizer `φ`,
regularization parameter `lam`, query point `x`, and candidate point `y`. -/
noncomputable def moreauObj (φ : ℝ → EReal) (lam x y : ℝ) : EReal :=
  ((x - y) ^ 2 / 2 : ℝ) + (lam : EReal) * φ y

/-- Definitional expansion of `moreauObj`. -/
theorem moreauObj_def (φ : ℝ → EReal) (lam x y : ℝ) :
    moreauObj φ lam x y = ((x - y) ^ 2 / 2 : ℝ) + (lam : EReal) * φ y :=
  rfl

@[simp, grind =]
theorem moreauObj_apply (φ : ℝ → EReal) (lam x y : ℝ) :
    moreauObj φ lam x y = ((x - y) ^ 2 / 2 : ℝ) + (lam : EReal) * φ y :=
  rfl

/-- Extended-real Moreau envelope `⨅ y : ℝ, (x - y) ^ 2 / 2 + lam * φ y` of a regularizer `φ`. -/
noncomputable def moreauEnv (φ : ℝ → EReal) (lam x : ℝ) : EReal :=
  ⨅ y : ℝ, moreauObj φ lam x y

/-- Definitional expansion of `moreauEnv`. -/
theorem moreauEnv_def (φ : ℝ → EReal) (lam x : ℝ) :
    moreauEnv φ lam x = ⨅ y : ℝ, moreauObj φ lam x y :=
  rfl

/-- Every candidate evaluation `moreauObj φ lam x y` upper-bounds `moreauEnv φ lam x`. -/
theorem moreauEnv_le (φ : ℝ → EReal) (lam x y : ℝ) :
    moreauEnv φ lam x ≤ moreauObj φ lam x y :=
  iInf_le _ y

/-- Predicate asserting that `y` globally minimizes the extended-real proximal objective
`moreauObj φ lam x` over `ℝ`. -/
def IsProxMinimizer (φ : ℝ → EReal) (lam x y : ℝ) : Prop :=
  IsMinOn (moreauObj φ lam x) Set.univ y

/-- Definitional expansion of `IsProxMinimizer`. -/
theorem isProxMinimizer_def (φ : ℝ → EReal) (lam x y : ℝ) :
    IsProxMinimizer φ lam x y ↔ IsMinOn (moreauObj φ lam x) Set.univ y :=
  Iff.rfl

@[simp, grind =]
theorem isProxMinimizer_iff (φ : ℝ → EReal) (lam x y : ℝ) :
    IsProxMinimizer φ lam x y ↔ IsMinOn (moreauObj φ lam x) Set.univ y :=
  Iff.rfl

/-- Universal inequality characterization of `IsProxMinimizer`. -/
theorem isProxMinimizer_iff_forall (φ : ℝ → EReal) (lam x y : ℝ) :
    IsProxMinimizer φ lam x y ↔ ∀ z : ℝ, moreauObj φ lam x y ≤ moreauObj φ lam x z :=
  isMinOn_univ_iff

/-- If `y` is a proximal minimizer of `φ` at `(lam, x)`, then `moreauEnv φ lam x` equals
`moreauObj φ lam x y`. -/
theorem moreauEnv_eq_of_isProxMinimizer {φ : ℝ → EReal} {lam x y : ℝ}
    (h : IsProxMinimizer φ lam x y) :
    moreauEnv φ lam x = moreauObj φ lam x y :=
  le_antisymm (moreauEnv_le φ lam x y) (le_iInf fun z ↦ isMinOn_univ_iff.mp h z)

/-- A point `y` is a proximal minimizer of `φ` at `(lam, x)` if and only if `moreauEnv φ lam x`
attains `moreauObj φ lam x y`. -/
theorem isProxMinimizer_iff_moreauEnv_eq (φ : ℝ → EReal) (lam x y : ℝ) :
    IsProxMinimizer φ lam x y ↔ moreauEnv φ lam x = moreauObj φ lam x y := by
  refine ⟨moreauEnv_eq_of_isProxMinimizer, fun h ↦ isMinOn_univ_iff.mpr fun z ↦ ?_⟩
  rw [← h]
  exact moreauEnv_le φ lam x z

/-- Real-valued Moreau proximal objective `(x - y) ^ 2 / 2 + lam * φ y` for `φ : ℝ → ℝ`. -/
noncomputable def moreauObjReal (φ : ℝ → ℝ) (lam x y : ℝ) : ℝ :=
  (x - y) ^ 2 / 2 + lam * φ y

/-- Definitional expansion of `moreauObjReal`. -/
theorem moreauObjReal_def (φ : ℝ → ℝ) (lam x y : ℝ) :
    moreauObjReal φ lam x y = (x - y) ^ 2 / 2 + lam * φ y :=
  rfl

@[simp, grind =]
theorem moreauObjReal_apply (φ : ℝ → ℝ) (lam x y : ℝ) :
    moreauObjReal φ lam x y = (x - y) ^ 2 / 2 + lam * φ y :=
  rfl

/-- Real-valued Moreau envelope `⨅ y : ℝ, (x - y) ^ 2 / 2 + lam * φ y` for `φ : ℝ → ℝ`. -/
noncomputable def moreauEnvReal (φ : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  ⨅ y : ℝ, moreauObjReal φ lam x y

/-- Definitional expansion of `moreauEnvReal`. -/
theorem moreauEnvReal_def (φ : ℝ → ℝ) (lam x : ℝ) :
    moreauEnvReal φ lam x = ⨅ y : ℝ, moreauObjReal φ lam x y :=
  rfl

/-- Predicate asserting that `y` globally minimizes `moreauObjReal φ lam x` over `ℝ`. -/
def IsProxMinimizerReal (φ : ℝ → ℝ) (lam x y : ℝ) : Prop :=
  IsMinOn (moreauObjReal φ lam x) Set.univ y

/-- Definitional expansion of `IsProxMinimizerReal`. -/
theorem isProxMinimizerReal_def (φ : ℝ → ℝ) (lam x y : ℝ) :
    IsProxMinimizerReal φ lam x y ↔ IsMinOn (moreauObjReal φ lam x) Set.univ y :=
  Iff.rfl

@[simp, grind =]
theorem isProxMinimizerReal_iff (φ : ℝ → ℝ) (lam x y : ℝ) :
    IsProxMinimizerReal φ lam x y ↔ IsMinOn (moreauObjReal φ lam x) Set.univ y :=
  Iff.rfl

/-- Universal inequality characterization of `IsProxMinimizerReal`. -/
theorem isProxMinimizerReal_iff_forall (φ : ℝ → ℝ) (lam x y : ℝ) :
    IsProxMinimizerReal φ lam x y ↔ ∀ z : ℝ, moreauObjReal φ lam x y ≤ moreauObjReal φ lam x z :=
  isMinOn_univ_iff

/-- If `y` minimizes `moreauObjReal φ lam x` over `ℝ`, then `moreauEnvReal φ lam x` equals
`moreauObjReal φ lam x y`. -/
theorem moreauEnvReal_eq_of_isProxMinimizerReal {φ : ℝ → ℝ} {lam x y : ℝ}
    (h : IsProxMinimizerReal φ lam x y) :
    moreauEnvReal φ lam x = moreauObjReal φ lam x y := by
  have hmin : ∀ z : ℝ, moreauObjReal φ lam x y ≤ moreauObjReal φ lam x z :=
    isMinOn_univ_iff.mp h
  have hbdd : BddBelow (Set.range (moreauObjReal φ lam x)) :=
    ⟨moreauObjReal φ lam x y, Set.forall_mem_range.mpr hmin⟩
  exact le_antisymm (ciInf_le hbdd y) (le_ciInf hmin)

/-- Coercion compatibility between `moreauObjReal` and `moreauObj`. -/
theorem moreauObj_coe (φ : ℝ → ℝ) (lam x y : ℝ) :
    moreauObj (fun z ↦ (φ z : EReal)) lam x y = (moreauObjReal φ lam x y : EReal) := by
  rw [moreauObj_apply, moreauObjReal_apply, EReal.coe_add, EReal.coe_mul]

/-- Equivalence between `EReal`-valued and real-valued proximal minimizers for `φ : ℝ → ℝ`. -/
theorem isProxMinimizer_coe_iff (φ : ℝ → ℝ) (lam x y : ℝ) :
    IsProxMinimizer (fun z ↦ (φ z : EReal)) lam x y ↔ IsProxMinimizerReal φ lam x y := by
  simp only [isProxMinimizer_iff_forall, isProxMinimizerReal_iff_forall, moreauObj_coe,
    EReal.coe_le_coe_iff]

/-- Canonical rescaling bridge identifying `moreauEnv φ lam x` with
`(lam : EReal) * TauCeti.moreauYosida φ (Real.toNNReal lam) x` for `0 < lam`. -/
theorem moreauEnv_eq_mul_moreauYosida (φ : ℝ → EReal) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moreauEnv φ lam x = (lam : EReal) * TauCeti.moreauYosida φ (Real.toNNReal lam) x := by
  have hscale := VariationalAnalysis.moreauYosida_coe_mul φ hlam zero_lt_one x
  rw [one_mul] at hscale
  rw [← hscale, moreauEnv_def, TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one x y, Real.dist_eq, sq_abs,
    NNReal.coe_one, mul_one, moreauObj_apply, add_comm]

/-- Canonical resolvent bridge identifying `IsProxMinimizer φ lam x y` with membership in
`TauCeti.moreauYosidaResolvent φ (Real.toNNReal lam) x` for `0 < lam`. -/
theorem isProxMinimizer_iff_mem_moreauYosidaResolvent (φ : ℝ → EReal) {lam : ℝ}
    (hlam : 0 < lam) (x y : ℝ) :
    IsProxMinimizer φ lam x y ↔ y ∈ TauCeti.moreauYosidaResolvent φ (Real.toNNReal lam) x := by
  have hres := VariationalAnalysis.moreauYosidaResolvent_coe_mul φ hlam zero_lt_one x
  rw [one_mul] at hres
  rw [← hres, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isProxMinimizer_def]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h1 := h hz
    dsimp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one x y,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one x z,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, NNReal.coe_one, mul_one,
      add_comm ((lam : EReal) * φ y), add_comm ((lam : EReal) * φ z)]
  · have h1 := h hz
    dsimp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one x y,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one x z,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, NNReal.coe_one, mul_one,
      add_comm ((lam : EReal) * φ y), add_comm ((lam : EReal) * φ z)] at h1

/-- Canonical real Moreau envelope bridge identifying `moreauEnvReal φ lam x` with
`lam * TauCeti.moreauEnvelope (fun z ↦ (φ z : EReal)) (Real.toNNReal lam) x` when `0 < lam` and
`moreauObjReal φ lam x` is bounded below. -/
theorem moreauEnvReal_eq_mul_moreauEnvelope {φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℝ}
    (hbdd : BddBelow (Set.range (moreauObjReal φ lam x))) :
    moreauEnvReal φ lam x =
      lam * TauCeti.moreauEnvelope (fun z ↦ (φ z : EReal)) (Real.toNNReal lam) x := by
  obtain ⟨B, hB⟩ := hbdd
  have hlow : ∀ y : ℝ, (B : EReal) ≤ moreauObj (fun z ↦ (φ z : EReal)) lam x y := fun y ↦ by
    rw [moreauObj_coe, EReal.coe_le_coe_iff]
    exact hB ⟨y, rfl⟩
  have hupp : moreauEnv (fun z ↦ (φ z : EReal)) lam x ≤ (moreauObjReal φ lam x 0 : EReal) := by
    rw [← moreauObj_coe]
    exact moreauEnv_le _ lam x 0
  have hbot : moreauEnv (fun z ↦ (φ z : EReal)) lam x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot B) (le_iInf hlow)
  have htop : moreauEnv (fun z ↦ (φ z : EReal)) lam x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hupp
  have hcoe_env : (moreauEnvReal φ lam x : EReal) = moreauEnv (fun z ↦ (φ z : EReal)) lam x := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun y ↦ ?_
      rw [moreauObj_coe, EReal.coe_le_coe_iff, moreauEnvReal_def]
      exact ciInf_le ⟨B, hB⟩ y
    · obtain ⟨r, hr⟩ : ∃ r : ℝ, moreauEnv (fun z ↦ (φ z : EReal)) lam x = r :=
        ⟨_, (EReal.coe_toReal htop hbot).symm⟩
      rw [hr, EReal.coe_le_coe_iff, moreauEnvReal_def]
      refine le_ciInf fun y ↦ ?_
      have hy := moreauEnv_le (fun z ↦ (φ z : EReal)) lam x y
      rwa [hr, moreauObj_coe, EReal.coe_le_coe_iff] at hy
  have hmy : moreauEnv (fun z ↦ (φ z : EReal)) lam x =
      (lam : EReal) * TauCeti.moreauYosida (fun z ↦ (φ z : EReal)) (Real.toNNReal lam) x :=
    moreauEnv_eq_mul_moreauYosida _ hlam x
  have hmy_bot : TauCeti.moreauYosida (fun z ↦ (φ z : EReal)) (Real.toNNReal lam) x ≠ ⊥ := by
    intro hb
    rw [hb, EReal.coe_mul_bot_of_pos hlam] at hmy
    exact hbot hmy
  have hmy_top : TauCeti.moreauYosida (fun z ↦ (φ z : EReal)) (Real.toNNReal lam) x ≠ ⊤ := by
    intro ht
    rw [ht, EReal.coe_mul_top_of_pos hlam] at hmy
    exact htop hmy
  rw [TauCeti.moreauEnvelope_def, ← EReal.coe_eq_coe_iff, hcoe_env, hmy, EReal.coe_mul,
    EReal.coe_toReal hmy_top hmy_bot]

end MoreauProximity

/-! ### 2. Soft-Thresholding and Sparsity-Inducing Regularizers -/

section SoftThresholdAndSIR

/-- Constant shrinkage bias on `[lam, ∞)` for `0 ≤ lam`: `x - Real.softThreshold lam x = lam`. -/
theorem sub_softThreshold_of_le {lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam ≤ x) :
    x - Real.softThreshold lam x = lam := by
  rw [Real.softThreshold_of_ge hlam hx]
  ring

/-- Sign-magnitude representation of scalar soft thresholding for `0 ≤ lam`:
`Real.softThreshold lam x = max 0 (|x| - lam) * Real.sign x`. -/
theorem softThreshold_eq_sign_mul_max {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    Real.softThreshold lam x = max 0 (|x| - lam) * Real.sign x := by
  rw [Real.softThreshold_eq_sign_mul_max hlam x, mul_comm, max_comm]

/-- For `0 ≤ lam`, `Real.softThreshold lam x` globally minimizes `y ↦ (x - y) ^ 2 / 2 + lam * |y|`.
-/
theorem isMinOn_moreauObjReal_abs {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    IsMinOn (moreauObjReal abs lam x) Set.univ (Real.softThreshold lam x) := by
  have heq : moreauObjReal abs lam x = fun y : ℝ ↦ (1 / 2 : ℝ) * (x - y) ^ 2 + lam * |y| := by
    ext y
    rw [moreauObjReal_apply]
    ring
  rw [heq]
  exact Real.isMinOn_proximal_softThreshold hlam x

/-- For `0 ≤ lam`, `Real.softThreshold lam x` is the unique real proximal minimizer of `|·|`. -/
theorem isProxMinimizerReal_abs_iff {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    IsProxMinimizerReal abs lam x y ↔ y = Real.softThreshold lam x := by
  rw [isProxMinimizerReal_iff_forall, ← Real.proximal_le_forall_iff_eq_softThreshold hlam x y]
  refine forall_congr' fun z ↦ ?_
  simp only [moreauObjReal_apply]
  constructor <;> intro h <;> linarith

/-- A scalar operator `P : ℝ → ℝ` is sparsity-inducing if it vanishes on some nontrivial
neighborhood `[-τ, τ]` (`τ > 0`) of the origin. -/
def IsSparsityInducing (P : ℝ → ℝ) : Prop :=
  ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → P x = 0

/-- Definitional expansion of `IsSparsityInducing`. -/
theorem isSparsityInducing_def (P : ℝ → ℝ) :
    IsSparsityInducing P ↔ ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → P x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSparsityInducing_iff (P : ℝ → ℝ) :
    IsSparsityInducing P ↔ ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → P x = 0 :=
  Iff.rfl

/-- An extended-real regularizer `φ : ℝ → EReal` is a sparsity-inducing regularizer (SIR) at
scale `lam` if `0` is a proximal minimizer whenever `|x| ≤ τ` for some threshold `τ > 0`. -/
def IsSparsityInducingReg (φ : ℝ → EReal) (lam : ℝ) : Prop :=
  ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → IsProxMinimizer φ lam x 0

/-- Definitional expansion of `IsSparsityInducingReg`. -/
theorem isSparsityInducingReg_def (φ : ℝ → EReal) (lam : ℝ) :
    IsSparsityInducingReg φ lam ↔ ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → IsProxMinimizer φ lam x 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSparsityInducingReg_iff (φ : ℝ → EReal) (lam : ℝ) :
    IsSparsityInducingReg φ lam ↔ ∃ τ > 0, ∀ x : ℝ, |x| ≤ τ → IsProxMinimizer φ lam x 0 :=
  Iff.rfl

/-- For `0 < lam`, the soft-thresholding operator `Real.softThreshold lam` is sparsity-inducing. -/
theorem softThreshold_isSparsityInducing {lam : ℝ} (hlam : 0 < lam) :
    IsSparsityInducing (Real.softThreshold lam) :=
  ⟨lam, hlam, fun _ hx ↦ Real.softThreshold_of_abs_le hx⟩

/-- For `0 < lam`, the `ℓ₁` penalty `y ↦ ((|y| : ℝ) : EReal)` is a sparsity-inducing
regularizer. -/
theorem abs_isSparsityInducingReg {lam : ℝ} (hlam : 0 < lam) :
    IsSparsityInducingReg (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) lam := by
  refine ⟨lam, hlam, fun x hx ↦ ?_⟩
  rw [isProxMinimizer_coe_iff, isProxMinimizerReal_abs_iff hlam.le]
  exact (Real.softThreshold_of_abs_le hx).symm

end SoftThresholdAndSIR

end Papers.arxiv_2310_04954
