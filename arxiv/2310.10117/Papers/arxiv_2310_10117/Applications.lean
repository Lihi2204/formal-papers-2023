module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_10117.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Problem Reformulations, Applications, and Joint Non-Vacuity for Constrained Federated Learning

Problem reformulations, ML/QP instantiations, and a multi-client joint non-vacuity witness for
`arXiv:2310.10117v3` ("Federated Learning with Convex Global and Local Constraints" by Chuan He,
Le Peng, and Ju Sun), proved under standard Lean axioms.

## Main declarations

- `IsCoupledFeasible`, `IsDecoupledFeasible`, `exists_isDecoupledFeasible_iff`,
  `isDecoupledOptimal_iff_isCoupledOptimal`, `decoupledOptVal_eq_coupledOptVal`,
  `decoupledFLProblem`, `decoupledFLProblem_satisfiesStandingConvex`: slack-variable decoupling.
- `logisticLoss`, `contDiff_logisticLoss`, `gradient_logisticLoss`, `convexOn_logisticLoss`,
  `lipschitzWith_gradient_logisticLoss`, `neymanPearsonFL`,
  `neymanPearsonFL_satisfiesStandingConvex`, `neymanPearsonFL_hasLocallyLipschitzGrads`:
  federated Neyman-Pearson classification.
- `lcqpFL`, `lcqpFL_isFeasible_iff`, `lcqpFL_satisfiesStandingConvex`,
  `lcqpFL_hasLocallyLipschitzGrads`: linear-equality-constrained quadratic programming.
- `benchmarkFL`, `benchmarkPrimalOpt`, `benchmarkDualOpt`, `benchmarkFL_joint_nonvacuity`:
  multi-client (`d = 2`, `n = 2`) non-vacuity witness with nonsmooth regularizer and active dual.

## Source correspondence

- `main.tex:122-129`: slack decoupling.
- `main.tex:505-515`: Neyman-Pearson FL.
- `main.tex:1243-1248`: linear-equality-constrained quadratic programming.
-/

public section
namespace Papers.arxiv_2310_10117
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Shared private calculus and convexity helpers -/

private lemma convexOn_univ_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ} :
    ConvexOn ℝ Set.univ g ↔ ∀ (u v : E) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • u + b • v) ≤ a * g u + b * g v :=
  ⟨fun h u v _ _ ha hb hab ↦ by simpa [smul_eq_mul] using h.2 (mem_univ u) (mem_univ v) ha hb hab,
   fun h ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by simpa [smul_eq_mul] using h u v ha hb hab⟩⟩

private lemma convexOn_affine_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c d₀ : ℝ)
    (hc : 0 ≤ c) {g : ι → PrimalSpace d → ℝ} (hg : ∀ j ∈ s, ConvexOn ℝ Set.univ (g j)) :
    ConvexOn ℝ Set.univ (fun w ↦ c * (∑ j ∈ s, g j w) + d₀) := by
  rw [convexOn_univ_iff]; intro u v a b ha hb hab
  have hsum : ∑ j ∈ s, g j (a • u + b • v) ≤ a * (∑ j ∈ s, g j u) + b * (∑ j ∈ s, g j v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ (convexOn_univ_iff.mp (hg j hj)) u v ha hb hab
  linarith [mul_le_mul_of_nonneg_left hsum hc,
    show a * d₀ + b * d₀ = d₀ by rw [← add_mul, hab, one_mul]]

private lemma hasGradientAt_affine_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c d₀ : ℝ)
    {g : ι → PrimalSpace d → ℝ} {g' : ι → PrimalSpace d} {w : PrimalSpace d}
    (hg : ∀ j ∈ s, HasGradientAt (g j) (g' j) w) :
    HasGradientAt (fun z ↦ c * (∑ j ∈ s, g j z) + d₀) (c • ∑ j ∈ s, g' j) w := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun z ↦ ∑ j ∈ s, g j z) (∑ j ∈ s, innerSL ℝ (g' j)) w := by
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) w
    | @insert j₀ s' hj₀ ih =>
      simp_rw [Finset.sum_insert hj₀]; exact (hg j₀ (Finset.mem_insert_self j₀ s')).hasFDerivAt
        |>.fun_add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  refine ((hsum.const_mul c).add_const d₀).congr_fderiv ?_
  ext v; change c * ((∑ j ∈ s, innerSL ℝ (g' j)) v) = ⟪c • ∑ j ∈ s, g' j, v⟫_ℝ
  simp [real_inner_smul_left, sum_inner, Finset.mul_sum]

private lemma lipschitzWith_finset_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι) (α : ℝ)
    {K : ι → ℝ≥0} {F : ι → PrimalSpace d → PrimalSpace d}
    (hF : ∀ j ∈ s, LipschitzWith (K j) (F j)) :
    LipschitzWith (‖α‖₊ * ∑ j ∈ s, K j) (fun w ↦ α • ∑ j ∈ s, F j w) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  have hle := (norm_sum_le s _).trans (Finset.sum_le_sum fun j hj ↦ (hF j hj).norm_sub_le u v)
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg α)).trans_eq
    (by rw [← Finset.sum_mul]; push_cast; ring)

private noncomputable def constCoordCLM (k : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ WithLp.toLp 2 fun _ : Fin k ↦ r
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

private lemma locallyLipschitz_fderiv_constCoord {d : ℕ} (k : ℕ) {φ : PrimalSpace d → ℝ}
    {g : PrimalSpace d → PrimalSpace d} {K : ℝ≥0}
    (hgrad : ∀ w, HasGradientAt φ (g w) w) (hlip : LipschitzWith K g) :
    LocallyLipschitz (fderiv ℝ (fun w ↦ WithLp.toLp 2 fun _ : Fin k ↦ φ w)) := by
  rw [show fderiv ℝ (fun w ↦ WithLp.toLp 2 fun _ : Fin k ↦ φ w) =
      fun w ↦ (constCoordCLM k).comp (innerSL ℝ (g w)) from
    funext fun w ↦ ((constCoordCLM k).hasFDerivAt.comp w (hgrad w).hasFDerivAt).fderiv]
  refine (LipschitzWith.of_dist_le_mul (K := ‖constCoordCLM k‖₊ * K) fun u v ↦ ?_).locallyLipschitz
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [show ((constCoordCLM k).comp (innerSL ℝ (g u)) - (constCoordCLM k).comp (innerSL ℝ (g v))) z =
      constCoordCLM k ⟪g u - g v, z⟫_ℝ by ext _; simp [constCoordCLM, inner_sub_left]]
  have h1 : ‖⟪g u - g v, z⟫_ℝ‖ ≤ (K : ℝ) * ‖u - v‖ * ‖z‖ := by
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hlip.norm_sub_le u v) (norm_nonneg z))
  exact ((constCoordCLM k).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by push_cast; ring))

private lemma isProper_lsc_convex_zero_ereal (d : ℕ) :
    VariationalAnalysis.IsProperPotential (fun _ : PrimalSpace d ↦ (0 : EReal)) ∧
      LowerSemicontinuous (fun _ : PrimalSpace d ↦ (0 : EReal)) ∧
      Convex ℝ {p : PrimalSpace d × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
  refine ⟨VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, continuous_const.lowerSemicontinuous, ?_⟩
  rw [show {p : PrimalSpace d × ℝ | (0 : EReal) ≤ (p.2 : EReal)} =
      LinearMap.snd ℝ (PrimalSpace d) ℝ ⁻¹' Set.Ici (0 : ℝ) by ext; exact EReal.coe_le_coe_iff]
  exact (convex_Ici 0).linear_preimage _

private lemma hasGradientAt_quadFun {d : ℕ} (Ai : PrimalSpace d →L[ℝ] PrimalSpace d)
    (bi : PrimalSpace d) (c₀ : ℝ) (w : PrimalSpace d) :
    HasGradientAt (fun z : PrimalSpace d ↦ (1 / 2 : ℝ) * ⟪z, Ai z⟫_ℝ + ⟪bi, z⟫_ℝ + c₀)
      ((1 / 2 : ℝ) • (Ai w + Ai.adjoint w) + bi) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq := HasFDerivAt.inner ℝ (hasFDerivAt_id w) (Ai.hasFDerivAt (x := w))
  refine (((hq.const_mul (1 / 2 : ℝ)).fun_add (innerSL ℝ bi).hasFDerivAt).add_const c₀).congr_fderiv
    ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
    smul_eq_mul]
  change (1 / 2 : ℝ) * (⟪w, Ai v⟫_ℝ + ⟪v, Ai w⟫_ℝ) + ⟪bi, v⟫_ℝ =
    ⟪(1 / 2 : ℝ) • (Ai w + Ai.adjoint w) + bi, v⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_left Ai v w, real_inner_comm (Ai w) v,
    inner_add_left, real_inner_smul_left, inner_add_left]; ring

private lemma convexOn_quadFun {d : ℕ} {Ai : PrimalSpace d →L[ℝ] PrimalSpace d}
    (bi : PrimalSpace d) (c₀ : ℝ) (hPsd : ∀ w, 0 ≤ ⟪w, Ai w⟫_ℝ) :
    ConvexOn ℝ Set.univ (fun z : PrimalSpace d ↦ (1 / 2 : ℝ) * ⟪z, Ai z⟫_ℝ + ⟪bi, z⟫_ℝ + c₀) := by
  rw [convexOn_univ_iff]; intro u v α β hα hβ hab
  have hb : β = 1 - α := by linarith
  set X := ⟪u, Ai u⟫_ℝ; set Y := ⟪v, Ai v⟫_ℝ; set Z := ⟪u, Ai v⟫_ℝ + ⟪v, Ai u⟫_ℝ
  have hexp : ⟪α • u + β • v, Ai (α • u + β • v)⟫_ℝ = α ^ 2 * X + α * β * Z + β ^ 2 * Y := by
    simp only [X, Y, Z, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hpsd : 0 ≤ α * β * (X - Z + Y) := by
    have hd : ⟪u - v, Ai (u - v)⟫_ℝ = X - Z + Y := by
      simp only [X, Y, Z, map_sub, inner_sub_left, inner_sub_right]; ring
    exact hd ▸ mul_nonneg (mul_nonneg hα hβ) (hPsd (u - v))
  rw [hexp, inner_add_right, real_inner_smul_right, real_inner_smul_right]; subst hb
  linarith [show α * ((1 / 2 : ℝ) * X + ⟪bi, u⟫_ℝ + c₀) +
      (1 - α) * ((1 / 2 : ℝ) * Y + ⟪bi, v⟫_ℝ + c₀) -
      ((1 / 2 : ℝ) * (α ^ 2 * X + α * (1 - α) * Z + (1 - α) ^ 2 * Y) +
        (α * ⟪bi, u⟫_ℝ + (1 - α) * ⟪bi, v⟫_ℝ) + c₀) = (1 / 2 : ℝ) * (α * (1 - α) * (X - Z + Y))
    by ring]

private lemma contDiff_quadFun {d : ℕ} (Ai : PrimalSpace d →L[ℝ] PrimalSpace d)
    (bi : PrimalSpace d) (c₀ : ℝ) :
    ContDiff ℝ 1 (fun z : PrimalSpace d ↦ (1 / 2 : ℝ) * ⟪z, Ai z⟫_ℝ + ⟪bi, z⟫_ℝ + c₀) :=
  ((contDiff_const.mul (ContDiff.inner ℝ contDiff_id Ai.contDiff)).add
    (innerSL ℝ bi).contDiff).add contDiff_const

private lemma convexOn_contDiff_affine {d : ℕ} (L : PrimalSpace d →L[ℝ] ℝ) (c₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun w ↦ L w + c₀) ∧ ContDiff ℝ 1 (fun w ↦ L w + c₀) :=
  ⟨convexOn_univ_iff.mpr fun _ _ a b _ _ hab ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [show a * c₀ + b * c₀ = c₀ by rw [← add_mul, hab, one_mul]],
   L.contDiff.add contDiff_const⟩

/-! ### 1. Slack-variable constraint decoupling equivalence -/

section SlackDecoupling
variable {d n p : ℕ}

private def decoupledIdxEquiv (d n p : ℕ) : Fin d ⊕ (Fin n × Fin p) ≃ Fin (d + n * p) :=
  (Equiv.sumCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finSumFinEquiv

/-- Continuous linear projection extracting $\theta \in \mathbb{R}^d$ from $z \in
\mathbb{R}^{d + n p}$. -/
noncomputable def decoupledModelCLM (d n p : ℕ) : PrimalSpace (d + n * p) →L[ℝ] PrimalSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun k : Fin d ↦ z.ofLp (decoupledIdxEquiv d n p (Sum.inl k))
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- Continuous linear projection extracting slack $s_i \in \mathbb{R}^p$ from $z \in
\mathbb{R}^{d + n p}$. -/
noncomputable def decoupledSlackCLM (d n p : ℕ) (i : Fin n) :
    PrimalSpace (d + n * p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        WithLp.toLp 2 fun j : Fin p ↦ z.ofLp (decoupledIdxEquiv d n p (Sum.inr (i, j)))
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

private noncomputable def decoupledPack (θ : PrimalSpace d)
    (s : Fin n → EuclideanSpace ℝ (Fin p)) : PrimalSpace (d + n * p) :=
  WithLp.toLp 2 fun idx : Fin (d + n * p) ↦ match (decoupledIdxEquiv d n p).symm idx with
    | Sum.inl k => θ.ofLp k | Sum.inr (i, j) => (s i).ofLp j

private lemma decoupledModelCLM_pack (θ : PrimalSpace d) (s : Fin n → EuclideanSpace ℝ (Fin p)) :
    decoupledModelCLM d n p (decoupledPack θ s) = θ := by
  ext k; simp [decoupledModelCLM, decoupledPack]

section CoupledAndDecoupledDefs
variable (f : Fin n → PrimalSpace d → ℝ) (h : PrimalSpace d → EReal)
  (cTilde : Fin n → PrimalSpace d → EuclideanSpace ℝ (Fin p))

/-- Extended-real composite objective $\sum_{i=1}^n f_i(\theta) + h(\theta)$. -/
noncomputable def coupledCost (θ : PrimalSpace d) : EReal :=
  ((∑ i : Fin n, f i θ : ℝ) : EReal) + h θ
theorem coupledCost_def (θ : PrimalSpace d) :
    coupledCost f h θ = ((∑ i : Fin n, f i θ : ℝ) : EReal) + h θ := (rfl)

/-- Feasibility predicate for the coupled finite-sum constrained problem. -/
def IsCoupledFeasible (θ : PrimalSpace d) : Prop :=
  h θ ≠ ⊤ ∧ ∀ j : Fin p, (∑ i : Fin n, cTilde i θ).ofLp j ≤ 0
@[simp, grind =] theorem isCoupledFeasible_iff (θ : PrimalSpace d) :
    IsCoupledFeasible h cTilde θ ↔
      h θ ≠ ⊤ ∧ ∀ j : Fin p, (∑ i : Fin n, cTilde i θ).ofLp j ≤ 0 := Iff.rfl

/-- Primal optimality for the coupled finite-sum constrained problem. -/
def IsCoupledOptimal (θStar : PrimalSpace d) : Prop :=
  IsCoupledFeasible h cTilde θStar ∧
    ∀ θ, IsCoupledFeasible h cTilde θ → coupledCost f h θStar ≤ coupledCost f h θ
@[simp, grind =] theorem isCoupledOptimal_iff (θStar : PrimalSpace d) :
    IsCoupledOptimal f h cTilde θStar ↔ IsCoupledFeasible h cTilde θStar ∧
      ∀ θ, IsCoupledFeasible h cTilde θ → coupledCost f h θStar ≤ coupledCost f h θ := Iff.rfl

/-- Optimal value of the coupled finite-sum formulation in `EReal`. -/
noncomputable def coupledOptVal : EReal :=
  ⨅ (θ : PrimalSpace d) (_ : IsCoupledFeasible h cTilde θ), coupledCost f h θ
theorem coupledOptVal_def : coupledOptVal f h cTilde =
    ⨅ (θ : PrimalSpace d) (_ : IsCoupledFeasible h cTilde θ), coupledCost f h θ := (rfl)

/-- Feasibility predicate for the slack-decoupled problem over $(\theta, s)$. -/
def IsDecoupledFeasible (θ : PrimalSpace d) (s : Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  h θ ≠ ⊤ ∧ (∀ j : Fin p, (∑ i : Fin n, s i).ofLp j ≤ 0) ∧
    ∀ (i : Fin n) (j : Fin p), (cTilde i θ - s i).ofLp j ≤ 0
@[simp, grind =] theorem isDecoupledFeasible_iff (θ : PrimalSpace d)
    (s : Fin n → EuclideanSpace ℝ (Fin p)) :
    IsDecoupledFeasible h cTilde θ s ↔ h θ ≠ ⊤ ∧ (∀ j : Fin p, (∑ i : Fin n, s i).ofLp j ≤ 0) ∧
      ∀ (i : Fin n) (j : Fin p), (cTilde i θ - s i).ofLp j ≤ 0 := Iff.rfl

/-- Primal optimality for the slack-decoupled formulation over $(\theta, s)$. -/
def IsDecoupledOptimal (θStar : PrimalSpace d) (sStar : Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsDecoupledFeasible h cTilde θStar sStar ∧
    ∀ θ s, IsDecoupledFeasible h cTilde θ s → coupledCost f h θStar ≤ coupledCost f h θ
@[simp, grind =] theorem isDecoupledOptimal_iff (θStar : PrimalSpace d)
    (sStar : Fin n → EuclideanSpace ℝ (Fin p)) :
    IsDecoupledOptimal f h cTilde θStar sStar ↔ IsDecoupledFeasible h cTilde θStar sStar ∧
      ∀ θ s, IsDecoupledFeasible h cTilde θ s → coupledCost f h θStar ≤ coupledCost f h θ :=
  Iff.rfl

/-- Optimal value of the slack-decoupled formulation in `EReal`. -/
noncomputable def decoupledOptVal : EReal :=
  ⨅ (θ : PrimalSpace d) (s : Fin n → EuclideanSpace ℝ (Fin p))
    (_ : IsDecoupledFeasible h cTilde θ s), coupledCost f h θ
theorem decoupledOptVal_def : decoupledOptVal f h cTilde =
    ⨅ (θ : PrimalSpace d) (s : Fin n → EuclideanSpace ℝ (Fin p))
      (_ : IsDecoupledFeasible h cTilde θ s), coupledCost f h θ := (rfl)

/-- Projection equivalence of feasibility between slack-decoupled and coupled constraints. -/
theorem exists_isDecoupledFeasible_iff (θ : PrimalSpace d) :
    (∃ s, IsDecoupledFeasible h cTilde θ s) ↔ IsCoupledFeasible h cTilde θ := by
  refine ⟨fun ⟨s, hh, hsum, hloc⟩ ↦ ⟨hh, fun j ↦ ?_⟩,
    fun ⟨hh, hsum⟩ ↦ ⟨fun i ↦ cTilde i θ, hh, hsum, fun _ _ ↦ by simp⟩⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (by simpa only [WithLp.ofLp_sum, Finset.sum_apply] using hsum j)
  linarith [show (cTilde i θ).ofLp j - (s i).ofLp j ≤ 0 from hloc i j]

/-- Equivalence of primal optimal solutions between the slack-decoupled and coupled problems. -/
theorem isDecoupledOptimal_iff_isCoupledOptimal (θStar : PrimalSpace d)
    (sStar : Fin n → EuclideanSpace ℝ (Fin p)) :
    IsDecoupledOptimal f h cTilde θStar sStar ↔
      IsCoupledOptimal f h cTilde θStar ∧ IsDecoupledFeasible h cTilde θStar sStar := by
  refine ⟨fun ⟨hfeasStar, hmin⟩ ↦ ⟨⟨(exists_isDecoupledFeasible_iff h cTilde θStar).mp
      ⟨sStar, hfeasStar⟩, fun θ hθ ↦ ?_⟩, hfeasStar⟩,
    fun ⟨⟨_, hmin⟩, hfeasStar⟩ ↦ ⟨hfeasStar, fun θ s hs ↦
      hmin θ ((exists_isDecoupledFeasible_iff h cTilde θ).mp ⟨s, hs⟩)⟩⟩
  obtain ⟨s, hs⟩ := (exists_isDecoupledFeasible_iff h cTilde θ).mpr hθ; exact hmin θ s hs

/-- Coupled optimality holds iff decoupled optimality holds for some slack assignment $s^\star$. -/
theorem isCoupledOptimal_iff_exists_isDecoupledOptimal (θStar : PrimalSpace d) :
    IsCoupledOptimal f h cTilde θStar ↔ ∃ sStar, IsDecoupledOptimal f h cTilde θStar sStar := by
  refine ⟨fun hopt ↦ ?_, fun ⟨sStar, hopt⟩ ↦
    ((isDecoupledOptimal_iff_isCoupledOptimal f h cTilde θStar sStar).mp hopt).1⟩
  obtain ⟨sStar, hsS⟩ := (exists_isDecoupledFeasible_iff h cTilde θStar).mpr hopt.1
  exact ⟨sStar, (isDecoupledOptimal_iff_isCoupledOptimal f h cTilde θStar sStar).mpr ⟨hopt, hsS⟩⟩

/-- Equality of optimal values between the slack-decoupled and coupled formulations. -/
theorem decoupledOptVal_eq_coupledOptVal :
    decoupledOptVal f h cTilde = coupledOptVal f h cTilde := by
  rw [decoupledOptVal_def, coupledOptVal_def]; congr 1 with θ; apply le_antisymm
  · refine le_iInf fun hθ ↦ ?_
    obtain ⟨s, hs⟩ := (exists_isDecoupledFeasible_iff h cTilde θ).mpr hθ; exact iInf₂_le s hs
  · exact le_iInf₂ fun s hs ↦ iInf_le _ ((exists_isDecoupledFeasible_iff h cTilde θ).mp ⟨s, hs⟩)

/-- Canonical embedding of the slack-decoupled problem into `ConstrainedFLProblem`. -/
noncomputable def decoupledFLProblem : ConstrainedFLProblem (d + n * p) n (fun _ ↦ p) where
  f i z := f i (decoupledModelCLM d n p z)
  c := Fin.cases (fun z ↦ ∑ i : Fin n, decoupledSlackCLM d n p i z)
    (fun i z ↦ cTilde i (decoupledModelCLM d n p z) - decoupledSlackCLM d n p i z)
  h z := h (decoupledModelCLM d n p z)
theorem decoupledFLProblem_def : decoupledFLProblem f h cTilde =
    ⟨fun i z ↦ f i (decoupledModelCLM d n p z),
     Fin.cases (fun z ↦ ∑ i : Fin n, decoupledSlackCLM d n p i z)
       (fun i z ↦ cTilde i (decoupledModelCLM d n p z) - decoupledSlackCLM d n p i z),
     fun z ↦ h (decoupledModelCLM d n p z)⟩ := (rfl)

/-- Feasibility in `decoupledFLProblem` coincides with `IsDecoupledFeasible` on extracted blocks. -/
theorem decoupledFLProblem_isFeasible_iff (z : PrimalSpace (d + n * p)) :
    (decoupledFLProblem f h cTilde).IsFeasible z ↔ IsDecoupledFeasible h cTilde
      (decoupledModelCLM d n p z) (fun i ↦ decoupledSlackCLM d n p i z) := by
  rw [ConstrainedFLProblem.isFeasible_iff, isDecoupledFeasible_iff, Fin.forall_fin_succ]
  simp [decoupledFLProblem_def]

/-- Total cost in `decoupledFLProblem` equals `coupledCost` of the extracted model component. -/
theorem decoupledFLProblem_totalCost (z : PrimalSpace (d + n * p)) :
    (decoupledFLProblem f h cTilde).totalCost z =
      coupledCost f h (decoupledModelCLM d n p z) := by
  rw [ConstrainedFLProblem.totalCost_def, ConstrainedFLProblem.totalObj_def,
    coupledCost_def, decoupledFLProblem_def]
end CoupledAndDecoupledDefs

/-- If all $f_i$ and scalar components of $\tilde{c}_i$ are convex and $C^1$ and $h$ is proper,
lower-semicontinuous, and convex, then `decoupledFLProblem` satisfies `SatisfiesStandingConvex`. -/
theorem decoupledFLProblem_satisfiesStandingConvex {f : Fin n → PrimalSpace d → ℝ}
    {h : PrimalSpace d → EReal} {cTilde : Fin n → PrimalSpace d → EuclideanSpace ℝ (Fin p)}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i) ∧ ContDiff ℝ 1 (f i))
    (hc : ∀ (i : Fin n) (j : Fin p), ConvexOn ℝ Set.univ (fun θ ↦ (cTilde i θ).ofLp j) ∧
      ContDiff ℝ 1 (fun θ ↦ (cTilde i θ).ofLp j))
    (hh_prop : VariationalAnalysis.IsProperPotential h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {q : PrimalSpace d × ℝ | h q.1 ≤ (q.2 : EReal)}) :
    (decoupledFLProblem f h cTilde).SatisfiesStandingConvex := by
  rw [ConstrainedFLProblem.satisfiesStandingConvex_iff]; let M := decoupledModelCLM d n p
  refine ⟨fun i ↦ ⟨(hf i).1.comp_linearMap M.toLinearMap, (hf i).2.comp M.contDiff⟩,
    Fin.forall_fin_succ.mpr ⟨fun j ↦ ?_, fun i j ↦ ?_⟩, ?_, hh_lsc.comp M.continuous, ?_⟩
  · let L0 : PrimalSpace (d + n * p) →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp (∑ k : Fin n, decoupledSlackCLM d n p k)
    rw [show (fun z ↦ ((decoupledFLProblem f h cTilde).c 0 z).ofLp j) = L0 by
      ext z; simp [L0, decoupledFLProblem_def]]
    exact ⟨L0.toLinearMap.convexOn convex_univ, L0.contDiff⟩
  · let Li : PrimalSpace (d + n * p) →L[ℝ] ℝ :=
      -((EuclideanSpace.proj j).comp (decoupledSlackCLM d n p i))
    rw [show (fun z ↦ ((decoupledFLProblem f h cTilde).c i.succ z).ofLp j) =
        fun z ↦ (cTilde i (M z)).ofLp j + Li z by
      ext z; simp [M, Li, decoupledFLProblem_def, sub_eq_add_neg]]
    refine ⟨convexOn_univ_iff.mpr fun u v a b ha hb hab ↦ ?_,
      ((hc i j).2.comp M.contDiff).add Li.contDiff⟩
    have h1 := (convexOn_univ_iff.mp ((hc i j).1.comp_linearMap M.toLinearMap)) u v ha hb hab
    have h2 : Li (a • u + b • v) = a * Li u + b * Li v := by simp [map_add, map_smul]
    dsimp at h1; linarith
  · rw [VariationalAnalysis.isProperPotential_iff]; obtain ⟨θ₀, hθ₀⟩ := hh_prop.exists_ne_top
    exact ⟨fun z ↦ hh_prop.ne_bot (M z), decoupledPack θ₀ 0,
      by simpa [M, decoupledFLProblem_def, decoupledModelCLM_pack] using hθ₀⟩
  · rw [show {q : PrimalSpace (d + n * p) × ℝ |
        (decoupledFLProblem f h cTilde).h q.1 ≤ (q.2 : EReal)} =
        (M.toLinearMap.prodMap LinearMap.id) ⁻¹' {q : PrimalSpace d × ℝ | h q.1 ≤ (q.2 : EReal)} by
      ext ⟨z, r⟩; simp [M, decoupledFLProblem_def]]
    exact hh_conv.linear_preimage (M.toLinearMap.prodMap LinearMap.id)
end SlackDecoupling

/-! ### 2. Federated Neyman-Pearson binary logistic classification -/

section NeymanPearson
variable {d n : ℕ}

/-- Binary logistic loss $\phi(w; (x, y)) = -y \langle w, x \rangle + \log(1 + e^{\langle w, x
\rangle})$ on `PrimalSpace d`. -/
noncomputable def logisticLoss (x : PrimalSpace d) (y : ℝ) (w : PrimalSpace d) : ℝ :=
  -y * ⟪w, x⟫_ℝ + Real.log (1 + Real.exp ⟪w, x⟫_ℝ)
theorem logisticLoss_def (x : PrimalSpace d) (y : ℝ) (w : PrimalSpace d) :
    logisticLoss x y w = -y * ⟪w, x⟫_ℝ + Real.log (1 + Real.exp ⟪w, x⟫_ℝ) := (rfl)

private noncomputable def logisticSigmoid (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

private lemma hasDerivAt_scalarLogistic (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -y * s + Real.log (1 + Real.exp s)) (logisticSigmoid t - y) t := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id t).const_mul (-y)).fun_add
    (((Real.hasDerivAt_exp t).const_add 1).log (ne_of_gt (by positivity)))) ?_
  rw [logisticSigmoid]; ring

private lemma hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  refine ((Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1)
    (ne_of_gt (by positivity))).congr_deriv ?_
  have hpos : 1 + Real.exp t ≠ 0 := ne_of_gt (by positivity)
  field_simp [hpos]; ring

private lemma dist_logisticSigmoid_le (a b : ℝ) :
    |logisticSigmoid a - logisticSigmoid b| ≤ (1 / 4 : ℝ) * |a - b| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logisticSigmoid) (f' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2)
    (s := Set.univ) (C := (1 / 4 : ℝ)) (fun t _ ↦ (hasDerivAt_logisticSigmoid t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
                  nlinarith [sq_nonneg (1 - Real.exp t)]) convex_univ (mem_univ b) (mem_univ a)

private lemma hasGradientAt_logisticLoss (x : PrimalSpace d) (y : ℝ) (w : PrimalSpace d) :
    HasGradientAt (logisticLoss x y)
      ((Real.exp ⟪w, x⟫_ℝ / (1 + Real.exp ⟪w, x⟫_ℝ) - y) • x) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinner : HasFDerivAt (fun z : PrimalSpace d ↦ ⟪z, x⟫_ℝ) (innerSL ℝ x) w := by
    rw [show (fun z : PrimalSpace d ↦ ⟪z, x⟫_ℝ) = ⇑(innerSL ℝ x) from funext fun z ↦
      real_inner_comm x z]
    exact (innerSL ℝ x).hasFDerivAt
  refine ((hasDerivAt_scalarLogistic y ⟪w, x⟫_ℝ).comp_hasFDerivAt w hinner).congr_fderiv ?_
  ext v; simp [logisticSigmoid]

/-- Closed-form gradient formula for the binary logistic loss. -/
@[simp] theorem gradient_logisticLoss (x : PrimalSpace d) (y : ℝ) (w : PrimalSpace d) :
    gradient (logisticLoss x y) w = (Real.exp ⟪w, x⟫_ℝ / (1 + Real.exp ⟪w, x⟫_ℝ) - y) • x :=
  (hasGradientAt_logisticLoss x y w).gradient

/-- Continuous differentiability of `logisticLoss x y` on `PrimalSpace d`. -/
theorem contDiff_logisticLoss (x : PrimalSpace d) (y : ℝ) : ContDiff ℝ 1 (logisticLoss x y) := by
  have hinner : ContDiff ℝ 1 (fun w : PrimalSpace d ↦ ⟪w, x⟫_ℝ) := by
    rw [show (fun w : PrimalSpace d ↦ ⟪w, x⟫_ℝ) = ⇑(innerSL ℝ x) from funext fun w ↦
      real_inner_comm x w]
    exact (innerSL ℝ x).contDiff
  exact (contDiff_const.mul hinner).add ((contDiff_const.add (Real.contDiff_exp.comp hinner)).log
    fun w ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos ⟪w, x⟫_ℝ)))

/-- Convexity of `logisticLoss x y` on `PrimalSpace d` for any $y \in \mathbb{R}$. -/
theorem convexOn_logisticLoss (x : PrimalSpace d) (y : ℝ) :
    ConvexOn ℝ Set.univ (logisticLoss x y) := by
  let ψ : ℝ → ℝ := fun t ↦ -y * t + Real.log (1 + Real.exp t)
  have hmono : Monotone (deriv ψ) := by
    rw [show deriv ψ = fun t ↦ logisticSigmoid t - y from
      funext fun t ↦ (hasDerivAt_scalarLogistic y t).deriv]
    have hsig := monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_logisticSigmoid t).differentiableAt)
      fun t ↦ by rw [(hasDerivAt_logisticSigmoid t).deriv]; positivity
    exact fun _ _ hab ↦ sub_le_sub_right (hsig hab) y
  rw [show logisticLoss x y = ψ ∘ (innerSL ℝ x).toLinearMap by
    ext w; simp [ψ, logisticLoss_def, real_inner_comm x w]]
  exact (hmono.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_scalarLogistic y t).differentiableAt)).comp_linearMap
    (innerSL ℝ x).toLinearMap

/-- Global Lipschitz continuity of `gradient (logisticLoss x y)` with constant
$\frac{1}{4} \|x\|^2$. -/
theorem lipschitzWith_gradient_logisticLoss (x : PrimalSpace d) (y : ℝ) :
    LipschitzWith ((1 / 4 : ℝ≥0) * ‖x‖₊ ^ 2) (gradient (logisticLoss x y)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gradient_logisticLoss, gradient_logisticLoss, ← sub_smul,
    norm_smul, Real.norm_eq_abs, show (Real.exp ⟪u, x⟫_ℝ / (1 + Real.exp ⟪u, x⟫_ℝ) - y) -
      (Real.exp ⟪v, x⟫_ℝ / (1 + Real.exp ⟪v, x⟫_ℝ) - y) =
      logisticSigmoid ⟪u, x⟫_ℝ - logisticSigmoid ⟪v, x⟫_ℝ by simp [logisticSigmoid]]
  have hcs : |⟪u, x⟫_ℝ - ⟪v, x⟫_ℝ| ≤ ‖u - v‖ * ‖x‖ := by
    rw [← inner_sub_left]; exact abs_real_inner_le_norm (u - v) x
  have h1 := (dist_logisticSigmoid_le ⟪u, x⟫_ℝ ⟪v, x⟫_ℝ).trans
    (mul_le_mul_of_nonneg_left hcs (by positivity))
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg x)).trans_eq (by push_cast; ring)

section NPInstance
variable {m0 m1 : Fin n → ℕ} (x0 : ∀ i : Fin n, Fin (m0 i) → PrimalSpace d)
  (x1 : ∀ i : Fin n, Fin (m1 i) → PrimalSpace d) (r : Fin n → ℝ)

/-- Federated Neyman-Pearson binary logistic classification problem in `ConstrainedFLProblem`. -/
noncomputable def neymanPearsonFL : ConstrainedFLProblem d n (Fin.cases 0 (fun _ ↦ 1)) where
  f i w := (1 / (n : ℝ)) * ((1 / (m0 i : ℝ)) * ∑ j : Fin (m0 i), logisticLoss (x0 i j) 0 w)
  c := Fin.cases (fun _ ↦ 0) (fun i w ↦ WithLp.toLp 2 fun _ ↦
    ((1 / (m1 i : ℝ)) * ∑ j : Fin (m1 i), logisticLoss (x1 i j) 1 w) - r i)
  h _ := 0
theorem neymanPearsonFL_def : neymanPearsonFL x0 x1 r =
    ⟨fun i w ↦ (1 / (n : ℝ)) * ((1 / (m0 i : ℝ)) * ∑ j : Fin (m0 i), logisticLoss (x0 i j) 0 w),
     Fin.cases (fun _ ↦ 0) (fun i w ↦ WithLp.toLp 2 fun _ ↦
       ((1 / (m1 i : ℝ)) * ∑ j : Fin (m1 i), logisticLoss (x1 i j) 1 w) - r i),
     fun _ ↦ 0⟩ := (rfl)

/-- Feasibility in `neymanPearsonFL` holds iff each client's class-1 logistic loss is at most $r_i$
(guarded by $m_{i,1} > 0$). -/
theorem neymanPearsonFL_isFeasible_iff (hm1 : ∀ i : Fin n, 0 < m1 i) (w : PrimalSpace d) :
    (neymanPearsonFL x0 x1 r).IsFeasible w ↔
      ∀ i : Fin n, ∑ j : Fin (m1 i), logisticLoss (x1 i j) 1 w ≤ (m1 i : ℝ) * r i := by
  rw [ConstrainedFLProblem.isFeasible_iff, Fin.forall_fin_succ]
  simp only [neymanPearsonFL_def, ne_eq, EReal.zero_ne_top, not_false_eq_true, Fin.cases_zero,
    IsEmpty.forall_iff, Fin.cases_succ, Fin.forall_fin_one, true_and]
  refine forall_congr' fun i ↦ ?_
  have hm1_pos : (0 : ℝ) < m1 i := Nat.cast_pos.mpr (hm1 i)
  change ((1 / (m1 i : ℝ)) * ∑ j : Fin (m1 i), logisticLoss (x1 i j) 1 w) - r i ≤ 0 ↔ _
  exact ⟨fun hle ↦ by have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.mp hle) hm1_pos.le
                      field_simp [hm1_pos.ne'] at hmul; linarith,
    fun hle ↦ by rw [sub_nonpos, one_div, inv_mul_le_iff₀ hm1_pos]; exact hle⟩

/-- Standing convexity and $C^1$ regularity (`SatisfiesStandingConvex`) hold for `neymanPearsonFL`.
-/
theorem neymanPearsonFL_satisfiesStandingConvex :
    (neymanPearsonFL x0 x1 r).SatisfiesStandingConvex := by
  rw [ConstrainedFLProblem.satisfiesStandingConvex_iff]
  obtain ⟨hprop, hlsc, hconv⟩ := isProper_lsc_convex_zero_ereal d
  refine ⟨fun i ↦ ?_, Fin.forall_fin_succ.mpr ⟨fun j ↦ Fin.elim0 j, fun i j ↦ ?_⟩,
    hprop, hlsc, hconv⟩
  · rw [show (neymanPearsonFL x0 x1 r).f i = fun w ↦ ((1 / (n : ℝ)) * (1 / (m0 i : ℝ))) *
        (∑ j ∈ Finset.univ, logisticLoss (x0 i j) 0 w) + 0 by
      ext w; simp [neymanPearsonFL_def, mul_assoc]]
    exact ⟨convexOn_affine_finset_sum Finset.univ _ 0 (by positivity)
        fun j _ ↦ convexOn_logisticLoss (x0 i j) 0,
      (contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_logisticLoss (x0 i j) 0)).add
        contDiff_const⟩
  · rw [show (fun w ↦ ((neymanPearsonFL x0 x1 r).c i.succ w).ofLp j) = fun w ↦
        (1 / (m1 i : ℝ)) * (∑ k ∈ Finset.univ, logisticLoss (x1 i k) 1 w) + (-r i) by
      ext w; change ((1 / (m1 i : ℝ)) * ∑ k : Fin (m1 i), logisticLoss (x1 i k) 1 w) - r i = _
      ring]
    exact ⟨convexOn_affine_finset_sum Finset.univ _ (-r i) (by positivity)
        fun k _ ↦ convexOn_logisticLoss (x1 i k) 1,
      (contDiff_const.mul (ContDiff.sum fun k _ ↦ contDiff_logisticLoss (x1 i k) 1)).add
        contDiff_const⟩

/-- Local Lipschitz continuity of objective gradients and constraint Jacobians holds for
`neymanPearsonFL`. -/
theorem neymanPearsonFL_hasLocallyLipschitzGrads :
    (neymanPearsonFL x0 x1 r).HasLocallyLipschitzGrads := by
  rw [ConstrainedFLProblem.hasLocallyLipschitzGrads_iff]
  refine ⟨fun i ↦ ?_, Fin.forall_fin_succ.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · let α : ℝ := (1 / (n : ℝ)) * (1 / (m0 i : ℝ))
    rw [show gradient ((neymanPearsonFL x0 x1 r).f i) =
        fun w ↦ α • ∑ j ∈ Finset.univ, gradient (logisticLoss (x0 i j) 0) w by
      ext w : 1; rw [show (neymanPearsonFL x0 x1 r).f i =
        fun z ↦ α * (∑ j ∈ Finset.univ, logisticLoss (x0 i j) 0 z) + 0 by
        ext z; simp [α, neymanPearsonFL_def, mul_assoc]]
      exact (hasGradientAt_affine_finset_sum Finset.univ α 0 fun j _ ↦ by
        rw [gradient_logisticLoss]; exact hasGradientAt_logisticLoss (x0 i j) 0 w).gradient]
    exact (lipschitzWith_finset_sum_smul Finset.univ α fun j _ ↦
      lipschitzWith_gradient_logisticLoss (x0 i j) 0).locallyLipschitz
  · rw [show fderiv ℝ ((neymanPearsonFL x0 x1 r).c 0) = fun _ ↦ 0 by ext _ _ j; exact Fin.elim0 j]
    exact (LipschitzWith.const 0).locallyLipschitz
  · let β : ℝ := 1 / (m1 i : ℝ)
    rw [show (neymanPearsonFL x0 x1 r).c i.succ = fun w ↦ WithLp.toLp 2
      fun _ : Fin (Fin.cases 0 (fun _ ↦ 1) i.succ) ↦
        β * (∑ j ∈ Finset.univ, logisticLoss (x1 i j) 1 w) + (-r i) by
      ext w _; change ((1 / (m1 i : ℝ)) * ∑ k : Fin (m1 i), logisticLoss (x1 i k) 1 w) - r i = _
      dsimp [β]; ring]
    exact locallyLipschitz_fderiv_constCoord _
      (fun w ↦ hasGradientAt_affine_finset_sum Finset.univ β (-r i) fun j _ ↦ by
        rw [gradient_logisticLoss]; exact hasGradientAt_logisticLoss (x1 i j) 1 w)
      (lipschitzWith_finset_sum_smul Finset.univ β fun j _ ↦
        lipschitzWith_gradient_logisticLoss (x1 i j) 1)
end NPInstance
end NeymanPearson

/-! ### 3. Linear-equality-constrained quadratic programming -/

section LCQP
variable {d n mEq : ℕ}

private noncomputable def doubleSignCLM (mEq : ℕ) :
    EuclideanSpace ℝ (Fin mEq) →L[ℝ] EuclideanSpace ℝ (Fin (2 * mEq)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin (2 * mEq) ↦
        if h : j.1 < mEq then y.ofLp ⟨j.1, h⟩ else -(y.ofLp ⟨j.1 - mEq, by omega⟩)
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs with h <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs with h <;> simp [mul_neg] }

private lemma doubleSignCLM_nonpos_iff (y : EuclideanSpace ℝ (Fin mEq)) :
    (∀ j : Fin (2 * mEq), (doubleSignCLM mEq y).ofLp j ≤ 0) ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy j ↦ by simp [hy]⟩; ext k
  have h1 : y.ofLp k ≤ 0 := by simpa [doubleSignCLM, k.2] using h ⟨k.1, by omega⟩
  have hnot : ¬ mEq + k.1 < mEq := by omega
  have hsub : mEq + k.1 - mEq = k.1 := by omega
  have h2 : -(y.ofLp k) ≤ 0 := by simpa [doubleSignCLM, hnot, hsub] using h ⟨mEq + k.1, by omega⟩
  change y.ofLp k = 0; linarith

section LCQPDefs
variable (A : Fin n → PrimalSpace d →L[ℝ] PrimalSpace d) (b : Fin n → PrimalSpace d)
  (C : Fin (n + 1) → PrimalSpace d →L[ℝ] EuclideanSpace ℝ (Fin mEq))
  (dVec : Fin (n + 1) → EuclideanSpace ℝ (Fin mEq))

/-- Linear-equality-constrained quadratic program encoded in `ConstrainedFLProblem`. -/
noncomputable def lcqpFL : ConstrainedFLProblem d n (fun _ ↦ 2 * mEq) where
  f i w := (1 / 2 : ℝ) * ⟪w, A i w⟫_ℝ + ⟪b i, w⟫_ℝ
  c i w := doubleSignCLM mEq (C i w + dVec i)
  h _ := 0
@[simp] theorem lcqpFL_f (i : Fin n) (w : PrimalSpace d) :
    (lcqpFL A b C dVec).f i w = (1 / 2 : ℝ) * ⟪w, A i w⟫_ℝ + ⟪b i, w⟫_ℝ := (rfl)
@[simp] theorem lcqpFL_h (w : PrimalSpace d) : (lcqpFL A b C dVec).h w = 0 := (rfl)

/-- Feasibility in `lcqpFL` is equivalent to $C_i w + d_i = 0$ for all $0 \le i \le n$. -/
theorem lcqpFL_isFeasible_iff (w : PrimalSpace d) :
    (lcqpFL A b C dVec).IsFeasible w ↔ ∀ i : Fin (n + 1), C i w + dVec i = 0 := by
  rw [ConstrainedFLProblem.isFeasible_iff]
  simp only [lcqpFL, ne_eq, EReal.zero_ne_top, not_false_eq_true, true_and]
  exact forall_congr' fun i ↦ doubleSignCLM_nonpos_iff (C i w + dVec i)

/-- Objective gradients and constraint Jacobians of `lcqpFL` are locally Lipschitz continuous. -/
theorem lcqpFL_hasLocallyLipschitzGrads : (lcqpFL A b C dVec).HasLocallyLipschitzGrads := by
  rw [ConstrainedFLProblem.hasLocallyLipschitzGrads_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · let Li : PrimalSpace d →L[ℝ] PrimalSpace d := (1 / 2 : ℝ) • (A i + (A i).adjoint)
    rw [show gradient ((lcqpFL A b C dVec).f i) = fun w ↦ Li w + b i by
      ext w : 1; simpa [Li, lcqpFL] using (hasGradientAt_quadFun (A i) (b i) 0 w).gradient]
    exact (Li.lipschitzWith.add (LipschitzWith.const (b i))).locallyLipschitz
  · rw [show fderiv ℝ ((lcqpFL A b C dVec).c i) = fun _ ↦ (doubleSignCLM mEq).comp (C i) by
      ext w : 1; rw [show (lcqpFL A b C dVec).c i =
        fun z ↦ ((doubleSignCLM mEq).comp (C i)) z + doubleSignCLM mEq (dVec i) by
        ext z idx; change (doubleSignCLM mEq (C i z + dVec i)).ofLp idx = _; rw [map_add]; rfl]
      exact (((doubleSignCLM mEq).comp (C i)).hasFDerivAt.add_const _).fderiv]
    exact (LipschitzWith.const _).locallyLipschitz
end LCQPDefs

/-- Under positive semidefiniteness $\langle w, A_i w \rangle \ge 0$ of each $A_i$, `lcqpFL`
satisfies `SatisfiesStandingConvex`. -/
theorem lcqpFL_satisfiesStandingConvex {A : Fin n → PrimalSpace d →L[ℝ] PrimalSpace d}
    {b : Fin n → PrimalSpace d} {C : Fin (n + 1) → PrimalSpace d →L[ℝ] EuclideanSpace ℝ (Fin mEq)}
    {dVec : Fin (n + 1) → EuclideanSpace ℝ (Fin mEq)}
    (hA_psd : ∀ (i : Fin n) (w : PrimalSpace d), 0 ≤ ⟪w, A i w⟫_ℝ) :
    (lcqpFL A b C dVec).SatisfiesStandingConvex := by
  rw [ConstrainedFLProblem.satisfiesStandingConvex_iff]
  obtain ⟨hprop, hlsc, hconv⟩ := isProper_lsc_convex_zero_ereal d
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, hprop, hlsc, hconv⟩
  · rw [show (lcqpFL A b C dVec).f i = fun w ↦ (1 / 2 : ℝ) * ⟪w, A i w⟫_ℝ + ⟪b i, w⟫_ℝ + 0 by
      ext w; simp]
    exact ⟨convexOn_quadFun (b i) 0 (hA_psd i), contDiff_quadFun (A i) (b i) 0⟩
  · let Lij : PrimalSpace d →L[ℝ] ℝ := (EuclideanSpace.proj j).comp ((doubleSignCLM mEq).comp (C i))
    let cij : ℝ := (doubleSignCLM mEq (dVec i)).ofLp j
    rw [show (fun w ↦ ((lcqpFL A b C dVec).c i w).ofLp j) = fun w ↦ Lij w + cij by
      ext w; change (doubleSignCLM mEq (C i w + dVec i)).ofLp j = Lij w + cij; rw [map_add]; rfl]
    exact convexOn_contDiff_affine Lij cij
end LCQP

/-! ### 4. Joint non-vacuity witness on a multi-client constrained FL instance -/

section NonVacuityWitness

/-- Primal optimizer $w^\star = (1, 0) \in \mathbb{R}^2$ for `benchmarkFL`. -/
noncomputable def benchmarkPrimalOpt : PrimalSpace 2 := EuclideanSpace.single 0 (1 : ℝ)
theorem benchmarkPrimalOpt_def : benchmarkPrimalOpt = EuclideanSpace.single 0 (1 : ℝ) := (rfl)

/-- Dual optimizer $\mu^\star = (1, 0, 0)$ for `benchmarkFL`, with active global multiplier $1$. -/
noncomputable def benchmarkDualOpt : DualBlockSpace 2 ![1, 1, 1] :=
  WithLp.toLp 2 <| Fin.cases (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    (Fin.cases (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) (fun _ ↦ WithLp.toLp 2 fun _ ↦ (0 : ℝ)))
theorem benchmarkDualOpt_def : benchmarkDualOpt = WithLp.toLp 2
    (Fin.cases (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
      (Fin.cases (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) (fun _ ↦ WithLp.toLp 2 fun _ ↦ (0 : ℝ)))) := (rfl)

/-- Explicit multi-client (`n = 2`), two-dimensional (`d = 2`) constrained FL benchmark with
strongly convex client objectives, active global and local constraints, inactive second-client
constraint, and nonsmooth Euclidean-norm regularizer $h(w) = \|w\|$. -/
noncomputable def benchmarkFL : ConstrainedFLProblem 2 2 ![1, 1, 1] where
  f _ w := (1 / 2 : ℝ) * ⟪w, ContinuousLinearMap.id ℝ (PrimalSpace 2) w⟫_ℝ +
    ⟪(-2 : ℝ) • benchmarkPrimalOpt, w⟫_ℝ + 2
  c := Fin.cases (fun w ↦ WithLp.toLp 2 fun _ ↦ w.ofLp 0 - 1)
    (Fin.cases (fun w ↦ WithLp.toLp 2 fun _ ↦ w.ofLp 1)
      (fun _ w ↦ WithLp.toLp 2 fun _ ↦ -w.ofLp 0))
  h w := (‖w‖ : EReal)
theorem benchmarkFL_def : benchmarkFL =
    ⟨fun _ w ↦ (1 / 2 : ℝ) * ⟪w, ContinuousLinearMap.id ℝ (PrimalSpace 2) w⟫_ℝ +
       ⟪(-2 : ℝ) • benchmarkPrimalOpt, w⟫_ℝ + 2,
     Fin.cases (fun w ↦ WithLp.toLp 2 fun _ ↦ w.ofLp 0 - 1)
       (Fin.cases (fun w ↦ WithLp.toLp 2 fun _ ↦ w.ofLp 1)
         (fun _ w ↦ WithLp.toLp 2 fun _ ↦ -w.ofLp 0)),
     fun w ↦ (‖w‖ : EReal)⟩ := (rfl)

private lemma benchmarkPrimalOpt_zero : benchmarkPrimalOpt.ofLp 0 = 1 := by
  simp [benchmarkPrimalOpt_def]
private lemma benchmarkPrimalOpt_one : benchmarkPrimalOpt.ofLp 1 = 0 := by
  simp [benchmarkPrimalOpt_def]
private lemma norm_benchmarkPrimalOpt : ‖benchmarkPrimalOpt‖ = 1 := by
  have hsq : ‖benchmarkPrimalOpt‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [benchmarkPrimalOpt_zero, benchmarkPrimalOpt_one]
  nlinarith [norm_nonneg benchmarkPrimalOpt]
private lemma benchmarkDualOpt_one : benchmarkDualOpt 1 = 0 := by ext _; rfl
private lemma benchmarkDualOpt_two : benchmarkDualOpt 2 = 0 := by ext _; rfl
private lemma benchmarkDualOpt_mem_cone : benchmarkDualOpt ∈ dualNonnegCone 2 ![1, 1, 1] := by
  rw [mem_dualNonnegCone_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  exact ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
private lemma inner_constCoord_one {k : ℕ} (hk : k = 1) (r s : ℝ) :
    ⟪WithLp.toLp 2 (fun _ : Fin k ↦ r), WithLp.toLp 2 (fun _ : Fin k ↦ s)⟫_ℝ = r * s := by
  subst hk; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma gradient_quad_id {d : ℕ} (a : ℝ) (b₀ : PrimalSpace d) (c₀ : ℝ) (w : PrimalSpace d) :
    gradient (fun z : PrimalSpace d ↦
      (1 / 2 : ℝ) * ⟪z, (a • ContinuousLinearMap.id ℝ (PrimalSpace d)) z⟫_ℝ + ⟪b₀, z⟫_ℝ + c₀) w =
      a • w + b₀ := by
  rw [(hasGradientAt_quadFun _ b₀ c₀ w).gradient]; refine ext_inner_right ℝ fun u ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_left, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring

private lemma fderiv_c0_benchmarkFL (w : PrimalSpace 2) :
    fderiv ℝ (benchmarkFL.c 0) w =
      (constCoordCLM (![1, 1, 1] 0)).comp (innerSL ℝ benchmarkPrimalOpt) := by
  let L0 := (constCoordCLM (![1, 1, 1] 0)).comp (innerSL ℝ benchmarkPrimalOpt)
  rw [show benchmarkFL.c 0 = fun z ↦ L0 z + WithLp.toLp 2 fun _ ↦ (-1 : ℝ) by
    ext z _; change z.ofLp 0 - 1 = ⟪benchmarkPrimalOpt, z⟫_ℝ + -1
    simp [benchmarkPrimalOpt_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, sub_eq_add_neg]]
  exact (L0.hasFDerivAt.add_const _).fderiv

private lemma benchmarkFL_satisfiesStandingConvex : benchmarkFL.SatisfiesStandingConvex := by
  rw [ConstrainedFLProblem.satisfiesStandingConvex_iff]
  refine ⟨fun _ ↦ ⟨convexOn_quadFun _ 2 fun _ ↦ by simp, contDiff_quadFun _ _ 2⟩,
    Fin.forall_fin_succ.mpr ⟨fun j ↦ ?_, Fin.forall_fin_two.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩,
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, ?_⟩
  · rw [show (fun w ↦ (benchmarkFL.c 0 w).ofLp j) = fun w ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w + (-1 : ℝ) by
      ext w; change w.ofLp 0 - 1 = w.ofLp 0 + -1; ring]
    exact convexOn_contDiff_affine (EuclideanSpace.proj (0 : Fin 2)) (-1)
  · rw [show (fun w ↦ (benchmarkFL.c (Fin.succ 0) w).ofLp j) = fun w ↦
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w + 0 by ext w; change w.ofLp 1 = w.ofLp 1 + 0; ring]
    exact convexOn_contDiff_affine (EuclideanSpace.proj (1 : Fin 2)) 0
  · rw [show (fun w ↦ (benchmarkFL.c (Fin.succ 1) w).ofLp j) = fun w ↦
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w + 0 by
      ext w; change -w.ofLp 0 = -w.ofLp 0 + 0; ring]
    exact convexOn_contDiff_affine (-EuclideanSpace.proj (0 : Fin 2)) 0
  · have hcvx : ConvexOn ℝ Set.univ (fun z : PrimalSpace 2 ↦ ‖z‖) :=
      ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ (norm_add_le _ _).trans_eq <| by
        simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
    convert hcvx.convex_epigraph using 1; ext ⟨z, r⟩; simp [benchmarkFL_def, EReal.coe_le_coe_iff]

private lemma benchmarkFL_hasLocallyLipschitzGrads : benchmarkFL.HasLocallyLipschitzGrads := by
  rw [ConstrainedFLProblem.hasLocallyLipschitzGrads_iff]
  refine ⟨fun i ↦ ?_, Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
  · rw [show benchmarkFL.f i = fun w ↦
        (1 / 2 : ℝ) * ⟪w, ((1 : ℝ) • ContinuousLinearMap.id ℝ (PrimalSpace 2)) w⟫_ℝ +
          ⟪(-2 : ℝ) • benchmarkPrimalOpt, w⟫_ℝ + 2 by ext w; simp [benchmarkFL_def],
      funext (gradient_quad_id 1 ((-2 : ℝ) • benchmarkPrimalOpt) 2)]
    have hid := (ContinuousLinearMap.id ℝ (PrimalSpace 2)).lipschitzWith
    simpa [one_smul] using (hid.add (LipschitzWith.const _)).locallyLipschitz
  · rw [funext fderiv_c0_benchmarkFL]; exact (LipschitzWith.const _).locallyLipschitz
  · let L1 := (constCoordCLM (![1, 1, 1] (Fin.succ 0))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    rw [show fderiv ℝ (benchmarkFL.c (Fin.succ 0)) = fun _ ↦ L1 from funext fun _ ↦ L1.fderiv]
    exact (LipschitzWith.const _).locallyLipschitz
  · let L2 := (constCoordCLM (![1, 1, 1] (Fin.succ 1))).comp
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    rw [show fderiv ℝ (benchmarkFL.c (Fin.succ 1)) = fun _ ↦ L2 from funext fun _ ↦ L2.fderiv]
    exact (LipschitzWith.const _).locallyLipschitz

private lemma benchmarkDualOpt_ne_zero : benchmarkDualOpt ≠ 0 := by
  intro h0; let j0 : Fin (![1, 1, 1] 0) := ⟨0, by simp⟩
  linarith [show (benchmarkDualOpt 0).ofLp j0 = 0 by simp [h0],
    show (benchmarkDualOpt 0).ofLp j0 = 1 from rfl]

private lemma benchmarkFL_isStrongDualPair :
    benchmarkFL.IsStrongDualPair benchmarkPrimalOpt benchmarkDualOpt := by
  have hfeas0 : benchmarkFL.IsFeasible benchmarkPrimalOpt := by
    rw [ConstrainedFLProblem.isFeasible_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨EReal.coe_ne_top _, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change benchmarkPrimalOpt.ofLp 0 - 1 ≤ 0; rw [benchmarkPrimalOpt_zero]; norm_num
    · change benchmarkPrimalOpt.ofLp 1 ≤ 0; rw [benchmarkPrimalOpt_one]
    · change -benchmarkPrimalOpt.ofLp 0 ≤ 0; rw [benchmarkPrimalOpt_zero]; norm_num
  have htot : ∀ w : PrimalSpace 2, benchmarkFL.totalObj w = (w.ofLp 0 - 2) ^ 2 + (w.ofLp 1) ^ 2 :=
    fun w ↦ by
      rw [ConstrainedFLProblem.totalObj_def, Fin.sum_univ_two]; dsimp [benchmarkFL]
      simp [EuclideanSpace.norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        benchmarkPrimalOpt_zero, benchmarkPrimalOpt_one]
      ring
  have hcost0 : benchmarkFL.totalCost benchmarkPrimalOpt = ((2 : ℝ) : EReal) := by
    rw [ConstrainedFLProblem.totalCost_def, htot, benchmarkPrimalOpt_zero, benchmarkPrimalOpt_one]
    change ((((1 - 2 : ℝ) ^ 2 + 0 ^ 2 : ℝ) : EReal) + (‖benchmarkPrimalOpt‖ : EReal)) = _
    rw [norm_benchmarkPrimalOpt, ← EReal.coe_add]; norm_num
  have hweak : ∀ {w : PrimalSpace 2} {μ : DualBlockSpace 2 ![1, 1, 1]},
      benchmarkFL.IsFeasible w → μ ∈ dualNonnegCone 2 ![1, 1, 1] →
        benchmarkFL.dualObjective μ ≤ benchmarkFL.totalCost w := by
    intro w μ hw hμ; rw [ConstrainedFLProblem.isFeasible_iff] at hw
    rw [mem_dualNonnegCone_iff] at hμ
    have hle : ⟪μ, benchmarkFL.totalConstraint w⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; exact Finset.sum_nonpos fun j _ ↦
        by simpa [mul_comm] using mul_nonpos_of_nonneg_of_nonpos (hμ i j) (hw.2 i j)
    have h1 : benchmarkFL.dualObjective μ ≤
        (benchmarkFL.lagrangian w μ : EReal) + benchmarkFL.h w :=
      by rw [ConstrainedFLProblem.dualObjective_def]; exact iInf_le _ w
    refine h1.trans ?_; rw [ConstrainedFLProblem.totalCost_def]; gcongr
    rw [ConstrainedFLProblem.lagrangian_def]; linarith
  have hdual_val : benchmarkFL.dualObjective benchmarkDualOpt = ((2 : ℝ) : EReal) := by
    refine le_antisymm (hcost0 ▸ hweak hfeas0 benchmarkDualOpt_mem_cone) ?_
    rw [ConstrainedFLProblem.dualObjective_def]; refine le_iInf fun w ↦ ?_
    have hinner : ⟪benchmarkDualOpt, benchmarkFL.totalConstraint w⟫_ℝ = w.ofLp 0 - 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, benchmarkDualOpt_one, benchmarkDualOpt_two,
        inner_zero_left, inner_zero_left, add_zero, add_zero,
        ConstrainedFLProblem.totalConstraint_apply]
      change ⟪WithLp.toLp 2 fun _ : Fin (![1, 1, 1] 0) ↦ (1 : ℝ),
        WithLp.toLp 2 fun _ : Fin (![1, 1, 1] 0) ↦ w.ofLp 0 - 1⟫_ℝ = _
      simpa using inner_constCoord_one (k := ![1, 1, 1] 0) (by simp) 1 (w.ofLp 0 - 1)
    have hw0 := (le_abs_self (w.ofLp 0)).trans ((linfNorm_apply_le w 0).trans (linfNorm_le_norm w))
    have hreal : (2 : ℝ) ≤ benchmarkFL.lagrangian w benchmarkDualOpt + ‖w‖ := by
      rw [ConstrainedFLProblem.lagrangian_def, htot, hinner]
      linarith [sq_nonneg (w.ofLp 0 - 1), sq_nonneg (w.ofLp 1),
        show ((w.ofLp 0 - 2) ^ 2 + (w.ofLp 1) ^ 2 + (w.ofLp 0 - 1)) + ‖w‖ =
          2 + (w.ofLp 0 - 1) ^ 2 + (w.ofLp 1) ^ 2 + (‖w‖ - w.ofLp 0) by ring]
    exact (EReal.coe_le_coe_iff.mpr hreal).trans_eq (by rw [EReal.coe_add]; rfl)
  rw [ConstrainedFLProblem.isStrongDualPair_iff, ConstrainedFLProblem.isPrimalOptimal_iff,
    ConstrainedFLProblem.isDualOptimal_iff]
  exact ⟨⟨hfeas0, fun w hw ↦ hcost0.trans_le (hdual_val.symm ▸ hweak hw benchmarkDualOpt_mem_cone)⟩,
    ⟨benchmarkDualOpt_mem_cone, fun μ hμ ↦ hdual_val.symm ▸ hcost0 ▸ hweak hfeas0 hμ⟩,
    hcost0.trans hdual_val.symm⟩

private lemma benchmarkFL_isKKTPair :
    benchmarkFL.IsKKTPair benchmarkPrimalOpt benchmarkDualOpt := by
  rw [ConstrainedFLProblem.isKKTPair_iff]
  refine ⟨EReal.coe_ne_top _, benchmarkDualOpt_mem_cone, ?_, ?_⟩
  · have hgrad_obj : gradient benchmarkFL.totalObj benchmarkPrimalOpt =
        (-2 : ℝ) • benchmarkPrimalOpt := by
      rw [show benchmarkFL.totalObj = fun w ↦
          (1 / 2 : ℝ) * ⟪w, ((2 : ℝ) • ContinuousLinearMap.id ℝ (PrimalSpace 2)) w⟫_ℝ +
            ⟪(-4 : ℝ) • benchmarkPrimalOpt, w⟫_ℝ + 4 by
        ext w; rw [ConstrainedFLProblem.totalObj_def, Fin.sum_univ_two]; dsimp [benchmarkFL]
        simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
          real_inner_smul_right]; ring, gradient_quad_id]
      module
    have hadj : benchmarkFL.constraintAdjointMul benchmarkPrimalOpt benchmarkDualOpt =
        benchmarkPrimalOpt := by
      rw [ConstrainedFLProblem.constraintAdjointMul_def, Fin.sum_univ_three, benchmarkDualOpt_one,
        benchmarkDualOpt_two, map_zero, map_zero, add_zero, add_zero, fderiv_c0_benchmarkFL]
      refine ext_inner_right ℝ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪WithLp.toLp 2 fun _ : Fin (![1, 1, 1] 0) ↦ (1 : ℝ),
        WithLp.toLp 2 fun _ : Fin (![1, 1, 1] 0) ↦ ⟪benchmarkPrimalOpt, v⟫_ℝ⟫_ℝ = _
      simpa using inner_constCoord_one (k := ![1, 1, 1] 0) (by simp) 1 ⟪benchmarkPrimalOpt, v⟫_ℝ
    rw [show -(gradient benchmarkFL.totalObj benchmarkPrimalOpt +
        benchmarkFL.constraintAdjointMul benchmarkPrimalOpt benchmarkDualOpt) =
        benchmarkPrimalOpt by rw [hgrad_obj, hadj]; module]
    change benchmarkPrimalOpt ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace 2)) (fun w ↦ (‖w‖ : EReal)) benchmarkPrimalOpt
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (PrimalSpace 2)) norm]; intro z
    rw [innerₗ_apply_apply, inner_sub_left, norm_benchmarkPrimalOpt,
      real_inner_self_eq_norm_sq, norm_benchmarkPrimalOpt]
    have hcs := real_inner_le_norm benchmarkPrimalOpt z
    rw [norm_benchmarkPrimalOpt, one_mul, real_inner_comm] at hcs; linarith
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨benchmarkDualOpt_mem_cone, fun ν hν ↦ ?_⟩
    rw [mem_dualNonnegCone_iff] at hν; rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hc0 : benchmarkFL.totalConstraint benchmarkPrimalOpt 0 = 0 := by
      ext _; simp only [ConstrainedFLProblem.totalConstraint_apply, WithLp.ofLp_zero, Pi.zero_apply]
      change benchmarkPrimalOpt.ofLp 0 - 1 = 0; rw [benchmarkPrimalOpt_zero]; ring
    have hc1 : benchmarkFL.totalConstraint benchmarkPrimalOpt 1 = 0 := by
      ext _; simp only [ConstrainedFLProblem.totalConstraint_apply, WithLp.ofLp_zero, Pi.zero_apply]
      exact benchmarkPrimalOpt_one
    have hc2 : benchmarkFL.totalConstraint benchmarkPrimalOpt 2 =
        WithLp.toLp 2 fun _ : Fin (![1, 1, 1] 2) ↦ (-1 : ℝ) := by
      ext _; simp only [ConstrainedFLProblem.totalConstraint_apply]
      change -benchmarkPrimalOpt.ofLp 0 = -1; rw [benchmarkPrimalOpt_zero]
    rw [hc0, hc1, hc2, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, benchmarkDualOpt_two,
      sub_zero, inner_zero_left, inner_zero_left, zero_add, zero_add,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [star_trivial]; change (ν 2).ofLp j * (-1 : ℝ) ≤ 0; linarith [hν 2 j]

/-- Joint non-vacuity witness: `benchmarkFL` simultaneously satisfies `SatisfiesStandingConvex` and
`HasLocallyLipschitzGrads`, and admits a primal-dual solution pair `(wStar, μStar)` with nonzero
optimal multiplier `μStar ≠ 0` satisfying both `IsStrongDualPair` and `IsKKTPair`. -/
theorem benchmarkFL_joint_nonvacuity :
    benchmarkFL.SatisfiesStandingConvex ∧ benchmarkFL.HasLocallyLipschitzGrads ∧
      ∃ wStar μStar, μStar ≠ 0 ∧
        benchmarkFL.IsStrongDualPair wStar μStar ∧ benchmarkFL.IsKKTPair wStar μStar :=
  ⟨benchmarkFL_satisfiesStandingConvex, benchmarkFL_hasLocallyLipschitzGrads,
    benchmarkPrimalOpt, benchmarkDualOpt, benchmarkDualOpt_ne_zero,
    benchmarkFL_isStrongDualPair, benchmarkFL_isKKTPair⟩

end NonVacuityWitness
end Papers.arxiv_2310_10117
