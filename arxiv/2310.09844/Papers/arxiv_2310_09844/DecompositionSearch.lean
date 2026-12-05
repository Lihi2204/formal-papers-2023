module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs
public import Papers.arxiv_2310_09844.TrainingProblems
public import Papers.arxiv_2310_09844.RiskMeasures
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Projection

/-!
# Decomposition Algorithm, Search Theory Models, and Exponential Linearization

Formalizes Section 5, Subsection 5.1, the `√I` Lipschitz
bound (Subsection 5.3), and Subsection 7.2 of
*Risk-Adaptive Local Decision Rules* (`arXiv:2310.09844`, Royset & Lejeune,
`RoysetLejeune_decisionrules_revision2a.tex`, 2023-10-15) under standard Lean axioms.
Source note (Subsection 5.1, Step 1): `L^ν` bounds `(AP)^ν(ξ^ν(ω))` with `(ψ₀^ν, ψ^ν)`.
-/

@[expose] public section
noncomputable section
open Filter Set Topology ProbabilityTheory
namespace Papers.arxiv_2310_09844

/-! ### Section 5.1: Decomposition Algorithm -/
section DecompositionAlgorithm
variable {Ω : Type*} {r n m q : ℕ}
/-- Decomposed regularization functional `hF F + θ * ∑ i, nrm (B_i)` on `(F, B)`. -/
def decompAffineReg {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (hF : C(↥Ξ, EuclideanSpace ℝ (Fin n)) → ℝ) (θ : ℝ) (nrm : EuclideanSpace ℝ (Fin r) → ℝ)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n))) (B : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  hF F + θ * ∑ i : Fin m, nrm (WithLp.toLp 2 (B i))
lemma decompAffineReg_nonneg {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {hF : C(↥Ξ, EuclideanSpace ℝ (Fin n)) → ℝ} {θ : ℝ} {nrm : EuclideanSpace ℝ (Fin r) → ℝ}
    (hhF : ∀ F, 0 ≤ hF F) (hθ : 0 ≤ θ) (hnrm : ∀ u, 0 ≤ nrm u)
    (F : C(↥Ξ, EuclideanSpace ℝ (Fin n))) (B : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ decompAffineReg hF θ nrm F B :=
  add_nonneg (hhF F) (mul_nonneg hθ (Finset.sum_nonneg fun _ _ ↦ hnrm _))
/-- Row-wise Step 2 separation feasibility predicate for `(u, β) ∈ ℝ^r × ℝ`. -/
def IsStep2RowFeasible (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δν : EReal) (yi : Ω → ℝ)
    (u : EuclideanSpace ℝ (Fin r)) (β : ℝ) : Prop :=
  ∀ ω : Ω, (yi ω = 1 → ((inner ℝ u (ξ ω) + β : ℝ) : EReal) ∈ Set.Icc (ε : EReal) δν) ∧
    (yi ω = 0 → ((inner ℝ u (ξ ω) + β : ℝ) : EReal) ∈ Set.Icc (-δν) (-(ε : EReal)))
private lemma exists_inner_eq_of_linearIndependent {ξ : Ω → EuclideanSpace ℝ (Fin r)}
    (hξ : LinearIndependent ℝ ξ) (c : Ω → ℝ) : ∃ u, ∀ ω, inner ℝ u (ξ ω) = c ω := by
  let S := Submodule.span ℝ (Set.range ξ); obtain ⟨T, hST⟩ := S.exists_isCompl
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))).symm (((Module.Basis.span
    hξ).constr ℝ c).comp (Submodule.projectionOnto S T hST)).toContinuousLinearMap, fun ω ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change ((Module.Basis.span hξ).constr ℝ c) (Submodule.projectionOnto S T hST (ξ ω)) = c ω
  rw [Submodule.projectionOnto_apply_of_mem_left hST (Submodule.subset_span ⟨ω, rfl⟩),
    ← Module.Basis.span_apply hξ ω, Module.Basis.constr_basis]
/-- **Step 2 Sublevel Compactness** for non-constant `yi` and continuous coercive `nrm`. -/
lemma isCompact_step2Row_sublevel {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δν : EReal}
    {yi : Ω → ℝ} (hω₁ : ∃ ω₁, yi ω₁ = 1) (hω₀ : ∃ ω₀, yi ω₀ = 0)
    {nrm : EuclideanSpace ℝ (Fin r) → ℝ} (hnrm_cont : Continuous nrm) {M : ℝ} (hM : 0 < M)
    (hcoercive : ∀ u, M * ‖u‖ ≤ nrm u) (u₀ : EuclideanSpace ℝ (Fin r)) :
    IsCompact {p : EuclideanSpace ℝ (Fin r) × ℝ |
      IsStep2RowFeasible ξ ε δν yi p.1 p.2 ∧ nrm p.1 ≤ nrm u₀} := by
  obtain ⟨ω₁, h1⟩ := hω₁; obtain ⟨ω₀, h0⟩ := hω₀
  let Ru := max (nrm u₀ / M) 0; let Rb := |ε| + Ru * max ‖ξ ω₁‖ ‖ξ ω₀‖
  have hcl : ∀ (P : Prop) ω (a b : EReal), IsClosed {p : EuclideanSpace ℝ (Fin r) × ℝ | P →
      ((inner ℝ p.1 (ξ ω) + p.2 : ℝ) : EReal) ∈ Set.Icc a b} := fun P ω a b ↦ by
    by_cases hP : P <;> simp only [hP, true_implies, false_implies, Set.ofPred_true, isClosed_univ]
    exact isClosed_Icc.preimage (continuous_coe_real_ereal.comp
      ((continuous_fst.inner continuous_const).add continuous_snd))
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin r) × ℝ |
      IsStep2RowFeasible ξ ε δν yi p.1 p.2 ∧ nrm p.1 ≤ nrm u₀} :=
    (show {p : EuclideanSpace ℝ (Fin r) × ℝ | IsStep2RowFeasible ξ ε δν yi p.1 p.2 ∧
        nrm p.1 ≤ nrm u₀} = (⋂ ω, {p | yi ω = 1 → ((inner ℝ p.1 (ξ ω) + p.2 : ℝ) : EReal) ∈
        Set.Icc ↑ε δν} ∩ {p | yi ω = 0 → ((inner ℝ p.1 (ξ ω) + p.2 : ℝ) : EReal) ∈
        Set.Icc (-δν) (-↑ε)}) ∩ {p | nrm p.1 ≤ nrm u₀} from by
      ext ⟨u, β⟩; simp [IsStep2RowFeasible]) ▸ (isClosed_iInter fun ω ↦ (hcl _ ω _ _).inter
      (hcl _ ω _ _)).inter (isClosed_le (hnrm_cont.comp continuous_fst) continuous_const)
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) Ru).prod
    (isCompact_Icc (a := -Rb) (b := Rb))).of_isClosed_subset hclosed fun ⟨u, β⟩ ⟨hf, hn⟩ ↦ ?_
  have hu : ‖u‖ ≤ Ru := ((le_div_iff₀' hM).mpr ((hcoercive u).trans hn)).trans (le_max_left _ _)
  have hcs : ∀ {w}, ‖w‖ ≤ max ‖ξ ω₁‖ ‖ξ ω₀‖ → |inner ℝ u w| ≤ Ru * max ‖ξ ω₁‖ ‖ξ ω₀‖ := fun hw ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hw (norm_nonneg _) (le_max_right _ _))
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
    ⟨by linarith [show ε ≤ inner ℝ u (ξ ω₁) + β by exact_mod_cast ((hf ω₁).1 h1).1,
      le_of_abs_le (hcs (le_max_left _ _)), neg_abs_le ε],
     by linarith [show inner ℝ u (ξ ω₀) + β ≤ -ε by exact_mod_cast ((hf ω₀).2 h0).2,
      neg_le_of_abs_le (hcs (le_max_right _ _)), neg_abs_le ε]⟩⟩
/-- **Step 2 Row Argmin Existence** for non-constant `yi` and continuous coercive `nrm`. -/
theorem decom_step2_row_argmin_exists {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δν : EReal}
    {yi : Ω → ℝ} (hω₁ : ∃ ω₁, yi ω₁ = 1) (hω₀ : ∃ ω₀, yi ω₀ = 0)
    {nrm : EuclideanSpace ℝ (Fin r) → ℝ} (hnrm_cont : Continuous nrm) {M : ℝ} (hM : 0 < M)
    (hcoercive : ∀ u, M * ‖u‖ ≤ nrm u) {u₀ : EuclideanSpace ℝ (Fin r)} {β₀ : ℝ}
    (hfeas₀ : IsStep2RowFeasible ξ ε δν yi u₀ β₀) :
    ∃ uStar βStar, IsStep2RowFeasible ξ ε δν yi uStar βStar ∧
      ∀ u β, IsStep2RowFeasible ξ ε δν yi u β → nrm uStar ≤ nrm u := by
  let S := {p : EuclideanSpace ℝ (Fin r) × ℝ |
    IsStep2RowFeasible ξ ε δν yi p.1 p.2 ∧ nrm p.1 ≤ nrm u₀}
  obtain ⟨⟨uS, βS⟩, hm, hmin⟩ := (isCompact_step2Row_sublevel (ξ := ξ) (ε := ε) (δν := δν) hω₁
    hω₀ hnrm_cont hM hcoercive u₀).exists_isMinOn (⟨(u₀, β₀), hfeas₀, le_rfl⟩ : S.Nonempty)
    (hnrm_cont.comp continuous_fst).continuousOn
  exact ⟨uS, βS, hm.1, fun u β hf ↦ if hle : nrm u ≤ nrm u₀ then hmin (⟨hf, hle⟩ : (u, β) ∈ S)
    else hm.2.trans (not_le.mp hle).le⟩
/-- **Step 2 Full Argmin Existence**: constructs `(Bstar, bstar)` minimizing `nrm (B i)` per row. -/
theorem decom_step2_argmin_exists [Nonempty Ω] {ξ : Ω → EuclideanSpace ℝ (Fin r)}
    (hξ_lin : LinearIndependent ℝ ξ) {ε : ℝ} (hε : 0 < ε) {δν : EReal} (hδν : (ε : EReal) ≤ δν)
    {y : Ω → EuclideanSpace ℝ (Fin m)} (hy : ∀ ω, y ω ∈ binaryVecSet m)
    {nrm : EuclideanSpace ℝ (Fin r) → ℝ} (hnrm_cont : Continuous nrm) (hnrm_zero : nrm 0 = 0)
    {M : ℝ} (hM : 0 < M) (hcoercive : ∀ u, M * ‖u‖ ≤ nrm u) :
    ∃ (Bstar : Matrix (Fin m) (Fin r) ℝ) (bstar : EuclideanSpace ℝ (Fin m)),
      (∀ i, (∀ ω, y ω i = 1) → Bstar i = 0 ∧ bstar i = ε) ∧
      (∀ i, (∀ ω, y ω i = 0) → Bstar i = 0 ∧ bstar i = -ε) ∧
      (∀ i, IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) (WithLp.toLp 2 (Bstar i)) (bstar i)) ∧
      (∀ i u β, IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) u β →
        nrm (WithLp.toLp 2 (Bstar i)) ≤ nrm u) ∧
      (∀ ω, affineRule Bstar bstar (ξ ω) ∈ marginSet m ε δν ∧
        heaviside (affineRule Bstar bstar (ξ ω)) = y ω) := by
  classical
  have hnrm_nn : ∀ u, 0 ≤ nrm u := fun u ↦ (mul_nonneg hM.le (norm_nonneg u)).trans (hcoercive u)
  have hrow : ∀ i : Fin m, ∃ (u : EuclideanSpace ℝ (Fin r)) (β : ℝ),
      ((∀ ω, y ω i = 1) → u = 0 ∧ β = ε) ∧ ((∀ ω, y ω i = 0) → u = 0 ∧ β = -ε) ∧
      IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) u β ∧
      ∀ u' β', IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) u' β' → nrm u ≤ nrm u' := fun i ↦ by
    by_cases h1 : ∀ ω, y ω i = 1
    · exact ⟨0, ε, fun _ ↦ ⟨rfl, rfl⟩, fun h0 ↦ absurd ((h0 ‹Nonempty Ω›.some).symm.trans
        (h1 _)) zero_ne_one, fun ω ↦ ⟨fun _ ↦ by simp [hδν], fun h0 ↦
        absurd (h0.symm.trans (h1 ω)) zero_ne_one⟩, fun _ _ _ ↦ hnrm_zero ▸ hnrm_nn _⟩
    · by_cases h0 : ∀ ω, y ω i = 0
      · exact ⟨0, -ε, fun h1' ↦ absurd h1' h1, fun _ ↦ ⟨rfl, rfl⟩, fun ω ↦ ⟨fun h1' ↦
          absurd ((h0 ω).symm.trans h1') zero_ne_one, fun _ ↦ by
          simp [EReal.coe_neg, EReal.neg_le_neg_iff.mpr hδν]⟩, fun _ _ _ ↦ hnrm_zero ▸ hnrm_nn _⟩
      · obtain ⟨u₀, hu⟩ := exists_inner_eq_of_linearIndependent hξ_lin fun ω ↦
          if y ω i = 1 then ε else -ε
        obtain ⟨uS, βS, hf, hm⟩ := decom_step2_row_argmin_exists
          (by by_contra! h; exact h0 fun ω ↦ (mem_binaryVecSet_iff.mp (hy ω) i).resolve_right (h ω))
          (by by_contra! h; exact h1 fun ω ↦ (mem_binaryVecSet_iff.mp (hy ω) i).resolve_left (h ω))
          hnrm_cont hM hcoercive (fun ω ↦ ⟨fun hy1 ↦ by simp [hu ω, hy1, hδν], fun hy0 ↦ by
            simp [hu ω, show y ω i ≠ 1 from fun h ↦ by simp [h] at hy0, EReal.coe_neg,
              EReal.neg_le_neg_iff.mpr hδν]⟩ : IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) u₀ 0)
        exact ⟨uS, βS, fun h1' ↦ absurd h1' h1, fun h0' ↦ absurd h0' h0, hf, hm⟩
  choose u β hu1 hu0 hfeas hmin using hrow
  let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ u i j; let b := WithLp.toLp 2 β
  have hB : ∀ i, WithLp.toLp 2 (B i) = u i := fun i ↦ by ext j; rfl
  refine ⟨B, b, fun i hi ↦ ⟨congrArg WithLp.ofLp (hu1 i hi).1, (hu1 i hi).2⟩,
    fun i hi ↦ ⟨congrArg WithLp.ofLp (hu0 i hi).1, (hu0 i hi).2⟩, fun i ↦ (hB i).symm ▸ hfeas i,
    fun i ↦ (hB i).symm ▸ hmin i, fun ω ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · rw [affineRule_apply_eq_inner, hB i]; exact (mem_binaryVecSet_iff.mp (hy ω) i).elim
      (fun h ↦ .inl ((hfeas i ω).2 h)) (fun h ↦ .inr ((hfeas i ω).1 h))
  · ext i; rcases mem_binaryVecSet_iff.mp (hy ω) i with h0 | h1
    · rw [h0, heaviside_eq_zero_iff, affineRule_apply_eq_inner, hB i]
      linarith [show inner ℝ (u i) (ξ ω) + b i ≤ -ε by exact_mod_cast ((hfeas i ω).2 h0).2]
    · rw [h1, heaviside_eq_one_iff, affineRule_apply_eq_inner, hB i]
      linarith [show ε ≤ inner ℝ (u i) (ξ ω) + b i by exact_mod_cast ((hfeas i ω).1 h1).1]
/-- **Step 2 Existence under Linear Independence**: `decom_step2_argmin_exists` for `norm`. -/
theorem decom_step2_exists_of_linearIndependent [Nonempty Ω] {ξ : Ω → EuclideanSpace ℝ (Fin r)}
    (hξ_lin : LinearIndependent ℝ ξ) {ε : ℝ} (hε : 0 < ε) {δν : EReal} (hδν : (ε : EReal) ≤ δν)
    {y : Ω → EuclideanSpace ℝ (Fin m)} (hy : ∀ ω, y ω ∈ binaryVecSet m) :
    ∃ (B : Matrix (Fin m) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin m)),
      (∀ i, (∀ ω, y ω i = 1) → B i = 0 ∧ b i = ε) ∧ (∀ i, (∀ ω, y ω i = 0) → B i = 0 ∧ b i = -ε) ∧
      (∀ i, IsStep2RowFeasible ξ ε δν (fun ω ↦ y ω i) (WithLp.toLp 2 (B i)) (b i)) ∧
      (∀ ω, affineRule B b (ξ ω) ∈ marginSet m ε δν ∧ heaviside (affineRule B b (ξ ω)) = y ω) :=
  let ⟨B, b, h1, h0, hfeas, _, hm⟩ := decom_step2_argmin_exists hξ_lin hε hδν hy
    continuous_norm norm_zero zero_lt_one fun u ↦ (one_mul ‖u‖).le; ⟨B, b, h1, h0, hfeas, hm⟩
section Step1And3
variable {Ξ : Set (EuclideanSpace ℝ (Fin r))}
  {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
  {ψ₀ν : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {ψν : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) → ℝ} {R₀ : (Ω → ℝ) → ℝ}
  {Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))} {Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m))}
  {h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ}
  {ξ : Ω → ↥Ξ} {ε : ℝ} {δν : EReal}
/-- **Step 1 Valid Lower Bound**: `R₀ Lν ≤ tpContMinVal` when `Lν ≤ (AP)^ν(ξ)`. -/
theorem decom_step1_lower_bound [Fintype Ω] [Nonempty Ω] (hR₀_mono : Monotone R₀)
    (hh_nn : ∀ F G, 0 ≤ h (F, G)) {Lν : Ω → ℝ}
    (hLν : ∀ ω, (Lν ω : EReal) ≤ actualMinVal C ψ₀ν ψν (ξ ω)) :
    (R₀ Lν : EReal) ≤ tpContMinVal C ψ₀ν ψν R₀ (fun _ ↦ worstCaseRisk) Fset Gset h ξ ε δν := by
  refine le_tpContMinVal_iff.mpr fun F G hFG ↦ ?_
  rcases isTpContFeasible_iff.mp hFG with ⟨_, _, hR, hC, _⟩
  rw [EReal.coe_le_coe_iff, tpContObj_apply]
  exact (hR₀_mono fun ω ↦ EReal.coe_le_coe_iff.mp ((hLν ω).trans (actualMinVal_le_of_feasible
    (isActualFeasible_iff.mpr ⟨hC ω, fun k ↦ worstCaseRisk_le_iff.mp (hR k) ω⟩)))).trans
    (le_add_of_nonneg_right (hh_nn F G))
/-- **Step 3 Feasibility and Upper Bound**: combining Step 2 `(Bν, bν)` with Step 3 `Fν`. -/
theorem decom_step3_feasible_upper_bound [Fintype Ω] [Nonempty Ω]
    {Bν : Matrix (Fin m) (Fin r) ℝ} {bν : EuclideanSpace ℝ (Fin m)}
    {yν : Ω → EuclideanSpace ℝ (Fin m)}
    (hBν_margin : ∀ ω, affineRule Bν bν (ξ ω) ∈ marginSet m ε δν)
    (hBν_heav : ∀ ω, heaviside (affineRule Bν bν (ξ ω)) = yν ω)
    (hGν : affineContRule Ξ Bν bν ∈ Gset) {Fν : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    (hFν_mem : Fν ∈ Fset) (hFν_C : ∀ ω, (Fν (ξ ω), yν ω) ∈ C)
    (hFν_ψ : ∀ k ω, ψν k ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), yν ω) ≤ 0) :
    let Uν := R₀ (fun ω ↦ ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), yν ω)) +
      h (Fν, affineContRule Ξ Bν bν)
    IsTpContFeasible C ψν (fun _ ↦ worstCaseRisk) Fset Gset ξ ε δν Fν (affineContRule Ξ Bν bν) ∧
    tpContMinVal C ψ₀ν ψν R₀ (fun _ ↦ worstCaseRisk) Fset Gset h ξ ε δν ≤ (Uν : EReal) := by
  have hfeas : IsTpContFeasible C ψν (fun _ ↦ worstCaseRisk) Fset Gset ξ ε δν Fν
      (affineContRule Ξ Bν bν) := isTpContFeasible_iff.mpr ⟨hFν_mem, hGν, fun k ↦
    worstCaseRisk_le_iff.mpr fun ω ↦ by rw [affineContRule_apply, hBν_heav]; exact hFν_ψ k ω,
    fun ω ↦ by rw [affineContRule_apply, hBν_heav]; exact hFν_C ω,
    fun ω ↦ by rw [affineContRule_apply]; exact hBν_margin ω⟩
  exact ⟨hfeas, (tpContMinVal_le_of_feasible hfeas).trans_eq (congrArg (· : ℝ → EReal) (by
    rw [tpContObj_apply]; simp_rw [affineContRule_apply, hBν_heav]))⟩
/-- **Step 3 Relative Gap**: if `Lval ≤ m^ν ≤ Uν` and `0 < Lval`, then `0 ≤ (Uν - Lval) / Lval`. -/
lemma decom_step3_relGap_nonneg {R : Fin q → (Ω → ℝ) → ℝ} {Lval Uν : ℝ}
    (hL : (Lval : EReal) ≤ tpContMinVal C ψ₀ν ψν R₀ R Fset Gset h ξ ε δν)
    (hU : tpContMinVal C ψ₀ν ψν R₀ R Fset Gset h ξ ε δν ≤ (Uν : EReal))
    (hL_pos : 0 < Lval) : 0 ≤ (Uν - Lval) / Lval :=
  div_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hL.trans hU))) hL_pos.le
end Step1And3
end DecompositionAlgorithm

/-! ### Section 5: Search Theory Problems `(SP2)(ξ)` and `(SP1)(ξ)` -/
section SearchTheoryProblems
/-- Adjacency neighborhood `N(c)` on the `9 × 9` grid (`Fin 81`): `|Δrow| + |Δcol| ≤ 1`. -/
def gridNeighbors (c : Fin 81) : Finset (Fin 81) := Finset.univ.filter fun c' : Fin 81 ↦
  ((c.val / 9 : ℤ) - (c'.val / 9 : ℤ)).natAbs + ((c.val % 9 : ℤ) - (c'.val % 9 : ℤ)).natAbs ≤ 1
@[simp, grind =] lemma mem_gridNeighbors_iff {c c' : Fin 81} : c' ∈ gridNeighbors c ↔
    ((c.val / 9 : ℤ) - (c'.val / 9 : ℤ)).natAbs +
      ((c.val % 9 : ℤ) - (c'.val % 9 : ℤ)).natAbs ≤ 1 := by simp [gridNeighbors]
lemma mem_gridNeighbors_self (c : Fin 81) : c ∈ gridNeighbors c := by simp [gridNeighbors]
lemma mem_gridNeighbors_comm {c c' : Fin 81} : c' ∈ gridNeighbors c ↔ c ∈ gridNeighbors c' := by
  simp only [mem_gridNeighbors_iff]; rw [← Int.natAbs_neg ((c.val / 9 : ℤ) - _), neg_sub,
    ← Int.natAbs_neg ((c.val % 9 : ℤ) - _), neg_sub]
/-- Expected nondetection probability `∑_i q_i exp(-α ∑_{c, t} ζ_{c, t, i} y_{c, t})`. -/
def spNonDetectProb {I C T : ℕ} (q : Fin I → ℝ) (α : ℝ) (ζ : Fin C → Fin T → Fin I → ℝ)
    (y : Fin C → Fin T → ℝ) : ℝ :=
  ∑ i : Fin I, q i * Real.exp (-α * ∑ c : Fin C, ∑ t : Fin T, ζ c t i * y c t)
lemma spNonDetectProb_nonneg {I C T : ℕ} {q : Fin I → ℝ} (hq : ∀ i, 0 ≤ q i) (α : ℝ)
    (ζ : Fin C → Fin T → Fin I → ℝ) (y : Fin C → Fin T → ℝ) : 0 ≤ spNonDetectProb q α ζ y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (Real.exp_pos _).le
/-- Searcher path constraints `(10)-(11)` and binarity `y_{c, t} ∈ {0, 1}`. -/
def IsSpPath {C T : ℕ} (N : Fin C → Finset (Fin C)) (y : Fin C → Fin T → ℝ) : Prop :=
  (∀ t : Fin T, ∑ c : Fin C, y c t = 1) ∧
  (∀ c : Fin C, ∀ t : Fin T, ∀ ht : t.val + 1 < T, y c ⟨t.val + 1, ht⟩ ≤ ∑ c' ∈ N c, y c' t) ∧
  (∀ c : Fin C, ∀ t : Fin T, y c t = 0 ∨ y c t = 1)
lemma exists_isSpPath_gridNeighbors : ∃ y : Fin 81 → Fin 8 → ℝ, IsSpPath gridNeighbors y :=
  ⟨fun c _ ↦ if c = 40 then 1 else 0, fun _ ↦ by simp, fun c _ _ ↦ by
    by_cases hc : c = 40 <;> simp [hc]; split_ifs <;> norm_num,
    fun c _ ↦ by by_cases hc : c = 40 <;> simp [hc]⟩
/-- Reshape `EuclideanSpace ℝ (Fin (C * T))` ↔ `Fin C → Fin T → ℝ`. -/
def spVecToMat {C T : ℕ} (v : EuclideanSpace ℝ (Fin (C * T))) : Fin C → Fin T → ℝ :=
  fun c t ↦ v (finProdFinEquiv (c, t))
/-- Flatten `Fin C → Fin T → ℝ` into `EuclideanSpace ℝ (Fin (C * T))`. -/
def spMatToVec {C T : ℕ} (y : Fin C → Fin T → ℝ) : EuclideanSpace ℝ (Fin (C * T)) :=
  WithLp.toLp 2 fun k : Fin (C * T) ↦ y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
@[simp, grind =] lemma spVecToMat_apply {C T : ℕ} {v : EuclideanSpace ℝ (Fin (C * T))}
    {c : Fin C} {t : Fin T} : spVecToMat v c t = v (finProdFinEquiv (c, t)) := rfl
@[simp, grind =] lemma spMatToVec_apply {C T : ℕ} {y : Fin C → Fin T → ℝ} {k : Fin (C * T)} :
    spMatToVec y k = y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
@[simp] lemma spVecToMat_spMatToVec {C T : ℕ} (y : Fin C → Fin T → ℝ) :
    spVecToMat (spMatToVec y) = y := by ext c t; simp [spVecToMat_apply, spMatToVec_apply]
@[simp] lemma spMatToVec_spVecToMat {C T : ℕ} (v : EuclideanSpace ℝ (Fin (C * T))) :
    spMatToVec (spVecToMat v) = v := by
  ext k; rw [spMatToVec_apply, spVecToMat_apply, finProdFinEquiv.apply_symm_apply]
lemma spMatToVec_mem_binaryVecSet_iff {C T : ℕ} {y : Fin C → Fin T → ℝ} :
    spMatToVec y ∈ binaryVecSet (C * T) ↔ ∀ c t, y c t = 0 ∨ y c t = 1 := by
  rw [mem_binaryVecSet_iff]; exact ⟨fun h c t ↦ by simpa using h (finProdFinEquiv (c, t)),
    fun h k ↦ by rw [spMatToVec_apply]; exact h _ _⟩
section SpApis
variable {r I C T : ℕ}
/-- Feasibility predicate for `(SP2)(ξ)`. -/
def IsSp2Feasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ) (α : EuclideanSpace ℝ (Fin r) → ℝ)
    (ζ₂ : Fin C → Fin T → Fin I → ℝ) (N : Fin C → Finset (Fin C)) (τ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) (y : Fin C → Fin T → ℝ) : Prop :=
  spNonDetectProb (q ξ) (α ξ) ζ₂ y ≤ τ ∧ IsSpPath N y
/-- Objective value of `(SP2)(ξ)` and `(SP1)(ξ)`. -/
def sp2Obj (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ) (α : EuclideanSpace ℝ (Fin r) → ℝ)
    (ζ₁ : Fin C → Fin T → Fin I → ℝ) (ξ : EuclideanSpace ℝ (Fin r)) (y : Fin C → Fin T → ℝ) : ℝ :=
  spNonDetectProb (q ξ) (α ξ) ζ₁ y
/-- Feasibility predicate for `(SP1)(ξ)`. -/
def IsSp1Feasible (N : Fin C → Finset (Fin C)) (y : Fin C → Fin T → ℝ) : Prop := IsSpPath N y
/-- `9 × 9` grid (`C = 81, T = 8, I = 100`) `(SP2)(ξ)` feasibility. -/
def IsGridSp2Feasible (q : EuclideanSpace ℝ (Fin r) → Fin 100 → ℝ)
    (α : EuclideanSpace ℝ (Fin r) → ℝ) (ζ₂ : Fin 81 → Fin 8 → Fin 100 → ℝ) (τ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin r)) (y : Fin 81 → Fin 8 → ℝ) : Prop :=
  IsSp2Feasible q α ζ₂ gridNeighbors τ ξ y
/-- `9 × 9` grid (`C = 81, T = 8`) `(SP1)(ξ)` feasibility. -/
def IsGridSp1Feasible (y : Fin 81 → Fin 8 → ℝ) : Prop := IsSp1Feasible gridNeighbors y
/-- Path constraint set `C_sp` inside `ℝ^0 × ℝ^(C * T)`. -/
def spPathSet (T : ℕ) (N : Fin C → Finset (Fin C)) :
    Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (C * T))) :=
  {xy | IsSpPath N (spVecToMat xy.2)}
/-- Bridge: `(SP2)(ξ)` feasibility equals `IsActualFeasible` on `spPathSet T N`. -/
lemma isSp2Feasible_iff_isActualFeasible {q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ}
    {α : EuclideanSpace ℝ (Fin r) → ℝ} {ζ₂ : Fin C → Fin T → Fin I → ℝ}
    {N : Fin C → Finset (Fin C)} {τ : ℝ} {ξ : EuclideanSpace ℝ (Fin r)} {y : Fin C → Fin T → ℝ} :
    IsSp2Feasible q α ζ₂ N τ ξ y ↔ IsActualFeasible (spPathSet T N)
      (fun (_ : Fin 1) p ↦ spNonDetectProb (q p.1) (α p.1) ζ₂ (spVecToMat p.2.2) - τ)
      ξ 0 (spMatToVec y) := by
  rw [IsSp2Feasible, isActualFeasible_iff, spPathSet, Set.mem_ofPred_eq,
    spVecToMat_spMatToVec, Fin.forall_fin_one, sub_nonpos]; exact and_comm
/-- Bridge: `(SP1)(ξ)` feasibility equals `IsActualFeasible` on `spPathSet T N`. -/
lemma isSp1Feasible_iff_isActualFeasible {N : Fin C → Finset (Fin C)}
    {ξ : EuclideanSpace ℝ (Fin r)} {y : Fin C → Fin T → ℝ} :
    IsSp1Feasible N y ↔ IsActualFeasible (spPathSet T N) (Fin.elim0 : Fin 0 →
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (C * T)) → ℝ)
      ξ 0 (spMatToVec y) := by
  rw [IsSp1Feasible, isActualFeasible_finZero_iff, spPathSet, Set.mem_ofPred_eq,
    spVecToMat_spMatToVec]
end SpApis
end SearchTheoryProblems

/-! ### Subsection 7.2: Exponential Linearization & `[0, 1]` Relaxation -/
section ExponentialLinearization
private lemma eq_ite_of_single_support {T : ℕ} (k : Fin (T + 1)) {w : Fin (T + 1) → ℝ}
    (hw1 : ∑ j, w j = 1) (hwk : ∑ j, (j.val : ℝ) * w j = (k.val : ℝ)) {j₀ : Fin (T + 1)}
    (hj₀ : ∀ j, j ≠ j₀ → w j = 0) : ∀ j, w j = if j = k then 1 else 0 := by
  have hw0 : w j₀ = 1 := by
    linarith [Finset.sum_eq_single j₀ (fun j _ h ↦ hj₀ j h) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  have hs : ∑ j, (j.val : ℝ) * w j = (j₀.val : ℝ) := by rw [Finset.sum_eq_single j₀
    (fun j _ h ↦ by rw [hj₀ j h, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j₀) h), hw0, mul_one]
  have hjk : j₀ = k := Fin.ext (Nat.cast_injective (hs.symm.trans hwk))
  intro j; subst hjk; by_cases hj : j = j₀ <;> simp [hj, hj₀, hw0]
private lemma sum_smul_neg_mul {T : ℕ} (α : ℝ) (k : Fin (T + 1)) {w : Fin (T + 1) → ℝ}
    (hwk : ∑ j : Fin (T + 1), (j.val : ℝ) * w j = (k.val : ℝ)) :
    ∑ j : Fin (T + 1), w j • (-(j.val : ℝ) * α) = -α * (k.val : ℝ) := by
  rw [← hwk, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]; ring
/-- Uniqueness of the binary one-hot weight vector `w` representing `k : Fin (T + 1)`. -/
lemma exp_neg_mul_unique_binary {T : ℕ} (k : Fin (T + 1)) (w : Fin (T + 1) → ℝ) :
    ((∀ j, w j = 0 ∨ w j = 1) ∧ (∑ j, w j = 1) ∧ (∑ j, (j.val : ℝ) * w j = (k.val : ℝ))) ↔
      ∀ j, w j = if j = k then 1 else 0 := by
  refine ⟨fun ⟨hbin, hs1, hsk⟩ ↦ ?_, fun hw ↦ ⟨fun j ↦ by rw [hw j]; split_ifs <;> simp,
    by simp_rw [hw]; simp, by simp_rw [hw]; simp⟩⟩
  have hnn : ∀ j, 0 ≤ w j := fun j ↦ by rcases hbin j with h0 | h1 <;> linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ = 1 := by by_contra! hne; exact absurd ((Finset.sum_eq_zero
    fun j _ ↦ (hbin j).resolve_right (hne j)).symm.trans hs1) zero_ne_one
  refine eq_ite_of_single_support k hs1 hsk (j₀ := j₀) fun j hne ↦ le_antisymm ?_ (hnn j)
  have := (Finset.sum_pair hne).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg hnn); linarith
/-- Exact exponential identity for binary weights `w` representing `k : Fin (T + 1)`. -/
lemma exp_neg_mul_linearize {T : ℕ} (α : ℝ) (k : Fin (T + 1)) {w : Fin (T + 1) → ℝ}
    (hbin : ∀ j, w j = 0 ∨ w j = 1) (hw1 : ∑ j, w j = 1)
    (hwk : ∑ j, (j.val : ℝ) * w j = (k.val : ℝ)) :
    ∑ j : Fin (T + 1), w j * Real.exp (-(j.val : ℝ) * α) = Real.exp (-α * (k.val : ℝ)) := by
  simp_rw [(exp_neg_mul_unique_binary k w).mp ⟨hbin, hw1, hwk⟩]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [neg_mul, mul_comm (k.val : ℝ) α, ← neg_mul]
/-- Jensen's lower bound for `[0, 1]`-relaxed weights. -/
theorem exp_neg_mul_le_sum_relaxation {T : ℕ} (α : ℝ) (k : Fin (T + 1)) {w : Fin (T + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hwk : ∑ j, (j.val : ℝ) * w j = (k.val : ℝ)) :
    Real.exp (-α * (k.val : ℝ)) ≤ ∑ j, w j * Real.exp (-(j.val : ℝ) * α) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
    (p := fun j : Fin (T + 1) ↦ -(j.val : ℝ) * α) (fun j _ ↦ hw0 j) hw1 (fun _ _ ↦ Set.mem_univ _)
  rw [sum_smul_neg_mul α k hwk] at h; simpa only [smul_eq_mul] using h
/-- Strict convexity uniqueness: if `α ≠ 0`, equality holds iff `w` is one-hot at `k`. -/
theorem sum_relaxation_eq_iff_binary_of_ne_zero {T : ℕ} {α : ℝ} (hα : α ≠ 0) (k : Fin (T + 1))
    {w : Fin (T + 1) → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hwk : ∑ j, (j.val : ℝ) * w j = (k.val : ℝ)) :
    (∑ j, w j * Real.exp (-(j.val : ℝ) * α) = Real.exp (-α * (k.val : ℝ))) ↔
      ∀ j, w j = if j = k then 1 else 0 := by
  have heq := strictConvexOn_exp.map_sum_eq_iff_of_nonneg (t := Finset.univ) (w := w)
    (p := fun j : Fin (T + 1) ↦ -(j.val : ℝ) * α) (fun j _ ↦ hw0 j) hw1 (fun _ _ ↦ Set.mem_univ _)
  rw [sum_smul_neg_mul α k hwk] at heq; simp only [smul_eq_mul] at heq; rw [eq_comm, heq]
  refine ⟨fun hall ↦ ?_, fun hw j _ hj l _ hl ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := by
      by_contra! hz; exact absurd ((Finset.sum_eq_zero fun j _ ↦ hz j).symm.trans hw1) zero_ne_one
    refine eq_ite_of_single_support k hw1 hwk (j₀ := j₀) fun j hne ↦ by
      by_contra hj; have hmul := hall (Finset.mem_univ j) hj (Finset.mem_univ j₀) hj₀
      exact hne (Fin.ext (Nat.cast_injective (mul_left_cancel₀ (neg_ne_zero.mpr hα) (by linarith))))
  · rw [show j = k by by_contra h; exact hj (by simp [hw j, h]),
      show l = k by by_contra h; exact hl (by simp [hw l, h])]
private lemma sp_hit_count_lt_add_one {C T I : ℕ} {N : Fin C → Finset (Fin C)}
    {y : Fin C → Fin T → ℝ} (hy : IsSpPath N y)
    {ζ : Fin C → Fin T → Fin I → ℝ} (hζ : ∀ c t i, ζ c t i = 0 ∨ ζ c t i = 1) (i : Fin I) :
    ∃ k : Fin (T + 1), (∑ c : Fin C, ∑ t : Fin T, ζ c t i * y c t) = (k.val : ℝ) := by
  classical
  let b : Fin C → Fin T → ℕ := fun c t ↦ if ζ c t i * y c t = 1 then 1 else 0
  have hmul : ∀ c t, ζ c t i * y c t = (b c t : ℝ) ∧ (b c t : ℝ) ≤ y c t := fun c t ↦ by
    rcases hζ c t i with h | h <;> rcases hy.2.2 c t with hyc | hyc <;> simp [b, h, hyc]
  have ht : ∀ t : Fin T, ∑ c : Fin C, b c t ≤ 1 := fun t ↦ by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum, Nat.cast_one]
    exact (Finset.sum_le_sum fun c _ ↦ (hmul c t).2).trans_eq (hy.1 t)
  exact ⟨⟨∑ t, ∑ c, b c t, Nat.lt_succ_of_le ((Finset.sum_le_sum fun t _ ↦ ht t).trans_eq
    (by simp))⟩, by rw [Finset.sum_comm]; simp [fun c t ↦ (hmul c t).1]⟩
/-- Linearized expected nondetection probability `∑_i q_i ∑_j w_{i, j} exp(-j α)`. -/
def spLinearNonDetectProb {I T : ℕ} (q : Fin I → ℝ) (α : ℝ) (w : Fin I → Fin (T + 1) → ℝ) : ℝ :=
  ∑ i : Fin I, q i * ∑ j : Fin (T + 1), w i j * Real.exp (-(j.val : ℝ) * α)
section Sp2LinProps
variable {r I C T : ℕ}
/-- `[0, 1]`-relaxed linearized feasibility predicate for `(SP2)(ξ)`. -/
def IsSp2RelaxedFeasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ)
    (α : EuclideanSpace ℝ (Fin r) → ℝ) (ζ₁ ζ₂ : Fin C → Fin T → Fin I → ℝ)
    (N : Fin C → Finset (Fin C)) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin r))
    (y : Fin C → Fin T → ℝ) (w₁ w₂ : Fin I → Fin (T + 1) → ℝ) : Prop :=
  spLinearNonDetectProb (q ξ) (α ξ) w₂ ≤ τ ∧ IsSpPath N y ∧
  (∀ i, ∑ j, (j.val : ℝ) * w₁ i j = ∑ c, ∑ t, ζ₁ c t i * y c t) ∧
  (∀ i, ∑ j, (j.val : ℝ) * w₂ i j = ∑ c, ∑ t, ζ₂ c t i * y c t) ∧
  (∀ i, ∑ j, w₁ i j = 1) ∧ (∀ i, ∑ j, w₂ i j = 1) ∧
  (∀ i j, w₁ i j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i j, w₂ i j ∈ Set.Icc (0 : ℝ) 1)
/-- Binary linearized feasibility predicate for `(SP2)(ξ)` (`w₁, w₂ ∈ {0, 1}`). -/
def IsSp2LinearizedFeasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ)
    (α : EuclideanSpace ℝ (Fin r) → ℝ) (ζ₁ ζ₂ : Fin C → Fin T → Fin I → ℝ)
    (N : Fin C → Finset (Fin C)) (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin r))
    (y : Fin C → Fin T → ℝ) (w₁ w₂ : Fin I → Fin (T + 1) → ℝ) : Prop :=
  IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ ∧
  (∀ i j, w₁ i j = 0 ∨ w₁ i j = 1) ∧ (∀ i j, w₂ i j = 0 ∨ w₂ i j = 1)
variable {q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ} {α : EuclideanSpace ℝ (Fin r) → ℝ}
  {ζ₁ ζ₂ : Fin C → Fin T → Fin I → ℝ} {N : Fin C → Finset (Fin C)} {τ : ℝ}
  {ξ : EuclideanSpace ℝ (Fin r)}
private lemma sp_nondetect_term_le {ζ : Fin C → Fin T → Fin I → ℝ} {y : Fin C → Fin T → ℝ}
    {w : Fin I → Fin (T + 1) → ℝ} (hq : ∀ i, 0 ≤ q ξ i)
    (hζ : ∀ c t i, ζ c t i = 0 ∨ ζ c t i = 1) (hy : IsSpPath N y)
    (hwk : ∀ i, ∑ j, (j.val : ℝ) * w i j = ∑ c, ∑ t, ζ c t i * y c t)
    (hw1 : ∀ i, ∑ j, w i j = 1) (hwI : ∀ i j, w i j ∈ Set.Icc (0 : ℝ) 1) (i : Fin I) :
    q ξ i * Real.exp (-α ξ * ∑ c, ∑ t, ζ c t i * y c t) ≤
      q ξ i * ∑ j, w i j * Real.exp (-(j.val : ℝ) * α ξ) :=
  let ⟨k, hk⟩ := sp_hit_count_lt_add_one hy hζ i
  hk ▸ mul_le_mul_of_nonneg_left (exp_neg_mul_le_sum_relaxation (α ξ) k
    (fun j ↦ (hwI i j).1) (hw1 i) ((hwk i).trans hk)) (hq i)
/-- **Exact Linearization Equivalence for `(SP2)(ξ)`**. -/
theorem sp2_linearized_iff (hζ₁ : ∀ c t i, ζ₁ c t i = 0 ∨ ζ₁ c t i = 1)
    (hζ₂ : ∀ c t i, ζ₂ c t i = 0 ∨ ζ₂ c t i = 1) :
    (∀ y, IsSp2Feasible q α ζ₂ N τ ξ y ↔ ∃ w₁ w₂, IsSp2LinearizedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂) ∧
    (∀ y w₁ w₂, IsSp2LinearizedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ →
      spLinearNonDetectProb (q ξ) (α ξ) w₁ = sp2Obj q α ζ₁ ξ y) := by
  have hlin : ∀ {ζ : Fin C → Fin T → Fin I → ℝ} {w : Fin I → Fin (T + 1) → ℝ},
      (∀ c t i, ζ c t i = 0 ∨ ζ c t i = 1) → ∀ {y : Fin C → Fin T → ℝ}, IsSpPath N y →
      (∀ i, ∑ j, (j.val : ℝ) * w i j = ∑ c, ∑ t, ζ c t i * y c t) → (∀ i, ∑ j, w i j = 1) →
      (∀ i j, w i j = 0 ∨ w i j = 1) →
      spLinearNonDetectProb (q ξ) (α ξ) w = spNonDetectProb (q ξ) (α ξ) ζ y :=
    fun {ζ w} hζ {y} hy hwk hw1 hbin ↦ Finset.sum_congr rfl fun i _ ↦
      let ⟨k, hk⟩ := sp_hit_count_lt_add_one hy hζ i
      by rw [hk, exp_neg_mul_linearize (α ξ) k (hbin i) (hw1 i) ((hwk i).trans hk)]
  refine ⟨fun y ↦ ⟨fun ⟨hτ, hy⟩ ↦ ?_, fun ⟨w₁, w₂, hl⟩ ↦
      ⟨hlin hζ₂ hl.1.2.1 hl.1.2.2.2.1 hl.1.2.2.2.2.2.1 hl.2.2 ▸ hl.1.1, hl.1.2.1⟩⟩,
    fun y w₁ w₂ hl ↦ hlin hζ₁ hl.1.2.1 hl.1.2.2.1 hl.1.2.2.2.2.1 hl.2.1⟩
  choose k₁ hk₁ using fun i ↦ sp_hit_count_lt_add_one hy hζ₁ i
  choose k₂ hk₂ using fun i ↦ sp_hit_count_lt_add_one hy hζ₂ i
  let w : (Fin I → Fin (T + 1)) → Fin I → Fin (T + 1) → ℝ := fun k i j ↦ if j = k i then 1 else 0
  have hw := fun k i ↦ (exp_neg_mul_unique_binary (k i) (w k i)).mpr (fun _ ↦ rfl)
  have hwI k i j : w k i j ∈ Set.Icc (0 : ℝ) 1 := by rcases (hw k i).1 j with h | h <;> simp [h]
  refine ⟨w k₁, w k₂, ⟨⟨?_, hy, fun i ↦ (hw k₁ i).2.2.trans (hk₁ i).symm,
    fun i ↦ (hw k₂ i).2.2.trans (hk₂ i).symm, fun i ↦ (hw k₁ i).2.1, fun i ↦ (hw k₂ i).2.1,
    hwI k₁, hwI k₂⟩, fun i j ↦ (hw k₁ i).1 j, fun i j ↦ (hw k₂ i).1 j⟩⟩
  rwa [hlin hζ₂ hy (fun i ↦ (hw k₂ i).2.2.trans (hk₂ i).symm)
    (fun i ↦ (hw k₂ i).2.1) (fun i ↦ (hw k₂ i).1)]
/-- **`[0, 1]` Relaxation Equivalence for `(SP2)(ξ)`**. -/
theorem sp2_relaxation_eq (hζ₁ : ∀ c t i, ζ₁ c t i = 0 ∨ ζ₁ c t i = 1)
    (hζ₂ : ∀ c t i, ζ₂ c t i = 0 ∨ ζ₂ c t i = 1) (hq : ∀ i, 0 ≤ q ξ i) :
    (∀ y, IsSp2Feasible q α ζ₂ N τ ξ y ↔ ∃ w₁ w₂, IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂) ∧
    (∀ y w₁ w₂, IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ →
      sp2Obj q α ζ₁ ξ y ≤ spLinearNonDetectProb (q ξ) (α ξ) w₁) ∧
    (sInf (sp2Obj q α ζ₁ ξ '' {y | IsSp2Feasible q α ζ₂ N τ ξ y}) =
      sInf ((fun p : (Fin C → Fin T → ℝ) × (Fin I → Fin (T + 1) → ℝ) ×
          (Fin I → Fin (T + 1) → ℝ) ↦ spLinearNonDetectProb (q ξ) (α ξ) p.2.1) ''
        {p | IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ p.1 p.2.1 p.2.2})) ∧
    (∀ y w₁ w₂, IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ →
      (∀ y', IsSp2Feasible q α ζ₂ N τ ξ y' → spLinearNonDetectProb (q ξ) (α ξ) w₁ ≤
        sp2Obj q α ζ₁ ξ y') → (∀ i, 0 < q ξ i) → α ξ ≠ 0 → ∀ i j, w₁ i j = 0 ∨ w₁ i j = 1) := by
  have hlin_iff := sp2_linearized_iff (q := q) (α := α) (N := N) (τ := τ) (ξ := ξ) hζ₁ hζ₂
  have hobj_le : ∀ y w₁ w₂, IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ →
      sp2Obj q α ζ₁ ξ y ≤ spLinearNonDetectProb (q ξ) (α ξ) w₁ ∧
      spNonDetectProb (q ξ) (α ξ) ζ₂ y ≤ spLinearNonDetectProb (q ξ) (α ξ) w₂ := by
    rintro y w₁ w₂ ⟨_, hy, hw1k, hw2k, hw11, hw21, hw1I, hw2I⟩
    dsimp only [sp2Obj, spNonDetectProb, spLinearNonDetectProb]
    exact ⟨Finset.sum_le_sum fun i _ ↦ sp_nondetect_term_le (α := α) hq hζ₁ hy hw1k hw11 hw1I i,
      Finset.sum_le_sum fun i _ ↦ sp_nondetect_term_le (α := α) hq hζ₂ hy hw2k hw21 hw2I i⟩
  have hfeas_iff : ∀ y, IsSp2Feasible q α ζ₂ N τ ξ y ↔
      ∃ w₁ w₂, IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ y w₁ w₂ := fun y ↦
    ⟨fun h ↦ let ⟨w₁, w₂, hl⟩ := (hlin_iff.1 y).mp h; ⟨w₁, w₂, hl.1⟩,
     fun ⟨w₁, w₂, hr⟩ ↦ ⟨(hobj_le y w₁ w₂ hr).2.trans hr.1, hr.2.1⟩⟩
  refine ⟨hfeas_iff, fun y w₁ w₂ hr ↦ (hobj_le y w₁ w₂ hr).1, ?_, ?_⟩
  · let S := sp2Obj q α ζ₁ ξ '' {y | IsSp2Feasible q α ζ₂ N τ ξ y}
    let Srel := (fun p : (Fin C → Fin T → ℝ) × (Fin I → Fin (T + 1) → ℝ) ×
        (Fin I → Fin (T + 1) → ℝ) ↦ spLinearNonDetectProb (q ξ) (α ξ) p.2.1) ''
      {p | IsSp2RelaxedFeasible q α ζ₁ ζ₂ N τ ξ p.1 p.2.1 p.2.2}
    change sInf S = sInf Srel; by_cases hne : S.Nonempty
    · let ⟨_, y₀, hy₀, _⟩ := hne; let ⟨w₁₀, w₂₀, hr₀⟩ := (hfeas_iff y₀).mp hy₀
      have hSb : BddBelow S := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ spNonDetectProb_nonneg hq _ _ _⟩
      have hRb : BddBelow Srel := ⟨0, fun _ ⟨⟨y, w₁, w₂⟩, hr, h⟩ ↦
        h ▸ (spNonDetectProb_nonneg hq _ _ _).trans (hobj_le y w₁ w₂ hr).1⟩
      refine le_antisymm (le_csInf ⟨_, ⟨y₀, w₁₀, w₂₀⟩, hr₀, rfl⟩ fun _ ⟨⟨y, w₁, w₂⟩, hr, he⟩ ↦
        he ▸ (csInf_le hSb ⟨y, (hfeas_iff y).mpr ⟨w₁, w₂, hr⟩, rfl⟩).trans (hobj_le y w₁ w₂ hr).1)
        (le_csInf hne fun _ ⟨y, hy, he⟩ ↦ let ⟨w₁, w₂, hl⟩ := (hlin_iff.1 y).mp hy
        he ▸ hlin_iff.2 y w₁ w₂ hl ▸ csInf_le hRb ⟨⟨y, w₁, w₂⟩, hl.1, rfl⟩)
    · rw [show S = ∅ from Set.not_nonempty_iff_eq_empty.mp hne,
        show Srel = ∅ from Set.not_nonempty_iff_eq_empty.mp fun ⟨_, ⟨⟨y, w₁, w₂⟩, hr, rfl⟩⟩ ↦
          hne ⟨_, y, (hfeas_iff y).mpr ⟨w₁, w₂, hr⟩, rfl⟩]
  · intro y w₁ w₂ hr hmin hq_pos hα_ne i j
    obtain ⟨_, hy_path, hw1k, _, hw11, _, hw1I, _⟩ := id hr
    obtain ⟨k₁, hk₁⟩ := sp_hit_count_lt_add_one hy_path hζ₁ i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr
      (sp_nondetect_term_le (α := α) hq hζ₁ hy_path hw1k hw11 hw1I m)).mp
      (by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (le_antisymm
        (hobj_le y w₁ w₂ hr).1 (hmin y ((hfeas_iff y).mpr ⟨w₁, w₂, hr⟩))).symm) i (by simp)
    rw [(sum_relaxation_eq_iff_binary_of_ne_zero hα_ne k₁ (fun j' ↦ (hw1I i j').1) (hw11 i)
      ((hw1k i).trans hk₁)).mp (hk₁ ▸ mul_left_cancel₀ (hq_pos i).ne' (by linarith)) j]
    split_ifs <;> simp
end Sp2LinProps
end ExponentialLinearization

/-! ### Subsection 7.2 & Section 5.3: `(EW-SP2)^ν`, `(WW-SP2)^ν`, `(β-SP1)^ν`, and `√I` Bound -/
section TrainingInstancesAndLipschitz
/-- Convert `(c, t) ↦ B c t` into `Matrix (Fin (C * T)) (Fin r) ℝ`. -/
def spAffineMatrix {r C T : ℕ} (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin (C * T)) (Fin r) ℝ :=
  Matrix.of fun k j ↦ B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j
/-- `ℓ₁`-norm regularization sum `∑ c t j, |B c t j|`. -/
def spAffineL1Norm {r C T : ℕ} (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ c : Fin C, ∑ t : Fin T, ∑ j : Fin r, |B c t j|
lemma spAffineL1Norm_eq_sum_matrix {r C T : ℕ} (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) :
    spAffineL1Norm B = ∑ k : Fin (C * T), ∑ j : Fin r, |spAffineMatrix B k j| := by
  rw [spAffineL1Norm, ← Fintype.sum_prod_type']; exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin C × Fin T ↦ ∑ j : Fin r, |B p.1 p.2 j|)).symm
lemma affineRule_spAffine_apply {r C T : ℕ} (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r))
    (b : Fin C → Fin T → ℝ) (ξ : EuclideanSpace ℝ (Fin r)) (c : Fin C) (t : Fin T) :
    affineRule (spAffineMatrix B) (spMatToVec b) ξ (finProdFinEquiv (c, t)) =
      inner ℝ (B c t) ξ + b c t := by
  rw [affineRule_apply_eq_inner, spMatToVec_apply, finProdFinEquiv.symm_apply_apply]
  congr 2; ext j; simp only [spAffineMatrix, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
/-- Injectivity of `affineContRule Ξ` when `Metric.ball 0 ρ ⊆ Ξ` (`0 < ρ`). -/
lemma affineContRule_injective_of_ball {r m : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ ⊆ Ξ)
    {A₁ A₂ : Matrix (Fin m) (Fin r) ℝ} {a₁ a₂ : EuclideanSpace ℝ (Fin m)}
    (heq : affineContRule Ξ A₁ a₁ = affineContRule Ξ A₂ a₂) : A₁ = A₂ ∧ a₁ = a₂ := by
  have ha : a₁ = a₂ := by
    ext i; simpa [affineContRule_apply, affineRule_apply] using congr_arg (· i)
      (DFunLike.congr_fun heq ⟨0, hball (Metric.mem_ball_self hρ)⟩)
  refine ⟨Matrix.ext fun i j ↦ ?_, ha⟩
  let ej : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j (ρ / 2 : ℝ)
  have hi := congr_arg (· i) (DFunLike.congr_fun heq ⟨ej, hball (by rw [Metric.mem_ball,
    dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (half_pos hρ).le]; linarith)⟩)
  simp only [affineContRule_apply, affineRule_apply, ha, ej, PiLp.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
  exact mul_right_cancel₀ (by linarith : ρ / 2 ≠ 0) (by linarith)
/-- On any `Ξ` containing `Metric.ball 0 ρ` (`0 < ρ`), there exists `h` matching `θ * ‖B‖₁`. -/
lemma exists_spRegularizer_of_ball {r C T : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ ⊆ Ξ) (θ : ℝ) :
    ∃ h : C(↥Ξ, EuclideanSpace ℝ (Fin 0)) × C(↥Ξ, EuclideanSpace ℝ (Fin (C * T))) → ℝ,
      ∀ (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (b : Fin C → Fin T → ℝ)
        (F : C(↥Ξ, EuclideanSpace ℝ (Fin 0))),
        h (F, affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) = θ * spAffineL1Norm B := by
  classical
  refine ⟨fun p ↦ if hG : ∃ A : Matrix (Fin (C * T)) (Fin r) ℝ,
      ∃ a : EuclideanSpace ℝ (Fin (C * T)), affineContRule Ξ A a = p.2
      then θ * ∑ k : Fin (C * T), ∑ j : Fin r, |hG.choose k j| else 0, fun B b F ↦ ?_⟩
  dsimp only; split_ifs with hex
  · rw [(affineContRule_injective_of_ball hρ hball hex.choose_spec.choose_spec).1,
      spAffineL1Norm_eq_sum_matrix]
  · exact absurd ⟨spAffineMatrix B, spMatToVec b, rfl⟩ hex
section SpTrainingBridges
variable {Ω : Type*} {r I C T : ℕ}
/-- Feasibility predicate for `(EW-SP2)^ν` and `(WW-SP2)^ν`. -/
def IsEwSp2Feasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ) (α : EuclideanSpace ℝ (Fin r) → ℝ)
    (ζ₂ : Fin C → Fin T → Fin I → ℝ) (N : Fin C → Finset (Fin C)) (τ : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ : ℝ) (y : Ω → Fin C → Fin T → ℝ)
    (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (b : Fin C → Fin T → ℝ) : Prop :=
  (∀ ω, spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₂ (y ω) ≤ τ) ∧ (∀ ω, IsSpPath N (y ω)) ∧
  (∀ ω c t, -δ + (δ + ε) * y ω c t ≤ inner ℝ (B c t) (ξ ω) + b c t ∧
    inner ℝ (B c t) (ξ ω) + b c t ≤ -ε + (δ + ε) * y ω c t)
/-- Objective value of `(EW-SP2)^ν`. -/
def ewSp2Obj [Fintype Ω] (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ)
    (α : EuclideanSpace ℝ (Fin r) → ℝ) (ζ₁ : Fin C → Fin T → Fin I → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (θ : ℝ) (y : Ω → Fin C → Fin T → ℝ)
    (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω) + θ * spAffineL1Norm B
/-- Feasibility predicate for `(WW-SP2)^ν` (`IsEwSp2Feasible` plus epigraph `≤ γ`). -/
def IsWwSp2Feasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ) (α : EuclideanSpace ℝ (Fin r) → ℝ)
    (ζ₁ ζ₂ : Fin C → Fin T → Fin I → ℝ) (N : Fin C → Finset (Fin C)) (τ : ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ : ℝ) (y : Ω → Fin C → Fin T → ℝ)
    (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (b : Fin C → Fin T → ℝ) (γ : ℝ) : Prop :=
  IsEwSp2Feasible q α ζ₂ N τ ξ ε δ y B b ∧ ∀ ω, spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω) ≤ γ
/-- Objective value `γ + θ * spAffineL1Norm B` of `(WW-SP2)^ν`. -/
def wwSp2Obj (θ : ℝ) (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (γ : ℝ) : ℝ :=
  γ + θ * spAffineL1Norm B
/-- Feasibility predicate for `(β-SP1)^ν`. -/
def IsBetaSp1Feasible (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ) (α : EuclideanSpace ℝ (Fin r) → ℝ)
    (ζ₁ : Fin C → Fin T → Fin I → ℝ) (N : Fin C → Finset (Fin C))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ : ℝ) (y : Ω → Fin C → Fin T → ℝ)
    (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (b : Fin C → Fin T → ℝ) (γ : ℝ)
    (u : Ω → ℝ) : Prop :=
  (∀ ω, IsSpPath N (y ω)) ∧ (∀ ω c t, -δ + (δ + ε) * y ω c t ≤ inner ℝ (B c t) (ξ ω) + b c t ∧
    inner ℝ (B c t) (ξ ω) + b c t ≤ -ε + (δ + ε) * y ω c t) ∧
  (∀ ω, 0 ≤ u ω) ∧ (∀ ω, spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω) - γ ≤ u ω)
/-- Objective value `γ + (1 - β)⁻¹ * |Ω|⁻¹ * ∑ u(ω) + θ * spAffineL1Norm B` of `(β-SP1)^ν`. -/
def betaSp1Obj [Fintype Ω] (β θ : ℝ) (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r))
    (γ : ℝ) (u : Ω → ℝ) : ℝ :=
  γ + (1 - β)⁻¹ * (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, u ω + θ * spAffineL1Norm B
variable {Ξ : Set (EuclideanSpace ℝ (Fin r))} {q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ}
  {α : EuclideanSpace ℝ (Fin r) → ℝ} {ζ₁ ζ₂ : Fin C → Fin T → Fin I → ℝ}
  {N : Fin C → Finset (Fin C)} {τ : ℝ}
private lemma spAffine_margin_iff {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)) (b : Fin C → Fin T → ℝ) (ξ : ↥Ξ)
    (y : Fin C → Fin T → ℝ) :
    (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) ξ) = spMatToVec y ∧
      affineContRule Ξ (spAffineMatrix B) (spMatToVec b) ξ ∈ marginSet (C * T) ε (δ : EReal)) ↔
      (∀ c t, -δ + (δ + ε) * y c t ≤ inner ℝ (B c t) ξ + b c t ∧
        inner ℝ (B c t) ξ + b c t ≤ -ε + (δ + ε) * y c t ∧ (y c t = 0 ∨ y c t = 1)) := by
  rw [heaviside_mem_marginSet_iff hε δ]; refine ⟨fun h c t ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [affineContRule_apply, affineRule_spAffine_apply, spMatToVec_apply,
      finProdFinEquiv.symm_apply_apply] using h (finProdFinEquiv (c, t))
  · obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective k
    simpa only [affineContRule_apply, affineRule_spAffine_apply, spMatToVec_apply,
      finProdFinEquiv.symm_apply_apply] using h c t
private lemma spAffine_margin_of_feasible {ξ : Ω → ↥Ξ} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {y : Ω → Fin C → Fin T → ℝ} {B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)}
    {b : Fin C → Fin T → ℝ} (hy : ∀ ω, IsSpPath N (y ω))
    (hm : ∀ ω c t, -δ + (δ + ε) * y ω c t ≤ inner ℝ (B c t) (ξ ω) + b c t ∧
      inner ℝ (B c t) (ξ ω) + b c t ≤ -ε + (δ + ε) * y ω c t) (ω : Ω) :
    heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω)) = spMatToVec (y ω) ∧
      affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω) ∈ marginSet (C * T) ε (δ : EReal) :=
  (spAffine_margin_iff hε δ B b (ξ ω) (y ω)).mpr fun c t ↦
    ⟨(hm ω c t).1, (hm ω c t).2, (hy ω).2.2 c t⟩
private lemma isEwSp2Feasible_iff_tpCont_aux [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ}
    {ε : ℝ} (hε : 0 < ε) (δ : ℝ) {y : Ω → Fin C → Fin T → ℝ}
    {B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)} {b : Fin C → Fin T → ℝ} :
    IsEwSp2Feasible q α ζ₂ N τ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b ↔
      (IsTpContFeasible (spPathSet T N)
        (fun (_ : Fin 1) p ↦ spNonDetectProb (q p.1) (α p.1) ζ₂ (spVecToMat p.2.2) - τ)
        (fun _ ↦ worstCaseRisk) Set.univ Set.univ ξ ε (δ : EReal) 0
        (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ∧ ∀ ω, spVecToMat
          (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω))) = y ω) := by
  refine ⟨fun ⟨hτ, hy, hm⟩ ↦ ?_, fun ⟨htp, hyeq⟩ ↦ ?_⟩
  · have haff := spAffine_margin_of_feasible (Ξ := Ξ) hε δ hy hm
    exact ⟨isTpContFeasible_iff.mpr ⟨Set.mem_univ _, Set.mem_univ _, fun _ ↦
      worstCaseRisk_le_iff.mpr fun ω ↦ by
        rw [(haff ω).1, spVecToMat_spMatToVec, sub_nonpos]; exact hτ ω,
      fun ω ↦ by rw [spPathSet, Set.mem_ofPred_eq, (haff ω).1, spVecToMat_spMatToVec]; exact hy ω,
      fun ω ↦ (haff ω).2⟩, fun ω ↦ by rw [(haff ω).1, spVecToMat_spMatToVec]⟩
  · rcases isTpContFeasible_iff.mp htp with ⟨_, _, hR, hC, hm⟩
    refine ⟨fun ω ↦ by have h1 := worstCaseRisk_le_iff.mp (hR 0) ω; rwa [hyeq ω, sub_nonpos] at h1,
      fun ω ↦ by have h1 := hC ω; rwa [spPathSet, Set.mem_ofPred_eq, hyeq ω] at h1,
      fun ω c t ↦ (fun hk ↦ ⟨hk.1, hk.2.1⟩) ((spAffine_margin_iff hε δ B b (ξ ω) (y ω)).mp
        ⟨by rw [← hyeq ω, spMatToVec_spVecToMat], hm ω⟩ c t)⟩
/-- **Bridge `(EW-SP2)^ν ↔ (TP)^ν`** under uniform expectation `R₀` and worst-case `R`. -/
theorem ewSp2_iff_tpCont [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ} {ε : ℝ} (hε : 0 < ε) (δ θ : ℝ)
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin 0)) × C(↥Ξ, EuclideanSpace ℝ (Fin (C * T))) → ℝ}
    (hh : ∀ B b (F : C(↥Ξ, EuclideanSpace ℝ (Fin 0))),
      h (F, affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) = θ * spAffineL1Norm B)
    (y : Ω → Fin C → Fin T → ℝ) (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r))
    (b : Fin C → Fin T → ℝ) :
    IsEwSp2Feasible q α ζ₂ N τ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b ↔
      (IsTpContFeasible (spPathSet T N)
        (fun (_ : Fin 1) p ↦ spNonDetectProb (q p.1) (α p.1) ζ₂ (spVecToMat p.2.2) - τ)
        (fun _ ↦ worstCaseRisk) Set.univ Set.univ ξ ε (δ : EReal) 0
        (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ∧
      (∀ ω, spVecToMat (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω))) =
        y ω) ∧ ewSp2Obj q α ζ₁ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) θ y B =
        tpContObj (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2))
          (expectationRisk fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) h ξ 0
          (affineContRule Ξ (spAffineMatrix B) (spMatToVec b))) := by
  have haux := isEwSp2Feasible_iff_tpCont_aux (q := q) (α := α) (ζ₂ := ζ₂) (N := N) (τ := τ)
    (ξ := ξ) hε δ (y := y) (B := B) (b := b)
  refine ⟨fun hL ↦ let ⟨hfeas, hyeq⟩ := haux.mp hL; ⟨hfeas, hyeq, ?_⟩,
    fun ⟨h1, h2, _⟩ ↦ haux.mpr ⟨h1, h2⟩⟩
  rw [ewSp2Obj, tpContObj_apply, expectationRisk_apply, ← Finset.mul_sum, hh B b 0]
  congr 2; exact Finset.sum_congr rfl fun ω _ ↦ by rw [(haux.mp hL).2 ω]
/-- **Bridge `(WW-SP2)^ν ↔ (TP)^ν`** under worst-case `R₀`. -/
theorem wwSp2_iff_tpCont [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (y : Ω → Fin C → Fin T → ℝ) (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r))
    (b : Fin C → Fin T → ℝ) :
    (∃ γ, IsWwSp2Feasible q α ζ₁ ζ₂ N τ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b γ) ↔
      (IsTpContFeasible (spPathSet T N)
        (fun (_ : Fin 1) p ↦ spNonDetectProb (q p.1) (α p.1) ζ₂ (spVecToMat p.2.2) - τ)
        (fun _ ↦ worstCaseRisk) Set.univ Set.univ ξ ε (δ : EReal) 0
        (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ∧ ∀ ω, spVecToMat
          (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω))) = y ω) :=
  let haux := isEwSp2Feasible_iff_tpCont_aux (q := q) (α := α) (ζ₂ := ζ₂) (N := N) (τ := τ)
    (ξ := ξ) hε δ (y := y) (B := B) (b := b)
  ⟨fun ⟨_, hww⟩ ↦ haux.mp hww.1, fun htp ↦ ⟨worstCaseRisk fun ω ↦
    spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω), haux.mpr htp, worstCaseRisk_le_iff.mp le_rfl⟩⟩
/-- Lower bound connecting `wwSp2Obj` to `tpContObj` with `R₀ = worstCaseRisk`. -/
lemma tpContObj_le_wwSp2Obj [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ} {ε : ℝ} (hε : 0 < ε)
    {δ θ : ℝ} {h : C(↥Ξ, EuclideanSpace ℝ (Fin 0)) × C(↥Ξ, EuclideanSpace ℝ (Fin (C * T))) → ℝ}
    (hh : ∀ B b (F : C(↥Ξ, EuclideanSpace ℝ (Fin 0))),
      h (F, affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) = θ * spAffineL1Norm B)
    {y : Ω → Fin C → Fin T → ℝ} {B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)}
    {b : Fin C → Fin T → ℝ} {γ : ℝ}
    (hww : IsWwSp2Feasible q α ζ₁ ζ₂ N τ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b γ) :
    tpContObj (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2))
      worstCaseRisk h ξ 0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ≤
      wwSp2Obj θ B γ := by
  rw [tpContObj_apply, wwSp2Obj, hh B b 0]; gcongr; rw [worstCaseRisk_le_iff]; intro ω
  rw [(spAffine_margin_of_feasible (Ξ := Ξ) hε δ hww.1.2.1 hww.1.2.2 ω).1, spVecToMat_spMatToVec]
  exact hww.2 ω
/-- Backward attainment for `(WW-SP2)^ν`: any `(TP)^ν`-feasible affine rule `(B, b)` matching
`y` admits `γ` feasible for `(WW-SP2)^ν` with equal objective `wwSp2Obj = tpContObj`. -/
theorem exists_wwSp2Feasible_and_obj_eq [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ} {ε : ℝ}
    (hε : 0 < ε) {δ θ : ℝ}
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin 0)) × C(↥Ξ, EuclideanSpace ℝ (Fin (C * T))) → ℝ}
    (hh : ∀ B b (F : C(↥Ξ, EuclideanSpace ℝ (Fin 0))),
      h (F, affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) = θ * spAffineL1Norm B)
    {y : Ω → Fin C → Fin T → ℝ} {B : Fin C → Fin T → EuclideanSpace ℝ (Fin r)}
    {b : Fin C → Fin T → ℝ}
    (htp : IsTpContFeasible (spPathSet T N)
      (fun (_ : Fin 1) p ↦ spNonDetectProb (q p.1) (α p.1) ζ₂ (spVecToMat p.2.2) - τ)
      (fun _ ↦ worstCaseRisk) Set.univ Set.univ ξ ε (δ : EReal) 0
      (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)))
    (hyeq : ∀ ω, spVecToMat
      (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω))) = y ω) :
    ∃ γ, IsWwSp2Feasible q α ζ₁ ζ₂ N τ (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b γ ∧
      wwSp2Obj θ B γ = tpContObj (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2))
        worstCaseRisk h ξ 0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) := by
  refine ⟨worstCaseRisk fun ω ↦ spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω),
    ⟨(isEwSp2Feasible_iff_tpCont_aux (q := q) (α := α) (ζ₂ := ζ₂) (N := N) (τ := τ)
      (ξ := ξ) hε δ (y := y) (B := B) (b := b)).mpr ⟨htp, hyeq⟩,
      worstCaseRisk_le_iff.mp le_rfl⟩, ?_⟩
  rw [wwSp2Obj, tpContObj_apply, hh B b 0]
  congr 1; exact congrArg worstCaseRisk (funext fun ω ↦ by rw [hyeq ω])
private lemma finCVaR_le_of_epigraph [Fintype Ω] [Nonempty Ω] {P : Ω → ℝ} (hP : IsProbDist P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {Z u : Ω → ℝ} {z : ℝ}
    (hu0 : ∀ ω, 0 ≤ u ω) (hdiff : ∀ ω, Z ω - z ≤ u ω) :
    finCVaR P β Z ≤ z + (1 - β)⁻¹ * ∑ ω : Ω, P ω * u ω := by
  rw [finCVaR_eq_sInf_rockafellarUryasev hP hβ Z]
  refine (csInf_le ⟨∑ ω : Ω, P ω * Z ω, ?_⟩ (Set.mem_range_self z)).trans ?_
  · rintro _ ⟨t, rfl⟩
    have hsub : (∑ ω : Ω, P ω * Z ω) - t ≤ ∑ ω : Ω, P ω * max (Z ω - t) 0 := by
      rw [show (∑ ω : Ω, P ω * Z ω) - t = ∑ ω : Ω, P ω * (Z ω - t) from by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul]]
      exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ 0) (hP.nonneg ω)
    linarith [le_mul_of_one_le_left (Finset.sum_nonneg (s := Finset.univ) fun ω _ ↦
      mul_nonneg (hP.nonneg ω) (le_max_right (Z ω - t) 0))
      ((one_le_inv₀ (sub_pos.mpr hβ.2)).mpr (by linarith [hβ.1]))]
  · gcongr with ω; exacts [inv_nonneg.mpr (sub_pos.mpr hβ.2).le, hP.nonneg ω,
      max_le (hdiff ω) (hu0 ω)]
/-- **Bridge `(β-SP1)^ν ↔ (TP)^ν`** under `finCVaR P β` (`P ω = |Ω|⁻¹`). -/
theorem betaSp1_iff_tpCont [Fintype Ω] [Nonempty Ω] {ξ : Ω → ↥Ξ} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    {h : C(↥Ξ, EuclideanSpace ℝ (Fin 0)) × C(↥Ξ, EuclideanSpace ℝ (Fin (C * T))) → ℝ}
    (hh : ∀ B b (F : C(↥Ξ, EuclideanSpace ℝ (Fin 0))),
      h (F, affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) = θ * spAffineL1Norm B) :
    let P : Ω → ℝ := fun _ ↦ (Fintype.card Ω : ℝ)⁻¹
    (∀ y B b γ u, IsBetaSp1Feasible q α ζ₁ N (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ
        y B b γ u → IsTpContFeasible (spPathSet T N) Fin.elim0 Fin.elim0 Set.univ Set.univ ξ ε
        (δ : EReal) 0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ∧
      tpContObj (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2))
        (finCVaR P β) h ξ 0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) ≤
        betaSp1Obj β θ B γ u) ∧
    (∀ B b, IsTpContFeasible (spPathSet T N) Fin.elim0 Fin.elim0 Set.univ Set.univ ξ ε (δ : EReal)
        0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b)) → ∃ y γ u, IsBetaSp1Feasible q α ζ₁ N
        (fun ω ↦ (ξ ω : EuclideanSpace ℝ (Fin r))) ε δ y B b γ u ∧ betaSp1Obj β θ B γ u =
        tpContObj (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2))
          (finCVaR P β) h ξ 0 (affineContRule Ξ (spAffineMatrix B) (spMatToVec b))) := by
  intro P; have hP : IsProbDist P := isProbDist_iff.mpr
    ⟨fun _ ↦ by positivity, by simp [P, (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < _).ne']⟩
  refine ⟨fun y B b γ u ⟨hy, hm, hu0, hdiff⟩ ↦ ?_, fun B b htp ↦ ?_⟩
  · have haff := spAffine_margin_of_feasible (Ξ := Ξ) hε δ hy hm
    refine ⟨isTpContFeasible_finZero_iff.mpr ⟨Set.mem_univ _, Set.mem_univ _, fun ω ↦ by
      rw [spPathSet, Set.mem_ofPred_eq, (haff ω).1, spVecToMat_spMatToVec]; exact hy ω,
      fun ω ↦ (haff ω).2⟩, ?_⟩
    rw [tpContObj_apply, betaSp1Obj, hh B b 0]; simp_rw [fun ω ↦ (haff ω).1, spVecToMat_spMatToVec]
    simpa [P, mul_assoc, Finset.mul_sum] using
      add_le_add_right (finCVaR_le_of_epigraph hP hβ hu0 hdiff) (θ * spAffineL1Norm B)
  · rcases isTpContFeasible_finZero_iff.mp htp with ⟨_, _, hC, hm⟩
    let y : Ω → Fin C → Fin T → ℝ := fun ω ↦
      spVecToMat (heaviside (affineContRule Ξ (spAffineMatrix B) (spMatToVec b) (ξ ω)))
    let Z : Ω → ℝ := fun ω ↦ spNonDetectProb (q (ξ ω)) (α (ξ ω)) ζ₁ (y ω)
    refine ⟨y, finVaR P β Z, fun ω ↦ max (Z ω - finVaR P β Z) 0, ⟨fun ω ↦ hC ω, fun ω c t ↦
      (fun hk ↦ ⟨hk.1, hk.2.1⟩) ((spAffine_margin_iff hε δ B b (ξ ω) (y ω)).mp
        ⟨(spMatToVec_spVecToMat _).symm, hm ω⟩ c t), fun ω ↦ le_max_right _ _,
      fun ω ↦ le_max_left _ _⟩, ?_⟩
    rw [betaSp1Obj, tpContObj_apply, hh B b 0, finCVaR_of_mem_Ioo P hβ]
    simp_rw [P, ← Finset.mul_sum]; ring
/-- **Bridge `(β-SP1)^ν ↔ (TP-super)`** (`n = 0, q = 0, P ω = |Ω|⁻¹, S = Set.univ`). -/
theorem betaSp1_iff_tpSuper [Fintype Ω] (q : EuclideanSpace ℝ (Fin r) → Fin I → ℝ)
    (α : EuclideanSpace ℝ (Fin r) → ℝ) (ζ₁ : Fin C → Fin T → Fin I → ℝ)
    (N : Fin C → Finset (Fin C)) (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε δ β θ : ℝ)
    (y : Ω → Fin C → Fin T → ℝ) (B : Fin C → Fin T → EuclideanSpace ℝ (Fin r))
    (b : Fin C → Fin T → ℝ) (γ : ℝ) (u : Ω → ℝ) : let P : Ω → ℝ := fun _ ↦ (Fintype.card Ω : ℝ)⁻¹
    (IsBetaSp1Feasible q α ζ₁ N ξ ε δ y B b γ u ↔ IsTpSuperFeasible P (spPathSet T N)
        (fun p ↦ spNonDetectProb (q p.1) (α p.1) ζ₁ (spVecToMat p.2.2)) Fin.elim0 Set.univ
        Fin.elim0 ξ ε δ 0 0 (spAffineMatrix B) (spMatToVec b) γ Fin.elim0 u Fin.elim0
        (fun ω ↦ spMatToVec (y ω))) ∧
    betaSp1Obj β θ B γ u = tpSuperObj P β γ u + θ * spAffineL1Norm B := by
  intro P; have hrow : ∀ k, WithLp.toLp 2 (spAffineMatrix B k) =
      B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := fun _ ↦ rfl
  refine ⟨?_, by rw [betaSp1Obj, tpSuperObj_apply]; simp_rw [P, ← Finset.mul_sum]; ring⟩
  rw [IsBetaSp1Feasible, isTpSuperFeasible_iff, spPathSet]
  simp only [Set.mem_univ, IsEmpty.forall_iff, true_and, Set.mem_ofPred_eq,
    spVecToMat_spMatToVec, spMatToVec_mem_binaryVecSet_iff]
  refine ⟨fun ⟨hy, hm, hu0, hdiff⟩ ↦ ⟨hdiff, hy, fun ω k ↦ ?_, hu0, fun ω c t ↦ (hy ω).2.2 c t⟩,
    fun ⟨hdiff, hy, hm, hu0, _⟩ ↦ ⟨hy, fun ω c t ↦ ?_, hu0, hdiff⟩⟩
  · rw [hrow k, spMatToVec_apply]; exact hm ω _ _
  · simpa [hrow _] using hm ω (finProdFinEquiv (c, t))
end SpTrainingBridges

/-- **`√I`-Lipschitz Bound (Section 5.3, line 1080)** for `q_i(ξ) = I⁻¹ + ξ_i` in `ℓ₂`. -/
theorem sp_nonDetectProb_lipschitz {I C T : ℕ} {αbar : ℝ} (hα : 0 ≤ αbar)
    {ζ : Fin C → Fin T → Fin I → ℝ} (hζ : ∀ c t i, 0 ≤ ζ c t i)
    {y : Fin C → Fin T → ℝ} (hy : ∀ c t, y c t = 0 ∨ y c t = 1) (ξ ξ' : EuclideanSpace ℝ (Fin I)) :
    |spNonDetectProb (fun i ↦ (I : ℝ)⁻¹ + ξ i) αbar ζ y -
      spNonDetectProb (fun i ↦ (I : ℝ)⁻¹ + ξ' i) αbar ζ y| ≤ Real.sqrt I * dist ξ ξ' := by
  let E : Fin I → ℝ := fun i ↦ Real.exp (-αbar * ∑ c : Fin C, ∑ t : Fin T, ζ c t i * y c t)
  have hE : ∀ i : Fin I, |E i| ≤ 1 := fun i ↦ (abs_of_pos (Real.exp_pos _)).symm ▸
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
      (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun t _ ↦ by
        rcases hy c t with h | h <;> simp [h, hζ c t i]))
  have hdiff : spNonDetectProb (fun i ↦ (I : ℝ)⁻¹ + ξ i) αbar ζ y -
      spNonDetectProb (fun i ↦ (I : ℝ)⁻¹ + ξ' i) αbar ζ y = ∑ i, (ξ i - ξ' i) * E i := by
    rw [spNonDetectProb, spNonDetectProb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [E]; ring
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin I))
    (fun _ ↦ 1) (fun i ↦ |ξ i - ξ' i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, show ∑ i : Fin I, |ξ i - ξ' i| ^ 2 = dist ξ ξ' ^ 2 by
      rw [PiLp.dist_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]] at hsq
  rw [← Real.sq_sqrt (Nat.cast_nonneg I), ← mul_pow] at hsq
  exact hdiff ▸ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hE i)))).trans
    (le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg))
/-- Specialization of `sp_nonDetectProb_lipschitz` to `I = 100, C = 81, T = 8` (`κ₀ = 10`). -/
lemma sp_nonDetectProb_lipschitz_fin100 {αbar : ℝ} (hα : 0 ≤ αbar)
    {ζ : Fin 81 → Fin 8 → Fin 100 → ℝ} (hζ : ∀ c t i, 0 ≤ ζ c t i)
    {y : Fin 81 → Fin 8 → ℝ} (hy : ∀ c t, y c t = 0 ∨ y c t = 1)
    (ξ ξ' : EuclideanSpace ℝ (Fin 100)) : |spNonDetectProb (fun i ↦ (100 : ℝ)⁻¹ + ξ i) αbar ζ y -
      spNonDetectProb (fun i ↦ (100 : ℝ)⁻¹ + ξ' i) αbar ζ y| ≤ 10 * dist ξ ξ' :=
  (sp_nonDetectProb_lipschitz hα hζ hy ξ ξ').trans_eq <| by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
end TrainingInstancesAndLipschitz
end Papers.arxiv_2310_09844
end
