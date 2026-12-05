module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2307_04966.QuadraticDuality
public import Papers.arxiv_2307_04966.QuadraticDualityWeak
public import Papers.arxiv_2307_04966.YoulaRegret

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary-Case Duality Extensions (`r = 0`, `λ_max(C) ≤ 0`) for `thm::SDQO`

Formalizes the zero-radius and nonpositive-maximum-eigenvalue extensions of Theorem IV.1
(`thm::SDQO`, `sec::cvx`, `main.tex:234–262`) in `arXiv:2307.04966v1`:
- `sdqo_duality_zero_radius`: at `r = 0`, the Wasserstein-2 ball collapses to `{P₀}`, and both
  primal and dual problems equal `Tr(C * M₀)`.
- `sdqo_duality_of_maxEigenvalue_nonpos`: when `λ_max(C) ≤ 0` and `0 ≤ r`, strong duality still
  holds unconditionally (splitting at whether `r²` exceeds the negative-eigenspace energy of `M₀`).

## Main declarations

- `sdqo_duality_zero_radius`, `sdqo_duality_of_maxEigenvalue_nonpos`

## Source correspondence

- `main.tex:234–262` (Theorem IV.1, `thm::SDQO`, boundary cases $r = 0$ and $\lambda_{\max} \le 0$):
  `sdqo_duality_zero_radius`, `sdqo_duality_of_maxEigenvalue_nonpos`.

## Formalization notes

- `main.tex:245` states $\lambda_{\max}(\mathcal{C}_K) \neq 0$, whereas `(257)` fails to admit a
  nonnegative solution when $\lambda_{\max} \le 0$ and `r²` exceeds the negative-eigenspace second
  moment; strong duality nevertheless persists at `γ → 0⁺` via projection onto $\ker C$ (see also
  `QuadraticDualityRemarks.lean` for an explicit counterexample).
-/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Zero-Radius and Nonpositive-Eigenvalue Duality -/

section BoundaryDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Zero-radius duality (`r = 0`)**: for any probability distribution `P₀` with finite second
moment and any Hermitian matrix `C`, the 2-Wasserstein ball of radius `0` collapses to `{P₀}`,
and both the primal supremum and the dual infimum equal `Tr(C * M₀)`. -/
theorem sdqo_duality_zero_radius [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    let M₀ := secondMomentMatrix P₀ id
    IsGreatest { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ 0,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } (C * M₀).trace ∧
    IsGLB { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ 0 γ } (C * M₀).trace ∧
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ 0,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } = sdqoDualVal C M₀ 0 ∧
    sdqoDualVal C M₀ 0 = (C * M₀).trace := by
  dsimp only
  set M₀ := secondMomentMatrix P₀ id
  have hM₀ : M₀.PosSemidef := posSemidef_secondMomentMatrix hfin.memLp_id
  have hball : ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ 0 = {P₀} :=
    ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 2 Set.univ P₀ (by norm_num)
      (by simp)
  have hset : { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ 0,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } = {(C * M₀).trace} := by
    ext val
    simp only [hball, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    rw [integral_quadForm_eq_trace_secondMoment hfin.memLp_id C]
  have hisG : IsGreatest { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2
      Set.univ P₀ 0, val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } (C * M₀).trace := by
    rw [hset]
    exact isGreatest_singleton
  have hm : ∀ i : ι, 0 ≤ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ :=
    fun i ↦ by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact hM₀.dotProduct_mulVec_nonneg _
  have hGLB : IsGLB { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ 0 γ } (C * M₀).trace := by
    rw [isGLB_iff_le_iff]
    intro b
    constructor
    · rintro hb v ⟨γ, _, hγA, rfl⟩
      have hγ_lt : hC.maxEigenvalue < γ := (posDef_gamma_smul_one_sub_iff hC).mp hγA
      have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
        linarith [hC.eigenvalues_le_maxEigenvalue i]
      rw [sdqoDualObj_spectral hC hγA.isUnit hne 0]
      have hsum : 0 ≤ ∑ i : ι, ⟪hC.eigenvectorBasis i,
          M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ *
          hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) := by
        refine Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (hm i) (sq_nonneg _)) ?_
        linarith [hC.eigenvalues_le_maxEigenvalue i]
      nlinarith
    · intro hle
      by_contra hlt
      push Not at hlt
      set ε := b - (C * M₀).trace
      have hε : 0 < ε := sub_pos.mpr hlt
      let Ssum : ℝ := ∑ i : ι, ⟪hC.eigenvectorBasis i,
        M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2
      have hS_nn : 0 ≤ Ssum := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _)
      let γ := max 0 hC.maxEigenvalue + 1 + Ssum / ε
      have hγ_nn : 0 ≤ γ := by positivity
      have hγ_lt : hC.maxEigenvalue < γ := by
        have : hC.maxEigenvalue ≤ max 0 hC.maxEigenvalue := le_max_right _ _
        have : 0 ≤ Ssum / ε := div_nonneg hS_nn hε.le
        linarith
      have hγA : (γ • (1 : Matrix ι ι ℝ) - C).PosDef :=
        (posDef_gamma_smul_one_sub_iff hC).mpr hγ_lt
      have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
        linarith [hC.eigenvalues_le_maxEigenvalue i]
      have hspec := sdqoDualObj_spectral (M₀ := M₀) hC hγA.isUnit hne 0
      have hgap_pos : ∀ i : ι, 1 + Ssum / ε ≤ γ - hC.eigenvalues i := fun i ↦ by
        have h1 : hC.eigenvalues i ≤ hC.maxEigenvalue := hC.eigenvalues_le_maxEigenvalue i
        have h2 : hC.maxEigenvalue ≤ max 0 hC.maxEigenvalue := le_max_right _ _
        linarith
      have hdenom_pos : 0 < 1 + Ssum / ε := by positivity
      have hterm_le : ∀ i : ι, ⟪hC.eigenvectorBasis i,
          M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2 /
          (γ - hC.eigenvalues i) ≤ ⟪hC.eigenvectorBasis i,
          M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2 /
          (1 + Ssum / ε) := fun i ↦
        div_le_div_of_nonneg_left (mul_nonneg (hm i) (sq_nonneg _)) hdenom_pos (hgap_pos i)
      have hsum_le : ∑ i : ι, ⟪hC.eigenvectorBasis i,
          M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2 /
          (γ - hC.eigenvalues i) < ε := by
        calc ∑ i : ι, ⟪hC.eigenvectorBasis i,
              M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2 /
              (γ - hC.eigenvalues i)
            ≤ ∑ i : ι, ⟪hC.eigenvectorBasis i,
              M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i ^ 2 /
              (1 + Ssum / ε) := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = Ssum / (1 + Ssum / ε) := (Finset.sum_div _ _ _).symm
          _ < ε := by
              rw [div_lt_iff₀ hdenom_pos]
              have : Ssum = ε * (Ssum / ε) := by field_simp
              linarith
      have hmem : sdqoDualObj C M₀ 0 γ ∈ { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
          (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧ v = sdqoDualObj C M₀ 0 γ } :=
        ⟨γ, hγ_nn, hγA, rfl⟩
      have hle_b := hle hmem
      rw [hspec] at hle_b
      linarith
  have hS_ne : { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ 0 γ }.Nonempty :=
    ⟨sdqoDualObj C M₀ 0 (max 0 hC.maxEigenvalue + 1), max 0 hC.maxEigenvalue + 1,
      (le_max_left (0 : ℝ) hC.maxEigenvalue).trans (by linarith),
      (posDef_gamma_smul_one_sub_iff hC).mpr (by linarith [le_max_right (0 : ℝ) hC.maxEigenvalue]),
      rfl⟩
  refine ⟨hisG, hGLB, ?_, ?_⟩
  · rw [hisG.csSup_eq, sdqoDualVal_def, hGLB.csInf_eq hS_ne]
  · rw [sdqoDualVal_def, hGLB.csInf_eq hS_ne]

private lemma eigenvector_sq_integral
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (i : ι) :
    ∫ z : EuclideanSpace ℝ ι, ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2 ∂P₀ =
      ⟪hC.eigenvectorBasis i, (secondMomentMatrix P₀ id).toEuclideanLin
        (hC.eigenvectorBasis i)⟫_ℝ := by
  have hpt : (fun z : EuclideanSpace ℝ ι ↦ ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2) =
      fun z ↦ ((hC.eigenvectorBasis i).ofLp ⬝ᵥ (id z).ofLp) ^ 2 := by
    funext z
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hpt, Matrix.inner_toEuclideanLin_eq_dotProduct,
    ← dotProduct_secondMomentMatrix_mulVec hfin.memLp_id]

private lemma eigenvector_lin_apply
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (i : ι) :
    C.toEuclideanLin (hC.eigenvectorBasis i) = hC.eigenvalues i • hC.eigenvectorBasis i := by
  ext j
  simpa [Matrix.toLpLin_apply] using congrFun (hC.mulVec_eigenvectorBasis i) j

private lemma trace_mul_secondMoment_spectral {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    (C * M₀).trace = ∑ i : ι, ⟪hC.eigenvectorBasis i,
      M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ * hC.eigenvalues i := by
  have htr : (C * M₀).trace = LinearMap.trace ℝ (EuclideanSpace ℝ ι) (M₀ * C).toEuclideanLin := by
    rw [Matrix.trace_mul_comm]
    simp [Matrix.toLpLin_eq_toLin]
  rw [htr, LinearMap.trace_eq_sum_inner _ hC.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, eigenvector_lin_apply hC i, map_smul,
    real_inner_smul_right, mul_comm]

/-- Sub-threshold case (`r² < S_neg`) of nonpositive-eigenvalue Wasserstein quadratic duality:
an interior multiplier `γ* > 0` solves the transport-gap equation by the intermediate value
theorem. -/
private lemma sdqo_duality_nonpos_lt [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCnonpos : hC.maxEigenvalue ≤ 0)
    {r : ℝ} (hr_pos : 0 < r)
    (hlt : r ^ 2 < ∑ i : ι, if hC.eigenvalues i < 0 then
      ⟪hC.eigenvectorBasis i, (secondMomentMatrix P₀ id).toEuclideanLin
        (hC.eigenvectorBasis i)⟫_ℝ else 0) :
    let M₀ := secondMomentMatrix P₀ id
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } = sdqoDualVal C M₀ r := by
  dsimp only
  set M₀ := secondMomentMatrix P₀ id
  have hM₀ : M₀.PosSemidef := posSemidef_secondMomentMatrix hfin.memLp_id
  let m : ι → ℝ := fun i ↦ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ
  have hm_nn : ∀ i : ι, 0 ≤ m i := fun i ↦ by
    simp only [m, Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact hM₀.dotProduct_mulVec_nonneg _
  let S_neg : ℝ := ∑ i : ι, if hC.eigenvalues i < 0 then m i else 0
  have hlt' : r ^ 2 < S_neg := hlt
  have hex_neg : ∃ i₀ : ι, hC.eigenvalues i₀ < 0 ∧ 0 < m i₀ := by
    by_contra hno
    push Not at hno
    have hS_le : S_neg ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      split_ifs with hi
      · exact hno i hi
      · exact le_rfl
    linarith [sq_nonneg r]
  obtain ⟨i₀, hi₀_neg, hm₀_pos⟩ := hex_neg
  let φ : ℝ → ℝ := fun γ ↦ ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2
  let φ_neg : ℝ → ℝ := fun γ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ hC.eigenvalues i < 0),
    m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2
  have hφ_neg_at0 : φ_neg 0 = S_neg := by
    simp only [φ_neg, S_neg, zero_sub, neg_sq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hne : hC.eigenvalues i ≠ 0 := hi.ne
      field_simp
    · rfl
  have hφ_eq_neg : ∀ {γ : ℝ}, 0 < γ → φ γ = φ_neg γ := by
    intro γ hγ
    simp only [φ, φ_neg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · have hle : hC.eigenvalues i ≤ 0 := (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
      have heq0 : hC.eigenvalues i = 0 := le_antisymm hle (not_lt.mp hi)
      simp [heq0]
  have hφ_eq_gap : ∀ {γ : ℝ}, 0 < γ → sdqoTransportGap C M₀ γ = φ γ := by
    intro γ hγ
    have hpos : (γ • (1 : Matrix ι ι ℝ) - C).PosDef :=
      (posDef_gamma_smul_one_sub_iff hC).mpr (lt_of_le_of_lt hCnonpos hγ)
    have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    exact sdqoTransportGap_spectral hC hpos.isUnit hne
  have hcont0 : ContinuousAt φ_neg 0 := by
    have hgen : ∀ s : Finset ι, (∀ i ∈ s, ContinuousAt
        (fun γ : ℝ ↦ m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2) 0) →
        ContinuousAt (fun γ : ℝ ↦ ∑ i ∈ s,
          m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2) 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert i s hi ih =>
        have hsum : (fun γ : ℝ ↦ ∑ j ∈ insert i s,
            m j * hC.eigenvalues j ^ 2 / (γ - hC.eigenvalues j) ^ 2) =
            fun γ ↦ m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) ^ 2 +
              ∑ j ∈ s, m j * hC.eigenvalues j ^ 2 / (γ - hC.eigenvalues j) ^ 2 := by
          funext γ; exact Finset.sum_insert hi
        rw [hsum]
        exact (hs i (Finset.mem_insert_self i s)).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact hgen _ fun i hi ↦ ContinuousAt.div continuousAt_const
      ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (by
        have hi_neg : hC.eigenvalues i < 0 := (Finset.mem_filter.mp hi).2
        linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 (S_neg - r ^ 2) (sub_pos.mpr hlt')
  set a : ℝ := δ / 2
  have ha_pos : 0 < a := by positivity
  have ha_dist : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    dsimp only [a]
    linarith
  have ha_gt : r ^ 2 < φ_neg a := by
    have hdiff := hδ ha_dist
    rw [Real.dist_eq, hφ_neg_at0] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  have hφa : r ^ 2 < φ a := (hφ_eq_neg ha_pos).symm ▸ ha_gt
  let Ssum : ℝ := ∑ i : ι, m i * hC.eigenvalues i ^ 2
  have hS_pos : 0 < Ssum := by
    calc 0 < m i₀ * hC.eigenvalues i₀ ^ 2 :=
          mul_pos hm₀_pos (sq_pos_of_ne_zero hi₀_neg.ne)
      _ ≤ Ssum := Finset.single_le_sum (f := fun i ↦ m i * hC.eigenvalues i ^ 2)
          (fun i _ ↦ mul_nonneg (hm_nn i) (sq_nonneg _)) (Finset.mem_univ i₀)
  let b : ℝ := a + 1 + Real.sqrt (Ssum / r ^ 2)
  have hab : a ≤ b := by
    have : 0 ≤ Real.sqrt (Ssum / r ^ 2) := Real.sqrt_nonneg _
    linarith
  have hφb : φ b < r ^ 2 := by
    have hdenom : ∀ i : ι, Ssum / r ^ 2 < (b - hC.eigenvalues i) ^ 2 := fun i ↦ by
      have hle : hC.eigenvalues i ≤ 0 := (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
      have h1 : Real.sqrt (Ssum / r ^ 2) < b - hC.eigenvalues i := by linarith
      calc Ssum / r ^ 2 = (Real.sqrt (Ssum / r ^ 2)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hS_pos.le (sq_nonneg _))).symm
        _ < (b - hC.eigenvalues i) ^ 2 := by nlinarith [Real.sqrt_nonneg (Ssum / r ^ 2)]
    have hterm : ∀ i : ι, m i * hC.eigenvalues i ^ 2 / (b - hC.eigenvalues i) ^ 2 ≤
          (m i * hC.eigenvalues i ^ 2) / (Ssum / r ^ 2) := fun i ↦
      div_le_div_of_nonneg_left (mul_nonneg (hm_nn i) (sq_nonneg _))
        (div_pos hS_pos (sq_pos_of_pos hr_pos)) (hdenom i).le
    have hi0_lt : m i₀ * hC.eigenvalues i₀ ^ 2 / (b - hC.eigenvalues i₀) ^ 2 <
        (m i₀ * hC.eigenvalues i₀ ^ 2) / (Ssum / r ^ 2) :=
      div_lt_div_of_pos_left (mul_pos hm₀_pos (sq_pos_of_ne_zero hi₀_neg.ne))
        (div_pos hS_pos (sq_pos_of_pos hr_pos)) (hdenom i₀)
    have hsum_lt : φ b < ∑ i : ι, (m i * hC.eigenvalues i ^ 2) / (Ssum / r ^ 2) :=
      Finset.sum_lt_sum (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ _, hi0_lt⟩
    rw [← Finset.sum_div] at hsum_lt
    have heq : Ssum / (Ssum / r ^ 2) = r ^ 2 := by
      have hS0 := hS_pos.ne'
      have hr0 := hr_pos.ne'
      field_simp
    rwa [heq] at hsum_lt
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.sub continuousOn_const).pow 2) fun x hx ↦ ?_
    have hxi : x - hC.eigenvalues i ≠ 0 := by
      have := hx.1
      have := (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
      linarith
    exact pow_ne_zero 2 hxi
  obtain ⟨γStar, hγab, hφγ⟩ := intermediate_value_Icc' hab hcont ⟨hφb.le, hφa.le⟩
  have hγ_pos : 0 < γStar := lt_of_lt_of_le ha_pos hγab.1
  have hγ_gt : hC.maxEigenvalue < γStar := lt_of_le_of_lt hCnonpos hγ_pos
  have hA_pos : (γStar • (1 : Matrix ι ι ℝ) - C).PosDef :=
    (posDef_gamma_smul_one_sub_iff hC).mpr hγ_gt
  have hgap : sdqoTransportGap C M₀ γStar = r ^ 2 := (hφ_eq_gap hγ_pos).trans hφγ
  have hPStar_mem : sdqoPushforward C γStar P₀ ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r :=
    sdqoPushforward_mem_ball hfin hC hr_pos.le hgap
  have hPStar_int : ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂sdqoPushforward C γStar P₀ =
      sdqoDualObj C M₀ r γStar :=
    sdqoPushforward_integral_quadForm hfin hC hr_pos.le hA_pos.isUnit hgap
  have hisLeast : IsLeast { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ r γ } (sdqoDualObj C M₀ r γStar) := by
    refine ⟨⟨γStar, hγ_pos.le, hA_pos, rfl⟩, ?_⟩
    rintro v ⟨γ, _, hγA, rfl⟩
    have hγ_eig : hC.maxEigenvalue < γ := (posDef_gamma_smul_one_sub_iff hC).mp hγA
    have hgt : ∀ i : ι, 0 < γ - hC.eigenvalues i := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hgtS : ∀ i : ι, 0 < γStar - hC.eigenvalues i := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hdiff := (sdqoDualObj_sub_eq_of_transportGap_eq hC hM₀ hγA.isUnit hA_pos.isUnit
      hgt hgtS hgap).1
    linarith
  have hisGreatest : IsGreatest { val : ℝ | ∃ P ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } (sdqoDualObj C M₀ r γStar) := by
    refine ⟨⟨sdqoPushforward C γStar P₀, hPStar_mem, hPStar_int.symm⟩, ?_⟩
    rintro val ⟨P, hP, rfl⟩
    exact quadForm_integral_le_sdqoDualObj hr_pos.le hfin hP hC hγ_pos.le hA_pos
  rw [hisGreatest.csSup_eq, sdqoDualVal_def, hisLeast.csInf_eq]

/-- Super-threshold primal attainment (`S_neg ≤ r²`): orthogonal projection onto `ker C` lies in
the Wasserstein-2 ball of radius `r` and achieves primal value `0`. -/
private lemma sdqo_primal_zero_of_sneg_le [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCnonpos : hC.maxEigenvalue ≤ 0)
    {r : ℝ} (hr : 0 ≤ r)
    (hSneg_le : (∑ i : ι, if hC.eigenvalues i < 0 then
      ⟪hC.eigenvectorBasis i, (secondMomentMatrix P₀ id).toEuclideanLin
        (hC.eigenvectorBasis i)⟫_ℝ else 0) ≤ r ^ 2) :
    IsGreatest { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } 0 := by
  let sZero : Finset ι := Finset.univ.filter fun i ↦ hC.eigenvalues i = 0
  let sNeg : Finset ι := Finset.univ.filter fun i ↦ hC.eigenvalues i < 0
  let projKer : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    ∑ i ∈ sZero, (innerSL ℝ (hC.eigenvectorBasis i)).smulRight (hC.eigenvectorBasis i)
  let Pker : Measure (EuclideanSpace ℝ ι) := P₀.map projKer
  have hPker_prob : IsProbabilityMeasure Pker :=
    (Measure.isProbabilityMeasure_map_iff projKer.continuous.aemeasurable).mpr inferInstance
  let g : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    projKer - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
  have hproj_apply : ∀ z : EuclideanSpace ℝ ι,
      projKer z = ∑ i ∈ sZero, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i := by
    intro z
    change (∑ i ∈ sZero, (innerSL ℝ (hC.eigenvectorBasis i)).smulRight
      (hC.eigenvectorBasis i)) z = _
    rw [sum_apply]
    rfl
  have hg_repr : ∀ z : EuclideanSpace ℝ ι,
      g z = -(∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i) := by
    intro z
    have hdisj : Disjoint sZero sNeg := Finset.disjoint_filter.mpr fun i _ h0 hlt ↦ by linarith
    have hunion : sZero ∪ sNeg = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sZero,
        sNeg]
      have hle : hC.eigenvalues i ≤ 0 := (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
      exact (lt_or_eq_of_le hle).symm
    have hsum_all : ∑ i : ι, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i = z :=
      hC.eigenvectorBasis.sum_repr' z
    have hsplit : z = projKer z +
        ∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i := by
      calc z = ∑ i ∈ sZero ∪ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i := by
            rw [hunion]; exact hsum_all.symm
        _ = ∑ i ∈ sZero, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i +
            ∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i :=
            Finset.sum_union hdisj
        _ = projKer z +
            ∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i := by
            rw [hproj_apply]
    have hadd : projKer z - z =
        -(∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ • hC.eigenvectorBasis i) := by
      conv_lhs => rhs; rw [hsplit]
      abel
    exact hadd
  have hg_norm_sq : ∀ z : EuclideanSpace ℝ ι,
      ‖g z‖ ^ 2 = ∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2 := by
    intro z
    rw [hg_repr z, norm_neg, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        hC.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, conj_trivial, sq]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right,
        hC.eigenvectorBasis.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
    · intro hi'; exact False.elim (hi' hi)
  have hg_mem : MemLp (fun z : EuclideanSpace ℝ ι ↦ g z) 2 P₀ := g.comp_memLp' hfin.memLp_id
  have hint_coord : ∀ i : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦
      ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2) P₀ := fun i ↦
    ((innerSL ℝ (hC.eigenvectorBasis i)).comp_memLp' hfin.memLp_id).integrable_sq
  have hint_norm_le : ∫ z : EuclideanSpace ℝ ι, ‖g z‖ ^ 2 ∂P₀ ≤ r ^ 2 := by
    have hpt : (fun z : EuclideanSpace ℝ ι ↦ ‖g z‖ ^ 2) =
        fun z ↦ ∑ i ∈ sNeg, ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2 := funext hg_norm_sq
    rw [hpt, integral_finsetSum _ fun i _ ↦ hint_coord i]
    have hsum_eq : ∑ i ∈ sNeg, ∫ z : EuclideanSpace ℝ ι, ⟪hC.eigenvectorBasis i, z⟫_ℝ ^ 2 ∂P₀ =
        ∑ i : ι, if hC.eigenvalues i < 0 then
          ⟪hC.eigenvectorBasis i, (secondMomentMatrix P₀ id).toEuclideanLin
            (hC.eigenvectorBasis i)⟫_ℝ else 0 := by
      simp only [sNeg, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · exact eigenvector_sq_integral hfin hC i
      · rfl
    rw [hsum_eq]
    exact hSneg_le
  have hPker_mem : Pker ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r := by
    rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
    refine ⟨hPker_prob, by simp, ?_⟩
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    have hw_le : TauCeti.wassersteinEDist 2 P₀ Pker ≤
        eLpNorm (fun z : EuclideanSpace ℝ ι ↦ edist z (projKer z)) 2 P₀ :=
      TauCeti.wassersteinEDist_map_le measurable_edist projKer.continuous.aemeasurable 2
    have hdiff : (fun z : EuclideanSpace ℝ ι ↦ edist z (projKer z)) =
        fun z ↦ ‖g z‖ₑ := by
      funext z
      rw [eDist_eq_eNorm_sub, eNorm_sub_rev]
      rfl
    rw [hdiff] at hw_le
    exact hw_le.trans (eLpNorm_edist_le_of_integral_norm_sq_le hg_mem hr hint_norm_le)
  have hPker_fin : TauCeti.HasFiniteMoment 2 Pker :=
    hasFiniteMoment_of_mem_wassersteinBall hfin hPker_mem
  have hC_proj : ∀ z : EuclideanSpace ℝ ι, (projKer z).ofLp ⬝ᵥ C *ᵥ (projKer z).ofLp = 0 := by
    intro z
    rw [← Matrix.inner_toEuclideanLin_eq_dotProduct]
    have hlin : C.toEuclideanLin (projKer z) = 0 := by
      rw [hproj_apply z, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : hC.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
      rw [map_smul, eigenvector_lin_apply hC i, hi0, zero_smul, smul_zero]
    rw [hlin, inner_zero_right]
  have hPker_int : ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂Pker = 0 := by
    rw [integral_map projKer.continuous.aemeasurable
      (integrable_quadForm_of_memLp hPker_fin.memLp_id C).aestronglyMeasurable]
    simp [hC_proj]
  refine ⟨⟨Pker, hPker_mem, hPker_int.symm⟩, ?_⟩
  rintro val ⟨P, _, rfl⟩
  refine integral_nonpos fun z ↦ ?_
  have hle := hC.dotProduct_le_maxEigenvalue_mul z.ofLp
  have hzz : 0 ≤ z.ofLp ⬝ᵥ z.ofLp := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact hle.trans (mul_nonpos_of_nonpos_of_nonneg hCnonpos hzz)

/-- Super-threshold dual infimum (`S_neg ≤ r²`): as `γ → 0⁺`, `sdqoDualObj C M₀ r γ` has greatest
lower bound `0`. -/
private lemma sdqo_dual_glb_zero_of_sneg_le [Nonempty ι]
    {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCnonpos : hC.maxEigenvalue ≤ 0)
    (hM₀ : M₀.PosSemidef) {r : ℝ} (hr_pos : 0 < r)
    (hSneg_le : (∑ i : ι, if hC.eigenvalues i < 0 then
      ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ else 0) ≤ r ^ 2) :
    IsGLB { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
      v = sdqoDualObj C M₀ r γ } 0 := by
  let m : ι → ℝ := fun i ↦ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ
  have hm_nn : ∀ i : ι, 0 ≤ m i := fun i ↦ by
    simp only [m, Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact hM₀.dotProduct_mulVec_nonneg _
  let sNeg : Finset ι := Finset.univ.filter fun i ↦ hC.eigenvalues i < 0
  rw [isGLB_iff_le_iff]
  intro b
  constructor
  · rintro hb v ⟨γ, hγ_nn, hγA, rfl⟩
    rcases eq_or_lt_of_le hγ_nn with rfl | hγ_pos
    · simpa [sdqoDualObj_def] using hb
    · have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
        linarith [hC.eigenvalues_le_maxEigenvalue i]
      rw [sdqoDualObj_spectral hC hγA.isUnit hne r]
      have hcm : (C * M₀).trace = ∑ i : ι, m i * hC.eigenvalues i :=
        trace_mul_secondMoment_spectral hC
      have hspec_eq : γ * r ^ 2 + (C * M₀).trace + ∑ i : ι,
          m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) =
          γ * (r ^ 2 - ∑ i ∈ sNeg, m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i))) := by
        rw [hcm, add_assoc, ← Finset.sum_add_distrib]
        have hterm_eq : ∑ i : ι, (m i * hC.eigenvalues i +
              m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) =
            ∑ i : ι, -(γ * (if hC.eigenvalues i < 0 then
              m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i)) else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hni := hne i
          split_ifs with hi
          · field_simp
            ring
          · have hle : hC.eigenvalues i ≤ 0 :=
              (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
            have heq0 : hC.eigenvalues i = 0 := le_antisymm hle (not_lt.mp hi)
            simp [heq0]
        rw [hterm_eq, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        change γ * r ^ 2 + -(γ * ∑ i ∈ sNeg,
            m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i))) =
          γ * (r ^ 2 - ∑ i ∈ sNeg, m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i)))
        ring
      have hbound : ∑ i ∈ sNeg, m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i)) ≤ r ^ 2 := by
        have h1 : ∀ i ∈ sNeg,
            m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i)) ≤ m i := fun i hi ↦ by
          have hi_neg : hC.eigenvalues i < 0 := (Finset.mem_filter.mp hi).2
          have hfrac : -hC.eigenvalues i / (γ - hC.eigenvalues i) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          exact mul_le_of_le_one_right (hm_nn i) hfrac
        calc ∑ i ∈ sNeg, m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i))
            ≤ ∑ i ∈ sNeg, m i := Finset.sum_le_sum h1
          _ = ∑ i : ι, if hC.eigenvalues i < 0 then m i else 0 := by
              simp [sNeg, Finset.sum_filter]
          _ ≤ r ^ 2 := hSneg_le
      have hnonneg : 0 ≤ γ * (r ^ 2 - ∑ i ∈ sNeg,
          m i * (-hC.eigenvalues i / (γ - hC.eigenvalues i))) :=
        mul_nonneg hγ_pos.le (sub_nonneg.mpr hbound)
      linarith
  · intro hle
    by_contra hlt_b
    push Not at hlt_b
    let γ : ℝ := b / (2 * r ^ 2)
    have hγ_pos : 0 < γ := div_pos hlt_b (by positivity)
    have hγA : (γ • (1 : Matrix ι ι ℝ) - C).PosDef :=
      (posDef_gamma_smul_one_sub_iff hC).mpr (lt_of_le_of_lt hCnonpos hγ_pos)
    have hne : ∀ i : ι, γ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hcm : (C * M₀).trace = ∑ i : ι, m i * hC.eigenvalues i :=
      trace_mul_secondMoment_spectral hC
    have hval_le : sdqoDualObj C M₀ r γ ≤ γ * r ^ 2 := by
      rw [sdqoDualObj_spectral hC hγA.isUnit hne r, hcm, add_assoc, ← Finset.sum_add_distrib]
      have hterm_nonpos : ∑ i : ι, (m i * hC.eigenvalues i +
          m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i)) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have hle_eig : hC.eigenvalues i ≤ 0 :=
          (hC.eigenvalues_le_maxEigenvalue i).trans hCnonpos
        have hden : 0 < γ - hC.eigenvalues i := by linarith
        have heq : m i * hC.eigenvalues i +
            m i * hC.eigenvalues i ^ 2 / (γ - hC.eigenvalues i) =
            m i * γ * hC.eigenvalues i / (γ - hC.eigenvalues i) := by
          field_simp
          ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hm_nn i) hγ_pos.le) hle_eig) hden.le
      linarith
    have hmem : sdqoDualObj C M₀ r γ ∈ { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧ v = sdqoDualObj C M₀ r γ } :=
      ⟨γ, hγ_pos.le, hγA, rfl⟩
    have hle_b := hle hmem
    have hγr2 : γ * r ^ 2 = b / 2 := by
      have hr0 := hr_pos.ne'
      simp only [γ]
      field_simp
    linarith

/-- **Duality when `λ_max(C) ≤ 0`**: for any `P₀` with finite second moment, Hermitian matrix `C`
with `hC.maxEigenvalue ≤ 0`, and radius `r ≥ 0`, strong duality
`sSup_{P ∈ P} E_P[zᵀ C z] = sdqoDualVal C M₀ r` still holds (despite the absence of a
positive multiplier when `r²` exceeds the negative-eigenspace energy). -/
theorem sdqo_duality_of_maxEigenvalue_nonpos [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCnonpos : hC.maxEigenvalue ≤ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    let M₀ := secondMomentMatrix P₀ id
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } = sdqoDualVal C M₀ r := by
  dsimp only
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact (sdqo_duality_zero_radius hfin hC).2.2.1
  set M₀ := secondMomentMatrix P₀ id
  have hM₀ : M₀.PosSemidef := posSemidef_secondMomentMatrix hfin.memLp_id
  let S_neg : ℝ := ∑ i : ι, if hC.eigenvalues i < 0 then
    ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ else 0
  by_cases hlt : r ^ 2 < S_neg
  · exact sdqo_duality_nonpos_lt hfin hC hCnonpos hr_pos hlt
  · have hSneg_le : S_neg ≤ r ^ 2 := not_lt.mp hlt
    have hisG := sdqo_primal_zero_of_sneg_le hfin hC hCnonpos hr hSneg_le
    have hGLB := sdqo_dual_glb_zero_of_sneg_le hC hCnonpos hM₀ hr_pos hSneg_le
    have hS_ne : { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
        v = sdqoDualObj C M₀ r γ }.Nonempty :=
      ⟨sdqoDualObj C M₀ r 1, 1, zero_le_one,
        (posDef_gamma_smul_one_sub_iff hC).mpr (lt_of_le_of_lt hCnonpos one_pos), rfl⟩
    rw [hisG.csSup_eq, sdqoDualVal_def, hGLB.csInf_eq hS_ne]

end BoundaryDuality

end

end Papers.arxiv_2307_04966
