module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Papers.arxiv_2311_03502.WellPosedness
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Empirical Discretization and Inexact Picard Iteration (`arXiv:2311.03502v1`, Section 2.2)

This module formalizes Section 2.2 of Graber, Matter, Morales, and
North (2023):

1. Embedding weighted and uniform empirical probability measures
   `m₀ = ∑_{j=1}^N a_j δ_{x_j}` into `W1Space d` (`empiricalW1`, `uniformW1`) and proving
   invariance under the mean field pushforward operator `mfgOperator`:
   `F_{m₀}(m) = ∑_{j=1}^N a_j δ_{y_t^m(x_j)}`.
2. The finite-dimensional best-response operator `discreteBestResponse`
   (`\tilde{y}_t^{\mathbf{z}}`), discrete pushforward map `discreteOperator` (`\tilde{F}`), its
   strict contraction property on `Fin N → EuclideanSpace ℝ (Fin d)`, its unique fixed point
   `discreteEquilibriumMap` (`\tilde{E}(\mathbf{x})`), and the exact correspondence
   `empiricalW1 (discreteEquilibriumMap ...) = equilibriumMap G t (empiricalW1 x ...)`.
3. Exact Picard iteration error bound `dist (F̃^[k] x) (Ẽ(x)) ≤ (α^k / (1 - α)) dist (F̃ x) x`,
   Lemma 2.3 on inexact Picard iterations
   `‖z_{k+1} - F̃(z_k)‖ ≤ ε_k`, and density approximation of `equilibriumMap G t m₀` by uniform
   empirical equilibria for arbitrary `m₀ ∈ W1Space d`.
-/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03502

@[expose] public section

/-! ### 1. Empirical Measures in `W1Space d` and Pushforward Invariance -/

section EmpiricalMeasures

variable {d N : ℕ}

/-- Embed a weighted empirical measure `∑_{j : Fin N} w j • δ_{x j}` into `W1Space d`. -/
def empiricalW1 {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (hw : IsWeightVec w) : W1Space d :=
  TauCeti.WassersteinSpace.mk
    ⟨finiteProbMeasure x w, isProbabilityMeasure_finiteProbMeasure x hw⟩
    (hw.hasFiniteMoment_finiteProbMeasure x 1)

/-- Embed a uniform empirical measure `N⁻¹ ∑_{j : Fin N} δ_{x j}` into `W1Space d`. -/
def uniformW1 {d N : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) : W1Space d :=
  empiricalW1 x (fun _ : Fin N ↦ (Fintype.card (Fin N) : ℝ)⁻¹) isWeightVec_uniform

@[simp]
theorem coe_probabilityMeasure_empiricalW1 (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (hw : IsWeightVec w) :
    (empiricalW1 x w hw : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      ⟨finiteProbMeasure x w, isProbabilityMeasure_finiteProbMeasure x hw⟩ :=
  TauCeti.WassersteinSpace.coe_mk _ _

theorem coe_measure_empiricalW1 (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (hw : IsWeightVec w) :
    ((empiricalW1 x w hw : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = finiteProbMeasure x w :=
  congrArg Subtype.val (coe_probabilityMeasure_empiricalW1 x w hw)

@[simp]
theorem coe_measure_uniformW1 [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ((uniformW1 x : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = uniformProbMeasure x := by
  unfold uniformW1
  rw [coe_measure_empiricalW1, uniformProbMeasure_def]

/-- Pushforward invariance of empirical distributions under `mfgOperator`:
`F_{m₀}(m) = ∑_j w_j δ_{y_t^m(x_j)}` for `m₀ = ∑_j w_j δ_{x_j}` (Section 2.2). -/
theorem mfgOperator_empiricalW1 {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}
    (hG : HasRegularFinalCost G) {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (m : W1Space d) :
    mfgOperator G t (empiricalW1 x w hw) m =
      empiricalW1 (fun j ↦ bestResponse G t m (x j)) w hw := by
  have hmeas : Measurable (bestResponse G t m) :=
    (lipschitzWith_bestResponse hG ht_pos ht_lam m).continuous.measurable
  apply TauCeti.WassersteinSpace.ext
  ext s hs
  rw [coe_mfgOperator hG ht_pos ht_lam, ProbabilityMeasure.toMeasure_map,
    coe_measure_empiricalW1, coe_measure_empiricalW1, map_finiteProbMeasure x w hmeas]
  rfl

/-- Pushforward invariance of uniform empirical distributions under `mfgOperator`. -/
theorem mfgOperator_uniformW1 [NeZero N] {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}
    (hG : HasRegularFinalCost G) {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (m : W1Space d) :
    mfgOperator G t (uniformW1 x) m =
      uniformW1 (fun j ↦ bestResponse G t m (x j)) :=
  mfgOperator_empiricalW1 hG ht_pos ht_lam x _ isWeightVec_uniform m

/-- `W₁` distance between two empirical measures with the same weights `w` is bounded by the
weighted sum of particle distances `∑ j, w j * ‖z j - z' j‖`. -/
theorem dist_empiricalW1_le_sum (z z' : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (hw : IsWeightVec w) :
    dist (empiricalW1 z w hw) (empiricalW1 z' w hw) ≤
      ∑ j : Fin N, w j * ‖z j - z' j‖ := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin N, w j * ‖z j - z' j‖ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg j) (norm_nonneg _)
  have hed : TauCeti.wassersteinEDist 1 (finiteProbMeasure z w) (finiteProbMeasure z' w) ≤
      ENNReal.ofReal (∑ j : Fin N, w j * ‖z j - z' j‖) := by
    have h1 := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top z z' (isDiscreteCoupling_diag hw.nonneg)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, dist_eq_norm] at h1
    have hdiag :
        (∑ i : Fin N, ∑ j : Fin N,
          ENNReal.ofReal (if i = j then w i else 0) * ENNReal.ofReal ‖z i - z' j‖) =
        ENNReal.ofReal (∑ j : Fin N, w j * ‖z j - z' j‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun j _ ↦ mul_nonneg (hw.nonneg j) (norm_nonneg _))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [apply_ite ENNReal.ofReal, ENNReal.ofReal_mul (hw.nonneg i)]
    rwa [hdiag] at h1
  rw [TauCeti.WassersteinSpace.dist_def, coe_measure_empiricalW1, coe_measure_empiricalW1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hsum_nonneg)

/-- `W₁` distance between two empirical measures with the same weights `w` is bounded by the
`ℓ^∞` distance `dist z z'` on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
theorem dist_empiricalW1_le (z z' : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (hw : IsWeightVec w) :
    dist (empiricalW1 z w hw) (empiricalW1 z' w hw) ≤ dist z z' := by
  calc dist (empiricalW1 z w hw) (empiricalW1 z' w hw)
      ≤ ∑ j : Fin N, w j * ‖z j - z' j‖ := dist_empiricalW1_le_sum z z' w hw
    _ ≤ ∑ j : Fin N, w j * ‖z - z'‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - z') j) (hw.nonneg j)
    _ = (∑ j : Fin N, w j) * ‖z - z'‖ := (Finset.sum_mul _ _ _).symm
    _ = dist z z' := by rw [hw.sum_eq_one, one_mul, dist_eq_norm]

/-- `W₁` distance between two uniform empirical measures is bounded by `dist z z'`. -/
theorem dist_uniformW1_le [NeZero N] (z z' : Fin N → EuclideanSpace ℝ (Fin d)) :
    dist (uniformW1 z) (uniformW1 z') ≤ dist z z' :=
  dist_empiricalW1_le z z' _ isWeightVec_uniform

end EmpiricalMeasures

/-! ### 2. Discrete Best Response `ỹ_t^z`, Operator `F̃`, and Equilibrium `Ẽ(x)` -/

section DiscreteEquilibrium

variable {d N : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Finite-dimensional best response `\tilde{y}_t^{\mathbf{z}}(y) = y_t^{\sum_j w_j δ_{z_j}}(y)`
(Eq. 351). -/
def discreteBestResponse {d N : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bestResponse G t (empiricalW1 z w hw) y

/-- Finite-dimensional pushforward operator
`\tilde{F}(\mathbf{z})_j = \tilde{y}_t^{\mathbf{z}}(x_j)` (Eq. 352). -/
def discreteOperator {d N : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x z : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ discreteBestResponse G t w hw z (x j)

@[simp] theorem discreteBestResponse_apply {d N : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    discreteBestResponse G t w hw z y = bestResponse G t (empiricalW1 z w hw) y := rfl

@[simp] theorem discreteOperator_apply {d N : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    discreteOperator G t w hw x z j = bestResponse G t (empiricalW1 z w hw) (x j) := rfl

/-- Coordinatewise difference bound for `discreteOperator`. -/
theorem norm_discreteOperator_sub_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x z z' : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    ‖discreteOperator G t w hw x z j - discreteOperator G t w hw x z' j‖ ≤
      contractionFactor hG t * dist z z' := by
  calc ‖discreteOperator G t w hw x z j - discreteOperator G t w hw x z' j‖
      ≤ contractionFactor hG t * dist (empiricalW1 z w hw) (empiricalW1 z' w hw) :=
        norm_bestResponse_sub_bestResponse_le hG ht_pos ht_lam _ _ (x j)
    _ ≤ contractionFactor hG t * dist z z' :=
        mul_le_mul_of_nonneg_left (dist_empiricalW1_le z z' w hw)
          (contractionFactor_nonneg hG ht_pos ht_lam)

/-- Distance estimate `dist (discreteOperator G t w hw x z) (discreteOperator G t w hw x z') ≤
α(t) * dist z z'`. -/
theorem dist_discreteOperator_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x z z' : Fin N → EuclideanSpace ℝ (Fin d)) :
    dist (discreteOperator G t w hw x z) (discreteOperator G t w hw x z') ≤
      contractionFactor hG t * dist z z' := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg (contractionFactor_nonneg hG ht_pos ht_lam) dist_nonneg)]
  exact fun j ↦ norm_discreteOperator_sub_le hG ht_pos ht_lam w hw x z z' j

/-- `discreteOperator G t w hw x` is a strict contraction on `Fin N → EuclideanSpace ℝ (Fin d)`
when `0 < t` and `t * (λ₁(G) + L₁) < 1` (Section 2.2). -/
theorem contractingWith_discreteOperator (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ContractingWith
      ⟨contractionFactor hG t,
        contractionFactor_nonneg hG ht_pos (time_mul_hypomonotoneConst_lt_one hG ht_pos ht)⟩
      (discreteOperator G t w hw x) := by
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun z z' ↦
    dist_discreteOperator_le hG ht_pos ht_lam w hw x z z'⟩
  change contractionFactor hG t < 1
  exact contractionFactor_lt_one hG ht_pos ht

/-- Discrete equilibrium map `\tilde{E}(\mathbf{x})`, defined as the unique fixed point of
`discreteOperator G t w hw x`. -/
def discreteEquilibriumMap {d N : ℕ} (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ (hG : HasRegularFinalCost G), 0 < t ∧
      t * (hG.hypomonotoneConst + hG.lipConst) < 1 then
    (contractingWith_discreteOperator h.choose h.choose_spec.1 h.choose_spec.2 w hw x).fixedPoint
      (discreteOperator G t w hw x)
  else
    x

/-- `\tilde{E}(\mathbf{x})` is a fixed point of `\tilde{F}`. -/
theorem discreteOperator_discreteEquilibriumMap (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteOperator G t w hw x (discreteEquilibriumMap G t w hw x) =
      discreteEquilibriumMap G t w hw x := by
  unfold discreteEquilibriumMap
  split_ifs with h
  · exact (contractingWith_discreteOperator h.choose h.choose_spec.1
      h.choose_spec.2 w hw x).fixedPoint_isFixedPt
  · exact False.elim (h ⟨hG, ht_pos, ht⟩)

/-- Uniqueness of the discrete equilibrium: any fixed point of `discreteOperator G t w hw x` equals
`discreteEquilibriumMap G t w hw x`. -/
theorem eq_discreteEquilibriumMap_of_isFixedPt (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x z : Fin N → EuclideanSpace ℝ (Fin d))
    (hz : discreteOperator G t w hw x z = z) :
    z = discreteEquilibriumMap G t w hw x := by
  have hcontract := contractingWith_discreteOperator hG ht_pos ht w hw x
  exact hcontract.fixedPoint_unique' hz
    (discreteOperator_discreteEquilibriumMap hG ht_pos ht w hw x)

/-- Exact correspondence between the discrete equilibrium `\tilde{E}(\mathbf{x})` and the
Wasserstein equilibrium `E(∑_j w_j δ_{x_j})` (Eqs. 358–360). -/
theorem empiricalW1_discreteEquilibriumMap_eq_equilibriumMap (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalW1 (discreteEquilibriumMap G t w hw x) w hw =
      equilibriumMap G t (empiricalW1 x w hw) := by
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  refine eq_equilibriumMap_of_isFixedPt hG ht_pos ht (empiricalW1 x w hw) _ ?_
  rw [mfgOperator_empiricalW1 hG ht_pos ht_lam]
  change empiricalW1 (discreteOperator G t w hw x (discreteEquilibriumMap G t w hw x)) w hw =
    empiricalW1 (discreteEquilibriumMap G t w hw x) w hw
  rw [discreteOperator_discreteEquilibriumMap hG ht_pos ht w hw x]

/-- Exact Picard iteration error bound `dist (F̃^[k] x) (Ẽ(x)) ≤ α^k / (1 - α) * dist (F̃ x) x`
(Eq. 376). -/
theorem dist_iterate_discreteOperator_equilibrium_le (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (w : Fin N → ℝ) (hw : IsWeightVec w)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    dist ((discreteOperator G t w hw x)^[k] x) (discreteEquilibriumMap G t w hw x) ≤
      (contractionFactor hG t) ^ k / (1 - contractionFactor hG t) *
        dist (discreteOperator G t w hw x x) x := by
  have hcontract := contractingWith_discreteOperator hG ht_pos ht w hw x
  have hfix : discreteEquilibriumMap G t w hw x =
      hcontract.fixedPoint (discreteOperator G t w hw x) :=
    (eq_discreteEquilibriumMap_of_isFixedPt hG ht_pos ht w hw x _
      hcontract.fixedPoint_isFixedPt).symm
  rw [hfix]
  have h1 := hcontract.apriori_dist_iterate_fixedPoint_le x k
  rw [dist_comm x (discreteOperator G t w hw x x)] at h1
  calc dist ((discreteOperator G t w hw x)^[k] x)
          (hcontract.fixedPoint (discreteOperator G t w hw x))
      ≤ dist (discreteOperator G t w hw x x) x * (contractionFactor hG t) ^ k /
          (1 - contractionFactor hG t) := h1
    _ = (contractionFactor hG t) ^ k / (1 - contractionFactor hG t) *
          dist (discreteOperator G t w hw x x) x := by ring

end DiscreteEquilibrium

/-! ### 3. Inexact Picard Contraction Error Estimate -/

section ApproximateContraction

private lemma sum_Ico_sub_succ {V : Type*} [AddCommGroup V] (z : ℕ → V)
    {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, (z (k + 1) - z k) = z m - z n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
      rw [Finset.sum_Ico_succ_top hnm, ih]
      abel

private lemma sum_Ico_sub_pred (f : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, (f k - f (k + 1)) = f n - f m := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
      rw [Finset.sum_Ico_succ_top hnm, ih]
      ring

private def weightedGeomTail (α : ℝ) (k : ℕ) : ℝ :=
  (k - α * k + 1) * α ^ k / (1 - α) ^ 2

private lemma weightedGeomTail_sub_succ {α : ℝ} (hα : α ≠ 1) (k : ℕ) :
    weightedGeomTail α k - weightedGeomTail α (k + 1) = (k + 1 : ℝ) * α ^ k := by
  have h1 : (1 - α) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hα.symm)
  unfold weightedGeomTail
  push_cast
  field_simp [h1]
  ring

private lemma sum_Ico_succ_mul_pow_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, (k + 1 : ℝ) * α ^ k ≤ weightedGeomTail α n := by
  have htel : ∑ k ∈ Finset.Ico n m, (k + 1 : ℝ) * α ^ k =
      weightedGeomTail α n - weightedGeomTail α m := by
    have hcongr : ∑ k ∈ Finset.Ico n m, (k + 1 : ℝ) * α ^ k =
        ∑ k ∈ Finset.Ico n m, (weightedGeomTail α k - weightedGeomTail α (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ (weightedGeomTail_sub_succ hα1.ne k).symm
    rw [hcongr, sum_Ico_sub_pred (weightedGeomTail α) hnm]
  rw [htel]
  have hm_nonneg : 0 ≤ weightedGeomTail α m := by
    unfold weightedGeomTail
    have hnum : 0 ≤ (m : ℝ) - α * (m : ℝ) + 1 := by
      have : α * (m : ℝ) ≤ 1 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hα1.le (Nat.cast_nonneg m)
      linarith
    exact div_nonneg (mul_nonneg hnum (pow_nonneg hα0 m)) (sq_nonneg _)
  linarith

private lemma sum_Ico_pow_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, α ^ k ≤ α ^ n / (1 - α) := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  have htel : ∀ k : ℕ, α ^ k = α ^ k / (1 - α) - α ^ (k + 1) / (1 - α) := by
    intro k
    field_simp [h1.ne']
    ring
  have hsum : ∑ k ∈ Finset.Ico n m, α ^ k = α ^ n / (1 - α) - α ^ m / (1 - α) := by
    have hcongr : ∑ k ∈ Finset.Ico n m, α ^ k =
        ∑ k ∈ Finset.Ico n m, (α ^ k / (1 - α) - α ^ (k + 1) / (1 - α)) :=
      Finset.sum_congr rfl fun k _ ↦ htel k
    rw [hcongr, sum_Ico_sub_pred (fun k ↦ α ^ k / (1 - α)) hnm]
  rw [hsum]
  have : 0 ≤ α ^ m / (1 - α) := div_nonneg (pow_nonneg hα0 m) h1.le
  linarith

private lemma norm_sub_succ_le_of_approx {V : Type*} [NormedAddCommGroup V]
    {K : ℝ≥0} {F : V → V} (hF : ContractingWith K F)
    {z : ℕ → V} {ε : ℕ → ℝ} (happrox : ∀ k, ‖z (k + 1) - F (z k)‖ ≤ ε k) (k : ℕ) :
    ‖z (k + 2) - z (k + 1)‖ ≤ ε (k + 1) + (K : ℝ) * ‖z (k + 1) - z k‖ + ε k := by
  have htri : z (k + 2) - z (k + 1) =
      (z (k + 2) - F (z (k + 1))) + (F (z (k + 1)) - F (z k)) + (F (z k) - z (k + 1)) := by
    abel
  have hlip : ‖F (z (k + 1)) - F (z k)‖ ≤ (K : ℝ) * ‖z (k + 1) - z k‖ := by
    simpa [dist_eq_norm] using hF.2.dist_le_mul (z (k + 1)) (z k)
  calc ‖z (k + 2) - z (k + 1)‖
      ≤ ‖(z (k + 2) - F (z (k + 1))) + (F (z (k + 1)) - F (z k))‖ +
          ‖F (z k) - z (k + 1)‖ := by
        rw [htri]
        exact norm_add_le _ _
    _ ≤ ‖z (k + 2) - F (z (k + 1))‖ + ‖F (z (k + 1)) - F (z k)‖ +
          ‖z (k + 1) - F (z k)‖ := by
        have hrev : ‖F (z k) - z (k + 1)‖ = ‖z (k + 1) - F (z k)‖ :=
          norm_sub_rev (F (z k)) (z (k + 1))
        rw [hrev]
        exact add_le_add_left
          (norm_add_le (z (k + 2) - F (z (k + 1))) (F (z (k + 1)) - F (z k))) _
    _ ≤ ε (k + 1) + (K : ℝ) * ‖z (k + 1) - z k‖ + ε k := by
        linarith [happrox (k + 1), hlip, happrox k]

private lemma norm_sub_succ_iterated_bound {V : Type*} [NormedAddCommGroup V]
    {K : ℝ≥0} {F : V → V} (hF : ContractingWith K F)
    {z : ℕ → V} {ε : ℕ → ℝ} (happrox : ∀ k, ‖z (k + 1) - F (z k)‖ ≤ ε k) (k : ℕ) :
    ‖z (k + 1) - z k‖ ≤ (K : ℝ) ^ k * ‖z 1 - z 0‖ +
      ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := norm_sub_succ_le_of_approx hF happrox k
      have hsum_split :
          ∑ j ∈ Finset.range (k + 1), (K : ℝ) ^ (k - j) * (ε (j + 1) + ε j) =
            (∑ j ∈ Finset.range k, (K : ℝ) ^ (k - j) * (ε (j + 1) + ε j)) +
              (ε (k + 1) + ε k) := by
        rw [Finset.sum_range_succ]
        simp
      have hmul_sum :
          (K : ℝ) * ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) =
            ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - j) * (ε (j + 1) + ε j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - j = (k - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      calc ‖z (k + 2) - z (k + 1)‖
          ≤ ε (k + 1) + (K : ℝ) * ‖z (k + 1) - z k‖ + ε k := hstep
        _ ≤ ε (k + 1) + (K : ℝ) * ((K : ℝ) ^ k * ‖z 1 - z 0‖ +
              ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j)) + ε k := by
            linarith [mul_le_mul_of_nonneg_left ih K.coe_nonneg]
        _ = (K : ℝ) ^ (k + 1) * ‖z 1 - z 0‖ +
              ((K : ℝ) * ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) +
                (ε (k + 1) + ε k)) := by
            rw [pow_succ']
            ring
        _ = (K : ℝ) ^ (k + 1) * ‖z 1 - z 0‖ +
              ∑ j ∈ Finset.range (k + 1), (K : ℝ) ^ (k - j) * (ε (j + 1) + ε j) := by
            rw [hmul_sum, ← hsum_split]

/-- **Lemma 2.3 — exact version under `ε_k ≤ α^{k+1}`**:
if `F` is a contraction with factor `K < 1` on a complete normed space `V` and
`‖z_{k+1} - F(z_k)‖ ≤ ε_k ≤ K^{k+1}`, then `z_k` converges to the unique fixed point `z` of `F`
with the explicit error estimate
`‖z_k - z‖ ≤ K^k (2(k - K k + 1)/(1 - K)^2 + ‖z_1 - z_0‖/(1 - K))`. -/
theorem tendsto_and_norm_sub_fixedPoint_le_of_approx_succ {V : Type*}
    [NormedAddCommGroup V] [CompleteSpace V] [Nonempty V]
    {K : ℝ≥0} {F : V → V} (hF : ContractingWith K F)
    {z : ℕ → V} {ε : ℕ → ℝ} (happrox : ∀ k, ‖z (k + 1) - F (z k)‖ ≤ ε k)
    (hε : ∀ k, ε k ≤ (K : ℝ) ^ (k + 1)) :
    Tendsto z atTop (𝓝 (hF.fixedPoint F)) ∧
      ∀ k : ℕ, ‖z k - hF.fixedPoint F‖ ≤
        (K : ℝ) ^ k * (2 * ((k : ℝ) - (K : ℝ) * k + 1) / (1 - (K : ℝ)) ^ 2 +
          ‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hK1 : (K : ℝ) < 1 := hF.1
  have h1K : 0 < 1 - (K : ℝ) := sub_pos.mpr hK1
  have hstep_bound : ∀ k : ℕ,
      ‖z (k + 1) - z k‖ ≤ (K : ℝ) ^ k * ‖z 1 - z 0‖ + 2 * ((k + 1 : ℝ) * (K : ℝ) ^ k) := by
    intro k
    have hsum_le : ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) ≤
        2 * ((k + 1 : ℝ) * (K : ℝ) ^ k) := by
      have hterm : ∀ j ∈ Finset.range k,
          (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) ≤ 2 * (K : ℝ) ^ k := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp1 : (k - 1 - j) + (j + 2) = k + 1 := by omega
        have hexp2 : (k - 1 - j) + (j + 1) = k := by omega
        calc (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j)
            ≤ (K : ℝ) ^ (k - 1 - j) * ((K : ℝ) ^ (j + 2) + (K : ℝ) ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left (add_le_add (hε (j + 1)) (hε j)) (pow_nonneg hK0 _)
          _ = (K : ℝ) ^ ((k - 1 - j) + (j + 2)) + (K : ℝ) ^ ((k - 1 - j) + (j + 1)) := by
              rw [mul_add, ← pow_add, ← pow_add]
          _ = (K : ℝ) ^ (k + 1) + (K : ℝ) ^ k := by rw [hexp1, hexp2]
          _ ≤ (K : ℝ) ^ k + (K : ℝ) ^ k :=
              add_le_add_left (pow_le_pow_of_le_one hK0 hK1.le (Nat.le_succ k)) _
          _ = 2 * (K : ℝ) ^ k := by ring
      calc ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j)
          ≤ ∑ _j ∈ Finset.range k, 2 * (K : ℝ) ^ k := Finset.sum_le_sum hterm
        _ = (k : ℝ) * (2 * (K : ℝ) ^ k) := by simp
        _ ≤ ((k : ℝ) + 1) * (2 * (K : ℝ) ^ k) := by
            have : 0 ≤ 2 * (K : ℝ) ^ k := mul_nonneg (by norm_num) (pow_nonneg hK0 k)
            nlinarith
        _ = 2 * ((k + 1 : ℝ) * (K : ℝ) ^ k) := by ring
    linarith [norm_sub_succ_iterated_bound hF happrox k]
  have hdiff_bound : ∀ {n m : ℕ}, n ≤ m →
      ‖z m - z n‖ ≤ (K : ℝ) ^ n * (2 * ((n : ℝ) - (K : ℝ) * n + 1) / (1 - (K : ℝ)) ^ 2 +
        ‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
    intro n m hnm
    have htel_vec : z m - z n = ∑ k ∈ Finset.Ico n m, (z (k + 1) - z k) :=
      (sum_Ico_sub_succ z hnm).symm
    calc ‖z m - z n‖
        ≤ ∑ k ∈ Finset.Ico n m, ‖z (k + 1) - z k‖ := by
          rw [htel_vec]
          exact norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico n m,
            ((K : ℝ) ^ k * ‖z 1 - z 0‖ + 2 * ((k + 1 : ℝ) * (K : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_bound k
      _ = (∑ k ∈ Finset.Ico n m, (K : ℝ) ^ k) * ‖z 1 - z 0‖ +
            2 * ∑ k ∈ Finset.Ico n m, (k + 1 : ℝ) * (K : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((K : ℝ) ^ n / (1 - (K : ℝ))) * ‖z 1 - z 0‖ + 2 * weightedGeomTail (K : ℝ) n := by
          gcongr
          · exact sum_Ico_pow_le hK0 hK1 hnm
          · exact sum_Ico_succ_mul_pow_le hK0 hK1 hnm
      _ = (K : ℝ) ^ n * (2 * ((n : ℝ) - (K : ℝ) * n + 1) / (1 - (K : ℝ)) ^ 2 +
            ‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
          unfold weightedGeomTail
          ring
  have hbound_tendsto : Tendsto (fun n : ℕ ↦
      (K : ℝ) ^ n * (2 * ((n : ℝ) - (K : ℝ) * n + 1) / (1 - (K : ℝ)) ^ 2 +
        ‖z 1 - z 0‖ / (1 - (K : ℝ)))) atTop (𝓝 0) := by
    have hpoly : ∀ n : ℕ,
        (K : ℝ) ^ n * (2 * ((n : ℝ) - (K : ℝ) * n + 1) / (1 - (K : ℝ)) ^ 2 +
          ‖z 1 - z 0‖ / (1 - (K : ℝ))) =
          (2 / (1 - (K : ℝ))) * ((n : ℝ) * (K : ℝ) ^ n) +
            (2 / (1 - (K : ℝ)) ^ 2 + ‖z 1 - z 0‖ / (1 - (K : ℝ))) * (K : ℝ) ^ n := by
      intro n
      have hne : 1 - (K : ℝ) ≠ 0 := h1K.ne'
      field_simp [hne]
      ring
    simp_rw [hpoly]
    have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (K : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hK0 hK1
    have ht2 : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1
    simpa using (ht1.const_mul (2 / (1 - (K : ℝ)))).add
      (ht2.const_mul (2 / (1 - (K : ℝ)) ^ 2 + ‖z 1 - z 0‖ / (1 - (K : ℝ))))
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbound_tendsto δ hδ
    have hpair : ∀ {a b : ℕ}, N ≤ a → a ≤ b → dist (z b) (z a) < δ := by
      intro a b ha hab
      rw [dist_eq_norm]
      have hnonneg : 0 ≤ (K : ℝ) ^ a * (2 * ((a : ℝ) - (K : ℝ) * a + 1) / (1 - (K : ℝ)) ^ 2 +
          ‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
        have h1 : 0 ≤ (a : ℝ) - (K : ℝ) * a + 1 := by
          have : (K : ℝ) * a ≤ 1 * a := mul_le_mul_of_nonneg_right hK1.le (Nat.cast_nonneg a)
          linarith
        exact mul_nonneg (pow_nonneg hK0 a) (add_nonneg
          (div_nonneg (mul_nonneg (by norm_num) h1) (sq_nonneg _))
          (div_nonneg (norm_nonneg _) h1K.le))
      have hlt := hN a ha
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
      exact (hdiff_bound hab).trans_lt hlt
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hpair hn hnm
    · rw [dist_comm]
      exact hpair hm hmn
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfix_lim : F zLim = zLim := by
    have hF_lim : Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F zLim)) :=
      hF.2.continuous.continuousAt.tendsto.comp hzLim
    have hdiff_lim : Tendsto (fun k ↦ z (k + 1) - F (z k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) happrox ?_
      have hpow : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).comp (tendsto_add_atTop_nat 1)
      exact squeeze_zero (fun k ↦ le_trans (norm_nonneg _) (happrox k)) hε hpow
    have hsucc_lim : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 zLim) :=
      hzLim.comp (tendsto_add_atTop_nat 1)
    have hsub_lim : Tendsto (fun k ↦ z (k + 1) - F (z k)) atTop (𝓝 (zLim - F zLim)) :=
      hsucc_lim.sub hF_lim
    exact (sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hdiff_lim)).symm
  have hzLim_eq : zLim = hF.fixedPoint F := hF.fixedPoint_unique' hfix_lim hF.fixedPoint_isFixedPt
  rw [← hzLim_eq]
  refine ⟨hzLim, fun k ↦ ?_⟩
  have hlim_norm : Tendsto (fun m ↦ ‖z m - z k‖) atTop (𝓝 ‖zLim - z k‖) :=
    (hzLim.sub tendsto_const_nhds).norm
  rw [norm_sub_rev]
  exact le_of_tendsto hlim_norm (eventually_atTop.mpr ⟨k, fun _ hkm ↦ hdiff_bound hkm⟩)

/-- **Lemma 2.3 — sharp bound under `ε_k ≤ α^k`**:
under the literal hypothesis `‖z_{k+1} - F(z_k)‖ ≤ ε_k ≤ K^k` of Lemma 2.3, `z_k` converges to
`hF.fixedPoint F` and for all `k ≥ 1`,
`‖z_k - z‖ ≤ K^{k-1} * (4 * (k - K * (k - 1)) / (1 - K)^2) + K^k * (‖z_1 - z_0‖ / (1 - K))`. -/
theorem tendsto_and_norm_sub_fixedPoint_le_of_approx {V : Type*}
    [NormedAddCommGroup V] [CompleteSpace V] [Nonempty V]
    {K : ℝ≥0} {F : V → V} (hF : ContractingWith K F)
    {z : ℕ → V} {ε : ℕ → ℝ} (happrox : ∀ k, ‖z (k + 1) - F (z k)‖ ≤ ε k)
    (hε : ∀ k, ε k ≤ (K : ℝ) ^ k) :
    Tendsto z atTop (𝓝 (hF.fixedPoint F)) ∧
      ∀ k : ℕ, 1 ≤ k → ‖z k - hF.fixedPoint F‖ ≤
        (K : ℝ) ^ (k - 1) * (4 * ((k : ℝ) - (K : ℝ) * ((k : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) +
          (K : ℝ) ^ k * (‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hK1 : (K : ℝ) < 1 := hF.1
  have h1K : 0 < 1 - (K : ℝ) := sub_pos.mpr hK1
  have hstep_bound : ∀ k : ℕ, 1 ≤ k →
      ‖z (k + 1) - z k‖ ≤ (K : ℝ) ^ k * ‖z 1 - z 0‖ +
        4 * (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) := by
    intro k hk1
    have hsum_le : ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) ≤
        4 * (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) := by
      have hterm : ∀ j ∈ Finset.range k,
          (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j) ≤ 2 * (K : ℝ) ^ (k - 1) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp1 : (k - 1 - j) + (j + 1) = k := by omega
        have hexp2 : (k - 1 - j) + j = k - 1 := by omega
        calc (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j)
            ≤ (K : ℝ) ^ (k - 1 - j) * ((K : ℝ) ^ (j + 1) + (K : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left (add_le_add (hε (j + 1)) (hε j)) (pow_nonneg hK0 _)
          _ = (K : ℝ) ^ ((k - 1 - j) + (j + 1)) + (K : ℝ) ^ ((k - 1 - j) + j) := by
              rw [mul_add, ← pow_add, ← pow_add]
          _ = (K : ℝ) ^ k + (K : ℝ) ^ (k - 1) := by rw [hexp1, hexp2]
          _ ≤ (K : ℝ) ^ (k - 1) + (K : ℝ) ^ (k - 1) :=
              add_le_add_left (pow_le_pow_of_le_one hK0 hK1.le (Nat.sub_le k 1)) _
          _ = 2 * (K : ℝ) ^ (k - 1) := by ring
      have hcast_k : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by
        have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
        exact_mod_cast this
      calc ∑ j ∈ Finset.range k, (K : ℝ) ^ (k - 1 - j) * (ε (j + 1) + ε j)
          ≤ ∑ _j ∈ Finset.range k, 2 * (K : ℝ) ^ (k - 1) := Finset.sum_le_sum hterm
        _ = (k : ℝ) * (2 * (K : ℝ) ^ (k - 1)) := by simp
        _ ≤ (k : ℝ) * (4 * (K : ℝ) ^ (k - 1)) := by
            have : 0 ≤ (K : ℝ) ^ (k - 1) := pow_nonneg hK0 _
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
        _ = 4 * (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) := by
            rw [hcast_k]
            ring
    linarith [norm_sub_succ_iterated_bound hF happrox k]
  have hdiff_bound : ∀ {n m : ℕ}, 1 ≤ n → n ≤ m →
      ‖z m - z n‖ ≤
        (K : ℝ) ^ (n - 1) * (4 * ((n : ℝ) - (K : ℝ) * ((n : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) +
          (K : ℝ) ^ n * (‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
    intro n m hn1 hnm
    have htel_vec : z m - z n = ∑ k ∈ Finset.Ico n m, (z (k + 1) - z k) :=
      (sum_Ico_sub_succ z hnm).symm
    have hshift_sum : ∑ k ∈ Finset.Ico n m, (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) ≤
        weightedGeomTail (K : ℝ) (n - 1) := by
      have hIco : Finset.Ico n m = (Finset.Ico (n - 1) (m - 1)).image (· + 1) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image]
        constructor
        · intro hk
          exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨r, hr, rfl⟩
          omega
      have hcongr : ∑ k ∈ Finset.Ico n m, (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) =
          ∑ r ∈ Finset.Ico (n - 1) (m - 1), ((r + 1 : ℝ) * (K : ℝ) ^ r) := by
        rw [hIco, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp
      rw [hcongr]
      exact sum_Ico_succ_mul_pow_le hK0 hK1 (Nat.sub_le_sub_right hnm 1)
    have htail_eq : 4 * weightedGeomTail (K : ℝ) (n - 1) =
        (K : ℝ) ^ (n - 1) * (4 * ((n : ℝ) - (K : ℝ) * ((n : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) := by
      have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      unfold weightedGeomTail
      rw [hcast_n]
      ring
    calc ‖z m - z n‖
        ≤ ∑ k ∈ Finset.Ico n m, ‖z (k + 1) - z k‖ := by
          rw [htel_vec]
          exact norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico n m,
            ((K : ℝ) ^ k * ‖z 1 - z 0‖ +
              4 * (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1))) :=
          Finset.sum_le_sum fun k hk ↦ hstep_bound k (hn1.trans (Finset.mem_Ico.mp hk).1)
      _ = (∑ k ∈ Finset.Ico n m, (K : ℝ) ^ k) * ‖z 1 - z 0‖ +
            4 * ∑ k ∈ Finset.Ico n m, (((k - 1 : ℕ) + 1 : ℝ) * (K : ℝ) ^ (k - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((K : ℝ) ^ n / (1 - (K : ℝ))) * ‖z 1 - z 0‖ + 4 * weightedGeomTail (K : ℝ) (n - 1) := by
          gcongr
          · exact sum_Ico_pow_le hK0 hK1 hnm
      _ = (K : ℝ) ^ (n - 1) * (4 * ((n : ℝ) - (K : ℝ) * ((n : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) +
            (K : ℝ) ^ n * (‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
          rw [htail_eq]
          ring
  have hbound_tendsto : Tendsto (fun n : ℕ ↦
      (K : ℝ) ^ (n - 1) * (4 * ((n : ℝ) - (K : ℝ) * ((n : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) +
        (K : ℝ) ^ n * (‖z 1 - z 0‖ / (1 - (K : ℝ)))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun r : ℕ ↦
        (K : ℝ) ^ r * (4 * (((r + 1 : ℕ) : ℝ) - (K : ℝ) * (r : ℝ)) / (1 - (K : ℝ)) ^ 2) +
          (K : ℝ) ^ (r + 1) * (‖z 1 - z 0‖ / (1 - (K : ℝ)))) atTop (𝓝 0) := by
      have hpoly : ∀ r : ℕ,
          (K : ℝ) ^ r * (4 * (((r + 1 : ℕ) : ℝ) - (K : ℝ) * (r : ℝ)) / (1 - (K : ℝ)) ^ 2) +
            (K : ℝ) ^ (r + 1) * (‖z 1 - z 0‖ / (1 - (K : ℝ))) =
            (4 / (1 - (K : ℝ))) * ((r : ℝ) * (K : ℝ) ^ r) +
              (4 / (1 - (K : ℝ)) ^ 2 + (K : ℝ) * ‖z 1 - z 0‖ / (1 - (K : ℝ))) * (K : ℝ) ^ r := by
        intro r
        have hne : 1 - (K : ℝ) ≠ 0 := h1K.ne'
        push_cast
        rw [pow_succ']
        field_simp [hne]
        ring
      simp_rw [hpoly]
      have ht1 : Tendsto (fun r : ℕ ↦ (r : ℝ) * (K : ℝ) ^ r) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hK0 hK1
      have ht2 : Tendsto (fun r : ℕ ↦ (K : ℝ) ^ r) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1
      simpa using (ht1.const_mul (4 / (1 - (K : ℝ)))).add
        (ht2.const_mul (4 / (1 - (K : ℝ)) ^ 2 + (K : ℝ) * ‖z 1 - z 0‖ / (1 - (K : ℝ))))
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa using hshift
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbound_tendsto δ hδ
    have hpair : ∀ {a b : ℕ}, max N 1 ≤ a → a ≤ b → dist (z b) (z a) < δ := by
      intro a b ha hab
      have ha1 : 1 ≤ a := (le_max_right N 1).trans ha
      have haN : N ≤ a := (le_max_left N 1).trans ha
      rw [dist_eq_norm]
      have hnonneg : 0 ≤
          (K : ℝ) ^ (a - 1) * (4 * ((a : ℝ) - (K : ℝ) * ((a : ℝ) - 1)) / (1 - (K : ℝ)) ^ 2) +
            (K : ℝ) ^ a * (‖z 1 - z 0‖ / (1 - (K : ℝ))) := by
        have hcast_a : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          rw [Nat.cast_sub ha1, Nat.cast_one]
        have h1 : 0 ≤ (a : ℝ) - (K : ℝ) * ((a : ℝ) - 1) := by
          have : (K : ℝ) * ((a - 1 : ℕ) : ℝ) ≤ 1 * ((a - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hK1.le (Nat.cast_nonneg _)
          rw [hcast_a] at this
          linarith
        exact add_nonneg
          (mul_nonneg (pow_nonneg hK0 _) (div_nonneg (mul_nonneg (by norm_num) h1) (sq_nonneg _)))
          (mul_nonneg (pow_nonneg hK0 a) (div_nonneg (norm_nonneg _) h1K.le))
      have hlt := hN a haN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
      exact (hdiff_bound ha1 hab).trans_lt hlt
    refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hpair hn hnm
    · rw [dist_comm]
      exact hpair hm hmn
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfix_lim : F zLim = zLim := by
    have hF_lim : Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F zLim)) :=
      hF.2.continuous.continuousAt.tendsto.comp hzLim
    have hdiff_lim : Tendsto (fun k ↦ z (k + 1) - F (z k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) happrox ?_
      have hpow : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1
      exact squeeze_zero (fun k ↦ le_trans (norm_nonneg _) (happrox k)) hε hpow
    have hsucc_lim : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 zLim) :=
      hzLim.comp (tendsto_add_atTop_nat 1)
    have hsub_lim : Tendsto (fun k ↦ z (k + 1) - F (z k)) atTop (𝓝 (zLim - F zLim)) :=
      hsucc_lim.sub hF_lim
    exact (sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hdiff_lim)).symm
  have hzLim_eq : zLim = hF.fixedPoint F := hF.fixedPoint_unique' hfix_lim hF.fixedPoint_isFixedPt
  rw [← hzLim_eq]
  refine ⟨hzLim, fun k hk1 ↦ ?_⟩
  have hlim_norm : Tendsto (fun m ↦ ‖z m - z k‖) atTop (𝓝 ‖zLim - z k‖) :=
    (hzLim.sub tendsto_const_nhds).norm
  rw [norm_sub_rev]
  exact le_of_tendsto hlim_norm (eventually_atTop.mpr ⟨k, fun _ hkm ↦ hdiff_bound hk1 hkm⟩)

end ApproximateContraction

/-! ### 4. Empirical Approximation of General Equilibria (Lines 340 & 449) -/

section DensityApproximation

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Since uniform empirical measures are dense in `W1Space d` and `equilibriumMap G t` is
Lipschitz continuous in `W₁`, for any `m₀ ∈ W1Space d` and `ε > 0` there exist `N ≥ 1` and
`x : Fin N → EuclideanSpace ℝ (Fin d)` with `dist (uniformW1 x) m₀ < ε` and
`dist (equilibriumMap G t (uniformW1 x)) (equilibriumMap G t m₀) < ε` (Section 2.2). -/
theorem exists_uniformW1_dist_equilibriumMap_lt (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (m₀ : W1Space d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin N → EuclideanSpace ℝ (Fin d)),
      dist (uniformW1 x) m₀ < ε ∧
        dist (equilibriumMap G t (uniformW1 x)) (equilibriumMap G t m₀) < ε := by
  classical
  have hlip := lipschitzWith_equilibriumMap hG ht_pos ht
  set c0 : ℝ := (1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t)
  set L : ℝ := c0 + 2
  have hL0 : 0 ≤ c0 :=
    div_nonneg
      (inv_nonneg.mpr (sub_nonneg.mpr (time_mul_hypomonotoneConst_lt_one hG ht_pos ht).le))
      (sub_nonneg.mpr (contractionFactor_lt_one hG ht_pos ht).le)
  have hL_pos : 0 < L := by
    change 0 < c0 + 2
    exact lt_of_lt_of_le zero_lt_two (le_add_of_nonneg_left hL0)
  have hL_gt_one : 1 < L := by
    change 1 < c0 + 2
    exact lt_of_lt_of_le one_lt_two (le_add_of_nonneg_left hL0)
  set δ : ℝ := ε / L
  have hδ : 0 < δ := div_pos hε hL_pos
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hδ2_ne : ENNReal.ofReal (δ / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ2]
  obtain ⟨s, ν, hν, hnull, -, hle1⟩ := TauCeti.exists_ae_mem_finset_wassersteinEDist_le
    (μ := ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))))
    le_rfl ENNReal.one_ne_top m₀.hasFiniteMoment hδ2_ne
  let e := s.equivFin
  let xFin : Fin s.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (e.symm i).1
  let wFin : Fin s.card → ℝ := fun i ↦ (ν {xFin i}).toReal
  have hν_eq : ν = finiteProbMeasure xFin wFin := by
    have hsum : ν = ∑ a ∈ s, ν {a} • Measure.dirac a := Measure.ae_mem_finset_iff.1 hnull
    rw [hsum, finiteProbMeasure_def]
    have hfin : ∑ a ∈ s, ν {a} • Measure.dirac a =
        ∑ i : Fin s.card, ν {xFin i} • Measure.dirac (xFin i) := by
      rw [← Finset.sum_coe_sort s (fun a ↦ ν {a} • Measure.dirac a), ← e.symm.sum_comp]
    rw [hfin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [wFin, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hwFin : IsWeightVec wFin := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    have huniv : ν Set.univ = 1 := measure_univ
    rw [hν_eq, finiteProbMeasure_apply xFin wFin MeasurableSet.univ] at huniv
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hmeas_ed : Measurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) :=
    measurable_edist
  have hex := exists_uniformProbMeasure_wassersteinEDist_le
    hmeas_ed one_ne_zero ENNReal.one_ne_top xFin hwFin hδ2_ne
  obtain ⟨N, hN_pos, y, -, hle2⟩ := hex
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hed_tot : TauCeti.wassersteinEDist 1
      ((uniformW1 y : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
      ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal δ := by
    rw [coe_measure_uniformW1, TauCeti.wassersteinEDist_comm (hd := hmeas_ed)]
    calc TauCeti.wassersteinEDist 1
          ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (uniformProbMeasure y)
        ≤ TauCeti.wassersteinEDist 1
            ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d))) ν +
            TauCeti.wassersteinEDist 1 ν (uniformProbMeasure y) :=
          TauCeti.wassersteinEDist_triangle (hd := hmeas_ed) le_rfl
            ((m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))
            ν (uniformProbMeasure y)
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
          rw [← hν_eq] at hle2
          exact add_le_add hle1 hle2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hδ2.le hδ2.le]
          ring_nf
  have hdist_y : dist (uniformW1 y) m₀ ≤ δ := by
    rw [TauCeti.WassersteinSpace.dist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_tot).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hδ_lt_ε : δ < ε := div_lt_self hε hL_gt_one
  refine ⟨N, inferInstance, y, lt_of_le_of_lt hdist_y hδ_lt_ε, ?_⟩
  have hc0_lt_L : c0 < L := by
    change c0 < c0 + 2
    exact lt_add_of_pos_right c0 zero_lt_two
  calc dist (equilibriumMap G t (uniformW1 y)) (equilibriumMap G t m₀)
      ≤ c0 * dist (uniformW1 y) m₀ := hlip.dist_le_mul (uniformW1 y) m₀
    _ ≤ c0 * δ := mul_le_mul_of_nonneg_left hdist_y hL0
    _ < L * δ := mul_lt_mul_of_pos_right hc0_lt_L hδ
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

end DensityApproximation

end

end Papers.arxiv_2311_03502
