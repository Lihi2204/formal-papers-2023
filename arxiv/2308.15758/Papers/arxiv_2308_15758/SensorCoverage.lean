module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Van Over, Bowen Li, Edwin K. P.
   Chong, Ali Pezeshki, "An Improved Greedy Curvature Bound in Finite-Horizon String
   Optimization with Application to a Sensor Coverage Problem", arXiv:2308.15758,
   https://arxiv.org/abs/2308.15758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Combinatorics.Matroid.Rank
public import Papers.arxiv_2308_15758.CurvatureBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to the Discrete Multi-Agent Sensor Coverage Problem

Formalizes Section V (`main.tex:461-498`) of Van Over, Li, Chong, and Pezeshki
(`arXiv:2308.15758`), proving that the discrete multi-agent sensor coverage objective `H(S)` is
monotone and submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `TauCeti.IsSubmodular`,
and `IsSetSubmodularOn`), instantiating Theorems 1–2 on the uniform set matroid
`Γ = {S ⊆ Ω^D : |S| ≤ K}` (`Matroid.unifOn`), verifying the `60 × 50` experiment specification,
and providing concrete non-degenerate joint-hypothesis witnesses demonstrating strict improvement
over the Conforti–Cornuéjols greedy curvature bound.

## Main definitions

- `Papers.arxiv_2308_15758.latticeToEuclid`: canonical embedding
  `ℤ × ℤ → EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2308_15758.visibilityRegion`: `V(s) = {x ∈ Ω^D | ‖x - s‖ ≤ δ}` (`main.tex:466`).
- `Papers.arxiv_2308_15758.sensorDetectProb`: single-sensor detection probability
  `p(x, s) = e^{-λ ‖x - s‖} · 1_{x ∈ V(s)}` (`main.tex:466`).
- `Papers.arxiv_2308_15758.multiSensorDetectProb`: independent multi-sensor detection probability
  `p(x, S) = 1 - ∏_{s ∈ S} (1 - p(x, s))` (`main.tex:468`).
- `Papers.arxiv_2308_15758.sensorCoverageObj`: objective function
  `H(S) = ∑_{x ∈ Ω^D} R(x) p(x, S)` (`main.tex:468`, eq. (1) at `main.tex:471`).
- `Papers.arxiv_2308_15758.sensorMatroid`: uniform matroid `Matroid.unifOn (Ω^D : Set (ℤ × ℤ)) K`
  encoding `Γ = {S ⊆ Ω^D : |S| ≤ K}` (`main.tex:471`).
- `Papers.arxiv_2308_15758.rectMissionSpace`, `Papers.arxiv_2308_15758.rectEventMass`: the
  `60 × 50` rectangular mission space and linear event mass `R(x, y) = (x + y) / 110`
  (`main.tex:481`).

## Main results

- `Papers.arxiv_2308_15758.isSubmodular_sensorCoverageObj`: discrete sensor coverage `H` is
  submodular (`main.tex:474`).
- `Papers.arxiv_2308_15758.theorem2_sensorCoverage`,
  `Papers.arxiv_2308_15758.conforti_cornuejols_sensorCoverage`: instantiations of Theorems 2
  and 1 on the discrete sensor coverage problem.
- `Papers.arxiv_2308_15758.exists_sensorCoverage_strict_improvement_witness`: concrete
  non-degenerate sensor coverage instance (`4` lattice points, `K = 2`, `δ = 1`) satisfying all
  hypotheses of `theorem2_sensorCoverage` where `H(G_2) / B = 11 / 12 > 1 / 2 = 1 - α_G (K-1)/K`.
- `Papers.arxiv_2308_15758.exists_uniform_orderDependent_strict_improvement_witness`: concrete
  non-degenerate genuinely order-dependent uniform string matroid instance (`K = 2`, `α = 1 / 3`)
  satisfying all hypotheses of `theorem2_uniform` with `f(G_2) / B_unif = 3 / 4 > 2 / 3`.
-/

public section

namespace Papers.arxiv_2308_15758

/-- Canonical Euclidean embedding of planar lattice points `ℤ × ℤ` into
`EuclideanSpace ℝ (Fin 2)` (`main.tex:466`). -/
@[nolint defsWithUnderscore]
noncomputable def latticeToEuclid (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((p.1 : ℝ)), ((p.2 : ℝ))]

/-- Explicit Euclidean distance formula `‖latticeToEuclid x - latticeToEuclid s‖`. -/
theorem norm_latticeToEuclid_sub (x s : ℤ × ℤ) :
    ‖latticeToEuclid x - latticeToEuclid s‖ =
      Real.sqrt (((x.1 : ℝ) - (s.1 : ℝ)) ^ 2 + ((x.2 : ℝ) - (s.2 : ℝ)) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, latticeToEuclid, Real.norm_eq_abs, sq_abs]
  rfl

/-- Visibility region `V(s) = {x ∈ Ω^D | ‖x - s‖ ≤ δ}` of a sensor placed at `s`
(`main.tex:466`). -/
@[nolint defsWithUnderscore]
noncomputable def visibilityRegion (ΩD : Finset (ℤ × ℤ)) (δ : ℝ) (s : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ΩD.filter (fun x ↦ ‖latticeToEuclid x - latticeToEuclid s‖ ≤ δ)

/-- Membership characterization for `visibilityRegion`. -/
theorem mem_visibilityRegion_iff (ΩD : Finset (ℤ × ℤ)) (δ : ℝ) (s x : ℤ × ℤ) :
    x ∈ visibilityRegion ΩD δ s ↔ x ∈ ΩD ∧ ‖latticeToEuclid x - latticeToEuclid s‖ ≤ δ := by
  classical
  simp [visibilityRegion]

/-- Single-sensor detection probability `p(x, s) = e^{-λ ‖x - s‖} · 1_{x ∈ V(s)}`
(`main.tex:466`). -/
@[nolint defsWithUnderscore]
noncomputable def sensorDetectProb (ΩD : Finset (ℤ × ℤ)) (δ lam : ℝ) (x s : ℤ × ℤ) : ℝ := by
  classical
  exact Real.exp (-lam * ‖latticeToEuclid x - latticeToEuclid s‖) *
    if x ∈ visibilityRegion ΩD δ s then 1 else 0

/-- Inside the visibility region `V(s)`, `p(x, s) = e^{-λ ‖x - s‖}`. -/
theorem sensorDetectProb_of_mem_visibilityRegion {ΩD : Finset (ℤ × ℤ)} {δ lam : ℝ} {x s : ℤ × ℤ}
    (hx : x ∈ visibilityRegion ΩD δ s) :
    sensorDetectProb ΩD δ lam x s = Real.exp (-lam * ‖latticeToEuclid x - latticeToEuclid s‖) := by
  classical
  simp [sensorDetectProb, hx]

/-- Outside the visibility region `V(s)`, `p(x, s) = 0`. -/
theorem sensorDetectProb_of_not_mem_visibilityRegion {ΩD : Finset (ℤ × ℤ)} {δ lam : ℝ}
    {x s : ℤ × ℤ} (hx : x ∉ visibilityRegion ΩD δ s) :
    sensorDetectProb ΩD δ lam x s = 0 := by
  classical
  simp [sensorDetectProb, hx]

/-- Single-sensor detection probability is always nonnegative. -/
theorem sensorDetectProb_nonneg (ΩD : Finset (ℤ × ℤ)) (δ lam : ℝ) (x s : ℤ × ℤ) :
    (0 : ℝ) ≤ sensorDetectProb ΩD δ lam x s := by
  classical
  unfold sensorDetectProb
  split_ifs
  · rw [mul_one]
    exact (Real.exp_pos _).le
  · rw [mul_zero]

/-- For nonnegative decay rate `λ ≥ 0`, the single-sensor detection probability lies in `[0, 1]`. -/
theorem sensorDetectProb_le_one (ΩD : Finset (ℤ × ℤ)) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam)
    (x s : ℤ × ℤ) :
    sensorDetectProb ΩD δ lam x s ≤ 1 := by
  classical
  unfold sensorDetectProb
  split_ifs
  · rw [mul_one, Real.exp_le_one_iff]
    have hnorm : (0 : ℝ) ≤ ‖latticeToEuclid x - latticeToEuclid s‖ := norm_nonneg _
    nlinarith
  · rw [mul_zero]
    norm_num

/-- Multi-sensor detection probability `p(x, S) = 1 - ∏_{s ∈ S} (1 - p(x, s))` assuming independent
sensors (`main.tex:468`). -/
@[nolint defsWithUnderscore]
noncomputable def multiSensorDetectProb (ΩD : Finset (ℤ × ℤ)) (δ lam : ℝ) (x : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : ℝ :=
  1 - ∏ s ∈ S, (1 - sensorDetectProb ΩD δ lam x s)

/-- `p(x, ∅) = 0`. -/
theorem multiSensorDetectProb_empty (ΩD : Finset (ℤ × ℤ)) (δ lam : ℝ) (x : ℤ × ℤ) :
    multiSensorDetectProb ΩD δ lam x ∅ = 0 := by
  simp [multiSensorDetectProb]

/-- Exact marginal gain formula for `p(x, S)` on inserting a new sensor `s ∉ S`:
`p(x, S ∪ {s}) - p(x, S) = p(x, s) · ∏_{t ∈ S} (1 - p(x, t))`. -/
theorem multiSensorDetectProb_insert_sub (ΩD : Finset (ℤ × ℤ)) (δ lam : ℝ) (x : ℤ × ℤ)
    {S : Finset (ℤ × ℤ)} {s : ℤ × ℤ} (hs : s ∉ S) :
    multiSensorDetectProb ΩD δ lam x (insert s S) - multiSensorDetectProb ΩD δ lam x S =
      sensorDetectProb ΩD δ lam x s * ∏ t ∈ S, (1 - sensorDetectProb ΩD δ lam x t) := by
  unfold multiSensorDetectProb
  rw [Finset.prod_insert hs]
  ring

/-- `p(x, S)` is monotone in the sensor placement set `S` when `λ ≥ 0`. -/
theorem monotone_multiSensorDetectProb (ΩD : Finset (ℤ × ℤ)) (δ : ℝ) {lam : ℝ}
    (hlam : (0 : ℝ) ≤ lam) (x : ℤ × ℤ) :
    Monotone (multiSensorDetectProb ΩD δ lam x) := by
  intro A B hAB
  unfold multiSensorDetectProb
  have hprod_le :
      ∏ s ∈ B, (1 - sensorDetectProb ΩD δ lam x s) ≤
        ∏ s ∈ A, (1 - sensorDetectProb ΩD δ lam x s) := by
    rw [← Finset.prod_sdiff hAB]
    have hA_nn : (0 : ℝ) ≤ ∏ s ∈ A, (1 - sensorDetectProb ΩD δ lam x s) :=
      Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (sensorDetectProb_le_one ΩD δ hlam x s)
    have hdiff_le : ∏ s ∈ B \ A, (1 - sensorDetectProb ΩD δ lam x s) ≤ 1 :=
      Finset.prod_le_one₀
        (fun s _ ↦ sub_nonneg.mpr (sensorDetectProb_le_one ΩD δ hlam x s))
        (fun s _ ↦ sub_le_self 1 (sensorDetectProb_nonneg ΩD δ lam x s))
    calc
      (∏ s ∈ B \ A, (1 - sensorDetectProb ΩD δ lam x s)) *
          (∏ s ∈ A, (1 - sensorDetectProb ΩD δ lam x s))
          ≤ 1 * ∏ s ∈ A, (1 - sensorDetectProb ΩD δ lam x s) :=
            mul_le_mul_of_nonneg_right hdiff_le hA_nn
      _ = ∏ s ∈ A, (1 - sensorDetectProb ΩD δ lam x s) := one_mul _
  linarith

/-- `p(x, S)` is submodular in `S` when `λ ≥ 0`. -/
theorem isSubmodular_multiSensorDetectProb (ΩD : Finset (ℤ × ℤ)) (δ : ℝ) {lam : ℝ}
    (hlam : (0 : ℝ) ≤ lam) (x : ℤ × ℤ) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (multiSensorDetectProb ΩD δ lam x) := by
  rw [Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le]
  intro A B s hAB hsB
  have hsA : s ∉ A := fun h ↦ hsB (hAB h)
  change multiSensorDetectProb ΩD δ lam x (insert s B) - multiSensorDetectProb ΩD δ lam x B ≤
    multiSensorDetectProb ΩD δ lam x (insert s A) - multiSensorDetectProb ΩD δ lam x A
  rw [multiSensorDetectProb_insert_sub ΩD δ lam x hsB,
    multiSensorDetectProb_insert_sub ΩD δ lam x hsA]
  refine mul_le_mul_of_nonneg_left ?_ (sensorDetectProb_nonneg ΩD δ lam x s)
  rw [← Finset.prod_sdiff hAB]
  have hA_nn : (0 : ℝ) ≤ ∏ t ∈ A, (1 - sensorDetectProb ΩD δ lam x t) :=
    Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr (sensorDetectProb_le_one ΩD δ hlam x t)
  have hdiff_le : ∏ t ∈ B \ A, (1 - sensorDetectProb ΩD δ lam x t) ≤ 1 :=
    Finset.prod_le_one₀
      (fun t _ ↦ sub_nonneg.mpr (sensorDetectProb_le_one ΩD δ hlam x t))
      (fun t _ ↦ sub_le_self 1 (sensorDetectProb_nonneg ΩD δ lam x t))
  calc
    (∏ t ∈ B \ A, (1 - sensorDetectProb ΩD δ lam x t)) *
        (∏ t ∈ A, (1 - sensorDetectProb ΩD δ lam x t))
        ≤ 1 * ∏ t ∈ A, (1 - sensorDetectProb ΩD δ lam x t) :=
          mul_le_mul_of_nonneg_right hdiff_le hA_nn
    _ = ∏ t ∈ A, (1 - sensorDetectProb ΩD δ lam x t) := one_mul _

/-- Discrete multi-agent sensor coverage objective `H(S) = ∑_{x ∈ Ω^D} R(x) p(x, S)`
(`main.tex:468`, eq. (1) at `main.tex:471`). -/
@[nolint defsWithUnderscore]
noncomputable def sensorCoverageObj (ΩD : Finset (ℤ × ℤ)) (R : ℤ × ℤ → ℝ) (δ lam : ℝ)
    (S : Finset (ℤ × ℤ)) : ℝ :=
  ∑ x ∈ ΩD, R x * multiSensorDetectProb ΩD δ lam x S

/-- `H(∅) = 0`. -/
theorem sensorCoverageObj_empty (ΩD : Finset (ℤ × ℤ)) (R : ℤ × ℤ → ℝ) (δ lam : ℝ) :
    sensorCoverageObj ΩD R δ lam ∅ = 0 := by
  simp [sensorCoverageObj, multiSensorDetectProb_empty]

/-- `H` is monotone when `R(x) ≥ 0` on `Ω^D` and `λ ≥ 0`. -/
theorem monotone_sensorCoverageObj (ΩD : Finset (ℤ × ℤ)) {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam) :
    Monotone (sensorCoverageObj ΩD R δ lam) := by
  intro A B hAB
  unfold sensorCoverageObj
  refine Finset.sum_le_sum fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_left (monotone_multiSensorDetectProb ΩD δ hlam x hAB) (hR x hx)

/-- Section V claim (`main.tex:474`): the discrete sensor coverage objective `H(S)` is submodular
(`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) whenever `R(x) ≥ 0` on `Ω^D` and `λ ≥ 0`. -/
theorem isSubmodular_sensorCoverageObj (ΩD : Finset (ℤ × ℤ)) {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (sensorCoverageObj ΩD R δ lam) := by
  rw [Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le]
  intro A B s hAB hsB
  have hsub_x : ∀ x ∈ ΩD,
      Cslib.Algorithms.Lean.Submodular.marginalGain (multiSensorDetectProb ΩD δ lam x) B s ≤
        Cslib.Algorithms.Lean.Submodular.marginalGain (multiSensorDetectProb ΩD δ lam x) A s :=
    fun x _ ↦ (isSubmodular_multiSensorDetectProb ΩD δ hlam x).marginalGain_le s hAB hsB
  change ∑ x ∈ ΩD, R x * multiSensorDetectProb ΩD δ lam x (insert s B) -
      ∑ x ∈ ΩD, R x * multiSensorDetectProb ΩD δ lam x B ≤
    ∑ x ∈ ΩD, R x * multiSensorDetectProb ΩD δ lam x (insert s A) -
      ∑ x ∈ ΩD, R x * multiSensorDetectProb ΩD δ lam x A
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hsub_x x hx) (hR x hx)

/-- `H` is also `TauCeti.IsSubmodular` on the lattice `Finset (ℤ × ℤ)`. -/
theorem isTauCetiSubmodular_sensorCoverageObj (ΩD : Finset (ℤ × ℤ)) {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam) :
    TauCeti.IsSubmodular (sensorCoverageObj ΩD R δ lam) := by
  rw [TauCeti.isSubmodular_def]
  exact isSubmodular_sensorCoverageObj ΩD hR δ hlam

/-- The uniform set matroid `Γ = {S ⊆ Ω^D : |S| ≤ K}` for placing at most `K` sensors on the
discrete mission space `Ω^D` (eq. (1), `main.tex:471`), reusing `Matroid.unifOn` from
`PaperLib.Combinatorics.Matroid.Rank`. -/
@[nolint defsWithUnderscore]
noncomputable def sensorMatroid (ΩD : Finset (ℤ × ℤ)) (K : ℕ) : Matroid (ℤ × ℤ) :=
  Matroid.unifOn (ΩD : Set (ℤ × ℤ)) K

/-- Independence in `sensorMatroid ΩD K` matches `Γ = {S ⊆ Ω^D : |S| ≤ K}` verbatim. -/
theorem sensorMatroid_indep_iff (ΩD : Finset (ℤ × ℤ)) (K : ℕ) (S : Finset (ℤ × ℤ)) :
    (sensorMatroid ΩD K).Indep (S : Set (ℤ × ℤ)) ↔ S ⊆ ΩD ∧ S.card ≤ K := by
  rw [sensorMatroid, Matroid.unifOn_indep_iff, Finset.coe_subset,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- When `K ≤ |Ω^D|`, `sensorMatroid ΩD K` has exact rank `K`. -/
theorem sensorMatroid_eRank_eq {ΩD : Finset (ℤ × ℤ)} {K : ℕ} (hK : K ≤ ΩD.card) :
    (sensorMatroid ΩD K).eRank = K := by
  rw [sensorMatroid, Matroid.unifOn_eRank_eq, Set.encard_coe_eq_coe_finsetCard]
  exact min_eq_right (Nat.cast_le.mpr hK)

/-- Set-level sensor coverage objective lifted to `Set (ℤ × ℤ) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def sensorCoverageSetObj (ΩD : Finset (ℤ × ℤ)) (R : ℤ × ℤ → ℝ) (δ lam : ℝ) :
    Set (ℤ × ℤ) → ℝ :=
  liftFinsetFun (sensorCoverageObj ΩD R δ lam)

/-- `sensorCoverageSetObj` agrees with `sensorCoverageObj` on every `Finset (ℤ × ℤ)`. -/
theorem sensorCoverageSetObj_coe (ΩD : Finset (ℤ × ℤ)) (R : ℤ × ℤ → ℝ) (δ lam : ℝ)
    (S : Finset (ℤ × ℤ)) :
    sensorCoverageSetObj ΩD R δ lam (S : Set (ℤ × ℤ)) = sensorCoverageObj ΩD R δ lam S :=
  liftFinsetFun_coe _ S

/-- `sensorCoverageSetObj` is set submodular on `sensorMatroid ΩD K`. -/
theorem isSetSubmodularOn_sensorCoverage (ΩD : Finset (ℤ × ℤ)) {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam) (K : ℕ) :
    IsSetSubmodularOn (sensorCoverageSetObj ΩD R δ lam) (sensorMatroid ΩD K) := by
  have : (sensorMatroid ΩD K).RankFinite := by
    unfold sensorMatroid
    infer_instance
  exact isSetSubmodularOn_liftFinsetFun (monotone_sensorCoverageObj ΩD hR δ hlam)
    (isSubmodular_sensorCoverageObj ΩD hR δ hlam)

/-- Full instantiation of Theorem 2 (`main.tex:397-419`, Section V at `main.tex:461-490`) for the
discrete multi-agent sensor coverage problem on `Γ = {S ⊆ Ω^D : |S| ≤ K}`. -/
theorem theorem2_sensorCoverage {ΩD : Finset (ℤ × ℤ)} {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam)
    {K : ℕ} (hKpos : 0 < K) (hKcard : K ≤ ΩD.card)
    {G r O : List (ℤ × ℤ)}
    (hG : IsGreedyString (stringMatroidOfMatroid (sensorMatroid ΩD K))
      (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K)
    (hr : IsTopSingletons (stringMatroidOfMatroid (sensorMatroid ΩD K))
      (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K)
    (hO : O ∈ stringMatroidOfMatroid (sensorMatroid ΩD K))
    (hOpos : (0 : ℝ) < stringExtension (sensorCoverageSetObj ΩD R δ lam) O) :
    stringExtension (sensorCoverageSetObj ΩD R δ lam) G /
        stringExtension (sensorCoverageSetObj ΩD R δ lam) O ≥
      stringExtension (sensorCoverageSetObj ΩD R δ lam) G /
        combinedUpperBoundB (stringMatroidOfMatroid (sensorMatroid ΩD K))
          (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K ∧
      stringExtension (sensorCoverageSetObj ΩD R δ lam) G /
        combinedUpperBoundB (stringMatroidOfMatroid (sensorMatroid ΩD K))
          (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K ≥
        1 / (K : ℝ) +
          minAlpha (stringMatroidOfMatroid (sensorMatroid ΩD K))
            (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) +
          minAlpha (stringMatroidOfMatroid (sensorMatroid ΩD K))
            (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature (stringMatroidOfMatroid (sensorMatroid ΩD K))
          (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hf0 : sensorCoverageSetObj ΩD R δ lam ∅ = 0 := by
    rw [show (∅ : Set (ℤ × ℤ)) = ((∅ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) by simp,
      sensorCoverageSetObj_coe, sensorCoverageObj_empty]
  exact theorem2_setMatroid (sensorMatroid_eRank_eq hKcard) hKpos
    (isSetSubmodularOn_sensorCoverage ΩD hR δ hlam K) hf0 hG hr hO hOpos

/-- Instantiation of Theorem 1 (`main.tex:311-316`, Conforti–Cornuéjols 1984) for the discrete
multi-agent sensor coverage problem on `Γ = {S ⊆ Ω^D : |S| ≤ K}`. -/
theorem conforti_cornuejols_sensorCoverage {ΩD : Finset (ℤ × ℤ)} {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam)
    {K : ℕ} (hKpos : 0 < K) (hKcard : K ≤ ΩD.card)
    {G O : List (ℤ × ℤ)}
    (hG : IsGreedyString (stringMatroidOfMatroid (sensorMatroid ΩD K))
      (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K)
    (hO : O ∈ stringMatroidOfMatroid (sensorMatroid ΩD K))
    (hOpos : (0 : ℝ) < stringExtension (sensorCoverageSetObj ΩD R δ lam) O) :
    stringExtension (sensorCoverageSetObj ΩD R δ lam) G /
        stringExtension (sensorCoverageSetObj ΩD R δ lam) O ≥
      1 - greedyCurvature (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hf0 : sensorCoverageSetObj ΩD R δ lam ∅ = 0 := by
    rw [show (∅ : Set (ℤ × ℤ)) = ((∅ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) by simp,
      sensorCoverageSetObj_coe, sensorCoverageObj_empty]
  exact conforti_cornuejols_bound_setMatroid (sensorMatroid_eRank_eq hKcard) hKpos
    (isSetSubmodularOn_sensorCoverage ΩD hR δ hlam K) hf0 hG hO hOpos

/-- Existence of a greedy placement `G`, optimal placement `O`, and top-`K` singleton sequence `r`
for every discrete sensor coverage instance with `K ≤ |Ω^D|`. -/
theorem exists_greedy_optimal_topSingletons_sensorCoverage {ΩD : Finset (ℤ × ℤ)} {R : ℤ × ℤ → ℝ}
    (hR : ∀ x ∈ ΩD, (0 : ℝ) ≤ R x) (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam)
    {K : ℕ} (hKcard : K ≤ ΩD.card) :
    ∃ (G O r : List (ℤ × ℤ)),
      IsGreedyString (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K ∧
      IsOptimalString (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) O ∧
      O.length = K ∧
      IsTopSingletons (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K := by
  have hrank := sensorMatroid_eRank_eq hKcard
  have hX := isFiniteRankStringMatroid_ofMatroid (sensorMatroid ΩD K) hrank
  have hEfin : (sensorMatroid ΩD K).E.Finite := by
    rw [sensorMatroid, Matroid.unifOn_ground]
    exact ΩD.finite_toSet
  have hfin : (stringMatroidOfMatroid (sensorMatroid ΩD K)).Finite :=
    finite_stringMatroidOfMatroid hrank hEfin
  have hsub := isStringSubmodularOn_stringExtension
    (isSetSubmodularOn_sensorCoverage ΩD hR δ hlam K)
  obtain ⟨G, hG⟩ := exists_greedyString_of_finite hX hfin _
  obtain ⟨O, hO, hOlen⟩ := exists_optimalString_of_length_of_finite hX hfin hsub.forwardMonotone
  obtain ⟨r, hr⟩ := exists_isTopSingletons_setMatroid hrank hEfin hG
  exact ⟨G, O, r, hG, hO, hOlen, hr⟩

/-- Rectangular planar lattice mission space `[0, xMax] × [0, yMax]` of Section V (`main.tex:481`,
specialized to `xMax = 60`, `yMax = 50`). -/
@[nolint defsWithUnderscore]
def rectMissionSpace (xMax yMax : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) xMax) ×ˢ (Finset.Icc (0 : ℤ) yMax)

/-- Linear event mass function `R(x, y) = (x + y) / (xMax + yMax)` of Section V (`main.tex:481`). -/
@[nolint defsWithUnderscore]
noncomputable def rectEventMass (xMax yMax : ℤ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ)) / ((xMax : ℝ) + (yMax : ℝ))

/-- `rectEventMass xMax yMax` is nonnegative on `rectMissionSpace xMax yMax` whenever
`0 ≤ xMax` and `0 ≤ yMax`. -/
theorem rectEventMass_nonneg {xMax yMax : ℤ} (hx : 0 ≤ xMax) (hy : 0 ≤ yMax)
    (p : ℤ × ℤ) (hp : p ∈ rectMissionSpace xMax yMax) :
    (0 : ℝ) ≤ rectEventMass xMax yMax p := by
  rw [rectMissionSpace, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  rw [rectEventMass]
  have h1 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1.1
  have h2 : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2.1
  have h3 : (0 : ℝ) ≤ (xMax : ℝ) := by exact_mod_cast hx
  have h4 : (0 : ℝ) ≤ (yMax : ℝ) := by exact_mod_cast hy
  exact div_nonneg (add_nonneg h1 h2) (add_nonneg h3 h4)

/-- Cardinality of `rectMissionSpace xMax yMax`. -/
theorem card_rectMissionSpace (xMax yMax : ℤ) :
    (rectMissionSpace xMax yMax).card = (xMax + 1).toNat * (yMax + 1).toNat := by
  rw [rectMissionSpace, Finset.card_product, Int.card_Icc, Int.card_Icc]
  simp

/-- The `60 × 50` rectangular mission space has at least `K = 10` lattice points
(`main.tex:481`). -/
theorem ten_le_card_rectMissionSpace : 10 ≤ (rectMissionSpace 60 50).card := by
  rw [card_rectMissionSpace]
  norm_num

/-- Submodularity of the sensor coverage objective on the `60 × 50` experiment grid
(`main.tex:481`). -/
theorem isSubmodular_sensorCoverageObj_rect (δ : ℝ) {lam : ℝ} (hlam : (0 : ℝ) ≤ lam) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular
      (sensorCoverageObj (rectMissionSpace 60 50) (rectEventMass 60 50) δ lam) :=
  isSubmodular_sensorCoverageObj (rectMissionSpace 60 50)
    (rectEventMass_nonneg (by omega) (by omega)) δ hlam

section NonVacuityAndStrictImprovementWitnesses

/-- Concrete 4-point lattice mission space `{(0,0), (1,0), (2,0), (4,0)}` used for the
non-vacuity and strict-improvement sensor coverage witness. -/
private def witnessGrid : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (2, 0), (4, 0)}

/-- Concrete nonnegative event mass on `witnessGrid`:
`R(0,0) = 2`, `R(1,0) = 3`, `R(2,0) = 2`, `R(4,0) = 4`. -/
private def witnessMass (p : ℤ × ℤ) : ℝ :=
  if p = (0, 0) then 2
  else if p = (1, 0) then 3
  else if p = (2, 0) then 2
  else if p = (4, 0) then 4
  else 0

private theorem witnessMass_nonneg (p : ℤ × ℤ) (_ : p ∈ witnessGrid) : (0 : ℝ) ≤ witnessMass p := by
  unfold witnessMass
  split_ifs <;> norm_num

private theorem witnessDist_le_one_iff (x s : ℤ × ℤ) :
    ‖latticeToEuclid x - latticeToEuclid s‖ ≤ 1 ↔
      ((x.1 : ℝ) - (s.1 : ℝ)) ^ 2 + ((x.2 : ℝ) - (s.2 : ℝ)) ^ 2 ≤ 1 := by
  rw [norm_latticeToEuclid_sub]
  have hnn : (0 : ℝ) ≤ ((x.1 : ℝ) - (s.1 : ℝ)) ^ 2 + ((x.2 : ℝ) - (s.2 : ℝ)) ^ 2 := by positivity
  constructor
  · intro h
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
    rw [Real.mul_self_sqrt hnn] at hsq
    linarith
  · intro h
    calc
      Real.sqrt (((x.1 : ℝ) - (s.1 : ℝ)) ^ 2 + ((x.2 : ℝ) - (s.2 : ℝ)) ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one

private theorem witnessProb_eq (x s : ℤ × ℤ) (hx : x ∈ witnessGrid) :
    sensorDetectProb witnessGrid 1 0 x s =
      if ((x.1 : ℝ) - (s.1 : ℝ)) ^ 2 + ((x.2 : ℝ) - (s.2 : ℝ)) ^ 2 ≤ 1 then 1 else 0 := by
  classical
  simp only [sensorDetectProb, neg_zero, zero_mul, Real.exp_zero, one_mul,
    mem_visibilityRegion_iff, hx, true_and, witnessDist_le_one_iff]

private theorem witnessObj_eval (S : Finset (ℤ × ℤ)) :
    sensorCoverageObj witnessGrid witnessMass 1 0 S =
      2 * (1 - ∏ s ∈ S, (1 - sensorDetectProb witnessGrid 1 0 (0, 0) s)) +
      3 * (1 - ∏ s ∈ S, (1 - sensorDetectProb witnessGrid 1 0 (1, 0) s)) +
      2 * (1 - ∏ s ∈ S, (1 - sensorDetectProb witnessGrid 1 0 (2, 0) s)) +
      4 * (1 - ∏ s ∈ S, (1 - sensorDetectProb witnessGrid 1 0 (4, 0) s)) := by
  unfold sensorCoverageObj multiSensorDetectProb
  have hsum :
      ∀ g : ℤ × ℤ → ℝ,
        ∑ x ∈ witnessGrid, g x = g (0, 0) + g (1, 0) + g (2, 0) + g (4, 0) := by
    intro g
    rw [witnessGrid, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  simp only [witnessMass, Prod.mk.injEq]
  norm_num

private theorem witnessProb_at (x s : ℤ × ℤ) (hx : x ∈ witnessGrid) (hs : s ∈ witnessGrid) :
    sensorDetectProb witnessGrid 1 0 x s =
      if (x = (0, 0) ∧ (s = (0, 0) ∨ s = (1, 0))) ∨
         (x = (1, 0) ∧ (s = (0, 0) ∨ s = (1, 0) ∨ s = (2, 0))) ∨
         (x = (2, 0) ∧ (s = (1, 0) ∨ s = (2, 0))) ∨
         (x = (4, 0) ∧ s = (4, 0)) then 1 else 0 := by
  rw [witnessProb_eq x s hx]
  simp only [witnessGrid, Finset.mem_insert, Finset.mem_singleton] at hx hs
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq] <;> norm_num

/-- Joint non-vacuity and strict-improvement witness for `theorem2_sensorCoverage` and
`theorem2_setMatroid`: on a concrete 4-point planar lattice mission space with `K = 2`, `δ = 1`,
`λ = 0`, we have `G_2 = O_2 = [(1, 0), (4, 0)]`, `H(G_2) = H(O_2) = 11`, `α = 0`, `r = [(1, 0),
(0, 0)]`, `R = B = 12`, so the improved lower bound `H(G_2) / B = 11 / 12` strictly dominates the
Conforti–Cornuéjols greedy curvature bound `1 - α_G (K - 1) / K = 1 / 2`. -/
theorem exists_sensorCoverage_strict_improvement_witness :
    ∃ (ΩD : Finset (ℤ × ℤ)) (R : ℤ × ℤ → ℝ) (δ lam : ℝ) (K : ℕ) (G O r : List (ℤ × ℤ)),
      (∀ x ∈ ΩD, (0 : ℝ) ≤ R x) ∧
      (0 : ℝ) ≤ lam ∧
      0 < K ∧ K ≤ ΩD.card ∧
      IsGreedyString (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K ∧
      IsOptimalString (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) O ∧
      IsTopSingletons (stringMatroidOfMatroid (sensorMatroid ΩD K))
        (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K ∧
      (0 : ℝ) < stringExtension (sensorCoverageSetObj ΩD R δ lam) O ∧
      stringExtension (sensorCoverageSetObj ΩD R δ lam) G /
          combinedUpperBoundB (stringMatroidOfMatroid (sensorMatroid ΩD K))
            (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G r K >
        1 - greedyCurvature (stringMatroidOfMatroid (sensorMatroid ΩD K))
          (stringExtension (sensorCoverageSetObj ΩD R δ lam)) G K * ((K : ℝ) - 1) / (K : ℝ) := by
  let ΩD := witnessGrid
  let R := witnessMass
  let M := sensorMatroid ΩD 2
  let X := stringMatroidOfMatroid M
  let H := sensorCoverageObj ΩD R 1 0
  let f := stringExtension (sensorCoverageSetObj ΩD R 1 0)
  let G : List (ℤ × ℤ) := [(1, 0), (4, 0)]
  let r : List (ℤ × ℤ) := [(1, 0), (0, 0)]
  have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈ ΩD := by simp [ΩD, witnessGrid]
  have hmem1 : ((1 : ℤ), (0 : ℤ)) ∈ ΩD := by simp [ΩD, witnessGrid]
  have hmem2 : ((2 : ℤ), (0 : ℤ)) ∈ ΩD := by simp [ΩD, witnessGrid]
  have hmem4 : ((4 : ℤ), (0 : ℤ)) ∈ ΩD := by simp [ΩD, witnessGrid]
  have hf_coe : ∀ A : List (ℤ × ℤ), f A = H A.toFinset := by
    intro A
    have hset : stringToSet A = (A.toFinset : Set (ℤ × ℤ)) := by
      ext x; simp [mem_stringToSet_iff]
    dsimp only [f]
    rw [stringExtension_eq, hset, sensorCoverageSetObj_coe]
  have hf0 : f [] = 0 := by rw [hf_coe]; simpa using sensorCoverageObj_empty ΩD R 1 0
  have hH_s0 : H {(0, 0)} = 5 := by
    rw [show H {(0, 0)} = sensorCoverageObj witnessGrid witnessMass 1 0 {(0, 0)} from rfl,
      witnessObj_eval]
    simp only [Finset.prod_singleton, witnessProb_at _ _ hmem0 hmem0,
      witnessProb_at _ _ hmem1 hmem0, witnessProb_at _ _ hmem2 hmem0,
      witnessProb_at _ _ hmem4 hmem0, Prod.mk.injEq]
    norm_num
  have hH_s1 : H {(1, 0)} = 7 := by
    rw [show H {(1, 0)} = sensorCoverageObj witnessGrid witnessMass 1 0 {(1, 0)} from rfl,
      witnessObj_eval]
    simp only [Finset.prod_singleton, witnessProb_at _ _ hmem0 hmem1,
      witnessProb_at _ _ hmem1 hmem1, witnessProb_at _ _ hmem2 hmem1,
      witnessProb_at _ _ hmem4 hmem1, Prod.mk.injEq]
    norm_num
  have hH_s2 : H {(2, 0)} = 5 := by
    rw [show H {(2, 0)} = sensorCoverageObj witnessGrid witnessMass 1 0 {(2, 0)} from rfl,
      witnessObj_eval]
    simp only [Finset.prod_singleton, witnessProb_at _ _ hmem0 hmem2,
      witnessProb_at _ _ hmem1 hmem2, witnessProb_at _ _ hmem2 hmem2,
      witnessProb_at _ _ hmem4 hmem2, Prod.mk.injEq]
    norm_num
  have hH_s4 : H {(4, 0)} = 4 := by
    rw [show H {(4, 0)} = sensorCoverageObj witnessGrid witnessMass 1 0 {(4, 0)} from rfl,
      witnessObj_eval]
    simp only [Finset.prod_singleton, witnessProb_at _ _ hmem0 hmem4,
      witnessProb_at _ _ hmem1 hmem4, witnessProb_at _ _ hmem2 hmem4,
      witnessProb_at _ _ hmem4 hmem4, Prod.mk.injEq]
    norm_num
  have hH_14 : H {(1, 0), (4, 0)} = 11 := by
    rw [show H {(1, 0), (4, 0)} =
      sensorCoverageObj witnessGrid witnessMass 1 0 {(1, 0), (4, 0)} from rfl, witnessObj_eval]
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ (4, 0) := by decide
    simp only [Finset.prod_pair hne, witnessProb_at _ _ hmem0 hmem1,
      witnessProb_at _ _ hmem1 hmem1, witnessProb_at _ _ hmem2 hmem1,
      witnessProb_at _ _ hmem4 hmem1, witnessProb_at _ _ hmem0 hmem4,
      witnessProb_at _ _ hmem1 hmem4, witnessProb_at _ _ hmem2 hmem4,
      witnessProb_at _ _ hmem4 hmem4, Prod.mk.injEq]
    norm_num
  have hH_10 : H {(1, 0), (0, 0)} = 7 := by
    rw [show H {(1, 0), (0, 0)} =
      sensorCoverageObj witnessGrid witnessMass 1 0 {(1, 0), (0, 0)} from rfl, witnessObj_eval]
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
    simp only [Finset.prod_pair hne, witnessProb_at _ _ hmem0 hmem1,
      witnessProb_at _ _ hmem1 hmem1, witnessProb_at _ _ hmem2 hmem1,
      witnessProb_at _ _ hmem4 hmem1, witnessProb_at _ _ hmem0 hmem0,
      witnessProb_at _ _ hmem1 hmem0, witnessProb_at _ _ hmem2 hmem0,
      witnessProb_at _ _ hmem4 hmem0, Prod.mk.injEq]
    norm_num
  have hH_12 : H {(1, 0), (2, 0)} = 7 := by
    rw [show H {(1, 0), (2, 0)} =
      sensorCoverageObj witnessGrid witnessMass 1 0 {(1, 0), (2, 0)} from rfl, witnessObj_eval]
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ (2, 0) := by decide
    simp only [Finset.prod_pair hne, witnessProb_at _ _ hmem0 hmem1,
      witnessProb_at _ _ hmem1 hmem1, witnessProb_at _ _ hmem2 hmem1,
      witnessProb_at _ _ hmem4 hmem1, witnessProb_at _ _ hmem0 hmem2,
      witnessProb_at _ _ hmem1 hmem2, witnessProb_at _ _ hmem2 hmem2,
      witnessProb_at _ _ hmem4 hmem2, Prod.mk.injEq]
    norm_num
  have hH_le_11 : ∀ S : Finset (ℤ × ℤ), H S ≤ 11 := by
    intro S
    rw [show H S = sensorCoverageObj witnessGrid witnessMass 1 0 S from rfl, witnessObj_eval]
    have hp : ∀ x, (0 : ℝ) ≤ ∏ s ∈ S, (1 - sensorDetectProb witnessGrid 1 0 x s) := fun x ↦
      Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (sensorDetectProb_le_one witnessGrid 1 le_rfl x s)
    have h0 := hp (0, 0)
    have h1 := hp (1, 0)
    have h2 := hp (2, 0)
    have h4 := hp (4, 0)
    linarith
  have hcard : 2 ≤ ΩD.card := by decide
  have hGmem : G ∈ X := by
    rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff]
    refine ⟨by decide, ?_⟩
    have hset : stringToSet G = (({(1, 0), (4, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      ext x; simp [G, mem_stringToSet_iff]
    rw [hset, sensorMatroid_indep_iff]
    decide
  have hfG : f G = 11 := by
    rw [hf_coe]
    have hto : G.toFinset = {(1, 0), (4, 0)} := by decide
    rw [hto, hH_14]
  have hOpt : IsOptimalString X f G := ⟨hGmem, fun A _ ↦ by rw [hf_coe, hfG]; exact hH_le_11 _⟩
  have hsing_iff : ∀ a : ℤ × ℤ, [a] ∈ X ↔ a ∈ ΩD := by
    intro a
    rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff]
    have hset : stringToSet [a] = (({a} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      ext x; simp [mem_stringToSet_iff]
    rw [hset, sensorMatroid_indep_iff]
    simp
  have hGreedy : IsGreedyString X f G 2 := by
    refine ⟨hGmem, rfl, fun i a ha ↦ ?_⟩
    fin_cases i
    · have haΩ : a ∈ ΩD := (hsing_iff a).mp (by simpa [isFeasible_iff] using ha)
      have hLHS : f ([] ++ [a]) = H {a} := by rw [hf_coe]; simp
      have hRHS : f ([] ++ [(1, 0)]) = H {(1, 0)} := by rw [hf_coe]; simp
      change f ([] ++ [a]) ≤ f ([] ++ [(1, 0)])
      rw [hLHS, hRHS, hH_s1]
      simp only [ΩD, witnessGrid, Finset.mem_insert, Finset.mem_singleton] at haΩ
      rcases haΩ with rfl | rfl | rfl | rfl <;> linarith [hH_s0, hH_s1, hH_s2, hH_s4]
    · have htake : G.take 1 = [(1, 0)] := rfl
      have htake_mem : G.take 1 ∈ X :=
        (isFiniteRankStringMatroid_ofMatroid M (sensorMatroid_eRank_eq hcard)).take_mem hGmem 1
      have ha_feas := (isFeasible_stringMatroidOfMatroid_iff htake_mem a).mp ha
      have ha_ne1 : a ≠ (1, 0) := by
        intro heq; exact ha_feas.1 (by simp [htake, heq])
      have haΩ : a ∈ ΩD := by
        have hsub := ha_feas.2.subset_ground (Set.mem_insert a _)
        simpa [M, sensorMatroid, Matroid.unifOn_ground] using hsub
      change f ([(1, 0)] ++ [a]) ≤ f ([(1, 0)] ++ [(4, 0)])
      have hRHS : f ([(1, 0)] ++ [(4, 0)]) = 11 := hfG
      rw [hRHS, hf_coe]
      exact hH_le_11 _
  have hr : IsTopSingletons X f G r 2 := by
    refine ⟨rfl, by decide, fun a ha ↦ (hsing_iff a).mpr (by
      simp only [r, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption), fun _ _ ↦ rfl, fun i a ha hatake ↦ ?_⟩
    have haΩ : a ∈ ΩD := (hsing_iff a).mp ha
    fin_cases i
    · change discreteDeriv f [] a ≤ discreteDeriv f [] (1, 0)
      rw [discreteDeriv_nil hf0, discreteDeriv_nil hf0, hf_coe, hf_coe]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      simp only [ΩD, witnessGrid, Finset.mem_insert, Finset.mem_singleton] at haΩ
      rcases haΩ with rfl | rfl | rfl | rfl <;> linarith [hH_s0, hH_s1, hH_s2, hH_s4]
    · have hne1 : a ≠ (1, 0) := by
        intro heq; apply hatake; simp [r, heq]
      change discreteDeriv f [] a ≤ discreteDeriv f [] (0, 0)
      rw [discreteDeriv_nil hf0, discreteDeriv_nil hf0, hf_coe, hf_coe]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      simp only [ΩD, witnessGrid, Finset.mem_insert, Finset.mem_singleton] at haΩ
      rcases haΩ with rfl | rfl | rfl | rfl
      · linarith [hH_s0]
      · exact (hne1 rfl).elim
      · linarith [hH_s0, hH_s2]
      · linarith [hH_s0, hH_s4]
  have hα_le_zero : minAlpha X f G 2 ≤ 0 := by
    have hα1_le : stageAlpha X f G 1 ≤ 0 := by
      have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ feasiblePosActions X f G 1 := by
        rw [mem_feasiblePosActions_iff]
        refine ⟨(hsing_iff _).mpr hmem0, ?_, ?_⟩
        · rw [discreteDeriv_nil hf0, hf_coe]
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          linarith [hH_s0]
        · rw [isFeasible_iff]
          change ([(1, 0), (0, 0)] : List (ℤ × ℤ)) ∈ X
          rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff]
          refine ⟨by decide, ?_⟩
          have hset : stringToSet ([(1, 0), (0, 0)] : List (ℤ × ℤ)) =
              (({(1, 0), (0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
            ext x; simp [mem_stringToSet_iff]
          rw [hset, sensorMatroid_indep_iff]
          decide
      have h0_unp := (mem_feasiblePosActions_iff X f G 1 (0, 0)).mp h0_mem
      have hmul := stageAlpha_mul_le
        (isStringSubmodularOn_stringExtension (isSetSubmodularOn_sensorCoverage ΩD
          witnessMass_nonneg 1 le_rfl 2)).forwardMonotone
        (isFiniteRankStringMatroid_ofMatroid M (sensorMatroid_eRank_eq hcard)).nil_mem
        ((isFiniteRankStringMatroid_ofMatroid M (sensorMatroid_eRank_eq hcard)).take_mem hGmem 1)
        h0_unp.1 h0_unp.2.2
      have hder0 : discreteDeriv f [] (0, 0) = 5 := by
        rw [discreteDeriv_nil hf0, hf_coe]
        simpa using hH_s0
      have hder1 : discreteDeriv f (G.take 1) (0, 0) = 0 := by
        rw [discreteDeriv_eq_sub, hf_coe, hf_coe]
        have hto1 : (G.take 1 ++ [(0, 0)]).toFinset = {(1, 0), (0, 0)} := by decide
        have hto2 : (G.take 1).toFinset = {(1, 0)} := by decide
        rw [hto1, hto2, hH_10, hH_s1]
        norm_num
      rw [hder0, hder1] at hmul
      linarith
    exact (minAlpha_le X f G ⟨1, by omega⟩).trans hα1_le
  have hα_zero : minAlpha X f G 2 = 0 :=
    le_antisymm hα_le_zero (minAlpha_nonneg
      (isFiniteRankStringMatroid_ofMatroid M (sensorMatroid_eRank_eq hcard))
      (isStringSubmodularOn_stringExtension (isSetSubmodularOn_sensorCoverage ΩD
        witnessMass_nonneg 1 le_rfl 2)).forwardMonotone hGmem)
  have hR_eq : singletonUpperBoundR f r = 12 := by
    rw [singletonUpperBoundR_eq_sum f (r := r) (K := 2) rfl, Fin.sum_univ_two]
    simp only [r, Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
      discreteDeriv_nil hf0, hf_coe, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    linarith [hH_s1, hH_s0]
  have hB_eq : combinedUpperBoundB X f G r 2 = 12 := by
    rw [combinedUpperBoundB_of_minAlpha_le_zero (le_of_eq hα_zero), hR_eq]
  refine ⟨ΩD, R, 1, 0, 2, G, G, r, witnessMass_nonneg, le_rfl, by omega, hcard,
    hGreedy, hOpt, hr, by linarith [hfG], ?_⟩
  change f G / combinedUpperBoundB X f G r 2 >
    1 - greedyCurvature X f G 2 * ((2 : ℝ) - 1) / (2 : ℝ)
  have hgc := greedyCurvatureBound_eq X f G (K := 2) (by omega)
  norm_num [hα_zero] at hgc
  rw [hfG, hB_eq]
  linarith

/-- Concrete genuinely order-dependent string submodular objective on
`uniformStringMatroid (Fin 2) 2`:
`f([]) = 0`, `f([0]) = 4`, `f([1]) = 3`, `f([0, 0]) = 6`, `f([0, 1]) = 5`, `f([1, 0]) = 6`,
`f([1, 1]) = 5`. Note `f([0, 1]) = 5 ≠ 6 = f([1, 0])`. -/
private def orderDepObj : List (Fin 2) → ℝ
  | [] => 0
  | [0] => 4
  | [1] => 3
  | [0, 0] => 6
  | [0, 1] => 5
  | [1, 0] => 6
  | [1, 1] => 5
  | _ => 6

/-- Joint non-vacuity and strict-improvement witness for `theorem2_uniform` on a genuinely
order-dependent string submodular function with `0 < α < 1`:
`f([0, 1]) = 5 ≠ 6 = f([1, 0])`, `G_2 = O_2 = [0, 0]`, `α = 1 / 3`, `B_unif = 8`, and
`f(G_2) / B_unif = 3 / 4 > 2 / 3 = 1 - α_G (K - 1) / K`. -/
theorem exists_uniform_orderDependent_strict_improvement_witness :
    ∃ (f : List (Fin 2) → ℝ) (G O : List (Fin 2)),
      IsStringSubmodularOn f (uniformStringMatroid (Fin 2) 2) ∧
      f [] = 0 ∧
      f [0, 1] ≠ f [1, 0] ∧
      IsGreedyString (uniformStringMatroid (Fin 2) 2) f G 2 ∧
      IsOptimalString (uniformStringMatroid (Fin 2) 2) f O ∧
      (0 : ℝ) < f O ∧
      (0 : ℝ) < minAlpha (uniformStringMatroid (Fin 2) 2) f G 2 ∧
      minAlpha (uniformStringMatroid (Fin 2) 2) f G 2 < 1 ∧
      f G / uniformCombinedUpperBoundB f G 2 >
        1 - greedyCurvature (uniformStringMatroid (Fin 2) 2) f G 2 * ((2 : ℝ) - 1) / (2 : ℝ) := by
  let X := uniformStringMatroid (Fin 2) 2
  let f := orderDepObj
  let G : List (Fin 2) := [0, 0]
  have hmono : IsForwardMonotoneOn f X := (isForwardMonotoneOn_iff f X).mpr fun A B hA hB hpref ↦ by
    rw [mem_uniformStringMatroid_iff] at hA hB
    rcases hpref with ⟨L, rfl⟩
    match A, L with
    | [], [] => simp [f, orderDepObj]
    | [], [a] => fin_cases a <;> norm_num [f, orderDepObj]
    | [], [a, b] => fin_cases a <;> fin_cases b <;> norm_num [f, orderDepObj]
    | [a], [] => fin_cases a <;> norm_num [f, orderDepObj]
    | [a], [b] => fin_cases a <;> fin_cases b <;> norm_num [f, orderDepObj]
    | [a, b], [] => fin_cases a <;> fin_cases b <;> norm_num [f, orderDepObj]
    | [], _ :: _ :: _ :: _ => simp at hB
    | [_], _ :: _ :: _ => simp at hB
    | [_, _], _ :: _ => simp at hB
    | _ :: _ :: _ :: _, _ => simp at hA
  have hdim : HasDiminishingReturnsOn f X :=
    (hasDiminishingReturnsOn_iff f X).mpr fun A B hA hB hpref a _ haB ↦ by
      rw [mem_uniformStringMatroid_iff] at hA hB
      rw [isFeasible_uniformStringMatroid_iff] at haB
      rcases hpref with ⟨L, rfl⟩
      match A, L with
      | [], [] => exact le_rfl
      | [], [b] => fin_cases b <;> fin_cases a <;> norm_num [discreteDeriv_eq_sub, f, orderDepObj]
      | [_], [] => exact le_rfl
      | [], _ :: _ :: _ => simp at haB
      | [_], _ :: _ => simp at haB
      | _ :: _ :: _, _ => simp at haB
  have hf : IsStringSubmodularOn f X := ⟨hmono, hdim⟩
  have hGmem : G ∈ X := by rw [mem_uniformStringMatroid_iff]; decide
  have hGreedy : IsGreedyString X f G 2 := by
    refine ⟨hGmem, rfl, fun i a _ ↦ ?_⟩
    fin_cases i <;> fin_cases a <;> norm_num [G, f, orderDepObj]
  have hOpt : IsOptimalString X f G := by
    refine ⟨hGmem, fun A hA ↦ ?_⟩
    rw [mem_uniformStringMatroid_iff] at hA
    match A with
    | [] => norm_num [G, f, orderDepObj]
    | [a] => fin_cases a <;> norm_num [G, f, orderDepObj]
    | [a, b] => fin_cases a <;> fin_cases b <;> norm_num [G, f, orderDepObj]
    | _ :: _ :: _ :: _ => simp at hA
  have hα1 : stageAlpha X f G 1 = 1 / 3 := by
    have h1_mem : (1 : Fin 2) ∈ feasiblePosActions X f G 1 := by
      rw [mem_feasiblePosActions_iff]
      refine ⟨by rw [mem_uniformStringMatroid_iff]; decide,
        by norm_num [discreteDeriv_eq_sub, f, orderDepObj],
        by rw [isFeasible_uniformStringMatroid_iff]; decide⟩
    rw [stageAlpha_eq_sInf ⟨1, h1_mem⟩]
    apply le_antisymm
    · have hbdd :
          BddBelow ((fun a ↦ discreteDeriv f (G.take 1) a / discreteDeriv f [] a) ''
            feasiblePosActions X f G 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨a, _, rfl⟩
        fin_cases a <;> norm_num [G, discreteDeriv_eq_sub, f, orderDepObj]
      have hle := csInf_le hbdd ⟨1, h1_mem, rfl⟩
      have hval : discreteDeriv f (G.take 1) 1 / discreteDeriv f [] 1 = 1 / 3 := by
        norm_num [G, discreteDeriv_eq_sub, f, orderDepObj]
      linarith
    · refine le_csInf ⟨_, ⟨1, h1_mem, rfl⟩⟩ ?_
      rintro _ ⟨a, _, rfl⟩
      fin_cases a <;> norm_num [G, discreteDeriv_eq_sub, f, orderDepObj]
  have hα_eq : minAlpha X f G 2 = 1 / 3 := by
    apply le_antisymm
    · exact (minAlpha_le X f G ⟨1, by omega⟩).trans (le_of_eq hα1)
    · refine le_minAlpha (by omega) fun i ↦ ?_
      fin_cases i
      · rw [stageAlpha_zero]; norm_num
      · change 1 / 3 ≤ stageAlpha X f G 1
        rw [hα1]
  have hS_eq : curvatureSumS X f G 2 = 10 := by
    rw [curvatureSumS_eq X f hGreedy.length_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, stageAlpha_zero, hα1, G, List.take_zero,
      List.take_succ_cons, List.getElem_cons_zero, List.getElem_cons_succ, discreteDeriv_eq_sub, f,
      orderDepObj]
    norm_num
  have hR_eq : uniformSingletonUpperBoundR f G 2 = 8 := by
    rw [uniformSingletonUpperBoundR_eq f (by simp [G] : 0 < G.length) 2]
    simp only [G, List.getElem_cons_zero, discreteDeriv_eq_sub, f, orderDepObj]
    norm_num
  have hB_eq : uniformCombinedUpperBoundB f G 2 = 8 := by
    rw [uniformCombinedUpperBoundB_of_minAlpha_pos (by linarith [hα_eq]), hS_eq, hR_eq]
    norm_num
  refine ⟨f, G, G, hf, rfl, by norm_num [f, orderDepObj], hGreedy, hOpt,
    by norm_num [G, f, orderDepObj], by linarith [hα_eq], by linarith [hα_eq], ?_⟩
  change f G / uniformCombinedUpperBoundB f G 2 >
    1 - greedyCurvature X f G 2 * ((2 : ℝ) - 1) / (2 : ℝ)
  have hgc := greedyCurvatureBound_eq X f G (K := 2) (by omega)
  norm_num [hα_eq] at hgc
  have hfG : f G = 6 := by norm_num [G, f, orderDepObj]
  rw [hfG, hB_eq]
  linarith

private noncomputable def gapDef7Obj (S : Set (Fin 3)) : ℝ := by
  classical
  exact if (0 : Fin 3) ∈ S then 10
    else (if (1 : Fin 3) ∈ S then 8 else 0) + (if (2 : Fin 3) ∈ S then 8 else 0)

/-- Witness for Definition 7 (`main.tex:383-389`): on the rank-2 uniform set matroid over
`Fin 3`, there exist a set submodular objective `f` (`f ∅ = 0`), greedy strategy `G = [0, 1]`,
top-2 singletons `r = [0, 1]`, and optimal strategy `O = [1, 2]` such that `R < S(G, α)` (`α = 0`,
`S = ∞`, `R = 18`), the second greedy increment vanishes (`ρ_{g_2}(G_1) = 0`, giving the `0 / 0`
indeterminate form in Definition 7), the literal totalized sum `∑ (1 / β_i) ρ_{g_i}(G_{i-1})`
evaluates to `10 < 16 = f̃(O)` (and `f̃(G) / f̃(O) = 5 / 8 < 1 = f̃(G) / 10`), whereas
`combinedUpperBoundB` evaluates to `18 ≥ 16 = f̃(O)`. -/
theorem exists_setMatroid_literal_def7_zero_increment_gap :
    ∃ (M : Matroid (Fin 3)) (f : Set (Fin 3) → ℝ) (G r O : List (Fin 3))
      (hGlen : G.length = 2),
      M.eRank = (2 : ℕ) ∧
      IsSetSubmodularOn f M ∧
      f ∅ = 0 ∧
      IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G 2 ∧
      IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r 2 ∧
      IsOptimalString (stringMatroidOfMatroid M) (stringExtension f) O ∧
      (0 : ℝ) < stringExtension f O ∧
      (singletonUpperBoundR (stringExtension f) r : WithTop ℝ) <
        curvatureUpperBoundS (stringMatroidOfMatroid M) (stringExtension f) G 2 ∧
      discreteDeriv (stringExtension f) (G.take 1) (G[1]'(hGlen.symm ▸ by decide)) = 0 ∧
      (∑ i : Fin 2,
        (stageBeta (stringMatroidOfMatroid M) (stringExtension f) G r 2 i)⁻¹ *
          discreteDeriv (stringExtension f) (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2))) <
        stringExtension f O ∧
      stringExtension f O ≤
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r 2 := by
  classical
  let M : Matroid (Fin 3) := Matroid.unifOn Set.univ 2
  let X := stringMatroidOfMatroid M
  let f := gapDef7Obj
  let ftilde := stringExtension f
  let G : List (Fin 3) := [0, 1]
  let r : List (Fin 3) := [0, 1]
  let O : List (Fin 3) := [1, 2]
  have hM_rank : M.eRank = (2 : ℕ) := by
    rw [Matroid.unifOn_eRank_eq, show (Set.univ : Set (Fin 3)).encard = 3 by simp]
    decide
  have hInd_iff : ∀ S : Set (Fin 3), M.Indep S ↔ S.encard ≤ 2 := by
    intro S; simp [M, Matroid.unifOn_indep_iff]
  have hf0 : f ∅ = 0 := by simp [f, gapDef7Obj]
  have hf_mono : ∀ ⦃S T : Set (Fin 3)⦄, M.Indep S → M.Indep T → S ⊆ T → f S ≤ f T := by
    intro S T _ hT hST
    rw [hInd_iff] at hT
    by_cases h0S : (0 : Fin 3) ∈ S
    · have h0T : (0 : Fin 3) ∈ T := hST h0S
      simp [f, gapDef7Obj, h0S, h0T]
    · by_cases h0T : (0 : Fin 3) ∈ T
      · have hnot12 : ¬ ((1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
          rintro ⟨h1S, h2S⟩
          have hsub3 : Set.univ ⊆ T := by
            intro x _
            fin_cases x <;> [exact h0T; exact hST h1S; exact hST h2S]
          have hcard3 : (3 : ℕ∞) ≤ T.encard := by
            simpa using Set.encard_le_encard hsub3
          exact (not_le_of_gt (by decide : (2 : ℕ∞) < 3)) (hcard3.trans hT)
        by_cases h1S : (1 : Fin 3) ∈ S <;> by_cases h2S : (2 : Fin 3) ∈ S
        · exact (hnot12 ⟨h1S, h2S⟩).elim
        · simp [f, gapDef7Obj, h0S, h0T, h1S, h2S]; norm_num
        · simp [f, gapDef7Obj, h0S, h0T, h1S, h2S]; norm_num
        · simp [f, gapDef7Obj, h0S, h0T, h1S, h2S]
      · simp only [f, gapDef7Obj, h0S, ↓reduceIte, h0T]
        have h1 : (if (1 : Fin 3) ∈ S then (8 : ℝ) else 0) ≤ if (1 : Fin 3) ∈ T then 8 else 0 := by
          split_ifs with ha hb
          · exact le_rfl
          · exact (hb (hST ha)).elim
          · norm_num
          · exact le_rfl
        have h2 : (if (2 : Fin 3) ∈ S then (8 : ℝ) else 0) ≤ if (2 : Fin 3) ∈ T then 8 else 0 := by
          split_ifs with ha hb
          · exact le_rfl
          · exact (hb (hST ha)).elim
          · norm_num
          · exact le_rfl
        linarith
  have hf_sub : IsSetSubmodularOn f M := by
    refine ⟨hf_mono, fun S T hS hT hST a haS haT ↦ ?_⟩
    by_cases haT_mem : a ∈ T
    · rw [Set.insert_eq_of_mem haT_mem, sub_self, sub_nonneg]
      exact hf_mono hS haS (Set.subset_insert a S)
    · rw [hInd_iff, Set.encard_insert_of_notMem haT_mem] at haT
      have hTcard_le : T.toFinset.card ≤ 1 := by
        rw [← Set.coe_toFinset T, Set.encard_coe_eq_coe_finsetCard] at haT
        have haT' : ((T.toFinset.card + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add, Nat.cast_one] using haT
        exact Nat.le_of_lt_succ (ENat.natCast_le_natCast.mp haT')
      by_cases hST_eq : S = T
      · subst hST_eq; exact le_rfl
      · have hS_lt : S.toFinset.card < T.toFinset.card :=
          Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
            (Set.ssubset_iff_subset_ne.mpr ⟨hST, hST_eq⟩))
        have hS0 : S.toFinset.card = 0 := by omega
        have hT1 : T.toFinset.card = 1 := by omega
        have hS_empty : S = ∅ := by
          rw [← Set.coe_toFinset S, Finset.card_eq_zero.mp hS0, Finset.coe_empty]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hT1
        have hT_eq : T = {b} := by rw [← Set.coe_toFinset T, hb, Finset.coe_singleton]
        subst hS_empty; rw [hT_eq]
        have hab : a ≠ b := by
          intro h; apply haT_mem; rw [hT_eq, h]; simp
        fin_cases a <;> fin_cases b <;>
          first | exact (hab rfl).elim | simp [f, gapDef7Obj]
  have hGmem : G ∈ X := by
    rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff, hInd_iff]
    refine ⟨by decide, ?_⟩
    have : stringToSet G ⊆ ({0, 1} : Set (Fin 3)) := by
      intro x hx
      simp only [G, mem_stringToSet_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx
    exact (Set.encard_le_encard this).trans (by rw [Set.encard_pair (by decide)])
  have hOmem : O ∈ X := by
    rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff, hInd_iff]
    refine ⟨by decide, ?_⟩
    have : stringToSet O ⊆ ({1, 2} : Set (Fin 3)) := by
      intro x hx
      simp only [O, mem_stringToSet_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx
    exact (Set.encard_le_encard this).trans (by rw [Set.encard_pair (by decide)])
  have hf_val : ∀ A : List (Fin 3),
      ftilde A = if (0 : Fin 3) ∈ A then 10
        else (if (1 : Fin 3) ∈ A then 8 else 0) + (if (2 : Fin 3) ∈ A then 8 else 0) := by
    intro A; dsimp only [ftilde]; rw [stringExtension_eq]
    simp [f, gapDef7Obj, mem_stringToSet_iff]
  have hGreedy : IsGreedyString X ftilde G 2 := by
    refine ⟨hGmem, rfl, fun i a ha ↦ ?_⟩
    fin_cases i
    · fin_cases a <;> simp [G, hf_val] <;> norm_num
    · have htake : G.take 1 = [0] := rfl
      have htake_mem : G.take 1 ∈ X :=
        (isFiniteRankStringMatroid_ofMatroid M hM_rank).take_mem hGmem 1
      have ha_ne0 : a ≠ 0 := by
        have := ((isFeasible_stringMatroidOfMatroid_iff htake_mem a).mp ha).1
        intro h0; exact this (by simp [htake, h0])
      fin_cases a
      · exact (ha_ne0 rfl).elim
      · simp [G, hf_val]
      · simp [G, hf_val]
  have hsing_mem : ∀ a : Fin 3, [a] ∈ X := fun a ↦ by
    rw [show X = stringMatroidOfMatroid M from rfl, mem_stringMatroidOfMatroid_iff, hInd_iff]
    refine ⟨List.nodup_singleton a, ?_⟩
    have : stringToSet [a] = ({a} : Set (Fin 3)) := by ext x; simp [mem_stringToSet_iff]
    rw [this, Set.encard_singleton]; decide
  have hr : IsTopSingletons X ftilde G r 2 := by
    refine ⟨rfl, by decide, fun a _ ↦ hsing_mem a, fun _ _ ↦ rfl, fun i a _ hatake ↦ ?_⟩
    fin_cases i
    · fin_cases a <;> simp [r, discreteDeriv_eq_sub, hf_val] <;> norm_num
    · have ha_ne0 : a ≠ 0 := fun h0 ↦ hatake (by simp [r, h0])
      fin_cases a
      · exact (ha_ne0 rfl).elim
      · simp [r, discreteDeriv_eq_sub, hf_val]
      · simp [r, discreteDeriv_eq_sub, hf_val]
  have hOpt : IsOptimalString X ftilde O := by
    refine ⟨hOmem, fun A _ ↦ ?_⟩
    have hO16 : ftilde O = 16 := by simp [O, hf_val]; norm_num
    rw [hO16, hf_val]
    split_ifs <;> norm_num
  have hα_le : minAlpha X ftilde G 2 ≤ 0 := by
    have h1_mem : (1 : Fin 3) ∈ feasiblePosActions X ftilde G 1 := by
      rw [mem_feasiblePosActions_iff]
      refine ⟨hsing_mem 1, by simp [discreteDeriv_eq_sub, hf_val], ?_⟩
      rw [isFeasible_stringMatroidOfMatroid_iff
        ((isFiniteRankStringMatroid_ofMatroid M hM_rank).take_mem hGmem 1)]
      refine ⟨by decide, (hInd_iff _).mpr ?_⟩
      have : insert (1 : Fin 3) (stringToSet (G.take 1)) ⊆ ({0, 1} : Set (Fin 3)) := by
        intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
        · simp
        · simp [G, mem_stringToSet_iff] at hx; simp [hx]
      exact (Set.encard_le_encard this).trans (by rw [Set.encard_pair (by decide)])
    have h1_unp := (mem_feasiblePosActions_iff X ftilde G 1 1).mp h1_mem
    have hmul := stageAlpha_mul_le (isStringSubmodularOn_stringExtension hf_sub).forwardMonotone
      (isFiniteRankStringMatroid_ofMatroid M hM_rank).nil_mem
      ((isFiniteRankStringMatroid_ofMatroid M hM_rank).take_mem hGmem 1) h1_unp.1 h1_unp.2.2
    have hder0 : discreteDeriv ftilde [] (1 : Fin 3) = 8 := by
      simp [discreteDeriv_eq_sub, hf_val]
    have hder1 : discreteDeriv ftilde (G.take 1) (1 : Fin 3) = 0 := by
      simp [G, discreteDeriv_eq_sub, hf_val]
    rw [hder0, hder1] at hmul
    exact (minAlpha_le X ftilde G ⟨1, by omega⟩).trans (by linarith)
  have hS_top : curvatureUpperBoundS X ftilde G 2 = ⊤ :=
    curvatureUpperBoundS_of_minAlpha_le_zero hα_le
  have hR_eq : singletonUpperBoundR ftilde r = 18 := by
    rw [singletonUpperBoundR_eq_sum ftilde (r := r) (K := 2) rfl, Fin.sum_univ_two]
    simp [r, discreteDeriv_eq_sub, hf_val]
    norm_num
  have hR_lt_S :
      (singletonUpperBoundR ftilde r : WithTop ℝ) < curvatureUpperBoundS X ftilde G 2 := by
    rw [hS_top]; exact WithTop.coe_lt_top _
  have hGlen : G.length = 2 := rfl
  have hder_G1 : discreteDeriv ftilde (G.take 1) (G[1]'(hGlen.symm ▸ by decide)) = 0 := by
    simp [G, discreteDeriv_eq_sub, hf_val]
  have hsum_eq :
      (∑ i : Fin 2, (stageBeta X ftilde G r 2 i)⁻¹ *
        discreteDeriv ftilde (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2))) = 10 := by
    rw [Fin.sum_univ_two]
    rw [stageBeta_of_lt 0 hR_lt_S (by simp [G]) (by simp [r]),
      stageBeta_of_lt 1 hR_lt_S (by simp [G]) (by simp [r])]
    simp [G, r, discreteDeriv_eq_sub, hf_val]
  have hO16 : ftilde O = 16 := by simp [O, hf_val]; norm_num
  have hB18 : combinedUpperBoundB X ftilde G r 2 = 18 := by
    rw [combinedUpperBoundB_of_minAlpha_le_zero hα_le, hR_eq]
  refine ⟨M, f, G, r, O, hGlen, hM_rank, hf_sub, hf0, hGreedy, hr, hOpt,
    by linarith, hR_lt_S, hder_G1, by linarith, by linarith⟩

end NonVacuityAndStrictImprovementWitnesses

end Papers.arxiv_2308_15758
