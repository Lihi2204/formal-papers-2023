module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04028.Applications
public import Papers.arxiv_2304_04028.ClarkeConvergence

/-! # Joint Non-Vacuity Witnesses (`arXiv:2304.04028`)

This module establishes joint non-vacuity of all main hypotheses and theorems of the paper on
concrete non-degenerate objects:
- instantiates Theorems 3.1, 4.2, Remark 4.1,
  and Theorem 5.1, plus finite stopping of Algorithm 3 for
  `η > 0`, on the nonsmooth nonconvex coercive witness `absDoubleWell` with the exact Section 6
  parameter choices (`sec6Beta1`, `sec6Beta2`, `sec6P`, `sec6TBar`, `sec6T0`, `sec6Midpoint`,
  `sec6Delta`, `sec6Eps`);
- provides concrete non-degenerate positive/negative witnesses for the Section 6.2 hard
  clustering objective (`hardClusteringObj`), Section 6.3 Chebyshev alternation theorem
  (`chebyshev_alternation`), and Section 6.4 exact-penalty eigenvalue product objective
  (`eigenProdPenaltyObj`).

## Main declarations

- `Papers.arxiv_2304_04028.witnessX0`, `witnessG0`, `absDoubleWellSubgrad`: concrete starting
  point `(2, 1)`, nonzero direction vector `(1, 0)`, and Clarke subgradient oracle for
  `absDoubleWell`.
- `Papers.arxiv_2304_04028.lineSearch_terminates_witness`: joint non-vacuity of Theorem 3.1.
- `Papers.arxiv_2304_04028.alg2_terminates_witness`,
  `Papers.arxiv_2304_04028.alg2Output_spec_witness`,
  `alg2Reset_terminates_witness`: joint non-vacuity of Theorem 4.2 and Appendix A reset.
- `Papers.arxiv_2304_04028.alg3_stops_witness`,
  `Papers.arxiv_2304_04028.alg3_convergence_witness`,
  `Papers.arxiv_2304_04028.alg3Reset_convergence_witness`: joint non-vacuity of Algorithm 3
  and Theorem 5.1.
- `Papers.arxiv_2304_04028.chebyshev_alternation_witness`,
  `Papers.arxiv_2304_04028.hardClustering_witness`,
  `Papers.arxiv_2304_04028.eigenProdPenalty_witness`: Section 6 model non-vacuity checks.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`):
  Sections 3–6 (, , , , ,
  , `\eqref{Clustering_problem}`, `\eqref{Eigen-P}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace Matrix Polynomial

public section

section MainConvergenceWitness

/-- Concrete non-zero initial point `(2, 1)` for `absDoubleWell`. -/
def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(2 : ℝ), 1]

/-- Definitional unfolding of `witnessX0`. -/
theorem witnessX0_def :
    witnessX0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(2 : ℝ), 1] := by
  rfl

/-- Concrete non-zero vector `(1, 0)` used as a line-search direction witness. -/
def witnessG0 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 0]

/-- Definitional unfolding of `witnessG0`. -/
theorem witnessG0_def :
    witnessG0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 0] := by
  rfl

/-- `witnessG0 ≠ 0`. -/
theorem witnessG0_ne_zero : witnessG0 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg (WithLp.equiv 2 (Fin 2 → ℝ)) h) 0
  simp [witnessG0_def] at h0

/-- Arbitrary Clarke subgradient selector on `absDoubleWell`. -/
noncomputable def absDoubleWellSubgrad (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Classical.choose
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      locallyLipschitz_absDoubleWell z).nonempty_clarkeGradSubdiff

/-- `absDoubleWellSubgrad z` lies in `VariationalAnalysis.clarkeGradSubdiff absDoubleWell z`. -/
theorem absDoubleWellSubgrad_mem (z : EuclideanSpace ℝ (Fin 2)) :
    absDoubleWellSubgrad z ∈ VariationalAnalysis.clarkeGradSubdiff absDoubleWell z :=
  Classical.choose_spec
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      locallyLipschitz_absDoubleWell z).nonempty_clarkeGradSubdiff

/-- Boundedness of the initial sublevel set `sublevelSet absDoubleWell (absDoubleWell witnessX0)`.
-/
theorem isBounded_sublevelSet_witness :
    Bornology.IsBounded (sublevelSet absDoubleWell (absDoubleWell witnessX0)) := by
  rw [sublevelSet_def]
  exact isBounded_sublevel_absDoubleWell witnessX0

/-- Section 6 midpoint rule `(a + b) / 2` satisfies the `ζ = 1 / 4` bracket condition. -/
theorem sec6Midpoint_mem_Icc_quarter :
    ∀ (_ : ℕ) (a b : ℝ), a < b →
      sec6Midpoint a b ∈
        Set.Icc (a + (1 / 4 : ℝ) * (b - a)) (b - (1 / 4 : ℝ) * (b - a)) :=
  fun _ _ _ hab ↦ sec6Midpoint_mem_Icc (by norm_num) (by norm_num) hab

/-- Joint non-vacuity of Theorem 3.1 and `twoPointLineSearch_spec` on
`absDoubleWell` with Section 6 parameters. -/
theorem lineSearch_terminates_witness :
    let ε := sec6Eps 0
    let tBar := sec6TBar ε
    let t₀ := sec6T0 ε
    let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      absDoubleWellSubgrad
        (witnessX0 + lsStep absDoubleWell ε sec6Beta1 witnessX0 witnessG0 t₀
          (fun _ ↦ sec6Midpoint) i • descentDir witnessG0)
    (∃ i : ℕ, lsStops absDoubleWell witnessX0 witnessG0 sec6Beta1 sec6Beta2 tBar t₀ sec6P ξ i) ∧
    (let b := twoPointLineSearchBool locallyLipschitz_absDoubleWell
        isWeaklyUpperSemismooth_absDoubleWell sec6Beta1_lt_sec6Beta2
        (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
        (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
        witnessX0 witnessG0 witnessG0_ne_zero (fun _ ↦ sec6Midpoint) sec6Midpoint_mem_Icc_quarter ξ
        (fun i ↦ absDoubleWellSubgrad_mem _)
      let s := twoPointLineSearchPoint locallyLipschitz_absDoubleWell
        isWeaklyUpperSemismooth_absDoubleWell sec6Beta1_lt_sec6Beta2
        (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
        (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
        witnessX0 witnessG0 witnessG0_ne_zero (fun _ ↦ sec6Midpoint) sec6Midpoint_mem_Icc_quarter ξ
        (fun i ↦ absDoubleWellSubgrad_mem _)
      (b = true → ∃ τ : ℝ, tBar ≤ τ ∧ τ ≤ 1 ∧ s = witnessX0 + τ • descentDir witnessG0 ∧
        absDoubleWell s - absDoubleWell witnessX0 ≤ -sec6Beta1 * τ * ‖witnessG0‖) ∧
      (b = false → s ∈ goldsteinOpenSubdiff absDoubleWell ε witnessX0 ∧
        -(sec6Beta2 * ‖witnessG0‖) ≤ ⟪s, descentDir witnessG0⟫_ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact lineSearch_terminates locallyLipschitz_absDoubleWell
      isWeaklyUpperSemismooth_absDoubleWell sec6Beta1_lt_sec6Beta2
      (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
      (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
      witnessX0 witnessG0 witnessG0_ne_zero (fun _ ↦ sec6Midpoint) sec6Midpoint_mem_Icc_quarter _
      (fun i ↦ absDoubleWellSubgrad_mem _)
  · exact twoPointLineSearch_spec locallyLipschitz_absDoubleWell
      isWeaklyUpperSemismooth_absDoubleWell (sec6Eps_lt_one 0).le sec6Beta1_lt_sec6Beta2
      (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
      (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
      witnessX0 witnessG0 witnessG0_ne_zero (fun _ ↦ sec6Midpoint) sec6Midpoint_mem_Icc_quarter _
      (fun i ↦ absDoubleWellSubgrad_mem _)

private lemma witness_alg2_terminates_gen
    (prune : Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hprune : IsValidReset prune) :
    ∃ k : ℕ, alg2GenStopped locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
      sec6Beta1_lt_sec6Beta2 (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0))
      sec6P_pos (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
      (sec6Delta_pos 0) (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
      (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem) prune witnessX0 k :=
  alg2Gen_terminates locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (sec6Eps_lt_one 0).le sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
    (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0)) (sec6Delta_pos 0)
    (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem)
    prune hprune witnessX0 isBounded_sublevelSet_witness

/-- Joint non-vacuity of Theorem 4.2: standard Algorithm 2 (`DG-SP`) terminates on
`absDoubleWell` with Section 6 parameters. -/
theorem alg2_terminates_witness :
    ∃ k : ℕ, alg2GenStopped locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
      sec6Beta1_lt_sec6Beta2 (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0))
      sec6P_pos (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
      (sec6Delta_pos 0) (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
      (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem) id witnessX0 k :=
  witness_alg2_terminates_gen id isValidReset_id

/-- Concrete Algorithm 2 output point on `absDoubleWell` with Section 6 parameters. -/
noncomputable def witnessAlg2OutPoint : EuclideanSpace ℝ (Fin 2) :=
  alg2OutputPoint locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (sec6Eps_lt_one 0).le sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
    (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0)) (sec6Delta_pos 0)
    (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem)
    witnessX0 isBounded_sublevelSet_witness

/-- Concrete Algorithm 2 final working set on `absDoubleWell` with Section 6 parameters. -/
noncomputable def witnessAlg2OutSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  alg2OutputSet locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (sec6Eps_lt_one 0).le sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
    (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0)) (sec6Delta_pos 0)
    (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem)
    witnessX0 isBounded_sublevelSet_witness

/-- Joint non-vacuity of `alg2Output_spec`: `DG-SP` returns a `(δ₀, G_{ε₀}(x_out))`-stationary
point for `absDoubleWell` with `absDoubleWell witnessAlg2OutPoint ≤ absDoubleWell witnessX0`. -/
theorem alg2Output_spec_witness :
    IsDeltaGStationary absDoubleWell (sec6Eps 0) (sec6Delta 0)
        witnessAlg2OutSet witnessAlg2OutPoint ∧
      absDoubleWell witnessAlg2OutPoint ≤ absDoubleWell witnessX0 :=
  alg2Output_spec locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (sec6Eps_lt_one 0).le sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0)) sec6P_pos
    (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0)) (sec6Delta_pos 0)
    (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem)
    witnessX0 isBounded_sublevelSet_witness

/-- Joint non-vacuity of Remark 4.1 and Appendix A:
Algorithm 2 with `appendixAReset 5 (4 / 5)` terminates on `absDoubleWell`. -/
theorem alg2Reset_terminates_witness :
    ∃ k : ℕ, alg2GenStopped locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
      sec6Beta1_lt_sec6Beta2 (by norm_num : (0 : ℝ) < 1 / 4) (sec6TBar_pos (sec6Eps_pos 0))
      sec6P_pos (sec6TBar_lt_sec6T0 (sec6Eps_pos 0)) (sec6T0_lt (sec6Eps_pos 0))
      (sec6Delta_pos 0) (fun _ _ ↦ sec6Midpoint) (fun _ ↦ sec6Midpoint_mem_Icc_quarter)
      (fun _ ↦ absDoubleWellSubgrad) (fun _ ↦ absDoubleWellSubgrad_mem)
      (appendixAReset 5 (4 / 5)) witnessX0 k :=
  witness_alg2_terminates_gen (appendixAReset 5 (4 / 5)) (isValidReset_appendixAReset 5 (4 / 5))

/-- Concrete Algorithm 3 iterate sequence on `absDoubleWell` parameterized by a reset schedule
`prune`. -/
noncomputable def witnessAlg3Point
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hprune : ∀ ν, IsValidReset (prune ν)) : ℕ → EuclideanSpace ℝ (Fin 2) :=
  alg3GenPoint locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (fun ν ↦ (sec6Eps_lt_one ν).le) sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (fun ν ↦ sec6TBar_pos (sec6Eps_pos ν)) sec6P_pos
    (fun ν ↦ sec6TBar_lt_sec6T0 (sec6Eps_pos ν)) (fun ν ↦ sec6T0_lt (sec6Eps_pos ν))
    sec6Delta_pos (fun _ _ _ ↦ sec6Midpoint) (fun _ _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ _ ↦ absDoubleWellSubgrad) (fun _ _ ↦ absDoubleWellSubgrad_mem)
    prune hprune witnessX0 isBounded_sublevelSet_witness

/-- Concrete Algorithm 3 working-set sequence on `absDoubleWell` parameterized by a reset
schedule `prune`. -/
noncomputable def witnessAlg3WorkingSet
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hprune : ∀ ν, IsValidReset (prune ν)) : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
  alg3GenWorkingSet locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (fun ν ↦ (sec6Eps_lt_one ν).le) sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (fun ν ↦ sec6TBar_pos (sec6Eps_pos ν)) sec6P_pos
    (fun ν ↦ sec6TBar_lt_sec6T0 (sec6Eps_pos ν)) (fun ν ↦ sec6T0_lt (sec6Eps_pos ν))
    sec6Delta_pos (fun _ _ _ ↦ sec6Midpoint) (fun _ _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ _ ↦ absDoubleWellSubgrad) (fun _ _ ↦ absDoubleWellSubgrad_mem)
    prune hprune witnessX0 isBounded_sublevelSet_witness

private lemma witness_alg3_convergence_gen
    (prune : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hprune : ∀ ν, IsValidReset (prune ν)) :
    (∃ xStar ∈ sublevelSet absDoubleWell (absDoubleWell witnessX0),
      MapClusterPt xStar atTop (witnessAlg3Point prune hprune)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 2),
      MapClusterPt xStar atTop (witnessAlg3Point prune hprune) →
      IsClarkeStationary absDoubleWell xStar) :=
  alg3Gen_convergence locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (fun ν ↦ (sec6Eps_lt_one ν).le) sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (fun ν ↦ sec6TBar_pos (sec6Eps_pos ν)) sec6P_pos
    (fun ν ↦ sec6TBar_lt_sec6T0 (sec6Eps_pos ν)) (fun ν ↦ sec6T0_lt (sec6Eps_pos ν))
    sec6Delta_pos tendsto_sec6Delta tendsto_sec6Eps
    (fun _ _ _ ↦ sec6Midpoint) (fun _ _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ _ ↦ absDoubleWellSubgrad) (fun _ _ ↦ absDoubleWellSubgrad_mem)
    prune hprune witnessX0 isBounded_sublevelSet_witness

/-- Joint non-vacuity of finite stopping of Algorithm 3 with tolerance
`η = 1 / 10` on `absDoubleWell`. -/
theorem alg3_stops_witness :
    let x := witnessAlg3Point (fun _ ↦ id) (fun _ ↦ isValidReset_id)
    let G := witnessAlg3WorkingSet (fun _ ↦ id) (fun _ ↦ isValidReset_id)
    ∃ ν : ℕ, alg3Stops sec6Delta sec6Eps (1 / 10) ν ∧
      IsDeltaGStationary absDoubleWell (1 / 10) (1 / 10) (G (ν + 1)) (x (ν + 1)) ∧
      absDoubleWell (x (ν + 1)) ≤ absDoubleWell (x ν) ∧
      absDoubleWell (x ν) ≤ absDoubleWell witnessX0 :=
  alg3Gen_stops_of_pos_tol locallyLipschitz_absDoubleWell isWeaklyUpperSemismooth_absDoubleWell
    (fun ν ↦ (sec6Eps_lt_one ν).le) sec6Beta1_pos sec6Beta1_lt_sec6Beta2 sec6Beta2_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (fun ν ↦ sec6TBar_pos (sec6Eps_pos ν)) sec6P_pos
    (fun ν ↦ sec6TBar_lt_sec6T0 (sec6Eps_pos ν)) (fun ν ↦ sec6T0_lt (sec6Eps_pos ν))
    sec6Delta_pos tendsto_sec6Delta tendsto_sec6Eps (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ _ _ ↦ sec6Midpoint) (fun _ _ ↦ sec6Midpoint_mem_Icc_quarter)
    (fun _ _ ↦ absDoubleWellSubgrad) (fun _ _ ↦ absDoubleWellSubgrad_mem)
    (fun _ ↦ id) (fun _ ↦ isValidReset_id) witnessX0 isBounded_sublevelSet_witness

/-- Joint non-vacuity of Theorem 5.1 for standard Algorithm 3 on `absDoubleWell`
with Section 6 parameters. -/
theorem alg3_convergence_witness :
    let x := witnessAlg3Point (fun _ ↦ id) (fun _ ↦ isValidReset_id)
    (∃ xStar ∈ sublevelSet absDoubleWell (absDoubleWell witnessX0),
      MapClusterPt xStar atTop x) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 2), MapClusterPt xStar atTop x →
      IsClarkeStationary absDoubleWell xStar) :=
  witness_alg3_convergence_gen (fun _ ↦ id) (fun _ ↦ isValidReset_id)

/-- Joint non-vacuity of Theorem 5.1 under Appendix A working-set reset
(`appendixAReset 5 (4 / 5)`) on `absDoubleWell`. -/
theorem alg3Reset_convergence_witness :
    let x := witnessAlg3Point (fun _ ↦ appendixAReset 5 (4 / 5))
      (fun _ ↦ isValidReset_appendixAReset 5 (4 / 5))
    (∃ xStar ∈ sublevelSet absDoubleWell (absDoubleWell witnessX0),
      MapClusterPt xStar atTop x) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 2), MapClusterPt xStar atTop x →
      IsClarkeStationary absDoubleWell xStar) :=
  witness_alg3_convergence_gen (fun _ ↦ appendixAReset 5 (4 / 5))
    (fun _ ↦ isValidReset_appendixAReset 5 (4 / 5))

end MainConvergenceWitness

section Sec6ModelWitnesses

/-- Concrete non-degenerate Chebyshev alternation witness: the constant
polynomial `0 ∈ 𝒫₀` is the best uniform approximation to `x ↦ x - 1 / 2` on `[0, 1]`,
equioscillating with norm `1 / 2` at `0 < 1`. -/
theorem chebyshev_alternation_witness :
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ (x : ℝ) - 1 / 2, continuous_subtype_val.sub continuous_const⟩
    ∀ p ∈ Polynomial.degreeLE ℝ 0,
      ‖(0 : ℝ[X]).toContinuousMapOn (Set.Icc 0 1) - f‖ ≤
        ‖p.toContinuousMapOn (Set.Icc 0 1) - f‖ := by
  intro f
  have hnorm : ‖(0 : ℝ[X]).toContinuousMapOn (Set.Icc 0 1) - f‖ = 1 / 2 := by
    have h0 : (0 : ℝ[X]).toContinuousMapOn (Set.Icc 0 1) = 0 := by ext x; simp
    rw [h0, zero_sub, norm_neg]
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (by norm_num)]
      rintro ⟨x, hx0, hx1⟩
      change |x - 1 / 2| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
    · have hpt := ContinuousMap.norm_coe_le_norm f ⟨0, by norm_num, by norm_num⟩
      simpa [f] using hpt
  have halt := chebyshev_alternation (by norm_num : (0 : ℝ) < 1) 0 f (Submodule.zero_mem _)
  simp only [Nat.cast_zero] at halt
  rw [halt]
  refine ⟨![(0 : ℝ), 1], fun k ↦ by fin_cases k <;> simp, (1 : ℝ), ?_, Or.inl rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k
    fin_cases k
    · rw [hnorm]; simp [f]
    · rw [hnorm]; simp [f]; norm_num

/-- Concrete non-degenerate Section 6.2 hard-clustering witness (`m = 2, n = 2, κ = 2`): locally
Lipschitz, nonconvex, and failing differentiability at a point. -/
theorem hardClustering_witness :
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]]
    LocallyLipschitz (hardClusteringObj (κ := 2) A) ∧
    ¬ ConvexOn ℝ Set.univ (hardClusteringObj (κ := 2) A) ∧
    ∃ X : Fin 2 → EuclideanSpace ℝ (Fin 2), ¬ DifferentiableAt ℝ (hardClusteringObj A) X := by
  intro A
  exact ⟨locallyLipschitz_hardClusteringObj A,
    not_convexOn_hardClusteringObj (by norm_num) (by norm_num) (by norm_num) A,
    not_differentiableAt_hardClusteringObj (by norm_num) (by norm_num) (by norm_num) A⟩

/-- Concrete Section 6.4 eigenvalue-product penalty witness (`N = 2, s = 1, μ = 100, A = I₂`):
locally Lipschitz, positive semidefinite at `x = 0`, and non-PSD at `x = (2)` (`det = -3 < 0`). -/
theorem eigenProdPenalty_witness :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hI₂ : I₂.IsHermitian := Matrix.isHermitian_one
    let xFeas : EuclideanSpace ℝ (Fin (2 * (2 - 1) / 2)) := 0
    let xInfeas : EuclideanSpace ℝ (Fin (2 * (2 - 1) / 2)) :=
      (WithLp.equiv 2 (Fin (2 * (2 - 1) / 2) → ℝ)).symm ![2]
    LocallyLipschitz (eigenProdPenaltyObj (N := 2) (by norm_num) I₂ hI₂ 1 (by norm_num) 100) ∧
    (unitDiagSymMat 2 xFeas).PosSemidef ∧
    eigenProdPenaltyObj (N := 2) (by norm_num) I₂ hI₂ 1 (by norm_num) 100 xFeas =
      eigenProdObj I₂ hI₂ 1 (by norm_num) (unitDiagSymMat 2 xFeas)
        (isHermitian_unitDiagSymMat 2 xFeas) ∧
    ¬ (unitDiagSymMat 2 xInfeas).PosSemidef := by
  intro I₂ hI₂ xFeas xInfeas
  have hfeas : (unitDiagSymMat 2 xFeas).PosSemidef := by
    have heq : unitDiagSymMat 2 xFeas = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      rw [unitDiagSymMat_def]
      fin_cases i <;> fin_cases j <;> simp [xFeas]
    rw [heq]
    exact Matrix.PosSemidef.one
  have hinfeas : ¬ (unitDiagSymMat 2 xInfeas).PosSemidef := by
    intro hpsd
    let v : Fin 2 → ℝ := ![1, -1]
    have hv := hpsd.dotProduct_mulVec_nonneg v
    have h01 : unitDiagSymMat 2 xInfeas 0 1 = 2 := by
      rw [unitDiagSymMat_apply_lt _ (by norm_num : (0 : ℕ) < 1)]
      simp [xInfeas, offDiagIdx_def]
    have h10 : unitDiagSymMat 2 xInfeas 1 0 = 2 := by
      have hT := congr_fun (congr_fun (unitDiagSymMat_transpose 2 xInfeas) 0) 1
      rw [Matrix.transpose_apply] at hT
      linarith
    have h00 : unitDiagSymMat 2 xInfeas 0 0 = 1 := unitDiagSymMat_diag 2 xInfeas 0
    have h11 : unitDiagSymMat 2 xInfeas 1 1 = 1 := unitDiagSymMat_diag 2 xInfeas 1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, v,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    linarith
  exact ⟨locallyLipschitz_eigenProdPenaltyObj (by norm_num) I₂ hI₂ 1 (by norm_num) 100,
    hfeas, eigenProdPenaltyObj_eq_of_posSemidef (by norm_num) I₂ hI₂ 1 (by norm_num) 100 hfeas,
    hinfeas⟩

end Sec6ModelWitnesses

end

end Papers.arxiv_2304_04028
