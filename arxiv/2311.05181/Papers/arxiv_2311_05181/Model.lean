module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Agent Flocking Model with Nonlinear Navigational Feedback

Formalizes Section 2 and the flocking definitions and moving-frame
transformation of Section 3 from
Dykhovychnyi and Panchenko (`arXiv:2311.05181`). Non-dimensionalization, motion regimes, battery
drain, and grid optimization (Sections 6–7, Appendix B) are formalized in
`ComputationalOpt.lean`.

## Main declarations

- **Carriers and model parameters**:
  - `AgentVec`, `AgentConfig`: Euclidean spaces `ℝ^d` and `(ℝ^d)^N` (`EuclideanSpace`).
  - `FlockingParams`: physical mass `M > 0`, ambient conservative/dissipative constants
    `A, rC, B, rD > 0` with `C^1` weights `wC, wD`, and self-propulsion parameters
    `α, r0, β, v0 ≥ 0` with generating functions `k, p`.
- **Ambient and self-propulsion forces**:
  - `hGen`, `gGen`, `pairConservativeForce`, `conservativeForce`,
    `repulsivePotential`, `pairDissipativeForce`, `dissipativeForce`, `proximityGraph`,
    `posAlignmentForce`, `velAlignmentForce`, `selfPropulsionForce`,
    `attractivePotential`, and `tendsto_singleAttractivePotential_atTop`.
- **Governing equations
  and flocking definitions**:
  - `IsVirtualLeader`, `IsModelSolution`, `IsMovingFrameSolution`,
    `isModelSolution_iff_isMovingFrameSolution`.
  - `ExhibitsApproxFlocking`, `ExhibitsExactFlocking`, `ExhibitsProperExactFlocking`.

## Source correspondence

- `sections/02_model.tex`: `\label{model:dynamics}`, `\label{model:dynamics-vec}`.
- `sections/03_dissipative.tex`: `\label{diss:def:flocking}`, `\label{diss:dynamics}`.

## Formalization notes

None in this module (`‖f_i^C‖ ≤ (N - 1) A r_C` vs. `(N - 1)^{1/2} A r_C` is analyzed in
`NonDissipativeBounds.lean`, and Section 6 scaling discrepancies are analyzed in
`ComputationalOpt.lean`; see `README.md`).
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral

@[expose] public section

/-- Euclidean position or velocity space `ℝ^d` for a single agent. -/
abbrev AgentVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Configuration space `(ℝ^d)^N` for `N` agents in `ℝ^d`. -/
abbrev AgentConfig (N d : ℕ) := Fin N → AgentVec d

/-- Parameters and force-generating functions for the multi-agent collective motion model. -/
@[ext]
structure FlockingParams where
  /-- Agent mass `M > 0`. -/
  M : ℝ
  /-- Positivity of agent mass `M`. -/
  hM : 0 < M
  /-- Conservative repulsive force amplitude `A > 0`. -/
  A : ℝ
  /-- Positivity of conservative repulsive amplitude `A`. -/
  hA : 0 < A
  /-- Conservative repulsive cut-off distance `rC > 0`. -/
  rC : ℝ
  /-- Positivity of conservative repulsive cut-off `rC`. -/
  hrC : 0 < rC
  /-- Conservative repulsive weight function `wC : ℝ → ℝ`. -/
  wC : ℝ → ℝ
  /-- Non-negativity of `wC` on `[0, ∞)`. -/
  hwC_nonneg : ∀ s ≥ 0, 0 ≤ wC s
  /-- Upper bound `wC(s) ≤ 1` on `[0, ∞)`. -/
  hwC_le_one : ∀ s ≥ 0, wC s ≤ 1
  /-- Monotone non-increasing property of `wC` on `[0, ∞)`. -/
  hwC_anti : AntitoneOn wC (Set.Ici 0)
  /-- `C^1` regularity of `wC`. -/
  hwC_c1 : ContDiff ℝ 1 wC
  /-- Compact support cut-off `wC(s) = 0` for `s ≥ rC`. -/
  hwC_supp : ∀ s ≥ rC, wC s = 0
  /-- Ambient dissipative force amplitude `B > 0`. -/
  B : ℝ
  /-- Positivity of ambient dissipative amplitude `B`. -/
  hB : 0 < B
  /-- Ambient dissipative cut-off distance `rD > 0`. -/
  rD : ℝ
  /-- Positivity of ambient dissipative cut-off `rD`. -/
  hrD : 0 < rD
  /-- Ambient dissipative weight function `wD : ℝ → ℝ`. -/
  wD : ℝ → ℝ
  /-- Non-negativity of `wD` on `[0, ∞)`. -/
  hwD_nonneg : ∀ s ≥ 0, 0 ≤ wD s
  /-- Upper bound `wD(s) ≤ 1` on `[0, ∞)`. -/
  hwD_le_one : ∀ s ≥ 0, wD s ≤ 1
  /-- Monotone non-increasing property of `wD` on `[0, ∞)`. -/
  hwD_anti : AntitoneOn wD (Set.Ici 0)
  /-- `C^1` regularity of `wD`. -/
  hwD_c1 : ContDiff ℝ 1 wD
  /-- Compact support cut-off `wD(s) = 0` for `s ≥ rD`. -/
  hwD_supp : ∀ s ≥ rD, wD s = 0
  /-- Position alignment gain `α ≥ 0`. -/
  α : ℝ
  /-- Non-negativity of `α`. -/
  hα : 0 ≤ α
  /-- Position alignment activation threshold `r0 ≥ 0`. -/
  r0 : ℝ
  /-- Non-negativity of `r0`. -/
  hr0 : 0 ≤ r0
  /-- Position alignment radial profile `k : ℝ → ℝ` (active on `(r0, ∞)`). -/
  k : ℝ → ℝ
  /-- Positivity of `k` above `r0`. -/
  hk_pos : ∀ s > r0, 0 < k s
  /-- Strict monotonicity of `k` on `(r0, ∞)`. -/
  hk_mono : StrictMonoOn k (Set.Ioi r0)
  /-- Velocity alignment gain `β ≥ 0`. -/
  β : ℝ
  /-- Non-negativity of `β`. -/
  hβ : 0 ≤ β
  /-- Velocity alignment activation threshold `v0 ≥ 0`. -/
  v0 : ℝ
  /-- Non-negativity of `v0`. -/
  hv0 : 0 ≤ v0
  /-- Velocity alignment radial profile `p : ℝ → ℝ` (active on `(v0, ∞)`). -/
  p : ℝ → ℝ
  /-- Positivity of `p` above `v0`. -/
  hp_pos : ∀ s > v0, 0 < p s
  /-- Strict monotonicity of `p` on `(v0, ∞)`. -/
  hp_mono : StrictMonoOn p (Set.Ioi v0)

end

public section

/-! ### 1. Generating functions `h` and `g` -/

/-- Position alignment generating function `h(s)`. -/
noncomputable def hGen (P : FlockingParams) (s : ℝ) : ℝ :=
  if s ≤ P.r0 then 0 else P.α * (P.k s / s)

/-- Velocity alignment generating function `g(s)`. -/
noncomputable def gGen (P : FlockingParams) (s : ℝ) : ℝ :=
  if s ≤ P.v0 then 0 else P.β * (P.p s / s)

lemma hGen_def (P : FlockingParams) (s : ℝ) :
    hGen P s = if s ≤ P.r0 then 0 else P.α * (P.k s / s) := by
  rfl

lemma gGen_def (P : FlockingParams) (s : ℝ) :
    gGen P s = if s ≤ P.v0 then 0 else P.β * (P.p s / s) := by
  rfl

@[simp]
lemma hGen_of_le (P : FlockingParams) {s : ℝ} (hs : s ≤ P.r0) : hGen P s = 0 := by
  simp [hGen, hs]

@[simp]
lemma hGen_of_gt (P : FlockingParams) {s : ℝ} (hs : P.r0 < s) :
    hGen P s = P.α * (P.k s / s) := by
  simp [hGen, not_le.mpr hs]

lemma hGen_nonneg (P : FlockingParams) (s : ℝ) : 0 ≤ hGen P s := by
  by_cases hle : s ≤ P.r0
  · simp [hle]
  · push Not at hle
    rw [hGen_of_gt P hle]
    have hspos : 0 < s := lt_of_le_of_lt P.hr0 hle
    exact mul_nonneg P.hα (div_nonneg (P.hk_pos s hle).le hspos.le)

lemma hGen_pos (P : FlockingParams) (hα : 0 < P.α) {s : ℝ} (hs : P.r0 < s) : 0 < hGen P s := by
  rw [hGen_of_gt P hs]
  have hspos : 0 < s := lt_of_le_of_lt P.hr0 hs
  exact mul_pos hα (div_pos (P.hk_pos s hs) hspos)

@[simp]
lemma gGen_of_le (P : FlockingParams) {s : ℝ} (hs : s ≤ P.v0) : gGen P s = 0 := by
  simp [gGen, hs]

@[simp]
lemma gGen_of_gt (P : FlockingParams) {s : ℝ} (hs : P.v0 < s) :
    gGen P s = P.β * (P.p s / s) := by
  simp [gGen, not_le.mpr hs]

lemma gGen_nonneg (P : FlockingParams) (s : ℝ) : 0 ≤ gGen P s := by
  by_cases hle : s ≤ P.v0
  · simp [hle]
  · push Not at hle
    rw [gGen_of_gt P hle]
    have hspos : 0 < s := lt_of_le_of_lt P.hv0 hle
    exact mul_nonneg P.hβ (div_nonneg (P.hp_pos s hle).le hspos.le)

lemma gGen_pos (P : FlockingParams) (hβ : 0 < P.β) {s : ℝ} (hs : P.v0 < s) : 0 < gGen P s := by
  rw [gGen_of_gt P hs]
  have hspos : 0 < s := lt_of_le_of_lt P.hv0 hs
  exact mul_pos hβ (div_pos (P.hp_pos s hs) hspos)

/-- Regularity hypothesis that `h` and `g` are `C^1` on `[0, ∞)`. -/
def HasSmoothGeneratingFuncs (P : FlockingParams) : Prop :=
  ContDiffOn ℝ 1 (hGen P) (Set.Ici 0) ∧ ContDiffOn ℝ 1 (gGen P) (Set.Ici 0)

@[simp]
lemma hasSmoothGeneratingFuncs_iff (P : FlockingParams) :
    HasSmoothGeneratingFuncs P ↔
      ContDiffOn ℝ 1 (hGen P) (Set.Ici 0) ∧ ContDiffOn ℝ 1 (gGen P) (Set.Ici 0) := by
  rfl

/-- Because `hGen P` vanishes on `(-∞, 0]`, continuity on `[0, ∞)` implies global continuity. -/
lemma continuous_hGen_of_continuousOn {P : FlockingParams}
    (hh : ContinuousOn (hGen P) (Set.Ici 0)) : Continuous (hGen P) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [gt_mem_nhds hs] with x hx
          exact (hGen_of_le P (le_trans hx.le P.hr0)).symm)
  · have hleft : ContinuousWithinAt (hGen P) (Set.Iic 0) 0 :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun x hx ↦ hGen_of_le P (le_trans (Set.mem_Iic.mp hx) P.hr0))
        (hGen_of_le P P.hr0)
    have hright : ContinuousWithinAt (hGen P) (Set.Ici 0) 0 := hh 0 Set.self_mem_Ici
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact hh.continuousAt (Ici_mem_nhds hs)

/-- Because `gGen P` vanishes on `(-∞, 0]`, continuity on `[0, ∞)` implies global continuity. -/
lemma continuous_gGen_of_continuousOn {P : FlockingParams}
    (hg : ContinuousOn (gGen P) (Set.Ici 0)) : Continuous (gGen P) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [gt_mem_nhds hs] with x hx
          exact (gGen_of_le P (le_trans hx.le P.hv0)).symm)
  · have hleft : ContinuousWithinAt (gGen P) (Set.Iic 0) 0 :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun x hx ↦ gGen_of_le P (le_trans (Set.mem_Iic.mp hx) P.hv0))
        (gGen_of_le P P.hv0)
    have hright : ContinuousWithinAt (gGen P) (Set.Ici 0) 0 := hg 0 Set.self_mem_Ici
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact hg.continuousAt (Ici_mem_nhds hs)

/-! ### 2. Ambient conservative and dissipative forces -/

/-- Pairwise ambient conservative repulsive force
`f_{ij}^C(q_i, q_j) = A w_C(|q_i - q_j|)(q_i - q_j)`. -/
noncomputable def pairConservativeForce {d : ℕ} (P : FlockingParams)
    (qi qj : AgentVec d) : AgentVec d :=
  (P.A * P.wC ‖qi - qj‖) • (qi - qj)

/-- Net ambient conservative repulsive force `f_i^C(Q) = ∑_{j ≠ i} f_{ij}^C`. -/
noncomputable def conservativeForce {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (i : Fin N) : AgentVec d :=
  ∑ j ∈ Finset.univ.erase i, pairConservativeForce P (Q i) (Q j)

/-- Pairwise radial repulsive potential `φ_C(s) = A ∫_s^{max s r_C} w_C(r) r dr`. -/
noncomputable def pairRepulsivePotential (P : FlockingParams) (s : ℝ) : ℝ :=
  P.A * ∫ r in s..max s P.rC, P.wC r * r

/-- Collective repulsive potential `U(Q) = (1/2) ∑_{i ≠ j} φ_C(|q_i - q_j|)`. -/
noncomputable def repulsivePotential {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖Q i - Q j‖

lemma pairConservativeForce_def {d : ℕ} (P : FlockingParams) (qi qj : AgentVec d) :
    pairConservativeForce P qi qj = (P.A * P.wC ‖qi - qj‖) • (qi - qj) := by
  rfl

lemma conservativeForce_def {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) (i : Fin N) :
    conservativeForce P Q i =
      ∑ j ∈ Finset.univ.erase i, pairConservativeForce P (Q i) (Q j) := by
  rfl

@[simp]
lemma pairConservativeForce_self {d : ℕ} (P : FlockingParams) (q : AgentVec d) :
    pairConservativeForce P q q = 0 := by
  simp [pairConservativeForce]

lemma pairConservativeForce_skew {d : ℕ} (P : FlockingParams) (qi qj : AgentVec d) :
    pairConservativeForce P qj qi = -pairConservativeForce P qi qj := by
  rw [pairConservativeForce, pairConservativeForce, norm_sub_rev, ← smul_neg, neg_sub]

lemma conservativeForce_eq_sum_univ {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (i : Fin N) :
    conservativeForce P Q i = ∑ j : Fin N, pairConservativeForce P (Q i) (Q j) := by
  rw [conservativeForce, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ pairConservativeForce P (Q i) (Q j)) (Finset.mem_univ i)]
  simp

lemma conservativeForce_shift {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (c : AgentVec d) (i : Fin N) :
    conservativeForce P (fun j ↦ Q j + c) i = conservativeForce P Q i := by
  simp only [conservativeForce, pairConservativeForce, add_sub_add_right_eq_sub]

lemma sum_conservativeForce_eq_zero {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) :
    ∑ i : Fin N, conservativeForce P Q i = 0 := by
  simp_rw [conservativeForce_eq_sum_univ]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, pairConservativeForce P (Q i) (Q j) =
      - ∑ i : Fin N, ∑ j : Fin N, pairConservativeForce P (Q i) (Q j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ pairConservativeForce_skew P (Q i) (Q j)
  have htwo : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, pairConservativeForce P (Q i) (Q j) = 0 := by
    rw [two_smul]
    nth_rw 1 [hswap]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

lemma pairRepulsivePotential_nonneg (P : FlockingParams) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pairRepulsivePotential P s := by
  rw [pairRepulsivePotential]
  refine mul_nonneg P.hA.le (integral_nonneg (le_max_left _ _) fun r hr ↦ ?_)
  have hr0 : 0 ≤ r := le_trans hs hr.1
  exact mul_nonneg (P.hwC_nonneg r hr0) hr0

lemma repulsivePotential_nonneg {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) :
    0 ≤ repulsivePotential P Q := by
  rw [repulsivePotential]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact pairRepulsivePotential_nonneg P (norm_nonneg _)

lemma repulsivePotential_shift {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (c : AgentVec d) :
    repulsivePotential P (fun j ↦ Q j + c) = repulsivePotential P Q := by
  simp only [repulsivePotential, add_sub_add_right_eq_sub]

lemma norm_pairConservativeForce_le {d : ℕ} (P : FlockingParams) (qi qj : AgentVec d) :
    ‖pairConservativeForce P qi qj‖ ≤ P.A * P.rC := by
  rw [pairConservativeForce, norm_smul, Real.norm_of_nonneg
    (mul_nonneg P.hA.le (P.hwC_nonneg _ (norm_nonneg _)))]
  by_cases hle : ‖qi - qj‖ ≤ P.rC
  · have h1 : P.wC ‖qi - qj‖ * ‖qi - qj‖ ≤ 1 * P.rC :=
      mul_le_mul (P.hwC_le_one _ (norm_nonneg _)) hle (norm_nonneg _) zero_le_one
    calc P.A * P.wC ‖qi - qj‖ * ‖qi - qj‖
        = P.A * (P.wC ‖qi - qj‖ * ‖qi - qj‖) := mul_assoc _ _ _
      _ ≤ P.A * (1 * P.rC) := mul_le_mul_of_nonneg_left h1 P.hA.le
      _ = P.A * P.rC := by ring
  · push Not at hle
    rw [P.hwC_supp _ hle.le]
    simp [mul_nonneg P.hA.le P.hrC.le]

lemma norm_conservativeForce_le {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (i : Fin N) :
    ‖conservativeForce P Q i‖ ≤ ((N - 1 : ℕ) : ℝ) * P.A * P.rC := by
  have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by simp
  calc ‖conservativeForce P Q i‖
      ≤ ∑ j ∈ Finset.univ.erase i, ‖pairConservativeForce P (Q i) (Q j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, P.A * P.rC :=
        Finset.sum_le_sum fun j _ ↦ norm_pairConservativeForce_le P (Q i) (Q j)
    _ = ((N - 1 : ℕ) : ℝ) * P.A * P.rC := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

/-- Pairwise ambient dissipative force `f_{ij}^D = -B w_D(|q_i - q_j|)(v_i - v_j)`. -/
noncomputable def pairDissipativeForce {d : ℕ} (P : FlockingParams)
    (qi qj vi vj : AgentVec d) : AgentVec d :=
  -(P.B * P.wD ‖qi - qj‖) • (vi - vj)

/-- Net ambient dissipative force `f_i^D(Q, V) = ∑_{j ≠ i} f_{ij}^D`. -/
noncomputable def dissipativeForce {N d : ℕ} (P : FlockingParams)
    (Q V : AgentConfig N d) (i : Fin N) : AgentVec d :=
  ∑ j ∈ Finset.univ.erase i, pairDissipativeForce P (Q i) (Q j) (V i) (V j)

/-- Proximity graph edge weight `σ(i, j) = B w_D(|q_i - q_j|)` for `i ≠ j`. -/
noncomputable def proximityWeight {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (i j : Fin N) : ℝ :=
  if i = j then 0 else P.B * P.wD ‖Q i - Q j‖

/-- Proximity graph `𝒢(Q)` on `Fin N`. -/
def proximityGraph {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ‖Q i - Q j‖ ≤ P.rD
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (norm_sub_rev _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma proximityGraph_adj {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) (i j : Fin N) :
    (proximityGraph P Q).Adj i j ↔ i ≠ j ∧ ‖Q i - Q j‖ ≤ P.rD := by
  rfl

@[simp]
lemma pairDissipativeForce_self {d : ℕ} (P : FlockingParams) (q v : AgentVec d) :
    pairDissipativeForce P q q v v = 0 := by
  simp [pairDissipativeForce]

lemma pairDissipativeForce_skew {d : ℕ} (P : FlockingParams) (qi qj vi vj : AgentVec d) :
    pairDissipativeForce P qj qi vj vi = -pairDissipativeForce P qi qj vi vj := by
  rw [pairDissipativeForce, pairDissipativeForce, norm_sub_rev, neg_smul, neg_smul, neg_neg,
    ← smul_neg, neg_sub]

lemma dissipativeForce_eq_sum_univ {N d : ℕ} (P : FlockingParams)
    (Q V : AgentConfig N d) (i : Fin N) :
    dissipativeForce P Q V i =
      ∑ j : Fin N, pairDissipativeForce P (Q i) (Q j) (V i) (V j) := by
  rw [dissipativeForce, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ pairDissipativeForce P (Q i) (Q j) (V i) (V j)) (Finset.mem_univ i)]
  simp

lemma dissipativeForce_shift {N d : ℕ} (P : FlockingParams)
    (Q V : AgentConfig N d) (cq cv : AgentVec d) (i : Fin N) :
    dissipativeForce P (fun j ↦ Q j + cq) (fun j ↦ V j + cv) i = dissipativeForce P Q V i := by
  simp only [dissipativeForce, pairDissipativeForce, add_sub_add_right_eq_sub]

lemma sum_dissipativeForce_eq_zero {N d : ℕ} (P : FlockingParams) (Q V : AgentConfig N d) :
    ∑ i : Fin N, dissipativeForce P Q V i = 0 := by
  simp_rw [dissipativeForce_eq_sum_univ]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, pairDissipativeForce P (Q i) (Q j) (V i) (V j) =
      - ∑ i : Fin N, ∑ j : Fin N, pairDissipativeForce P (Q i) (Q j) (V i) (V j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ pairDissipativeForce_skew P (Q i) (Q j) (V i) (V j)
  have htwo : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
      pairDissipativeForce P (Q i) (Q j) (V i) (V j) = 0 := by
    rw [two_smul]
    nth_rw 1 [hswap]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

lemma inner_dissipativeForce_eq_quadForm {N d : ℕ} (P : FlockingParams) (Q V : AgentConfig N d) :
    - ∑ i : Fin N, inner ℝ (V i) (dissipativeForce P Q V i) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P Q i j * ‖V i - V j‖ ^ 2 := by
  classical
  have hterm : ∀ i : Fin N, - inner ℝ (V i) (dissipativeForce P Q V i) =
      ∑ j : Fin N, proximityWeight P Q i j * inner ℝ (V i) (V i - V j) := fun i ↦ by
    rw [dissipativeForce_eq_sum_univ, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hp : proximityWeight P Q i i = 0 := by simp [proximityWeight]
      rw [pairDissipativeForce_self, inner_zero_right, neg_zero, hp, zero_mul]
    · have hp : proximityWeight P Q i j = P.B * P.wD ‖Q i - Q j‖ := by
        simp [proximityWeight, hij]
      rw [hp, pairDissipativeForce, neg_smul, inner_neg_right, inner_smul_right, neg_neg]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hsymm : ∀ i j : Fin N, proximityWeight P Q j i = proximityWeight P Q i j := fun i j ↦ by
    by_cases h : i = j
    · subst h; rfl
    · simp [proximityWeight, h, Ne.symm h, norm_sub_rev]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, proximityWeight P Q i j * inner ℝ (V i) (V i - V j) =
      ∑ i : Fin N, ∑ j : Fin N, proximityWeight P Q i j * (- inner ℝ (V j) (V i - V j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm, ← neg_sub (V i) (V j), inner_neg_right, mul_neg]
  have hadd : (2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      proximityWeight P Q i j * inner ℝ (V i) (V i - V j) =
      ∑ i : Fin N, ∑ j : Fin N, proximityWeight P Q i j * ‖V i - V j‖ ^ 2 := by
    rw [two_mul]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ‖V i - V j‖ ^ 2 = inner ℝ (V i) (V i - V j) + (- inner ℝ (V j) (V i - V j)) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      ring
    rw [hsq]; ring
  linarith

lemma inner_dissipativeForce_nonpos {N d : ℕ} (P : FlockingParams) (Q V : AgentConfig N d) :
    ∑ i : Fin N, inner ℝ (V i) (dissipativeForce P Q V i) ≤ 0 := by
  have h := inner_dissipativeForce_eq_quadForm P Q V
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      proximityWeight P Q i j * ‖V i - V j‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    refine mul_nonneg ?_ (sq_nonneg _)
    by_cases h0 : i = j
    · simp [proximityWeight, h0]
    · simp [proximityWeight, h0, mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _))]
  linarith

/-! ### 3. Self-propulsion forces and attractive potential -/

/-- Position alignment force `u^P(y) = -h(|y|) y`. -/
noncomputable def posAlignmentForce {d : ℕ} (P : FlockingParams) (y : AgentVec d) : AgentVec d :=
  -(hGen P ‖y‖) • y

/-- Velocity alignment force `u^V(y) = -g(|y|) y`. -/
noncomputable def velAlignmentForce {d : ℕ} (P : FlockingParams) (y : AgentVec d) : AgentVec d :=
  -(gGen P ‖y‖) • y

/-- Total self-propulsion navigational feedback force `u_i = u^P(q_i - q_l) + u^V(v_i - v_l)`. -/
noncomputable def selfPropulsionForce {d : ℕ} (P : FlockingParams)
    (qi ql vi vl : AgentVec d) : AgentVec d :=
  posAlignmentForce P (qi - ql) + velAlignmentForce P (vi - vl)

lemma posAlignmentForce_def {d : ℕ} (P : FlockingParams) (y : AgentVec d) :
    posAlignmentForce P y = -(hGen P ‖y‖) • y := by
  rfl

lemma velAlignmentForce_def {d : ℕ} (P : FlockingParams) (y : AgentVec d) :
    velAlignmentForce P y = -(gGen P ‖y‖) • y := by
  rfl

lemma selfPropulsionForce_def {d : ℕ} (P : FlockingParams)
    (qi ql vi vl : AgentVec d) :
    selfPropulsionForce P qi ql vi vl =
      posAlignmentForce P (qi - ql) + velAlignmentForce P (vi - vl) := by
  rfl

@[simp]
lemma posAlignmentForce_of_norm_le {d : ℕ} (P : FlockingParams) {y : AgentVec d}
    (hy : ‖y‖ ≤ P.r0) : posAlignmentForce P y = 0 := by
  simp [posAlignmentForce, hy]

@[simp]
lemma velAlignmentForce_of_norm_le {d : ℕ} (P : FlockingParams) {y : AgentVec d}
    (hy : ‖y‖ ≤ P.v0) : velAlignmentForce P y = 0 := by
  simp [velAlignmentForce, hy]

lemma inner_velAlignmentForce_eq {d : ℕ} (P : FlockingParams) (y : AgentVec d) :
    inner ℝ y (velAlignmentForce P y) = - gGen P ‖y‖ * ‖y‖ ^ 2 := by
  rw [velAlignmentForce, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    neg_mul]

/-- Radial attractive potential `ψ_P(s) = ∫_0^s h(r) r dr`. -/
noncomputable def singleAttractivePotential (P : FlockingParams) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, hGen P r * r

/-- Collective virtual attractive potential `Φ(Q, q_l) = ∑_i ψ_P(|q_i - q_l|)`. -/
noncomputable def attractivePotential {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (ql : AgentVec d) : ℝ :=
  ∑ i : Fin N, singleAttractivePotential P ‖Q i - ql‖

lemma singleAttractivePotential_nonneg (P : FlockingParams) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ singleAttractivePotential P s := by
  rw [singleAttractivePotential]
  refine integral_nonneg hs fun r _ ↦ ?_
  exact mul_nonneg (hGen_nonneg P r) (by linarith [‹r ∈ Set.Icc 0 s›.1])

lemma attractivePotential_nonneg {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (ql : AgentVec d) :
    0 ≤ attractivePotential P Q ql :=
  Finset.sum_nonneg fun _ _ ↦ singleAttractivePotential_nonneg P (norm_nonneg _)

/-- Coercivity of the attractive potential: when `α > 0` and
`h` is continuous, `ψ_P(s) → +∞` as `s → +∞`. -/
theorem tendsto_singleAttractivePotential_atTop (P : FlockingParams)
    (hh_cont : Continuous (hGen P)) (hα : 0 < P.α) :
    Tendsto (singleAttractivePotential P) atTop atTop := by
  let s₁ := P.r0 + 1
  have hs₁_gt : P.r0 < s₁ := by simp [s₁]
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt P.hr0 hs₁_gt
  let c := P.α * P.k s₁
  have hc_pos : 0 < c := mul_pos hα (P.hk_pos s₁ hs₁_gt)
  have hint_cont : Continuous (fun r ↦ hGen P r * r) := hh_cont.mul continuous_id
  rw [tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨max s₁ (s₁ + max 0 B / c), fun s hs ↦ ?_⟩
  have hs_ge_s₁ : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs_ge_B : s₁ + max 0 B / c ≤ s := le_trans (le_max_right _ _) hs
  have hsplit : singleAttractivePotential P s =
      (∫ r in (0 : ℝ)..s₁, hGen P r * r) + (∫ r in s₁..s, hGen P r * r) := by
    rw [singleAttractivePotential,
      ← integral_add_adjacent_intervals (hint_cont.intervalIntegrable _ _)
        (hint_cont.intervalIntegrable _ _)]
  have hfirst : 0 ≤ ∫ r in (0 : ℝ)..s₁, hGen P r * r :=
    integral_nonneg hs₁_pos.le fun r hr ↦ mul_nonneg (hGen_nonneg P r) hr.1
  have hmono_int : ∫ _r in s₁..s, c ≤ ∫ r in s₁..s, hGen P r * r := by
    refine integral_mono_on hs_ge_s₁ intervalIntegrable_const (hint_cont.intervalIntegrable _ _)
      fun r hr ↦ ?_
    have hr_gt : P.r0 < r := lt_of_lt_of_le hs₁_gt hr.1
    have hr_pos : 0 < r := lt_of_le_of_lt P.hr0 hr_gt
    rw [hGen_of_gt P hr_gt, mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
    have hkr : P.k s₁ ≤ P.k r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact le_rfl
      · exact (P.hk_mono hs₁_gt hr_gt hlt).le
    exact mul_le_mul_of_nonneg_left hkr hα.le
  have hconst : ∫ _r in s₁..s, c = (s - s₁) * c := by simp
  have hB_le : B ≤ (s - s₁) * c := by
    have hmax : max 0 B / c ≤ s - s₁ := by linarith
    have hmul : max 0 B ≤ (s - s₁) * c := (div_le_iff₀ hc_pos).mp hmax
    exact le_trans (le_max_right 0 B) hmul
  linarith

/-- Norm coercivity of the collective attractive potential:
sublevel sets of `Φ` are norm-bounded in every agent coordinate. -/
theorem exists_norm_bound_of_attractivePotential_le {N d : ℕ} (P : FlockingParams)
    (hh_cont : Continuous (hGen P)) (hα : 0 < P.α) (E₀ : ℝ) :
    ∃ R > 0, ∀ (Q : AgentConfig N d) (ql : AgentVec d),
      attractivePotential P Q ql ≤ E₀ → ∀ i : Fin N, ‖Q i - ql‖ ≤ R := by
  have htend := tendsto_singleAttractivePotential_atTop P hh_cont hα
  rw [tendsto_atTop] at htend
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend (max E₀ 0 + 1))
  refine ⟨max R₀ 1, by positivity, fun Q ql hle i ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hge_R₀ : R₀ ≤ ‖Q i - ql‖ := le_trans (le_max_left _ _) hgt.le
  have hterm : max E₀ 0 + 1 ≤ singleAttractivePotential P ‖Q i - ql‖ := hR₀ _ hge_R₀
  have hle_sum : singleAttractivePotential P ‖Q i - ql‖ ≤ attractivePotential P Q ql := by
    rw [attractivePotential]
    exact Finset.single_le_sum
      (f := fun j : Fin N ↦ singleAttractivePotential P ‖Q j - ql‖)
      (fun j _ ↦ singleAttractivePotential_nonneg P (norm_nonneg _))
      (Finset.mem_univ i)
  linarith [le_max_left E₀ 0]

/-! ### 4. Governing equations and Flocking Definitions -/

/-- Virtual leading agent trajectory `(q_l, v_l)` with acceleration `f^L`. -/
def IsVirtualLeader {d : ℕ} (ql vl fL : ℝ → AgentVec d) : Prop :=
  ContDiff ℝ 1 fL ∧ ∀ t ≥ 0, HasDerivAt ql (vl t) t ∧ HasDerivAt vl (fL t) t

/-- Solution `(Q, V)` of the Newton collective motion equations
tracking `(q_l, v_l)`. -/
def IsModelSolution {N d : ℕ} (P : FlockingParams)
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ Q τ i) (V t i) t ∧
    HasDerivAt (fun τ ↦ V τ i)
      (P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
        selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t))) t

/-- Solution `(X, W)` of the moving-frame dynamics centered at the
virtual leader, where `x_i = q_i - q_l` and `w_i = v_i - v_l`. -/
def IsMovingFrameSolution {N d : ℕ} (P : FlockingParams)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
    HasDerivAt (fun τ ↦ W τ i)
      (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t) t

/-- Equivalence between the laboratory-frame governing equations and
the moving-frame equations. -/
theorem isModelSolution_iff_isMovingFrameSolution {N d : ℕ} (P : FlockingParams)
    {ql vl fL : ℝ → AgentVec d} (hL : IsVirtualLeader ql vl fL)
    (Q V : ℝ → AgentConfig N d) :
    IsModelSolution P ql vl Q V ↔
      IsMovingFrameSolution P fL (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) := by
  constructor
  · intro hsol t ht i
    obtain ⟨hq, hv⟩ := hsol t ht i
    obtain ⟨hql, hvl⟩ := hL.2 t ht
    refine ⟨hq.sub hql, ?_⟩
    have hshiftC :
        conservativeForce P (fun j ↦ Q t j - ql t) i = conservativeForce P (Q t) i := by
      simpa [sub_eq_add_neg] using conservativeForce_shift P (Q t) (-ql t) i
    have hshiftD : dissipativeForce P (fun j ↦ Q t j - ql t) (fun j ↦ V t j - vl t) i =
        dissipativeForce P (Q t) (V t) i := by
      simpa [sub_eq_add_neg] using dissipativeForce_shift P (Q t) (V t) (-ql t) (-vl t) i
    rw [hshiftC, hshiftD,
      add_assoc (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i)]
    exact hv.sub hvl
  · intro hmov t ht i
    obtain ⟨hx, hw⟩ := hmov t ht i
    obtain ⟨hql, hvl⟩ := hL.2 t ht
    refine ⟨?_, ?_⟩
    · have hadd := hx.add hql
      have hfn : ((fun τ ↦ Q τ i - ql τ) + ql) = fun τ ↦ Q τ i := by
        ext τ; simp
      rwa [hfn, sub_add_cancel] at hadd
    · have hshiftC :
          conservativeForce P (fun j ↦ Q t j - ql t) i = conservativeForce P (Q t) i := by
        simpa [sub_eq_add_neg] using conservativeForce_shift P (Q t) (-ql t) i
      have hshiftD : dissipativeForce P (fun j ↦ Q t j - ql t) (fun j ↦ V t j - vl t) i =
          dissipativeForce P (Q t) (V t) i := by
        simpa [sub_eq_add_neg] using dissipativeForce_shift P (Q t) (V t) (-ql t) (-vl t) i
      have hw' := hw.add hvl
      have hfn : ((fun τ ↦ V τ i - vl τ) + vl) = fun τ ↦ V τ i := by
        ext τ; simp
      rw [hfn, sub_add_cancel, hshiftC, hshiftD,
        add_assoc (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i)] at hw'
      exact hw'

/-- Approximate flocking (`\label{diss:def:flocking}`(a)): uniform eventual bounds on position
and velocity deviations from the virtual leader. -/
def ExhibitsApproxFlocking {N d : ℕ} (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) : Prop :=
  ∃ R > 0, ∃ Vmax > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N,
    ‖Q t i - ql t‖ ≤ R ∧ ‖V t i - vl t‖ ≤ Vmax

/-- Exact flocking (`\label{diss:def:flocking}`(b)): approximate flocking together with pairwise
asymptotic velocity alignment `|v_i(t) - v_j(t)| → 0`. -/
def ExhibitsExactFlocking {N d : ℕ} (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) : Prop :=
  ExhibitsApproxFlocking ql vl Q V ∧
    ∀ i j : Fin N, Tendsto (fun t ↦ ‖V t i - V t j‖) atTop (𝓝 0)

/-- Proper exact flocking (`\label{diss:def:flocking}`(c)): exact flocking together with velocity
matching to the virtual leader `|v_i(t) - v_l(t)| → 0`. -/
def ExhibitsProperExactFlocking {N d : ℕ} (ql vl : ℝ → AgentVec d)
    (Q V : ℝ → AgentConfig N d) : Prop :=
  ExhibitsExactFlocking ql vl Q V ∧
    ∀ i : Fin N, Tendsto (fun t ↦ ‖V t i - vl t‖) atTop (𝓝 0)

/-- Moving-frame characterization of approximate flocking (`\label{diss:def:flocking}`(a)). -/
def MovingFrameApproxFlocking {N d : ℕ} (X W : ℝ → AgentConfig N d) : Prop :=
  ∃ R > 0, ∃ Vmax > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N, ‖X t i‖ ≤ R ∧ ‖W t i‖ ≤ Vmax

/-- Moving-frame characterization of exact flocking (`\label{diss:def:flocking}`(b)). -/
def MovingFrameExactFlocking {N d : ℕ} (X W : ℝ → AgentConfig N d) : Prop :=
  MovingFrameApproxFlocking X W ∧
    ∀ i j : Fin N, Tendsto (fun t ↦ ‖W t i - W t j‖) atTop (𝓝 0)

/-- Moving-frame characterization of proper exact flocking (`\label{diss:def:flocking}`(c)). -/
def MovingFrameProperExactFlocking {N d : ℕ} (X W : ℝ → AgentConfig N d) : Prop :=
  MovingFrameExactFlocking X W ∧
    ∀ i : Fin N, Tendsto (fun t ↦ ‖W t i‖) atTop (𝓝 0)

@[simp]
lemma exhibitsApproxFlocking_iff_movingFrame {N d : ℕ}
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) :
    ExhibitsApproxFlocking ql vl Q V ↔
      MovingFrameApproxFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) := by
  rfl

@[simp]
lemma exhibitsExactFlocking_iff_movingFrame {N d : ℕ}
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) :
    ExhibitsExactFlocking ql vl Q V ↔
      MovingFrameExactFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) := by
  simp [ExhibitsExactFlocking, MovingFrameExactFlocking, sub_sub_sub_cancel_right]

@[simp]
lemma exhibitsProperExactFlocking_iff_movingFrame {N d : ℕ}
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) :
    ExhibitsProperExactFlocking ql vl Q V ↔
      MovingFrameProperExactFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) := by
  simp [ExhibitsProperExactFlocking, MovingFrameProperExactFlocking]

/-- Sufficient criterion for proper exact flocking from moving-frame position boundedness and
velocity convergence to zero (Section 3, p. 5). -/
theorem movingFrameProperExactFlocking_of_tendsto_zero {N d : ℕ}
    {X W : ℝ → AgentConfig N d}
    (hX : ∃ R > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N, ‖X t i‖ ≤ R)
    (hW : ∀ i : Fin N, Tendsto (fun t ↦ ‖W t i‖) atTop (𝓝 0)) :
    MovingFrameProperExactFlocking X W := by
  classical
  obtain ⟨R, hR, T, hT, hXbound⟩ := hX
  have hW_ev : ∀ i : Fin N, ∀ᶠ t in atTop, ‖W t i‖ ≤ 1 := fun i ↦
    (hW i).eventually (ge_mem_nhds zero_lt_one)
  have hW_all : ∀ᶠ t in atTop, ∀ i : Fin N, ‖W t i‖ ≤ 1 :=
    Filter.eventually_all.mpr hW_ev
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hW_all
  have happrox : MovingFrameApproxFlocking X W :=
    ⟨R, hR, 1, zero_lt_one, max T (max T₁ 0), le_trans (le_max_right T₁ 0) (le_max_right _ _),
      fun t ht i ↦ ⟨hXbound t (le_trans (le_max_left _ _) ht) i,
        hT₁ t (le_trans (le_trans (le_max_left T₁ 0) (le_max_right _ _)) ht) i⟩⟩
  refine ⟨⟨happrox, fun i j ↦ ?_⟩, hW⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le (W t i) (W t j)) ?_
  simpa using (hW i).add (hW j)

/-! ### 5. Additional `_def` and `_iff` API lemmas -/

lemma pairRepulsivePotential_def (P : FlockingParams) (s : ℝ) :
    pairRepulsivePotential P s = P.A * ∫ r in s..max s P.rC, P.wC r * r := by
  rfl

lemma repulsivePotential_def {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) :
    repulsivePotential P Q = (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖Q i - Q j‖ := by
  rfl

lemma pairDissipativeForce_def {d : ℕ} (P : FlockingParams)
    (qi qj vi vj : AgentVec d) :
    pairDissipativeForce P qi qj vi vj = -(P.B * P.wD ‖qi - qj‖) • (vi - vj) := by
  rfl

lemma dissipativeForce_def {N d : ℕ} (P : FlockingParams)
    (Q V : AgentConfig N d) (i : Fin N) :
    dissipativeForce P Q V i =
      ∑ j ∈ Finset.univ.erase i, pairDissipativeForce P (Q i) (Q j) (V i) (V j) := by
  rfl

lemma proximityWeight_def {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (i j : Fin N) :
    proximityWeight P Q i j = if i = j then 0 else P.B * P.wD ‖Q i - Q j‖ := by
  rfl

lemma singleAttractivePotential_def (P : FlockingParams) (s : ℝ) :
    singleAttractivePotential P s = ∫ r in (0 : ℝ)..s, hGen P r * r := by
  rfl

lemma attractivePotential_def {N d : ℕ} (P : FlockingParams)
    (Q : AgentConfig N d) (ql : AgentVec d) :
    attractivePotential P Q ql = ∑ i : Fin N, singleAttractivePotential P ‖Q i - ql‖ := by
  rfl

lemma isVirtualLeader_iff {d : ℕ} (ql vl fL : ℝ → AgentVec d) :
    IsVirtualLeader ql vl fL ↔
      ContDiff ℝ 1 fL ∧ ∀ t ≥ 0, HasDerivAt ql (vl t) t ∧ HasDerivAt vl (fL t) t := by
  rfl

lemma isModelSolution_iff {N d : ℕ} (P : FlockingParams)
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) :
    IsModelSolution P ql vl Q V ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ Q τ i) (V t i) t ∧
        HasDerivAt (fun τ ↦ V τ i)
          (P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
            selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t))) t := by
  rfl

lemma isMovingFrameSolution_iff {N d : ℕ} (P : FlockingParams)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) :
    IsMovingFrameSolution P fL X W ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
        HasDerivAt (fun τ ↦ W τ i)
          (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t) t := by
  rfl

lemma movingFrameApproxFlocking_iff {N d : ℕ} (X W : ℝ → AgentConfig N d) :
    MovingFrameApproxFlocking X W ↔
      ∃ R > 0, ∃ Vmax > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N, ‖X t i‖ ≤ R ∧ ‖W t i‖ ≤ Vmax := by
  rfl

lemma movingFrameExactFlocking_iff {N d : ℕ} (X W : ℝ → AgentConfig N d) :
    MovingFrameExactFlocking X W ↔
      MovingFrameApproxFlocking X W ∧
        ∀ i j : Fin N, Tendsto (fun t ↦ ‖W t i - W t j‖) atTop (𝓝 0) := by
  rfl

lemma movingFrameProperExactFlocking_iff {N d : ℕ} (X W : ℝ → AgentConfig N d) :
    MovingFrameProperExactFlocking X W ↔
      MovingFrameExactFlocking X W ∧
        ∀ i : Fin N, Tendsto (fun t ↦ ‖W t i‖) atTop (𝓝 0) := by
  rfl

end

end Papers.arxiv_2311_05181
