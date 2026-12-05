module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.AKKT
public import Papers.arxiv_2312_15706.Defs
public import Papers.arxiv_2312_15706.FirstOrderCQs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Approximate S-Stationarity and AS-Regularity for $\ell_0$-Sparse Programs

Sequential first-order optimality conditions and outer-semicontinuous cone regularity (Section 5)
for Christian Kanzow and Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse
Optimization Problems* (`arXiv:2312.15706`, `main_penalty.tex`):

1. **Approximate S-stationarity (`IsASStationary`)**: sequential stationarity on support
   coordinates $i \notin I_0(x^*)$ with asymptotic complementarity
   $\min(-g_i(x^k), \lambda_i^k) \to 0$, equivalence with `spLagrangian` gradients, zeroing of
   inactive multipliers (`IsASStationary.exists_zero_inactive`), and exact equivalence with AKKT
   stationarity of the tightened nonlinear program (`isASStationary_iff_tightenedNLP_isAKKTPoint`).
2. **Unqualified AS-stationarity necessity (`isASStationary_of_isLocalMinOn_spo`)**: every local
   minimizer of $f(x) + \rho \|x\|_0$ on $X$ with $C^1$ problem data at $x^*$ is an
   AS-stationary point without any constraint qualification.
3. **Selective sharpness and S-stationarity separation examples**:
   - `\label{Eq:AS-Stationarity}` (`asBallProgram`): for $\min \sum_i x_i + \rho \|x\|_0$ subject
     to $\|x\|_2^2 \le 1$, $x \ge 0$ with $0 \le \rho$, the origin $0$ is the unique global
     minimizer, unique local minimizer, and unique AS-stationary point.
   - `\label{Ex:Counter-S-AS}` (`asCounterProgram`): for $\min x_0 + \rho \|x\|_0$ subject to
     $\frac{1}{2}\|x - e\|_2^2 = 0$, $x \ge 0$ in dimension $n + 1$, the all-ones vector $e$ is the
     unique feasible point, unique global/local minimizer, and an AS-stationary point witnessed by
     $x^k = (1 - \frac{1}{k+1}, 1, \dots, 1)$ and $\mu^k = k + 1$, yet admits no multipliers with
     vanishing first SP-Lagrangian gradient coordinate at $e$.
4. **AS-regularity (`asCone`, `HasASRegularity`) & CQ hierarchy**: support-projected cone outer
   semicontinuity, exact equivalence `hasASRegularity_iff_tightenedNLP_hasAKKTRegularity`,
   S-stationarity recovery and minimal-CQ characterization (`\label{Thm:Char-S-Stat}`:
   `isSPSStationary_of_isASStationary_hasASRegularity`, `hasASRegularity_iff_forall_obj`), and
   `HasSPRCPLD.hasASRegularity`.

## Main declarations

- `SparseProgram.IsASStationary`, `isASStationary_def`,
  `isASStationary_iff`, `IsASStationary.isFeasible`, `isASStationary_iff_spLagrangian`,
  `IsASStationary.exists_zero_inactive`, `isASStationary_iff_tightenedNLP_isAKKTPoint`.
- `SparseProgram.isASStationary_of_isLocalMinOn_spo`.
- `asBallProgram`, `isFeasible_asBallProgram_iff`,
  `isGlobalMinOn_spo_asBallProgram_iff`, `isLocalMinOn_spo_asBallProgram_iff`,
  `isASStationary_asBallProgram_iff`.
- `allOnesVec`, `asCounterProgram`,
  `isFeasible_asCounterProgram_iff`, `isGlobalMinOn_spo_asCounterProgram`,
  `isASStationary_asCounterProgram_allOnesVec`, `asCounterProgram_explicit_asStationary_witness`,
  `not_exists_spStationary_multipliers_asCounterProgram`.
- `SparseProgram.asCone`, `asCone_def`, `mem_asCone_iff`,
  `SparseProgram.HasASRegularity`, `hasASRegularity_def`,
  `hasASRegularity_iff`, `mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone`,
  `hasASRegularity_iff_tightenedNLP_hasAKKTRegularity`,
  `isSPSStationary_of_isASStationary_hasASRegularity`,
  `isSPSStationary_of_isASStationary_hasASRegularity_of_contDiffAt`,
  `hasASRegularity_iff_forall_obj`, `HasSPRCPLD.hasASRegularity`,
  `HasSPRCPLD.hasASRegularity_of_contDiffAt`.

## Source correspondence

Anchored to `main_penalty.tex`:

- `\label{Def:AS-stationarity}`: `SparseProgram.IsASStationary`, `isASStationary_def`,
  `isASStationary_iff`, `isASStationary_iff_spLagrangian`, `IsASStationary.exists_zero_inactive`,
  `isASStationary_iff_tightenedNLP_isAKKTPoint`.
- `\label{Thm:MinIsAS-Stationary}`: `SparseProgram.isASStationary_of_isLocalMinOn_spo`.
- `\label{Eq:AS-Stationarity}`: `asBallProgram`, `isFeasible_asBallProgram_iff`,
  `isGlobalMinOn_spo_asBallProgram_iff`, `isLocalMinOn_spo_asBallProgram_iff`,
  `isASStationary_asBallProgram_iff`.
- `\label{Ex:Counter-S-AS}`: `allOnesVec`, `asCounterProgram`, `isFeasible_asCounterProgram_iff`,
  `isGlobalMinOn_spo_asCounterProgram`, `isASStationary_asCounterProgram_allOnesVec`,
  `asCounterProgram_explicit_asStationary_witness`,
  `not_exists_spStationary_multipliers_asCounterProgram`.
- Unlabelled AS-regularity definition (`main_penalty.tex`, lines 1853–1882):
  `SparseProgram.asCone`, `asCone_def`, `mem_asCone_iff`, `SparseProgram.HasASRegularity`,
  `hasASRegularity_def`, `hasASRegularity_iff`,
  `mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone`,
  `hasASRegularity_iff_tightenedNLP_hasAKKTRegularity`.
- `\label{Thm:Char-S-Stat}`: `isSPSStationary_of_isASStationary_hasASRegularity`,
  `hasASRegularity_iff_forall_obj`.
- `\label{Thm:SPRCPLD-ASREGULARITY}`: `HasSPRCPLD.hasASRegularity`,
  `HasSPRCPLD.hasASRegularity_of_contDiffAt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

/-! ### 1. Euclidean Coordinate and Norm Gradient Helpers -/

section CoordHelpers

variable {n : ℕ}

private lemma hasGradientAt_coord (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma gradient_coord_eq_single (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x = EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_coord i x).gradient

private lemma fderiv_neg_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    fderiv ℝ (fun z ↦ -f z) x = -fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact hf.hasFDerivAt.neg.fderiv
  · have hnf : ¬ DifferentiableAt ℝ (fun z ↦ -f z) x := fun h ↦
      hf (by
        have hnn := h.neg
        rwa [show -(fun z ↦ -f z) = f from funext fun _ ↦ neg_neg _] at hnn)
    simp [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf]

private lemma gradient_neg_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    ∇ (fun z ↦ -f z) x = -∇ f x := by
  rw [gradient, gradient, fderiv_neg_apply, map_neg]

private lemma euclidean_sum_apply {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
  simp

private lemma sum_subtype_zero_coord_apply (xStar : EuclideanSpace ℝ (Fin n))
    (γ : {i : Fin n // xStar i = 0} → ℝ) (j : Fin n) :
    (∑ i : {i : Fin n // xStar i = 0}, γ i • EuclideanSpace.single i.1 (1 : ℝ)) j =
      if hj : xStar j = 0 then γ ⟨j, hj⟩ else 0 := by
  classical
  rw [euclidean_sum_apply]
  by_cases hj : xStar j = 0
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hjb : j ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm)
      simp [hjb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hjb : j ≠ b.1 := fun h ↦ hj (h ▸ b.2)
    simp [hjb]

private lemma tendsto_euclidean_zero_iff {u : ℕ → EuclideanSpace ℝ (Fin n)} :
    Tendsto u atTop (𝓝 0) ↔ ∀ i : Fin n, Tendsto (fun k ↦ u k i) atTop (𝓝 0) := by
  constructor
  · intro hu i
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0).comp hu).congr fun _ ↦ rfl
  · intro hcoord
    have heq : u = fun k ↦ ∑ i : Fin n, u k i • EuclideanSpace.single i (1 : ℝ) := by
      ext k j
      rw [euclidean_sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hji : j ≠ i := hij.symm
        simp [hji]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [heq, show (0 : EuclideanSpace ℝ (Fin n)) = ∑ _i : Fin n, (0 : EuclideanSpace ℝ (Fin n))
      from by simp]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simpa using (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma hasGradientAt_sum_coords (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i)
      (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i)
      (∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine hf.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]

private lemma hasGradientAt_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_half_norm_sub_sq (a x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) (x - a) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((hasFDerivAt_id x).sub_const a).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

end CoordHelpers

namespace SparseProgram

/-! ### 2. Approximate S-Stationarity and Tightened NLP Equivalence -/

section ASStationarity

variable {n m p : ℕ}

/-- **Approximate S-stationarity (AS-stationarity)** at `xStar`: `xStar` is feasible for `P` and
there exist sequences `xSeq → xStar`, `lamSeq ≥ 0`, and `μSeq` such that every support coordinate
`i ∉ zeroIndices xStar` of the SP-Lagrangian gradient expression tends to `0` and
`min (-P.ineqCon i (xSeq k)) (lamSeq k i) → 0` for all `i : Fin m`. -/
def IsASStationary (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ),
      Tendsto xSeq atTop (𝓝 xStar) ∧
      (∀ k i, 0 ≤ lamSeq k i) ∧
      (∀ i, i ∉ zeroIndices xStar →
        Tendsto (fun k ↦ (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
          (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i) atTop (𝓝 0)) ∧
      (∀ i, Tendsto (fun k ↦ min (-P.ineqCon i (xSeq k)) (lamSeq k i)) atTop (𝓝 0))

lemma isASStationary_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsASStationary xStar =
      (P.IsFeasible xStar ∧
        ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ),
          Tendsto xSeq atTop (𝓝 xStar) ∧
          (∀ k i, 0 ≤ lamSeq k i) ∧
          (∀ i, i ∉ zeroIndices xStar →
            Tendsto (fun k ↦ (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
              (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i) atTop (𝓝 0)) ∧
          (∀ i, Tendsto (fun k ↦ min (-P.ineqCon i (xSeq k)) (lamSeq k i)) atTop (𝓝 0))) := rfl

@[simp, grind =] lemma isASStationary_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsASStationary xStar ↔
      P.IsFeasible xStar ∧
        ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ),
          Tendsto xSeq atTop (𝓝 xStar) ∧
          (∀ k i, 0 ≤ lamSeq k i) ∧
          (∀ i, i ∉ zeroIndices xStar →
            Tendsto (fun k ↦ (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
              (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i) atTop (𝓝 0)) ∧
          (∀ i, Tendsto (fun k ↦ min (-P.ineqCon i (xSeq k)) (lamSeq k i)) atTop (𝓝 0)) := Iff.rfl

/-- Feasibility projection from `SparseProgram.IsASStationary`. -/
theorem IsASStationary.isFeasible {P : SparseProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsASStationary xStar) : P.IsFeasible xStar := h.1

/-- Equivalent `spLagrangian`-gradient formulation of `IsASStationary` when `P.obj`, `P.ineqCon`,
and `P.eqCon` are differentiable in a neighborhood of `xStar`. -/
theorem isASStationary_iff_spLagrangian (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ P.obj x)
    (hIneq : ∀ i, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (P.ineqCon i) x)
    (hEq : ∀ j, ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (P.eqCon j) x) :
    P.IsASStationary xStar ↔
      P.IsFeasible xStar ∧
        ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ),
          Tendsto xSeq atTop (𝓝 xStar) ∧
          (∀ k i, 0 ≤ lamSeq k i) ∧
          (∀ i, i ∉ zeroIndices xStar →
            Tendsto (fun k ↦ (∇ (fun y ↦ P.spLagrangian y (lamSeq k) (μSeq k)) (xSeq k)) i)
              atTop (𝓝 0)) ∧
          (∀ i, Tendsto (fun k ↦ min (-P.ineqCon i (xSeq k)) (lamSeq k i)) atTop (𝓝 0)) := by
  rw [isASStationary_iff]
  refine and_congr_right fun _ ↦ exists_congr fun xSeq ↦ exists_congr fun lamSeq ↦
    exists_congr fun μSeq ↦ and_congr_right fun hx_tend ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  have hev : ∀ᶠ k in atTop, DifferentiableAt ℝ P.obj (xSeq k) ∧
      (∀ r, DifferentiableAt ℝ (P.ineqCon r) (xSeq k)) ∧
      (∀ j, DifferentiableAt ℝ (P.eqCon j) (xSeq k)) :=
    (hx_tend.eventually hf).and ((Filter.eventually_all.2 fun r ↦ hx_tend.eventually (hIneq r)).and
      (Filter.eventually_all.2 fun j ↦ hx_tend.eventually (hEq j)))
  have hcongr : (fun k ↦ (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
      (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i) =ᶠ[atTop]
      fun k ↦ (∇ (fun y ↦ P.spLagrangian y (lamSeq k) (μSeq k)) (xSeq k)) i := by
    filter_upwards [hev] with k ⟨hfk, hgk, hhk⟩
    rw [P.gradient_spLagrangian (lamSeq k) (μSeq k) hfk hgk hhk]
  exact tendsto_congr' hcongr

/-- **Exact equivalence of AS-stationarity with AKKT of `tightenedNLP`**: at any feasible point
`xStar` of `P`, `P.IsASStationary xStar` holds if and only if `(P.tightenedNLP xStar).IsAKKTPoint
xStar`. -/
theorem isASStationary_iff_tightenedNLP_isAKKTPoint (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar) :
    P.IsASStationary xStar ↔ (P.tightenedNLP xStar).IsAKKTPoint xStar := by
  classical
  rw [isASStationary_iff, Optimization.NonlinearProgram.isAKKTPoint_iff_gradient]
  constructor
  · rintro ⟨_, xSeq, lamSeq, μSeq, hx_tend, hlam_nn, hstat, hcomp⟩
    let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      ∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
        (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))
    let γSeq : ℕ → {i : Fin n // xStar i = 0} → ℝ := fun k i ↦ vSeq k i.1
    refine ⟨hx.tightenedNLP_isFeasible, xSeq, fun k ↦ Sum.elim (-μSeq k) (γSeq k),
      lamSeq, hx_tend, hlam_nn, tendsto_euclidean_zero_iff.mpr fun i ↦ ?_, hcomp⟩
    have hvec : ∀ k, (∇ (P.tightenedNLP xStar).obj (xSeq k) -
        (∑ s, Sum.elim (-μSeq k) (γSeq k) s • ∇ ((P.tightenedNLP xStar).eqCon s) (xSeq k)) -
        (∑ r, lamSeq k r • ∇ ((P.tightenedNLP xStar).ineqCon r) (xSeq k))) i =
        vSeq k i - if hi : xStar i = 0 then γSeq k ⟨i, hi⟩ else 0 := fun k ↦ by
      rw [Fintype.sum_sum_type]
      simp only [tightenedNLP_obj, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr,
        tightenedNLP_ineqCon, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, gradient_coord_eq_single, gradient_neg_apply, smul_neg,
        sub_neg_eq_add]
      have hcoord := sum_subtype_zero_coord_apply xStar (γSeq k) i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, hcoord, vSeq]
      ring
    simp_rw [hvec]
    by_cases hi : xStar i = 0
    · simp [hi, γSeq]
    · simpa [hi, vSeq] using hstat i hi
  · rintro ⟨_, xSeq, μFullSeq, lamSeq, hx_tend, hlam_nn, hstat, hcomp⟩
    refine ⟨hx, xSeq, lamSeq, fun k j ↦ -μFullSeq k (Sum.inl j), hx_tend, hlam_nn,
      fun i hi ↦ ?_, hcomp⟩
    have hi_coord := (tendsto_euclidean_zero_iff.mp hstat) i
    refine hi_coord.congr fun k ↦ ?_
    rw [Fintype.sum_sum_type]
    simp only [tightenedNLP_obj, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr,
      tightenedNLP_ineqCon, gradient_coord_eq_single, gradient_neg_apply, smul_neg,
      Finset.sum_neg_distrib, neg_smul, sub_neg_eq_add]
    have hi' : ¬ xStar i = 0 := hi
    have hzero_coord :
        (∑ s : {s : Fin n // xStar s = 0},
          μFullSeq k (Sum.inr s) • EuclideanSpace.single s.1 (1 : ℝ)) i = 0 := by
      rw [sum_subtype_zero_coord_apply, dite_eq_right hi']
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, hzero_coord]
    ring

/-- Under continuity of `P.ineqCon` and `∇ (P.ineqCon i)` at `xStar`, any AS-stationary point
admits witness sequences `(xSeq, lamSeq, μSeq)` with `lamSeq k i = 0` for all inactive inequality
indices `i ∉ P.activeIneq xStar`. -/
theorem IsASStationary.exists_zero_inactive {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsASStationary xStar)
    (hIneqCont : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hIneqGrad : ∀ i, ContinuousAt (∇ (P.ineqCon i)) xStar) :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ),
      Tendsto xSeq atTop (𝓝 xStar) ∧
      (∀ k i, 0 ≤ lamSeq k i) ∧
      (∀ k i, i ∉ P.activeIneq xStar → lamSeq k i = 0) ∧
      (∀ i, i ∉ zeroIndices xStar →
        Tendsto (fun k ↦ (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
          (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i) atTop (𝓝 0)) ∧
      (∀ i, Tendsto (fun k ↦ min (-P.ineqCon i (xSeq k)) (lamSeq k i)) atTop (𝓝 0)) := by
  have hakkt : (P.tightenedNLP xStar).IsAKKTPoint xStar :=
    (P.isASStationary_iff_tightenedNLP_isAKKTPoint h.isFeasible).mp h
  have hCont' : ∀ i, ContinuousAt ((P.tightenedNLP xStar).ineqCon i) xStar := fun i ↦
    (hIneqCont i).neg
  have hDeriv' : ∀ i, ContinuousAt (fderiv ℝ ((P.tightenedNLP xStar).ineqCon i)) xStar := fun i ↦ by
    have hfun : fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) =
        fun y ↦ -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (P.ineqCon i) y)) := by
      ext y v
      rw [tightenedNLP_ineqCon, fderiv_neg_apply, gradient,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hfun]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
      (hIneqGrad i)).neg
  obtain ⟨xSeq, μFullSeq, lamSeq, hx_tend, hlam_nn, hlam_zero, hstat, hcomp⟩ :=
    hakkt.exists_zero_inactive hCont' hDeriv'
  have hgrad_stat : Tendsto (fun k ↦ ∇ (P.tightenedNLP xStar).obj (xSeq k) -
      (∑ s, μFullSeq k s • ∇ ((P.tightenedNLP xStar).eqCon s) (xSeq k)) -
      (∑ r, lamSeq k r • ∇ ((P.tightenedNLP xStar).ineqCon r) (xSeq k))) atTop (𝓝 0) := by
    let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    have hsymm := (e.symm.continuous.tendsto 0).comp hstat
    rw [map_zero] at hsymm
    refine hsymm.congr fun k ↦ ?_
    change e.symm (fderiv ℝ (P.tightenedNLP xStar).obj (xSeq k) -
      (∑ s, μFullSeq k s • fderiv ℝ ((P.tightenedNLP xStar).eqCon s) (xSeq k)) -
      (∑ r, lamSeq k r • fderiv ℝ ((P.tightenedNLP xStar).ineqCon r) (xSeq k))) = _
    simp only [map_sub, map_sum, map_smul]; rfl
  refine ⟨xSeq, lamSeq, fun k j ↦ -μFullSeq k (Sum.inl j), hx_tend, hlam_nn,
    fun k i hi ↦ hlam_zero k i (by simpa [activeSet_tightenedNLP] using hi), fun i hi ↦ ?_, hcomp⟩
  have hi_coord := (tendsto_euclidean_zero_iff.mp hgrad_stat) i
  refine hi_coord.congr fun k ↦ ?_
  rw [Fintype.sum_sum_type]
  simp only [tightenedNLP_obj, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr,
    tightenedNLP_ineqCon, gradient_coord_eq_single, gradient_neg_apply, smul_neg,
    Finset.sum_neg_distrib, neg_smul, sub_neg_eq_add]
  have hi' : ¬ xStar i = 0 := hi
  have hzero_coord :
      (∑ s : {s : Fin n // xStar s = 0},
        μFullSeq k (Sum.inr s) • EuclideanSpace.single s.1 (1 : ℝ)) i = 0 := by
    rw [sum_subtype_zero_coord_apply, dite_eq_right hi']
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, hzero_coord]
  ring

end ASStationarity

/-! ### 3. Unqualified AS-Stationarity of Local Minima -/

section LocalMinNecessity

variable {n m p : ℕ}

/-- **Unqualified AS-stationarity of local minima**: if `xStar`
is feasible for `P`, is a local minimizer of `spoObj P.obj ρ` on `P.feasibleSet`, and `P.obj`,
`P.ineqCon`, `P.eqCon` are $C^1$ at `xStar`, then `xStar` is an AS-stationary point of `P`. -/
theorem isASStationary_of_isLocalMinOn_spo (P : SparseProgram n m p) {ρ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 P.obj xStar)
    (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) :
    P.IsASStationary xStar := by
  rw [P.isASStationary_iff_tightenedNLP_isAKKTPoint hx]
  refine (P.tightenedNLP xStar).isAKKTPoint_of_isLocalMinOn hx.tightenedNLP_isFeasible
    (P.isLocalMinOn_tightenedNLP_of_isLocalMinOn_spo hx hmin) hf ?_ fun j ↦ (hIneq j).neg
  rintro (j | i)
  · exact hEq j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).contDiff.contDiffAt

end LocalMinNecessity

/-! ### 4. AS-Regularity and Equivalence with Tightened NLP AKKT-Regularity -/

section ASRegularity

variable {n m p : ℕ}

/-- The **AS-regularity cone** $K(x)$ relative to `xStar` evaluated at `x`: vectors `d` whose
support coordinates `j ∉ zeroIndices xStar` match an equality combination plus a nonnegative
active-inequality combination (with respect to `P.activeIneq xStar`) evaluated at `x`. -/
def asCone (P : SparseProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
    (∀ i, 0 ≤ lam i) ∧
    (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
    ∀ j, j ∉ zeroIndices xStar →
      d j = (∑ k, μ k • ∇ (P.eqCon k) x + ∑ i, lam i • ∇ (P.ineqCon i) x) j}

lemma asCone_def (P : SparseProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    P.asCone xStar x =
      {d | ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        ∀ j, j ∉ zeroIndices xStar →
          d j = (∑ k, μ k • ∇ (P.eqCon k) x + ∑ i, lam i • ∇ (P.ineqCon i) x) j} := rfl

@[simp, grind =] lemma mem_asCone_iff (P : SparseProgram n m p)
    {xStar x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ P.asCone xStar x ↔
      ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        ∀ j, j ∉ zeroIndices xStar →
          d j = (∑ k, μ k • ∇ (P.eqCon k) x + ∑ i, lam i • ∇ (P.ineqCon i) x) j := Iff.rfl

/-- **AS-regularity** at `xStar`: sequential outer semicontinuity
$\mathrm{Limsup}_{x \to x^*} K(x) \subseteq K(x^*)$ of `x ↦ P.asCone xStar x` at `xStar`. -/
def HasASRegularity (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n)),
    Tendsto xSeq atTop (𝓝 xStar) → (∀ k, dSeq k ∈ P.asCone xStar (xSeq k)) →
    Tendsto dSeq atTop (𝓝 d) → d ∈ P.asCone xStar xStar

lemma hasASRegularity_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasASRegularity xStar =
      (∀ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (dSeq : ℕ → EuclideanSpace ℝ (Fin n))
        (d : EuclideanSpace ℝ (Fin n)),
        Tendsto xSeq atTop (𝓝 xStar) → (∀ k, dSeq k ∈ P.asCone xStar (xSeq k)) →
        Tendsto dSeq atTop (𝓝 d) → d ∈ P.asCone xStar xStar) := rfl

@[simp, grind =] lemma hasASRegularity_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasASRegularity xStar ↔
      ∀ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (dSeq : ℕ → EuclideanSpace ℝ (Fin n))
        (d : EuclideanSpace ℝ (Fin n)),
        Tendsto xSeq atTop (𝓝 xStar) → (∀ k, dSeq k ∈ P.asCone xStar (xSeq k)) →
        Tendsto dSeq atTop (𝓝 d) → d ∈ P.asCone xStar xStar := Iff.rfl

/-- **Exact bridge between `asCone` and `tightenedNLP.akktCone`**: `d ∈ P.asCone xStar x` holds if
and only if `-(InnerProductSpace.toDual ℝ _ d) ∈ (P.tightenedNLP xStar).akktCone xStar x`. -/
theorem mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone (P : SparseProgram n m p)
    (xStar x d : EuclideanSpace ℝ (Fin n)) :
    d ∈ P.asCone xStar x ↔
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d) ∈
        (P.tightenedNLP xStar).akktCone xStar x := by
  classical
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  rw [mem_asCone_iff, Optimization.NonlinearProgram.mem_akktCone_iff]
  constructor
  · rintro ⟨μ, lam, hlam_nn, hlam_zero, hd_eq⟩
    let base : EuclideanSpace ℝ (Fin n) :=
      ∑ k, μ k • ∇ (P.eqCon k) x + ∑ i, lam i • ∇ (P.ineqCon i) x
    let γ : {j : Fin n // xStar j = 0} → ℝ := fun j ↦ d j.1 - base j.1
    refine ⟨Sum.elim (-μ) (-γ), lam, hlam_nn,
      fun i hi ↦ hlam_zero i (by simpa [activeSet_tightenedNLP] using hi), ?_⟩
    have hd_sum : d = base + ∑ j : {j : Fin n // xStar j = 0},
        γ j • EuclideanSpace.single j.1 (1 : ℝ) := by
      ext j
      rw [PiLp.add_apply, sum_subtype_zero_coord_apply]
      by_cases hj : xStar j = 0
      · simp [hj, γ]
      · simp [hj, base, hd_eq j hj]
    apply e.symm.injective
    rw [map_neg, LinearIsometryEquiv.symm_apply_apply, Fintype.sum_sum_type, map_add, map_add,
      map_sum, map_sum, map_sum]
    simp only [e, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr, tightenedNLP_ineqCon,
      Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, map_smul, neg_smul, Finset.sum_neg_distrib,
      fderiv_neg_apply, map_neg, smul_neg]
    have hgrad_eq : ∀ k, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (P.eqCon k) x) = ∇ (P.eqCon k) x := fun _ ↦ rfl
    have hgrad_ineq : ∀ i, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (P.ineqCon i) x) = ∇ (P.ineqCon i) x := fun _ ↦ rfl
    have hgrad_coord : ∀ j : {j : Fin n // xStar j = 0},
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z j.1) x) =
        EuclideanSpace.single j.1 (1 : ℝ) := fun j ↦ gradient_coord_eq_single j.1 x
    simp only [hgrad_eq, hgrad_ineq, hgrad_coord, hd_sum, base]
    abel
  · rintro ⟨μFull, lam, hlam_nn, hlam_zero, hw_eq⟩
    refine ⟨fun k ↦ -μFull (Sum.inl k), lam, hlam_nn,
      fun i hi ↦ hlam_zero i (by simpa [activeSet_tightenedNLP] using hi), fun j hj ↦ ?_⟩
    have hsymm := congr_arg e.symm hw_eq
    rw [map_neg, LinearIsometryEquiv.symm_apply_apply, Fintype.sum_sum_type, map_add, map_add,
      map_sum, map_sum, map_sum] at hsymm
    simp only [e, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr, tightenedNLP_ineqCon,
      map_smul, fderiv_neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib] at hsymm
    have hgrad_eq : ∀ k, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (P.eqCon k) x) = ∇ (P.eqCon k) x := fun _ ↦ rfl
    have hgrad_ineq : ∀ i, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (P.ineqCon i) x) = ∇ (P.ineqCon i) x := fun _ ↦ rfl
    have hgrad_coord : ∀ s : {s : Fin n // xStar s = 0},
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z s.1) x) =
        EuclideanSpace.single s.1 (1 : ℝ) := fun s ↦ gradient_coord_eq_single s.1 x
    simp only [hgrad_eq, hgrad_ineq, hgrad_coord] at hsymm
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hsymm
    have hj' : ¬ xStar j = 0 := hj
    have hzero_coord :
        (∑ s : {s : Fin n // xStar s = 0},
          μFull (Sum.inr s) • EuclideanSpace.single s.1 (1 : ℝ)) j = 0 := by
      rw [sum_subtype_zero_coord_apply, dite_eq_right hj']
    simp only [PiLp.neg_apply, PiLp.add_apply, hzero_coord, neg_smul, Finset.sum_neg_distrib]
      at hcoord ⊢
    linarith

/-- **Exact equivalence of AS-regularity and AKKT-regularity of `tightenedNLP`**:
`P.HasASRegularity xStar` holds if and only if `(P.tightenedNLP xStar).HasAKKTRegularity xStar`. -/
theorem hasASRegularity_iff_tightenedNLP_hasAKKTRegularity (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasASRegularity xStar ↔ (P.tightenedNLP xStar).HasAKKTRegularity xStar := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  rw [hasASRegularity_iff, Optimization.NonlinearProgram.hasAKKTRegularity_iff]
  constructor
  · intro hreg ySeq wSeq w hy_tend hw_mem hw_tend
    let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -e.symm (wSeq k)
    let d : EuclideanSpace ℝ (Fin n) := -e.symm w
    have hd_mem : ∀ k, dSeq k ∈ P.asCone xStar (ySeq k) := fun k ↦ by
      rw [P.mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone]
      simpa [dSeq, e] using hw_mem k
    have hd_tend : Tendsto dSeq atTop (𝓝 d) :=
      (e.symm.continuous.tendsto w |>.comp hw_tend).neg
    have hd_lim := (P.mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone xStar xStar d).mp
      (hreg ySeq dSeq d hy_tend hd_mem hd_tend)
    simpa [d, e] using hd_lim
  · intro hreg xSeq dSeq d hx_tend hd_mem hd_tend
    let wSeq : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fun k ↦ -e (dSeq k)
    let w : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := -e d
    have hw_mem : ∀ k, wSeq k ∈ (P.tightenedNLP xStar).akktCone xStar (xSeq k) := fun k ↦
      (P.mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone xStar (xSeq k) (dSeq k)).mp (hd_mem k)
    have hw_tend : Tendsto wSeq atTop (𝓝 w) :=
      (e.continuous.tendsto d |>.comp hd_tend).neg
    exact (P.mem_asCone_iff_neg_toDual_mem_tightenedNLP_akktCone xStar xStar d).mpr
      (hreg xSeq wSeq w hx_tend hw_mem hw_tend)

/-- **Characterization of AS-regularity (part 1)**:
if `xStar` is AS-stationary and satisfies `P.HasASRegularity xStar`, then under continuity of
`fderiv ℝ P.obj`, `P.ineqCon`, and `fderiv ℝ (P.ineqCon i)` at `xStar`, `xStar` is S-stationary. -/
theorem isSPSStationary_of_isASStationary_hasASRegularity (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (has : P.IsASStationary xStar)
    (hreg : P.HasASRegularity xStar)
    (hfDeriv : ContinuousAt (fderiv ℝ P.obj) xStar)
    (hIneqCont : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hIneqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.ineqCon i)) xStar) :
    P.IsSPSStationary xStar := by
  have hakkt : (P.tightenedNLP xStar).IsAKKTPoint xStar :=
    (P.isASStationary_iff_tightenedNLP_isAKKTPoint has.isFeasible).mp has
  have hreg_t : (P.tightenedNLP xStar).HasAKKTRegularity xStar :=
    (P.hasASRegularity_iff_tightenedNLP_hasAKKTRegularity xStar).mp hreg
  have hkkt := (P.tightenedNLP xStar).exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity
    hakkt hreg_t hfDeriv (fun i ↦ (hIneqCont i).neg) (fun i ↦ by
      rw [show fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) = fun z ↦ -fderiv ℝ (P.ineqCon i) z
        from funext fun z ↦ fderiv_neg_apply]
      exact (hIneqDeriv i).neg)
  exact (P.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint has.isFeasible).mpr hkkt

/-- $C^1$ specialization of `isSPSStationary_of_isASStationary_hasASRegularity`. -/
theorem isSPSStationary_of_isASStationary_hasASRegularity_of_contDiffAt
    (P : SparseProgram n m p) {xStar : EuclideanSpace ℝ (Fin n)} (has : P.IsASStationary xStar)
    (hreg : P.HasASRegularity xStar) (hf : ContDiffAt ℝ 1 P.obj xStar)
    (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar) : P.IsSPSStationary xStar :=
  P.isSPSStationary_of_isASStationary_hasASRegularity has hreg
    (hf.continuousAt_fderiv one_ne_zero) (fun i ↦ (hIneq i).continuousAt)
    (fun i ↦ (hIneq i).continuousAt_fderiv one_ne_zero)

/-- **Minimal CQ characterization of AS-regularity (part 2)**:
at a feasible point `xStar` where `P.ineqCon` and `fderiv ℝ (P.ineqCon i)` are continuous,
`P.HasASRegularity xStar` holds if and only if for every $C^1$ objective `f`, AS-stationarity of
`{ P with obj := f }` at `xStar` implies S-stationarity. -/
theorem hasASRegularity_iff_forall_obj (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar)
    (hIneqCont : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hIneqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.ineqCon i)) xStar) :
    P.HasASRegularity xStar ↔
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        ({ P with obj := f }.IsASStationary xStar →
          { P with obj := f }.IsSPSStationary xStar) := by
  rw [P.hasASRegularity_iff_tightenedNLP_hasAKKTRegularity xStar]
  have hIneqCont_t : ∀ i, ContinuousAt ((P.tightenedNLP xStar).ineqCon i) xStar :=
    fun i ↦ (hIneqCont i).neg
  have hIneqDeriv_t : ∀ i, ContinuousAt (fderiv ℝ ((P.tightenedNLP xStar).ineqCon i)) xStar :=
    fun i ↦ by
      rw [show fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) = fun z ↦ -fderiv ℝ (P.ineqCon i) z
        from funext fun z ↦ fderiv_neg_apply]
      exact (hIneqDeriv i).neg
  rw [(P.tightenedNLP xStar).hasAKKTRegularity_iff_forall_obj hx.tightenedNLP_isFeasible
    hIneqCont_t hIneqDeriv_t]
  refine forall₂_congr fun f _ ↦ ?_
  let Pf : SparseProgram n m p := { P with obj := f }
  have hfeas_f : Pf.IsFeasible xStar := hx
  have hnlp_eq : Pf.tightenedNLP xStar = { P.tightenedNLP xStar with obj := f } := rfl
  rw [Pf.isASStationary_iff_tightenedNLP_isAKKTPoint hfeas_f,
    Pf.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint hfeas_f, hnlp_eq]

/-- **SP-RCPLD implies AS-regularity**: if `P.HasSPRCPLD xStar`
holds and all constraint Fréchet derivatives are continuous at `xStar`, then
`P.HasASRegularity xStar`. -/
theorem HasSPRCPLD.hasASRegularity {P : SparseProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    (hrcpld : P.HasSPRCPLD xStar)
    (hEqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.eqCon j)) xStar)
    (hIneqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.ineqCon i)) xStar) :
    P.HasASRegularity xStar := by
  rw [P.hasASRegularity_iff_tightenedNLP_hasAKKTRegularity xStar]
  refine ((P.hasSPRCPLD_iff_tightenedNLP_hasRCPLD xStar).mp hrcpld).hasAKKTRegularity ?_ ?_
  · rintro (j | k)
    · exact hEqDeriv j
    · rw [show fderiv ℝ ((P.tightenedNLP xStar).eqCon (Sum.inr k)) =
          fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) k.1 from
        funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k.1).hasFDerivAt.fderiv]
      exact continuousAt_const
  · intro i
    rw [show fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) = fun z ↦ -fderiv ℝ (P.ineqCon i) z
      from funext fun z ↦ fderiv_neg_apply]
    exact (hIneqDeriv i).neg

/-- $C^1$ specialization of `HasSPRCPLD.hasASRegularity`. -/
theorem HasSPRCPLD.hasASRegularity_of_contDiffAt {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hrcpld : P.HasSPRCPLD xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar)
    (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar) : P.HasASRegularity xStar :=
  hrcpld.hasASRegularity (fun j ↦ (hEq j).continuousAt_fderiv one_ne_zero)
    (fun i ↦ (hIneq i).continuousAt_fderiv one_ne_zero)

end ASRegularity

end SparseProgram

/-! ### 5. Selective AS-Stationarity on the Unit Ball -/

section BallExample

/-- Sparse optimization program from `\label{Eq:AS-Stationarity}`:
$\min \sum_{i=1}^n x_i + \rho \|x\|_0$ subject to $\|x\|_2^2 - 1 \le 0$ and $x \ge 0$. -/
noncomputable def asBallProgram (n : ℕ) : SparseProgram n 1 0 where
  obj := fun x ↦ ∑ i : Fin n, x i
  ineqCon := fun _ x ↦ ‖x‖ ^ 2 - 1
  eqCon := Fin.elim0

@[simp, grind =] lemma asBallProgram_obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (asBallProgram n).obj x = ∑ i : Fin n, x i := rfl

@[simp, grind =] lemma asBallProgram_ineqCon {n : ℕ} (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (asBallProgram n).ineqCon j x = ‖x‖ ^ 2 - 1 := rfl

/-- Feasibility characterization for `asBallProgram n`: `‖x‖ ^ 2 ≤ 1` and `∀ i, 0 ≤ x i`. -/
theorem isFeasible_asBallProgram_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (asBallProgram n).IsFeasible x ↔ ‖x‖ ^ 2 ≤ 1 ∧ ∀ i, 0 ≤ x i := by
  simp only [SparseProgram.isFeasible_iff, Fin.forall_fin_one, asBallProgram_ineqCon, sub_nonpos]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, fun j ↦ Fin.elim0 j, h3⟩⟩

private lemma contDiff_asBallProgram_obj (n : ℕ) : ContDiff ℝ 1 (asBallProgram n).obj := by
  change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i)
  exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_asBallProgram_ineqCon (n : ℕ) (j : Fin 1) :
    ContDiff ℝ 1 ((asBallProgram n).ineqCon j) := by
  have heq : (asBallProgram n).ineqCon j = fun x : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, (x i) ^ 2) - 1 := by
    ext x
    simp [asBallProgram_ineqCon, EuclideanSpace.norm_sq_eq]
  rw [heq]
  exact (ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2)).sub
    contDiff_const

private lemma gradient_asBallProgram_obj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (asBallProgram n).obj x = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) :=
  (hasGradientAt_sum_coords x).gradient

private lemma gradient_asBallProgram_ineqCon {n : ℕ} (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ ((asBallProgram n).ineqCon j) x = (2 : ℝ) • x := by
  have hg : HasGradientAt ((asBallProgram n).ineqCon j) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sq x)).sub_const 1)
  exact hg.gradient

/-- For `0 ≤ ρ`, the origin `0` is the **unique global minimizer** of `spoObj (asBallProgram n).obj
ρ` on `(asBallProgram n).feasibleSet`. -/
theorem isGlobalMinOn_spo_asBallProgram_iff {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ (asBallProgram n).feasibleSet ∧
      IsMinOn (spoObj (asBallProgram n).obj ρ) (asBallProgram n).feasibleSet x) ↔ x = 0 := by
  have h0_feas : (0 : EuclideanSpace ℝ (Fin n)) ∈ (asBallProgram n).feasibleSet := by
    rw [SparseProgram.mem_feasibleSet_iff, isFeasible_asBallProgram_iff]
    simp
  have h0_val : spoObj (asBallProgram n).obj ρ 0 = 0 := by
    simp [spoObj_apply, EuclideanSpace.l0Norm_def]
  constructor
  · rintro ⟨hx_feas, hmin⟩
    obtain ⟨_, hx_nn⟩ := (isFeasible_asBallProgram_iff x).mp hx_feas
    have hle0 : spoObj (asBallProgram n).obj ρ x ≤ 0 := h0_val ▸ hmin h0_feas
    have hsum_nn : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx_nn i
    have hl0_nn : 0 ≤ ρ * (EuclideanSpace.l0Norm x : ℝ) := mul_nonneg hρ (Nat.cast_nonneg _)
    have hsum_zero : ∑ i : Fin n, x i = 0 := by
      simp only [spoObj_apply, asBallProgram_obj] at hle0
      linarith
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx_nn j).mp hsum_zero i (Finset.mem_univ i)
  · rintro rfl
    refine ⟨h0_feas, fun y hy ↦ ?_⟩
    obtain ⟨_, hy_nn⟩ := (isFeasible_asBallProgram_iff y).mp hy
    change spoObj (asBallProgram n).obj ρ 0 ≤ spoObj (asBallProgram n).obj ρ y
    rw [h0_val, spoObj_apply, asBallProgram_obj]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hy_nn i) (mul_nonneg hρ (Nat.cast_nonneg _))

/-- **Unique AS-stationary point on the nonnegative unit ball**: for
every `n : ℕ`, a vector `x` is an AS-stationary point of `asBallProgram n` if and only if
`x = 0`. -/
theorem isASStationary_asBallProgram_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (asBallProgram n).IsASStationary x ↔ x = 0 := by
  constructor
  · intro has
    have hx_feas := has.isFeasible
    obtain ⟨_, hx_nn⟩ := (isFeasible_asBallProgram_iff x).mp hx_feas
    by_contra hx_ne
    have hex : ∃ i : Fin n, 0 < x i := by
      by_contra hno; push Not at hno
      exact hx_ne (by ext i; exact le_antisymm (hno i) (hx_nn i))
    obtain ⟨i, hxi_pos⟩ := hex
    have hi_not_zero : i ∉ zeroIndices x := hxi_pos.ne'
    obtain ⟨_, xSeq, lamSeq, μSeq, hx_tend, hlam_nn, hstat, -⟩ := has
    have hlim := hstat i hi_not_zero
    have hcoord_eq : (fun k ↦ (∇ (asBallProgram n).obj (xSeq k) +
        (∑ r : Fin 1, lamSeq k r • ∇ ((asBallProgram n).ineqCon r) (xSeq k)) +
        (∑ j : Fin 0, μSeq k j • ∇ ((asBallProgram n).eqCon j) (xSeq k))) i) =
        fun k ↦ 1 + 2 * lamSeq k 0 * xSeq k i := by
      ext k
      simp [gradient_asBallProgram_obj, gradient_asBallProgram_ineqCon]
      ring
    rw [hcoord_eq] at hlim
    have hxi_ev : ∀ᶠ k in atTop, 0 ≤ xSeq k i := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto x).comp hx_tend
      exact (hc.eventually (Ioi_mem_nhds hxi_pos)).mono fun _ hk ↦ le_of_lt hk
    have hge1 : ∀ᶠ k in atTop, (1 : ℝ) ≤ 1 + 2 * lamSeq k 0 * xSeq k i := by
      filter_upwards [hxi_ev] with k hxk
      have hterm : 0 ≤ 2 * lamSeq k 0 * xSeq k i :=
        mul_nonneg (mul_nonneg (by norm_num) (hlam_nn k 0)) hxk
      linarith
    have h1_le_0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hge1
    linarith
  · rintro rfl
    obtain ⟨h0_feas, h0_min⟩ := (isGlobalMinOn_spo_asBallProgram_iff (n := n) le_rfl 0).mpr rfl
    exact (asBallProgram n).isASStationary_of_isLocalMinOn_spo h0_feas h0_min.isLocalMinOn
      (contDiff_asBallProgram_obj n).contDiffAt
      (fun j ↦ (contDiff_asBallProgram_ineqCon n j).contDiffAt)
      (fun j ↦ Fin.elim0 j)

/-- For `0 ≤ ρ`, the origin `0` is also the **unique local minimizer** of
`spoObj (asBallProgram n).obj ρ` on `(asBallProgram n).feasibleSet`. -/
theorem isLocalMinOn_spo_asBallProgram_iff {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ (asBallProgram n).feasibleSet ∧
      IsLocalMinOn (spoObj (asBallProgram n).obj ρ) (asBallProgram n).feasibleSet x) ↔ x = 0 := by
  constructor
  · rintro ⟨hx_feas, hloc⟩
    exact (isASStationary_asBallProgram_iff x).mp
      ((asBallProgram n).isASStationary_of_isLocalMinOn_spo hx_feas hloc
        (contDiff_asBallProgram_obj n).contDiffAt
        (fun j ↦ (contDiff_asBallProgram_ineqCon n j).contDiffAt)
        (fun j ↦ Fin.elim0 j))
  · rintro rfl
    obtain ⟨h0_feas, h0_min⟩ := (isGlobalMinOn_spo_asBallProgram_iff (n := n) hρ 0).mpr rfl
    exact ⟨h0_feas, h0_min.isLocalMinOn⟩

end BallExample

/-! ### 6. AS-Stationarity Without S-Stationarity -/

section CounterExample

/-- The all-ones vector $e = (1, \dots, 1) \in \mathbb{R}^n$. -/
noncomputable def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

@[simp, grind =] lemma allOnesVec_apply {n : ℕ} (i : Fin n) : allOnesVec n i = 1 := rfl

@[simp, grind =] lemma zeroIndices_allOnesVec (n : ℕ) : zeroIndices (allOnesVec n) = ∅ := by
  ext i; simp

/-- Sparse optimization program from `\label{Ex:Counter-S-AS}` in dimension `n + 1`:
$\min x_0 + \rho \|x\|_0$ subject to $\frac{1}{2}\|x - e\|_2^2 = 0$ and $x \ge 0$. -/
noncomputable def asCounterProgram (n : ℕ) : SparseProgram (n + 1) 0 1 where
  obj := fun x ↦ x 0
  ineqCon := Fin.elim0
  eqCon := fun _ x ↦ (1 / 2 : ℝ) * ‖x - allOnesVec (n + 1)‖ ^ 2

@[simp, grind =] lemma asCounterProgram_obj {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (asCounterProgram n).obj x = x 0 := rfl

@[simp, grind =] lemma asCounterProgram_eqCon {n : ℕ} (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (asCounterProgram n).eqCon j x = (1 / 2 : ℝ) * ‖x - allOnesVec (n + 1)‖ ^ 2 := rfl

private lemma gradient_asCounterProgram_obj {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (asCounterProgram n).obj x = EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :=
  gradient_coord_eq_single 0 x

private lemma gradient_asCounterProgram_eqCon {n : ℕ} (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ ((asCounterProgram n).eqCon j) x = x - allOnesVec (n + 1) :=
  (hasGradientAt_half_norm_sub_sq (allOnesVec (n + 1)) x).gradient

/-- Feasibility characterization for `asCounterProgram n`: `e = allOnesVec (n + 1)` is the unique
feasible point. -/
theorem isFeasible_asCounterProgram_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (asCounterProgram n).IsFeasible x ↔ x = allOnesVec (n + 1) := by
  simp only [SparseProgram.isFeasible_iff, Fin.forall_fin_one, asCounterProgram_eqCon]
  constructor
  · rintro ⟨_, heq, _⟩
    have hnorm0 : ‖x - allOnesVec (n + 1)‖ = 0 := by
      have hsq : ‖x - allOnesVec (n + 1)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    exact ⟨fun j ↦ Fin.elim0 j, by simp, fun _ ↦ zero_le_one⟩

/-- The all-ones vector `allOnesVec (n + 1)` is the unique global (and local) minimizer of
`spoObj (asCounterProgram n).obj ρ` on `(asCounterProgram n).feasibleSet`. -/
theorem isGlobalMinOn_spo_asCounterProgram {n : ℕ} (ρ : ℝ) :
    allOnesVec (n + 1) ∈ (asCounterProgram n).feasibleSet ∧
      IsMinOn (spoObj (asCounterProgram n).obj ρ) (asCounterProgram n).feasibleSet
        (allOnesVec (n + 1)) := by
  refine ⟨(isFeasible_asCounterProgram_iff _).mpr rfl, fun x hx ↦ ?_⟩
  change spoObj (asCounterProgram n).obj ρ (allOnesVec (n + 1)) ≤
    spoObj (asCounterProgram n).obj ρ x
  rw [(isFeasible_asCounterProgram_iff x).mp hx]

/-- **Explicit sequential witness for `\label{Ex:Counter-S-AS}`**: with
$x^k = (1 - \frac{1}{k+1}, 1, \dots, 1)$ and $\mu^k = k + 1$, one has $x^k \to e$ and the full
SP-Lagrangian gradient expression vanishes identically for every $k \in \mathbb{N}$ while
$\mu^k \to +\infty$. -/
theorem asCounterProgram_explicit_asStationary_witness (n : ℕ) :
    let xSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 1) else 1)
    let μSeq : ℕ → Fin 1 → ℝ := fun k _ ↦ (k : ℝ) + 1
    Tendsto xSeq atTop (𝓝 (allOnesVec (n + 1))) ∧
      Tendsto (fun k ↦ μSeq k 0) atTop atTop ∧
      ∀ k, ∇ (asCounterProgram n).obj (xSeq k) +
        (∑ r : Fin 0, (0 : Fin 0 → ℝ) r • ∇ ((asCounterProgram n).ineqCon r) (xSeq k)) +
        (∑ j : Fin 1, μSeq k j • ∇ ((asCounterProgram n).eqCon j) (xSeq k)) = 0 := by
  intro xSeq μSeq
  refine ⟨?_, tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, fun k ↦ ?_⟩
  · rw [← sub_zero (allOnesVec (n + 1)), ← tendsto_sub_nhds_zero_iff, tendsto_euclidean_zero_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      have hdiv : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg
      refine hdiv.congr fun k ↦ ?_
      simp [xSeq, allOnesVec]
    · simp [xSeq, hi, allOnesVec]
  · ext i
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, gradient_asCounterProgram_obj,
      gradient_asCounterProgram_eqCon, add_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul, allOnesVec_apply, μSeq, xSeq]
    by_cases hi : i = 0
    · subst hi
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 := by simp
      simp only [↓reduceIte, h0]
      field_simp [hk]
      ring
    · simp [hi]

/-- `allOnesVec (n + 1)` is an AS-stationary point of `asCounterProgram n`. -/
theorem isASStationary_asCounterProgram_allOnesVec (n : ℕ) :
    (asCounterProgram n).IsASStationary (allOnesVec (n + 1)) := by
  obtain ⟨hx_tend, _, hzero⟩ := asCounterProgram_explicit_asStationary_witness n
  refine ⟨(isFeasible_asCounterProgram_iff _).mpr rfl,
    fun k ↦ WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 1) else 1),
    fun _ ↦ 0, fun k _ ↦ (k : ℝ) + 1, hx_tend, fun _ i ↦ Fin.elim0 i, fun i _ ↦ ?_,
    fun i ↦ Fin.elim0 i⟩
  have hcoord : ∀ k : ℕ, (∇ (asCounterProgram n).obj
      (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 1) else 1)) +
      (∑ r : Fin 0, (0 : Fin 0 → ℝ) r • ∇ ((asCounterProgram n).ineqCon r)
        (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 1) else 1))) +
      (∑ j : Fin 1, ((k : ℝ) + 1) • ∇ ((asCounterProgram n).eqCon j)
        (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then 1 - 1 / ((k : ℝ) + 1) else 1)))) i =
      0 := fun k ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i) (hzero k)
  exact tendsto_const_nhds.congr fun k ↦ (hcoord k).symm

/-- **Failure of S-stationarity at `allOnesVec (n + 1)`**:
`0 ∉ zeroIndices (allOnesVec (n + 1))`, yet for every choice of multipliers `(lam, μ)`, the `0`-th
coordinate of the SP-Lagrangian gradient at `allOnesVec (n + 1)` equals `1 ≠ 0`. -/
theorem not_exists_spStationary_multipliers_asCounterProgram (n : ℕ) :
    (0 : Fin (n + 1)) ∉ zeroIndices (allOnesVec (n + 1)) ∧
      ¬ ∃ (lam : Fin 0 → ℝ) (μ : Fin 1 → ℝ),
        (∇ (asCounterProgram n).obj (allOnesVec (n + 1)) +
          (∑ r : Fin 0, lam r • ∇ ((asCounterProgram n).ineqCon r) (allOnesVec (n + 1))) +
          (∑ j : Fin 1, μ j • ∇ ((asCounterProgram n).eqCon j) (allOnesVec (n + 1)))) 0 = 0 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨lam, μ, h0⟩
  simp [gradient_asCounterProgram_obj, gradient_asCounterProgram_eqCon] at h0

end CounterExample

end Papers.arxiv_2312_15706
