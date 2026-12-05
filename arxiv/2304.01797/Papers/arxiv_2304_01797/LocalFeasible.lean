module

public import Papers.arxiv_2304_01797.Subproblems

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Difference Gradient Error Bounds and Local Feasible Sets

This module establishes the finite-difference gradient estimation error bounds and the strict
feasibility and geometry of the quadratic local feasible sets used in `SZO-LP`:

1. **Gradient estimation error (`norm_gradError_le_of_segment`,
   `norm_gradError_nuStep_le_of_segment`, `norm_gradError_le`)**: forward coordinate finite
   differences on segments lying inside the smoothness domain satisfy
   $\|\Delta^\nu_g(x)\| \le \frac{\sqrt{d}\,M}{2}\nu$, so $\nu(\epsilon) =
   \frac{2\epsilon}{\sqrt{d}\,M_{\max}}$ enforces $\|\Delta^{\nu(\epsilon)}_g(x)\| \le \epsilon$.
2. **Safe ball and first-exit principle (`isStrictlyFeasible_of_mem_closedBall_lStar`)**: under
   strict feasibility at $x$ and tight value-Lipschitz constants, the closed ball
   $\overline{\mathcal{B}}_{l^*(x)}(x)$ lies in the strictly feasible interior, guaranteeing that
   all finite-difference samples at radius $\nu^*(x, \epsilon)$ lie in $\Omega$.
3. **Local feasible sets (`samples_isStrictlyFeasible_localFeasibleSet`,
   `isStrictlyFeasible_of_mem_localFeasibleSet`, `local_feasible_set_theorem`) and step attainment
   (`betaMax`)**: all samples used to build $\mathcal{S}(x, \epsilon)$ are strictly feasible,
   $\mathcal{S}(x, \epsilon)$ is convex, every point in $\mathcal{S}(x, \epsilon)$ is strictly
   feasible, and the maximal ray step `betaMax` along a nonzero direction $s$ is attained in
   $\mathcal{S}(x, \epsilon)$.

## Main declarations

- `Papers.arxiv_2304_01797.norm_gradError_le_of_segment`,
  `Papers.arxiv_2304_01797.norm_gradError_le`,
  `Papers.arxiv_2304_01797.norm_gradError_le_of_le_nuStep`,
  `Papers.arxiv_2304_01797.norm_gradError_nuStep_le_of_segment`.
- `Papers.arxiv_2304_01797.exists_mem_feasibleSet_ne_of_isStrictlyFeasible`,
  `Papers.arxiv_2304_01797.exists_firstExit_of_not_isStrictlyFeasible`,
  `Papers.arxiv_2304_01797.isStrictlyFeasible_of_mem_closedBall_lStar`,
  `Papers.arxiv_2304_01797.sample_isStrictlyFeasible_of_le_lStar`,
  `Papers.arxiv_2304_01797.norm_gradError_nuStar_le_half_mul_lStar`,
  `Papers.arxiv_2304_01797.norm_gradError_nuStar_le`.
- `Papers.arxiv_2304_01797.samples_isStrictlyFeasible_localFeasibleSet`,
  `Papers.arxiv_2304_01797.isStrictlyFeasible_of_mem_localFeasibleSet`,
  `Papers.arxiv_2304_01797.local_feasible_set_theorem`,
  `Papers.arxiv_2304_01797.betaMax`, `Papers.arxiv_2304_01797.betaMax_nonneg`,
  `Papers.arxiv_2304_01797.add_betaMax_smul_mem_localFeasibleSet`,
  `Papers.arxiv_2304_01797.isStrictlyFeasible_add_betaMax_smul`.

## Source correspondence

Corresponds to Section 3.1 (Lemma 1 and Theorem 1) and Line 10 of
Baiwei Guo, Yang Wang, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate,
*Safe Zeroth-Order Optimization Using Linear Programs* (`root.tex`,
`arXiv:2304.01797`):
- Lemma 1: `norm_gradError_le_of_segment`,
  `norm_gradError_le`, `norm_gradError_nuStep_le_of_segment`.
- Theorem 1: `samples_isStrictlyFeasible_localFeasibleSet`,
  `convex_localFeasibleSet` (in `Subproblems.lean`), `isStrictlyFeasible_of_mem_localFeasibleSet`,
  `local_feasible_set_theorem`.
- Equation `(8)`: `betaMax`,
  `add_betaMax_smul_mem_localFeasibleSet`, `isStrictlyFeasible_add_betaMax_smul`.

## Formalization Notes

Lemma 1 omits the requirement that the coordinate
segments $x + [0, \nu] e_j$ remain inside $\Omega$ (where Assumption 1 bounds $\nabla f_i$), and
Section 2 defines $M_{\max} = \max_{i \ge 1} M_i$ omitting $M_0$. Here Lemma 1 explicitly takes the
segment containment `hseg` (automatically verified on $\overline{\mathcal{B}}_{l^*(x)}(x)$ at
$\nu = \nu^*(x, \epsilon)$), and `norm_gradError_nuStar_le` requires `Mg ≤ Mmax` for any smooth
function (including $f_0$ when `Mmax = mMax M₀ M`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2304_01797

/-! ### 1. Forward Finite-Difference Gradient Error Bounds -/

section GradError

variable {d : ℕ}

/-- Forward coordinate finite differences on segments `x + [0, ν] • coordVec j` (`ν > 0`) lying
inside `S` satisfy `‖gradError g ν x‖ ≤ Real.sqrt d * M / 2 * ν` whenever `g` is differentiable on
`S` and `∇ g` is `M`-Lipschitz on `S`. -/
theorem norm_gradError_le_of_segment [NeZero d] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (hν : 0 < ν) (hseg : ∀ j : Fin d, ∀ t ∈ Icc 0 ν, x + t • coordVec j ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ g z) (hlip : HasLipGradOn g M S) :
    ‖gradError g ν x‖ ≤ Real.sqrt d * M / 2 * ν := by
  have hcomp : ∀ j : Fin d, |gradError g ν x j| ≤ (M / 2) * ν := fun j ↦ by
    have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      hν.le (hseg j) hdiff (fun y hy z hz ↦ hasLipGradOn_iff.mp hlip y hy z hz)
    rw [norm_coordVec, one_pow, mul_one, inner_coordVec_right] at hrem
    have hdiv : |(g (x + ν • coordVec j) - g x - ν * ∇ g x j) / ν| ≤
        ((M / 2) * ν ^ 2) / ν := by
      rw [abs_div, abs_of_pos hν]
      exact div_le_div_of_nonneg_right hrem hν.le
    have heq : gradError g ν x j =
        (g (x + ν • coordVec j) - g x - ν * ∇ g x j) / ν := by
      rw [gradError_def, PiLp.sub_apply, gradApprox_apply]
      field_simp [hν.ne']
    have hrhs : ((M / 2) * ν ^ 2) / ν = (M / 2) * ν := by
      field_simp [hν.ne']
    rw [heq, ← hrhs]
    exact hdiv
  have hMν : 0 ≤ (M / 2) * ν := (abs_nonneg _).trans (hcomp 0)
  have hM : 0 ≤ M := by
    have h1 : 0 ≤ M / 2 := nonneg_of_mul_nonneg_left hMν hν
    linarith
  have hsq : ‖gradError g ν x‖ ^ 2 ≤ (Real.sqrt d * M / 2 * ν) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ j : Fin d, (gradError g ν x j) ^ 2 ≤ ((M / 2) * ν) ^ 2 := fun j ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp j) 2
    calc ∑ j : Fin d, (gradError g ν x j) ^ 2
        ≤ ∑ _j : Fin d, ((M / 2) * ν) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (d : ℝ) * ((M / 2) * ν) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt d * M / 2 * ν) ^ 2 := by
          have hsqrt : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
          calc (d : ℝ) * ((M / 2) * ν) ^ 2
              = (Real.sqrt d) ^ 2 * ((M / 2) * ν) ^ 2 := by rw [hsqrt]
            _ = (Real.sqrt d * M / 2 * ν) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ Real.sqrt d * M / 2 * ν := by positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg hsq

/-- Global-smoothness form of the forward finite-difference gradient error bound: when `g` is
globally differentiable on `ℝ^d` with `M`-Lipschitz gradient on `Set.univ`,
`‖gradError g ν x‖ ≤ Real.sqrt d * M / 2 * ν` holds for every `x` and `ν > 0`. -/
theorem norm_gradError_le [NeZero d] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (hν : 0 < ν) (hdiff : Differentiable ℝ g) (hlip : HasLipGradOn g M Set.univ) :
    ‖gradError g ν x‖ ≤ Real.sqrt d * M / 2 * ν :=
  norm_gradError_le_of_segment hν (fun _ _ _ ↦ trivial) (fun z _ ↦ hdiff z) hlip

/-- Whenever `M ≤ Mmax` (`0 < Mmax`, `0 < ε`), any step `0 < ν ≤ nuStep d Mmax ε` whose
coordinate segments stay in `S` yields `‖gradError g ν x‖ ≤ ε`. -/
theorem norm_gradError_le_of_le_nuStep [NeZero d] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {M Mmax ε ν : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hMmax : 0 < Mmax) (hM : M ≤ Mmax) (hε : 0 < ε) (hν0 : 0 < ν)
    (hν : ν ≤ nuStep d Mmax ε)
    (hseg : ∀ j : Fin d, ∀ t ∈ Icc 0 ν, x + t • coordVec j ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ g z) (hlip : HasLipGradOn g M S) :
    ‖gradError g ν x‖ ≤ ε := by
  have h1 := norm_gradError_le_of_segment hν0 hseg hdiff hlip
  have hM0 : 0 ≤ M := by
    have hcomp0 : |gradError g ν x 0| ≤ Real.sqrt d * M / 2 * ν := by
      have hnorm0 : |gradError g ν x 0| ≤ ‖gradError g ν x‖ :=
        PiLp.norm_apply_le (gradError g ν x) 0
      exact hnorm0.trans h1
    have hfac : 0 < Real.sqrt d * ν / 2 := by
      have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
      positivity
    have hmul : 0 ≤ M * (Real.sqrt d * ν / 2) := by
      linarith [(abs_nonneg (gradError g ν x 0)).trans hcomp0]
    exact nonneg_of_mul_nonneg_left hmul hfac
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have h2 : Real.sqrt d * M / 2 * ν ≤ Real.sqrt d * Mmax / 2 * nuStep d Mmax ε := by
    refine mul_le_mul (by gcongr) hν hν0.le (by positivity)
  have h3 : Real.sqrt d * Mmax / 2 * nuStep d Mmax ε = ε := by
    rw [nuStep_def]
    field_simp [hd.ne', hMmax.ne']
  linarith

/-- At `ν = nuStep d Mmax ε` with segment containment in `S`,
`‖gradError g (nuStep d Mmax ε) x‖ ≤ ε`. -/
theorem norm_gradError_nuStep_le_of_segment [NeZero d] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {M Mmax ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hMmax : 0 < Mmax) (hM : M ≤ Mmax) (hε : 0 < ε)
    (hseg : ∀ j : Fin d, ∀ t ∈ Icc 0 (nuStep d Mmax ε), x + t • coordVec j ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ g z) (hlip : HasLipGradOn g M S) :
    ‖gradError g (nuStep d Mmax ε) x‖ ≤ ε :=
  norm_gradError_le_of_le_nuStep hMmax hM hε (nuStep_pos hMmax hε) le_rfl hseg hdiff hlip

end GradError

/-! ### 2. First-Exit Principle and Strict Feasibility on $\overline{\mathcal{B}}_{l^*(x)}(x)$ -/

section SafeBall

variable {d m : ℕ}

/-- Every strictly feasible point of continuous constraints in nonzero dimension has a distinct
feasible neighbor in `feasibleSet f`. -/
theorem exists_mem_feasibleSet_ne_of_isStrictlyFeasible [NeZero d]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin m, Continuous (f i))
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    ∃ y ∈ feasibleSet f, y ≠ x := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | IsStrictlyFeasible f z} := by
    have heq : {z : EuclideanSpace ℝ (Fin d) | IsStrictlyFeasible f z} =
        ⋂ i : Fin m, {z | f i z < 0} := by
      ext z; simp [isStrictlyFeasible_iff]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hf i) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  let y : EuclideanSpace ℝ (Fin d) := x + (δ / 2) • coordVec 0
  refine ⟨y, ?_, ?_⟩
  · have hy_mem : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (δ / 2) • coordVec 0 by simp [y],
        norm_smul, Real.norm_of_nonneg (by positivity), norm_coordVec, mul_one]
      linarith
    exact (hball hy_mem).mem_feasibleSet
  · intro heq
    have hnorm : ‖y - x‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [show y - x = (δ / 2) • coordVec 0 by simp [y], norm_smul,
      Real.norm_of_nonneg (by positivity), norm_coordVec, mul_one] at hnorm
    linarith

/-- First-exit lemma along a line segment: if `x` is strictly feasible and `y` is not, then for
continuous constraints there is a minimal exit time `t ∈ (0, 1]` such that the whole prefix
segment `x + [0, t] • (y - x)` lies in `feasibleSet f` and some constraint vanishes at
`x + t • (y - x)`. -/
theorem exists_firstExit_of_not_isStrictlyFeasible
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin m, Continuous (f i))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    (hy : ¬ IsStrictlyFeasible f y) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) t, x + s • (y - x) ∈ feasibleSet f) ∧
      ∃ i : Fin m, f i (x + t • (y - x)) = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  have hγ_cont : Continuous γ := by fun_prop
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ¬ IsStrictlyFeasible f (γ t)}
  have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩
  have hT_closed : IsClosed T := by
    have hnot : IsClosed {z : EuclideanSpace ℝ (Fin d) | ¬ IsStrictlyFeasible f z} := by
      have heq : {z : EuclideanSpace ℝ (Fin d) | ¬ IsStrictlyFeasible f z} =
          ⋃ i : Fin m, {z | 0 ≤ f i z} := by
        ext z; simp [isStrictlyFeasible_iff]
      rw [heq]
      exact isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const (hf i)
    exact isClosed_Icc.inter (hnot.preimage hγ_cont)
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf T
  have htStar_mem : tStar ∈ T := hT_closed.csInf_mem ⟨1, h1⟩ hT_bdd
  have hopen_pre : IsOpen (γ ⁻¹' {z | IsStrictlyFeasible f z}) := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | IsStrictlyFeasible f z} := by
      have heq : {z : EuclideanSpace ℝ (Fin d) | IsStrictlyFeasible f z} =
          ⋂ i : Fin m, {z | f i z < 0} := by
        ext z; simp [isStrictlyFeasible_iff]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hf i) continuous_const
    exact hopen.preimage hγ_cont
  have hx0_pre : (0 : ℝ) ∈ γ ⁻¹' {z | IsStrictlyFeasible f z} := by simpa [γ] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pre 0 hx0_pre
  have htStar_pos : 0 < tStar := by
    have hδ_le : δ ≤ tStar := le_csInf ⟨1, h1⟩ fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.1]
        exact hlt
      exact ht.2 (hball hmem)
    linarith
  have hseg_strict : ∀ s ∈ Ico (0 : ℝ) tStar, IsStrictlyFeasible f (γ s) := fun s hs ↦ by
    by_contra hbad
    have hs_mem : s ∈ T := ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hbad⟩
    exact (notMem_of_lt_csInf hs.2 hT_bdd) hs_mem
  have hseg_feas : ∀ s ∈ Icc (0 : ℝ) tStar, γ s ∈ feasibleSet f := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · let u : ℕ → ℝ := fun n ↦ tStar * (1 - 1 / ((n : ℝ) + 2))
      have hu_mem : ∀ n : ℕ, γ (u n) ∈ feasibleSet f := fun n ↦ by
        have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt_one : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).mpr (by linarith)
        have hnonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := sub_nonneg.mpr hlt_one.le
        have hu0 : 0 ≤ u n := mul_nonneg htStar_pos.le hnonneg
        have hu_lt : u n < tStar := by nlinarith [one_div_pos.mpr hpos_den]
        exact (hseg_strict (u n) ⟨hu0, hu_lt⟩).mem_feasibleSet
      have hu_lim : Tendsto u atTop (𝓝 tStar) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hinv
        simpa [u] using tendsto_const_nhds.mul hsub
      exact (isClosed_feasibleSet hf).mem_of_tendsto (hγ_cont.continuousAt.tendsto.comp hu_lim)
        (.of_forall hu_mem)
    · exact (hseg_strict s ⟨hs.1, hlt⟩).mem_feasibleSet
  have hneg_exists : ∃ i : Fin m, 0 ≤ f i (γ tStar) := by
    have hnot := htStar_mem.2
    rw [isStrictlyFeasible_iff] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨i, hi_ge⟩ := hneg_exists
  have hi_le : f i (γ tStar) ≤ 0 := (hseg_feas tStar ⟨htStar_pos.le, le_rfl⟩) i
  exact ⟨tStar, ⟨htStar_pos, htStar_mem.1.2⟩, hseg_feas, i, le_antisymm hi_le hi_ge⟩

/-- Strict feasibility on $\overline{\mathcal{B}}_{l^*(x)}(x)$: under tight value-Lipschitz
bounds `IsTightLipValueOn (f i) (L i) (feasibleSet f)`, every point inside the closed ball
`Metric.closedBall x (lStar f (lMax L) x)` is strictly feasible. -/
theorem isStrictlyFeasible_of_mem_closedBall_lStar [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin m → ℝ}
    (hf : ∀ i : Fin m, Continuous (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    (hy : y ∈ Metric.closedBall x (lStar f (lMax L) x)) :
    IsStrictlyFeasible f y := by
  by_contra hy_not
  obtain ⟨t, ht, hseg, i, hfz⟩ := exists_firstExit_of_not_isStrictlyFeasible hf hx hy_not
  set z : EuclideanSpace ℝ (Fin d) := x + t • (y - x)
  have hz_feas : z ∈ feasibleSet f := hseg t ⟨ht.1.le, le_rfl⟩
  have hzx : z ≠ x := fun heq ↦ by
    rw [heq] at hfz
    exact (hx i).ne hfz
  obtain ⟨y₂, hy₂_mem, hy₂_ne⟩ := exists_mem_feasibleSet_ne_of_isStrictlyFeasible hf hx
  obtain ⟨K, _, hKL, hK⟩ := (hL i).exists_nonneg_lt hx.mem_feasibleSet hy₂_mem hy₂_ne.symm
  have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have hLip_val : |f i z - f i x| ≤ K * ‖z - x‖ :=
    hasLipValueOn_iff.mp hK z hz_feas x hx.mem_feasibleSet
  have hstrict : K * ‖z - x‖ < L i * ‖z - x‖ :=
    mul_lt_mul_of_pos_right hKL hnorm_pos
  have hnorm_le : ‖z - x‖ ≤ lStar f (lMax L) x := by
    have hy_dist : ‖y - x‖ ≤ lStar f (lMax L) x := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc ‖z - x‖ = ‖t • (y - x)‖ := by simp [z]
      _ = t * ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
      _ ≤ lStar f (lMax L) x := hy_dist
  have hlMax_pos : 0 < lMax L := lMax_pos fun j ↦ (hL j).1
  have hbound : L i * ‖z - x‖ ≤ -f i x := by
    calc L i * ‖z - x‖ ≤ lMax L * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right (le_lMax L i) hnorm_pos.le
      _ ≤ lMax L * lStar f (lMax L) x :=
          mul_le_mul_of_nonneg_left hnorm_le hlMax_pos.le
      _ ≤ -f i x := by simpa [mul_comm] using lStar_mul_le f hlMax_pos x i
  have hdiff_eq : f i z - f i x = -f i x := by rw [hfz, zero_sub]
  linarith [le_abs_self (f i z - f i x)]

/-- Every point on the forward finite-difference segment `x + t • coordVec j` (`0 ≤ t ≤ ν`)
is strictly feasible whenever `ν ≤ lStar f (lMax L) x`. -/
theorem sample_isStrictlyFeasible_of_le_lStar [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin m → ℝ}
    (hf : ∀ i : Fin m, Continuous (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    {ν t : ℝ} (ht0 : 0 ≤ t) (htν : t ≤ ν) (hν : ν ≤ lStar f (lMax L) x) (j : Fin d) :
    IsStrictlyFeasible f (x + t • coordVec j) := by
  refine isStrictlyFeasible_of_mem_closedBall_lStar hf hL hx ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht0, norm_coordVec, mul_one]
  exact htν.trans hν

/-- At any strictly feasible point `x`, `‖gradError g (nuStar f (lMax L) Mmax x ε) x‖ ≤
Mg * lStar f (lMax L) x / 2` for any $C^1$ function `g` with `Mg`-Lipschitz gradient on
`feasibleSet f`. -/
theorem norm_gradError_nuStar_le_half_mul_lStar [NeZero d] [NeZero m]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin m → ℝ} {Mg Mmax ε : ℝ}
    (hg : ContDiff ℝ 1 g) (hgM : HasLipGradOn g Mg (feasibleSet f))
    (hf : ∀ i : Fin m, Continuous (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    ‖gradError g (nuStar f (lMax L) Mmax x ε) x‖ ≤ Mg * lStar f (lMax L) x / 2 := by
  have hlMax : 0 < lMax L := lMax_pos fun i ↦ (hL i).1
  set ν := nuStar f (lMax L) Mmax x ε
  have hν_pos : 0 < ν := nuStar_pos hlMax hMmax hε hx
  have hν_lStar : ν ≤ lStar f (lMax L) x := nuStar_le_lStar hlMax Mmax hx ε
  have hseg : ∀ j : Fin d, ∀ t ∈ Icc 0 ν, x + t • coordVec j ∈ feasibleSet f :=
    fun j t ht ↦
      (sample_isStrictlyFeasible_of_le_lStar hf hL hx ht.1 ht.2 hν_lStar j).mem_feasibleSet
  have hdiff : ∀ z ∈ feasibleSet f, DifferentiableAt ℝ g z :=
    fun z _ ↦ (hg.differentiable one_ne_zero) z
  have h1 := norm_gradError_le_of_segment hν_pos hseg hdiff hgM
  have hM0 : 0 ≤ Mg := by
    have hnorm0 : |gradError g ν x 0| ≤ Real.sqrt d * Mg / 2 * ν :=
      (PiLp.norm_apply_le (gradError g ν x) 0).trans h1
    have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    have hfac : 0 < Real.sqrt d * ν / 2 := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith [abs_nonneg (gradError g ν x 0)]) hfac
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have h2 : ν ≤ lStar f (lMax L) x / Real.sqrt d := nuStar_le_lStar_div_sqrt f (lMax L) Mmax x ε
  calc ‖gradError g ν x‖ ≤ Real.sqrt d * Mg / 2 * ν := h1
    _ ≤ Real.sqrt d * Mg / 2 * (lStar f (lMax L) x / Real.sqrt d) := by gcongr
    _ = Mg * lStar f (lMax L) x / 2 := by field_simp [hd.ne']

/-- Safe finite-difference gradient bound at `nuStar`: for any $C^1$ function `g` with
`Mg`-Lipschitz gradient on `feasibleSet f` satisfying `Mg ≤ Mmax`,
`‖gradError g (nuStar f (lMax L) Mmax x ε) x‖ ≤ ε`. -/
theorem norm_gradError_nuStar_le [NeZero d] [NeZero m]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin m → ℝ} {Mg Mmax ε : ℝ}
    (hg : ContDiff ℝ 1 g) (hgM : HasLipGradOn g Mg (feasibleSet f)) (hMg : Mg ≤ Mmax)
    (hf : ∀ i : Fin m, Continuous (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    ‖gradError g (nuStar f (lMax L) Mmax x ε) x‖ ≤ ε := by
  have hlMax : 0 < lMax L := lMax_pos fun i ↦ (hL i).1
  set ν := nuStar f (lMax L) Mmax x ε
  have hν_pos : 0 < ν := nuStar_pos hlMax hMmax hε hx
  have hν_lStar : ν ≤ lStar f (lMax L) x := nuStar_le_lStar hlMax Mmax hx ε
  have hseg : ∀ j : Fin d, ∀ t ∈ Icc 0 ν, x + t • coordVec j ∈ feasibleSet f :=
    fun j t ht ↦
      (sample_isStrictlyFeasible_of_le_lStar hf hL hx ht.1 ht.2 hν_lStar j).mem_feasibleSet
  have hdiff : ∀ z ∈ feasibleSet f, DifferentiableAt ℝ g z :=
    fun z _ ↦ (hg.differentiable one_ne_zero) z
  exact norm_gradError_le_of_le_nuStep hMmax hMg hε hν_pos
    (nuStar_le_nuStep f (lMax L) Mmax x ε) hseg hdiff hgM

end SafeBall

/-! ### 3. Local Feasible Set Properties and Maximal Ray Step Attainment -/

section LocalFeasibleSet

variable {d m : ℕ}

/-- Sample strict feasibility for `localFeasibleSet`: at any strictly feasible center `x`, all
forward coordinate sample points `x + nuStar f (lMax L) Mmax x ε • coordVec j` used to construct
`localFeasibleSet` are strictly feasible (hence belong to `feasibleSet f`). -/
theorem samples_isStrictlyFeasible_localFeasibleSet [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin m → ℝ} {Mmax ε : ℝ}
    (hf : ∀ i : Fin m, Continuous (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) (j : Fin d) :
    IsStrictlyFeasible f (x + nuStar f (lMax L) Mmax x ε • coordVec j) :=
  sample_isStrictlyFeasible_of_le_lStar hf hL hx
    (nuStar_pos (lMax_pos fun i ↦ (hL i).1) hMmax hε hx).le le_rfl
    (nuStar_le_lStar (lMax_pos fun i ↦ (hL i).1) Mmax hx ε) j

/-- Every point `z` in `localFeasibleSet f (lMax L) Mmax M x ε` around a strictly feasible
center `x` is strictly feasible. -/
theorem isStrictlyFeasible_of_mem_localFeasibleSet [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L M : Fin m → ℝ} {Mmax ε : ℝ}
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hM : ∀ i : Fin m, 0 < M i ∧ HasLipGradOn (f i) (M i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x z : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    (hz : z ∈ localFeasibleSet f (lMax L) Mmax M x ε) :
    IsStrictlyFeasible f z := by
  have hf_cont : ∀ i : Fin m, Continuous (f i) := fun i ↦ (hf i).continuous
  by_cases hball : z ∈ Metric.closedBall x (lStar f (lMax L) x)
  · exact isStrictlyFeasible_of_mem_closedBall_lStar hf_cont hL hx hball
  · have hnorm_gt : lStar f (lMax L) x < ‖z - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hlMax : 0 < lMax L := lMax_pos fun i ↦ (hL i).1
    have hlStar_pos : 0 < lStar f (lMax L) x := lStar_pos hlMax hx
    have hnorm_pos : 0 < ‖z - x‖ := hlStar_pos.trans hnorm_gt
    by_contra hz_not
    obtain ⟨t, ht, hseg, i, hfz⟩ := exists_firstExit_of_not_isStrictlyFeasible hf_cont hx hz_not
    have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      ht.1.le hseg (fun w _ ↦ ((hf i).differentiable one_ne_zero) w)
      (fun y₁ hy₁ y₂ hy₂ ↦ hasLipGradOn_iff.mp (hM i).2 y₁ hy₁ y₂ hy₂)
    have hf_taylor : f i (x + t • (z - x)) ≤
        f i x + t * ⟪∇ (f i) x, z - x⟫_ℝ + (M i / 2) * t ^ 2 * ‖z - x‖ ^ 2 := by
      have hab := (abs_le.mp hrem).2
      linarith
    have hgrad_err : ⟪∇ (f i) x, z - x⟫_ℝ ≤
        ⟪gradApprox (f i) (nuStar f (lMax L) Mmax x ε) x, z - x⟫_ℝ +
          (M i * lStar f (lMax L) x / 2) * ‖z - x‖ := by
      have herr_norm := norm_gradError_nuStar_le_half_mul_lStar (hf i) (hM i).2
        hf_cont hL hMmax hε hx
      have hcs : -⟪gradError (f i) (nuStar f (lMax L) Mmax x ε) x, z - x⟫_ℝ ≤
          ‖gradError (f i) (nuStar f (lMax L) Mmax x ε) x‖ * ‖z - x‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsplit : ∇ (f i) x =
          gradApprox (f i) (nuStar f (lMax L) Mmax x ε) x -
            gradError (f i) (nuStar f (lMax L) Mmax x ε) x := by
        rw [gradError_def]; abel
      have herr_mul : ‖gradError (f i) (nuStar f (lMax L) Mmax x ε) x‖ * ‖z - x‖ ≤
          (M i * lStar f (lMax L) x / 2) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right herr_norm hnorm_pos.le
      rw [hsplit, inner_sub_left]
      linarith
    have hz_quad := (mem_localFeasibleSet_iff.mp hz) i
    have hfx_scale : f i x ≤ t * f i x := by
      nlinarith [hx i, ht.2]
    have hlin_bound : f i x + t * ⟪gradApprox (f i) (nuStar f (lMax L) Mmax x ε) x, z - x⟫_ℝ ≤
        -2 * M i * t * ‖z - x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hz_quad ht.1.le
      nlinarith
    have ht_sq : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have hquad_scale : (M i / 2) * t ^ 2 * ‖z - x‖ ^ 2 ≤ (M i / 2) * t * ‖z - x‖ ^ 2 := by
      have hnonneg : 0 ≤ (M i / 2) * ‖z - x‖ ^ 2 := by
        have := (hM i).1
        positivity
      nlinarith
    have htotal : f i (x + t • (z - x)) ≤
        t * ‖z - x‖ * (M i / 2) * (lStar f (lMax L) x - 3 * ‖z - x‖) := by
      have h1 : t * ⟪∇ (f i) x, z - x⟫_ℝ ≤
          t * ⟪gradApprox (f i) (nuStar f (lMax L) Mmax x ε) x, z - x⟫_ℝ +
            t * ((M i * lStar f (lMax L) x / 2) * ‖z - x‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hgrad_err ht.1.le]
      linarith [show -2 * M i * t * ‖z - x‖ ^ 2 + t * ((M i * lStar f (lMax L) x / 2) * ‖z - x‖) +
          (M i / 2) * t * ‖z - x‖ ^ 2 =
          t * ‖z - x‖ * (M i / 2) * (lStar f (lMax L) x - 3 * ‖z - x‖) by ring]
    have hneg : t * ‖z - x‖ * (M i / 2) * (lStar f (lMax L) x - 3 * ‖z - x‖) < 0 := by
      have hMi : 0 < M i := (hM i).1
      have hpos_pref : 0 < t * ‖z - x‖ * (M i / 2) :=
        mul_pos (mul_pos ht.1 hnorm_pos) (half_pos hMi)
      have hneg_fac : lStar f (lMax L) x - 3 * ‖z - x‖ < 0 := by linarith
      exact mul_neg_of_pos_of_neg hpos_pref hneg_fac
    linarith

/-- Combined properties of `localFeasibleSet`: all finite-difference sample points are feasible
(in fact strictly feasible), `localFeasibleSet f (lMax L) Mmax M x ε` is convex, and every
point in `localFeasibleSet f (lMax L) Mmax M x ε` is strictly feasible. -/
theorem local_feasible_set_theorem [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L M : Fin m → ℝ} {Mmax ε : ℝ}
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hM : ∀ i : Fin m, 0 < M i ∧ HasLipGradOn (f i) (M i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    (∀ j : Fin d, x + nuStar f (lMax L) Mmax x ε • coordVec j ∈ feasibleSet f) ∧
      Convex ℝ (localFeasibleSet f (lMax L) Mmax M x ε) ∧
      ∀ z ∈ localFeasibleSet f (lMax L) Mmax M x ε, IsStrictlyFeasible f z :=
  ⟨fun j ↦ (samples_isStrictlyFeasible_localFeasibleSet
      (fun i ↦ (hf i).continuous) hL hMmax hε hx j).mem_feasibleSet,
   convex_localFeasibleSet f (lMax L) Mmax (fun i ↦ (hM i).1.le) x ε,
   fun _ hz ↦ isStrictlyFeasible_of_mem_localFeasibleSet hf hL hM hMmax hε hx hz⟩

/-- Largest nonnegative step length $\beta$ along ray `s` remaining inside
`localFeasibleSet f Lmax Mmax M x ε`. -/
noncomputable def betaMax [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ x + β • s ∈ localFeasibleSet f Lmax Mmax M x ε}

/-- Definitional unfolding of `betaMax`. -/
theorem betaMax_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    betaMax f Lmax Mmax M x ε s =
      sSup {β : ℝ | 0 ≤ β ∧ x + β • s ∈ localFeasibleSet f Lmax Mmax M x ε} := rfl

private lemma bddAbove_ray_localFeasibleSet [NeZero m]
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ) {M : Fin m → ℝ}
    (hM : ∀ i : Fin m, 0 < M i) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    BddAbove {β : ℝ | 0 ≤ β ∧ x + β • s ∈ localFeasibleSet f Lmax Mmax M x ε} := by
  obtain ⟨R, hR⟩ :=
    (isCompact_localFeasibleSet f Lmax Mmax hM x ε).isBounded.subset_closedBall x
  refine ⟨R / ‖s‖, fun β hβ ↦ ?_⟩
  have hnorm : ‖(x + β • s) - x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hβ.2
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ.1] at hnorm
  exact (le_div_iff₀ (norm_pos_iff.mpr hs)).mpr hnorm

/-- Nonnegativity of `betaMax` when `x ∈ feasibleSet f`, `∀ i, 0 < M i`, and `s ≠ 0`. -/
theorem betaMax_nonneg [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (Lmax Mmax : ℝ) {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 < M i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ feasibleSet f) (ε : ℝ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    0 ≤ betaMax f Lmax Mmax M x ε s := by
  refine le_csSup (bddAbove_ray_localFeasibleSet f Lmax Mmax hM x ε hs) ?_
  exact ⟨le_rfl, by simpa using self_mem_localFeasibleSet Lmax Mmax M hx ε⟩

/-- Maximality: any `β ≥ 0` with `x + β • s ∈ localFeasibleSet` satisfies `β ≤ betaMax`. -/
theorem le_betaMax_of_mem [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (Lmax Mmax : ℝ) {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 < M i)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_mem : x + β • s ∈ localFeasibleSet f Lmax Mmax M x ε) :
    β ≤ betaMax f Lmax Mmax M x ε s :=
  le_csSup (bddAbove_ray_localFeasibleSet f Lmax Mmax hM x ε hs) ⟨hβ0, hβ_mem⟩

/-- Attainment: `x + betaMax ... • s` belongs to `localFeasibleSet` whenever `x ∈ feasibleSet f`,
`∀ i, 0 < M i`, and `s ≠ 0`. -/
theorem add_betaMax_smul_mem_localFeasibleSet [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (Lmax Mmax : ℝ) {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 < M i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ feasibleSet f) (ε : ℝ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    x + betaMax f Lmax Mmax M x ε s • s ∈ localFeasibleSet f Lmax Mmax M x ε := by
  let S : Set ℝ := {β : ℝ | 0 ≤ β ∧ x + β • s ∈ localFeasibleSet f Lmax Mmax M x ε}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun β : ℝ ↦ x + β • s) := by fun_prop
    exact isClosed_Ici.inter ((isClosed_localFeasibleSet f Lmax Mmax M x ε).preimage hcont)
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using self_mem_localFeasibleSet Lmax Mmax M hx ε⟩
  exact (hS_closed.csSup_mem hS_ne (bddAbove_ray_localFeasibleSet f Lmax Mmax hM x ε hs)).2

/-- Consequently, `x + betaMax ... • s` is strictly feasible for any `s ≠ 0` at a strictly
feasible center `x`. -/
theorem isStrictlyFeasible_add_betaMax_smul [NeZero d] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L M : Fin m → ℝ} {Mmax ε : ℝ}
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (f i))
    (hL : ∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f))
    (hM : ∀ i : Fin m, 0 < M i ∧ HasLipGradOn (f i) (M i) (feasibleSet f))
    (hMmax : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    IsStrictlyFeasible f (x + betaMax f (lMax L) Mmax M x ε s • s) :=
  isStrictlyFeasible_of_mem_localFeasibleSet hf hL hM hMmax hε hx
    (add_betaMax_smul_mem_localFeasibleSet (lMax L) Mmax (fun i ↦ (hM i).1)
      hx.mem_feasibleSet ε hs)

end LocalFeasibleSet

end Papers.arxiv_2304_01797
