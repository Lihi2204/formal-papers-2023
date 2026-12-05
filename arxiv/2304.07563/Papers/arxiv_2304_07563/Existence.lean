module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhimin Zhang,
   "Error estimates of invariant-preserving difference schemes for the rotation-two-component
   Camassa--Holm system with small energy", arXiv:2304.07563 (v1),
   https://arxiv.org/abs/2304.07563v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_07563/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2304_07563.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2304_07563.GridLemmas
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Existence of Numerical Solutions, Decoupled Solvability, and Linearized Fixed Points

Existence of numerical solutions to the two-level coupled nonlinear difference scheme for the
periodic rotation-two-component Camassa--Holm (R2CH) system, solvability analysis of the decoupled
linear elevation equation, and fixed-point consistency of the linearized iteration scheme in
`arXiv:2304.07563v1` (Section 3.3 and Section 5):

1. Finite-dimensional Browder acute-angle zero theorem derived from the Brouwer fixed-point theorem
   via radial reflection on the closed ball.
2. Unconditional existence of $M$-periodic solutions to the coupled nonlinear R2CH difference
   scheme across all time steps $0 \le n \le N$ on $\mathbb{R}^M \oplus \mathbb{R}^M$ when
   $1 - 2\Omega\kappa > 0$.
3. Unique solvability of the decoupled linear elevation equation under the Courant--Friedrichs--Lewy
   condition $\frac{\tau}{2h}\|u\|_\infty < 1$, paired with an explicit $M = 4$ singularity
   counterexample demonstrating failure of existence when that condition is omitted.
4. Fixed-point consistency showing that any fixed point of the two-level linearized iteration step
   recovers an exact step of the coupled nonlinear difference scheme.

## Main declarations

- `Papers.arxiv_2304_07563.browder_theorem_of_radius`,
  `Papers.arxiv_2304_07563.browder_theorem`
- `Papers.arxiv_2304_07563.exists_differenceSchemeStep`,
  `Papers.arxiv_2304_07563.theorem2_1_existence`
- `Papers.arxiv_2304_07563.remark3_4_homogeneous_rho_zero`,
  `Papers.arxiv_2304_07563.remark3_4_unique_rho_step`,
  `Papers.arxiv_2304_07563.not_exists_decoupled_rho_step_four`
- `Papers.arxiv_2304_07563.isDifferenceSchemeStep_of_iterFixedPoint`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- : `browder_theorem_of_radius`, `browder_theorem`
- , : `exists_differenceSchemeStep`, `theorem2_1_existence`,
  `remark3_4_homogeneous_rho_zero`, `remark3_4_unique_rho_step`,
  `not_exists_decoupled_rho_step_four`
- : `isDifferenceSchemeStep_of_iterFixedPoint`

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on the decoupled linear step in
Section 3.3 (`not_exists_decoupled_rho_step_four`).
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### 1. Finite-Dimensional Browder Acute-Angle Zero Theorem -/

/-- Browder fixed-point zero theorem on a closed ball of prescribed radius $\alpha > 0$ in a
finite-dimensional real inner product space: if $\Theta : H \to H$ is continuous and
$\langle \Theta(z), z \rangle_{\mathbb{R}} \ge 0$ whenever $\|z\| = \alpha$, then $\Theta$ admits a
zero $z^*$ with $\|z^*\| \le \alpha$. -/
theorem browder_theorem_of_radius
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Θ : H → H} (hΘ : Continuous Θ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ z : H, ‖z‖ = α → 0 ≤ inner ℝ (Θ z) z) :
    ∃ zStar : H, ‖zStar‖ ≤ α ∧ Θ zStar = 0 := by
  by_contra hnot
  push Not at hnot
  have hno_zero : ∀ z ∈ Metric.closedBall (0 : H) α, Θ z ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hnot z hz
  have hnorm_ne : ∀ z ∈ Metric.closedBall (0 : H) α, ‖Θ z‖ ≠ 0 :=
    fun z hz ↦ norm_ne_zero_iff.mpr (hno_zero z hz)
  have hT_norm : ∀ z : H, Θ z ≠ 0 → ‖-((α / ‖Θ z‖) • Θ z)‖ = α := fun z hz ↦ by
    have hpos : 0 < ‖Θ z‖ := norm_pos_iff.mpr hz
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hα, abs_of_pos hpos,
      div_mul_cancel₀ α hpos.ne']
  have hT_cont : ContinuousOn (fun z ↦ -((α / ‖Θ z‖) • Θ z)) (Metric.closedBall 0 α) :=
    ContinuousOn.neg (ContinuousOn.smul
      (continuousOn_const.div (continuous_norm.comp_continuousOn hΘ.continuousOn) hnorm_ne)
      hΘ.continuousOn)
  have hT_maps : Set.MapsTo (fun z ↦ -((α / ‖Θ z‖) • Θ z))
      (Metric.closedBall (0 : H) α) (Metric.closedBall (0 : H) α) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hT_norm z (hno_zero z hz)]
  obtain ⟨z₀, hz₀_mem, hT_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall (0 : H) α) (convex_closedBall (0 : H) α)
    (Metric.nonempty_closedBall.mpr hα.le) hT_cont hT_maps
  have hz₀_norm : ‖z₀‖ = α := by
    rw [← hT_fix.eq]
    exact hT_norm z₀ (hno_zero z₀ hz₀_mem)
  have hΘ_pos : 0 < ‖Θ z₀‖ := norm_pos_iff.mpr (hno_zero z₀ hz₀_mem)
  have hinner_nn : 0 ≤ inner ℝ (Θ z₀) z₀ := hcoer z₀ hz₀_norm
  have hinner_eq : inner ℝ (-((α / ‖Θ z₀‖) • Θ z₀)) z₀ = inner ℝ z₀ z₀ :=
    congrArg (fun u ↦ inner ℝ u z₀) hT_fix.eq
  rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz₀_norm] at hinner_eq
  have hprod_nn : 0 ≤ (α / ‖Θ z₀‖) * inner ℝ (Θ z₀) z₀ :=
    mul_nonneg (div_nonneg hα.le hΘ_pos.le) hinner_nn
  linarith [sq_pos_of_pos hα]

/-- Existential-radius Browder zero theorem in a finite-dimensional real inner product space: if
there exists $\alpha > 0$ such that $\langle \Theta(z), z \rangle_{\mathbb{R}} \ge 0$ for all
$\|z\| = \alpha$, then there exist $\alpha > 0$ and $z^* \in H$ with $\|z^*\| \le \alpha$ and
$\Theta(z^*) = 0$. -/
theorem browder_theorem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Θ : H → H} (hΘ : Continuous Θ)
    (hcoer : ∃ α > 0, ∀ z : H, ‖z‖ = α → 0 ≤ inner ℝ (Θ z) z) :
    ∃ α > 0, ∃ zStar : H, ‖zStar‖ ≤ α ∧ Θ zStar = 0 := by
  rcases hcoer with ⟨α, hα, h⟩
  exact ⟨α, hα, browder_theorem_of_radius hΘ hα h⟩

/-! ### 2. Unconditional Existence of Numerical Solutions -/

private lemma gridInner_eq_zero_of_spatialIdx {M : ℕ} (h : ℝ) {f : ℤ → ℝ}
    (hf : ∀ i ∈ spatialIdx M, f i = 0) (v : ℤ → ℝ) :
    gridInner M h f v = 0 := by
  rw [gridInner_def, Finset.sum_eq_zero fun i hi ↦ by rw [hf i hi, zero_mul], mul_zero]

private lemma gridInner_spatialMomOp_self {M : ℕ} (h κ σ μ Ω : ℝ) {um ρm : ℤ → ℝ}
    (hum : Function.Periodic um (M : ℤ)) (hρm : Function.Periodic ρm (M : ℤ)) :
    gridInner M h (spatialMomOp h κ σ μ Ω um ρm) um =
      -(1 - 2 * Ω * κ) * gridInner M h ρm (centralFirstDiff h (fun j ↦ ρm j * um j)) := by
  have hprod : Function.Periodic (fun j ↦ ρm j * um j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hρm j, hum j]
  have hmul1 : gridInner M h (fun i ↦ (1 - 2 * Ω * κ) * ρm i * centralFirstDiff h ρm i) um =
      (1 - 2 * Ω * κ) * gridInner M h (centralFirstDiff h ρm) (fun j ↦ ρm j * um j) := by
    rw [gridInner_def, gridInner_def, mul_left_comm (1 - 2 * Ω * κ) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul2 : gridInner M h
        (fun i ↦ 2 * Ω * ρm i * centralFirstDiff h (fun j ↦ ρm j * um j) i) um =
      2 * Ω * gridInner M h (centralFirstDiff h (fun j ↦ ρm j * um j)) (fun j ↦ ρm j * um j) := by
    rw [gridInner_def, gridInner_def, mul_left_comm (2 * Ω) h]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [spatialMomOp_def, gridInner_sub_left, gridInner_add_left, gridInner_add_left,
    gridInner_sub_left, gridInner_add_left,
    gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_centralFirstDiff_self h hum, gridInner_psiOp_self h hum hum,
    gridInner_psiOp_self h (periodic_centralSecondDiff h hum) hum,
    gridInner_centralFirstDiff_centralSecondDiff_self h hum,
    hmul1, gridInner_centralFirstDiff_skew h hρm hprod,
    hmul2, gridInner_centralFirstDiff_self h hprod]
  ring

private def idxModFin {M : ℕ} (hM : 0 < M) (i : ℤ) : Fin M :=
  ⟨((i - 1) % (M : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (M : ℤ) := by omega
    have hnn := Int.emod_nonneg (i - 1) hpos.ne'
    have hlt := Int.emod_lt_of_pos (i - 1) hpos
    omega⟩

private def finToSpatial {M : ℕ} (k : Fin M) : ℤ :=
  (k.val : ℤ) + 1

private lemma finToSpatial_mem {M : ℕ} (k : Fin M) : finToSpatial k ∈ spatialIdx M := by
  rw [mem_spatialIdx, finToSpatial]
  exact ⟨by omega, by omega⟩

private lemma idxModFin_add_period {M : ℕ} (hM : 0 < M) (i : ℤ) :
    idxModFin hM (i + (M : ℤ)) = idxModFin hM i := by
  apply Fin.ext
  dsimp only [idxModFin]
  rw [show i + (M : ℤ) - 1 = (i - 1) + (M : ℤ) by ring, Int.add_emod_right]

private lemma idxModFin_finToSpatial {M : ℕ} (hM : 0 < M) (k : Fin M) :
    idxModFin hM (finToSpatial k) = k := by
  apply Fin.ext
  dsimp only [idxModFin, finToSpatial]
  rw [add_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private lemma finToSpatial_idxModFin {M : ℕ} (hM : 0 < M) {i : ℤ} (hi : i ∈ spatialIdx M) :
    finToSpatial (idxModFin hM i) = i := by
  rw [mem_spatialIdx] at hi
  dsimp only [finToSpatial, idxModFin]
  have hmod : (i - 1) % (M : ℤ) = i - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega

private lemma sum_spatialIdx_idxModFin {M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) :
    (∑ i ∈ spatialIdx M, g (idxModFin hM i)) = ∑ k : Fin M, g k := by
  refine Finset.sum_bij (fun i _ ↦ idxModFin hM i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    fun _ _ ↦ rfl
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [← finToSpatial_idxModFin hM hi₁, ← finToSpatial_idxModFin hM hi₂, heq]
  · intro k _
    exact ⟨finToSpatial k, finToSpatial_mem k, idxModFin_finToSpatial hM k⟩

private lemma eq_of_periodic_eq_on_spatialIdx {M : ℕ} (hM : 0 < M) {v w : ℤ → ℝ}
    (hv : Function.Periodic v (M : ℤ)) (hw : Function.Periodic w (M : ℤ))
    (heq : ∀ i ∈ spatialIdx M, v i = w i) (i : ℤ) : v i = w i := by
  set q : ℤ := (i - 1) / (M : ℤ)
  set r : ℤ := ((i - 1) % (M : ℤ)) + 1
  have hpos : (0 : ℤ) < (M : ℤ) := by omega
  have hr_mem : r ∈ spatialIdx M := by
    rw [mem_spatialIdx]; dsimp only [r]
    have hnn := Int.emod_nonneg (i - 1) hpos.ne'
    have hlt := Int.emod_lt_of_pos (i - 1) hpos
    omega
  have hi_decomp : r + q * (M : ℤ) = i := by
    dsimp only [q, r]; linarith [Int.emod_add_mul_ediv (i - 1) (M : ℤ)]
  have hvq := hv.int_mul q r; have hwq := hw.int_mul q r
  simp only [Int.cast_id] at hvq hwq
  rw [← hi_decomp, hvq, hwq, heq r hr_mem]

private lemma continuous_centralFirstDiff_comp {X : Type*} [TopologicalSpace X] (h : ℝ)
    {F : X → ℤ → ℝ} (hF : ∀ j : ℤ, Continuous (fun z ↦ F z j)) (i : ℤ) :
    Continuous (fun z ↦ centralFirstDiff h (F z) i) := by
  have hrew : (fun z ↦ centralFirstDiff h (F z) i) =
      fun z ↦ (2 * h)⁻¹ * (F z (i + 1) - F z (i - 1)) := funext fun z ↦ by
    rw [centralFirstDiff_def, smul_eq_mul]
  rw [hrew]; exact continuous_const.mul ((hF (i + 1)).sub (hF (i - 1)))

private lemma continuous_centralSecondDiff_comp {X : Type*} [TopologicalSpace X] (h : ℝ)
    {F : X → ℤ → ℝ} (hF : ∀ j : ℤ, Continuous (fun z ↦ F z j)) (i : ℤ) :
    Continuous (fun z ↦ centralSecondDiff h (F z) i) := by
  have hrew : (fun z ↦ centralSecondDiff h (F z) i) =
      fun z ↦ (h ^ 2)⁻¹ * (F z (i + 1) - 2 * F z i + F z (i - 1)) := funext fun z ↦ by
    rw [centralSecondDiff_def, smul_eq_mul, smul_eq_mul]
  rw [hrew]
  exact continuous_const.mul (((hF (i + 1)).sub (continuous_const.mul (hF i))).add (hF (i - 1)))

private lemma continuous_psiOp_comp {X : Type*} [TopologicalSpace X] (h : ℝ)
    {F G : X → ℤ → ℝ} (hF : ∀ j : ℤ, Continuous (fun z ↦ F z j))
    (hG : ∀ j : ℤ, Continuous (fun z ↦ G z j)) (i : ℤ) :
    Continuous (fun z ↦ psiOp h (F z) (G z) i) := by
  simp only [psiOp_apply]
  exact continuous_const.mul (((hF i).mul (continuous_centralFirstDiff_comp h hG i)).add
    (continuous_centralFirstDiff_comp h (fun j ↦ (hF j).mul (hG j)) i))

/-- Single-step existence for the coupled nonlinear R2CH difference scheme: given any $M$-periodic
level-$n$ state $(u^n, \rho^n)$ with $M > 0$, $h > 0$, $\tau > 0$, and $1 - 2\Omega\kappa > 0$,
there exists an $M$-periodic level-$(n+1)$ state $(u^{n+1}, \rho^{n+1})$ solving the scheme step. -/
theorem exists_differenceSchemeStep
    {M : ℕ} {h τ κ σ μ Ω : ℝ} (hM : 0 < M) (hh : 0 < h) (hτ : 0 < τ)
    (hΩκ : 0 < 1 - 2 * Ω * κ) {un ρn : ℤ → ℝ}
    (hun : Function.Periodic un (M : ℤ)) (hρn : Function.Periodic ρn (M : ℤ)) :
    ∃ u1 ρ1 : ℤ → ℝ,
      Function.Periodic u1 (M : ℤ) ∧ Function.Periodic ρ1 (M : ℤ) ∧
      IsDifferenceSchemeStep M h τ κ σ μ Ω
        (fun m ↦ if m = 0 then un else u1) (fun m ↦ if m = 0 then ρn else ρ1) 0 := by
  let H := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  set su : ℝ := Real.sqrt h
  set sρ : ℝ := Real.sqrt (h * (1 - 2 * Ω * κ))
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr hh
  have hsρ_pos : 0 < sρ := Real.sqrt_pos.mpr (mul_pos hh hΩκ)
  have hsu_sq : su ^ 2 = h := Real.sq_sqrt hh.le
  have hsρ_sq : sρ ^ 2 = h * (1 - 2 * Ω * κ) := Real.sq_sqrt (mul_pos hh hΩκ).le
  let uz : H → ℤ → ℝ := fun z i ↦ z.ofLp (Sum.inl (idxModFin hM i)) / su
  let ρz : H → ℤ → ℝ := fun z i ↦ z.ofLp (Sum.inr (idxModFin hM i)) / sρ
  have huz_per : ∀ z : H, Function.Periodic (uz z) (M : ℤ) := fun z i ↦ by
    dsimp only [uz]; rw [idxModFin_add_period hM i]
  have hρz_per : ∀ z : H, Function.Periodic (ρz z) (M : ℤ) := fun z i ↦ by
    dsimp only [ρz]; rw [idxModFin_add_period hM i]
  have huz_cont : ∀ i : ℤ, Continuous (fun z : H ↦ uz z i) := fun i ↦
    ((continuous_apply (Sum.inl (idxModFin hM i))).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ))).div_const su
  have hρz_cont : ∀ i : ℤ, Continuous (fun z : H ↦ ρz z i) := fun i ↦
    ((continuous_apply (Sum.inr (idxModFin hM i))).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ))).div_const sρ
  let Ru : H → ℤ → ℝ := fun z i ↦
    (2 / τ) * (uz z i - un i) -
      (2 / τ) * (centralSecondDiff h (uz z) i - centralSecondDiff h un i) +
      spatialMomOp h κ σ μ Ω (uz z) (ρz z) i
  let Rρ : H → ℤ → ℝ := fun z i ↦
    (2 / τ) * (ρz z i - ρn i) + centralFirstDiff h (fun j ↦ ρz z j * uz z j) i
  let Θ : H → H := fun z ↦ WithLp.toLp 2 fun s ↦ match s with
    | Sum.inl k => su * Ru z (finToSpatial k)
    | Sum.inr k => sρ * Rρ z (finToSpatial k)
  have hRu_cont : ∀ i : ℤ, Continuous (fun z : H ↦ Ru z i) := fun i ↦ by
    dsimp only [Ru]; simp only [spatialMomOp_apply]
    have hd2u := continuous_centralSecondDiff_comp h huz_cont
    exact (((continuous_const.mul ((huz_cont i).sub continuous_const)).sub
      (continuous_const.mul ((hd2u i).sub continuous_const))).add
      (((((continuous_const.mul (continuous_centralFirstDiff_comp h huz_cont i)).add
        (continuous_const.mul (continuous_psiOp_comp h huz_cont huz_cont i))).sub
        (continuous_const.mul (continuous_psiOp_comp h hd2u huz_cont i))).add
        (continuous_const.mul (continuous_centralFirstDiff_comp h hd2u i))).add
        ((continuous_const.mul (hρz_cont i)).mul
          (continuous_centralFirstDiff_comp h hρz_cont i)) |>.sub
        ((continuous_const.mul (hρz_cont i)).mul
          (continuous_centralFirstDiff_comp h (fun j ↦ (hρz_cont j).mul (huz_cont j)) i))))
  have hRρ_cont : ∀ i : ℤ, Continuous (fun z : H ↦ Rρ z i) := fun i ↦
    (continuous_const.mul ((hρz_cont i).sub continuous_const)).add
      (continuous_centralFirstDiff_comp h (fun j ↦ (hρz_cont j).mul (huz_cont j)) i)
  have hΘ_cont : Continuous Θ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ)).comp (continuous_pi fun s ↦ ?_)
    cases s with
    | inl k => exact continuous_const.mul (hRu_cont (finToSpatial k))
    | inr k => exact continuous_const.mul (hRρ_cont (finToSpatial k))
  have hnorm_uz : ∀ z : H, gridNorm M h (uz z) ^ 2 = ∑ k : Fin M, z.ofLp (Sum.inl k) ^ 2 := by
    intro z; rw [gridNorm_sq hh.le, gridInner_def]
    have hrew : (∑ i ∈ spatialIdx M, uz z i * uz z i) =
        ∑ i ∈ spatialIdx M, (z.ofLp (Sum.inl (idxModFin hM i)) ^ 2 / h) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [uz]; rw [← hsu_sq]; ring
    rw [hrew, sum_spatialIdx_idxModFin hM (fun k ↦ z.ofLp (Sum.inl k) ^ 2 / h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_div_cancel₀ _ hh.ne'
  have hnorm_ρz : ∀ z : H, (1 - 2 * Ω * κ) * gridNorm M h (ρz z) ^ 2 =
      ∑ k : Fin M, z.ofLp (Sum.inr k) ^ 2 := by
    intro z; rw [gridNorm_sq hh.le, gridInner_def, ← mul_assoc, mul_comm (1 - 2 * Ω * κ) h]
    have hrew : (∑ i ∈ spatialIdx M, ρz z i * ρz z i) =
        ∑ i ∈ spatialIdx M, (z.ofLp (Sum.inr (idxModFin hM i)) ^ 2 / (h * (1 - 2 * Ω * κ))) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [ρz]; rw [← hsρ_sq]; ring
    rw [hrew, sum_spatialIdx_idxModFin hM
      (fun k ↦ z.ofLp (Sum.inr k) ^ 2 / (h * (1 - 2 * Ω * κ))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_div_cancel₀ _ (mul_pos hh hΩκ).ne'
  have hnorm_z : ∀ z : H,
      ‖z‖ ^ 2 = gridNorm M h (uz z) ^ 2 + (1 - 2 * Ω * κ) * gridNorm M h (ρz z) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, hnorm_uz z, hnorm_ρz z]
    simp only [Real.norm_eq_abs, sq_abs]
  have hinner_Θ : ∀ z : H,
      inner ℝ (Θ z) z =
        gridInner M h (Ru z) (uz z) + (1 - 2 * Ω * κ) * gridInner M h (Rρ z) (ρz z) := by
    intro z
    conv_lhs => rw [show z = WithLp.toLp 2 z.ofLp from rfl]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, star_trivial]
    have hl : (∑ k : Fin M, z.ofLp (Sum.inl k) * (su * Ru z (finToSpatial k))) =
        gridInner M h (Ru z) (uz z) := by
      rw [gridInner_def, ← sum_spatialIdx_idxModFin hM
        (fun k ↦ z.ofLp (Sum.inl k) * (su * Ru z (finToSpatial k))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [finToSpatial_idxModFin hM hi]; dsimp only [uz]; rw [← hsu_sq]; field_simp [hsu_pos.ne']
    have hr : (∑ k : Fin M, z.ofLp (Sum.inr k) * (sρ * Rρ z (finToSpatial k))) =
        (1 - 2 * Ω * κ) * gridInner M h (Rρ z) (ρz z) := by
      rw [gridInner_def, ← mul_assoc, ← sum_spatialIdx_idxModFin hM
        (fun k ↦ z.ofLp (Sum.inr k) * (sρ * Rρ z (finToSpatial k))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [finToSpatial_idxModFin hM hi]; dsimp only [ρz]
      rw [show (1 - 2 * Ω * κ) * h = sρ ^ 2 by linarith [hsρ_sq]]; field_simp [hsρ_pos.ne']
    rw [hl, hr]
  set C₀ : ℝ := gridNorm M h un ^ 2 + (1 / 2 : ℝ) * gridSeminorm1 M h un ^ 2 +
    (1 - 2 * Ω * κ) * gridNorm M h ρn ^ 2
  have hC₀_nn : 0 ≤ C₀ := add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))
    (mul_nonneg hΩκ.le (sq_nonneg _))
  set α : ℝ := Real.sqrt (C₀ + 1)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = C₀ + 1 := Real.sq_sqrt (by linarith)
  have hcoer : ∀ z : H, ‖z‖ = α → 0 ≤ inner ℝ (Θ z) z := by
    intro z hz
    have hRu_in : gridInner M h (Ru z) (uz z) =
        (2 / τ) * (gridNorm M h (uz z) ^ 2 - gridInner M h un (uz z) +
          gridSeminorm1 M h (uz z) ^ 2 - gradInner M h un (uz z)) -
          (1 - 2 * Ω * κ) *
            gridInner M h (ρz z) (centralFirstDiff h (fun j ↦ ρz z j * uz z j)) := by
      have hd2_diff : (fun i ↦ centralSecondDiff h (uz z) i - centralSecondDiff h un i) =
          centralSecondDiff h (fun i ↦ uz z i - un i) := funext fun i ↦ by
        rw [centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def]
        simp only [smul_eq_mul]; ring
      have hper_sub : Function.Periodic (fun i ↦ uz z i - un i) (M : ℤ) := fun i ↦ by
        dsimp only; rw [huz_per z i, hun i]
      dsimp only [Ru]
      rw [gridInner_add_left, gridInner_sub_left, gridInner_smul_left, gridInner_smul_left,
        gridInner_sub_left, hd2_diff,
        gridInner_centralSecondDiff_eq_neg_gradInner h hper_sub (huz_per z),
        gradInner_sub_left, ← gridNorm_sq hh.le (uz z), ← gridSeminorm1_sq hh.le (uz z),
        gridInner_spatialMomOp_self h κ σ μ Ω (huz_per z) (hρz_per z)]; ring
    have hRρ_in : gridInner M h (Rρ z) (ρz z) =
        (2 / τ) * (gridNorm M h (ρz z) ^ 2 - gridInner M h ρn (ρz z)) +
          gridInner M h (ρz z) (centralFirstDiff h (fun j ↦ ρz z j * uz z j)) := by
      dsimp only [Rρ]
      rw [gridInner_add_left, gridInner_smul_left, gridInner_sub_left,
        ← gridNorm_sq hh.le (ρz z),
        gridInner_comm M h (centralFirstDiff h (fun j ↦ ρz z j * uz z j)) (ρz z)]
    have hcs_u : gridInner M h un (uz z) ≤
        (1 / 2 : ℝ) * gridNorm M h (uz z) ^ 2 + (1 / 2 : ℝ) * gridNorm M h un ^ 2 := by
      have h1 := (le_abs_self (gridInner M h un (uz z))).trans
        (abs_gridInner_le (M := M) hh.le un (uz z))
      nlinarith [sq_nonneg (gridNorm M h (uz z) - gridNorm M h un)]
    have hcs_g : gradInner M h un (uz z) ≤
        gridSeminorm1 M h (uz z) ^ 2 + (1 / 4 : ℝ) * gridSeminorm1 M h un ^ 2 := by
      have h1 := (le_abs_self (gradInner M h un (uz z))).trans
        (abs_gradInner_le (M := M) hh.le un (uz z))
      nlinarith [sq_nonneg (gridSeminorm1 M h (uz z) - (1 / 2 : ℝ) * gridSeminorm1 M h un)]
    have hcs_ρ : gridInner M h ρn (ρz z) ≤
        (1 / 2 : ℝ) * gridNorm M h (ρz z) ^ 2 + (1 / 2 : ℝ) * gridNorm M h ρn ^ 2 := by
      have h1 := (le_abs_self (gridInner M h ρn (ρz z))).trans
        (abs_gridInner_le (M := M) hh.le ρn (ρz z))
      nlinarith [sq_nonneg (gridNorm M h (ρz z) - gridNorm M h ρn)]
    have hquad_ge : (1 / 2 : ℝ) * (‖z‖ ^ 2 - C₀) ≤
        (gridNorm M h (uz z) ^ 2 - gridInner M h un (uz z) +
          gridSeminorm1 M h (uz z) ^ 2 - gradInner M h un (uz z)) +
          (1 - 2 * Ω * κ) * (gridNorm M h (ρz z) ^ 2 - gridInner M h ρn (ρz z)) := by
      rw [hnorm_z z]; dsimp only [C₀]; linarith [mul_le_mul_of_nonneg_left hcs_ρ hΩκ.le]
    have hinner_id : inner ℝ (Θ z) z =
        (2 / τ) * ((gridNorm M h (uz z) ^ 2 - gridInner M h un (uz z) +
          gridSeminorm1 M h (uz z) ^ 2 - gradInner M h un (uz z)) +
          (1 - 2 * Ω * κ) * (gridNorm M h (ρz z) ^ 2 - gridInner M h ρn (ρz z))) := by
      rw [hinner_Θ z, hRu_in, hRρ_in]; ring
    rw [hinner_id]
    have hval : ‖z‖ ^ 2 - C₀ = 1 := by rw [hz, hα_sq]; ring
    rw [hval] at hquad_ge
    exact mul_nonneg (div_pos two_pos hτ).le (by linarith)
  obtain ⟨zStar, _, hΘ_zero⟩ := browder_theorem_of_radius hΘ_cont hα_pos hcoer
  have hRu_zero : ∀ i ∈ spatialIdx M, Ru zStar i = 0 := by
    intro i hi
    have hcoord : (Θ zStar).ofLp (Sum.inl (idxModFin hM i)) = 0 := by rw [hΘ_zero]; rfl
    change su * Ru zStar (finToSpatial (idxModFin hM i)) = 0 at hcoord
    rw [finToSpatial_idxModFin hM hi, mul_eq_zero, or_iff_right hsu_pos.ne'] at hcoord
    exact hcoord
  have hRρ_zero : ∀ i ∈ spatialIdx M, Rρ zStar i = 0 := by
    intro i hi
    have hcoord : (Θ zStar).ofLp (Sum.inr (idxModFin hM i)) = 0 := by rw [hΘ_zero]; rfl
    change sρ * Rρ zStar (finToSpatial (idxModFin hM i)) = 0 at hcoord
    rw [finToSpatial_idxModFin hM hi, mul_eq_zero, or_iff_right hsρ_pos.ne'] at hcoord
    exact hcoord
  set u1 : ℤ → ℝ := fun i ↦ 2 * uz zStar i - un i
  set ρ1 : ℤ → ℝ := fun i ↦ 2 * ρz zStar i - ρn i
  have hu1_per : Function.Periodic u1 (M : ℤ) := fun i ↦ by
    dsimp only [u1]; rw [huz_per zStar i, hun i]
  have hρ1_per : Function.Periodic ρ1 (M : ℤ) := fun i ↦ by
    dsimp only [ρ1]; rw [hρz_per zStar i, hρn i]
  refine ⟨u1, ρ1, hu1_per, hρ1_per, ?_⟩
  rw [isDifferenceSchemeStep_def]
  set useq : ℕ → ℤ → ℝ := fun m ↦ if m = 0 then un else u1
  set ρseq : ℕ → ℤ → ℝ := fun m ↦ if m = 0 then ρn else ρ1
  have havg_u : timeAvg useq 0 = uz zStar := funext fun j ↦ by
    simp only [timeAvg_apply, useq, u1, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; ring
  have havg_ρ : timeAvg ρseq 0 = ρz zStar := funext fun j ↦ by
    simp only [timeAvg_apply, ρseq, ρ1, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; ring
  have hdiff_u : timeDiff τ useq 0 = fun j ↦ (2 / τ) * (uz zStar j - un j) := funext fun j ↦ by
    simp only [timeDiff_apply, useq, u1, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; ring
  have hdiff_ρ : timeDiff τ ρseq 0 = fun j ↦ (2 / τ) * (ρz zStar j - ρn j) := funext fun j ↦ by
    simp only [timeDiff_apply, ρseq, ρ1, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; ring
  have hd2_diff : ∀ i : ℤ, centralSecondDiff h (timeDiff τ useq 0) i =
      (2 / τ) * (centralSecondDiff h (uz zStar) i - centralSecondDiff h un i) := fun i ↦ by
    rw [hdiff_u, centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def]
    simp only [smul_eq_mul]; ring
  exact ⟨fun i hi ↦ by rw [havg_u, havg_ρ, hd2_diff i, hdiff_u]; exact hRu_zero i hi,
    fun i hi ↦ by rw [havg_u, havg_ρ, hdiff_ρ]; exact hRρ_zero i hi⟩

/-- Unconditional existence of an $M$-periodic numerical solution $\{u_i^n, \rho_i^n\}$ to the
coupled nonlinear R2CH difference scheme across all $0 \le n \le N$ when $1 - 2\Omega\kappa >
0$. -/
theorem theorem2_1_existence
    {M N : ℕ} {L T κ σ μ Ω : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hL : 0 < L) (hT : 0 < T)
    (hΩκ : 0 < 1 - 2 * Ω * κ) (u0 ρ0 : ℝ → ℝ) :
    ∃ u ρ : ℕ → ℤ → ℝ,
      IsDifferenceSchemeSolution M N (gridStep L M) (timeStep T N) κ σ μ Ω u0 ρ0 u ρ := by
  set h := gridStep L M; set τ := timeStep T N
  have hh : 0 < h := gridStep_pos hL hM
  have hτ : 0 < τ := timeStep_pos hT hN
  let PerPair := { p : (ℤ → ℝ) × (ℤ → ℝ) //
    Function.Periodic p.1 (M : ℤ) ∧ Function.Periodic p.2 (M : ℤ) }
  let initPair : PerPair :=
    ⟨(fun i ↦ u0 (gridNode h (finToSpatial (idxModFin hM i))),
      fun i ↦ ρ0 (gridNode h (finToSpatial (idxModFin hM i)))),
      ⟨fun i ↦ by dsimp only; rw [idxModFin_add_period hM i],
       fun i ↦ by dsimp only; rw [idxModFin_add_period hM i]⟩⟩
  let nextPair : PerPair → PerPair := fun p ↦
    let hex := exists_differenceSchemeStep (κ := κ) (σ := σ) (μ := μ)
      hM hh hτ hΩκ p.2.1 p.2.2
    let u1 := Classical.choose hex
    let hex2 := Classical.choose_spec hex
    let ρ1 := Classical.choose hex2
    let hspec := Classical.choose_spec hex2
    ⟨(u1, ρ1), ⟨hspec.1, hspec.2.1⟩⟩
  let seq : ℕ → PerPair := Nat.rec initPair (fun _ p ↦ nextPair p)
  refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2, ?_⟩
  rw [isDifferenceSchemeSolution_def]
  refine ⟨fun n _ ↦ ?_, fun i hi ↦ ?_, fun n _ ↦ (seq n).2⟩
  · have hstep0 : IsDifferenceSchemeStep M h τ κ σ μ Ω
        (fun m ↦ if m = 0 then (seq n).1.1 else (seq (n + 1)).1.1)
        (fun m ↦ if m = 0 then (seq n).1.2 else (seq (n + 1)).1.2) 0 :=
      (Classical.choose_spec (Classical.choose_spec
        (exists_differenceSchemeStep (κ := κ) (σ := σ) (μ := μ)
          hM hh hτ hΩκ (seq n).2.1 (seq n).2.2))).2.2
    rw [isDifferenceSchemeStep_def] at hstep0 ⊢
    have havg_u : timeAvg (fun k ↦ (seq k).1.1) n =
        timeAvg (fun m ↦ if m = 0 then (seq n).1.1 else (seq (n + 1)).1.1) 0 :=
      funext fun j ↦ by simp only [timeAvg_apply, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    have havg_ρ : timeAvg (fun k ↦ (seq k).1.2) n =
        timeAvg (fun m ↦ if m = 0 then (seq n).1.2 else (seq (n + 1)).1.2) 0 :=
      funext fun j ↦ by simp only [timeAvg_apply, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    have hdiff_u : timeDiff τ (fun k ↦ (seq k).1.1) n =
        timeDiff τ (fun m ↦ if m = 0 then (seq n).1.1 else (seq (n + 1)).1.1) 0 :=
      funext fun j ↦ by simp only [timeDiff_apply, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    have hdiff_ρ : timeDiff τ (fun k ↦ (seq k).1.2) n =
        timeDiff τ (fun m ↦ if m = 0 then (seq n).1.2 else (seq (n + 1)).1.2) 0 :=
      funext fun j ↦ by simp only [timeDiff_apply, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    rw [havg_u, havg_ρ, hdiff_u, hdiff_ρ]; exact hstep0
  · change u0 (gridNode h (finToSpatial (idxModFin hM i))) = u0 (gridNode h i) ∧
      ρ0 (gridNode h (finToSpatial (idxModFin hM i))) = ρ0 (gridNode h i)
    rw [finToSpatial_idxModFin hM hi]; exact ⟨rfl, rfl⟩

/-! ### 3. Decoupled Linear Solvability, Singularity Counterexample, and Iteration Fixed Point -/

/-- Under the discrete Courant--Friedrichs--Lewy condition $\frac{\tau}{2h}\|u\|_\infty < 1$, any
$M$-periodic solution $\rho$ of the homogeneous equation $\frac{2}{\tau}\rho_i + \Delta_x(\rho u)_i
= 0$ vanishes identically. -/
theorem remark3_4_homogeneous_rho_zero
    {M : ℕ} {h τ : ℝ} (hM : 0 < M) (hh : 0 < h) (hτ : 0 < τ) {u ρ : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (hρ : Function.Periodic ρ (M : ℤ))
    (hcfl : (τ / (2 * h)) * gridSupNorm M u < 1)
    (hhom : ∀ i ∈ spatialIdx M, (2 / τ) * ρ i + centralFirstDiff h (fun j ↦ ρ j * u j) i = 0) :
    ∀ i : ℤ, ρ i = 0 := by
  have hρu_per : Function.Periodic (fun j ↦ ρ j * u j) (M : ℤ) := fun j ↦ by
    dsimp only; rw [hρ j, hu j]
  have hu_bdd : ∀ j : ℤ, |u j| ≤ gridSupNorm M u := fun j ↦ by
    have heq := eq_of_periodic_eq_on_spatialIdx (w := fun k ↦ u (finToSpatial (idxModFin hM k)))
      hM hu
      (fun k ↦ congrArg u (congrArg finToSpatial (idxModFin_add_period hM k)))
      (fun k hk ↦ congrArg u (finToSpatial_idxModFin hM hk).symm) j
    rw [heq]; exact abs_le_gridSupNorm u (finToSpatial_mem (idxModFin hM j))
  have hin := gridInner_eq_zero_of_spatialIdx h hhom ρ
  rw [gridInner_add_left, gridInner_smul_left, ← gridNorm_sq hh.le ρ,
    gridInner_centralFirstDiff_skew h hρu_per hρ] at hin
  have hnorm_eq : gridNorm M h ρ ^ 2 =
      (τ / 2) * gridInner M h (fun j ↦ ρ j * u j) (centralFirstDiff h ρ) := by
    have := congrArg ((τ / 2) * ·) hin; field_simp [hτ.ne'] at this; linarith
  have hmul_le := abs_gridInner_mul_le (M := M) hh.le ρ u (centralFirstDiff h ρ) hu_bdd
  have hinv_le := gridNorm_centralFirstDiff_le_inv_h hh hρ
  have hprod_le : gridInner M h (fun j ↦ ρ j * u j) (centralFirstDiff h ρ) ≤
      (gridSupNorm M u / h) * gridNorm M h ρ ^ 2 := by
    calc gridInner M h (fun j ↦ ρ j * u j) (centralFirstDiff h ρ)
        ≤ |gridInner M h (fun j ↦ ρ j * u j) (centralFirstDiff h ρ)| := le_abs_self _
      _ ≤ gridSupNorm M u * gridNorm M h ρ * gridNorm M h (centralFirstDiff h ρ) := hmul_le
      _ ≤ gridSupNorm M u * gridNorm M h ρ * ((1 / h) * gridNorm M h ρ) :=
          mul_le_mul_of_nonneg_left hinv_le
            (mul_nonneg (gridSupNorm_nonneg M u) (gridNorm_nonneg M h ρ))
      _ = (gridSupNorm M u / h) * gridNorm M h ρ ^ 2 := by ring
  have hsq_le : gridNorm M h ρ ^ 2 ≤ ((τ / (2 * h)) * gridSupNorm M u) * gridNorm M h ρ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ τ / 2)
    rw [← hnorm_eq] at hmul
    refine hmul.trans (le_of_eq ?_)
    ring
  have hsq_zero : gridNorm M h ρ ^ 2 = 0 := by
    have hnn : 0 ≤ gridNorm M h ρ ^ 2 := sq_nonneg _
    nlinarith
  have hnorm_zero : gridNorm M h ρ = 0 := sq_eq_zero_iff.mp hsq_zero
  have hsp_zero := (gridNorm_eq_zero_iff hh).mp hnorm_zero
  exact eq_of_periodic_eq_on_spatialIdx hM hρ (fun _ ↦ rfl) hsp_zero

/-- Under $\frac{\tau}{2h}\|u\|_\infty < 1$, for any $M$-periodic $u$ and any grid data $\rho^n$,
there exists a unique $M$-periodic function $\rho : \mathbb{Z} \to \mathbb{R}$ solving
$\frac{2}{\tau}(\rho_i - \rho_i^n) + \Delta_x(\rho u)_i = 0$ on $\mathbb{I}_M$. -/
theorem remark3_4_unique_rho_step
    {M : ℕ} {h τ : ℝ} (hM : 0 < M) (hh : 0 < h) (hτ : 0 < τ) {u : ℤ → ℝ}
    (hu : Function.Periodic u (M : ℤ)) (ρn : ℤ → ℝ)
    (hcfl : (τ / (2 * h)) * gridSupNorm M u < 1) :
    ∃! ρ : ℤ → ℝ, Function.Periodic ρ (M : ℤ) ∧
      ∀ i ∈ spatialIdx M,
        (2 / τ) * (ρ i - ρn i) + centralFirstDiff h (fun j ↦ ρ j * u j) i = 0 := by
  let extPer : (Fin M → ℝ) → ℤ → ℝ := fun v j ↦ v (idxModFin hM j)
  have hext_per : ∀ v : Fin M → ℝ, Function.Periodic (extPer v) (M : ℤ) := fun v j ↦ by
    dsimp only [extPer]; rw [idxModFin_add_period hM j]
  let A : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun v k ↦
        (2 / τ) * v k + centralFirstDiff h (fun j ↦ extPer v j * u j) (finToSpatial k)
      map_add' := fun v w ↦ funext fun k ↦ by
        simp only [Pi.add_apply, extPer, centralFirstDiff_def, smul_eq_mul]; ring
      map_smul' := fun c v ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, extPer, centralFirstDiff_def, smul_eq_mul]
        ring }
  have hA_inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hhom : ∀ i ∈ spatialIdx M,
        (2 / τ) * extPer v i + centralFirstDiff h (fun j ↦ extPer v j * u j) i = 0 := by
      intro i hi
      have hk := congrFun hv (idxModFin hM i)
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        finToSpatial_idxModFin hM hi] at hk
      exact hk
    have hzero := remark3_4_homogeneous_rho_zero hM hh hτ hu (hext_per v) hcfl hhom
    ext k
    simpa only [extPer, idxModFin_finToSpatial hM k, Pi.zero_apply] using hzero (finToSpatial k)
  have hA_surj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hA_inj
  obtain ⟨vStar, hvStar⟩ := hA_surj (fun k ↦ (2 / τ) * ρn (finToSpatial k))
  refine ⟨extPer vStar, ⟨hext_per vStar, fun i hi ↦ ?_⟩, fun ρ' ⟨hρ'_per, hρ'_eq⟩ ↦ ?_⟩
  · have hk := congrFun hvStar (idxModFin hM i)
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, finToSpatial_idxModFin hM hi] at hk
    dsimp only [extPer] at hk ⊢
    linarith
  · have hdiff_per : Function.Periodic (fun j ↦ ρ' j - extPer vStar j) (M : ℤ) := fun j ↦ by
      dsimp only; rw [hρ'_per j, hext_per vStar j]
    have hdiff_hom : ∀ i ∈ spatialIdx M,
        (2 / τ) * (ρ' i - extPer vStar i) +
          centralFirstDiff h (fun j ↦ (ρ' j - extPer vStar j) * u j) i = 0 := by
      intro i hi
      have h1 := hρ'_eq i hi
      have hk := congrFun hvStar (idxModFin hM i)
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, finToSpatial_idxModFin hM hi] at hk
      dsimp only [extPer] at hk ⊢
      rw [centralFirstDiff_def] at h1 hk ⊢
      simp only [smul_eq_mul] at h1 hk ⊢
      linarith
    have hz := remark3_4_homogeneous_rho_zero hM hh hτ hu hdiff_per hcfl hdiff_hom
    exact funext fun j ↦ sub_eq_zero.mp (hz j)

/-- Without the smallness condition $\frac{\tau}{2h}\|u\|_\infty < 1$, the decoupled linear
elevation equation $\frac{2}{\tau}(\rho_i - \rho_i^n) + \Delta_x(\rho u)_i = 0$ on $M = 4$ can fail
to admit any $4$-periodic solution $\rho$ for prescribed $4$-periodic grid functions $u$ and
$\rho^n$. -/
theorem not_exists_decoupled_rho_step_four
    {h τ : ℝ} (hh : 0 < h) (hτ : 0 < τ) :
    let u : ℤ → ℝ := fun i ↦ (2 * h / τ) * (if i % 2 = 0 then -1 else 1)
    let ρn : ℤ → ℝ := fun i ↦ if i % 4 = 1 ∨ i % 4 = 2 then 1 else -1
    (Function.Periodic u 4 ∧ Function.Periodic ρn 4) ∧
      ¬ ∃ ρ : ℤ → ℝ, Function.Periodic ρ 4 ∧
        ∀ i ∈ spatialIdx 4,
          (2 / τ) * (ρ i - ρn i) + centralFirstDiff h (fun j ↦ ρ j * u j) i = 0 := by
  intro u ρn
  have hu_per : Function.Periodic u 4 := fun i ↦ by
    dsimp only [u]
    have hm : (i + 4) % 2 = i % 2 := by omega
    rw [hm]
  have hρn_per : Function.Periodic ρn 4 := fun i ↦ by
    dsimp only [ρn]
    have hm : (i + 4) % 4 = i % 4 := by omega
    rw [hm]
  refine ⟨⟨hu_per, hρn_per⟩, ?_⟩
  rintro ⟨ρ, hρ_per, heq⟩
  have h1 := heq 1 (by rw [mem_spatialIdx]; omega)
  have h2 := heq 2 (by rw [mem_spatialIdx]; omega)
  have h3 := heq 3 (by rw [mem_spatialIdx]; omega)
  have h4 := heq 4 (by rw [mem_spatialIdx]; omega)
  have hp0 : ρ 0 = ρ 4 := (hρ_per 0).symm
  have hp5 : ρ 5 = ρ 1 := hρ_per 1
  rw [centralFirstDiff_def, smul_eq_mul] at h1 h2 h3 h4
  dsimp only [u, ρn] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  rw [hp0] at h1
  rw [hp5] at h4
  have e1 : 2 * (ρ 1 - 1) - ρ 2 + ρ 4 = 0 := by
    have := congrArg (τ * ·) h1; field_simp [hh.ne', hτ.ne'] at this; linarith
  have e2 : 2 * (ρ 2 - 1) + ρ 3 - ρ 1 = 0 := by
    have := congrArg (τ * ·) h2; field_simp [hh.ne', hτ.ne'] at this; linarith
  have e3 : 2 * (ρ 3 + 1) - ρ 4 + ρ 2 = 0 := by
    have := congrArg (τ * ·) h3; field_simp [hh.ne', hτ.ne'] at this; linarith
  have e4 : 2 * (ρ 4 + 1) + ρ 1 - ρ 3 = 0 := by
    have := congrArg (τ * ·) h4; field_simp [hh.ne', hτ.ne'] at this; linarith
  linarith

/-- Any fixed point $(u^{(l)}, \rho^{(l)})$ of the two-level linearized iteration step recovers a
solution step $(u^{n+1}, \rho^{n+1}) = (2 u^{(l)} - u^n, 2 \rho^{(l)} - \rho^n)$ of the coupled
nonlinear difference scheme. -/
theorem isDifferenceSchemeStep_of_iterFixedPoint
    {M : ℕ} {h τ κ σ μ Ω : ℝ} {u ρ : ℕ → ℤ → ℝ} {n : ℕ} {ul ρl : ℤ → ℝ}
    (hfix : IsLinearizedIterStep M h τ κ σ μ Ω (u n) (ρ n) ul ρl ul ρl)
    (hu1 : ∀ i : ℤ, u (n + 1) i = 2 * ul i - u n i)
    (hρ1 : ∀ i : ℤ, ρ (n + 1) i = 2 * ρl i - ρ n i) :
    IsDifferenceSchemeStep M h τ κ σ μ Ω u ρ n := by
  rw [isLinearizedIterStep_def] at hfix
  rw [isDifferenceSchemeStep_def]
  have havg_u : timeAvg u n = ul := funext fun j ↦ by
    rw [timeAvg_apply, hu1 j]; ring
  have havg_ρ : timeAvg ρ n = ρl := funext fun j ↦ by
    rw [timeAvg_apply, hρ1 j]; ring
  have hdiff_u : timeDiff τ u n = fun j ↦ (2 / τ) * (ul j - u n j) := funext fun j ↦ by
    rw [timeDiff_apply, hu1 j]; ring
  have hdiff_ρ : timeDiff τ ρ n = fun j ↦ (2 / τ) * (ρl j - ρ n j) := funext fun j ↦ by
    rw [timeDiff_apply, hρ1 j]; ring
  have hd2_u : ∀ i : ℤ, centralSecondDiff h (timeDiff τ u n) i =
      (2 / τ) * (centralSecondDiff h ul i - centralSecondDiff h (u n) i) := fun i ↦ by
    rw [hdiff_u, centralSecondDiff_def, centralSecondDiff_def, centralSecondDiff_def]
    simp only [smul_eq_mul]; ring
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [havg_u, havg_ρ, hd2_u i, hdiff_u]
    have h1 := hfix.1 i hi
    simp only [spatialMomOp_apply]
    linarith
  · rw [havg_u, havg_ρ, hdiff_ρ]
    exact hfix.2 i hi

end

end Papers.arxiv_2304_07563
