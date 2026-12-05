module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.LumerGiles
public import PaperLib.Analysis.NormedSpace.PowerConvexity
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Banach Space Preliminaries, Bregman Distance, and Minimum Norm Solutions

This module formalizes Sections 2 and 3.1 of Z. Kereta and B. Jin, *On the Convergence of
Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`):
- Set-valued duality maps, single-valued selections `dualitySelectionP` on arbitrary Banach spaces
  (`defn:duality_map`, `ass:space-basic`), and modulus of smoothness / reduced modulus
  `reducedModulusOfSmoothness` (`defn:smoothness_and_convexity`),
- Structural and Hölder-modulus properties of duality maps (`rem:dmap_properties`(i)–(iv)),
- Bregman distances `bregman p z w = B_p(z, w)` (`defn:Bregman_distance`), properties
  (`thm:bregman_properties`(i)–(vi)), and coercivity (`lem:bregman_bound_xk_bound`),
- Existence, uniqueness, range characterization, and uniqueness modulo `ker A` of the minimum norm
  solution `x†` (`defn:minimum_norm`, `lem:minnorm`).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_05197

section DualitySelectionsAndSmoothness

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Canonical single-valued selection `j_q^Y(w) ∈ J_q^Y(w)` of the `q`-duality mapping on an
arbitrary real normed space `Y` (`defn:duality_map`, `ass:space-basic`), defined via Giles's
canonical duality functional and coinciding with `NormedSpace.dualityMapP q w` when `Y` is
smooth. -/
noncomputable def dualitySelectionP (q : ℝ) (w : Y) : StrongDual ℝ Y :=
  ‖w‖ ^ (q - 2) • NormedSpace.gilesDualityFunctional ℝ Y w

/-- Definitional formula for `dualitySelectionP`. -/
theorem dualitySelectionP_def (q : ℝ) (w : Y) :
    dualitySelectionP q w = ‖w‖ ^ (q - 2) • NormedSpace.gilesDualityFunctional ℝ Y w :=
  rfl

/-- `dualitySelectionP q 0 = 0`. -/
@[simp]
theorem dualitySelectionP_zero (q : ℝ) : dualitySelectionP q (0 : Y) = 0 := by
  simp [dualitySelectionP_def]

/-- Every real normed space admits `dualitySelectionP q` as a valid single-valued selection of
`NormedSpace.dualitySetP q` (`defn:duality_map`). -/
theorem dualitySelectionP_mem_dualitySetP {q : ℝ} (hq : 1 < q) (w : Y) :
    dualitySelectionP q w ∈ NormedSpace.dualitySetP q w := by
  rw [NormedSpace.mem_dualitySetP_iff_of_one_lt hq, dualitySelectionP_def]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
  · have hw0 : w = 0 := norm_eq_zero.mp hw.symm
    subst hw0
    simp [Real.zero_rpow (by linarith : q ≠ 0), Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · refine ⟨?_, ?_⟩
    · simp only [smul_apply, smul_eq_mul,
        NormedSpace.gilesDualityFunctional_apply_self]
      calc
        ‖w‖ ^ (q - 2) * ‖w‖ ^ 2 = ‖w‖ ^ (q - 2) * ‖w‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = ‖w‖ ^ (q - 2 + 2) := (Real.rpow_add hw (q - 2) 2).symm
        _ = ‖w‖ ^ q := by ring_nf
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _),
        NormedSpace.norm_gilesDualityFunctional]
      calc
        ‖w‖ ^ (q - 2) * ‖w‖ = ‖w‖ ^ (q - 2) * ‖w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖w‖ ^ (q - 2 + 1) := (Real.rpow_add hw (q - 2) 1).symm
        _ = ‖w‖ ^ (q - 1) := by ring_nf

/-- On a smooth normed space `Y`, any selection `jY` of `NormedSpace.dualitySetP q` equals
`NormedSpace.dualityMapP q` (`defn:duality_map`, `rem:dmap_properties`(iii)). -/
theorem eq_dualityMapP_of_selection [NormedSpace.IsSmoothNorm Y] {q : ℝ} (hq : 1 < q)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w) :
    jY = NormedSpace.dualityMapP q :=
  funext fun w ↦ NormedSpace.eq_dualityMapP_of_mem_dualitySetP hq (hjY w)

/-- On a smooth normed space `Y`, `dualitySelectionP q` coincides with
`NormedSpace.dualityMapP q`. -/
theorem dualitySelectionP_eq_dualityMapP [NormedSpace.IsSmoothNorm Y] {q : ℝ} (hq : 1 < q)
    (w : Y) :
    dualitySelectionP q w = NormedSpace.dualityMapP q w :=
  congrFun (eq_dualityMapP_of_selection hq (dualitySelectionP_mem_dualitySetP hq)) w

/-- Non-emptiness, convexity, and weak*-closedness of `dualitySetP p x`
(`rem:dmap_properties`(i)). -/
theorem dualitySetP_nonempty_convex_weakStarClosed {p : ℝ} (hp : 1 < p) (w : Y) :
    (NormedSpace.dualitySetP p w).Nonempty ∧
    Convex ℝ (NormedSpace.dualitySetP p w) ∧
    IsClosed (StrongDual.toWeakDual '' NormedSpace.dualitySetP p w) :=
  ⟨NormedSpace.dualitySetP_nonempty hp w,
    NormedSpace.convex_dualitySetP hp w,
    NormedSpace.isClosed_toWeakDual_dualitySetP hp w⟩

/-- Duality between `p`-smoothness / `p`-convexity of `Y` and `p^*`-convexity / `p^*`-smoothness
of `StrongDual ℝ Y` (`rem:dmap_properties`(ii), `rem:Xp_Xstarpstar`). -/
theorem duality_smooth_convex_iff {p q : ℝ} (hpq : p.HolderConjugate q) :
    (NormedSpace.IsQSmooth Y p ↔ NormedSpace.IsPowerConvex (StrongDual ℝ Y) q) ∧
    (NormedSpace.IsPowerConvex Y p ↔ NormedSpace.IsQSmooth (StrongDual ℝ Y) q) :=
  ⟨NormedSpace.isQSmooth_iff_isPowerConvex_strongDual hpq.symm,
    NormedSpace.isPowerConvex_iff_isQSmooth_strongDual hpq⟩

/-- Continuity of the modulus of smoothness `ρ_Y : ℝ → ℝ` (`defn:smoothness_and_convexity`). -/
theorem continuous_modulusOfSmoothness (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (NormedSpace.modulusOfSmoothness E) := by
  have hlip : ∀ τ₁ τ₂ : ℝ,
      |NormedSpace.modulusOfSmoothness E τ₁ - NormedSpace.modulusOfSmoothness E τ₂| ≤
        |τ₁ - τ₂| := by
    have hdir : ∀ a b : ℝ,
        NormedSpace.modulusOfSmoothness E a ≤ NormedSpace.modulusOfSmoothness E b + |a - b| := by
      intro a b
      rw [NormedSpace.modulusOfSmoothness_le_iff]
      refine ⟨add_nonneg (NormedSpace.modulusOfSmoothness_nonneg E b) (abs_nonneg _),
        fun x y hx hy ↦ ?_⟩
      have hb := NormedSpace.le_modulusOfSmoothness E (τ := b) hx hy
      have h1 : ‖x + a • y‖ ≤ ‖x + b • y‖ + |a - b| := by
        have heq : x + a • y = (x + b • y) + (a - b) • y := by rw [sub_smul]; abel
        rw [heq]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      have h2 : ‖x - a • y‖ ≤ ‖x - b • y‖ + |a - b| := by
        have heq : x - a • y = (x - b • y) - (a - b) • y := by rw [sub_smul]; abel
        rw [heq]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      linarith
    intro τ₁ τ₂
    exact abs_sub_le_iff.mpr ⟨by linarith [hdir τ₁ τ₂],
      by rw [abs_sub_comm]; linarith [hdir τ₂ τ₁]⟩
  rw [Metric.continuous_iff]
  intro τ ε hε
  refine ⟨ε, hε, fun σ hσ ↦ ?_⟩
  rw [Real.dist_eq] at hσ ⊢
  exact (hlip σ τ).trans_lt hσ

/-- Reduced modulus of smoothness `ρ̄_E(τ) = ρ_E(τ) / τ` for `τ ≠ 0` and `0` at `τ = 0`
(`rem:dmap_properties`(iv)). -/
noncomputable def reducedModulusOfSmoothness (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (τ : ℝ) : ℝ :=
  if τ = 0 then 0 else NormedSpace.modulusOfSmoothness E τ / τ

/-- Definitional formula for `reducedModulusOfSmoothness`. -/
theorem reducedModulusOfSmoothness_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) :
    reducedModulusOfSmoothness E τ =
      if τ = 0 then 0 else NormedSpace.modulusOfSmoothness E τ / τ :=
  rfl

/-- `reducedModulusOfSmoothness E 0 = 0`. -/
@[simp]
theorem reducedModulusOfSmoothness_zero (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    reducedModulusOfSmoothness E 0 = 0 := by
  simp [reducedModulusOfSmoothness_def]

/-- Formula for `reducedModulusOfSmoothness E τ` when `τ ≠ 0`. -/
theorem reducedModulusOfSmoothness_of_ne_zero (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ} (hτ : τ ≠ 0) :
    reducedModulusOfSmoothness E τ = NormedSpace.modulusOfSmoothness E τ / τ := by
  simp [reducedModulusOfSmoothness_def, hτ]

/-- Non-negativity of `reducedModulusOfSmoothness E τ` for `0 ≤ τ`. -/
theorem reducedModulusOfSmoothness_nonneg (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ reducedModulusOfSmoothness E τ := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · rw [reducedModulusOfSmoothness_of_ne_zero E hpos.ne']
    exact div_nonneg (NormedSpace.modulusOfSmoothness_nonneg E τ) hpos.le

/-- Upper bound `reducedModulusOfSmoothness E τ ≤ 1` for `0 ≤ τ` (`rem:dmap_properties`(iv)). -/
theorem reducedModulusOfSmoothness_le_one (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    reducedModulusOfSmoothness E τ ≤ 1 := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · rw [reducedModulusOfSmoothness_of_ne_zero E hpos.ne', div_le_one hpos]
    simpa [abs_of_pos hpos] using NormedSpace.modulusOfSmoothness_le_abs E τ

/-- Monotonicity of `reducedModulusOfSmoothness E` on `[0, ∞)` (`defn:smoothness_and_convexity`). -/
theorem monotoneOn_reducedModulusOfSmoothness (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    MonotoneOn (reducedModulusOfSmoothness E) (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [reducedModulusOfSmoothness_zero]
    exact reducedModulusOfSmoothness_nonneg E hb
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    rw [reducedModulusOfSmoothness_of_ne_zero E ha_pos.ne',
      reducedModulusOfSmoothness_of_ne_zero E hb_pos.ne']
    exact NormedSpace.monotoneOn_modulusOfSmoothness_div E ha_pos hb_pos hab

/-- On a uniformly smooth space `E`, `lim_{τ → 0^+} reducedModulusOfSmoothness E τ = 0`
(`defn:smoothness_and_convexity`, `SGD.tex:629`). -/
theorem tendsto_reducedModulusOfSmoothness_zero (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E] :
    Tendsto (reducedModulusOfSmoothness E) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨τ₀, hτ₀, hbound⟩ := (NormedSpace.isUniformlySmooth_iff E).mp inferInstance (ε / 2)
    (half_pos hε)
  refine ⟨τ₀, hτ₀, fun τ hτ_pos hτ_dist ↦ ?_⟩
  have hτ_gt : 0 < τ := hτ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ_gt] at hτ_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (reducedModulusOfSmoothness_nonneg E hτ_gt.le),
    reducedModulusOfSmoothness_of_ne_zero E hτ_gt.ne']
  have hle : NormedSpace.modulusOfSmoothness E τ / τ ≤ ε / 2 :=
    (div_le_iff₀ hτ_gt).mpr (hbound τ hτ_gt hτ_dist)
  linarith

end DualitySelectionsAndSmoothness

section BregmanDistance

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X]

/-- The Bregman distance `B_p(z, w) = (1 / p^*) ‖z‖^p + (1 / p) ‖w‖^p - ⟪J_p^X(z), w⟫`
(`defn:Bregman_distance`), expressed via `NormedSpace.bregmanDist`. -/
noncomputable def bregman (p : ℝ) (z w : X) : ℝ :=
  NormedSpace.bregmanDist p w z

/-- Definitional equality linking `bregman` to `NormedSpace.bregmanDist`. -/
theorem bregman_eq_bregmanDist (p : ℝ) (z w : X) :
    bregman p z w = NormedSpace.bregmanDist p w z :=
  rfl

/-- Expanded formula for `bregman p z w` (`defn:Bregman_distance`). -/
theorem bregman_eq_add_sub {p : ℝ} (hp : 1 < p) (z w : X) :
    bregman p z w = (p - 1) / p * ‖z‖ ^ p + ‖w‖ ^ p / p - NormedSpace.dualityMapP p z w := by
  rw [bregman_eq_bregmanDist, NormedSpace.bregmanDist_eq_add_sub hp]
  ring

/-- Symmetry on the diagonal: `B_p(z, z) = 0`. -/
@[simp]
theorem bregman_self (p : ℝ) (z : X) : bregman p z z = 0 :=
  NormedSpace.bregmanDist_self p z

/-- Non-negativity of the Bregman distance (`thm:bregman_properties`(v)). -/
theorem bregman_nonneg {p : ℝ} (hp : 1 < p) (z w : X) : 0 ≤ bregman p z w :=
  NormedSpace.bregmanDist_nonneg hp w z

/-- Definiteness of the Bregman distance on strictly convex spaces (`thm:bregman_properties`(v)). -/
theorem bregman_eq_zero_iff [StrictConvexSpace ℝ X] {p : ℝ} (hp : 1 < p) {z w : X} :
    bregman p z w = 0 ↔ z = w := by
  rw [bregman_eq_bregmanDist, NormedSpace.bregmanDist_eq_zero_iff hp, eq_comm]

/-- Three-point identity for the Bregman distance (`thm:bregman_properties`(ii)). -/
theorem bregman_three_point (p : ℝ) (z v w : X) :
    bregman p z w =
      bregman p z v + bregman p v w +
        (NormedSpace.dualityMapP p v - NormedSpace.dualityMapP p z) (w - v) := by
  have h := NormedSpace.bregmanDist_three_point p w v z
  have hflip :
      (NormedSpace.dualityMapP p v - NormedSpace.dualityMapP p z) (v - w) =
        -((NormedSpace.dualityMapP p v - NormedSpace.dualityMapP p z) (w - v)) := by
    rw [← neg_sub w v, map_neg]
  simp only [bregman_eq_bregmanDist]
  linarith

/-- Dual representation of the Bregman distance (`thm:bregman_properties`(i)):
`B_{p^*}(J_p^X(w), J_p^X(z)) = B_p(z, w)`. -/
theorem bregman_strongDual [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] {p q : ℝ}
    (hpq : p.HolderConjugate q) (z w : X) :
    bregman q (NormedSpace.dualityMapP p w) (NormedSpace.dualityMapP p z) = bregman p z w := by
  rw [bregman_eq_bregmanDist, bregman_eq_bregmanDist]
  exact NormedSpace.bregmanDist_strongDual_dualityMapP hpq z w

/-- Lower bound on the Bregman distance in `p`-convex spaces (`thm:bregman_properties`(iii)). -/
theorem bregman_lower_bound {p C : ℝ} (hp : 1 < p) (hC : NormedSpace.IsPConvexWith X p C)
    (z w : X) :
    C / p * ‖w - z‖ ^ p ≤ bregman p z w :=
  hC.bregmanDist_ge hp w z

/-- Continuity of `w ↦ B_p(z, w)` in the second argument (`thm:bregman_properties`(vi)). -/
theorem continuous_bregman_right {p : ℝ} (hp : 1 < p) (z : X) :
    Continuous (fun w : X ↦ bregman p z w) :=
  NormedSpace.continuous_bregmanDist_left hp z

/-- Continuity of `z ↦ B_p(z, w)` in the first argument (`thm:bregman_properties`(vi)). -/
theorem continuous_bregman_left {p : ℝ} (hp : 1 < p) (w : X) :
    Continuous (fun z : X ↦ bregman p z w) :=
  NormedSpace.continuous_bregmanDist_right hp w

/-- Full `p`-convex Bregman package (`thm:bregman_properties`(iii), `rem:bregman_pconv`): if `X`
is a `p`-convex smooth Banach space of rank `≥ 2`, then `X` is reflexive, `2 ≤ p`, and there
exists `C_p > 0` such that `(C_p / p) ‖w - z‖^p ≤ B_p(z, w)`. -/
theorem bregman_properties_pConvex [CompleteSpace X] (hrank : 2 ≤ Module.rank ℝ X) {p : ℝ}
    (hX : NormedSpace.IsPowerConvex X p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
    2 ≤ p ∧
    ∃ C_p > 0, ∀ z w : X, C_p / p * ‖w - z‖ ^ p ≤ bregman p z w := by
  have hp2 : 2 ≤ p := hX.two_le_of_rank_ge_two hrank
  have hp1 : 1 < p := by linarith
  have hPConv : NormedSpace.IsPConvex X p := hX.isPConvex_of_two_le hp2
  have : UniformConvexSpace X := hPConv.uniformConvexSpace hp1
  obtain ⟨⟨C_p, hC_pos, hC⟩, _⟩ := hPConv.exists_dual_bregman_constants hp1
  exact ⟨TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace, hp2,
    ⟨C_p, hC_pos, fun z w ↦ bregman_lower_bound hp1 hC z w⟩⟩

omit [NormedSpace.IsSmoothNorm X] in
/-- Full `p^*`-smooth dual Bregman package (`thm:bregman_properties`(iv), `rem:bregman_psmooth`):
if `X^*` is a `q`-smooth dual Banach space of rank `≥ 2`, then `X^*` is reflexive, `q ≤ 2`, and
there exists `G_q > 0` such that `B_q(z^*, w^*) ≤ (G_q / q) ‖w^* - z^*‖^q`. -/
theorem bregman_properties_qSmooth_strongDual
    (hrank : 2 ≤ Module.rank ℝ (StrongDual ℝ X)) {q : ℝ}
    (hXStar : NormedSpace.IsQSmooth (StrongDual ℝ X) q) :
    let : NormedSpace.IsSmoothNorm (StrongDual ℝ X) := hXStar.isSmoothNorm
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) ∧
    q ≤ 2 ∧
    ∃ G_q > 0, ∀ zStar wStar : StrongDual ℝ X,
      bregman q zStar wStar ≤ G_q / q * ‖wStar - zStar‖ ^ q := by
  let : NormedSpace.IsSmoothNorm (StrongDual ℝ X) := hXStar.isSmoothNorm
  let : NormedSpace.IsUniformlySmooth (StrongDual ℝ X) := hXStar.isUniformlySmooth
  have hq1 : 1 < q := hXStar.one_lt
  have hq2 : q ≤ 2 := hXStar.le_two_of_rank_ge_two hrank
  obtain ⟨G_q, hG⟩ := hXStar.exists_isQSmoothBregmanWith hq1 hq2
  obtain ⟨hG_pos, hG_le⟩ := NormedSpace.isQSmoothBregmanWith_iff.mp hG
  exact ⟨NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth, hq2,
    ⟨G_q, hG_pos, fun zStar wStar ↦ hG_le wStar zStar⟩⟩

/-- **Coercivity of the Bregman distance** (`lem:bregman_bound_xk_bound`): if `B_p(z, w) ≤ C`,
then `‖z‖^p ≤ (2 p^*)^p max(‖w‖^p, C)`. -/
theorem bregman_coercivity {p : ℝ} (hp : 1 < p) {z w : X} {C : ℝ} (hC : bregman p z w ≤ C) :
    ‖z‖ ^ p ≤ (2 * (p / (p - 1))) ^ p * max (‖w‖ ^ p) C := by
  set q : ℝ := p / (p - 1)
  have hp1_pos : 0 < p - 1 := by linarith
  have hq_gt_one : 1 < q := (one_lt_div hp1_pos).mpr (by linarith)
  have hq_pos : 0 < q := by linarith
  have hq_inv : (p - 1) / p = q⁻¹ := by simp [q, inv_div]
  have hexp : bregman p z w = ‖z‖ ^ p / q + ‖w‖ ^ p / p - NormedSpace.dualityMapP p z w := by
    rw [bregman_eq_add_sub hp, hq_inv, div_eq_inv_mul, div_eq_inv_mul (‖z‖ ^ p) q]
  have hw_nonneg : 0 ≤ ‖w‖ ^ p / p := by positivity
  have hcs : NormedSpace.dualityMapP p z w ≤ ‖z‖ ^ (p - 1) * ‖w‖ :=
    NormedSpace.dualityMapP_apply_le hp z w
  have hz_bound : ‖z‖ ^ p / q ≤ C + ‖z‖ ^ (p - 1) * ‖w‖ := by linarith
  have h2q_ge_one : (1 : ℝ) ≤ 2 * q := by linarith
  have h2q_le_pow : 2 * q ≤ (2 * q) ^ p :=
    Real.self_le_rpow_of_one_le h2q_ge_one hp.le
  rcases le_or_gt ‖z‖ (2 * q * ‖w‖) with hsmall | hlarge
  · have hpow := Real.rpow_le_rpow (norm_nonneg z) hsmall (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (by positivity) (norm_nonneg w)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · have hw_lt : ‖w‖ < ‖z‖ / (2 * q) := (lt_div_iff₀' (by positivity)).mpr hlarge
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlarge
    have hprod : ‖z‖ ^ (p - 1) * ‖w‖ ≤ ‖z‖ ^ p / (2 * q) := by
      have h1 := mul_le_mul_of_nonneg_left hw_lt.le (Real.rpow_nonneg hz_pos.le (p - 1))
      have hpow_eq : ‖z‖ ^ (p - 1) * (‖z‖ / (2 * q)) = ‖z‖ ^ p / (2 * q) := by
        rw [mul_div_assoc', ← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
      exact h1.trans_eq hpow_eq
    have hhalf_eq : ‖z‖ ^ p / (2 * q) = ‖z‖ ^ p / q - ‖z‖ ^ p / (2 * q) := by
      rw [div_eq_mul_inv (‖z‖ ^ p) q, div_eq_mul_inv (‖z‖ ^ p) (2 * q), mul_inv]
      ring
    have hhalf : ‖z‖ ^ p / (2 * q) ≤ C := by
      rw [hhalf_eq]
      linarith
    have hC_nonneg : 0 ≤ C := (bregman_nonneg hp z w).trans hC
    have hzp_le : ‖z‖ ^ p ≤ (2 * q) * C :=
      (div_le_iff₀ (by positivity)).mp hhalf |>.trans_eq (mul_comm C (2 * q))
    have hpowC : (2 * q) * C ≤ (2 * q) ^ p * C :=
      mul_le_mul_of_nonneg_right h2q_le_pow hC_nonneg
    exact hzp_le.trans (hpowC.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

end BregmanDistance

section DualityInverseAndContinuity

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

private def pullbackDual {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (f : StrongDual ℝ E) : StrongDual ℝ F where
  toLinearMap := (f : E →ₗ[ℝ] ℝ).comp e.symm.toLinearEquiv.toLinearMap
  cont := f.continuous.comp e.symm.continuous

private lemma pullbackDual_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (f : StrongDual ℝ E) :
    ‖pullbackDual e f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun y ↦ ?_
    exact (f.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx := (pullbackDual e f).le_opNorm (e x)
    have harg : pullbackDual e f (e x) = f x := by
      change f (e.symm (e x)) = f x
      rw [e.symm_apply_apply]
    simpa only [harg, e.norm_map] using hx

private lemma isSmoothNorm_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) [NormedSpace.IsSmoothNorm E] : NormedSpace.IsSmoothNorm F := by
  rw [NormedSpace.isSmoothNorm_iff_existsUnique_unit_dual]
  intro y hy
  have hx : e.symm y ≠ 0 := fun h ↦ hy (by simpa using congrArg e h)
  obtain ⟨f, ⟨hf_norm, hf_eval⟩, hf_uniq⟩ :=
    NormedSpace.isSmoothNorm_iff_existsUnique_unit_dual.mp ‹_› (e.symm y) hx
  refine ⟨pullbackDual e f, ⟨(pullbackDual_norm e f).trans hf_norm, ?_⟩,
    fun g ⟨hg_norm, hg_eval⟩ ↦ ?_⟩
  · change f (e.symm y) = ‖y‖
    rw [hf_eval, e.symm.norm_map]
  · have hfg : pullbackDual e.symm g = f := by
      refine hf_uniq _ ⟨(pullbackDual_norm e.symm g).trans hg_norm, ?_⟩
      change g (e (e.symm y)) = ‖e.symm y‖
      rw [e.apply_symm_apply, hg_eval, e.symm.norm_map]
    ext z
    have hz := congrArg (fun φ : StrongDual ℝ E ↦ φ (e.symm z)) hfg
    simpa [pullbackDual] using hz

private lemma dualityMapP_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace.IsSmoothNorm F]
    (e : E ≃ₗᵢ[ℝ] F) {p : ℝ} (hp : 1 < p) (x : E) :
    pullbackDual e (NormedSpace.dualityMapP p x) = NormedSpace.dualityMapP p (e x) := by
  apply NormedSpace.eq_dualityMapP_of_mem_dualitySetP hp
  rw [NormedSpace.mem_dualitySetP_iff_of_one_lt hp]
  refine ⟨?_, ?_⟩
  · change NormedSpace.dualityMapP p x (e.symm (e x)) = ‖e x‖ ^ p
    rw [e.symm_apply_apply, e.norm_map]
    exact NormedSpace.dualityMapP_apply_self hp x
  · rw [pullbackDual_norm e, e.norm_map]
    exact NormedSpace.norm_dualityMapP hp x

/-- Canonical linear isometric isomorphism `X ≃ₗᵢ[ℝ] X^{**}` for a uniformly convex Banach space
`X` (Milman–Pettis reflexivity). -/
noncomputable def bidualEquiv [CompleteSpace X] [UniformConvexSpace X] :
    X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Inverse duality map `(J_p^X)^{-1} = J_{p^*}^{X^*} : X^* → X` (`rem:dmap_properties`(iii)). -/
noncomputable def dualInvMap [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] (p : ℝ) (xStar : StrongDual ℝ X) : X :=
  (bidualEquiv X).symm (NormedSpace.dualityMapP (Real.conjExponent p) xStar)

variable {X}

/-- Left inverse identity `(J_p^X)^{-1}(J_p^X(x)) = x` (`rem:dmap_properties`(iii)). -/
theorem dualInvMap_dualityMapP [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    {p : ℝ} (hp : 1 < p) (x : X) :
    dualInvMap X p (NormedSpace.dualityMapP p x) = x := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  dsimp only [dualInvMap]
  rw [NormedSpace.dualityMapP_strongDual_dualityMapP hpq x]
  exact (bidualEquiv X).symm_apply_apply x

/-- Right inverse identity `J_p^X((J_p^X)^{-1}(x^*)) = x^*` (`rem:dmap_properties`(iii)). -/
theorem dualityMapP_dualInvMap [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    {p : ℝ} (hp : 1 < p) (xStar : StrongDual ℝ X) :
    NormedSpace.dualityMapP p (dualInvMap X p xStar) = xStar := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  have hqp : (Real.conjExponent p).HolderConjugate p := hpq.symm
  have : NormedSpace.IsSmoothNorm (StrongDual ℝ (StrongDual ℝ X)) :=
    isSmoothNorm_of_linearIsometryEquiv (bidualEquiv X)
  set y : X := dualInvMap X p xStar
  have hy : bidualEquiv X y = NormedSpace.dualityMapP (Real.conjExponent p) xStar :=
    (bidualEquiv X).apply_symm_apply (NormedSpace.dualityMapP (Real.conjExponent p) xStar)
  have hcomp :
      pullbackDual (bidualEquiv X) (NormedSpace.dualityMapP p y) =
        NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X) xStar := by
    rw [dualityMapP_linearIsometryEquiv (bidualEquiv X) hp y, hy]
    exact NormedSpace.dualityMapP_strongDual_dualityMapP hqp xStar
  ext z
  have hz := congrArg
    (fun Φ : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X)) ↦ Φ (bidualEquiv X z)) hcomp
  change NormedSpace.dualityMapP p y ((bidualEquiv X).symm (bidualEquiv X z)) =
    (bidualEquiv X z) xStar at hz
  rw [(bidualEquiv X).symm_apply_apply z] at hz
  exact hz

/-- Norm of the inverse duality map `‖(J_p^X)^{-1}(x^*)‖ = ‖x^*‖^{p^* - 1}`. -/
theorem norm_dualInvMap [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] {p : ℝ} (hp : 1 < p) (xStar : StrongDual ℝ X) :
    ‖dualInvMap X p xStar‖ = ‖xStar‖ ^ (Real.conjExponent p - 1) := by
  have hq : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  dsimp only [dualInvMap]
  rw [(bidualEquiv X).symm.norm_map, NormedSpace.norm_dualityMapP hq xStar]

/-- Norm-to-norm continuity of `J_p^X` when `X` is uniformly smooth
(`thm:bregman_properties`(vi)). -/
theorem continuous_dualityMapP [NormedSpace.IsUniformlySmooth X] {p : ℝ} (hp : 1 < p) :
    Continuous (NormedSpace.dualityMapP (E := X) p) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((NormedSpace.uniformContinuousOn_dualityMapP (E := X) hp
    (Metric.isBounded_closedBall (x := x) (r := 1))).continuousOn).continuousAt
      (Metric.closedBall_mem_nhds x zero_lt_one)

/-- Weak*-to-norm closedness of norm-closed subspaces of `X^*` under `J_p^X` for reflexive
smooth spaces (`thm:as_lin_convergence`): if `u n → x` strongly in `X` and `J_p^X(u n) ∈ S` for
every `n`, where `S` is a closed submodule of `X^*`, then `J_p^X(x) ∈ S`. -/
theorem dualityMapP_mem_closure_of_tendsto [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm X] {p : ℝ} (hp : 1 < p)
    (S : Submodule ℝ (StrongDual ℝ X)) {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x))
    (huS : ∀ n, NormedSpace.dualityMapP p (u n) ∈ S.topologicalClosure) :
    NormedSpace.dualityMapP p x ∈ S.topologicalClosure := by
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro Φ hΦ
  obtain ⟨z, rfl⟩ := (bidualEquiv X).surjective Φ
  have heval_zero : ∀ n, NormedSpace.dualityMapP p (u n) z = 0 := fun n ↦
    (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero S _).mp (huS n)
      (NormedSpace.inclusionInDoubleDual ℝ X z) hΦ
  have hlim : Tendsto (fun n ↦ NormedSpace.dualityMapP p (u n) z) atTop
      (𝓝 (NormedSpace.dualityMapP p x z)) :=
    (NormedSpace.continuous_dualityMapP_eval hp z).tendsto x |>.comp hu
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
    (heval_zero n).symm))

/-- Invertibility of `J_p^X` with inverse `(J_p^X)^{-1} = J_{p^*}^{X^*}` when `X` is smooth and
convex of power type (`rem:dmap_properties`(iii), `property:dual_inverse`). -/
theorem bijective_dualityMapP_of_isPowerConvex [CompleteSpace X] [NormedSpace.IsSmoothNorm X]
    {r p : ℝ} (hp : 1 < p) (hX : NormedSpace.IsPowerConvex X r) :
    let : UniformConvexSpace X := hX.uniformConvexSpace
    let : NormedSpace.IsSmoothNorm (StrongDual ℝ X) :=
      (NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace).mp inferInstance
    Function.Bijective (NormedSpace.dualityMapP (E := X) p) ∧
    (∀ x : X, dualInvMap X p (NormedSpace.dualityMapP p x) = x) ∧
    (∀ xStar : StrongDual ℝ X, NormedSpace.dualityMapP p (dualInvMap X p xStar) = xStar) := by
  let : UniformConvexSpace X := hX.uniformConvexSpace
  let : NormedSpace.IsSmoothNorm (StrongDual ℝ X) :=
    (NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace).mp inferInstance
  exact ⟨⟨fun x y hxy ↦ by
      rw [← dualInvMap_dualityMapP hp x, ← dualInvMap_dualityMapP hp y, hxy],
    fun xStar ↦ ⟨dualInvMap X p xStar, dualityMapP_dualInvMap hp xStar⟩⟩,
    dualInvMap_dualityMapP hp, dualityMapP_dualInvMap hp⟩

private lemma norm_dualityMap_sub_le_four_mul_reduced [Nontrivial X] [NormedSpace.IsSmoothNorm X]
    {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv1 : ‖u - v‖ ≤ 1) :
    ‖NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v‖ ≤
      4 * reducedModulusOfSmoothness X ‖u - v‖ := by
  rcases eq_or_ne u v with rfl | huv_ne
  · simp
  · set d : ℝ := ‖u - v‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne)
    set f : StrongDual ℝ X := NormedSpace.dualityMap ℝ u
    set g : StrongDual ℝ X := NormedSpace.dualityMap ℝ v
    have hf_norm : ‖f‖ = 1 := by simp [f, hu]
    have hg_norm : ‖g‖ = 1 := by simp [g, hv]
    have hf_u : f u = 1 := by simp [f, hu]
    have hg_v : g v = 1 := by simp [g, hv]
    set ε : ℝ := ‖f - g‖
    have hε_nn : 0 ≤ ε := norm_nonneg _
    have hε2 : ε ≤ 2 := (norm_sub_le f g).trans (by linarith)
    have hsum_ge1 : 1 ≤ ‖u + v‖ := by
      have h1 : ‖(2 : ℝ) • u‖ - ‖u - v‖ ≤ ‖(2 : ℝ) • u - (u - v)‖ :=
        norm_sub_norm_le ((2 : ℝ) • u) (u - v)
      have heq : (2 : ℝ) • u - (u - v) = u + v := by module
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one] at h1
      linarith
    have hsum_pos : 0 < ‖u + v‖ := by linarith
    have hsum_le2 : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
    set w₀ : X := ‖u + v‖⁻¹ • (u + v)
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum_pos.le),
        inv_mul_cancel₀ hsum_pos.ne']
    have hpair_id : (f + g) (u + v) = 4 - (f - g) (u - v) := by
      simp only [add_apply, sub_apply, map_add, map_sub, hf_u, hg_v]
      ring
    have hdiff_le : (f - g) (u - v) ≤ ε * d :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (f - g).le_opNorm (u - v))
    have hfg_w₀ : 2 - ε * d / 2 ≤ (f + g) w₀ := by
      have hnum_nn : 0 ≤ 4 - ε * d := by nlinarith
      have hval : (f + g) w₀ = (f + g) (u + v) / ‖u + v‖ := by
        dsimp only [w₀]
        rw [map_smul, smul_eq_mul, inv_mul_eq_div]
      rw [hval, hpair_id]
      have h1 : (4 - ε * d) / 2 ≤ (4 - ε * d) / ‖u + v‖ :=
        div_le_div_of_nonneg_left hnum_nn hsum_pos hsum_le2
      have h2 : 2 - ε * d / 2 ≤ (4 - ε * d) / 2 := by linarith
      have h3 : (4 - ε * d) / ‖u + v‖ ≤ (4 - (f - g) (u - v)) / ‖u + v‖ :=
        div_le_div_of_nonneg_right (by linarith) hsum_pos.le
      exact h2.trans (h1.trans h3)
    have hfg_norm : 2 - ε * d / 2 ≤ ‖f + g‖ := by
      have hop := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (f + g).le_opNorm w₀)
      rw [hw₀_norm, mul_one] at hop
      exact hfg_w₀.trans hop
    have hmod_le : TauCeti.modulusOfConvexity (StrongDual ℝ X) ε ≤ ε * d / 4 := by
      have h1 := TauCeti.modulusOfConvexity_le (E := StrongDual ℝ X) hf_norm.le hg_norm.le
        (le_rfl : ε ≤ ‖f - g‖)
      linarith
    have hsup_ge : d * ε / 2 - TauCeti.modulusOfConvexity (StrongDual ℝ X) ε ≤
        NormedSpace.modulusOfSmoothness X d := by
      rw [NormedSpace.modulusOfSmoothness_eq_sSup_strongDual (𝕜 := ℝ) hd_pos.le]
      refine le_csSup ⟨d, ?_⟩ ⟨ε, ⟨hε_nn, hε2⟩, rfl⟩
      rintro _ ⟨η, ⟨_, hη2⟩, rfl⟩
      have hnn := TauCeti.modulusOfConvexity_nonneg (E := StrongDual ℝ X) η
      nlinarith
    rw [reducedModulusOfSmoothness_of_ne_zero X hd_pos.ne']
    have hdiv : ε ≤ 4 * (NormedSpace.modulusOfSmoothness X d / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      linarith
    exact hdiv

private lemma modulusOfSmoothness_mul_le_tent [Nontrivial X] (m : ℕ) {h : ℝ} (hh : 0 < h)
    (hmh : (m : ℝ) * h ≤ 3 / 4) :
    NormedSpace.modulusOfSmoothness X ((m : ℝ) * h) ≤
      7 / 4 * (m : ℝ) ^ 2 * NormedSpace.modulusOfSmoothness X (4 * h) := by
  set ρ : ℝ := NormedSpace.modulusOfSmoothness X (4 * h)
  have hρ_nn : 0 ≤ ρ := NormedSpace.modulusOfSmoothness_nonneg X (4 * h)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [NormedSpace.modulusOfSmoothness_eq_sSup_sphere]
    have hu_ex : ∃ u₀ : X, ‖u₀‖ = 1 := by
      obtain ⟨z, hz⟩ := exists_ne (0 : X)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      exact ⟨‖z‖⁻¹ • z, by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']⟩
    obtain ⟨u₀, hu₀⟩ := hu_ex
    refine csSup_le ⟨(‖u₀ + ((m : ℝ) * h) • u₀‖ + ‖u₀ - ((m : ℝ) * h) • u₀‖) / 2 - 1,
      u₀, u₀, hu₀, hu₀, rfl⟩ ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    let φ : ℝ → ℝ := fun t ↦ ‖x + t • y‖
    have hsec : ∀ t : ℝ, |t| ≤ 3 / 4 → φ (t + h) + φ (t - h) - 2 * φ t ≤ 7 / 2 * ρ := by
      intro t ht
      have hφ_ge : 1 / 4 ≤ φ t := by
        have htri := norm_sub_norm_le x (-(t • y))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, hx, hy, mul_one] at htri
        dsimp only [φ]; linarith
      have hφ_pos : 0 < φ t := by linarith
      have hφ_le : φ t ≤ 7 / 4 := by
        have htri := norm_add_le x (t • y)
        rw [norm_smul, Real.norm_eq_abs, hx, hy, mul_one] at htri
        dsimp only [φ]; linarith
      set z : X := (φ t)⁻¹ • (x + t • y)
      set τ : ℝ := h / φ t
      have hz_norm : ‖z‖ ≤ 1 := by
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le), inv_mul_cancel₀ hφ_pos.ne']
      have hτ_le : τ ≤ 4 * h := by
        dsimp only [τ]
        rw [div_le_iff₀ hφ_pos]
        nlinarith
      have hpm : ∀ σ : ℝ, φ t * ‖z + (σ / φ t) • y‖ = φ (t + σ) := fun σ ↦ by
        have heq : φ t • (z + (σ / φ t) • y) = x + (t + σ) • y := by
          dsimp only [z]
          rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hφ_pos.ne', one_smul,
            mul_comm (φ t), div_mul_cancel₀ σ hφ_pos.ne', add_assoc, ← add_smul]
        dsimp only [φ]; rw [← heq, norm_smul, Real.norm_of_nonneg hφ_pos.le]
      have hadd := hpm h
      have hsub : φ t * ‖z - τ • y‖ = φ (t - h) := by
        have hneg := hpm (-h)
        have hsmul_neg : (-h / φ t) • y = -(τ • y) := by dsimp only [τ]; rw [neg_div, neg_smul]
        rwa [hsmul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hneg
      have hmod_τ : NormedSpace.modulusOfSmoothness X τ ≤ ρ :=
        NormedSpace.monotoneOn_modulusOfSmoothness X (Set.mem_Ici.mpr (div_pos hh hφ_pos).le)
          (Set.mem_Ici.mpr (by positivity)) hτ_le
      have hbase := (NormedSpace.le_modulusOfSmoothness X (τ := τ) hz_norm hy.le).trans hmod_τ
      have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2 * φ t)
      have hlhs : 2 * φ t * ((‖z + τ • y‖ + ‖z - τ • y‖) / 2 - 1) =
          φ (t + h) + φ (t - h) - 2 * φ t := by linarith
      have hrhs : 2 * φ t * ρ ≤ 7 / 2 * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ_nn
      linarith
    let S : ℕ → ℝ := fun k ↦ φ ((k : ℝ) * h) + φ (-((k : ℝ) * h)) - 2
    have hS0 : S 0 = 0 := by simp [S, φ, hx]; norm_num
    have hS1 : S 1 ≤ 7 / 2 * ρ := by
      have h0 := hsec 0 (by norm_num)
      have hφ0 : φ 0 = 1 := by simp [φ, hx]
      dsimp only [S]
      simp only [Nat.cast_one, one_mul, zero_add, zero_sub, hφ0] at h0 ⊢
      linarith
    have hind : ∀ n : ℕ, n ≤ m →
        (1 ≤ n → S n - S (n - 1) ≤ (7 * ((n - 1 : ℕ) : ℝ) + 7 / 2) * ρ) ∧
        S n ≤ 7 / 2 * (n : ℝ) ^ 2 * ρ := by
      intro n hn
      induction n with
      | zero =>
        refine ⟨fun h1 ↦ absurd h1 (by omega), ?_⟩
        simp [hS0]
      | succ k ih =>
        obtain ⟨ih_diff, ih_sum⟩ := ih (Nat.le_of_succ_le hn)
        cases k with
        | zero =>
          refine ⟨fun _ ↦ ?_, ?_⟩
          · simp only [Nat.reduceSub, Nat.cast_zero, mul_zero, zero_add, hS0, sub_zero]
            exact hS1
          · simpa using hS1
        | succ j =>
          have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
          have hdiff_prev := ih_diff hj1
          have hkt : |((j + 1 : ℕ) : ℝ) * h| ≤ 3 / 4 := by
            rw [abs_of_pos (by positivity)]
            have hle_m : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le hn
            exact (mul_le_mul_of_nonneg_right hle_m hh.le).trans hmh
          have hp := hsec (((j + 1 : ℕ) : ℝ) * h) hkt
          have hm_neg := hsec (-(((j + 1 : ℕ) : ℝ) * h)) (by rwa [abs_neg])
          have hsec_S : S (j + 2) - 2 * S (j + 1) + S j ≤ 7 * ρ := by
            dsimp only [S]
            have h1 : (((j + 2 : ℕ) : ℝ) * h) = ((j + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
            have h2 : ((j : ℝ) * h) = ((j + 1 : ℕ) : ℝ) * h - h := by push_cast; ring
            have h3 : -(((j + 1 : ℕ) : ℝ) * h + h) = -(((j + 1 : ℕ) : ℝ) * h) - h := by ring
            have h4 : -(((j + 1 : ℕ) : ℝ) * h - h) = -(((j + 1 : ℕ) : ℝ) * h) + h := by ring
            rw [h1, h2, h3, h4]
            linarith
          have hnew_diff : S (j + 2) - S (j + 1) ≤ (7 * ((j + 1 : ℕ) : ℝ) + 7 / 2) * ρ := by
            simp only [Nat.add_sub_cancel] at hdiff_prev
            have hcast : (7 * ((j + 1 : ℕ) : ℝ) + 7 / 2) * ρ =
                (7 * (j : ℝ) + 7 / 2) * ρ + 7 * ρ := by push_cast; ring
            linarith
          refine ⟨fun _ ↦ by simpa only [Nat.add_sub_cancel] using hnew_diff, ?_⟩
          have hsq : 7 / 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * ρ + (7 * ((j + 1 : ℕ) : ℝ) + 7 / 2) * ρ =
              7 / 2 * ((j + 1 + 1 : ℕ) : ℝ) ^ 2 * ρ := by
            push_cast; ring
          linarith
    have hSm := (hind m le_rfl).2
    have hrew : φ (-((m : ℝ) * h)) = ‖x - ((m : ℝ) * h) • y‖ := by
      dsimp only [φ]
      rw [neg_smul, ← sub_eq_add_neg]
    dsimp only [S] at hSm
    rw [hrew] at hSm
    dsimp only [φ] at hSm
    linarith

private lemma modulusOfSmoothness_quarter_pos (hrank : 2 ≤ Module.rank ℝ X) :
    0 < NormedSpace.modulusOfSmoothness X (1 / 4) := by
  by_contra hle
  push Not at hle
  have hqs : NormedSpace.IsQSmoothWith X 3 64 := by
    rw [NormedSpace.isQSmoothWith_iff]
    refine ⟨by norm_num, by norm_num, fun τ hτ ↦ ?_⟩
    rcases le_or_gt τ (1 / 4) with hsmall | hlarge
    · have hmono := NormedSpace.monotoneOn_modulusOfSmoothness X (Set.mem_Ici.mpr hτ.le)
        (Set.mem_Ici.mpr (by norm_num)) hsmall
      exact (hmono.trans hle).trans (by positivity)
    · have h1 : NormedSpace.modulusOfSmoothness X τ ≤ τ := by
        simpa [abs_of_pos hτ] using NormedSpace.modulusOfSmoothness_le_abs X τ
      have h2 : τ ≤ 64 * τ ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        nlinarith [sq_nonneg (4 * τ - 1)]
      exact h1.trans h2
  have h3le2 := hqs.le_two_of_rank_ge_two hrank
  norm_num at h3le2

/-- **Quantitative modulus-of-smoothness continuity of `J_p^X` (`rem:dmap_properties`(iv))**:
for a smooth Banach space `X` of rank `≥ 2` and `2 ≤ p` with conjugate exponent `p^*`, there
exists `C > 0` such that for all `x, y ∈ X`,
`‖J_p^X(x) - J_p^X(y)‖^{p^*} ≤ C max(1, max ‖x‖ ‖y‖)^p ρ̄_X(‖x - y‖)^{p^*}`. -/
theorem norm_dualityMapP_sub_rpow_le_reducedModulusOfSmoothness
    [NormedSpace.IsSmoothNorm X] (hrank : 2 ≤ Module.rank ℝ X) {p : ℝ} (hp2 : 2 ≤ p) :
    ∃ C > 0, ∀ x y : X,
      ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ ^ Real.conjExponent p ≤
        C * max 1 (max ‖x‖ ‖y‖) ^ p *
          reducedModulusOfSmoothness X ‖x - y‖ ^ Real.conjExponent p := by
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q : ℝ := Real.conjExponent p
  have hq_pos : 0 < q := hpq.symm.pos
  have hnontriv : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hr0 : Module.rank ℝ X = 0 := rank_subsingleton' ℝ X
    rw [hr0] at hrank
    norm_num at hrank
  set c₀ : ℝ := NormedSpace.modulusOfSmoothness X (1 / 4)
  have hc₀_pos : 0 < c₀ := modulusOfSmoothness_quarter_pos hrank
  set C_lin : ℝ := 7 / c₀
  have hC_lin_pos : 0 < C_lin := div_pos (by norm_num) hc₀_pos
  have hd_le_lin : ∀ d : ℝ, 0 ≤ d → d ≤ 2 →
      d ≤ C_lin * reducedModulusOfSmoothness X d := by
    intro d hd0 hd2
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · simp
    · rcases lt_or_ge d (1 / 4) with hd_lt | hd_ge
      · set k : ℕ := Nat.ceil (1 / (4 * d))
        have hk_ge : 1 / (4 * d) ≤ (k : ℝ) := Nat.le_ceil _
        have hk_lt : (k : ℝ) < 1 / (4 * d) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1_lt : 1 < 1 / (4 * d) := (one_lt_div (by positivity)).mpr (by linarith)
        have hk_le_two : (k : ℝ) ≤ 2 / (4 * d) := by
          have hrew2 : 2 / (4 * d) = 1 / (4 * d) + 1 / (4 * d) := by ring
          linarith
        set h : ℝ := d / 4
        have hh_pos : 0 < h := by positivity
        have hmh : ((4 * k : ℕ) : ℝ) * h ≤ 3 / 4 := by
          push_cast
          have h1 : 4 * (k : ℝ) * (d / 4) = (k : ℝ) * d := by ring
          rw [h1]
          have h2 : (k : ℝ) * d ≤ (2 / (4 * d)) * d :=
            mul_le_mul_of_nonneg_right hk_le_two hd_pos.le
          have h3 : (2 / (4 * d)) * d = 1 / 2 := by field_simp [hd_pos.ne']; norm_num
          linarith
        have htent := modulusOfSmoothness_mul_le_tent (X := X) (4 * k) hh_pos hmh
        have h4h : 4 * h = d := by dsimp only [h]; ring
        rw [h4h] at htent
        have hquarter_le : (1 / 4 : ℝ) ≤ ((4 * k : ℕ) : ℝ) * h := by
          push_cast
          have h1 : 4 * (k : ℝ) * (d / 4) = (k : ℝ) * d := by ring
          rw [h1]
          have h2 := mul_le_mul_of_nonneg_right hk_ge hd_pos.le
          have h3 : 1 / (4 * d) * d = 1 / 4 := by field_simp [hd_pos.ne']
          linarith
        have hc₀_le : c₀ ≤ NormedSpace.modulusOfSmoothness X (((4 * k : ℕ) : ℝ) * h) :=
          NormedSpace.monotoneOn_modulusOfSmoothness X (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by positivity)) hquarter_le
        have hsq_le : ((4 * k : ℕ) : ℝ) ^ 2 ≤ (2 / d) ^ 2 := by
          push_cast
          have h4k : 4 * (k : ℝ) ≤ 2 / d := by
            have h1 := mul_le_mul_of_nonneg_left hk_le_two (by norm_num : (0 : ℝ) ≤ 4)
            have h2 : 4 * (2 / (4 * d)) = 2 / d := by field_simp [hd_pos.ne']
            linarith
          exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 / d by positivity]) h4k
        have hc₀_bound : c₀ ≤ 7 / 4 * (2 / d) ^ 2 * NormedSpace.modulusOfSmoothness X d := by
          refine hc₀_le.trans (htent.trans ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
            (NormedSpace.modulusOfSmoothness_nonneg X d)
        rw [reducedModulusOfSmoothness_of_ne_zero X hd_pos.ne']
        dsimp only [C_lin]
        have hrew : 7 / 4 * (2 / d) ^ 2 * NormedSpace.modulusOfSmoothness X d =
            7 * (NormedSpace.modulusOfSmoothness X d / d) / d := by
          field_simp [hd_pos.ne']; ring
        rw [hrew, le_div_iff₀ hd_pos] at hc₀_bound
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
        linarith
      · have hrho_ge : c₀ ≤ NormedSpace.modulusOfSmoothness X d :=
          NormedSpace.monotoneOn_modulusOfSmoothness X (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr hd_pos.le) hd_ge
        rw [reducedModulusOfSmoothness_of_ne_zero X hd_pos.ne']
        dsimp only [C_lin]
        have hdiv : c₀ / d ≤ NormedSpace.modulusOfSmoothness X d / d :=
          div_le_div_of_nonneg_right hrho_ge hd_pos.le
        have hmul : 7 / c₀ * (c₀ / d) ≤ 7 / c₀ * (NormedSpace.modulusOfSmoothness X d / d) :=
          mul_le_mul_of_nonneg_left hdiv hC_lin_pos.le
        have hcancel : 7 / c₀ * (c₀ / d) = 7 / d := by field_simp [hc₀_pos.ne', hd_pos.ne']
        rw [hcancel] at hmul
        have hd_le7 : d ≤ 7 / d := (le_div_iff₀ hd_pos).mpr (by nlinarith)
        exact hd_le7.trans hmul
  set C₁ : ℝ := (p - 1 + 16) * C_lin + 672
  have hC₁_pos : 0 < C₁ := by positivity
  have hunit_ball : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ ≤
        C₁ * reducedModulusOfSmoothness X ‖x - y‖ := by
    intro x y hx1 hy1
    set r : ℝ := max ‖x‖ ‖y‖
    set d : ℝ := ‖x - y‖
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
    have hr1 : r ≤ 1 := max_le hx1 hy1
    have hd_nn : 0 ≤ d := norm_nonneg _
    have hd2 : d ≤ 2 := (norm_sub_le x y).trans (by linarith)
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      rw [hxy, ← hd0]; simp
    · rcases le_or_gt (r / 8) d with hlarge | hsmall
      · have hr_le8d : r ≤ 8 * d := by linarith
        have hr_pow_le : r ^ (p - 1) ≤ r := by
          rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
          · rw [← hr0, Real.zero_rpow (by linarith)]
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 (by linarith : (1 : ℝ) ≤ p - 1)
        have htri : ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ ≤ 2 * r := by
          refine (norm_sub_le _ _).trans ?_
          rw [NormedSpace.norm_dualityMapP hp1, NormedSpace.norm_dualityMapP hp1]
          have hxp : ‖x‖ ^ (p - 1) ≤ r ^ (p - 1) :=
            Real.rpow_le_rpow (norm_nonneg x) (le_max_left _ _) (by linarith)
          have hyp : ‖y‖ ^ (p - 1) ≤ r ^ (p - 1) :=
            Real.rpow_le_rpow (norm_nonneg y) (le_max_right _ _) (by linarith)
          linarith
        have hd_bound := hd_le_lin d hd_nn hd2
        have h16 : 2 * r ≤ 16 * C_lin * reducedModulusOfSmoothness X d := by
          have h1 : 2 * r ≤ 16 * d := by linarith
          have h2 : 16 * d ≤ 16 * (C_lin * reducedModulusOfSmoothness X d) :=
            mul_le_mul_of_nonneg_left hd_bound (by norm_num)
          linarith
        have hrem : 0 ≤ ((p - 1) * C_lin + 672) * reducedModulusOfSmoothness X d :=
          mul_nonneg (by positivity) (reducedModulusOfSmoothness_nonneg X hd_nn)
        dsimp only [C₁]
        linarith
      · have hr_pos : 0 < r := by linarith
        have hx_ge : 7 * r / 8 ≤ ‖x‖ := by
          rcases le_total ‖y‖ ‖x‖ with hyx | hxy
          · have hxr : r = ‖x‖ := max_eq_left hyx
            linarith
          · have hyr : r = ‖y‖ := max_eq_right hxy
            have h1 := norm_sub_norm_le y x
            rw [norm_sub_rev, ← hyr] at h1
            linarith
        have hy_ge : 7 * r / 8 ≤ ‖y‖ := by
          rcases le_total ‖x‖ ‖y‖ with hxy | hyx
          · have hyr : r = ‖y‖ := max_eq_right hxy
            linarith
          · have hxr : r = ‖x‖ := max_eq_left hyx
            have h1 := norm_sub_norm_le x y
            rw [← hxr] at h1
            linarith
        have hx_pos : 0 < ‖x‖ := by linarith
        have hy_pos : 0 < ‖y‖ := by linarith
        set u : X := ‖x‖⁻¹ • x
        set v : X := ‖y‖⁻¹ • y
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne']
        have hJp_eq : ∀ {z : X}, 0 < ‖z‖ →
            NormedSpace.dualityMapP p z =
              ‖z‖ ^ (p - 1) • NormedSpace.dualityMap ℝ (‖z‖⁻¹ • z) := by
          intro z hz
          have hdz : NormedSpace.dualityMap ℝ z =
              ‖z‖ • NormedSpace.dualityMap ℝ (‖z‖⁻¹ • z) := by
            have hz_eq : z = ‖z‖ • (‖z‖⁻¹ • z) := by
              rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
            nth_rw 1 [hz_eq]
            rw [NormedSpace.dualityMap_smul, star_trivial]
          rw [NormedSpace.dualityMapP_def, hdz, smul_smul]
          congr 1
          nth_rw 2 [← Real.rpow_one ‖z‖]
          rw [← Real.rpow_add hz]
          ring_nf
        have hsplit : ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ ≤
            |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| +
              r ^ (p - 1) * ‖NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v‖ := by
          rw [hJp_eq hx_pos, hJp_eq hy_pos]
          have hdecomp :
              ‖x‖ ^ (p - 1) • NormedSpace.dualityMap ℝ u -
                ‖y‖ ^ (p - 1) • NormedSpace.dualityMap ℝ v =
              (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) • NormedSpace.dualityMap ℝ u +
                ‖y‖ ^ (p - 1) • (NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v) := by
            rw [sub_smul, smul_sub]; abel
          rw [hdecomp]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, NormedSpace.norm_dualityMap, hu_norm, mul_one,
            Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact Real.rpow_le_rpow hy_pos.le (le_max_right _ _) (by linarith)
        have hrad : |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| ≤ (p - 1) * d := by
          have hmvt : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
              b ^ (p - 1) - a ^ (p - 1) ≤ (p - 1) * (b - a) := by
            intro a b ha hab hb1
            rcases eq_or_lt_of_le hab with rfl | hlt
            · simp
            · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc a b) :=
                continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
              have hderiv : ∀ t ∈ Ioo a b,
                  HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := fun t ht ↦ by
                have h1 := Real.hasDerivAt_rpow_const (p := p - 1)
                  (Or.inl (lt_trans ha ht.1).ne')
                rwa [show p - 1 - 1 = p - 2 by ring] at h1
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (p - 1))
                (fun t ↦ (p - 1) * t ^ (p - 2)) hlt hcont hderiv
              have hc_pos : 0 < c := lt_trans ha hc.1
              have hc1 : c ≤ 1 := hc.2.le.trans hb1
              have hcpow : c ^ (p - 2) ≤ 1 :=
                Real.rpow_le_one hc_pos.le hc1 (by linarith)
              have hdiv_le : (b ^ (p - 1) - a ^ (p - 1)) / (b - a) ≤ p - 1 := by
                rw [← hslope]
                nlinarith
              exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv_le
          rcases le_total ‖x‖ ‖y‖ with hxy_le | hyx_le
          · have h1 := hmvt ‖x‖ ‖y‖ hx_pos hxy_le hy1
            have h0 : 0 ≤ ‖y‖ ^ (p - 1) - ‖x‖ ^ (p - 1) :=
              sub_nonneg.mpr (Real.rpow_le_rpow hx_pos.le hxy_le (by linarith))
            rw [abs_sub_comm, abs_of_nonneg h0]
            have h2 : ‖y‖ - ‖x‖ ≤ d := by
              simpa [norm_sub_rev] using norm_sub_norm_le y x
            nlinarith
          · have h1 := hmvt ‖y‖ ‖x‖ hy_pos hyx_le hx1
            have h0 : 0 ≤ ‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1) :=
              sub_nonneg.mpr (Real.rpow_le_rpow hy_pos.le hyx_le (by linarith))
            rw [abs_of_nonneg h0]
            have h2 : ‖x‖ - ‖y‖ ≤ d := norm_sub_norm_le x y
            nlinarith
        have huv_le : ‖u - v‖ ≤ 3 * (d / r) := by
          have hdecomp : u - v = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
            dsimp only [u, v]; rw [smul_sub, sub_smul]; abel
          have htri_uv : ‖u - v‖ ≤ ‖x‖⁻¹ * d + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
            rw [hdecomp]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              Real.norm_eq_abs]
          have hinv_x : ‖x‖⁻¹ ≤ 8 / (7 * r) := by
            rw [inv_eq_one_div, div_le_div_iff₀ hx_pos (by positivity)]
            linarith
          have hinv_diff : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ 64 / 49 * (d / r) := by
            have hd_inv : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
              field_simp [hx_pos.ne', hy_pos.ne']
            have habs : |‖x‖⁻¹ - ‖y‖⁻¹| ≤ d / ((7 * r / 8) * (7 * r / 8)) := by
              rw [hd_inv, abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
              refine div_le_div₀ hd_nn ?_ (by positivity)
                (mul_le_mul hx_ge hy_ge (by positivity) hx_pos.le)
              rw [abs_sub_comm]
              exact abs_norm_sub_norm_le x y
            have hy_r : ‖y‖ ≤ r := le_max_right _ _
            have hmul := mul_le_mul habs hy_r hy_pos.le (by positivity)
            refine hmul.trans_eq ?_
            field_simp [hr_pos.ne']
            ring
          have h1 : ‖x‖⁻¹ * d ≤ 8 / 7 * (d / r) := by
            have hm := mul_le_mul_of_nonneg_right hinv_x hd_nn
            refine hm.trans_eq ?_
            field_simp [hr_pos.ne']
          have hdr_nn : 0 ≤ d / r := by positivity
          linarith
        have huv1 : ‖u - v‖ ≤ 1 := by
          have hlt : d / r < 1 / 8 := (div_lt_iff₀ hr_pos).mpr (by linarith)
          linarith
        have hunit_J := norm_dualityMap_sub_le_four_mul_reduced hu_norm hv_norm huv1
        set k : ℕ := Nat.ceil (1 / r)
        have hk_ge : 1 / r ≤ (k : ℝ) := Nat.le_ceil _
        have hk_lt : (k : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1_le_inv : 1 ≤ 1 / r := (one_le_div hr_pos).mpr hr1
        have hk_le_two : (k : ℝ) ≤ 2 / r := by
          have hrew2 : 2 / r = 1 / r + 1 / r := by ring
          linarith
        set m : ℕ := 12 * k
        set h : ℝ := d / 4
        have hh_pos : 0 < h := by positivity
        have hmh_eq : (m : ℝ) * h = 3 * (k : ℝ) * d := by
          dsimp only [m, h]; push_cast; ring
        have hmh_le : (m : ℝ) * h ≤ 3 / 4 := by
          rw [hmh_eq]
          have h1 : 3 * (k : ℝ) * d ≤ 3 * (2 / r) * (r / 8) := by
            have ha : 3 * (k : ℝ) ≤ 3 * (2 / r) := by linarith
            exact mul_le_mul ha hsmall.le hd_nn (by positivity)
          have h2 : 3 * (2 / r) * (r / 8) = 3 / 4 := by field_simp [hr_pos.ne']; ring
          linarith
        have huv_le_mh : ‖u - v‖ ≤ (m : ℝ) * h := by
          rw [hmh_eq]
          have h1 : 3 * (d / r) ≤ 3 * (k : ℝ) * d := by
            have ha := mul_le_mul_of_nonneg_right hk_ge hd_nn
            have hb : 1 / r * d = d / r := one_div_mul_eq_div r d
            linarith
          exact huv_le.trans h1
        have hmh_pos : 0 < (m : ℝ) * h := by
          rw [hmh_eq]
          have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one (h1_le_inv.trans hk_ge)
          positivity
        have hred_mono : reducedModulusOfSmoothness X ‖u - v‖ ≤
            reducedModulusOfSmoothness X ((m : ℝ) * h) :=
          monotoneOn_reducedModulusOfSmoothness X (norm_nonneg _) hmh_pos.le huv_le_mh
        have htent := modulusOfSmoothness_mul_le_tent (X := X) m hh_pos hmh_le
        have h4h : 4 * h = d := by dsimp only [h]; ring
        rw [h4h] at htent
        have hang : r ^ (p - 1) * ‖NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v‖ ≤
            672 * reducedModulusOfSmoothness X d := by
          have hr_pow : r ^ (p - 1) ≤ r := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 (by linarith : (1 : ℝ) ≤ p - 1)
          have h1 : r ^ (p - 1) * ‖NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v‖ ≤
              4 * r * reducedModulusOfSmoothness X ((m : ℝ) * h) := by
            calc
              r ^ (p - 1) * ‖NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v‖
                ≤ r * (4 * reducedModulusOfSmoothness X ‖u - v‖) :=
                  mul_le_mul hr_pow hunit_J (norm_nonneg _) hr_pos.le
              _ ≤ r * (4 * reducedModulusOfSmoothness X ((m : ℝ) * h)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hred_mono (by norm_num)) hr_pos.le
              _ = 4 * r * reducedModulusOfSmoothness X ((m : ℝ) * h) := by ring
          rw [reducedModulusOfSmoothness_of_ne_zero X hmh_pos.ne'] at h1
          rw [reducedModulusOfSmoothness_of_ne_zero X hd_pos.ne']
          have h2 : 4 * r * (NormedSpace.modulusOfSmoothness X ((m : ℝ) * h) / ((m : ℝ) * h)) ≤
              4 * r * ((7 / 4 * (m : ℝ) ^ 2 * NormedSpace.modulusOfSmoothness X d) /
                ((m : ℝ) * h)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htent hmh_pos.le) (by positivity)
          have hm_ne : (m : ℝ) ≠ 0 := by
            intro hm_zero
            rw [hm_zero, zero_mul] at hmh_pos
            exact lt_irrefl 0 hmh_pos
          have hsimp :
              4 * r * ((7 / 4 * (m : ℝ) ^ 2 * NormedSpace.modulusOfSmoothness X d) /
                ((m : ℝ) * h)) =
              (28 * r * (m : ℝ)) * (NormedSpace.modulusOfSmoothness X d / d) := by
            dsimp only [h]
            field_simp [hm_ne, hd_pos.ne']
            ring
          have hcoef_le : 28 * r * (m : ℝ) ≤ 672 := by
            dsimp only [m]
            push_cast
            have hrk : r * (k : ℝ) ≤ 2 := by
              have hm := mul_le_mul_of_nonneg_left hk_le_two hr_pos.le
              rwa [mul_div_cancel₀ _ hr_pos.ne'] at hm
            linarith
          have h3 : (28 * r * (m : ℝ)) * (NormedSpace.modulusOfSmoothness X d / d) ≤
              672 * (NormedSpace.modulusOfSmoothness X d / d) :=
            mul_le_mul_of_nonneg_right hcoef_le
              (div_nonneg (NormedSpace.modulusOfSmoothness_nonneg X d) hd_pos.le)
          exact h1.trans (h2.trans (hsimp ▸ h3))
        have hd_bound := hd_le_lin d hd_nn hd2
        have hrad2 : (p - 1) * d ≤ (p - 1) * C_lin * reducedModulusOfSmoothness X d := by
          have hm := mul_le_mul_of_nonneg_left hd_bound (by linarith : 0 ≤ p - 1)
          linarith
        have h16_nn : 0 ≤ 16 * C_lin * reducedModulusOfSmoothness X d :=
          mul_nonneg (by positivity) (reducedModulusOfSmoothness_nonneg X hd_nn)
        dsimp only [C₁]
        linarith
  refine ⟨C₁ ^ q, Real.rpow_pos_of_pos hC₁_pos q, fun x y ↦ ?_⟩
  set M : ℝ := max 1 (max ‖x‖ ‖y‖)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  set xHat : X := M⁻¹ • x
  set yHat : X := M⁻¹ • y
  have hxHat1 : ‖xHat‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (inv_mul_le_one₀ hM_pos).mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hyHat1 : ‖yHat‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (inv_mul_le_one₀ hM_pos).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hx_eq : x = M • xHat := by
    dsimp only [xHat]; rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
  have hy_eq : y = M • yHat := by
    dsimp only [yHat]; rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
  have hhom : ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ =
      M ^ (p - 1) * ‖NormedSpace.dualityMapP p xHat - NormedSpace.dualityMapP p yHat‖ := by
    nth_rw 1 [hx_eq, hy_eq]
    rw [NormedSpace.dualityMapP_smul_of_nonneg hp1 hM_pos.le,
      NormedSpace.dualityMapP_smul_of_nonneg hp1 hM_pos.le, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hM_pos.le _)]
  have hdiff_le : ‖xHat - yHat‖ ≤ ‖x - y‖ := by
    dsimp only [xHat, yHat]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hM_ge1)
  have hred_le :
      reducedModulusOfSmoothness X ‖xHat - yHat‖ ≤ reducedModulusOfSmoothness X ‖x - y‖ :=
    monotoneOn_reducedModulusOfSmoothness X (norm_nonneg _) (norm_nonneg _) hdiff_le
  have hlin_bound : ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p y‖ ≤
      C₁ * M ^ (p - 1) * reducedModulusOfSmoothness X ‖x - y‖ := by
    rw [hhom]
    have h1 := (hunit_ball xHat yHat hxHat1 hyHat1).trans
      (mul_le_mul_of_nonneg_left hred_le hC₁_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le (p - 1))
    linarith
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hlin_bound hq_pos.le
  have hexp_pq : (p - 1) * q = p := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hconj
    linarith
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (reducedModulusOfSmoothness_nonneg X (norm_nonneg _)),
    Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hM_pos.le _),
    ← Real.rpow_mul hM_pos.le, hexp_pq]

end DualityInverseAndContinuity

section MinimumNormSolution

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A minimum norm solution (MNS) `x†` of `A x = y` satisfies `A x† = y` and `‖x†‖ ≤ ‖z‖` for
all `z` with `A z = y` (`defn:minimum_norm`). -/
def IsMinNormSolution (A : X →L[ℝ] Y) (y : Y) (x : X) : Prop :=
  A x = y ∧ ∀ z : X, A z = y → ‖x‖ ≤ ‖z‖

private lemma pConvex_midpoint_ineq [NormedSpace.IsSmoothNorm X] {p C : ℝ} (hp : 1 < p)
    (hC : NormedSpace.IsPConvexWith X p C) (u v : X) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ p + C * ‖(1 / 2 : ℝ) • (u - v)‖ ^ p ≤ (‖u‖ ^ p + ‖v‖ ^ p) / 2 := by
  set m : X := (1 / 2 : ℝ) • (u + v)
  set d : X := (1 / 2 : ℝ) • (u - v)
  have hp_pos : 0 < p := by linarith
  have hum : u - m = d := by
    simp only [m, d]
    module
  have hvm : v - m = -d := by
    simp only [m, d]
    module
  have h1 := hC.bregmanDist_ge hp u m
  have h2 := hC.bregmanDist_ge hp v m
  rw [hum] at h1
  rw [hvm, norm_neg] at h2
  rw [NormedSpace.bregmanDist_eq_add_sub hp] at h1 h2
  have huv_eq : u + v = (2 : ℝ) • m := by
    simp only [m]
    module
  have hJ_sum : NormedSpace.dualityMapP p m u + NormedSpace.dualityMapP p m v = 2 * ‖m‖ ^ p := by
    rw [← map_add, huv_eq, map_smul, smul_eq_mul, NormedSpace.dualityMapP_apply_self hp m]
  have hrhs_eq :
      (‖u‖ ^ p / p + (p - 1) / p * ‖m‖ ^ p - NormedSpace.dualityMapP p m u) +
        (‖v‖ ^ p / p + (p - 1) / p * ‖m‖ ^ p - NormedSpace.dualityMapP p m v) =
          (‖u‖ ^ p + ‖v‖ ^ p) / p - 2 * ‖m‖ ^ p / p := by
    have hp0 : p ≠ 0 := by linarith
    calc
      (‖u‖ ^ p / p + (p - 1) / p * ‖m‖ ^ p - NormedSpace.dualityMapP p m u) +
          (‖v‖ ^ p / p + (p - 1) / p * ‖m‖ ^ p - NormedSpace.dualityMapP p m v)
        = (‖u‖ ^ p / p + ‖v‖ ^ p / p) + 2 * ((p - 1) / p) * ‖m‖ ^ p -
            (NormedSpace.dualityMapP p m u + NormedSpace.dualityMapP p m v) := by ring
      _ = (‖u‖ ^ p / p + ‖v‖ ^ p / p) + 2 * ((p - 1) / p) * ‖m‖ ^ p - 2 * ‖m‖ ^ p := by
        rw [hJ_sum]
      _ = (‖u‖ ^ p + ‖v‖ ^ p) / p - 2 * ‖m‖ ^ p / p := by
        field_simp
        ring
  have hlhs_eq : C / p * ‖d‖ ^ p + C / p * ‖d‖ ^ p = 2 * (C / p) * ‖d‖ ^ p := by ring
  have hsum : 2 * (C / p) * ‖d‖ ^ p ≤ (‖u‖ ^ p + ‖v‖ ^ p) / p - 2 * ‖m‖ ^ p / p := by
    linarith [add_le_add h1 h2, hlhs_eq, hrhs_eq]
  have heq2 : 2 * (‖m‖ ^ p + C * ‖d‖ ^ p) / p = 2 * ‖m‖ ^ p / p + 2 * (C / p) * ‖d‖ ^ p := by
    ring
  have hscaled : 2 * (‖m‖ ^ p + C * ‖d‖ ^ p) / p ≤ (‖u‖ ^ p + ‖v‖ ^ p) / p := by linarith
  have hmul := (div_le_div_iff_of_pos_right hp_pos).mp hscaled
  linarith

/-- **Existence, uniqueness, and optimality characterization of the MNS** (`lem:minnorm`):
under Assumption `ass:space-basic` (`X` is `p`-convex and smooth), for `y ∈ range A`:
1. There exists a unique MNS `x†` of `A x = y`;
2. `J_p^X(x†) ∈ closure (range A^*)`;
3. If `xHat : X` satisfies `J_p^X(xHat) ∈ closure (range A^*)` and `A (xHat - x†) = 0`, then
   `xHat = x†`. -/
theorem exists_unique_minNormSolution [CompleteSpace X] {p : ℝ} (hp : 1 < p)
    [NormedSpace.IsSmoothNorm X] (hX : NormedSpace.IsPConvex X p) (A : X →L[ℝ] Y) (y : Y)
    (hy : y ∈ LinearMap.range (A : X →ₗ[ℝ] Y)) :
    ∃! xDagger : X, IsMinNormSolution A y xDagger ∧
      NormedSpace.dualityMapP p xDagger ∈
        closure ((ContinuousLinearMap.precomp ℝ A : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) ∧
      ∀ xHat : X,
        NormedSpace.dualityMapP p xHat ∈
          closure ((ContinuousLinearMap.precomp ℝ A : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range :
            Set (StrongDual ℝ X)) →
        A (xHat - xDagger) = 0 → xHat = xDagger := by
  obtain ⟨⟨C, hC_pos, hC⟩, _⟩ := hX.exists_dual_bregman_constants hp
  have hp_pos : 0 < p := by linarith
  have hX_uc : UniformConvexSpace X := hX.uniformConvexSpace hp
  have hmns_uniq : ∀ x₁ x₂ : X,
      IsMinNormSolution A y x₁ → IsMinNormSolution A y x₂ → x₁ = x₂ := by
    intro x₁ x₂ ⟨hx₁A, hx₁min⟩ ⟨hx₂A, hx₂min⟩
    have hnorm_eq : ‖x₁‖ = ‖x₂‖ := le_antisymm (hx₁min x₂ hx₂A) (hx₂min x₁ hx₁A)
    set m : X := (1 / 2 : ℝ) • (x₁ + x₂)
    set d : X := (1 / 2 : ℝ) • (x₁ - x₂)
    have hmA : A m = y := by
      simp only [m, map_smul, map_add, hx₁A, hx₂A, ← two_smul ℝ y, smul_smul]
      norm_num
    have hm_ge : ‖x₁‖ ^ p ≤ ‖m‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg x₁) (hx₁min m hmA) hp_pos.le
    have hmid := pConvex_midpoint_ineq hp hC x₁ x₂
    rw [hnorm_eq] at hmid hm_ge
    have havg_eq : (‖x₂‖ ^ p + ‖x₂‖ ^ p) / 2 = ‖x₂‖ ^ p := by ring
    have hd_nonpos : C * ‖d‖ ^ p ≤ 0 := by linarith
    have hd_zero : ‖d‖ = 0 := by
      by_contra hne
      have hd_pos : 0 < C * ‖d‖ ^ p :=
        mul_pos hC_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne)) p)
      linarith
    have hd_eq : d = 0 := norm_eq_zero.mp hd_zero
    have hsub : x₁ - x₂ = (2 : ℝ) • d := by
      simp only [d]
      module
    exact sub_eq_zero.mp (by rw [hsub, hd_eq, smul_zero])
  have hmns_exists : ∃ xDagger : X, IsMinNormSolution A y xDagger := by
    let S : Set ℝ := {r : ℝ | ∃ z : X, A z = y ∧ r = ‖z‖ ^ p}
    obtain ⟨z₀, hz₀⟩ := hy
    have hS_ne : S.Nonempty := ⟨‖z₀‖ ^ p, z₀, hz₀, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, fun r ⟨z, _, hr⟩ ↦ hr ▸ Real.rpow_nonneg (norm_nonneg z) p⟩
    set M : ℝ := sInf S
    have hex_seq : ∀ n : ℕ, ∃ u : X, A u = y ∧ ‖u‖ ^ p < M + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨r, ⟨u, huA, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right M hpos)
      exact ⟨u, huA, hr_lt⟩
    choose u huA hu_lt using hex_seq
    have h_diff_bound : ∀ m n : ℕ,
        C * (1 / 2 : ℝ) ^ p * ‖u m - u n‖ ^ p ≤ 1 / (min (m : ℝ) (n : ℝ) + 1) := fun m n ↦ by
      set mid : X := (1 / 2 : ℝ) • (u m + u n)
      have hmidA : A mid = y := by
        simp only [mid, map_smul, map_add, huA m, huA n, ← two_smul ℝ y, smul_smul]
        norm_num
      have hM_le : M ≤ ‖mid‖ ^ p := csInf_le hS_bdd ⟨mid, hmidA, rfl⟩
      have hmid_ineq := pConvex_midpoint_ineq hp hC (u m) (u n)
      have hden_pos : (0 : ℝ) < min (m : ℝ) (n : ℝ) + 1 := by positivity
      have hm_le : ‖u m‖ ^ p < M + 1 / (min (m : ℝ) (n : ℝ) + 1) := by
        refine (hu_lt m).trans_le (add_le_add le_rfl ?_)
        exact one_div_le_one_div_of_le hden_pos (add_le_add (min_le_left _ _) le_rfl)
      have hn_le : ‖u n‖ ^ p < M + 1 / (min (m : ℝ) (n : ℝ) + 1) := by
        refine (hu_lt n).trans_le (add_le_add le_rfl ?_)
        exact one_div_le_one_div_of_le hden_pos (add_le_add (min_le_right _ _) le_rfl)
      have hnorm_smul :
          ‖(1 / 2 : ℝ) • (u m - u n)‖ ^ p = (1 / 2 : ℝ) ^ p * ‖u m - u n‖ ^ p := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
      rw [hnorm_smul, ← mul_assoc] at hmid_ineq
      linarith
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hK_pos : 0 < C * (1 / 2 : ℝ) ^ p := by positivity
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hK_pos (Real.rpow_pos_of_pos hε p))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hmin : ((N : ℝ) + 1) ≤ min (m : ℝ) (n : ℝ) + 1 :=
        add_le_add (le_min (Nat.cast_le.mpr hm) (Nat.cast_le.mpr hn)) le_rfl
      have hbound : C * (1 / 2 : ℝ) ^ p * ‖u m - u n‖ ^ p < C * (1 / 2 : ℝ) ^ p * ε ^ p :=
        (h_diff_bound m n).trans_lt
          ((one_div_le_one_div_of_le (by positivity) hmin).trans_lt hN)
      have hpow_lt : ‖u m - u n‖ ^ p < ε ^ p := (mul_lt_mul_iff_right₀ hK_pos).mp hbound
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp_pos).mp hpow_lt
    obtain ⟨xDagger, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    refine ⟨xDagger, ?_, ?_⟩
    · exact tendsto_nhds_unique (A.continuous.tendsto xDagger |>.comp hx_lim)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (huA n).symm))
    · intro z hzA
      have hnorm_lim :
          Tendsto (fun n ↦ ‖u n‖ ^ p) atTop (𝓝 (‖xDagger‖ ^ p)) :=
        (continuous_norm.tendsto xDagger |>.comp hx_lim).rpow_const (Or.inr hp_pos.le)
      have hrhs_lim : Tendsto (fun n : ℕ ↦ M + 1 / ((n : ℝ) + 1)) atTop (𝓝 (M + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero] at hrhs_lim
      have h_le_M : ‖xDagger‖ ^ p ≤ M :=
        le_of_tendsto_of_tendsto' hnorm_lim hrhs_lim fun n ↦ (hu_lt n).le
      have hM_le_z : M ≤ ‖z‖ ^ p := csInf_le hS_bdd ⟨z, hzA, rfl⟩
      exact (Real.rpow_le_rpow_iff (norm_nonneg xDagger) (norm_nonneg z) hp_pos).mp
        (h_le_M.trans hM_le_z)
  obtain ⟨xDagger, hxDagger⟩ := hmns_exists
  have hxDagger_range :
      NormedSpace.dualityMapP p xDagger ∈
        closure ((ContinuousLinearMap.precomp ℝ A : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) := by
    change NormedSpace.dualityMapP p xDagger ∈
      (ContinuousLinearMap.precomp ℝ A :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range.topologicalClosure
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro Φ hΦ
    obtain ⟨h, rfl⟩ := TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace Φ
    have hAh_dual : ∀ g : StrongDual ℝ Y, g (A h) = 0 := fun g ↦ by
      have hg := hΦ ((ContinuousLinearMap.precomp ℝ A : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) g)
        (LinearMap.mem_range_self _ g)
      simpa using hg
    have hAh : A h = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero hAh_dual
    have hmin_t : IsMinOn (fun t : ℝ ↦ ‖xDagger + t • h‖ ^ p / p) Set.univ 0 := by
      intro t _
      have htA : A (xDagger + t • h) = y := by
        rw [map_add, map_smul, hxDagger.1, hAh, smul_zero, add_zero]
      have hle : ‖xDagger‖ ≤ ‖xDagger + t • h‖ := hxDagger.2 (xDagger + t • h) htA
      simpa using div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg xDagger) hle hp_pos.le) hp_pos.le
    have hderiv := NormedSpace.hasDerivAt_norm_rpow_div_add_smul hp xDagger h
    simpa using (hmin_t.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hderiv
  have hmod_ker : ∀ xHat : X,
      NormedSpace.dualityMapP p xHat ∈
        closure ((ContinuousLinearMap.precomp ℝ A : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) →
      A (xHat - xDagger) = 0 → xHat = xDagger := by
    intro xHat hxHat_range hker
    set S : Submodule ℝ (StrongDual ℝ X) :=
      (ContinuousLinearMap.precomp ℝ A :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range.topologicalClosure
    have hdiff_mem : NormedSpace.dualityMapP p xHat - NormedSpace.dualityMapP p xDagger ∈ S :=
      S.sub_mem hxHat_range hxDagger_range
    have hvanish : ∀ f ∈ S, f (xHat - xDagger) = 0 := by
      intro f hf
      rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero] at hf
      exact hf (NormedSpace.inclusionInDoubleDual ℝ X (xHat - xDagger)) fun φ ⟨g, hg⟩ ↦ by
        rw [← hg]
        simpa using congrArg g hker
    have hpair_zero :
        (NormedSpace.dualityMapP p xHat - NormedSpace.dualityMapP p xDagger) (xHat - xDagger) = 0 :=
      hvanish _ hdiff_mem
    have hlower := hC.dualityMapP_sub_apply_sub_ge hp xHat xDagger
    have hC2_pos : 0 < 2 * C / p := by positivity
    have hnorm_nonpos : ‖xHat - xDagger‖ ^ p ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < 2 * C / p * ‖xHat - xDagger‖ ^ p := mul_pos hC2_pos hlt
      linarith
    have hnorm_zero : ‖xHat - xDagger‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖xHat - xDagger‖ ^ p :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  refine ⟨xDagger, ⟨hxDagger, hxDagger_range, hmod_ker⟩, ?_⟩
  intro x' ⟨hx', _, _⟩
  exact hmns_uniq x' xDagger hx' hxDagger

/-- Uniqueness modulo `ker A` for any minimum norm solution `x†` of `A x = y` (`lem:minnorm`):
if `x†` is a minimum norm solution, `J_p^X(xHat) ∈ closure (range A^*)`, and `A (xHat - x†) = 0`,
then `xHat = x†`. -/
theorem minNormSolution_eq_of_mem_closure [CompleteSpace X] {p : ℝ} (hp : 1 < p)
    [NormedSpace.IsSmoothNorm X] (hX : NormedSpace.IsPConvex X p) (A : X →L[ℝ] Y) (y : Y)
    {xDagger : X} (hxDagger : IsMinNormSolution A y xDagger) (xHat : X)
    (hxHat : NormedSpace.dualityMapP p xHat ∈
      closure ((ContinuousLinearMap.precomp ℝ A :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range : Set (StrongDual ℝ X)))
    (hker : A (xHat - xDagger) = 0) :
    xHat = xDagger := by
  obtain ⟨⟨C, hC_pos, hC⟩, _⟩ := hX.exists_dual_bregman_constants hp
  have hp_pos : 0 < p := by linarith
  obtain ⟨xStar, ⟨hxStar, _, hmod⟩, _⟩ :=
    exists_unique_minNormSolution hp hX A y ⟨xDagger, hxDagger.1⟩
  have huniq : xDagger = xStar := by
    have hnorm_eq : ‖xDagger‖ = ‖xStar‖ :=
      le_antisymm (hxDagger.2 xStar hxStar.1) (hxStar.2 xDagger hxDagger.1)
    set m : X := (1 / 2 : ℝ) • (xDagger + xStar)
    set d : X := (1 / 2 : ℝ) • (xDagger - xStar)
    have hmA : A m = y := by
      simp only [m, map_smul, map_add, hxDagger.1, hxStar.1, ← two_smul ℝ y, smul_smul]
      norm_num
    have hm_ge : ‖xDagger‖ ^ p ≤ ‖m‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg xDagger) (hxDagger.2 m hmA) hp_pos.le
    have hmid := pConvex_midpoint_ineq hp hC xDagger xStar
    rw [hnorm_eq] at hmid hm_ge
    have hd_nonpos : C * ‖d‖ ^ p ≤ 0 := by linarith
    have hd_zero : ‖d‖ = 0 := by
      by_contra hne
      have hd_pos : 0 < C * ‖d‖ ^ p :=
        mul_pos hC_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne)) p)
      linarith
    have hd_eq : d = 0 := norm_eq_zero.mp hd_zero
    have hsub : xDagger - xStar = (2 : ℝ) • d := by
      simp only [d]
      module
    exact sub_eq_zero.mp (by rw [hsub, hd_eq, smul_zero])
  subst huniq
  exact hmod xHat hxHat hker

end MinimumNormSolution

end Papers.arxiv_2302_05197
