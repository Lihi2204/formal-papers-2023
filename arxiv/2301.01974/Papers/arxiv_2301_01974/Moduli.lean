module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2301_01974.Defs

/-!
# Slice Moduli, Ball Separation, and Phelps' Seminormed Hyperplane Inequalities

This module develops the quantitative geometric and dual-analytic inequalities underlying the
characterisations of the strong $\mathcal{C}$-Mazur intersection property (strong
$\mathcal{C}$-MIP) and its uniform counterparts ($\mathcal{C}$-UMIP and strong $\mathcal{C}$-UMIP)
in a real normed space $X$:

1. **Closed-ball distance and Minkowski fattening calculus**
   (`infDist_zero_closedBall`,
   `subset_closedBall_iff_add_smul_closedBall_subset`,
   `infDist_zero_closedBall_add`): exact formula
   $\mathrm{infDist}(0, B[z_0, r]) = \max(\|z_0\| - r, 0)$, equivalence between
   $C \subseteq B[z_0, r]$ and $C + \beta B[0, 1] \subseteq B[z_0, r + \beta]$, and the distance
   shift identity $\mathrm{infDist}(0, B[z_0, r + \beta]) = \mathrm{infDist}(0, B[z_0, r]) - \beta$.
2. **Slice and smoothness moduli comparisons**
   (`sliceModulus2_le_sliceModulus1_add`,
   `biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice`,
   `sliceModulus3_le_sliceModulus2`,
   `sliceModulus1_le_sliceModulus3_of_norm_le`,
   `sliceModulus1_le_sliceModulus3`): quantitative comparisons relating the directional
   smoothness modulus $d_1(C, x, \delta)$, the weak$^*$-slice $C$-diameter $d_2(C, x, \delta)$, and
   the support-functional oscillation modulus $d_3(C, x, \delta)$, together with compiling
   one-dimensional and infinite-dimensional disproofs of the unnormalised $d_1 \le d_3$ bound
   (`not_forall_sliceModulus1_le_sliceModulus3_real`,
   `not_forall_sliceModulus1_le_sliceModulus3_lp_two`).
3. **Quantitative and qualitative ball separation from positive weak$^*$ slices**
   (`subset_closedBall_smul_of_weakStarSlice_pos`,
   `subset_closedBall_smul_of_weakStarSlice_forall_pos`,
   `exists_closedBall_superset_zero_notMem`): enclosing a bounded set $A$ separated from
   $0$ inside an explicit closed ball $B[l x_0, l - d(1 - \gamma)/(1 + \gamma)]$ excluding $0$
   whenever a weak$^*$ slice of $B(X^*)$ is strictly positive on $A$.
4. **Phelps' seminormed parallel hyperplane inequality**
   (`dualSetSeminorm_sub_smul_le`): bounding
   $\|f - (\|f\|_D / \|g\|_D) g\|_D \le 2 \eta$ on a bounded symmetric convex set $D$ whenever
   $\eta \le f(x) \implies 0 \le g(x)$ on $D$.

## Main declarations

- `infDist_zero_closedBall`: exact formula for $\mathrm{infDist}(0, B[z_0, r])$.
- `subset_closedBall_iff_add_smul_closedBall_subset`: fattening equivalence
  $C \subseteq B[z_0, r] \iff C + \beta B[0, 1] \subseteq B[z_0, r + \beta]$.
- `infDist_zero_closedBall_add`: shift formula for
  $\mathrm{infDist}(0, B[z_0, r + \beta])$.
- `sliceModulus2_le_sliceModulus1_add`: bound
  $d_2(C, x, \alpha) \le d_1(C, x, \delta) + 2\alpha / \delta$.
- `biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice`: inclusion
  $D(S(X) \cap B(x, \delta)) \subseteq S(B(X^*), x, \delta)$.
- `sliceModulus3_le_sliceModulus2`: bound $d_3(C, x, \delta) \le d_2(C, x, \delta)$.
- `sliceModulus1_le_sliceModulus3_of_norm_le`: sharp rescaled bound
  $d_1(C, x, \delta) \le d_3(C, x, 2 R \delta)$ when $\|y\| \le R$ on $C$.
- `sliceModulus1_le_sliceModulus3`: unit-ball bound
  $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ when $C \subseteq B[0, 1]$.
- `not_forall_sliceModulus1_le_sliceModulus3_real`: disproof of the unnormalised bound
  $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ on $\mathbb{R}$.
- `not_forall_sliceModulus1_le_sliceModulus3_lp_two`: infinite-dimensional disproof of
  the unnormalised bound $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ on $\ell^2(\mathbb{N})$.
- `subset_closedBall_smul_of_weakStarSlice_pos`: quantitative closed-ball inclusion from
  positivity on $\{f \in B(X^*) : f(x_0) > \gamma\}$.
- `subset_closedBall_smul_of_weakStarSlice_forall_pos`: weak$^*$-slice form of the
  quantitative closed-ball inclusion.
- `exists_closedBall_superset_zero_notMem`: qualitative ball-separation corollary
  producing $B[z_0, r] \supseteq A$ with $0 \notin B[z_0, r]$.
- `dualSetSeminorm_sub_smul_le`: Phelps' parallel hyperplane bound for the dual set
  seminorm $\|\cdot\|_D$.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`):
  - Section 2, Lemma 2.4 (, lines 199–206):
    `sliceModulus2_le_sliceModulus1_add` (part (i)),
    `sliceModulus3_le_sliceModulus2` (part (ii)), and
    `sliceModulus1_le_sliceModulus3_of_norm_le` /
    `sliceModulus1_le_sliceModulus3` (repaired part (iii)).
  - Section 3, proof of Lemma 3.4 (, line 293, citing \cite[Theorem 2.6]{BGG}):
    `exists_closedBall_superset_zero_notMem`.
  - Section 3, proof of Lemma 3.4 (, lines 305–306, 312–315, citing
    \cite[Theorem 2.5]{BGG}) and Section 4, proof of Theorem 4.2 (, lines 461–469,
    489–492): `infDist_zero_closedBall`,
    `subset_closedBall_iff_add_smul_closedBall_subset`,
    `infDist_zero_closedBall_add`, and `dualSetSeminorm_sub_smul_le`.
  - Section 4, Lemma 4.1 (, lines 428–436):
    `subset_closedBall_smul_of_weakStarSlice_pos` and
    `subset_closedBall_smul_of_weakStarSlice_forall_pos`.

## Formalization Notes

- ** part (iii) (`main.tex`, `arXiv:2301.01974v1`,
  line 204)**: The paper states $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ for arbitrary
  $C \in \mathcal{C}$, $x \in S(X)$, and $\delta > 0$. Because
  $d_1(\alpha C, x, \delta) = \alpha \, d_1(C, x, \delta/\alpha)$ whereas
  $d_3(\alpha C, x, 2\delta) = \alpha \, d_3(C, x, 2\delta)$ for $\alpha > 0$, the unnormalised
  inequality fails whenever $C$ is not contained in the closed unit ball $B[0, 1]$: for instance,
  with $\mathcal{C}$ the compatible class of all bounded subsets, $x \in S(X)$,
  $C = \{10 x\} \in \mathcal{C}$, and $\delta = 1/4$, one has $d_1(C, x, 1/4) \ge 10 > 5 \ge
  d_3(C, x, 1/2)$. This is refuted on $\mathbb{R}$ in
  `not_forall_sliceModulus1_le_sliceModulus3_real` and on infinite-dimensional
  $\ell^2(\mathbb{N})$ in `not_forall_sliceModulus1_le_sliceModulus3_lp_two`. The sharp
  rescaled bound $d_1(C, x, \delta) \le d_3(C, x, 2 R \delta)$ under $\sup_{y \in C} \|y\| \le R$
  ($R > 0$) and its unit-ball specialisation $C \subseteq B[0, 1]$ ($R = 1$) are proved in
  `sliceModulus1_le_sliceModulus3_of_norm_le` and
  `sliceModulus1_le_sliceModulus3`.
-/

@[expose] public section

open Metric Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2301_01974

private lemma apply_le_norm_of_norm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (z : X) : f z ≤ ‖z‖ := by
  calc
    f z ≤ |f z| := le_abs_self _
    _ = ‖f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg z)
    _ = ‖z‖ := one_mul ‖z‖

/-! ### Closed-Ball Distance and Fattening Calculus -/

section ClosedBallCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed space, the metric infimal distance from $0$ to a closed ball $B[z_0, r]$ of
nonnegative radius $r \ge 0$ equals $\max(\|z_0\| - r, 0)$. -/
theorem infDist_zero_closedBall {z₀ : X} {r : ℝ} (hr : 0 ≤ r) :
    Metric.infDist (0 : X) (Metric.closedBall z₀ r) = max (‖z₀‖ - r) 0 := by
  rcases le_or_gt ‖z₀‖ r with hz | hz
  · have h0 : (0 : X) ∈ Metric.closedBall z₀ r := by
      simpa [Metric.mem_closedBall, dist_zero_left] using hz
    rw [Metric.infDist_zero_of_mem h0, max_eq_right (sub_nonpos.mpr hz)]
  · have hnz : 0 < ‖z₀‖ := hr.trans_lt hz
    rw [max_eq_left (sub_pos.mpr hz).le]
    refine le_antisymm ?_ ?_
    · let w : X := (1 - r / ‖z₀‖) • z₀
      have hw : w ∈ Metric.closedBall z₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : w - z₀ = -((r / ‖z₀‖) • z₀) := by
          dsimp [w]
          rw [sub_smul, one_smul]
          abel
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hnz.le),
          div_mul_cancel₀ r hnz.ne']
      have hdist : dist (0 : X) w = ‖z₀‖ - r := by
        have hc : 0 < 1 - r / ‖z₀‖ := sub_pos.mpr ((div_lt_one hnz).mpr hz)
        rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc, sub_mul, one_mul,
          div_mul_cancel₀ r hnz.ne']
      exact (Metric.infDist_le_dist_of_mem hw).trans_eq hdist
    · rw [Metric.le_infDist (Metric.nonempty_closedBall.mpr hr)]
      intro y hy
      have hyz : ‖z₀ - y‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm'] using hy
      have htri : ‖z₀‖ ≤ ‖z₀ - y‖ + ‖y‖ := by
        calc
          ‖z₀‖ = ‖(z₀ - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖z₀ - y‖ + ‖y‖ := norm_add_le _ _
      rw [dist_zero_left]
      linarith

/-- For $r \ge 0$ and $\beta \ge 0$ in a real normed space $X$, a subset $C \subseteq X$ is
contained in the closed ball $B[z_0, r]$ if and only if its Minkowski fattening
$C + \beta B[0, 1]$ is contained in $B[z_0, r + \beta]$. -/
theorem subset_closedBall_iff_add_smul_closedBall_subset {C : Set X} {z₀ : X} {r β : ℝ}
    (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    C ⊆ Metric.closedBall z₀ r ↔
      C + β • Metric.closedBall (0 : X) 1 ⊆ Metric.closedBall z₀ (r + β) := by
  constructor
  · intro hC w hw
    rcases Set.mem_add.mp hw with ⟨x, hx, v, hv, rfl⟩
    rcases Set.mem_smul_set.mp hv with ⟨u, hu, rfl⟩
    have hxz : ‖x - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hx
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : x + β • u - z₀ = (x - z₀) + β • u := by abel
    rw [heq]
    calc
      ‖(x - z₀) + β • u‖ ≤ ‖x - z₀‖ + ‖β • u‖ := norm_add_le _ _
      _ = ‖x - z₀‖ + β * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
      _ ≤ r + β * 1 := add_le_add hxz (mul_le_mul_of_nonneg_left hu1 hβ)
      _ = r + β := by rw [mul_one]
  · intro h x hx
    rcases eq_or_ne x z₀ with rfl | hne
    · simpa using hr
    · have hpos : 0 < ‖x - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let u : X := ‖x - z₀‖⁻¹ • (x - z₀)
      have hu : u ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      have hmem : x + β • u ∈ C + β • Metric.closedBall (0 : X) 1 :=
        Set.add_mem_add hx (Set.smul_mem_smul_set hu)
      have hdist : ‖x + β • u - z₀‖ ≤ r + β := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using h hmem
      have hcomb : x + β • u - z₀ = (1 + β * ‖x - z₀‖⁻¹) • (x - z₀) := by
        dsimp [u]
        rw [add_smul, one_smul, mul_smul]
        abel
      have hc_nonneg : 0 ≤ 1 + β * ‖x - z₀‖⁻¹ :=
        add_nonneg zero_le_one (mul_nonneg hβ (inv_nonneg.mpr hpos.le))
      rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg, add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hdist
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith

/-- Enlarging the radius of $B[z_0, r]$ ($r \ge 0$) by $\beta \ge 0$ with
$\beta \le \mathrm{infDist}(0, B[z_0, r])$ decreases the distance from $0$ by exactly $\beta$. -/
theorem infDist_zero_closedBall_add {z₀ : X} {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hd : β ≤ Metric.infDist (0 : X) (Metric.closedBall z₀ r)) :
    Metric.infDist (0 : X) (Metric.closedBall z₀ (r + β)) =
      Metric.infDist (0 : X) (Metric.closedBall z₀ r) - β := by
  rw [infDist_zero_closedBall hr] at hd ⊢
  rw [infDist_zero_closedBall (add_nonneg hr hβ)]
  rcases le_or_gt (‖z₀‖ - r) 0 with hle | hgt
  · rw [max_eq_right hle] at hd ⊢
    have hβ0 : β = 0 := le_antisymm hd hβ
    subst hβ0
    rw [add_zero, sub_zero, max_eq_right hle]
  · rw [max_eq_left hgt.le] at hd ⊢
    rw [max_eq_left (by linarith)]
    ring

end ClosedBallCalculus

/-! ### Comparisons Among the Slice Moduli $d_1$, $d_2$, and $d_3$ -/

section SliceModuliBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma sub_apply_le_sliceModulus1_add {C : Set X} {x y : X} {α δ : ℝ}
    {f g : StrongDual ℝ X} (hx : x ∈ Metric.sphere (0 : X) 1) (hC : Bornology.IsBounded C)
    (hα : 0 < α) (hδ : 0 < δ) (hf : f ∈ weakStarSlice x α) (hg : g ∈ weakStarSlice x α)
    (hy : y ∈ C) :
    f y - g y ≤ sliceModulus1 C x δ + 2 * α / δ := by
  obtain ⟨hf_ball, hfx⟩ := mem_weakStarSlice_iff.mp hf
  obtain ⟨hg_ball, hgx⟩ := mem_weakStarSlice_iff.mp hg
  have hf_norm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf_ball
  have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg_ball
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden_gt : 1 < 1 + δ * ε / (2 * α) :=
    lt_add_of_pos_right 1 (div_pos (mul_pos hδ hε) (mul_pos two_pos hα))
  have hden_pos : 0 < 1 + δ * ε / (2 * α) := zero_lt_one.trans hden_gt
  let l : ℝ := δ / (1 + δ * ε / (2 * α))
  have hl_pos : 0 < l := div_pos hδ hden_pos
  have hl_lt : l < δ := div_lt_self hδ hden_gt
  have hl : l ∈ Set.Ioo 0 δ := ⟨hl_pos, hl_lt⟩
  have hf_le : f (x + l • y) ≤ ‖x + l • y‖ := apply_le_norm_of_norm_le_one hf_norm (x + l • y)
  have hg_le : g (x - l • y) ≤ ‖x - l • y‖ := apply_le_norm_of_norm_le_one hg_norm (x - l • y)
  have hid : l * (f y - g y) = f (x + l • y) + g (x - l • y) - f x - g x := by
    rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hmul : l * (f y - g y) ≤ (‖x + l • y‖ + ‖x - l • y‖ - 2) + 2 * α := by linarith
  have hdiv_le : f y - g y ≤ (‖x + l • y‖ + ‖x - l • y‖ - 2) / l + 2 * α / l := by
    rw [← add_div, le_div_iff₀' hl_pos]
    exact hmul
  have hd1 : (‖x + l • y‖ + ‖x - l • y‖ - 2) / l ≤ sliceModulus1 C x δ :=
    div_le_sliceModulus1 hx hC hl hy
  have h2α : 2 * α / l = 2 * α / δ + ε := by
    have hα_ne : α ≠ 0 := hα.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    dsimp [l]
    field_simp
  linarith

/-- For any unit vector $x \in S(X)$, bounded set $C \subseteq X$, and parameters
$\alpha, \delta > 0$, the weak$^*$-slice $C$-diameter $d_2(C, x, \alpha)$ satisfies
$d_2(C, x, \alpha) \le d_1(C, x, \delta) + 2\alpha / \delta$. -/
theorem sliceModulus2_le_sliceModulus1_add {C : Set X} {x : X} {α δ : ℝ}
    (hx : x ∈ Metric.sphere (0 : X) 1) (hC : Bornology.IsBounded C)
    (hα : 0 < α) (hδ : 0 < δ) :
    sliceModulus2 C x α ≤ sliceModulus1 C x δ + 2 * α / δ := by
  rw [sliceModulus2_def]
  have hrhs : 0 ≤ sliceModulus1 C x δ + 2 * α / δ :=
    add_nonneg (sliceModulus1_nonneg C x δ)
      (div_nonneg (mul_nonneg zero_le_two hα.le) hδ.le)
  rw [dualSetDiam_le_iff hC isBounded_weakStarSlice]
  refine ⟨hrhs, fun f hf g hg ↦ ?_⟩
  rw [dualSetSeminorm_le_iff hC]
  refine ⟨hrhs, fun y hy ↦ ?_⟩
  change |f y - g y| ≤ sliceModulus1 C x δ + 2 * α / δ
  rw [abs_sub_le_iff]
  exact ⟨sub_apply_le_sliceModulus1_add hx hC hα hδ hf hg hy,
    sub_apply_le_sliceModulus1_add hx hC hα hδ hg hf hy⟩

/-- Every support functional of a unit vector $z \in S(X) \cap B(x, \delta)$ belongs to the
weak$^*$ slice $S(B(X^*), x, \delta)$. -/
theorem biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice (x : X) (δ : ℝ) :
    (⋃ z ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x δ, unitDualSet z) ⊆ weakStarSlice x δ := by
  intro f hf
  rcases Set.mem_iUnion₂.mp hf with ⟨z, ⟨_, hz_ball⟩, hf_dual⟩
  obtain ⟨hf_sph, hfz⟩ := mem_unitDualSet_iff.mp hf_dual
  have hf_norm : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
  have hzx : ‖z - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  refine mem_weakStarSlice_iff.mpr ⟨Metric.sphere_subset_closedBall hf_sph, ?_⟩
  have hdiff : 1 - f x ≤ ‖z - x‖ := by
    calc
      1 - f x = f z - f x := by rw [hfz]
      _ = f (z - x) := (map_sub f z x).symm
      _ ≤ |f (z - x)| := le_abs_self _
      _ = ‖f (z - x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
      _ = ‖z - x‖ := by rw [hf_norm, one_mul]
  linarith

/-- For any bounded subset $C \subseteq X$, vector $x \in X$, and $\delta \in \mathbb{R}$, the
support-oscillation modulus $d_3(C, x, \delta)$ is bounded above by the slice-diameter modulus
$d_2(C, x, \delta)$. -/
theorem sliceModulus3_le_sliceModulus2 {C : Set X} (x : X) (δ : ℝ) (hC : Bornology.IsBounded C) :
    sliceModulus3 C x δ ≤ sliceModulus2 C x δ := by
  rw [sliceModulus3_def, sliceModulus2_def]
  exact dualSetDiam_mono_right hC isBounded_weakStarSlice
    (biUnion_unitDualSet_sphere_inter_ball_subset_weakStarSlice x δ)

private lemma norm_inv_smul_mem_sphere_inter_ball {x v : X} {r : ℝ}
    (hx : ‖x‖ = 1) (hv : 2 * ‖v‖ < r) (hz : x + v ≠ 0) :
    ‖x + v‖⁻¹ • (x + v) ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x r := by
  have hnz : 0 < ‖x + v‖ := norm_pos_iff.mpr hz
  let u : X := ‖x + v‖⁻¹ • (x + v)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
  refine ⟨mem_sphere_zero_iff_norm.mpr hu_norm, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hux : u - x = (1 - ‖x + v‖) • u + v := by
    have hxv : ‖x + v‖ • u = x + v := smul_inv_smul₀ hnz.ne' (x + v)
    rw [sub_smul, one_smul, hxv]
    abel
  have habs : |1 - ‖x + v‖| ≤ ‖v‖ := by
    have htri := abs_norm_sub_norm_le x (x + v)
    have hsub : x - (x + v) = -v := by abel
    rwa [hx, hsub, norm_neg] at htri
  have hle : ‖u - x‖ ≤ 2 * ‖v‖ := by
    calc
      ‖u - x‖ = ‖(1 - ‖x + v‖) • u + v‖ := by rw [hux]
      _ ≤ ‖(1 - ‖x + v‖) • u‖ + ‖v‖ := norm_add_le _ _
      _ = |1 - ‖x + v‖| * ‖u‖ + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |1 - ‖x + v‖| + ‖v‖ := by rw [hu_norm, mul_one]
      _ ≤ ‖v‖ + ‖v‖ := add_le_add habs le_rfl
      _ = 2 * ‖v‖ := (two_mul ‖v‖).symm
  exact hle.trans_lt hv

/-- For a unit vector $x \in S(X)$, parameters $R, \delta > 0$, and a subset $C \subseteq X$ whose
elements satisfy $\|y\| \le R$, the smoothness modulus $d_1(C, x, \delta)$ satisfies the sharp
rescaled bound $d_1(C, x, \delta) \le d_3(C, x, 2 R \delta)$. -/
theorem sliceModulus1_le_sliceModulus3_of_norm_le {C : Set X} {x : X} {δ R : ℝ}
    (hx : x ∈ Metric.sphere (0 : X) 1) (hCR : ∀ y ∈ C, ‖y‖ ≤ R)
    (hR : 0 < R) (hδ : 0 < δ) :
    sliceModulus1 C x δ ≤ sliceModulus3 C x (2 * R * δ) := by
  have hC : Bornology.IsBounded C := isBounded_iff_forall_norm_le.mpr ⟨R, hCR⟩
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨f₀, hf₀⟩ := unitDualSet_nonempty hx
  have hx_ball : x ∈ Metric.sphere (0 : X) 1 ∩ Metric.ball x (2 * R * δ) :=
    ⟨hx, Metric.mem_ball_self (mul_pos (mul_pos two_pos hR) hδ)⟩
  have hd3_nonneg : 0 ≤ sliceModulus3 C x (2 * R * δ) := by
    rw [sliceModulus3_def, ← dualSetSeminorm_zero_right C, ← sub_self f₀]
    exact dualSetSeminorm_sub_le_dualSetDiam hC isBounded_biUnion_unitDualSet
      (Set.mem_biUnion hx_ball hf₀) (Set.mem_biUnion hx_ball hf₀)
  rw [sliceModulus1_le_iff hx hC]
  refine ⟨hd3_nonneg, fun l hl y hy ↦ ?_⟩
  rcases eq_or_ne (x + l • y) 0 with hplus | hplus
  · have hly : l • y = -x := eq_neg_of_add_eq_zero_right hplus
    have hminus : ‖x - l • y‖ ≤ 2 := by
      rw [hly, sub_neg_eq_add]
      exact (norm_add_le x x).trans_eq (by rw [hnx]; norm_num)
    have hnum : ‖x + l • y‖ + ‖x - l • y‖ - 2 ≤ 0 := by rw [hplus, norm_zero]; linarith
    exact (div_nonpos_of_nonpos_of_nonneg hnum hl.1.le).trans hd3_nonneg
  · rcases eq_or_ne (x - l • y) 0 with hminus | hminus
    · have hly : l • y = x := (sub_eq_zero.mp hminus).symm
      have hplus_le : ‖x + l • y‖ ≤ 2 := by
        rw [hly]
        exact (norm_add_le x x).trans_eq (by rw [hnx]; norm_num)
      have hnum : ‖x + l • y‖ + ‖x - l • y‖ - 2 ≤ 0 := by rw [hminus, norm_zero]; linarith
      exact (div_nonpos_of_nonpos_of_nonneg hnum hl.1.le).trans hd3_nonneg
    · have hly_lt : 2 * ‖l • y‖ < 2 * R * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
        have h1 : l * ‖y‖ ≤ l * R := mul_le_mul_of_nonneg_left (hCR y hy) hl.1.le
        have h2 : l * R < δ * R := mul_lt_mul_of_pos_right hl.2 hR
        linarith
      have hu_pos : ‖x + l • y‖⁻¹ • (x + l • y) ∈
          Metric.sphere (0 : X) 1 ∩ Metric.ball x (2 * R * δ) :=
        norm_inv_smul_mem_sphere_inter_ball hnx hly_lt hplus
      have hsub_eq : x - l • y = x + -(l • y) := sub_eq_add_neg x (l • y)
      have hu_neg : ‖x - l • y‖⁻¹ • (x - l • y) ∈
          Metric.sphere (0 : X) 1 ∩ Metric.ball x (2 * R * δ) := by
        rw [hsub_eq]
        exact norm_inv_smul_mem_sphere_inter_ball hnx (by simpa [norm_neg] using hly_lt)
          (by rwa [← hsub_eq])
      obtain ⟨f₁, hf₁⟩ := unitDualSet_nonempty hu_pos.1
      obtain ⟨f₂, hf₂⟩ := unitDualSet_nonempty hu_neg.1
      obtain ⟨hf₁_sph, hf₁_apply⟩ := mem_unitDualSet_iff.mp hf₁
      obtain ⟨hf₂_sph, hf₂_apply⟩ := mem_unitDualSet_iff.mp hf₂
      have hf₁_val : f₁ (x + l • y) = ‖x + l • y‖ := by
        have hnz : ‖x + l • y‖ ≠ 0 := norm_ne_zero_iff.mpr hplus
        have hsmul : x + l • y = ‖x + l • y‖ • (‖x + l • y‖⁻¹ • (x + l • y)) :=
          (smul_inv_smul₀ hnz (x + l • y)).symm
        nth_rw 1 [hsmul]
        rw [map_smul, smul_eq_mul, hf₁_apply, mul_one]
      have hf₂_val : f₂ (x - l • y) = ‖x - l • y‖ := by
        have hnz : ‖x - l • y‖ ≠ 0 := norm_ne_zero_iff.mpr hminus
        have hsmul : x - l • y = ‖x - l • y‖ • (‖x - l • y‖⁻¹ • (x - l • y)) :=
          (smul_inv_smul₀ hnz (x - l • y)).symm
        nth_rw 1 [hsmul]
        rw [map_smul, smul_eq_mul, hf₂_apply, mul_one]
      have hf₁_x : f₁ x ≤ 1 :=
        hnx ▸ apply_le_norm_of_norm_le_one (mem_sphere_zero_iff_norm.mp hf₁_sph).le x
      have hf₂_x : f₂ x ≤ 1 :=
        hnx ▸ apply_le_norm_of_norm_le_one (mem_sphere_zero_iff_norm.mp hf₂_sph).le x
      have hnum_le : ‖x + l • y‖ + ‖x - l • y‖ - 2 ≤ l * ((f₁ - f₂) y) := by
        have hexp : f₁ (x + l • y) + f₂ (x - l • y) - f₁ x - f₂ x = l * ((f₁ - f₂) y) := by
          simp only [sub_apply, map_add, map_sub, map_smul, smul_eq_mul]
          ring
        linarith
      have hsemi_le : (f₁ - f₂) y ≤ sliceModulus3 C x (2 * R * δ) := by
        rw [sliceModulus3_def]
        refine (le_abs_self _).trans ((abs_apply_le_dualSetSeminorm hC hy).trans ?_)
        exact dualSetSeminorm_sub_le_dualSetDiam hC isBounded_biUnion_unitDualSet
          (Set.mem_biUnion hu_pos hf₁) (Set.mem_biUnion hu_neg hf₂)
      rw [div_le_iff₀ hl.1]
      calc
        ‖x + l • y‖ + ‖x - l • y‖ - 2 ≤ l * ((f₁ - f₂) y) := hnum_le
        _ ≤ l * sliceModulus3 C x (2 * R * δ) := mul_le_mul_of_nonneg_left hsemi_le hl.1.le
        _ = sliceModulus3 C x (2 * R * δ) * l := mul_comm _ _

/-- For a unit vector $x \in S(X)$, parameter $\delta > 0$, and subset $C \subseteq B[0, 1]$ of the
closed unit ball, $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$. -/
theorem sliceModulus1_le_sliceModulus3 {C : Set X} {x : X} {δ : ℝ}
    (hx : x ∈ Metric.sphere (0 : X) 1) (hC : C ⊆ Metric.closedBall (0 : X) 1) (hδ : 0 < δ) :
    sliceModulus1 C x δ ≤ sliceModulus3 C x (2 * δ) := by
  have h1 := sliceModulus1_le_sliceModulus3_of_norm_le hx
    (fun y hy ↦ mem_closedBall_zero_iff.mp (hC hy)) zero_lt_one hδ
  rwa [mul_one] at h1

private lemma isCompatibleClass_setOf_isBounded_aux :
    IsCompatibleClass {A : Set X | Bornology.IsBounded A} := by
  refine isCompatibleClass_iff.mpr ⟨Bornology.isBounded_empty, fun _ hC ↦ hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC α x
    exact (hC.smul₀ α).add Bornology.isBounded_singleton
  · intro C hC x
    exact hC.union Bornology.isBounded_singleton
  · intro C hC
    obtain ⟨R, _, hR⟩ := hC.exists_pos_norm_le
    refine Metric.isBounded_closedBall (x := (0 : X)) (r := R) |>.subset ?_
    exact closedAbsConvexHull_min (fun y hy ↦ mem_closedBall_zero_iff.mpr (hR y hy))
      ⟨balanced_closedBall_zero, convex_closedBall 0 R⟩ Metric.isClosed_closedBall
  · intro C A hC hAC
    exact hC.subset hAC
  · intro C₁ C₂ h₁ h₂
    exact h₁.union h₂

private lemma not_sliceModulus1_le_sliceModulus3_of_mem_sphere {x : X}
    (hx : x ∈ Metric.sphere (0 : X) 1) :
    ¬ sliceModulus1 {(10 : ℝ) • x} x (1 / 4 : ℝ) ≤
      sliceModulus3 {(10 : ℝ) • x} x (2 * (1 / 4 : ℝ)) := by
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let C : Set X := {(10 : ℝ) • x}
  have hC : Bornology.IsBounded C := Bornology.isBounded_singleton
  have hd3_le : sliceModulus3 C x (2 * (1 / 4 : ℝ)) ≤ 5 := by
    refine (sliceModulus3_le_sliceModulus2 x (2 * (1 / 4 : ℝ)) hC).trans ?_
    rw [sliceModulus2_def, dualSetDiam_le_iff hC isBounded_weakStarSlice]
    refine ⟨by norm_num, fun f hf g hg ↦ ?_⟩
    obtain ⟨hf_ball, hfx_gt⟩ := mem_weakStarSlice_iff.mp hf
    obtain ⟨hg_ball, hgx_gt⟩ := mem_weakStarSlice_iff.mp hg
    have hfx_le : f x ≤ 1 :=
      hnx ▸ apply_le_norm_of_norm_le_one (mem_closedBall_zero_iff.mp hf_ball) x
    have hgx_le : g x ≤ 1 :=
      hnx ▸ apply_le_norm_of_norm_le_one (mem_closedBall_zero_iff.mp hg_ball) x
    have habs_fg : |f x - g x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [C]
    rw [dualSetSeminorm_singleton, sub_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    linarith
  have hd1_ge : 10 ≤ sliceModulus1 C x (1 / 4 : ℝ) := by
    have hl : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
    have hquot := div_le_sliceModulus1 hx hC hl (Set.mem_singleton ((10 : ℝ) • x))
    have hplus : x + (1 / 5 : ℝ) • ((10 : ℝ) • x) = (3 : ℝ) • x := by
      rw [smul_smul]
      nth_rw 1 [← one_smul ℝ x]
      rw [← add_smul]
      norm_num
    have hminus : x - (1 / 5 : ℝ) • ((10 : ℝ) • x) = (-1 : ℝ) • x := by
      rw [smul_smul]
      nth_rw 1 [← one_smul ℝ x]
      rw [← sub_smul]
      norm_num
    rw [hplus, hminus, norm_smul, norm_smul, hnx] at hquot
    norm_num at hquot
    exact hquot
  linarith

end SliceModuliBounds

section SliceModulusCounterexamples

/-- The unnormalised inequality $d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ does not hold for all
members $C$ of a compatible class $\mathcal{C}$ on $\mathbb{R}$: for the compatible class of all
bounded subsets of $\mathbb{R}$, $C = \{10\}$, $x = 1 \in S(\mathbb{R})$, and $\delta = 1/4$, one
has $d_1(C, x, \delta) > d_3(C, x, 2\delta)$. -/
theorem not_forall_sliceModulus1_le_sliceModulus3_real :
    ¬ ∀ (𝒞 : Set (Set ℝ)), IsCompatibleClass 𝒞 →
      ∀ C ∈ 𝒞, ∀ x ∈ Metric.sphere (0 : ℝ) 1, ∀ δ > 0,
        sliceModulus1 C x δ ≤ sliceModulus3 C x (2 * δ) := by
  intro h
  have hx : (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by simp
  have hC : ({(10 : ℝ)} : Set ℝ) ∈ {A : Set ℝ | Bornology.IsBounded A} :=
    Set.mem_ofPred.mpr Bornology.isBounded_singleton
  have hle := h {A : Set ℝ | Bornology.IsBounded A} isCompatibleClass_setOf_isBounded_aux
    {(10 : ℝ)} hC (1 : ℝ) hx (1 / 4 : ℝ) (by norm_num)
  have hsmul : (10 : ℝ) • (1 : ℝ) = (10 : ℝ) := by norm_num
  rw [← hsmul] at hle
  exact not_sliceModulus1_le_sliceModulus3_of_mem_sphere hx hle

/-- In the infinite-dimensional Hilbert space $\ell^2(\mathbb{N})$, the unnormalised inequality
$d_1(C, x, \delta) \le d_3(C, x, 2\delta)$ fails for the compatible class $\mathcal{C}$ of all
bounded subsets at $x = e_0 \in S(\ell^2)$, $C = \{10 e_0\} \in \mathcal{C}$, and
$\delta = 1/4$. -/
theorem not_forall_sliceModulus1_le_sliceModulus3_lp_two :
    ¬ ∀ (𝒞 : Set (Set (lp (fun _ : ℕ ↦ ℝ) 2))), IsCompatibleClass 𝒞 →
      ∀ C ∈ 𝒞, ∀ x ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, ∀ δ > 0,
        sliceModulus1 C x δ ≤ sliceModulus3 C x (2 * δ) := by
  intro h
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hx : x ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ)).trans
      norm_one
  have hC : ({(10 : ℝ) • x} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∈
      {A : Set (lp (fun _ : ℕ ↦ ℝ) 2) | Bornology.IsBounded A} :=
    Set.mem_ofPred.mpr Bornology.isBounded_singleton
  exact not_sliceModulus1_le_sliceModulus3_of_mem_sphere hx
    (h {A : Set (lp (fun _ : ℕ ↦ ℝ) 2) | Bornology.IsBounded A}
      isCompatibleClass_setOf_isBounded_aux {(10 : ℝ) • x} hC x hx (1 / 4 : ℝ) (by norm_num))

end SliceModulusCounterexamples

/-! ### Quantitative and Qualitative Ball Separation from Weak$^*$ Slices -/

section WeakStarSliceBallSeparation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma subset_closedBall_smul_case_gt {A : Set X} {x₀ x : X} {γ l d : ℝ}
    {g : StrongDual ℝ X} (hx₀ : ‖x₀‖ = 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hS : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, γ < f x₀ → ∀ y ∈ A, 0 < f y)
    (hx : x ∈ A) (hd_pos : 0 < d) (hdx : d ≤ ‖x‖) (hdl : d / (1 + γ) ≤ l)
    (hg_norm : ‖g‖ ≤ 1) (hg_x₀_gt : γ < g x₀) :
    l * g x₀ - g x ≤ l - d * (1 - γ) / (1 + γ) := by
  have hnx : 0 < ‖x‖ := hd_pos.trans_le hdx
  have hgx₀_le : g x₀ ≤ 1 := hx₀ ▸ apply_le_norm_of_norm_le_one hg_norm x₀
  have hu_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
      inv_mul_cancel₀ hnx.ne']
  obtain ⟨h, hh⟩ := unitDualSet_nonempty hu_sph
  obtain ⟨hh_sph, hh_u⟩ := mem_unitDualSet_iff.mp hh
  have hh_norm : ‖h‖ = 1 := mem_sphere_zero_iff_norm.mp hh_sph
  have hh_x : h x = ‖x‖ := by
    have hsmul : x = ‖x‖ • (‖x‖⁻¹ • x) := (smul_inv_smul₀ hnx.ne' x).symm
    nth_rw 1 [hsmul]
    rw [map_smul, smul_eq_mul, hh_u, mul_one]
  have hh_x₀ : h x₀ ≤ 1 := hx₀ ▸ apply_le_norm_of_norm_le_one hh_norm.le x₀
  let t₀ : ℝ := (g x₀ - γ) / (1 + g x₀)
  have h1gx₀ : 0 < 1 + g x₀ := by linarith
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hg_x₀_gt) h1gx₀
  have ht₀_lt : t₀ < 1 := (div_lt_one h1gx₀).mpr (by linarith)
  have hforall : ∀ t ∈ Set.Ioo 0 t₀, t * (‖x‖ + g x) < g x := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    let f : StrongDual ℝ X := (1 - t) • g - t • h
    have hf_ball : f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖(1 - t) • g - t • h‖ ≤ ‖(1 - t) • g‖ + ‖t • h‖ := norm_sub_le _ _
        _ = (1 - t) * ‖g‖ + t * ‖h‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos ht1, abs_of_pos ht.1]
        _ ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hg_norm ht1.le) (by rw [hh_norm])
        _ = 1 := by ring
    have hf_x₀ : γ < f x₀ := by
      have hmul : t * (1 + g x₀) < g x₀ - γ := (lt_div_iff₀ h1gx₀).mp ht.2
      have hf_eval : f x₀ = (1 - t) * g x₀ - t * h x₀ := by
        simp only [f, sub_apply, smul_apply, smul_eq_mul]
      have htx₀ : t * h x₀ ≤ t := mul_le_of_le_one_right ht.1.le hh_x₀
      linarith
    have hf_x_pos : 0 < f x := hS f hf_ball hf_x₀ x hx
    have hf_x_eq : f x = (1 - t) * g x - t * ‖x‖ := by
      simp only [f, sub_apply, smul_apply, smul_eq_mul, hh_x]
    linarith
  have hgx_ge_neg : 0 ≤ ‖x‖ + g x := by
    have hng : (-g) x ≤ ‖x‖ := apply_le_norm_of_norm_le_one (by simpa using hg_norm) x
    simp only [neg_apply] at hng
    linarith
  have ht₀_le : t₀ * (‖x‖ + g x) ≤ g x := by
    by_contra! hlt
    have hmid : t₀ / 2 ∈ Set.Ioo 0 t₀ := ⟨half_pos ht₀_pos, half_lt_self ht₀_pos⟩
    have hgx_pos : 0 < g x :=
      (mul_nonneg (half_pos ht₀_pos).le hgx_ge_neg).trans_lt (hforall (t₀ / 2) hmid)
    have hsum_pos : 0 < ‖x‖ + g x := by
      rcases eq_or_lt_of_le hgx_ge_neg with heq | hpos
      · exfalso; rw [← heq, mul_zero] at hlt; linarith
      · exact hpos
    have ht₂ : g x / (‖x‖ + g x) ∈ Set.Ioo 0 t₀ :=
      ⟨div_pos hgx_pos hsum_pos, (div_lt_iff₀ hsum_pos).mpr hlt⟩
    have hbad := hforall (g x / (‖x‖ + g x)) ht₂
    rw [div_mul_cancel₀ _ hsum_pos.ne'] at hbad
    exact lt_irrefl (g x) hbad
  have hprod : (g x₀ - γ) * d ≤ (1 + γ) * g x := by
    have h2 := mul_le_mul_of_nonneg_left ht₀_le h1gx₀.le
    dsimp [t₀] at h2
    rw [← mul_assoc, mul_div_cancel₀ _ h1gx₀.ne'] at h2
    exact (mul_le_mul_of_nonneg_left hdx (sub_pos.mpr hg_x₀_gt).le).trans (by linarith)
  have h1γ : 0 < 1 + γ := by linarith
  have hgx_lb : (g x₀ - γ) * (d / (1 + γ)) ≤ g x := by
    rw [← mul_div_assoc, div_le_iff₀ h1γ, mul_comm (g x) (1 + γ)]
    exact hprod
  have hstep1 : g x₀ * (l - d / (1 + γ)) ≤ 1 * (l - d / (1 + γ)) :=
    mul_le_mul_of_nonneg_right hgx₀_le (sub_nonneg.mpr hdl)
  have heq : l - d / (1 + γ) + γ * (d / (1 + γ)) = l - d * (1 - γ) / (1 + γ) := by ring
  linarith

private lemma subset_closedBall_smul_case_le {A : Set X} {x₀ x : X} {γ l d M : ℝ}
    {g : StrongDual ℝ X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) (hγ₁ : γ < 1)
    (hS : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, γ < f x₀ → ∀ y ∈ A, 0 < f y)
    (hx : x ∈ A) (hd_pos : 0 < d) (hdx : d ≤ ‖x‖) (hxM : ‖x‖ ≤ M)
    (hl : M / (1 - γ) ≤ l) (hdl : d / (1 + γ) ≤ l)
    (hg_norm : ‖g‖ ≤ 1) (hg_x₀_le : g x₀ ≤ γ) :
    l * g x₀ - g x ≤ l - d * (1 - γ) / (1 + γ) := by
  have hnx : 0 < ‖x‖ := hd_pos.trans_le hdx
  obtain ⟨φ₀, hφ₀⟩ := unitDualSet_nonempty hx₀
  obtain ⟨hφ₀_sph, hφ₀_x₀⟩ := mem_unitDualSet_iff.mp hφ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hφ₀_sph
  have hφ₀_x : φ₀ x ≤ ‖x‖ := apply_le_norm_of_norm_le_one hφ₀_norm.le x
  have h1gx₀ : 0 < 1 - g x₀ := by linarith
  let t₀ : ℝ := (γ - g x₀) / (1 - g x₀)
  have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (sub_nonneg.mpr hg_x₀_le) h1gx₀.le
  have ht₀_lt : t₀ < 1 := (div_lt_one h1gx₀).mpr (by linarith)
  have hforall : ∀ t ∈ Set.Ioo t₀ 1, 0 < g x + t * (‖x‖ - g x) := by
    intro t ht
    have ht_pos : 0 < t := ht₀_nonneg.trans_lt ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    let f : StrongDual ℝ X := (1 - t) • g + t • φ₀
    have hf_ball : f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖(1 - t) • g + t • φ₀‖ ≤ ‖(1 - t) • g‖ + ‖t • φ₀‖ := norm_add_le _ _
        _ = (1 - t) * ‖g‖ + t * ‖φ₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos ht1, abs_of_pos ht_pos]
        _ ≤ (1 - t) * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hg_norm ht1.le) (by rw [hφ₀_norm])
        _ = 1 := by ring
    have hf_x₀ : γ < f x₀ := by
      have hmul : γ - g x₀ < t * (1 - g x₀) := (div_lt_iff₀ h1gx₀).mp ht.1
      have hf_eval : f x₀ = (1 - t) * g x₀ + t := by
        simp only [f, add_apply, smul_apply, smul_eq_mul, hφ₀_x₀, mul_one]
      linarith
    have hf_x_pos : 0 < f x := hS f hf_ball hf_x₀ x hx
    have hf_x_le : f x ≤ g x + t * (‖x‖ - g x) := by
      have hf_eval : f x = (1 - t) * g x + t * φ₀ x := by
        simp only [f, add_apply, smul_apply, smul_eq_mul]
      have htφ : t * φ₀ x ≤ t * ‖x‖ := mul_le_mul_of_nonneg_left hφ₀_x ht_pos.le
      linarith
    exact hf_x_pos.trans_le hf_x_le
  have hdiff_nonneg : 0 ≤ ‖x‖ - g x := sub_nonneg.mpr (apply_le_norm_of_norm_le_one hg_norm x)
  have ht₀_ge : 0 ≤ g x + t₀ * (‖x‖ - g x) := by
    by_contra! hlt
    have hneg_gx_pos : 0 < -g x := by
      linarith [mul_nonneg ht₀_nonneg hdiff_nonneg]
    have hdiff_pos : 0 < ‖x‖ - g x := by linarith
    have ht₂ : (-g x) / (‖x‖ - g x) ∈ Set.Ioo t₀ 1 :=
      ⟨(lt_div_iff₀ hdiff_pos).mpr (by linarith), (div_lt_one hdiff_pos).mpr (by linarith)⟩
    have hbad := hforall ((-g x) / (‖x‖ - g x)) ht₂
    rw [div_mul_cancel₀ _ hdiff_pos.ne', add_neg_cancel] at hbad
    exact lt_irrefl (0 : ℝ) hbad
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hMl : M ≤ (1 - γ) * l := (div_le_iff₀' h1γ).mp hl
  have hcomb : 0 ≤ (1 - γ) * (g x + (γ - g x₀) * l) := by
    have h1 := mul_nonneg h1gx₀.le ht₀_ge
    dsimp [t₀] at h1
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1gx₀.ne'] at h1
    have h3 : (γ - g x₀) * ‖x‖ ≤ (γ - g x₀) * ((1 - γ) * l) :=
      mul_le_mul_of_nonneg_left (hxM.trans hMl) (sub_nonneg.mpr hg_x₀_le)
    linarith
  have hgx_lb : 0 ≤ g x + (γ - g x₀) * l := nonneg_of_mul_nonneg_right hcomb h1γ
  have hdl' : (1 - γ) * (d / (1 + γ)) ≤ (1 - γ) * l :=
    mul_le_mul_of_nonneg_left hdl h1γ.le
  have heq : (1 - γ) * (d / (1 + γ)) = d * (1 - γ) / (1 + γ) := by ring
  linarith

/-- Let $A \subseteq X$ be bounded with $d = \mathrm{infDist}(0, A) > 0$, let $x_0 \in S(X)$, and
let $0 < \gamma < 1$. If every $f \in B[0, 1] \subseteq X^*$ with $f(x_0) > \gamma$ satisfies
$f(x) > 0$ for all $x \in A$, then for every $l \ge (\sup_{x \in A} \|x\|) / (1 - \gamma)$,
$A \subseteq B[l x_0, l - d(1 - \gamma)/(1 + \gamma)]$. -/
theorem subset_closedBall_smul_of_weakStarSlice_pos {A : Set X} {x₀ : X} {γ l : ℝ}
    (hA : Bornology.IsBounded A) (hd : 0 < Metric.infDist (0 : X) A)
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hS : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, γ < f x₀ → ∀ x ∈ A, 0 < f x)
    (hl : sSup ((fun x : X ↦ ‖x‖) '' A) / (1 - γ) ≤ l) :
    A ⊆ Metric.closedBall (l • x₀) (l - Metric.infDist (0 : X) A * (1 - γ) / (1 + γ)) := by
  obtain ⟨R, _, hAR⟩ := hA.exists_pos_norm_le
  have hBdd : BddAbove ((fun x : X ↦ ‖x‖) '' A) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hAR x hx
  have hnx₀ : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  intro x hx
  let d := Metric.infDist (0 : X) A
  let M := sSup ((fun x : X ↦ ‖x‖) '' A)
  have hdx : d ≤ ‖x‖ :=
    (Metric.infDist_le_dist_of_mem hx).trans_eq (dist_zero_left x)
  have hxM : ‖x‖ ≤ M := le_csSup hBdd ⟨x, hx, rfl⟩
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1γ_add : 0 < 1 + γ := by linarith
  have hdl : d / (1 + γ) ≤ l := by
    have h1 : d / (1 + γ) ≤ d / (1 - γ) :=
      div_le_div_of_nonneg_left hd.le h1γ_pos (by linarith)
    have h2 : d / (1 - γ) ≤ M / (1 - γ) :=
      div_le_div_of_nonneg_right (hdx.trans hxM) h1γ_pos.le
    exact (h1.trans h2).trans hl
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ (l • x₀ - x)
  have hg_eq' : g (l • x₀ - x) = ‖l • x₀ - x‖ := by simpa using hg_eq
  have hnorm_eq : ‖l • x₀ - x‖ = l * g x₀ - g x := by
    rw [← hg_eq', map_sub, map_smul, smul_eq_mul]
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hnorm_eq]
  rcases lt_or_ge γ (g x₀) with hg_gt | hg_le
  · exact subset_closedBall_smul_case_gt hnx₀ hγ₀ hγ₁ hS hx hd hdx hdl hg_norm hg_gt
  · exact subset_closedBall_smul_case_le hx₀ hγ₁ hS hx hd hdx hxM hl hdl hg_norm hg_le

/-- Weak$^*$-slice formulation of quantitative closed-ball enclosure: if $A \subseteq X$ is
bounded with $d = \mathrm{infDist}(0, A) > 0$, $x_0 \in S(X)$, $\delta \in (0, 1)$, and every
$f \in S(B(X^*), x_0, \delta)$ is strictly positive on $A$, then for every
$l \ge (\sup_{x \in A} \|x\|) / \delta$, $A \subseteq B[l x_0, l - d \delta / (2 - \delta)]$. -/
theorem subset_closedBall_smul_of_weakStarSlice_forall_pos {A : Set X} {x₀ : X} {δ l : ℝ}
    (hA : Bornology.IsBounded A) (hd : 0 < Metric.infDist (0 : X) A)
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ f ∈ weakStarSlice x₀ δ, ∀ x ∈ A, 0 < f x)
    (hl : sSup ((fun x : X ↦ ‖x‖) '' A) / δ ≤ l) :
    A ⊆ Metric.closedBall (l • x₀) (l - Metric.infDist (0 : X) A * δ / (2 - δ)) := by
  have hγ₀ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hγ₁ : 1 - δ < 1 := sub_lt_self 1 hδ.1
  have hl' : sSup ((fun x : X ↦ ‖x‖) '' A) / (1 - (1 - δ)) ≤ l := by
    simpa [sub_sub_cancel] using hl
  have hsub := subset_closedBall_smul_of_weakStarSlice_pos hA hd hx₀ hγ₀ hγ₁
    (fun f hf hfx₀ ↦ hS f (mem_weakStarSlice_iff.mpr ⟨hf, hfx₀⟩)) hl'
  have hrad : l - Metric.infDist (0 : X) A * (1 - (1 - δ)) / (1 + (1 - δ)) =
      l - Metric.infDist (0 : X) A * δ / (2 - δ) := by ring
  rwa [hrad] at hsub

/-- If $A \subseteq X$ is bounded with $\mathrm{infDist}(0, A) > 0$ and some weak$^*$ slice $S$ of
$B(X^*)$ is strictly positive on $A$, then $A$ is contained in a closed ball $B[z_0, r]$ of
positive radius $r > 0$ with $0 \notin B[z_0, r]$. -/
theorem exists_closedBall_superset_zero_notMem {A : Set X}
    (hA : Bornology.IsBounded A) (hd : 0 < Metric.infDist (0 : X) A)
    (hS : ∃ S, IsWeakStarSlice S ∧ ∀ f ∈ S, ∀ x ∈ A, 0 < f x) :
    ∃ z₀ : X, ∃ r > 0, A ⊆ Metric.closedBall z₀ r ∧ (0 : X) ∉ Metric.closedBall z₀ r := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [Metric.infDist_empty] at hd
    exact False.elim (lt_irrefl (0 : ℝ) hd)
  obtain ⟨S, hSw, hSA⟩ := hS
  obtain ⟨x₀, hx₀, δ, hδ, rfl⟩ := isWeakStarSlice_iff.mp hSw
  obtain ⟨R, _, hAR⟩ := hA.exists_pos_norm_le
  have hBdd : BddAbove ((fun x : X ↦ ‖x‖) '' A) := ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact hAR x hx⟩
  let d := Metric.infDist (0 : X) A
  let M := sSup ((fun x : X ↦ ‖x‖) '' A)
  have hdM : d ≤ M :=
    ((Metric.infDist_le_dist_of_mem ha₀).trans_eq (dist_zero_left a₀)).trans
      (le_csSup hBdd ⟨a₀, ha₀, rfl⟩)
  let l : ℝ := M / δ + 1
  let r : ℝ := l - d * δ / (2 - δ)
  have h2δ : 0 < 2 - δ := by linarith [hδ.2]
  have hd_frac : d * δ / (2 - δ) ≤ d := by rw [div_le_iff₀ h2δ]; nlinarith [hδ.1, hδ.2]
  have hM_le_div : M ≤ M / δ :=
    (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right (hd.le.trans hdM) hδ.2.le)
  have hr_pos : 0 < r := by dsimp [r, l]; linarith
  have hl_ge : M / δ ≤ l := by dsimp [l]; linarith
  have hsub : A ⊆ Metric.closedBall (l • x₀) r :=
    subset_closedBall_smul_of_weakStarSlice_forall_pos hA hd hx₀ hδ hSA hl_ge
  have h0_notMem : (0 : X) ∉ Metric.closedBall (l • x₀) r := by
    have hsub_pos : 0 < d * δ / (2 - δ) := div_pos (mul_pos hd hδ.1) h2δ
    have hl_pos : 0 < l := by linarith
    rw [Metric.mem_closedBall, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl_pos,
      mem_sphere_zero_iff_norm.mp hx₀, mul_one]
    dsimp [r]
    linarith
  exact ⟨l • x₀, r, hr_pos, hsub, h0_notMem⟩

end WeakStarSliceBallSeparation

/-! ### Phelps' Seminormed Parallel Hyperplane Inequality -/

section PhelpsSeminormLemma

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_mem_lt_apply_of_dualSetSeminorm_eq_one {D : Set X} {w : StrongDual ℝ X}
    {c : ℝ} (hD_bdd : Bornology.IsBounded D) (hD_symm : ∀ x ∈ D, -x ∈ D)
    (hw : dualSetSeminorm D w = 1) (hc : c < 1) :
    ∃ x ∈ D, c < w x := by
  by_contra! hle
  let c' : ℝ := max c 0
  have hc'_lt : c' < 1 := max_lt hc zero_lt_one
  have hw_le : dualSetSeminorm D w ≤ c' := by
    rw [dualSetSeminorm_le_iff hD_bdd]
    refine ⟨le_max_right c 0, fun x hx ↦ abs_le.mpr ⟨?_, (hle x hx).trans (le_max_left c 0)⟩⟩
    have hnx : w (-x) ≤ c' := (hle (-x) (hD_symm x hx)).trans (le_max_left c 0)
    rw [map_neg] at hnx
    linarith
  linarith

private lemma sub_apply_le_two_mul_of_unit_le {D : Set X} {u v : StrongDual ℝ X} {z : X}
    {δ : ℝ} (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D)
    (hD_symm : ∀ x ∈ D, -x ∈ D) (hu : dualSetSeminorm D u = 1) (hv : dualSetSeminorm D v = 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hsep : ∀ x ∈ D, δ ≤ u x → 0 ≤ v x)
    (hz : z ∈ D) (huz_le : u z ≤ δ) :
    u z - v z ≤ 2 * δ := by
  have hvz_abs : |v z| ≤ 1 := hv ▸ abs_apply_le_dualSetSeminorm hD_bdd hz
  rcases le_or_gt (u z) (2 * δ - 1) with huz_low | huz_mid
  · linarith [neg_le_of_abs_le hvz_abs]
  · rcases eq_or_lt_of_le huz_le with huz_eq | huz_lt
    · linarith [hsep z hz huz_eq.symm.le]
    · rcases le_or_gt 0 (v z) with hvz_nonneg | hvz_neg
      · linarith
      · have hnvz_pos : 0 < -v z := neg_pos.mpr hvz_neg
        have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ₁
        have hprod_le : (1 - δ) * (-v z) ≤ δ - u z := by
          by_contra! hgt
          let r : ℝ := δ + (δ - u z) / (-v z)
          have hr_lt : r < 1 := by
            have hdiv : (δ - u z) / (-v z) < 1 - δ := (div_lt_iff₀ hnvz_pos).mpr hgt
            dsimp [r]; linarith
          obtain ⟨x₁, hx₁, hux₁_gt⟩ :=
            exists_mem_lt_apply_of_dualSetSeminorm_eq_one hD_bdd hD_symm hu hr_lt
          have hr_gt_δ : δ < r := lt_add_of_pos_right δ (div_pos (sub_pos.mpr huz_lt) hnvz_pos)
          have hux₁_gt_δ : δ < u x₁ := hr_gt_δ.trans hux₁_gt
          have hden_pos : 0 < u x₁ - u z := by linarith
          let t : ℝ := (δ - u z) / (u x₁ - u z)
          have ht0 : 0 < t := div_pos (sub_pos.mpr huz_lt) hden_pos
          have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
          let w : X := (1 - t) • z + t • x₁
          have hw_mem : w ∈ D := hD_conv hz hx₁ (sub_pos.mpr ht1).le ht0.le (sub_add_cancel 1 t)
          have huw : u w = δ := by
            have heval : u w = (1 - t) * u z + t * u x₁ := by
              dsimp [w]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            rw [heval]; dsimp [t]
            have hne : u x₁ - u z ≠ 0 := hden_pos.ne'
            field_simp; ring
          have hvw_nonneg : 0 ≤ v w := hsep w hw_mem huw.symm.le
          have hvx₁_le : v x₁ ≤ 1 :=
            (le_abs_self _).trans (hv ▸ abs_apply_le_dualSetSeminorm hD_bdd hx₁)
          have hvw_le : v w ≤ (1 - t) * v z + t := by
            have heval : v w = (1 - t) * v z + t * v x₁ := by
              dsimp [w]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have htx₁ : t * v x₁ ≤ t := mul_le_of_le_one_right ht0.le hvx₁_le
            linarith
          have hmul : 0 ≤ (u x₁ - δ) * v z + (δ - u z) := by
            have h1 := mul_nonneg hden_pos.le (hvw_nonneg.trans hvw_le)
            have heq : (u x₁ - u z) * ((1 - t) * v z + t) = (u x₁ - δ) * v z + (δ - u z) := by
              dsimp [t]; have hne : u x₁ - u z ≠ 0 := hden_pos.ne'; field_simp; ring
            rwa [heq] at h1
          have hstrict : δ - u z < (u x₁ - δ) * (-v z) := by
            have hsub_lt : (δ - u z) / (-v z) < u x₁ - δ := by dsimp [r] at hux₁_gt; linarith
            exact (div_lt_iff₀ hnvz_pos).mp hsub_lt
          linarith
        have hnvz_le : -v z ≤ (δ - u z) / (1 - δ) := (le_div_iff₀' h1δ_pos).mpr hprod_le
        have hsum_eq : u z + (δ - u z) / (1 - δ) = δ * (1 - u z) / (1 - δ) := by
          have hne : 1 - δ ≠ 0 := h1δ_pos.ne'; field_simp; ring
        have hnum_le : δ * (1 - u z) ≤ δ * (2 * (1 - δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ₀.le
        have hquot_le : δ * (1 - u z) / (1 - δ) ≤ 2 * δ := by rw [div_le_iff₀ h1δ_pos]; linarith
        linarith

private lemma sub_apply_le_two_mul_of_unit_gt {D : Set X} {u v : StrongDual ℝ X} {z : X}
    {δ : ℝ} (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D)
    (hD_symm : ∀ x ∈ D, -x ∈ D) (hu : dualSetSeminorm D u = 1) (hv : dualSetSeminorm D v = 1)
    (hδ₀ : 0 < δ) (hsep : ∀ x ∈ D, δ ≤ u x → 0 ≤ v x)
    (hz : z ∈ D) (huz_gt : δ < u z) :
    u z - v z ≤ 2 * δ := by
  have huz_le_one : u z ≤ 1 :=
    (le_abs_self _).trans (hu ▸ abs_apply_le_dualSetSeminorm hD_bdd hz)
  have hvz_nonneg : 0 ≤ v z := hsep z hz huz_gt.le
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hprod_le : u z - δ ≤ (1 + δ) * v z := by
    by_contra! hlt
    have huz_sub_pos : 0 < u z - δ := sub_pos.mpr huz_gt
    let r : ℝ := (1 + δ) * v z / (u z - δ)
    have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg h1δ_pos.le hvz_nonneg) huz_sub_pos.le
    have hr_lt : r < 1 := (div_lt_one huz_sub_pos).mpr hlt
    obtain ⟨x₂, hx₂, hvx₂_gt⟩ :=
      exists_mem_lt_apply_of_dualSetSeminorm_eq_one hD_bdd hD_symm hv hr_lt
    have hvx₂_pos : 0 < v x₂ := hr_nonneg.trans_lt hvx₂_gt
    have hnx₂ : -x₂ ∈ D := hD_symm x₂ hx₂
    have hux₂_gt_neg : -δ < u x₂ := by
      by_contra! hle
      have hge : δ ≤ u (-x₂) := by rw [map_neg]; linarith
      have hv_neg_nonneg : 0 ≤ v (-x₂) := hsep (-x₂) hnx₂ hge
      rw [map_neg] at hv_neg_nonneg; linarith
    have hden_pos : 0 < u z + u x₂ := by linarith
    let t : ℝ := (u z - δ) / (u z + u x₂)
    have ht0 : 0 < t := div_pos huz_sub_pos hden_pos
    have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
    let w : X := (1 - t) • z + t • (-x₂)
    have hw_mem : w ∈ D := hD_conv hz hnx₂ (sub_pos.mpr ht1).le ht0.le (sub_add_cancel 1 t)
    have huw : u w = δ := by
      have heval : u w = (1 - t) * u z - t * u x₂ := by
        dsimp [w]; rw [map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul]; ring
      rw [heval]; dsimp [t]; have hne : u z + u x₂ ≠ 0 := hden_pos.ne'; field_simp; ring
    have hvw_nonneg : 0 ≤ v w := hsep w hw_mem huw.symm.le
    have hmul : (u z - δ) * v x₂ ≤ (δ + u x₂) * v z := by
      have h1 := mul_nonneg hden_pos.le hvw_nonneg
      have heq : (u z + u x₂) * v w = (δ + u x₂) * v z - (u z - δ) * v x₂ := by
        have heval : v w = (1 - t) * v z - t * v x₂ := by
          dsimp [w]; rw [map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul]; ring
        rw [heval]; dsimp [t]; have hne : u z + u x₂ ≠ 0 := hden_pos.ne'; field_simp; ring
      linarith
    have hux₂_le_one : u x₂ ≤ 1 :=
      (le_abs_self _).trans (hu ▸ abs_apply_le_dualSetSeminorm hD_bdd hx₂)
    have hrhs_le : (δ + u x₂) * v z ≤ (1 + δ) * v z :=
      mul_le_mul_of_nonneg_right (by linarith) hvz_nonneg
    have hlhs_gt : (1 + δ) * v z < (u z - δ) * v x₂ := (div_lt_iff₀' huz_sub_pos).mp hvx₂_gt
    linarith
  have hvz_lb : (u z - δ) / (1 + δ) ≤ v z := (div_le_iff₀' h1δ_pos).mpr hprod_le
  have hdiff_eq : u z - (u z - δ) / (1 + δ) = δ * (u z + 1) / (1 + δ) := by
    have hne : 1 + δ ≠ 0 := h1δ_pos.ne'; field_simp; ring
  have hquot_le : δ * (u z + 1) / (1 + δ) ≤ 2 * δ := by rw [div_le_iff₀ h1δ_pos]; nlinarith
  linarith

private lemma dualSetSeminorm_sub_le_two_mul_of_unit {D : Set X} {u v : StrongDual ℝ X} {δ : ℝ}
    (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) (hD_symm : ∀ x ∈ D, -x ∈ D)
    (hu : dualSetSeminorm D u = 1) (hv : dualSetSeminorm D v = 1)
    (hδ : 0 < δ) (hsep : ∀ x ∈ D, δ ≤ u x → 0 ≤ v x) :
    dualSetSeminorm D (u - v) ≤ 2 * δ := by
  have hpointwise : ∀ z ∈ D, u z - v z ≤ 2 * δ := by
    intro z hz
    rcases le_or_gt 1 δ with hδ_ge | hδ_lt
    · have huz : u z ≤ 1 := (le_abs_self _).trans (hu ▸ abs_apply_le_dualSetSeminorm hD_bdd hz)
      have hvz : -1 ≤ v z :=
        neg_le_of_abs_le (hv ▸ abs_apply_le_dualSetSeminorm hD_bdd hz)
      linarith
    · rcases le_or_gt (u z) δ with huz_le | huz_gt
      · exact sub_apply_le_two_mul_of_unit_le hD_bdd hD_conv hD_symm hu hv hδ hδ_lt hsep hz huz_le
      · exact sub_apply_le_two_mul_of_unit_gt hD_bdd hD_conv hD_symm hu hv hδ hsep hz huz_gt
  rw [dualSetSeminorm_le_iff hD_bdd]
  refine ⟨by positivity, fun z hz ↦ ?_⟩
  change |u z - v z| ≤ 2 * δ
  refine abs_le.mpr ⟨?_, hpointwise z hz⟩
  have hnz := hpointwise (-z) (hD_symm z hz)
  rw [map_neg, map_neg] at hnz
  linarith

/-- Phelps' parallel hyperplane inequality for the dual set seminorm $\|\cdot\|_D$: if
$D \subseteq X$ is bounded, convex, and centrally symmetric ($x \in D \implies -x \in D$),
$f, g \in X^*$ satisfy $\|f\|_D > 0$ and $\|g\|_D > 0$, $\eta \ge 0$, and every $x \in D$ with
$f(x) \ge \eta$ satisfies $g(x) \ge 0$, then $\|f - (\|f\|_D / \|g\|_D) g\|_D \le 2 \eta$. -/
theorem dualSetSeminorm_sub_smul_le {D : Set X} {f g : StrongDual ℝ X} {η : ℝ}
    (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) (hD_symm : ∀ x ∈ D, -x ∈ D)
    (hf : 0 < dualSetSeminorm D f) (hg : 0 < dualSetSeminorm D g)
    (hη : 0 ≤ η) (hsep : ∀ x ∈ D, η ≤ f x → 0 ≤ g x) :
    dualSetSeminorm D (f - (dualSetSeminorm D f / dualSetSeminorm D g) • g) ≤ 2 * η := by
  let nf := dualSetSeminorm D f
  let ng := dualSetSeminorm D g
  let u : StrongDual ℝ X := nf⁻¹ • f
  let v : StrongDual ℝ X := ng⁻¹ • g
  have hu : dualSetSeminorm D u = 1 := by
    dsimp [u, nf]
    rw [dualSetSeminorm_smul_right, abs_of_pos (inv_pos.mpr hf), inv_mul_cancel₀ hf.ne']
  have hv : dualSetSeminorm D v = 1 := by
    dsimp [v, ng]
    rw [dualSetSeminorm_smul_right, abs_of_pos (inv_pos.mpr hg), inv_mul_cancel₀ hg.ne']
  have hfactor : f - (nf / ng) • g = nf • (u - v) := by
    dsimp [u, v]
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hf.ne', one_smul, div_eq_mul_inv]
  have huv_le : dualSetSeminorm D (u - v) ≤ 2 * (η / nf) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ' : ℝ := η / nf + ε / 2
    have hδ'_pos : 0 < δ' := add_pos_of_nonneg_of_pos (div_nonneg hη hf.le) (half_pos hε)
    have hsep' : ∀ x ∈ D, δ' ≤ u x → 0 ≤ v x := by
      intro x hx hux
      have hux' : η / nf ≤ nf⁻¹ * f x := by
        simpa [u, smul_eq_mul] using (le_add_of_nonneg_right (half_pos hε).le).trans hux
      have hfx : η ≤ f x := by
        have hmul := mul_le_mul_of_nonneg_left hux' hf.le
        rwa [mul_div_cancel₀ η hf.ne', ← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul] at hmul
      simpa [v, smul_eq_mul] using mul_nonneg (inv_pos.mpr hg).le (hsep x hx hfx)
    have hbound :=
      dualSetSeminorm_sub_le_two_mul_of_unit hD_bdd hD_conv hD_symm hu hv hδ'_pos hsep'
    dsimp [δ'] at hbound; linarith
  change dualSetSeminorm D (f - (nf / ng) • g) ≤ 2 * η
  rw [hfactor, dualSetSeminorm_smul_right, abs_of_pos hf]
  have hmul := mul_le_mul_of_nonneg_left huv_le hf.le
  rwa [← mul_assoc, mul_comm nf 2, mul_assoc, mul_div_cancel₀ η hf.ne'] at hmul

end PhelpsSeminormLemma

end Papers.arxiv_2301_01974
