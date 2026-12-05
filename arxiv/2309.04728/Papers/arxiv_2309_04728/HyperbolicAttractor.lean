module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Bases

/-!
# Hyperbolic Attracting Fixed Points, Basins, and Entire Attractor Sequences

This module formalizes the dynamical assumptions, local iterate contraction lemma, null-preimage
property, and entire attractor sequences of Section 2.2 of Peter Ashwin and Andrea Ceni,
*"Transitions in echo index and dependence on input repetitions"*, `arXiv:2309.04728`, under
standard Lean axioms.

## Main declarations

* `attractorBasin`, `attractorBasin_disjoint_of_ne`, `mapsTo_attractorBasin`: basin of
  attraction $\mathcal{B}(g, x^*)$ of a point $x^*$ under iterates of $g$, pairwise disjointness
  for distinct limits in Hausdorff spaces, and forward invariance.
* `IsHyperbolicAttractorAt`, `exists_ball_iterate_contracting`,
  `closedBall_subset_attractorBasin_of_isHyperbolicAttractorAt`: hyperbolically attracting fixed
  points, Lemma 2.1 showing that for every $\rho \in (0, 1)$
  sufficiently high iterates $g^{[k]}$ ($k \ge n_0$) contract a neighborhood $B_r(x^*)$ by $\rho$,
  and closed-ball basin inclusion.
* `quasiMeasurePreserving_of_ae_invertibleDeriv`: Remark 2.1 showing that a $C^1$ map on a
  finite-dimensional real normed space whose Fréchet derivative is invertible Haar-almost
  everywhere pulls back Haar-null sets to Haar-null sets.
* `AssumptionUASPS`: Assumption 2.1 on a switching system over a compact
  invariant domain $X \subseteq E$, together with its subtype dynamics `AssumptionUASPS.domainMap`.
* `IsEntireAttractorSeq`, `nonempty_entireAttractorSeq`, `card_entireAttractorSeq_le`: entire
  attractor sequences $A[t+1] = P(v[t], v[t+1], A[t])$, existence via
  Tychonoff compactness, and cardinality upper bound $\min_i L(i)$.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (, lines 286–303): `AssumptionUASPS`, `attractorBasin`.
  - Section 2.2 (Remark 2.1, lines 305–307): `quasiMeasurePreserving_of_ae_invertibleDeriv`.
  - Section 2.2 (Lemma 2.1, , lines 311–325):
    `IsHyperbolicAttractorAt`, `exists_ball_iterate_contracting`.
  - Section 2.2 (, lines 327–340): `IsEntireAttractorSeq`,
    `nonempty_entireAttractorSeq`, `card_entireAttractorSeq_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

/-! ### Basins of attraction -/

section AttractorsAndBasins

/-- Basin of attraction $\mathcal{B}(g, x^*)$ of a point $x^*$ under forward iterates of
$g : E \to E$: the set of points $x \in E$ such that $g^{[n]}(x) \to x^*$ as $n \to \infty$. -/
def attractorBasin {E : Type*} [TopologicalSpace E] (g : E → E) (xStar : E) : Set E :=
  {x : E | Tendsto (fun n : ℕ ↦ g^[n] x) atTop (nhds xStar)}

/-- Definitional expansion of `attractorBasin`. -/
theorem attractorBasin_def {E : Type*} [TopologicalSpace E] (g : E → E) (xStar : E) :
    attractorBasin g xStar = {x : E | Tendsto (fun n : ℕ ↦ g^[n] x) atTop (nhds xStar)} := rfl

/-- Membership characterization for `attractorBasin`. -/
@[simp, grind =]
theorem mem_attractorBasin_iff {E : Type*} [TopologicalSpace E] {g : E → E} {xStar x : E} :
    x ∈ attractorBasin g xStar ↔ Tendsto (fun n : ℕ ↦ g^[n] x) atTop (nhds xStar) := Iff.rfl

/-- On a Hausdorff space, basins of attraction of distinct points are disjoint. -/
theorem attractorBasin_disjoint_of_ne {E : Type*} [TopologicalSpace E] [T2Space E]
    (g : E → E) {x₁ x₂ : E} (hne : x₁ ≠ x₂) :
    Disjoint (attractorBasin g x₁) (attractorBasin g x₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (tendsto_nhds_unique hx₁ hx₂)

/-- Every fixed point belongs to its own basin of attraction. -/
theorem self_mem_attractorBasin_of_fixedPt {E : Type*} [TopologicalSpace E]
    {g : E → E} {xStar : E} (hfix : g xStar = xStar) :
    xStar ∈ attractorBasin g xStar := by
  have hiter : ∀ n : ℕ, g^[n] xStar = xStar := fun n ↦ Function.iterate_fixed hfix n
  simp only [mem_attractorBasin_iff, hiter]
  exact tendsto_const_nhds

/-- Every basin of attraction is forward invariant under `g`. -/
theorem mapsTo_attractorBasin {E : Type*} [TopologicalSpace E] (g : E → E) (xStar : E) :
    MapsTo g (attractorBasin g xStar) (attractorBasin g xStar) := by
  intro x hx
  rw [mem_attractorBasin_iff]
  have hx1 : Tendsto (fun n : ℕ ↦ g^[n + 1] x) atTop (nhds xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx
  simpa only [Function.iterate_succ_apply] using hx1

/-- The preimage of `attractorBasin g xStar` under `g` equals `attractorBasin g xStar`. -/
@[simp]
theorem preimage_attractorBasin_eq {E : Type*} [TopologicalSpace E] (g : E → E) (xStar : E) :
    g ⁻¹' attractorBasin g xStar = attractorBasin g xStar := by
  ext x
  simp only [Set.mem_preimage, mem_attractorBasin_iff, ← Function.iterate_succ_apply g,
    Nat.succ_eq_add_one]
  exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ g^[n] x) 1

/-! ### Hyperbolic attracting fixed points and Lemma 2.1 -/

/-- A fixed point $x^*$ of $g : E \to E$ on a real normed space is *hyperbolically attracting*
if $g(x^*) = x^*$, $g$ is $C^1$ at $x^*$, and some positive power of its Fréchet derivative
$Dg(x^*)$ has operator norm strictly less than $1$. -/
def IsHyperbolicAttractorAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (xStar : E) : Prop :=
  g xStar = xStar ∧ ContDiffAt ℝ 1 g xStar ∧
    ∃ m : ℕ, 1 ≤ m ∧ ‖(fderiv ℝ g xStar) ^ m‖ < 1

/-- Definitional expansion of `IsHyperbolicAttractorAt`. -/
theorem isHyperbolicAttractorAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (xStar : E) :
    IsHyperbolicAttractorAt g xStar =
      (g xStar = xStar ∧ ContDiffAt ℝ 1 g xStar ∧
        ∃ m : ℕ, 1 ≤ m ∧ ‖(fderiv ℝ g xStar) ^ m‖ < 1) := rfl

/-- Characterization of `IsHyperbolicAttractorAt`. -/
@[simp, grind =]
theorem isHyperbolicAttractorAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {xStar : E} :
    IsHyperbolicAttractorAt g xStar ↔
      g xStar = xStar ∧ ContDiffAt ℝ 1 g xStar ∧
        ∃ m : ℕ, 1 ≤ m ∧ ‖(fderiv ℝ g xStar) ^ m‖ < 1 := Iff.rfl

private lemma contDiffAt_iterate_of_fixedPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {xStar : E} (hfix : g xStar = xStar) (hg : ContDiffAt ℝ 1 g xStar) :
    ∀ k : ℕ, ContDiffAt ℝ 1 (g^[k]) xStar ∧ fderiv ℝ (g^[k]) xStar = (fderiv ℝ g xStar) ^ k
  | 0 => by
    refine ⟨contDiffAt_id, ?_⟩
    change fderiv ℝ id xStar = (fderiv ℝ g xStar) ^ 0
    rw [fderiv_id, pow_zero]
    rfl
  | k + 1 => by
    obtain ⟨hck, hdk⟩ := contDiffAt_iterate_of_fixedPt hfix hg k
    have hfixk : g^[k] xStar = xStar := Function.iterate_fixed hfix k
    have hg_at : ContDiffAt ℝ 1 g (g^[k] xStar) := by rwa [hfixk]
    have hcomp : ContDiffAt ℝ 1 (g ∘ g^[k]) xStar := hg_at.comp xStar hck
    have hdiff_g : DifferentiableAt ℝ g (g^[k] xStar) := hg_at.differentiableAt one_ne_zero
    have hdiff_k : DifferentiableAt ℝ (g^[k]) xStar := hck.differentiableAt one_ne_zero
    have hfderiv : fderiv ℝ (g ∘ g^[k]) xStar = (fderiv ℝ g xStar) ^ (k + 1) := by
      rw [fderiv_comp xStar hdiff_g hdiff_k, hfixk, hdk, pow_succ']
      rfl
    simpa only [Function.iterate_succ'] using ⟨hcomp, hfderiv⟩

private lemma tendsto_pow_norm_zero_of_pow_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) {m : ℕ} (hm : 1 ≤ m) (hAm : ‖A ^ m‖ < 1) :
    Tendsto (fun k : ℕ ↦ ‖A ^ k‖) atTop (nhds 0) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  let C : ℝ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hm0⟩ (fun r ↦ ‖A ^ r‖)
  have hC_nonneg : 0 ≤ C :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun r ↦ ‖A ^ r‖) (Finset.mem_range.mpr hm0))
  have hθ_nonneg : 0 ≤ ‖A ^ m‖ := norm_nonneg _
  have hbound : ∀ k : ℕ, ‖A ^ k‖ ≤ C * ‖A ^ m‖ ^ (k / m) := by
    intro k
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have hrem : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm0)
    have hCr : ‖A ^ (k % m)‖ ≤ C := Finset.le_sup' (fun r ↦ ‖A ^ r‖) hrem
    have hpow_q : ‖(A ^ m) ^ (k / m)‖ ≤ ‖A ^ m‖ ^ (k / m) := by
      rcases Nat.eq_zero_or_pos (k / m) with hq | hq
      · rw [hq, pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' (A ^ m) hq
    calc
      ‖A ^ k‖ = ‖A ^ (m * (k / m) + k % m)‖ := by rw [← hdiv]
      _ = ‖(A ^ m) ^ (k / m) * A ^ (k % m)‖ := by rw [pow_add, pow_mul]
      _ ≤ ‖(A ^ m) ^ (k / m)‖ * ‖A ^ (k % m)‖ := norm_mul_le _ _
      _ ≤ ‖A ^ m‖ ^ (k / m) * C :=
        mul_le_mul hpow_q hCr (norm_nonneg _) (pow_nonneg hθ_nonneg _)
      _ = C * ‖A ^ m‖ ^ (k / m) := mul_comm _ _
  have htend_div : Tendsto (fun k : ℕ ↦ k / m) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.ne_of_gt hm0)
  have htend_rhs : Tendsto (fun k : ℕ ↦ C * ‖A ^ m‖ ^ (k / m)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hAm).comp htend_div).const_mul C
  exact squeeze_zero (fun k ↦ norm_nonneg _) hbound htend_rhs

private lemma exists_ball_iterate_nonStrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {xStar : E} (hg : IsHyperbolicAttractorAt g xStar)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (r : ℝ) (n₀ : ℕ), 0 < r ∧ 1 ≤ n₀ ∧
      ∀ k : ℕ, n₀ ≤ k →
        MapsTo (g^[k]) (Metric.ball xStar r) (Metric.ball xStar r) ∧
        (∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
          ‖g^[k] x - g^[k] y‖ ≤ ρ * ‖x - y‖) := by
  obtain ⟨hfix, hcd, m, hm1, hAm⟩ := hg
  have htend := tendsto_pow_norm_zero_of_pow_lt_one (fderiv ℝ g xStar) hm1 hAm
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (ρ / 2) (half_pos hρ0)
  let n₀ : ℕ := max N₁ 1
  have hn₀1 : 1 ≤ n₀ := le_max_right N₁ 1
  have hblock_ball : ∀ j ∈ Finset.Ico n₀ (2 * n₀),
      ∃ rj > 0, ∀ z ∈ Metric.ball xStar rj,
        DifferentiableAt ℝ (g^[j]) z ∧ ‖fderiv ℝ (g^[j]) z‖ ≤ ρ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hcj, hdj⟩ := contDiffAt_iterate_of_fixedPt hfix hcd j
    have hnorm_j : ‖(fderiv ℝ g xStar) ^ j‖ < ρ / 2 := by
      have h := hN₁ j (le_trans (le_max_left N₁ 1) hj.1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    have hcont_fd : ContinuousAt (fderiv ℝ (g^[j])) xStar :=
      hcj.continuousAt_fderiv one_ne_zero
    obtain ⟨u, hu_nhds, p, hp⟩ := hcj 1 le_rfl
    have hdiff_u : DifferentiableOn ℝ (g^[j]) u := hp.differentiableOn one_ne_zero
    rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hu_nhds
    obtain ⟨r_d, hr_d0, hball_u⟩ := Metric.mem_nhds_iff.mp hu_nhds
    have hev_diff : ∀ᶠ z in nhds xStar, DifferentiableAt ℝ (g^[j]) z := by
      filter_upwards [Metric.ball_mem_nhds xStar hr_d0] with z hz
      exact (hdiff_u z (hball_u hz)).differentiableAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hball_u)
    have hev_norm : ∀ᶠ z in nhds xStar, ‖fderiv ℝ (g^[j]) z - (fderiv ℝ g xStar) ^ j‖ < ρ / 2 := by
      rw [← hdj]
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hcont_fd (ρ / 2) (half_pos hρ0)
    obtain ⟨rj, hrj_pos, hrj_spec⟩ := Metric.eventually_nhds_iff.mp (hev_diff.and hev_norm)
    refine ⟨rj, hrj_pos, fun z hz ↦ ?_⟩
    obtain ⟨hdiff_z, hnorm_z⟩ := hrj_spec (Metric.mem_ball.mp hz)
    refine ⟨hdiff_z, ?_⟩
    calc
      ‖fderiv ℝ (g^[j]) z‖
          = ‖(fderiv ℝ (g^[j]) z - (fderiv ℝ g xStar) ^ j) + (fderiv ℝ g xStar) ^ j‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ (g^[j]) z - (fderiv ℝ g xStar) ^ j‖ + ‖(fderiv ℝ g xStar) ^ j‖ :=
            norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 2 := add_le_add hnorm_z.le hnorm_j.le
      _ = ρ := add_halves ρ
  let I : Finset ℕ := Finset.Ico n₀ (2 * n₀)
  have hIne : I.Nonempty := ⟨n₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have : Nonempty I := hIne.to_subtype
  choose r_of hr_pos hr_spec using fun j : I ↦ hblock_ball j.1 j.2
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty r_of
  have hr_pos_all : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hr_pos j
  have hbase : ∀ j ∈ I,
      MapsTo (g^[j]) (Metric.ball xStar r) (Metric.ball xStar r) ∧
      ∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
        ‖g^[j] x - g^[j] y‖ ≤ ρ * ‖x - y‖ := by
    intro j hj
    let ji : I := ⟨j, hj⟩
    have hr_le : r ≤ r_of ji := Finset.inf'_le r_of (Finset.mem_univ ji)
    have hsub : Metric.ball xStar r ⊆ Metric.ball xStar (r_of ji) := Metric.ball_subset_ball hr_le
    have hlip : ∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
        ‖g^[j] x - g^[j] y‖ ≤ ρ * ‖x - y‖ := by
      intro x hx y hy
      exact (convex_ball xStar r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hr_spec ji z (hsub hz)).1)
        (fun z hz ↦ (hr_spec ji z (hsub hz)).2) hy hx
    refine ⟨fun x hx ↦ ?_, hlip⟩
    have hlip_x := hlip x hx xStar (Metric.mem_ball_self hr_pos_all)
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hfixj : g^[j] xStar = xStar := Function.iterate_fixed hfix j
    calc
      ‖g^[j] x - xStar‖ = ‖g^[j] x - g^[j] xStar‖ := by rw [hfixj]
      _ ≤ ρ * ‖x - xStar‖ := hlip_x
      _ ≤ 1 * ‖x - xStar‖ := mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg _)
      _ < r := by simpa using hx
  refine ⟨r, n₀, hr_pos_all, hn₀1, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hlt : k < 2 * n₀
    · exact hbase k (Finset.mem_Ico.mpr ⟨hk, hlt⟩)
    · have hge : n₀ ≤ k - n₀ := by omega
      obtain ⟨hmap_sub, hlip_sub⟩ := ih (k - n₀) (by omega) hge
      obtain ⟨hmap_n0, hlip_n0⟩ := hbase n₀ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hkeq : k = n₀ + (k - n₀) := by omega
      refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rw [hkeq, Function.iterate_add_apply]
        exact hmap_n0 (hmap_sub hx)
      · rw [hkeq, Function.iterate_add_apply, Function.iterate_add_apply]
        calc
          ‖g^[n₀] (g^[k - n₀] x) - g^[n₀] (g^[k - n₀] y)‖
              ≤ ρ * ‖g^[k - n₀] x - g^[k - n₀] y‖ :=
                hlip_n0 _ (hmap_sub hx) _ (hmap_sub hy)
          _ ≤ ρ * (ρ * ‖x - y‖) := mul_le_mul_of_nonneg_left (hlip_sub x hx y hy) hρ0.le
          _ ≤ ρ * (1 * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg _)) hρ0.le
          _ = ρ * ‖x - y‖ := by ring

/-- **Iterate local contraction (Lemma 2.1)**: if $x^*$ is a hyperbolically attracting fixed point
of $g : E \to E$, then for every $\rho \in (0, 1)$ there exist an open ball $N = B_r(x^*)$
($r > 0$) and an integer $n_0 \ge 1$ such that for all $k \ge n_0$, $g^{[k]}$ maps $N$ into $N$,
has $x^*$ as its unique fixed point in $N$, and contracts distances on $N$ by $\rho$:
$\|g^{[k]}(x) - g^{[k]}(y)\| \le \rho \|x - y\|$ (and $< \rho \|x - y\|$ for $x \ne y$). -/
theorem exists_ball_iterate_contracting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {xStar : E} (hg : IsHyperbolicAttractorAt g xStar)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (r : ℝ) (n₀ : ℕ), 0 < r ∧ 1 ≤ n₀ ∧
      ∀ k : ℕ, n₀ ≤ k →
        MapsTo (g^[k]) (Metric.ball xStar r) (Metric.ball xStar r) ∧
        (∀ x ∈ Metric.ball xStar r, g^[k] x = x → x = xStar) ∧
        (∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
          ‖g^[k] x - g^[k] y‖ ≤ ρ * ‖x - y‖) ∧
        (∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r, x ≠ y →
          ‖g^[k] x - g^[k] y‖ < ρ * ‖x - y‖) := by
  have hfix : g xStar = xStar := hg.1
  obtain ⟨r, n₀, hr0, hn₀1, hall⟩ :=
    exists_ball_iterate_nonStrict hg (ρ := ρ / 2) (half_pos hρ0) (by linarith)
  refine ⟨r, n₀, hr0, hn₀1, fun k hk ↦ ?_⟩
  obtain ⟨hmap, hlip⟩ := hall k hk
  refine ⟨hmap, fun x hx hfix_x ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < ‖x - xStar‖ := norm_sub_pos_iff.mpr hne
    have hfixk : g^[k] xStar = xStar := Function.iterate_fixed hfix k
    have hle := hlip x hx xStar (Metric.mem_ball_self hr0)
    rw [hfix_x, hfixk] at hle
    nlinarith
  · exact le_trans (hlip x hx y hy) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
    exact lt_of_le_of_lt (hlip x hx y hy) (mul_lt_mul_of_pos_right (by linarith) hpos)

/-- Every hyperbolically attracting fixed point contains a positive-radius closed ball in its
basin of attraction. -/
theorem exists_closedBall_subset_attractorBasin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {xStar : E} (hg : IsHyperbolicAttractorAt g xStar) :
    ∃ δ > 0, Metric.closedBall xStar δ ⊆ attractorBasin g xStar := by
  obtain ⟨r, n₀, hr0, hn₀1, hcont⟩ :=
    exists_ball_iterate_contracting hg (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hfix : g xStar = xStar := hg.1
  have hcd : ContDiffAt ℝ 1 g xStar := hg.2.1
  have hrem_ball : ∀ j ∈ Finset.range n₀, ∃ rj > 0,
      MapsTo (g^[j]) (Metric.ball xStar rj) (Metric.ball xStar r) := by
    intro j _
    obtain ⟨hcj, _⟩ := contDiffAt_iterate_of_fixedPt hfix hcd j
    have hcontj : ContinuousAt (g^[j]) xStar := hcj.continuousAt
    have hfixj : g^[j] xStar = xStar := Function.iterate_fixed hfix j
    have hev : ∀ᶠ x in nhds xStar, dist (g^[j] x) xStar < r := by
      have hev0 : ∀ᶠ x in nhds xStar, dist (g^[j] x) (g^[j] xStar) < r :=
        Metric.tendsto_nhds.mp hcontj r hr0
      simpa only [hfixj] using hev0
    obtain ⟨rj, hrj0, hrj_spec⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨rj, hrj0, fun x hx ↦ Metric.mem_ball.mpr (hrj_spec (Metric.mem_ball.mp hx))⟩
  have hrange_ne : (Finset.range n₀).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₀1)⟩
  have : Nonempty (Finset.range n₀) := hrange_ne.to_subtype
  choose r_rem hr_rem0 hr_rem_map using fun j : Finset.range n₀ ↦ hrem_ball j.1 j.2
  let δ : ℝ := min (r / 2) ((Finset.univ.inf' Finset.univ_nonempty r_rem) / 2)
  have hδ0 : 0 < δ := by
    refine lt_min (half_pos hr0) (half_pos ?_)
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hr_rem0 j
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
  have hδ_lt_rem : ∀ (j : ℕ) (hj : j < n₀), δ < r_rem ⟨j, Finset.mem_range.mpr hj⟩ := by
    intro j hj
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r_rem := by
      rw [Finset.lt_inf'_iff]
      intro idx _
      exact hr_rem0 idx
    exact lt_of_le_of_lt (min_le_right _ _)
      (lt_of_lt_of_le (half_lt_self hinf_pos) (Finset.inf'_le r_rem (Finset.mem_univ _)))
  refine ⟨δ, hδ0, fun x hx ↦ ?_⟩
  have hx_ball_r : x ∈ Metric.ball xStar r :=
    Metric.closedBall_subset_ball hδ_lt_r hx
  rw [mem_attractorBasin_iff, Metric.tendsto_atTop]
  intro ε hε
  have htend_pow : Tendsto (fun q : ℕ ↦ r * (1 / 2 : ℝ) ^ q) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp htend_pow ε hε
  refine ⟨Q * n₀, fun k hk ↦ ?_⟩
  let q : ℕ := k / n₀
  let rem : ℕ := k % n₀
  have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₀1)).mpr hk
  have hrem_lt : rem < n₀ := Nat.mod_lt k (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₀1)
  have hrem_mem : g^[rem] x ∈ Metric.ball xStar r := by
    have hx_rem : x ∈ Metric.ball xStar (r_rem ⟨rem, Finset.mem_range.mpr hrem_lt⟩) :=
      Metric.closedBall_subset_ball (hδ_lt_rem rem hrem_lt) hx
    exact hr_rem_map ⟨rem, Finset.mem_range.mpr hrem_lt⟩ hx_rem
  have hq_bound : ∀ t : ℕ, ∀ y ∈ Metric.ball xStar r,
      g^[t * n₀] y ∈ Metric.ball xStar r ∧ ‖g^[t * n₀] y - xStar‖ ≤ r * (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro y hy
      have hy' : dist y xStar < r := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hy'
      simpa using ⟨hy, hy'.le⟩
    | succ t ih =>
      intro y hy
      obtain ⟨hym, hynorm⟩ := ih y hy
      obtain ⟨hmap_n0, _, hlip_n0, _⟩ := hcont n₀ le_rfl
      have hsucc : (t + 1) * n₀ = n₀ + t * n₀ := by ring
      rw [hsucc, Function.iterate_add_apply]
      refine ⟨hmap_n0 hym, ?_⟩
      have hfix_n0 : g^[n₀] xStar = xStar := Function.iterate_fixed hfix n₀
      calc
        ‖g^[n₀] (g^[t * n₀] y) - xStar‖
            = ‖g^[n₀] (g^[t * n₀] y) - g^[n₀] xStar‖ := by rw [hfix_n0]
        _ ≤ (1 / 2 : ℝ) * ‖g^[t * n₀] y - xStar‖ :=
              hlip_n0 _ hym xStar (Metric.mem_ball_self hr0)
        _ ≤ (1 / 2 : ℝ) * (r * (1 / 2 : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left hynorm (by norm_num)
        _ = r * (1 / 2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hkeq : k = q * n₀ + rem := by
    dsimp only [q, rem]
    rw [mul_comm]
    exact (Nat.div_add_mod k n₀).symm
  rw [hkeq, Function.iterate_add_apply, dist_eq_norm]
  have hq_est := (hq_bound q (g^[rem] x) hrem_mem).2
  have hQ_est : r * (1 / 2 : ℝ) ^ q < ε := by
    have h := hQ q hq_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  exact lt_of_le_of_lt hq_est hQ_est

end AttractorsAndBasins

/-! ### Remark 2.1: Null-set preimage preservation for a.e. local diffeomorphisms -/

section RemarkNullPreimage

/-- **Remark 2.1**: if $g : E \to E$ is $C^1$ on a finite-dimensional real normed space and its
Fréchet derivative $Dg(x)$ is invertible $\mu$-almost everywhere for a Haar measure $\mu$, then
$g^{-1}(N)$ has $\mu$-measure zero whenever $\mu(N) = 0$. -/
theorem measure_preimage_eq_zero_of_ae_invertibleDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → E} (hg : ContDiff ℝ 1 g)
    (hae : ∀ᵐ x ∂μ, IsUnit (fderiv ℝ g x))
    {N : Set E} (hN : μ N = 0) :
    μ (g ⁻¹' N) = 0 := by
  let U : Set E := {x : E | IsUnit (fderiv ℝ g x)}
  have hUc : μ Uᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  let ι := Fin (Module.finrank ℝ E)
  let eCoord : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  have he_emb : MeasurableEmbedding eCoord :=
    eCoord.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hmap_haar : (Measure.map eCoord μ).IsAddHaarMeasure :=
    (eCoord : E ≃+ (ι → ℝ)).isAddHaarMeasure_map μ eCoord.continuous eCoord.symm.continuous
  let K₀ : TopologicalSpace.PositiveCompacts (ι → ℝ) :=
    ⟨⟨Metric.closedBall (0 : ι → ℝ) 1, isCompact_closedBall 0 1⟩,
      by rw [interior_closedBall 0 one_ne_zero]; exact Metric.nonempty_ball.mpr zero_lt_one⟩
  have hmap_eq : Measure.map eCoord μ =
      (Measure.map eCoord μ ↑K₀) • Measure.addHaarMeasure K₀ :=
    Measure.addHaarMeasure_unique (Measure.map eCoord μ) K₀
  have hvol_eq : (volume : Measure (ι → ℝ)) =
      ((volume : Measure (ι → ℝ)) ↑K₀) • Measure.addHaarMeasure K₀ :=
    Measure.addHaarMeasure_unique (volume : Measure (ι → ℝ)) K₀
  have hc_ne0 : Measure.map eCoord μ ↑K₀ ≠ 0 :=
    ((isOpen_interior.measure_pos (Measure.map eCoord μ) K₀.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne'
  have hv_ne0 : (volume : Measure (ι → ℝ)) ↑K₀ ≠ 0 :=
    ((isOpen_interior.measure_pos (volume : Measure (ι → ℝ)) K₀.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne'
  have hμ_iff_vol : ∀ Z : Set E, μ Z = 0 ↔ (volume : Measure (ι → ℝ)) (eCoord '' Z) = 0 := by
    intro Z
    have hpre : eCoord ⁻¹' (eCoord '' Z) = Z := Set.preimage_image_eq Z eCoord.injective
    have h1 : μ Z = (Measure.map eCoord μ ↑K₀) * Measure.addHaarMeasure K₀ (eCoord '' Z) := by
      conv_lhs => rw [← hpre]
      rw [← he_emb.map_apply μ (eCoord '' Z)]
      conv_lhs => rw [hmap_eq]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : (volume : Measure (ι → ℝ)) (eCoord '' Z) =
        ((volume : Measure (ι → ℝ)) ↑K₀) * Measure.addHaarMeasure K₀ (eCoord '' Z) := by
      conv_lhs => rw [hvol_eq]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2, mul_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr (h.resolve_left hc_ne0), fun h ↦ Or.inr (h.resolve_left hv_ne0)⟩
  have hN_vol : (volume : Measure (ι → ℝ)) (eCoord '' N) = 0 := (hμ_iff_vol N).mp hN
  have hloc : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ μ (V ∩ g ⁻¹' N) = 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := hx
    let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
    have hfd : HasStrictFDerivAt g (e : E →L[ℝ] E) x := by
      have h1 : HasStrictFDerivAt g (fderiv ℝ g x) x :=
        hg.hasStrictFDerivAt one_ne_zero
      have he : (e : E →L[ℝ] E) = fderiv ℝ g x := hu
      rwa [he]
    let φ := hfd.toOpenPartialHomeomorph g
    have hx_src : x ∈ φ.source := hfd.mem_toOpenPartialHomeomorph_source
    have hgx_tgt : g x ∈ φ.target := φ.map_source hx_src
    have hsymm_fd : HasStrictFDerivAt φ.symm (e.symm : E →L[ℝ] E) (g x) :=
      hfd.to_localInverse
    obtain ⟨K, hlip_ev⟩ := hsymm_fd.exists_lipschitzOnWith
    obtain ⟨s, hs_nhds, hlip_s⟩ := hlip_ev
    obtain ⟨ε, hε0, hball_s⟩ := Metric.mem_nhds_iff.mp hs_nhds
    have hlip_on : LipschitzOnWith K φ.symm (Metric.ball (g x) ε) :=
      hlip_s.mono hball_s
    let W : Set E := Metric.ball (g x) ε ∩ φ.target
    have hW_open : IsOpen W := Metric.isOpen_ball.inter φ.open_target
    have hgx_W : g x ∈ W := ⟨Metric.mem_ball_self hε0, hgx_tgt⟩
    let V : Set E := φ.source ∩ g ⁻¹' W
    have hV_open : IsOpen V := φ.open_source.inter (hW_open.preimage hg.continuous)
    have hx_V : x ∈ V := ⟨hx_src, hgx_W⟩
    have hsub_img : V ∩ g ⁻¹' N ⊆ φ.symm '' (Metric.ball (g x) ε ∩ N) := by
      rintro z ⟨⟨hz_src, hz_W⟩, hz_N⟩
      refine ⟨g z, ⟨hz_W.1, hz_N⟩, ?_⟩
      exact φ.left_inv hz_src
    have hnull_img : μ (φ.symm '' (Metric.ball (g x) ε ∩ N)) = 0 := by
      rw [hμ_iff_vol, ← hausdorffMeasure_pi_real]
      let S₀ : Set (ι → ℝ) := eCoord '' (Metric.ball (g x) ε ∩ N)
      have hS₀_null : μH[Fintype.card ι] S₀ = 0 := by
        rw [hausdorffMeasure_pi_real]
        exact measure_mono_null (Set.image_mono Set.inter_subset_right) hN_vol
      have hlip_mid : LipschitzOnWith K φ.symm (Metric.ball (g x) ε ∩ N) :=
        hlip_on.mono Set.inter_subset_left
      have hlip_coord : LipschitzOnWith
          (‖(eCoord : E →L[ℝ] (ι → ℝ))‖₊ * (K * ‖(eCoord.symm : (ι → ℝ) →L[ℝ] E)‖₊))
          (eCoord ∘ φ.symm ∘ eCoord.symm) S₀ :=
        eCoord.lipschitzWith.comp_lipschitzOnWith
          (hlip_mid.comp eCoord.symm.lipschitzWith.lipschitzOnWith
            (by rintro _ ⟨y, hy, rfl⟩; exact ⟨by simpa using hy.1, by simpa using hy.2⟩))
      have himg_eq : eCoord '' (φ.symm '' (Metric.ball (g x) ε ∩ N)) =
          (eCoord ∘ φ.symm ∘ eCoord.symm) '' S₀ := by
        ext z
        simp [S₀, Set.mem_image]
      rw [himg_eq]
      have hle := hlip_coord.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ Fintype.card ι)
      rw [hS₀_null, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact ⟨V, hV_open, hx_V, measure_mono_null hsub_img hnull_img⟩
  choose V hV_open hx_V hV_null using fun x : U ↦ hloc x.1 x.2
  have hU_sub : U ⊆ ⋃ x : U, V x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_V ⟨x, hx⟩⟩
  obtain ⟨s, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hsplit : g ⁻¹' N ⊆ Uᶜ ∪ ⋃ x ∈ s, (V x ∩ g ⁻¹' N) := by
    intro z hz
    by_cases hzU : z ∈ U
    · right
      have hz_cov : z ∈ ⋃ x ∈ s, V x := hs_cov ▸ hU_sub hzU
      rw [Set.mem_iUnion₂] at hz_cov ⊢
      obtain ⟨x, hxs, hzV⟩ := hz_cov
      exact ⟨x, hxs, hzV, hz⟩
    · exact Or.inl hzU
  refine measure_mono_null hsplit ?_
  rw [measure_union_null_iff]
  refine ⟨hUc, (measure_biUnion_null_iff hs_cnt).mpr fun x _ ↦ hV_null x⟩

end RemarkNullPreimage

/-! ### Assumption 2.1 (`assum:uasps`) and entire attractor sequences -/

section AssumptionUASPS

/-- **Assumption 2.1 (`assum:uasps`)**: structural hypotheses on a switching system
$x[k+1] = f_{u[k]}(x[k])$ restricted to a compact invariant domain $X \subseteq E$:
(i) each mode $f_i$ is $C^1$ and almost everywhere a local diffeomorphism (invertible Fréchet
derivative $\mu$-a.e. on $X$);
(ii) each mode $f_i$ admits finitely many pairwise distinct hyperbolically attracting fixed
points $x_i^0, \ldots, x_i^{L(i)-1} \in X$;
(iii) the basins of attraction $\mathcal{B}_i^j$ exhaust $X$ up to a $\mu$-null set;
(iv) every attractor $x_i^j$ of mode $i$ lies in the basin $\mathcal{B}_k^{P(i, j, k)}$ of a
designated attractor of mode $k$. -/
structure AssumptionUASPS {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [Fintype U]
    (X : Set E) (F : U → E → E) where
  /-- Compactness of the state domain $X$. -/
  isCompact_domain : IsCompact X
  /-- Nonemptiness of the state domain $X$. -/
  nonempty_domain : X.Nonempty
  /-- Forward invariance $f_i(X) \subseteq X$ of every mode. -/
  mapsTo_domain : ∀ i : U, MapsTo (F i) X X
  /-- (i) Continuous differentiability of every mode $f_i$. -/
  contDiff : ∀ i : U, ContDiff ℝ 1 (F i)
  /-- (i) Almost-everywhere local diffeomorphism condition: $Df_i(x)$ is invertible
  $\mu$-almost everywhere on $X$. -/
  ae_invertibleDeriv : ∀ i : U, ∀ᵐ x ∂(μ.restrict X), IsUnit (fderiv ℝ (F i) x)
  /-- Number of hyperbolic attracting fixed points $L(i)$ for each mode $i$. -/
  numAttractors : U → ℕ
  /-- Every mode has at least one hyperbolic attracting fixed point. -/
  one_le_numAttractors : ∀ i : U, 1 ≤ numAttractors i
  /-- Indexed family of attracting fixed points $x_i^j \in X$. -/
  attractor : ∀ i : U, Fin (numAttractors i) → E
  /-- Each $x_i^j$ belongs to $X$. -/
  attractor_mem : ∀ (i : U) (j : Fin (numAttractors i)), attractor i j ∈ X
  /-- Distinct indices give distinct attracting fixed points. -/
  attractor_inj : ∀ i : U, Function.Injective (attractor i)
  /-- (ii) Each $x_i^j$ is a hyperbolically attracting fixed point of $f_i$. -/
  hyperbolic : ∀ (i : U) (j : Fin (numAttractors i)),
    IsHyperbolicAttractorAt (F i) (attractor i j)
  /-- (iii) The basins of attraction exhaust $X$ up to $\mu$-measure zero. -/
  basin_ae_cover : ∀ i : U,
    μ (X \ ⋃ j : Fin (numAttractors i), attractorBasin (F i) (attractor i j)) = 0
  /-- Transition index map $P(i, j, k)$ assigning each attractor $x_i^j$ to an attractor
  basin of mode $k$. -/
  transitionIdx : ∀ (i k : U), Fin (numAttractors i) → Fin (numAttractors k)
  /-- (iv) Non-degeneracy: $x_i^j \in \mathcal{B}_k^{P(i, j, k)}$ for all $i, k \in U$ and
  $j < L(i)$. -/
  attractor_mem_basin : ∀ (i k : U) (j : Fin (numAttractors i)),
    attractor i j ∈ attractorBasin (F k) (attractor k (transitionIdx i k j))

namespace AssumptionUASPS

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] [Fintype U]
  {X : Set E} {F : U → E → E}

/-- Induced compact-domain switching map $f : X \times U \to X$ defined by $f(x, i) = f_i(x)$. -/
def domainMap (h : AssumptionUASPS μ X F) (x : X) (i : U) : X :=
  ⟨F i x.1, h.mapsTo_domain i x.2⟩

/-- Definitional expansion of `AssumptionUASPS.domainMap`. -/
theorem domainMap_def (h : AssumptionUASPS μ X F) (x : X) (i : U) :
    h.domainMap x i = ⟨F i x.1, h.mapsTo_domain i x.2⟩ := rfl

@[simp, grind =]
theorem coe_domainMap (h : AssumptionUASPS μ X F) (x : X) (i : U) :
    (h.domainMap x i : E) = F i x.1 := rfl

/-- Joint continuity of `h.domainMap` when `U` carries the discrete topology. -/
theorem continuous_domainMap (h : AssumptionUASPS μ X F) [TopologicalSpace U] [DiscreteTopology U] :
    Continuous (Function.uncurry h.domainMap) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, i⟩
  have hsub : Continuous (fun p : X × U ↦ F i p.1.1) :=
    (h.contDiff i).continuous.comp continuous_subtype_val.fst'
  have hev : (fun p : X × U ↦ (h.domainMap p.1 p.2 : E)) =ᶠ[nhds (x, i)]
      fun p : X × U ↦ F i p.1.1 := by
    have hnhds : (Set.univ : Set X) ×ˢ ({i} : Set U) ∈ nhds (x, i) :=
      prod_mem_nhds Filter.univ_mem ((isOpen_discrete ({i} : Set U)).mem_nhds (Set.mem_singleton i))
    filter_upwards [hnhds] with p hp
    rcases hp with ⟨_, hi⟩
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    rfl
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hsub.continuousAt.congr_of_eventuallyEq hev)

/-- Iteration of the fiber map `fiberMap h.domainMap i` agrees on coordinates with `(F i)^[n]`. -/
@[simp]
theorem coe_fiberMap_iterate (h : AssumptionUASPS μ X F) (i : U) (n : ℕ) (x : X) :
    ((fiberMap h.domainMap i)^[n] x : E) = (F i)^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [fiberMap_apply]
    rw [coe_domainMap, ih]

/-- Nonemptiness of the subtype carrier `X` under `AssumptionUASPS`. -/
theorem nonempty_subtype (h : AssumptionUASPS μ X F) : Nonempty X :=
  h.nonempty_domain.to_subtype

/-- Compactness of the subtype carrier `X` under `AssumptionUASPS`. -/
theorem compactSpace_subtype (h : AssumptionUASPS μ X F) : CompactSpace X :=
  isCompact_iff_compactSpace.mp h.isCompact_domain

/-- An *entire attractor sequence* associated with bi-infinite input sequence `v : ℤ → U` is a
sequence `A : ∀ t : ℤ, Fin (h.numAttractors (v t))` satisfying the forward transition rule
$A[t + 1] = P(v[t], v[t + 1], A[t])$ for all $t \in \mathbb{Z}$. -/
def IsEntireAttractorSeq (h : AssumptionUASPS μ X F) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) : Prop :=
  ∀ t : ℤ, A (t + 1) = h.transitionIdx (v t) (v (t + 1)) (A t)

/-- Definitional expansion of `AssumptionUASPS.IsEntireAttractorSeq`. -/
theorem isEntireAttractorSeq_def (h : AssumptionUASPS μ X F) (v : ℤ → U)
    (A : ∀ t : ℤ, Fin (h.numAttractors (v t))) :
    h.IsEntireAttractorSeq v A =
      ∀ t : ℤ, A (t + 1) = h.transitionIdx (v t) (v (t + 1)) (A t) := rfl

@[simp, grind =]
theorem isEntireAttractorSeq_iff (h : AssumptionUASPS μ X F) (v : ℤ → U)
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t))} :
    h.IsEntireAttractorSeq v A ↔
      ∀ t : ℤ, A (t + 1) = h.transitionIdx (v t) (v (t + 1)) (A t) := Iff.rfl

/-- Forward evolution of an entire attractor sequence is uniquely determined by its value at
any starting time $t_0 \in \mathbb{Z}$. -/
theorem IsEntireAttractorSeq.eq_of_eq_at (h : AssumptionUASPS μ X F) {v : ℤ → U}
    {A₁ A₂ : ∀ t : ℤ, Fin (h.numAttractors (v t))}
    (hA₁ : h.IsEntireAttractorSeq v A₁) (hA₂ : h.IsEntireAttractorSeq v A₂)
    {t₀ t : ℤ} (heq : A₁ t₀ = A₂ t₀) (ht : t₀ ≤ t) :
    A₁ t = A₂ t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = t₀ + (n : ℤ) := ⟨(t - t₀).toNat, by omega⟩
  clear ht
  induction n with
  | zero =>
    change A₁ (t₀ + 0) = A₂ (t₀ + 0)
    have h0 : t₀ + (0 : ℤ) = t₀ := add_zero t₀
    exact Eq.rec (motive := fun s _ ↦ A₁ s = A₂ s) heq h0.symm
  | succ n ih =>
    have hidx : t₀ + ((n + 1 : ℕ) : ℤ) = (t₀ + (n : ℤ)) + 1 := by push_cast; ring
    rw [hidx, hA₁ (t₀ + (n : ℤ)), hA₂ (t₀ + (n : ℤ)), ih]

private def forwardAttractorAt (h : AssumptionUASPS μ X F) (v : ℤ → U) (t₀ : ℤ)
    (a₀ : Fin (h.numAttractors (v t₀))) : ∀ k : ℕ, Fin (h.numAttractors (v (t₀ + (k : ℤ))))
  | 0 => (add_zero t₀).symm ▸ a₀
  | k + 1 =>
      have hidx : t₀ + (k : ℤ) + 1 = t₀ + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      hidx ▸ h.transitionIdx (v (t₀ + (k : ℤ))) (v (t₀ + (k : ℤ) + 1))
        (forwardAttractorAt h v t₀ a₀ k)

private lemma val_forwardAttractorAt_succ (h : AssumptionUASPS μ X F) (v : ℤ → U) (t₀ : ℤ)
    (a₀ : Fin (h.numAttractors (v t₀))) (k : ℕ) :
    (forwardAttractorAt h v t₀ a₀ (k + 1)).1 =
      (h.transitionIdx (v (t₀ + (k : ℤ))) (v (t₀ + (k : ℤ) + 1))
        (forwardAttractorAt h v t₀ a₀ k)).1 := by
  dsimp only [forwardAttractorAt]
  generalize_proofs hidx
  have hcast : ∀ (s₁ s₂ : ℤ) (hs : s₁ = s₂) (x : Fin (h.numAttractors (v s₁))),
      (hs ▸ x).1 = x.1 := by
    intro s₁ s₂ hs x
    subst hs
    rfl
  exact hcast _ _ hidx _

private lemma transitionIdx_val_congr (h : AssumptionUASPS μ X F) {i₁ i₂ k₁ k₂ : U}
    (hi : i₁ = i₂) (hk : k₁ = k₂)
    (a₁ : Fin (h.numAttractors i₁)) (a₂ : Fin (h.numAttractors i₂)) (ha : a₁.1 = a₂.1) :
    (h.transitionIdx i₁ k₁ a₁).1 = (h.transitionIdx i₂ k₂ a₂).1 := by
  subst hi
  subst hk
  have ha' : a₁ = a₂ := Fin.ext ha
  rw [ha']

/-- Every bi-infinite input sequence `v : ℤ → U` admits at least one entire attractor sequence. -/
theorem nonempty_entireAttractorSeq (h : AssumptionUASPS μ X F) (v : ℤ → U) :
    ∃ A : ∀ t : ℤ, Fin (h.numAttractors (v t)), h.IsEntireAttractorSeq v A := by
  let Ω := ∀ t : ℤ, Fin (h.numAttractors (v t))
  have : ∀ t : ℤ, Finite (Fin (h.numAttractors (v t))) := fun _ ↦ inferInstance
  have : Nonempty Ω := ⟨fun t ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_numAttractors _)⟩⟩
  let S : ℕ → Set Ω := fun N ↦
    {A : Ω | ∀ t : ℤ, -(N : ℤ) ≤ t → A (t + 1) = h.transitionIdx (v t) (v (t + 1)) (A t)}
  have hS_closed : ∀ N : ℕ, IsClosed (S N) := fun N ↦ by
    have heq : S N = ⋂ (t : ℤ) (_ : -(N : ℤ) ≤ t),
        {A : Ω | A (t + 1) = h.transitionIdx (v t) (v (t + 1)) (A t)} := by
      ext A; simp [S]
    rw [heq]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_apply (t + 1))
      (continuous_of_discreteTopology.comp (continuous_apply t))
  have hS_ne : ∀ N : ℕ, (S N).Nonempty := fun N ↦ by
    let t₀ : ℤ := -(N : ℤ)
    let a₀ : Fin (h.numAttractors (v t₀)) :=
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_numAttractors _)⟩
    refine ⟨fun t ↦
      if ht : t₀ ≤ t then
        have hidx : t₀ + ((t - t₀).toNat : ℤ) = t := by omega
        hidx ▸ forwardAttractorAt h v t₀ a₀ (t - t₀).toNat
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_numAttractors _)⟩, ?_⟩
    intro t ht
    have ht1 : t₀ ≤ t + 1 := by omega
    apply Fin.ext
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ht1), dite_eq_left_of_eq_true (eq_true ht)]
    have hcast : ∀ (s₁ s₂ : ℤ) (hs : s₁ = s₂) (x : Fin (h.numAttractors (v s₁))),
        (hs ▸ x).1 = x.1 := by
      intro s₁ s₂ hs x
      subst hs
      rfl
    generalize_proofs hp1 hp2
    rw [hcast _ _ hp1]
    have hk1 : (t + 1 - t₀).toNat = (t - t₀).toNat + 1 := by omega
    rw [hk1, val_forwardAttractorAt_succ]
    exact transitionIdx_val_congr h (congrArg v hp2)
      (congrArg v (by omega : t₀ + ((t - t₀).toNat : ℤ) + 1 = t + 1)) _ _
      (hcast _ _ hp2 _).symm
  have hS_anti : Antitone S := fun M N hMN A hA t ht ↦ hA t (le_trans (by omega) ht)
  obtain ⟨A, hA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S (fun N ↦ hS_anti (Nat.le_succ N)) hS_ne (hS_closed 0).isCompact hS_closed
  rw [Set.mem_iInter] at hA
  refine ⟨A, fun t ↦ ?_⟩
  exact hA (-t).toNat t (by omega)

/-- Every finite family of pairwise distinct entire attractor sequences for `v` has cardinality
at most `Finset.univ.sup h.numAttractors`. -/
theorem card_le_sup_of_injective_entireAttractorSeq (h : AssumptionUASPS μ X F) {v : ℤ → U}
    {m : ℕ} {As : Fin m → ∀ t : ℤ, Fin (h.numAttractors (v t))}
    (hinj : Function.Injective As) (hAs : ∀ r : Fin m, h.IsEntireAttractorSeq v (As r)) :
    m ≤ Finset.univ.sup h.numAttractors := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  rcases eq_or_ne m 1 with rfl | hm1
  · have : Nonempty U := ⟨v 0⟩
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (Fintype.card_pos (α := U))
    exact le_trans (h.one_le_numAttractors i₀) (Finset.le_sup (Finset.mem_univ i₀))
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  have hdiff : ∀ p : P, ∃ t : ℤ, As p.1.1 t ≠ As p.1.2 t := fun p ↦
    Function.ne_iff.mp (hinj.ne p.2)
  choose t_of ht_of using hdiff
  let S : Finset ℤ := Finset.univ.image t_of
  have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hSne : S.Nonempty := ⟨t_of ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hne01⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let t₀ : ℤ := S.min' hSne
  have heval_inj : Function.Injective (fun r : Fin m ↦ As r t₀) := by
    intro r₁ r₂ heq
    by_contra hne
    let p : P := ⟨(r₁, r₂), hne⟩
    have hle : t₀ ≤ t_of p :=
      Finset.min'_le S (t_of p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    exact ht_of p (AssumptionUASPS.IsEntireAttractorSeq.eq_of_eq_at h (hAs r₁) (hAs r₂) heq hle)
  have hcard_le : m ≤ h.numAttractors (v t₀) := by
    simpa using Fintype.card_le_of_injective _ heval_inj
  exact hcard_le.trans (Finset.le_sup (Finset.mem_univ (v t₀)))

/-- If symbol `i` appears in the arbitrarily distant past of `v`, then any family of pairwise
distinct entire attractor sequences for `v` has cardinality at most `h.numAttractors i`. -/
theorem card_le_of_past_visit_of_injective_entireAttractorSeq (h : AssumptionUASPS μ X F)
    {v : ℤ → U} {i : U} (hvisit : ∀ K : ℤ, ∃ t : ℤ, t ≤ K ∧ v t = i)
    {m : ℕ} {As : Fin m → ∀ t : ℤ, Fin (h.numAttractors (v t))}
    (hinj : Function.Injective As) (hAs : ∀ r : Fin m, h.IsEntireAttractorSeq v (As r)) :
    m ≤ h.numAttractors i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  rcases eq_or_ne m 1 with rfl | hm1
  · exact h.one_le_numAttractors i
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  have hdiff : ∀ p : P, ∃ t : ℤ, As p.1.1 t ≠ As p.1.2 t := fun p ↦
    Function.ne_iff.mp (hinj.ne p.2)
  choose t_of ht_of using hdiff
  let S : Finset ℤ := Finset.univ.image t_of
  have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hSne : S.Nonempty := ⟨t_of ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hne01⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨t₀, ht₀_le, hvt₀⟩ := hvisit (S.min' hSne)
  have heval_inj : Function.Injective (fun r : Fin m ↦ As r t₀) := by
    intro r₁ r₂ heq
    by_contra hne
    let p : P := ⟨(r₁, r₂), hne⟩
    have hle : t₀ ≤ t_of p :=
      ht₀_le.trans (Finset.min'_le S (t_of p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    exact ht_of p (AssumptionUASPS.IsEntireAttractorSeq.eq_of_eq_at h (hAs r₁) (hAs r₂) heq hle)
  have hcard_le : m ≤ h.numAttractors (v t₀) := by
    simpa using Fintype.card_le_of_injective _ heval_inj
  rwa [hvt₀] at hcard_le

/-- The set of entire attractor sequences for any input `v : ℤ → U` is finite. -/
theorem finite_entireAttractorSeq (h : AssumptionUASPS μ X F) (v : ℤ → U) :
    {A : ∀ t : ℤ, Fin (h.numAttractors (v t)) | h.IsEntireAttractorSeq v A}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  let B := Finset.univ.sup h.numAttractors
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (B + 1)
  let e : S ≃ Fin (B + 1) := S.equivFinOfCardEq hS_card
  let As : Fin (B + 1) → ∀ t : ℤ, Fin (h.numAttractors (v t)) := fun r ↦ (e.symm r).1
  have hinj : Function.Injective As := fun r₁ r₂ heq ↦ e.symm.injective (Subtype.ext heq)
  have hAs : ∀ r : Fin (B + 1), h.IsEntireAttractorSeq v (As r) := fun r ↦ hS_sub (e.symm r).2
  exact Nat.not_succ_le_self B (h.card_le_sup_of_injective_entireAttractorSeq hinj hAs)

end AssumptionUASPS

end AssumptionUASPS

end Papers.arxiv_2309_04728

end
