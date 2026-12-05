module

/- Source paper attribution (adapted work):
   Adapted from: P. V. Dovbush, "Generalization of Lohwater-Pommerenke's Theorem",
   arXiv:2303.10246 (v1), https://arxiv.org/abs/2303.10246.
   Copyright (c) 2023 P. V. Dovbush, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import Papers.arxiv_2303_10246.Basic

import PaperLib.Analysis.SeveralComplexVariables.Marty
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalizations of the Lohwater–Pommerenke Normality Criterion

This module formalizes the main theorems and corollaries of P. V. Dovbush's preprint
"Generalization of Lohwater-Pommerenke's Theorem" (`arXiv:2303.10246v1`): the subsequential
rescaling dichotomy for normal holomorphic functions on bounded domains in `ℂⁿ`, the sufficient
non-normality criterion for rapidly vanishing scales, the Zalcman rescaling non-normality
criterion, the unit-ball rescaled normal-family and Zalcman-extraction components from its proof,
the sharp one-dimensional Lohwater–Pommerenke equivalence on Euclidean discs, and concrete `ℂ²`
witnesses for both normal and Zalcman rescalings.

## Main declarations

* `Papers.arxiv_2303_10246.normal_rescaling_subseq_tendsto_const_or_atTop`: repaired subsequential
  dichotomy for normal holomorphic functions on open bounded sets `Ω ⊆ ℂⁿ` under scales
  `r j / δ(p j) → 0`.
* `Papers.arxiv_2303_10246.not_isNormalOn_of_rescaling_tendstoLocallyUniformlyOn`: non-normality
  criterion when a rescaling with `r j / δ(p j) → 0` converges locally uniformly on `ℂⁿ` to a
  non-constant limit.
* `Papers.arxiv_2303_10246.not_isNormalOn_of_zalcman_rescaling`: non-normality criterion from a
  Zalcman rescaling sequence `f (z j + ρ j • ζ) → g ζ` with `z j ∈ Ω`, `ρ j = 1 / f^♯(z j)`,
  exhausting domains in `Ω`, and non-constant limit `g`.
* `Papers.arxiv_2303_10246.isNormalFamilyOn_rescaled_of_isNormalOn`: unit-ball rescalings
  `ζ ↦ f (p j + δ(p j) • ζ)` of a normal function form a normal family on `ball 0 1`.
* `Papers.arxiv_2303_10246.exists_zalcman_rescaling_of_not_isNormalFamilyOn_rescaled`: failure of
  normality of unit-ball rescalings yields a Zalcman rescaling sequence via
  `Complex.zalcman_lemma`.
* `Papers.arxiv_2303_10246.not_isNormalOn_ball_finOne_iff_exists_zalcman_rescaling`: exact
  one-dimensional Lohwater–Pommerenke equivalence characterizing non-normality of holomorphic
  functions on Euclidean discs `ball a R ⊆ ℂ`.
* `Papers.arxiv_2303_10246.normal_rescaling_finTwo_witness` and
  `Papers.arxiv_2303_10246.zalcman_rescaling_finTwo_witness`: concrete `ℂ²` non-vacuity
  witnesses for normal rescalings and Zalcman rescalings on `ball 0 1`.

## Source correspondence

In `main.tex` (`arXiv:2303.10246v1`):

* `\label{LP}` (lines 154–223):
  `Papers.arxiv_2303_10246.normal_rescaling_subseq_tendsto_const_or_atTop`.
* `\label{CLP}` (lines 227–231):
  `Papers.arxiv_2303_10246.not_isNormalOn_of_rescaling_tendstoLocallyUniformlyOn`.
* `\label{LP1}` statement (lines 94–101):
  `Papers.arxiv_2303_10246.not_isNormalOn_of_zalcman_rescaling`.
* `\label{LP1}` proof components (lines 103–150):
  `Papers.arxiv_2303_10246.isNormalFamilyOn_rescaled_of_isNormalOn` and
  `Papers.arxiv_2303_10246.exists_zalcman_rescaling_of_not_isNormalFamilyOn_rescaled`.
* Remark on Lohwater–Pommerenke [1, Theorem 1] (lines 46–49, 233–241):
  `Papers.arxiv_2303_10246.not_isNormalOn_ball_finOne_iff_exists_zalcman_rescaling`.

## Formalization Notes

* In `\label{LP}`, the source statement writes `\delta_j = dist(p_j, \Omega)` for
  `dist(p_j, \partial\Omega)` and asserts convergence of the full sequence `{f(p_j + r_j \zeta)}`
  to a constant, whereas the proof extracts a subsequence via Marty's criterion and Cantor
  diagonalization and leaves open local uniform divergence to `\infty`.
  `Papers.arxiv_2303_10246.normal_rescaling_subseq_tendsto_const_or_atTop` formalizes the sharp
  subsequential dichotomy with `Metric.infDist (p j) (frontier Ω)` on arbitrary open bounded sets
  `Ω`.
* In `\label{LP1}`, the source states the sufficiency direction (`Zalcman rescaling → non-normal`),
  while the proof establishes `IsNormalOn → IsNormalFamilyOn` for unit-ball rescalings, asserts
  the converse step at line 138 (valid on one-dimensional discs but not in general for `n ≥ 2`),
  and applies Zalcman's lemma to the non-normal unit-ball rescaled family. Both true components
  and the one-dimensional equivalence are formalized explicitly here, with redundant hypotheses
  (connectedness of `Ω`, holomorphicity and non-constancy assumptions implied by normality or
  non-constancy of `g`, `ρ j → 0`, and `g^♯(ζ) ≤ g^♯(0) = 1`) dropped for maximal generality.
-/

public section

namespace Papers.arxiv_2303_10246

open Complex Filter Metric Set
open scoped InnerProductSpace Topology

section Helpers

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨EuclideanSpace.single i 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) h
  simp [i] at h0

private lemma affine_rescaled_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p ζ : E} {δ r R : ℝ} (hr : 0 < r) (hRr : r * R ≤ δ) (hζ : ζ ∈ ball (0 : E) R) :
    p + (r : ℂ) • ζ ∈ ball p δ := by
  rw [mem_ball_zero_iff] at hζ
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  exact (mul_lt_mul_of_pos_left hζ hr).trans_le hRr

private lemma differentiableOn_rescaled_ball {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {p : EuclideanSpace ℂ (Fin n)} {δ r : ℝ} (hr : 0 < r) (hball : ball p δ ⊆ Ω)
    {R : ℝ} (hRr : r * R ≤ δ) :
    DifferentiableOn ℂ (fun ζ ↦ f (p + (r : ℂ) • ζ)) (ball (0 : EuclideanSpace ℂ (Fin n)) R) := by
  intro ζ hζ
  have hz_mem : p + (r : ℂ) • ζ ∈ Ω := hball (affine_rescaled_mem_ball hr hRr hζ)
  have hf_at : DifferentiableAt ℂ f (p + (r : ℂ) • ζ) := hf.differentiableAt (hΩ.mem_nhds hz_mem)
  have haff : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ p + (r : ℂ) • w) ζ :=
    (differentiableAt_id.const_smul (r : ℂ)).const_add p
  exact (hf_at.comp ζ haff).differentiableWithinAt

private lemma norm_inner_finOne_sq (x y : EuclideanSpace ℂ (Fin 1)) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hx : ‖x‖ = ‖x 0‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  have hy : ‖y‖ = ‖y 0‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  have hin : ⟪x, y⟫_ℂ = y 0 * starRingEnd ℂ (x 0) := by
    simp [PiLp.inner_apply]
  rw [hin, hx, hy, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]

private lemma tendsto_div_infDist_frontier_of_zalcman_domain {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : ℕ → EuclideanSpace ℂ (Fin n)} {ρ : ℕ → ℝ}
    (hz : ∀ j, z j ∈ Ω ∧ 0 < sphericalDeriv f (z j) ∧ ρ j = (sphericalDeriv f (z j))⁻¹)
    (hdom : ∀ R > 0, ∀ᶠ j in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R,
      z j + (ρ j : ℂ) • ζ ∈ Ω) :
    Tendsto (fun j ↦ ρ j / Metric.infDist (z j) (frontier Ω)) atTop (𝓝 0) := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hfr : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isBounded_nonempty ⟨z 0, (hz 0).1⟩ hbd
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦ by rw [(hz j).2.2]; exact inv_pos.mpr (hz j).2.1
  have hδ_pos : ∀ j, 0 < Metric.infDist (z j) (frontier Ω) := fun j ↦
    infDist_frontier_pos_of_mem hΩ hfr (hz j).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := 2 / ε
  have hR : 0 < R := div_pos zero_lt_two hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom R hR)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hR_le : ρ j * R ≤ Metric.infDist (z j) (frontier Ω) := by
    refine (Metric.le_infDist hfr).mpr fun x hx_fr ↦ ?_
    have hx_not_mem : x ∉ Ω := fun hxΩ ↦ hx_fr.2 (hΩ.interior_eq.symm ▸ hxΩ)
    let ζ : EuclideanSpace ℂ (Fin n) := (((ρ j)⁻¹ : ℝ) : ℂ) • (x - z j)
    have hx_eq : z j + (ρ j : ℂ) • ζ = x := by
      simp only [ζ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hρ_pos j).ne',
        Complex.ofReal_one, one_smul, add_sub_cancel]
    have hζ_not_ball : ζ ∉ ball (0 : EuclideanSpace ℂ (Fin n)) R := fun hζ ↦
      hx_not_mem (hx_eq ▸ hN j hj ζ hζ)
    rw [mem_ball_zero_iff, not_lt] at hζ_not_ball
    have hζ_norm : ‖ζ‖ = (ρ j)⁻¹ * dist (z j) x := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos j).le),
        dist_eq_norm, norm_sub_rev]
    rw [hζ_norm] at hζ_not_ball
    have hmul := mul_le_mul_of_nonneg_left hζ_not_ball (hρ_pos j).le
    rwa [← mul_assoc, mul_inv_cancel₀ (hρ_pos j).ne', one_mul] at hmul
  have hratio_le : ρ j / Metric.infDist (z j) (frontier Ω) ≤ ε / 2 := by
    rw [div_le_iff₀ (hδ_pos j)]
    calc
      ρ j = (ρ j * R) * (ε / 2) := by dsimp [R]; field_simp
      _ ≤ Metric.infDist (z j) (frontier Ω) * (ε / 2) :=
        mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = (ε / 2) * Metric.infDist (z j) (frontier Ω) := mul_comm _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hρ_pos j).le (hδ_pos j).le)]
  exact hratio_le.trans_lt (half_lt_self hε)

private lemma sub_norm_le_infDist_frontier_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] (a : E) {R : ℝ} (hR : 0 < R) (z : E) :
    R - ‖z - a‖ ≤ Metric.infDist z (frontier (ball a R)) := by
  have hfr : (frontier (ball a R)).Nonempty :=
    frontier_nonempty_of_isBounded_nonempty ⟨a, mem_ball_self hR⟩ isBounded_ball
  refine (Metric.le_infDist hfr).mpr fun x hx ↦ ?_
  have hx_sph : dist x a = R := mem_sphere.mp (frontier_ball_subset_sphere hx)
  have htri : dist x a ≤ dist x z + dist z a := dist_triangle x z a
  rw [hx_sph, dist_comm x z, dist_eq_norm z a] at htri
  linarith

end Helpers

section MainTheorems

/-- **Lohwater–Pommerenke rescaling dichotomy (repaired statement)**: for a normal holomorphic
function `f` on an open bounded set `Ω ⊆ ℂⁿ`, any sequence of points `p j ∈ Ω` and scales
`r j > 0` with `r j / infDist (p j) (frontier Ω) → 0` admits a subsequence along which
`ζ ↦ f (p (φ k) + r (φ k) • ζ)` either converges locally uniformly on `ℂⁿ` to a constant or
diverges locally uniformly on `ℂⁿ` to `∞`. -/
theorem normal_rescaling_subseq_tendsto_const_or_atTop {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsNormalOn f Ω)
    {p : ℕ → EuclideanSpace ℂ (Fin n)} (hp : ∀ j, p j ∈ Ω) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hr_lim : Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ c : ℂ, TendstoLocallyUniformlyOn (fun k ζ ↦ f (p (φ k) + (r (φ k) : ℂ) • ζ))
          (fun _ ↦ c) atTop Set.univ) ∨
        (∀ M : ℝ, ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
          ∀ᶠ k in atTop, ∀ ζ ∈ K, M ≤ ‖f (p (φ k) + (r (φ k) : ℂ) • ζ)‖)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨id, strictMono_id, Or.inl ⟨f (p 0), ?_⟩⟩
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun k ζ _ ↦ ?_).tendstoLocallyUniformlyOn
    have hconst : p (id k) + (r (id k) : ℂ) • ζ = p 0 := Subsingleton.elim _ _
    rw [hconst, dist_self]
    exact hε
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn1
    have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_nonempty ⟨p 0, hp 0⟩ hbd
    let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
    have hδ_pos : ∀ j, 0 < δ j := fun j ↦ infDist_frontier_pos_of_mem hΩ hfr (hp j)
    have hball : ∀ j, ball (p j) (δ j) ⊆ Ω := fun j ↦ ball_infDist_frontier_subset hΩ (hp j)
    obtain ⟨hf_diff, C, hC, hbound⟩ := (isNormalOn_iff).mp hf
    let F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ζ ↦ f (p j + (r j : ℂ) • ζ)
    have hr_div_ev : ∀ m : ℕ, 1 ≤ m → ∀ᶠ j in atTop, r j ≤ δ j / m := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      filter_upwards [hr_lim.eventually (gt_mem_nhds (one_div_pos.mpr hm_pos))] with j hj
      have hj' : r j / δ j ≤ 1 / (m : ℝ) := hj.le
      rw [div_le_div_iff₀ (hδ_pos j) hm_pos, one_mul] at hj'
      exact (le_div_iff₀ hm_pos).mpr hj'
    have hF_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ j in atTop,
        DifferentiableOn ℂ (F j) (ball (0 : EuclideanSpace ℂ (Fin n)) R) ∧
          ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R, sphericalDeriv (F j) ζ ≤ M := by
      intro R hR
      let m : ℕ := Nat.ceil R + 2
      have hm1 : 1 ≤ m := by omega
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hRm : R < m := by
        have hc : R ≤ Nat.ceil R := Nat.le_ceil R
        have hm_eq : (m : ℝ) = Nat.ceil R + 2 := by norm_cast
        linarith
      have hden_pos : 0 < 1 - (1 / (m : ℝ)) ^ 2 * R ^ 2 := by
        have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm_real
        have h1 : R / m < 1 := (div_lt_one hm_pos).mpr hRm
        have h0 : 0 ≤ R / m := div_nonneg hR.le hm_pos.le
        nlinarith [show (R / m) ^ 2 = (1 / (m : ℝ)) ^ 2 * R ^ 2 by ring]
      refine ⟨(Real.sqrt C / m) / (1 - (1 / (m : ℝ)) ^ 2 * R ^ 2), ?_⟩
      filter_upwards [hr_div_ev m hm1] with j hj
      have hrR : r j * R ≤ δ j :=
        (mul_le_mul_of_nonneg_right hj hR.le).trans
          ((mul_le_mul_of_nonneg_left hRm.le (div_nonneg (hδ_pos j).le
            (le_trans zero_le_one hm_real))).trans_eq
            (div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one hm_real).ne'))
      refine ⟨differentiableOn_rescaled_ball hΩ hf_diff (hr j) (hball j) hrR, fun ζ hζ ↦ ?_⟩
      have hζ_norm : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
      have hle := sphericalDeriv_rescaled_le_div_of_isNormalOn hΩ hf_diff hC hbound (hδ_pos j)
        (hr j) (hball j) hm_real hj (hζ_norm.trans hRm)
      have hden_le : 1 - (1 / (m : ℝ)) ^ 2 * R ^ 2 ≤ 1 - (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2 := by
        have hsq : ‖ζ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ζ]
        nlinarith [sq_nonneg (1 / (m : ℝ))]
      exact hle.trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
    obtain ⟨φ, hφ, hmarty⟩ := exists_subseq_marty_entire_of_eventually hF_ball
    rcases hmarty with ⟨g, hg_diff, hconv⟩ | hdiv
    · have hsph_zero : ∀ ζ : EuclideanSpace ℂ (Fin n), sphericalDeriv g ζ = 0 := fun ζ ↦ by
        refine le_antisymm ?_ (sphericalDeriv_nonneg g ζ)
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        rw [zero_add]
        let R : ℝ := ‖ζ‖ + 1
        have hF_diff_ev : ∀ᶠ k in atTop,
            DifferentiableOn ℂ (F (φ k)) (ball (0 : EuclideanSpace ℂ (Fin n)) R) :=
          hφ.tendsto_atTop.eventually ((hF_ball R (by positivity)).choose_spec.mono fun _ h ↦ h.1)
        have hsph_lim : Tendsto (fun k ↦ sphericalDeriv (F (φ k)) ζ) atTop
            (𝓝 (sphericalDeriv g ζ)) :=
          tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball hF_diff_ev
            (hconv.mono (subset_univ _)) (mem_ball_zero_iff.mpr (lt_add_one ‖ζ‖))
        let m : ℕ := Nat.ceil (max (2 * ‖ζ‖ + 2) (2 * Real.sqrt C / ε + 1))
        have hm_max := Nat.le_ceil (max (2 * ‖ζ‖ + 2) (2 * Real.sqrt C / ε + 1))
        have hm_z : 2 * ‖ζ‖ + 2 ≤ m := (le_max_left _ _).trans hm_max
        have hm_eps : 2 * Real.sqrt C / ε + 1 ≤ m := (le_max_right _ _).trans hm_max
        have hm_real : (1 : ℝ) ≤ m := by linarith [norm_nonneg ζ]
        have hm1 : 1 ≤ m := by exact_mod_cast hm_real
        have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm_real
        have hev_le : ∀ᶠ k in atTop, sphericalDeriv (F (φ k)) ζ ≤
            (Real.sqrt C / m) / (1 - (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2) := by
          filter_upwards [hφ.tendsto_atTop.eventually (hr_div_ev m hm1)] with k hk
          exact sphericalDeriv_rescaled_le_div_of_isNormalOn hΩ hf_diff hC hbound
            (hδ_pos (φ k)) (hr (φ k)) (hball (φ k)) hm_real hk (by linarith [norm_nonneg ζ])
        have hle_g := le_of_tendsto hsph_lim hev_le
        have hden_ge : (1 / 2 : ℝ) ≤ 1 - (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2 := by
          have h1 : ‖ζ‖ / m ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
          nlinarith [div_nonneg (norm_nonneg ζ) hm_pos.le,
            show (‖ζ‖ / m) ^ 2 = (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2 by ring]
        have hnum_lt : 2 * Real.sqrt C / m < ε :=
          (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hε).mp (by linarith) |>.trans_eq (mul_comm _ ε))
        have hbd_lt : (Real.sqrt C / m) / (1 - (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2) < ε := by
          calc
            (Real.sqrt C / m) / (1 - (1 / (m : ℝ)) ^ 2 * ‖ζ‖ ^ 2)
                ≤ (Real.sqrt C / m) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
            _ = 2 * Real.sqrt C / m := by ring
            _ < ε := hnum_lt
        exact hle_g.trans_lt hbd_lt
      obtain ⟨c, hc⟩ := eqOn_const_of_sphericalDeriv_eq_zero isOpen_univ convex_univ.isPreconnected
        hg_diff.differentiableOn fun ζ _ ↦ hsph_zero ζ
      exact ⟨φ, hφ, Or.inl ⟨c, hconv.congr_right fun ζ _ ↦ hc ζ (mem_univ ζ)⟩⟩
    · exact ⟨φ, hφ, Or.inr hdiv⟩

/-- **Dovbush's non-normality corollary**: if `Ω ⊆ ℂⁿ` is open and bounded, `p j ∈ Ω`, `r j > 0`
with `r j / infDist (p j) (frontier Ω) → 0`, and `f (p j + r j • ζ) → g ζ` locally uniformly on
`ℂⁿ` to a non-constant function `g`, then `f` is not normal on `Ω`. -/
theorem not_isNormalOn_of_rescaling_tendstoLocallyUniformlyOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} {p : ℕ → EuclideanSpace ℂ (Fin n)} (hp : ∀ j, p j ∈ Ω)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hr_lim : Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0))
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg_nc : ¬ ∃ c : ℂ, ∀ ζ, g ζ = c)
    (hconv : TendstoLocallyUniformlyOn (fun j ζ ↦ f (p j + (r j : ℂ) • ζ)) g atTop Set.univ) :
    ¬ IsNormalOn f Ω := by
  intro hnorm
  obtain ⟨φ, hφ, ⟨c, hconst⟩ | hdiv⟩ :=
    normal_rescaling_subseq_tendsto_const_or_atTop hΩ hbd hnorm hp hr hr_lim
  · exact hg_nc ⟨c, fun ζ ↦
      tendsto_nhds_unique ((hconv.tendsto_at (mem_univ ζ)).comp hφ.tendsto_atTop)
        (hconst.tendsto_at (mem_univ ζ))⟩
  · have hlim0 : Tendsto (fun k ↦ ‖f (p (φ k) + (r (φ k) : ℂ) • (0 : EuclideanSpace ℂ (Fin n)))‖)
        atTop (𝓝 ‖g 0‖) :=
      ((hconv.tendsto_at (mem_univ (0 : EuclideanSpace ℂ (Fin n)))).comp hφ.tendsto_atTop).norm
    have hev : ∀ᶠ k in atTop,
        ‖g 0‖ + 1 ≤ ‖f (p (φ k) + (r (φ k) : ℂ) • (0 : EuclideanSpace ℂ (Fin n)))‖ := by
      filter_upwards [hdiv (‖g 0‖ + 1) {(0 : EuclideanSpace ℂ (Fin n))} isCompact_singleton]
        with k hk
      exact hk 0 (mem_singleton 0)
    linarith [ge_of_tendsto hlim0 hev]

/-- **Generalized Lohwater–Pommerenke sufficiency theorem**: if `Ω ⊆ ℂⁿ` is open and bounded,
`z j ∈ Ω` with `0 < f^♯(z j)` and `ρ j = (f^♯(z j))⁻¹`, the rescaled discs `z j + ρ j • B(0, R)`
eventually stay inside `Ω` for every `R > 0`, and `f (z j + ρ j • ζ) → g ζ` locally uniformly on
`ℂⁿ` to a non-constant function `g`, then `f` is not normal on `Ω`. -/
theorem not_isNormalOn_of_zalcman_rescaling {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : ℕ → EuclideanSpace ℂ (Fin n)} {ρ : ℕ → ℝ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hz : ∀ j, z j ∈ Ω ∧ 0 < sphericalDeriv f (z j) ∧ ρ j = (sphericalDeriv f (z j))⁻¹)
    (hdom : ∀ R > 0, ∀ᶠ j in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R,
      z j + (ρ j : ℂ) • ζ ∈ Ω)
    (hg_nc : ¬ ∃ c : ℂ, ∀ ζ, g ζ = c)
    (hconv : TendstoLocallyUniformlyOn (fun j ζ ↦ f (z j + (ρ j : ℂ) • ζ)) g atTop Set.univ) :
    ¬ IsNormalOn f Ω := by
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦ by rw [(hz j).2.2]; exact inv_pos.mpr (hz j).2.1
  by_cases hn : n = 0
  · subst hn
    exact (hg_nc ⟨g 0, fun ζ ↦ congrArg g (Subsingleton.elim ζ 0)⟩).elim
  · exact not_isNormalOn_of_rescaling_tendstoLocallyUniformlyOn hΩ hbd (fun j ↦ (hz j).1) hρ_pos
      (tendsto_div_infDist_frontier_of_zalcman_domain (Nat.one_le_iff_ne_zero.mpr hn) hΩ hbd hz
        hdom)
      hg_nc hconv

/-- **Unit-ball rescaled normal family from normality**: when `1 ≤ n` and `f` is normal on an
open bounded set `Ω ⊆ ℂⁿ`, for any sequence `p j ∈ Ω` with `δ j = infDist (p j) (frontier Ω)`,
the rescaled family `ζ ↦ f (p j + δ j • ζ)` is a normal family on `ball 0 1`. -/
theorem isNormalFamilyOn_rescaled_of_isNormalOn {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsNormalOn f Ω)
    {p : ℕ → EuclideanSpace ℂ (Fin n)} (hp : ∀ j, p j ∈ Ω) :
    IsNormalFamilyOn
      (fun j ζ ↦ f (p j + (Metric.infDist (p j) (frontier Ω) : ℂ) • ζ))
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_nonempty ⟨p 0, hp 0⟩ hbd
  let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ infDist_frontier_pos_of_mem hΩ hfr (hp j)
  have hball : ∀ j, ball (p j) (δ j) ⊆ Ω := fun j ↦ ball_infDist_frontier_subset hΩ (hp j)
  obtain ⟨hf_diff, C, hC, hbound⟩ := (isNormalOn_iff).mp hf
  have hG_diff : ∀ j,
      DifferentiableOn ℂ (fun ζ ↦ f (p j + (δ j : ℂ) • ζ))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun j ↦
    differentiableOn_rescaled_ball hΩ hf_diff (hδ_pos j) (hball j) (by simp)
  refine isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
    (convex_ball 0 1).isPreconnected hG_diff fun K hKU hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
  obtain ⟨ζ₀, hζ₀_K, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hζ₀_norm : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp (hKU hζ₀_K)
  have hden_pos : 0 < 1 - ‖ζ₀‖ ^ 2 := by nlinarith [norm_nonneg ζ₀]
  refine ⟨Real.sqrt C / (1 - ‖ζ₀‖ ^ 2), fun j ζ hζ ↦ ?_⟩
  have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp (hKU hζ)
  have hle := sphericalDeriv_rescaled_unit_le_of_isNormalOn hΩ hf_diff hC hbound (hδ_pos j)
    (hball j) hζ_norm
  have hden_le : 1 - ‖ζ₀‖ ^ 2 ≤ 1 - ‖ζ‖ ^ 2 := by
    have h1 : ‖ζ‖ ≤ ‖ζ₀‖ := hmax hζ
    nlinarith [norm_nonneg ζ]
  exact hle.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg C) hden_pos hden_le)

/-- **Zalcman rescaling extraction from a non-normal unit-ball rescaled family**: when `1 ≤ n`,
`Ω ⊆ ℂⁿ` is open and bounded, `f` is holomorphic on `Ω`, `p j ∈ Ω`, and the unit-ball rescaled
family `ζ ↦ f (p j + infDist (p j) (frontier Ω) • ζ)` is not normal on `ball 0 1`, Zalcman's
lemma yields `z k ∈ Ω`, `ρ k = (f^♯(z k))⁻¹ → 0`, and a non-constant entire limit `g` satisfying
all the hypotheses of `Papers.arxiv_2303_10246.not_isNormalOn_of_zalcman_rescaling`. -/
theorem exists_zalcman_rescaling_of_not_isNormalFamilyOn_rescaled {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {p : ℕ → EuclideanSpace ℂ (Fin n)} (hp : ∀ j, p j ∈ Ω)
    (hnot : ¬ IsNormalFamilyOn
      (fun j ζ ↦ f (p j + (Metric.infDist (p j) (frontier Ω) : ℂ) • ζ))
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    ∃ (z : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
      (∀ k, z k ∈ Ω ∧ 0 < sphericalDeriv f (z k) ∧ ρ k = (sphericalDeriv f (z k))⁻¹) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ R > 0, ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R,
        z k + (ρ k : ℂ) • ζ ∈ Ω) ∧
      Differentiable ℂ g ∧
      ¬ (∃ c : ℂ, ∀ ζ, g ζ = c) ∧
      TendstoLocallyUniformlyOn (fun k ζ ↦ f (z k + (ρ k : ℂ) • ζ)) g atTop Set.univ ∧
      (∀ ζ, sphericalDeriv g ζ ≤ sphericalDeriv g 0) ∧
      sphericalDeriv g 0 = 1 := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_nonempty ⟨p 0, hp 0⟩ hbd
  let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ infDist_frontier_pos_of_mem hΩ hfr (hp j)
  have hball : ∀ j, ball (p j) (δ j) ⊆ Ω := fun j ↦ ball_infDist_frontier_subset hΩ (hp j)
  let G : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ζ ↦ f (p j + (δ j : ℂ) • ζ)
  have hG_diff : ∀ j, DifferentiableOn ℂ (G j) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun j ↦
    differentiableOn_rescaled_ball hΩ hf (hδ_pos j) (hball j) (by simp)
  obtain ⟨ζ₀, φ, ζ, ρ_ζ, g, _, hφ, hζ_spec, _, hρ_ζ_lim, hdom_ζ, hg_diff, hg_nc,
    hconv_ζ, hsph_le, hsph0⟩ :=
    zalcman_lemma isOpen_ball (convex_ball (0 : EuclideanSpace ℂ (Fin n)) 1).isPreconnected
      hG_diff hnot
  let z : ℕ → EuclideanSpace ℂ (Fin n) := fun k ↦ p (φ k) + (δ (φ k) : ℂ) • ζ k
  let ρ : ℕ → ℝ := fun k ↦ δ (φ k) * ρ_ζ k
  have hz_mem : ∀ k, z k ∈ Ω := fun k ↦
    hball (φ k) (affine_rescaled_mem_ball (hδ_pos (φ k)) (by simp) (hζ_spec k).1)
  have hz_spec : ∀ k,
      z k ∈ Ω ∧ 0 < sphericalDeriv f (z k) ∧ ρ k = (sphericalDeriv f (z k))⁻¹ := by
    intro k
    have hf_at := hf.differentiableAt (hΩ.mem_nhds (hz_mem k))
    have hnorm_δ : ‖(δ (φ k) : ℂ)‖ = δ (φ k) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos (φ k)).le]
    have hcomp : sphericalDeriv (G (φ k)) (ζ k) = δ (φ k) * sphericalDeriv f (z k) := by
      have h := sphericalDeriv_comp_affine (δ (φ k) : ℂ) hf_at
      rwa [hnorm_δ] at h
    have hsph_pos : 0 < sphericalDeriv f (z k) :=
      (mul_pos_iff_of_pos_left (hδ_pos (φ k))).mp (hcomp ▸ (hζ_spec k).2.1)
    have hρ_eq : ρ k = (sphericalDeriv f (z k))⁻¹ := by
      dsimp only [ρ]
      rw [(hζ_spec k).2.2, hcomp]
      field_simp [(hδ_pos (φ k)).ne', hsph_pos.ne']
    exact ⟨hz_mem k, hsph_pos, hρ_eq⟩
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
    obtain ⟨x₀, hx₀⟩ := hfr
    have hx₀_cl := closure_minimal hB isClosed_closedBall (frontier_subset_closure hx₀)
    have hδ_bd : ∀ j, δ j ≤ 2 * B := fun j ↦ by
      have h1 : δ j ≤ dist (p j) x₀ := Metric.infDist_le_dist_of_mem hx₀
      have h2 : dist (p j) 0 ≤ B := mem_closedBall.mp (hB (hp j))
      have h3 : dist x₀ 0 ≤ B := mem_closedBall.mp hx₀_cl
      linarith [dist_triangle (p j) 0 x₀, dist_comm 0 x₀]
    have hρ_ζ_nn : ∀ k, 0 ≤ ρ_ζ k := fun k ↦ by
      rw [(hζ_spec k).2.2]; exact inv_nonneg.mpr (hζ_spec k).2.1.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hρ_ζ_lim) (fun k ↦ mul_nonneg (hδ_pos (φ k)).le
        (hρ_ζ_nn k)) (fun k ↦ mul_le_mul_of_nonneg_right (hδ_bd (φ k)) (hρ_ζ_nn k))
  have hres_eq : ∀ k (w : EuclideanSpace ℂ (Fin n)),
      z k + (ρ k : ℂ) • w = p (φ k) + (δ (φ k) : ℂ) • (ζ k + (ρ_ζ k : ℂ) • w) := fun k w ↦ by
    dsimp only [z, ρ]; rw [Complex.ofReal_mul, ← smul_smul, smul_add, add_assoc]
  have hdom : ∀ R > 0, ∀ᶠ k in atTop,
      ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R, z k + (ρ k : ℂ) • w ∈ Ω := by
    intro R hR
    filter_upwards [hdom_ζ R hR] with k hk w hw
    rw [hres_eq k w]
    exact hball (φ k) (affine_rescaled_mem_ball (hδ_pos (φ k)) (by simp) (hk w hw))
  have hconv : TendstoLocallyUniformlyOn (fun k w ↦ f (z k + (ρ k : ℂ) • w)) g atTop Set.univ :=
    hconv_ζ.congr fun k w _ ↦ congrArg f (hres_eq k w).symm
  exact ⟨z, ρ, g, hz_spec, hρ_lim, hdom, hg_diff, hg_nc, hconv, hsph_le, hsph0⟩

/-- **Sharp one-dimensional Lohwater–Pommerenke equivalence**: on any Euclidean disc
`Ω = ball (a : EuclideanSpace ℂ (Fin 1)) R` (`0 < R`), a holomorphic function `f` fails to be
normal on `Ω` if and only if it admits a Zalcman rescaling sequence converging locally uniformly on
`ℂ` to a non-constant entire function `g` with `g^♯(ζ) ≤ g^♯(0) = 1`. -/
theorem not_isNormalOn_ball_finOne_iff_exists_zalcman_rescaling
    {a : EuclideanSpace ℂ (Fin 1)} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℂ (Fin 1) → ℂ} (hf : DifferentiableOn ℂ f (ball a R)) :
    ¬ IsNormalOn f (ball a R) ↔
      ∃ (z : ℕ → EuclideanSpace ℂ (Fin 1)) (ρ : ℕ → ℝ) (g : EuclideanSpace ℂ (Fin 1) → ℂ),
        (∀ j, z j ∈ ball a R ∧ 0 < sphericalDeriv f (z j) ∧
          ρ j = (sphericalDeriv f (z j))⁻¹) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        (∀ r > 0, ∀ᶠ j in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) r,
          z j + (ρ j : ℂ) • ζ ∈ ball a R) ∧
        Differentiable ℂ g ∧
        ¬ (∃ c : ℂ, ∀ ζ, g ζ = c) ∧
        TendstoLocallyUniformlyOn (fun j ζ ↦ f (z j + (ρ j : ℂ) • ζ)) g atTop Set.univ ∧
        (∀ ζ, sphericalDeriv g ζ ≤ sphericalDeriv g 0) ∧
        sphericalDeriv g 0 = 1 := by
  constructor
  · intro hnot
    have hunb : ∀ M : ℝ, ∃ p ∈ ball a R, M ≤ (R - ‖p - a‖) * sphericalDeriv f p := by
      by_contra hnone
      push Not at hnone
      obtain ⟨M, hM⟩ := hnone
      let B : ℝ := 2 * max M 1
      have hB_pos : 0 < B := by positivity
      apply hnot
      rw [isNormalOn_iff_spherical_ineq isOpen_ball hf]
      refine ⟨B ^ 2, by positivity, fun z hz v ↦ ?_⟩
      have hsph_le : (R - ‖z - a‖) * sphericalDeriv f z ≤ max M 1 :=
        (hM z hz).le.trans (le_max_left M 1)
      have hz_norm : ‖z - a‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      have hsub_pos : 0 < R - ‖z - a‖ := sub_pos.mpr hz_norm
      have hden_pos : 0 < R ^ 2 - ‖z - a‖ ^ 2 := by nlinarith [norm_nonneg (z - a)]
      have hden_le : R ^ 2 - ‖z - a‖ ^ 2 ≤ 2 * R * (R - ‖z - a‖) := by
        nlinarith [norm_nonneg (z - a)]
      have hk : kobayashiMetric (ball a R) z v = R * ‖v‖ / (R ^ 2 - ‖z - a‖ ^ 2) := by
        rw [kobayashiMetric_ball hR hz v, norm_inner_finOne_sq]
        have hsq : (R ^ 2 - ‖z - a‖ ^ 2) * ‖v‖ ^ 2 + ‖z - a‖ ^ 2 * ‖v‖ ^ 2 =
            (R * ‖v‖) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (mul_nonneg hR.le (norm_nonneg v))]
      have hk_ge : ‖v‖ / (2 * (R - ‖z - a‖)) ≤ kobayashiMetric (ball a R) z v := by
        rw [hk, show ‖v‖ / (2 * (R - ‖z - a‖)) = R * ‖v‖ / (2 * R * (R - ‖z - a‖)) by
          field_simp [hR.ne']]
        exact div_le_div_of_nonneg_left (mul_nonneg hR.le (norm_nonneg v)) hden_pos hden_le
      have hfd : ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) ≤ sphericalDeriv f z * ‖v‖ := by
        rw [sphericalDeriv_def, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ((fderiv ℂ f z).le_opNorm v) (by positivity)
      have hcomb : sphericalDeriv f z * ‖v‖ ≤ B * (‖v‖ / (2 * (R - ‖z - a‖))) := by
        have hsph_div := (le_div_iff₀' hsub_pos).mpr hsph_le
        calc
          sphericalDeriv f z * ‖v‖ ≤ (max M 1 / (R - ‖z - a‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hsph_div (norm_nonneg v)
          _ = B * (‖v‖ / (2 * (R - ‖z - a‖))) := by dsimp only [B]; field_simp [hsub_pos.ne']
      rw [Real.sqrt_sq hB_pos.le]
      exact hfd.trans (hcomb.trans (mul_le_mul_of_nonneg_left hk_ge hB_pos.le))
    choose p hp_mem hp_bd using fun j : ℕ ↦ hunb ((j : ℝ) + 1)
    have hfr : (frontier (ball a R)).Nonempty :=
      frontier_nonempty_of_isBounded_nonempty ⟨a, mem_ball_self hR⟩ isBounded_ball
    let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier (ball a R))
    have hδ_pos : ∀ j, 0 < δ j := fun j ↦
      infDist_frontier_pos_of_mem isOpen_ball hfr (hp_mem j)
    have hδ_ge : ∀ j, R - ‖p j - a‖ ≤ δ j := fun j ↦
      sub_norm_le_infDist_frontier_ball a hR (p j)
    have hball : ∀ j, ball (p j) (δ j) ⊆ ball a R := fun j ↦
      ball_infDist_frontier_subset isOpen_ball (hp_mem j)
    let G : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ := fun j ζ ↦ f (p j + (δ j : ℂ) • ζ)
    have hG_diff : ∀ j,
        DifferentiableOn ℂ (G j) (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) := fun j ↦
      differentiableOn_rescaled_ball isOpen_ball hf (hδ_pos j) (hball j) (by simp)
    have hnot_G : ¬ IsNormalFamilyOn G (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) := by
      intro hnorm_G
      obtain ⟨B, hB⟩ := bounded_sphericalDeriv_of_isNormalFamilyOn isOpen_ball hG_diff hnorm_G
        {(0 : EuclideanSpace ℂ (Fin 1))} (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))
        isCompact_singleton
      obtain ⟨j, hj⟩ := exists_nat_gt B
      have hf_at : DifferentiableAt ℂ f (p j + (δ j : ℂ) • (0 : EuclideanSpace ℂ (Fin 1))) := by
        simpa using hf.differentiableAt (isOpen_ball.mem_nhds (hp_mem j))
      have hcomp := sphericalDeriv_comp_affine (δ j : ℂ) hf_at
      have hnorm_δ : ‖(δ j : ℂ)‖ = δ j := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos j).le]
      simp only [smul_zero, add_zero, hnorm_δ] at hcomp
      have hle_j : (j : ℝ) + 1 ≤ sphericalDeriv (G j) 0 := by
        calc
          (j : ℝ) + 1 ≤ (R - ‖p j - a‖) * sphericalDeriv f (p j) := hp_bd j
          _ ≤ δ j * sphericalDeriv f (p j) :=
            mul_le_mul_of_nonneg_right (hδ_ge j) (sphericalDeriv_nonneg f (p j))
          _ = sphericalDeriv (G j) 0 := hcomp.symm
      linarith [hB j 0 (mem_singleton 0)]
    exact exists_zalcman_rescaling_of_not_isNormalFamilyOn_rescaled (by norm_num) isOpen_ball
      isBounded_ball hf hp_mem hnot_G
  · rintro ⟨z, ρ, g, hz, -, hdom, -, hg_nc, hconv, -, -⟩
    exact not_isNormalOn_of_zalcman_rescaling isOpen_ball isBounded_ball hz hdom hg_nc hconv

end MainTheorems

/-! ### Concrete non-vacuity witnesses in `ℂ²` -/

section Witnesses

/-- **Concrete `ℂ²` witness for normal rescalings**: on the open unit ball `Ω = ball 0 1 ⊆ ℂ²`,
`f z = z 0` is normal, `p j = 0 ∈ Ω`, and `r j = (j + 2)⁻¹` satisfies
`r j / infDist (p j) (frontier Ω) → 0`. -/
theorem normal_rescaling_finTwo_witness :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
    let p : ℕ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ 0
    let r : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2)⁻¹
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ IsNormalOn f Ω ∧
      (∀ j, p j ∈ Ω) ∧ (∀ j, 0 < r j) ∧
      Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
  let p : ℕ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ 0
  let r : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2)⁻¹
  have hδ : 1 ≤ Metric.infDist (0 : EuclideanSpace ℂ (Fin 2)) (frontier Ω) := by
    simpa [Ω] using sub_norm_le_infDist_frontier_ball (0 : EuclideanSpace ℂ (Fin 2)) zero_lt_one 0
  have hr_nn : ∀ j, 0 ≤ r j := fun _ ↦ by positivity
  have hr_lim : Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun j ↦ div_nonneg (hr_nn j) Metric.infDist_nonneg)
      (fun j ↦ by simpa [p] using div_le_div_of_nonneg_left (hr_nn j) zero_lt_one hδ)
  exact ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isConnected
    ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, isNormalOn_finTwo_proj_zero.2.2,
    fun _ ↦ mem_ball_self zero_lt_one, fun _ ↦ by positivity, hr_lim⟩

private lemma opNorm_proj_zero_finTwo :
    ‖(EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · simpa using PiLp.norm_apply_le v 0
  · have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    have hle := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    simpa [he] using hle

private lemma hasFDerivAt_witnessExpFun {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (((1 - w 0) ^ 2)⁻¹))
      (((2 / (1 - z 0) ^ 3) * Complex.exp (((1 - z 0) ^ 2)⁻¹)) •
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) z := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
  let u : ℂ := 1 - z 0
  have hu : u ≠ 0 := fun h ↦ by
    have h1 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    rw [(sub_eq_zero.mp h).symm, norm_one] at h1
    exact lt_irrefl 1 h1
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ 1 - w 0) (-L) z := by
    have h := (hasFDerivAt_const (1 : ℂ) z).sub L.hasFDerivAt
    rwa [zero_sub] at h
  have hsq : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * u) u := by
    have h : HasDerivAt (fun x : ℂ ↦ x * x) (1 * u + u * 1) u :=
      (hasDerivAt_id u).mul (hasDerivAt_id u)
    simpa [sq, two_mul] using h
  have hinv : HasDerivAt (fun x : ℂ ↦ (x ^ 2)⁻¹) (-((u ^ 2) ^ 2)⁻¹ * (2 * u)) u :=
    HasDerivAt.comp (h := fun x : ℂ ↦ x ^ 2) u (hasDerivAt_inv (pow_ne_zero 2 hu)) hsq
  have hexp : HasDerivAt (fun x : ℂ ↦ Complex.exp ((x ^ 2)⁻¹))
      (Complex.exp ((u ^ 2)⁻¹) * (-((u ^ 2) ^ 2)⁻¹ * (2 * u))) u :=
    HasDerivAt.comp (h := fun x : ℂ ↦ (x ^ 2)⁻¹) u (Complex.hasDerivAt_exp ((u ^ 2)⁻¹)) hinv
  have hcomp := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℂ ↦ Complex.exp ((x ^ 2)⁻¹)) z hexp hsub
  have hsc : (Complex.exp ((u ^ 2)⁻¹) * (-((u ^ 2) ^ 2)⁻¹ * (2 * u))) • (-L) =
      ((2 / u ^ 3) * Complex.exp ((u ^ 2)⁻¹)) • L := by
    rw [smul_neg, ← neg_smul]; congr 1; field_simp [hu]
  exact hsc ▸ hcomp

private noncomputable abbrev witnessPt (j : ℕ) : EuclideanSpace ℂ (Fin 2) :=
  (((1 - ((j : ℝ) + 2)⁻¹ : ℝ) : ℂ) - (((j : ℝ) + 2)⁻¹ : ℂ) * Complex.I) •
    EuclideanSpace.single (0 : Fin 2) 1

private lemma witnessPt_bounds (j : ℕ) :
    ‖witnessPt j‖ ≤ 1 - ((j : ℝ) + 2)⁻¹ / 2 ∧
      ‖Complex.exp (((1 - witnessPt j 0) ^ 2)⁻¹)‖ = 1 ∧
      ‖1 - witnessPt j 0‖ ≤ 2 * ((j : ℝ) + 2)⁻¹ ∧
      0 < ‖1 - witnessPt j 0‖ := by
  let t : ℝ := ((j : ℝ) + 2)⁻¹
  have ht_pos : 0 < t := by positivity
  have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht_le : t ≤ 1 / 2 := (inv_anti₀ (by norm_num) hj2).trans_eq (by norm_num)
  let w : ℂ := ((1 - t : ℝ) : ℂ) - (t : ℂ) * Complex.I
  have hw_eq : witnessPt j = w • EuclideanSpace.single (0 : Fin 2) 1 := by
    simp [witnessPt, w, t]
  have hw_sq : ‖w‖ ^ 2 = 1 - 2 * t + 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
  have hp_norm : ‖witnessPt j‖ ≤ 1 - t / 2 := by
    have hp_eq : ‖witnessPt j‖ = ‖w‖ := by rw [hw_eq, norm_smul]; simp
    rw [hp_eq]
    exact (abs_le_of_sq_le_sq' (by rw [hw_sq]; nlinarith) (by linarith)).2
  have hp0 : 1 - witnessPt j 0 = (t : ℂ) * (1 + Complex.I) := by rw [hw_eq]; simp [w]; ring
  have hsq_eq : (1 - witnessPt j 0) ^ 2 = ((2 * t ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [hp0, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring_nf
    rw [Complex.I_sq]; ring
  have hexp_norm : ‖Complex.exp (((1 - witnessPt j 0) ^ 2)⁻¹)‖ = 1 := by
    rw [Complex.norm_exp, hsq_eq, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_neg, mul_one, sub_zero, neg_zero, Real.exp_zero]
  have hnorm_p0 : ‖1 - witnessPt j 0‖ = t * ‖(1 : ℂ) + Complex.I‖ := by
    rw [hp0, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hI_le : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le (1 : ℂ) Complex.I).trans_eq (by norm_num)
  have hI_pos : 0 < ‖(1 : ℂ) + Complex.I‖ := norm_pos_iff.mpr (by norm_num [Complex.ext_iff])
  exact ⟨hp_norm, hexp_norm, by rw [hnorm_p0]; nlinarith,
    by rw [hnorm_p0]; exact mul_pos ht_pos hI_pos⟩

/-- **Concrete `ℂ²` witness for Zalcman rescalings and non-normality**: on the open unit ball
`Ω = ball 0 1 ⊆ ℂ²`, `f z = exp ((1 - z 0)⁻²)` is holomorphic on `Ω`, its unit-ball rescalings
along `p j = ((1 - (j + 2)⁻¹) - (j + 2)⁻¹ i) • e₀` fail to form a normal family, it admits a
Zalcman rescaling sequence `(z, ρ, g)` with `ρ k / infDist (z k) (frontier Ω) → 0`, and `f` is
not normal on `Ω`. -/
theorem zalcman_rescaling_finTwo_witness :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (((1 - z 0) ^ 2)⁻¹)
    let p : ℕ → EuclideanSpace ℂ (Fin 2) := fun j ↦
      (((1 - ((j : ℝ) + 2)⁻¹ : ℝ) : ℂ) - (((j : ℝ) + 2)⁻¹ : ℂ) * Complex.I) •
        EuclideanSpace.single (0 : Fin 2) 1
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ DifferentiableOn ℂ f Ω ∧
      (∀ j, p j ∈ Ω) ∧
      ¬ IsNormalFamilyOn (fun j ζ ↦ f (p j + (Metric.infDist (p j) (frontier Ω) : ℂ) • ζ))
        (ball 0 1) ∧
      ∃ (z : ℕ → EuclideanSpace ℂ (Fin 2)) (ρ : ℕ → ℝ) (g : EuclideanSpace ℂ (Fin 2) → ℂ),
        (∀ k, z k ∈ Ω ∧ 0 < sphericalDeriv f (z k) ∧ ρ k = (sphericalDeriv f (z k))⁻¹) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ρ k / Metric.infDist (z k) (frontier Ω)) atTop (𝓝 0) ∧
        (∀ R > 0, ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R,
          z k + (ρ k : ℂ) • ζ ∈ Ω) ∧
        Differentiable ℂ g ∧
        ¬ (∃ c : ℂ, ∀ ζ, g ζ = c) ∧
        TendstoLocallyUniformlyOn (fun k ζ ↦ f (z k + (ρ k : ℂ) • ζ)) g atTop Set.univ ∧
        (∀ ζ, sphericalDeriv g ζ ≤ sphericalDeriv g 0) ∧
        sphericalDeriv g 0 = 1 ∧
        ¬ IsNormalOn f Ω := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (((1 - z 0) ^ 2)⁻¹)
  let p : ℕ → EuclideanSpace ℂ (Fin 2) := witnessPt
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (hasFDerivAt_witnessExpFun hz).differentiableAt.differentiableWithinAt
  have hp_mem : ∀ j, p j ∈ Ω := fun j ↦ mem_ball_zero_iff.mpr <| by
    have hp_le : ‖p j‖ ≤ 1 - ((j : ℝ) + 2)⁻¹ / 2 := (witnessPt_bounds j).1
    have ht : (0 : ℝ) < ((j : ℝ) + 2)⁻¹ := by positivity
    linarith
  let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
  have hfr : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isBounded_nonempty ⟨0, mem_ball_self zero_lt_one⟩ isBounded_ball
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ infDist_frontier_pos_of_mem isOpen_ball hfr (hp_mem j)
  have hball : ∀ j, ball (p j) (δ j) ⊆ Ω :=
    fun j ↦ ball_infDist_frontier_subset isOpen_ball (hp_mem j)
  let G : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun j ζ ↦ f (p j + (δ j : ℂ) • ζ)
  have hG_diff : ∀ j, DifferentiableOn ℂ (G j) (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := fun j ↦
    differentiableOn_rescaled_ball isOpen_ball hf_diff (hδ_pos j) (hball j) (by simp)
  have hnot_G : ¬ IsNormalFamilyOn G (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    intro hnorm_G
    obtain ⟨B, hB⟩ := bounded_sphericalDeriv_of_isNormalFamilyOn isOpen_ball hG_diff hnorm_G
      {(0 : EuclideanSpace ℂ (Fin 2))} (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))
      isCompact_singleton
    obtain ⟨j, hj⟩ := exists_nat_gt (16 * B)
    let t : ℝ := ((j : ℝ) + 2)⁻¹
    have ht_pos : 0 < t := by positivity
    obtain ⟨hp_le, hexp1, hsub_le, hsub_pos⟩ := witnessPt_bounds j
    change ‖p j‖ ≤ 1 - t / 2 at hp_le
    change ‖f (p j)‖ = 1 at hexp1
    change ‖1 - p j 0‖ ≤ 2 * t at hsub_le
    change 0 < ‖1 - p j 0‖ at hsub_pos
    have hδ_ge : t / 2 ≤ δ j := by
      have h1 := sub_norm_le_infDist_frontier_ball (0 : EuclideanSpace ℂ (Fin 2)) zero_lt_one (p j)
      rw [sub_zero] at h1
      linarith
    have hsph_f : sphericalDeriv f (p j) = (‖1 - p j 0‖ ^ 3)⁻¹ := by
      rw [sphericalDeriv_def, (hasFDerivAt_witnessExpFun (hp_mem j)).fderiv, norm_smul,
        opNorm_proj_zero_finTwo, mul_one, norm_mul, norm_div, Complex.norm_ofNat, norm_pow]
      change ((2 / ‖1 - p j 0‖ ^ 3) * ‖f (p j)‖) / (1 + ‖f (p j)‖ ^ 2) = _
      rw [hexp1]; ring
    have hsph_ge : (8 * t ^ 3)⁻¹ ≤ sphericalDeriv f (p j) := by
      rw [hsph_f]
      exact inv_anti₀ (by positivity)
        ((pow_le_pow_left₀ hsub_pos.le hsub_le 3).trans_eq (by ring))
    have hcomp : sphericalDeriv (G j) 0 = δ j * sphericalDeriv f (p j) := by
      have hf_at : DifferentiableAt ℂ f (p j + (δ j : ℂ) • (0 : EuclideanSpace ℂ (Fin 2))) := by
        simpa using hf_diff.differentiableAt (isOpen_ball.mem_nhds (hp_mem j))
      have h := sphericalDeriv_comp_affine (δ j : ℂ) hf_at
      have hnorm_δ : ‖(δ j : ℂ)‖ = δ j := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos j).le]
      rwa [smul_zero, add_zero, hnorm_δ] at h
    have hG0_ge : ((j : ℝ) + 2) ^ 2 / 16 ≤ sphericalDeriv (G j) 0 := by
      rw [hcomp, show ((j : ℝ) + 2) ^ 2 / 16 = (t / 2) * (8 * t ^ 3)⁻¹ by
        dsimp [t]; field_simp; ring]
      exact mul_le_mul hδ_ge hsph_ge (by positivity) (hδ_pos j).le
    have hj_le : (j : ℝ) / 16 ≤ ((j : ℝ) + 2) ^ 2 / 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [hB j 0 (mem_singleton 0)]
  obtain ⟨z, ρ, g, hz, hρ_lim, hdom, hg_diff, hg_nc, hconv, hsph_le, hsph0⟩ :=
    exists_zalcman_rescaling_of_not_isNormalFamilyOn_rescaled (by norm_num) isOpen_ball
      isBounded_ball hf_diff hp_mem hnot_G
  exact ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isConnected
    ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, hf_diff, hp_mem, hnot_G,
    z, ρ, g, hz, hρ_lim,
    tendsto_div_infDist_frontier_of_zalcman_domain (by norm_num) isOpen_ball isBounded_ball hz hdom,
    hdom, hg_diff, hg_nc, hconv, hsph_le, hsph0,
    not_isNormalOn_of_zalcman_rescaling isOpen_ball isBounded_ball hz hdom hg_nc hconv⟩

end Witnesses

end Papers.arxiv_2303_10246
