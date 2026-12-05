module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. T. Aliev, U. A. Rozikov, "Dynamical systems of Möbius transformation: real, p-adic and
complex variables", arXiv:2304.04001, https://arxiv.org/abs/2304.04001. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_04001.PadicSiegelBasin

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Complex p-adic Dynamics of the Möbius Transformation

Dynamics of the three-parameter Möbius transformation `x ↦ (x + a) / (b * x + c)` (`b ≠ 0`,
`c ≠ a * b`) over the field `ℂ_[p]` of `p`-adic complex numbers (`PadicComplex p`), covering
parabolic `D = 0` radial analysis, two-fixed-point radial reduction via `φ_{α,β}`, periodic
points, and the repaired dynamical classification on the non-periodic locus `𝕂^{(p)}`.

Definitions (`mobiusAttractorBasin`, `IsMobiusSiegelDisk`, `maxMobiusSiegelDisk`, `psiAlpha`,
`phiAlphaBeta`, `mobiusPadicSetKq`, `mobiusPadicSetK`) and Section 4.1 theorems are imported from
`Papers.arxiv_2304_04001.PadicSiegelBasin` (`Papers/arxiv_2304_04001/PadicSiegelBasin.lean`).

## Main declarations

* `Papers.arxiv_2304_04001.norm_deriv_mobiusFun_at_unique_fixedPt_eq_one`,
  `Papers.arxiv_2304_04001.parabolic_radius_eq_one_add_eps_c`,
  `Papers.arxiv_2304_04001.norm_mobiusFun_sub_unique_fixedPt_eq_psiAlpha`,
  `Papers.arxiv_2304_04001.fix_psiAlpha_eq`,
  `Papers.arxiv_2304_04001.maxMobiusSiegelDisk_unique_fixedPt`,
  `Papers.arxiv_2304_04001.t1_witness_padic`: parabolic `D = 0` radial analysis, Siegel disk
  characterization, and non-vacuity witness over `ℂ_[3]`.
* `Papers.arxiv_2304_04001.norm_mobiusFun_sub_fixed_eq_phiAlphaBeta`,
  `Papers.arxiv_2304_04001.fix_phiAlphaBeta_eq`,
  `Papers.arxiv_2304_04001.tendsto_iterate_phiAlphaBeta_of_lt`,
  `Papers.arxiv_2304_04001.tendsto_iterate_phiAlphaBeta_of_gt`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_padic_of_alpha_lt_beta`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_padic_of_alpha2_lt_beta2`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_padic_of_beta_lt_alpha`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_padic_of_beta2_lt_alpha2`,
  `Papers.arxiv_2304_04001.exists_limit_mem_sphere_of_beta_lt_alpha`: two-fixed-point radial
  reduction and basin convergence results (repaired).
* `Papers.arxiv_2304_04001.mobiusPadicPeriodicPts_eq_fixedPts_of_notMem_setKq`,
  `Papers.arxiv_2304_04001.mobiusPadicPeriodicPts_sdiff_fixedPts_eq_empty_of_notMem_setKq`,
  `Papers.arxiv_2304_04001.mobiusPadicPeriodicPts_eq_compl_badSet_of_mem_setKq`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_padic_of_disc_ne_zero`,
  `Papers.arxiv_2304_04001.norm_iterate_mobiusFun_sub_parabolic_ge`,
  `Papers.arxiv_2304_04001.not_tendsto_iterate_mobiusFun_padic_of_disc_eq_zero`: periodic point
  dichotomy and repaired `𝕂^{(p)}` classification.

## Source correspondence

* `AR-p-adic_2.tex`, Section 2.3 and Section 4.2–4.3
  (`\label{ayirma}`, Remark 2, and Theorem 10 on
  `𝕂^{(p)}`).

## Formalization notes

* `\label{1}` (Lemma 3) and `\label{filemma}` (Lemma 5) only hold for `n ≥ 2` off the critical
  sphere (and for `φ_{α_i,β_i}` when `α_i < β_i`); single-step versions hold everywhere off `x̂`.
* `\label{sistemalemma}` (Lemma 6, part 2) fails at `r = 0` when `α > β`, and at `r = β` when
  `α < β` and `β* = β`.
* `\label{thm2}` (Theorem 8, part 2) fails at the fixed point `x = x_i`.
* Theorem 10(a) omits the indifferent `|α / β|_p = 1` case (where no point in `ℂ_p \ (Fix(f) ∪ 𝒫_p)`
  converges), and Theorem 10(b) (`D = 0`) is false throughout `ℂ_p \ (Fix(f) ∪ 𝒫_p)` because
  `|n|_p ≤ 1` prevents `1 / (w + n (x - x₀)) → 0` (`Papers/arxiv_2304_04001/Errata.lean`).
-/

public section

namespace Papers.arxiv_2304_04001

open Filter Metric Set
open scoped Topology

section ParabolicAnalysis

/-- When `(c - 1) ^ 2 + 4 * a * b = 0`, the unique fixed point `x₀ = (1 - c) / (2 * b)` is
indifferent: `‖deriv (mobiusFun a b c) x₀‖ = 1`. -/
theorem norm_deriv_mobiusFun_at_unique_fixedPt_eq_one {p : ℕ} [Fact p.Prime] {a b c : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0) :
    ‖deriv (mobiusFun a b c) ((1 - c) / (2 * b))‖ = 1 := by
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hx₀ : (1 - c) / (2 * b) ∈ mobiusFixedPts a b c := by
    rw [mobiusFixedPts_eq_singleton_of_disc_eq_zero h2 hb hc hd, Set.mem_singleton_iff]
  rw [deriv_mobiusFun_at_fixed hc hx₀]
  have hden0 : b * ((1 - c) / (2 * b)) + c ≠ 0 := mul_fixed_add_ne_zero hc hx₀
  have heq : 1 - b * ((1 - c) / (2 * b)) = b * ((1 - c) / (2 * b)) + c := by
    field_simp [hb]
    ring
  rw [heq, div_self hden0, norm_one]

/-- Coincidence of the parabolic Siegel disk radii `1 + ε_c = ‖dDet / b‖` and
`α = ‖(c + 1) / (2 * b)‖` when `(c - 1) ^ 2 + 4 * a * b = 0` and `dDet ^ 2 = c - a * b`. -/
theorem parabolic_radius_eq_one_add_eps_c {p : ℕ} [Fact p.Prime] {a b c dDet : ℂ_[p]}
    (hd : (c - 1) ^ 2 + 4 * a * b = 0) (hdDet : dDet ^ 2 = c - a * b) :
    ‖dDet / b‖ = ‖(c + 1) / (2 * b)‖ := by
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hsq : (2 * dDet) ^ 2 = (c + 1) ^ 2 := by
    linear_combination 4 * hdDet - hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · rw [← hpos, mul_div_mul_left dDet b h2]
  · have hc1 : c + 1 = -(2 * dDet) := by linear_combination hneg
    rw [hc1, neg_div, mul_div_mul_left dDet b h2, norm_neg]

/-- Norm factorization at the unique fixed point `x₀ = (1 - c) / (2 * b)` when
`(c - 1) ^ 2 + 4 * a * b = 0`. -/
theorem norm_mobiusFun_sub_unique_fixedPt {p : ℕ} [Fact p.Prime] {a b c x : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0) (hx : x ≠ -c / b) :
    let x₀ := (1 - c) / (2 * b)
    let w := (c + 1) / (2 * b)
    ‖mobiusFun a b c x - x₀‖ = ‖x - x₀‖ * ‖w / ((x - x₀) + w)‖ := by
  intro x₀ w
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hsub := mobiusFun_sub_parabolic h2 hb hc hd hx
  change ‖mobiusFun a b c x - x₀‖ = ‖x - x₀‖ * ‖w / ((x - x₀) + w)‖
  rw [hsub]
  have heq : w * (x - x₀) / (x - x₀ + w) = (x - x₀) * (w / (x - x₀ + w)) := by ring
  rw [heq, norm_mul]

/-- Repaired Lemma 3: single-step radial formula with `α*(x) = ‖f(x) - x₀‖`
everywhere off the pole, full iteration formula `‖f^[n] x - x₀‖ = ψ_α^[n] r` on subcritical
spheres `r < α`, and two-step capture on `S_α(x₀)` and `S_r(x₀)` (`α < r`). -/
theorem norm_mobiusFun_sub_unique_fixedPt_eq_psiAlpha {p : ℕ} [Fact p.Prime] {a b c x : ℂ_[p]}
    {r : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0)
    (hx_pole : x ≠ -c / b) (hx_sph : x ∈ sphere ((1 - c) / (2 * b)) r) :
    let x₀ := (1 - c) / (2 * b)
    let α := ‖(c + 1) / (2 * b)‖
    let αStar := ‖mobiusFun a b c x - x₀‖
    ‖mobiusFun a b c x - x₀‖ = psiAlpha α αStar r ∧ (r = α → α ≤ αStar) := by
  intro x₀ α αStar
  set w : ℂ_[p] := (c + 1) / (2 * b)
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hw0 : w ≠ 0 := parabolicStep_ne_zero h2 hb hc hd
  have hα_pos : 0 < α := norm_pos_iff.mpr hw0
  have hx_norm : ‖x - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_sph
  have hfac := norm_mobiusFun_sub_unique_fixedPt hb hc hd hx_pole
  dsimp only at hfac
  constructor
  · rcases lt_trichotomy r α with hlt | rfl | hgt
    · have hden_norm : ‖(x - x₀) + w‖ = α := by
        rw [add_comm]
        exact norm_add_eq_left_of_norm_lt (by rwa [hx_norm])
      rw [psiAlpha_of_lt hlt, hfac, norm_div, hden_norm, hx_norm]
      change r * (α / α) = r
      rw [div_self hα_pos.ne', mul_one]
    · rw [psiAlpha_self]
    · have hden_norm : ‖(x - x₀) + w‖ = r := by
        rw [← hx_norm]
        exact norm_add_eq_left_of_norm_lt (by rwa [hx_norm])
      have hr0 : r ≠ 0 := (hα_pos.trans hgt).ne'
      rw [psiAlpha_of_gt hgt, hfac, norm_div, hx_norm, hden_norm]
      change r * (α / r) = α
      rw [mul_div_cancel₀ _ hr0]
  · intro hr
    have hden_le : ‖(x - x₀) + w‖ ≤ α :=
      (PadicComplex.isNonarchimedean p (x - x₀) w).trans (max_le (by rw [hx_norm, hr]) le_rfl)
    have hden_pos : 0 < ‖(x - x₀) + w‖ := by
      have heq : (x - x₀) + w = x - (-c / b) := by
        dsimp [x₀, w]
        field_simp [hb]
        ring
      rw [heq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hx_pole)
    dsimp [αStar]
    rw [hfac, norm_div, hx_norm, hr]
    change α ≤ α * (α / ‖(x - x₀) + w‖)
    exact le_mul_of_one_le_right hα_pos.le ((one_le_div hden_pos).mpr hden_le)

/-- Subcritical all-`n` iteration formula for `D = 0`: for `r < α` and `x ∈ S_r(x₀)`, `x` avoids
`𝒫_p` and `‖f^[n] x - x₀‖ = (psiAlpha α αStar)^[n] r = r` for every `n : ℕ`. -/
theorem norm_iterate_mobiusFun_sub_unique_fixedPt_of_lt {p : ℕ} [Fact p.Prime] {a b c x : ℂ_[p]}
    {r αStar : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0)
    (hr : r < ‖(c + 1) / (2 * b)‖) (hx_sph : x ∈ sphere ((1 - c) / (2 * b)) r) :
    let x₀ := (1 - c) / (2 * b)
    let α := ‖(c + 1) / (2 * b)‖
    x ∉ mobiusBadSet a b c ∧
      ∀ n : ℕ, ‖(mobiusFun a b c)^[n] x - x₀‖ = (psiAlpha α αStar)^[n] r := by
  intro x₀ α
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hx₀ : x₀ ∈ mobiusFixedPts a b c := by
    rw [mobiusFixedPts_eq_singleton_of_disc_eq_zero h2 hb hc hd, Set.mem_singleton_iff]
  have hα_eq : ‖(b * x₀ + c) / b‖ = α := by
    dsimp [x₀, α]
    congr 1
    field_simp [hb]
    ring
  have hind : ‖(1 - b * x₀) / (b * x₀ + c)‖ = 1 := by
    have hder := norm_deriv_mobiusFun_at_unique_fixedPt_eq_one hb hc hd
    rwa [deriv_mobiusFun_at_fixed hc hx₀] at hder
  have hR_pos : 0 < α := norm_pos_iff.mpr (parabolicStep_ne_zero h2 hb hc hd)
  have hdisk := isMobiusSiegelDisk_of_indifferent_le hb hc hx₀ hind hR_pos hα_eq.symm.le
  have hpsi (n : ℕ) : (psiAlpha α αStar)^[n] r = r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, psiAlpha_of_lt hr]
  refine ⟨notMem_mobiusBadSet_iff.mpr fun n ↦ ?_, fun n ↦ ?_⟩
  · have hmem := (isMobiusSiegelDisk_iff.mp hdisk).2.2 r hr x hx_sph n
    exact (isMobiusSiegelDisk_iff.mp hdisk).2.1 _
      (mem_ball.mpr (by rw [mem_sphere.mp hmem]; exact hr))
  · have hmem := (isMobiusSiegelDisk_iff.mp hdisk).2.2 r hr x hx_sph n
    rw [hpsi n]
    simpa [mem_sphere, dist_eq_norm] using hmem

/-- Lemma 4, part 1: fixed-point set of `psiAlpha α αStar` on `[0, ∞)` for
`0 ≤ α` (and arbitrary `αStar : ℝ`). -/
theorem fix_psiAlpha_eq {α αStar : ℝ} (hα : 0 ≤ α) :
    {r : ℝ | 0 ≤ r ∧ psiAlpha α αStar r = r} =
      Ico 0 α ∪ (if αStar = α then {α} else ∅) := by
  ext r
  rw [Set.mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hr0, hfix⟩
    rcases lt_trichotomy r α with hlt | rfl | hgt
    · exact Or.inl ⟨hr0, hlt⟩
    · rw [psiAlpha_self] at hfix
      right
      simp [hfix]
    · rw [psiAlpha_of_gt hgt] at hfix
      exact absurd hfix hgt.ne
  · rintro (⟨hr0, hlt⟩ | hmem)
    · exact ⟨hr0, psiAlpha_of_lt hlt⟩
    · split_ifs at hmem with heq
      · rw [mem_singleton_iff] at hmem
        subst hmem
        exact ⟨hα, by rw [psiAlpha_self, heq]⟩
      · exact False.elim hmem

/-- Supercritical step of `psiAlpha`: if `α < r`, then `psiAlpha α αStar r = α`. -/
theorem psiAlpha_eq_of_gt {α αStar r : ℝ} (hr : α < r) : psiAlpha α αStar r = α :=
  psiAlpha_of_gt hr

/-- Two-step capture of `psiAlpha` at `r = α` when `α < αStar`. -/
theorem psiAlpha_iterate_two_self {α αStar : ℝ} (hStar : α < αStar) :
    (psiAlpha α αStar)^[2] α = α := by
  rw [Function.iterate_succ_apply', Function.iterate_one, psiAlpha_self, psiAlpha_of_gt hStar]

/-- Theorem 7: for `D = 0`, `SI(x₀) = U_α(x₀)`, every outer sphere `S_r(x₀)`
(`r > α`) maps into `S_α(x₀)`, and every point of `S_α(x₀) \ 𝒫_p` hits `S_α(x₀)` in `1` step
if `‖f(x) - x₀‖ = α` or in `2` steps if `‖f(x) - x₀‖ > α`. -/
theorem maxMobiusSiegelDisk_unique_fixedPt {p : ℕ} [Fact p.Prime] {a b c : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0) :
    let x₀ := (1 - c) / (2 * b)
    let α := ‖(c + 1) / (2 * b)‖
    maxMobiusSiegelDisk a b c x₀ = ball x₀ α ∧
      (∀ r : ℝ, α < r → ∀ x ∈ sphere x₀ r, mobiusFun a b c x ∈ sphere x₀ α) ∧
      (∀ x ∈ sphere x₀ α, x ∉ mobiusBadSet a b c →
        (‖mobiusFun a b c x - x₀‖ = α → mobiusFun a b c x ∈ sphere x₀ α) ∧
        (α < ‖mobiusFun a b c x - x₀‖ → (mobiusFun a b c)^[2] x ∈ sphere x₀ α)) := by
  intro x₀ α
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hx₀ : x₀ ∈ mobiusFixedPts a b c := by
    rw [mobiusFixedPts_eq_singleton_of_disc_eq_zero h2 hb hc hd, Set.mem_singleton_iff]
  have hα_eq : ‖(b * x₀ + c) / b‖ = α := by
    dsimp [x₀, α]
    congr 1
    field_simp [hb]
    ring
  have hind : ‖(1 - b * x₀) / (b * x₀ + c)‖ = 1 := by
    have hder := norm_deriv_mobiusFun_at_unique_fixedPt_eq_one hb hc hd
    rwa [deriv_mobiusFun_at_fixed hc hx₀] at hder
  have hstep_gt : ∀ r : ℝ, α < r → ∀ x ∈ sphere x₀ r, mobiusFun a b c x ∈ sphere x₀ α := by
    intro r hr x hx_sph
    have hx_pole : x ≠ -c / b := by
      intro heq
      have hdist_eq : ‖x - x₀‖ = α := by
        rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb, hα_eq]
      have hsph_eq : ‖x - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_sph
      exact hr.ne (hdist_eq.symm.trans hsph_eq)
    obtain ⟨hpsi_eq, _⟩ := norm_mobiusFun_sub_unique_fixedPt_eq_psiAlpha hb hc hd hx_pole hx_sph
    rw [psiAlpha_of_gt hr] at hpsi_eq
    simpa [mem_sphere, dist_eq_norm] using hpsi_eq
  refine ⟨?_, hstep_gt, ?_⟩
  · rw [maxMobiusSiegelDisk_eq_ball_of_indifferent hb hc hx₀ hind, hα_eq]
  · intro x _ _
    constructor
    · intro heq
      simpa [mem_sphere, dist_eq_norm] using heq
    · intro hgt
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have hfx_sph : mobiusFun a b c x ∈ sphere x₀ ‖mobiusFun a b c x - x₀‖ := by simp
      exact hstep_gt ‖mobiusFun a b c x - x₀‖ hgt (mobiusFun a b c x) hfx_sph

private lemma norm_intCast_padicComplex {p : ℕ} [Fact p.Prime] (k : ℤ) :
    ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
  have h1 : (k : ℂ_[p]) =
      ((algebraMap ℚ_[p] (PadicAlgCl p) (k : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by
    rw [map_intCast]
    exact (map_intCast (algebraMap (PadicAlgCl p) ℂ_[p]) k).symm
  rw [h1, PadicComplex.norm_extends, PadicAlgCl.norm_extends]

private lemma norm_three_eq : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have h : (3 : ℂ_[3]) = ((3 : ℤ) : ℂ_[3]) := by norm_num
  rw [h, norm_intCast_padicComplex]
  simpa using (Padic.norm_p (p := 3))

private lemma norm_int_coprime_three {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    ‖(k : ℂ_[3])‖ = 1 := by
  rw [norm_intCast_padicComplex]
  have hle : ‖(k : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one k
  have hlt : ¬ ‖(k : ℚ_[3])‖ < 1 := by rwa [Padic.norm_intCast_lt_one_iff]
  linarith

/-- Non-vacuity witness over `ℂ_[3]` for Theorem 7 at `(a, b, c) = (0, 1, 1)`
(`x₀ = 0`, `α = 1`), instantiating parts 1, 2, 3.1 (`x = 1`), and 3.2 (`x = 2`). -/
theorem t1_witness_padic :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 1
    let c : ℂ_[3] := 1
    b ≠ 0 ∧ c ≠ a * b ∧ (c - 1) ^ 2 + 4 * a * b = 0 ∧
      maxMobiusSiegelDisk a b c 0 = ball 0 1 ∧
      ((3 : ℂ_[3])⁻¹ ∈ sphere 0 3 ∧ mobiusFun a b c ((3 : ℂ_[3])⁻¹) ∈ sphere 0 1) ∧
      ((1 : ℂ_[3]) ∈ sphere 0 1 ∧ (1 : ℂ_[3]) ∉ mobiusBadSet a b c ∧
        ‖mobiusFun a b c 1 - 0‖ = 1 ∧ mobiusFun a b c 1 ∈ sphere 0 1) ∧
      ((2 : ℂ_[3]) ∈ sphere 0 1 ∧ (2 : ℂ_[3]) ∉ mobiusBadSet a b c ∧
        1 < ‖mobiusFun a b c 2 - 0‖ ∧ (mobiusFun a b c)^[2] 2 ∈ sphere 0 1) := by
  intro a b c
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b = 0 := by norm_num [a, b, c]
  have hx₀ : (1 - c) / (2 * b) = 0 := by
    dsimp [b, c]
    norm_num
  have hα : ‖(c + 1) / (2 * b)‖ = 1 := by
    have hval : (c + 1) / (2 * b) = 1 := by
      dsimp [b, c]
      norm_num
    rw [hval, norm_one]
  obtain ⟨hdisk, houter, hcrit⟩ := maxMobiusSiegelDisk_unique_fixedPt hb hc hd
  rw [hx₀, hα] at hdisk houter hcrit
  have h3_norm : ‖(3 : ℂ_[3])⁻¹‖ = 3 := by
    rw [norm_inv, norm_three_eq, inv_inv]
  have h3_sph : (3 : ℂ_[3])⁻¹ ∈ sphere 0 3 := by
    rw [mem_sphere, dist_zero_right, h3_norm]
  have hf3_sph : mobiusFun a b c ((3 : ℂ_[3])⁻¹) ∈ sphere 0 1 :=
    houter 3 (by norm_num) (3 : ℂ_[3])⁻¹ h3_sph
  have h1_sph : (1 : ℂ_[3]) ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, norm_one]
  have h1_iter (n : ℕ) : (mobiusFun a b c)^[n] (1 : ℂ_[3]) = 1 / (1 + (n : ℂ_[3])) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
      have hden : (1 + (n : ℂ_[3])) ≠ 0 := by
        have hnat : ((1 + n : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simpa [Nat.cast_add] using hnat
      have ha0 : a = 0 := rfl
      have hb1 : b = 1 := rfl
      have hc1 : c = 1 := rfl
      rw [ha0, hb1, hc1, add_zero, one_mul]
      push_cast
      field_simp [hden]
      ring
  have hpole : -c / b = -1 := by
    dsimp [b, c]
    norm_num
  have h1_not_bad : (1 : ℂ_[3]) ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [h1_iter n, hpole] at heq
    have hden : (1 + (n : ℂ_[3])) ≠ 0 := by
      have hnat : ((1 + n : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using hnat
    have hzero : ((n + 2 : ℕ) : ℂ_[3]) = 0 := by
      push_cast
      have hmul := congrArg (· * (1 + (n : ℂ_[3]))) heq
      rw [div_mul_cancel₀ _ hden] at hmul
      linear_combination hmul
    exact (Nat.succ_ne_zero (n + 1)) (Nat.cast_eq_zero.mp hzero)
  have h2_norm : ‖(2 : ℂ_[3])‖ = 1 := norm_int_coprime_three (k := 2) (by decide)
  have hf1_norm : ‖mobiusFun a b c 1 - 0‖ = 1 := by
    have hval : mobiusFun a b c 1 - 0 = 1 / 2 := by
      rw [mobiusFun_apply]
      dsimp [a, b, c]
      norm_num
    rw [hval, norm_div, norm_one, h2_norm, div_one]
  have hf1_sph : mobiusFun a b c 1 ∈ sphere 0 1 := (hcrit 1 h1_sph h1_not_bad).1 hf1_norm
  have h2_sph : (2 : ℂ_[3]) ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, h2_norm]
  have h2_iter (n : ℕ) : (mobiusFun a b c)^[n] (2 : ℂ_[3]) = 2 / (1 + 2 * (n : ℂ_[3])) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
      have hden : (1 + 2 * (n : ℂ_[3])) ≠ 0 := by
        have hnat : ((1 + 2 * n : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simpa [Nat.cast_add, Nat.cast_mul] using hnat
      have ha0 : a = 0 := rfl
      have hb1 : b = 1 := rfl
      have hc1 : c = 1 := rfl
      rw [ha0, hb1, hc1, add_zero, one_mul]
      push_cast
      field_simp [hden]
      ring
  have h2_not_bad : (2 : ℂ_[3]) ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [h2_iter n, hpole] at heq
    have hden : (1 + 2 * (n : ℂ_[3])) ≠ 0 := by
      have hnat : ((1 + 2 * n : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add, Nat.cast_mul] using hnat
    have hzero : ((2 * n + 3 : ℕ) : ℂ_[3]) = 0 := by
      push_cast
      have hmul := congrArg (· * (1 + 2 * (n : ℂ_[3]))) heq
      rw [div_mul_cancel₀ _ hden] at hmul
      linear_combination hmul
    have hn0 : 2 * n + 3 = 0 := Nat.cast_eq_zero.mp hzero
    omega
  have hf2_gt : 1 < ‖mobiusFun a b c 2 - 0‖ := by
    have hval : mobiusFun a b c 2 - 0 = 2 / 3 := by
      rw [mobiusFun_apply]
      dsimp [a, b, c]
      norm_num
    rw [hval, norm_div, h2_norm, norm_three_eq, div_inv_eq_mul]
    norm_num
  have hf2_sph : (mobiusFun a b c)^[2] 2 ∈ sphere 0 1 := (hcrit 2 h2_sph h2_not_bad).2 hf2_gt
  exact ⟨hb, hc, hd, hdisk, ⟨h3_sph, hf3_sph⟩, ⟨h1_sph, h1_not_bad, hf1_norm, hf1_sph⟩,
    ⟨h2_sph, h2_not_bad, hf2_gt, hf2_sph⟩⟩

end ParabolicAnalysis

section TwoFixedPointsAnalysis

/-- Norm identity at any fixed point `xᵢ` of `mobiusFun a b c` for
`x ≠ -c / b`. -/
theorem norm_mobiusFun_sub_fixed_eq {p : ℕ} [Fact p.Prime] {a b c xᵢ x : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hxᵢ : xᵢ ∈ mobiusFixedPts a b c) (hx : x ≠ -c / b) :
    ‖mobiusFun a b c x - xᵢ‖ =
      ‖x - xᵢ‖ * ‖(1 - b * xᵢ) / b‖ / ‖(b * xᵢ + c) / b + (x - xᵢ)‖ := by
  rw [mobiusFun_sub_fixed_eq hb hc hxᵢ hx, norm_div, norm_mul]

/-- Repaired Lemma 5: single-step formula for `n = 1` with
`β* = ‖f(x) - xᵢ‖` everywhere off `-c / b`, and all-`n ≥ 1` formula when `αᵢ < βᵢ` and `r ≠ βᵢ`. -/
theorem norm_mobiusFun_sub_fixed_eq_phiAlphaBeta {p : ℕ} [Fact p.Prime] {a b c xᵢ x : ℂ_[p]}
    {r : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b) (hxᵢ : xᵢ ∈ mobiusFixedPts a b c) (hx : x ≠ -c / b)
    (hx_sph : x ∈ sphere xᵢ r) :
    let αᵢ := ‖(1 - b * xᵢ) / b‖
    let βᵢ := ‖(b * xᵢ + c) / b‖
    let βStar := ‖mobiusFun a b c x - xᵢ‖
    ‖mobiusFun a b c x - xᵢ‖ = phiAlphaBeta αᵢ βᵢ βStar r ∧ (r = βᵢ → αᵢ ≤ βStar) := by
  intro αᵢ βᵢ βStar
  have hβ_pos : 0 < βᵢ := norm_pos_iff.mpr (div_ne_zero (mul_fixed_add_ne_zero hc hxᵢ) hb)
  have hα_pos : 0 < αᵢ := norm_pos_iff.mpr (div_ne_zero (one_sub_mul_fixed_ne_zero hc hxᵢ) hb)
  have hx_norm : ‖x - xᵢ‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_sph
  have hfac := norm_mobiusFun_sub_fixed_eq hb hc hxᵢ hx
  constructor
  · rcases lt_trichotomy r βᵢ with hlt | rfl | hgt
    · have hden_norm : ‖(b * xᵢ + c) / b + (x - xᵢ)‖ = βᵢ :=
        norm_add_eq_left_of_norm_lt (by rwa [hx_norm])
      rw [phiAlphaBeta_of_lt hlt, hfac, hx_norm, hden_norm]
      change r * αᵢ / βᵢ = αᵢ / βᵢ * r
      ring
    · rw [phiAlphaBeta_self]
    · have hden_norm : ‖(b * xᵢ + c) / b + (x - xᵢ)‖ = r := by
        rw [add_comm, ← hx_norm]
        exact norm_add_eq_left_of_norm_lt (by rwa [hx_norm])
      have hr0 : r ≠ 0 := (hβ_pos.trans hgt).ne'
      rw [phiAlphaBeta_of_gt hgt, hfac, hx_norm, hden_norm]
      change r * αᵢ / r = αᵢ
      rw [mul_div_cancel_left₀ _ hr0]
  · intro hr
    have hden_le : ‖(b * xᵢ + c) / b + (x - xᵢ)‖ ≤ βᵢ :=
      (PadicComplex.isNonarchimedean p ((b * xᵢ + c) / b) (x - xᵢ)).trans
        (max_le le_rfl (by rw [hx_norm, hr]))
    have hden_pos : 0 < ‖(b * xᵢ + c) / b + (x - xᵢ)‖ := by
      have heq : (b * xᵢ + c) / b + (x - xᵢ) = x - (-c / b) := by
        field_simp [hb]
        ring
      rw [heq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    dsimp [βStar]
    rw [hfac, hx_norm, hr]
    change αᵢ ≤ βᵢ * αᵢ / ‖(b * xᵢ + c) / b + (x - xᵢ)‖
    rw [mul_comm βᵢ αᵢ, mul_div_assoc]
    exact le_mul_of_one_le_right hα_pos.le ((one_le_div hden_pos).mpr hden_le)

/-- Repaired Lemma 5 for `n ≥ 1` in the attracting regime `αᵢ < βᵢ` away from
the critical sphere `r ≠ βᵢ`: `x ∉ 𝒫_p` and `‖f^[n] x - xᵢ‖ = (phiAlphaBeta αᵢ βᵢ βStar)^[n] r`. -/
theorem norm_iterate_mobiusFun_sub_fixed_eq_phiAlphaBeta_of_ne {p : ℕ} [Fact p.Prime]
    {a b c xᵢ x : ℂ_[p]} {r βStar : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hxᵢ : xᵢ ∈ mobiusFixedPts a b c)
    (hαβ : ‖(1 - b * xᵢ) / b‖ < ‖(b * xᵢ + c) / b‖)
    (hr0 : 0 ≤ r) (hr : r ≠ ‖(b * xᵢ + c) / b‖) (hx_sph : x ∈ sphere xᵢ r) :
    let αᵢ := ‖(1 - b * xᵢ) / b‖
    let βᵢ := ‖(b * xᵢ + c) / b‖
    x ∉ mobiusBadSet a b c ∧
      ∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - xᵢ‖ = (phiAlphaBeta αᵢ βᵢ βStar)^[n] r := by
  intro αᵢ βᵢ
  have hstep_lt : ∀ y : ℂ_[p], ∀ s : ℝ, 0 ≤ s → s < βᵢ → y ∈ sphere xᵢ s →
      y ≠ -c / b ∧ mobiusFun a b c y ∈ sphere xᵢ (phiAlphaBeta αᵢ βᵢ βStar s) ∧
        phiAlphaBeta αᵢ βᵢ βStar s < βᵢ ∧ 0 ≤ phiAlphaBeta αᵢ βᵢ βStar s := by
    intro y s hs0 hs hy_sph
    have hy_pole : y ≠ -c / b := by
      intro heq
      have hnorm : ‖y - xᵢ‖ = βᵢ := by
        rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb]
      have hsph_y : ‖y - xᵢ‖ = s := by simpa [mem_sphere, dist_eq_norm] using hy_sph
      exact hs.ne (hsph_y.symm.trans hnorm)
    obtain ⟨heq, _⟩ := norm_mobiusFun_sub_fixed_eq_phiAlphaBeta hb hc hxᵢ hy_pole hy_sph
    rw [phiAlphaBeta_of_lt hs] at heq ⊢
    change ‖mobiusFun a b c y - xᵢ‖ = αᵢ / βᵢ * s at heq
    have hα0 : 0 ≤ αᵢ := norm_nonneg _
    have hβ0 : 0 < βᵢ := norm_pos_iff.mpr (div_ne_zero (mul_fixed_add_ne_zero hc hxᵢ) hb)
    have hmul_nonneg : 0 ≤ αᵢ / βᵢ * s := mul_nonneg (div_nonneg hα0 hβ0.le) hs0
    have hmul_lt : αᵢ / βᵢ * s < βᵢ := by
      calc
        αᵢ / βᵢ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hαβ.le hβ0.le) hs0
        _ < βᵢ := by rwa [one_mul]
    exact ⟨hy_pole, by simpa [mem_sphere, dist_eq_norm] using heq, hmul_lt, hmul_nonneg⟩
  have hsub_all : ∀ y : ℂ_[p], ∀ s : ℝ, 0 ≤ s → s < βᵢ → y ∈ sphere xᵢ s →
      y ∉ mobiusBadSet a b c ∧
        ∀ n : ℕ, ‖(mobiusFun a b c)^[n] y - xᵢ‖ = (phiAlphaBeta αᵢ βᵢ βStar)^[n] s := by
    intro y s hs0 hs hy_sph
    have hinv (n : ℕ) : (mobiusFun a b c)^[n] y ≠ -c / b ∧
        (mobiusFun a b c)^[n] y ∈ sphere xᵢ ((phiAlphaBeta αᵢ βᵢ βStar)^[n] s) ∧
        (phiAlphaBeta αᵢ βᵢ βStar)^[n] s < βᵢ ∧ 0 ≤ (phiAlphaBeta αᵢ βᵢ βStar)^[n] s := by
      induction n with
      | zero =>
        exact ⟨(hstep_lt y s hs0 hs hy_sph).1, hy_sph, hs, hs0⟩
      | succ n ih =>
        obtain ⟨_, ihn_sph, ihn_lt, ihn_nonneg⟩ := ih
        have hsucc := hstep_lt ((mobiusFun a b c)^[n] y) ((phiAlphaBeta αᵢ βᵢ βStar)^[n] s)
          ihn_nonneg ihn_lt ihn_sph
        have hnext_lt : (phiAlphaBeta αᵢ βᵢ βStar)^[n + 1] s < βᵢ := by
          rw [Function.iterate_succ_apply']
          exact hsucc.2.2.1
        have hnext_nonneg : 0 ≤ (phiAlphaBeta αᵢ βᵢ βStar)^[n + 1] s := by
          rw [Function.iterate_succ_apply']
          exact hsucc.2.2.2
        have hnext_sph : (mobiusFun a b c)^[n + 1] y ∈
            sphere xᵢ ((phiAlphaBeta αᵢ βᵢ βStar)^[n + 1] s) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hsucc.2.1
        refine ⟨?_, hnext_sph, hnext_lt, hnext_nonneg⟩
        intro heq
        have hnorm_next : ‖(mobiusFun a b c)^[n + 1] y - xᵢ‖ = βᵢ := by
          rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb]
        have hsph_next : ‖(mobiusFun a b c)^[n + 1] y - xᵢ‖ =
            (phiAlphaBeta αᵢ βᵢ βStar)^[n + 1] s := by
          simpa [mem_sphere, dist_eq_norm] using hnext_sph
        exact hnext_lt.ne (hsph_next.symm.trans hnorm_next)
    refine ⟨notMem_mobiusBadSet_iff.mpr fun n ↦ (hinv n).1, fun n ↦ ?_⟩
    simpa [mem_sphere, dist_eq_norm] using (hinv n).2.1
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · obtain ⟨hx_bad, hall⟩ := hsub_all x r hr0 hlt hx_sph
    exact ⟨hx_bad, fun n _ ↦ hall n⟩
  · have hx_pole : x ≠ -c / b := by
      intro heq
      have hnorm : ‖x - xᵢ‖ = βᵢ := by
        rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb]
      have hsph_x : ‖x - xᵢ‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx_sph
      exact hgt.ne' (hsph_x.symm.trans hnorm)
    obtain ⟨h1_eq, _⟩ := norm_mobiusFun_sub_fixed_eq_phiAlphaBeta hb hc hxᵢ hx_pole hx_sph
    rw [phiAlphaBeta_of_gt hgt] at h1_eq
    have h1_eq' : ‖mobiusFun a b c x - xᵢ‖ = αᵢ := h1_eq
    have hfx_sph : mobiusFun a b c x ∈ sphere xᵢ αᵢ := by
      simpa [mem_sphere, dist_eq_norm] using h1_eq'
    obtain ⟨hfx_bad, hfx_all⟩ := hsub_all (mobiusFun a b c x) αᵢ (norm_nonneg _) hαβ hfx_sph
    refine ⟨(mobiusFun_mem_mobiusBadSet_iff hx_pole).not.mp hfx_bad, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, phiAlphaBeta_of_gt hgt]
    exact hfx_all m

/-- Lemma 6, part 1: fixed-point set of `phiAlphaBeta α β βStar` on
`[0, ∞)`. -/
theorem fix_phiAlphaBeta_eq {α β βStar : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hne : α ≠ β)
    (hStar : α ≤ βStar) :
    {r : ℝ | 0 ≤ r ∧ phiAlphaBeta α β βStar r = r} =
      insert 0 (if α < β then (if β = βStar then {βStar} else ∅) else {α}) := by
  ext r
  rw [Set.mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨hr0, hfix⟩
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · exact Or.inl rfl
    · right
      rcases lt_trichotomy r β with hlt | rfl | hgt
      · rw [phiAlphaBeta_of_lt hlt] at hfix
        have hmul : (α / β) * r = 1 * r := by simpa only [one_mul] using hfix
        have hαβ : α / β = 1 := mul_right_cancel₀ hr_pos.ne' hmul
        exact absurd ((div_eq_one_iff_eq hβ.ne').mp hαβ) hne
      · rw [phiAlphaBeta_self] at hfix
        rcases lt_or_gt_of_ne hne with hlt_αβ | hgt_αβ
        · simp [hlt_αβ, hfix]
        · have hne_Star : βStar ≠ r := (hgt_αβ.trans_le hStar).ne'
          exact absurd hfix hne_Star
      · rw [phiAlphaBeta_of_gt hgt] at hfix
        rcases lt_or_gt_of_ne hne with hlt_αβ | hgt_αβ
        · exfalso
          exact (hlt_αβ.trans hgt).ne hfix
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt_αβ.not_gt), mem_singleton_iff]
          exact hfix.symm
  · rintro (rfl | hmem)
    · exact ⟨le_rfl, by rw [phiAlphaBeta_of_lt hβ, mul_zero]⟩
    · split_ifs at hmem with hlt heq
      · rw [mem_singleton_iff] at hmem
        rw [hmem, ← heq]
        exact ⟨hβ.le, by rw [phiAlphaBeta_self]⟩
      · exact False.elim hmem
      · rw [mem_singleton_iff] at hmem
        have hgt_αβ : β < α := (lt_or_gt_of_ne hne).resolve_left hlt
        rw [hmem]
        exact ⟨hα, phiAlphaBeta_of_gt hgt_αβ⟩

/-- Repaired Lemma 6, part 2 (`α < β`): iterates converge to `0` for all
`r ≥ 0` except the fixed boundary point `r = β` when `βStar = β`, where the sequence stays
constant at `β`. -/
theorem tendsto_iterate_phiAlphaBeta_of_lt {α β βStar r : ℝ} (hα : 0 ≤ α) (hβ : α < β)
    (hStar : α ≤ βStar) (hr0 : 0 ≤ r) (hnot : r ≠ β ∨ βStar ≠ β) :
    Tendsto (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] r) atTop (𝓝 0) := by
  have hβ_pos : 0 < β := hα.trans_lt hβ
  have hratio_lt : α / β < 1 := (div_lt_one hβ_pos).mpr hβ
  have hlt_tend (s : ℝ) (hs0 : 0 ≤ s) (hs : s < β) :
      Tendsto (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] s) atTop (𝓝 0) := by
    have hformula (n : ℕ) :
        (phiAlphaBeta α β βStar)^[n] s = (α / β) ^ n * s ∧ (phiAlphaBeta α β βStar)^[n] s < β := by
      induction n with
      | zero => simpa using hs
      | succ n ih =>
        rw [Function.iterate_succ_apply', phiAlphaBeta_of_lt ih.2, ih.1]
        have heq : (α / β) * ((α / β) ^ n * s) = (α / β) ^ (n + 1) * s := by
          rw [pow_succ']; ring
        refine ⟨heq, ?_⟩
        calc
          (α / β) * ((α / β) ^ n * s) ≤ 1 * ((α / β) ^ n * s) :=
            mul_le_mul_of_nonneg_right hratio_lt.le
              (mul_nonneg (pow_nonneg (div_nonneg hα hβ_pos.le) n) hs0)
          _ < β := by rw [one_mul, ← ih.1]; exact ih.2
    have hfn : (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] s) =
        fun n : ℕ ↦ (α / β) ^ n * s := funext fun n ↦ (hformula n).1
    rw [hfn]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα hβ_pos.le) hratio_lt).mul
        tendsto_const_nhds
  rcases lt_trichotomy r β with hlt | hrb | hgt
  · exact hlt_tend r hr0 hlt
  · rw [hrb]
    have hStar_ne : βStar ≠ β := hnot.resolve_left (not_not.mpr hrb)
    rcases lt_or_gt_of_ne hStar_ne with hStar_lt | hStar_gt
    · exact (tendsto_add_atTop_iff_nat 1).mp (by
        simpa only [Function.iterate_succ_apply, phiAlphaBeta_self] using
          hlt_tend βStar (hα.trans hStar) hStar_lt)
    · exact (tendsto_add_atTop_iff_nat 2).mp (by
        have h2 : (phiAlphaBeta α β βStar)^[2] β = α := by
          rw [Function.iterate_succ_apply', Function.iterate_one, phiAlphaBeta_self,
            phiAlphaBeta_of_gt hStar_gt]
        simpa only [Function.iterate_add_apply, h2] using hlt_tend α hα hβ)
  · exact (tendsto_add_atTop_iff_nat 1).mp (by
      simpa only [Function.iterate_succ_apply, phiAlphaBeta_of_gt hgt] using hlt_tend α hα hβ)

/-- Repaired Lemma 6, part 2 (`α > β`): for every strictly positive
`r > 0`, iterates are eventually constant equal to `α` (and converge to `α`). -/
theorem tendsto_iterate_phiAlphaBeta_of_gt {α β βStar r : ℝ} (hβ : 0 < β) (hα : β < α)
    (hStar : α ≤ βStar) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] r) atTop (𝓝 α) := by
  have hconst (n : ℕ) : (phiAlphaBeta α β βStar)^[n] α = α := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, phiAlphaBeta_of_gt hα]
  have hge (s : ℝ) (hs : β ≤ s) :
      ∃ N : ℕ, ∀ n ≥ N, (phiAlphaBeta α β βStar)^[n] s = α := by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · refine ⟨2, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Function.iterate_add_apply]
      have h2 : (phiAlphaBeta α β βStar)^[2] β = α := by
        rw [Function.iterate_succ_apply', Function.iterate_one, phiAlphaBeta_self,
          phiAlphaBeta_of_gt (hα.trans_le hStar)]
      rw [h2, hconst k]
    · refine ⟨1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Function.iterate_add_apply, Function.iterate_one, phiAlphaBeta_of_gt hgt, hconst k]
  have hreach : ∃ N : ℕ, β ≤ (phiAlphaBeta α β βStar)^[N] r := by
    have hratio : 1 < α / β := (one_lt_div hβ).mpr hα
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (β / r) hratio
    by_contra! hlt_all
    have hpow (k : ℕ) : (phiAlphaBeta α β βStar)^[k] r = (α / β) ^ k * r := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', phiAlphaBeta_of_lt (hlt_all k), ih, pow_succ']
        ring
    have hltN := hlt_all N
    rw [hpow N] at hltN
    have hgeN : β ≤ (α / β) ^ N * r := (div_le_iff₀ hr).mp hN.le
    exact hltN.not_ge hgeN
  rcases hreach with ⟨N, hN⟩
  rcases hge ((phiAlphaBeta α β βStar)^[N] r) hN with ⟨M, hM⟩
  refine tendsto_atTop_of_eventually_const (i₀ := N + M) fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + (N + M) = (k + M) + N by omega, Function.iterate_add_apply]
  exact hM (k + M) (Nat.le_add_left M k)

private lemma tendsto_mobius_ratio_limit {K : Type*} [NormedField K]
    {t : ℕ → K} (x₁ x₂ : K) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (x₁ - t n * x₂) / (1 - t n)) atTop (𝓝 x₁) := by
  have hnum : Tendsto (fun n : ℕ ↦ x₁ - t n * x₂) atTop (𝓝 x₁) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (ht.mul tendsto_const_nhds)
  have hden : Tendsto (fun n : ℕ ↦ (1 : K) - t n) atTop (𝓝 (1 : K)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  have hdiv : Tendsto (fun n : ℕ ↦ (x₁ - t n * x₂) / (1 - t n)) atTop (𝓝 (x₁ / 1)) :=
    hnum.div hden one_ne_zero
  rwa [div_one] at hdiv

/-- Theorem 8, part 1: for distinct fixed points `x₁, x₂` with `α₁ < β₁`, every
point `x ∉ 𝒫_p ∪ {x₂}` converges to `x₁` (and symmetrically for `α₂ < β₂`). -/
theorem tendsto_iterate_mobiusFun_padic_of_alpha_lt_beta {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hαβ : ‖(1 - b * ((1 - c + dDisc) / (2 * b))) / b‖ <
      ‖(b * ((1 - c + dDisc) / (2 * b)) + c) / b‖)
    (hx : x ∉ mobiusBadSet a b c ∪ {(1 - c - dDisc) / (2 * b)}) :
    Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c + dDisc) / (2 * b))) := by
  set x₁ := (1 - c + dDisc) / (2 * b)
  set x₂ := (1 - c - dDisc) / (2 * b)
  have h2C : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2C hb hc hdDisc
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hx₂_mem : x₂ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inr rfl
  have hden₁ : b * x₁ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₁_mem
  have h1_lt : ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 := by
    have hdiv : ‖(1 - b * x₁) / b‖ / ‖(b * x₁ + c) / b‖ < 1 :=
      (div_lt_one (norm_pos_iff.mpr (div_ne_zero hden₁ hb))).mpr hαβ
    have heq : ‖(1 - b * x₁) / b‖ / ‖(b * x₁ + c) / b‖ =
        ‖(c - a * b) / (b * x₁ + c) ^ 2‖ := by
      rw [← norm_div]
      congr 1
      rw [← one_sub_mul_fixed_mul_add_eq hx₁_mem]
      field_simp [hb, hden₁]
    rwa [← heq]
  have hx_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inl h)
  have hxx₂ : x ≠ x₂ := fun h ↦ hx (Or.inr h)
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro heq
    have hnorm : ‖(1 - b * x₁) / b‖ = ‖(b * x₁ + c) / b‖ := by
      have heq1 : 1 - b * x₁ = b * x₂ + c := by
        dsimp [x₁, x₂]
        field_simp [hb]
        ring
      rw [heq1, heq]
    exact hαβ.ne hnorm
  have hratio_eq : (b * x₂ + c) / (b * x₁ + c) = (c - a * b) / (b * x₁ + c) ^ 2 := by
    have heq : b * x₂ + c = 1 - b * x₁ := by
      dsimp [x₁, x₂]
      field_simp [hb]
      ring
    rw [heq, ← one_sub_mul_fixed_mul_add_eq hx₁_mem]
    field_simp [hden₁]
  have hratio_norm : ‖(b * x₂ + c) / (b * x₁ + c)‖ < 1 := by rwa [hratio_eq]
  have heq_fn : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) = fun n : ℕ ↦
      (x₁ - (((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) * x₂) /
        (1 - ((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) := by
    ext n
    exact (iterate_mobiusFun_eq_of_two_fixedPts hc hx₁_mem hx₂_mem hx₁₂_ne hx_bad hxx₂ n).2
  rw [heq_fn]
  refine tendsto_mobius_ratio_limit x₁ x₂ ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio_norm).mul tendsto_const_nhds

/-- Theorem 8, part 1 (symmetric `x₂` case): for distinct fixed points `x₁, x₂`
with `α₂ < β₂`, every point `x ∉ 𝒫_p ∪ {x₁}` converges to `x₂`. -/
theorem tendsto_iterate_mobiusFun_padic_of_alpha2_lt_beta2 {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hαβ : ‖(1 - b * ((1 - c - dDisc) / (2 * b))) / b‖ <
      ‖(b * ((1 - c - dDisc) / (2 * b)) + c) / b‖)
    (hx : x ∉ mobiusBadSet a b c ∪ {(1 - c + dDisc) / (2 * b)}) :
    Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c - dDisc) / (2 * b))) := by
  have hdDisc_neg : (-dDisc) ^ 2 = (c - 1) ^ 2 + 4 * a * b := by simpa using hdDisc
  have hx₂ : (1 - c + (-dDisc)) / (2 * b) = (1 - c - dDisc) / (2 * b) := by ring_nf
  have hx₁ : (1 - c - (-dDisc)) / (2 * b) = (1 - c + dDisc) / (2 * b) := by ring_nf
  rw [← hx₂]
  exact tendsto_iterate_mobiusFun_padic_of_alpha_lt_beta hb hc hdDisc_neg
    (by rwa [hx₂]) (by rwa [hx₁])

/-- Repaired Theorem 8, part 2 (`α₁ > β₁`): for `x ∈ ℂ_p \ (𝒫_p ∪ {x₁, x₂})`,
the orbit converges to `x₂`, which lies on the sphere `S_{α₁}(x₁)`. -/
theorem tendsto_iterate_mobiusFun_padic_of_beta_lt_alpha {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hβα : ‖(b * ((1 - c + dDisc) / (2 * b)) + c) / b‖ <
      ‖(1 - b * ((1 - c + dDisc) / (2 * b))) / b‖)
    (hx : x ∉ mobiusBadSet a b c ∪
      {(1 - c + dDisc) / (2 * b), (1 - c - dDisc) / (2 * b)}) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let α₁ := ‖(1 - b * x₁) / b‖
    Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂) ∧ x₂ ∈ sphere x₁ α₁ := by
  intro x₁ x₂ α₁
  have hα₂_eq : (1 - b * x₂) / b = (b * x₁ + c) / b := by
    dsimp [x₁, x₂]
    field_simp [hb]
    ring
  have hβ₂_eq : (b * x₂ + c) / b = (1 - b * x₁) / b := by
    dsimp [x₁, x₂]
    field_simp [hb]
    ring
  have hαβ₂ : ‖(1 - b * x₂) / b‖ < ‖(b * x₂ + c) / b‖ := by
    rw [hα₂_eq, hβ₂_eq]
    exact hβα
  have hx' : x ∉ mobiusBadSet a b c ∪ {x₁} := by
    intro h
    apply hx
    rcases h with hbad | heq
    · exact Or.inl hbad
    · exact Or.inr (Or.inl heq)
  have hlim : Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂) :=
    tendsto_iterate_mobiusFun_padic_of_alpha2_lt_beta2 hb hc hdDisc hαβ₂ hx'
  have hdiff : x₂ - x₁ = (1 - b * x₁) / b - (b * x₁ + c) / b := by
    dsimp [x₁, x₂]
    field_simp [hb]
    ring
  have hsph : x₂ ∈ sphere x₁ α₁ := by
    rw [mem_sphere, dist_eq_norm, hdiff, sub_eq_add_neg]
    have hlt_neg : ‖-((b * x₁ + c) / b)‖ < ‖(1 - b * x₁) / b‖ := by
      simpa only [norm_neg] using hβα
    exact norm_add_eq_left_of_norm_lt hlt_neg
  exact ⟨hlim, hsph⟩

/-- Repaired Theorem 8, part 2 (symmetric `x₂` case, `α₂ > β₂`): for
`x ∈ ℂ_p \ (𝒫_p ∪ {x₁, x₂})`, the orbit converges to `x₁`, which lies on the sphere
`S_{α₂}(x₂)`. -/
theorem tendsto_iterate_mobiusFun_padic_of_beta2_lt_alpha2 {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hβα : ‖(b * ((1 - c - dDisc) / (2 * b)) + c) / b‖ <
      ‖(1 - b * ((1 - c - dDisc) / (2 * b))) / b‖)
    (hx : x ∉ mobiusBadSet a b c ∪
      {(1 - c + dDisc) / (2 * b), (1 - c - dDisc) / (2 * b)}) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let α₂ := ‖(1 - b * x₂) / b‖
    Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁) ∧ x₁ ∈ sphere x₂ α₂ := by
  intro x₁ x₂ α₂
  have hdDisc_neg : (-dDisc) ^ 2 = (c - 1) ^ 2 + 4 * a * b := by simpa using hdDisc
  have hx₂_eq : (1 - c + (-dDisc)) / (2 * b) = x₂ := by dsimp [x₂]; ring_nf
  have hx₁_eq : (1 - c - (-dDisc)) / (2 * b) = x₁ := by dsimp [x₁]; ring_nf
  have hx' : x ∉ mobiusBadSet a b c ∪
      {(1 - c + (-dDisc)) / (2 * b), (1 - c - (-dDisc)) / (2 * b)} := by
    rwa [hx₂_eq, hx₁_eq, Set.pair_comm]
  have hres := tendsto_iterate_mobiusFun_padic_of_beta_lt_alpha hb hc hdDisc_neg
    (by rwa [hx₂_eq]) hx'
  simpa only [hx₁_eq, hx₂_eq] using hres

/-- Existential sphere-limit form of Theorem 8, part 2 (`α₁ > β₁`): for
`x ∈ ℂ_p \ (𝒫_p ∪ {x₁, x₂})`, the orbit converges to a point `y ∈ S_{α₁}(x₁)`. -/
theorem exists_limit_mem_sphere_of_beta_lt_alpha {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hβα : ‖(b * ((1 - c + dDisc) / (2 * b)) + c) / b‖ <
      ‖(1 - b * ((1 - c + dDisc) / (2 * b))) / b‖)
    (hx : x ∉ mobiusBadSet a b c ∪
      {(1 - c + dDisc) / (2 * b), (1 - c - dDisc) / (2 * b)}) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let α₁ := ‖(1 - b * x₁) / b‖
    ∃ y ∈ sphere x₁ α₁, Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 y) := by
  intro x₁ α₁
  obtain ⟨hlim, hsph⟩ := tendsto_iterate_mobiusFun_padic_of_beta_lt_alpha hb hc hdDisc hβα hx
  exact ⟨(1 - c - dDisc) / (2 * b), hsph, hlim⟩

end TwoFixedPointsAnalysis

section PeriodicAndSetK

/-- `ℂ_[p]` periodic-point dichotomy, non-degenerate case: if
`(a, b, c) ∉ 𝕂_q^{(p)}`, then `mobiusPeriodicPts a b c q = mobiusFixedPts a b c`. -/
theorem mobiusPadicPeriodicPts_eq_fixedPts_of_notMem_setKq {p : ℕ} [Fact p.Prime]
    {a b c : ℂ_[p]} {q : ℕ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hK : (a, b, c) ∉ mobiusPadicSetKq p q) :
    mobiusPeriodicPts a b c q = mobiusFixedPts a b c :=
  mobiusPeriodicPts_eq_fixedPts_of_mobiusK_ne_zero hb hc (mem_mobiusPadicSetKq_iff.not.mp hK)

/-- `ℂ_[p]` periodic-point dichotomy, non-degenerate set-difference form:
if `(a, b, c) ∉ 𝕂_q^{(p)}`, then `mobiusPeriodicPts a b c q \ mobiusFixedPts a b c = ∅`. -/
theorem mobiusPadicPeriodicPts_sdiff_fixedPts_eq_empty_of_notMem_setKq {p : ℕ} [Fact p.Prime]
    {a b c : ℂ_[p]} {q : ℕ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hK : (a, b, c) ∉ mobiusPadicSetKq p q) :
    mobiusPeriodicPts a b c q \ mobiusFixedPts a b c = ∅ :=
  mobiusPeriodicPts_sdiff_fixedPts_eq_empty_of_mobiusK_ne_zero hb hc
    (mem_mobiusPadicSetKq_iff.not.mp hK)

/-- `ℂ_[p]` periodic-point dichotomy, degenerate case: if
`(a, b, c) ∈ 𝕂_q^{(p)}`, then `mobiusPeriodicPts a b c q = (mobiusBadSet a b c)ᶜ`. -/
theorem mobiusPadicPeriodicPts_eq_compl_badSet_of_mem_setKq {p : ℕ} [Fact p.Prime]
    {a b c : ℂ_[p]} {q : ℕ} (hb : b ≠ 0) (hK : (a, b, c) ∈ mobiusPadicSetKq p q) :
    mobiusPeriodicPts a b c q = (mobiusBadSet a b c)ᶜ :=
  mobiusPeriodicPts_eq_compl_badSet_of_mobiusK_eq_zero hb (mem_mobiusPadicSetKq_iff.mp hK)

/-- Repaired Theorem 10(a) on `𝕂^{(p)}`: when `(c - 1) ^ 2 + 4 * a * b ≠ 0`, any orbit outside
`Fix(f) ∪ 𝒫_p` converges to `x₂` if `‖α / β‖ < 1`, converges to `x₁` if `1 < ‖α / β‖`, and
has no limit in `ℂ_[p]` (in particular converging to neither fixed point) if `‖α / β‖ = 1`. -/
theorem tendsto_iterate_mobiusFun_padic_of_disc_ne_zero {p : ℕ} [Fact p.Prime]
    {a b c dDisc x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b) (hd0 : dDisc ≠ 0)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let α := (1 + c + dDisc) / 2
    let β := (1 + c - dDisc) / 2
    (‖α / β‖ < 1 → Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂)) ∧
      (1 < ‖α / β‖ → Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁)) ∧
      (‖α / β‖ = 1 →
        (¬ ∃ L : ℂ_[p], Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 L)) ∧
        ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁) ∧
        ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂)) := by
  intro x₁ x₂ α β
  have h2C : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2C hb hc hdDisc
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hx₂_mem : x₂ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inr rfl
  have hbx₁ : b * x₁ + c = α := by
    dsimp [x₁, α]
    field_simp [hb]
    ring
  have hbx₂ : b * x₂ + c = β := by
    dsimp [x₂, β]
    field_simp [hb]
    ring
  have h1bx₁ : 1 - b * x₁ = β := by
    dsimp [x₁, β]
    field_simp [hb]
    ring
  have h1bx₂ : 1 - b * x₂ = α := by
    dsimp [x₂, α]
    field_simp [hb]
    ring
  have hden₁ : b * x₁ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₁_mem
  have hden₂ : b * x₂ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₂_mem
  have hα0 : α ≠ 0 := hbx₁ ▸ hden₁
  have hβ0 : β ≠ 0 := hbx₂ ▸ hden₂
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro heq
    have hdiff : x₁ - x₂ = dDisc / b := by
      dsimp [x₁, x₂]
      field_simp [hb]
      ring
    rw [heq, sub_self] at hdiff
    exact hd0 ((div_eq_zero_iff.mp hdiff.symm).resolve_right hb)
  have hx_not_fix : x ∉ mobiusFixedPts a b c := fun h ↦ hx (Or.inl h)
  have hx_not_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inr h)
  have hxx₁ : x ≠ x₁ := fun h ↦ hx_not_fix (h ▸ hx₁_mem)
  have hxx₂ : x ≠ x₂ := fun h ↦ hx_not_fix (h ▸ hx₂_mem)
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hα_lt_β : ‖α‖ < ‖β‖ :=
      (div_lt_one (norm_pos_iff.mpr hβ0)).mp (by rwa [← norm_div])
    have hα₂_lt_β₂ : ‖(1 - b * x₂) / b‖ < ‖(b * x₂ + c) / b‖ := by
      rw [norm_div (1 - b * x₂) b, norm_div (b * x₂ + c) b, h1bx₂, hbx₂]
      exact div_lt_div_of_pos_right hα_lt_β (norm_pos_iff.mpr hb)
    have hmem : x ∉ mobiusBadSet a b c ∪ {x₁} := by
      rintro (hbad | rfl)
      · exact hx_not_bad hbad
      · exact hxx₁ rfl
    exact tendsto_iterate_mobiusFun_padic_of_alpha2_lt_beta2 hb hc hdDisc hα₂_lt_β₂ hmem
  · intro hgt
    have hβ_lt_α : ‖β‖ < ‖α‖ :=
      (one_lt_div (norm_pos_iff.mpr hβ0)).mp (by rwa [← norm_div])
    have hα₁_lt_β₁ : ‖(1 - b * x₁) / b‖ < ‖(b * x₁ + c) / b‖ := by
      rw [norm_div (1 - b * x₁) b, norm_div (b * x₁ + c) b, h1bx₁, hbx₁]
      exact div_lt_div_of_pos_right hβ_lt_α (norm_pos_iff.mpr hb)
    have hmem : x ∉ mobiusBadSet a b c ∪ {x₂} := by
      rintro (hbad | rfl)
      · exact hx_not_bad hbad
      · exact hxx₂ rfl
    exact tendsto_iterate_mobiusFun_padic_of_alpha_lt_beta hb hc hdDisc hα₁_lt_β₁ hmem
  · intro heq1
    have hno_lim :
        ¬ ∃ L : ℂ_[p], Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 L) := by
      rintro ⟨L, hlim⟩
      have hLx₂ : L ≠ x₂ := by
        rintro rfl
        have hsub21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂_ne.symm
        have hnum0 : Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x - x₂) atTop (𝓝 0) := by
          simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := x₂))
        have hden0 :
            Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x - x₁) atTop (𝓝 (x₂ - x₁)) :=
          hlim.sub tendsto_const_nhds
        have hdiv0 : Tendsto
            (fun n : ℕ ↦ ((mobiusFun a b c)^[n] x - x₂) / ((mobiusFun a b c)^[n] x - x₁))
            atTop (𝓝 (0 / (x₂ - x₁))) := hnum0.div hden0 hsub21
        rw [zero_div] at hdiv0
        have hnorm0 : Tendsto
            (fun n : ℕ ↦ ‖((mobiusFun a b c)^[n] x - x₂) / ((mobiusFun a b c)^[n] x - x₁)‖)
            atTop (𝓝 0) := by
          simpa only [norm_zero] using hdiv0.norm
        have hnorm_eq (n : ℕ) :
            ‖((mobiusFun a b c)^[n] x - x₂) / ((mobiusFun a b c)^[n] x - x₁)‖ =
              ‖(x - x₂) / (x - x₁)‖ := by
          rw [iterate_mobiusFun_sub_fixed_ratio hc hx₂_mem hx₁_mem hx_not_bad hxx₁ n,
            hbx₁, hbx₂, norm_mul, norm_pow, heq1, one_pow, one_mul]
        simp_rw [hnorm_eq] at hnorm0
        have hpos : 0 < ‖(x - x₂) / (x - x₁)‖ :=
          norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hxx₂) (sub_ne_zero.mpr hxx₁))
        exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds hnorm0)
      set t : ℕ → ℂ_[p] :=
        fun n ↦ ((mobiusFun a b c)^[n] x - x₁) / ((mobiusFun a b c)^[n] x - x₂)
      set T : ℂ_[p] := (L - x₁) / (L - x₂)
      have hLden : L - x₂ ≠ 0 := sub_ne_zero.mpr hLx₂
      have ht_lim : Tendsto t atTop (𝓝 T) :=
        (hlim.sub tendsto_const_nhds).div (hlim.sub tendsto_const_nhds) hLden
      have hba_norm : ‖β / α‖ = 1 := by
        rw [← inv_div α β, norm_inv, heq1, inv_one]
      have ht_norm (n : ℕ) : ‖t n‖ = ‖(x - x₁) / (x - x₂)‖ := by
        dsimp [t]
        rw [iterate_mobiusFun_sub_fixed_ratio hc hx₁_mem hx₂_mem hx_not_bad hxx₂ n,
          hbx₁, hbx₂, norm_mul, norm_pow, hba_norm, one_pow, one_mul]
      have hT_norm : ‖T‖ = ‖(x - x₁) / (x - x₂)‖ := by
        have ht_norm_lim : Tendsto (fun n : ℕ ↦ ‖t n‖) atTop (𝓝 ‖T‖) := ht_lim.norm
        simp_rw [ht_norm] at ht_norm_lim
        exact (tendsto_nhds_unique tendsto_const_nhds ht_norm_lim).symm
      have hT0 : T ≠ 0 := by
        rw [← norm_pos_iff, hT_norm]
        exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hxx₁) (sub_ne_zero.mpr hxx₂))
      have ht_succ (n : ℕ) : t (n + 1) = (β / α) * t n := by
        change ((mobiusFun a b c)^[n + 1] x - x₁) / ((mobiusFun a b c)^[n + 1] x - x₂) =
          (β / α) * (((mobiusFun a b c)^[n] x - x₁) / ((mobiusFun a b c)^[n] x - x₂))
        rw [iterate_mobiusFun_sub_fixed_ratio hc hx₁_mem hx₂_mem hx_not_bad hxx₂ (n + 1),
          iterate_mobiusFun_sub_fixed_ratio hc hx₁_mem hx₂_mem hx_not_bad hxx₂ n,
          hbx₁, hbx₂, pow_succ']
        ring
      have ht_succ_lim : Tendsto (fun n : ℕ ↦ t (n + 1)) atTop (𝓝 T) :=
        (tendsto_add_atTop_iff_nat 1).mpr ht_lim
      have ht_mul_lim : Tendsto (fun n : ℕ ↦ t (n + 1)) atTop (𝓝 ((β / α) * T)) := by
        simp_rw [ht_succ]
        exact tendsto_const_nhds.mul ht_lim
      have hmul_eq : (β / α) * T = T := tendsto_nhds_unique ht_mul_lim ht_succ_lim
      have hba_one : β / α = 1 := mul_right_cancel₀ hT0 (by simpa only [one_mul] using hmul_eq)
      have hβα_eq : β = α := (div_eq_one_iff_eq hα0).mp hba_one
      have hd_zero : dDisc = 0 := by
        have hdiff : α - β = dDisc := by
          dsimp [α, β]
          ring
        rw [hβα_eq, sub_self] at hdiff
        exact hdiff.symm
      exact hd0 hd_zero
    exact ⟨hno_lim, fun h ↦ hno_lim ⟨x₁, h⟩, fun h ↦ hno_lim ⟨x₂, h⟩⟩

/-- Sharp lower bound replacing Theorem 10(b) when `(c - 1) ^ 2 + 4 * a * b = 0`: because
`‖(n : ℂ_[p])‖ ≤ 1`, every point `x ∉ Fix(f) ∪ 𝒫_p` stays bounded away from the unique fixed
point `x₀ = (1 - c) / (2 * b)` by `min ‖w‖ ‖x - x₀‖ > 0` for all `n : ℕ`. -/
theorem norm_iterate_mobiusFun_sub_parabolic_ge {p : ℕ} [Fact p.Prime] {a b c x : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) (n : ℕ) :
    let x₀ := (1 - c) / (2 * b)
    let w := (c + 1) / (2 * b)
    0 < min ‖w‖ ‖x - x₀‖ ∧ min ‖w‖ ‖x - x₀‖ ≤ ‖(mobiusFun a b c)^[n] x - x₀‖ := by
  intro x₀ w
  have h2C : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hw0 : w ≠ 0 := parabolicStep_ne_zero h2C hb hc hd
  have hx_not_fix : x ∉ mobiusFixedPts a b c := fun h ↦ hx (Or.inl h)
  have hx_not_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inr h)
  have hxx₀ : x ≠ x₀ := by
    intro heq
    apply hx_not_fix
    rw [mobiusFixedPts_eq_singleton_of_disc_eq_zero h2C hb hc hd]
    exact heq
  have hmin_pos : 0 < min ‖w‖ ‖x - x₀‖ :=
    lt_min (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀))
  obtain ⟨hden0, hval⟩ := iterate_mobiusFun_sub_parabolic h2C hb hc hd hx_not_bad n
  change w + (n : ℂ_[p]) * (x - x₀) ≠ 0 at hden0
  change (mobiusFun a b c)^[n] x - x₀ = w * (x - x₀) / (w + (n : ℂ_[p]) * (x - x₀)) at hval
  have hden_le : ‖w + (n : ℂ_[p]) * (x - x₀)‖ ≤ max ‖w‖ ‖x - x₀‖ := by
    refine (PadicComplex.isNonarchimedean p w ((n : ℂ_[p]) * (x - x₀))).trans
      (max_le (le_max_left ‖w‖ ‖x - x₀‖) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one_padic n)).trans
      (le_max_right ‖w‖ ‖x - x₀‖)
  have hden_pos : 0 < ‖w + (n : ℂ_[p]) * (x - x₀)‖ := norm_pos_iff.mpr hden0
  have hprod_eq : min ‖w‖ ‖x - x₀‖ * max ‖w‖ ‖x - x₀‖ = ‖w‖ * ‖x - x₀‖ :=
    min_mul_max ‖w‖ ‖x - x₀‖
  have hnorm_val :
      ‖(mobiusFun a b c)^[n] x - x₀‖ =
        ‖w‖ * ‖x - x₀‖ / ‖w + (n : ℂ_[p]) * (x - x₀)‖ := by
    rw [hval, norm_div (w * (x - x₀)) _, norm_mul w _]
  refine ⟨hmin_pos, ?_⟩
  rw [hnorm_val, le_div_iff₀ hden_pos, ← hprod_eq]
  exact mul_le_mul_of_nonneg_left hden_le hmin_pos.le

/-- Non-convergence of every non-fixed orbit in `ℂ_[p]` when `(c - 1) ^ 2 + 4 * a * b = 0`,
refuting the parabolic convergence statement of Theorem 10(b). -/
theorem not_tendsto_iterate_mobiusFun_padic_of_disc_eq_zero {p : ℕ} [Fact p.Prime]
    {a b c x : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b) (hd : (c - 1) ^ 2 + 4 * a * b = 0)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c) / (2 * b))) := by
  set x₀ := (1 - c) / (2 * b)
  intro hlim
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖(mobiusFun a b c)^[n] x - x₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hmin_pos : 0 < min ‖(c + 1) / (2 * b)‖ ‖x - x₀‖ :=
    (norm_iterate_mobiusFun_sub_parabolic_ge hb hc hd hx 0).1
  have hle : min ‖(c + 1) / (2 * b)‖ ‖x - x₀‖ ≤ 0 :=
    ge_of_tendsto hnorm_lim (Eventually.of_forall fun n ↦
      (norm_iterate_mobiusFun_sub_parabolic_ge hb hc hd hx n).2)
  exact hmin_pos.not_ge hle

end PeriodicAndSetK

end Papers.arxiv_2304_04001

