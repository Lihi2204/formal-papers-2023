module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. T. Aliev, U. A. Rozikov, "Dynamical systems of Möbius transformation: real, p-adic and
complex variables", arXiv:2304.04001, https://arxiv.org/abs/2304.04001. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.Complex
public import Papers.arxiv_2304_04001.Algebra

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Complex p-adic Siegel Disks and Basins of Attraction for Möbius Transformations

Siegel disks, maximal Siegel disks, basins of attraction, radial transition maps `ψ_α` and
`φ_{α,β}`, periodic parameter loci `𝕂_q^{(p)}` and `𝕂^{(p)}`, fixed-point existence over `ℂ_[p]`,
non-vacuity witnesses for the `|f'(x_i)|_p = 1` Siegel-disk dichotomy, and repaired basin-of-
attraction characterizations for `x ↦ (x + a) / (b * x + c)` (`b ≠ 0`, `c ≠ a * b`) over `ℂ_[p]`.

## Main declarations

* `Papers.arxiv_2304_04001.mobiusAttractorBasin`,
  `Papers.arxiv_2304_04001.IsMobiusSiegelDisk`,
  `Papers.arxiv_2304_04001.maxMobiusSiegelDisk`: basin of attraction, Siegel disks, and maximal
  Siegel disk.
* `Papers.arxiv_2304_04001.psiAlpha`, `Papers.arxiv_2304_04001.phiAlphaBeta`: piecewise radial
  transition maps.
* `Papers.arxiv_2304_04001.mobiusPadicSetKq`, `Papers.arxiv_2304_04001.mobiusPadicSetK`:
  `p`-adic periodic parameter sets `𝕂_q^{(p)}` and non-periodic complement `𝕂^{(p)}`.
* `Papers.arxiv_2304_04001.exists_sq_eq_disc_padic`,
  `Papers.arxiv_2304_04001.mobiusFixedPts_nonempty_padic`: existence of fixed points over the
  algebraically closed field `ℂ_[p]`.
* `Papers.arxiv_2304_04001.maxMobiusSiegelDisk_eq_ball_of_c1`,
  `Papers.arxiv_2304_04001.maxMobiusSiegelDisk_disjoint_or_eq_of_c1`,
  `Papers.arxiv_2304_04001.c1_disjoint_witness_padic`,
  `Papers.arxiv_2304_04001.c1_eq_witness_padic`: maximal Siegel disks, disjointness/coincidence
  dichotomy under `\label{c1}`, and non-vacuity witnesses over `ℂ_[3]`.
* `Papers.arxiv_2304_04001.sphere_subset_mobiusAttractorBasin_of_c2`,
  `Papers.arxiv_2304_04001.iUnion_sphere_subset_mobiusAttractorBasin_of_c2`,
  `Papers.arxiv_2304_04001.mobiusAttractorBasin_eq_compl_of_deriv_lt_one`,
  `Papers.arxiv_2304_04001.mobiusAttractorBasin_eq_compl_of_c2`,
  `Papers.arxiv_2304_04001.c2_witness_padic`: attracting spheres, repaired basin of
  attraction `ℂ_[p] \ (𝒫_p ∪ {x₂})`, and non-vacuity witness over `ℂ_[3]`.

## Source correspondence

* `AR-p-adic_2.tex`, Section 4.1 (`\label{m3}`, Theorem 4, and fixed-point existence on `ℂ_[p]`).

## Formalization notes

* `\label{spminus}` (Theorem 6) omits the backward pole orbit `𝒫_p \ {x̂}`.
-/

public section

namespace Papers.arxiv_2304_04001

open Filter Metric Set
open scoped Topology

section Definitions

/-- Basin of attraction of `x₀` for `mobiusFun a b c`, restricted to points outside
`mobiusBadSet a b c` (where the forward trajectory is everywhere defined). -/
def mobiusAttractorBasin {K : Type*} [Field K] [TopologicalSpace K] (a b c x₀ : K) : Set K :=
  {x : K | x ∉ mobiusBadSet a b c ∧ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₀)}

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusAttractorBasin`. -/
theorem mobiusAttractorBasin_def {K : Type*} [Field K] [TopologicalSpace K] (a b c x₀ : K) :
    mobiusAttractorBasin a b c x₀ =
      {x : K | x ∉ mobiusBadSet a b c ∧
        Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₀)} := by
  rfl

@[simp, grind =]
theorem mem_mobiusAttractorBasin_iff {K : Type*} [Field K] [TopologicalSpace K]
    {a b c x₀ x : K} :
    x ∈ mobiusAttractorBasin a b c x₀ ↔
      x ∉ mobiusBadSet a b c ∧ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₀) := by
  exact Iff.rfl

/-- `Metric.ball x₀ r` is a Siegel disk of `mobiusFun a b c` centered at `x₀` when `0 < r`,
`mobiusFun a b c` has no pole in `Metric.ball x₀ r`, and every sphere `Metric.sphere x₀ ρ`
(`ρ < r`) is invariant under all forward iterates. -/
def IsMobiusSiegelDisk {K : Type*} [NormedField K] (a b c x₀ : K) (r : ℝ) : Prop :=
  0 < r ∧ (∀ x ∈ ball x₀ r, x ≠ -c / b) ∧
    ∀ ρ < r, ∀ x ∈ sphere x₀ ρ, ∀ n : ℕ, (mobiusFun a b c)^[n] x ∈ sphere x₀ ρ

/-- Definitional unfolding of `Papers.arxiv_2304_04001.IsMobiusSiegelDisk`. -/
theorem isMobiusSiegelDisk_def {K : Type*} [NormedField K] (a b c x₀ : K) (r : ℝ) :
    IsMobiusSiegelDisk a b c x₀ r =
      (0 < r ∧ (∀ x ∈ ball x₀ r, x ≠ -c / b) ∧
        ∀ ρ < r, ∀ x ∈ sphere x₀ ρ, ∀ n : ℕ, (mobiusFun a b c)^[n] x ∈ sphere x₀ ρ) := by
  rfl

@[simp, grind =]
theorem isMobiusSiegelDisk_iff {K : Type*} [NormedField K] {a b c x₀ : K} {r : ℝ} :
    IsMobiusSiegelDisk a b c x₀ r ↔
      0 < r ∧ (∀ x ∈ ball x₀ r, x ≠ -c / b) ∧
        ∀ ρ < r, ∀ x ∈ sphere x₀ ρ, ∀ n : ℕ, (mobiusFun a b c)^[n] x ∈ sphere x₀ ρ := by
  exact Iff.rfl

/-- Maximal Siegel disk `SI(x₀)` of `mobiusFun a b c` centered at `x₀`: the union of all Siegel
disks centered at `x₀`. -/
def maxMobiusSiegelDisk {K : Type*} [NormedField K] (a b c x₀ : K) : Set K :=
  ⋃ r ∈ {r : ℝ | IsMobiusSiegelDisk a b c x₀ r}, ball x₀ r

/-- Definitional unfolding of `Papers.arxiv_2304_04001.maxMobiusSiegelDisk`. -/
theorem maxMobiusSiegelDisk_def {K : Type*} [NormedField K] (a b c x₀ : K) :
    maxMobiusSiegelDisk a b c x₀ = ⋃ r ∈ {r : ℝ | IsMobiusSiegelDisk a b c x₀ r}, ball x₀ r := by
  rfl

@[simp, grind =]
theorem mem_maxMobiusSiegelDisk_iff {K : Type*} [NormedField K] {a b c x₀ x : K} :
    x ∈ maxMobiusSiegelDisk a b c x₀ ↔
      ∃ r : ℝ, IsMobiusSiegelDisk a b c x₀ r ∧ x ∈ ball x₀ r := by
  simp [maxMobiusSiegelDisk_def]

/-- Piecewise radial transition function `ψ_α` associated to a parabolic fixed point. -/
noncomputable def psiAlpha (α αStar r : ℝ) : ℝ :=
  if r < α then r else if r = α then αStar else α

/-- Definitional unfolding of `Papers.arxiv_2304_04001.psiAlpha`. -/
theorem psiAlpha_def (α αStar r : ℝ) :
    psiAlpha α αStar r = if r < α then r else if r = α then αStar else α := by
  rfl

@[simp]
theorem psiAlpha_of_lt {α αStar r : ℝ} (hr : r < α) : psiAlpha α αStar r = r := by
  simp [psiAlpha_def, hr]

@[simp]
theorem psiAlpha_self (α αStar : ℝ) : psiAlpha α αStar α = αStar := by
  simp [psiAlpha_def]

@[simp]
theorem psiAlpha_of_gt {α αStar r : ℝ} (hr : α < r) : psiAlpha α αStar r = α := by
  simp [psiAlpha_def, hr.not_gt, hr.ne']

/-- Piecewise radial transition function `φ_{α,β}` associated to two fixed points. -/
noncomputable def phiAlphaBeta (α β βStar r : ℝ) : ℝ :=
  if r < β then (α / β) * r else if r = β then βStar else α

/-- Definitional unfolding of `Papers.arxiv_2304_04001.phiAlphaBeta`. -/
theorem phiAlphaBeta_def (α β βStar r : ℝ) :
    phiAlphaBeta α β βStar r = if r < β then (α / β) * r else if r = β then βStar else α := by
  rfl

@[simp]
theorem phiAlphaBeta_of_lt {α β βStar r : ℝ} (hr : r < β) :
    phiAlphaBeta α β βStar r = (α / β) * r := by
  simp [phiAlphaBeta_def, hr]

@[simp]
theorem phiAlphaBeta_self (α β βStar : ℝ) : phiAlphaBeta α β βStar β = βStar := by
  simp [phiAlphaBeta_def]

@[simp]
theorem phiAlphaBeta_of_gt {α β βStar r : ℝ} (hr : β < r) : phiAlphaBeta α β βStar r = α := by
  simp [phiAlphaBeta_def, hr.not_gt, hr.ne']

/-- Parameter locus `𝕂_q^{(p)} ⊆ ℂ_[p]³` where `mobiusK a b c q = 0`. -/
def mobiusPadicSetKq (p : ℕ) [Fact p.Prime] (q : ℕ) : Set (ℂ_[p] × ℂ_[p] × ℂ_[p]) :=
  {t : ℂ_[p] × ℂ_[p] × ℂ_[p] | mobiusK t.1 t.2.1 t.2.2 q = 0}

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusPadicSetKq`. -/
theorem mobiusPadicSetKq_def (p : ℕ) [Fact p.Prime] (q : ℕ) :
    mobiusPadicSetKq p q = {t : ℂ_[p] × ℂ_[p] × ℂ_[p] | mobiusK t.1 t.2.1 t.2.2 q = 0} := by
  rfl

@[simp, grind =]
theorem mem_mobiusPadicSetKq_iff {p : ℕ} [Fact p.Prime] {q : ℕ} {t : ℂ_[p] × ℂ_[p] × ℂ_[p]} :
    t ∈ mobiusPadicSetKq p q ↔ mobiusK t.1 t.2.1 t.2.2 q = 0 := by
  exact Iff.rfl

/-- Non-periodic `p`-adic parameter locus `𝕂^{(p)} = ℂ_[p]³ \ ⋃ q ≥ 2, 𝕂_q^{(p)}`. -/
def mobiusPadicSetK (p : ℕ) [Fact p.Prime] : Set (ℂ_[p] × ℂ_[p] × ℂ_[p]) :=
  {t : ℂ_[p] × ℂ_[p] × ℂ_[p] | ∀ q ≥ 2, mobiusK t.1 t.2.1 t.2.2 q ≠ 0}

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusPadicSetK`. -/
theorem mobiusPadicSetK_def (p : ℕ) [Fact p.Prime] :
    mobiusPadicSetK p = {t : ℂ_[p] × ℂ_[p] × ℂ_[p] | ∀ q ≥ 2, mobiusK t.1 t.2.1 t.2.2 q ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_mobiusPadicSetK_iff {p : ℕ} [Fact p.Prime] {t : ℂ_[p] × ℂ_[p] × ℂ_[p]} :
    t ∈ mobiusPadicSetK p ↔ ∀ q ≥ 2, mobiusK t.1 t.2.1 t.2.2 q ≠ 0 := by
  exact Iff.rfl

/-- Characterization of `mobiusPadicSetK p` as the complement of `⋃ q ≥ 2, mobiusPadicSetKq p q`. -/
theorem mobiusPadicSetK_eq_compl_iUnion (p : ℕ) [Fact p.Prime] :
    mobiusPadicSetK p = (⋃ (q : ℕ) (_ : 2 ≤ q), mobiusPadicSetKq p q)ᶜ := by
  ext t
  simp [mobiusPadicSetK_def, mobiusPadicSetKq_def]

end Definitions

section UltrametricHelpers

/-- Ultrametric domination: if `‖y‖ < ‖x‖`, then `‖x + y‖ = ‖x‖`. -/
theorem norm_add_eq_left_of_norm_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hne : dist x 0 ≠ dist 0 (-y) := by
    simpa only [dist_zero_right, dist_zero_left, norm_neg] using h.ne'
  have hmax := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x 0 (-y) hne
  simp only [dist_eq_norm, sub_zero, sub_neg_eq_add] at hmax
  rw [zero_add] at hmax
  rw [hmax, max_eq_left h.le]

/-- Every natural number has `p`-adic norm at most `1` in `ℂ_[p]`. -/
theorem norm_natCast_le_one_padic {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (PadicComplex.isNonarchimedean p (n : ℂ_[p]) 1).trans (max_le ih (by simp))

/-- Distance from a point `x₀` to the pole `-c / b` when `b ≠ 0`. -/
theorem fixedPt_dist_pole {K : Type*} [NormedField K] {b c x₀ : K} (hb : b ≠ 0) :
    dist x₀ (-c / b) = ‖(b * x₀ + c) / b‖ := by
  rw [dist_eq_norm]
  have hsub : x₀ - -c / b = (b * x₀ + c) / b := by
    field_simp [hb]
    ring
  rw [hsub]

/-- At a fixed point `x₀`, `IsMobiusSiegelDisk a b c x₀ r` is equivalent to requiring sphere
invariance only on positive radii `ρ ∈ Set.Ioo 0 r`. -/
theorem isMobiusSiegelDisk_iff_pos_radius {K : Type*} [NormedField K] {a b c x₀ : K}
    (hx₀ : x₀ ∈ mobiusFixedPts a b c) {r : ℝ} :
    IsMobiusSiegelDisk a b c x₀ r ↔
      0 < r ∧ (∀ x ∈ ball x₀ r, x ≠ -c / b) ∧
        ∀ ρ ∈ Set.Ioo 0 r, ∀ x ∈ sphere x₀ ρ, ∀ n : ℕ, (mobiusFun a b c)^[n] x ∈ sphere x₀ ρ := by
  rw [isMobiusSiegelDisk_iff]
  refine ⟨fun ⟨hr, hpole, hsph⟩ ↦ ⟨hr, hpole, fun ρ hρ ↦ hsph ρ hρ.2⟩,
    fun ⟨hr, hpole, hsph⟩ ↦ ⟨hr, hpole, fun ρ hρ x hx n ↦ ?_⟩⟩
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · exact absurd (mem_sphere.mp hx) (hneg.trans_le (dist_nonneg (x := x) (y := x₀))).ne'
  · have hxx₀ : x = x₀ := dist_eq_zero.mp (mem_sphere.mp hx)
    subst hxx₀
    rw [(mem_mobiusFixedPts_iff.mp hx₀).2.iterate n, mem_sphere, dist_self]
  · exact hsph ρ ⟨hpos, hρ⟩ x hx n

/-- On `ℂ_[p]` at a fixed point `x₀`, sphere invariance on `Metric.ball x₀ r` (`0 < r`)
automatically implies pole avoidance on `Metric.ball x₀ r`. -/
theorem isMobiusSiegelDisk_iff_of_fixedPt {p : ℕ} [Fact p.Prime] {a b c x₀ : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hx₀ : x₀ ∈ mobiusFixedPts a b c) {r : ℝ} :
    IsMobiusSiegelDisk a b c x₀ r ↔
      0 < r ∧ ∀ ρ < r, ∀ x ∈ sphere x₀ ρ, ∀ n : ℕ, (mobiusFun a b c)^[n] x ∈ sphere x₀ ρ := by
  rw [isMobiusSiegelDisk_iff]
  refine ⟨fun ⟨hr, _, hsph⟩ ↦ ⟨hr, hsph⟩, fun ⟨hr, hsph⟩ ↦ ⟨hr, ?_, hsph⟩⟩
  intro x hx_ball hx_pole
  have hρ_pos : 0 < dist (-c / b) x₀ := dist_pos.mpr (mem_mobiusFixedPts_iff.mp hx₀).1.symm
  have hρ_lt : dist (-c / b) x₀ < r := by
    rw [← hx_pole]
    exact mem_ball.mp hx_ball
  set ρ : ℝ := dist (-c / b) x₀
  set α : ℝ := ‖(1 - b * x₀) / b‖
  have hα_pos : 0 < α := norm_pos_iff.mpr (div_ne_zero (one_sub_mul_fixed_ne_zero hc hx₀) hb)
  obtain ⟨z, hz0, hzlt⟩ := NormedField.exists_norm_lt (ℂ_[p]) (lt_min hρ_pos hα_pos)
  have hz_lt_ρ : ‖z‖ < ρ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz_lt_α : ‖z‖ < α := lt_of_lt_of_le hzlt (min_le_right _ _)
  set y : ℂ_[p] := (-c / b) + z
  have hy_sub : y - x₀ = (-c / b - x₀) + z := by ring
  have hy_norm : ‖y - x₀‖ = ρ := by
    rw [hy_sub, norm_add_eq_left_of_norm_lt]
    · simp [ρ, dist_eq_norm]
    · simpa [ρ, dist_eq_norm] using hz_lt_ρ
  have hy_sph : y ∈ sphere x₀ ρ := by rwa [mem_sphere, dist_eq_norm]
  have hy_ne_pole : y ≠ -c / b := by
    intro heq
    have hz_zero : z = 0 := by
      dsimp [y] at heq
      linear_combination heq
    exact (norm_pos_iff.mp hz0) hz_zero
  have hstep := mobiusFun_sub_fixed_eq hb hc hx₀ hy_ne_pole
  have hden_eq : (b * x₀ + c) / b + (y - x₀) = z := by
    dsimp [y]
    field_simp [hb]
    ring
  rw [hden_eq] at hstep
  have hfy_norm : ‖mobiusFun a b c y - x₀‖ = ρ * (α / ‖z‖) := by
    rw [hstep, norm_div, norm_mul, hy_norm]
    dsimp [α]
    ring
  have hfy_sph := hsph ρ hρ_lt y hy_sph 1
  rw [Function.iterate_one, mem_sphere, dist_eq_norm, hfy_norm] at hfy_sph
  have hdiv1 : α / ‖z‖ > 1 := (one_lt_div hz0).mpr hz_lt_α
  have hgt : ρ * (α / ‖z‖) > ρ := lt_mul_of_one_lt_right hρ_pos hdiv1
  exact hgt.ne' hfy_sph

/-- Every ball `Metric.ball x₀ r` of positive radius `r ≤ ‖(b * x₀ + c) / b‖` centered at an
indifferent fixed point `x₀` is a Siegel disk of `mobiusFun a b c`. -/
theorem isMobiusSiegelDisk_of_indifferent_le {p : ℕ} [Fact p.Prime] {a b c x₀ : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hx₀ : x₀ ∈ mobiusFixedPts a b c)
    (hind : ‖(1 - b * x₀) / (b * x₀ + c)‖ = 1)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ ‖(b * x₀ + c) / b‖) :
    IsMobiusSiegelDisk a b c x₀ r := by
  set R : ℝ := ‖(b * x₀ + c) / b‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (div_ne_zero (mul_fixed_add_ne_zero hc hx₀) hb)
  have hα_eq_R : ‖(1 - b * x₀) / b‖ = R := by
    have h1 : ‖(1 - b * x₀) / b‖ = ‖(1 - b * x₀) / (b * x₀ + c)‖ * R := by
      dsimp [R]
      rw [← norm_mul]
      congr 1
      have hden0 : b * x₀ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₀
      field_simp [hb, hden0]
    rw [h1, hind, one_mul]
  have hpole : ∀ x ∈ ball x₀ r, x ≠ -c / b := by
    intro x hx_ball heq
    have hd_lt : dist x₀ (-c / b) < r := by
      rw [← heq, dist_comm]
      exact mem_ball.mp hx_ball
    rw [fixedPt_dist_pole hb] at hd_lt
    exact (hd_lt.trans_le hr_le).not_ge le_rfl
  refine ⟨hr_pos, hpole, fun ρ hρ x hx_sph n ↦ ?_⟩
  have hρ_lt_R : ρ < R := hρ.trans_le hr_le
  induction n generalizing x with
  | zero => exact hx_sph
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hx_ne : x ≠ -c / b :=
      hpole x (mem_ball.mpr (by rw [mem_sphere.mp hx_sph]; exact hρ))
    have hstep := mobiusFun_sub_fixed_eq hb hc hx₀ hx_ne
    have hx_norm : ‖x - x₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hx_sph
    have hden_norm : ‖(b * x₀ + c) / b + (x - x₀)‖ = R :=
      norm_add_eq_left_of_norm_lt (by rw [hx_norm]; exact hρ_lt_R)
    have hfx_sph : mobiusFun a b c x ∈ sphere x₀ ρ := by
      rw [mem_sphere, dist_eq_norm, hstep, norm_div, norm_mul, hx_norm, hα_eq_R, hden_norm,
        mul_div_cancel_right₀ _ hR_pos.ne']
    exact ih (mobiusFun a b c x) hfx_sph

/-- At an indifferent fixed point `x₀`, the maximal Siegel disk `SI(x₀)` equals
`Metric.ball x₀ ‖(b * x₀ + c) / b‖`. -/
theorem maxMobiusSiegelDisk_eq_ball_of_indifferent {p : ℕ} [Fact p.Prime] {a b c x₀ : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hx₀ : x₀ ∈ mobiusFixedPts a b c)
    (hind : ‖(1 - b * x₀) / (b * x₀ + c)‖ = 1) :
    maxMobiusSiegelDisk a b c x₀ = ball x₀ ‖(b * x₀ + c) / b‖ := by
  set R : ℝ := ‖(b * x₀ + c) / b‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (div_ne_zero (mul_fixed_add_ne_zero hc hx₀) hb)
  have hdisk_R : IsMobiusSiegelDisk a b c x₀ R :=
    isMobiusSiegelDisk_of_indifferent_le hb hc hx₀ hind hR_pos le_rfl
  ext x
  rw [mem_maxMobiusSiegelDisk_iff]
  constructor
  · rintro ⟨r, hr_disk, hx_ball⟩
    have hr_le : r ≤ R := by
      by_contra hgt
      push Not at hgt
      have hpole_mem : -c / b ∈ ball x₀ r := by
        rw [mem_ball, dist_comm, fixedPt_dist_pole hb]
        exact hgt
      exact (isMobiusSiegelDisk_iff.mp hr_disk).2.1 (-c / b) hpole_mem rfl
    exact ball_subset_ball hr_le hx_ball
  · intro hx_ball
    exact ⟨R, hdisk_R, hx_ball⟩

end UltrametricHelpers

section SiegelDisksAndAttractor

/-- Existence of a square root `dDisc` of the discriminant `(c - 1) ^ 2 + 4 * a * b` in the
algebraically closed field `ℂ_[p]`. -/
theorem exists_sq_eq_disc_padic {p : ℕ} [Fact p.Prime] (a b c : ℂ_[p]) :
    ∃ dDisc : ℂ_[p], dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by
  obtain ⟨dDisc, hdDisc⟩ := IsAlgClosed.isSquare ((c - 1) ^ 2 + 4 * a * b)
  exact ⟨dDisc, by rw [sq, ← hdDisc]⟩

/-- Because `ℂ_[p]` is algebraically closed, `mobiusFun a b c` always has at least one fixed
point outside `-c / b` whenever `b ≠ 0` and `c ≠ a * b`. -/
theorem mobiusFixedPts_nonempty_padic {p : ℕ} [Fact p.Prime] {a b c : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) : (mobiusFixedPts a b c).Nonempty := by
  obtain ⟨dDisc, hdDisc⟩ := exists_sq_eq_disc_padic a b c
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  rw [mobiusFixedPts_eq_pair_of_sq h2 hb hc hdDisc]
  exact Set.insert_nonempty _ _

/-- Maximal Siegel disk characterization under condition `\label{c1}` (`|b / √(c - a * b)|_p < 1`
and `|f'(x_i)|_p = 1` for `i = 1, 2`): for `ε_c = ‖dDet / b‖ - 1 > 0`,
`SI(x_i) = Metric.ball x_i (1 + ε_c)`. -/
theorem maxMobiusSiegelDisk_eq_ball_of_c1 {p : ℕ} [Fact p.Prime] {a b c dDet dDisc : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hdDet : dDet ^ 2 = c - a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hbd : ‖b / dDet‖ < 1)
    (hdx₁ : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ = 1)
    (hdx₂ : ‖(c - a * b) / (b * ((1 - c - dDisc) / (2 * b)) + c) ^ 2‖ = 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let εc := ‖dDet / b‖ - 1
    0 < εc ∧
      maxMobiusSiegelDisk a b c x₁ = ball x₁ (1 + εc) ∧
      maxMobiusSiegelDisk a b c x₂ = ball x₂ (1 + εc) := by
  intro x₁ x₂ εc
  have h2 : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2 hb hc hdDisc
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hx₂_mem : x₂ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inr rfl
  have hdDet0 : dDet ≠ 0 := by
    intro h0
    apply hc
    rw [h0, zero_pow two_ne_zero] at hdDet
    linear_combination -hdDet
  have hR_gt_one : 1 < ‖dDet / b‖ := by
    rw [norm_div] at hbd ⊢
    exact (one_lt_div (norm_pos_iff.mpr hb)).mpr ((div_lt_one (norm_pos_iff.mpr hdDet0)).mp hbd)
  have hnorm_bxc (x₀ : ℂ_[p]) (hx₀ : x₀ ∈ mobiusFixedPts a b c)
      (hdx : ‖(c - a * b) / (b * x₀ + c) ^ 2‖ = 1) :
      ‖(b * x₀ + c) / b‖ = 1 + εc := by
    have hden0 : b * x₀ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₀
    rw [norm_div, norm_pow, ← hdDet, norm_pow,
      div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden0))] at hdx
    have hsq_eq : ‖b * x₀ + c‖ ^ 2 = ‖dDet‖ ^ 2 := hdx.symm
    have hnorm_eq : ‖b * x₀ + c‖ = ‖dDet‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    have hε : 1 + εc = ‖dDet / b‖ := by dsimp [εc]; ring
    rw [hε, norm_div, norm_div, hnorm_eq]
  have hind (x₀ : ℂ_[p]) (hx₀ : x₀ ∈ mobiusFixedPts a b c)
      (hdx : ‖(c - a * b) / (b * x₀ + c) ^ 2‖ = 1) :
      ‖(1 - b * x₀) / (b * x₀ + c)‖ = 1 := by
    have hden0 : b * x₀ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₀
    have heq : (1 - b * x₀) / (b * x₀ + c) = (c - a * b) / (b * x₀ + c) ^ 2 := by
      rw [← one_sub_mul_fixed_mul_add_eq hx₀]
      field_simp [hden0]
    rwa [heq]
  refine ⟨sub_pos.mpr hR_gt_one, ?_, ?_⟩
  · rw [maxMobiusSiegelDisk_eq_ball_of_indifferent hb hc hx₁_mem (hind x₁ hx₁_mem hdx₁),
      hnorm_bxc x₁ hx₁_mem hdx₁]
  · rw [maxMobiusSiegelDisk_eq_ball_of_indifferent hb hc hx₂_mem (hind x₂ hx₂_mem hdx₂),
      hnorm_bxc x₂ hx₂_mem hdx₂]

/-- Ultrametric dichotomy between the maximal Siegel disks `SI(x₁)` and `SI(x₂)` under
condition `\label{c1}`: they are disjoint when `1 + ε_c ≤ ‖dDisc / b‖` and equal when
`‖dDisc / b‖ < 1 + ε_c`. -/
theorem maxMobiusSiegelDisk_disjoint_or_eq_of_c1 {p : ℕ} [Fact p.Prime] {a b c dDet dDisc : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hdDet : dDet ^ 2 = c - a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (hbd : ‖b / dDet‖ < 1)
    (hdx₁ : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ = 1)
    (hdx₂ : ‖(c - a * b) / (b * ((1 - c - dDisc) / (2 * b)) + c) ^ 2‖ = 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let εc := ‖dDet / b‖ - 1
    (1 + εc ≤ ‖dDisc / b‖ →
        Disjoint (maxMobiusSiegelDisk a b c x₁) (maxMobiusSiegelDisk a b c x₂)) ∧
      (‖dDisc / b‖ < 1 + εc → maxMobiusSiegelDisk a b c x₁ = maxMobiusSiegelDisk a b c x₂) := by
  intro x₁ x₂ εc
  obtain ⟨_, hS1, hS2⟩ := maxMobiusSiegelDisk_eq_ball_of_c1 hb hc hdDet hdDisc hbd hdx₁ hdx₂
  have hdiff : x₁ - x₂ = dDisc / b := by
    dsimp [x₁, x₂]
    field_simp [hb]
    ring
  have hdist : dist x₁ x₂ = ‖dDisc / b‖ := by rw [dist_eq_norm, hdiff]
  rw [hS1, hS2]
  constructor
  · intro hge
    rw [Set.disjoint_iff]
    intro y ⟨hy1, hy2⟩
    have h1 : dist x₁ y < 1 + εc := by
      rw [dist_comm]
      exact mem_ball.mp hy1
    have h2 : dist y x₂ < 1 + εc := mem_ball.mp hy2
    have htri := (IsUltrametricDist.dist_triangle_max x₁ y x₂).trans_lt (max_lt h1 h2)
    rw [hdist] at htri
    exact hge.not_gt htri
  · intro hlt
    have hx₂_mem : x₂ ∈ ball x₁ (1 + εc) := by
      rw [mem_ball, dist_comm, hdist]
      exact hlt
    exact IsUltrametricDist.ball_eq_of_mem hx₂_mem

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

/-- Non-vacuity witness over `ℂ_[3]` for Theorem 3 and the disjoint branch of
Theorem 4 at `(a, b, c) = (0, 3, 2)` and `dDisc = 1`. -/
theorem c1_disjoint_witness_padic :
    ∃ dDet : ℂ_[3],
      let a : ℂ_[3] := 0
      let b : ℂ_[3] := 3
      let c : ℂ_[3] := 2
      let dDisc : ℂ_[3] := 1
      let x₁ := (1 - c + dDisc) / (2 * b)
      let x₂ := (1 - c - dDisc) / (2 * b)
      let εc := ‖dDet / b‖ - 1
      b ≠ 0 ∧ c ≠ a * b ∧ dDet ^ 2 = c - a * b ∧ dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧
        ‖b / dDet‖ < 1 ∧
        ‖(c - a * b) / (b * x₁ + c) ^ 2‖ = 1 ∧
        ‖(c - a * b) / (b * x₂ + c) ^ 2‖ = 1 ∧
        0 < εc ∧ 1 + εc ≤ ‖dDisc / b‖ ∧
        maxMobiusSiegelDisk a b c x₁ = ball x₁ (1 + εc) ∧
        maxMobiusSiegelDisk a b c x₂ = ball x₂ (1 + εc) ∧
        Disjoint (maxMobiusSiegelDisk a b c x₁) (maxMobiusSiegelDisk a b c x₂) := by
  obtain ⟨dDet, hdDet_mul⟩ := IsAlgClosed.isSquare (2 : ℂ_[3])
  refine ⟨dDet, ?_⟩
  intro a b c dDisc x₁ x₂ εc
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hdDet : dDet ^ 2 = c - a * b := by
    rw [sq, ← hdDet_mul]
    norm_num [a, b, c]
  have hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by norm_num [a, b, c, dDisc]
  have h2_norm : ‖(2 : ℂ_[3])‖ = 1 :=
    norm_int_coprime_three (k := 2) (by decide)
  have hdDet_norm : ‖dDet‖ = 1 := by
    have hsq : ‖dDet‖ ^ 2 = 1 ^ 2 := by
      rw [← norm_pow, hdDet]
      have hsub : c - a * b = 2 := by norm_num [a, b, c]
      rw [hsub, h2_norm, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hb_norm : ‖b‖ = (3 : ℝ)⁻¹ := norm_three_eq
  have hbd : ‖b / dDet‖ < 1 := by
    rw [norm_div, hb_norm, hdDet_norm, div_one]
    norm_num
  have hdx₁ : ‖(c - a * b) / (b * x₁ + c) ^ 2‖ = 1 := by
    have hden : b * x₁ + c = 2 := by
      dsimp [x₁, a, b, c, dDisc]
      norm_num
    have hnum : c - a * b = 2 := by norm_num [a, b, c]
    rw [hnum, hden, norm_div, norm_pow, h2_norm]
    norm_num
  have hdx₂ : ‖(c - a * b) / (b * x₂ + c) ^ 2‖ = 1 := by
    have hden : b * x₂ + c = 1 := by
      dsimp [x₂, a, b, c, dDisc]
      norm_num
    have hnum : c - a * b = 2 := by norm_num [a, b, c]
    rw [hnum, hden, norm_div, norm_pow, norm_one, one_pow, div_one, h2_norm]
  have hε_eq : 1 + εc = 3 := by
    dsimp [εc]
    rw [norm_div, hdDet_norm, hb_norm]
    norm_num
  have hdisc_div : ‖dDisc / b‖ = 3 := by
    dsimp [dDisc]
    rw [norm_div, norm_one, hb_norm]
    norm_num
  have hle : 1 + εc ≤ ‖dDisc / b‖ := by rw [hε_eq, hdisc_div]
  obtain ⟨hε_pos, hS1, hS2⟩ :=
    maxMobiusSiegelDisk_eq_ball_of_c1 hb hc hdDet hdDisc hbd hdx₁ hdx₂
  have hdisj :=
    (maxMobiusSiegelDisk_disjoint_or_eq_of_c1 hb hc hdDet hdDisc hbd hdx₁ hdx₂).1 hle
  exact ⟨hb, hc, hdDet, hdDisc, hbd, hdx₁, hdx₂, hε_pos, hle, hS1, hS2, hdisj⟩

/-- Non-vacuity witness over `ℂ_[3]` for Theorem 3 and the equality branch of
Theorem 4 at `(a, b, c) = (1, 3, 1)`. -/
theorem c1_eq_witness_padic :
    ∃ dDet dDisc : ℂ_[3],
      let a : ℂ_[3] := 1
      let b : ℂ_[3] := 3
      let c : ℂ_[3] := 1
      let x₁ := (1 - c + dDisc) / (2 * b)
      let x₂ := (1 - c - dDisc) / (2 * b)
      let εc := ‖dDet / b‖ - 1
      b ≠ 0 ∧ c ≠ a * b ∧ dDet ^ 2 = c - a * b ∧ dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧
        ‖b / dDet‖ < 1 ∧
        ‖(c - a * b) / (b * x₁ + c) ^ 2‖ = 1 ∧
        ‖(c - a * b) / (b * x₂ + c) ^ 2‖ = 1 ∧
        0 < εc ∧ ‖dDisc / b‖ < 1 + εc ∧
        maxMobiusSiegelDisk a b c x₁ = ball x₁ (1 + εc) ∧
        maxMobiusSiegelDisk a b c x₂ = ball x₂ (1 + εc) ∧
        maxMobiusSiegelDisk a b c x₁ = maxMobiusSiegelDisk a b c x₂ := by
  obtain ⟨dDet, hdDet_mul⟩ := IsAlgClosed.isSquare (-2 : ℂ_[3])
  obtain ⟨dDisc, hdDisc⟩ := exists_sq_eq_disc_padic (1 : ℂ_[3]) 3 1
  refine ⟨dDet, dDisc, ?_⟩
  intro a b c x₁ x₂ εc
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hdDet : dDet ^ 2 = c - a * b := by
    rw [sq, ← hdDet_mul]
    norm_num [a, b, c]
  have h2_norm : ‖(2 : ℂ_[3])‖ = 1 :=
    norm_int_coprime_three (k := 2) (by decide)
  have hm2_norm : ‖(-2 : ℂ_[3])‖ = 1 := by
    rw [norm_neg]
    exact h2_norm
  have h4_norm : ‖(4 : ℂ_[3])‖ = 1 :=
    norm_int_coprime_three (k := 4) (by decide)
  have hdDet_norm : ‖dDet‖ = 1 := by
    have hsq : ‖dDet‖ ^ 2 = 1 ^ 2 := by
      rw [← norm_pow, hdDet]
      have hsub : c - a * b = -2 := by norm_num [a, b, c]
      rw [hsub, hm2_norm, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hb_norm : ‖b‖ = (3 : ℝ)⁻¹ := norm_three_eq
  have hbd : ‖b / dDet‖ < 1 := by
    rw [norm_div, hb_norm, hdDet_norm, div_one]
    norm_num
  have hdDisc_lt : ‖dDisc‖ < 1 := by
    have hsq : ‖dDisc‖ ^ 2 = (3 : ℝ)⁻¹ := by
      rw [← norm_pow, hdDisc]
      have h12 : (1 - 1 : ℂ_[3]) ^ 2 + 4 * 1 * 3 = 3 * 4 := by norm_num
      rw [h12, norm_mul, norm_three_eq, h4_norm, mul_one]
    by_contra hge
    push Not at hge
    have hsq_ge : (1 : ℝ) ≤ ‖dDisc‖ ^ 2 := by nlinarith
    linarith
  have hbx₁_norm : ‖b * x₁ + c‖ = 1 := by
    have heq : b * x₁ + c = 1 + dDisc / 2 := by
      dsimp [x₁, a, b, c]
      ring
    have hlt : ‖dDisc / 2‖ < ‖(1 : ℂ_[3])‖ := by
      rw [norm_div, h2_norm, div_one, norm_one]
      exact hdDisc_lt
    rw [heq, norm_add_eq_left_of_norm_lt hlt, norm_one]
  have hbx₂_norm : ‖b * x₂ + c‖ = 1 := by
    have heq : b * x₂ + c = 1 + (-dDisc / 2) := by
      dsimp [x₂, a, b, c]
      ring
    have hlt : ‖-dDisc / 2‖ < ‖(1 : ℂ_[3])‖ := by
      rw [norm_div, norm_neg, h2_norm, div_one, norm_one]
      exact hdDisc_lt
    rw [heq, norm_add_eq_left_of_norm_lt hlt, norm_one]
  have hdx₁ : ‖(c - a * b) / (b * x₁ + c) ^ 2‖ = 1 := by
    have hsub : c - a * b = -2 := by norm_num [a, b, c]
    rw [norm_div, norm_pow, hbx₁_norm, one_pow, div_one, hsub, hm2_norm]
  have hdx₂ : ‖(c - a * b) / (b * x₂ + c) ^ 2‖ = 1 := by
    have hsub : c - a * b = -2 := by norm_num [a, b, c]
    rw [norm_div, norm_pow, hbx₂_norm, one_pow, div_one, hsub, hm2_norm]
  have hε_eq : 1 + εc = 3 := by
    dsimp [εc]
    rw [norm_div, hdDet_norm, hb_norm]
    norm_num
  have hlt : ‖dDisc / b‖ < 1 + εc := by
    rw [hε_eq, norm_div, hb_norm, div_inv_eq_mul]
    linarith
  obtain ⟨hε_pos, hS1, hS2⟩ :=
    maxMobiusSiegelDisk_eq_ball_of_c1 hb hc hdDet hdDisc hbd hdx₁ hdx₂
  have heq :=
    (maxMobiusSiegelDisk_disjoint_or_eq_of_c1 hb hc hdDet hdDisc hbd hdx₁ hdx₂).2 hlt
  exact ⟨hb, hc, hdDet, hdDisc, hbd, hdx₁, hdx₂, hε_pos, hlt, hS1, hS2, heq⟩

/-- All spheres `Metric.sphere x₁ δ` (`0 ≤ δ ≠ 1 + δ₂`) lie in the basin of attraction
`𝒜(x₁)` under condition `\label{c2}` (`|f'(x₁)|_p < 1` and `|b / (b * x₁ + c)|_p < 1`). -/
theorem sphere_subset_mobiusAttractorBasin_of_c2 {p : ℕ} [Fact p.Prime] {a b c dDisc : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (h1 : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ < 1)
    (h2 : ‖b / (b * ((1 - c + dDisc) / (2 * b)) + c)‖ < 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let δ₂ := ‖(b * x₁ + c) / b‖ - 1
    0 < δ₂ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≠ 1 + δ₂ → sphere x₁ δ ⊆ mobiusAttractorBasin a b c x₁ := by
  intro x₁ δ₂
  have h2C : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2C hb hc hdDisc
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hden0 : b * x₁ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₁_mem
  have hβ_gt_one : 1 < ‖(b * x₁ + c) / b‖ := by
    rw [norm_div] at h2 ⊢
    exact (one_lt_div (norm_pos_iff.mpr hb)).mpr ((div_lt_one (norm_pos_iff.mpr hden0)).mp h2)
  set α₁ : ℝ := ‖(1 - b * x₁) / b‖
  set β₁ : ℝ := ‖(b * x₁ + c) / b‖
  have hβ_pos : 0 < β₁ := norm_pos_iff.mpr (div_ne_zero hden0 hb)
  have hratio_lt : α₁ / β₁ < 1 := by
    have heq : ‖(1 - b * x₁) / (b * x₁ + c)‖ = ‖(c - a * b) / (b * x₁ + c) ^ 2‖ := by
      congr 1
      rw [← one_sub_mul_fixed_mul_add_eq hx₁_mem]
      field_simp [hden0]
    have hdiv : α₁ / β₁ = ‖(1 - b * x₁) / (b * x₁ + c)‖ := by
      dsimp [α₁, β₁]
      rw [← norm_div]
      congr 1
      field_simp [hb, hden0]
    rwa [hdiv, heq]
  have hα_lt_β : α₁ < β₁ := (div_lt_one hβ_pos).mp hratio_lt
  have hball_converge (y : ℂ_[p]) (hy : ‖y - x₁‖ < β₁) :
      y ∈ mobiusAttractorBasin a b c x₁ := by
    have step (z : ℂ_[p]) (hz : ‖z - x₁‖ < β₁) :
        z ≠ -c / b ∧ ‖mobiusFun a b c z - x₁‖ = (α₁ / β₁) * ‖z - x₁‖ := by
      have hz_pole : z ≠ -c / b := by
        intro heq
        have hdist_eq : ‖z - x₁‖ = β₁ := by
          rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb]
        exact hz.ne hdist_eq
      have hden_norm : ‖(b * x₁ + c) / b + (z - x₁)‖ = β₁ :=
        norm_add_eq_left_of_norm_lt hz
      have hsub := mobiusFun_sub_fixed_eq hb hc hx₁_mem hz_pole
      refine ⟨hz_pole, ?_⟩
      rw [hsub, norm_div, norm_mul, hden_norm]
      change ‖z - x₁‖ * α₁ / β₁ = (α₁ / β₁) * ‖z - x₁‖
      ring
    have hiter_lt (n : ℕ) : ‖(mobiusFun a b c)^[n] y - x₁‖ = (α₁ / β₁) ^ n * ‖y - x₁‖ ∧
        ‖(mobiusFun a b c)^[n] y - x₁‖ < β₁ := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        obtain ⟨ih_eq, ih_lt⟩ := ih
        obtain ⟨_, hstep_eq⟩ := step ((mobiusFun a b c)^[n] y) ih_lt
        rw [Function.iterate_succ_apply', hstep_eq, ih_eq]
        have hmul_eq :
            α₁ / β₁ * ((α₁ / β₁) ^ n * ‖y - x₁‖) = (α₁ / β₁) ^ (n + 1) * ‖y - x₁‖ := by
          rw [pow_succ']
          ring
        refine ⟨hmul_eq, ?_⟩
        calc
          α₁ / β₁ * ((α₁ / β₁) ^ n * ‖y - x₁‖) ≤ 1 * ((α₁ / β₁) ^ n * ‖y - x₁‖) :=
            mul_le_mul_of_nonneg_right hratio_lt.le
              (mul_nonneg (pow_nonneg (by positivity) n) (norm_nonneg _))
          _ < β₁ := by rwa [one_mul, ← ih_eq]
    refine ⟨notMem_mobiusBadSet_iff.mpr fun n ↦ (step _ (hiter_lt n).2).1, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfn : (fun n : ℕ ↦ ‖(mobiusFun a b c)^[n] y - x₁‖) =
        fun n : ℕ ↦ (α₁ / β₁) ^ n * ‖y - x₁‖ := funext fun n ↦ (hiter_lt n).1
    rw [hfn]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).mul tendsto_const_nhds
  refine ⟨sub_pos.mpr hβ_gt_one, fun δ _ hδ_ne x hx_sph ↦ ?_⟩
  have hβ_eq : β₁ = 1 + δ₂ := by dsimp [β₁, δ₂]; ring
  have hx_norm : ‖x - x₁‖ = δ := by simpa [mem_sphere, dist_eq_norm] using hx_sph
  rcases lt_or_gt_of_ne hδ_ne with hlt | hgt
  · exact hball_converge x (by rw [hx_norm, hβ_eq]; exact hlt)
  · have hx_gt_β : β₁ < ‖x - x₁‖ := by rw [hx_norm, hβ_eq]; exact hgt
    have hx_pole : x ≠ -c / b := by
      intro heq
      have hdist_eq : ‖x - x₁‖ = β₁ := by
        rw [heq, ← dist_eq_norm, dist_comm, fixedPt_dist_pole hb]
      exact hx_gt_β.ne' hdist_eq
    have hden_norm : ‖(x - x₁) + (b * x₁ + c) / b‖ = ‖x - x₁‖ :=
      norm_add_eq_left_of_norm_lt hx_gt_β
    have hx_x₁_ne : ‖x - x₁‖ ≠ 0 := (hβ_pos.trans hx_gt_β).ne'
    have hfx_norm : ‖mobiusFun a b c x - x₁‖ = α₁ := by
      have hsub := mobiusFun_sub_fixed_eq hb hc hx₁_mem hx_pole
      rw [add_comm ((b * x₁ + c) / b) (x - x₁)] at hsub
      rw [hsub, norm_div, norm_mul, hden_norm]
      change ‖x - x₁‖ * α₁ / ‖x - x₁‖ = α₁
      exact mul_div_cancel_left₀ α₁ hx_x₁_ne
    have hfx_basin := hball_converge (mobiusFun a b c x) (by rw [hfx_norm]; exact hα_lt_β)
    have hfx_mem := mem_mobiusAttractorBasin_iff.mp hfx_basin
    refine ⟨(mobiusFun_mem_mobiusBadSet_iff hx_pole).not.mp hfx_mem.1, ?_⟩
    simpa only [Function.iterate_succ_apply] using (tendsto_add_atTop_iff_nat 1).mp hfx_mem.2

/-- Indexed-union form of Theorem 5: under condition `\label{c2}`,
`⋃ (δ : ℝ) (_ : 0 ≤ δ) (_ : δ ≠ 1 + δ₂), sphere x₁ δ ⊆ mobiusAttractorBasin a b c x₁`. -/
theorem iUnion_sphere_subset_mobiusAttractorBasin_of_c2 {p : ℕ} [Fact p.Prime]
    {a b c dDisc : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (h1 : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ < 1)
    (h2 : ‖b / (b * ((1 - c + dDisc) / (2 * b)) + c)‖ < 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let δ₂ := ‖(b * x₁ + c) / b‖ - 1
    (⋃ (δ : ℝ) (_ : 0 ≤ δ) (_ : δ ≠ 1 + δ₂), sphere x₁ δ) ⊆ mobiusAttractorBasin a b c x₁ := by
  intro x₁ δ₂
  exact Set.iUnion₂_subset fun δ hδ0 ↦ Set.iUnion_subset fun hδne ↦
    (sphere_subset_mobiusAttractorBasin_of_c2 hb hc hdDisc h1 h2).2 δ hδ0 hδne

/-- Sharp basin-of-attraction characterization under the derivative condition of `\label{c2}`
(`|f'(x₁)|_p < 1`, which already implies the basin equality without the second norm bound):
`𝒜(x₁) = ℂ_[p] \ (mobiusBadSet a b c ∪ {x₂})`. -/
theorem mobiusAttractorBasin_eq_compl_of_deriv_lt_one {p : ℕ} [Fact p.Prime]
    {a b c dDisc : ℂ_[p]} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (h1 : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ < 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    mobiusAttractorBasin a b c x₁ = (mobiusBadSet a b c ∪ {x₂})ᶜ := by
  intro x₁ x₂
  have h2C : (2 : ℂ_[p]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2C hb hc hdDisc
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hx₂_mem : x₂ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inr rfl
  have hden₁ : b * x₁ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₁_mem
  have hden₂ : b * x₂ + c ≠ 0 := mul_fixed_add_ne_zero hc hx₂_mem
  have hratio_eq : (b * x₂ + c) / (b * x₁ + c) = (c - a * b) / (b * x₁ + c) ^ 2 := by
    have heq : b * x₂ + c = 1 - b * x₁ := by
      dsimp [x₁, x₂]
      field_simp [hb]
      ring
    rw [heq, ← one_sub_mul_fixed_mul_add_eq hx₁_mem]
    field_simp [hden₁]
  have hratio_norm : ‖(b * x₂ + c) / (b * x₁ + c)‖ < 1 := by rwa [hratio_eq]
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro heq
    rw [heq, div_self hden₂, norm_one] at hratio_norm
    exact (lt_irrefl (1 : ℝ)) hratio_norm
  ext x
  rw [mem_mobiusAttractorBasin_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
    not_or]
  constructor
  · rintro ⟨hx_bad, hlim⟩
    refine ⟨hx_bad, fun heq ↦ ?_⟩
    subst heq
    have hconst : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x₂) = fun _ ↦ x₂ :=
      funext fun n ↦ (mem_mobiusFixedPts_iff.mp hx₂_mem).2.iterate n
    rw [hconst] at hlim
    exact hx₁₂_ne (tendsto_nhds_unique hlim (tendsto_const_nhds (x := x₂)))
  · rintro ⟨hx_bad, hxx₂⟩
    refine ⟨hx_bad, ?_⟩
    have heq_fn : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) = fun n : ℕ ↦
        (x₁ - (((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) * x₂) /
          (1 - ((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) := by
      ext n
      exact (iterate_mobiusFun_eq_of_two_fixedPts hc hx₁_mem hx₂_mem hx₁₂_ne hx_bad hxx₂ n).2
    rw [heq_fn]
    have ht0 : Tendsto
        (fun n : ℕ ↦ ((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio_norm).mul tendsto_const_nhds
    have hnum : Tendsto
        (fun n : ℕ ↦ x₁ - (((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) * x₂)
        atTop (𝓝 x₁) := by
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.sub (ht0.mul tendsto_const_nhds)
    have hden : Tendsto
        (fun n : ℕ ↦ 1 - ((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂)))
        atTop (𝓝 (1 : ℂ_[p])) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht0
    have hdiv : Tendsto (fun n : ℕ ↦
        (x₁ - (((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))) * x₂) /
          (1 - ((b * x₂ + c) / (b * x₁ + c)) ^ n * ((x - x₁) / (x - x₂))))
        atTop (𝓝 (x₁ / 1)) := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv

/-- Repaired Theorem 6: under condition `\label{c2}`
(`|f'(x₁)|_p < 1` and `|b / (b * x₁ + c)|_p < 1`), the basin of attraction of `x₁` is
`ℂ_[p] \ (mobiusBadSet a b c ∪ {x₂})`. -/
theorem mobiusAttractorBasin_eq_compl_of_c2 {p : ℕ} [Fact p.Prime] {a b c dDisc : ℂ_[p]}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b)
    (h1 : ‖(c - a * b) / (b * ((1 - c + dDisc) / (2 * b)) + c) ^ 2‖ < 1)
    (h2 : ‖b / (b * ((1 - c + dDisc) / (2 * b)) + c)‖ < 1) :
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    mobiusAttractorBasin a b c x₁ = (mobiusBadSet a b c ∪ {x₂})ᶜ := by
  intro x₁ x₂
  ext x
  constructor
  · intro hx
    rwa [mobiusAttractorBasin_eq_compl_of_deriv_lt_one hb hc hdDisc h1] at hx
  · intro hx
    set δ₂ : ℝ := ‖(b * x₁ + c) / b‖ - 1
    by_cases hδ : ‖x - x₁‖ = 1 + δ₂
    · rwa [← mobiusAttractorBasin_eq_compl_of_deriv_lt_one hb hc hdDisc h1] at hx
    · exact (sphere_subset_mobiusAttractorBasin_of_c2 hb hc hdDisc h1 h2).2
        ‖x - x₁‖ (norm_nonneg _) hδ (mem_sphere.mpr (dist_eq_norm x x₁))

/-- Non-vacuity witness over `ℂ_[3]` for Theorem 5 and repaired
Theorem 6 at `(a, b, c) = (0, 3, 3)`, `dDisc = -2`, and `x = 1`. -/
theorem c2_witness_padic :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 3
    let dDisc : ℂ_[3] := -2
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let δ₂ := ‖(b * x₁ + c) / b‖ - 1
    b ≠ 0 ∧ c ≠ a * b ∧ dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧
      ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 ∧ ‖b / (b * x₁ + c)‖ < 1 ∧
      0 < δ₂ ∧ (1 : ℂ_[3]) ∉ mobiusBadSet a b c ∪ {x₂} ∧
      (1 : ℂ_[3]) ∈ mobiusAttractorBasin a b c x₁ ∧
      mobiusAttractorBasin a b c x₁ = (mobiusBadSet a b c ∪ {x₂})ᶜ := by
  intro a b c dDisc x₁ x₂ δ₂
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by norm_num [a, b, c, dDisc]
  have hden : b * x₁ + c = 1 := by
    dsimp [x₁, b, c, dDisc]
    norm_num
  have h1 : ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 := by
    have hnum : c - a * b = 3 := by norm_num [a, b, c]
    rw [hnum, hden, one_pow, div_one, norm_three_eq]
    norm_num
  have h2 : ‖b / (b * x₁ + c)‖ < 1 := by
    have hb_eq : b = 3 := rfl
    rw [hb_eq, hden, div_one, norm_three_eq]
    norm_num
  have hδ₂ : 0 < δ₂ := (sphere_subset_mobiusAttractorBasin_of_c2 hb hc hdDisc h1 h2).1
  have hbasin : mobiusAttractorBasin a b c x₁ = (mobiusBadSet a b c ∪ {x₂})ᶜ :=
    mobiusAttractorBasin_eq_compl_of_c2 hb hc hdDisc h1 h2
  have hx₂_zero : x₂ = 0 := by
    dsimp [x₂, b, c, dDisc]
    norm_num
  have hnot_bad : (1 : ℂ_[3]) ∉ mobiusBadSet a b c := by
    let u : ℕ → ℕ := Nat.rec 1 (fun _ k ↦ 3 * k + 3)
    have hu_pos : ∀ n : ℕ, 1 ≤ u n := by
      intro n
      induction n with
      | zero => simp [u]
      | succ n ih =>
        change 1 ≤ 3 * u n + 3
        omega
    have hiter : ∀ n : ℕ,
        (mobiusFun a b c)^[n] (1 : ℂ_[3]) = 1 / (Nat.cast (u n) : ℂ_[3]) := by
      intro n
      induction n with
      | zero => simp [u]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
        have hun : (Nat.cast (u n) : ℂ_[3]) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hu_pos n))
        have hu_next : (Nat.cast (u (n + 1)) : ℂ_[3]) = 3 * Nat.cast (u n) + 3 := by
          change (Nat.cast (3 * u n + 3) : ℂ_[3]) = _
          push_cast
          ring
        have hden_eq : (3 : ℂ_[3]) * (1 / Nat.cast (u n)) + 3 =
            (Nat.cast (u (n + 1)) : ℂ_[3]) / Nat.cast (u n) := by
          rw [hu_next]
          field_simp [hun]
          ring
        have ha0 : a = 0 := rfl
        have hb3 : b = 3 := rfl
        have hc3 : c = 3 := rfl
        rw [ha0, hb3, hc3, add_zero, hden_eq, div_div_div_cancel_right₀ hun]
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [hiter n] at heq
    have hpole : -c / b = -1 := by
      dsimp [b, c]
      norm_num
    rw [hpole] at heq
    have hun : (Nat.cast (u n) : ℂ_[3]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hu_pos n))
    have hzero : ((u n + 1 : ℕ) : ℂ_[3]) = 0 := by
      push_cast
      have hmul := congrArg (· * (Nat.cast (u n) : ℂ_[3])) heq
      rw [div_mul_cancel₀ _ hun] at hmul
      linear_combination hmul
    have hn0 : u n + 1 = 0 := Nat.cast_eq_zero.mp hzero
    omega
  have hnot_union : (1 : ℂ_[3]) ∉ mobiusBadSet a b c ∪ {x₂} := by
    rw [Set.mem_union, Set.mem_singleton_iff, not_or]
    exact ⟨hnot_bad, by rw [hx₂_zero]; exact one_ne_zero⟩
  have hmem : (1 : ℂ_[3]) ∈ mobiusAttractorBasin a b c x₁ := by
    rw [hbasin]
    exact hnot_union
  exact ⟨hb, hc, hdDisc, h1, h2, hδ₂, hnot_union, hmem, hbasin⟩

end SiegelDisksAndAttractor

end Papers.arxiv_2304_04001
