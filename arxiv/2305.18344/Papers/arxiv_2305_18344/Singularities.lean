/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2305_18344.HarmonicSpinors

/-!
# Singularities of Harmonic Spinors on Scalar-Flat Metrics of Eguchi--Hanson Type

Radial and angular singularity analysis for harmonic spinors on scalar-flat metrics of
Eguchi--Hanson type, proving the sharp guarded singularity dichotomy (with explicit coefficient
nonvanishing hypotheses `Cᵢ ≠ 0` and exact `∧`/`∨` behavior), compiling disproofs of the
unguarded singularity statements when the active `Cᵢ` coefficients vanish, and explicit
`(d, m, n)` witnesses inhabiting every case `(1)`–`(9)`.

## Main declarations

* `harmonicSpinorNormSlice`, `spinorNorm_harmonicSpinorAnsatz_eq_harmonicSpinorNormSlice`,
  `spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice`: exact norm formula `|Φ|² = ∑ |Cᵢ|² uᵢ² vᵢ²`
  on `(r, θ)` slices and manifold points.
* `harmonicSpinorNormSlice_radial_tendsto_atTop`, `harmonicSpinorAnsatz_radial_tendsto_atTop`,
  `harmonicSpinorNormSlice_radial_tendsto_zero_of_le_neg_one`,
  `harmonicSpinorNormSlice_radial_tendsto_zero_of_one_le`: sharp radial singularity trichotomy at
  `r → r₀⁺`.
* `polarToCartesian_tendsto_x1x2_plane`, `polarToCartesian_tendsto_x3x0_plane`: approach to the
  `x₁ x₂`-plane (`θ → 0⁺`, `x₃ = x₀ = 0`) and `x₃ x₀`-plane (`θ → π⁻`, `x₁ = x₂ = 0`).
* `prop4_1_case1`–`prop4_1_case9`, `prop4_1_case1_or`–`prop4_1_case9_or`, `proposition_4_1`:
  guarded radial and angular singularity cases `(1)`–`(9)` (both exact `∧`-form and literal
  `∨`-form, plus manifold coordinate-slice blowup).
* `prop4_1_counterexample_zero`, `prop4_1_counterexample_radial_le_neg_one`,
  `prop4_1_counterexample_radial_one_le`, `prop4_1_counterexample_case6`,
  `prop4_1_counterexample_case8`: compiling disproofs on genuine nowhere-vanishing harmonic spinors
  showing the necessity of the `Cᵢ ≠ 0` nonvanishing hypotheses.
* `prop4_1_witness_case1`–`prop4_1_witness_case9`: explicit `(3, m, n)` witnesses simultaneously
  inhabiting every case `(1)`–`(9)`.

## Source correspondence

* Zhuohua Cai and Xiao Zhang, *The Dirac equation on metrics of Eguchi-Hanson type*
  (`main.tex`, `arXiv:2305.18344v1`): Section 4 (lines 511–571),
  Proposition 4.1 (lines 531–544), `\label{angu_sing}`, and `\label{abmn}` (lines 545–571).

## Formalization notes

See `README.md#formalization-notes` for the omitted coefficient nonvanishing hypotheses
`Cᵢ ≠ 0` in the source radial and angular singularity statement.
-/

public section

namespace Papers.arxiv_2305_18344

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Spinor Norm Slice and Analytic Limit Helpers -/

/-- Norm `|Φ(r, θ)| = √(∑ᵢ ‖Cᵢ‖² uᵢ(r)² vᵢ(θ)²)` of the harmonic spinor ansatz in `(r, θ)`. -/
def harmonicSpinorNormSlice (d : ℕ) (B : ℝ) (m n : ℤ) (C : Fin 4 → ℂ) (r θ : ℝ) : ℝ :=
  Real.sqrt (
    ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
    ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
    ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
    ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2)

/-- Unapplied definitional unfolding of `harmonicSpinorNormSlice`. -/
theorem harmonicSpinorNormSlice_def (d : ℕ) (B : ℝ) (m n : ℤ) (C : Fin 4 → ℂ) :
    harmonicSpinorNormSlice d B m n C = fun r θ ↦
      Real.sqrt (
        ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
        ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) := by
  rfl

/-- Evaluation of `harmonicSpinorNormSlice`. -/
@[simp, grind =]
theorem harmonicSpinorNormSlice_apply (d : ℕ) (B : ℝ) (m n : ℤ) (C : Fin 4 → ℂ) (r θ : ℝ) :
    harmonicSpinorNormSlice d B m n C r θ =
      Real.sqrt (
        ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
        ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) := by
  rfl

/-- Nonnegativity of `harmonicSpinorNormSlice`. -/
theorem harmonicSpinorNormSlice_nonneg (d : ℕ) (B : ℝ) (m n : ℤ) (C : Fin 4 → ℂ) (r θ : ℝ) :
    0 ≤ harmonicSpinorNormSlice d B m n C r θ :=
  Real.sqrt_nonneg _

/-- Exact agreement between `spinorNorm (harmonicSpinorAnsatz ... x)` and
`harmonicSpinorNormSlice` in coordinates. -/
theorem spinorNorm_harmonicSpinorAnsatz_eq_harmonicSpinorNormSlice {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    let p := ehCoord (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) x
    spinorNorm (harmonicSpinorAnsatz hd hB m n C x) =
      harmonicSpinorNormSlice d B m n C (p 0) (p 1) :=
  spinorNorm_harmonicSpinorAnsatz hd hB m n C x

/-- Evaluation of `spinorNorm (harmonicSpinorAnsatz ...)` on an explicit coordinate point
`![r, θ, φ, ψ]` via `harmonicSpinorNormSlice`. -/
theorem spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) {r θ φ ψ : ℝ}
    (hr : lebrunZhangThreshold d B < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    spinorNorm (harmonicSpinorAnsatz hd hB m n C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
          ⟨![r, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, hθ.1, hθ.2⟩⟩)) =
      harmonicSpinorNormSlice d B m n C r θ := by
  have h := spinorNorm_harmonicSpinorAnsatz_toWithMetric hd hB m n C
    (p := ![r, θ, φ, ψ]) ((mem_coordDomain_iff _ _).2 ⟨hr, hθ.1, hθ.2⟩)
  simpa [harmonicSpinorNormSlice_apply] using h

private lemma tendsto_sqrt_atTop_comp {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l atTop) : Tendsto (fun x ↦ Real.sqrt (g x)) l atTop := by
  rw [Filter.tendsto_atTop] at hg ⊢
  intro b
  filter_upwards [hg (max b 0 ^ 2)] with x hx
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)

private lemma tendsto_const_mul_sq_atTop {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    {g : α → ℝ} (hg : Tendsto g l atTop) : Tendsto (fun x ↦ c * g x ^ 2) l atTop := by
  rw [Filter.tendsto_atTop] at hg ⊢
  intro b
  filter_upwards [hg (max (Real.sqrt (max b 0) / Real.sqrt c) 0)] with x hx
  have h1 : Real.sqrt (max b 0) / Real.sqrt c ≤ g x := (le_max_left _ _).trans hx
  have h0 : 0 ≤ Real.sqrt (max b 0) / Real.sqrt c := by positivity
  have hsq : max b 0 / c ≤ g x ^ 2 := by
    have hm := sq_le_sq' (by linarith) h1
    rwa [div_pow, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt hc.le] at hm
  have hmul := mul_le_mul_of_nonneg_left hsq hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hmul
  exact (le_max_left b 0).trans hmul

private lemma tendsto_normSlice_atTop_of_0 {d : ℕ} {B : ℝ} {m n : ℤ} {C : Fin 4 → ℂ}
    {α : Type*} {l : Filter α} {r θ : α → ℝ}
    (hterm : Tendsto (fun x ↦ ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV1 d m n (θ x) ^ 2) l atTop) :
    Tendsto (fun x ↦ harmonicSpinorNormSlice d B m n C (r x) (θ x)) l atTop := by
  refine tendsto_sqrt_atTop_comp (Filter.tendsto_atTop_mono' l ?_ hterm)
  filter_upwards with x
  have h1 : 0 ≤ ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV2 d m n (θ x) ^ 2 := by positivity
  have h2 : 0 ≤ ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV3 d m n (θ x) ^ 2 := by positivity
  have h3 : 0 ≤ ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV4 d m n (θ x) ^ 2 := by positivity
  linarith

private lemma tendsto_normSlice_atTop_of_1 {d : ℕ} {B : ℝ} {m n : ℤ} {C : Fin 4 → ℂ}
    {α : Type*} {l : Filter α} {r θ : α → ℝ}
    (hterm : Tendsto (fun x ↦ ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV2 d m n (θ x) ^ 2) l atTop) :
    Tendsto (fun x ↦ harmonicSpinorNormSlice d B m n C (r x) (θ x)) l atTop := by
  refine tendsto_sqrt_atTop_comp (Filter.tendsto_atTop_mono' l ?_ hterm)
  filter_upwards with x
  have h0 : 0 ≤ ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV1 d m n (θ x) ^ 2 := by positivity
  have h2 : 0 ≤ ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV3 d m n (θ x) ^ 2 := by positivity
  have h3 : 0 ≤ ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV4 d m n (θ x) ^ 2 := by positivity
  linarith

private lemma tendsto_normSlice_atTop_of_2 {d : ℕ} {B : ℝ} {m n : ℤ} {C : Fin 4 → ℂ}
    {α : Type*} {l : Filter α} {r θ : α → ℝ}
    (hterm : Tendsto (fun x ↦ ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV3 d m n (θ x) ^ 2) l atTop) :
    Tendsto (fun x ↦ harmonicSpinorNormSlice d B m n C (r x) (θ x)) l atTop := by
  refine tendsto_sqrt_atTop_comp (Filter.tendsto_atTop_mono' l ?_ hterm)
  filter_upwards with x
  have h0 : 0 ≤ ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV1 d m n (θ x) ^ 2 := by positivity
  have h1 : 0 ≤ ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV2 d m n (θ x) ^ 2 := by positivity
  have h3 : 0 ≤ ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV4 d m n (θ x) ^ 2 := by positivity
  linarith

private lemma tendsto_normSlice_atTop_of_3 {d : ℕ} {B : ℝ} {m n : ℤ} {C : Fin 4 → ℂ}
    {α : Type*} {l : Filter α} {r θ : α → ℝ}
    (hterm : Tendsto (fun x ↦ ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV4 d m n (θ x) ^ 2) l atTop) :
    Tendsto (fun x ↦ harmonicSpinorNormSlice d B m n C (r x) (θ x)) l atTop := by
  refine tendsto_sqrt_atTop_comp (Filter.tendsto_atTop_mono' l ?_ hterm)
  filter_upwards with x
  have h0 : 0 ≤ ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV1 d m n (θ x) ^ 2 := by positivity
  have h1 : 0 ≤ ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV2 d m n (θ x) ^ 2 := by positivity
  have h2 : 0 ≤ ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) (r x) ^ 2 *
      angV3 d m n (θ x) ^ 2 := by positivity
  linarith

private lemma not_tendsto_atTop_of_tendsto_nhds {α : Type*} {l : Filter α} [l.NeBot]
    {g : α → ℝ} {c : ℝ} (hg : Tendsto g l (𝓝 c)) : ¬ Tendsto g l atTop := by
  intro htop
  have hev := (hg.eventually (gt_mem_nhds (lt_add_one c))).and
    (htop (Filter.Ici_mem_atTop (c + 1)))
  obtain ⟨x, hx1, hx2⟩ := hev.exists
  rw [Set.mem_Ici] at hx2
  linarith

private lemma comap_subtype_neBot {s : Set ℝ} {l : Filter ℝ} [l.NeBot] (hs : s ∈ l) :
    (Filter.comap (Subtype.val : s → ℝ) l).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem (Filter.inter_mem ht hs)
  exact ⟨⟨y, hy.2⟩, hy.1⟩

private lemma neBot_nhdsGT (a : ℝ) : (𝓝[>] a).NeBot :=
  nhdsWithin_Ioi_neBot le_rfl

private lemma neBot_nhdsLT (a : ℝ) : (𝓝[<] a).NeBot :=
  nhdsWithin_Iio_neBot le_rfl

/-! ### 2. Radial Singularity at `r = r₀` -/

/-- Summary of the radial exponent sign trichotomy for `d > 2`. -/
theorem radial_exponent_signs {d : ℕ} (hd : 2 < d) (m : ℤ) :
    (m = 0 → radExpMinus d 0 < 0 ∧ radExpPlus d 0 < 0 ∧
      -(1 / 2 : ℝ) - radExpMinus d 0 < 0 ∧ -(1 / 2 : ℝ) - radExpPlus d 0 < 0) ∧
    (m ≤ -1 → 0 < radExpMinus d m ∧ 0 < -(1 / 2 : ℝ) - radExpPlus d m ∧
      radExpPlus d m < 0 ∧ -(1 / 2 : ℝ) - radExpMinus d m < 0) ∧
    (1 ≤ m → radExpMinus d m < 0 ∧ -(1 / 2 : ℝ) - radExpPlus d m < 0 ∧
      0 < radExpPlus d m ∧ 0 < -(1 / 2 : ℝ) - radExpMinus d m) :=
  ⟨fun _ ↦ ⟨radExpMinus_zero_neg hd, radExpPlus_zero_neg hd,
      neg_half_sub_radExpMinus_zero_neg hd, neg_half_sub_radExpPlus_zero_neg hd⟩,
   fun hm ↦ ⟨radExpMinus_pos_of_le_neg_one hd hm, neg_half_sub_radExpPlus_pos_of_le_neg_one hd hm,
      radExpPlus_neg_of_le_neg_one hd hm, neg_half_sub_radExpMinus_neg_of_le_neg_one hd hm⟩,
   fun hm ↦ ⟨radExpMinus_neg_of_one_le hd hm, neg_half_sub_radExpPlus_neg_of_one_le hd hm,
      radExpPlus_pos_of_one_le hd hm, neg_half_sub_radExpMinus_pos_of_one_le hd hm⟩⟩

private lemma tendsto_normSlice_radial_0 {d : ℕ} {B : ℝ}
    (n : ℤ) {C : Fin 4 → ℂ} {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hC0 : C 0 ≠ 0) (hu : Tendsto (radU1 d (0 : ℤ) (lebrunZhangThreshold d B))
      (𝓝[>] (lebrunZhangThreshold d B)) atTop) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B 0 n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  have hc : 0 < ‖C 0‖ ^ 2 * angV1 d 0 n θ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.2 hC0)) (sq_pos_of_pos (angV1_pos d 0 n hθ))
  refine tendsto_normSlice_atTop_of_0 ?_
  exact (tendsto_const_mul_sq_atTop hc hu).congr (fun _ ↦ by ring)

/-- Radial singularity for `m = 0` when `C ≠ 0`: `|Φ(r, θ)| → +∞` as `r → r₀⁺`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_atTop_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (n : ℤ) {C : Fin 4 → ℂ} (hC : C ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B 0 n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hC
  fin_cases i
  · exact tendsto_normSlice_radial_0 n hθ hi (tendsto_radU1_zero hd hr₀)
  · have hc : 0 < ‖C 1‖ ^ 2 * angV2 d 0 n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 hi)) (sq_pos_of_pos (angV2_pos d 0 n hθ))
    refine tendsto_normSlice_atTop_of_1 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU2_zero hd hr₀)).congr (fun _ ↦ by ring)
  · have hc : 0 < ‖C 2‖ ^ 2 * angV3 d 0 n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 hi)) (sq_pos_of_pos (angV3_pos d 0 n hθ))
    refine tendsto_normSlice_atTop_of_2 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU3_zero hd hr₀)).congr (fun _ ↦ by ring)
  · have hc : 0 < ‖C 3‖ ^ 2 * angV4 d 0 n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 hi)) (sq_pos_of_pos (angV4_pos d 0 n hθ))
    refine tendsto_normSlice_atTop_of_3 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU4_zero hd hr₀)).congr (fun _ ↦ by ring)

/-- Radial singularity for `m ≤ -1` when `C 1 ≠ 0 ∨ C 2 ≠ 0`: `|Φ(r, θ)| → +∞` as `r → r₀⁺`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_atTop_of_le_neg_one {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) {m : ℤ} (hm : m ≤ -1) (n : ℤ) {C : Fin 4 → ℂ}
    (hC : C 1 ≠ 0 ∨ C 2 ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h1 | h2
  · have hc : 0 < ‖C 1‖ ^ 2 * angV2 d m n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h1)) (sq_pos_of_pos (angV2_pos d m n hθ))
    refine tendsto_normSlice_atTop_of_1 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU2_of_le_neg_one hd hr₀ hm)).congr
      (fun _ ↦ by ring)
  · have hc : 0 < ‖C 2‖ ^ 2 * angV3 d m n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h2)) (sq_pos_of_pos (angV3_pos d m n hθ))
    refine tendsto_normSlice_atTop_of_2 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU3_of_le_neg_one hd hr₀ hm)).congr
      (fun _ ↦ by ring)

/-- Radial singularity for `1 ≤ m` when `C 0 ≠ 0 ∨ C 3 ≠ 0`: `|Φ(r, θ)| → +∞` as `r → r₀⁺`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_atTop_of_one_le {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) {m : ℤ} (hm : 1 ≤ m) (n : ℤ) {C : Fin 4 → ℂ}
    (hC : C 0 ≠ 0 ∨ C 3 ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h0 | h3
  · have hc : 0 < ‖C 0‖ ^ 2 * angV1 d m n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h0)) (sq_pos_of_pos (angV1_pos d m n hθ))
    refine tendsto_normSlice_atTop_of_0 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU1_of_one_le hd hr₀ hm)).congr
      (fun _ ↦ by ring)
  · have hc : 0 < ‖C 3‖ ^ 2 * angV4 d m n θ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h3)) (sq_pos_of_pos (angV4_pos d m n hθ))
    refine tendsto_normSlice_atTop_of_3 ?_
    exact (tendsto_const_mul_sq_atTop hc (tendsto_radU4_of_one_le hd hr₀ hm)).congr
      (fun _ ↦ by ring)

/-- Sharp radial singularity at `r = r₀`: `harmonicSpinorNormSlice → +∞` as `r → r₀⁺` under the
exact active-component nonvanishing condition
`(m = 0 ∧ C ≠ 0) ∨ (m ≤ -1 ∧ (C 1 ≠ 0 ∨ C 2 ≠ 0)) ∨ (1 ≤ m ∧ (C 0 ≠ 0 ∨ C 3 ≠ 0))`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_atTop {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) {C : Fin 4 → ℂ}
    (hC : (m = 0 ∧ C ≠ 0) ∨ (m ≤ -1 ∧ (C 1 ≠ 0 ∨ C 2 ≠ 0)) ∨ (1 ≤ m ∧ (C 0 ≠ 0 ∨ C 3 ≠ 0)))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  rcases hC with ⟨rfl, hne⟩ | ⟨hm, hne⟩ | ⟨hm, hne⟩
  · exact harmonicSpinorNormSlice_radial_tendsto_atTop_zero hd hB n hne hθ
  · exact harmonicSpinorNormSlice_radial_tendsto_atTop_of_le_neg_one hd hB hm n hne hθ
  · exact harmonicSpinorNormSlice_radial_tendsto_atTop_of_one_le hd hB hm n hne hθ

/-- Radial singularity corollary when every component `C i ≠ 0` (`i : Fin 4`). -/
theorem harmonicSpinorNormSlice_radial_tendsto_atTop_of_all_ne_zero {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ} (hC : ∀ i : Fin 4, C i ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop := by
  refine harmonicSpinorNormSlice_radial_tendsto_atTop hd hB m n ?_ hθ
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact Or.inr (Or.inl ⟨by omega, Or.inl (hC 1)⟩)
  · exact Or.inl ⟨rfl, fun h ↦ hC 0 (congrFun h 0)⟩
  · exact Or.inr (Or.inr ⟨by omega, Or.inl (hC 0)⟩)

/-- Manifold version of the radial singularity at `r = r₀`: along any constant-angle ray
`r ↦ ![r, θ, φ, ψ]` inside `WithMetric (lebrunZhangMetric hd hB)`,
`spinorNorm (harmonicSpinorAnsatz ...)` diverges to `+∞` as `r → r₀⁺`. -/
theorem harmonicSpinorAnsatz_radial_tendsto_atTop {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) {C : Fin 4 → ℂ}
    (hC : (m = 0 ∧ C ≠ 0) ∨ (m ≤ -1 ∧ (C 1 ≠ 0 ∨ C 2 ≠ 0)) ∨ (1 ≤ m ∧ (C 0 ≠ 0 ∨ C 3 ≠ 0)))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ ψ : ℝ) :
    Tendsto (fun r : Set.Ioi (lebrunZhangThreshold d B) ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] (lebrunZhangThreshold d B))) atTop := by
  have heq : (fun r : Set.Ioi (lebrunZhangThreshold d B) ↦
      spinorNorm (harmonicSpinorAnsatz hd hB m n C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
          ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩))) =
      fun r : Set.Ioi (lebrunZhangThreshold d B) ↦ harmonicSpinorNormSlice d B m n C r.1 θ := by
    ext r; exact spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice hd hB m n C r.2 hθ
  rw [heq]
  exact (harmonicSpinorNormSlice_radial_tendsto_atTop hd hB m n hC hθ).comp Filter.tendsto_comap

/-- Manifold radial blowup corollary when `∀ i, C i ≠ 0`. -/
theorem harmonicSpinorAnsatz_radial_tendsto_atTop_of_all_ne_zero {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ} (hC : ∀ i : Fin 4, C i ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ ψ : ℝ) :
    Tendsto (fun r : Set.Ioi (lebrunZhangThreshold d B) ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] (lebrunZhangThreshold d B))) atTop := by
  refine harmonicSpinorAnsatz_radial_tendsto_atTop hd hB m n ?_ hθ φ ψ
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact Or.inr (Or.inl ⟨by omega, Or.inl (hC 1)⟩)
  · exact Or.inl ⟨rfl, fun h ↦ hC 0 (congrFun h 0)⟩
  · exact Or.inr (Or.inr ⟨by omega, Or.inl (hC 0)⟩)

/-- When `m ≤ -1` and the singular components vanish (`C 1 = 0 ∧ C 2 = 0`), `|Φ(r, θ)| → 0`
as `r → r₀⁺`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_zero_of_le_neg_one {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) {m : ℤ} (hm : m ≤ -1) (n : ℤ) {C : Fin 4 → ℂ}
    (h1 : C 1 = 0) (h2 : C 2 = 0) (θ : ℝ) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  have hsum : Tendsto (fun r ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2)
      (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
    have ht0 : Tendsto (fun r ↦
        ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2)
        (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        ((tendsto_radU1_of_le_neg_one hd hr₀ hm).pow 2)).mul tendsto_const_nhds)
    have ht3 : Tendsto (fun r ↦
        ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2)
        (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        ((tendsto_radU4_of_le_neg_one hd hr₀ hm).pow 2)).mul tendsto_const_nhds)
    simpa [h1, h2] using ht0.add ht3
  have h := ((Real.continuous_sqrt.tendsto 0).comp hsum).congr (fun _ ↦ rfl)
  rw [Real.sqrt_zero] at h
  exact h

/-- When `1 ≤ m` and the singular components vanish (`C 0 = 0 ∧ C 3 = 0`), `|Φ(r, θ)| → 0`
as `r → r₀⁺`. -/
theorem harmonicSpinorNormSlice_radial_tendsto_zero_of_one_le {d : ℕ} {B : ℝ}
    (hd : 2 < d) (hB : 0 < B) {m : ℤ} (hm : 1 ≤ m) (n : ℤ) {C : Fin 4 → ℂ}
    (h0 : C 0 = 0) (h3 : C 3 = 0) (θ : ℝ) :
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  have hsum : Tendsto (fun r ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2)
      (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
    have ht1 : Tendsto (fun r ↦
        ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2)
        (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        ((tendsto_radU2_of_one_le hd hr₀ hm).pow 2)).mul tendsto_const_nhds)
    have ht2 : Tendsto (fun r ↦
        ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2)
        (𝓝[>] (lebrunZhangThreshold d B)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        ((tendsto_radU3_of_one_le hd hr₀ hm).pow 2)).mul tendsto_const_nhds)
    simpa [h0, h3] using ht1.add ht2
  have h := ((Real.continuous_sqrt.tendsto 0).comp hsum).congr (fun _ ↦ rfl)
  rw [Real.sqrt_zero] at h
  exact h

/-! ### 3. Angular Plane Approach and Building Blocks -/

/-- As `θ → 0⁺`, `polarToCartesian ![r, θ, φ, ψ]` approaches the `x₁ x₂`-plane
`x₃ = 0 ∧ x₀ = 0`. -/
theorem polarToCartesian_tendsto_x1x2_plane (r φ ψ : ℝ) :
    Tendsto (fun θ ↦ polarToCartesian ![r, θ, φ, ψ] 3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun θ ↦ polarToCartesian ![r, θ, φ, ψ] 0) (𝓝[>] 0) (𝓝 0) := by
  have hc3 : Continuous (fun θ : ℝ ↦
      r * Real.sin (θ / 2) * Real.cos ((ψ - φ) / 2)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).mul
      continuous_const
  have hc0 : Continuous (fun θ : ℝ ↦
      r * Real.sin (θ / 2) * Real.sin ((ψ - φ) / 2)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).mul
      continuous_const
  refine ⟨?_, ?_⟩
  · simpa [polarToCartesian_apply_3] using
      (hc3.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa [polarToCartesian_apply_0] using
      (hc0.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- As `θ → π⁻`, `polarToCartesian ![r, θ, φ, ψ]` approaches the `x₃ x₀`-plane
`x₁ = 0 ∧ x₂ = 0`. -/
theorem polarToCartesian_tendsto_x3x0_plane (r φ ψ : ℝ) :
    Tendsto (fun θ ↦ polarToCartesian ![r, θ, φ, ψ] 1) (𝓝[<] Real.pi) (𝓝 0) ∧
    Tendsto (fun θ ↦ polarToCartesian ![r, θ, φ, ψ] 2) (𝓝[<] Real.pi) (𝓝 0) := by
  have hc1 : Continuous (fun θ : ℝ ↦
      r * Real.cos (θ / 2) * Real.cos ((ψ + φ) / 2)) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).mul
      continuous_const
  have hc2 : Continuous (fun θ : ℝ ↦
      r * Real.cos (θ / 2) * Real.sin ((ψ + φ) / 2)) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).mul
      continuous_const
  refine ⟨?_, ?_⟩
  · simpa [polarToCartesian_apply_1, Real.cos_pi_div_two] using
      (hc1.continuousAt (x := Real.pi)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
  · simpa [polarToCartesian_apply_2, Real.cos_pi_div_two] using
      (hc2.continuousAt (x := Real.pi)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))

private lemma normSlice_tendsto_atTop_nhdsGT_zero_02 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C 0 ≠ 0 ∨ C 2 ≠ 0) (ha : angExpAMinus d m n < 0)
    {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h0 | h2
  · have hc : 0 < ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h0)) (sq_pos_of_pos (radU1_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_0 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV1_nhdsGT_zero_atTop d m n ha)
  · have hc : 0 < ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h2)) (sq_pos_of_pos (radU3_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_2 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV3_nhdsGT_zero_atTop d m n ha)

private lemma normSlice_tendsto_atTop_nhdsGT_zero_13 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C 1 ≠ 0 ∨ C 3 ≠ 0)
    (ha : -(d : ℝ) / 2 < angExpAMinus d m n) {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h1 | h3
  · have hc : 0 < ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h1)) (sq_pos_of_pos (radU2_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_1 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV2_nhdsGT_zero_atTop d m n ha)
  · have hc : 0 < ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h3)) (sq_pos_of_pos (radU4_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_3 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV4_nhdsGT_zero_atTop d m n ha)

private lemma normSlice_tendsto_atTop_nhdsGT_zero_ne {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C ≠ 0) (ha1 : -(d : ℝ) / 2 < angExpAMinus d m n)
    (ha2 : angExpAMinus d m n < 0) {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hC
  fin_cases i
  · exact normSlice_tendsto_atTop_nhdsGT_zero_02 hd hB (Or.inl hi) ha2 hr
  · exact normSlice_tendsto_atTop_nhdsGT_zero_13 hd hB (Or.inl hi) ha1 hr
  · exact normSlice_tendsto_atTop_nhdsGT_zero_02 hd hB (Or.inr hi) ha2 hr
  · exact normSlice_tendsto_atTop_nhdsGT_zero_13 hd hB (Or.inr hi) ha1 hr

private lemma normSlice_tendsto_atTop_nhdsLT_pi_02 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C 0 ≠ 0 ∨ C 2 ≠ 0)
    (hb : -(d : ℝ) / 2 < angExpBMinus d m n) {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h0 | h2
  · have hc : 0 < ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h0)) (sq_pos_of_pos (radU1_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_0 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV1_nhdsLT_pi_atTop d m n hb)
  · have hc : 0 < ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h2)) (sq_pos_of_pos (radU3_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_2 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV3_nhdsLT_pi_atTop d m n hb)

private lemma normSlice_tendsto_atTop_nhdsLT_pi_13 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C 1 ≠ 0 ∨ C 3 ≠ 0) (hb : angExpBMinus d m n < 0)
    {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop := by
  have hr₀ := lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB
  rcases hC with h1 | h3
  · have hc : 0 < ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h1)) (sq_pos_of_pos (radU2_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_1 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV2_nhdsLT_pi_atTop d m n hb)
  · have hc : 0 < ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.2 h3)) (sq_pos_of_pos (radU4_pos m hd hr₀ hr))
    refine tendsto_normSlice_atTop_of_3 ?_
    simpa only [mul_assoc] using
      tendsto_const_mul_sq_atTop hc (tendsto_angV4_nhdsLT_pi_atTop d m n hb)

private lemma normSlice_tendsto_atTop_nhdsLT_pi_ne {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    {m n : ℤ} {C : Fin 4 → ℂ} (hC : C ≠ 0) (hb1 : -(d : ℝ) / 2 < angExpBMinus d m n)
    (hb2 : angExpBMinus d m n < 0) {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hC
  fin_cases i
  · exact normSlice_tendsto_atTop_nhdsLT_pi_02 hd hB (Or.inl hi) hb1 hr
  · exact normSlice_tendsto_atTop_nhdsLT_pi_13 hd hB (Or.inl hi) hb2 hr
  · exact normSlice_tendsto_atTop_nhdsLT_pi_02 hd hB (Or.inr hi) hb1 hr
  · exact normSlice_tendsto_atTop_nhdsLT_pi_13 hd hB (Or.inr hi) hb2 hr

private lemma normSlice_finite_nhdsGT_zero_of_02_zero {d : ℕ} (B : ℝ) (m n : ℤ)
    {C : Fin 4 → ℂ} (h0 : C 0 = 0) (h2 : C 2 = 0) (ha : angExpAMinus d m n ≤ -(d : ℝ) / 2)
    (r : ℝ) : ∃ L : ℝ, Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨c, _, hc⟩ := tendsto_angV2_nhdsGT_zero_finite d m n ha
  have hs : Tendsto (fun θ ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) (𝓝[>] 0)
      (𝓝 (‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2)) := by
    have h1 := (tendsto_const_nhds
      (x := ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    have h3 := (tendsto_const_nhds
      (x := ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    simpa [h0, h2, angV4_def] using h1.add h3
  exact ⟨_, (Real.continuous_sqrt.tendsto _).comp hs⟩

private lemma normSlice_finite_nhdsGT_zero_of_13_zero {d : ℕ} (B : ℝ) (m n : ℤ)
    {C : Fin 4 → ℂ} (h1 : C 1 = 0) (h3 : C 3 = 0) (ha : 0 ≤ angExpAMinus d m n)
    (r : ℝ) : ∃ L : ℝ, Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨c, _, hc⟩ := tendsto_angV1_nhdsGT_zero_finite d m n ha
  have hs : Tendsto (fun θ ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) (𝓝[>] 0)
      (𝓝 (‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2)) := by
    have h0 := (tendsto_const_nhds
      (x := ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    have h2 := (tendsto_const_nhds
      (x := ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    simpa [h1, h3, angV3_def] using h0.add h2
  exact ⟨_, (Real.continuous_sqrt.tendsto _).comp hs⟩

private lemma normSlice_finite_nhdsLT_pi_of_02_zero {d : ℕ} (B : ℝ) (m n : ℤ)
    {C : Fin 4 → ℂ} (h0 : C 0 = 0) (h2 : C 2 = 0) (hb : 0 ≤ angExpBMinus d m n) (r : ℝ) :
    ∃ L : ℝ, Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) (𝓝 L) := by
  obtain ⟨c, _, hc⟩ := tendsto_angV2_nhdsLT_pi_finite d m n hb
  have hs : Tendsto (fun θ ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) (𝓝[<] Real.pi)
      (𝓝 (‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2)) := by
    have h1 := (tendsto_const_nhds
      (x := ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    have h3 := (tendsto_const_nhds
      (x := ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    simpa [h0, h2, angV4_def] using h1.add h3
  exact ⟨_, (Real.continuous_sqrt.tendsto _).comp hs⟩

private lemma normSlice_finite_nhdsLT_pi_of_13_zero {d : ℕ} (B : ℝ) (m n : ℤ)
    {C : Fin 4 → ℂ} (h1 : C 1 = 0) (h3 : C 3 = 0) (hb : angExpBMinus d m n ≤ -(d : ℝ) / 2)
    (r : ℝ) :
    ∃ L : ℝ, Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) (𝓝 L) := by
  obtain ⟨c, _, hc⟩ := tendsto_angV1_nhdsLT_pi_finite d m n hb
  have hs : Tendsto (fun θ ↦
      ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * angV1 d m n θ ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m (lebrunZhangThreshold d B) r ^ 2 * angV2 d m n θ ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * angV3 d m n θ ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m (lebrunZhangThreshold d B) r ^ 2 * angV4 d m n θ ^ 2) (𝓝[<] Real.pi)
      (𝓝 (‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2 * c ^ 2)) := by
    have h0 := (tendsto_const_nhds
      (x := ‖C 0‖ ^ 2 * radU1 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    have h2 := (tendsto_const_nhds
      (x := ‖C 2‖ ^ 2 * radU3 d m (lebrunZhangThreshold d B) r ^ 2)).mul (hc.pow 2)
    simpa [h1, h3, angV3_def] using h0.add h2
  exact ⟨_, (Real.continuous_sqrt.tendsto _).comp hs⟩

private lemma manifold_nhdsGT_zero_of_normSlice {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) {C : Fin 4 → ℂ} {r : ℝ} (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ)
    (hslice : Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop) :
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] 0)) atTop := by
  have heq : (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
      spinorNorm (harmonicSpinorAnsatz hd hB m n C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
          ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩))) =
      fun θ : Set.Ioo (0 : ℝ) Real.pi ↦ harmonicSpinorNormSlice d B m n C r θ.1 := by
    ext θ; exact spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice hd hB m n C hr θ.2
  rw [heq]; exact hslice.comp Filter.tendsto_comap

private lemma manifold_nhdsLT_pi_of_normSlice {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) {C : Fin 4 → ℂ} {r : ℝ} (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ)
    (hslice : Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop) :
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[<] Real.pi)) atTop := by
  have heq : (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
      spinorNorm (harmonicSpinorAnsatz hd hB m n C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
          ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩))) =
      fun θ : Set.Ioo (0 : ℝ) Real.pi ↦ harmonicSpinorNormSlice d B m n C r θ.1 := by
    ext θ; exact spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice hd hB m n C hr θ.2
  rw [heq]; exact hslice.comp Filter.tendsto_comap

/-! ### 4. Angular Singularity Cases `(1)`–`(9)` -/

/-- Radial singularity predicate at `r = r₀`, including both norm-slice and manifold
radial-ray blowup. -/
def SingRadial (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  (∀ θ ∈ Set.Ioo 0 Real.pi,
    Tendsto (fun r ↦ harmonicSpinorNormSlice d B m n C r θ)
      (𝓝[>] (lebrunZhangThreshold d B)) atTop) ∧
  (∀ θ (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ ψ : ℝ),
    Tendsto (fun r : Set.Ioi (lebrunZhangThreshold d B) ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] (lebrunZhangThreshold d B))) atTop)

/-- Singularity of `v₁, v₂, v₃, v₄` and `|Φ|` along the `x₁ x₂`-plane (`θ → 0⁺`, `x₃ = x₀ = 0`). -/
def SingX12All (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV1 d m n) (𝓝[>] 0) atTop ∧ Tendsto (angV2 d m n) (𝓝[>] 0) atTop ∧
  Tendsto (angV3 d m n) (𝓝[>] 0) atTop ∧ Tendsto (angV4 d m n) (𝓝[>] 0) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] 0)) atTop)

/-- Singularity of `v₂, v₄` and `|Φ|` along the `x₁ x₂`-plane (`θ → 0⁺`, `x₃ = x₀ = 0`). -/
def SingX12Even (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV2 d m n) (𝓝[>] 0) atTop ∧ Tendsto (angV4 d m n) (𝓝[>] 0) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] 0)) atTop)

/-- Singularity of `v₁, v₃` and `|Φ|` along the `x₁ x₂`-plane (`θ → 0⁺`, `x₃ = x₀ = 0`). -/
def SingX12Odd (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV1 d m n) (𝓝[>] 0) atTop ∧ Tendsto (angV3 d m n) (𝓝[>] 0) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[>] 0) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[>] 0)) atTop)

/-- Singularity of `v₁, v₂, v₃, v₄` and `|Φ|` along the `x₃ x₀`-plane (`θ → π⁻`, `x₁ = x₂ = 0`). -/
def SingX30All (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV1 d m n) (𝓝[<] Real.pi) atTop ∧ Tendsto (angV2 d m n) (𝓝[<] Real.pi) atTop ∧
  Tendsto (angV3 d m n) (𝓝[<] Real.pi) atTop ∧ Tendsto (angV4 d m n) (𝓝[<] Real.pi) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[<] Real.pi)) atTop)

/-- Singularity of `v₁, v₃` and `|Φ|` along the `x₃ x₀`-plane (`θ → π⁻`, `x₁ = x₂ = 0`). -/
def SingX30Odd (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV1 d m n) (𝓝[<] Real.pi) atTop ∧ Tendsto (angV3 d m n) (𝓝[<] Real.pi) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[<] Real.pi)) atTop)

/-- Singularity of `v₂, v₄` and `|Φ|` along the `x₃ x₀`-plane (`θ → π⁻`, `x₁ = x₂ = 0`). -/
def SingX30Even (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) : Prop :=
  Tendsto (angV2 d m n) (𝓝[<] Real.pi) atTop ∧ Tendsto (angV4 d m n) (𝓝[<] Real.pi) atTop ∧
  (∀ r, lebrunZhangThreshold d B < r →
    Tendsto (fun θ ↦ harmonicSpinorNormSlice d B m n C r θ) (𝓝[<] Real.pi) atTop) ∧
  (∀ r (hr : lebrunZhangThreshold d B < r) (φ ψ : ℝ),
    Tendsto (fun θ : Set.Ioo (0 : ℝ) Real.pi ↦
        spinorNorm (harmonicSpinorAnsatz hd hB m n C
          (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB)
            ⟨![r, θ.1, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨hr, θ.2.1, θ.2.2⟩⟩)))
      (Filter.comap Subtype.val (𝓝[<] Real.pi)) atTop)

private lemma mk_SingX12All {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha1 : -(d : ℝ) / 2 < angExpAMinus d m n) (ha2 : angExpAMinus d m n < 0) (hC : C ≠ 0) :
    SingX12All d B hd hB m n C :=
  ⟨tendsto_angV1_nhdsGT_zero_atTop d m n ha2, tendsto_angV2_nhdsGT_zero_atTop d m n ha1,
   tendsto_angV3_nhdsGT_zero_atTop d m n ha2, tendsto_angV4_nhdsGT_zero_atTop d m n ha1,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsGT_zero_ne hd hB hC ha1 ha2 hr,
   fun _ hr φ ψ ↦ manifold_nhdsGT_zero_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsGT_zero_ne hd hB hC ha1 ha2 hr)⟩

private lemma mk_SingX12Even {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : -(d : ℝ) / 2 < angExpAMinus d m n) (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) :
    SingX12Even d B hd hB m n C :=
  ⟨tendsto_angV2_nhdsGT_zero_atTop d m n ha, tendsto_angV4_nhdsGT_zero_atTop d m n ha,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsGT_zero_13 hd hB hC13 ha hr,
   fun _ hr φ ψ ↦ manifold_nhdsGT_zero_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsGT_zero_13 hd hB hC13 ha hr)⟩

private lemma mk_SingX12Odd {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : angExpAMinus d m n < 0) (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) :
    SingX12Odd d B hd hB m n C :=
  ⟨tendsto_angV1_nhdsGT_zero_atTop d m n ha, tendsto_angV3_nhdsGT_zero_atTop d m n ha,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsGT_zero_02 hd hB hC02 ha hr,
   fun _ hr φ ψ ↦ manifold_nhdsGT_zero_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsGT_zero_02 hd hB hC02 ha hr)⟩

private lemma mk_SingX30All {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (hb1 : -(d : ℝ) / 2 < angExpBMinus d m n) (hb2 : angExpBMinus d m n < 0) (hC : C ≠ 0) :
    SingX30All d B hd hB m n C :=
  ⟨tendsto_angV1_nhdsLT_pi_atTop d m n hb1, tendsto_angV2_nhdsLT_pi_atTop d m n hb2,
   tendsto_angV3_nhdsLT_pi_atTop d m n hb1, tendsto_angV4_nhdsLT_pi_atTop d m n hb2,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsLT_pi_ne hd hB hC hb1 hb2 hr,
   fun _ hr φ ψ ↦ manifold_nhdsLT_pi_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsLT_pi_ne hd hB hC hb1 hb2 hr)⟩

private lemma mk_SingX30Odd {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (hb : -(d : ℝ) / 2 < angExpBMinus d m n) (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) :
    SingX30Odd d B hd hB m n C :=
  ⟨tendsto_angV1_nhdsLT_pi_atTop d m n hb, tendsto_angV3_nhdsLT_pi_atTop d m n hb,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsLT_pi_02 hd hB hC02 hb hr,
   fun _ hr φ ψ ↦ manifold_nhdsLT_pi_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsLT_pi_02 hd hB hC02 hb hr)⟩

private lemma mk_SingX30Even {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (hb : angExpBMinus d m n < 0) (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) :
    SingX30Even d B hd hB m n C :=
  ⟨tendsto_angV2_nhdsLT_pi_atTop d m n hb, tendsto_angV4_nhdsLT_pi_atTop d m n hb,
   fun _ hr ↦ normSlice_tendsto_atTop_nhdsLT_pi_13 hd hB hC13 hb hr,
   fun _ hr φ ψ ↦ manifold_nhdsLT_pi_of_normSlice hd hB m n hr φ ψ
     (normSlice_tendsto_atTop_nhdsLT_pi_13 hd hB hC13 hb hr)⟩

/-- Sharp conjunctive angular singularity (case 1):
`-d / 2 < a_{mn}^- < 0`, `-d / 2 < b_{mn}^- < 0`. -/
theorem prop4_1_case1 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha1 : -(d : ℝ) / 2 < angExpAMinus d m n) (ha2 : angExpAMinus d m n < 0)
    (hb1 : -(d : ℝ) / 2 < angExpBMinus d m n) (hb2 : angExpBMinus d m n < 0)
    (hC : C ≠ 0) :
    SingX12All d B hd hB m n C ∧ SingX30All d B hd hB m n C :=
  ⟨mk_SingX12All hd hB m n ha1 ha2 hC, mk_SingX30All hd hB m n hb1 hb2 hC⟩

/-- Sharp conjunctive angular singularity (case 2): `-d / 2 < a_{mn}^- < 0`, `0 ≤ b_{mn}^-`. -/
theorem prop4_1_case2 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha1 : -(d : ℝ) / 2 < angExpAMinus d m n) (ha2 : angExpAMinus d m n < 0)
    (hb : 0 ≤ angExpBMinus d m n) (hC : C ≠ 0) (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) :
    SingX12All d B hd hB m n C ∧ SingX30Odd d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12All hd hB m n ha1 ha2 hC, mk_SingX30Odd hd hB m n (by linarith) hC02⟩

/-- Sharp conjunctive angular singularity (case 3):
`-d / 2 < a_{mn}^- < 0`, `b_{mn}^- ≤ -d / 2`. -/
theorem prop4_1_case3 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha1 : -(d : ℝ) / 2 < angExpAMinus d m n) (ha2 : angExpAMinus d m n < 0)
    (hb : angExpBMinus d m n ≤ -(d : ℝ) / 2) (hC : C ≠ 0) (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) :
    SingX12All d B hd hB m n C ∧ SingX30Even d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12All hd hB m n ha1 ha2 hC, mk_SingX30Even hd hB m n (by linarith) hC13⟩

/-- Sharp conjunctive angular singularity (case 4): `0 ≤ a_{mn}^-`, `-d / 2 < b_{mn}^- < 0`. -/
theorem prop4_1_case4 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : 0 ≤ angExpAMinus d m n) (hb1 : -(d : ℝ) / 2 < angExpBMinus d m n)
    (hb2 : angExpBMinus d m n < 0) (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) (hC : C ≠ 0) :
    SingX12Even d B hd hB m n C ∧ SingX30All d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Even hd hB m n (by linarith) hC13, mk_SingX30All hd hB m n hb1 hb2 hC⟩

/-- Sharp conjunctive angular singularity (case 5): `0 ≤ a_{mn}^-`, `0 ≤ b_{mn}^-`. -/
theorem prop4_1_case5 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : 0 ≤ angExpAMinus d m n) (hb : 0 ≤ angExpBMinus d m n)
    (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) :
    SingX12Even d B hd hB m n C ∧ SingX30Odd d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Even hd hB m n (by linarith) hC13, mk_SingX30Odd hd hB m n (by linarith) hC02⟩

/-- Sharp conjunctive angular singularity (case 6): `0 ≤ a_{mn}^-`, `b_{mn}^- ≤ -d / 2`. -/
theorem prop4_1_case6 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : 0 ≤ angExpAMinus d m n) (hb : angExpBMinus d m n ≤ -(d : ℝ) / 2)
    (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) :
    SingX12Even d B hd hB m n C ∧ SingX30Even d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Even hd hB m n (by linarith) hC13, mk_SingX30Even hd hB m n (by linarith) hC13⟩

/-- Sharp conjunctive angular singularity (case 7):
`a_{mn}^- ≤ -d / 2`, `-d / 2 < b_{mn}^- < 0`. -/
theorem prop4_1_case7 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : angExpAMinus d m n ≤ -(d : ℝ) / 2) (hb1 : -(d : ℝ) / 2 < angExpBMinus d m n)
    (hb2 : angExpBMinus d m n < 0) (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) (hC : C ≠ 0) :
    SingX12Odd d B hd hB m n C ∧ SingX30All d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Odd hd hB m n (by linarith) hC02, mk_SingX30All hd hB m n hb1 hb2 hC⟩

/-- Sharp conjunctive angular singularity (case 8): `a_{mn}^- ≤ -d / 2`, `0 ≤ b_{mn}^-`. -/
theorem prop4_1_case8 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : angExpAMinus d m n ≤ -(d : ℝ) / 2) (hb : 0 ≤ angExpBMinus d m n)
    (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) :
    SingX12Odd d B hd hB m n C ∧ SingX30Odd d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Odd hd hB m n (by linarith) hC02, mk_SingX30Odd hd hB m n (by linarith) hC02⟩

/-- Sharp conjunctive angular singularity (case 9): `a_{mn}^- ≤ -d / 2`, `b_{mn}^- ≤ -d / 2`. -/
theorem prop4_1_case9 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (ha : angExpAMinus d m n ≤ -(d : ℝ) / 2) (hb : angExpBMinus d m n ≤ -(d : ℝ) / 2)
    (hC02 : C 0 ≠ 0 ∨ C 2 ≠ 0) (hC13 : C 1 ≠ 0 ∨ C 3 ≠ 0) :
    SingX12Odd d B hd hB m n C ∧ SingX30Even d B hd hB m n C := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast lt_trans zero_lt_two hd
  exact ⟨mk_SingX12Odd hd hB m n (by linarith) hC02, mk_SingX30Even hd hB m n (by linarith) hC13⟩

/-- Disjunctive radial and nine-case angular singularity trichotomy under `∀ i, C i ≠ 0`:
radial blowup at `r = r₀` and all nine angular singularity cases `(1)`–`(9)`. -/
theorem proposition_4_1 {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) {C : Fin 4 → ℂ}
    (hC : ∀ i : Fin 4, C i ≠ 0) :
    SingRadial d B hd hB m n C ∧
    ((-(d : ℝ) / 2 < angExpAMinus d m n ∧ angExpAMinus d m n < 0) →
      (-(d : ℝ) / 2 < angExpBMinus d m n ∧ angExpBMinus d m n < 0) →
        SingX12All d B hd hB m n C ∨ SingX30All d B hd hB m n C) ∧
    ((-(d : ℝ) / 2 < angExpAMinus d m n ∧ angExpAMinus d m n < 0) →
      0 ≤ angExpBMinus d m n → SingX12All d B hd hB m n C ∨ SingX30Odd d B hd hB m n C) ∧
    ((-(d : ℝ) / 2 < angExpAMinus d m n ∧ angExpAMinus d m n < 0) →
      angExpBMinus d m n ≤ -(d : ℝ) / 2 →
        SingX12All d B hd hB m n C ∨ SingX30Even d B hd hB m n C) ∧
    (0 ≤ angExpAMinus d m n →
      (-(d : ℝ) / 2 < angExpBMinus d m n ∧ angExpBMinus d m n < 0) →
        SingX12Even d B hd hB m n C ∨ SingX30All d B hd hB m n C) ∧
    (0 ≤ angExpAMinus d m n → 0 ≤ angExpBMinus d m n →
      SingX12Even d B hd hB m n C ∨ SingX30Odd d B hd hB m n C) ∧
    (0 ≤ angExpAMinus d m n → angExpBMinus d m n ≤ -(d : ℝ) / 2 →
      SingX12Even d B hd hB m n C ∨ SingX30Even d B hd hB m n C) ∧
    (angExpAMinus d m n ≤ -(d : ℝ) / 2 →
      (-(d : ℝ) / 2 < angExpBMinus d m n ∧ angExpBMinus d m n < 0) →
        SingX12Odd d B hd hB m n C ∨ SingX30All d B hd hB m n C) ∧
    (angExpAMinus d m n ≤ -(d : ℝ) / 2 → 0 ≤ angExpBMinus d m n →
      SingX12Odd d B hd hB m n C ∨ SingX30Odd d B hd hB m n C) ∧
    (angExpAMinus d m n ≤ -(d : ℝ) / 2 → angExpBMinus d m n ≤ -(d : ℝ) / 2 →
      SingX12Odd d B hd hB m n C ∨ SingX30Even d B hd hB m n C) := by
  have hne : C ≠ 0 := fun h ↦ hC 0 (congrFun h 0)
  refine ⟨⟨fun θ hθ ↦ harmonicSpinorNormSlice_radial_tendsto_atTop_of_all_ne_zero hd hB m n hC hθ,
      fun θ hθ φ ψ ↦
        harmonicSpinorAnsatz_radial_tendsto_atTop_of_all_ne_zero hd hB m n hC hθ φ ψ⟩,
    fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ Or.inl (prop4_1_case1 hd hB m n ha1 ha2 hb1 hb2 hne).1,
    fun ⟨ha1, ha2⟩ hb ↦ Or.inl (prop4_1_case2 hd hB m n ha1 ha2 hb hne (Or.inl (hC 0))).1,
    fun ⟨ha1, ha2⟩ hb ↦ Or.inl (prop4_1_case3 hd hB m n ha1 ha2 hb hne (Or.inl (hC 1))).1,
    fun ha ⟨hb1, hb2⟩ ↦ Or.inl (prop4_1_case4 hd hB m n ha hb1 hb2 (Or.inl (hC 1)) hne).1,
    fun ha hb ↦ Or.inl (prop4_1_case5 hd hB m n ha hb (Or.inl (hC 1)) (Or.inl (hC 0))).1,
    fun ha hb ↦ Or.inl (prop4_1_case6 hd hB m n ha hb (Or.inl (hC 1))).1,
    fun ha ⟨hb1, hb2⟩ ↦ Or.inl (prop4_1_case7 hd hB m n ha hb1 hb2 (Or.inl (hC 0)) hne).1,
    fun ha hb ↦ Or.inl (prop4_1_case8 hd hB m n ha hb (Or.inl (hC 0))).1,
    fun ha hb ↦ Or.inl (prop4_1_case9 hd hB m n ha hb (Or.inl (hC 0)) (Or.inl (hC 1))).1⟩

/-! ### 5. Disproofs of Unguarded Singularity Claims -/

/-- Shorthand predicate stating that `harmonicSpinorAnsatz hd hB m n C` is a harmonic spinor on
`WithMetric (lebrunZhangMetric hd hB)`. -/
def IsLZHarmonicAnsatz (d : ℕ) (B : ℝ) (hd : 2 < d) (hB : 0 < B) (m n : ℤ)
    (C : Fin 4 → ℂ) : Prop :=
  IsHarmonicSpinor (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
    (harmonicSpinorAnsatz hd hB m n C)

/-- Every `(d, B, m, n, C)` with `2 < d`, `0 < B` yields a LeBrun--Zhang harmonic spinor. -/
theorem isLZHarmonicAnsatz_of_params {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ)
    (C : Fin 4 → ℂ) : IsLZHarmonicAnsatz d B hd hB m n C :=
  isHarmonicSpinor_harmonicSpinorAnsatz hd hB m n C

/-- **Counterexample 1** (`d = 3, B = 1, m = 0, n = 0, C = 0`): `Φ = 0` is a valid harmonic
spinor ansatz whose norm is identically `0` everywhere and does not blow up radially or on
either angular plane. -/
theorem prop4_1_counterexample_zero :
    let r₀ := lebrunZhangThreshold 3 1
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 0 ∧
    (∀ x, spinorNorm (harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 0 0 0 x) = 0) ∧
    (∀ θ ∈ Set.Ioo 0 Real.pi,
      ¬ Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 0 0 0 r θ) (𝓝[>] r₀) atTop) ∧
    (∀ r, r₀ < r →
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 0 0 0 r θ) (𝓝[>] 0) atTop) ∧
    (∀ r, r₀ < r →
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 0 0 0 r θ) (𝓝[<] Real.pi) atTop) ∧
    ¬ SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 0 := by
  have _ := neBot_nhdsGT (lebrunZhangThreshold 3 1)
  have _ := neBot_nhdsGT (0 : ℝ)
  have _ := neBot_nhdsLT Real.pi
  have hzero : ∀ r θ, harmonicSpinorNormSlice 3 1 0 0 0 r θ = 0 := fun r θ ↦ by
    simp [harmonicSpinorNormSlice_apply]
  have hrad : ∀ θ ∈ Set.Ioo 0 Real.pi, ¬ Tendsto
      (fun r ↦ harmonicSpinorNormSlice 3 1 0 0 0 r θ)
      (𝓝[>] (lebrunZhangThreshold 3 1)) atTop := fun θ _ ↦ by
    simpa [hzero] using not_tendsto_atTop_of_tendsto_nhds
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (lebrunZhangThreshold 3 1)))
  refine ⟨isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one 0 0 0, fun x ↦ ?_,
    hrad, fun r _ ↦ ?_, fun r _ ↦ ?_, fun h ↦ hrad (Real.pi / 2)
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩ (h.1 _ ⟨half_pos Real.pi_pos,
        half_lt_self Real.pi_pos⟩)⟩
  · rw [spinorNorm_harmonicSpinorAnsatz_eq_harmonicSpinorNormSlice
      (Nat.lt_succ_self 2) zero_lt_one 0 0 0 x, hzero]
  · simpa [hzero] using not_tendsto_atTop_of_tendsto_nhds
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
  · simpa [hzero] using not_tendsto_atTop_of_tendsto_nhds
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] Real.pi))

/-- **Counterexample 2a** (`d = 3, B = 1, m = -1, n = 0, C = ![1, 0, 0, 0]`): a nowhere-vanishing
harmonic spinor whose radial norm tends to `0` (`¬ Tendsto ... atTop`) as `r → r₀⁺` both on slices
and on manifold radial rays, refuting `SingRadial`. -/
theorem prop4_1_counterexample_radial_le_neg_one :
    let r₀ := lebrunZhangThreshold 3 1
    let C : Fin 4 → ℂ := ![1, 0, 0, 0]
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C x ≠ 0) ∧
    (∀ θ ∈ Set.Ioo 0 Real.pi,
      Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] r₀) (𝓝 0) ∧
      ¬ Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] r₀) atTop) ∧
    (∀ θ (hθ : θ ∈ Set.Ioo 0 Real.pi) φ ψ,
      ¬ Tendsto (fun r : Set.Ioi r₀ ↦
          spinorNorm (harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C
            (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric (Nat.lt_succ_self 2) zero_lt_one)
              ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩)))
        (Filter.comap Subtype.val (𝓝[>] r₀)) atTop) ∧
    ¬ SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C := by
  let C : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hC : C ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have _ := neBot_nhdsGT (lebrunZhangThreshold 3 1)
  have _ := comap_subtype_neBot (self_mem_nhdsWithin : Set.Ioi (lebrunZhangThreshold 3 1) ∈
    𝓝[>] (lebrunZhangThreshold 3 1))
  have hslice : ∀ θ ∈ Set.Ioo 0 Real.pi,
      Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ)
        (𝓝[>] (lebrunZhangThreshold 3 1)) (𝓝 0) ∧
      ¬ Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ)
        (𝓝[>] (lebrunZhangThreshold 3 1)) atTop := fun θ _ ↦ by
    have ht := harmonicSpinorNormSlice_radial_tendsto_zero_of_le_neg_one
      (Nat.lt_succ_self 2) zero_lt_one (m := -1) (by omega) 0 (C := C) rfl rfl θ
    exact ⟨ht, not_tendsto_atTop_of_tendsto_nhds ht⟩
  refine ⟨isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C,
    harmonicSpinorAnsatz_ne_zero (Nat.lt_succ_self 2) zero_lt_one (-1) 0 hC,
    hslice, fun θ hθ φ ψ ↦ ?_, fun h ↦ (hslice (Real.pi / 2)
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩).2 (h.1 _ ⟨half_pos Real.pi_pos,
        half_lt_self Real.pi_pos⟩)⟩
  have ht := (harmonicSpinorNormSlice_radial_tendsto_zero_of_le_neg_one
      (Nat.lt_succ_self 2) zero_lt_one (m := -1) (by omega) 0 (C := C) rfl rfl θ).comp
    (Filter.tendsto_comap (f := (Subtype.val : Set.Ioi (lebrunZhangThreshold 3 1) → ℝ)))
  have heq : (fun r : Set.Ioi (lebrunZhangThreshold 3 1) ↦
      spinorNorm (harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric (Nat.lt_succ_self 2) zero_lt_one)
          ⟨![r.1, θ, φ, ψ], (mem_coordDomain_iff _ _).2 ⟨r.2, hθ.1, hθ.2⟩⟩))) =
      fun r : Set.Ioi (lebrunZhangThreshold 3 1) ↦
        harmonicSpinorNormSlice 3 1 (-1) 0 C r.1 θ := by
    ext r
    exact spinorNorm_harmonicSpinorAnsatz_toWithMetric_slice
      (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C r.2 hθ
  rw [heq]; exact not_tendsto_atTop_of_tendsto_nhds ht

/-- **Counterexample 2b** (`d = 3, B = 1, m = 1, n = 0, C = ![0, 1, 0, 0]`): symmetric
nowhere-vanishing harmonic spinor whose radial norm tends to `0` as `r → r₀⁺`, refuting
`SingRadial`. -/
theorem prop4_1_counterexample_radial_one_le :
    let r₀ := lebrunZhangThreshold 3 1
    let C : Fin 4 → ℂ := ![0, 1, 0, 0]
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 1 0 C x ≠ 0) ∧
    (∀ θ ∈ Set.Ioo 0 Real.pi,
      Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ) (𝓝[>] r₀) (𝓝 0) ∧
      ¬ Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ) (𝓝[>] r₀) atTop) ∧
    ¬ SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C := by
  let C : Fin 4 → ℂ := ![0, 1, 0, 0]
  have hC : C ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have _ := neBot_nhdsGT (lebrunZhangThreshold 3 1)
  have hslice : ∀ θ ∈ Set.Ioo 0 Real.pi,
      Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ)
        (𝓝[>] (lebrunZhangThreshold 3 1)) (𝓝 0) ∧
      ¬ Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ)
        (𝓝[>] (lebrunZhangThreshold 3 1)) atTop := fun θ _ ↦ by
    have ht := harmonicSpinorNormSlice_radial_tendsto_zero_of_one_le
      (Nat.lt_succ_self 2) zero_lt_one (m := 1) (by omega) 0 (C := C) rfl rfl θ
    exact ⟨ht, not_tendsto_atTop_of_tendsto_nhds ht⟩
  exact ⟨isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one 1 0 C,
    harmonicSpinorAnsatz_ne_zero (Nat.lt_succ_self 2) zero_lt_one 1 0 hC, hslice,
    fun h ↦ (hslice (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩).2
      (h.1 _ ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)⟩

/-- **Counterexample 3a** (`d = 3, B = 1, m = -1, n = 0, C = ![1, 0, 0, 0]`, case (6) inequality
regime): satisfies `0 ≤ a_{mn}^-` and `b_{mn}^- ≤ -3 / 2` and is nowhere vanishing, yet `|Φ|`
has finite limit (hence `¬ Tendsto ... atTop`) on **both** angular planes `θ → 0⁺` and `θ → π⁻`,
refuting `SingX12Even ... ∨ SingX30Even ...`. -/
theorem prop4_1_counterexample_case6 :
    let r₀ := lebrunZhangThreshold 3 1
    let C : Fin 4 → ℂ := ![1, 0, 0, 0]
    (0 ≤ angExpAMinus 3 (-1) 0 ∧ angExpBMinus 3 (-1) 0 ≤ -(3 : ℝ) / 2) ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C x ≠ 0) ∧
    (∀ r, r₀ < r →
      (∃ L₁, Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] 0) (𝓝 L₁)) ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] 0) atTop) ∧
    (∀ r, r₀ < r →
      (∃ L₂, Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[<] Real.pi) (𝓝 L₂)) ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[<] Real.pi) atTop) ∧
    ¬ (SingX12Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∨
      SingX30Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C) := by
  let C : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hC : C ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have _ := neBot_nhdsGT (0 : ℝ); have _ := neBot_nhdsLT Real.pi
  have ha : 0 ≤ angExpAMinus 3 (-1) 0 := by simp only [angExpAMinus_def]; norm_num
  have hb : angExpBMinus 3 (-1) 0 ≤ -(3 : ℝ) / 2 := by simp only [angExpBMinus_def]; norm_num
  have hx12 : ∀ r, lebrunZhangThreshold 3 1 < r →
      (∃ L₁, Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] 0) (𝓝 L₁)) ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] 0) atTop := fun r _ ↦ by
    obtain ⟨L₁, hL₁⟩ :=
      normSlice_finite_nhdsGT_zero_of_13_zero (d := 3) 1 (-1) 0 (C := C) rfl rfl ha r
    exact ⟨⟨L₁, hL₁⟩, not_tendsto_atTop_of_tendsto_nhds hL₁⟩
  have hx30 : ∀ r, lebrunZhangThreshold 3 1 < r →
      (∃ L₂, Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[<] Real.pi) (𝓝 L₂)) ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ)
        (𝓝[<] Real.pi) atTop := fun r _ ↦ by
    obtain ⟨L₂, hL₂⟩ :=
      normSlice_finite_nhdsLT_pi_of_13_zero (d := 3) 1 (-1) 0 (C := C) rfl rfl hb r
    exact ⟨⟨L₂, hL₂⟩, not_tendsto_atTop_of_tendsto_nhds hL₂⟩
  refine ⟨⟨ha, hb⟩, isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C,
    harmonicSpinorAnsatz_ne_zero (Nat.lt_succ_self 2) zero_lt_one (-1) 0 hC, hx12, hx30, ?_⟩
  rintro (h | h)
  · exact (hx12 _ (lt_add_one _)).2 (h.2.2.1 _ (lt_add_one _))
  · exact (hx30 _ (lt_add_one _)).2 (h.2.2.1 _ (lt_add_one _))

/-- **Counterexample 3b** (`d = 3, B = 1, m = 1, n = 0, C = ![0, 1, 0, 0]`, case (8) inequality
regime): satisfies `a_{mn}^- ≤ -3 / 2` and `0 ≤ b_{mn}^-` and is nowhere vanishing, yet `|Φ|`
has finite limit (hence `¬ Tendsto ... atTop`) on **both** angular planes `θ → 0⁺` and `θ → π⁻`,
refuting `SingX12Odd ... ∨ SingX30Odd ...`. -/
theorem prop4_1_counterexample_case8 :
    let r₀ := lebrunZhangThreshold 3 1
    let C : Fin 4 → ℂ := ![0, 1, 0, 0]
    (angExpAMinus 3 1 0 ≤ -(3 : ℝ) / 2 ∧ 0 ≤ angExpBMinus 3 1 0) ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 1 0 C x ≠ 0) ∧
    (∀ r, r₀ < r →
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ) (𝓝[>] 0) atTop ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ) (𝓝[<] Real.pi) atTop) ∧
    ¬ (SingX12Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∨
      SingX30Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C) := by
  let C : Fin 4 → ℂ := ![0, 1, 0, 0]
  have hC : C ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have _ := neBot_nhdsGT (0 : ℝ); have _ := neBot_nhdsLT Real.pi
  have ha : angExpAMinus 3 1 0 ≤ -(3 : ℝ) / 2 := by simp only [angExpAMinus_def]; norm_num
  have hb : 0 ≤ angExpBMinus 3 1 0 := by simp only [angExpBMinus_def]; norm_num
  have hang : ∀ r, lebrunZhangThreshold 3 1 < r →
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ) (𝓝[>] 0) atTop ∧
      ¬ Tendsto (fun θ ↦ harmonicSpinorNormSlice 3 1 1 0 C r θ)
        (𝓝[<] Real.pi) atTop := fun r _ ↦ by
    obtain ⟨_, hL₁⟩ :=
      normSlice_finite_nhdsGT_zero_of_02_zero (d := 3) 1 1 0 (C := C) rfl rfl ha r
    obtain ⟨_, hL₂⟩ :=
      normSlice_finite_nhdsLT_pi_of_02_zero (d := 3) 1 1 0 (C := C) rfl rfl hb r
    exact ⟨not_tendsto_atTop_of_tendsto_nhds hL₁, not_tendsto_atTop_of_tendsto_nhds hL₂⟩
  refine ⟨⟨ha, hb⟩, isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one 1 0 C,
    harmonicSpinorAnsatz_ne_zero (Nat.lt_succ_self 2) zero_lt_one 1 0 hC, hang, ?_⟩
  rintro (h | h)
  · exact (hang _ (lt_add_one _)).1 (h.2.2.1 _ (lt_add_one _))
  · exact (hang _ (lt_add_one _)).2 (h.2.2.1 _ (lt_add_one _))

/-! ### 6. Non-Vacuity: Explicit `(3, m, n)` Witnesses for Cases `(1)`–`(9)` -/

private lemma witness_C_all_ne_zero : ∀ i : Fin 4, (![1, 1, 1, 1] : Fin 4 → ℂ) i ≠ 0 := by
  intro i; fin_cases i <;> exact one_ne_zero

private lemma witness_C_ne_zero : (![1, 1, 1, 1] : Fin 4 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

private lemma witness31_base (m n : ℤ) :
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one m n ![1, 1, 1, 1] ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one m n ![1, 1, 1, 1] x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one m n ![1, 1, 1, 1] :=
  ⟨isLZHarmonicAnsatz_of_params (Nat.lt_succ_self 2) zero_lt_one m n _,
   harmonicSpinorAnsatz_ne_zero (Nat.lt_succ_self 2) zero_lt_one m n witness_C_ne_zero,
   ⟨fun _ hθ ↦ harmonicSpinorNormSlice_radial_tendsto_atTop_of_all_ne_zero
      (Nat.lt_succ_self 2) zero_lt_one m n witness_C_all_ne_zero hθ,
    fun _ hθ φ ψ ↦ harmonicSpinorAnsatz_radial_tendsto_atTop_of_all_ne_zero
      (Nat.lt_succ_self 2) zero_lt_one m n witness_C_all_ne_zero hθ φ ψ⟩⟩

/-- Joint non-vacuity witness for case (1): `(d, B, m, n) = (3, 1, 0, 0)`. -/
theorem prop4_1_witness_case1 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    (-(3 : ℝ) / 2 < angExpAMinus 3 0 0 ∧ angExpAMinus 3 0 0 < 0) ∧
    (-(3 : ℝ) / 2 < angExpBMinus 3 0 0 ∧ angExpBMinus 3 0 0 < 0) ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 0 0 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 C ∧
    SingX12All 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 C ∧
    SingX30All 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 0 C := by
  have ha1 : -(3 : ℝ) / 2 < angExpAMinus 3 0 0 := by simp [angExpAMinus_def]; norm_num
  have ha2 : angExpAMinus 3 0 0 < 0 := by simp [angExpAMinus_def]; norm_num
  have hb1 : -(3 : ℝ) / 2 < angExpBMinus 3 0 0 := by simp [angExpBMinus_def]; norm_num
  have hb2 : angExpBMinus 3 0 0 < 0 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 0 0
  obtain ⟨hs1, hs2⟩ := prop4_1_case1 (Nat.lt_succ_self 2) zero_lt_one 0 0
    ha1 ha2 hb1 hb2 witness_C_ne_zero
  exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (2): `(d, B, m, n) = (3, 1, 1, 1)`. -/
theorem prop4_1_witness_case2 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    (-(3 : ℝ) / 2 < angExpAMinus 3 1 1 ∧ angExpAMinus 3 1 1 < 0) ∧
    0 ≤ angExpBMinus 3 1 1 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 1 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 1 1 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 1 C ∧
    SingX12All 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 1 C ∧
    SingX30Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 1 C := by
  have ha1 : -(3 : ℝ) / 2 < angExpAMinus 3 1 1 := by simp [angExpAMinus_def]; norm_num
  have ha2 : angExpAMinus 3 1 1 < 0 := by simp [angExpAMinus_def]; norm_num
  have hb : 0 ≤ angExpBMinus 3 1 1 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 1 1
  obtain ⟨hs1, hs2⟩ := prop4_1_case2 (Nat.lt_succ_self 2) zero_lt_one 1 1
    ha1 ha2 hb witness_C_ne_zero (Or.inl (witness_C_all_ne_zero 0))
  exact ⟨⟨ha1, ha2⟩, hb, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (3): `(d, B, m, n) = (3, 1, -1, -2)`. -/
theorem prop4_1_witness_case3 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    (-(3 : ℝ) / 2 < angExpAMinus 3 (-1) (-2) ∧ angExpAMinus 3 (-1) (-2) < 0) ∧
    angExpBMinus 3 (-1) (-2) ≤ -(3 : ℝ) / 2 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) (-2) C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) (-2) C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) (-2) C ∧
    SingX12All 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) (-2) C ∧
    SingX30Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) (-2) C := by
  have ha1 : -(3 : ℝ) / 2 < angExpAMinus 3 (-1) (-2) := by simp [angExpAMinus_def]; norm_num
  have ha2 : angExpAMinus 3 (-1) (-2) < 0 := by simp [angExpAMinus_def]; norm_num
  have hb : angExpBMinus 3 (-1) (-2) ≤ -(3 : ℝ) / 2 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base (-1) (-2)
  obtain ⟨hs1, hs2⟩ := prop4_1_case3 (Nat.lt_succ_self 2) zero_lt_one (-1) (-2)
    ha1 ha2 hb witness_C_ne_zero (Or.inl (witness_C_all_ne_zero 1))
  exact ⟨⟨ha1, ha2⟩, hb, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (4): `(d, B, m, n) = (3, 1, -1, 1)`. -/
theorem prop4_1_witness_case4 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    0 ≤ angExpAMinus 3 (-1) 1 ∧
    (-(3 : ℝ) / 2 < angExpBMinus 3 (-1) 1 ∧ angExpBMinus 3 (-1) 1 < 0) ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 1 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 1 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 1 C ∧
    SingX12Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 1 C ∧
    SingX30All 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 1 C := by
  have ha : 0 ≤ angExpAMinus 3 (-1) 1 := by simp [angExpAMinus_def]; norm_num
  have hb1 : -(3 : ℝ) / 2 < angExpBMinus 3 (-1) 1 := by simp [angExpBMinus_def]; norm_num
  have hb2 : angExpBMinus 3 (-1) 1 < 0 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base (-1) 1
  obtain ⟨hs1, hs2⟩ := prop4_1_case4 (Nat.lt_succ_self 2) zero_lt_one (-1) 1 ha hb1 hb2
    (Or.inl (witness_C_all_ne_zero 1)) witness_C_ne_zero
  exact ⟨ha, ⟨hb1, hb2⟩, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (5): `(d, B, m, n) = (3, 1, 0, 1)`. -/
theorem prop4_1_witness_case5 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    0 ≤ angExpAMinus 3 0 1 ∧ 0 ≤ angExpBMinus 3 0 1 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 1 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 0 1 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 1 C ∧
    SingX12Even 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 1 C ∧
    SingX30Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 1 C := by
  have ha : 0 ≤ angExpAMinus 3 0 1 := by simp [angExpAMinus_def]; norm_num
  have hb : 0 ≤ angExpBMinus 3 0 1 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 0 1
  obtain ⟨hs1, hs2⟩ := prop4_1_case5 (Nat.lt_succ_self 2) zero_lt_one 0 1 ha hb
    (Or.inl (witness_C_all_ne_zero 1)) (Or.inl (witness_C_all_ne_zero 0))
  exact ⟨ha, hb, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (6): `(d, B, m, n) = (3, 1, -1, 0)`. -/
theorem prop4_1_witness_case6 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    0 ≤ angExpAMinus 3 (-1) 0 ∧ angExpBMinus 3 (-1) 0 ≤ -(3 : ℝ) / 2 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∧
    SingX12Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C ∧
    SingX30Even 3 1 (Nat.lt_succ_self 2) zero_lt_one (-1) 0 C := by
  have ha : 0 ≤ angExpAMinus 3 (-1) 0 := by simp [angExpAMinus_def]; norm_num
  have hb : angExpBMinus 3 (-1) 0 ≤ -(3 : ℝ) / 2 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base (-1) 0
  obtain ⟨hs1, hs2⟩ := prop4_1_case6 (Nat.lt_succ_self 2) zero_lt_one (-1) 0
    ha hb (Or.inl (witness_C_all_ne_zero 1))
  exact ⟨ha, hb, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (7): `(d, B, m, n) = (3, 1, 1, -2)`. -/
theorem prop4_1_witness_case7 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    angExpAMinus 3 1 (-2) ≤ -(3 : ℝ) / 2 ∧
    (-(3 : ℝ) / 2 < angExpBMinus 3 1 (-2) ∧ angExpBMinus 3 1 (-2) < 0) ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 (-2) C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 1 (-2) C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 (-2) C ∧
    SingX12Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 (-2) C ∧
    SingX30All 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 (-2) C := by
  have ha : angExpAMinus 3 1 (-2) ≤ -(3 : ℝ) / 2 := by simp [angExpAMinus_def]; norm_num
  have hb1 : -(3 : ℝ) / 2 < angExpBMinus 3 1 (-2) := by simp [angExpBMinus_def]; norm_num
  have hb2 : angExpBMinus 3 1 (-2) < 0 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 1 (-2)
  obtain ⟨hs1, hs2⟩ := prop4_1_case7 (Nat.lt_succ_self 2) zero_lt_one 1 (-2) ha hb1 hb2
    (Or.inl (witness_C_all_ne_zero 0)) witness_C_ne_zero
  exact ⟨ha, ⟨hb1, hb2⟩, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (8): `(d, B, m, n) = (3, 1, 1, 0)`. -/
theorem prop4_1_witness_case8 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    angExpAMinus 3 1 0 ≤ -(3 : ℝ) / 2 ∧ 0 ≤ angExpBMinus 3 1 0 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 1 0 C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∧
    SingX12Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C ∧
    SingX30Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 1 0 C := by
  have ha : angExpAMinus 3 1 0 ≤ -(3 : ℝ) / 2 := by simp [angExpAMinus_def]; norm_num
  have hb : 0 ≤ angExpBMinus 3 1 0 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 1 0
  obtain ⟨hs1, hs2⟩ := prop4_1_case8 (Nat.lt_succ_self 2) zero_lt_one 1 0
    ha hb (Or.inl (witness_C_all_ne_zero 0))
  exact ⟨ha, hb, hH, hnz, hrad, hs1, hs2⟩

/-- Joint non-vacuity witness for case (9): `(d, B, m, n) = (3, 1, 0, -2)`. -/
theorem prop4_1_witness_case9 :
    let C : Fin 4 → ℂ := ![1, 1, 1, 1]
    angExpAMinus 3 0 (-2) ≤ -(3 : ℝ) / 2 ∧ angExpBMinus 3 0 (-2) ≤ -(3 : ℝ) / 2 ∧
    IsLZHarmonicAnsatz 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 (-2) C ∧
    (∀ x, harmonicSpinorAnsatz (Nat.lt_succ_self 2) zero_lt_one 0 (-2) C x ≠ 0) ∧
    SingRadial 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 (-2) C ∧
    SingX12Odd 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 (-2) C ∧
    SingX30Even 3 1 (Nat.lt_succ_self 2) zero_lt_one 0 (-2) C := by
  have ha : angExpAMinus 3 0 (-2) ≤ -(3 : ℝ) / 2 := by simp [angExpAMinus_def]; norm_num
  have hb : angExpBMinus 3 0 (-2) ≤ -(3 : ℝ) / 2 := by simp [angExpBMinus_def]; norm_num
  obtain ⟨hH, hnz, hrad⟩ := witness31_base 0 (-2)
  obtain ⟨hs1, hs2⟩ := prop4_1_case9 (Nat.lt_succ_self 2) zero_lt_one 0 (-2) ha hb
    (Or.inl (witness_C_all_ne_zero 0)) (Or.inl (witness_C_all_ne_zero 1))
  exact ⟨ha, hb, hH, hnz, hrad, hs1, hs2⟩

end
end Papers.arxiv_2305_18344
