module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.Algorithm
public import Papers.arxiv_2303_17494.HydrodynamicGreen

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quench Protocols, Potentials, and Convergence Scaling (§6.2–§6.4)

Formalizes the mathematical protocol specifications, initial wavelet states, potentials, and
hydrodynamic convergence scalings of §6.2–§6.4 (`Eqs. 1193–1284`) of Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v1`, under standard Lean axioms
(empirical numerical figures `Figs. 3–7` are not formalized):

1. Harmonic trap (`Eq. 1193`), Bragg pulse (`Eq. 1197`), centered box midpoints `boxMidpoint`
   (`L1206`), adiabatic preparation potential `adiabaticWellPotential` (`Eq. 1204`), staggered
   instantaneous Bragg phases (`L1208`) on `truncStepMatrix`, and calibrated quartic comparison
   (`L1210`).
2. Initial wavelet-mode occupations `newtonCradleInitModes` (`n/4` central boxes, `N = 64` at
   `n = 256`) and `doubleWellInitModes` (`m` modes in leftmost and rightmost `n/4` boxes,
   `N = n * m / 2`, `N = 128` at `n = 256, m = 1`).
3. Newton cradle hydrodynamic rescaling (`Eqs. 1256–1260`), failure of fixed-`L` `1/n` scaling,
   short-time high-density `IsSmoothHydrodynamicLimit` witnesses, and double-well to single-well
   quench potentials (`Eqs. 1280, 1284`).

## Source correspondence (`main.tex`, `arXiv:2303.17494v1`)
* `\label{harmonic}` (`Eq. 1193`), `\label{bragg}` (`Eq. 1197`): `harmonicPotential`,
  `braggPulsePotential`.
* `\label{braggsection}` (`Eq. 1204`, `L1202–L1210`): `boxMidpoint`, `newtonCradleInitModes`,
  `adiabaticWellPotential`, `boxStaggeredBraggPotential`, `boxStaggeredBraggPhase`,
  `truncStepMatrix_staggeredBragg_phase`, `quarticCalibrated`.
* `\label{hydrodconvsec}` (`Eqs. 1256–1260`, `L1262`): `newtonCradlePulseTime`,
  `newtonCradleRescaledTime`, `newtonCradleOmegaSq`, `newtonCradle_n256_recovery`,
  `not_isHydrodynamicLimit_fixedL_linearInv`,
  `exists_newtonCradle_shortTime_smoothHydrodynamicLimit`,
  `exists_fixedL_shortTime_smoothHydrodynamicLimit`.
* `\label{sec:conv}` (`Eqs. 1280, 1284`, `L1278–L1286`): `doubleWellInitModes`,
  `doubleWellPotential`, `singleWellPotential`, `doubleWellPotential_eq_min_iff`.

## Formalization Notes
* `Eq. 1204`: `x^{2t/t₀}` requires interpretation as `(x^2)^{t/t₀} = |x|^{2t/t₀}` for `x < 0`.
* `Eqs. 1256–1262`: linear `τ_n = c / n` at fixed `L` violates `(i) τ κ^2 → 0`; quadratic/cubic
  scaling (`L_m = (m+1)^2, n_m = (m+1)^3` or fixed-`L` `τ_n = 1/n^3`) satisfies
  `IsSmoothHydrodynamicLimit`.
-/

public section

noncomputable section

open Complex Filter
open scoped Real

namespace Papers.arxiv_2303_17494

/-! ### 1. Potentials and Box Midpoints (§6.2, Eqs. 1193–1210) -/

/-- Harmonic trap potential `V(x) = ω^2 x^2` (`Eq. 1193`). -/
def harmonicPotential (ω x : ℝ) : ℝ := ω ^ 2 * x ^ 2

theorem harmonicPotential_def (ω x : ℝ) : harmonicPotential ω x = ω ^ 2 * x ^ 2 := by rfl

@[simp, grind =] theorem harmonicPotential_apply (ω x : ℝ) :
    harmonicPotential ω x = ω ^ 2 * x ^ 2 := by rfl

/-- Bragg pulse potential `V_pulse(x) = A cos(q x)` (`Eq. 1197`). -/
def braggPulsePotential (A q x : ℝ) : ℝ := A * Real.cos (q * x)

theorem braggPulsePotential_def (A q x : ℝ) :
    braggPulsePotential A q x = A * Real.cos (q * x) := by rfl

@[simp, grind =] theorem braggPulsePotential_apply (A q x : ℝ) :
    braggPulsePotential A q x = A * Real.cos (q * x) := by rfl

/-- Centered box midpoint `((b.val + 1) - 1/2) / n - 1/2` (`L1206`). -/
def boxMidpoint (n : ℕ) (b : Fin n) : ℝ := (((b.val + 1 : ℕ) : ℝ) - 1 / 2) / (n : ℝ) - 1 / 2

theorem boxMidpoint_def (n : ℕ) (b : Fin n) :
    boxMidpoint n b = (((b.val + 1 : ℕ) : ℝ) - 1 / 2) / (n : ℝ) - 1 / 2 := by rfl

@[simp, grind =] theorem boxMidpoint_apply (n : ℕ) (b : Fin n) :
    boxMidpoint n b = (((b.val + 1 : ℕ) : ℝ) - 1 / 2) / (n : ℝ) - 1 / 2 := by rfl

theorem boxMidpoint_mem_Ioo {n : ℕ} (b : Fin n) :
    boxMidpoint n b ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr b.pos
  have hb : (b.val + 1 : ℝ) ≤ n := by exact_mod_cast b.isLt
  rw [Set.mem_Ioo, boxMidpoint_apply, sub_lt_iff_lt_add, lt_sub_iff_add_lt,
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, lt_div_iff₀ hn, div_lt_iff₀ hn]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem boxMidpoint_rev {n : ℕ} (b : Fin n) : boxMidpoint n (Fin.rev b) = -boxMidpoint n b := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  rw [boxMidpoint_apply, boxMidpoint_apply, show (Fin.rev b).val + 1 = n - b.val by simp; omega,
    Nat.cast_sub b.isLt.le]; push_cast; field_simp [hn]; ring

theorem abs_boxMidpoint_lt_one_div_eight {n : ℕ} (hn : 8 ∣ n) {b : Fin n}
    (hb1 : 3 * (n / 8) ≤ b.val) (hb2 : b.val < 5 * (n / 8)) : |boxMidpoint n b| < 1 / 8 := by
  rcases hn with ⟨k, rfl⟩; have h8k : (0 : ℝ) < ((8 * k : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  have h1 : 3 * (k : ℝ) ≤ b.val := by exact_mod_cast (by omega : 3 * k ≤ b.val)
  have h2 : (b.val : ℝ) + 1 ≤ 5 * k := by exact_mod_cast (by omega : b.val + 1 ≤ 5 * k)
  rw [boxMidpoint_apply, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ h8k,
    div_lt_iff₀ h8k]; push_cast; exact ⟨by linarith, by linarith⟩

theorem one_div_eight_lt_abs_boxMidpoint {n : ℕ} (hn : 8 ∣ n) {b : Fin n}
    (hb : b.val < 3 * (n / 8) ∨ 5 * (n / 8) ≤ b.val) : 1 / 8 < |boxMidpoint n b| := by
  rcases hn with ⟨k, rfl⟩; have h8k : (0 : ℝ) < ((8 * k : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  rw [show 8 * k / 8 = k by omega] at hb; rw [boxMidpoint_apply, lt_abs]
  rcases hb with hb | hb
  · right; have : (b.val : ℝ) + 1 ≤ 3 * k := by exact_mod_cast hb
    rw [lt_neg, sub_lt_iff_lt_add, div_lt_iff₀ h8k]; push_cast; linarith
  · left; have : 5 * (k : ℝ) ≤ b.val := by exact_mod_cast hb
    rw [lt_sub_iff_add_lt, lt_div_iff₀ h8k]; push_cast; linarith

/-- Initial zero-momentum wavelet modes in the central `n / 4` boxes (`3n/8 ≤ b.val < 5n/8`) for
the quantum Newton cradle setup (`L1202`, `L1262`). -/
def newtonCradleInitModes (n : ℕ) : Finset (WaveletMode n) :=
  ((Finset.univ : Finset (Fin n)).filter
    fun b ↦ 3 * (n / 8) ≤ b.val ∧ b.val < 5 * (n / 8)).map
      ⟨fun b ↦ ⟨b, 0⟩, fun _ _ h ↦ by cases h; rfl⟩

theorem newtonCradleInitModes_def (n : ℕ) : newtonCradleInitModes n =
    ((Finset.univ : Finset (Fin n)).filter
      fun b ↦ 3 * (n / 8) ≤ b.val ∧ b.val < 5 * (n / 8)).map
        ⟨fun b ↦ ⟨b, 0⟩, fun _ _ h ↦ by cases h; rfl⟩ := by rfl

@[simp, grind =] theorem mem_newtonCradleInitModes_iff {n : ℕ} {u : WaveletMode n} :
    u ∈ newtonCradleInitModes n ↔
      u.freq = 0 ∧ 3 * (n / 8) ≤ u.box.val ∧ u.box.val < 5 * (n / 8) := by
  rw [newtonCradleInitModes, Finset.mem_map]
  refine ⟨fun ⟨b, hb, hbu⟩ ↦ ?_, fun ⟨hf, h1, h2⟩ ↦
    ⟨u.box, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by cases u; cases hf; rfl⟩⟩
  have hb' := (Finset.mem_filter.mp hb).2; cases hbu; exact ⟨rfl, hb'⟩

theorem mem_newtonCradleInitModes_iff_boxMidpoint_lt {n : ℕ} (hn : 8 ∣ n)
    {u : WaveletMode n} (hu : u.freq = 0) :
    u ∈ newtonCradleInitModes n ↔ |boxMidpoint n u.box| < 1 / 8 := by
  rw [mem_newtonCradleInitModes_iff]; refine ⟨fun ⟨_, h1, h2⟩ ↦
    abs_boxMidpoint_lt_one_div_eight hn h1 h2, fun hlt ↦ ⟨hu, ?_, ?_⟩⟩
  · by_contra hlt3
    exact absurd (one_div_eight_lt_abs_boxMidpoint hn (.inl (by omega))) (not_lt_of_gt hlt)
  · by_contra hge5
    exact absurd (one_div_eight_lt_abs_boxMidpoint hn (.inr (by omega))) (not_lt_of_gt hlt)

theorem card_newtonCradleInitModes {n : ℕ} (hn : 8 ∣ n) :
    (newtonCradleInitModes n).card = n / 4 := by
  rcases hn with ⟨k, rfl⟩
  rw [newtonCradleInitModes, Finset.card_map, show 8 * k / 8 = k by omega,
    show 8 * k / 4 = 2 * k by omega]
  refine (Finset.card_bij (fun b _ ↦ b.val)
    (fun b hb ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hb).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun i hi ↦ ⟨⟨i, by have := Finset.mem_Ico.mp hi; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩, rfl⟩).trans ?_
  rw [Nat.card_Ico]; omega

theorem card_newtonCradleInitModes_256 : (newtonCradleInitModes 256).card = 64 := by
  simpa using card_newtonCradleInitModes (by norm_num : 8 ∣ 256)

/-- Adiabatic state-preparation potential `V_t(x) = ω^2 (x^2)^{t/t₀} |8x|^{10(t₀ - t)}`
(`Eq. 1204`, interpreting `x^{2t/t₀}` as `|x|^{2t/t₀} = (x^2)^{t/t₀}` on `[-1/2, 1/2]`). -/
def adiabaticWellPotential (ω t₀ t x : ℝ) : ℝ :=
  ω ^ 2 * (x ^ 2) ^ (t / t₀) * |8 * x| ^ (10 * (t₀ - t))

theorem adiabaticWellPotential_def (ω t₀ t x : ℝ) : adiabaticWellPotential ω t₀ t x =
    ω ^ 2 * (x ^ 2) ^ (t / t₀) * |8 * x| ^ (10 * (t₀ - t)) := by rfl

@[simp, grind =] theorem adiabaticWellPotential_apply (ω t₀ t x : ℝ) :
    adiabaticWellPotential ω t₀ t x =
      ω ^ 2 * (x ^ 2) ^ (t / t₀) * |8 * x| ^ (10 * (t₀ - t)) := by rfl

theorem adiabaticWellPotential_at_t₀ (ω : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (x : ℝ) :
    adiabaticWellPotential ω t₀ t₀ x = harmonicPotential ω x := by simp [div_self ht₀]

theorem adiabaticWellPotential_at_zero (ω t₀ x : ℝ) :
    adiabaticWellPotential ω t₀ 0 x = ω ^ 2 * |8 * x| ^ (10 * t₀) := by simp

theorem adiabaticWellPotential_eq_of_nonneg (ω t₀ t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    adiabaticWellPotential ω t₀ t x = ω ^ 2 * x ^ (2 * t / t₀) * (8 * x) ^ (10 * (t₀ - t)) := by
  rw [adiabaticWellPotential_apply, abs_of_nonneg (by positivity),
    ← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * (t / t₀) = 2 * t / t₀ by push_cast; ring]

theorem tendsto_adiabaticWellPotential_zero_inside (ω : ℝ) {x : ℝ} (hx : |x| < 1 / 8) :
    Filter.Tendsto (fun t₀ ↦ adiabaticWellPotential ω t₀ 0 x) Filter.atTop (nhds 0) := by
  simp_rw [adiabaticWellPotential_at_zero]; by_cases hx0 : x = 0
  · subst hx0; exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t₀ ht₀ ↦ by
      simp [Real.zero_rpow (by linarith : 10 * t₀ ≠ 0)])
  · have h8 : |8 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    simpa only [Function.comp_def, id_eq, mul_zero] using ((tendsto_rpow_atTop_of_base_lt_one
      |8 * x| (by linarith [abs_nonneg (8 * x)]) h8).comp
      (tendsto_id.const_mul_atTop (by norm_num))).const_mul (ω ^ 2)

theorem tendsto_adiabaticWellPotential_zero_outside {ω : ℝ} (hω : ω ≠ 0) {x : ℝ}
    (hx : 1 / 8 < |x|) :
    Filter.Tendsto (fun t₀ ↦ adiabaticWellPotential ω t₀ 0 x) Filter.atTop Filter.atTop := by
  simp_rw [adiabaticWellPotential_at_zero]
  have h1 : 1 < |8 * x| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  exact ((tendsto_rpow_atTop_of_base_gt_one |8 * x| h1).comp
    (tendsto_id.const_mul_atTop (by norm_num))).const_mul_atTop (sq_pos_of_ne_zero hω)

/-- Piecewise-constant staggered Bragg potential (`+A` on even 1-based boxes, `-A` on odd). -/
def boxStaggeredBraggPotential (A : ℝ) {n : ℕ} (b : Fin n) : ℝ :=
  if Even (b.val + 1) then A else -A

theorem boxStaggeredBraggPotential_def (A : ℝ) {n : ℕ} (b : Fin n) :
    boxStaggeredBraggPotential A b = if Even (b.val + 1) then A else -A := by rfl

@[simp, grind =] theorem boxStaggeredBraggPotential_apply (A : ℝ) {n : ℕ} (b : Fin n) :
    boxStaggeredBraggPotential A b = if Even (b.val + 1) then A else -A := by rfl

/-- Instantaneous staggered Bragg phase `-Δt V_pulse = ∓π/2` (`A Δt = π/2`, `L1208`). -/
def boxStaggeredBraggPhase {n : ℕ} (b : Fin n) : ℝ :=
  if Even (b.val + 1) then -(Real.pi / 2) else Real.pi / 2

theorem boxStaggeredBraggPhase_def {n : ℕ} (b : Fin n) :
    boxStaggeredBraggPhase b = if Even (b.val + 1) then -(Real.pi / 2) else Real.pi / 2 := by rfl

@[simp, grind =] theorem boxStaggeredBraggPhase_apply {n : ℕ} (b : Fin n) :
    boxStaggeredBraggPhase b = if Even (b.val + 1) then -(Real.pi / 2) else Real.pi / 2 := by rfl

theorem neg_mul_boxStaggeredBraggPotential_eq_phase {A : ℝ} (hA : A ≠ 0) {n : ℕ} (b : Fin n) :
    -(Real.pi / (2 * A)) * boxStaggeredBraggPotential A b = boxStaggeredBraggPhase b := by
  simp only [boxStaggeredBraggPotential_apply, boxStaggeredBraggPhase_apply]
  split_ifs <;> field_simp [hA]

theorem boxStaggeredBraggPotential_succ (A : ℝ) {n : ℕ} {b : Fin n} (hb : b.val + 1 < n) :
    boxStaggeredBraggPotential A ⟨b.val + 1, hb⟩ = -boxStaggeredBraggPotential A b := by
  simp only [boxStaggeredBraggPotential_apply, Nat.even_add_one]; split_ifs <;> ring

theorem boxStaggeredBraggPhase_succ {n : ℕ} {b : Fin n} (hb : b.val + 1 < n) :
    boxStaggeredBraggPhase ⟨b.val + 1, hb⟩ = -boxStaggeredBraggPhase b := by
  simp only [boxStaggeredBraggPhase_apply, Nat.even_add_one]; split_ifs <;> ring

theorem truncStepMatrix_staggeredBragg_phase (L : ℝ) {A : ℝ} (hA : A ≠ 0) {nHalf pHalf : ℕ}
    (Q : TruncOverlapMat nHalf pHalf) (u w : TruncWaveletIdx (2 * nHalf) pHalf) :
    truncStepMatrix L (Real.pi / (2 * A)) (boxStaggeredBraggPotential A) Q u w =
      ∑ m : TruncRingIdx nHalf pHalf, star (Q m u) * Q m w *
        Complex.exp (-Complex.I * ((Real.pi / (2 * A) : ℝ) : ℂ) * (ringMomentum L m.1 : ℂ) ^ 2) *
        Complex.exp (Complex.I * (boxStaggeredBraggPhase w.1.box : ℂ)) := by
  rw [truncStepMatrix_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 2
  rw [show -Complex.I * ((Real.pi / (2 * A) : ℝ) : ℂ) * (boxStaggeredBraggPotential A w.1.box : ℂ) =
      Complex.I * ((-(Real.pi / (2 * A)) * boxStaggeredBraggPotential A w.1.box : ℝ) : ℂ) by
    push_cast; ring, neg_mul_boxStaggeredBraggPotential_eq_phase hA w.1.box]

/-- Calibrated quartic comparison potential `36 ω^2 x^4` (`L1210`). -/
def quarticCalibrated (ω x : ℝ) : ℝ := 36 * ω ^ 2 * x ^ 4

theorem quarticCalibrated_def (ω x : ℝ) : quarticCalibrated ω x = 36 * ω ^ 2 * x ^ 4 := by rfl

@[simp, grind =] theorem quarticCalibrated_apply (ω x : ℝ) :
    quarticCalibrated ω x = 36 * ω ^ 2 * x ^ 4 := by rfl

theorem quarticCalibrated_cal (ω : ℝ) :
    quarticCalibrated ω (1 / 6) = harmonicPotential ω (1 / 6) := by simp; ring

theorem quarticCalibrated_le_harmonicPotential (ω : ℝ) {x : ℝ} (hx : |x| ≤ 1 / 6) :
    quarticCalibrated ω x ≤ harmonicPotential ω x := by
  rw [quarticCalibrated_apply, harmonicPotential_apply]
  nlinarith [sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2, show 0 ≤ ω ^ 2 * x ^ 2 by positivity]

theorem harmonicPotential_le_quarticCalibrated (ω : ℝ) {x : ℝ} (hx : 1 / 6 ≤ |x|) :
    harmonicPotential ω x ≤ quarticCalibrated ω x := by
  rw [quarticCalibrated_apply, harmonicPotential_apply]
  nlinarith [sq_abs x ▸ pow_le_pow_left₀ (by norm_num) hx 2, show 0 ≤ ω ^ 2 * x ^ 2 by positivity]

/-! ### 2. Convergence Towards Hydrodynamics (§6.3, Eqs. 1256–1262) -/

/-- Rescaled Newton cradle Bragg pulse time `τ₀ = 512 / n` (`Eq. 1258`). -/
def newtonCradlePulseTime (n : ℕ) : ℝ := 512 / (n : ℝ)

theorem newtonCradlePulseTime_def (n : ℕ) : newtonCradlePulseTime n = 512 / (n : ℝ) := by rfl

@[simp, grind =] theorem newtonCradlePulseTime_apply (n : ℕ) :
    newtonCradlePulseTime n = 512 / (n : ℝ) := by rfl

/-- Rescaled Newton cradle time `τ = 256 t / n - 512 / n` (`Eq. 1256`). -/
def newtonCradleRescaledTime (n : ℕ) (t : ℝ) : ℝ :=
  256 * t / (n : ℝ) - newtonCradlePulseTime n

theorem newtonCradleRescaledTime_def (n : ℕ) (t : ℝ) :
    newtonCradleRescaledTime n t = 256 * t / (n : ℝ) - newtonCradlePulseTime n := by rfl

@[simp, grind =] theorem newtonCradleRescaledTime_apply (n : ℕ) (t : ℝ) :
    newtonCradleRescaledTime n t = 256 * t / (n : ℝ) - newtonCradlePulseTime n := by rfl

/-- Rescaled harmonic frequency squared `ω^2 = (125 / 512) n^2` (`Eq. 1260`). -/
def newtonCradleOmegaSq (n : ℕ) : ℝ := (125 / 512) * (n : ℝ) ^ 2

theorem newtonCradleOmegaSq_def (n : ℕ) :
    newtonCradleOmegaSq n = (125 / 512) * (n : ℝ) ^ 2 := by rfl

@[simp, grind =] theorem newtonCradleOmegaSq_apply (n : ℕ) :
    newtonCradleOmegaSq n = (125 / 512) * (n : ℝ) ^ 2 := by rfl

theorem newtonCradle_n256_recovery (t : ℝ) :
    newtonCradlePulseTime 256 = 2 ∧ newtonCradleRescaledTime 256 t = t - 2 ∧
      newtonCradleOmegaSq 256 = 16000 := by simp; norm_num

/-- Fixed-`L` scaling with `τ_n = c / n` violates condition `(i) τ κ^2 → 0`. -/
theorem not_isHydrodynamicLimit_fixedL_linearInv {L₀ c : ℝ} (hL : 0 < L₀) (hc : 0 < c) :
    ¬ IsHydrodynamicLimit Filter.atTop (fun n : ℕ ↦ c / (n : ℝ))
      (fun n : ℕ ↦ boxSpacing L₀ n) (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isHydrodynamicLimit_iff]; rintro ⟨h1, _⟩
  exact not_tendsto_atTop_of_tendsto_nhds h1 <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < c / L₀ ^ 2)).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ by
        dsimp only; rw [boxSpacing_apply]; field_simp [Nat.cast_ne_zero.mpr hn.ne', hL.ne'])

/-- Short-time, high-density Newton-cradle scaling (`τ_m = 512 / n_m`, `Λ_m = n_m`,
`L_m = (m+1)^2`, `n_m = (m+1)^3`) satisfies `IsSmoothHydrodynamicLimit` (`L1262`). -/
theorem exists_newtonCradle_shortTime_smoothHydrodynamicLimit :
    ∃ (L : ℕ → ℝ) (n : ℕ → ℕ) (τ Λ : ℕ → ℝ),
      (∀ m, 0 < L m ∧ 0 < n m ∧ τ m = newtonCradlePulseTime (n m) ∧ Λ m = (n m : ℝ) ∧
        boxSpacing (L m) (n m) ≤ Λ m) ∧
      Filter.Tendsto τ Filter.atTop (nhds 0) ∧
      Filter.Tendsto Λ Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ boxSpacing (L m) (n m)) Filter.atTop Filter.atTop ∧
      IsSmoothHydrodynamicLimit Filter.atTop τ (fun m ↦ boxSpacing (L m) (n m)) Λ := by
  let L : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ 2; let n : ℕ → ℕ := fun m ↦ (m + 1) ^ 3
  let τ : ℕ → ℝ := fun m ↦ newtonCradlePulseTime (n m); let Λ : ℕ → ℝ := fun m ↦ (n m : ℝ)
  have hp1 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hp3 : Filter.Tendsto Λ Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hp1).congr fun _ ↦ by push_cast [Λ, n]; rfl
  have hκ : ∀ m, boxSpacing (L m) (n m) = (m : ℝ) + 1 := fun m ↦ by
    dsimp [L, n]; rw [boxSpacing_apply]; push_cast; field_simp
  refine ⟨L, n, τ, Λ, fun m ↦ ⟨by dsimp [L]; positivity, by dsimp [n]; positivity, rfl, rfl,
    by rw [hκ m]; push_cast [Λ, n]
       exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)⟩,
    by simpa only [mul_zero] using ((tendsto_inv_atTop_zero.comp hp3).const_mul 512).congr fun _ ↦
      by dsimp [τ, Λ, Function.comp_def]; rw [newtonCradlePulseTime_apply]; ring,
    hp3, hp1.congr fun m ↦ (hκ m).symm, ?_⟩
  have h1 : Tendsto (fun m ↦ τ m * boxSpacing (L m) (n m) ^ 2) atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_inv_atTop_zero.comp hp1).const_mul 512).congr fun m ↦ by
      rw [hκ m]; simp [τ, n]; field_simp
  have h2 : Tendsto (fun m ↦ τ m * Λ m ^ 2) atTop atTop :=
    (hp3.const_mul_atTop (by norm_num : (0 : ℝ) < 512)).congr fun m ↦ by
      simp [τ, Λ, n]; field_simp
  have h3 : Tendsto (fun m ↦ τ m * boxSpacing (L m) (n m) * Λ m) atTop atTop :=
    (hp1.const_mul_atTop (by norm_num : (0 : ℝ) < 512)).congr fun m ↦ by
      rw [hκ m]; simp [τ, Λ, n]; field_simp
  rw [isSmoothHydrodynamicLimit_iff, isHydrodynamicLimit_iff]; exact ⟨⟨h1, h2⟩, h3⟩

/-- Fixed-`L` cubic short-time scaling (`n_m = m+1`, `τ_m = 1/n_m^3`, `Λ_m = n_m^3`) satisfies
`IsSmoothHydrodynamicLimit` for any fixed `L₀ > 0`. -/
theorem exists_fixedL_shortTime_smoothHydrodynamicLimit {L₀ : ℝ} (hL : 0 < L₀) :
    ∃ (n : ℕ → ℕ) (τ Λ : ℕ → ℝ),
      (∀ m, 0 < n m ∧ τ m * Λ m = 1) ∧
      Filter.Tendsto τ Filter.atTop (nhds 0) ∧
      Filter.Tendsto Λ Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ boxSpacing L₀ (n m)) Filter.atTop Filter.atTop ∧
      IsSmoothHydrodynamicLimit Filter.atTop τ (fun m ↦ boxSpacing L₀ (n m)) Λ := by
  let n : ℕ → ℕ := fun m ↦ m + 1
  let τ : ℕ → ℝ := fun m ↦ (((m : ℝ) + 1) ^ 3)⁻¹; let Λ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ 3
  have hp1 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hp3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hp1
  refine ⟨n, τ, Λ, fun m ↦ ⟨Nat.succ_pos m, inv_mul_cancel₀ (by positivity)⟩,
    tendsto_inv_atTop_zero.comp hp3, hp3, (hp1.atTop_div_const hL).congr fun _ ↦ by
      dsimp [n]; rw [boxSpacing_apply]; push_cast; rfl, ?_⟩
  rw [isSmoothHydrodynamicLimit_iff, isHydrodynamicLimit_iff]
  exact ⟨⟨by simpa only [mul_zero] using ((tendsto_inv_atTop_zero.comp hp1).const_mul
    (1 / L₀ ^ 2)).congr fun m ↦ by simp [τ, n]; field_simp,
    hp3.congr fun m ↦ by dsimp [τ, Λ]; field_simp⟩,
    (hp1.atTop_div_const hL).congr fun m ↦ by simp [τ, Λ, n]; field_simp⟩

/-! ### 3. Double-Well to Single-Well Quench (§6.4, Eqs. 1280 & 1284) -/

/-- Initial wavelet modes for the double-well quench (`L1278`): occupying the frequency set
`freqs` (`|freqs| = m`) in each of the leftmost `n / 4` and rightmost `n / 4` boxes. -/
def doubleWellInitModes (n : ℕ) (freqs : Finset ℤ) : Finset (WaveletMode n) :=
  (((Finset.univ : Finset (Fin n)).filter
    fun b ↦ b.val < n / 4 ∨ 3 * (n / 4) ≤ b.val) ×ˢ freqs).map
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩

theorem doubleWellInitModes_def (n : ℕ) (freqs : Finset ℤ) : doubleWellInitModes n freqs =
    (((Finset.univ : Finset (Fin n)).filter
      fun b ↦ b.val < n / 4 ∨ 3 * (n / 4) ≤ b.val) ×ˢ freqs).map
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩ := by rfl

@[simp, grind =] theorem mem_doubleWellInitModes_iff {n : ℕ} {freqs : Finset ℤ}
    {u : WaveletMode n} :
    u ∈ doubleWellInitModes n freqs ↔
      (u.box.val < n / 4 ∨ 3 * (n / 4) ≤ u.box.val) ∧ u.freq ∈ freqs := by
  rw [doubleWellInitModes, Finset.mem_map]
  refine ⟨fun ⟨p, hp, hpu⟩ ↦ ?_, fun ⟨hb, hq⟩ ↦ ⟨(u.box, u.freq),
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hq⟩,
    by cases u; rfl⟩⟩
  have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have h2 := (Finset.mem_product.mp hp).2; cases hpu; exact ⟨h1, h2⟩

theorem card_doubleWellInitModes {n : ℕ} (hn : 4 ∣ n) (freqs : Finset ℤ) :
    (doubleWellInitModes n freqs).card = n * freqs.card / 2 := by
  rcases hn with ⟨k, rfl⟩
  rw [doubleWellInitModes, Finset.card_map, Finset.card_product, show 4 * k / 4 = k by omega]
  have hcard : ((Finset.univ : Finset (Fin (4 * k))).filter
      (fun b ↦ b.val < k ∨ 3 * k ≤ b.val)).card = 2 * k := by
    refine (Finset.card_bij (t := Finset.range k ∪ Finset.Ico (3 * k) (4 * k))
      (fun b _ ↦ b.val)
      (fun b hb ↦ by
        rcases (Finset.mem_filter.mp hb).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h, b.isLt⟩))
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun i hi ↦ ?_).trans ?_
    · rcases Finset.mem_union.mp hi with h | h
      · have hlt := Finset.mem_range.mp h
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl hlt⟩, rfl⟩
      · have hco := Finset.mem_Ico.mp h
        exact ⟨⟨i, hco.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr hco.1⟩, rfl⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have := Finset.mem_range.mp h1; have := Finset.mem_Ico.mp h2; omega),
        Finset.card_range, Nat.card_Ico]
      omega
  rw [hcard, show 4 * k * freqs.card = 2 * (2 * k * freqs.card) by ring,
    Nat.mul_div_right _ two_pos]

theorem card_doubleWellInitModes_256 : (doubleWellInitModes 256 {0}).card = 128 := by
  simpa using card_doubleWellInitModes (by norm_num : 4 ∣ 256) {0}

/-- Double-well quench potential `V^(1)(x) = 4 ω^2 (-x^2 + 4 x^4)` (`Eq. 1280`). -/
def doubleWellPotential (ω x : ℝ) : ℝ := 4 * ω ^ 2 * (-x ^ 2 + 4 * x ^ 4)

theorem doubleWellPotential_def (ω x : ℝ) :
    doubleWellPotential ω x = 4 * ω ^ 2 * (-x ^ 2 + 4 * x ^ 4) := by rfl

@[simp, grind =] theorem doubleWellPotential_apply (ω x : ℝ) :
    doubleWellPotential ω x = 4 * ω ^ 2 * (-x ^ 2 + 4 * x ^ 4) := by rfl

/-- Single-well post-quench potential `V^(2)(x) = ω^2 x^2` (`Eq. 1284`). -/
def singleWellPotential (ω x : ℝ) : ℝ := ω ^ 2 * x ^ 2

theorem singleWellPotential_def (ω x : ℝ) : singleWellPotential ω x = ω ^ 2 * x ^ 2 := by rfl

@[simp, grind =] theorem singleWellPotential_apply (ω x : ℝ) :
    singleWellPotential ω x = ω ^ 2 * x ^ 2 := by rfl

theorem doubleWellPotential_neg (ω x : ℝ) :
    doubleWellPotential ω (-x) = doubleWellPotential ω x := by
  simp only [doubleWellPotential_apply]; ring

theorem doubleWellPotential_ge (ω x : ℝ) : -(ω ^ 2 / 4) ≤ doubleWellPotential ω x := by
  rw [doubleWellPotential_apply]; nlinarith [sq_nonneg (2 * ω * (2 * x ^ 2 - 1 / 4))]

theorem doubleWellPotential_eq_min_iff {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    doubleWellPotential ω x = -(ω ^ 2 / 4) ↔
      x = 1 / (2 * Real.sqrt 2) ∨ x = -(1 / (2 * Real.sqrt 2)) := by
  rw [doubleWellPotential_apply, show 4 * ω ^ 2 * (-x ^ 2 + 4 * x ^ 4) =
    4 * ω ^ 2 * (2 * x ^ 2 - 1 / 4) ^ 2 - ω ^ 2 / 4 by ring]
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨fun heq ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by
    have h0 : 2 * x ^ 2 - 1 / 4 = 0 := sq_eq_zero_iff.mp
      (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hω))
        (by linarith))
    rw [div_pow, one_pow, hsq2]; linarith), fun h ↦ by
    rcases h with rfl | rfl <;> [rw [div_pow, one_pow, hsq2]; rw [neg_sq, div_pow, one_pow, hsq2]]
      <;> norm_num⟩

theorem singleWellPotential_eq_harmonicPotential (ω x : ℝ) :
    singleWellPotential ω x = harmonicPotential ω x := by rfl

end Papers.arxiv_2303_17494

end
