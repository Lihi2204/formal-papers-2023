module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang, Ru
   Huang, "Falcon: Accelerating Homomorphically Encrypted Convolutions for Efficient Private
   Mobile Network Inference", arXiv:2308.13189, https://arxiv.org/abs/2308.13189. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2308_13189.Defs
public import Papers.arxiv_2308_13189.Packing
public import Papers.arxiv_2308_13189.Superstring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Falcon: Complexity Analysis, Communication-Aware Operator Tiling, and Non-Vacuity Witnesses

Formalization of Sections 3.1-3.2 (`main.tex:495-623`), Section 4.2 complexity analysis
(`main.tex:867-885`), and Section 4.3 communication-aware operator tiling (`main.tex:886-934`) of
Tianshi Xu, Meng Li, Runsheng Wang, and Ru Huang, *"Falcon: Accelerating Homomorphically
Encrypted Convolutions for Efficient Private Mobile Network Inference"* (`arXiv:2308.13189`),
together with non-degenerate intended-domain joint witnesses.

## Main definitions

* `Papers.arxiv_2308_13189.ironInputComm`, `Papers.arxiv_2308_13189.ironOutputComm`,
  `Papers.arxiv_2308_13189.cheetahInputPolys`, `Papers.arxiv_2308_13189.cheetahInputComm`,
  `Papers.arxiv_2308_13189.cheetahOutputPolys`, `Papers.arxiv_2308_13189.cheetahOutputComm`,
  `Papers.arxiv_2308_13189.cheetahZeroFraction`: Section 3.1-3.2 baseline cost models.
* `Papers.arxiv_2308_13189.cheetahUtil`, `Papers.arxiv_2308_13189.falconUtil`: Section 4.2
  weight-polynomial channel utilization rates.
* `Papers.arxiv_2308_13189.tilingComm`, `Papers.arxiv_2308_13189.tilingCommRelaxed`,
  `Papers.arxiv_2308_13189.tilingObjective`, `Papers.arxiv_2308_13189.TilingFeasible`,
  `Papers.arxiv_2308_13189.tilingFeasibleFinset`, `Papers.arxiv_2308_13189.solveTiling`:
  Section 4.3 operator-tiling nonlinear integer program and computable exact solver.

## Main results

* `Papers.arxiv_2308_13189.cheetah_le_iron_inputComm`,
  `Papers.arxiv_2308_13189.cheetah_le_iron_outputComm`,
  `Papers.arxiv_2308_13189.cheetah_lt_iron_outputPolys`: Section 3.2 Cheetah vs. Iron analysis
  (plus boundary equality witness `cheetah_eq_iron_at_boundary`).
* `Papers.arxiv_2308_13189.falconUtil_gt_two_div`,
  `Papers.arxiv_2308_13189.falconUtil_gt_cheetahUtil`,
  `Papers.arxiv_2308_13189.falconUtil_div_cheetahUtil_gt`,
  `Papers.arxiv_2308_13189.falconPackedSlots_lt_cheetah_slots`,
  `Papers.arxiv_2308_13189.falcon_output_comm_le_cheetah_literal`,
  `Papers.arxiv_2308_13189.falcon_output_polys_le_cheetah_exact`: Section 4.2 utilization and
  communication bounds (plus formalization-note witnesses `falcon_mult_ratio_note` and
  `falcon_literal_ceil_collapse_note`).
* `Papers.arxiv_2308_13189.tilingCommRelaxed_le_tilingComm`,
  `Papers.arxiv_2308_13189.tilingComm_eq_relaxed_of_dvd`,
  `Papers.arxiv_2308_13189.tilingComm_lt_relaxed_add`,
  `Papers.arxiv_2308_13189.tilingCommRelaxed_le_iff_objective_le`,
  `Papers.arxiv_2308_13189.falconPackedSlots_mul_le_iff_tiling_constraint`,
  `Papers.arxiv_2308_13189.tilingFeasibleFinset_card_le`,
  `Papers.arxiv_2308_13189.solveTiling_optimal`,
  `Papers.arxiv_2308_13189.tiling_strictly_beats_max_Cx`: Section 4.3 tiling theory.
* `Papers.arxiv_2308_13189.falcon_end_to_end_nonvacuity`: unconditional non-degenerate
  intended-domain witness inhabiting all headline theorems simultaneously.
-/

public section

namespace Papers.arxiv_2308_13189

open Cslib

/-! ### 1. Section 3.1-3.2: Iron and Cheetah Communication & Computation Analysis -/

/-- Iron input ciphertext communication `C * N * q` (`main.tex:579-580`). -/
def ironInputComm (C N q : ℝ) : ℝ := C * N * q

/-- Iron output ciphertext communication `C * (N + H' * W') * q` (`main.tex:580-581`). -/
def ironOutputComm (C N H' W' q : ℝ) : ℝ := C * (N + H' * W') * q

/-- Cheetah input ciphertext polynomial count `⌈C * H * W / N⌉` (`main.tex:607`). -/
noncomputable def cheetahInputPolys (C H W N : ℝ) : ℝ := ⌈C * H * W / N⌉₊

/-- Cheetah input ciphertext communication `⌈C * H * W / N⌉ * N * q` (`main.tex:613`). -/
noncomputable def cheetahInputComm (C H W N q : ℝ) : ℝ := cheetahInputPolys C H W N * N * q

/-- Cheetah output ciphertext polynomial count formula from `main.tex:608, 614`:
`C / ⌈N / (C * H * W)⌉`. -/
noncomputable def cheetahOutputPolys (C H W N : ℝ) : ℝ := C / (⌈N / (C * H * W)⌉₊ : ℝ)

/-- Cheetah output ciphertext communication formula from `main.tex:614`:
`((C / ⌈N / (C * H * W)⌉) * N + C * H' * W') * q`. -/
noncomputable def cheetahOutputComm (C H W N H' W' q : ℝ) : ℝ :=
  (cheetahOutputPolys C H W N * N + C * H' * W') * q

/-- Fraction of zero channels in Cheetah's zero-padded depthwise weight polynomials
`(C - 1) / C` (`main.tex:618`). -/
noncomputable def cheetahZeroFraction (C : ℝ) : ℝ := (C - 1) / C

/-- Cheetah's weight-polynomial channel utilization rate `1 / Cx` (`main.tex:870`). -/
noncomputable def cheetahUtil (Cx : ℝ) : ℝ := 1 / Cx

/-- Falcon's theoretical weight-polynomial channel utilization rate
`Cw / (Cx + 1 + (Cw / 2 - 1) * (Cx + 2))` (`main.tex:871-872`). -/
noncomputable def falconUtil (Cx Cw : ℕ) : ℝ :=
  (Cw : ℝ) / (falconPackedSlots Cx Cw : ℝ)

/-- Cheetah uses at most `C` input polynomials whenever `H * W ≤ N` (`main.tex:615-617`). -/
theorem cheetah_le_iron_inputPolys (C : ℕ) {H W N : ℝ}
    (hN : 0 < N) (hHW : H * W ≤ N) :
    cheetahInputPolys (C : ℝ) H W N ≤ (C : ℝ) := by
  simp only [cheetahInputPolys]
  exact_mod_cast Nat.ceil_le.mpr (by
    rw [div_le_iff₀ hN]
    have hmul : (C : ℝ) * (H * W) ≤ (C : ℝ) * N :=
      mul_le_mul_of_nonneg_left hHW (Nat.cast_nonneg C)
    linarith [mul_assoc (C : ℝ) H W])

/-- Cheetah's input ciphertext communication never exceeds Iron's whenever `H * W ≤ N`
(`main.tex:613-617`). -/
theorem cheetah_le_iron_inputComm (C : ℕ) {H W N q : ℝ}
    (hN : 0 < N) (hq : 0 ≤ q) (hHW : H * W ≤ N) :
    cheetahInputComm (C : ℝ) H W N q ≤ ironInputComm (C : ℝ) N q := by
  simp only [cheetahInputComm, ironInputComm]
  have h1 := cheetah_le_iron_inputPolys C hN hHW
  have hNq : 0 ≤ N * q := mul_nonneg (le_of_lt hN) hq
  calc
    cheetahInputPolys (C : ℝ) H W N * N * q
        = cheetahInputPolys (C : ℝ) H W N * (N * q) := by ring
    _ ≤ (C : ℝ) * (N * q) := mul_le_mul_of_nonneg_right h1 hNq
    _ = (C : ℝ) * N * q := by ring

/-- Cheetah's output polynomial count formula `C / ⌈N / (C * H * W)⌉` never exceeds Iron's `C`
(`main.tex:615-617`). -/
theorem cheetah_le_iron_outputPolys {C H W N : ℝ}
    (hC : 0 < C) (hH : 0 < H) (hW : 0 < W) (hN : 0 < N) :
    cheetahOutputPolys C H W N ≤ C := by
  simp only [cheetahOutputPolys]
  have hpos : 0 < N / (C * H * W) := by positivity
  have hceil_pos : (1 : ℕ) ≤ ⌈N / (C * H * W)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.ceil_eq_zero.mp h0
    linarith)
  have hceil_real : (1 : ℝ) ≤ (⌈N / (C * H * W)⌉₊ : ℝ) := by exact_mod_cast hceil_pos
  exact div_le_self (le_of_lt hC) hceil_real

/-- Strict improvement of Cheetah's output polynomial count over Iron's when `C * H * W < N`
(`main.tex:615-617`). -/
theorem cheetah_lt_iron_outputPolys {C H W N : ℝ}
    (hC : 0 < C) (hH : 0 < H) (hW : 0 < W) (hCHW : C * H * W < N) :
    cheetahOutputPolys C H W N < C := by
  simp only [cheetahOutputPolys]
  have hden_pos : 0 < C * H * W := by positivity
  have hgt1 : (1 : ℝ) < N / (C * H * W) := (one_lt_div hden_pos).mpr hCHW
  have hceil_gt : (1 : ℝ) < (⌈N / (C * H * W)⌉₊ : ℝ) := lt_of_lt_of_le hgt1 (Nat.le_ceil _)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Cheetah's output ciphertext communication never exceeds Iron's (`main.tex:614-617`). -/
theorem cheetah_le_iron_outputComm {C H W N H' W' q : ℝ}
    (hC : 0 < C) (hH : 0 < H) (hW : 0 < W) (hN : 0 < N) (hq : 0 ≤ q) :
    cheetahOutputComm C H W N H' W' q ≤ ironOutputComm C N H' W' q := by
  simp only [cheetahOutputComm, ironOutputComm]
  have h1 := cheetah_le_iron_outputPolys hC hH hW hN
  have hinner : cheetahOutputPolys C H W N * N + C * H' * W' ≤ C * (N + H' * W') := by
    have hmul : cheetahOutputPolys C H W N * N ≤ C * N :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hN)
    linarith
  exact mul_le_mul_of_nonneg_right hinner hq

/-- Formalization-note boundary sharpness witness (`main.tex:615-617`): when `H * W = N`, Cheetah's
input and output communication equal Iron's (equality rather than strict inequality). -/
theorem cheetah_eq_iron_at_boundary :
    let C : ℝ := 4
    let H : ℝ := 4
    let W : ℝ := 4
    let N : ℝ := 16
    let H' : ℝ := 2
    let W' : ℝ := 2
    let q : ℝ := 60
    H * W ≤ N ∧
      cheetahInputComm C H W N q = ironInputComm C N q ∧
      cheetahOutputComm C H W N H' W' q = ironOutputComm C N H' W' q := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [cheetahInputComm, cheetahInputPolys, ironInputComm]
    have h1 : (4 : ℝ) * 4 * 4 / 16 = 4 := by norm_num
    rw [h1]
    have h2 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
    rw [h2]
    norm_num
  · simp only [cheetahOutputComm, cheetahOutputPolys, ironOutputComm]
    have h1 : (16 : ℝ) / (4 * 4 * 4) = 1 / 4 := by norm_num
    rw [h1]
    have h2 : ⌈(1 / 4 : ℝ)⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [h2]
    norm_num

/-- In Cheetah's zero-padded depthwise filters, zero channels and active channels partition all
weight slots: `(C - 1) / C + 1 / C = 1` (`main.tex:618, 870`). -/
theorem cheetahZeroFraction_add_util {C : ℝ} (hC : C ≠ 0) :
    cheetahZeroFraction C + cheetahUtil C = 1 := by
  simp only [cheetahZeroFraction, cheetahUtil]
  field_simp
  ring

/-- Out of `C²` channel slots in Cheetah's `C` padded depthwise filters, `C * (C - 1)` are zero
channels, giving exact zero-channel fraction `(C - 1) / C` (`main.tex:618`). -/
theorem cheetah_zero_channels_ratio {C : ℕ} (hC : 1 ≤ C) :
    ((C * (C - 1) : ℕ) : ℝ) / ((C * C : ℕ) : ℝ) = cheetahZeroFraction (C : ℝ) := by
  simp only [cheetahZeroFraction]
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast [Nat.cast_sub hC]
  field_simp

/-! ### 2. Section 4.2: Falcon Weight Utilization and Complexity Comparison (`main.tex:867-885`) -/

/-- **Falcon Theoretical Utilization Lower Bound (`main.tex:872`)**:
for every `Cx ≥ 1` and even `Cw ≥ 2`,
`Cw / (Cx + 1 + (Cw / 2 - 1) * (Cx + 2)) > 2 / (Cx + 2)`. -/
theorem falconUtil_gt_two_div {Cx Cw : ℕ} (hCx : 1 ≤ Cx) (hEven : Even Cw) (hCw : 2 ≤ Cw) :
    (2 : ℝ) / ((Cx : ℝ) + 2) < falconUtil Cx Cw := by
  simp only [falconUtil]
  have hident := two_mul_falconPackedSlots_add_two (Cx := Cx) hEven hCw
  have hslots_pos : (0 : ℝ) < (falconPackedSlots Cx Cw : ℝ) := by
    exact_mod_cast falconPackedSlots_pos Cx Cw
  have hden_pos : (0 : ℝ) < (Cx : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ hden_pos hslots_pos]
  have hreal : (2 : ℝ) * (falconPackedSlots Cx Cw : ℝ) + 2 = (Cw : ℝ) * ((Cx : ℝ) + 2) := by
    exact_mod_cast hident
  linarith

/-- **Falcon Strictly Improves Utilization over Cheetah (`main.tex:870-874`)**:
for every `Cx ≥ 2` and even `Cw ≥ 2`, `falconUtil Cx Cw > cheetahUtil Cx = 1 / Cx`. -/
theorem falconUtil_gt_cheetahUtil {Cx Cw : ℕ} (hCx : 2 ≤ Cx) (hEven : Even Cw) (hCw : 2 ≤ Cw) :
    cheetahUtil (Cx : ℝ) < falconUtil Cx Cw := by
  have h1 : (2 : ℝ) / ((Cx : ℝ) + 2) < falconUtil Cx Cw :=
    falconUtil_gt_two_div (by omega) hEven hCw
  have h2 : cheetahUtil (Cx : ℝ) ≤ (2 : ℝ) / ((Cx : ℝ) + 2) := by
    simp only [cheetahUtil]
    have hCx_pos : (0 : ℝ) < (Cx : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < (Cx : ℝ) + 2 := by positivity
    rw [div_le_div_iff₀ hCx_pos hden_pos]
    have hCx2 : (2 : ℝ) ≤ (Cx : ℝ) := by exact_mod_cast hCx
    linarith
  exact lt_of_le_of_lt h2 h1

/-- **Asymptotic `2×` Utilization Gain (`main.tex:873-874`)**:
`falconUtil Cx Cw / cheetahUtil Cx > 2 * Cx / (Cx + 2)` for all `Cx ≥ 1` and even `Cw ≥ 2`. -/
theorem falconUtil_div_cheetahUtil_gt {Cx Cw : ℕ} (hCx : 1 ≤ Cx) (hEven : Even Cw) (hCw : 2 ≤ Cw) :
    2 * (Cx : ℝ) / ((Cx : ℝ) + 2) < falconUtil Cx Cw / cheetahUtil (Cx : ℝ) := by
  have h1 := falconUtil_gt_two_div hCx hEven hCw
  have hCx_pos : (0 : ℝ) < (Cx : ℝ) := by positivity
  simp only [cheetahUtil, one_div, div_inv_eq_mul]
  calc
    2 * (Cx : ℝ) / ((Cx : ℝ) + 2) = (2 : ℝ) / ((Cx : ℝ) + 2) * (Cx : ℝ) := by ring
    _ < falconUtil Cx Cw * (Cx : ℝ) := mul_lt_mul_of_pos_right h1 hCx_pos

/-- Falcon's packed channel slot count `falconPackedSlots Cx Cx` is strictly smaller than
Cheetah's `Cx²` slots for every even `Cx ≥ 2` (`main.tex:876-884`). -/
theorem falconPackedSlots_lt_cheetah_slots {Cx : ℕ} (hEven : Even Cx) (hCx : 2 ≤ Cx) :
    falconPackedSlots Cx Cx < Cx * Cx := by
  have hident := two_mul_falconPackedSlots_add_two (Cx := Cx) hEven hCx
  have hsq : Cx * (Cx + 2) < 2 * (Cx * Cx) + 2 := by
    have : 2 * Cx ≤ Cx * Cx := Nat.mul_le_mul_right Cx hCx
    have hdist : Cx * (Cx + 2) = Cx * Cx + 2 * Cx := by ring
    omega
  omega

/-- Ratio of Falcon's weight slots to Cheetah's weight slots for `Cx` filters is strictly less than
`(Cx + 2) / (2 * Cx)` (`main.tex:872-878`). -/
theorem falconPackedSlots_ratio_lt {Cx : ℕ} (hEven : Even Cx) (hCx : 2 ≤ Cx) :
    (falconPackedSlots Cx Cx : ℝ) / ((Cx * Cx : ℕ) : ℝ) < ((Cx : ℝ) + 2) / (2 * (Cx : ℝ)) := by
  have hident := two_mul_falconPackedSlots_add_two (Cx := Cx) hEven hCx
  have hreal : (2 : ℝ) * (falconPackedSlots Cx Cx : ℝ) + 2 = (Cx : ℝ) * ((Cx : ℝ) + 2) := by
    exact_mod_cast hident
  have hCx_pos : (0 : ℝ) < (Cx : ℝ) := by positivity
  have h1 : (0 : ℝ) < ((Cx * Cx : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < 2 * (Cx : ℝ) := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  push_cast
  nlinarith

/-- Literal output-communication comparison from `main.tex:879-881`:
for all `Cx ≥ 2` and positive `H, W, N` (`0 ≤ q`),
`(⌈(Cx + 2) * H * W / (2 * N)⌉ * N + Cx * H' * W') * q ≤
 (⌈Cx * H * W / N⌉ * N + Cx * H' * W') * q`. -/
theorem falcon_output_comm_le_cheetah_literal {Cx : ℕ} (hCx : 2 ≤ Cx) {H W N H' W' q : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hN : 0 < N) (hq : 0 ≤ q) :
    ((⌈(((Cx : ℝ) + 2) * H * W) / (2 * N)⌉₊ : ℝ) * N + (Cx : ℝ) * H' * W') * q ≤
    ((⌈((Cx : ℝ) * H * W) / N⌉₊ : ℝ) * N + (Cx : ℝ) * H' * W') * q := by
  have harg : (((Cx : ℝ) + 2) * H * W) / (2 * N) ≤ ((Cx : ℝ) * H * W) / N := by
    have h2N : 0 < 2 * N := by linarith
    rw [div_le_div_iff₀ h2N hN]
    have hCx2 : (2 : ℝ) ≤ (Cx : ℝ) := by exact_mod_cast hCx
    have hHWN : 0 ≤ H * W * N := mul_nonneg (mul_nonneg hH hW) (le_of_lt hN)
    have hle : ((Cx : ℝ) + 2) * (H * W * N) ≤ (2 * (Cx : ℝ)) * (H * W * N) :=
      mul_le_mul_of_nonneg_right (by linarith) hHWN
    linarith
  have hceil : (⌈(((Cx : ℝ) + 2) * H * W) / (2 * N)⌉₊ : ℝ) ≤ (⌈((Cx : ℝ) * H * W) / N⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_mono harg
  have hmul : (⌈(((Cx : ℝ) + 2) * H * W) / (2 * N)⌉₊ : ℝ) * N ≤
      (⌈((Cx : ℝ) * H * W) / N⌉₊ : ℝ) * N := mul_le_mul_of_nonneg_right hceil (le_of_lt hN)
  exact mul_le_mul_of_nonneg_right (by linarith) hq

/-- Exact `Cx`-filter output-polynomial count comparison: Falcon's slot count
`falconPackedSlots Cx Cx` always requires no more output polynomials than Cheetah's `Cx²` slots
(`main.tex:876-884`). -/
theorem falcon_output_polys_le_cheetah_exact {Cx : ℕ} (hEven : Even Cx) (hCx : 2 ≤ Cx)
    {H W N : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W) (hN : 0 < N) :
    ⌈((falconPackedSlots Cx Cx : ℝ) * H * W) / N⌉₊ ≤
    ⌈(((Cx * Cx : ℕ) : ℝ) * H * W) / N⌉₊ := by
  refine Nat.ceil_mono ?_
  have hslots : (falconPackedSlots Cx Cx : ℝ) ≤ ((Cx * Cx : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt (falconPackedSlots_lt_cheetah_slots hEven hCx)
  have hHW : 0 ≤ H * W := mul_nonneg hH hW
  rw [div_le_div_iff_of_pos_right hN]
  calc
    (falconPackedSlots Cx Cx : ℝ) * H * W = (falconPackedSlots Cx Cx : ℝ) * (H * W) := by ring
    _ ≤ ((Cx * Cx : ℕ) : ℝ) * (H * W) := mul_le_mul_of_nonneg_right hslots hHW
    _ = ((Cx * Cx : ℕ) : ℝ) * H * W := by ring

/-- Formalization-note witness for `main.tex:877`: at `Cx = 4`, Falcon uses `11` weight channel
slots against Cheetah's `16` (`11 / 16 < (4 + 2) / (2 * 4) = 3 / 4`), whereas the quoted
utilization lower bound `2 / (Cx + 2) = 1 / 3` does not equal the slot-count ratio `11 / 16`. -/
theorem falcon_mult_ratio_note :
    falconPackedSlots 4 4 = 11 ∧
      (falconPackedSlots 4 4 : ℝ) / ((4 * 4 : ℕ) : ℝ) ≠ (2 : ℝ) / (4 + 2) ∧
      (falconPackedSlots 4 4 : ℝ) / ((4 * 4 : ℕ) : ℝ) < ((4 : ℝ) + 2) / (2 * 4) := by
  refine ⟨by decide, ?_, ?_⟩
  · have h : falconPackedSlots 4 4 = 11 := by decide
    rw [h]; norm_num
  · have h : falconPackedSlots 4 4 = 11 := by decide
    rw [h]; norm_num

/-- Formalization-note witness for `main.tex:879-881`: whenever `2 ≤ Cx` and `Cx * H * W ≤ N`
(which holds whenever `Cx` input channels fit in one degree-`N` polynomial), both literal ceilings
`⌈Cx * H * W / N⌉` and `⌈(Cx + 2) * H * W / (2 * N)⌉` collapse to `1`. -/
theorem falcon_literal_ceil_collapse_note {Cx : ℕ} (hCx : 2 ≤ Cx) {H W N : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hN : 0 < N) (hfit : (Cx : ℝ) * H * W ≤ N) :
    ⌈((Cx : ℝ) * H * W) / N⌉₊ = 1 ∧ ⌈(((Cx : ℝ) + 2) * H * W) / (2 * N)⌉₊ = 1 := by
  have hCx_pos : (0 : ℝ) < (Cx : ℝ) := by positivity
  have hCx2 : (2 : ℝ) ≤ (Cx : ℝ) := by exact_mod_cast hCx
  constructor
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    refine ⟨by positivity, ?_⟩
    exact (div_le_one hN).mpr hfit
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    have hHW : 0 < H * W := mul_pos hH hW
    have hle : 2 * (H * W) ≤ (Cx : ℝ) * (H * W) :=
      mul_le_mul_of_nonneg_right hCx2 (le_of_lt hHW)
    linarith

/-! ### 3. Section 4.3: Communication-Aware Operator Tiling (`main.tex:886-934`) -/

/-- Exact total communication cost in Section 4.3 (`main.tex:909-911`):
`⌈C / Cx⌉ * N * q + ⌈C / Cw⌉ * (N + H' * W' * Cw) * q`. -/
noncomputable def tilingComm (C Cx Cw N H' W' q : ℝ) : ℝ :=
  (⌈C / Cx⌉₊ : ℝ) * N * q + (⌈C / Cw⌉₊ : ℝ) * (N + H' * W' * Cw) * q

/-- Ceiling-relaxed total communication cost in Section 4.3 (`main.tex:917-919`):
`N * C * q * (1 / Cx + 1 / Cw) + H' * W' * C * q`. -/
noncomputable def tilingCommRelaxed (C Cx Cw N H' W' q : ℝ) : ℝ :=
  N * C * q * (1 / Cx + 1 / Cw) + H' * W' * C * q

/-- Reduced tiling objective `1 / Cx + 1 / Cw` (`main.tex:920, 926`). -/
noncomputable def tilingObjective (Cx Cw : ℕ) : ℝ :=
  (1 : ℝ) / (Cx : ℝ) + (1 : ℝ) / (Cw : ℝ)

/-- The ceiling-relaxed communication formula lower-bounds the exact communication cost
(`main.tex:910-919`). -/
theorem tilingCommRelaxed_le_tilingComm {C Cx Cw N H' W' q : ℝ}
    (hCx : 0 < Cx) (hCw : 0 < Cw) (hN : 0 ≤ N) (hH' : 0 ≤ H') (hW' : 0 ≤ W') (hq : 0 ≤ q) :
    tilingCommRelaxed C Cx Cw N H' W' q ≤ tilingComm C Cx Cw N H' W' q := by
  simp only [tilingCommRelaxed, tilingComm]
  have h1 : C / Cx ≤ (⌈C / Cx⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : C / Cw ≤ (⌈C / Cw⌉₊ : ℝ) := Nat.le_ceil _
  have hNq : 0 ≤ N * q := mul_nonneg hN hq
  have hOut : 0 ≤ (N + H' * W' * Cw) * q := mul_nonneg (by positivity) hq
  have ha : (C / Cx) * (N * q) ≤ (⌈C / Cx⌉₊ : ℝ) * (N * q) := mul_le_mul_of_nonneg_right h1 hNq
  have hb : (C / Cw) * ((N + H' * W' * Cw) * q) ≤ (⌈C / Cw⌉₊ : ℝ) * ((N + H' * W' * Cw) * q) :=
    mul_le_mul_of_nonneg_right h2 hOut
  have hCx0 : Cx ≠ 0 := ne_of_gt hCx
  have hCw0 : Cw ≠ 0 := ne_of_gt hCw
  have heq : N * C * q * (1 / Cx + 1 / Cw) + H' * W' * C * q =
      (C / Cx) * (N * q) + (C / Cw) * ((N + H' * W' * Cw) * q) := by
    field_simp
    ring
  linarith

/-- Exactness of the ceiling relaxation when `Cx ∣ C` and `Cw ∣ C` (`main.tex:915-919`). -/
theorem tilingComm_eq_relaxed_of_dvd {C Cx Cw : ℕ} (hCx : 0 < Cx) (hCw : 0 < Cw)
    (hd1 : Cx ∣ C) (hd2 : Cw ∣ C) (N H' W' q : ℝ) :
    tilingComm (C : ℝ) (Cx : ℝ) (Cw : ℝ) N H' W' q =
    tilingCommRelaxed (C : ℝ) (Cx : ℝ) (Cw : ℝ) N H' W' q := by
  rcases hd1 with ⟨q1, rfl⟩
  rcases hd2 with ⟨q2, hq2⟩
  simp only [tilingComm, tilingCommRelaxed]
  have hCx0 : (Cx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCw0 : (Cw : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv1 : ((Cx * q1 : ℕ) : ℝ) / (Cx : ℝ) = (q1 : ℝ) := by
    push_cast; field_simp
  have hdiv2 : ((Cx * q1 : ℕ) : ℝ) / (Cw : ℝ) = (q2 : ℝ) := by
    rw [hq2]; push_cast; field_simp
  rw [hdiv1, hdiv2, Nat.ceil_natCast, Nat.ceil_natCast]
  have hq2' : (Cx : ℝ) * (q1 : ℝ) = (Cw : ℝ) * (q2 : ℝ) := by exact_mod_cast hq2
  have hq2'' : (q2 : ℝ) = (Cx : ℝ) * (q1 : ℝ) / (Cw : ℝ) := by
    rw [eq_div_iff hCw0]
    linarith
  rw [hq2'']
  push_cast
  field_simp
  ring

/-- Upper bound on the ceiling approximation gap:
`tilingComm < tilingCommRelaxed + (2 * N + H' * W' * Cw) * q` (`main.tex:915-919`). -/
theorem tilingComm_lt_relaxed_add {C Cx Cw N H' W' q : ℝ}
    (hC : 0 ≤ C) (hCx : 0 < Cx) (hCw : 0 < Cw) (hN : 0 < N) (hH' : 0 ≤ H') (hW' : 0 ≤ W')
    (hq : 0 < q) :
    tilingComm C Cx Cw N H' W' q <
    tilingCommRelaxed C Cx Cw N H' W' q + (2 * N + H' * W' * Cw) * q := by
  simp only [tilingComm, tilingCommRelaxed]
  have h1 : (⌈C / Cx⌉₊ : ℝ) < C / Cx + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (⌈C / Cw⌉₊ : ℝ) < C / Cw + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNq : 0 < N * q := mul_pos hN hq
  have hOut : 0 < (N + H' * W' * Cw) * q := mul_pos (by positivity) hq
  have ha : (⌈C / Cx⌉₊ : ℝ) * (N * q) < (C / Cx + 1) * (N * q) :=
    mul_lt_mul_of_pos_right h1 hNq
  have hb : (⌈C / Cw⌉₊ : ℝ) * ((N + H' * W' * Cw) * q) <
      (C / Cw + 1) * ((N + H' * W' * Cw) * q) :=
    mul_lt_mul_of_pos_right h2 hOut
  have hCx0 : Cx ≠ 0 := ne_of_gt hCx
  have hCw0 : Cw ≠ 0 := ne_of_gt hCw
  have heq : N * C * q * (1 / Cx + 1 / Cw) + H' * W' * C * q + (2 * N + H' * W' * Cw) * q =
      (C / Cx + 1) * (N * q) + (C / Cw + 1) * ((N + H' * W' * Cw) * q) := by
    field_simp
    ring
  linarith

/-- Minimizing the relaxed communication cost `tilingCommRelaxed` is equivalent to minimizing
`tilingObjective Cx Cw = 1 / Cx + 1 / Cw` (`main.tex:920-926`). -/
theorem tilingCommRelaxed_le_iff_objective_le {C N H' W' q : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hq : 0 < q) (Cx₁ Cw₁ Cx₂ Cw₂ : ℕ) :
    tilingCommRelaxed C (Cx₁ : ℝ) (Cw₁ : ℝ) N H' W' q ≤
      tilingCommRelaxed C (Cx₂ : ℝ) (Cw₂ : ℝ) N H' W' q ↔
    tilingObjective Cx₁ Cw₁ ≤ tilingObjective Cx₂ Cw₂ := by
  simp only [tilingCommRelaxed, tilingObjective]
  have hpos : 0 < N * C * q := by positivity
  constructor
  · intro h
    have h1 : N * C * q * (1 / (Cx₁ : ℝ) + 1 / (Cw₁ : ℝ)) ≤
        N * C * q * (1 / (Cx₂ : ℝ) + 1 / (Cw₂ : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h1 hpos
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    linarith

/-- **Exact Degree-Constraint Equivalence (`main.tex:927`)**:
for even `Cw ≥ 2` and `H * W > 0`, Falcon's negacyclic packing bound
`falconPackedSlots Cx Cw * (H * W) ≤ N` holds if and only if the Section 4.3 nonlinear constraint
`(Cx + 2) * Cw ≤ 2 * N / (H * W) + 2` holds. -/
theorem falconPackedSlots_mul_le_iff_tiling_constraint {Cx Cw N H W : ℕ}
    (hEven : Even Cw) (hCw : 2 ≤ Cw) (hHW : 0 < H * W) :
    falconPackedSlots Cx Cw * (H * W) ≤ N ↔
    ((Cx : ℝ) + 2) * (Cw : ℝ) ≤ 2 * (N : ℝ) / ((H * W : ℕ) : ℝ) + 2 := by
  have hident := two_mul_falconPackedSlots_add_two (Cx := Cx) hEven hCw
  have hHW_pos : (0 : ℝ) < ((H * W : ℕ) : ℝ) := by exact_mod_cast hHW
  have hnat : falconPackedSlots Cx Cw * (H * W) ≤ N ↔
      Cw * (Cx + 2) * (H * W) ≤ 2 * N + 2 * (H * W) := by
    have hmul : Cw * (Cx + 2) * (H * W) =
        2 * (falconPackedSlots Cx Cw * (H * W)) + 2 * (H * W) := by
      calc
        Cw * (Cx + 2) * (H * W) = (2 * falconPackedSlots Cx Cw + 2) * (H * W) := by rw [← hident]
        _ = 2 * (falconPackedSlots Cx Cw * (H * W)) + 2 * (H * W) := by ring
    omega
  rw [hnat]
  have hreal_iff :
      (Cw * (Cx + 2) * (H * W) ≤ 2 * N + 2 * (H * W)) ↔
      ((Cw * (Cx + 2) * (H * W) : ℕ) : ℝ) ≤ ((2 * N + 2 * (H * W) : ℕ) : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hreal_iff]
  push_cast
  have hHW_pos' : (0 : ℝ) < (H : ℝ) * (W : ℝ) := by
    push_cast at hHW_pos
    exact hHW_pos
  constructor
  · intro h
    have h1 : ((Cx : ℝ) + 2) * (Cw : ℝ) - 2 ≤ 2 * (N : ℝ) / ((H : ℝ) * (W : ℝ)) :=
      (le_div_iff₀ hHW_pos').mpr (by linarith)
    linarith
  · intro h
    have h1 : (((Cx : ℝ) + 2) * (Cw : ℝ) - 2) * ((H : ℝ) * (W : ℝ)) ≤ 2 * (N : ℝ) :=
      (le_div_iff₀ hHW_pos').mp (by linarith)
    linarith

/-- Feasibility predicate for Falcon's communication-aware operator tiling program
(`main.tex:925-933`):
positive integers `(Cx, Cw)` with `Cx * (H * W) ≤ N`,
`(Cx + 2) * Cw * (H * W) ≤ 2 * N + 2 * (H * W)`, and `Cx = k * Cw` for some `k ≥ 1`. -/
def TilingFeasible (N H W Cx Cw : ℕ) : Prop :=
  0 < Cw ∧
  0 < Cx ∧
  Cx * (H * W) ≤ N ∧
  (Cx + 2) * Cw * (H * W) ≤ 2 * N + 2 * (H * W) ∧
  ∃ k : ℕ, 0 < k ∧ Cx = k * Cw

/-- Characterization of `TilingFeasible`. -/
theorem tilingFeasible_iff (N H W Cx Cw : ℕ) :
    TilingFeasible N H W Cx Cw ↔
      0 < Cw ∧
      0 < Cx ∧
      Cx * (H * W) ≤ N ∧
      (Cx + 2) * Cw * (H * W) ≤ 2 * N + 2 * (H * W) ∧
      ∃ k : ℕ, 0 < k ∧ Cx = k * Cw := by
  rfl

/-- Computable decidability of `TilingFeasible` via `Cw ∣ Cx`. -/
instance instDecidableTilingFeasible (N H W Cx Cw : ℕ) :
    Decidable (TilingFeasible N H W Cx Cw) := by
  refine decidable_of_iff
    (0 < Cw ∧ 0 < Cx ∧ Cx * (H * W) ≤ N ∧
      (Cx + 2) * Cw * (H * W) ≤ 2 * N + 2 * (H * W) ∧ Cw ∣ Cx) ?_
  rw [tilingFeasible_iff]
  refine and_congr_right fun hCw ↦ and_congr_right fun hCx ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, by rw [hk, mul_comm]⟩
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', mul_zero] at hk
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, by rw [hk, mul_comm]⟩

/-- Finite candidate search box `(Icc 1 (N / (H * W))) ×ˢ (Icc 1 (N / (H * W)))` filtered to all
feasible operator-tiling pairs (`main.tex:930-933`). -/
def tilingFeasibleFinset (N H W : ℕ) : Finset (ℕ × ℕ) :=
  let B := N / (H * W)
  (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun p ↦ TilingFeasible N H W p.1 p.2

/-- Exact membership characterization for `tilingFeasibleFinset`: when `H * W > 0`, the finite
search box captures EVERY feasible pair `(Cx, Cw)` (`main.tex:931-933`). -/
theorem mem_tilingFeasibleFinset {N H W Cx Cw : ℕ} (hHW : 0 < H * W) :
    (Cx, Cw) ∈ tilingFeasibleFinset N H W ↔ TilingFeasible N H W Cx Cw := by
  simp only [tilingFeasibleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · intro hF
    refine ⟨?_, hF⟩
    rcases (tilingFeasible_iff N H W Cx Cw).mp hF with ⟨hCw, hCx, hleN, _, ⟨k, hk, hmul⟩⟩
    have hCx_le : Cx ≤ N / (H * W) := (Nat.le_div_iff_mul_le hHW).mpr hleN
    have hCw_le_Cx : Cw ≤ Cx := by
      have : 1 * Cw ≤ k * Cw := Nat.mul_le_mul_right Cw hk
      omega
    exact ⟨⟨hCx, hCx_le⟩, ⟨hCw, le_trans hCw_le_Cx hCx_le⟩⟩

/-- **Search Space Complexity Bound (`main.tex:931-933`)**:
the tiling feasible set has cardinality at most `(N / (H * W))²`. -/
theorem tilingFeasibleFinset_card_le (N H W : ℕ) :
    (tilingFeasibleFinset N H W).card ≤ (N / (H * W)) ^ 2 := by
  simp only [tilingFeasibleFinset]
  calc
    ((Finset.Icc 1 (N / (H * W)) ×ˢ Finset.Icc 1 (N / (H * W))).filter _).card
        ≤ (Finset.Icc 1 (N / (H * W)) ×ˢ Finset.Icc 1 (N / (H * W))).card :=
      Finset.card_filter_le _ _
    _ = (Finset.Icc 1 (N / (H * W))).card * (Finset.Icc 1 (N / (H * W))).card :=
      Finset.card_product _ _
    _ = (N / (H * W)) ^ 2 := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      ring

/-- Exact decidable integer comparison for `1 / a.1 + 1 / a.2 ≤ 1 / b.1 + 1 / b.2` on positive
pairs via cross-multiplication: `(a.1 + a.2) * (b.1 * b.2) ≤ (b.1 + b.2) * (a.1 * a.2)`. -/
def tilingObjectiveLe (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 + a.2) * (b.1 * b.2) ≤ (b.1 + b.2) * (a.1 * a.2))

/-- Correctness of `tilingObjectiveLe`: on positive pairs, it matches `tilingObjective a ≤
tilingObjective b` exactly. -/
theorem tilingObjectiveLe_eq_true_iff {a b : ℕ × ℕ}
    (ha1 : 0 < a.1) (ha2 : 0 < a.2) (hb1 : 0 < b.1) (hb2 : 0 < b.2) :
    tilingObjectiveLe a b = true ↔ tilingObjective a.1 a.2 ≤ tilingObjective b.1 b.2 := by
  simp only [tilingObjectiveLe, decide_eq_true_eq, tilingObjective]
  have ha1' : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast ha1
  have ha2' : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast ha2
  have hb1' : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb1
  have hb2' : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2
  have h1 : (1 : ℝ) / (a.1 : ℝ) + 1 / (a.2 : ℝ) =
      ((a.1 : ℝ) + (a.2 : ℝ)) / ((a.1 : ℝ) * (a.2 : ℝ)) := by
    field_simp
    ring
  have h2 : (1 : ℝ) / (b.1 : ℝ) + 1 / (b.2 : ℝ) =
      ((b.1 : ℝ) + (b.2 : ℝ)) / ((b.1 : ℝ) * (b.2 : ℝ)) := by
    field_simp
    ring
  rw [h1, h2, div_le_div_iff₀ (mul_pos ha1' ha2') (mul_pos hb1' hb2')]
  exact_mod_cast Iff.rfl

/-- Exact brute-force list minimizer under `tilingObjectiveLe`. -/
private def minTilingList : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => none
  | x :: xs =>
    match minTilingList xs with
    | none => some x
    | some y => if tilingObjectiveLe x y then some x else some y

private lemma minTilingList_mem {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : minTilingList l = some p) :
    p ∈ l := by
  induction l generalizing p with
  | nil => simp [minTilingList] at h
  | cons x xs ih =>
    simp only [minTilingList] at h
    cases hxs : minTilingList xs with
    | none =>
      simp only [hxs, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    | some y =>
      simp only [hxs] at h
      by_cases hle : tilingObjectiveLe x y = true
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hle, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_of_mem x (ih hxs)

private lemma minTilingList_eq_some_of_ne_nil {l : List (ℕ × ℕ)} (hl : l ≠ []) :
    ∃ p, minTilingList l = some p := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [minTilingList]
    cases minTilingList xs with
    | none => exact ⟨x, rfl⟩
    | some y =>
      by_cases hle : tilingObjectiveLe x y = true
      · exact ⟨x, by simp [hle]⟩
      · exact ⟨y, by simp [hle]⟩

private lemma minTilingList_le {l : List (ℕ × ℕ)} (hpos : ∀ q ∈ l, 0 < q.1 ∧ 0 < q.2)
    {p : ℕ × ℕ} (h : minTilingList l = some p) :
    ∀ q ∈ l, tilingObjective p.1 p.2 ≤ tilingObjective q.1 q.2 := by
  induction l generalizing p with
  | nil => simp [minTilingList] at h
  | cons x xs ih =>
    simp only [minTilingList] at h
    have hx_pos := hpos x List.mem_cons_self
    have hxs_pos : ∀ q ∈ xs, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hpos q (List.mem_cons_of_mem x hq)
    cases hxs : minTilingList xs with
    | none =>
      have hnil : xs = [] := by
        by_contra hne
        rcases minTilingList_eq_some_of_ne_nil hne with ⟨y, hy⟩
        rw [hxs] at hy
        exact absurd hy (by simp)
      subst hnil
      simp only [hxs, Option.some.injEq] at h
      subst h
      intro q hq
      have hqx : q = x := by simpa using hq
      rw [hqx]
    | some y =>
      have hy_mem : y ∈ xs := minTilingList_mem hxs
      have hy_pos := hxs_pos y hy_mem
      have hy_min := ih hxs_pos hxs
      simp only [hxs] at h
      by_cases hle : tilingObjectiveLe x y = true
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hxy : tilingObjective x.1 x.2 ≤ tilingObjective y.1 y.2 :=
          (tilingObjectiveLe_eq_true_iff hx_pos.1 hx_pos.2 hy_pos.1 hy_pos.2).mp hle
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqxs
        · exact le_rfl
        · exact le_trans hxy (hy_min q hqxs)
      · simp only [hle, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hyx : tilingObjective y.1 y.2 ≤ tilingObjective x.1 x.2 := by
          by_contra hlt
          have hxy : tilingObjective x.1 x.2 ≤ tilingObjective y.1 y.2 :=
            le_of_lt (lt_of_not_ge hlt)
          exact hle ((tilingObjectiveLe_eq_true_iff hx_pos.1 hx_pos.2 hy_pos.1 hy_pos.2).mpr hxy)
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqxs
        · exact hyx
        · exact hy_min q hqxs

/-- Computable `O((N / (H * W))²)` exact solver for Falcon's operator-tiling nonlinear program
(`main.tex:925-934`). -/
def solveTiling (N H W : ℕ) : Option (ℕ × ℕ) :=
  let B := N / (H * W)
  let cands :=
    ((List.range B).flatMap fun a ↦ (List.range B).map fun b ↦ (a + 1, b + 1)).filter
      fun p ↦ decide (TilingFeasible N H W p.1 p.2)
  minTilingList cands

private lemma mem_solveTiling_cands {N H W : ℕ} (hHW : 0 < H * W) (p : ℕ × ℕ) :
    p ∈ (((List.range (N / (H * W))).flatMap fun a ↦
        (List.range (N / (H * W))).map fun b ↦ (a + 1, b + 1)).filter
      fun q ↦ decide (TilingFeasible N H W q.1 q.2)) ↔
    TilingFeasible N H W p.1 p.2 := by
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, decide_eq_true_eq]
  constructor
  · exact fun h ↦ h.2
  · intro hF
    refine ⟨?_, hF⟩
    have hmem := (mem_tilingFeasibleFinset hHW).mpr hF
    simp only [tilingFeasibleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
    rcases hmem.1 with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨p.1 - 1, by omega, p.2 - 1, by omega, Prod.ext (by omega) (by omega)⟩

/-- Whenever `0 < H * W ≤ N`, `(1, 1)` is feasible, so `solveTiling N H W` succeeds and returns a
pair `some (Cx, Cw)`. -/
theorem solveTiling_exists {N H W : ℕ} (hHW : 0 < H * W) (hfit : H * W ≤ N) :
    ∃ p, solveTiling N H W = some p := by
  have h11 : TilingFeasible N H W 1 1 := by
    rw [tilingFeasible_iff]
    refine ⟨by omega, by omega, by omega, ?_, ⟨1, by omega, rfl⟩⟩
    omega
  have hmem : (1, 1) ∈ (((List.range (N / (H * W))).flatMap fun a ↦
      (List.range (N / (H * W))).map fun b ↦ (a + 1, b + 1)).filter
    fun q ↦ decide (TilingFeasible N H W q.1 q.2)) :=
    (mem_solveTiling_cands hHW (1, 1)).mpr h11
  have hne : (((List.range (N / (H * W))).flatMap fun a ↦
      (List.range (N / (H * W))).map fun b ↦ (a + 1, b + 1)).filter
    fun q ↦ decide (TilingFeasible N H W q.1 q.2)) ≠ [] := List.ne_nil_of_mem hmem
  exact minTilingList_eq_some_of_ne_nil hne

/-- Any solution returned by `solveTiling N H W` is feasible (`TilingFeasible N H W`). -/
theorem solveTiling_feasible {N H W : ℕ} (hHW : 0 < H * W) {p : ℕ × ℕ}
    (h : solveTiling N H W = some p) : TilingFeasible N H W p.1 p.2 := by
  exact (mem_solveTiling_cands hHW p).mp (minTilingList_mem h)

/-- **Global Optimality of `solveTiling` (`main.tex:925-934`)**:
any solution `p` returned by `solveTiling N H W` globally minimizes `tilingObjective Cx Cw =
1 / Cx + 1 / Cw` over all feasible pairs `(Cx, Cw)` satisfying `TilingFeasible N H W Cx Cw`. -/
theorem solveTiling_optimal {N H W : ℕ} (hHW : 0 < H * W) {p : ℕ × ℕ}
    (h : solveTiling N H W = some p) (Cx Cw : ℕ) (hF : TilingFeasible N H W Cx Cw) :
    tilingObjective p.1 p.2 ≤ tilingObjective Cx Cw := by
  have hpos : ∀ q ∈ (((List.range (N / (H * W))).flatMap fun a ↦
      (List.range (N / (H * W))).map fun b ↦ (a + 1, b + 1)).filter
    fun q ↦ decide (TilingFeasible N H W q.1 q.2)), 0 < q.1 ∧ 0 < q.2 := by
    intro q hq
    have hqF := (mem_solveTiling_cands hHW q).mp hq
    rcases (tilingFeasible_iff N H W q.1 q.2).mp hqF with ⟨h2, h1, _, _, _⟩
    exact ⟨h1, h2⟩
  exact minTilingList_le hpos h (Cx, Cw) ((mem_solveTiling_cands hHW (Cx, Cw)).mpr hF)

/-- **Operator Tiling Strictly Beats Maximizing `Cx` (`main.tex:894-900, 933-934`)**:
for every `N ≥ 3 * (H * W)` (`H * W > 0`), choosing the maximum input channel count
`Cx = N / (H * W)` (as in Cheetah) forces `Cw = 1` under the packing constraint, whereas balanced
tiling `(2, 2)` is feasible and achieves strictly smaller communication objective
`tilingObjective 2 2 < tilingObjective (N / (H * W)) Cw`. -/
theorem tiling_strictly_beats_max_Cx {N H W Cw : ℕ} (hHW : 0 < H * W) (h3 : 3 * (H * W) ≤ N)
    (hMax : TilingFeasible N H W (N / (H * W)) Cw) :
    TilingFeasible N H W 2 2 ∧
      Cw = 1 ∧
      tilingObjective 2 2 < tilingObjective (N / (H * W)) Cw := by
  set B := N / (H * W)
  have hB3 : 3 ≤ B := (Nat.le_div_iff_mul_le hHW).mpr h3
  have h22 : TilingFeasible N H W 2 2 := by
    rw [tilingFeasible_iff]
    refine ⟨by omega, by omega, by omega, ?_, ⟨1, by omega, rfl⟩⟩
    omega
  have hCw1 : Cw = 1 := by
    rcases (tilingFeasible_iff N H W B Cw).mp hMax with ⟨hCw_pos, _, _, hdeg, _⟩
    have hN_lt : N < (B + 1) * (H * W) := by
      have hdiv : (H * W) * B + N % (H * W) = N := Nat.div_add_mod N (H * W)
      have hmod := Nat.mod_lt N hHW
      have hdist : (B + 1) * (H * W) = (H * W) * B + (H * W) := by ring
      omega
    have hlt : (B + 2) * Cw * (H * W) < (B + 2) * 2 * (H * W) := by
      have hdist : (B + 2) * 2 * (H * W) = 2 * ((B + 1) * (H * W)) + 2 * (H * W) := by ring
      omega
    have hCw_lt : Cw < 2 := by
      have h1 : (B + 2) * Cw < (B + 2) * 2 := Nat.lt_of_mul_lt_mul_right hlt
      exact Nat.lt_of_mul_lt_mul_left h1
    omega
  refine ⟨h22, hCw1, ?_⟩
  rw [hCw1]
  simp only [tilingObjective]
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hpos : (0 : ℝ) < 1 / (B : ℝ) := one_div_pos.mpr hB_pos
  norm_num
  linarith

/-! ### 4. Joint Non-Vacuity Witness on Non-Degenerate Intended-Domain Objects -/

/-- Concrete MobileNet-style 2D depthwise convolution geometry: `H = 5, W = 5, R = 3, s = 1,
H' = 3, W' = 3`. -/
@[expose] def sampleMobileDims : ConvDims where
  H := 5
  W := 5
  R := 3
  s := 1
  H' := 3
  W' := 3
  hR_pos := by omega
  hs_pos := by omega
  hRH := by omega
  hRW := by omega
  hH'_valid := fun i' ↦ by omega
  hW'_valid := fun j' ↦ by omega

/-- Concrete trivial-ciphertext `LinearHE` realization over `Cslib.Negacyclic ℤ 275` (illustrating
that `LinearHE` is non-vacuously inhabited on the actual RLWE ring carrier `Negacyclic ℤ N`). -/
def sampleNegacyclicLinearHE : LinearHE (Negacyclic ℤ 275) (Negacyclic ℤ 275) where
  enc := id
  dec := id
  addPlain := (· + ·)
  subPlain := (· - ·)
  mulPlain := (· * ·)
  dec_enc _ := rfl
  dec_addPlain _ _ := rfl
  dec_subPlain _ _ := rfl
  dec_mulPlain _ _ := rfl

/-- **Unconditional Joint Non-Vacuity Witness**:
simultaneously inhabits the hypotheses of all headline theorems on a concrete non-degenerate
depthwise convolution (`C = 4`, `H = W = 5`, `R = 3`, `s = 1`, `N = 275 = 11 * 25`, non-constant
integer input/weight tensors `X, W`), confirming:
1. `falconChannelPacking 4` is a valid, globally optimal solution to Problem 4.1 of length `11`;
2. `falcon_dwconv_negacyclic_correct` extracts exact nonzero integer depthwise convolution outputs
   in `Cslib.Negacyclic ℤ 275`;
3. `twoPartyLinear_correct` reconstructs the exact negacyclic product over `LinearHE`;
4. `falconUtil 4 4 = 4 / 11 > 2 / 6 > 1 / 4 = cheetahUtil 4`;
5. `solveTiling 275 5 5` returns a feasible optimal tiling pair strictly beating `Cx = 11, Cw = 1`.
-/
theorem falcon_end_to_end_nonvacuity :
    let d := sampleMobileDims
    let C := 4
    let N := 275
    let X : Fin C → Fin d.H → Fin d.W → ℤ := fun c i j ↦ (c.val + 1 : ℤ) * (i.val + 2 : ℤ) + j.val
    let W : Fin C → Fin d.R → Fin d.R → ℤ := fun c l l' ↦ (c.val + 1 : ℤ) + l.val + 2 * l'.val
    let hEven : Even C := ⟨2, rfl⟩
    let hC : 2 ≤ C := by omega
    let hN : falconPackedSlots C C * d.area ≤ N := by decide
    (falconChannelPacking C hEven hC).length = 11 ∧
    IsValidChannelPacking C (falconChannelPacking C hEven hC) ∧
    (∀ P, IsValidChannelPacking C P → 11 ≤ P.length) ∧
    (encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X *
      encodeWeightNegacyclic hEven hC d N hN W).coeffs
        ⟨(falconOffset C C 2 + 2) * d.area + d.kernelOffset + 1 * d.s * d.W + 1 * d.s,
          falcon_output_index_lt hEven hC d N hN ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩⟩ =
      dwConv d X W ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
    dwConv d X W ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ 0 ∧
    (twoPartyLinear sampleNegacyclicLinearHE
        (encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X)
        0
        (encodeWeightNegacyclic hEven hC d N hN W)
        (1 : Negacyclic ℤ 275)).1 +
      (twoPartyLinear sampleNegacyclicLinearHE
        (encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X)
        0
        (encodeWeightNegacyclic hEven hC d N hN W)
        (1 : Negacyclic ℤ 275)).2 =
      encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X *
        encodeWeightNegacyclic hEven hC d N hN W ∧
    cheetahUtil (C : ℝ) < falconUtil C C ∧
    (∃ p, solveTiling N d.H d.W = some p ∧
      TilingFeasible N d.H d.W p.1 p.2 ∧
      tilingObjective p.1 p.2 < tilingObjective (N / (d.H * d.W)) 1) := by
  intro d C N X W hEven hC hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [falconChannelPacking_length]; decide
  · exact falconChannelPacking_valid C hEven hC
  · intro P hP
    have hopt := falconChannelPacking_optimal hEven hC P hP
    have hslots : falconPackedSlots C C = 11 := by decide
    omega
  · exact falcon_dwconv_negacyclic_correct hEven hC d N hN X W
      ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
  · rw [dwConv_apply]
    simp only [sampleMobileDims, d, X, W]
    decide
  · rw [twoPartyLinear_correct, add_zero]
  · exact falconUtil_gt_cheetahUtil (by omega) hEven hC
  · have hHW : 0 < d.H * d.W := by decide
    have hfit : d.H * d.W ≤ N := by decide
    rcases solveTiling_exists hHW hfit with ⟨p, hp⟩
    refine ⟨p, hp, solveTiling_feasible hHW hp, ?_⟩
    have hMax : TilingFeasible N d.H d.W (N / (d.H * d.W)) 1 := by
      rw [tilingFeasible_iff]
      refine ⟨by omega, by decide, by decide, by decide, ⟨11, by omega, by decide⟩⟩
    have hbeat := tiling_strictly_beats_max_Cx hHW (by decide) hMax
    have hopt := solveTiling_optimal hHW hp 2 2 hbeat.1
    exact lt_of_le_of_lt hopt hbeat.2.2

end Papers.arxiv_2308_13189
