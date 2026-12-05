module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2310_01658.HomogeneousNonvanishing
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.FactorOrder
import TauCeti.Analysis.Analytic.Laurent.Global

/-!
# Projective and Sector Polydisks at Infinity and Puiseux Root Oscillation

Formalization of projective polydisks `D(c, ε)`, sector polydisks `D_{θ,η}(c, ε)` (Section 4.1,
lines 971–988, Remark 4.1), and Lemma 4.3 (`\label{lem:ineqalgfunc}`, lines 1036–1051) for Puiseux
branches at infinity of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma
function*, `arXiv:2310.01658` (`transAMS.tex`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».projPolydisk`, `Papers.«arxiv-2310.01658».sectorPolydisk`: projective
  and sector polydisks at infinity along coordinate `ℓ`.
- `Papers.«arxiv-2310.01658».projPolydisk_subset_of_norm_sub_lt`: Remark 4.1 openness/refinement.
- `Papers.«arxiv-2310.01658».invRoot`,
  `Papers.«arxiv-2310.01658».norm_projContinuous_add_sub_lt_quarter`,
  `Papers.«arxiv-2310.01658».norm_sectorContinuous_add_sub_lt_quarter`,
  `Papers.«arxiv-2310.01658».norm_laurentBranch_add_sub_lt_quarter`: principal `k`-th root of `w⁻¹`
  and bounded-displacement relative oscillation `< 1 / 4` (repaired Lemma 4.3).
- `Papers.«arxiv-2310.01658».exists_counterexample_ineqalgfunc_vanishing`: counterexample showing
  that Lemma 4.3 requires a nonvanishing hypothesis.

## Source correspondence

- Section 4.1 polydisk definitions & Remark 4.1 (`transAMS.tex`, lines 971–988): `projPolydisk`,
  `sectorPolydisk`, `projPolydisk_subset_of_norm_sub_lt`.
- Lemma 4.3 (`\label{lem:ineqalgfunc}`, lines 1036–1051):
  `norm_projContinuous_add_sub_lt_quarter`, `norm_sectorContinuous_add_sub_lt_quarter`,
  `norm_laurentBranch_add_sub_lt_quarter`, `exists_counterexample_ineqalgfunc_vanishing`.

## Formalization notes

- Refutes the unguarded statement of Lemma 4.3 when `A` vanishes on `D*_{θ,η}(c, ε)` via
  `exists_counterexample_ineqalgfunc_vanishing`, and proves the repaired nonvanishing oscillation
  bounds; see `README.md#formalization-notes` (§9).
-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Filter Metric MvPolynomial Polynomial Set Topology

/-! ### 1. Projective and Sector Polydisks at Infinity -/

section Polydisks

/-- The affine chart restriction of the projective polydisk of radius `ε` centered at `c`
in the `ℓ`-th affine chart at infinity:
`{z : Fin n → ℂ | 1 / ε < ‖z ℓ‖ ∧ ∀ k, ‖z k / z ℓ - c k‖ < ε}`. -/
def projPolydisk {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) (ε : ℝ) : Set (Fin n → ℂ) :=
  {z | 1 / ε < ‖z ℓ‖ ∧ ∀ k : Fin n, ‖z k / z ℓ - c k‖ < ε}

theorem projPolydisk_def {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) (ε : ℝ) :
    projPolydisk ℓ c ε = {z | 1 / ε < ‖z ℓ‖ ∧ ∀ k : Fin n, ‖z k / z ℓ - c k‖ < ε} := by rfl

@[simp, grind =]
theorem mem_projPolydisk_iff {n : ℕ} {ℓ : Fin n} {c : Fin n → ℂ} {ε : ℝ} {z : Fin n → ℂ} :
    z ∈ projPolydisk ℓ c ε ↔ 1 / ε < ‖z ℓ‖ ∧ ∀ k : Fin n, ‖z k / z ℓ - c k‖ < ε := by
  rfl

/-- The sector polydisk `D_{θ, η}(c, ε)` consisting of points `z ∈ projPolydisk ℓ c ε`
whose `ℓ`-th coordinate has argument in `(θ, η)`. -/
def sectorPolydisk {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) (ε θ η : ℝ) : Set (Fin n → ℂ) :=
  {z ∈ projPolydisk ℓ c ε | θ < (z ℓ).arg ∧ (z ℓ).arg < η}

theorem sectorPolydisk_def {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) (ε θ η : ℝ) :
    sectorPolydisk ℓ c ε θ η = {z ∈ projPolydisk ℓ c ε | θ < (z ℓ).arg ∧ (z ℓ).arg < η} := by rfl

@[simp, grind =]
theorem mem_sectorPolydisk_iff {n : ℕ} {ℓ : Fin n} {c : Fin n → ℂ} {ε θ η : ℝ} {z : Fin n → ℂ} :
    z ∈ sectorPolydisk ℓ c ε θ η ↔
      z ∈ projPolydisk ℓ c ε ∧ θ < (z ℓ).arg ∧ (z ℓ).arg < η := by
  rfl

/-- Every point of `projPolydisk ℓ c ε` for `0 < ε` has nonzero `ℓ`-th coordinate. -/
theorem coord_ne_zero_of_mem_projPolydisk {n : ℕ} {ℓ : Fin n} {c : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {z : Fin n → ℂ} (hz : z ∈ projPolydisk ℓ c ε) : z ℓ ≠ 0 := by
  have hpos : 0 < ‖z ℓ‖ := lt_trans (by positivity) hz.1
  exact norm_pos_iff.mp hpos

/-- For `z ∈ projPolydisk ℓ c ε` with `0 < ε`, each coordinate satisfies
`‖z k‖ < (‖c k‖ + ε) * ‖z ℓ‖`. -/
theorem norm_coord_lt_of_mem_projPolydisk {n : ℕ} {ℓ : Fin n} {c : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {z : Fin n → ℂ} (hz : z ∈ projPolydisk ℓ c ε) (k : Fin n) :
    ‖z k‖ < (‖c k‖ + ε) * ‖z ℓ‖ := by
  have hℓ0 : z ℓ ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz
  have hpos : 0 < ‖z ℓ‖ := norm_pos_iff.mpr hℓ0
  have h1 : ‖z k / z ℓ‖ < ‖c k‖ + ε := by
    calc ‖z k / z ℓ‖ = ‖(z k / z ℓ - c k) + c k‖ := by ring_nf
      _ ≤ ‖z k / z ℓ - c k‖ + ‖c k‖ := norm_add_le _ _
      _ < ε + ‖c k‖ := by linarith [hz.2 k]
      _ = ‖c k‖ + ε := add_comm _ _
  rw [norm_div, div_lt_iff₀ hpos] at h1
  exact h1

/-- For `z ∈ projPolydisk ℓ c ε` with `0 < ε`, each coordinate satisfies
`(‖c k‖ - ε) * ‖z ℓ‖ < ‖z k‖`. -/
theorem norm_coord_gt_of_mem_projPolydisk {n : ℕ} {ℓ : Fin n} {c : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {z : Fin n → ℂ} (hz : z ∈ projPolydisk ℓ c ε) (k : Fin n) :
    (‖c k‖ - ε) * ‖z ℓ‖ < ‖z k‖ := by
  have hℓ0 : z ℓ ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz
  have hpos : 0 < ‖z ℓ‖ := norm_pos_iff.mpr hℓ0
  have h1 : ‖c k‖ - ε < ‖z k / z ℓ‖ := by
    have htri : ‖c k‖ ≤ ‖z k / z ℓ‖ + ‖z k / z ℓ - c k‖ := by
      have h := norm_add_le (z k / z ℓ) (c k - z k / z ℓ)
      rw [add_sub_cancel, norm_sub_rev] at h
      exact h
    linarith [hz.2 k]
  rw [norm_div, lt_div_iff₀ hpos] at h1
  exact h1

/-- For `0 < ε`, the polydisk `projPolydisk ℓ c ε` is open in `Fin n → ℂ`. -/
theorem isOpen_projPolydisk {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (projPolydisk ℓ c ε) := by
  have hopen1 : IsOpen {z : Fin n → ℂ | 1 / ε < ‖z ℓ‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_apply ℓ))
  have hopen2 : ∀ k : Fin n, IsOpen {z : Fin n → ℂ | 1 / ε < ‖z ℓ‖ ∧ ‖z k / z ℓ - c k‖ < ε} := by
    intro k
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hℓ0 : z ℓ ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz.1)
    have hcont : ContinuousAt (fun w : Fin n → ℂ ↦ ‖w k / w ℓ - c k‖) z := by
      refine continuous_norm.continuousAt.comp ?_
      refine ContinuousAt.sub ?_ continuousAt_const
      exact (continuous_apply k).continuousAt.div (continuous_apply ℓ).continuousAt hℓ0
    exact Filter.inter_mem (hopen1.mem_nhds hz.1)
      (hcont.eventually (isOpen_Iio.mem_nhds hz.2))
  have heq : projPolydisk ℓ c ε =
      {z : Fin n → ℂ | 1 / ε < ‖z ℓ‖} ∩
        ⋂ k : Fin n, {z : Fin n → ℂ | 1 / ε < ‖z ℓ‖ ∧ ‖z k / z ℓ - c k‖ < ε} := by
    ext z
    simp only [mem_projPolydisk_iff, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ ⟨h1, h2 k⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ (h2 k).2⟩⟩
  rw [heq]
  exact hopen1.inter (isOpen_iInter_of_finite hopen2)

/-- **Polydisk nesting under center perturbation**: for `0 < ε`, shrinking the radius to `ε / 2`
and perturbing `c` by less than `ε / 2` produces a polydisk contained in `projPolydisk ℓ c ε`. -/
theorem projPolydisk_subset_of_norm_sub_lt {n : ℕ} (ℓ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∃ δ > 0, ∀ c c' : Fin n → ℂ, ‖c - c'‖ < δ →
      projPolydisk ℓ c' ε' ⊆ projPolydisk ℓ c ε := by
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, fun c c' hcc' z hz ↦ ?_⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · have hlt : 1 / ε < 1 / (ε / 2) := by
      rw [div_lt_div_iff₀ hε (by positivity)]
      linarith
    exact hlt.trans hz.1
  · have hk : ‖c k - c' k‖ < ε / 2 := (norm_le_pi_norm (c - c') k).trans_lt hcc'
    have htri : ‖z k / z ℓ - c k‖ ≤ ‖z k / z ℓ - c' k‖ + ‖c' k - c k‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z k / z ℓ - c' k) (c' k - c k)
    rw [norm_sub_rev (c' k) (c k)] at htri
    linarith [hz.2 k]

/-- For `0 < ε` and `η ≤ π`, `sectorPolydisk ℓ c ε θ η` is open in `Fin n → ℂ`. -/
theorem isOpen_sectorPolydisk {n : ℕ} (ℓ : Fin n) (c : Fin n → ℂ) {ε θ η : ℝ} (hε : 0 < ε)
    (hη : η ≤ Real.pi) :
    IsOpen (sectorPolydisk ℓ c ε θ η) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hmem1 := (isOpen_projPolydisk ℓ c hε).mem_nhds hz.1
  have harg_lt_pi : (z ℓ).arg < Real.pi := lt_of_lt_of_le hz.2.2 hη
  have hslit : z ℓ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    have h0 : z ℓ ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz.1
    have harg_pi : (z ℓ).arg = Real.pi := by
      have him : (z ℓ).im = 0 := by simpa using hle.2
      have hre : (z ℓ).re < 0 := lt_of_le_of_ne hle.1 fun hre0 ↦ h0 (Complex.ext hre0 him)
      exact Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩
    linarith
  have hcont : ContinuousAt (fun w : Fin n → ℂ ↦ (w ℓ).arg) z :=
    ContinuousAt.comp (f := fun w : Fin n → ℂ ↦ w ℓ) (g := Complex.arg)
      (Complex.continuousAt_arg hslit) (continuous_apply ℓ).continuousAt
  have hmem2 := hcont.eventually (isOpen_Ioo.mem_nhds ⟨hz.2.1, hz.2.2⟩)
  filter_upwards [hmem1, hmem2] with w hw1 hw2
  exact ⟨hw1, hw2.1, hw2.2⟩

/-- Concrete witness that `projPolydisk` is nonempty on `Fin 2`. -/
theorem exists_mem_projPolydisk_finTwo :
    ∃ z : Fin 2 → ℂ, z ∈ projPolydisk (1 : Fin 2) (fun _ ↦ 1) (1 / 2) := by
  refine ⟨fun _ ↦ 3, ?_, fun k ↦ ?_⟩
  · norm_num
  · simp

/-- Concrete witness that `projPolydisk` is proper on `Fin 2`. -/
theorem exists_notMem_projPolydisk_finTwo :
    ∃ z : Fin 2 → ℂ, z ∉ projPolydisk (1 : Fin 2) (fun _ ↦ 1) (1 / 2) := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have := h.1
  norm_num at this

end Polydisks

/-! ### 2. Analytic Branches at Infinity via Multivariable Puiseux Laurent Factorization -/

section AnalyticBranches

/-- Principal `k`-th root of `w⁻¹`, defined by `exp (log w⁻¹ / k)`. -/
noncomputable def invRoot (k : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.log w⁻¹ / (k : ℂ))

theorem invRoot_def (k : ℕ) (w : ℂ) :
    invRoot k w = Complex.exp (Complex.log w⁻¹ / (k : ℂ)) := by rfl

private lemma inv_mem_slitPlane_of_arg_Ioo {w : ℂ} (h1 : 0 < w.arg) (h2 : w.arg < Real.pi / 2) :
    w⁻¹ ∈ Complex.slitPlane := by
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at h1; exact lt_irrefl 0 h1
  have hre : 0 < w.re := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mp (by rw [abs_of_pos h1]; exact h2)
    exact h.resolve_right hw0
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.inv_re]
  exact div_pos hre (Complex.normSq_pos.mpr hw0)

/-- The `k`-th power of `invRoot k w` recovers `w⁻¹` for `w ≠ 0`. -/
lemma invRoot_pow {k : ℕ} (hk : k ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (invRoot k w) ^ k = w⁻¹ := by
  rw [invRoot_def, ← Complex.exp_nat_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [mul_div_cancel₀ _ hkC, Complex.exp_log (inv_ne_zero hw)]

/-- `invRoot k w` is everywhere nonzero. -/
lemma invRoot_ne_zero (k : ℕ) (w : ℂ) : invRoot k w ≠ 0 :=
  Complex.exp_ne_zero _

/-- Norm identity `‖invRoot k w‖ = ‖w‖ ^ (-(1 / k : ℝ))` for `w ≠ 0`. -/
lemma norm_invRoot {k : ℕ} {w : ℂ} (hw : w ≠ 0) :
    ‖invRoot k w‖ = ‖w‖ ^ (-(1 / (k : ℝ))) := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [invRoot_def, Complex.norm_exp]
  have hre : (Complex.log w⁻¹ / (k : ℂ)).re = Real.log ‖w⁻¹‖ / (k : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.log_re]
  rw [hre, norm_inv, Real.log_inv, neg_div, Real.rpow_def_of_pos hnorm_pos]
  congr 1
  ring

/-- `invRoot k` is complex analytic on the open upper half-plane. -/
lemma analyticAt_invRoot {k : ℕ} {w : ℂ} (h1 : 0 < w.arg) (h2 : w.arg < Real.pi / 2) :
    AnalyticAt ℂ (invRoot k) w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at h1; exact lt_irrefl 0 h1
  have hinv : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹) w := analyticAt_id.inv hw0
  have hlog : AnalyticAt ℂ (fun z : ℂ ↦ Complex.log z⁻¹) w :=
    hinv.clog (inv_mem_slitPlane_of_arg_Ioo h1 h2)
  have hmul : AnalyticAt ℂ (fun z : ℂ ↦ Complex.log z⁻¹ / (k : ℂ)) w := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.log z⁻¹ * (k : ℂ)⁻¹) w :=
      hlog.mul analyticAt_const
    simpa only [div_eq_mul_inv] using h1
  exact hmul.cexp

private lemma log_inv_sub_log_inv_eq_log_div {w₁ w₂ : ℂ}
    (h1a : 0 < w₁.arg) (h1b : w₁.arg < Real.pi / 2)
    (h2a : 0 < w₂.arg) (h2b : w₂.arg < Real.pi / 2) :
    Complex.log w₁⁻¹ - Complex.log w₂⁻¹ = Complex.log (w₂ / w₁) := by
  have hw1 : w₁ ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at h1a; exact lt_irrefl 0 h1a
  have hw2 : w₂ ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at h2a; exact lt_irrefl 0 h2a
  have harg_inv1 : (w₁⁻¹).arg = -w₁.arg := by
    rw [Complex.arg_inv]
    have hne : w₁.arg ≠ Real.pi := ne_of_lt (h1b.trans (by linarith [Real.pi_pos]))
    simp [hne]
  have harg_inv2 : (w₂⁻¹).arg = -w₂.arg := by
    rw [Complex.arg_inv]
    have hne : w₂.arg ≠ Real.pi := ne_of_lt (h2b.trans (by linarith [Real.pi_pos]))
    simp [hne]
  have him_gt : -Real.pi < (Complex.log w₁⁻¹ - Complex.log w₂⁻¹).im := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im, harg_inv1, harg_inv2]
    linarith
  have him_le : (Complex.log w₁⁻¹ - Complex.log w₂⁻¹).im ≤ Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im, harg_inv1, harg_inv2]
    linarith
  have hexp : Complex.exp (Complex.log w₁⁻¹ - Complex.log w₂⁻¹) = w₂ / w₁ := by
    rw [Complex.exp_sub, Complex.exp_log (inv_ne_zero hw1), Complex.exp_log (inv_ne_zero hw2),
      inv_div_inv]
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma norm_invRoot_lt_of_pow_lt {k : ℕ} (hk : k ≠ 0) {η : ℝ} (hη : 0 < η) {x : ℂ}
    (hx : (4 / η) ^ k < ‖x‖) (hx0 : x ≠ 0) : ‖invRoot k x‖ < η / 2 := by
  have hxpow : ‖invRoot k x‖ ^ k < (η / 2) ^ k := by
    rw [← norm_pow, invRoot_pow hk hx0, norm_inv]
    have h1 : ‖x‖⁻¹ < ((4 / η) ^ k)⁻¹ := inv_strictAnti₀ (by positivity) hx
    have h2 : ((4 / η) ^ k)⁻¹ = (η / 4) ^ k := by rw [← inv_pow, inv_div]
    exact h1.trans (h2 ▸ pow_lt_pow_left₀ (by linarith) (by positivity) hk)
  by_contra hge
  push Not at hge
  linarith [pow_le_pow_left₀ (by positivity) hge k]

private lemma norm_proj_ratio_sub_lt {m : ℕ} {c : Fin (m + 1) → ℂ} {ε radius C_c η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hCc : 0 < C_c) {z w : Fin (m + 1) → ℂ}
    (hz : z ∈ projPolydisk (Fin.last m) c ε) (hzw : z + w ∈ projPolydisk (Fin.last m) c ε)
    (hw : ‖w‖ ≤ radius) (hnorm_z : ‖z‖ ≤ C_c * ‖z (Fin.last m)‖)
    (hzw_ge : ‖z (Fin.last m)‖ / 2 ≤ ‖(z + w) (Fin.last m)‖)
    (hMa : 2 * radius * (1 + C_c) / η < ‖z (Fin.last m)‖) :
    dist (fun j : Fin m ↦ (z + w) j.castSucc / (z + w) (Fin.last m))
      (fun j : Fin m ↦ z j.castSucc / z (Fin.last m)) < η := by
  have hz_ne : z (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz
  have hzw_ne : (z + w) (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hzw
  have hzpos : 0 < ‖z (Fin.last m)‖ := norm_pos_iff.mpr hz_ne
  rw [dist_eq_norm, pi_norm_lt_iff hη]
  intro j
  have hdiff : (z + w) j.castSucc / (z + w) (Fin.last m) - z j.castSucc / z (Fin.last m) =
      (w j.castSucc * z (Fin.last m) - z j.castSucc * w (Fin.last m)) /
        ((z + w) (Fin.last m) * z (Fin.last m)) := by
    have hne1 : z (Fin.last m) + w (Fin.last m) ≠ 0 := hzw_ne
    simp only [Pi.add_apply]; field_simp [hne1, hz_ne]; ring
  rw [Pi.sub_apply, hdiff, norm_div, norm_mul,
    div_lt_iff₀ (mul_pos (norm_pos_iff.mpr hzw_ne) hzpos)]
  have hwj : ‖w j.castSucc‖ ≤ radius := (norm_le_pi_norm w j.castSucc).trans hw
  have hwl : ‖w (Fin.last m)‖ ≤ radius := (norm_le_pi_norm w (Fin.last m)).trans hw
  have hzj : ‖z j.castSucc‖ ≤ C_c * ‖z (Fin.last m)‖ :=
    (norm_le_pi_norm z j.castSucc).trans hnorm_z
  have hnum_le : ‖w j.castSucc * z (Fin.last m) - z j.castSucc * w (Fin.last m)‖ ≤
      radius * (1 + C_c) * ‖z (Fin.last m)‖ := by
    calc ‖w j.castSucc * z (Fin.last m) - z j.castSucc * w (Fin.last m)‖
        ≤ ‖w j.castSucc‖ * ‖z (Fin.last m)‖ + ‖z j.castSucc‖ * ‖w (Fin.last m)‖ := by
          simpa only [norm_mul] using norm_sub_le (w j.castSucc * z (Fin.last m))
            (z j.castSucc * w (Fin.last m))
      _ ≤ radius * ‖z (Fin.last m)‖ + (C_c * ‖z (Fin.last m)‖) * radius := by gcongr
      _ = radius * (1 + C_c) * ‖z (Fin.last m)‖ := by ring
  have hkey : 2 * radius * (1 + C_c) < η * ‖z (Fin.last m)‖ := by
    linarith [(div_lt_iff₀ hη).mp hMa]
  have hden_ge : ‖z (Fin.last m)‖ / 2 * ‖z (Fin.last m)‖ ≤
      ‖(z + w) (Fin.last m)‖ * ‖z (Fin.last m)‖ :=
    mul_le_mul_of_nonneg_right hzw_ge (norm_nonneg _)
  calc ‖w j.castSucc * z (Fin.last m) - z j.castSucc * w (Fin.last m)‖
      ≤ radius * (1 + C_c) * ‖z (Fin.last m)‖ := hnum_le
    _ < η * (‖z (Fin.last m)‖ / 2 * ‖z (Fin.last m)‖) := by nlinarith
    _ ≤ η * (‖(z + w) (Fin.last m)‖ * ‖z (Fin.last m)‖) :=
        mul_le_mul_of_nonneg_left hden_ge hη.le

private lemma norm_laurent_perturbation_lt_quarter {s₁ s₂ v₁ v₂ : ℂ} {p : ℤ} {δ_v : ℝ}
    (hs₂ : s₂ ≠ 0) (hδv : 0 < δ_v) (hv₂ : δ_v ≤ ‖v₂‖)
    (hv_diff : ‖v₁ - v₂‖ < δ_v / 16) (hpow_diff : ‖(s₁ / s₂) ^ p - 1‖ < 1 / 16) :
    ‖s₁ ^ p * v₁ - s₂ ^ p * v₂‖ < ‖s₂ ^ p * v₂‖ / 4 := by
  have hs₂p_pos : 0 < ‖s₂ ^ p‖ := norm_pos_iff.mpr (zpow_ne_zero p hs₂)
  have hA_eq : s₁ ^ p * v₁ - s₂ ^ p * v₂ =
      s₂ ^ p * (((s₁ / s₂) ^ p - 1) * v₁ + (v₁ - v₂)) := by
    rw [mul_add, ← mul_assoc, mul_sub, mul_one, ← mul_zpow, mul_div_cancel₀ _ hs₂]; ring
  have hv₁_le : ‖v₁‖ ≤ (17 / 16 : ℝ) * ‖v₂‖ := by
    have htri : ‖v₁‖ ≤ ‖v₁ - v₂‖ + ‖v₂‖ := by simpa using norm_add_le (v₁ - v₂) v₂
    linarith
  rw [hA_eq, norm_mul, norm_mul]
  have hbracket : ‖((s₁ / s₂) ^ p - 1) * v₁ + (v₁ - v₂)‖ < ‖v₂‖ / 4 := by
    calc ‖((s₁ / s₂) ^ p - 1) * v₁ + (v₁ - v₂)‖
        ≤ ‖(s₁ / s₂) ^ p - 1‖ * ‖v₁‖ + ‖v₁ - v₂‖ := by
          simpa only [norm_mul] using norm_add_le (((s₁ / s₂) ^ p - 1) * v₁) (v₁ - v₂)
      _ ≤ (1 / 16 : ℝ) * ((17 / 16 : ℝ) * ‖v₂‖) + δ_v / 16 := by gcongr
      _ < ‖v₂‖ / 4 := by nlinarith
  calc ‖s₂ ^ p‖ * ‖((s₁ / s₂) ^ p - 1) * v₁ + (v₁ - v₂)‖
      < ‖s₂ ^ p‖ * (‖v₂‖ / 4) := mul_lt_mul_of_pos_left hbracket hs₂p_pos
    _ = ‖s₂ ^ p‖ * ‖v₂‖ / 4 := by ring

/-- **Uniform relative-variation bound** for any Laurent branch
`A(z) = invRoot k (z_last) ^ p * v(z' / z_last, invRoot k (z_last))` where `v` is continuous and
nowhere zero on the compact polydisk `closedBall c' ε ×ˢ closedBall 0 r_s`. -/
theorem norm_laurentBranch_add_sub_lt_quarter {m : ℕ} {k : ℕ} (hk : k ≠ 0) {p : ℤ}
    {c : Fin (m + 1) → ℂ} {ε r_s : ℝ} (hε : 0 < ε) (hrs : 0 < r_s)
    {v : (Fin m → ℂ) × ℂ → ℂ}
    (hv_cont : ContinuousOn v (closedBall (fun j : Fin m ↦ c j.castSucc) ε ×ˢ closedBall 0 r_s))
    (hv_ne : ∀ b ∈ closedBall (fun j : Fin m ↦ c j.castSucc) ε ×ˢ closedBall 0 r_s, v b ≠ 0)
    (hfit : (1 / ε) ^ (-(1 / (k : ℝ))) ≤ r_s) :
    let A : (Fin (m + 1) → ℂ) → ℂ := fun z ↦
      invRoot k (z (Fin.last m)) ^ p *
        v (fun j : Fin m ↦ z j.castSucc / z (Fin.last m), invRoot k (z (Fin.last m)))
    ∀ radius > 0, ∃ N > 0,
      ∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2), N < ‖z‖ →
        ∀ w : Fin (m + 1) → ℂ, ‖w‖ ≤ radius →
          z + w ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2) →
            ‖A (z + w) - A z‖ < ‖A z‖ / 4 := by
  intro A radius hrad
  set c' : Fin m → ℂ := fun j ↦ c j.castSucc
  set Kset : Set ((Fin m → ℂ) × ℂ) := closedBall c' ε ×ˢ closedBall 0 r_s
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall c' ε).prod (isCompact_closedBall 0 r_s)
  have hK_ne : Kset.Nonempty := ⟨(c', 0), mem_closedBall_self hε.le, mem_closedBall_self hrs.le⟩
  obtain ⟨b₀, hb₀, hb₀_min⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_norm.comp_continuousOn hv_cont)
  set δ_v : ℝ := ‖v b₀‖
  have hδv_pos : 0 < δ_v := norm_pos_iff.mpr (hv_ne b₀ hb₀)
  obtain ⟨η_u, hηu_pos, hηu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hv_cont) (δ_v / 16) (by positivity)
  have hpow_cont :
      ContinuousAt (fun u : ℂ ↦ Complex.exp ((p : ℂ) * Complex.log u / (k : ℂ))) 1 :=
    Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul (analyticAt_clog Complex.one_mem_slitPlane).continuousAt).div_const
        (k : ℂ))
  obtain ⟨ρ_1, hρ1_pos, hρ1⟩ := Metric.continuousAt_iff.mp hpow_cont (1 / 16) (by norm_num)
  let C_c : ℝ := 1 + ε + ∑ j : Fin (m + 1), ‖c j‖
  have hCc_pos : 0 < C_c := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (m + 1)) _ ↦ norm_nonneg (c j)]
  have hnorm_z_le : ∀ z ∈ projPolydisk (Fin.last m) c ε, ‖z‖ ≤ C_c * ‖z (Fin.last m)‖ := fun z hz ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hCc_pos.le (norm_nonneg _))).mpr fun j ↦
      (norm_coord_lt_of_mem_projPolydisk hε hz j).le.trans
        (mul_le_mul_of_nonneg_right (by
          have := Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i)) (Finset.mem_univ j)
          dsimp only [C_c]; linarith) (norm_nonneg _))
  let M_a : ℝ := 2 * radius * (1 + C_c) / η_u + 2 * radius
  let M_b : ℝ := 2 * (4 / η_u) ^ k
  let M_c : ℝ := 2 * radius / ρ_1 + 2 * radius
  let M_last : ℝ := max (max M_a M_b) (max M_c (2 * radius + 1))
  have hMlast_pos : 0 < M_last :=
    lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_c * M_last, by positivity, fun z hz hznorm w hw hzw ↦ ?_⟩
  have hz_last_gt : M_last < ‖z (Fin.last m)‖ := by nlinarith [hnorm_z_le z hz.1]
  have hz_last_ne : z (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz.1
  have hzw_last_ne : (z + w) (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hzw.1
  have hw_last_le : ‖w (Fin.last m)‖ ≤ radius := (norm_le_pi_norm w (Fin.last m)).trans hw
  have hz_last_gt_2r : 2 * radius < ‖z (Fin.last m)‖ := by
    have : 2 * radius + 1 ≤ M_last := (le_max_right _ _).trans (le_max_right _ _); linarith
  have hzw_last_ge : ‖z (Fin.last m)‖ / 2 ≤ ‖(z + w) (Fin.last m)‖ := by
    have htri : ‖z (Fin.last m)‖ ≤ ‖(z + w) (Fin.last m)‖ + ‖w (Fin.last m)‖ := by
      simpa only [Pi.add_apply, add_neg_cancel_right, norm_neg] using
        norm_add_le ((z + w) (Fin.last m)) (-w (Fin.last m))
    linarith
  let u₁ : Fin m → ℂ := fun j ↦ (z + w) j.castSucc / (z + w) (Fin.last m)
  let u₂ : Fin m → ℂ := fun j ↦ z j.castSucc / z (Fin.last m)
  let s₁ : ℂ := invRoot k ((z + w) (Fin.last m))
  let s₂ : ℂ := invRoot k (z (Fin.last m))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hmem_K : ∀ y ∈ projPolydisk (Fin.last m) c ε,
      ((fun j : Fin m ↦ y j.castSucc / y (Fin.last m)), invRoot k (y (Fin.last m))) ∈ Kset :=
    fun y hy ↦ ⟨(Metric.mem_closedBall.mpr <| by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]; exact fun j ↦ (hy.2 j.castSucc).le),
      Metric.mem_closedBall.mpr <| by
        rw [dist_zero_right, norm_invRoot (coord_ne_zero_of_mem_projPolydisk hε hy)]
        exact (Real.rpow_le_rpow_of_nonpos (by positivity) hy.1.le
          (by linarith [div_pos zero_lt_one hk_pos])).trans hfit⟩
  have hdist_u : dist u₁ u₂ < η_u :=
    norm_proj_ratio_sub_lt hε hηu_pos hCc_pos hz.1 hzw.1 hw (hnorm_z_le z hz.1) hzw_last_ge <| by
      have hMa : M_a < ‖z (Fin.last m)‖ :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hz_last_gt
      dsimp only [M_a] at hMa; linarith
  have hdist_s : dist s₁ s₂ < η_u := by
    have hMb : M_b < ‖z (Fin.last m)‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz_last_gt
    have hs1_lt : ‖s₁‖ < η_u / 2 :=
      norm_invRoot_lt_of_pow_lt hk hηu_pos (by dsimp only [M_b] at hMb; linarith) hzw_last_ne
    have hs2_lt : ‖s₂‖ < η_u / 2 :=
      norm_invRoot_lt_of_pow_lt hk hηu_pos (by
        have : 0 < (4 / η_u) ^ k := by positivity
        dsimp only [M_b] at hMb; linarith) hz_last_ne
    rw [dist_eq_norm]
    exact (norm_sub_le s₁ s₂).trans_lt (by linarith)
  have hv_diff : ‖v (u₁, s₁) - v (u₂, s₂)‖ < δ_v / 16 := by
    simpa [dist_eq_norm] using hηu (u₁, s₁) (hmem_K _ hzw.1) (u₂, s₂) (hmem_K _ hz.1)
      (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdist_u, hdist_s⟩)
  have hs_ratio : (s₁ / s₂) ^ p =
      Complex.exp ((p : ℂ) * Complex.log (z (Fin.last m) / (z + w) (Fin.last m)) / (k : ℂ)) := by
    dsimp only [s₁, s₂, invRoot]
    rw [← Complex.exp_sub, ← Complex.exp_int_mul, ← sub_div,
      log_inv_sub_log_inv_eq_log_div hzw.2.1 hzw.2.2 hz.2.1 hz.2.2]
    congr 1; ring
  have hu_close : ‖z (Fin.last m) / (z + w) (Fin.last m) - 1‖ < ρ_1 := by
    have hsub : z (Fin.last m) / (z + w) (Fin.last m) - 1 =
      -w (Fin.last m) / (z + w) (Fin.last m) := by
      have hne1 : z (Fin.last m) + w (Fin.last m) ≠ 0 := hzw_last_ne
      simp only [Pi.add_apply]; field_simp [hne1]; ring
    rw [hsub, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hzw_last_ne)]
    have hMc : M_c < ‖z (Fin.last m)‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz_last_gt
    have hkey : 2 * radius < ρ_1 * ‖z (Fin.last m)‖ := by
      linarith [(div_lt_iff₀ hρ1_pos).mp (show 2 * radius / ρ_1 < ‖z (Fin.last m)‖ by
        dsimp only [M_c] at hMc; linarith)]
    nlinarith
  have hpow_diff : ‖(s₁ / s₂) ^ p - 1‖ < 1 / 16 := by
    rw [hs_ratio]
    simpa [dist_eq_norm] using hρ1 (by simpa [dist_eq_norm] using hu_close)
  exact norm_laurent_perturbation_lt_quarter (invRoot_ne_zero k _) hδv_pos
    (hb₀_min (hmem_K _ hz.1)) hv_diff hpow_diff

/-- **Direct continuous-nonvanishing Lemma 4.3 bound** (`p = 0, k = 1`) on an arbitrary projective
polydisk `projPolydisk ℓ c ε`: if `A(z) = v(z / z_ℓ, z_ℓ⁻¹)` where `v` is continuous and
nowhere zero on the compact closed polydisk `closedBall c ε ×ˢ closedBall 0 ε`, then for every
`radius > 0` there exists `N > 0` such that `‖A(z + w) - A(z)‖ < ‖A(z)‖ / 4` whenever
`z, z + w ∈ projPolydisk ℓ c ε`, `N < ‖z‖`, and `‖w‖ ≤ radius`. -/
theorem norm_projContinuous_add_sub_lt_quarter {n : ℕ} (ℓ : Fin n) {c : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {v : (Fin n → ℂ) × ℂ → ℂ}
    (hv_cont : ContinuousOn v (closedBall c ε ×ˢ closedBall 0 ε))
    (hv_ne : ∀ b ∈ closedBall c ε ×ˢ closedBall 0 ε, v b ≠ 0) :
    let A : (Fin n → ℂ) → ℂ := fun z ↦ v (fun k : Fin n ↦ z k / z ℓ, (z ℓ)⁻¹)
    ∀ radius > 0, ∃ N > 0,
      ∀ z ∈ projPolydisk ℓ c ε, N < ‖z‖ →
        ∀ w : Fin n → ℂ, ‖w‖ ≤ radius →
          z + w ∈ projPolydisk ℓ c ε →
            ‖A (z + w) - A z‖ < ‖A z‖ / 4 := by
  intro A radius hrad
  set Kset : Set ((Fin n → ℂ) × ℂ) := closedBall c ε ×ˢ closedBall 0 ε
  have hK_compact : IsCompact Kset := (isCompact_closedBall c ε).prod (isCompact_closedBall 0 ε)
  have hK_ne : Kset.Nonempty := ⟨(c, 0), mem_closedBall_self hε.le, mem_closedBall_self hε.le⟩
  obtain ⟨b₀, hb₀, hb₀_min⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_norm.comp_continuousOn hv_cont)
  set δ_v : ℝ := ‖v b₀‖
  have hδv_pos : 0 < δ_v := norm_pos_iff.mpr (hv_ne b₀ hb₀)
  obtain ⟨η_u, hηu_pos, hηu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hv_cont) (δ_v / 4) (by positivity)
  let C_c : ℝ := 1 + ε + ∑ j : Fin n, ‖c j‖
  have hCc_pos : 0 < C_c := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦ norm_nonneg (c j)]
  have hnorm_z_le : ∀ z ∈ projPolydisk ℓ c ε, ‖z‖ ≤ C_c * ‖z ℓ‖ := fun z hz ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hCc_pos.le (norm_nonneg _))).mpr fun j ↦
      (norm_coord_lt_of_mem_projPolydisk hε hz j).le.trans
        (mul_le_mul_of_nonneg_right (by
          have := Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i)) (Finset.mem_univ j)
          dsimp only [C_c]; linarith) (norm_nonneg _))
  let M_u : ℝ := 2 * radius * (1 + C_c) / η_u + 2 * radius
  let M_t : ℝ := max (2 * radius / η_u + 1) (2 * radius + 1)
  let M_ℓ : ℝ := max M_u M_t
  have hMℓ_pos : 0 < M_ℓ :=
    lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_c * M_ℓ, by positivity, fun z hz hznorm w hw hzw ↦ ?_⟩
  have hz_ℓ_gt : M_ℓ < ‖z ℓ‖ := by nlinarith [hnorm_z_le z hz]
  have hz_ℓ_ne : z ℓ ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hz
  have hzw_ℓ_ne : (z + w) ℓ ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε hzw
  have hz_ℓ_gt_2r : 2 * radius < ‖z ℓ‖ := by
    have : 2 * radius + 1 ≤ M_ℓ := (le_max_right _ _).trans (le_max_right _ _); linarith
  have hw_ℓ_le : ‖w ℓ‖ ≤ radius := (norm_le_pi_norm w ℓ).trans hw
  have hzw_ℓ_ge : ‖z ℓ‖ / 2 ≤ ‖(z + w) ℓ‖ := by
    have htri : ‖z ℓ‖ ≤ ‖(z + w) ℓ‖ + ‖w ℓ‖ := by
      simpa only [Pi.add_apply, add_neg_cancel_right, norm_neg] using
        norm_add_le ((z + w) ℓ) (-w ℓ)
    linarith
  have hmem_K : ∀ y ∈ projPolydisk ℓ c ε, (fun k : Fin n ↦ y k / y ℓ, (y ℓ)⁻¹) ∈ Kset := by
    intro y hy
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]
      exact fun k ↦ (hy.2 k).le
    · rw [dist_zero_right, norm_inv]
      have hypos : 0 < ‖y ℓ‖ := norm_pos_iff.mpr (coord_ne_zero_of_mem_projPolydisk hε hy)
      have h1 : 1 < ‖y ℓ‖ * ε := by
        have h := (div_lt_iff₀ hε).mp hy.1
        linarith [mul_comm ε ‖y ℓ‖]
      exact (inv_le_iff_one_le_mul₀' hypos).mpr h1.le
  have hdist_u :
      dist (fun k : Fin n ↦ (z + w) k / (z + w) ℓ) (fun k : Fin n ↦ z k / z ℓ) < η_u := by
    rw [dist_eq_norm, pi_norm_lt_iff hηu_pos]
    intro k
    have hsub : (z + w) k / (z + w) ℓ - z k / z ℓ =
        (w k * z ℓ - z k * w ℓ) / ((z + w) ℓ * z ℓ) := by
      have hzw_ne' : z ℓ + w ℓ ≠ 0 := hzw_ℓ_ne
      simp only [Pi.add_apply]; field_simp [hzw_ne', hz_ℓ_ne]; ring
    rw [Pi.sub_apply, hsub, norm_div, norm_mul]
    have hnum : ‖w k * z ℓ - z k * w ℓ‖ ≤ radius * (1 + C_c) * ‖z ℓ‖ := by
      calc ‖w k * z ℓ - z k * w ℓ‖
          ≤ ‖w k * z ℓ‖ + ‖z k * w ℓ‖ := norm_sub_le _ _
        _ = ‖w k‖ * ‖z ℓ‖ + ‖z k‖ * ‖w ℓ‖ := by rw [norm_mul, norm_mul]
        _ ≤ radius * ‖z ℓ‖ + (C_c * ‖z ℓ‖) * radius := by
            gcongr
            · exact (norm_le_pi_norm w k).trans hw
            · exact (norm_le_pi_norm z k).trans (hnorm_z_le z hz)
        _ = radius * (1 + C_c) * ‖z ℓ‖ := by ring
    have hden_pos : 0 < ‖(z + w) ℓ‖ * ‖z ℓ‖ :=
      mul_pos (norm_pos_iff.mpr hzw_ℓ_ne) (norm_pos_iff.mpr hz_ℓ_ne)
    rw [div_lt_iff₀ hden_pos]
    have hMu : M_u < ‖z ℓ‖ := lt_of_le_of_lt (le_max_left _ _) hz_ℓ_gt
    have hkey : 2 * radius * (1 + C_c) < η_u * ‖z ℓ‖ := by
      have h1 : 2 * radius * (1 + C_c) / η_u < ‖z ℓ‖ := by dsimp only [M_u] at hMu; linarith
      linarith [(div_lt_iff₀ hηu_pos).mp h1]
    have hz_pos : 0 < ‖z ℓ‖ := norm_pos_iff.mpr hz_ℓ_ne
    have hstep1 : radius * (1 + C_c) * ‖z ℓ‖ < η_u * (‖z ℓ‖ / 2) * ‖z ℓ‖ := by nlinarith
    have hstep2 : η_u * (‖z ℓ‖ / 2) * ‖z ℓ‖ ≤ η_u * (‖(z + w) ℓ‖ * ‖z ℓ‖) := by
      have : ‖z ℓ‖ / 2 * ‖z ℓ‖ ≤ ‖(z + w) ℓ‖ * ‖z ℓ‖ := by gcongr
      nlinarith
    linarith
  have hdist_t : dist ((z + w) ℓ)⁻¹ (z ℓ)⁻¹ < η_u := by
    rw [dist_eq_norm]
    have hsub : ((z + w) ℓ)⁻¹ - (z ℓ)⁻¹ = -w ℓ / ((z + w) ℓ * z ℓ) := by
      have hzw_ne' : z ℓ + w ℓ ≠ 0 := hzw_ℓ_ne
      simp only [Pi.add_apply]; field_simp [hzw_ne', hz_ℓ_ne]; ring
    rw [hsub, norm_div, norm_neg, norm_mul]
    have hden_pos : 0 < ‖(z + w) ℓ‖ * ‖z ℓ‖ :=
      mul_pos (norm_pos_iff.mpr hzw_ℓ_ne) (norm_pos_iff.mpr hz_ℓ_ne)
    rw [div_lt_iff₀ hden_pos]
    have hMt1 : 2 * radius / η_u + 1 ≤ M_ℓ := (le_max_left _ _).trans (le_max_right _ _)
    have hz1 : 1 < ‖z ℓ‖ := by
      have : 0 < 2 * radius / η_u := by positivity
      linarith
    have hkey : 2 * radius < η_u * ‖z ℓ‖ := by
      have h1 : 2 * radius / η_u < ‖z ℓ‖ := by linarith
      linarith [(div_lt_iff₀ hηu_pos).mp h1]
    have hzw_gt : ‖z ℓ‖ / 2 * ‖z ℓ‖ ≤ ‖(z + w) ℓ‖ * ‖z ℓ‖ := by gcongr
    nlinarith
  have hdiff : ‖A (z + w) - A z‖ < δ_v / 4 := by
    simpa [A, dist_eq_norm] using hηu
      (fun k : Fin n ↦ (z + w) k / (z + w) ℓ, ((z + w) ℓ)⁻¹) (hmem_K _ hzw)
      (fun k : Fin n ↦ z k / z ℓ, (z ℓ)⁻¹) (hmem_K _ hz)
      (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdist_u, hdist_t⟩)
  have hmin : δ_v ≤ ‖A z‖ := hb₀_min (hmem_K z hz)
  linarith

/-- **Direct continuous-nonvanishing Lemma 4.3 bound** (`p = 0, k = 1`) on an arbitrary sector
polydisk `sectorPolydisk ℓ c ε θ η`. -/
theorem norm_sectorContinuous_add_sub_lt_quarter {n : ℕ} (ℓ : Fin n) {c : Fin n → ℂ} {ε θ η : ℝ}
    (hε : 0 < ε) {v : (Fin n → ℂ) × ℂ → ℂ}
    (hv_cont : ContinuousOn v (closedBall c ε ×ˢ closedBall 0 ε))
    (hv_ne : ∀ b ∈ closedBall c ε ×ˢ closedBall 0 ε, v b ≠ 0) :
    let A : (Fin n → ℂ) → ℂ := fun z ↦ v (fun k : Fin n ↦ z k / z ℓ, (z ℓ)⁻¹)
    ∀ radius > 0, ∃ N > 0,
      ∀ z ∈ sectorPolydisk ℓ c ε θ η, N < ‖z‖ →
        ∀ w : Fin n → ℂ, ‖w‖ ≤ radius →
          z + w ∈ sectorPolydisk ℓ c ε θ η →
            ‖A (z + w) - A z‖ < ‖A z‖ / 4 := by
  intro A radius hrad
  obtain ⟨N, hN_pos, hN⟩ := norm_projContinuous_add_sub_lt_quarter ℓ hε hv_cont hv_ne radius hrad
  exact ⟨N, hN_pos, fun z hz hzn w hw hzw ↦ hN z hz.1 hzn w hw hzw.1⟩

/-- **Counterexample to unguarded Lemma 4.3** (`\label{lem:ineqalgfunc}`, `transAMS.tex`,
lines 1036–1044): the non-constant rational (hence algebraic) function
`A(z₀, z₁) = z₀ / z₁ - 1` extends continuously to the closed projective polydisk
`closedBall ![1, 1] (1 / 4) ×ˢ closedBall 0 (1 / 4)` via `v(u, t) = u 0 - 1`, yet vanishes along
`z₀ = z₁` inside `sectorPolydisk 1 ![1, 1] (1 / 4) 0 (π / 2)`, so for every `N : ℝ` there exist
`z, z + w ∈ sectorPolydisk 1 ![1, 1] (1 / 4) 0 (π / 2)` with `N < ‖z‖` and `‖w‖ ≤ 1` violating
`‖A(z + w) - A(z)‖ < ‖A(z)‖ / 4`. -/
theorem exists_counterexample_ineqalgfunc_vanishing :
    let c : Fin 2 → ℂ := ![1, 1]
    let ε : ℝ := 1 / 4
    let S : Set (Fin 2 → ℂ) := sectorPolydisk 1 c ε 0 (Real.pi / 2)
    let A : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0 / z 1 - 1
    let v : (Fin 2 → ℂ) × ℂ → ℂ := fun b ↦ b.1 0 - 1
    let P : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X 1 * MvPolynomial.X 2 - (MvPolynomial.X 0 - MvPolynomial.X 1)
    P ≠ 0 ∧
    (∀ z ∈ S, MvPolynomial.eval ![z 0, z 1, A z] P = 0) ∧
    (∃ z₁ ∈ S, ∃ z₂ ∈ S, A z₁ ≠ A z₂) ∧
    ContinuousOn v (closedBall c ε ×ˢ closedBall 0 ε) ∧
    (∀ z ∈ projPolydisk 1 c ε, A z = v (fun k : Fin 2 ↦ z k / z 1, (z 1)⁻¹)) ∧
    (∀ N : ℝ, ∃ z ∈ S, N < ‖z‖ ∧ ∃ w : Fin 2 → ℂ, ‖w‖ ≤ 1 ∧ z + w ∈ S ∧
      ¬ (‖A (z + w) - A z‖ < ‖A z‖ / 4)) := by
  intro c ε S A v P
  have hmem_diag : ∀ R : ℝ, 10 ≤ R →
      let z : Fin 2 → ℂ := ![(R : ℂ) + (R : ℂ) * Complex.I, (R : ℂ) + (R : ℂ) * Complex.I]
      z ∈ S ∧ R < ‖z‖ := by
    intro R hR z
    set ζ : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    have hRpos : 0 < R := by linarith
    have hζ_re : ζ.re = R := by simp [ζ]
    have hζ_im : ζ.im = R := by simp [ζ]
    have hζ_norm_gt : R < ‖ζ‖ := by
      have hsq : R ^ 2 < ‖ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hζ_re, hζ_im]; nlinarith
      nlinarith [norm_nonneg ζ]
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hRpos.trans hζ_norm_gt)
    have harg_pos : 0 < ζ.arg := by
      by_contra hle; push Not at hle
      have hsin_pos : 0 < Real.sin ζ.arg := by
        rw [Complex.sin_arg, hζ_im]
        exact div_pos hRpos (norm_pos_iff.mpr hζ_ne)
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg ζ).le]
    have harg_lt : ζ.arg < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
    refine ⟨⟨⟨?_, ?_⟩, harg_pos, harg_lt⟩, ?_⟩
    · change 1 / (1 / 4 : ℝ) < ‖ζ‖; linarith
    · intro k; fin_cases k <;> simp [z, c, ε, ζ, div_self hζ_ne]
    · exact hζ_norm_gt.trans_le (norm_le_pi_norm z 1)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 1, 1]) h0
    simp [P] at hev
  have hP_eval : ∀ z ∈ S, MvPolynomial.eval ![z 0, z 1, A z] P = 0 := by
    intro z hz
    have hz1_ne : z 1 ≠ 0 := coord_ne_zero_of_mem_projPolydisk (by norm_num : (0 : ℝ) < ε) hz.1
    simp [P, A]
    field_simp [hz1_ne]
    ring
  have hstep : ∀ R : ℝ, 10 ≤ R →
      let z : Fin 2 → ℂ := ![(R : ℂ) + (R : ℂ) * Complex.I, (R : ℂ) + (R : ℂ) * Complex.I]
      let w : Fin 2 → ℂ := ![1, 0]
      z ∈ S ∧ R < ‖z‖ ∧ ‖w‖ ≤ 1 ∧ z + w ∈ S ∧ A z = 0 ∧ A (z + w) ≠ 0 := by
    intro R hR z w
    obtain ⟨hzS, hzR⟩ := hmem_diag R hR
    set ζ : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    have hRpos : 0 < R := by linarith
    have hζ_norm_gt : R < ‖ζ‖ := by
      have hsq : R ^ 2 < ‖ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [ζ]; nlinarith
      nlinarith [norm_nonneg ζ]
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hRpos.trans hζ_norm_gt)
    have hw_norm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      fin_cases k <;> simp [w]
    have hzw0 : (z + w) 0 = ζ + 1 := by simp [z, w, ζ]
    have hzw1 : (z + w) 1 = ζ := by simp [z, w, ζ]
    have hzwS : z + w ∈ S := by
      refine ⟨⟨?_, fun k ↦ ?_⟩, ?_, ?_⟩
      · rw [hzw1]; exact hzS.1.1
      · fin_cases k
        · change ‖(z + w) 0 / (z + w) 1 - 1‖ < 1 / 4
          rw [hzw0, hzw1]
          have heq : (ζ + 1) / ζ - 1 = 1 / ζ := by field_simp [hζ_ne]; ring
          rw [heq, norm_div, norm_one, div_lt_iff₀ (norm_pos_iff.mpr hζ_ne)]
          linarith
        · change ‖(z + w) 1 / (z + w) 1 - 1‖ < 1 / 4
          rw [hzw1, div_self hζ_ne, sub_self, norm_zero]; norm_num
      · rw [hzw1]; exact hzS.2.1
      · rw [hzw1]; exact hzS.2.2
    have hAz : A z = 0 := by
      change ζ / ζ - 1 = 0; rw [div_self hζ_ne, sub_self]
    have hAzw : A (z + w) ≠ 0 := by
      change (z + w) 0 / (z + w) 1 - 1 ≠ 0
      rw [hzw0, hzw1, show (ζ + 1) / ζ - 1 = 1 / ζ by field_simp [hζ_ne]; ring]
      exact one_div_ne_zero hζ_ne
    exact ⟨hzS, hzR, hw_norm, hzwS, hAz, hAzw⟩
  refine ⟨hP_ne, hP_eval, ?_, ?_, fun _ _ ↦ rfl, ?_⟩
  · obtain ⟨hzS, _, _, hzwS, hAz, hAzw⟩ := hstep 10 le_rfl
    exact ⟨_, hzS, _, hzwS, by rw [hAz]; exact hAzw.symm⟩
  · exact (((continuous_apply (0 : Fin 2)).comp continuous_fst).sub continuous_const).continuousOn
  · intro N
    obtain ⟨hzS, hzR, hw_norm, hzwS, hAz, _⟩ := hstep (max 10 (N + 1)) (le_max_left _ _)
    refine ⟨_, hzS, lt_of_le_of_lt (by linarith [le_max_right 10 (N + 1)]) hzR,
      ![1, 0], hw_norm, hzwS, ?_⟩
    rw [hAz, norm_zero, zero_div]
    exact not_lt_of_ge (norm_nonneg _)

/-- Coordinate evaluation on a finite product `ι → ℂ` is complex analytic. -/
lemma analyticAt_pi_coord {ι : Type*} [Fintype ι] (k : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun u : ι → ℂ ↦ u k) x :=
  (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := x))) k

/-- Finite sums of analytic functions are analytic. -/
lemma analyticAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun p ↦ ∑ i ∈ s, f i p) x := by
  have h := Finset.analyticAt_sum s hf
  have heq : (∑ i ∈ s, f i) = fun p ↦ ∑ i ∈ s, f i p := funext fun p ↦ Finset.sum_apply p s f
  rwa [heq] at h

/-- Finite products of analytic functions are analytic. -/
lemma analyticAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun p ↦ ∏ i ∈ s, f i p) x := by
  have h := Finset.analyticAt_prod s hf
  have heq : (∏ i ∈ s, f i) = fun p ↦ ∏ i ∈ s, f i p := funext fun p ↦ Finset.prod_apply p s f
  rwa [heq] at h

/-- Helper: given a nonzero polynomial `f : MvPolynomial (Fin (m + 1)) ℂ`, its homogenization
`P(u, t)` at infinity is entire analytic and satisfies `f(u / t, 1 / t) = t⁻¹ ^ deg * P(u, t)`. -/
lemma exists_homog_analytic_unit {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) ℂ) (hf : f ≠ 0) :
    ∃ (deg : ℕ) (P : MvPolynomial (Option (Fin m)) ℂ),
      (MvPolynomial.eval₂ (MvPolynomial.C : ℂ →+* MvPolynomial (Fin m) ℂ)
        (Option.elim' 0 MvPolynomial.X) P ≠ 0) ∧
      AnalyticOnNhd ℂ (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) P)
        Set.univ ∧
      ∀ (u : Fin m → ℂ) (t : ℂ), t ≠ 0 →
        MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) f =
          t⁻¹ ^ deg * MvPolynomial.eval (Option.elim' t u) P := by
  obtain ⟨deg, P, hP0, hPeq⟩ := exists_homog_poly_at_infinity f hf
  refine ⟨deg, P, hP0, ?_, hPeq⟩
  intro b _
  have hcoord : ∀ o : Option (Fin m),
      AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ ↦ Option.elim' p.2 p.1 o) b := by
    intro o
    cases o with
    | none => exact analyticAt_snd
    | some k => exact (analyticAt_pi_coord k b.1).comp analyticAt_fst
  have han := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) hcoord P
  simpa only [MvPolynomial.aeval_eq_eval] using han

/-- Analyticity of a scaled homogeneous polynomial composed with `invRoot k`. -/
lemma analyticAt_homog_pow {m k : ℕ} (P : MvPolynomial (Option (Fin m)) ℂ)
    (b : (Fin m → ℂ) × ℂ) :
    AnalyticAt ℂ
      (fun p : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' (p.2 ^ k) p.1) P) b := by
  have hcoord : ∀ o : Option (Fin m),
      AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ ↦ Option.elim' (p.2 ^ k) p.1 o) b := by
    intro o
    cases o with
    | none => exact analyticAt_snd.pow k
    | some j => exact (analyticAt_pi_coord j b.1).comp analyticAt_fst
  have han := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) hcoord P
  simpa only [MvPolynomial.aeval_eq_eval] using han

/-- Helper: given any polynomial `P : Polynomial (MvPolynomial (Fin (m + 1)) ℂ)` and an analytic
branch `r(u, s) = s ^ e * w(u, s)` with `w` analytic on `U ×ˢ ball 0 R`, clearing powers of `s`
yields an integer `L : ℕ` and an analytic function `G : (Fin m → ℂ) × ℂ → ℂ` on `U ×ˢ ball 0 R`
such that for `s ≠ 0`, `P(u / s^k, 1 / s^k, r(u, s)) = s ^ (-L : ℤ) * G(u, s)`. -/
lemma exists_poly_eval_laurent_numerator {m k : ℕ} {U : Set (Fin m → ℂ)} {R : ℝ}
    {r w : (Fin m → ℂ) × ℂ → ℂ} {e : ℤ}
    (hw : AnalyticOnNhd ℂ w (U ×ˢ ball 0 R))
    (hr : ∀ b ∈ U ×ˢ (ball 0 R \ {0}), r b = b.2 ^ e * w b)
    (P : Polynomial (MvPolynomial (Fin (m + 1)) ℂ)) :
    ∃ (L : ℕ) (G : (Fin m → ℂ) × ℂ → ℂ),
      AnalyticOnNhd ℂ G (U ×ˢ ball 0 R) ∧
      ∀ b ∈ U ×ˢ (ball 0 R \ {0}),
        Polynomial.eval (r b)
          (P.map (MvPolynomial.eval (Fin.lastCases (b.2 ^ k)⁻¹ (fun j ↦ b.1 j * (b.2 ^ k)⁻¹)))) =
          b.2 ^ (-(L : ℤ)) * G b := by
  classical
  let dP := P.natDegree
  let maxDeg : ℕ := P.support.sup fun i ↦ (P.coeff i).totalDegree
  let L : ℕ := k * maxDeg + dP * e.natAbs
  let term : ℕ → (Fin (m + 1) →₀ ℕ) → (Fin m → ℂ) × ℂ → ℂ := fun i d b ↦
    let E : ℕ := Int.toNat ((L : ℤ) - (k * (d.sum fun _ c ↦ c) : ℤ) + (i : ℤ) * e)
    (P.coeff i).coeff d * b.2 ^ E * (∏ j : Fin m, b.1 j ^ d j.castSucc) * w b ^ i
  let G : (Fin m → ℂ) × ℂ → ℂ := fun b ↦
    ∑ i ∈ P.support, ∑ d ∈ (P.coeff i).support, term i d b
  have hG_an : AnalyticOnNhd ℂ G (U ×ˢ ball 0 R) := by
    intro b hb
    refine analyticAt_finset_sum P.support fun i _ ↦
      analyticAt_finset_sum (P.coeff i).support fun d _ ↦ ?_
    have hprod : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ ↦ ∏ j : Fin m, p.1 j ^ d j.castSucc) b :=
      analyticAt_finset_prod Finset.univ fun j _ ↦
        ((analyticAt_pi_coord j b.1).comp analyticAt_fst).pow _
    exact ((analyticAt_const.mul (analyticAt_snd.pow _)).mul hprod).mul ((hw b hb).pow i)
  refine ⟨L, G, hG_an, fun b hb ↦ ?_⟩
  have hs0 : b.2 ≠ 0 := hb.2.2
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ dP := Polynomial.le_natDegree_of_mem_supp i hi
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : (d.sum fun _ c ↦ c) ≤ maxDeg :=
    (MvPolynomial.le_totalDegree hd).trans (Finset.le_sup (f := fun i ↦ (P.coeff i).totalDegree) hi)
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_pow, Finset.prod_mul_distrib]
  have hsum_d : (d.sum fun _ c ↦ c) = (∑ j : Fin m, d j.castSucc) + d (Fin.last m) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
  have hinv_prod : (∏ j : Fin m, ((b.2 ^ k)⁻¹) ^ d j.castSucc) * ((b.2 ^ k)⁻¹) ^ d (Fin.last m) =
      b.2 ^ (-((k * (d.sum fun _ c ↦ c) : ℕ) : ℤ)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← hsum_d, inv_pow, ← pow_mul, mul_comm k,
      zpow_neg, zpow_natCast]
  have hr_pow : r b ^ i = b.2 ^ ((i : ℤ) * e) * w b ^ i := by
    rw [hr b hb, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm e (i : ℤ)]
  have hE_nonneg : 0 ≤ (L : ℤ) - (k * (d.sum fun _ c ↦ c) : ℤ) + (i : ℤ) * e := by
    have h1 : (k * (d.sum fun _ c ↦ c) : ℤ) ≤ (k * maxDeg : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left k hd_le
    have h2 : -((dP : ℤ) * (e.natAbs : ℤ)) ≤ (i : ℤ) * e := by
      have habs : -(e.natAbs : ℤ) ≤ e := neg_le_of_neg_le (by
        have := Int.le_natAbs (a := -e)
        simpa using this)
      have hmul : (i : ℤ) * -(e.natAbs : ℤ) ≤ (i : ℤ) * e :=
        mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg i)
      have hile : (i : ℤ) * (e.natAbs : ℤ) ≤ (dP : ℤ) * (e.natAbs : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi_le) (Nat.cast_nonneg _)
      linarith
    have hL_cast : (L : ℤ) = (k * maxDeg : ℤ) + (dP : ℤ) * (e.natAbs : ℤ) := by
      dsimp only [L]; push_cast; ring
    linarith
  have hpow_comb : b.2 ^ (-(L : ℤ)) *
      b.2 ^ (Int.toNat ((L : ℤ) - (k * (d.sum fun _ c ↦ c) : ℤ) + (i : ℤ) * e)) =
      b.2 ^ (-((k * (d.sum fun _ c ↦ c) : ℕ) : ℤ)) * b.2 ^ ((i : ℤ) * e) := by
    rw [← zpow_natCast b.2, Int.toNat_of_nonneg hE_nonneg, ← zpow_add₀ hs0, ← zpow_add₀ hs0]
    congr 1
    push_cast
    ring
  dsimp only [term]
  calc (P.coeff i).coeff d *
          ((∏ j : Fin m, b.1 j ^ d j.castSucc) * (∏ j : Fin m, ((b.2 ^ k)⁻¹) ^ d j.castSucc) *
            ((b.2 ^ k)⁻¹) ^ d (Fin.last m)) * r b ^ i
      = (P.coeff i).coeff d * (∏ j : Fin m, b.1 j ^ d j.castSucc) *
          (((∏ j : Fin m, ((b.2 ^ k)⁻¹) ^ d j.castSucc) * ((b.2 ^ k)⁻¹) ^ d (Fin.last m)) *
            (b.2 ^ ((i : ℤ) * e) * w b ^ i)) := by rw [hr_pow]; ring
    _ = (P.coeff i).coeff d * (∏ j : Fin m, b.1 j ^ d j.castSucc) *
          (b.2 ^ (-((k * (d.sum fun _ c ↦ c) : ℕ) : ℤ)) * b.2 ^ ((i : ℤ) * e)) * w b ^ i := by
        rw [hinv_prod]; ring
    _ = (P.coeff i).coeff d * (∏ j : Fin m, b.1 j ^ d j.castSucc) *
          (b.2 ^ (-(L : ℤ)) *
            b.2 ^ Int.toNat ((L : ℤ) - (k * (d.sum fun _ c ↦ c) : ℤ) + (i : ℤ) * e)) *
          w b ^ i := by rw [hpow_comb]
    _ = b.2 ^ (-(L : ℤ)) *
          ((P.coeff i).coeff d *
            b.2 ^ Int.toNat ((L : ℤ) - (k * (d.sum fun _ c ↦ c) : ℤ) + (i : ℤ) * e) *
            (∏ j : Fin m, b.1 j ^ d j.castSucc) * w b ^ i) := by ring


end AnalyticBranches

end Papers.arxiv_2310_01658
