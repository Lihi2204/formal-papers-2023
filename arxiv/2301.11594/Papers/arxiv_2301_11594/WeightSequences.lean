/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weight Sequences, Associated Functions, and Abstract Weight Functions

Section 2 of Gerhard Schindl, *On Orlicz classes defined in terms of
associated weight functions* (`arXiv:2301.11594`, `Orlicz.tex`),
covering weight sequences, associated weight functions, and abstract weight classes.

## Main declarations

* `IsLCWeight`, `isLCWeight_iff_pos_logConvex_proper`,
  `isLCWeight_iff_weightQuot`, `isLCWeight_of_prod_quot`,
  `rpow_inv_le_weightQuot`, `rpow_inv_mono_of_isWeightSeq`:
  log-convex proper weight sequences ($\mathcal{LC}$) and quotient characterizations.
* `weightPow`, `weightMul`, `weightConv`,
  `isLCWeight_weightConv`, `quotCount_weightConv`,
  `assocWeight_weightConv`: sequence operations and Komatsu's Lemma 3.5.
* `WeightDom`, `WeightPreceq`, `QuotCong`,
  `quotCong_iff_inf_sup`, `QuotCong.expEquiv`: growth relations.
* `assocWeight_abs`, `assocWeight_continuousOn`,
  `assocWeight_eq_integral_quotCount`, `assocWeight_weightPow`,
  `weight_eq_sSup_Ici_zero`, `quotCount_cast_rightContinuous`,
  `quotCount_surjective_iff_strictMono`,
  `exists_strictMono_weightQuot_quotCong`: associated weight and counting calculus.
* `IsWeightFunOmega0`, `HasOmega1`, `HasOmega3`,
  `phiOfWeight`, `HasOmega4`, `IsWeightFunW0`,
  `assocWeight_phi_eq_integral`, `IsLCWeight.isWeightFunW0_assocWeight`:
  abstract weight classes $(\omega_0)$–$(\omega_4)$ and $\mathcal{W}_0$.

## Source correspondence

* `\label{weightsection}` / `\label{weightsequences}` / `\eqref{convolvesequ}` / `\mathcal{LC}`:
  `IsLCWeight`, `weightPow`, `weightMul`, `weightConv`, `WeightDom`, `WeightPreceq`, `QuotCong`.
* `\label{assofctsect}` / `\eqref{counting}` / `\eqref{intrepr}` / `\eqref{powersub}` /
  `\eqref{Prop32Komatsu}` / `Remark \ref{strictincrem}` / `\eqref{congrelation}`:
  associated weight and quotient counting results.
* `(\omega_0)`–`(\omega_4)` / `\mathcal{W}_0` / `\eqref{intreprvarphi}`:
  `IsWeightFunOmega0`, `HasOmega1`, `HasOmega3`, `HasOmega4`, `IsWeightFunW0`,
  `assocWeight_phi_eq_integral`, `IsLCWeight.isWeightFunW0_assocWeight`.

## Formalization Notes

None.
-/

open Filter Finset MeasureTheory Set Topology
open scoped Ultradifferentiable

namespace Papers.arxiv_2301_11594

@[expose] public section

/-! ### Log-convex proper weight sequences (`\mathcal{LC}`) -/

/-- A normalized, monotone, log-convex, proper weight sequence (class `\mathcal{LC}`). -/
abbrev IsLCWeight (M : ℕ → ℝ) : Prop :=
  Ultradifferentiable.IsWeightSeq M ∧ Ultradifferentiable.IsProperWeight M
theorem isLCWeight_def (M : ℕ → ℝ) :
    IsLCWeight M = (Ultradifferentiable.IsWeightSeq M ∧ Ultradifferentiable.IsProperWeight M) := rfl
theorem isLCWeight_iff (M : ℕ → ℝ) :
    IsLCWeight M ↔
      Ultradifferentiable.IsWeightSeq M ∧ Ultradifferentiable.IsProperWeight M := Iff.rfl

section WeightSeqProps
variable {M : ℕ → ℝ}
theorem IsLCWeight.isWeightSeq (hM : IsLCWeight M) : Ultradifferentiable.IsWeightSeq M := hM.1
theorem IsLCWeight.isProperWeight (hM : IsLCWeight M) : Ultradifferentiable.IsProperWeight M := hM.2
theorem IsLCWeight.zero_eq (hM : IsLCWeight M) : M 0 = 1 := hM.1.zero_eq
theorem IsLCWeight.monotone (hM : IsLCWeight M) : Monotone M := hM.1.monotone
theorem IsLCWeight.logConvex (hM : IsLCWeight M) {k : ℕ} (hk : 1 ≤ k) :
    (M k) ^ 2 ≤ M (k - 1) * M (k + 1) := hM.1.logConvex hk
theorem IsLCWeight.one_le (hM : IsLCWeight M) (k : ℕ) : 1 ≤ M k := hM.1.one_le k
theorem IsLCWeight.pos (hM : IsLCWeight M) (k : ℕ) : 0 < M k := hM.1.pos k
theorem IsLCWeight.ne_zero (hM : IsLCWeight M) (k : ℕ) : M k ≠ 0 := hM.1.ne_zero k
theorem IsLCWeight.one_le_weightQuot (hM : IsLCWeight M) (k : ℕ) :
    1 ≤ Ultradifferentiable.weightQuot M k := hM.1.one_le_weightQuot k
theorem IsLCWeight.weightQuot_pos (hM : IsLCWeight M) (k : ℕ) :
    0 < Ultradifferentiable.weightQuot M k := hM.1.weightQuot_pos k
theorem IsLCWeight.weightQuot_mono (hM : IsLCWeight M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Ultradifferentiable.weightQuot M i ≤ Ultradifferentiable.weightQuot M j :=
  hM.1.weightQuot_mono hi hij
theorem IsLCWeight.tendsto_weightQuot (hM : IsLCWeight M) :
    Tendsto (Ultradifferentiable.weightQuot M) atTop atTop :=
  hM.1.tendsto_weightQuot_of_isProperWeight hM.2

private lemma lt_weightQuot_quotCount_succ (hM : IsLCWeight M) (t : ℝ) :
    t < Ultradifferentiable.weightQuot M (Ultradifferentiable.quotCount M t + 1) := by
  by_contra h; push Not at h
  have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos _)).mpr h; omega

/-- When `M 0 ≠ 0`, the initial quotient `weightQuot M 0` equals `1`. -/
theorem weightQuot_zero_of_ne_zero (hM0 : M 0 ≠ 0) : Ultradifferentiable.weightQuot M 0 = 1 := by
  rw [Ultradifferentiable.weightQuot_def, Nat.zero_sub, div_self hM0]

/-- Product representation `M j = ∏ k ∈ Finset.range (j + 1), weightQuot M k`. -/
theorem prod_weightQuot_range (hM : Ultradifferentiable.IsWeightSeq M) (j : ℕ) :
    M j = ∏ k ∈ Finset.range (j + 1), Ultradifferentiable.weightQuot M k := by
  have hsplit : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.prod_insert (by simp), weightQuot_zero_of_ne_zero (hM.ne_zero 0), one_mul,
    hM.prod_weightQuot j]

/-- For a weight sequence `M` and `j ≥ 1`, `(M j) ^ (1 / j) ≤ weightQuot M j`. -/
theorem rpow_inv_le_weightQuot (hM : Ultradifferentiable.IsWeightSeq M) {j : ℕ} (hj : 1 ≤ j) :
    (M j) ^ ((j : ℝ)⁻¹) ≤ Ultradifferentiable.weightQuot M j := by
  have hprod : M j ≤ (Ultradifferentiable.weightQuot M j) ^ j := by
    rw [← hM.prod_weightQuot j]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) fun i hi ↦
      hM.weightQuot_mono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans_eq
      (by rw [Finset.prod_const, Nat.card_Icc]; simp)
  exact (Real.rpow_le_rpow (hM.pos j).le hprod (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM.weightQuot_pos j).le,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hj).ne', Real.rpow_one])
/-- Monotonicity of `j ↦ (M j) ^ (1 / j)` for `1 ≤ i ≤ j` when `M` is a weight sequence. -/
theorem rpow_inv_mono_of_isWeightSeq (hM : Ultradifferentiable.IsWeightSeq M) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : (M i) ^ ((i : ℝ)⁻¹) ≤ (M j) ^ ((j : ℝ)⁻¹) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_; have hk1 : 1 ≤ k := hi.trans hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : M k ≤ (Ultradifferentiable.weightQuot M k) ^ k := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (hM.pos k).le _)
        (rpow_inv_le_weightQuot hM hk1) (Nat.cast_nonneg k)
      rwa [← Real.rpow_mul (hM.pos k).le, inv_mul_cancel₀ hk0, Real.rpow_one,
        Real.rpow_natCast] at h
    have hpow_le : (M k) ^ (k + 1) ≤ (M (k + 1)) ^ k := calc
      (M k) ^ (k + 1) = (M k) ^ k * M k := pow_succ _ _
      _ ≤ (M k) ^ k * (Ultradifferentiable.weightQuot M (k + 1)) ^ k := mul_le_mul_of_nonneg_left
          (h1.trans (pow_le_pow_left₀ (hM.weightQuot_pos k).le
            (hM.weightQuot_mono hk1 (Nat.le_succ k)) k)) (pow_nonneg (hM.pos k).le k)
      _ = (M (k + 1)) ^ k := by
          rw [← mul_pow, Ultradifferentiable.weightQuot_succ, mul_div_cancel₀ _ (hM.ne_zero k)]
    have hr := Real.rpow_le_rpow (pow_nonneg (hM.pos k).le _) hpow_le
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ))).le
    rw [← Real.rpow_natCast (M k), ← Real.rpow_natCast (M (k + 1)),
      ← Real.rpow_mul (hM.pos k).le, ← Real.rpow_mul (hM.pos (k + 1)).le] at hr
    rwa [show ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ = (k : ℝ)⁻¹ by
        field_simp [hk0, hk10],
      show (k : ℝ) * ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ by
        field_simp [hk0, hk10]] at hr
/-- `j ↦ (M j) ^ (1 / j)` is monotone on `Set.Ici 1` for any weight sequence `M`. -/
theorem monotoneOn_rpow_inv (hM : Ultradifferentiable.IsWeightSeq M) :
    MonotoneOn (fun j : ℕ ↦ (M j) ^ ((j : ℝ)⁻¹)) (Set.Ici 1) :=
  fun _ hi _ _ hij ↦ rpow_inv_mono_of_isWeightSeq hM hi hij
/-- Equivalence between `Ultradifferentiable.IsWeightSeq` and the positive, normalized (`M 0 = 1`,
`M 0 ≤ M 1`), log-convex sequence condition. -/
theorem isWeightSeq_iff_pos_logConvex :
    Ultradifferentiable.IsWeightSeq M ↔ (∀ j : ℕ, 0 < M j) ∧ M 0 = 1 ∧ M 0 ≤ M 1 ∧
        ∀ j ≥ 1, (M j) ^ 2 ≤ M (j - 1) * M (j + 1) := by
  rw [Ultradifferentiable.isWeightSeq_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ by have : (1 : ℝ) ≤ M j := h.1 ▸ h.2.1 (Nat.zero_le j); linarith,
    h.1, h.2.1 (Nat.zero_le 1), h.2.2⟩, ?_⟩
  rintro ⟨hpos, h0, h01, hlc⟩; refine ⟨h0, monotone_nat_of_le_succ fun k ↦ ?_, hlc⟩
  induction k with
  | zero => exact h01
  | succ n ih =>
    have hk := hlc (n + 1) (Nat.succ_pos n); simp only [Nat.add_sub_cancel] at hk
    exact le_of_mul_le_mul_left
      (by simpa [sq] using hk.trans (mul_le_mul_of_nonneg_right ih (hpos (n + 2)).le))
      (hpos (n + 1))
/-- Equivalence between `IsLCWeight` and the positive, normalized, log-convex, proper sequence
condition defining `\mathcal{LC}`. -/
theorem isLCWeight_iff_pos_logConvex_proper :
    IsLCWeight M ↔ (∀ j : ℕ, 0 < M j) ∧ M 0 = 1 ∧ M 0 ≤ M 1 ∧
        (∀ j ≥ 1, (M j) ^ 2 ≤ M (j - 1) * M (j + 1)) ∧
        Tendsto (fun j : ℕ ↦ (M j) ^ ((j : ℝ)⁻¹)) atTop atTop := by
  rw [isLCWeight_iff, isWeightSeq_iff_pos_logConvex, Ultradifferentiable.isProperWeight_iff]; tauto
private lemma isWeightSeq_of_prod_step {N μ : ℕ → ℝ} (h0 : N 0 = 1) (hge1 : ∀ k, 1 ≤ μ k)
    (hmono : Monotone μ) (hstep : ∀ j, N (j + 1) = N j * μ (j + 1)) :
    Ultradifferentiable.IsWeightSeq N := by
  have hpos : ∀ j, 0 < N j := fun j ↦ by
    induction j with
    | zero => rw [h0]; exact zero_lt_one
    | succ k ih => rw [hstep k]; exact mul_pos ih (lt_of_lt_of_le zero_lt_one (hge1 (k + 1)))
  refine (Ultradifferentiable.isWeightSeq_iff N).mpr ⟨h0, monotone_nat_of_le_succ fun j ↦ ?_,
    fun j hj ↦ ?_⟩
  · rw [hstep j]; exact le_mul_of_one_le_right (hpos j).le (hge1 (j + 1))
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩; simp only [Nat.add_sub_cancel]
    rw [hstep (k + 1), hstep k, show k + 1 + 1 = k + 2 by ring]
    have hnn := mul_nonneg (hpos k).le (lt_of_lt_of_le zero_lt_one (hge1 (k + 1))).le
    calc (N k * μ (k + 1)) ^ 2 = (N k * μ (k + 1)) * μ (k + 1) * N k := by ring
      _ ≤ (N k * μ (k + 1)) * μ (k + 2) * N k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmono (Nat.le_succ (k + 1))) hnn) (hpos k).le
      _ = N k * (N k * μ (k + 1) * μ (k + 2)) := by ring
/-- Characterization of `IsLCWeight M` via the quotient sequence `weightQuot M`. -/
theorem isLCWeight_iff_weightQuot :
    IsLCWeight M ↔
      (∀ j : ℕ, M j = ∏ k ∈ Finset.range (j + 1), Ultradifferentiable.weightQuot M k) ∧
        Ultradifferentiable.weightQuot M 0 = 1 ∧ 1 ≤ Ultradifferentiable.weightQuot M 1 ∧
        Monotone (Ultradifferentiable.weightQuot M) ∧
        Tendsto (Ultradifferentiable.weightQuot M) atTop atTop := by
  constructor
  · intro hM; refine ⟨prod_weightQuot_range hM.1, weightQuot_zero_of_ne_zero (hM.ne_zero 0),
      hM.one_le_weightQuot 1, fun i j hij ↦ ?_, hM.tendsto_weightQuot⟩
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    exacts [by rw [weightQuot_zero_of_ne_zero (hM.ne_zero 0)]; exact hM.one_le_weightQuot j,
      hM.weightQuot_mono hi hij]
  · rintro ⟨hprod, h0, h1, hmono, htend⟩
    have hge1 : ∀ k : ℕ, 1 ≤ Ultradifferentiable.weightQuot M k := fun k ↦ by
      rcases k with _ | k; exacts [h0.symm.le, h1.trans (hmono (Nat.succ_le_succ (Nat.zero_le k)))]
    have hws := isWeightSeq_of_prod_step (by simpa [Finset.range_one, h0] using hprod 0) hge1 hmono
      fun j ↦ by rw [hprod (j + 1), Finset.prod_range_succ, ← hprod j]
    refine ⟨hws, hws.isProperWeight_iff_tendsto_weightQuot.mpr ?_⟩
    have heq : (fun k ↦ M (k + 1) / M k) = fun k ↦ Ultradifferentiable.weightQuot M (k + 1) := by
      ext k; rw [Ultradifferentiable.weightQuot_succ]
    rw [heq]; exact htend.comp (tendsto_add_atTop_nat 1)
/-- Constructing an `IsLCWeight` sequence from a monotone, proper quotient sequence `μ` with
`μ 0 = 1 ≤ μ 1`, recovering `weightQuot M k = μ k` for all `k`. -/
theorem isLCWeight_of_prod_quot {μ : ℕ → ℝ} (h0 : μ 0 = 1) (h1 : 1 ≤ μ 1)
    (hmono : Monotone μ) (htend : Tendsto μ atTop atTop) :
    IsLCWeight (fun j ↦ ∏ k ∈ Finset.range (j + 1), μ k) ∧
      ∀ k : ℕ,
        Ultradifferentiable.weightQuot (fun j ↦ ∏ i ∈ Finset.range (j + 1), μ i) k = μ k := by
  let M : ℕ → ℝ := fun j ↦ ∏ k ∈ Finset.range (j + 1), μ k
  have hge1 : ∀ k : ℕ, 1 ≤ μ k := fun k ↦ by
    rcases k with _ | k; exacts [h0.symm.le, h1.trans (hmono (Nat.succ_le_succ (Nat.zero_le k)))]
  have hpos : ∀ j : ℕ, 0 < M j :=
    fun j ↦ Finset.prod_pos fun k _ ↦ lt_of_lt_of_le zero_lt_one (hge1 k)
  have hq : ∀ k : ℕ, Ultradifferentiable.weightQuot M k = μ k := fun k ↦ by
    rcases k with _ | k
    · rw [weightQuot_zero_of_ne_zero (hpos 0).ne', h0]
    · rw [Ultradifferentiable.weightQuot_succ]
      change (∏ i ∈ Finset.range (k + 2), μ i) / (∏ i ∈ Finset.range (k + 1), μ i) = μ (k + 1)
      rw [Finset.prod_range_succ, mul_div_cancel_left₀ _ (hpos k).ne']
  refine ⟨(isLCWeight_iff_weightQuot).mpr ⟨fun j ↦ Finset.prod_congr rfl fun k _ ↦ (hq k).symm,
    by rw [hq 0, h0], by rw [hq 1]; exact h1, fun i j hij ↦ by rw [hq i, hq j]; exact hmono hij,
    htend.congr fun k ↦ (hq k).symm⟩, hq⟩
end WeightSeqProps

/-! ### Sequence operations (`M^ℓ`, `M·L`, `M⋆L`) and Komatsu Lemma 3.5 -/

/-- The `ℓ`-th power weight sequence `M ^ ℓ` defined pointwise by `j ↦ (M j) ^ ℓ`. -/
noncomputable def weightPow (M : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) : ℝ := (M j) ^ ℓ
theorem weightPow_def (M : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) : weightPow M ℓ j = (M j) ^ ℓ := rfl
@[simp, grind =]
theorem weightPow_apply (M : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) : weightPow M ℓ j = (M j) ^ ℓ := rfl
/-- Successive quotients of `weightPow M ℓ` are `(weightQuot M j) ^ ℓ` when `M` is nonnegative. -/
theorem weightQuot_weightPow {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j) (ℓ : ℝ) (j : ℕ) :
    Ultradifferentiable.weightQuot (weightPow M ℓ) j =
      (Ultradifferentiable.weightQuot M j) ^ ℓ := by
  rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_def,
    weightPow_apply, weightPow_apply, Real.div_rpow (hM j) (hM (j - 1))]
/-- Raising a weight sequence to a nonnegative exponent `ℓ ≥ 0` preserves `IsWeightSeq`. -/
theorem isWeightSeq_weightPow {M : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : Ultradifferentiable.IsWeightSeq (weightPow M ℓ) := by
  rw [Ultradifferentiable.isWeightSeq_iff]
  refine ⟨by simp [hM.zero_eq], fun i j hij ↦
    Real.rpow_le_rpow (hM.pos i).le (hM.monotone hij) hℓ, fun k hk ↦ ?_⟩
  rw [weightPow_apply, weightPow_apply, weightPow_apply]
  have h1 := Real.rpow_le_rpow (pow_nonneg (hM.pos k).le 2) (hM.logConvex hk) hℓ
  rwa [← Real.rpow_natCast (M k), ← Real.rpow_mul (hM.pos k).le, mul_comm,
    Real.rpow_mul (hM.pos k).le, Real.rpow_natCast,
    Real.mul_rpow (hM.pos (k - 1)).le (hM.pos (k + 1)).le] at h1
/-- Raising an `IsLCWeight` sequence to a positive exponent `ℓ > 0` preserves `IsLCWeight`. -/
theorem isLCWeight_weightPow {M : ℕ → ℝ} (hM : IsLCWeight M) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsLCWeight (weightPow M ℓ) := by
  refine ⟨isWeightSeq_weightPow hM.1 hℓ.le, (Ultradifferentiable.isProperWeight_iff _).mpr ?_⟩
  refine ((tendsto_rpow_atTop hℓ).comp ((Ultradifferentiable.isProperWeight_iff M).mp hM.2)).congr'
    (Eventually.of_forall fun j ↦ ?_)
  simp only [Function.comp_apply, weightPow_apply, ← Real.rpow_mul (hM.pos j).le, mul_comm]
/-- Raising a weight sequence with moderate growth to `ℓ ≥ 0` preserves `HasModerateGrowth`. -/
theorem hasModerateGrowth_weightPow {M : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hmg : Ultradifferentiable.HasModerateGrowth M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    Ultradifferentiable.HasModerateGrowth (weightPow M ℓ) := by
  rw [Ultradifferentiable.hasModerateGrowth_iff] at hmg ⊢
  rcases hmg with ⟨H, hH1, hH⟩; have hH0 : 0 ≤ H := by linarith
  refine ⟨H ^ ℓ, Real.one_le_rpow hH1 hℓ, fun j k ↦ ?_⟩
  rw [weightPow_apply, weightPow_apply, weightPow_apply]
  have hr := Real.rpow_le_rpow (hM.pos (j + k)).le (hH j k) hℓ
  rwa [Real.mul_rpow (mul_nonneg (pow_nonneg hH0 _) (hM.pos j).le) (hM.pos k).le,
    Real.mul_rpow (pow_nonneg hH0 _) (hM.pos j).le, ← Real.rpow_natCast H,
    ← Real.rpow_mul hH0, mul_comm ((j + k : ℕ) : ℝ) ℓ, Real.rpow_mul hH0, Real.rpow_natCast] at hr
/-- Pointwise product of two weight sequences `M · L`, defined by `j ↦ M j * L j`. -/
def weightMul (M L : ℕ → ℝ) (j : ℕ) : ℝ := M j * L j
theorem weightMul_def (M L : ℕ → ℝ) (j : ℕ) : weightMul M L j = M j * L j := rfl
@[simp, grind =]
theorem weightMul_apply (M L : ℕ → ℝ) (j : ℕ) : weightMul M L j = M j * L j := rfl
/-- Successive quotients of `weightMul M L` satisfy
`weightQuot (weightMul M L) j = weightQuot M j * weightQuot L j`. -/
theorem weightQuot_weightMul (M L : ℕ → ℝ) (j : ℕ) :
    Ultradifferentiable.weightQuot (weightMul M L) j =
      Ultradifferentiable.weightQuot M j * Ultradifferentiable.weightQuot L j := by
  rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_def,
    Ultradifferentiable.weightQuot_def, weightMul_apply, weightMul_apply, div_mul_div_comm]
/-- Pointwise product preserves `Ultradifferentiable.IsWeightSeq`. -/
theorem isWeightSeq_weightMul {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) : Ultradifferentiable.IsWeightSeq (weightMul M L) := by
  rw [Ultradifferentiable.isWeightSeq_iff]
  refine ⟨by simp [hM.zero_eq, hL.zero_eq],
    fun i j hij ↦ mul_le_mul (hM.monotone hij) (hL.monotone hij) (hL.pos i).le (hM.pos j).le,
    fun k hk ↦ ?_⟩
  simp only [weightMul_apply, mul_pow]
  calc (M k) ^ 2 * (L k) ^ 2 ≤ (M (k - 1) * M (k + 1)) * (L (k - 1) * L (k + 1)) :=
        mul_le_mul (hM.logConvex hk) (hL.logConvex hk) (sq_nonneg _)
          (mul_nonneg (hM.pos (k - 1)).le (hM.pos (k + 1)).le)
    _ = (M (k - 1) * L (k - 1)) * (M (k + 1) * L (k + 1)) := by ring
/-- Pointwise product preserves `IsLCWeight`. -/
theorem isLCWeight_weightMul {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    IsLCWeight (weightMul M L) := by
  have hws := isWeightSeq_weightMul hM.1 hL.1
  refine ⟨hws, hws.isProperWeight_iff_tendsto_weightQuot.mpr ?_⟩
  have heq : (fun k : ℕ ↦ weightMul M L (k + 1) / weightMul M L k) =
      fun k : ℕ ↦ Ultradifferentiable.weightQuot M (k + 1) *
        Ultradifferentiable.weightQuot L (k + 1) := by
    ext k; rw [← Ultradifferentiable.weightQuot_succ, weightQuot_weightMul]
  rw [heq]
  exact (hM.tendsto_weightQuot.comp (tendsto_add_atTop_nat 1)).atTop_mul_atTop₀
    (hL.tendsto_weightQuot.comp (tendsto_add_atTop_nat 1))
/-- Convolved weight sequence `(M ⋆ L)_j = min_{0 ≤ k ≤ j} M_k L_{j - k}`. -/
noncomputable def weightConv (M L : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩ (fun k ↦ M k * L (j - k))
theorem weightConv_def (M L : ℕ → ℝ) (j : ℕ) :
    weightConv M L j = (Finset.range (j + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩
      (fun k ↦ M k * L (j - k)) := rfl
@[simp, grind =]
theorem weightConv_apply (M L : ℕ → ℝ) (j : ℕ) :
    weightConv M L j = (Finset.range (j + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩
      (fun k ↦ M k * L (j - k)) := rfl
theorem weightConv_le (M L : ℕ → ℝ) {j k : ℕ} (hk : k ≤ j) : weightConv M L j ≤ M k * L (j - k) :=
  Finset.inf'_le (fun i ↦ M i * L (j - i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
theorem weightConv_zero (M L : ℕ → ℝ) (hM0 : M 0 = 1) (hL0 : L 0 = 1) : weightConv M L 0 = 1 := by
  simp [weightConv_apply, hM0, hL0]

section ConvolutionMerge
private noncomputable def convStep (M L : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => let p := convStep M L n
    if Ultradifferentiable.weightQuot M (p.1 + 1) ≤ Ultradifferentiable.weightQuot L (p.2 + 1)
    then (p.1 + 1, p.2) else (p.1, p.2 + 1)
private noncomputable def convQuot (M L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => let p := convStep M L n
    min (Ultradifferentiable.weightQuot M (p.1 + 1)) (Ultradifferentiable.weightQuot L (p.2 + 1))
private lemma convStep_add (M L : ℕ → ℝ) (n : ℕ) : (convStep M L n).1 + (convStep M L n).2 = n := by
  induction n with
  | zero => simp [convStep]
  | succ n ih => simp only [convStep]; split_ifs <;> omega

private lemma convStep_inv {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) (n : ℕ) :
    (∀ i ∈ Finset.Icc 1 (convStep M L n).1, Ultradifferentiable.weightQuot M i ≤
      Ultradifferentiable.weightQuot L ((convStep M L n).2 + 1)) ∧
    (∀ j ∈ Finset.Icc 1 (convStep M L n).2, Ultradifferentiable.weightQuot L j ≤
      Ultradifferentiable.weightQuot M ((convStep M L n).1 + 1)) := by
  induction n with
  | zero => simp [convStep]
  | succ n ih =>
    simp only [convStep]; split_ifs with hle
    · refine ⟨fun i hi ↦ ?_, fun j hj ↦
        (ih.2 j hj).trans (hM.weightQuot_mono (Nat.succ_pos _) (Nat.le_succ _))⟩
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hlt
      exacts [hle, ih.1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.lt_succ_iff.mp hlt⟩)]
    · push Not at hle
      refine ⟨fun i hi ↦ (ih.1 i hi).trans (hL.weightQuot_mono (Nat.succ_pos _) (Nat.le_succ _)),
        fun j hj ↦ ?_⟩
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
      · exact hle.le
      · exact ih.2 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hlt⟩)
private lemma convQuot_monotone {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) : Monotone (convQuot M L) :=
  monotone_nat_of_le_succ fun n ↦ by
    cases n with
    | zero =>
      simp only [convQuot, convStep]; exact le_min (hM.one_le_weightQuot 1) (hL.one_le_weightQuot 1)
    | succ m =>
      change convQuot M L (m + 1) ≤ convQuot M L (m + 2); simp only [convQuot, convStep]
      split_ifs with hle
      · rw [min_eq_left hle]; exact le_min (hM.weightQuot_mono (Nat.succ_pos _) (Nat.le_succ _)) hle
      · push Not at hle; rw [min_eq_right hle.le]
        exact le_min hle.le (hL.weightQuot_mono (Nat.succ_pos _) (Nat.le_succ _))
private lemma prod_convQuot_eq_convStep_mul {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), convQuot M L k = M (convStep M L n).1 * L (convStep M L n).2 := by
  induction n with
  | zero => simp [convQuot, convStep, hM.zero_eq, hL.zero_eq]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]; simp only [convStep, convQuot]; split_ifs with hle
    · rw [min_eq_left hle, Ultradifferentiable.weightQuot_succ]
      have hne := hM.ne_zero (convStep M L n).1; field_simp [hne]
    · push Not at hle; rw [min_eq_right hle.le, Ultradifferentiable.weightQuot_succ]
      have hne := hL.ne_zero (convStep M L n).2; field_simp [hne]
private lemma prod_Icc_weightQuot_eq {N : ℕ → ℝ} (hN : Ultradifferentiable.IsWeightSeq N)
    {u v : ℕ} (huv : u ≤ v) :
    N v = N u * ∏ i ∈ Finset.Icc (u + 1) v, Ultradifferentiable.weightQuot N i := by
  have hu : Finset.Icc 1 v = Finset.Icc 1 u ∪ Finset.Icc (u + 1) v := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [← hN.prod_weightQuot v, ← hN.prod_weightQuot u, hu,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]

private lemma mul_div_mul_le_of_quot_le {A B : ℕ → ℝ} (hA : Ultradifferentiable.IsWeightSeq A)
    (hB : Ultradifferentiable.IsWeightSeq B) {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b')
    (hlen : a - a' = b' - b) (hcmp : ∀ i ∈ Finset.Icc (a' + 1) a,
      Ultradifferentiable.weightQuot A i ≤ Ultradifferentiable.weightQuot B (b + 1)) :
    A a * B b ≤ A a' * B b' := by
  have hprod_le : ∏ i ∈ Finset.Icc (a' + 1) a, Ultradifferentiable.weightQuot A i ≤
      ∏ j ∈ Finset.Icc (b + 1) b', Ultradifferentiable.weightQuot B j := by
    have hbij : Finset.prod (Finset.Icc (a' + 1) a)
          (fun i ↦ Ultradifferentiable.weightQuot B (i + b - a')) =
        Finset.prod (Finset.Icc (b + 1) b') (Ultradifferentiable.weightQuot B) := by
      refine Finset.prod_nbij' (fun i ↦ i + b - a') (fun j ↦ j + a' - b)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl) <;>
        simp only [Finset.mem_Icc] at * <;> omega
    rw [← hbij]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (hA.weightQuot_pos i).le) fun i hi ↦
      (hcmp i hi).trans (hB.weightQuot_mono (Nat.succ_pos b)
        (by simp only [Finset.mem_Icc] at hi; omega))
  rw [prod_Icc_weightQuot_eq hA ha, prod_Icc_weightQuot_eq hB hb]
  calc (A a' * ∏ i ∈ Finset.Icc (a' + 1) a, Ultradifferentiable.weightQuot A i) * B b
        = A a' * B b * ∏ i ∈ Finset.Icc (a' + 1) a, Ultradifferentiable.weightQuot A i := by ring
    _ ≤ A a' * B b * ∏ j ∈ Finset.Icc (b + 1) b', Ultradifferentiable.weightQuot B j :=
        mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (hA.pos a').le (hB.pos b).le)
    _ = A a' * (B b * ∏ j ∈ Finset.Icc (b + 1) b', Ultradifferentiable.weightQuot B j) := by ring

private lemma convStep_mul_le_mul {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) {n k : ℕ} (hk : k ≤ n) :
    M (convStep M L n).1 * L (convStep M L n).2 ≤ M k * L (n - k) := by
  have hab := convStep_add M L n; have hinv := convStep_inv hM hL n
  by_cases hka : k ≤ (convStep M L n).1
  · exact mul_div_mul_le_of_quot_le hM hL hka (by omega) (by omega) fun i hi ↦ hinv.1 i
      (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hi; omega, (Finset.mem_Icc.mp hi).2⟩)
  · push Not at hka; rw [mul_comm (M _), mul_comm (M k)]
    exact mul_div_mul_le_of_quot_le hL hM (by omega) hka.le (by omega) fun j hj ↦ hinv.2 j
      (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega, (Finset.mem_Icc.mp hj).2⟩)

private lemma weightConv_eq_prod_convQuot {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) (n : ℕ) :
    weightConv M L n = ∏ k ∈ Finset.range (n + 1), convQuot M L k := by
  rw [prod_convQuot_eq_convStep_mul hM hL n]; have hadd := convStep_add M L n
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk ↦
    convStep_mul_le_mul hM hL (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine (weightConv_le M L (k := (convStep M L n).1) (by omega)).trans_eq ?_
  rw [show n - (convStep M L n).1 = (convStep M L n).2 by omega]

private lemma convQuot_pos_ge_one {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) (k : ℕ) : 1 ≤ convQuot M L k := by
  cases k with
  | zero => simp [convQuot]
  | succ k => exact le_min (hM.one_le_weightQuot _) (hL.one_le_weightQuot _)

private lemma weightQuot_weightConv_eq_convQuot {M L : ℕ → ℝ}
    (hM : Ultradifferentiable.IsWeightSeq M) (hL : Ultradifferentiable.IsWeightSeq L) (k : ℕ) :
    Ultradifferentiable.weightQuot (weightConv M L) k = convQuot M L k := by
  have hpos : ∀ j, 0 < weightConv M L j := fun j ↦ by
    rw [weightConv_eq_prod_convQuot hM hL j]
    exact Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (convQuot_pos_ge_one hM hL i)
  cases k with
  | zero => rw [weightQuot_zero_of_ne_zero (hpos 0).ne', convQuot]
  | succ k =>
    rw [Ultradifferentiable.weightQuot_succ, weightConv_eq_prod_convQuot hM hL (k + 1),
      weightConv_eq_prod_convQuot hM hL k, Finset.prod_range_succ,
      mul_div_cancel_left₀ _ (by rw [← weightConv_eq_prod_convQuot hM hL k]; exact (hpos k).ne')]

private lemma convStep_at_quotCount_sum {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (t : ℝ) : convStep M L (Ultradifferentiable.quotCount M t + Ultradifferentiable.quotCount L t) =
      (Ultradifferentiable.quotCount M t, Ultradifferentiable.quotCount L t) := by
  set nM := Ultradifferentiable.quotCount M t; set nL := Ultradifferentiable.quotCount L t
  have hMgt := lt_weightQuot_quotCount_succ hM t; have hLgt := lt_weightQuot_quotCount_succ hL t
  have hle : ∀ n ≤ nM + nL, (convStep M L n).1 ≤ nM ∧ (convStep M L n).2 ≤ nL := fun n hn ↦ by
    induction n with
    | zero => simp [convStep]
    | succ m ih =>
      rcases ih (by omega) with ⟨ha, hb⟩; have hsum := convStep_add M L m
      simp only [convStep]; split_ifs with hcmp
      · refine ⟨?_, hb⟩; by_cases ham : (convStep M L m).1 = nM
        · have := (hL.1.le_quotCount_iff hL.2 t (Nat.succ_pos (convStep M L m).2)).mp
            (Nat.succ_le_of_lt (by omega)); rw [ham] at hcmp; linarith
        · omega
      · push Not at hcmp; refine ⟨ha, ?_⟩; by_cases hbm : (convStep M L m).2 = nL
        · have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos (convStep M L m).1)).mp
            (Nat.succ_le_of_lt (by omega)); rw [hbm] at hcmp; linarith
        · omega
  have := hle (nM + nL) le_rfl; have := convStep_add M L (nM + nL); ext <;> dsimp only <;> omega

end ConvolutionMerge

/-- Convolution preserves `Ultradifferentiable.IsWeightSeq`. -/
theorem isWeightSeq_weightConv {M L : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hL : Ultradifferentiable.IsWeightSeq L) : Ultradifferentiable.IsWeightSeq (weightConv M L) :=
  isWeightSeq_of_prod_step (weightConv_zero M L hM.zero_eq hL.zero_eq)
    (convQuot_pos_ge_one hM hL) (convQuot_monotone hM hL) fun j ↦ by
      rw [weightConv_eq_prod_convQuot hM hL (j + 1), Finset.prod_range_succ,
        ← weightConv_eq_prod_convQuot hM hL j]

/-- Convolution preserves `IsLCWeight` (Komatsu's Lemma 3.5). -/
theorem isLCWeight_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    IsLCWeight (weightConv M L) := by
  have hws := isWeightSeq_weightConv hM.1 hL.1
  refine ⟨hws, hws.isProperWeight_iff_tendsto_weightQuot.mpr (tendsto_atTop_atTop.mpr fun B ↦ ?_)⟩
  refine ⟨Ultradifferentiable.quotCount M B + Ultradifferentiable.quotCount L B, fun k hk ↦ ?_⟩
  rw [← Ultradifferentiable.weightQuot_succ, weightQuot_weightConv_eq_convQuot hM.1 hL.1]
  refine le_trans ?_ (convQuot_monotone hM.1 hL.1 (by omega :
    Ultradifferentiable.quotCount M B + Ultradifferentiable.quotCount L B + 1 ≤ k + 1))
  simp only [convQuot, convStep_at_quotCount_sum hM hL B]
  exact (lt_min (lt_weightQuot_quotCount_succ hM B) (lt_weightQuot_quotCount_succ hL B)).le

/-- Counting function additivity for convolution (Komatsu's Lemma 3.5):
`quotCount (weightConv M L) t = quotCount M t + quotCount L t`. -/
theorem quotCount_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) (t : ℝ) :
    Ultradifferentiable.quotCount (weightConv M L) t =
      Ultradifferentiable.quotCount M t + Ultradifferentiable.quotCount L t := by
  have hC := isLCWeight_weightConv hM hL
  set nM := Ultradifferentiable.quotCount M t; set nL := Ultradifferentiable.quotCount L t
  have hle : nM + nL ≤ Ultradifferentiable.quotCount (weightConv M L) t := by
    rcases Nat.eq_zero_or_pos (nM + nL) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rw [hC.1.le_quotCount_iff hC.2 t hpos, weightQuot_weightConv_eq_convQuot hM.1 hL.1]
      have ha_or_hb :
          (convStep M L (nM + nL - 1)).1 < nM ∨ (convStep M L (nM + nL - 1)).2 < nL := by
        have := convStep_add M L (nM + nL - 1); by_contra hnot; push Not at hnot; omega
      rw [show nM + nL = (nM + nL - 1) + 1 by omega]; simp only [convQuot]
      rcases ha_or_hb with ha | hb
      · exact min_le_of_left_le
          ((hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos _)).mp (Nat.succ_le_of_lt ha))
      · exact min_le_of_right_le
          ((hL.1.le_quotCount_iff hL.2 t (Nat.succ_pos _)).mp (Nat.succ_le_of_lt hb))
  have hge : Ultradifferentiable.quotCount (weightConv M L) t ≤ nM + nL := by
    by_contra hgt; push Not at hgt
    have hq_le := (hC.1.le_quotCount_iff hC.2 t (Nat.succ_pos _)).mp (Nat.succ_le_of_lt hgt)
    rw [weightQuot_weightConv_eq_convQuot hM.1 hL.1] at hq_le; simp only [convQuot] at hq_le
    rw [convStep_at_quotCount_sum hM hL t] at hq_le
    rcases min_le_iff.mp hq_le with hMle | hLle
    · have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos nM)).mpr hMle; omega
    · have := (hL.1.le_quotCount_iff hL.2 t (Nat.succ_pos nL)).mpr hLle; omega
  exact le_antisymm hge hle

/-- Value of `assocWeight` at `0` when `M 0 = 1`. -/
theorem assocWeight_zero {M : ℕ → ℝ} (hM0 : M 0 = 1) :
    Ultradifferentiable.assocWeight M 0 = 0 := by
  rw [Ultradifferentiable.assocWeight_def]
  have hterm : (fun k : ℕ ↦ Real.log ((0 : ℝ) ^ k / M k)) = fun _ ↦ 0 := by
    ext k; cases k with | zero => simp [hM0] | succ k => simp
  rw [hterm]; simp

/-! ### Growth comparison relations (`WeightDom`, `WeightPreceq`, `QuotCong`) -/

/-- Pointwise domination `M ≤ L`: `∀ j, M j ≤ L j`. -/
def WeightDom (M L : ℕ → ℝ) : Prop := ∀ j : ℕ, M j ≤ L j
theorem weightDom_def (M L : ℕ → ℝ) : WeightDom M L = (∀ j : ℕ, M j ≤ L j) := rfl
@[simp, grind =]
theorem weightDom_iff (M L : ℕ → ℝ) : WeightDom M L ↔ ∀ j : ℕ, M j ≤ L j := Iff.rfl

theorem WeightDom.refl (M : ℕ → ℝ) : WeightDom M M := fun _ ↦ le_rfl
theorem WeightDom.trans {M N P : ℕ → ℝ} (h1 : WeightDom M N) (h2 : WeightDom N P) :
    WeightDom M P := fun j ↦ (h1 j).trans (h2 j)
theorem WeightDom.antisymm {M N : ℕ → ℝ} (h1 : WeightDom M N) (h2 : WeightDom N M) : M = N :=
  funext fun j ↦ le_antisymm (h1 j) (h2 j)
/-- Exponential growth comparison `M ⪯ L`: `sup_{j ≥ 1} (M_j / L_j)^{1/j} < ∞`. -/
def WeightPreceq (M L : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun j : ℕ ↦ (M (j + 1) / L (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))
theorem weightPreceq_def (M L : ℕ → ℝ) :
    WeightPreceq M L =
      BddAbove (Set.range fun j : ℕ ↦ (M (j + 1) / L (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)) := rfl
@[simp, grind =]
theorem weightPreceq_iff (M L : ℕ → ℝ) :
    WeightPreceq M L ↔
      BddAbove (Set.range fun j : ℕ ↦ (M (j + 1) / L (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)) := Iff.rfl
/-- Exponential comparison `M ⪯ L` is equivalent to `∃ C ≥ 1, ∀ j, M j ≤ C ^ j * L j` for
positive normalized sequences. -/
theorem weightPreceq_iff_exists_pow {M L : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hL : ∀ j : ℕ, 0 < L j) (hM0 : M 0 = 1) (hL0 : L 0 = 1) :
    WeightPreceq M L ↔ ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ j * L j := by
  rw [weightPreceq_iff]; constructor
  · rintro ⟨B, hB⟩; refine ⟨max B 1, le_max_right B 1, fun j ↦ ?_⟩
    cases j with
    | zero => simp [hM0, hL0]
    | succ k =>
      have hnn : 0 ≤ M (k + 1) / L (k + 1) := div_nonneg (hM _).le (hL _).le
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
        ((hB (Set.mem_range_self k)).trans (le_max_left B 1)) (Nat.cast_nonneg (k + 1))
      rw [← Real.rpow_mul hnn, inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_natCast] at hr; exact (div_le_iff₀ (hL (k + 1))).mp hr
  · rintro ⟨C, hC1, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩
    have hr := Real.rpow_le_rpow (div_nonneg (hM _).le (hL _).le)
      ((div_le_iff₀ (hL (k + 1))).mpr (hC (k + 1))) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    rwa [← Real.rpow_natCast C, ← Real.rpow_mul (by linarith),
      mul_inv_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hr
/-- Mutual exponential comparison `M ⪯ L ∧ L ⪯ M` coincides with `Ultradifferentiable.ExpEquiv`
for positive normalized sequences. -/
theorem weightPreceq_and_symm_iff_expEquiv {M L : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hL : ∀ j : ℕ, 0 < L j) (hM0 : M 0 = 1) (hL0 : L 0 = 1) :
    (WeightPreceq M L ∧ WeightPreceq L M) ↔ Ultradifferentiable.ExpEquiv M L := by
  rw [weightPreceq_iff_exists_pow hM hL hM0 hL0, weightPreceq_iff_exists_pow hL hM hL0 hM0,
    Ultradifferentiable.expEquiv_iff]
  constructor
  · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩; let C : ℝ := max C₁ C₂
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (hC₁.trans (le_max_left C₁ C₂))
    refine ⟨C, hC₁.trans (le_max_left C₁ C₂), fun k ↦ ⟨?_, ?_⟩⟩
    · have hmul := mul_le_mul_of_nonneg_left ((h1 k).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (le_max_left C₁ C₂) k) (hL k).le))
        (pow_nonneg (inv_pos.mpr hCpos).le k)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hCpos.ne', one_pow, one_mul] at hmul
    · exact (h2 k).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (le_max_right C₁ C₂) k) (hM k).le)
  · rintro ⟨C, hC1, hC⟩; have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    refine ⟨⟨C, hC1, fun k ↦ ?_⟩, ⟨C, hC1, fun k ↦ (hC k).2⟩⟩
    have hmul := mul_le_mul_of_nonneg_left (hC k).1 (pow_nonneg hCpos.le k)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hCpos.ne', one_pow, one_mul] at hmul
theorem WeightPreceq.refl (M : ℕ → ℝ) : WeightPreceq M M := by
  refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩; refine Real.rpow_le_one ?_ ?_ (by positivity) <;>
    · by_cases h0 : M (j + 1) = 0 <;> simp [h0, div_self]
theorem WeightPreceq.trans {M N P : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) (hN : ∀ j : ℕ, 0 < N j)
    (hP : ∀ j : ℕ, 0 < P j) (hM0 : M 0 = 1) (hN0 : N 0 = 1) (hP0 : P 0 = 1)
    (h1 : WeightPreceq M N) (h2 : WeightPreceq N P) : WeightPreceq M P := by
  rw [weightPreceq_iff_exists_pow hM hN hM0 hN0] at h1
  rw [weightPreceq_iff_exists_pow hN hP hN0 hP0] at h2
  rw [weightPreceq_iff_exists_pow hM hP hM0 hP0]
  rcases h1 with ⟨C₁, hC₁, h1⟩; rcases h2 with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ * C₂, by nlinarith, fun j ↦ (h1 j).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h2 j) (pow_nonneg (by linarith) j)).trans_eq
    (by rw [mul_pow, mul_assoc])
theorem WeightDom.weightPreceq {M L : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j) (hL : ∀ j : ℕ, 0 < L j)
    (h : WeightDom M L) : WeightPreceq M L := by
  refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩
  exact Real.rpow_le_one (div_nonneg (hM _) (hL _).le)
    ((div_le_one (hL _)).mpr (h _)) (by positivity)
/-- Quotient congruence `M ≅ N`: quotient ratios `μ_j / ν_j` are bounded away from `0` and
bounded above. -/
def QuotCong (M N : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ j : ℕ,
    c ≤ Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ∧
    Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ≤ C
theorem quotCong_def (M N : ℕ → ℝ) :
    QuotCong M N = (∃ c C : ℝ, 0 < c ∧ ∀ j : ℕ,
      c ≤ Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ∧
      Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ≤ C) := rfl
@[simp, grind =]
theorem quotCong_iff (M N : ℕ → ℝ) :
    QuotCong M N ↔ ∃ c C : ℝ, 0 < c ∧ ∀ j : ℕ,
      c ≤ Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ∧
      Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j ≤ C := Iff.rfl
theorem QuotCong.refl {M : ℕ → ℝ} (hM : ∀ j : ℕ, Ultradifferentiable.weightQuot M j ≠ 0) :
    QuotCong M M := ⟨1, 1, zero_lt_one, fun j ↦ by simp [div_self (hM j)]⟩
theorem QuotCong.symm {M N : ℕ → ℝ} (h : QuotCong M N) : QuotCong N M := by
  rcases h with ⟨c, C, hc, hC⟩
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr (lt_of_lt_of_le hc ((hC 0).1.trans (hC 0).2)), fun j ↦ ?_⟩
  rw [← inv_div]; exact ⟨inv_anti₀ (lt_of_lt_of_le hc (hC j).1) (hC j).2, inv_anti₀ hc (hC j).1⟩
theorem QuotCong.trans {M N P : ℕ → ℝ} (h1 : QuotCong M N) (h2 : QuotCong N P) : QuotCong M P := by
  rcases h1 with ⟨c₁, C₁, hc₁, h1⟩; rcases h2 with ⟨c₂, C₂, hc₂, h2⟩
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂, fun j ↦ ?_⟩
  have hq1 := lt_of_lt_of_le hc₁ (h1 j).1
  have hN_ne : Ultradifferentiable.weightQuot N j ≠ 0 := fun hz ↦ by simp [hz] at hq1
  rw [show Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot P j =
      (Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) *
        (Ultradifferentiable.weightQuot N j / Ultradifferentiable.weightQuot P j) by
      field_simp [hN_ne]]
  exact ⟨mul_le_mul (h1 j).1 (h2 j).1 hc₂.le hq1.le,
    mul_le_mul (h1 j).2 (h2 j).2 (lt_of_lt_of_le hc₂ (h2 j).1).le
      (lt_of_lt_of_le hc₁ ((h1 j).1.trans (h1 j).2)).le⟩
/-- Infimum/supremum characterization of quotient congruence `\eqref{congrelation}`. -/
theorem quotCong_iff_inf_sup (M N : ℕ → ℝ) :
    QuotCong M N ↔
      BddBelow (Set.range fun j : ℕ ↦
        Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) ∧
      BddAbove (Set.range fun j : ℕ ↦
        Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) ∧
      0 < (⨅ j : ℕ, Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) ∧
      (⨅ j : ℕ, Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) ≤
        (⨆ j : ℕ, Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j) := by
  let r : ℕ → ℝ := fun j ↦ Ultradifferentiable.weightQuot M j / Ultradifferentiable.weightQuot N j
  constructor
  · rintro ⟨c, C, hc, h⟩
    have hbb : BddBelow (Set.range r) := ⟨c, by rintro _ ⟨j, rfl⟩; exact (h j).1⟩
    have hba : BddAbove (Set.range r) := ⟨C, by rintro _ ⟨j, rfl⟩; exact (h j).2⟩
    exact ⟨hbb, hba, lt_of_lt_of_le hc (le_ciInf fun j ↦ (h j).1),
      (ciInf_le hbb 0).trans (le_ciSup hba 0)⟩
  · rintro ⟨hbb, hba, hpos, _⟩
    exact ⟨⨅ j : ℕ, r j, ⨆ j : ℕ, r j, hpos, fun j ↦ ⟨ciInf_le hbb j, le_ciSup hba j⟩⟩
/-- Quotient congruence implies exponential equivalence for weight sequences. -/
theorem QuotCong.expEquiv {M N : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    (hN : Ultradifferentiable.IsWeightSeq N) (hMN : QuotCong M N) :
    Ultradifferentiable.ExpEquiv M N := by
  rcases hMN with ⟨c, C, hc, hC⟩; let D : ℝ := max (max C c⁻¹) 1
  have hD1 : 1 ≤ D := le_max_right _ _; have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hCD : C ≤ D := (le_max_left C c⁻¹).trans (le_max_left (max C c⁻¹) 1)
  have hcD : c⁻¹ ≤ D := (le_max_right C c⁻¹).trans (le_max_left (max C c⁻¹) 1)
  have hquot : ∀ j : ℕ,
      D⁻¹ * Ultradifferentiable.weightQuot M j ≤ Ultradifferentiable.weightQuot N j ∧
      Ultradifferentiable.weightQuot N j ≤ D * Ultradifferentiable.weightQuot M j := fun j ↦ by
    have hqN := hN.weightQuot_pos j; have h1 := (div_le_iff₀ hqN).mp ((hC j).2.trans hCD)
    have h2 := (le_div_iff₀ hqN).mp ((inv_le_of_inv_le₀ hc hcD).trans (hC j).1)
    refine ⟨(inv_mul_le_iff₀ hDpos).mpr h1, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h2 hDpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul] at hmul
  rw [Ultradifferentiable.expEquiv_iff]; refine ⟨D, hD1, fun k ↦ ?_⟩
  rw [← hM.prod_weightQuot k, ← hN.prod_weightQuot k]; refine ⟨?_, ?_⟩
  · calc D⁻¹ ^ k * ∏ j ∈ Finset.Icc 1 k, Ultradifferentiable.weightQuot M j
          = ∏ j ∈ Finset.Icc 1 k, (D⁻¹ * Ultradifferentiable.weightQuot M j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp
      _ ≤ ∏ j ∈ Finset.Icc 1 k, Ultradifferentiable.weightQuot N j :=
            Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hDpos.le)
              (hM.weightQuot_pos j).le) fun j _ ↦ (hquot j).1
  · calc ∏ j ∈ Finset.Icc 1 k, Ultradifferentiable.weightQuot N j
          ≤ ∏ j ∈ Finset.Icc 1 k, (D * Ultradifferentiable.weightQuot M j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ (hN.weightQuot_pos j).le) fun j _ ↦ (hquot j).2
      _ = D ^ k * ∏ j ∈ Finset.Icc 1 k, Ultradifferentiable.weightQuot M j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp

/-! ### Associated weight function and counting function properties -/

/-- Evenness of `assocWeight`: `assocWeight M |t| = assocWeight M t` for all `t : ℝ`. -/
theorem assocWeight_abs (M : ℕ → ℝ) (t : ℝ) :
    Ultradifferentiable.assocWeight M |t| = Ultradifferentiable.assocWeight M t := by
  rw [Ultradifferentiable.assocWeight_def, Ultradifferentiable.assocWeight_def]
  congr 1; ext k; rcases le_total 0 (t ^ k) with hk | hk
  · rw [show |t| ^ k = t ^ k by rw [← abs_pow, abs_of_nonneg hk]]
  · rw [show |t| ^ k = -(t ^ k) by rw [← abs_pow, abs_of_nonpos hk], neg_div, Real.log_neg_eq_log]

/-- `assocWeight M t = 0` for `0 ≤ t ≤ weightQuot M 1` when `M` is a weight sequence. -/
theorem assocWeight_eq_zero_of_le_weightQuot_one {M : ℕ → ℝ}
    (hM : Ultradifferentiable.IsWeightSeq M) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ Ultradifferentiable.weightQuot M 1) : Ultradifferentiable.assocWeight M t = 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · exact assocWeight_zero hM.zero_eq
  · have hle0 : ∀ k : ℕ, Real.log (t ^ k / M k) ≤ 0 := fun k ↦ by
      have hprod : t ^ k ≤ M k := by
        rw [← hM.prod_weightQuot k]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ ht0) fun i hi ↦
          ht1.trans (hM.weightQuot_mono le_rfl (Finset.mem_Icc.mp hi).1)).trans_eq'
          (by rw [Finset.prod_const, Nat.card_Icc]; simp)
      exact Real.log_nonpos (div_nonneg (pow_nonneg ht0 k) (hM.pos k).le)
        ((div_le_one (hM.pos k)).mpr hprod)
    rw [Ultradifferentiable.assocWeight_def]
    exact le_antisymm (ciSup_le hle0)
      (le_of_eq_of_le (by simp [hM.zero_eq]) (le_ciSup ⟨0, by rintro _ ⟨k, rfl⟩; exact hle0 k⟩ 0))
/-- `assocWeight M t = 0` for `0 ≤ t ≤ 1` when `M` is a weight sequence. -/
theorem assocWeight_eq_zero_of_le_one {M : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Ultradifferentiable.assocWeight M t = 0 :=
  assocWeight_eq_zero_of_le_weightQuot_one hM ht0 (ht1.trans (hM.one_le_weightQuot 1))
private lemma assocWeight_eq_sum_max_log_of_le {M : ℕ → ℝ} (hM : IsLCWeight M) {R t : ℝ}
    (ht0 : 0 ≤ t) (htR : t ≤ R) : Ultradifferentiable.assocWeight M t =
      ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M R),
        max (0 : ℝ) (Real.log (t / Ultradifferentiable.weightQuot M k)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [assocWeight_zero hM.zero_eq]; symm; exact Finset.sum_eq_zero fun k _ ↦ by simp
  · rw [hM.1.assocWeight_eq_sum_quotCount hM.2 ht_pos]
    have hN : Ultradifferentiable.quotCount M t ≤ Ultradifferentiable.quotCount M R := by
      rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M t) with h0 | hpos
      exacts [by rw [h0]; exact Nat.zero_le _, (hM.1.le_quotCount_iff hM.2 R hpos).mpr
        (((hM.1.le_quotCount_iff hM.2 t hpos).mp le_rfl).trans htR)]
    have hsplit : Finset.Icc 1 (Ultradifferentiable.quotCount M R) =
        Finset.Icc 1 (Ultradifferentiable.quotCount M t) ∪
          Finset.Icc (Ultradifferentiable.quotCount M t + 1)
            (Ultradifferentiable.quotCount M R) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have h1 : ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
          max (0 : ℝ) (Real.log (t / Ultradifferentiable.weightQuot M k)) =
        ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
          Real.log (t / Ultradifferentiable.weightQuot M k) := Finset.sum_congr rfl fun k hk ↦
      max_eq_right (Real.log_nonneg ((one_le_div (hM.weightQuot_pos k)).mpr
        ((hM.1.le_quotCount_iff hM.2 t (Finset.mem_Icc.mp hk).1).mp (Finset.mem_Icc.mp hk).2)))
    have h2 : ∑ k ∈ Finset.Icc (Ultradifferentiable.quotCount M t + 1)
          (Ultradifferentiable.quotCount M R),
          max (0 : ℝ) (Real.log (t / Ultradifferentiable.weightQuot M k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        have hlt : t < Ultradifferentiable.weightQuot M k := by
          by_contra h; push Not at h
          have := (hM.1.le_quotCount_iff hM.2 t (by omega)).mpr h; omega
        exact max_eq_left (Real.log_nonpos (div_nonneg ht_pos.le (hM.weightQuot_pos k).le)
          ((div_le_one (hM.weightQuot_pos k)).mpr hlt.le))
    rw [h1, h2, add_zero]
/-- Continuity of `assocWeight M` on `[0, ∞)` when `IsLCWeight M`. -/
theorem assocWeight_continuousOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ContinuousOn (Ultradifferentiable.assocWeight M) (Set.Ici 0) := by
  intro t ht; by_cases ht1 : t < 1
  · have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, ht1, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
    exact (continuousWithinAt_const :
      ContinuousWithinAt (fun _ ↦ (0 : ℝ)) _ _).congr_of_eventuallyEq
      (Eventually.mono hmem fun u hu ↦ assocWeight_eq_zero_of_le_one hM.1 hu.1 hu.2.le)
      (assocWeight_eq_zero_of_le_one hM.1 ht ht1.le)
  · push Not at ht1; let R : ℝ := t + 1
    let g : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M R),
      max (0 : ℝ) (Real.log (u / Ultradifferentiable.weightQuot M k))
    have hg_cont : ContinuousAt g t := by
      change ContinuousAt (fun u ↦ ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M R),
        max (0 : ℝ) (Real.log (u / Ultradifferentiable.weightQuot M k))) t
      induction Finset.Icc 1 (Ultradifferentiable.quotCount M R) using Finset.induction with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) t)
      | insert k s hks ih =>
        simp only [Finset.sum_insert hks]
        exact ((continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) t).sup (ContinuousAt.log
          (continuous_id.div_const _).continuousAt
          (div_pos (lt_of_lt_of_le zero_lt_one ht1) (hM.weightQuot_pos k)).ne')).add ih
    have hmem : Set.Ioc (0 : ℝ) R ∈ 𝓝[Set.Ici 0] t := mem_nhdsWithin.mpr
      ⟨Set.Ioo 0 R, isOpen_Ioo, ⟨by linarith, by linarith⟩, fun u hu ↦ ⟨hu.1.1, hu.1.2.le⟩⟩
    exact hg_cont.continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono hmem fun u hu ↦ assocWeight_eq_sum_max_log_of_le hM hu.1.le hu.2)
      (assocWeight_eq_sum_max_log_of_le hM ht (by linarith))
private lemma quotCount_eq_sum_ite {M : ℕ → ℝ} (hM : IsLCWeight M) {u t : ℝ} (hut : u ≤ t) :
    (Ultradifferentiable.quotCount M u : ℝ) =
      ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
        if Ultradifferentiable.weightQuot M k ≤ u then (1 : ℝ) else 0 := by
  have hsub : Ultradifferentiable.quotCount M u ≤ Ultradifferentiable.quotCount M t := by
    rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M u) with h0 | hpos
    exacts [by rw [h0]; exact Nat.zero_le _, (hM.1.le_quotCount_iff hM.2 t hpos).mpr
      (((hM.1.le_quotCount_iff hM.2 u hpos).mp le_rfl).trans hut)]
  have hIcc : (Finset.Icc 1 (Ultradifferentiable.quotCount M t)).filter
      (fun k ↦ Ultradifferentiable.weightQuot M k ≤ u) =
      Finset.Icc 1 (Ultradifferentiable.quotCount M u) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hk, hle⟩ ↦ ⟨hk.1, (hM.1.le_quotCount_iff hM.2 u hk.1).mpr hle⟩,
      fun hk ↦ ⟨⟨hk.1, hk.2.trans hsub⟩, (hM.1.le_quotCount_iff hM.2 u hk.1).mp hk.2⟩⟩
  have hcard : Ultradifferentiable.quotCount M u =
      ((Finset.Icc 1 (Ultradifferentiable.quotCount M t)).filter
        (fun k ↦ Ultradifferentiable.weightQuot M k ≤ u)).card := by
    rw [hIcc, Nat.card_Icc]; omega
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma integral_ite_le_of_cont {g : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t)
    (hg : ContinuousOn g (Set.Icc c t)) :
    IntervalIntegrable (fun u : ℝ ↦ if c ≤ u then g u else 0) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, (if c ≤ u then g u else 0) = ∫ u in c..t, g u := by
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ if c ≤ u then g u else 0) volume 0 c :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun u hu ↦ by
      rw [Set.uIoo_of_le hc] at hu; simp [hu.2.not_ge]
  have hint1 : ∫ u in (0 : ℝ)..c, (if c ≤ u then g u else 0) = 0 := by
    simpa using intervalIntegral.integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := c)
      (f := fun u : ℝ ↦ if c ≤ u then g u else 0) (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [Set.uIoo_of_le hc] at hu; simp [hu.2.not_ge]
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ if c ≤ u then g u else 0) volume c t :=
    (hg.intervalIntegrable_of_Icc hct).congr_uIoo fun u hu ↦ by
      rw [Set.uIoo_of_le hct] at hu; simp [hu.1.le]
  have hint2 : ∫ u in c..t, (if c ≤ u then g u else 0) = ∫ u in c..t, g u :=
    intervalIntegral.integral_congr_uIoo fun u hu ↦ by rw [Set.uIoo_of_le hct] at hu; simp [hu.1.le]
  exact ⟨hi1.trans hi2, by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, zero_add]⟩
private lemma sum_ite_le_integral_eq {N : ℕ} {c : ℕ → ℝ} (f g : ℝ → ℝ) {t : ℝ}
    (hfun : Set.EqOn f
      (fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, if c k ≤ u then g u else 0) (Set.uIoo 0 t))
    (hc : ∀ k ∈ Finset.Icc 1 N, 0 ≤ c k ∧ c k ≤ t ∧ ContinuousOn g (Set.Icc (c k) t)) :
    IntervalIntegrable f volume 0 t ∧
      ∫ u in (0 : ℝ)..t, f u = ∑ k ∈ Finset.Icc 1 N, ∫ u in (c k)..t, g u := by
  have hint_k : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun u : ℝ ↦ if c k ≤ u then g u else 0) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, (if c k ≤ u then g u else 0) = ∫ u in (c k)..t, g u :=
    fun k hk ↦ integral_ite_le_of_cont (hc k hk).1 (hc k hk).2.1 (hc k hk).2.2
  have hsum_int : IntervalIntegrable
      (∑ k ∈ Finset.Icc 1 N, fun u : ℝ ↦ if c k ≤ u then g u else 0) volume 0 t :=
    IntervalIntegrable.sum (Finset.Icc 1 N) fun k hk ↦ (hint_k k hk).1
  refine ⟨hsum_int.congr_uIoo (fun u hu ↦ by rw [Finset.sum_apply]; exact (hfun hu).symm), ?_⟩
  rw [intervalIntegral.integral_congr_uIoo hfun,
    intervalIntegral.integral_finsetSum (fun k hk ↦ (hint_k k hk).1)]
  exact Finset.sum_congr rfl fun k hk ↦ (hint_k k hk).2
private lemma quotCount_div_integral_spec {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ (Ultradifferentiable.quotCount M u : ℝ) / u) volume 0 t ∧
      (0 < t → ∫ u in (0 : ℝ)..t, (Ultradifferentiable.quotCount M u : ℝ) / u =
        ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
          Real.log (t / Ultradifferentiable.weightQuot M k)) := by
  have hspec := sum_ite_le_integral_eq (N := Ultradifferentiable.quotCount M t)
    (c := Ultradifferentiable.weightQuot M)
    (fun u : ℝ ↦ (Ultradifferentiable.quotCount M u : ℝ) / u) (fun u ↦ u⁻¹)
    (fun u hu ↦ by
      rw [Set.uIoo_of_le ht] at hu; dsimp only; rw [quotCount_eq_sum_ite hM hu.2.le, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [div_eq_mul_inv])
    (fun k hk ↦ ⟨(hM.weightQuot_pos k).le,
      (hM.1.le_quotCount_iff hM.2 t (Finset.mem_Icc.mp hk).1).mp (Finset.mem_Icc.mp hk).2,
      continuousOn_inv₀.mono fun u hu ↦ (by linarith [hu.1, hM.one_le_weightQuot k] : 0 < u).ne'⟩)
  exact ⟨hspec.1, fun ht_pos ↦ hspec.2.trans (Finset.sum_congr rfl fun k _ ↦
    integral_inv_of_pos (hM.weightQuot_pos k) ht_pos)⟩
/-- Integral representation `\eqref{intrepr}`:
`assocWeight M t = ∫ u in 0..t, (quotCount M u : ℝ) / u` for `t ≥ 0`. -/
theorem assocWeight_eq_integral_quotCount {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    Ultradifferentiable.assocWeight M t =
      ∫ u in (0 : ℝ)..t, (Ultradifferentiable.quotCount M u : ℝ) / u := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [assocWeight_zero hM.zero_eq]
  · rw [hM.1.assocWeight_eq_sum_quotCount hM.2 ht_pos, (quotCount_div_integral_spec hM ht).2 ht_pos]
/-- Integral representation `\eqref{intrepr}` starting from `weightQuot M 1` when
`weightQuot M 1 ≤ t`. -/
theorem assocWeight_eq_integral_quotCount_from_weightQuot_one {M : ℕ → ℝ} (hM : IsLCWeight M)
    {t : ℝ} (ht : Ultradifferentiable.weightQuot M 1 ≤ t) :
    Ultradifferentiable.assocWeight M t =
      ∫ u in Ultradifferentiable.weightQuot M 1..t,
        (Ultradifferentiable.quotCount M u : ℝ) / u := by
  have hq1_pos : 0 ≤ Ultradifferentiable.weightQuot M 1 := (hM.weightQuot_pos 1).le
  have ht0 : 0 ≤ t := hq1_pos.trans ht
  have hint_all := (quotCount_div_integral_spec hM ht0).1
  have hq1_mem : Ultradifferentiable.weightQuot M 1 ∈ Set.uIcc 0 t :=
    Set.mem_uIcc.mpr (Or.inl ⟨hq1_pos, ht⟩)
  have hzero1 : ∫ u in (0 : ℝ)..Ultradifferentiable.weightQuot M 1,
      (Ultradifferentiable.quotCount M u : ℝ) / u = 0 := by
    simpa using intervalIntegral.integral_congr_uIoo (μ := volume) (a := (0 : ℝ))
      (b := Ultradifferentiable.weightQuot M 1)
      (f := fun u : ℝ ↦ (Ultradifferentiable.quotCount M u : ℝ) / u) (g := fun _ ↦ (0 : ℝ))
      fun u hu ↦ by
        rw [Set.uIoo_of_le hq1_pos] at hu
        have hqc0 : Ultradifferentiable.quotCount M u = 0 := by
          by_contra hne; have hpos := Nat.pos_of_ne_zero hne
          linarith [(hM.1.le_quotCount_iff hM.2 u hpos).mp le_rfl,
            hM.weightQuot_mono le_rfl hpos, hu.2]
        simp [hqc0]
  rw [assocWeight_eq_integral_quotCount hM ht0,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hq1_mem))
      (hint_all.mono_set (Set.uIcc_subset_uIcc hq1_mem Set.right_mem_uIcc)), hzero1, zero_add]
/-- Associated weight additivity for convolution (Komatsu's Lemma 3.5):
`assocWeight (weightConv M L) t = assocWeight M t + assocWeight L t` for `t ≥ 0`. -/
theorem assocWeight_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    {t : ℝ} (ht : 0 ≤ t) : Ultradifferentiable.assocWeight (weightConv M L) t =
      Ultradifferentiable.assocWeight M t + Ultradifferentiable.assocWeight L t := by
  rw [assocWeight_eq_integral_quotCount (isLCWeight_weightConv hM hL) ht,
    assocWeight_eq_integral_quotCount hM ht, assocWeight_eq_integral_quotCount hL ht]
  have heq : (fun u : ℝ ↦ (Ultradifferentiable.quotCount (weightConv M L) u : ℝ) / u) =
      fun u : ℝ ↦ (Ultradifferentiable.quotCount M u : ℝ) / u +
        (Ultradifferentiable.quotCount L u : ℝ) / u := by
    ext u; rw [quotCount_weightConv hM hL u, Nat.cast_add, add_div]
  rw [heq, intervalIntegral.integral_add (quotCount_div_integral_spec hM ht).1
    (quotCount_div_integral_spec hL ht).1]
/-- Power scaling identity `\eqref{powersub}`:
`ℓ * assocWeight M (t ^ (1 / ℓ)) = assocWeight (weightPow M ℓ) t` for `ℓ > 0` and `t ≥ 0`. -/
theorem assocWeight_weightPow {M : ℕ → ℝ} (hM : IsLCWeight M) {ℓ t : ℝ} (hℓ : 0 < ℓ)
    (ht : 0 ≤ t) : ℓ * Ultradifferentiable.assocWeight M (t ^ (1 / ℓ)) =
      Ultradifferentiable.assocWeight (weightPow M ℓ) t := by
  have hMℓ := isLCWeight_weightPow hM hℓ
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (one_div_ne_zero hℓ.ne'), assocWeight_zero hM.zero_eq,
      assocWeight_zero hMℓ.zero_eq, mul_zero]
  · have htr : 0 < t ^ (1 / ℓ) := Real.rpow_pos_of_pos ht_pos _
    have hterm : ∀ k : ℕ, ℓ * Real.log ((t ^ (1 / ℓ)) ^ k / M k) =
        Real.log (t ^ k / weightPow M ℓ k) := fun k ↦ by
      rw [← Real.log_rpow (div_pos (pow_pos htr k) (hM.pos k)),
        Real.div_rpow (pow_nonneg htr.le k) (hM.pos k).le, ← Real.rpow_natCast (t ^ (1 / ℓ)),
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le, one_div, mul_comm (ℓ⁻¹), mul_assoc,
        inv_mul_cancel₀ hℓ.ne', mul_one, Real.rpow_natCast, weightPow_apply]
    refine le_antisymm ?_ ?_
    · have hsup : Ultradifferentiable.assocWeight M (t ^ (1 / ℓ)) ≤
          ℓ⁻¹ * Ultradifferentiable.assocWeight (weightPow M ℓ) t := by
        rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_
        rw [le_inv_mul_iff₀ hℓ, hterm k]; exact hMℓ.1.le_assocWeight hMℓ.2 ht_pos k
      exact (mul_le_mul_of_nonneg_left hsup hℓ.le).trans_eq (mul_inv_cancel_left₀ hℓ.ne' _)
    · rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_
      rw [← hterm k]; exact mul_le_mul_of_nonneg_left (hM.1.le_assocWeight hM.2 htr k) hℓ.le
/-- Komatsu's Proposition 3.2 recovery formula `\eqref{Prop32Komatsu}` over `t ≥ 0`:
`M j = sSup {x | ∃ t ≥ 0, x = t ^ j / Real.exp (assocWeight M t)}`. -/
theorem weight_eq_sSup_Ici_zero {M : ℕ → ℝ} (hM : IsLCWeight M) (j : ℕ) :
    M j =
      sSup {x : ℝ | ∃ t ≥ (0 : ℝ), x = t ^ j / Real.exp (Ultradifferentiable.assocWeight M t)} := by
  have hS_pos :
      {x : ℝ | ∃ T > (0 : ℝ), x = T ^ j * Real.exp (-Ultradifferentiable.assocWeight M T)} =
        {x : ℝ | ∃ T > (0 : ℝ), x = T ^ j / Real.exp (Ultradifferentiable.assocWeight M T)} := by
    ext x; simp [Real.exp_neg, div_eq_mul_inv]
  have h1_val : (1 : ℝ) = (1 : ℝ) ^ j / Real.exp (Ultradifferentiable.assocWeight M 1) := by
    rw [one_pow, assocWeight_eq_zero_of_le_one hM.1 zero_le_one le_rfl, Real.exp_zero, div_one]
  have h0_le : (0 : ℝ) ^ j / Real.exp (Ultradifferentiable.assocWeight M 0) ≤ M j := by
    rw [assocWeight_zero hM.zero_eq, Real.exp_zero, div_one]
    cases j with | zero => simp [hM.zero_eq] | succ k => simp [(hM.pos (k + 1)).le]
  have hbdd : BddAbove
      {x : ℝ | ∃ t ≥ (0 : ℝ), x = t ^ j / Real.exp (Ultradifferentiable.assocWeight M t)} := by
    refine ⟨M j, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact h0_le
    · rw [div_eq_mul_inv, ← Real.exp_neg]; exact hM.1.pow_mul_exp_neg_assocWeight_le hM.2 ht_pos j
  refine le_antisymm ?_ (csSup_le ⟨1, 1, zero_le_one, h1_val⟩ fun x ⟨t, ht, hx⟩ ↦ ?_)
  · rw [hM.1.weight_duality hM.2 j, hS_pos]
    exact csSup_le_csSup hbdd ⟨1, 1, zero_lt_one, h1_val⟩ fun x ⟨T, hT, hx⟩ ↦ ⟨T, hT.le, hx⟩
  · subst hx; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact h0_le
    · rw [div_eq_mul_inv, ← Real.exp_neg]; exact hM.1.pow_mul_exp_neg_assocWeight_le hM.2 ht_pos j
/-- Exact value of `quotCount M t` on the half-open quotient interval `[μ_N, μ_{N+1})`. -/
theorem quotCount_eq_of_mem_Ico {M : ℕ → ℝ} (hM : IsLCWeight M) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht1 : Ultradifferentiable.weightQuot M N ≤ t)
    (ht2 : t < Ultradifferentiable.weightQuot M (N + 1)) :
    Ultradifferentiable.quotCount M t = N := by
  have := (hM.1.le_quotCount_iff hM.2 t hN).mpr ht1
  have : ¬ (N + 1 ≤ Ultradifferentiable.quotCount M t) := fun h ↦ by
    have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos N)).mp h; linarith
  omega
/-- Right-continuity of `(quotCount M · : ℝ → ℝ)` at every `t : ℝ`. -/
theorem quotCount_cast_rightContinuous {M : ℕ → ℝ} (hM : IsLCWeight M) (t : ℝ) :
    ContinuousWithinAt (fun u : ℝ ↦ (Ultradifferentiable.quotCount M u : ℝ)) (Set.Ici t) t := by
  set N := Ultradifferentiable.quotCount M t
  have hmem : Set.Ico t (Ultradifferentiable.weightQuot M (N + 1)) ∈ 𝓝[Set.Ici t] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio (Ultradifferentiable.weightQuot M (N + 1)), isOpen_Iio,
      lt_weightQuot_quotCount_succ hM t, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  refine (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ (N : ℝ)) _ _).congr_of_eventuallyEq
    (Eventually.mono hmem fun u hu ↦ ?_) rfl
  have hge : N ≤ Ultradifferentiable.quotCount M u := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exact (hM.1.le_quotCount_iff hM.2 u hpos).mpr
        (((hM.1.le_quotCount_iff hM.2 t hpos).mp le_rfl).trans hu.1)
  have hlt : ¬ (N + 1 ≤ Ultradifferentiable.quotCount M u) := fun h ↦ by
    have := (hM.1.le_quotCount_iff hM.2 u (Nat.succ_pos N)).mp h; linarith [hu.2]
  simp [show Ultradifferentiable.quotCount M u = N by omega]
private lemma strictMonoOn_Ici_one_of_lt_succ {f : ℕ → ℝ} (h : ∀ k ≥ 1, f k < f (k + 1)) :
    StrictMonoOn f (Set.Ici 1) := fun i hi j _ hij ↦ by
  have hi1 : 1 ≤ i := hi
  induction j, hij using Nat.le_induction with
  | base => exact h i hi1
  | succ k hk ih =>
    have hk1 : 1 ≤ k := Nat.le_trans hi1 (Nat.le_of_succ_le hk)
    exact (ih (Set.mem_Ici.mpr hk1)).trans (h k hk1)
/-- Surjectivity of `quotCount M` on `[0, ∞)` is equivalent to strict monotonicity of
`weightQuot M` on `Set.Ici 1` (`Remark \ref{strictincrem}`). -/
theorem quotCount_surjOn_iff_strictMonoOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Set.SurjOn (Ultradifferentiable.quotCount M) (Set.Ici 0) Set.univ ↔
      StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1) := by
  constructor
  · intro hsurj; refine strictMonoOn_Ici_one_of_lt_succ fun j hj ↦ ?_
    obtain ⟨t, _, ht⟩ := hsurj (Set.mem_univ j)
    have hle := (hM.1.le_quotCount_iff hM.2 t hj).mp (by omega)
    exact lt_of_le_of_lt hle (ht ▸ lt_weightQuot_quotCount_succ hM t)
  · intro hstrict j _; cases j with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      by_contra hne; have hpos := Nat.pos_of_ne_zero hne
      linarith [(hM.1.le_quotCount_iff hM.2 0 hpos).mp le_rfl,
        hM.one_le_weightQuot (Ultradifferentiable.quotCount M 0)]
    | succ k =>
      refine ⟨Ultradifferentiable.weightQuot M (k + 1),
        (zero_le_one.trans (hM.one_le_weightQuot (k + 1))),
        quotCount_eq_of_mem_Ico hM (Nat.succ_pos k) le_rfl
          (hstrict (Nat.succ_pos k) (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self (k + 1)))⟩
/-- Surjectivity of `quotCount M` on `ℝ` is equivalent to strict monotonicity of
`weightQuot M` on `Set.Ici 1` (`Remark \ref{strictincrem}`). -/
theorem quotCount_surjective_iff_strictMono {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Function.Surjective (Ultradifferentiable.quotCount M) ↔
      StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1) := by
  rw [← quotCount_surjOn_iff_strictMonoOn hM]
  refine ⟨fun h j _ ↦ ?_, fun h j ↦ by obtain ⟨t, _, ht⟩ := h (Set.mem_univ j); exact ⟨t, ht⟩⟩
  obtain ⟨t, rfl⟩ := h j; by_cases ht : 0 ≤ t
  · exact ⟨t, ht, rfl⟩
  · refine ⟨0, le_rfl, ?_⟩; push Not at ht
    have hqc : ∀ u ≤ 0, Ultradifferentiable.quotCount M u = 0 := fun u hu ↦ by
      by_contra hne; have hpos := Nat.pos_of_ne_zero hne
      linarith [(hM.1.le_quotCount_iff hM.2 u hpos).mp le_rfl,
        hM.one_le_weightQuot (Ultradifferentiable.quotCount M u)]
    rw [hqc t ht.le, hqc 0 le_rfl]
/-- Any `IsLCWeight` sequence `M` is quotient-congruent to an `IsLCWeight` sequence `Mtilde` whose
quotients are strictly increasing on `Set.Ici 1` (`Remark \ref{strictincrem}`). -/
theorem exists_strictMono_weightQuot_quotCong {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ Mtilde : ℕ → ℝ, IsLCWeight Mtilde ∧ QuotCong M Mtilde ∧
      StrictMonoOn (Ultradifferentiable.weightQuot Mtilde) (Set.Ici 1) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2 - (1 / 2 : ℝ) ^ k
  let μtilde : ℕ → ℝ := fun k ↦ Ultradifferentiable.weightQuot M k * f k
  have hf_lt : ∀ {i j : ℕ}, 1 ≤ i → i < j → f i < f j := fun {i j} hi hij ↦ by
    simp only [f, show i ≠ 0 by omega, show j ≠ 0 by omega, ↓reduceIte]
    linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hij]
  have hf_bounds : ∀ k : ℕ, 1 ≤ f k ∧ f k ≤ 2 := fun k ↦ by
    cases k with
    | zero => simp [f]
    | succ m =>
      simp only [f, Nat.succ_ne_zero, ↓reduceIte]
      have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_pos m)
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      norm_num at h1; constructor <;> linarith
  have h0 : μtilde 0 = 1 := by simp [μtilde, f, weightQuot_zero_of_ne_zero (hM.ne_zero 0)]
  have h1 : 1 ≤ μtilde 1 := by
    have : (1 : ℝ) ≤ f 1 := (hf_bounds 1).1; nlinarith [hM.one_le_weightQuot 1]
  have hstrict : StrictMonoOn μtilde (Set.Ici 1) := fun i hi j _ hij ↦ calc
    μtilde i = Ultradifferentiable.weightQuot M i * f i := rfl
    _ < Ultradifferentiable.weightQuot M i * f j :=
        mul_lt_mul_of_pos_left (hf_lt hi hij) (hM.weightQuot_pos i)
    _ ≤ Ultradifferentiable.weightQuot M j * f j := mul_le_mul_of_nonneg_right
        (hM.weightQuot_mono hi hij.le) (lt_of_lt_of_le zero_lt_one (hf_bounds j).1).le
  have hmono : Monotone μtilde := monotone_nat_of_le_succ fun k ↦ by
    cases k with
    | zero => rw [h0]; exact h1
    | succ m => exact (hstrict (Nat.succ_pos m)
        (Set.mem_Ici.mpr (Nat.le_add_left 1 _)) (Nat.lt_succ_self (m + 1))).le
  have htend : Tendsto μtilde atTop atTop := tendsto_atTop_mono
    (fun k ↦ le_mul_of_one_le_right (hM.weightQuot_pos k).le (hf_bounds k).1) hM.tendsto_weightQuot
  obtain ⟨hLC, hq⟩ := isLCWeight_of_prod_quot h0 h1 hmono htend
  refine ⟨fun j ↦ ∏ k ∈ Finset.range (j + 1), μtilde k, hLC, ⟨1 / 2, 1, by norm_num, fun k ↦ ?_⟩,
    fun i hi j hj hij ↦ by rw [hq i, hq j]; exact hstrict hi hj hij⟩
  rw [hq k]; have hq_pos := hM.weightQuot_pos k
  have hfk_pos := lt_of_lt_of_le zero_lt_one (hf_bounds k).1
  rw [show Ultradifferentiable.weightQuot M k / (Ultradifferentiable.weightQuot M k * f k) =
      (f k)⁻¹ by field_simp [hq_pos.ne', hfk_pos.ne']]
  exact ⟨by simpa only [one_div] using (inv_le_inv₀ (by norm_num) hfk_pos).mpr (hf_bounds k).2,
    inv_le_one_of_one_le₀ (hf_bounds k).1⟩

/-! ### Abstract Braun–Meise–Taylor weight functions (`(\omega_0)`–`(\omega_4)`, `\mathcal{W}_0`) -/

/-- Condition `(\omega_0)`: continuous and non-decreasing on `[0, ∞)`, vanishing on `[0, 1]`, and
tending to `+∞`. -/
def IsWeightFunOmega0 (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ω t = 0) ∧ Tendsto ω atTop atTop
theorem isWeightFunOmega0_def (ω : ℝ → ℝ) :
    IsWeightFunOmega0 ω = (ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ω t = 0) ∧ Tendsto ω atTop atTop) := rfl
@[simp, grind =]
theorem isWeightFunOmega0_iff (ω : ℝ → ℝ) :
    IsWeightFunOmega0 ω ↔ ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ω t = 0) ∧ Tendsto ω atTop atTop := Iff.rfl
theorem IsWeightFunOmega0.continuousOn {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) :
    ContinuousOn ω (Set.Ici 0) := h.1
theorem IsWeightFunOmega0.monotoneOn {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) :
    MonotoneOn ω (Set.Ici 0) := h.2.1
theorem IsWeightFunOmega0.eq_zero_of_mem_Icc {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ω t = 0 := h.2.2.1 t ht
theorem IsWeightFunOmega0.tendsto_atTop {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) :
    Tendsto ω atTop atTop := h.2.2.2
theorem IsWeightFunOmega0.nonneg {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ω t := by
  by_cases ht1 : t ≤ 1
  · exact (h.eq_zero_of_mem_Icc ⟨ht, ht1⟩).ge
  · push Not at ht1
    simpa [h.eq_zero_of_mem_Icc ⟨zero_le_one, le_rfl⟩] using h.monotoneOn zero_le_one ht ht1.le
theorem IsWeightFunOmega0.eventually_pos {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) :
    ∀ᶠ t in atTop, 0 < ω t := h.tendsto_atTop.eventually (eventually_gt_atTop 0)

/-- Condition `(\omega_1)`: `ω (2 * t) = O(ω t)` as `t → +∞`, expressed explicitly. -/
def HasOmega1 (ω : ℝ → ℝ) : Prop := ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (2 * t) ≤ C * ω t
theorem hasOmega1_def (ω : ℝ → ℝ) :
    HasOmega1 ω = (∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (2 * t) ≤ C * ω t) := rfl
@[simp, grind =]
theorem hasOmega1_iff (ω : ℝ → ℝ) :
    HasOmega1 ω ↔ ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (2 * t) ≤ C * ω t := Iff.rfl

/-- When `ω` is eventually positive, `(\omega_1)` is equivalent to
`Filter.limsup (fun t ↦ ((ω (2 * t) / ω t : ℝ) : EReal)) atTop < ⊤`. -/
theorem hasOmega1_iff_limsup_lt_top {ω : ℝ → ℝ} (hpos : ∀ᶠ t in atTop, 0 < ω t) :
    HasOmega1 ω ↔ Filter.limsup (fun t : ℝ ↦ ((ω (2 * t) / ω t : ℝ) : EReal)) atTop < ⊤ := by
  constructor
  · rintro ⟨C, _, t₀, _, hC⟩
    have hev : ∀ᶠ t : ℝ in atTop, ((ω (2 * t) / ω t : ℝ) : EReal) ≤ (C : EReal) := by
      filter_upwards [hpos, eventually_ge_atTop t₀] with t ht ht₀
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ ht).mpr (hC t ht₀))
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top C)
  · intro hlt
    have hex : ∃ C : ℝ, 0 < C ∧
        Filter.limsup (fun t : ℝ ↦ ((ω (2 * t) / ω t : ℝ) : EReal)) atTop < (C : EReal) := by
      cases hL : Filter.limsup (fun t : ℝ ↦ ((ω (2 * t) / ω t : ℝ) : EReal)) atTop using EReal.rec
      · exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
      · rename_i r; exact ⟨max r 0 + 1, by positivity,
          EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])⟩
      · rw [hL] at hlt; exact False.elim (lt_irrefl (⊤ : EReal) hlt)
    rcases hex with ⟨C, hC0, hLC⟩
    rcases Filter.eventually_atTop.mp ((Filter.eventually_lt_of_limsup_lt hLC).and
      (hpos.and (eventually_ge_atTop (1 : ℝ)))) with ⟨t₀, ht₀⟩
    refine ⟨C, hC0, max t₀ 1, by positivity, fun t ht ↦ ?_⟩
    obtain ⟨hdiv, htpos, _⟩ := ht₀ t ((le_max_left t₀ 1).trans ht)
    exact (div_le_iff₀ htpos).mp (EReal.coe_lt_coe_iff.mp hdiv).le

theorem IsWeightFunOmega0.hasOmega1_iff_limsup_lt_top {ω : ℝ → ℝ} (h : IsWeightFunOmega0 ω) :
    HasOmega1 ω ↔ Filter.limsup (fun t : ℝ ↦ ((ω (2 * t) / ω t : ℝ) : EReal)) atTop < ⊤ :=
  Papers.arxiv_2301_11594.hasOmega1_iff_limsup_lt_top h.eventually_pos

/-- Condition `(\omega_3)`: `log t = o(ω t)` as `t → +∞`. -/
def HasOmega3 (ω : ℝ → ℝ) : Prop := Real.log =o[atTop] ω
theorem hasOmega3_def (ω : ℝ → ℝ) : HasOmega3 ω = (Real.log =o[atTop] ω) := rfl
@[simp, grind =]
theorem hasOmega3_iff (ω : ℝ → ℝ) : HasOmega3 ω ↔ Real.log =o[atTop] ω := Iff.rfl
/-- Exponential reparametrization `φ_ω(t) = ω(e^t)`. -/
noncomputable def phiOfWeight (ω : ℝ → ℝ) (t : ℝ) : ℝ := ω (Real.exp t)
theorem phiOfWeight_def (ω : ℝ → ℝ) (t : ℝ) : phiOfWeight ω t = ω (Real.exp t) := rfl
@[simp, grind =]
theorem phiOfWeight_apply (ω : ℝ → ℝ) (t : ℝ) : phiOfWeight ω t = ω (Real.exp t) := rfl
/-- Condition `(\omega_4)`: convexity of `t ↦ ω (exp t)` on `ℝ`. -/
def HasOmega4 (ω : ℝ → ℝ) : Prop := ConvexOn ℝ Set.univ (phiOfWeight ω)
theorem hasOmega4_def (ω : ℝ → ℝ) : HasOmega4 ω = ConvexOn ℝ Set.univ (phiOfWeight ω) := rfl
@[simp, grind =]
theorem hasOmega4_iff (ω : ℝ → ℝ) : HasOmega4 ω ↔ ConvexOn ℝ Set.univ (phiOfWeight ω) := Iff.rfl
/-- The Braun–Meise–Taylor class `\mathcal{W}_0` of weight functions satisfying `(\omega_0)`,
`(\omega_3)`, and `(\omega_4)`. -/
def IsWeightFunW0 (ω : ℝ → ℝ) : Prop := IsWeightFunOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω
theorem isWeightFunW0_def (ω : ℝ → ℝ) :
    IsWeightFunW0 ω = (IsWeightFunOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω) := rfl
@[simp, grind =]
theorem isWeightFunW0_iff (ω : ℝ → ℝ) :
    IsWeightFunW0 ω ↔ IsWeightFunOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω := Iff.rfl

/-- Exponential integral representation `\eqref{intreprvarphi}`:
`φ_{ω_M}(t) = ∫ u in 0..t, (quotCount M (exp u) : ℝ)` for `t ≥ 0`. -/
theorem assocWeight_phi_eq_integral {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    phiOfWeight (fun s ↦ Ultradifferentiable.assocWeight M |s|) t =
      ∫ u in (0 : ℝ)..t, (Ultradifferentiable.quotCount M (Real.exp u) : ℝ) := by
  rw [phiOfWeight_apply, abs_of_pos (Real.exp_pos t)]
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [assocWeight_eq_zero_of_le_one hM.1 zero_le_one le_rfl]
  · rw [hM.1.assocWeight_eq_sum_quotCount hM.2 (Real.exp_pos t)]
    have hspec := sum_ite_le_integral_eq (N := Ultradifferentiable.quotCount M (Real.exp t))
      (c := fun k ↦ Real.log (Ultradifferentiable.weightQuot M k))
      (fun u : ℝ ↦ (Ultradifferentiable.quotCount M (Real.exp u) : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun u hu ↦ by
        rw [Set.uIoo_of_le ht] at hu; dsimp only
        rw [quotCount_eq_sum_ite hM (Real.exp_le_exp.mpr hu.2.le)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.log_le_iff_le_exp (hM.weightQuot_pos k)])
      (fun k hk ↦ ⟨Real.log_nonneg (hM.one_le_weightQuot k),
        (Real.log_le_iff_le_exp (hM.weightQuot_pos k)).mpr
          ((hM.1.le_quotCount_iff hM.2 (Real.exp t) (Finset.mem_Icc.mp hk).1).mp
            (Finset.mem_Icc.mp hk).2), continuousOn_const⟩)
    rw [hspec.2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Real.log_div (Real.exp_pos t).ne' (hM.weightQuot_pos k).ne', Real.log_exp]

/-- For every `M` satisfying `IsLCWeight`, its symmetric associated weight `t ↦ ω_M(|t|)`
belongs to `\mathcal{W}_0`. -/
theorem IsLCWeight.isWeightFunW0_assocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsWeightFunW0 (fun t : ℝ ↦ Ultradifferentiable.assocWeight M |t|) := by
  let ω : ℝ → ℝ := fun t ↦ Ultradifferentiable.assocWeight M |t|
  have hω_eq : Set.EqOn ω (Ultradifferentiable.assocWeight M) (Set.Ici 0) :=
    fun t ht ↦ by simp only [ω, abs_of_nonneg ht]
  refine ⟨⟨(assocWeight_continuousOn hM).congr hω_eq, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs t ht hst; change ω s ≤ ω t; rw [hω_eq hs, hω_eq ht]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [assocWeight_zero hM.zero_eq]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      exacts [by rw [assocWeight_zero hM.zero_eq], hM.1.assocWeight_nonneg hM.2 ht_pos]
    · exact hM.1.monotoneOn_assocWeight hM.2 hs_pos (lt_of_lt_of_le hs_pos hst) hst
  · intro t ht; change ω t = 0; rw [hω_eq ht.1]; exact assocWeight_eq_zero_of_le_one hM.1 ht.1 ht.2
  · exact (hM.1.tendsto_assocWeight_atTop hM.2).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hω_eq ht).symm)
  · rw [hasOmega3_iff, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (c⁻¹ + 1)
    filter_upwards [eventually_ge_atTop (max 2 ((M N) ^ 2))] with t ht
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht; have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog_MN : Real.log (M N) ≤ (1 / 2 : ℝ) * Real.log t := by
      have h := Real.log_le_log (pow_pos (hM.pos N) 2) ((le_max_right _ _).trans ht)
      rw [Real.log_pow] at h; norm_num at h; linarith
    have hw_ge : ((N : ℝ) - 1 / 2) * Real.log t ≤ ω t := by
      rw [hω_eq ht_pos.le]; have hle := hM.1.le_assocWeight hM.2 ht_pos N
      rw [Real.log_div (pow_pos ht_pos N).ne' (hM.ne_zero N), Real.log_pow] at hle; linarith
    have hinv_le : c⁻¹ * Real.log t ≤ ω t :=
      (mul_le_mul_of_nonneg_right (by linarith : c⁻¹ ≤ (N : ℝ) - 1 / 2) hlog_pos.le).trans hw_ge
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (le_trans (mul_nonneg (inv_pos.mpr hc).le hlog_pos.le) hinv_le)]
    exact (inv_mul_le_iff₀ hc).mp hinv_le
  · rw [hasOmega4_iff]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, phiOfWeight_apply, abs_of_pos (Real.exp_pos _)]
    rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_
    have hlog : ∀ z : ℝ, Real.log ((Real.exp z) ^ k / M k) = (k : ℝ) * z - Real.log (M k) :=
      fun z ↦ by rw [Real.log_div (pow_pos (Real.exp_pos z) k).ne' (hM.ne_zero k),
        Real.log_pow, Real.log_exp]
    have hx_le := hM.1.le_assocWeight hM.2 (Real.exp_pos x) k
    have hy_le := hM.1.le_assocWeight hM.2 (Real.exp_pos y) k
    rw [hlog] at hx_le hy_le ⊢
    have hmul : (k : ℝ) * (a * x + b * y) - Real.log (M k) =
        a * ((k : ℝ) * x - Real.log (M k)) + b * ((k : ℝ) * y - Real.log (M k)) := by
      have : Real.log (M k) = (a + b) * Real.log (M k) := by rw [hab, one_mul]
      linarith
    rw [hmul]; exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha)
      (mul_le_mul_of_nonneg_left hy_le hb)

end
end Papers.arxiv_2301_11594
