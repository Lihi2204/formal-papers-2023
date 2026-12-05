/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Orlicz Sequence Spaces, Projections, and Norm–Modular Comparisons

This module formalizes the foundational definitions, coordinate projections, norm–modular
comparison inequalities, and `ℓ_p` linear isometric identifications from Section 3 of H. Topalova
and N. Zlateva, *Perturbation Method in Orlicz Sequence Spaces* (`arXiv:2304.11647v1`), under
standard Lean axioms, building on the `MusielakOrliczSeq` library.

## Main declarations

* `Papers.arxiv_2304_11647.IsGeneralOrliczFunction`,
  `Papers.arxiv_2304_11647.IsDegenerateOrliczFunction`,
  `Papers.arxiv_2304_11647.isGeneralOrliczFunction_and_not_degenerate_iff`,
  `Papers.arxiv_2304_11647.degenerate_orlicz_exists_summable_iff_bddAbove`: general vs. degenerate
  and non-degenerate Orlicz functions on `[0, ∞)` and the degenerate collapse `ℓ_M ≡ ℓ_∞`.
* `Papers.arxiv_2304_11647.OrliczSeqSpace`, `Papers.arxiv_2304_11647.eSigma`,
  `Papers.arxiv_2304_11647.sigma`, `Papers.arxiv_2304_11647.tendsto_coord_zero`,
  `Papers.arxiv_2304_11647.mem_lInfty_and_exists_eSigma_lt_top_iff`: the Orlicz sequence space
  `ℓ_M` with its Luxemburg norm, extended and real modular functionals, inclusion `ℓ_M ⊆ c_0`, and
  bounded-sequence characterization.
* `Papers.arxiv_2304_11647.basisVec`, `Papers.arxiv_2304_11647.projN`,
  `Papers.arxiv_2304_11647.projComplN`: canonical unit vectors and coordinate projections `P_N`
  and `P_N^⊥` with norm bounds, finite-dimensional range, and modular additivity.
* `Papers.arxiv_2304_11647.exists_one_lt_norm_and_sigma_eq_norm_l1`,
  `Papers.arxiv_2304_11647.eSigma_le_norm_of_norm_le_one`,
  `Papers.arxiv_2304_11647.norm_le_eSigma_of_one_lt_norm`,
  `Papers.arxiv_2304_11647.one_lt_eSigma_of_one_lt_norm`,
  `Papers.arxiv_2304_11647.norm_lt_eSigma_of_one_lt_norm_of_strictConvexOn`,
  `Papers.arxiv_2304_11647.norm_le_one_iff_eSigma_le_one`: unit-ball and exterior norm-modular
  comparison inequalities together with the `ℓ_1` boundary witness.
* `Papers.arxiv_2304_11647.lpLinearIsometryEquiv`,
  `Papers.arxiv_2304_11647.l1LinearIsometryEquiv`: canonical linear isometric equivalences
  identifying `ℓ_p` (`1 ≤ p < ∞`) and `ℓ_1` with the corresponding power Orlicz sequence spaces.

## Source correspondence

Corresponds to the first half of Section 3 (`\label{sec:Orlicz}`, lines 281–318) of
`main.tex` (`arXiv:2304.11647v1`):
* General vs. degenerate Orlicz functions, `ℓ_M ≡ ℓ_∞` in the degenerate case, and `ℓ_M ⊂ c_0`
  in the non-degenerate case (lines 284–312).
* Coordinate projections `P_N` and `P_N^\bot` and modular `σ_M`.
* Norm–modular comparison (`\label{F}`, line 317).

## Formalization Notes

* Equation `(3.3)` displays strict inequality `σ_M(x) > ‖x‖` whenever `‖x‖ > 1`.
  For the linear Orlicz function `M(t) = t` (which is non-degenerate and satisfies `Δ₂` at zero,
  generating `ℓ_1`) and `x = 2 e_0`, one has `‖x‖ = 2 > 1` while `σ_M(x) = 2 = ‖x‖`; this
  statement discrepancy is recorded in `exists_one_lt_norm_and_sigma_eq_norm_l1`. For general
  non-degenerate Orlicz functions, convexity yields the non-strict inequality `‖x‖ ≤ σ_M(x)` and
  strict unit bound `1 < σ_M(x)` for `‖x‖ > 1` (`norm_le_eSigma_of_one_lt_norm`,
  `one_lt_eSigma_of_one_lt_norm`), which suffices for every downstream argument in the paper,
  while strict inequality `‖x‖ < σ_M(x)` holds whenever `M` is strictly convex on `[0, ∞)`
  (`norm_lt_eSigma_of_one_lt_norm_of_strictConvexOn`).
-/

@[expose] public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11647

/-! ### General vs. Non-Degenerate Orlicz Functions -/

section GeneralOrlicz

/-- A real function `M : ℝ → ℝ` is a *general Orlicz function* on `[0, ∞)` if it is continuous,
nondecreasing, and convex on `[0, ∞)`, vanishes at `0`, and diverges to `+∞` as `t → +∞`
(allowing degeneracy near `0`). -/
def IsGeneralOrliczFunction (M : ℝ → ℝ) : Prop :=
  ContinuousOn M (Set.Ici 0) ∧ MonotoneOn M (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) M ∧
    M 0 = 0 ∧ Filter.Tendsto M Filter.atTop Filter.atTop

/-- Definitional unfolding of `IsGeneralOrliczFunction`. -/
theorem isGeneralOrliczFunction_def (M : ℝ → ℝ) :
    IsGeneralOrliczFunction M =
      (ContinuousOn M (Set.Ici 0) ∧ MonotoneOn M (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) M ∧
        M 0 = 0 ∧ Filter.Tendsto M Filter.atTop Filter.atTop) :=
  rfl

@[simp, grind =]
theorem isGeneralOrliczFunction_iff {M : ℝ → ℝ} :
    IsGeneralOrliczFunction M ↔
      ContinuousOn M (Set.Ici 0) ∧ MonotoneOn M (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) M ∧
        M 0 = 0 ∧ Filter.Tendsto M Filter.atTop Filter.atTop :=
  Iff.rfl

/-- A function `M : ℝ → ℝ` is *degenerate* if `M t = 0` for some `t > 0`. -/
def IsDegenerateOrliczFunction (M : ℝ → ℝ) : Prop :=
  ∃ t > (0 : ℝ), M t = 0

/-- Definitional unfolding of `IsDegenerateOrliczFunction`. -/
theorem isDegenerateOrliczFunction_def (M : ℝ → ℝ) :
    IsDegenerateOrliczFunction M = (∃ t > (0 : ℝ), M t = 0) :=
  rfl

@[simp, grind =]
theorem isDegenerateOrliczFunction_iff {M : ℝ → ℝ} :
    IsDegenerateOrliczFunction M ↔ ∃ t > (0 : ℝ), M t = 0 :=
  Iff.rfl

/-- A real function on `[0, ∞)` is a non-degenerate general Orlicz function if and only if it
satisfies `MusielakOrliczSeq.IsOrliczFunction`. -/
theorem isGeneralOrliczFunction_and_not_degenerate_iff {M : ℝ → ℝ} :
    IsGeneralOrliczFunction M ∧ ¬ IsDegenerateOrliczFunction M ↔
      MusielakOrliczSeq.IsOrliczFunction M := by
  rw [isGeneralOrliczFunction_iff, isDegenerateOrliczFunction_iff,
    MusielakOrliczSeq.isOrliczFunction_iff]
  constructor
  · rintro ⟨⟨hcont, hmono, hconv, h0, _⟩, hnd⟩
    refine ⟨hcont, hconv, h0, fun t ht ↦ ?_⟩
    have hnonneg : 0 ≤ M t := h0 ▸ hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
    exact lt_of_le_of_ne hnonneg fun heq ↦ hnd ⟨t, ht, heq.symm⟩
  · intro hO
    let Φ : MusielakOrliczSeq.OrliczFun := MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction M hO
    have hcoe : (Φ : ℝ → ℝ) = M := by
      ext t
      exact MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction_apply M hO t
    refine ⟨⟨hO.1, hcoe ▸ Φ.monotoneOn, hO.2.1, hO.2.2.1, hcoe ▸ Φ.tendsto_atTop⟩, ?_⟩
    rintro ⟨t, ht, hMt⟩
    exact (hO.2.2.2 t ht).ne' hMt

/-- For a degenerate general Orlicz function `M`, a real sequence `x : ℕ → ℝ` admits a positive
scaling `ρ > 0` making `n ↦ M (|x n| / ρ)` summable if and only if `n ↦ |x n|` is bounded above
(the degenerate Orlicz space coincides as a set with `ℓ_∞`). -/
theorem degenerate_orlicz_exists_summable_iff_bddAbove {M : ℝ → ℝ}
    (hM : IsGeneralOrliczFunction M) (hdeg : IsDegenerateOrliczFunction M) (x : ℕ → ℝ) :
    (∃ ρ > (0 : ℝ), Summable fun n : ℕ ↦ M (|x n| / ρ)) ↔
      BddAbove (Set.range fun n : ℕ ↦ |x n|) := by
  obtain ⟨_, hmono, _, h0, htop⟩ := hM
  obtain ⟨t₀, ht₀, hMt₀⟩ := hdeg
  constructor
  · rintro ⟨ρ, hρ, hsum⟩
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.1 htop 1
    have hev : ∀ᶠ n in atTop, M (|x n| / ρ) < 1 :=
      hsum.tendsto_atTop_zero (Iio_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set B₁ : ℝ := ∑ i ∈ Finset.range N, |x i|
    set B₂ : ℝ := ρ * max 0 T
    refine ⟨max B₁ B₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · refine (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i))
        (Finset.mem_range.2 hn)).trans (le_max_left _ _)
    · have hn' : N ≤ n := le_of_not_gt hn
      have hlt : |x n| / ρ < max 0 T := by
        by_contra hge
        push Not at hge
        have hMT : 1 ≤ M (|x n| / ρ) := hT _ ((le_max_right 0 T).trans hge)
        linarith [hN n hn']
      have hmul : |x n| ≤ B₂ := by
        simpa [B₂, mul_comm] using (div_lt_iff₀ hρ).1 hlt |>.le
      exact hmul.trans (le_max_right _ _)
  · rintro ⟨B, hB⟩
    set R : ℝ := max 1 B
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 B)
    have hρ : 0 < R / t₀ := div_pos hR ht₀
    refine ⟨R / t₀, hρ, ?_⟩
    have hzero : (fun n : ℕ ↦ M (|x n| / (R / t₀))) = 0 := by
      ext n
      have hxn : |x n| ≤ R := (hB ⟨n, rfl⟩).trans (le_max_right 1 B)
      have hdiv_nonneg : 0 ≤ |x n| / (R / t₀) := div_nonneg (abs_nonneg _) hρ.le
      have hdiv_le : |x n| / (R / t₀) ≤ t₀ := by
        rw [div_le_iff₀ hρ]
        calc |x n| ≤ R := hxn
          _ = t₀ * (R / t₀) := by field_simp [ht₀.ne']
      have hlow : 0 ≤ M (|x n| / (R / t₀)) :=
        h0 ▸ hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hdiv_nonneg) hdiv_nonneg
      have hhigh : M (|x n| / (R / t₀)) ≤ 0 :=
        hMt₀ ▸ hmono (mem_Ici.2 hdiv_nonneg) (mem_Ici.2 ht₀.le) hdiv_le
      exact le_antisymm hhigh hlow
    rw [hzero]
    exact summable_zero

end GeneralOrlicz

/-! ### Canonical Orlicz Sequence Space, Modulars, and Coordinate Projections -/

section SpaceAndProjections

/-- The real Orlicz sequence space `ℓ_M` associated to a non-degenerate Orlicz function `M`,
equipped with the Luxemburg norm. -/
abbrev OrliczSeqSpace (M : MusielakOrliczSeq.OrliczFun) : Type :=
  MusielakOrliczSeq.LargeModularSeq (fun _ : ℕ ↦ M) ℝ

/-- The extended-real Orlicz modular `σ_M(x) = ∑' n, ENNReal.ofReal (M |x n|) ∈ [0, ∞]`. -/
noncomputable def eSigma (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) : ℝ≥0∞ :=
  MusielakOrliczSeq.seqModular (fun _ : ℕ ↦ M) x

/-- Definitional unfolding of `eSigma`. -/
theorem eSigma_def (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) :
    eSigma M x = MusielakOrliczSeq.seqModular (fun _ : ℕ ↦ M) x :=
  rfl

/-- Explicit series formula for `eSigma`. -/
theorem eSigma_eq_tsum (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) :
    eSigma M x = ∑' n : ℕ, ENNReal.ofReal (M |x n|) := by
  simp [eSigma_def, MusielakOrliczSeq.seqModular_def, Real.norm_eq_abs]

@[simp]
theorem eSigma_zero (M : MusielakOrliczSeq.OrliczFun) : eSigma M 0 = 0 :=
  MusielakOrliczSeq.seqModular_zero (fun _ : ℕ ↦ M)

@[simp]
theorem eSigma_neg (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) :
    eSigma M (-x) = eSigma M x :=
  MusielakOrliczSeq.seqModular_neg (fun _ : ℕ ↦ M) x

/-- The real-valued Orlicz modular `σ_M(x) = ∑' n, M |x n|`. -/
noncomputable def sigma (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, M |x n|

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) :
    sigma M x = ∑' n : ℕ, M |x n| :=
  rfl

@[simp]
theorem sigma_zero (M : MusielakOrliczSeq.OrliczFun) : sigma M 0 = 0 := by
  simp [sigma_def]

@[simp]
theorem sigma_neg (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) :
    sigma M (-x) = sigma M x := by
  simp [sigma_def]

/-- The real Orlicz modular `sigma M x` is always nonnegative. -/
theorem sigma_nonneg (M : MusielakOrliczSeq.OrliczFun) (x : ℕ → ℝ) : 0 ≤ sigma M x :=
  tsum_nonneg fun n ↦ M.nonneg (abs_nonneg (x n))

/-- `eSigma M x` is finite if and only if `n ↦ M |x n|` is summable in `ℝ`. -/
theorem eSigma_lt_top_iff {M : MusielakOrliczSeq.OrliczFun} {x : ℕ → ℝ} :
    eSigma M x < ⊤ ↔ Summable fun n : ℕ ↦ M |x n| := by
  simpa [eSigma_def, Real.norm_eq_abs] using
    MusielakOrliczSeq.seqModular_lt_top_iff (fun _ : ℕ ↦ M) x

/-- When `n ↦ M |x n|` is summable, `eSigma M x` equals `ENNReal.ofReal (sigma M x)`. -/
theorem eSigma_eq_ofReal_sigma {M : MusielakOrliczSeq.OrliczFun} {x : ℕ → ℝ}
    (h : Summable fun n : ℕ ↦ M |x n|) :
    eSigma M x = ENNReal.ofReal (sigma M x) := by
  have hnorm : Summable fun n : ℕ ↦ M ‖x n‖ := by simpa [Real.norm_eq_abs] using h
  simpa [eSigma_def, sigma_def, Real.norm_eq_abs] using
    MusielakOrliczSeq.seqModular_eq_ofReal_tsum (Φ := fun _ : ℕ ↦ M) hnorm

private lemma tendsto_zero_of_memLargeModularSeq {M : MusielakOrliczSeq.OrliczFun} {x : ℕ → ℝ}
    (hx : MusielakOrliczSeq.MemLargeModularSeq (fun _ : ℕ ↦ M) x) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  obtain ⟨ρ, hρ, hsum⟩ :=
    (MusielakOrliczSeq.memLargeModularSeq_iff_summable (fun _ : ℕ ↦ M) x).1 hx
  have htendM : Tendsto (fun n : ℕ ↦ M (|x n| / ρ)) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero
  have hcont_inv : ContinuousWithinAt M.inv (Ici 0) 0 := M.continuousOn_inv 0 (mem_Ici.2 le_rfl)
  have htend_inv : Tendsto (fun n : ℕ ↦ M.inv (M (|x n| / ρ))) atTop (nhds (M.inv 0)) :=
    hcont_inv.tendsto.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htendM
      (Eventually.of_forall fun n ↦ M.nonneg (div_nonneg (abs_nonneg _) hρ.le))
  rw [M.inv_zero] at htend_inv
  have htend_div : Tendsto (fun n : ℕ ↦ |x n| / ρ) atTop (nhds 0) :=
    htend_inv.congr fun n ↦ M.inv_apply (div_nonneg (abs_nonneg _) hρ.le)
  have htend_abs : Tendsto (fun n : ℕ ↦ |x n|) atTop (nhds 0) := by
    simpa [div_mul_cancel₀ _ hρ.ne'] using htend_div.mul_const ρ
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using htend_abs)

/-- Every element `x` of a non-degenerate Orlicz sequence space `ℓ_M` has coordinates tending to
`0` (`ℓ_M ⊆ c_0`). -/
theorem tendsto_coord_zero {M : MusielakOrliczSeq.OrliczFun} (x : OrliczSeqSpace M) :
    Filter.Tendsto (fun n : ℕ ↦ x n) Filter.atTop (nhds 0) :=
  tendsto_zero_of_memLargeModularSeq x.memLargeModularSeq

/-- A real sequence `x : ℕ → ℝ` is bounded and satisfies `eSigma M (x / ρ) < ⊤` for some `ρ > 0`
if and only if `x` belongs to the Orlicz sequence space `ℓ_M` (since finite scaled modular for a
non-degenerate Orlicz function automatically implies `x ∈ c_0 ⊆ ℓ_∞`). -/
theorem mem_lInfty_and_exists_eSigma_lt_top_iff {M : MusielakOrliczSeq.OrliczFun} (x : ℕ → ℝ) :
    (BddAbove (Set.range fun n : ℕ ↦ |x n|) ∧
      ∃ ρ > (0 : ℝ), eSigma M (fun n ↦ x n / ρ) < ⊤) ↔
      MusielakOrliczSeq.MemLargeModularSeq (fun _ : ℕ ↦ M) x := by
  have heq : (∃ ρ > (0 : ℝ), eSigma M (fun n ↦ x n / ρ) < ⊤) ↔
      MusielakOrliczSeq.MemLargeModularSeq (fun _ : ℕ ↦ M) x := by
    rw [MusielakOrliczSeq.memLargeModularSeq_iff]
    refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ?_
    simp [eSigma_def, smul_eq_mul, inv_mul_eq_div]
  refine ⟨fun h ↦ heq.1 h.2, fun hx ↦ ⟨?_, heq.2 hx⟩⟩
  have htend : Tendsto (fun n : ℕ ↦ |x n|) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using (tendsto_zero_of_memLargeModularSeq hx).norm
  exact htend.bddAbove_range

/-- The `n`-th canonical unit vector `e_n` in `OrliczSeqSpace M`. -/
noncomputable def basisVec (M : MusielakOrliczSeq.OrliczFun) (n : ℕ) : OrliczSeqSpace M :=
  (MusielakOrliczSeq.SmallModularSeq.single (fun _ : ℕ ↦ M) ℝ n).toLarge

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def (M : MusielakOrliczSeq.OrliczFun) (n : ℕ) :
    basisVec M n = (MusielakOrliczSeq.SmallModularSeq.single (fun _ : ℕ ↦ M) ℝ n).toLarge :=
  rfl

@[simp, grind =]
theorem basisVec_apply (M : MusielakOrliczSeq.OrliczFun) (n i : ℕ) :
    basisVec M n i = if i = n then 1 else 0 := by
  rw [basisVec_def, MusielakOrliczSeq.SmallModularSeq.toLarge_apply,
    MusielakOrliczSeq.SmallModularSeq.single_apply, Pi.single_apply]

/-- Diagonal coordinate evaluation of `basisVec M n`. -/
theorem basisVec_apply_self (M : MusielakOrliczSeq.OrliczFun) (n : ℕ) :
    basisVec M n n = 1 := by
  simp

/-- Off-diagonal coordinate evaluation of `basisVec M n`. -/
theorem basisVec_apply_ne (M : MusielakOrliczSeq.OrliczFun) {n i : ℕ} (h : i ≠ n) :
    basisVec M n i = 0 := by
  simp [h]

/-- Exact Luxemburg norm of the canonical unit vector: `‖basisVec M n‖ = (M.inv 1)⁻¹`. -/
theorem norm_basisVec (M : MusielakOrliczSeq.OrliczFun) (n : ℕ) :
    ‖basisVec M n‖ = (M.inv 1)⁻¹ := by
  have heq : basisVec M n = MusielakOrliczSeq.SmallModularSeq.toLargeLI
      (MusielakOrliczSeq.SmallModularSeq.single (fun _ : ℕ ↦ M) ℝ n) := rfl
  rw [heq, LinearIsometry.norm_map, MusielakOrliczSeq.SmallModularSeq.norm_single]

private lemma norm_le_of_abs_le {M : MusielakOrliczSeq.OrliczFun}
    {y x : OrliczSeqSpace M} (hle : ∀ i, |y i| ≤ |x i|) : ‖y‖ ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y = 0 := DFunLike.ext y 0 fun i ↦ abs_nonpos_iff.1 (by simpa using hle i)
    simp [hy]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one hxpos]
    refine (MusielakOrliczSeq.seqModular_mono fun i ↦ ?_).trans
      (MusielakOrliczSeq.LargeModularSeq.seqModular_div_norm_le_one hx)
    simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hxpos]
    exact mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.2 hxpos.le)

/-- Coordinate projection `P_N` onto the first `N` coordinates (`i < N`) on `OrliczSeqSpace M`. -/
noncomputable def projN (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) :
    OrliczSeqSpace M →L[ℝ] OrliczSeqSpace M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ if i < N then x i else 0, by
        obtain ⟨ρ, hρ, hmod⟩ :=
          (MusielakOrliczSeq.memLargeModularSeq_iff (fun _ : ℕ ↦ M) x).1 x.memLargeModularSeq
        refine (MusielakOrliczSeq.memLargeModularSeq_iff (fun _ : ℕ ↦ M) _).2 ⟨ρ, hρ, ?_⟩
        refine (MusielakOrliczSeq.seqModular_mono fun i ↦ ?_).trans_lt hmod
        simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hρ]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ.le)
        split_ifs <;> simp [abs_nonneg]⟩
      map_add' := fun x y ↦ DFunLike.ext _ _ fun i ↦ by
        simp only [MusielakOrliczSeq.LargeModularSeq.coe_mk,
          MusielakOrliczSeq.LargeModularSeq.coe_add]
        split_ifs <;> simp
      map_smul' := fun c x ↦ DFunLike.ext _ _ fun i ↦ by
        simp only [MusielakOrliczSeq.LargeModularSeq.coe_mk,
          MusielakOrliczSeq.LargeModularSeq.coe_smul, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_zero, norm_le_zero_iff]
        exact DFunLike.ext _ _ fun _ ↦ by simp
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
        rw [MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one hxpos]
        refine (MusielakOrliczSeq.seqModular_mono fun i ↦ ?_).trans
          (MusielakOrliczSeq.LargeModularSeq.seqModular_div_norm_le_one hx)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [MusielakOrliczSeq.LargeModularSeq.coe_mk, Real.norm_eq_abs, smul_eq_mul,
          abs_mul, abs_inv, abs_of_pos hxpos]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hxpos.le)
        split_ifs <;> simp [abs_nonneg])

@[simp, grind =]
theorem projN_apply (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) (i : ℕ) :
    projN M N x i = if i < N then x i else 0 :=
  rfl

/-- Expansion of `projN M N x` in the canonical unit vectors `basisVec M i` (`i < N`). -/
theorem projN_eq_sum_basisVec (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) :
    projN M N x = ∑ i ∈ Finset.range N, x i • basisVec M i :=
  DFunLike.ext _ _ fun j ↦ by
    simp [MusielakOrliczSeq.LargeModularSeq.coe_sum, Finset.mem_range]

/-- `projN M N` is norm-contractive: `‖projN M N x‖ ≤ ‖x‖`. -/
theorem norm_projN_le (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) :
    ‖projN M N x‖ ≤ ‖x‖ :=
  norm_le_of_abs_le fun i ↦ by
    rw [projN_apply]
    split_ifs <;> simp [abs_nonneg]

/-- The range of the coordinate projection `projN M N` is finite-dimensional. -/
theorem finiteDimensional_range_projN (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) :
    FiniteDimensional ℝ
      (LinearMap.range (projN M N : OrliczSeqSpace M →ₗ[ℝ] OrliczSeqSpace M)) := by
  let S : Set (OrliczSeqSpace M) := basisVec M '' (Finset.range N : Set ℕ)
  have hSfin : S.Finite := (Finset.finite_toSet (Finset.range N)).image (basisVec M)
  have : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    FiniteDimensional.span_of_finite ℝ hSfin
  have hle : LinearMap.range (projN M N : OrliczSeqSpace M →ₗ[ℝ] OrliczSeqSpace M) ≤
      Submodule.span ℝ S := by
    rintro _ ⟨x, rfl⟩
    change projN M N x ∈ Submodule.span ℝ S
    rw [projN_eq_sum_basisVec]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- Complementary tail projection `P_N^⊥ = id - P_N` onto coordinates `i ≥ N`. -/
noncomputable def projComplN (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) :
    OrliczSeqSpace M →L[ℝ] OrliczSeqSpace M :=
  ContinuousLinearMap.id ℝ (OrliczSeqSpace M) - projN M N

/-- Definitional unfolding of `projComplN`. -/
theorem projComplN_def (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) :
    projComplN M N = ContinuousLinearMap.id ℝ (OrliczSeqSpace M) - projN M N :=
  rfl

@[simp, grind =]
theorem projComplN_apply (M : MusielakOrliczSeq.OrliczFun) (N : ℕ)
    (x : OrliczSeqSpace M) (i : ℕ) :
    projComplN M N x i = if i < N then 0 else x i := by
  change (x - projN M N x) i = if i < N then 0 else x i
  rw [MusielakOrliczSeq.LargeModularSeq.coe_sub, projN_apply]
  split_ifs <;> simp

@[simp]
theorem projN_add_projComplN (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) :
    projN M N x + projComplN M N x = x :=
  add_sub_cancel _ _

/-- `projComplN M N` is norm-contractive: `‖projComplN M N x‖ ≤ ‖x‖`. -/
theorem norm_projComplN_le (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) :
    ‖projComplN M N x‖ ≤ ‖x‖ :=
  norm_le_of_abs_le fun i ↦ by
    rw [projComplN_apply]
    split_ifs <;> simp [abs_nonneg]

/-- Extended modular additivity across `projN` and `projComplN`. -/
theorem eSigma_eq_add_proj (M : MusielakOrliczSeq.OrliczFun) (N : ℕ) (x : OrliczSeqSpace M) :
    eSigma M x = eSigma M (projN M N x) + eSigma M (projComplN M N x) := by
  rw [eSigma_eq_tsum, eSigma_eq_tsum, eSigma_eq_tsum, ← tsum_add]
  refine tsum_congr fun i ↦ ?_
  rw [projN_apply, projComplN_apply]
  split_ifs <;> simp

/-- Real modular additivity across `projN` and `projComplN` whenever `n ↦ M |x n|` is summable. -/
theorem sigma_eq_add_proj {M : MusielakOrliczSeq.OrliczFun} (N : ℕ) {x : OrliczSeqSpace M}
    (hx : Summable fun n : ℕ ↦ M |x n|) :
    sigma M x = sigma M (projN M N x) + sigma M (projComplN M N x) := by
  have hsumN : Summable fun n : ℕ ↦ M |projN M N x n| :=
    Summable.of_nonneg_of_le (fun n ↦ M.nonneg (abs_nonneg _))
      (fun n ↦ by rw [projN_apply]; split_ifs <;> simp [M.nonneg (abs_nonneg _)]) hx
  have hsumC : Summable fun n : ℕ ↦ M |projComplN M N x n| :=
    Summable.of_nonneg_of_le (fun n ↦ M.nonneg (abs_nonneg _))
      (fun n ↦ by rw [projComplN_apply]; split_ifs <;> simp [M.nonneg (abs_nonneg _)]) hx
  rw [sigma_def, sigma_def, sigma_def, ← hsumN.tsum_add hsumC]
  refine tsum_congr fun i ↦ ?_
  rw [projN_apply, projComplN_apply]
  split_ifs <;> simp

end SpaceAndProjections

/-! ### Norm-Modular Comparison Inequalities and Boundary Witness -/

section NormModularComparison

/-- Boundary witness on `ℓ_1` (`M(t) = t`): `M` is non-degenerate and satisfies `Δ₂` at zero, yet
for `x = 2 • e_0` one has `‖x‖ = 2 > 1` and `sigma M x = ‖x‖` (refuting strict inequality
`σ_M(x) > ‖x‖` for `‖x‖ > 1` without strict convexity). -/
theorem exists_one_lt_norm_and_sigma_eq_norm_l1 :
    (MusielakOrliczSeq.OrliczFun.power 1 le_rfl).Delta2AtZero ∧
      ∃ x : OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power 1 le_rfl),
        1 < ‖x‖ ∧
          sigma (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) x = ‖x‖ ∧
          eSigma (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) x = ENNReal.ofReal ‖x‖ := by
  let M := MusielakOrliczSeq.OrliczFun.power 1 le_rfl
  refine ⟨(MusielakOrliczSeq.OrliczFun.globalDelta2_power le_rfl).delta2AtZero, ?_⟩
  set x : OrliczSeqSpace M := (2 : ℝ) • basisVec M 0
  have hxnorm : ‖x‖ = 2 := by
    rw [norm_smul, norm_basisVec, Real.norm_of_nonneg two_pos.le,
      MusielakOrliczSeq.OrliczFun.inv_power_one, inv_one, mul_one]
  have hterm : (fun n : ℕ ↦ M |x n|) = fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0 := by
    ext n
    simp only [x, M, MusielakOrliczSeq.LargeModularSeq.coe_smul, basisVec_apply,
      MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_one]
    split_ifs <;> norm_num
  have hsum : Summable fun n : ℕ ↦ M |x n| := by
    rw [hterm]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦
      ite_eq_right (Finset.notMem_singleton.1 hn)
  have hsigma : sigma M x = 2 := by
    rw [sigma_def, hterm, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  refine ⟨x, by linarith, ?_, ?_⟩
  · rw [hsigma, hxnorm]
  · rw [eSigma_eq_ofReal_sigma hsum, hsigma, hxnorm]

/-- On the closed unit ball `‖x‖ ≤ 1`, the extended modular is bounded above by the norm:
`eSigma M x ≤ ENNReal.ofReal ‖x‖`. -/
theorem eSigma_le_norm_of_norm_le_one {M : MusielakOrliczSeq.OrliczFun} {x : OrliczSeqSpace M}
    (hx : ‖x‖ ≤ 1) : eSigma M x ≤ ENNReal.ofReal ‖x‖ :=
  MusielakOrliczSeq.LargeModularSeq.seqModular_le_norm hx

/-- Unit-ball equivalence: `‖x‖ ≤ 1 ↔ eSigma M x ≤ 1`. -/
theorem norm_le_one_iff_eSigma_le_one {M : MusielakOrliczSeq.OrliczFun} (x : OrliczSeqSpace M) :
    ‖x‖ ≤ 1 ↔ eSigma M x ≤ 1 := by
  simpa [eSigma_def] using
    MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one zero_lt_one x

/-- Outside the closed unit ball (`1 < ‖x‖`), the norm is bounded above by the extended modular:
`ENNReal.ofReal ‖x‖ ≤ eSigma M x`. -/
theorem norm_le_eSigma_of_one_lt_norm {M : MusielakOrliczSeq.OrliczFun} {x : OrliczSeqSpace M}
    (hx : 1 < ‖x‖) : ENNReal.ofReal ‖x‖ ≤ eSigma M x := by
  by_contra hlt
  push Not at hlt
  have hne_top : eSigma M x ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  set s : ℝ := (eSigma M x).toReal
  have hs_eq : eSigma M x = ENNReal.ofReal s := (ENNReal.ofReal_toReal hne_top).symm
  have hs_lt : s < ‖x‖ := by
    rw [hs_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hx)).1 hlt
  set m : ℝ := max 1 s
  have hm_lt : m < ‖x‖ := max_lt hx hs_lt
  set r : ℝ := (m + ‖x‖) / 2 with hr_def
  have hm_le_r : m < r := by linarith
  have hr_lt_x : r < ‖x‖ := by linarith
  have hr1 : 1 < r := (le_max_left 1 s).trans_lt hm_le_r
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hgt_one : 1 < MusielakOrliczSeq.seqModular (fun _ : ℕ ↦ M) (fun n ↦ (r⁻¹ : ℝ) • x n) := by
    by_contra hle
    push Not at hle
    have hxle : ‖x‖ ≤ r :=
      (MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one hr0 x).2 hle
    linarith
  have hrinv_norm : ‖(r⁻¹ : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
    exact inv_le_one_of_one_le₀ hr1.le
  have hscale := MusielakOrliczSeq.seqModular_smul_le (fun _ : ℕ ↦ M) hrinv_norm (x : ℕ → ℝ)
  have hs_le_r : s < r := (le_max_right 1 s).trans_lt hm_le_r
  have hle_one : ENNReal.ofReal ‖(r⁻¹ : ℝ)‖ * eSigma M x ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr0.le), hs_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hr0).2 (hs_le_r.le.trans_eq (mul_one r).symm))
  exact not_lt_of_ge (hscale.trans hle_one) hgt_one

/-- Whenever `1 < ‖x‖`, one has `1 < eSigma M x`. -/
theorem one_lt_eSigma_of_one_lt_norm {M : MusielakOrliczSeq.OrliczFun} {x : OrliczSeqSpace M}
    (hx : 1 < ‖x‖) : 1 < eSigma M x := by
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal ‖x‖ := ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hx) |>.2 hx
    _ ≤ eSigma M x := norm_le_eSigma_of_one_lt_norm hx

/-- When `M` is strictly convex on `[0, ∞)`, strict exterior inequality holds:
`1 < ‖x‖ → ENNReal.ofReal ‖x‖ < eSigma M x`. -/
theorem norm_lt_eSigma_of_one_lt_norm_of_strictConvexOn {M : MusielakOrliczSeq.OrliczFun}
    (hM : StrictConvexOn ℝ (Set.Ici 0) M) {x : OrliczSeqSpace M} (hx : 1 < ‖x‖) :
    ENNReal.ofReal ‖x‖ < eSigma M x := by
  rcases eq_or_ne (eSigma M x) ⊤ with htop | hne_top
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  have hsum : Summable fun n : ℕ ↦ M |x n| := eSigma_lt_top_iff.1 (lt_top_iff_ne_top.2 hne_top)
  have hxne : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  set L : ℝ := ‖x‖
  have hLpos : 0 < L := zero_lt_one.trans hx
  have hLinv_pos : 0 < L⁻¹ := inv_pos.2 hLpos
  have hLinv_lt : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  obtain ⟨n₀, hn₀⟩ : ∃ n, x n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxne (DFunLike.ext x 0 hall)
  -- Show `∑' n, M (|x n| / L) ≥ 1` via right-continuity along `r_k = L - (L - 1) / (k + 2) → L`.
  let r : ℕ → ℝ := fun k ↦ L - (L - 1) / ((k : ℝ) + 2)
  have hr_gt1 : ∀ k, 1 < r k := fun k ↦ by
    have hdiv : (L - 1) / ((k : ℝ) + 2) < L - 1 :=
      div_lt_self (sub_pos.2 hx) (by linarith : (1 : ℝ) < (k : ℝ) + 2)
    dsimp only [r]
    linarith
  have hr_ltL : ∀ k, r k < L := fun k ↦ by
    have hpos : 0 < (L - 1) / ((k : ℝ) + 2) := div_pos (sub_pos.2 hx) (by positivity)
    dsimp only [r]
    linarith
  have hr_tend : Tendsto r atTop (nhds L) := by
    have hdiv0 : Tendsto (fun k : ℕ ↦ (L - 1) / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hcast
    simpa [r] using (tendsto_const_nhds (x := L)).sub hdiv0
  have hsum_rk : ∀ k, Summable fun n : ℕ ↦ M (|x n| / r k) := fun k ↦ by
    refine Summable.of_nonneg_of_le
      (fun n ↦ M.nonneg (div_nonneg (abs_nonneg _) (zero_lt_one.trans (hr_gt1 k)).le))
      (fun n ↦ ?_) hsum
    exact M.monotoneOn (div_nonneg (abs_nonneg _) (zero_lt_one.trans (hr_gt1 k)).le)
      (abs_nonneg _) (div_le_self (abs_nonneg _) (hr_gt1 k).le)
  have hge1_rk : ∀ k, 1 ≤ ∑' n : ℕ, M (|x n| / r k) := fun k ↦ by
    have hrk0 : 0 < r k := zero_lt_one.trans (hr_gt1 k)
    have hnot : ¬ ‖x‖ ≤ r k := not_le.2 (hr_ltL k)
    rw [MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one hrk0] at hnot
    push Not at hnot
    have heq : MusielakOrliczSeq.seqModular (fun _ : ℕ ↦ M) (fun n ↦ ((r k)⁻¹ : ℝ) • x n) =
        ENNReal.ofReal (∑' n : ℕ, M (|x n| / r k)) := by
      have hsum' : Summable fun n : ℕ ↦ M ‖((r k)⁻¹ : ℝ) • x n‖ := by
        simpa [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hrk0, inv_mul_eq_div]
          using hsum_rk k
      simpa [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hrk0, inv_mul_eq_div]
        using MusielakOrliczSeq.seqModular_eq_ofReal_tsum (Φ := fun _ : ℕ ↦ M) hsum'
    rw [heq, ← ENNReal.ofReal_one] at hnot
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 hnot |>.le
  have htend_tsum :
      Tendsto (fun k : ℕ ↦ ∑' n : ℕ, M (|x n| / r k)) atTop (nhds (∑' n : ℕ, M (|x n| / L))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_)
      (Eventually.of_forall fun k n ↦ ?_)
    · have hdiv_tend : Tendsto (fun k : ℕ ↦ |x n| / r k) atTop (nhds (|x n| / L)) :=
        tendsto_const_nhds.div hr_tend hLpos.ne'
      exact (M.continuousOn (|x n| / L) (div_nonneg (abs_nonneg _) hLpos.le)).tendsto.comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_tend
          (Eventually.of_forall fun k ↦
            div_nonneg (abs_nonneg _) (zero_lt_one.trans (hr_gt1 k)).le)
    · rw [Real.norm_of_nonneg (M.nonneg (div_nonneg (abs_nonneg _)
        (zero_lt_one.trans (hr_gt1 k)).le))]
      exact M.monotoneOn (div_nonneg (abs_nonneg _) (zero_lt_one.trans (hr_gt1 k)).le)
        (abs_nonneg _) (div_le_self (abs_nonneg _) (hr_gt1 k).le)
  have hge1_L : 1 ≤ ∑' n : ℕ, M (|x n| / L) :=
    ge_of_tendsto htend_tsum (Eventually.of_forall hge1_rk)
  -- Apply strict convexity at coordinate `n₀` and monotonicity/convexity elsewhere.
  have hsum_divL : Summable fun n : ℕ ↦ M (|x n| / L) :=
    Summable.of_nonneg_of_le (fun n ↦ M.nonneg (div_nonneg (abs_nonneg _) hLpos.le))
      (fun n ↦ M.monotoneOn (div_nonneg (abs_nonneg _) hLpos.le) (abs_nonneg _)
        (div_le_self (abs_nonneg _) hx.le)) hsum
  have hstrict_n0 : M (|x n₀| / L) < L⁻¹ * M |x n₀| := by
    have habs_pos : 0 < |x n₀| := abs_pos.2 hn₀
    have hsc := hM.2 (mem_Ici.2 habs_pos.le) (mem_Ici.2 le_rfl) habs_pos.ne'
      hLinv_pos (sub_pos.2 hLinv_lt) (add_sub_cancel L⁻¹ 1)
    simpa [smul_eq_mul, inv_mul_eq_div] using hsc
  have hle_all : ∀ n : ℕ, M (|x n| / L) ≤ L⁻¹ * M |x n| := fun n ↦ by
    simpa [div_eq_inv_mul] using M.map_mul_le hLinv_pos.le hLinv_lt.le (abs_nonneg _)
  have hlt_tsum : ∑' n : ℕ, M (|x n| / L) < ∑' n : ℕ, L⁻¹ * M |x n| :=
    Summable.tsum_lt_tsum hle_all hstrict_n0 hsum_divL (hsum.mul_left L⁻¹)
  have hOne_lt : 1 < L⁻¹ * sigma M x := by
    calc (1 : ℝ) ≤ ∑' n : ℕ, M (|x n| / L) := hge1_L
      _ < ∑' n : ℕ, L⁻¹ * M |x n| := hlt_tsum
      _ = L⁻¹ * sigma M x := by rw [tsum_mul_left, sigma_def]
  have hL_lt_sigma : L < sigma M x := by
    have hmul := mul_lt_mul_of_pos_left hOne_lt hLpos
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
  rw [eSigma_eq_ofReal_sigma hsum]
  exact (ENNReal.ofReal_lt_ofReal_iff (hLpos.trans hL_lt_sigma)).2 hL_lt_sigma

end NormModularComparison

/-! ### Canonical `ℓ_p` Linear Isometric Equivalence -/

section LpEquiv

private lemma luxemburgNorm_power_eq_tsum (p : ℝ) (hp : 1 ≤ p) {f : ℕ → ℝ}
    (hf : MusielakOrliczSeq.MemLargeModularSeq
      (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power p hp) f) :
    MusielakOrliczSeq.luxemburgNorm
      (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power p hp) f =
      (∑' n : ℕ, ‖f n‖ ^ p) ^ (1 / p) := by
  have hfam : (fun _ : ℕ ↦ (MusielakOrliczSeq.OrliczFun.power p hp).smul 1 zero_lt_one) =
      (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power p hp) :=
    funext fun _ ↦ MusielakOrliczSeq.OrliczFun.ext (funext fun t ↦ one_mul (t ^ p))
  have hf' : MusielakOrliczSeq.MemLargeModularSeq
      (fun _ : ℕ ↦ (MusielakOrliczSeq.OrliczFun.power p hp).smul 1 zero_lt_one) f := by
    rwa [hfam]
  have h := MusielakOrliczSeq.luxemburgNorm_weighted_power hp (fun _ : ℕ ↦ zero_lt_one) hf'
  simpa [hfam] using h

/-- Canonical `ℝ`-linear isometric equivalence between `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`
(`1 ≤ p`) and the power Orlicz sequence space `OrliczSeqSpace (OrliczFun.power p hp)`. -/
noncomputable def lpLinearIsometryEquiv (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ≃ₗᵢ[ℝ]
      OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power p hp) where
  toFun x := ⟨fun n ↦ x n, ⟨1, zero_lt_one, by
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
    have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact zero_lt_one.trans_le hp
    rw [MusielakOrliczSeq.seqModular_lt_top_iff]
    simpa [htoReal] using (memℓp_gen_iff hpos).1 (lp.memℓp x)⟩⟩
  invFun y := ⟨(fun n ↦ y n : PreLp fun _ : ℕ ↦ ℝ), by
    change Memℓp (fun n ↦ y n) (ENNReal.ofReal p)
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
    have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact zero_lt_one.trans_le hp
    obtain ⟨ρ, hρ, hsum⟩ :=
      (MusielakOrliczSeq.memLargeModularSeq_iff_summable _ (fun n ↦ y n)).1 y.memLargeModularSeq
    refine (memℓp_gen_iff hpos).2 ?_
    rw [htoReal]
    refine (hsum.mul_left (ρ ^ p)).congr fun n ↦ ?_
    simp only [MusielakOrliczSeq.OrliczFun.power_apply, Real.div_rpow (norm_nonneg (y n)) hρ.le p]
    field_simp [(Real.rpow_pos_of_pos hρ p).ne']⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  left_inv _ := lp.ext rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  norm_map' x := by
    change MusielakOrliczSeq.luxemburgNorm
        (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power p hp) (fun n ↦ x n) = ‖x‖
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
    have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact zero_lt_one.trans_le hp
    have hx_mem : MusielakOrliczSeq.MemLargeModularSeq
        (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power p hp) (fun n ↦ x n) :=
      ⟨1, zero_lt_one, (MusielakOrliczSeq.seqModular_lt_top_iff _ _).2 <| by
        simpa [htoReal] using (memℓp_gen_iff hpos).1 (lp.memℓp x)⟩
    rw [luxemburgNorm_power_eq_tsum p hp hx_mem, lp.norm_eq_tsum_rpow hpos x, htoReal]

@[simp]
theorem lpLinearIsometryEquiv_apply (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (n : ℕ) :
    lpLinearIsometryEquiv p hp x n = x n :=
  rfl

@[simp]
theorem lpLinearIsometryEquiv_symm_apply (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power p hp)) (n : ℕ) :
    (lpLinearIsometryEquiv p hp).symm x n = x n :=
  rfl

/-- Canonical `ℝ`-linear isometric equivalence between `lp (fun _ : ℕ ↦ ℝ) 1` and
`OrliczSeqSpace (OrliczFun.power 1 le_rfl)`. -/
noncomputable def l1LinearIsometryEquiv :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) where
  toFun x := ⟨fun n ↦ x n, ⟨1, zero_lt_one, by
    rw [MusielakOrliczSeq.seqModular_lt_top_iff]
    simpa using (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp x)⟩⟩
  invFun y := ⟨(fun n ↦ y n : PreLp fun _ : ℕ ↦ ℝ), by
    change Memℓp (fun n ↦ y n) 1
    obtain ⟨ρ, hρ, hsum⟩ :=
      (MusielakOrliczSeq.memLargeModularSeq_iff_summable _ (fun n ↦ y n)).1 y.memLargeModularSeq
    refine (memℓp_gen_iff (p := 1) (by simp)).2 ?_
    refine (hsum.mul_left ρ).congr fun n ↦ ?_
    simp only [MusielakOrliczSeq.OrliczFun.power_apply, ENNReal.toReal_one, Real.rpow_one]
    exact mul_div_cancel₀ _ hρ.ne'⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  left_inv _ := lp.ext rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  norm_map' x := by
    change MusielakOrliczSeq.luxemburgNorm
        (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun n ↦ x n) = ‖x‖
    have hx_mem : MusielakOrliczSeq.MemLargeModularSeq
        (fun _ : ℕ ↦ MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun n ↦ x n) :=
      ⟨1, zero_lt_one, (MusielakOrliczSeq.seqModular_lt_top_iff _ _).2 <| by
        simpa using (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp x)⟩
    rw [luxemburgNorm_power_eq_tsum 1 le_rfl hx_mem, lp.norm_eq_tsum_rpow (p := 1) (by simp) x]
    simp

@[simp]
theorem l1LinearIsometryEquiv_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1LinearIsometryEquiv x n = x n :=
  rfl

@[simp]
theorem l1LinearIsometryEquiv_symm_apply
    (x : OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power 1 le_rfl)) (n : ℕ) :
    l1LinearIsometryEquiv.symm x n = x n :=
  rfl

end LpEquiv

end Papers.arxiv_2304_11647
