module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs
public import Papers.arxiv_2310_02194.BanachKernelBounds
public import Papers.arxiv_2310_02194.BanachSingleBlock

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.Sqrt


/-!
# Banach's Divergence Theorem and Sharpness of the Mean-Zero Condition

This module completes the proof of Theorem A (`banach_not_summable_rpow` and
`banach_exists_orthonormal_limsup_eq_top`) by iterating the single-block step
`single_banach_block` across dyadic stages, and proves Theorem 3.6 (`theorem6`) showing that
the condition `(C_n(1)) ∈ ℓ_{p(ε)}` alone is insufficient for unconditional convergence.

## Main declarations

* `Papers.«arxiv-2310.02194».banach_not_summable_rpow`: strong form of Banach's divergence
  theorem producing an orthonormal system with both a.e. unbounded partial sums and divergent
  `ℓ_{2-ε}` Fourier coefficients for every `ε ∈ (0, 2)`.
* `Papers.«arxiv-2310.02194».banach_exists_orthonormal_limsup_eq_top`: Theorem A (a.e.
  `limsup_{n → ∞} |S_n(x, f)| = +∞`).
* `Papers.«arxiv-2310.02194».theorem6`: Theorem 3.6 (`\label{theorem6}`).
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

private structure BanachRoundState (f : L2Unit) (m : ℕ) where
  d : ℕ
  v : Fin d → L2Unit
  lvl : ℕ
  hv : Orthonormal ℝ v
  hv_span : ∀ i : Fin d, v i ∈ haarSpan lvl
  hrem : ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 2)) * ‖f‖ ^ 2 ≤
    ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2

/-- **Theorem A (Banach's divergence theorem with `ℓ_{2-ε}` non-summability)**: for every nonzero
`f : L2Unit`, there exists an orthonormal system `φ : ℕ → L2Unit` such that both
`limsup_{n → ∞} |S_n(x, f)| = +∞` almost everywhere on `[0, 1]` and
`∑ |c_n(f)|^{2 - ε} = +∞` for every `ε ∈ (0, 2)`. -/
theorem banach_not_summable_rpow {f : L2Unit} (hf : f ≠ 0) :
    ∃ φ : ℕ → L2Unit, Orthonormal ℝ φ ∧
      (∀ M : ℝ, ∀ᵐ x ∂unitMeasure, ∀ N : ℕ, ∃ n ≥ N,
        M ≤ |partialSystemSum φ (fun k ↦ onsCoeff φ (f : ℝ → ℝ) k) n x|) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 2, ¬ Summable (fun n ↦ |onsCoeff φ (f : ℝ → ℝ) n| ^ (2 - ε))) := by
  have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hsub : ∀ (m t : ℕ) (d : ℕ) (v : Fin d → L2Unit) (lvl : ℕ)
      (hv : Orthonormal ℝ v) (hv_span : ∀ i : Fin d, v i ∈ haarSpan lvl)
      (Bad : Finset (Fin (2 ^ lvl)))
      (hrem : ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + t)) * ‖f‖ ^ 2 ≤
        ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2),
      ∃ (d' : ℕ) (v' : Fin d' → L2Unit) (lvl' : ℕ) (hgt : d < d')
        (BadNext : Finset (Fin (2 ^ lvl'))) (G_err : Set ℝ),
        Orthonormal ℝ v' ∧
        (∀ i : Fin d', v' i ∈ haarSpan lvl') ∧
        (∀ i : Fin d, v' ⟨i.val, Nat.lt_trans i.isLt hgt⟩ = v i) ∧
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + (t + 1))) * ‖f‖ ^ 2 ≤
          ‖f - ∑ i : Fin d', inner ℝ (v' i) f • v' i‖ ^ 2 ∧
        (1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ d ≤ i.val),
          |inner ℝ f (v' i)| ^ (2 - 1 / ((m : ℝ) + 1))) ∧
        MeasurableSet G_err ∧
        unitMeasure G_err ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 4 + t)) ∧
        dyadicUnion lvl Bad \ dyadicUnion lvl' BadNext ⊆
          {x ∈ Set.Ioc (0 : ℝ) 1 | x ∉ G_err →
            ∃ n ∈ Set.Icc d d',
              ((Nat.unpair m).1 : ℝ) ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ i.val < n),
                inner ℝ f (v' i) * (v' i : ℝ → ℝ) x|} ∧
        dyadicUnion lvl' BadNext ⊆ dyadicUnion lvl Bad ∧
        unitMeasure (dyadicUnion lvl' BadNext) ≤
          (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := by
    intro m t d v lvl hv hv_span Bad hrem
    let δ : ℝ := min (1 / 8 : ℝ) ((1 / 2 : ℝ) ^ ((m + 4 + t) / 2 + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_sq : δ ^ 2 * ‖f‖ ^ 2 ≤ (1 / 2 : ℝ) ^ (m + 4 + t) * ‖f‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc δ ^ 2 ≤ ((1 / 2 : ℝ) ^ ((m + 4 + t) / 2 + 1)) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos hδ_pos, abs_of_pos (by positivity)]; exact min_le_right _ _)
        _ = (1 / 2 : ℝ) ^ (2 * ((m + 4 + t) / 2 + 1)) := by rw [← pow_mul]; ring_nf
        _ ≤ (1 / 2 : ℝ) ^ (m + 4 + t) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    obtain ⟨d', v', lvl', hgt, BadNext, G_err, hv', hv'_sp, hv'_ex, hrem', hsum',
      hGm, hGμ, hpt, hsubB, hct⟩ :=
      single_banach_block hf d v lvl hv hv_span Bad ((Nat.unpair m).1 : ℝ)
        (ε₀ := 1 / ((m : ℝ) + 1)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
        (η := (1 / 2 : ℝ) ^ (m + 4 + t) * ‖f‖ ^ 2) hδ_pos (min_le_left _ _) hδ_sq
        (τ := (1 / 2 : ℝ) ^ (m + 4 + t)) (by positivity)
        (lt_of_lt_of_le (by positivity) hrem)
    refine ⟨d', v', lvl', hgt, BadNext, G_err, hv', hv'_sp, hv'_ex, ?_,
      hsum', hGm, hGμ, hpt, hsubB, hct⟩
    have hpow_step : (1 / 2 : ℝ) ^ (m + 3 + t) - (1 / 2 : ℝ) ^ (m + 4 + t) =
        (1 / 2 : ℝ) ^ (m + 3 + (t + 1)) := by
      rw [show m + 4 + t = (m + 3 + t) + 1 by omega,
        show m + 3 + (t + 1) = (m + 3 + t) + 1 by omega, pow_succ]; ring
    linarith [show ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + (t + 1))) *
        ‖f‖ ^ 2 = ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + t)) * ‖f‖ ^ 2 -
          (1 / 2 : ℝ) ^ (m + 4 + t) * ‖f‖ ^ 2 by rw [← hpow_step]; ring]
  have hround : ∀ (m : ℕ) (st : BanachRoundState f m),
      ∃ (st' : BanachRoundState f (m + 1)) (hgt : st.d < st'.d) (BadSet : Set ℝ),
        (∀ i : Fin st.d, st'.v ⟨i.val, Nat.lt_trans i.isLt hgt⟩ = st.v i) ∧
        (1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin st'.d ↦ st.d ≤ i.val),
          |inner ℝ f (st'.v i)| ^ (2 - 1 / ((m : ℝ) + 1))) ∧
        MeasurableSet BadSet ∧
        unitMeasure BadSet ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) ∧
        ∀ x ∈ Set.Ioc (0 : ℝ) 1 \ BadSet,
          ∃ n ∈ Set.Icc st.d st'.d,
            ((Nat.unpair m).1 : ℝ) ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin st'.d ↦ i.val < n),
              inner ℝ f (st'.v i) * (st'.v i : ℝ → ℝ) x| := by
    intro m st
    let SubPkg : ℕ → Prop := fun t ↦
      ∃ (d : ℕ) (v : Fin d → L2Unit) (lvl : ℕ) (Bad : Finset (Fin (2 ^ lvl))) (Gcum : Set ℝ),
        Orthonormal ℝ v ∧
        (∀ i : Fin d, v i ∈ haarSpan lvl) ∧
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + t)) * ‖f‖ ^ 2 ≤
          ‖f - ∑ i : Fin d, inner ℝ (v i) f • v i‖ ^ 2 ∧
        (st.d ≤ d ∧
          (1 ≤ t → st.d < d) ∧
          ∀ (i : Fin st.d) (hlt : i.val < d), v ⟨i.val, hlt⟩ = st.v i) ∧
        (1 ≤ t → 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ st.d ≤ i.val),
          |inner ℝ f (v i)| ^ (2 - 1 / ((m : ℝ) + 1))) ∧
        unitMeasure (dyadicUnion lvl Bad) ≤ (15 / 16 : ℝ≥0∞) ^ t ∧
        MeasurableSet Gcum ∧
        unitMeasure Gcum ≤
          ∑ s ∈ Finset.range t, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 4 + s)) ∧
        dyadicUnion st.lvl Finset.univ \ dyadicUnion lvl Bad ⊆
          {x ∈ Set.Ioc (0 : ℝ) 1 | x ∉ Gcum →
            ∃ n ∈ Set.Icc st.d d,
              ((Nat.unpair m).1 : ℝ) ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < n),
                inner ℝ f (v i) * (v i : ℝ → ℝ) x|}
    have hpkg0 : SubPkg 0 := by
      refine ⟨st.d, st.v, st.lvl, Finset.univ, ∅, st.hv, st.hv_span, ?_,
        ⟨le_rfl, fun h ↦ by omega, fun i _ ↦ rfl⟩,
        fun h ↦ by omega, ?_, MeasurableSet.empty, by simp, by simp⟩
      · rw [show (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 3 + 0) =
            (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 2) by
          rw [add_zero, show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring]
        exact st.hrem
      · rw [unitMeasure_dyadicUnion, Finset.card_univ, Fintype.card_fin,
          div_self (by positivity), ENNReal.ofReal_one, pow_zero]
    have hstep_sub : ∀ t : ℕ, SubPkg t → SubPkg (t + 1) := fun t pkg ↦ by
      rcases pkg with ⟨d, v, lvl, Bad, Gcum, hv, hv_sp, hrem, ⟨hle, _, hext⟩,
        _, hBad_μ, hGm, hGμ, hpt⟩
      obtain ⟨d', v', lvl', hgt, BadNext, G_err, hv', hv'_sp, hv'_ex, hrem', hsum',
        hG1m, hG1μ, hpt1, _, hct1⟩ := hsub m t d v lvl hv hv_sp Bad hrem
      have hle' : st.d ≤ d' := le_trans hle hgt.le
      refine ⟨d', v', lvl', BadNext, Gcum ∪ G_err,
        hv', hv'_sp, hrem', ⟨hle', fun _ ↦ lt_of_le_of_lt hle hgt, fun i hlt' ↦ ?_⟩,
        fun _ ↦ ?_, ?_, hGm.union hG1m, ?_, ?_⟩
      · have hlt : i.val < d := Nat.lt_of_lt_of_le i.isLt hle
        have : (⟨i.val, hlt'⟩ : Fin d') =
            ⟨(⟨i.val, hlt⟩ : Fin d).val, Nat.lt_trans hlt hgt⟩ := Fin.ext rfl
        rw [this, hv'_ex, hext i hlt]
      · refine hsum'.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      · calc unitMeasure (dyadicUnion lvl' BadNext)
            ≤ (15 / 16 : ℝ≥0∞) * unitMeasure (dyadicUnion lvl Bad) := hct1
          _ ≤ (15 / 16 : ℝ≥0∞) * (15 / 16 : ℝ≥0∞) ^ t := by gcongr
          _ = (15 / 16 : ℝ≥0∞) ^ (t + 1) := by rw [pow_succ']
      · rw [Finset.sum_range_succ]
        exact (measure_union_le Gcum G_err).trans (add_le_add hGμ hG1μ)
      · intro x ⟨hx0, hx_not_next⟩
        have hx_Ioc : x ∈ Set.Ioc (0 : ℝ) 1 := dyadicUnion_subset_Ioc st.lvl Finset.univ hx0
        refine ⟨hx_Ioc, fun hx_not_cum ↦ ?_⟩
        by_cases hx_bad : x ∈ dyadicUnion lvl Bad
        · obtain ⟨_, hfn⟩ := hpt1 ⟨hx_bad, hx_not_next⟩
          obtain ⟨n, hn_cc, hn_le⟩ := hfn fun h ↦ hx_not_cum (Or.inr h)
          exact ⟨n, Set.mem_Icc.mpr ⟨le_trans hle (Set.mem_Icc.mp hn_cc).1,
            (Set.mem_Icc.mp hn_cc).2⟩, hn_le⟩
        · obtain ⟨_, hfn⟩ := hpt ⟨hx0, hx_bad⟩
          obtain ⟨n, hn_cc, hn_le⟩ := hfn fun h ↦ hx_not_cum (Or.inl h)
          have hn_mem := Set.mem_Icc.mp hn_cc
          refine ⟨n, Set.mem_Icc.mpr ⟨hn_mem.1, hn_mem.2.trans hgt.le⟩, ?_⟩
          have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin d' ↦ i.val < n),
              inner ℝ f (v' i) * (v' i : ℝ → ℝ) x =
              ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < n),
                inner ℝ f (v i) * (v i : ℝ → ℝ) x := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i.val, lt_of_lt_of_le
                (Finset.mem_filter.mp hi).2 hn_mem.2⟩)
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ ⟨⟨j.val, Nat.lt_trans j.isLt hgt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                Fin.ext rfl⟩)
              (fun i hi ↦ by
                have hilt : i.val < d := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hn_mem.2
                have hv_eq : v' i = v ⟨i.val, hilt⟩ :=
                  (congrArg v' (Fin.ext rfl)).trans (hv'_ex ⟨i.val, hilt⟩)
                rw [hv_eq])
          rwa [hsum_eq]
    let K : ℕ := 16 * (m + 3)
    have hK_pos : 1 ≤ K := by dsimp [K]; omega
    obtain ⟨dK, vK, lvlK, BadK, GcumK, hvK, hvK_sp, hremK,
      ⟨hleK, hgtK, hextK⟩, hsumK, hBadK_μ, hGmK, hGμK, hptK⟩ :=
      Nat.rec (motive := SubPkg) hpkg0 hstep_sub K
    have hrem_next : ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ ((m + 1) + 2)) * ‖f‖ ^ 2 ≤
        ‖f - ∑ i : Fin dK, inner ℝ (vK i) f • vK i‖ ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hremK
      rw [show (m + 1) + 2 = m + 3 by omega]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 3 + K) by positivity]
    have hextK' : ∀ i : Fin st.d, vK ⟨i.val, Nat.lt_trans i.isLt (hgtK hK_pos)⟩ = st.v i :=
      fun i ↦ hextK i (Nat.lt_trans i.isLt (hgtK hK_pos))
    let BadSet : Set ℝ := (Set.Ioc (0 : ℝ) 1 \ dyadicUnion st.lvl Finset.univ) ∪
      dyadicUnion lvlK BadK ∪ GcumK
    have hU0_sub : dyadicUnion st.lvl Finset.univ ⊆ Set.Ioc (0 : ℝ) 1 :=
      dyadicUnion_subset_Ioc st.lvl Finset.univ
    have hU0_null : unitMeasure (Set.Ioc (0 : ℝ) 1 \ dyadicUnion st.lvl Finset.univ) = 0 := by
      have hne : unitMeasure (dyadicUnion st.lvl Finset.univ) ≠ ⊤ := by
        rw [unitMeasure_dyadicUnion]; exact ENNReal.ofReal_lt_top.ne
      rw [measure_sdiff hU0_sub (measurableSet_dyadicUnion st.lvl Finset.univ).nullMeasurableSet
          hne,
        unitMeasure_dyadicUnion, Finset.card_univ, Fintype.card_fin, div_self (by positivity),
        ENNReal.ofReal_one, unitMeasure_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, tsub_self]
    have hBadK_le :
        unitMeasure (dyadicUnion lvlK BadK) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) := by
      refine hBadK_μ.trans ?_
      have h15_16 : (15 / 16 : ℝ≥0∞) ^ 16 ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
        have h15 : (15 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [h15, ← ENNReal.ofReal_pow (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc (15 / 16 : ℝ≥0∞) ^ K = ((15 / 16 : ℝ≥0∞) ^ 16) ^ (m + 3) := by dsimp [K]; rw [pow_mul]
        _ ≤ (ENNReal.ofReal (1 / 2 : ℝ)) ^ (m + 3) := pow_le_pow_left' h15_16 (m + 3)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) :=
          (ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 3)).symm
    have hGcumK_le : unitMeasure GcumK ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) := by
      refine hGμK.trans ?_
      have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 4 + s) =
          (1 / 2 : ℝ) ^ (m + 3) - (1 / 2 : ℝ) ^ (m + 3 + n) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have : (1 / 2 : ℝ) ^ (m + 3 + n) - (1 / 2 : ℝ) ^ (m + 4 + n) =
              (1 / 2 : ℝ) ^ (m + 3 + (n + 1)) := by
            rw [show m + 4 + n = (m + 3 + n) + 1 by omega,
              show m + 3 + (n + 1) = (m + 3 + n) + 1 by omega, pow_succ]; ring
          linarith
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgeom K]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 3 + K) by positivity]
    refine ⟨⟨dK, vK, lvlK, hvK, hvK_sp, hrem_next⟩, hgtK hK_pos, BadSet, hextK', hsumK hK_pos,
      ((measurableSet_Ioc.diff (measurableSet_dyadicUnion st.lvl Finset.univ)).union
        (measurableSet_dyadicUnion lvlK BadK)).union hGmK, ?_, ?_⟩
    · calc unitMeasure BadSet
          ≤ unitMeasure ((Set.Ioc (0 : ℝ) 1 \ dyadicUnion st.lvl Finset.univ) ∪
              dyadicUnion lvlK BadK) + unitMeasure GcumK := measure_union_le _ _
        _ ≤ unitMeasure (Set.Ioc (0 : ℝ) 1 \ dyadicUnion st.lvl Finset.univ) +
              unitMeasure (dyadicUnion lvlK BadK) + unitMeasure GcumK := by
            gcongr; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 3)) := by
            rw [hU0_null, zero_add]; exact add_le_add hBadK_le hGcumK_le
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
    · intro x ⟨hx_Ioc, hx_not_bad⟩
      have hx_in0 : x ∈ dyadicUnion st.lvl Finset.univ := by
        by_contra hnot; exact hx_not_bad (Or.inl (Or.inl ⟨hx_Ioc, hnot⟩))
      exact (hptK ⟨hx_in0, fun h ↦ hx_not_bad (Or.inl (Or.inr h))⟩).2
        (fun h ↦ hx_not_bad (Or.inr h))
  have hst0 : BanachRoundState f 0 :=
    { d := 0, v := Fin.elim0, lvl := 0, hv := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      hv_span := fun i ↦ Fin.elim0 i, hrem := by simp; nlinarith [sq_nonneg ‖f‖] }
  let st : ∀ m : ℕ, BanachRoundState f m := Nat.rec hst0 fun m s ↦ Classical.choose (hround m s)
  have hstep_spec : ∀ m : ℕ, ∃ (hgt : (st m).d < (st (m + 1)).d) (BadSet : Set ℝ),
      (∀ i : Fin (st m).d, (st (m + 1)).v ⟨i.val, Nat.lt_trans i.isLt hgt⟩ = (st m).v i) ∧
      (1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (st (m + 1)).d ↦ (st m).d ≤ i.val),
        |inner ℝ f ((st (m + 1)).v i)| ^ (2 - 1 / ((m : ℝ) + 1))) ∧
      MeasurableSet BadSet ∧
      unitMeasure BadSet ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1 \ BadSet,
        ∃ n ∈ Set.Icc (st m).d (st (m + 1)).d, ((Nat.unpair m).1 : ℝ) ≤
          |∑ i ∈ Finset.univ.filter (fun i : Fin (st (m + 1)).d ↦ i.val < n),
            inner ℝ f ((st (m + 1)).v i) * ((st (m + 1)).v i : ℝ → ℝ) x| :=
    fun m ↦ Classical.choose_spec (hround m (st m))
  have hd_lt : ∀ m : ℕ, (st m).d < (st (m + 1)).d := fun m ↦ (hstep_spec m).choose
  have hd_ge : ∀ m : ℕ, m ≤ (st m).d := fun m ↦ by
    induction m with | zero => exact Nat.zero_le _ | succ m ih => have := hd_lt m; omega
  have hd_mono : ∀ {a b : ℕ}, a ≤ b → (st a).d ≤ (st b).d := fun hab ↦ by
    induction hab with | refl => exact le_rfl | @step j _ ih => exact le_trans ih (hd_lt j).le
  have hv_compat : ∀ (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) (n : ℕ) (hn₁ : n < (st m₁).d) (hn₂ : n < (st m₂).d),
      (st m₂).v ⟨n, hn₂⟩ = (st m₁).v ⟨n, hn₁⟩ := by
    intro m₁ m₂ hm; induction hm with
    | refl => intro n hn₁ hn₂; rfl
    | @step k hk ih =>
      intro n hn₁ hnk1
      have hnk : n < (st k).d := lt_of_lt_of_le hn₁ (hd_mono hk)
      obtain ⟨hgt_k, _, hext_k, _⟩ := hstep_spec k
      have h2 : (⟨n, hnk1⟩ : Fin (st (k + 1)).d) = ⟨(⟨n, hnk⟩ : Fin (st k).d).val,
          Nat.lt_trans hnk hgt_k⟩ := Fin.ext rfl
      rw [h2, hext_k ⟨n, hnk⟩, ih n hn₁ hnk]
  have hex_stage : ∀ n : ℕ, ∃ m : ℕ, n < (st m).d :=
    fun n ↦ ⟨n + 1, by have := hd_ge (n + 1); omega⟩
  let φ : ℕ → L2Unit := fun n ↦ (st (Classical.choose (hex_stage n))).v
    ⟨n, Classical.choose_spec (hex_stage n)⟩
  have hφ_eq : ∀ (m n : ℕ) (hn : n < (st m).d), φ n = (st m).v ⟨n, hn⟩ := by
    intro m n hn; let m₀ := Classical.choose (hex_stage n)
    have hn₀ : n < (st m₀).d := Classical.choose_spec (hex_stage n)
    rcases le_total m₀ m with hle | hle
    · exact (hv_compat m₀ m hle n hn₀ hn).symm
    · exact hv_compat m m₀ hle n hn hn₀
  have hφ_orth : Orthonormal ℝ φ := by
    refine ⟨fun n ↦ ?_, fun {n₁ n₂} hne ↦ ?_⟩
    · rw [hφ_eq (n + 1) n (by have := hd_ge (n + 1); omega)]; exact (st (n + 1)).hv.1 _
    · dsimp; let m := max (n₁ + 1) (n₂ + 1)
      rw [hφ_eq m n₁ (lt_of_lt_of_le (by omega) (hd_ge m)),
        hφ_eq m n₂ (lt_of_lt_of_le (by omega) (hd_ge m))]
      exact (st m).hv.2 fun h ↦ hne (congrArg Fin.val h)
  have hcoeff_eq : ∀ k : ℕ, onsCoeff φ (f : ℝ → ℝ) k = inner ℝ f (φ k) := fun k ↦ by
    rw [onsCoeff_eq_inner, real_inner_comm]
  have hsum_stage : ∀ (m n : ℕ) (hn : n ≤ (st (m + 1)).d) (x : ℝ),
      partialSystemSum φ (fun k ↦ onsCoeff φ (f : ℝ → ℝ) k) n x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (st (m + 1)).d ↦ i.val < n),
          inner ℝ f ((st (m + 1)).v i) * ((st (m + 1)).v i : ℝ → ℝ) x := by
    intro m n hn x; rw [partialSystemSum_def]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hn⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
      (fun k₁ _ k₂ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun k hk ↦ by
        rw [hcoeff_eq k, hφ_eq (m + 1) k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn)])
  refine ⟨φ, hφ_orth, ?_, ?_⟩
  · intro M
    let BadSeq : ℕ → Set ℝ := fun m ↦ Classical.choose (hstep_spec m).choose_spec
    have hsumm_bad : ∑' m : ℕ, unitMeasure (BadSeq m) ≠ ⊤ := by
      have hle : ∑' m : ℕ, unitMeasure (BadSeq m) ≤
          ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) :=
        tsum_le_tsum fun m ↦ (hstep_spec m).choose_spec.choose_spec.2.2.2.1
      have hfin : ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) < ⊤ := by
        have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            (fun a b h ↦ by omega)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top hfin.ne hle
    have hae_Ioc : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_iff, unitMeasure_eq_Ioc, Measure.restrict_apply' measurableSet_Ioc]
      have : {x : ℝ | x ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by ext x; simp
      rw [this, measure_empty]
    filter_upwards [MeasureTheory.ae_eventually_notMem hsumm_bad, hae_Ioc] with x hx_ev hx_Ioc N
    rcases eventually_atTop.mp hx_ev with ⟨M₁, hM₁⟩
    let m : ℕ := Nat.pair (Nat.ceil (max M 0)) (max N M₁)
    obtain ⟨n, hn_cc, hn_le⟩ := (hstep_spec m).choose_spec.choose_spec.2.2.2.2 x
      ⟨hx_Ioc, hM₁ m ((le_max_right N M₁).trans (Nat.right_le_pair _ _))⟩
    refine ⟨n,
      ((le_max_left N M₁).trans (Nat.right_le_pair _ _)).trans ((hd_ge m).trans hn_cc.1), ?_⟩
    rw [hsum_stage m n hn_cc.2 x]
    have hM_le : M ≤ ((Nat.unpair m).1 : ℝ) := by
      rw [Nat.unpair_pair]; exact (le_max_left M 0).trans (Nat.le_ceil _)
    exact hM_le.trans hn_le
  · rintro ε ⟨hε_pos, hε_lt2⟩ hsumm
    let m₀ : ℕ := Nat.ceil (1 / ε)
    have hm₀_le : ∀ m ≥ m₀, 1 / ((m : ℝ) + 1) ≤ ε := fun m hm ↦ by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ (m : ℝ) * ε :=
        (div_le_iff₀ hε_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
      nlinarith
    have hblock_ge : ∀ m ≥ m₀, (1 : ℝ) ≤
        ∑ k ∈ Finset.Ico (st m).d (st (m + 1)).d, |onsCoeff φ (f : ℝ → ℝ) k| ^ (2 - ε) := by
      intro m hm; obtain ⟨hgt, _, _, hsum_m, _⟩ := hstep_spec m
      have hrew_block : ∑ k ∈ Finset.Ico (st m).d (st (m + 1)).d,
            |onsCoeff φ (f : ℝ → ℝ) k| ^ (2 - 1 / ((m : ℝ) + 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (st (m + 1)).d ↦ (st m).d ≤ i.val),
            |inner ℝ f ((st (m + 1)).v i)| ^ (2 - 1 / ((m : ℝ) + 1)) := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩)
          (fun k₁ _ k₂ _ h ↦ congrArg Fin.val h)
          (fun i hi ↦
            ⟨i.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩, Fin.ext rfl⟩)
          (fun k hk ↦ by rw [hcoeff_eq k, hφ_eq (m + 1) k (Finset.mem_Ico.mp hk).2])
      have hsum_q : (1 : ℝ) ≤ ∑ k ∈ Finset.Ico (st m).d (st (m + 1)).d,
          |onsCoeff φ (f : ℝ → ℝ) k| ^ (2 - 1 / ((m : ℝ) + 1)) := hrew_block ▸ hsum_m
      by_cases hbig : ∃ k ∈ Finset.Ico (st m).d (st (m + 1)).d, 1 ≤ |onsCoeff φ (f : ℝ → ℝ) k|
      · rcases hbig with ⟨k₀, hk₀, hk₀_ge⟩
        exact (Real.one_le_rpow hk₀_ge (by linarith)).trans (Finset.single_le_sum
          (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hk₀)
      · push Not at hbig
        refine hsum_q.trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rcases eq_or_lt_of_le (abs_nonneg (onsCoeff φ (f : ℝ → ℝ) k)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith [hm₀_le m hm, hε_lt2])]; positivity
        · exact Real.rpow_le_rpow_of_exponent_ge hpos (hbig k hk).le (by linarith [hm₀_le m hm])
    obtain ⟨B, hB⟩ := exists_nat_gt (∑' n : ℕ, |onsCoeff φ (f : ℝ → ℝ) n| ^ (2 - ε))
    have hdisj_blocks : ((Finset.range B : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun r ↦ Finset.Ico (st (m₀ + r)).d (st (m₀ + r + 1)).d := by
      intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk1 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_d := hd_mono (show m₀ + r₁ + 1 ≤ m₀ + r₂ by omega)
        linarith [(Finset.mem_Ico.mp hk1).2, (Finset.mem_Ico.mp hk2).1]
      · have hle_d := hd_mono (show m₀ + r₂ + 1 ≤ m₀ + r₁ by omega)
        linarith [(Finset.mem_Ico.mp hk2).2, (Finset.mem_Ico.mp hk1).1]
    have hB_le : (B : ℝ) ≤ ∑' n : ℕ, |onsCoeff φ (f : ℝ → ℝ) n| ^ (2 - ε) := by
      calc (B : ℝ) = ∑ _r ∈ Finset.range B, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ Finset.range B, ∑ k ∈ Finset.Ico (st (m₀ + r)).d (st (m₀ + r + 1)).d,
              |onsCoeff φ (f : ℝ → ℝ) k| ^ (2 - ε) :=
            Finset.sum_le_sum fun r _ ↦ hblock_ge (m₀ + r) (by omega)
        _ = ∑ k ∈ (Finset.range B).biUnion (fun r ↦ Finset.Ico (st (m₀ + r)).d (st (m₀ + r + 1)).d),
              |onsCoeff φ (f : ℝ → ℝ) k| ^ (2 - ε) := (Finset.sum_biUnion hdisj_blocks).symm
        _ ≤ ∑' n : ℕ, |onsCoeff φ (f : ℝ → ℝ) n| ^ (2 - ε) :=
            hsumm.sum_le_tsum _ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    linarith

/-- **Theorem A (Banach's divergence theorem)**: for every nonzero `f : L2Unit`, there exists an
orthonormal system `φ : ℕ → L2Unit` such that `limsup_{n → ∞} |S_n(x, f)| = +∞` almost
everywhere on `[0, 1]`. -/
theorem banach_exists_orthonormal_limsup_eq_top {f : L2Unit} (hf : f ≠ 0) :
    ∃ φ : ℕ → L2Unit, Orthonormal ℝ φ ∧
      ∀ M : ℝ, ∀ᵐ x ∂unitMeasure, ∀ N : ℕ, ∃ n ≥ N,
        M ≤ |partialSystemSum φ (fun k ↦ onsCoeff φ (f : ℝ → ℝ) k) n x| := by
  obtain ⟨φ, hφ, hlim, _⟩ := banach_not_summable_rpow hf
  exact ⟨φ, hφ, hlim⟩

/-! ### Section 2: Theorem 3.6 (Sharpness of the Mean-Zero Condition) -/

private noncomputable def halfSplitFun (h₁ h₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then h₁ (2 * x) else h₂ (2 * (x - 1 / 2))

private lemma integral_halfSplitFun {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntervalIntegrable h₁ MeasureTheory.volume 0 1)
    (hh₂ : IntervalIntegrable h₂ MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, halfSplitFun h₁ h₂ x =
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, h₁ u) + (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, h₂ u) := by
  have hint1 : IntervalIntegrable (fun x ↦ h₁ (2 * x)) MeasureTheory.volume 0 (1 / 2) := by
    simpa [mul_zero] using hh₁.comp_mul_left (c := 2)
  have hint2 :
      IntervalIntegrable (fun x ↦ h₂ (2 * (x - 1 / 2))) MeasureTheory.volume (1 / 2) 1 := by
    have h1 : IntervalIntegrable (fun x ↦ h₂ (x - 1)) MeasureTheory.volume 1 2 := by
      have h := hh₂.comp_sub_right 1; norm_num at h; exact h
    have h2 := h1.comp_mul_left (c := 2)
    have hfun : (fun x ↦ h₂ (2 * x - 1)) = (fun x ↦ h₂ (2 * (x - 1 / 2))) := by ext x; ring_nf
    norm_num at h2; rwa [hfun] at h2
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), halfSplitFun h₁ h₂ x =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), h₁ (2 * x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [halfSplitFun]; split_ifs with h
      · rfl
      · exact absurd hx.2 h
  have hright : ∫ x in (1 / 2 : ℝ)..1, halfSplitFun h₁ h₂ x =
      ∫ x in (1 / 2 : ℝ)..1, h₂ (2 * (x - 1 / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      simp only [halfSplitFun]; split_ifs with h
      · exact absurd hx.1 (not_lt.mpr h)
      · rfl
  have hi1 : IntervalIntegrable (halfSplitFun h₁ h₂) MeasureTheory.volume 0 (1 / 2) :=
    hint1.congr fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      simp only [halfSplitFun]; split_ifs with h
      · rfl
      · exact absurd hx.2 h
  have hi2 : IntervalIntegrable (halfSplitFun h₁ h₂) MeasureTheory.volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint2 ⊢
    exact hint2.congr_fun (fun x hx ↦ by
      simp only [halfSplitFun]; split_ifs with h
      · exact absurd hx.1 (not_lt.mpr h)
      · rfl) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft, hright]
  have hc1 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), h₁ (2 * x) = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, h₁ u := by
    simp [smul_eq_mul, intervalIntegral.integral_comp_mul_left h₁ (by norm_num : (2 : ℝ) ≠ 0)]
  have hc2 :
      ∫ x in (1 / 2 : ℝ)..1, h₂ (2 * (x - 1 / 2)) = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, h₂ u := by
    have hfun : (fun x ↦ h₂ (2 * (x - 1 / 2))) = (fun x ↦ h₂ (2 * x - 1)) := by ext x; ring_nf
    rw [hfun, intervalIntegral.integral_comp_mul_sub h₂ (by norm_num : (2 : ℝ) ≠ 0) 1,
      show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    simp [smul_eq_mul]
  rw [hc1, hc2]

private lemma map_mul_two_le_unitMeasure :
    Measure.map (fun x : ℝ ↦ 2 * x) (unitMeasure.restrict (Set.Iic (1 / 2 : ℝ))) ≤ unitMeasure := by
  rw [Measure.le_iff]; intro s hs; rw [Measure.map_apply (measurable_const_mul 2) hs]
  have hsub : (fun x : ℝ ↦ 2 * x) ⁻¹' s ∩ Set.Iic (1 / 2) ∩ Set.Ioc 0 1 ⊆
      (fun x : ℝ ↦ 2 * x) ⁻¹' (s ∩ Set.Ioc 0 1) := by
    rintro x ⟨⟨hxs, hx12⟩, hx0, _⟩
    rw [Set.mem_Iic] at hx12; exact ⟨hxs, by linarith, by linarith⟩
  rw [Measure.restrict_apply ((measurable_const_mul 2) hs), unitMeasure_eq_Ioc,
    Measure.restrict_apply (((measurable_const_mul 2) hs).inter measurableSet_Iic),
    Measure.restrict_apply hs]
  calc volume ((fun x : ℝ ↦ 2 * x) ⁻¹' s ∩ Set.Iic (1 / 2) ∩ Set.Ioc 0 1)
      ≤ volume ((fun x : ℝ ↦ 2 * x) ⁻¹' (s ∩ Set.Ioc 0 1)) := measure_mono hsub
    _ = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Set.Ioc 0 1) :=
        Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0) _
    _ ≤ 1 * volume (s ∩ Set.Ioc 0 1) := by gcongr; exact ENNReal.ofReal_le_one.mpr (by norm_num)
    _ = volume (s ∩ Set.Ioc 0 1) := one_mul _

private lemma map_shift_two_le_unitMeasure :
    Measure.map (fun x : ℝ ↦ 2 * (x - 1 / 2))
      (unitMeasure.restrict (Set.Iic (1 / 2 : ℝ))ᶜ) ≤ unitMeasure := by
  rw [Measure.le_iff]; intro s hs
  have hmeas : Measurable (fun x : ℝ ↦ 2 * (x - 1 / 2)) :=
    (measurable_const_mul 2).comp (measurable_sub_const _)
  rw [Measure.map_apply hmeas hs]
  have hsub : (fun x : ℝ ↦ 2 * (x - 1 / 2)) ⁻¹' s ∩ (Set.Iic (1 / 2 : ℝ))ᶜ ∩ Set.Ioc 0 1 ⊆
      (fun x : ℝ ↦ 2 * (x - 1 / 2)) ⁻¹' (s ∩ Set.Ioc 0 1) := by
    rintro x ⟨⟨hxs, hx12⟩, _, hx1⟩
    rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx12; exact ⟨hxs, by linarith, by linarith⟩
  rw [Measure.restrict_apply (hmeas hs), unitMeasure_eq_Ioc,
    Measure.restrict_apply ((hmeas hs).inter measurableSet_Iic.compl),
    Measure.restrict_apply hs]
  calc volume ((fun x : ℝ ↦ 2 * (x - 1 / 2)) ⁻¹' s ∩ (Set.Iic (1 / 2 : ℝ))ᶜ ∩ Set.Ioc 0 1)
      ≤ volume ((fun x : ℝ ↦ 2 * (x - 1 / 2)) ⁻¹' (s ∩ Set.Ioc 0 1)) := measure_mono hsub
    _ = volume ((fun y : ℝ ↦ 2 * y) ⁻¹' ((fun z ↦ z + (-1)) ⁻¹' (s ∩ Set.Ioc 0 1))) := by
        congr 1; ext x; simp only [Set.mem_preimage]
        rw [show 2 * (x - 1 / 2) = 2 * x + (-1) by ring]
    _ = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume ((fun z ↦ z + (-1)) ⁻¹' (s ∩ Set.Ioc 0 1)) :=
        Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0) _
    _ = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Set.Ioc 0 1) := by
        rw [measure_preimage_add_right]
    _ ≤ 1 * volume (s ∩ Set.Ioc 0 1) := by gcongr; exact ENNReal.ofReal_le_one.mpr (by norm_num)
    _ = volume (s ∩ Set.Ioc 0 1) := one_mul _

private lemma memLp_halfSplitFun {h₁ h₂ : ℝ → ℝ}
    (hh₁ : MemLp h₁ 2 unitMeasure) (hh₂ : MemLp h₂ 2 unitMeasure) :
    MemLp (halfSplitFun h₁ h₂) 2 unitMeasure := by
  have hint1 : IntervalIntegrable (fun x ↦ h₁ x ^ 2) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← unitMeasure_eq_Ioc]
    simpa [Real.norm_eq_abs, sq_abs] using hh₁.integrable_norm_rpow (by norm_num) (by norm_num)
  have hint2 : IntervalIntegrable (fun x ↦ h₂ x ^ 2) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← unitMeasure_eq_Ioc]
    simpa [Real.norm_eq_abs, sq_abs] using hh₂.integrable_norm_rpow (by norm_num) (by norm_num)
  have haesm : AEStronglyMeasurable (halfSplitFun h₁ h₂) unitMeasure := by
    classical
    have hpw : halfSplitFun h₁ h₂ = (Set.Iic (1 / 2 : ℝ)).piecewise
        (fun x ↦ h₁ (2 * x)) (fun x ↦ h₂ (2 * (x - 1 / 2))) := by
      ext x; by_cases hx : x ≤ 1 / 2 <;> simp [halfSplitFun, Set.piecewise]
    rw [hpw]
    refine (AEStronglyMeasurable.piecewise_iff measurableSet_Iic.nullMeasurableSet).mpr ⟨?_, ?_⟩
    · exact (hh₁.aestronglyMeasurable.mono_measure map_mul_two_le_unitMeasure).comp_aemeasurable
        (measurable_const_mul 2).aemeasurable
    · exact (hh₂.aestronglyMeasurable.mono_measure map_shift_two_le_unitMeasure).comp_aemeasurable
        ((measurable_const_mul 2).comp (measurable_sub_const _)).aemeasurable
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  rw [unitMeasure_eq_Ioc, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hsq :
      (fun x ↦ halfSplitFun h₁ h₂ x ^ 2) = halfSplitFun (fun x ↦ h₁ x ^ 2) (fun x ↦ h₂ x ^ 2) := by
    ext x; simp only [halfSplitFun]; split_ifs <;> ring
  rw [hsq]
  have hi1 : IntervalIntegrable (halfSplitFun (fun x ↦ h₁ x ^ 2) (fun x ↦ h₂ x ^ 2))
      MeasureTheory.volume 0 (1 / 2) := by
    simpa [mul_zero] using (hint1.comp_mul_left (c := 2)).congr fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      simp only [halfSplitFun]; split_ifs with h
      · rfl
      · exact absurd hx.2 h
  have hi2 : IntervalIntegrable (halfSplitFun (fun x ↦ h₁ x ^ 2) (fun x ↦ h₂ x ^ 2))
      MeasureTheory.volume (1 / 2) 1 := by
    have h1 : IntervalIntegrable (fun x ↦ h₂ (x - 1) ^ 2) MeasureTheory.volume 1 2 := by
      have h := hint2.comp_sub_right 1; norm_num at h; exact h
    have h2 := h1.comp_mul_left (c := 2)
    have hfun : (fun x ↦ h₂ (2 * x - 1) ^ 2) = (fun x ↦ h₂ (2 * (x - 1 / 2)) ^ 2) := by
      ext x; ring_nf
    norm_num at h2; rw [hfun] at h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h2 ⊢
    exact h2.congr_fun (fun x hx ↦ by
      simp only [halfSplitFun]; split_ifs with h
      · exact absurd hx.1 (not_lt.mpr h)
      · rfl) measurableSet_Ioc
  exact hi1.trans hi2

/-- **Theorem 3.6** (`\label{theorem6}`): there exists `g ∈ Lip₁([0, 1])` and an orthonormal
system `(Φ_n)` such that `∫₀¹ Φ_n(x) dx = 0` for all `n`, yet `∑ |C_n(g, Φ)|^{p(ε)} = +∞` for
every `ε ∈ (0, 2)` and `limsup_{n → ∞} |S_n(g, Φ)(x)| = +∞` almost everywhere on `[0, 1]`. -/
theorem theorem6 :
    ∃ (g : LipOneUnit) (Φ : ℕ → L2Unit),
      Orthonormal ℝ Φ ∧
      (∀ n : ℕ, ∫ x in (0 : ℝ)..1, (Φ n : ℝ → ℝ) x = 0) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 2,
        ¬ Summable (fun n ↦ |onsCoeff Φ (lipOneExtend g) n| ^ conjP ε)) ∧
      ∀ M : ℝ, ∀ᵐ x ∂unitMeasure, ∀ N : ℕ, ∃ n ≥ N,
        M ≤ |partialSystemSum Φ (fun k ↦ onsCoeff Φ (lipOneExtend g) k) n x| := by
  let f₀ : ℝ → ℝ := fun x ↦ 1 - Real.cos (4 * Real.pi * (x - 1 / 2))
  have hf₀_cont : Continuous f₀ := by dsimp [f₀]; fun_prop
  have hf₀_mem : MemLp f₀ 2 unitMeasure := by
    have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
    refine MemLp.of_bound hf₀_cont.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |f₀ x| ≤ |(1 : ℝ)| + |Real.cos (4 * Real.pi * (x - 1 / 2))| := abs_sub _ _
      _ ≤ 1 + 1 := by rw [abs_one]; gcongr; exact Real.abs_cos_le_one _
      _ = 2 := by norm_num
  let f₀Lp : L2Unit := hf₀_mem.toLp f₀
  have hf₀_ne : f₀Lp ≠ 0 := by
    intro h0
    have hae : ∀ᵐ x ∂unitMeasure, f₀ x = 0 := by
      have hc : (f₀Lp : ℝ → ℝ) =ᵐ[unitMeasure] f₀ := hf₀_mem.coeFn_toLp
      rw [h0] at hc
      filter_upwards [hc, MeasureTheory.Lp.coeFn_zero ℝ 2 unitMeasure] with x h1 h2
      rw [← h1, h2]; rfl
    have hval : f₀ (1 / 4) = 2 := by
      dsimp [f₀]; rw [show 4 * Real.pi * ((1 / 4 : ℝ) - 1 / 2) = -Real.pi by ring,
        Real.cos_neg, Real.cos_pi]; norm_num
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hf₀_cont.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) < f₀ (1 / 4) by linarith)))
    let r := min δ (1 / 8 : ℝ); have hr0 : 0 < r := lt_min hδ0 (by norm_num)
    have hsub : Set.Ioo ((1 / 4 : ℝ) - r) ((1 / 4 : ℝ) + r) ⊆ Set.Ioc 0 1 := fun x hx ↦
      ⟨by linarith [hx.1, min_le_right δ (1 / 8 : ℝ)],
        by linarith [hx.2, min_le_right δ (1 / 8 : ℝ)]⟩
    have hmeas_pos : 0 < unitMeasure (Set.Ioo ((1 / 4 : ℝ) - r) ((1 / 4 : ℝ) + r)) := by
      rw [unitMeasure_eq_Ioc, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hne : ∃ x ∈ Set.Ioo ((1 / 4 : ℝ) - r) ((1 / 4 : ℝ) + r), f₀ x = 0 := by
      by_contra hall; push Not at hall
      have hle : unitMeasure (Set.Ioo ((1 / 4 : ℝ) - r) ((1 / 4 : ℝ) + r)) ≤
          unitMeasure {x | f₀ x ≠ 0} := measure_mono fun x hx ↦ hall x hx
      simp only [ne_eq] at hle; rw [ae_iff.mp hae] at hle; exact hmeas_pos.not_ge hle
    obtain ⟨x, hx, hx0⟩ := hne
    have hdist : dist x (1 / 4 : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩ <;> linarith [hx.1, hx.2, min_le_left δ (1 / 8 : ℝ)]
    linarith [hδ hdist]
  obtain ⟨φ, hφ_orth, hφ_lim, hφ_nsum⟩ := banach_not_summable_rpow hf₀_ne
  have hc_eq : ∀ n, onsCoeff φ (f₀Lp : ℝ → ℝ) n = onsCoeff φ f₀ n := fun n ↦ by
    simp only [onsCoeff_def, intervalIntegral.integral_of_le zero_le_one, ← unitMeasure_eq_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf₀_mem.coeFn_toLp] with x hx; rw [hx]
  let g_raw : ℝ → ℝ := halfSplitFun f₀ (fun _ ↦ 0)
  have hg_lip : LipschitzOnWith ⟨8 * Real.pi, by positivity⟩ g_raw (Set.Icc (0 : ℝ) 1) := by
    have hlip1 : LipschitzWith ⟨8 * Real.pi, by positivity⟩ (fun x ↦ f₀ (2 * x)) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ f₀ (2 * x))
          (8 * Real.pi * Real.sin (4 * Real.pi * (2 * x - 1 / 2))) x := fun x ↦ by
        dsimp [f₀]
        have hd1 : HasDerivAt (fun t ↦ 4 * Real.pi * (2 * t - 1 / 2)) (8 * Real.pi) x := by
          rw [show (8 * Real.pi : ℝ) = 4 * Real.pi * (2 * 1) by ring]
          exact (((hasDerivAt_id x).const_mul 2).sub_const (1 / 2)).const_mul (4 * Real.pi)
        rw [show 8 * Real.pi * Real.sin (4 * Real.pi * (2 * x - 1 / 2)) =
            0 - -Real.sin (4 * Real.pi * (2 * x - 1 / 2)) * (8 * Real.pi) by ring]
        exact (hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_cos _).comp x hd1)
      refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
      rw [(hd x).deriv]; refine NNReal.coe_le_coe.mp ?_
      simp only [coe_nnNorm, Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hhalf : f₀ (2 * (1 / 2 : ℝ)) = 0 := by
      dsimp [f₀]; rw [show 4 * Real.pi * (2 * (1 / 2 : ℝ) - 1 / 2) = 2 * Real.pi by ring,
        Real.cos_two_pi, sub_self]
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    by_cases hx12 : x ≤ 1 / 2 <;> by_cases hy12 : y ≤ 1 / 2
    · simp only [g_raw, halfSplitFun, hx12, hy12, ↓reduceIte]; exact hlip1.dist_le_mul x y
    · simp only [g_raw, halfSplitFun, hx12, hy12, ↓reduceIte, Real.dist_eq]
      have h1 := hlip1.dist_le_mul x (1 / 2); rw [hhalf, Real.dist_eq, sub_zero] at h1
      calc |f₀ (2 * x) - 0| = |f₀ (2 * x)| := by simp
        _ ≤ (8 * Real.pi) * |x - 1 / 2| := h1
        _ = (8 * Real.pi) * (1 / 2 - x) := by rw [abs_of_nonpos (by linarith)]; ring
        _ ≤ (8 * Real.pi) * |x - y| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [g_raw, halfSplitFun, hx12, hy12, ↓reduceIte, Real.dist_eq]
      have h1 := hlip1.dist_le_mul y (1 / 2); rw [hhalf, Real.dist_eq, sub_zero] at h1
      calc |0 - f₀ (2 * y)| = |f₀ (2 * y)| := by rw [zero_sub, abs_neg]
        _ ≤ (8 * Real.pi) * |y - 1 / 2| := h1
        _ = (8 * Real.pi) * (1 / 2 - y) := by rw [abs_of_nonpos (by linarith)]; ring
        _ ≤ (8 * Real.pi) * |x - y| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [g_raw, halfSplitFun, hx12, hy12, ↓reduceIte, dist_self]
      exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  let g : LipOneUnit := lipOneOfLipschitzOn hg_lip
  have hΦ_mem : ∀ n, MemLp (halfSplitFun (fun x ↦ (φ n : ℝ → ℝ) x)
      (fun x ↦ -(φ n : ℝ → ℝ) x)) 2 unitMeasure := fun n ↦
    memLp_halfSplitFun (Lp.memLp (φ n)) (Lp.memLp (φ n)).neg
  let Φ : ℕ → L2Unit := fun n ↦ (hΦ_mem n).toLp _
  have hΦ_coe : ∀ n, (Φ n : ℝ → ℝ) =ᵐ[unitMeasure]
      halfSplitFun (fun x ↦ (φ n : ℝ → ℝ) x) (fun x ↦ -(φ n : ℝ → ℝ) x) :=
    fun n ↦ (hΦ_mem n).coeFn_toLp
  have hΦ_inner : ∀ n m, inner ℝ (Φ n) (Φ m) = inner ℝ (φ n) (φ m) := by
    intro n m; rw [MeasureTheory.L2.inner_def]
    have hint_unit : ∀ f : ℝ → ℝ, ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := fun f ↦ by
      rw [unitMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 : (fun x ↦ inner ℝ ((Φ n : ℝ → ℝ) x) ((Φ m : ℝ → ℝ) x)) =ᵐ[unitMeasure]
        halfSplitFun (fun u ↦ (φ n : ℝ → ℝ) u * (φ m : ℝ → ℝ) u)
          (fun u ↦ (φ n : ℝ → ℝ) u * (φ m : ℝ → ℝ) u) := by
      filter_upwards [hΦ_coe n, hΦ_coe m] with x hxn hxm
      rw [hxn, hxm]; simp only [halfSplitFun, RCLike.inner_apply, conj_trivial]; split_ifs <;> ring
    rw [MeasureTheory.integral_congr_ae h1, hint_unit]
    have hint' : IntervalIntegrable (fun u ↦ (φ n : ℝ → ℝ) u * (φ m : ℝ → ℝ) u)
        MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        ← unitMeasure_eq_Ioc]
      exact (Lp.memLp (φ n)).integrable_mul (Lp.memLp (φ m))
    rw [integral_halfSplitFun hint' hint', ← hint_unit]
    have h2 : ∫ u, (φ n : ℝ → ℝ) u * (φ m : ℝ → ℝ) u ∂unitMeasure = inner ℝ (φ n) (φ m) := by
      rw [MeasureTheory.L2.inner_def]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [mul_comm])
    rw [h2]; ring
  have hΦ_orth : Orthonormal ℝ Φ := by
    refine ⟨fun n ↦ ?_, fun n m hnm ↦ by dsimp only; rw [hΦ_inner, hφ_orth.2 hnm]⟩
    have hn : ‖Φ n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hΦ_inner, real_inner_self_eq_norm_sq, hφ_orth.1 n, one_pow]
    nlinarith [norm_nonneg (Φ n)]
  have hΦ_zero : ∀ n, ∫ x in (0 : ℝ)..1, (Φ n : ℝ → ℝ) x = 0 := fun n ↦ by
    have hint_unit : ∀ f : ℝ → ℝ, ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := fun f ↦ by
      rw [unitMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 : (Φ n : ℝ → ℝ) =ᵐ[unitMeasure] halfSplitFun (φ n : ℝ → ℝ) (-(φ n : ℝ → ℝ)) := hΦ_coe n
    rw [← hint_unit, MeasureTheory.integral_congr_ae h1, hint_unit]
    have hint := intervalIntegrable_of_L2Unit (φ n)
    rw [integral_halfSplitFun hint hint.neg]
    simp only [Pi.neg_apply, intervalIntegral.integral_neg]; ring
  have hCg : ∀ n, onsCoeff Φ (lipOneExtend g) n = (1 / 2 : ℝ) * onsCoeff φ f₀ n := fun n ↦ by
    have hint_unit : ∀ f : ℝ → ℝ, ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := fun f ↦ by
      rw [unitMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hIoc : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [unitMeasure_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioc
    have h1 : (fun x ↦ lipOneExtend g x * (Φ n : ℝ → ℝ) x) =ᵐ[unitMeasure]
        halfSplitFun (fun u ↦ f₀ u * (φ n : ℝ → ℝ) u) (fun _ ↦ 0) := by
      filter_upwards [hΦ_coe n, hIoc] with x hxn hxIoc
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxIoc
      rw [hxn, lipOneExtend_eq_of_mem hxIcc, lipOneOfLipschitzOn_apply hg_lip ⟨x, hxIcc⟩]
      simp only [g_raw, halfSplitFun]; split_ifs <;> ring
    rw [onsCoeff_def, ← hint_unit, MeasureTheory.integral_congr_ae h1, hint_unit]
    have hint1 : IntervalIntegrable (fun u ↦ f₀ u * (φ n : ℝ → ℝ) u) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        ← unitMeasure_eq_Ioc]
      exact hf₀_mem.integrable_mul (Lp.memLp (φ n))
    rw [integral_halfSplitFun hint1 intervalIntegrable_const, intervalIntegral.integral_zero,
      onsCoeff_def]; ring
  refine ⟨g, Φ, hΦ_orth, hΦ_zero, ?_, ?_⟩
  · intro ε hε hsum
    have hε2 : ε < 2 := hε.2
    have hp : 0 < conjP ε := by rw [conjP_def]; linarith
    have hscale : (fun n ↦ |onsCoeff Φ (lipOneExtend g) n| ^ conjP ε) =
        fun n ↦ ((1 / 2 : ℝ) ^ conjP ε) * |onsCoeff φ (f₀Lp : ℝ → ℝ) n| ^ conjP ε := by
      ext n; rw [hCg, hc_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.mul_rpow (by norm_num) (abs_nonneg _)]
    rw [hscale] at hsum
    have hsum' := hsum.const_smul (((1 / 2 : ℝ) ^ conjP ε)⁻¹)
    have hcancel : (fun n ↦ ((1 / 2 : ℝ) ^ conjP ε)⁻¹ •
        (((1 / 2 : ℝ) ^ conjP ε) * |onsCoeff φ (f₀Lp : ℝ → ℝ) n| ^ conjP ε)) =
        fun n ↦ |onsCoeff φ (f₀Lp : ℝ → ℝ) n| ^ (2 - ε) := by
      ext n; simp only [smul_eq_mul]
      rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', conjP_def]
    rw [hcancel] at hsum'; exact hφ_nsum ε hε hsum'
  · intro M
    have hlim' := hφ_lim (2 * |M| + 2)
    have hq1 : QuasiMeasurePreserving (fun x : ℝ ↦ 2 * x)
        (unitMeasure.restrict (Set.Iic (1 / 2 : ℝ))) unitMeasure :=
      ⟨(measurable_const_mul 2).aemeasurable, map_mul_two_le_unitMeasure.absolutelyContinuous⟩
    have hq2 : QuasiMeasurePreserving (fun x : ℝ ↦ 2 * (x - 1 / 2))
        (unitMeasure.restrict (Set.Iic (1 / 2 : ℝ))ᶜ) unitMeasure :=
      ⟨((measurable_const_mul 2).comp (measurable_sub_const _)).aemeasurable,
        map_shift_two_le_unitMeasure.absolutelyContinuous⟩
    have hall_Φ : ∀ᵐ x ∂unitMeasure, ∀ k : ℕ,
        (Φ k : ℝ → ℝ) x = halfSplitFun (fun u ↦ (φ k : ℝ → ℝ) u)
          (fun u ↦ -(φ k : ℝ → ℝ) u) x := ae_all_iff.mpr hΦ_coe
    filter_upwards [hall_Φ, ae_imp_of_ae_restrict (hq1.ae hlim'),
      ae_imp_of_ae_restrict (hq2.ae hlim')] with x hxΦ hleft hright N
    by_cases hx12 : x ≤ 1 / 2
    · obtain ⟨n, hn, hbig⟩ := hleft hx12 N; refine ⟨n, hn, ?_⟩
      have hsum_eq : partialSystemSum Φ (fun k ↦ onsCoeff Φ (lipOneExtend g) k) n x =
          (1 / 2 : ℝ) * partialSystemSum φ (fun k ↦ onsCoeff φ (f₀Lp : ℝ → ℝ) k) n (2 * x) := by
        simp only [partialSystemSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hCg, hc_eq, hxΦ k]; simp only [halfSplitFun, hx12, ↓reduceIte]; ring
      rw [hsum_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (le_abs_self M).trans (by linarith)
    · obtain ⟨n, hn, hbig⟩ := hright hx12 N; refine ⟨n, hn, ?_⟩
      have hsum_eq : partialSystemSum Φ (fun k ↦ onsCoeff Φ (lipOneExtend g) k) n x =
          -(1 / 2 : ℝ) * partialSystemSum φ (fun k ↦ onsCoeff φ (f₀Lp : ℝ → ℝ) k) n
            (2 * (x - 1 / 2)) := by
        simp only [partialSystemSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hCg, hc_eq, hxΦ k]; simp only [halfSplitFun, hx12, ↓reduceIte]; ring
      rw [hsum_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (le_abs_self M).trans (by linarith)

/-! ### Section 3: Theorem 3.2 and Unrestricted-`ε` Counterexample -/
end Papers.arxiv_2310_02194
