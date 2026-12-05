module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03455.Algorithm
public import Papers.arxiv_2308_03455.Models

import PaperLib.Dynamics.IntervalMap.Sharkovskii
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Folding Domain Functions: Worked Examples, Joint Witnesses, and Errata Counterexamples

Formalization of Sections 3 and 5 of `arXiv:2308.03455` together with counterexamples for the
Section 2.1 crossing-rule discrepancies (standard Lean axioms):

- Section 2.1 (`Article_MZBA.tex` lines 962–968): polynomial counterexamples
  `crossing_formula_left_erratum_counterexample` and `crossing_formula_right_erratum_counterexample`
  refuting the boundary-term omissions while verifying the repaired formula.
- Sections 3 and 5(c) (`\eqref{eq-5.4}`): forced harmonic oscillator FDF `ex5cMap` on `[2, 4]`,
  exact three-critical-value structure with overlapping endpoint jump, and joint application of
  the main RVT pushforward, `HasPDF`, CDF derivative, and `N = 200` grid convergence theorems.
- Sections 1 and 5(a): logistic map at `r = 39 / 10` (minimal period `3`, all periods `n ≥ 1`),
  and the 8-branch folding-domain structure with `4` critical values for the third iterate `L^[3]`.
- Section 5(b) (`\eqref{eq-5.2}`, `\eqref{eq-5.3}`): Duffing and pendulum shooting models on
  `[0, 5]` and `[0, 199 / 100]` with `trigInputMeasure`.
-/

public section

namespace Papers.arxiv_2308_03455

open Set Filter Topology MeasureTheory ProbabilityTheory

private lemma trigInputMeasure_eq_restrict_withDensity {a b : ℝ} (ω : ℝ) :
    ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (trigInputDensity a b ω x)) =
      trigInputMeasure a b ω := by
  rw [trigInputMeasure_def, ← withDensity_indicator measurableSet_Icc]
  congr 1
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-! ### Section 2.1 Crossing-Formula Errata Counterexamples -/

private lemma strictMono_nodes_013 : StrictMono (![0, 1, 3] : Fin 3 → ℝ) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma isFoldingDomainFunction_sub_sq :
    IsFoldingDomainFunction (fun x : ℝ ↦ (x - 1) ^ 2) 0 3 ![0, 1, 3] := by
  refine ⟨by norm_num, Order.isStrictIntervalSubdivision_iff.mpr ⟨strictMono_nodes_013, rfl, rfl⟩,
    ((contDiff_id.sub contDiff_const).pow 2).contDiffOn, ?_, ?_⟩
  · intro j x hx
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (x - 1)) x := by
      have h := ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
      convert h using 1
      · ext t; simp
      · simp
    rw [hd.deriv]
    fin_cases j <;> dsimp at hx <;>
      exact mul_ne_zero two_ne_zero (by linarith [hx.1, hx.2])
  · intro j hj0 hjk
    obtain rfl : j = 1 := by omega
    have h1 : (![0, 1, 3] : Fin 3 → ℝ) ⟨1, by omega⟩ = 1 := rfl
    rw [h1]
    exact Or.inl (Filter.Eventually.of_forall fun x ↦ by
      change ((1 : ℝ) - 1) ^ 2 ≤ (x - 1) ^ 2
      rw [sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _)

private lemma isFoldingDomainFunction_neg_sub_sq :
    IsFoldingDomainFunction (fun x : ℝ ↦ -(x - 1) ^ 2) 0 3 ![0, 1, 3] :=
  isFoldingDomainFunction_sub_sq.neg

private lemma critValFinset_sub_sq :
    critValFinset (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] = ({0, 1, 4} : Finset ℝ) := by
  ext y
  rw [mem_critValFinset_iff]
  simp only [Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
  norm_num
  tauto

private lemma critValCount_sub_sq :
    critValCount (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] = 2 := by
  rw [critValCount_def, critValFinset_sub_sq]
  norm_num

private lemma critValSeq_sub_sq_one :
    critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3]
        ⟨1, by rw [critValCount_sub_sq]; decide⟩ = 1 := by
  have hc := critValCount_sub_sq
  have hmem := critValSeq_mem_critValFinset (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3]
    ⟨1, by omega⟩
  rw [critValFinset_sub_sq] at hmem
  have hmono := critValSeq_strictMono (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3]
  have hlt0 : critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] 0 <
      critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] ⟨1, by omega⟩ :=
    hmono (Fin.lt_def.mpr (by dsimp; omega))
  have hlt2 : critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] ⟨1, by omega⟩ <
      critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] (Fin.last _) :=
    hmono (Fin.lt_def.mpr (by dsimp; omega))
  have h0 : critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] 0 = 0 := by
    rw [critValSeq_zero, critValMin_def]
    refine le_antisymm (Finset.min'_le _ 0 (by rw [critValFinset_sub_sq]; simp))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rw [critValFinset_sub_sq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have h2 : critValSeq (fun x : ℝ ↦ (x - 1) ^ 2) ![0, 1, 3] (Fin.last _) = 4 := by
    rw [critValSeq_last, critValMax_def]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ 4 (by rw [critValFinset_sub_sq]; simp))
    rw [critValFinset_sub_sq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h <;> linarith

private lemma critValFinset_neg_sub_sq :
    critValFinset (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] = ({-4, -1, 0} : Finset ℝ) := by
  ext y
  rw [mem_critValFinset_iff]
  simp only [Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
  norm_num
  tauto

private lemma critValCount_neg_sub_sq :
    critValCount (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] = 2 := by
  rw [critValCount_def, critValFinset_neg_sub_sq]
  norm_num

private lemma critValSeq_neg_sub_sq_one :
    critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3]
        ⟨1, by rw [critValCount_neg_sub_sq]; decide⟩ = -1 := by
  have hc := critValCount_neg_sub_sq
  have hmem := critValSeq_mem_critValFinset (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3]
    ⟨1, by omega⟩
  rw [critValFinset_neg_sub_sq] at hmem
  have hmono := critValSeq_strictMono (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3]
  have hlt0 : critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] 0 <
      critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] ⟨1, by omega⟩ :=
    hmono (Fin.lt_def.mpr (by dsimp; omega))
  have hlt2 : critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] ⟨1, by omega⟩ <
      critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] (Fin.last _) :=
    hmono (Fin.lt_def.mpr (by dsimp; omega))
  have h0 : critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] 0 = -4 := by
    rw [critValSeq_zero, critValMin_def]
    refine le_antisymm (Finset.min'_le _ (-4) (by rw [critValFinset_neg_sub_sq]; simp))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rw [critValFinset_neg_sub_sq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have h2 : critValSeq (fun x : ℝ ↦ -(x - 1) ^ 2) ![0, 1, 3] (Fin.last _) = 0 := by
    rw [critValSeq_last, critValMax_def]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ 0 (by rw [critValFinset_neg_sub_sq]; simp))
    rw [critValFinset_neg_sub_sq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h <;> linarith

/-- Counterexample to the step crossing formula at `Article_MZBA.tex` lines 967–968 (which
omits `+#E_M^i`): for `g(x) = (x - 1)^2` on `[0, 3]` with `nodes = ![0, 1, 3]`, `#E_M^1 = 1` at
`b₁ = 1`, `#I(c₀) = 2`, `#I(c₁) = 1`, so lines 967–968 assert `2 = 1`, while the repaired rule
`card_fdfIndexSet_critValMid_succ` holds. -/
theorem crossing_formula_left_erratum_counterexample :
    ∃ (g : ℝ → ℝ) (nodes : Fin 3 → ℝ),
      g = (fun x ↦ (x - 1) ^ 2) ∧
      nodes = ![0, 1, 3] ∧
      IsFoldingDomainFunction g 0 3 nodes ∧
      ∃ (hc : critValCount g nodes = 2),
        let iL : Fin (critValCount g nodes) := ⟨0, by omega⟩
        let iR : Fin (critValCount g nodes) := ⟨1, by omega⟩
        let bval := critValSeq g nodes ⟨1, by omega⟩
        bval = 1 ∧
        (endpointMaxSet g nodes bval).card = 1 ∧
        ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) ≠
          ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) -
            2 * (critInteriorMinSet g nodes bval).card +
            2 * (critInteriorMaxSet g nodes bval).card -
            (endpointMinSet g nodes bval).card ∧
        ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) =
          ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) +
            2 * (critInteriorMinSet g nodes bval).card -
            2 * (critInteriorMaxSet g nodes bval).card +
            (endpointMinSet g nodes bval).card -
            (endpointMaxSet g nodes bval).card := by
  let g : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let nodes : Fin 3 → ℝ := ![0, 1, 3]
  have hg : IsFoldingDomainFunction g 0 3 nodes := isFoldingDomainFunction_sub_sq
  have hc : critValCount g nodes = 2 := critValCount_sub_sq
  refine ⟨g, nodes, rfl, rfl, hg, hc, ?_⟩
  let iL : Fin (critValCount g nodes) := ⟨0, by omega⟩
  let iR : Fin (critValCount g nodes) := ⟨1, by omega⟩
  let bval := critValSeq g nodes ⟨1, by omega⟩
  have hbval : bval = 1 := critValSeq_sub_sq_one
  have hrep := hg.card_fdfIndexSet_critValMid_succ (i := 1) one_pos (by omega)
  have hem : endpointMaxSet g nodes bval = {0} := by
    ext r
    simp only [mem_endpointMaxSet_iff, hbval, Finset.mem_singleton]
    fin_cases r <;> dsimp <;> constructor
    · intro _; rfl
    · intro _
      refine ⟨Or.inl rfl, by simp [g, nodes], ?_⟩
      exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))) self_mem_nhdsWithin) fun x hx ↦ by
          change (x - 1) ^ 2 ≤ ((![0, 1, 3] : Fin 3 → ℝ) 0 - 1) ^ 2
          have h0 : (0 : ℝ) ≤ x := hx.2.1
          have h2 : x < 2 := hx.1
          change (x - 1) ^ 2 ≤ ((0 : ℝ) - 1) ^ 2
          nlinarith
    · rintro ⟨_, hgy, _⟩; dsimp only [g, nodes] at hgy; norm_num at hgy
    · intro h; simp at h
    · rintro ⟨_, hgy, _⟩; dsimp only [g, nodes] at hgy; norm_num at hgy
    · intro h; simp at h
  have hcard_em : (endpointMaxSet g nodes (critValSeq g nodes ⟨1, by omega⟩)).card = 1 := by
    change (endpointMaxSet g nodes bval).card = 1
    rw [hem, Finset.card_singleton]
  refine ⟨hbval, hcard_em, ?_, hrep⟩
  have hemin : endpointMinSet g nodes bval = ∅ := by
    ext r
    simp only [mem_endpointMinSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> dsimp
    · intro _ _ hm
      have h_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), g 0 ≤ g x := hm.filter_mono (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦ by
          dsimp only [nodes]
          exact ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩))
      obtain ⟨x, hx, hle⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) h_ev).exists
      dsimp only [g] at hle
      nlinarith [hx.1, hx.2]
    · simp [Fin.ext_iff]
    · intro _ hgy; dsimp only [g, nodes] at hgy; norm_num at hgy
  have hcm : critInteriorMinSet g nodes bval = ∅ := by
    ext r
    simp only [mem_critInteriorMinSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> simp [g, nodes]
  have hcM : critInteriorMaxSet g nodes bval = ∅ := by
    ext r
    simp only [mem_critInteriorMaxSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> simp [g, nodes]
  change ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) = _ at hrep
  change ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) ≠ _
  dsimp only [iL, iR, bval] at hrep hem hemin hcm hcM ⊢
  simp only [Nat.sub_self] at hrep
  rw [hem] at hrep
  rw [hemin, hcm, hcM] at hrep ⊢
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero] at hrep ⊢
  omega

/-- Counterexample to the step crossing formula at `Article_MZBA.tex` lines 962–963 (which
omits `+#E_m^i`): for `g(x) = -(x - 1)^2` on `[0, 3]` with `nodes = ![0, 1, 3]`, `#E_m^1 = 1` at
`b₁ = -1`, `#I(c₀) = 1`, `#I(c₁) = 2`, so lines 962–963 assert `2 = 1`, while the repaired rule
`card_fdfIndexSet_critValMid_succ` holds. -/
theorem crossing_formula_right_erratum_counterexample :
    ∃ (g : ℝ → ℝ) (nodes : Fin 3 → ℝ),
      g = (fun x ↦ -(x - 1) ^ 2) ∧
      nodes = ![0, 1, 3] ∧
      IsFoldingDomainFunction g 0 3 nodes ∧
      ∃ (hc : critValCount g nodes = 2),
        let iL : Fin (critValCount g nodes) := ⟨0, by omega⟩
        let iR : Fin (critValCount g nodes) := ⟨1, by omega⟩
        let bval := critValSeq g nodes ⟨1, by omega⟩
        bval = -1 ∧
        (endpointMinSet g nodes bval).card = 1 ∧
        ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) ≠
          ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) +
            2 * (critInteriorMinSet g nodes bval).card -
            2 * (critInteriorMaxSet g nodes bval).card -
            (endpointMaxSet g nodes bval).card ∧
        ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) =
          ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) +
            2 * (critInteriorMinSet g nodes bval).card -
            2 * (critInteriorMaxSet g nodes bval).card +
            (endpointMinSet g nodes bval).card -
            (endpointMaxSet g nodes bval).card := by
  let g : ℝ → ℝ := fun x ↦ -(x - 1) ^ 2
  let nodes : Fin 3 → ℝ := ![0, 1, 3]
  have hg : IsFoldingDomainFunction g 0 3 nodes := isFoldingDomainFunction_neg_sub_sq
  have hc : critValCount g nodes = 2 := critValCount_neg_sub_sq
  refine ⟨g, nodes, rfl, rfl, hg, hc, ?_⟩
  let iL : Fin (critValCount g nodes) := ⟨0, by omega⟩
  let iR : Fin (critValCount g nodes) := ⟨1, by omega⟩
  let bval := critValSeq g nodes ⟨1, by omega⟩
  have hbval : bval = -1 := critValSeq_neg_sub_sq_one
  have hrep := hg.card_fdfIndexSet_critValMid_succ (i := 1) one_pos (by omega)
  have hem : endpointMinSet g nodes bval = {0} := by
    ext r
    simp only [mem_endpointMinSet_iff, hbval, Finset.mem_singleton]
    fin_cases r <;> dsimp <;> constructor
    · intro _; rfl
    · intro _
      refine ⟨Or.inl rfl, by simp [g, nodes], ?_⟩
      exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))) self_mem_nhdsWithin) fun x hx ↦ by
          change -((![0, 1, 3] : Fin 3 → ℝ) 0 - 1) ^ 2 ≤ -(x - 1) ^ 2
          have h0 : (0 : ℝ) ≤ x := hx.2.1
          have h2 : x < 2 := hx.1
          change -((0 : ℝ) - 1) ^ 2 ≤ -(x - 1) ^ 2
          nlinarith
    · rintro ⟨_, hgy, _⟩; dsimp only [g, nodes] at hgy; norm_num at hgy
    · intro h; simp at h
    · rintro ⟨_, hgy, _⟩; dsimp only [g, nodes] at hgy; norm_num at hgy
    · intro h; simp at h
  have hcard_em : (endpointMinSet g nodes (critValSeq g nodes ⟨1, by omega⟩)).card = 1 := by
    change (endpointMinSet g nodes bval).card = 1
    rw [hem, Finset.card_singleton]
  refine ⟨hbval, hcard_em, ?_, hrep⟩
  have hemax : endpointMaxSet g nodes bval = ∅ := by
    ext r
    simp only [mem_endpointMaxSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> dsimp
    · intro _ _ hm
      have h_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≤ g 0 := hm.filter_mono (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦ by
          dsimp only [nodes]
          exact ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩))
      obtain ⟨x, hx, hle⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) h_ev).exists
      dsimp only [g] at hle
      nlinarith [hx.1, hx.2]
    · simp [Fin.ext_iff]
    · intro _ hgy; dsimp only [g, nodes] at hgy; norm_num at hgy
  have hcm : critInteriorMinSet g nodes bval = ∅ := by
    ext r
    simp only [mem_critInteriorMinSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> simp [g, nodes]
  have hcM : critInteriorMaxSet g nodes bval = ∅ := by
    ext r
    simp only [mem_critInteriorMaxSet_iff, hbval, Finset.notMem_empty, iff_false, not_and]
    fin_cases r <;> simp [g, nodes]
  change ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) = _ at hrep
  change ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) ≠ _
  dsimp only [iL, iR, bval] at hrep hem hemax hcm hcM ⊢
  simp only [Nat.sub_self] at hrep
  rw [hem] at hrep
  rw [hemax, hcm, hcM] at hrep ⊢
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero] at hrep ⊢
  omega

/-! ### Sections 3 and 5(c): Forced Harmonic Oscillator `ex5cMap` and Joint Witness -/

/-- The Section 5(c) forced harmonic oscillator map `g(x) = x + 2 * cos(6 + x)` (`k = 1`, `A = 2`,
`ω = 6`, `t = 1`). -/
noncomputable def ex5cMap (x : ℝ) : ℝ := forcedHarmonicMap 1 2 6 1 x

/-- Definitional expansion of `ex5cMap`. -/
theorem ex5cMap_def (x : ℝ) : ex5cMap x = forcedHarmonicMap 1 2 6 1 x := by rfl

/-- Pointwise evaluation of `ex5cMap`. -/
@[simp]
theorem ex5cMap_apply (x : ℝ) : ex5cMap x = x + 2 * Real.cos (6 + x) := by
  simp [ex5cMap_def, forcedHarmonicMap_apply]

/-- Subdivision nodes `![2, 17 * π / 6 - 6, 4]` for `ex5cMap` on `[2, 4]`. -/
noncomputable def ex5cNodes : Fin 3 → ℝ := ![2, 17 * Real.pi / 6 - 6, 4]

/-- Definitional expansion of `ex5cNodes`. -/
theorem ex5cNodes_def : ex5cNodes = ![2, 17 * Real.pi / 6 - 6, 4] := by rfl

private lemma ex5c_node_mem_Ioo : 17 * Real.pi / 6 - 6 ∈ Ioo (2 : ℝ) 4 := by
  have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  exact ⟨by linarith, by linarith⟩

private lemma sin_three_pi_sub (u : ℝ) : Real.sin (3 * Real.pi - u) = Real.sin u := by
  have h : 3 * Real.pi - u = (Real.pi - u) + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_sub]

private lemma hasDerivAt_ex5cMap (x : ℝ) : HasDerivAt ex5cMap (1 - 2 * Real.sin (6 + x)) x := by
  have h := (hasDerivAt_forcedHarmonicMap_phase 1 2 6 1 x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ex5cMap_def y)
  convert h using 1
  rw [mul_one]

private lemma contDiff_ex5cMap : ContDiff ℝ 1 ex5cMap := by
  have heq : ex5cMap = forcedHarmonicMap 1 2 6 1 := funext ex5cMap_def
  rw [heq]
  exact contDiff_forcedHarmonicMap_phase 1 2 6 1

private lemma deriv_ex5cMap_neg_left {x : ℝ}
    (hx : x ∈ Ioo (ex5cNodes 0) (ex5cNodes 1)) : deriv ex5cMap x < 0 := by
  rw [(hasDerivAt_ex5cMap x).deriv]
  have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  dsimp [ex5cNodes] at hx
  have h1 : Real.pi / 6 < 3 * Real.pi - (6 + x) := by linarith [hx.2]
  have h2 : 3 * Real.pi - (6 + x) < Real.pi / 2 := by linarith [hx.1, hpi2]
  have hsin : 1 / 2 < Real.sin (6 + x) := by
    rw [← sin_three_pi_sub, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [hpi1], by linarith [hpi1]⟩
      ⟨by linarith [hpi1], h2.le⟩ h1
  linarith

private lemma deriv_ex5cMap_pos_right {x : ℝ}
    (hx : x ∈ Ioo (ex5cNodes 1) (ex5cNodes 2)) : 0 < deriv ex5cMap x := by
  rw [(hasDerivAt_ex5cMap x).deriv]
  have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  dsimp [ex5cNodes] at hx
  have h1 : -(Real.pi / 2) < 3 * Real.pi - (6 + x) := by linarith [hx.2, hpi1]
  have h2 : 3 * Real.pi - (6 + x) < Real.pi / 6 := by linarith [hx.1]
  have hsin : Real.sin (6 + x) < 1 / 2 := by
    rw [← sin_three_pi_sub, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨h1.le, by linarith [hpi1]⟩
      ⟨by linarith [hpi1], by linarith [hpi1]⟩ h2
  linarith

/-- `ex5cMap` is a folding domain function on `[2, 4]` with subdivision `ex5cNodes`. -/
theorem isFoldingDomainFunction_ex5cMap :
    IsFoldingDomainFunction ex5cMap 2 4 ex5cNodes := by
  have hnode := ex5c_node_mem_Ioo
  have hmono : StrictMono ex5cNodes := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> dsimp [ex5cNodes] <;> linarith [hnode.1, hnode.2]
  have hderiv : ∀ j : Fin 2, ∀ x ∈ Ioo (ex5cNodes j.castSucc) (ex5cNodes j.succ),
      deriv ex5cMap x ≠ 0 := by
    intro j x hx
    fin_cases j
    · exact (deriv_ex5cMap_neg_left hx).ne
    · exact (deriv_ex5cMap_pos_right hx).ne'
  refine ⟨by norm_num, Order.isStrictIntervalSubdivision_iff.mpr ⟨hmono, rfl, rfl⟩,
    contDiff_ex5cMap.contDiffOn, hderiv, fun j hj0 hjk ↦ ?_⟩
  obtain rfl : j = 1 := by omega
  have h1 : ex5cNodes ⟨1, by omega⟩ = 17 * Real.pi / 6 - 6 := rfl
  rw [h1]
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (ex5cNodes 0) (ex5cNodes 1))
    contDiff_ex5cMap.continuous.continuousOn
    (by rw [interior_Icc]; exact fun x hx ↦ deriv_ex5cMap_neg_left hx)
  have hmonoR := strictMonoOn_of_deriv_pos (convex_Icc (ex5cNodes 1) (ex5cNodes 2))
    contDiff_ex5cMap.continuous.continuousOn
    (by rw [interior_Icc]; exact fun x hx ↦ deriv_ex5cMap_pos_right hx)
  refine Or.inl (Filter.eventually_of_mem (Ioo_mem_nhds hnode.1 hnode.2) fun x hx ↦ ?_)
  change ex5cMap (17 * Real.pi / 6 - 6) ≤ ex5cMap x
  rcases le_total x (17 * Real.pi / 6 - 6) with hle | hge
  · exact hanti.antitoneOn ⟨hx.1.le, hle⟩ ⟨hnode.1.le, le_rfl⟩ hle
  · exact hmonoR.monotoneOn ⟨le_rfl, hnode.2.le⟩ ⟨hge, hx.2.le⟩ hge

private lemma ex5cMap_critVal_lt :
    ex5cMap (17 * Real.pi / 6 - 6) < ex5cMap 2 ∧ ex5cMap 2 < ex5cMap 4 := by
  have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have hnode := ex5c_node_mem_Ioo
  have hcos8 : Real.cos 8 < 0 := by
    rw [show (8 : ℝ) = (8 - 2 * Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hcos10 : -1 < Real.cos 10 := by
    have hcos_neg : Real.cos 10 = -Real.cos (10 - 3 * Real.pi) := by
      have h : (10 : ℝ) = (10 - 3 * Real.pi) + Real.pi + 2 * Real.pi := by ring
      conv_lhs => rw [h, Real.cos_add_two_pi, Real.cos_add_pi]
    have hlt : Real.cos (10 - 3 * Real.pi) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    linarith
  have h24 : ex5cMap 2 < ex5cMap 4 := by
    simp only [ex5cMap_apply, show (6 : ℝ) + 2 = 8 by norm_num, show (6 : ℝ) + 4 = 10 by norm_num]
    linarith
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (ex5cNodes 0) (ex5cNodes 1))
    contDiff_ex5cMap.continuous.continuousOn
    (by rw [interior_Icc]; exact fun x hx ↦ deriv_ex5cMap_neg_left hx)
  have hmin : ex5cMap (17 * Real.pi / 6 - 6) < ex5cMap 2 :=
    hanti ⟨le_rfl, hnode.1.le⟩ ⟨hnode.1.le, le_rfl⟩ hnode.1
  exact ⟨hmin, h24⟩

private lemma critValFinset_ex5c :
    critValFinset ex5cMap ex5cNodes =
      ({ex5cMap (17 * Real.pi / 6 - 6), ex5cMap 2, ex5cMap 4} : Finset ℝ) := by
  ext y
  rw [mem_critValFinset_iff]
  simp only [Fin.exists_fin_succ, Fin.isValue, ex5cNodes, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Critical-value structure and overlapping endpoint jump of `ex5cMap` on `[2, 4]`:
`b₀ = g(17π/6 - 6) < b₁ = g(2) < b₂ = g(4)`, with `critValCount = 2`, `#I(c₀) = 2` on `(b₀, b₁)`,
`#I(c₁) = 1` on `(b₁, b₂)`, and `#E_M^1 = 1` at `b₁ = g(2)` explaining the Section 5 jump. -/
theorem ex5c_critVal_and_endpoint_jump :
    ∃ hc : critValCount ex5cMap ex5cNodes = 2,
      critValSeq ex5cMap ex5cNodes 0 = ex5cMap (17 * Real.pi / 6 - 6) ∧
      critValSeq ex5cMap ex5cNodes ⟨1, by omega⟩ = ex5cMap 2 ∧
      critValSeq ex5cMap ex5cNodes ⟨2, by omega⟩ = ex5cMap 4 ∧
      fdfIndexSet ex5cMap ex5cNodes (critValMid ex5cMap ex5cNodes ⟨0, by omega⟩) = {0, 1} ∧
      fdfIndexSet ex5cMap ex5cNodes (critValMid ex5cMap ex5cNodes ⟨1, by omega⟩) = {1} ∧
      (endpointMaxSet ex5cMap ex5cNodes (ex5cMap 2)).card = 1 := by
  obtain ⟨hlt01, hlt12⟩ := ex5cMap_critVal_lt
  have hlt02 := hlt01.trans hlt12
  have hcard3 : (critValFinset ex5cMap ex5cNodes).card = 3 := by
    rw [critValFinset_ex5c]
    have hm1 : ex5cMap (17 * Real.pi / 6 - 6) ∉ ({ex5cMap 2, ex5cMap 4} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨hlt01.ne, hlt02.ne⟩
    have hm2 : ex5cMap 2 ∉ ({ex5cMap 4} : Finset ℝ) := by
      simp only [Finset.mem_singleton]; exact hlt12.ne
    rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_singleton]
  have hc : critValCount ex5cMap ex5cNodes = 2 := by rw [critValCount_def, hcard3]
  have hb0 : critValSeq ex5cMap ex5cNodes 0 = ex5cMap (17 * Real.pi / 6 - 6) := by
    rw [critValSeq_zero, critValMin_def]
    refine le_antisymm (Finset.min'_le _ _ (by rw [critValFinset_ex5c]; simp))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    rw [critValFinset_ex5c] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  have hb2 : critValSeq ex5cMap ex5cNodes ⟨2, by omega⟩ = ex5cMap 4 := by
    have hlast : (⟨2, by omega⟩ : Fin (critValCount ex5cMap ex5cNodes + 1)) = Fin.last _ :=
      Fin.ext (by simp [hc])
    rw [hlast, critValSeq_last, critValMax_def]
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (by rw [critValFinset_ex5c]; simp))
    rw [critValFinset_ex5c] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  have hb1 : critValSeq ex5cMap ex5cNodes ⟨1, by omega⟩ = ex5cMap 2 := by
    have hmem := critValSeq_mem_critValFinset ex5cMap ex5cNodes ⟨1, by omega⟩
    rw [critValFinset_ex5c] at hmem
    have hmono := critValSeq_strictMono ex5cMap ex5cNodes
    have hlo : ex5cMap (17 * Real.pi / 6 - 6) < critValSeq ex5cMap ex5cNodes ⟨1, by omega⟩ :=
      hb0 ▸ hmono (Fin.lt_def.mpr (by dsimp; omega))
    have hhi : critValSeq ex5cMap ex5cNodes ⟨1, by omega⟩ < ex5cMap 4 :=
      hb2 ▸ hmono (Fin.lt_def.mpr (by dsimp; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> linarith
  have hg := isFoldingDomainFunction_ex5cMap
  have hc0 := critValMid_mem_Ioo ex5cMap ex5cNodes ⟨0, by omega⟩
  have hnc0 := critValMid_notMem_critValFinset ex5cMap ex5cNodes ⟨0, by omega⟩
  have hc0' : critValMid ex5cMap ex5cNodes ⟨0, by omega⟩ ∈
      Ioo (ex5cMap (17 * Real.pi / 6 - 6)) (ex5cMap 2) := by
    simpa [hb0, hb1] using hc0
  have hI0 :
      fdfIndexSet ex5cMap ex5cNodes (critValMid ex5cMap ex5cNodes ⟨0, by omega⟩) = {0, 1} := by
    ext j
    rw [hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints hnc0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases j <;> dsimp [ex5cNodes]
    · constructor
      · intro _; left; rfl
      · intro _; exact ⟨by rw [min_eq_right hlt01.le]; exact hc0'.1,
          by rw [max_eq_left hlt01.le]; exact hc0'.2⟩
    · constructor
      · intro _; right; rfl
      · intro _; exact ⟨by rw [min_eq_left hlt02.le]; exact hc0'.1,
          by rw [max_eq_right hlt02.le]; exact hc0'.2.trans hlt12⟩
  have hc1 := critValMid_mem_Ioo ex5cMap ex5cNodes ⟨1, by omega⟩
  have hnc1 := critValMid_notMem_critValFinset ex5cMap ex5cNodes ⟨1, by omega⟩
  have hc1' : critValMid ex5cMap ex5cNodes ⟨1, by omega⟩ ∈ Ioo (ex5cMap 2) (ex5cMap 4) := by
    simpa [hb1, hb2] using hc1
  have hI1 : fdfIndexSet ex5cMap ex5cNodes (critValMid ex5cMap ex5cNodes ⟨1, by omega⟩) = {1} := by
    ext j
    rw [hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints hnc1]
    simp only [Finset.mem_singleton]
    fin_cases j <;> dsimp [ex5cNodes]
    · rw [max_eq_left hlt01.le]
      exact ⟨fun ⟨_, h⟩ ↦ absurd hc1'.1 (not_lt_of_gt h), fun h ↦ absurd h (by decide)⟩
    · rw [min_eq_left hlt02.le, max_eq_right hlt02.le]
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hlt01.trans hc1'.1, hc1'.2⟩⟩
  have hem : endpointMaxSet ex5cMap ex5cNodes (ex5cMap 2) = {0} := by
    have hnode := ex5c_node_mem_Ioo
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc (ex5cNodes 0) (ex5cNodes 1))
      contDiff_ex5cMap.continuous.continuousOn
      (by rw [interior_Icc]; exact fun x hx ↦ deriv_ex5cMap_neg_left hx)
    ext r
    simp only [mem_endpointMaxSet_iff, Finset.mem_singleton]
    fin_cases r <;> dsimp [ex5cNodes] <;> constructor
    · intro _; rfl
    · intro _
      refine ⟨Or.inl rfl, rfl, ?_⟩
      exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds hnode.1)) self_mem_nhdsWithin) fun x hx ↦
          hanti.antitoneOn ⟨le_rfl, hnode.1.le⟩ ⟨hx.2.1, hx.1.le⟩ hx.2.1
    · rintro ⟨h, _⟩; rcases h with h | h <;> simp [Fin.ext_iff] at h
    · intro h; simp at h
    · rintro ⟨_, hgy, _⟩; exact absurd hgy hlt12.ne'
    · intro h; simp at h
  exact ⟨hc, hb0, hb1, hb2, hI0, hI1, by rw [hem, Finset.card_singleton]⟩

/-- Joint verification of the main FDF theorems on the Section 5(c) oscillator `(ex5cMap,
ex5cNodes)` with input density `trigInputDensity 2 4 5` and uniform grid `N = 200`: pushforward
measure identity, `HasPDF`, density normalization `∫ μ_Y = 1`, CDF differentiation outside `B`,
classical RVT branch-sum equivalence, and `N = 200` inverse-unfolding uniform error bound
`≤ 1 / 100`. -/
theorem ex5c_joint_rvt_witness :
    let μX := trigInputDensity 2 4 5
    let μ := trigInputMeasure 2 4 5
    μ.map ex5cMap =
        volume.withDensity (fun y ↦ ENNReal.ofReal (fdfOutputDensity ex5cMap ex5cNodes μX y)) ∧
      HasPDF ex5cMap μ volume ∧
      (∫ y, fdfOutputDensity ex5cMap ex5cNodes μX y) = 1 ∧
      (∀ y ∉ (critValFinset ex5cMap ex5cNodes : Set ℝ),
        HasDerivAt (cdf (μ.map ex5cMap)) (fdfOutputDensity ex5cMap ex5cNodes μX y) y) ∧
      (∀ y ∈ Icc (critValMin ex5cMap ex5cNodes) (critValMax ex5cMap ex5cNodes) \
          (critValFinset ex5cMap ex5cNodes : Set ℝ),
        fdfOutputDensity ex5cMap ex5cNodes μX y = ∑ j ∈ fdfIndexSet ex5cMap ex5cNodes y,
          μX (fdfBranchInv ex5cMap ex5cNodes j y) * |deriv (fdfBranchInv ex5cMap ex5cNodes j) y|) ∧
      (∀ u ∈ Icc 0 (fdfTotalVar ex5cMap ex5cNodes),
        |NumericalAnalysis.piecewiseLinearInterp
            (fun r : Fin 201 ↦ unfoldFDF ex5cMap ex5cNodes (fdfGrid 2 4 200 r))
            (fdfGrid 2 4 200) u - invFDF ex5cMap ex5cNodes u| ≤ 1 / 100) := by
  intro μX μ
  have hg := isFoldingDomainFunction_ex5cMap
  have hcont : ContinuousOn μX (Icc 2 4) := continuousOn_trigInputDensity 2 4 5
  have hmeas : Measurable μX := measurable_trigInputDensity 2 4 5
  have hnn : ∀ x ∈ Icc 2 4, 0 ≤ μX x := fun x _ ↦ trigInputDensity_nonneg (by norm_num) 5 x
  have hμ : ((volume.restrict (Icc 2 4)).withDensity fun x ↦ ENNReal.ofReal (μX x)) = μ :=
    trigInputMeasure_eq_restrict_withDensity 5
  have hprob : IsProbabilityMeasure
      ((volume.restrict (Icc 2 4)).withDensity fun x ↦ ENNReal.ofReal (μX x)) := by
    rw [hμ]
    exact isProbabilityMeasure_trigInputMeasure (by norm_num) 5
  refine ⟨?_, ?_, integral_fdfOutputDensity_eq_one hg hmeas hnn, ?_, ?_, ?_⟩
  · rw [← hμ]
    exact map_withDensity_eq_withDensity_fdfOutputDensity_of_continuousOn hg hcont hnn
  · rw [← hμ]
    exact hasPDF_map_fdfOutputDensity hg hmeas hnn
  · intro y hy
    rw [← hμ]
    exact hasDerivAt_cdf_map_fdf hg hcont hnn hy
  · intro y hy
    exact fdfOutputDensity_eq_classical_rvt hg μX hy
  · intro u hu
    have hbd := abs_piecewiseLinearInterp_fdfGrid_sub_invFDF_le hg (N := 200) (by decide) hu
    exact hbd.trans_eq (by norm_num)

/-! ### Sections 1 and 5(a): Logistic Map (`r = 39 / 10`) Period Three and 8-Branch Third Iterate -/

/-- For the Section 5(a) logistic map `L(x) = (39 / 10) * x * (1 - x)`, `L` possesses a periodic
point in `[0, 1]` of minimal period `n` for every `n ≥ 1` (by period-three interval covering). -/
theorem exists_minimalPeriod_all_logisticMap_ex5a {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (Dynamics.logisticMap (39 / 10)) z = n := by
  let L := Dynamics.logisticMap (39 / 10 : ℝ)
  let a : ℝ := 1521 / 16000
  let b : ℝ := 1 / 2
  let c : ℝ := 39 / 40
  have hcont := Dynamics.continuous_logisticMap (39 / 10 : ℝ)
  have hfb : L b = c := by dsimp only [L, b, c]; rw [Dynamics.logisticMap_half]; norm_num
  have hfc : L c = a := by dsimp only [L, a, c]; rw [Dynamics.logisticMap_apply]; norm_num
  have hfa : L a ≤ b := by dsimp only [L, a, b]; rw [Dynamics.logisticMap_apply]; norm_num
  have hcov01 : Dynamics.CoversInterval L (Icc a b) (Icc b c) :=
    Dynamics.coversInterval_Icc_of_le_of_le (by norm_num) hcont.continuousOn hfa
      (by rw [hfb])
  have hcov10 : Dynamics.CoversInterval L (Icc b c) (Icc a b) :=
    Dynamics.coversInterval_Icc_of_ge_of_le (by norm_num) hcont.continuousOn (by rw [hfc])
      (by rw [hfb]; norm_num [b, c])
  have hcov11 : Dynamics.CoversInterval L (Icc b c) (Icc b c) :=
    Dynamics.coversInterval_Icc_of_ge_of_le (by norm_num) hcont.continuousOn
      (by rw [hfc]; norm_num [a, b]) (by rw [hfb])
  obtain ⟨z, hz, hper⟩ := Dynamics.exists_minimalPeriod_of_adjacent_periodThreePattern_left
    hcont (by norm_num : a < b) (by norm_num : b < c) hcov01 hcov10 hcov11 hfb hfc hn
  exact ⟨z, Icc_subset_Icc (by norm_num [a]) (by norm_num [c]) hz, hper⟩

/-- The Section 5(a) logistic map `L(x) = (39 / 10) * x * (1 - x)` admits a point in `[0, 1]` of
minimal period `3` (`Figure 1.1`). -/
theorem exists_minimalPeriod_three_logisticMap_ex5a :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (Dynamics.logisticMap (39 / 10)) x₀ = 3 :=
  exists_minimalPeriod_all_logisticMap_ex5a (by decide)

private lemma isLocalExtr_of_deriv_sign_change {f : ℝ → ℝ} {a c b : ℝ}
    (hf : Continuous f) (hac : a < c) (hcb : c < b)
    (hs : (∀ x ∈ Ioo a c, deriv f x < 0) ∧ (∀ x ∈ Ioo c b, 0 < deriv f x) ∨
      (∀ x ∈ Ioo a c, 0 < deriv f x) ∧ (∀ x ∈ Ioo c b, deriv f x < 0)) :
    IsLocalExtr f c := by
  rcases hs with ⟨hdL, hdR⟩ | ⟨hdL, hdR⟩
  · have hanti := strictAntiOn_of_deriv_neg (convex_Icc a c) hf.continuousOn
      (by rw [interior_Icc]; exact hdL)
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc c b) hf.continuousOn
      (by rw [interior_Icc]; exact hdR)
    refine Or.inl (Filter.eventually_of_mem (Ioo_mem_nhds hac hcb) fun x hx ↦ ?_)
    rcases le_total x c with hle | hge
    · exact hanti.antitoneOn ⟨hx.1.le, hle⟩ ⟨hac.le, le_rfl⟩ hle
    · exact hmono.monotoneOn ⟨le_rfl, hcb.le⟩ ⟨hge, hx.2.le⟩ hge
  · have hmono := strictMonoOn_of_deriv_pos (convex_Icc a c) hf.continuousOn
      (by rw [interior_Icc]; exact hdL)
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc c b) hf.continuousOn
      (by rw [interior_Icc]; exact hdR)
    refine Or.inr (Filter.eventually_of_mem (Ioo_mem_nhds hac hcb) fun x hx ↦ ?_)
    rcases le_total x c with hle | hge
    · exact hmono.monotoneOn ⟨hx.1.le, hle⟩ ⟨hac.le, le_rfl⟩ hle
    · exact hanti.antitoneOn ⟨le_rfl, hcb.le⟩ ⟨hge, hx.2.le⟩ hge

private lemma logistic39_strictMonoOn :
    StrictMonoOn (Dynamics.logisticMap (39 / 10)) (Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (Dynamics.continuous_logisticMap (39 / 10)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_logisticMap (39 / 10) x).deriv]
  exact mul_pos (by norm_num) (by linarith [hx.2])

private lemma logistic39_strictAntiOn :
    StrictAntiOn (Dynamics.logisticMap (39 / 10)) (Icc (1 / 2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    (Dynamics.continuous_logisticMap (39 / 10)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_logisticMap (39 / 10) x).deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (by linarith [hx.1])

private lemma contDiff_logistic39_iter3 :
    ContDiff ℝ 1 ((Dynamics.logisticMap (39 / 10))^[3]) := by
  have h1 := contDiff_logisticMap (39 / 10 : ℝ)
  have h3 : (Dynamics.logisticMap (39 / 10 : ℝ))^[3] =
      fun x ↦ Dynamics.logisticMap (39 / 10)
        (Dynamics.logisticMap (39 / 10) (Dynamics.logisticMap (39 / 10) x)) := by
    ext x; simp [Function.iterate_succ_apply']
  rw [h3]
  exact h1.comp (h1.comp h1)

private lemma hasDerivAt_logistic39_iter3 (x : ℝ) :
    HasDerivAt ((Dynamics.logisticMap (39 / 10))^[3])
      ((39 / 10 * (1 - 2 * Dynamics.logisticMap (39 / 10)
          (Dynamics.logisticMap (39 / 10) x))) *
        ((39 / 10 * (1 - 2 * Dynamics.logisticMap (39 / 10) x)) *
          (39 / 10 * (1 - 2 * x)))) x := by
  let L := Dynamics.logisticMap (39 / 10 : ℝ)
  have hc := (hasDerivAt_logisticMap (39 / 10) (L (L x))).comp x
    ((hasDerivAt_logisticMap (39 / 10) (L x)).comp x (hasDerivAt_logisticMap (39 / 10) x))
  have h3 : L^[3] = fun t ↦ L (L (L t)) := by ext t; simp [Function.iterate_succ_apply']
  rwa [h3]

private lemma deriv_logistic39_iter3_one_sub (x : ℝ) :
    deriv ((Dynamics.logisticMap (39 / 10))^[3]) (1 - x) =
      -deriv ((Dynamics.logisticMap (39 / 10))^[3]) x := by
  have h1 := (hasDerivAt_logistic39_iter3 (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have heq : (Dynamics.logisticMap (39 / 10 : ℝ))^[3] ∘ HSub.hSub 1 =
      (Dynamics.logisticMap (39 / 10 : ℝ))^[3] := funext fun t ↦ by
    simp only [Function.comp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Dynamics.logisticMap_one_sub]
  rw [heq, ← (hasDerivAt_logistic39_iter3 (1 - x)).deriv] at h1
  linarith [h1.deriv]

/-- The third iterate `(Dynamics.logisticMap (39 / 10))^[3]` (`Section 5(a)`) is an 8-branch
folding domain function on `[0, 1]` with `4` critical values `{0, 1521/16000, L(1521/16000),
39/40}` (`critValCount = 3`) and `N = 400` grid convergence bound `≤ 1 / 400` for
`trigInputMeasure 0 1 5`. -/
theorem exists_isFoldingDomainFunction_logisticMap_iter3_ex5a :
    ∃ nodes : Fin 9 → ℝ,
      let g := (Dynamics.logisticMap (39 / 10))^[3]
      let μX := trigInputDensity 0 1 5
      IsFoldingDomainFunction g 0 1 nodes ∧
      critValFinset g nodes =
        {0, 1521 / 16000, Dynamics.logisticMap (39 / 10) (1521 / 16000), 39 / 40} ∧
      critValCount g nodes = 3 ∧
      (∀ u ∈ Icc 0 (fdfTotalVar g nodes),
        |NumericalAnalysis.piecewiseLinearInterp
            (fun r : Fin 401 ↦ unfoldFDF g nodes (fdfGrid 0 1 400 r))
            (fdfGrid 0 1 400) u - invFDF g nodes u| ≤ 1 / 400) ∧
      ((trigInputMeasure 0 1 5).map g =
        volume.withDensity fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y)) := by
  let L := Dynamics.logisticMap (39 / 10 : ℝ)
  let g := L^[3]
  have hLcont : Continuous L := Dynamics.continuous_logisticMap (39 / 10)
  have hL_1_40 : L (1 / 40) = 1521 / 16000 := by
    dsimp only [L]; rw [Dynamics.logisticMap_apply]; norm_num
  have hL_half : L (1 / 2) = 39 / 40 := by
    dsimp only [L]; rw [Dynamics.logisticMap_half]; norm_num
  have hL_39_40 : L (39 / 40) = 1521 / 16000 := by
    dsimp only [L]; rw [Dynamics.logisticMap_apply]; norm_num
  obtain ⟨p₁, hp₁I, hp₁⟩ := intermediate_value_Icc (by norm_num : (1 / 40 : ℝ) ≤ 1 / 2)
    hLcont.continuousOn (show (1 / 2 : ℝ) ∈ Icc (L (1 / 40)) (L (1 / 2)) by
      rw [hL_1_40, hL_half]; constructor <;> norm_num)
  have hp₁_gt : 1 / 40 < p₁ := lt_of_le_of_ne hp₁I.1 fun h ↦ by
    rw [← h, hL_1_40] at hp₁; norm_num at hp₁
  have hp₁_lt : p₁ < 1 / 2 := lt_of_le_of_ne hp₁I.2 fun h ↦ by
    rw [h, hL_half] at hp₁; norm_num at hp₁
  let p₂ : ℝ := 1 - p₁
  have hp₂_gt : 1 / 2 < p₂ := by dsimp only [p₂]; linarith
  have hp₂_lt : p₂ < 39 / 40 := by dsimp only [p₂]; linarith
  have hp₂_eq : L p₂ = 1 / 2 := by
    dsimp only [p₂, L]; rw [Dynamics.logisticMap_one_sub]; exact hp₁
  obtain ⟨a₁, ha₁I, ha₁⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ p₁)
    hLcont.continuousOn (show p₁ ∈ Icc (L 0) (L p₁) by
      rw [show L 0 = 0 from Dynamics.logisticMap_zero _, hp₁]; exact ⟨by linarith, hp₁_lt.le⟩)
  have ha₁_gt : 0 < a₁ := lt_of_le_of_ne ha₁I.1 fun h ↦ by
    dsimp only [L] at ha₁; rw [← h, Dynamics.logisticMap_zero] at ha₁; linarith
  have ha₁_lt : a₁ < p₁ := lt_of_le_of_ne ha₁I.2 fun h ↦ by
    rw [h, hp₁] at ha₁; linarith
  obtain ⟨a₂, ha₂I, ha₂⟩ := intermediate_value_Icc hp₁_lt.le hLcont.continuousOn
    (show p₂ ∈ Icc (L p₁) (L (1 / 2)) by
      dsimp only [p₂]; rw [hp₁, hL_half]; exact ⟨hp₂_gt.le, hp₂_lt.le⟩)
  have ha₂_gt : p₁ < a₂ := lt_of_le_of_ne ha₂I.1 fun h ↦ by
    rw [← h, hp₁] at ha₂; linarith
  have ha₂_lt : a₂ < 1 / 2 := lt_of_le_of_ne ha₂I.2 fun h ↦ by
    rw [h, hL_half] at ha₂; linarith
  let a₃ : ℝ := 1 - a₂
  let a₄ : ℝ := 1 - a₁
  let nodes : Fin 9 → ℝ := ![0, a₁, p₁, a₂, 1 / 2, a₃, p₂, a₄, 1]
  have hmono : StrictMono nodes := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> dsimp [nodes, a₃, p₂, a₄] <;> linarith
  have hsub := Order.isStrictIntervalSubdivision_iff.mpr ⟨hmono, rfl, rfl⟩
  have hm := logistic39_strictMonoOn
  have ha := logistic39_strictAntiOn
  have hL0 : L 0 = 0 := Dynamics.logisticMap_zero _
  have hd0 : ∀ x ∈ Ioo (nodes 0) (nodes 1), 0 < deriv g x := fun x hx ↦ by
    change x ∈ Ioo 0 a₁ at hx
    have hx_hi : x ≤ 1 / 2 := by linarith [hx.2, ha₁_lt, hp₁_lt]
    have ha₁_hi : a₁ ≤ 1 / 2 := by linarith [ha₁_lt, hp₁_lt]
    have hLx : L x ∈ Ioo 0 p₁ :=
      ⟨hL0 ▸ hm ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx_hi⟩ hx.1,
        ha₁ ▸ hm ⟨hx.1.le, hx_hi⟩ ⟨ha₁_gt.le, ha₁_hi⟩ hx.2⟩
    have hLx_hi : L x ≤ 1 / 2 := by linarith [hLx.2, hp₁_lt]
    have hp₁_lo : (0 : ℝ) ≤ p₁ := by linarith [hp₁_gt]
    have hLLx : L (L x) ∈ Ioo 0 (1 / 2) :=
      ⟨hL0 ▸ hm ⟨le_rfl, by norm_num⟩ ⟨hLx.1.le, hLx_hi⟩ hLx.1,
        hp₁ ▸ hm ⟨hLx.1.le, hLx_hi⟩ ⟨hp₁_lo, hp₁_lt.le⟩ hLx.2⟩
    rw [(hasDerivAt_logistic39_iter3 x).deriv]
    exact mul_pos (mul_pos (by norm_num) (by linarith [hLLx.2]))
      (mul_pos (mul_pos (by norm_num) (by linarith [hLx.2, hp₁_lt]))
        (mul_pos (by norm_num) (by linarith [hx.2, ha₁_lt, hp₁_lt])))
  have hd1 : ∀ x ∈ Ioo (nodes 1) (nodes 2), deriv g x < 0 := fun x hx ↦ by
    change x ∈ Ioo a₁ p₁ at hx
    have ha₁_hi : a₁ ≤ 1 / 2 := by linarith [ha₁_lt, hp₁_lt]
    have hx_lo : (0 : ℝ) ≤ x := by linarith [hx.1, ha₁_gt]
    have hx_hi : x ≤ 1 / 2 := by linarith [hx.2, hp₁_lt]
    have hp₁_lo : (0 : ℝ) ≤ p₁ := by linarith [hp₁_gt]
    have hLx : L x ∈ Ioo p₁ (1 / 2) :=
      ⟨ha₁ ▸ hm ⟨ha₁_gt.le, ha₁_hi⟩ ⟨hx_lo, hx_hi⟩ hx.1,
        hp₁ ▸ hm ⟨hx_lo, hx_hi⟩ ⟨hp₁_lo, hp₁_lt.le⟩ hx.2⟩
    have hLLx_gt : 1 / 2 < L (L x) :=
      hp₁ ▸ hm ⟨hp₁_lo, hp₁_lt.le⟩ ⟨hp₁_lo.trans hLx.1.le, hLx.2.le⟩ hLx.1
    rw [(hasDerivAt_logistic39_iter3 x).deriv]
    refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith [hLLx_gt])) ?_
    exact mul_pos (mul_pos (by norm_num) (by linarith [hLx.2]))
      (mul_pos (by norm_num) (by linarith [hx.2, hp₁_lt]))
  have hd2 : ∀ x ∈ Ioo (nodes 2) (nodes 3), 0 < deriv g x := fun x hx ↦ by
    change x ∈ Ioo p₁ a₂ at hx
    have hp₁_lo : (0 : ℝ) ≤ p₁ := by linarith [hp₁_gt]
    have hx_lo : (0 : ℝ) ≤ x := by linarith [hx.1, hp₁_gt]
    have hx_hi : x ≤ 1 / 2 := by linarith [hx.2, ha₂_lt]
    have ha₂_lo : (0 : ℝ) ≤ a₂ := by linarith [ha₂_gt, hp₁_gt]
    have hLx : L x ∈ Ioo (1 / 2) p₂ :=
      ⟨hp₁ ▸ hm ⟨hp₁_lo, hp₁_lt.le⟩ ⟨hx_lo, hx_hi⟩ hx.1,
        ha₂ ▸ hm ⟨hx_lo, hx_hi⟩ ⟨ha₂_lo, ha₂_lt.le⟩ hx.2⟩
    have hLx_hi : L x ≤ 1 := by linarith [hLx.2, hp₂_lt]
    have hp₂_hi : p₂ ≤ 1 := by linarith [hp₂_lt]
    have hLLx_gt : 1 / 2 < L (L x) :=
      hp₂_eq ▸ ha ⟨hLx.1.le, hLx_hi⟩ ⟨hp₂_gt.le, hp₂_hi⟩ hLx.2
    rw [(hasDerivAt_logistic39_iter3 x).deriv]
    have hprod1 : 39 / 10 * (1 - 2 * L (L x)) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (by linarith [hLLx_gt])
    have hprod2 : 39 / 10 * (1 - 2 * L x) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (by linarith [hLx.1])
    have hprod3 : 0 < 39 / 10 * (1 - 2 * x) :=
      mul_pos (by norm_num) (by linarith [hx.2, ha₂_lt])
    exact mul_pos_of_neg_of_neg hprod1 (mul_neg_of_neg_of_pos hprod2 hprod3)
  have hd3 : ∀ x ∈ Ioo (nodes 3) (nodes 4), deriv g x < 0 := fun x hx ↦ by
    change x ∈ Ioo a₂ (1 / 2) at hx
    have ha₂_lo : (0 : ℝ) ≤ a₂ := by linarith [ha₂_gt, hp₁_gt]
    have hx_lo : (0 : ℝ) ≤ x := by linarith [hx.1, ha₂_gt, hp₁_gt]
    have hLx : L x ∈ Ioo p₂ (39 / 40) :=
      ⟨ha₂ ▸ hm ⟨ha₂_lo, ha₂_lt.le⟩ ⟨hx_lo, hx.2.le⟩ hx.1,
        hL_half ▸ hm ⟨hx_lo, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2⟩
    have hp₂_hi : p₂ ≤ 1 := by linarith [hp₂_lt]
    have hLx_lo : 1 / 2 ≤ L x := by linarith [hLx.1, hp₂_gt]
    have hLx_hi : L x ≤ 1 := by linarith [hLx.2]
    have hLLx_lt : L (L x) < 1 / 2 :=
      hp₂_eq ▸ ha ⟨hp₂_gt.le, hp₂_hi⟩ ⟨hLx_lo, hLx_hi⟩ hLx.1
    rw [(hasDerivAt_logistic39_iter3 x).deriv]
    have hprod1 : 0 < 39 / 10 * (1 - 2 * L (L x)) :=
      mul_pos (by norm_num) (by linarith [hLLx_lt])
    have hprod2 : 39 / 10 * (1 - 2 * L x) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (by linarith [hLx.1, hp₂_gt])
    have hprod3 : 0 < 39 / 10 * (1 - 2 * x) := mul_pos (by norm_num) (by linarith [hx.2])
    exact mul_neg_of_pos_of_neg hprod1 (mul_neg_of_neg_of_pos hprod2 hprod3)
  have hd4 : ∀ x ∈ Ioo (nodes 4) (nodes 5), 0 < deriv g x := fun x hx ↦ by
    change x ∈ Ioo (1 / 2) (1 - a₂) at hx
    have hs : 1 - x ∈ Ioo (nodes 3) (nodes 4) := by
      change 1 - x ∈ Ioo a₂ (1 / 2)
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsym := deriv_logistic39_iter3_one_sub x
    have := hd3 (1 - x) hs
    dsimp only [g, L] at *; linarith
  have hd5 : ∀ x ∈ Ioo (nodes 5) (nodes 6), deriv g x < 0 := fun x hx ↦ by
    change x ∈ Ioo (1 - a₂) (1 - p₁) at hx
    have hs : 1 - x ∈ Ioo (nodes 2) (nodes 3) := by
      change 1 - x ∈ Ioo p₁ a₂
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsym := deriv_logistic39_iter3_one_sub x
    have := hd2 (1 - x) hs
    dsimp only [g, L] at *; linarith
  have hd6 : ∀ x ∈ Ioo (nodes 6) (nodes 7), 0 < deriv g x := fun x hx ↦ by
    change x ∈ Ioo (1 - p₁) (1 - a₁) at hx
    have hs : 1 - x ∈ Ioo (nodes 1) (nodes 2) := by
      change 1 - x ∈ Ioo a₁ p₁
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsym := deriv_logistic39_iter3_one_sub x
    have := hd1 (1 - x) hs
    dsimp only [g, L] at *; linarith
  have hd7 : ∀ x ∈ Ioo (nodes 7) (nodes 8), deriv g x < 0 := fun x hx ↦ by
    change x ∈ Ioo (1 - a₁) 1 at hx
    have hs : 1 - x ∈ Ioo (nodes 0) (nodes 1) := by
      change 1 - x ∈ Ioo 0 a₁
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsym := deriv_logistic39_iter3_one_sub x
    have := hd0 (1 - x) hs
    dsimp only [g, L] at *; linarith
  have hg_cont : Continuous g := hLcont.iterate 3
  have hg : IsFoldingDomainFunction g 0 1 nodes := by
    refine ⟨by norm_num, hsub, contDiff_logistic39_iter3.contDiffOn, ?_, ?_⟩
    · intro j x hx
      fin_cases j
      · exact (hd0 x hx).ne'
      · exact (hd1 x hx).ne
      · exact (hd2 x hx).ne'
      · exact (hd3 x hx).ne
      · exact (hd4 x hx).ne'
      · exact (hd5 x hx).ne
      · exact (hd6 x hx).ne'
      · exact (hd7 x hx).ne
    · intro j hj0 hjk
      interval_cases j
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (0 : Fin 9) < 1))
          (hmono (by decide : (1 : Fin 9) < 2)) (Or.inr ⟨hd0, hd1⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (1 : Fin 9) < 2))
          (hmono (by decide : (2 : Fin 9) < 3)) (Or.inl ⟨hd1, hd2⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (2 : Fin 9) < 3))
          (hmono (by decide : (3 : Fin 9) < 4)) (Or.inr ⟨hd2, hd3⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (3 : Fin 9) < 4))
          (hmono (by decide : (4 : Fin 9) < 5)) (Or.inl ⟨hd3, hd4⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (4 : Fin 9) < 5))
          (hmono (by decide : (5 : Fin 9) < 6)) (Or.inr ⟨hd4, hd5⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (5 : Fin 9) < 6))
          (hmono (by decide : (6 : Fin 9) < 7)) (Or.inl ⟨hd5, hd6⟩)
      · exact isLocalExtr_of_deriv_sign_change hg_cont (hmono (by decide : (6 : Fin 9) < 7))
          (hmono (by decide : (7 : Fin 9) < 8)) (Or.inr ⟨hd6, hd7⟩)
  have hg_sym (x : ℝ) : g (1 - x) = g x := by
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero_apply, L,
      Dynamics.logisticMap_one_sub]
  have hga₁ : g a₁ = 39 / 40 := by
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero_apply, ha₁, hp₁, hL_half]
  have hgp₁ : g p₁ = 1521 / 16000 := by
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero_apply, hp₁, hL_half,
      hL_39_40]
  have hga₂ : g a₂ = 39 / 40 := by
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero_apply, ha₂, hp₂_eq,
      hL_half]
  have hghalf : g (1 / 2) = L (1521 / 16000) := by
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero_apply, hL_half, hL_39_40]
  have hcritSet : critValFinset g nodes = {0, 1521 / 16000, L (1521 / 16000), 39 / 40} := by
    ext y
    rw [mem_critValFinset_iff]
    simp only [Fin.exists_fin_succ, Fin.isValue, nodes, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
    have hg0 : g 0 = 0 := logisticMap_ex5a_bounds.1
    have hg1 : g 1 = 0 := logisticMap_ex5a_bounds.2.1
    have hga₃ : g a₃ = 39 / 40 := (hg_sym a₂).trans hga₂
    have hgp₂ : g p₂ = 1521 / 16000 := (hg_sym p₁).trans hgp₁
    have hga₄ : g a₄ = 39 / 40 := (hg_sym a₁).trans hga₁
    rw [hg0, hga₁, hgp₁, hga₂, hghalf, hga₃, hgp₂, hga₄, hg1]
    tauto
  have hcard4 : (critValFinset g nodes).card = 4 := by
    rw [hcritSet]
    have hv1 : (0 : ℝ) < 1521 / 16000 := by norm_num
    have hv2 : (1521 / 16000 : ℝ) < L (1521 / 16000) := by
      dsimp only [L]; rw [Dynamics.logisticMap_apply]; norm_num
    have hv3 : L (1521 / 16000) < 39 / 40 := by
      dsimp only [L]; rw [Dynamics.logisticMap_apply]; norm_num
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by linarith, by linarith, by linarith⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by linarith, by linarith⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
      Finset.card_singleton]
  have hμ : ((volume.restrict (Icc 0 1)).withDensity fun x ↦
      ENNReal.ofReal (trigInputDensity 0 1 5 x)) = trigInputMeasure 0 1 5 :=
    trigInputMeasure_eq_restrict_withDensity 5
  refine ⟨nodes, hg, hcritSet, by rw [critValCount_def, hcard4], fun u hu ↦ ?_, ?_⟩
  · have hbd := abs_piecewiseLinearInterp_fdfGrid_sub_invFDF_le hg (N := 400) (by decide) hu
    exact hbd.trans_eq (by norm_num)
  · rw [← hμ]
    exact map_withDensity_eq_withDensity_fdfOutputDensity_of_continuousOn hg
      (continuousOn_trigInputDensity 0 1 5)
      fun x _ ↦ trigInputDensity_nonneg (by norm_num) 5 x

/-! ### Section 5(b): Duffing and Pendulum Shooting IVPs (`\eqref{eq-5.2}`, `\eqref{eq-5.3}`) -/

/-- Exact analytical solution `y_ϕ(t)` of the Duffing IVP `\eqref{eq-5.2}` (`y'' + 4 y^3 = 0,
y(0) = 0, y'(0) = ϕ`) for `0 ≤ ϕ`, expressed via `TauCeti.Real.jacobiCn`. -/
noncomputable def duffingSolution (ϕ t : ℝ) : ℝ :=
  Real.sqrt (ϕ / Real.sqrt 2) *
    TauCeti.Real.jacobiCn (1 / Real.sqrt 2)
      (2 * Real.sqrt (ϕ / Real.sqrt 2) * t - TauCeti.Real.legendreK (1 / Real.sqrt 2))

/-- Definitional expansion of `duffingSolution`. -/
theorem duffingSolution_def (ϕ t : ℝ) :
    duffingSolution ϕ t =
      Real.sqrt (ϕ / Real.sqrt 2) *
        TauCeti.Real.jacobiCn (1 / Real.sqrt 2)
          (2 * Real.sqrt (ϕ / Real.sqrt 2) * t - TauCeti.Real.legendreK (1 / Real.sqrt 2)) := by
  rfl

/-- For `0 ≤ ϕ`, `duffingSolution ϕ` solves the Duffing IVP `\eqref{eq-5.2}`: `y(0) = 0`,
`y'(0) = ϕ`, and `y''(t) = -4 * y(t)^3` for all `t`. -/
theorem duffingSolution_ivp {ϕ : ℝ} (hϕ : 0 ≤ ϕ) :
    duffingSolution ϕ 0 = 0 ∧
      deriv (duffingSolution ϕ) 0 = ϕ ∧
      (∀ t : ℝ, HasDerivAt (deriv (duffingSolution ϕ)) (-4 * (duffingSolution ϕ t) ^ 3) t) := by
  rcases eq_or_lt_of_le hϕ with rfl | hpos
  · have hzero : duffingSolution 0 = fun _ ↦ 0 := by
      ext t; simp [duffingSolution_def]
    rw [hzero]
    refine ⟨rfl, by simp, fun t ↦ ?_⟩
    convert hasDerivAt_const t (0 : ℝ) using 1
    · ext s; simp
    · ring
  · let k : ℝ := 1 / Real.sqrt 2
    let A : ℝ := Real.sqrt (ϕ / Real.sqrt 2)
    let ω : ℝ := 2 * A
    let K : ℝ := TauCeti.Real.legendreK k
    let u : ℝ → ℝ := fun s ↦ ω * s - K
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hk2 : k ^ 2 = 1 / 2 := by dsimp [k]; rw [div_pow, one_pow, hsq2]
    have hk : k ^ 2 < 1 := by rw [hk2]; norm_num
    have hA2 : A ^ 2 = ϕ / Real.sqrt 2 := Real.sq_sqrt (div_nonneg hϕ (by positivity))
    have hd1 : ∀ t : ℝ, HasDerivAt (duffingSolution ϕ)
        (-A * ω * TauCeti.Real.jacobiSn k (u t) * TauCeti.Real.jacobiDn k (u t)) t := by
      intro t
      have hu : HasDerivAt u ω t := by
        simpa [u] using ((hasDerivAt_id t).const_mul ω).sub_const K
      have hcn := (TauCeti.Real.hasDerivAt_jacobiCn hk (u t)).comp t hu
      convert hcn.const_mul A using 1
      · ext s; rfl
      · ring
    have hd_eq : deriv (duffingSolution ϕ) =
        fun s ↦ -A * ω * TauCeti.Real.jacobiSn k (u s) * TauCeti.Real.jacobiDn k (u s) :=
      funext fun s ↦ (hd1 s).deriv
    have hy0 : duffingSolution ϕ 0 = 0 := by
      rw [duffingSolution_def]
      change A * TauCeti.Real.jacobiCn k (ω * 0 - K) = 0
      rw [mul_zero, zero_sub, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiCn_legendreK hk,
        mul_zero]
    have hv0 : deriv (duffingSolution ϕ) 0 = ϕ := by
      rw [(hd1 0).deriv]
      dsimp [u]
      rw [mul_zero, zero_sub, TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiSn_legendreK hk,
        TauCeti.Real.jacobiDn_neg, TauCeti.Real.jacobiDn_legendreK hk, hk2]
      have hrt : Real.sqrt (1 - 1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [hrt]
      dsimp [ω]
      calc (-A * (2 * A) * -1 * (1 / Real.sqrt 2))
          = 2 * A ^ 2 / Real.sqrt 2 := by ring
        _ = 2 * (ϕ / Real.sqrt 2) / Real.sqrt 2 := by rw [hA2]
        _ = ϕ * 2 / (Real.sqrt 2) ^ 2 := by ring
        _ = ϕ := by rw [hsq2]; ring
    refine ⟨hy0, hv0, fun t ↦ ?_⟩
    rw [hd_eq]
    have hu : HasDerivAt u ω t := by
      simpa [u] using ((hasDerivAt_id t).const_mul ω).sub_const K
    have hsn := (TauCeti.Real.hasDerivAt_jacobiSn hk (u t)).comp t hu
    have hdn := (TauCeti.Real.hasDerivAt_jacobiDn hk (u t)).comp t hu
    have hprod := (hsn.mul hdn).const_mul (-A * ω)
    have hdn2 := TauCeti.Real.jacobiDn_sq hk.le (u t)
    have hsc2 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (u t)
    convert hprod using 1
    · ext s; simp [mul_assoc]
    · rw [duffingSolution_def]
      change -4 * (A * TauCeti.Real.jacobiCn k (u t)) ^ 3 =
        -A * ω * (TauCeti.Real.jacobiCn k (u t) * TauCeti.Real.jacobiDn k (u t) * ω *
          TauCeti.Real.jacobiDn k (u t) + TauCeti.Real.jacobiSn k (u t) *
          (-(k ^ 2) * TauCeti.Real.jacobiSn k (u t) * TauCeti.Real.jacobiCn k (u t) * ω))
      have hdn_id : TauCeti.Real.jacobiDn k (u t) ^ 2 - k ^ 2 * TauCeti.Real.jacobiSn k (u t) ^ 2 =
          TauCeti.Real.jacobiCn k (u t) ^ 2 := by
        rw [hdn2, hk2]; linarith
      dsimp only [ω]
      calc -4 * (A * TauCeti.Real.jacobiCn k (u t)) ^ 3
          = -A * (2 * A) ^ 2 * TauCeti.Real.jacobiCn k (u t) *
              TauCeti.Real.jacobiCn k (u t) ^ 2 := by ring
        _ = -A * (2 * A) ^ 2 * TauCeti.Real.jacobiCn k (u t) *
              (TauCeti.Real.jacobiDn k (u t) ^ 2 - k ^ 2 * TauCeti.Real.jacobiSn k (u t) ^ 2) := by
            rw [hdn_id]
        _ = -A * (2 * A) *
              (TauCeti.Real.jacobiCn k (u t) * TauCeti.Real.jacobiDn k (u t) * (2 * A) *
                TauCeti.Real.jacobiDn k (u t) + TauCeti.Real.jacobiSn k (u t) *
                (-(k ^ 2) * TauCeti.Real.jacobiSn k (u t) * TauCeti.Real.jacobiCn k (u t) *
                  (2 * A))) := by ring

private lemma hasDerivAt_duffingSolution {ϕ : ℝ} (hϕ : 0 ≤ ϕ) (t : ℝ) :
    HasDerivAt (duffingSolution ϕ) (deriv (duffingSolution ϕ) t) t := by
  rcases eq_or_lt_of_le hϕ with rfl | _
  · have hzero : duffingSolution 0 = fun _ ↦ 0 := by ext s; simp [duffingSolution_def]
    rw [hzero, deriv_const]
    exact hasDerivAt_const t (0 : ℝ)
  · let k : ℝ := 1 / Real.sqrt 2
    have hk : k ^ 2 < 1 := by
      dsimp only [k]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hu : HasDerivAt
        (fun s ↦ 2 * Real.sqrt (ϕ / Real.sqrt 2) * s - TauCeti.Real.legendreK k)
        (2 * Real.sqrt (ϕ / Real.sqrt 2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.sqrt (ϕ / Real.sqrt 2))).sub_const
        (TauCeti.Real.legendreK k)
    have hcn := ((TauCeti.Real.hasDerivAt_jacobiCn hk _).comp t hu).const_mul
      (Real.sqrt (ϕ / Real.sqrt 2))
    have hcn' : HasDerivAt (duffingSolution ϕ) _ t :=
      hcn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rwa [hcn'.deriv]

/-- Section 5(b) Duffing model (`\eqref{eq-5.2}`): `trigInputMeasure 0 5 5` is a probability
measure on `[0, 5]`, every `ϕ ∈ [0, 5]` yields an analytical solution `duffingSolution ϕ` with
conserved energy `(1 / 2) * ϕ ^ 2` and amplitude bound `y(t) ^ 4 ≤ (1 / 2) * ϕ ^ 2`, and the
Section 5(b) grid `fdfGrid 0 5 300` has step `1 / 60`. -/
theorem duffing_ex5b_energy :
    MeasureTheory.IsProbabilityMeasure (trigInputMeasure 0 5 5) ∧
      (∀ i : Fin 300, fdfGrid 0 5 300 i.succ - fdfGrid 0 5 300 i.castSucc = 1 / 60) ∧
      (∀ ϕ ∈ Icc (0 : ℝ) 5, ∀ t : ℝ,
        duffingEnergy (duffingSolution ϕ t) (deriv (duffingSolution ϕ) t) = (1 / 2) * ϕ ^ 2 ∧
        (duffingSolution ϕ t) ^ 4 ≤ (1 / 2) * ϕ ^ 2) := by
  refine ⟨isProbabilityMeasure_trigInputMeasure (by norm_num) 5, fun i ↦ ?_, fun ϕ hϕ t ↦ ?_⟩
  · rw [fdfGrid_step]; norm_num
  · obtain ⟨hy0, hv0, hd2⟩ := duffingSolution_ivp hϕ.1
    have hcons := duffingEnergy_eq_of_solution (fun s ↦ hasDerivAt_duffingSolution hϕ.1 s) hd2 t
    rw [hy0, hv0] at hcons
    simp only [duffingEnergy_apply] at hcons
    have hzero4 : (0 : ℝ) ^ 4 = 0 := by norm_num
    rw [hzero4, add_zero] at hcons
    have hv_nn : 0 ≤ (1 / 2 : ℝ) * (deriv (duffingSolution ϕ) t) ^ 2 := by positivity
    exact ⟨by rw [duffingEnergy_apply]; exact hcons, by linarith⟩

/-- Section 5(b) pendulum model (`\eqref{eq-5.3}`): `trigInputMeasure 0 (199 / 100) 5` is a
probability measure on `[0, 1.99]`, every `ϕ ∈ [0, 1.99]` satisfies `|ϕ| < 2` so
`pendulumSolution ϕ` solves `\eqref{eq-5.3}`, stays inside the separatrix strip `(-π, π)` at all
times (including `t = 18`), and the Section 5(b) grid `fdfGrid 0 (199 / 100) 200` has step
`199 / 20000`. -/
theorem pendulum_ex5b_ivp :
    MeasureTheory.IsProbabilityMeasure (trigInputMeasure 0 (199 / 100) 5) ∧
      (∀ i : Fin 200,
        fdfGrid 0 (199 / 100) 200 i.succ - fdfGrid 0 (199 / 100) 200 i.castSucc = 199 / 20000) ∧
      (∀ ϕ ∈ Icc (0 : ℝ) (199 / 100),
        pendulumSolution ϕ 0 = 0 ∧
        deriv (pendulumSolution ϕ) 0 = ϕ ∧
        (∀ t : ℝ, HasDerivAt (deriv (pendulumSolution ϕ)) (-Real.sin (pendulumSolution ϕ t)) t) ∧
        (∀ t : ℝ, pendulumSolution ϕ t ∈ Ioo (-Real.pi) Real.pi) ∧
        pendulumSolution ϕ 18 ∈ Ioo (-Real.pi) Real.pi) := by
  refine ⟨isProbabilityMeasure_trigInputMeasure (by norm_num) 5, fun i ↦ ?_, fun ϕ hϕ ↦ ?_⟩
  · rw [fdfGrid_step]; norm_num
  · have hϕ2 : |ϕ| < 2 := abs_lt.mpr ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩
    obtain ⟨hy0, hv0, hd2, hstrip⟩ := pendulumSolution_ivp hϕ2
    exact ⟨hy0, hv0, hd2, hstrip, hstrip 18⟩

end Papers.arxiv_2308_03455
