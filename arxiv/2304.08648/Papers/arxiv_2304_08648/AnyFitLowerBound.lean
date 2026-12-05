module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Murhekar, David Arbour, Tung Mai,
   Anup Rao, "Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud",
   arXiv:2304.08648, https://arxiv.org/abs/2304.08648. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08648.Algorithms

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General Any Fit Lower Bound for Dynamic Vector Bin Packing

This module formalizes Theorem 4 (`thm:lb-anyfit`, Section 6) of Murhekar, Arbour, Mai, and Rao,
*"Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud"* (`arXiv:2304.08648`),
together with reusable online trace-simulation helpers shared across the Section 6 lower bounds.

## Main definitions

- `anyFitLBInstance`: normalized adversarial item sequence family forcing any Any Fit packing
  algorithm to achieve competitive ratio approaching `(μ + 1) * d`.

## Main results

- `packing_cost_ge_of_binSpan_ge`, `packing_binSpan_ge_of_subset`, `packing_binSpan_le_of_subset`,
  `isBinOpenAt_trace_iff_of_assign`, `binLoadAt_trace_eq_of_assign`,
  `anyFit_step_new_bin_of_not_fit`, `anyFit_step_select_some_of_exists_fit`,
  `anyFit_step_unique_bin`: reusable lower-bound and Any Fit trace-simulation lemmas.
- `thm_lb_anyfit_normalized`, `thm_lb_anyfit`: Theorem 4 (`thm:lb-anyfit`), every Any Fit packing
  algorithm has competitive ratio at least `(μ + 1) * d`.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Reusable Lower-Bound & Trace-Simulation Helpers -/

/-- If `k ≤ P.numBins` and each of the first `k` bins has span at least `c`, then
`k * c ≤ P.cost`. -/
theorem packing_cost_ge_of_binSpan_ge {d : ℕ} {R : List (Item d)} (P : Packing R)
    {k : ℕ} (hk : k ≤ P.numBins) {c : ℝ}
    (hbin : ∀ b : Fin P.numBins, b.1 < k → c ≤ P.binSpan b) :
    (k : ℝ) * c ≤ P.cost := by
  rw [Packing.cost_eq_sum_binSpan]
  let S : Finset (Fin P.numBins) := Finset.univ.filter (fun b : Fin P.numBins ↦ b.1 < k)
  have hcard : S.card = k := by
    have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun (b : Fin P.numBins) hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
      intro x _
      exact ⟨⟨x.1, lt_of_lt_of_le x.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  calc (k : ℝ) * c = ∑ _b ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ b ∈ S, P.binSpan b := Finset.sum_le_sum fun b hb ↦ hbin b (Finset.mem_filter.mp hb).2
    _ ≤ ∑ b : Fin P.numBins, P.binSpan b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun b _ _ ↦ P.binSpan_nonneg b

/-- If `[a, b) ⊆ P.binActiveSet bin` with `a ≤ b`, then `b - a ≤ P.binSpan bin`. -/
theorem packing_binSpan_ge_of_subset {d : ℕ} {R : List (Item d)} (P : Packing R)
    (bin : Fin P.numBins) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Ico a b ⊆ P.binActiveSet bin) :
    b - a ≤ P.binSpan bin := by
  rw [Packing.binSpan_eq_volume_real]
  calc b - a = max (b - a) 0 := (max_eq_left (sub_nonneg.mpr hab)).symm
    _ = volume.real (Set.Ico a b) := Real.volume_real_Ico.symm
    _ ≤ volume.real (P.binActiveSet bin) :=
        MeasureTheory.measureReal_mono hsub (P.volume_binActiveSet_lt_top bin).ne

/-- If `P.binActiveSet bin ⊆ [a, b)` with `a ≤ b`, then `P.binSpan bin ≤ b - a`. -/
theorem packing_binSpan_le_of_subset {d : ℕ} {R : List (Item d)} (P : Packing R)
    (bin : Fin P.numBins) {a b : ℝ} (hab : a ≤ b)
    (hsub : P.binActiveSet bin ⊆ Set.Ico a b) :
    P.binSpan bin ≤ b - a := by
  rw [Packing.binSpan_eq_volume_real]
  calc volume.real (P.binActiveSet bin)
      ≤ volume.real (Set.Ico a b) :=
        MeasureTheory.measureReal_mono hsub (measure_Ico_lt_top).ne
    _ = max (b - a) 0 := Real.volume_real_Ico
    _ = b - a := max_eq_left (sub_nonneg.mpr hab)

/-- Characterization of `isBinOpenAt` for an Any Fit trace prefix whose bin assignments are `f`. -/
theorem isBinOpenAt_trace_iff_of_assign {d : ℕ} (A : AnyFitAlgorithm d) {R : List (Item d)}
    {k : ℕ} (hk : k ≤ R.length) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, (hi : i < k) → A.binOf R ⟨i, lt_of_lt_of_le hi hk⟩ = f i)
    (t : ℚ) (b : ℕ) :
    isBinOpenAt (A.trace R k).placed t b ↔
      ∃ i : Fin k, f i.1 = b ∧ t < (R[i.1]'(lt_of_lt_of_le i.2 hk)).departure := by
  have hlen : (A.trace R k).placed.length = k := A.trace_placed_length R hk
  constructor
  · rintro ⟨p, hp, hpb, hpdep⟩
    rcases List.getElem_of_mem hp with ⟨idx, hidx, hpeq⟩
    have hidx_k : idx < k := hlen ▸ hidx
    have hget := A.trace_placed_getElem R hk le_rfl idx hidx_k
    have hitem := A.trace_placed_item R hk idx hidx_k
    refine ⟨⟨idx, hidx_k⟩, ?_, ?_⟩
    · rw [← hf idx hidx_k, A.binOf_eq_trace_placed]
      change ((A.trace R R.length).placed[idx]'(by
        rw [A.trace_placed_length R le_rfl]; exact lt_of_lt_of_le hidx_k hk)).2 = b
      rw [hget]
      have : ((A.trace R k).placed[idx]'hidx).2 = b := by rw [hpeq]; exact hpb
      exact this
    · have : ((A.trace R k).placed[idx]'hidx).1.departure =
          (R[idx]'(lt_of_lt_of_le hidx_k hk)).departure := congrArg Item.departure hitem
      rw [← this, hpeq]
      exact hpdep
  · rintro ⟨i, hfi, hdep⟩
    have hget := A.trace_placed_getElem R hk le_rfl i.1 i.2
    have hitem := A.trace_placed_item R hk i.1 i.2
    refine ⟨(A.trace R k).placed[i.1]'(by omega), List.getElem_mem _, ?_, ?_⟩
    · have hbin := hf i.1 i.2
      rw [A.binOf_eq_trace_placed] at hbin
      rw [← hfi, ← hbin]
      exact (congrArg Prod.snd hget).symm
    · have : ((A.trace R k).placed[i.1]'(by omega)).1.departure =
          (R[i.1]'(lt_of_lt_of_le i.2 hk)).departure := congrArg Item.departure hitem
      rwa [this]

/-- Exact formula for `binLoadAt` on an Any Fit trace prefix whose bin assignments equal `f`. -/
theorem binLoadAt_trace_eq_of_assign {d : ℕ} (A : AnyFitAlgorithm d) {R : List (Item d)}
    {k : ℕ} (hk : k ≤ R.length) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, (hi : i < k) → A.binOf R ⟨i, lt_of_lt_of_le hi hk⟩ = f i)
    (t : ℚ) (b : ℕ) (c : Fin d) :
    binLoadAt (A.trace R k).placed t b c =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k ↦ f i.1 = b ∧ t < (R[i.1]'(lt_of_lt_of_le i.2 hk)).departure),
        (R[i.1]'(lt_of_lt_of_le i.2 hk)).size c := by
  classical
  rw [binLoadAt_eq_finset_sum]
  have hlen : (A.trace R k).placed.length = k := A.trace_placed_length R hk
  refine Finset.sum_nbij (fun u ↦ ⟨u.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have huk : u.1 < k := by omega
    have hget := A.trace_placed_getElem R hk le_rfl u.1 huk
    have hitem := A.trace_placed_item R hk u.1 huk
    refine ⟨?_, ?_⟩
    · rw [← hf u.1 huk, A.binOf_eq_trace_placed]
      change ((A.trace R R.length).placed[u.1]'(by
        rw [A.trace_placed_length R le_rfl]; exact lt_of_lt_of_le huk hk)).2 = b
      rw [hget]
      exact hu.1
    · have hu2 : t < ((A.trace R k).placed[u.1]'(by omega)).1.departure := hu.2
      rwa [hitem] at hu2
  · intro u₁ _ u₂ _ h
    dsimp only at h
    exact Fin.ext (Fin.mk.inj h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let u : Fin (A.trace R k).placed.length := ⟨i.1, by omega⟩
    refine ⟨u, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hget := A.trace_placed_getElem R hk le_rfl i.1 i.2
    have hitem := A.trace_placed_item R hk i.1 i.2
    refine ⟨?_, ?_⟩
    · change ((A.trace R k).placed[i.1]'(by omega)).2 = b
      have hbin := hf i.1 i.2
      rw [A.binOf_eq_trace_placed] at hbin
      rw [← hi.1, ← hbin]
      exact (congrArg Prod.snd hget).symm
    · change t < ((A.trace R k).placed[i.1]'(by omega)).1.departure
      rw [hitem]
      exact hi.2
  · intro u _
    exact congrArg (fun r : Item d ↦ r.size c) (A.trace_placed_item R hk u.1 (by omega))

/-- If no open bin at step `k` can accommodate `R[k]`, Any Fit opens `nextBin`. -/
theorem anyFit_step_new_bin_of_not_fit {d : ℕ} (A : AnyFitAlgorithm d) {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k < R.length)
    (hno : ∀ b : ℕ, isBinOpenAt (A.trace R k).placed R[k].arrival b →
      ∃ c : Fin d, 1 < binLoadAt (A.trace R k).placed R[k].arrival b c + R[k].size c) :
    A.binOf R ⟨k, hk⟩ = (A.trace R k).nextBin ∧
      (A.trace R (k + 1)).nextBin = (A.trace R k).nextBin + 1 := by
  set openL := openBinsBefore (A.trace R k) R[k]
  set openWithLoads := openL.map
    (fun x ↦ (x, binLoadAt (A.trace R k).placed R[k].arrival x))
  have hsel : A.select openWithLoads R[k].size = none := by
    cases hs : A.select openWithLoads R[k].size with
    | none => rfl
    | some b =>
      exfalso
      have hspec := A.select_spec openWithLoads R[k].size
      rw [hs] at hspec
      rcases hspec with ⟨load, hmem, hfit⟩
      rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
      have hxb : x = b := congrArg Prod.fst hxeq
      have hload : binLoadAt (A.trace R k).placed R[k].arrival x = load := congrArg Prod.snd hxeq
      have hopen : isBinOpenAt (A.trace R k).placed R[k].arrival b :=
        hxb ▸ ((A.openBinsBefore_mem_iff hsort hk x).mp hx)
      rcases hno b hopen with ⟨c, hc⟩
      have hfc := hfit c
      rw [← hload, hxb] at hfc
      linarith
  refine ⟨A.binOf_eq_step_select_none R ⟨k, hk⟩ hsel, ?_⟩
  rw [A.trace_succ_of_lt R hk, A.step_of_select_none _ _ hsel]

/-- If there is at least one fitting open bin at step `k`, Any Fit packs `R[k]` into some fitting
open bin without opening a new bin. -/
theorem anyFit_step_select_some_of_exists_fit {d : ℕ} (A : AnyFitAlgorithm d) {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k < R.length)
    (hex : ∃ b₀ : ℕ, isBinOpenAt (A.trace R k).placed R[k].arrival b₀ ∧
      ∀ c : Fin d, binLoadAt (A.trace R k).placed R[k].arrival b₀ c + R[k].size c ≤ 1) :
    let b := A.binOf R ⟨k, hk⟩
    isBinOpenAt (A.trace R k).placed R[k].arrival b ∧
      (∀ c : Fin d, binLoadAt (A.trace R k).placed R[k].arrival b c + R[k].size c ≤ 1) ∧
      (A.trace R (k + 1)).nextBin = (A.trace R k).nextBin := by
  set openL := openBinsBefore (A.trace R k) R[k]
  set openWithLoads := openL.map
    (fun x ↦ (x, binLoadAt (A.trace R k).placed R[k].arrival x))
  cases hs : A.select openWithLoads R[k].size with
  | none =>
    exfalso
    rcases hex with ⟨b₀, hb₀_open, hb₀_fit⟩
    have hb₀_mem : b₀ ∈ openL := (A.openBinsBefore_mem_iff hsort hk b₀).mpr hb₀_open
    have hspec := A.select_spec openWithLoads R[k].size
    rw [hs] at hspec
    rcases hspec (b₀, binLoadAt (A.trace R k).placed R[k].arrival b₀)
        (List.mem_map.mpr ⟨b₀, hb₀_mem, rfl⟩) with ⟨c, hc⟩
    linarith [hb₀_fit c]
  | some b =>
    have hbin : A.binOf R ⟨k, hk⟩ = b := A.binOf_eq_step_select_some R ⟨k, hk⟩ hs
    have hspec := A.select_spec openWithLoads R[k].size
    rw [hs] at hspec
    rcases hspec with ⟨load, hmem, hfit⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
    have hxb : x = b := congrArg Prod.fst hxeq
    have hload : binLoadAt (A.trace R k).placed R[k].arrival x = load := congrArg Prod.snd hxeq
    have hopen : isBinOpenAt (A.trace R k).placed R[k].arrival b :=
      hxb ▸ ((A.openBinsBefore_mem_iff hsort hk x).mp hx)
    refine ⟨hbin ▸ hopen, ?_, ?_⟩
    · intro c
      rw [hbin, ← hxb]
      simpa [hload] using hfit c
    · rw [A.trace_succ_of_lt R hk, A.step_of_select_some _ _ hs]

/-- If `b₀` is the unique fitting open bin at step `k`, Any Fit must assign `R[k]` to `b₀`. -/
theorem anyFit_step_unique_bin {d : ℕ} (A : AnyFitAlgorithm d) {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k < R.length) (b₀ : ℕ)
    (hb₀_open : isBinOpenAt (A.trace R k).placed R[k].arrival b₀)
    (hb₀_fit : ∀ c : Fin d, binLoadAt (A.trace R k).placed R[k].arrival b₀ c + R[k].size c ≤ 1)
    (hother : ∀ b : ℕ, b ≠ b₀ → isBinOpenAt (A.trace R k).placed R[k].arrival b →
      ∃ c : Fin d, 1 < binLoadAt (A.trace R k).placed R[k].arrival b c + R[k].size c) :
    A.binOf R ⟨k, hk⟩ = b₀ ∧ (A.trace R (k + 1)).nextBin = (A.trace R k).nextBin := by
  obtain ⟨hopen, hfit, hnext⟩ := anyFit_step_select_some_of_exists_fit A hsort hk
    ⟨b₀, hb₀_open, hb₀_fit⟩
  refine ⟨?_, hnext⟩
  by_contra hne
  rcases hother (A.binOf R ⟨k, hk⟩) hne hopen with ⟨c, hc⟩
  linarith [hfit c]

/-! ### Theorem 4 (`thm:lb-anyfit`): Lower Bound `(μ + 1) * d` for All Any Fit Algorithms -/

/-- Parameter `ε = 1 / (2 * (d^2 * k + d + 1))` for Theorem 4 (`thm:lb-anyfit`). -/
private noncomputable def afEps (d k : ℕ) : ℝ :=
  1 / (2 * ((d : ℝ) ^ 2 * (k : ℝ) + (d : ℝ) + 1))

/-- Parameter `ε' = ε / 3` for Theorem 4 (`thm:lb-anyfit`). -/
private noncomputable def afEps' (d k : ℕ) : ℝ := afEps d k / 3

private theorem afEps_pos (d k : ℕ) : 0 < afEps d k := by
  unfold afEps
  positivity

private theorem afEps'_pos (d k : ℕ) : 0 < afEps' d k :=
  div_pos (afEps_pos d k) (by norm_num)

private theorem afEps_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    afEps' d k < afEps d k ∧
    2 * afEps' d k < (d : ℝ) * afEps d k ∧
    ((d : ℝ) ^ 2 * (k : ℝ)) * afEps d k < 1 ∧
    ((d : ℝ) + 1) * afEps d k < 1 ∧
    (d : ℝ) * afEps d k + afEps' d k < 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < 2 * ((d : ℝ) ^ 2 * (k : ℝ) + (d : ℝ) + 1) := by positivity
  have heps_pos : 0 < afEps d k := afEps_pos d k
  have h1 : afEps' d k < afEps d k := by unfold afEps'; linarith
  have h2 : 2 * afEps' d k < (d : ℝ) * afEps d k := by
    unfold afEps'
    have : 1 * afEps d k ≤ (d : ℝ) * afEps d k := mul_le_mul_of_nonneg_right hdR (le_of_lt heps_pos)
    linarith
  have h3 : ((d : ℝ) ^ 2 * (k : ℝ)) * afEps d k < 1 := by
    unfold afEps
    rw [mul_one_div, div_lt_one hden]
    nlinarith
  have h4 : ((d : ℝ) + 1) * afEps d k < 1 := by
    unfold afEps
    rw [mul_one_div, div_lt_one hden]
    nlinarith
  have h5 : (d : ℝ) * afEps d k + afEps' d k < 1 := by
    unfold afEps'
    have hmul : (d : ℝ) * afEps d k + afEps d k / 3 ≤ ((d : ℝ) + 1) * afEps d k := by linarith
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Adversarial item sequence `R₀ ++ R₁` of length `3 * (d * k)` for Theorem 4 (`thm:lb-anyfit`).
Items `0 .. 2*(d*k) - 1` arrive at `0` on `[0, 1)`: even indices `2*m` belong to `G_{m / k}`
(size `1 - d * ε` in coord `m / k`, `ε` elsewhere), odd indices `2*m + 1` belong to `G₀`
(uniform size `d * ε - ε'`). Items `2*(d*k) .. 3*(d*k) - 1` (`R₁`) arrive at `1 - 1/k` on
`[1 - 1/k, 1 - 1/k + μ)` with uniform size `ε'`. -/
public noncomputable def anyFitLBInstance (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (k : ℕ) (hk : 2 ≤ k) : List (Item d) :=
  let ε := afEps d k
  let ε' := afEps' d k
  have hb := afEps_bounds hd hk
  have hε0 : 0 < ε := afEps_pos d k
  have hε'0 : 0 < ε' := afEps'_pos d k
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  let t₁ : ℚ := 1 - 1 / (k : ℚ)
  have ht₁0 : 0 ≤ t₁ := by
    have h1k : 1 / (k : ℚ) ≤ 1 := by
      rw [div_le_one hkpos]
      exact_mod_cast (by omega : 1 ≤ k)
    linarith
  List.ofFn fun idx : Fin (3 * (d * k)) ↦
    if idx.1 < 2 * (d * k) then
      if idx.1 % 2 = 0 then
        let g : ℕ := (idx.1 / 2) / k
        { arrival := 0
          departure := 1
          size := fun j : Fin d ↦ if j.1 = g then 1 - (d : ℝ) * ε else ε
          arrival_nonneg := le_rfl
          arrival_lt_departure := by norm_num
          size_nonneg := fun j ↦ by
            split_ifs
            · linarith [hb.2.2.2.2]
            · exact le_of_lt hε0
          size_le_one := fun j ↦ by
            split_ifs
            · have : 0 ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hε0)
              linarith
            · have : ε ≤ ((d : ℝ) + 1) * ε := by
                have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                nlinarith
              linarith [hb.2.2.2.1] }
      else
        { arrival := 0
          departure := 1
          size := fun _ ↦ (d : ℝ) * ε - ε'
          arrival_nonneg := le_rfl
          arrival_lt_departure := by norm_num
          size_nonneg := fun _ ↦ by linarith [hb.2.1]
          size_le_one := fun _ ↦ by linarith [hb.2.2.2.2] }
    else
      { arrival := t₁
        departure := t₁ + μ
        size := fun _ ↦ ε'
        arrival_nonneg := ht₁0
        arrival_lt_departure := by linarith
        size_nonneg := fun _ ↦ le_of_lt hε'0
        size_le_one := fun _ ↦ by
          have : 0 ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hε0)
          linarith [hb.2.2.2.2] }

private theorem anyFitLBInstance_length (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (k : ℕ) (hk : 2 ≤ k) :
    (anyFitLBInstance d hd μ hμ k hk).length = 3 * (d * k) := by
  simp [anyFitLBInstance]

private theorem af_get_arr {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {k : ℕ} (hk : 2 ≤ k)
    (i : ℕ) (hi : i < (anyFitLBInstance d hd μ hμ k hk).length) :
    (anyFitLBInstance d hd μ hμ k hk)[i].arrival =
      if i < 2 * (d * k) then 0 else 1 - 1 / (k : ℚ) := by
  simp only [anyFitLBInstance, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem af_get_dep {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {k : ℕ} (hk : 2 ≤ k)
    (i : ℕ) (hi : i < (anyFitLBInstance d hd μ hμ k hk).length) :
    (anyFitLBInstance d hd μ hμ k hk)[i].departure =
      if i < 2 * (d * k) then 1 else (1 - 1 / (k : ℚ)) + μ := by
  simp only [anyFitLBInstance, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem af_get_size {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {k : ℕ} (hk : 2 ≤ k)
    (i : ℕ) (hi : i < (anyFitLBInstance d hd μ hμ k hk).length) (c : Fin d) :
    (anyFitLBInstance d hd μ hμ k hk)[i].size c =
      if i < 2 * (d * k) then
        if i % 2 = 0 then
          if c.1 = (i / 2) / k then 1 - (d : ℝ) * afEps d k else afEps d k
        else (d : ℝ) * afEps d k - afEps' d k
      else afEps' d k := by
  simp only [anyFitLBInstance, List.getElem_ofFn]
  split_ifs <;> simp [*]

private theorem anyFitLBInstance_normalized (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (k : ℕ) (hk : 2 ≤ k) :
    IsNormalizedInstance d μ (anyFitLBInstance d hd μ hμ k hk) := by
  set R := anyFitLBInstance d hd μ hμ k hk
  let M := d * k
  have hMpos : 0 < M := by unfold M; nlinarith
  have hlen : R.length = 3 * M := anyFitLBInstance_length d hd μ hμ k hk
  have hlen' : (anyFitLBInstance d hd μ hμ k hk).length = 3 * M := hlen
  have hMdef : M = d * k := rfl
  have hlen' : (anyFitLBInstance d hd μ hμ k hk).length = 3 * M := hlen
  have hMdef : M = d * k := rfl
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  let t₁ : ℚ := 1 - 1 / (k : ℚ)
  have ht₁_ge : 0 ≤ t₁ := by
    have : 1 / (k : ℚ) ≤ 1 := by rw [div_le_one hkpos]; exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have ht₁_lt : t₁ < 1 := by
    have : 0 < 1 / (k : ℚ) := div_pos zero_lt_one hkpos
    linarith
  have hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [af_get_arr hd hμ hk i hi, af_get_arr hd hμ hk j hj]
    split_ifs with h1 h2
    · exact le_rfl
    · exact ht₁_ge
    · omega
    · exact le_rfl
  have hdur : ∀ r ∈ R, 1 ≤ r.duration ∧ r.duration ≤ μ := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    rw [Item.duration_eq_sub, af_get_arr hd hμ hk i hi, af_get_dep hd hμ hk i hi]
    split_ifs <;> [exact ⟨by norm_num, by linarith⟩; exact ⟨by linarith, by linarith⟩]
  have hact : activeUnion R = Set.Ico (0 : ℝ) ((t₁ + μ : ℚ) : ℝ) := by
    ext t
    simp only [mem_activeUnion_iff_exists, Item.mem_activeInterval_iff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hlo, hhi⟩
      have hlo' : ((R[i.1]'i.2).arrival : ℝ) ≤ t := hlo
      have hhi' : t < ((R[i.1]'i.2).departure : ℝ) := hhi
      rw [af_get_arr hd hμ hk i.1 i.2] at hlo'
      rw [af_get_dep hd hμ hk i.1 i.2] at hhi'
      split_ifs at hlo' hhi'
      · have h1le : (1 : ℝ) ≤ ((t₁ + μ : ℚ) : ℝ) := by
          exact_mod_cast (by linarith : (1 : ℚ) ≤ t₁ + μ)
        exact ⟨by simpa using hlo', lt_of_lt_of_le (by simpa using hhi') h1le⟩
      · exact ⟨le_trans (by exact_mod_cast ht₁_ge) hlo', hhi'⟩
    · rintro ⟨hlo, hhi⟩
      by_cases ht1 : t < 1
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · change ((R[0]'(by omega)).arrival : ℝ) ≤ t
          rw [af_get_arr hd hμ hk 0 (by omega)]
          simp [show 0 < 2 * (d * k) by omega, hlo]
        · change t < ((R[0]'(by omega)).departure : ℝ)
          rw [af_get_dep hd hμ hk 0 (by omega)]
          simp [show 0 < 2 * (d * k) by omega, ht1]
      · refine ⟨⟨2 * M, by omega⟩, ?_, ?_⟩
        · change ((R[2 * M]'(by omega)).arrival : ℝ) ≤ t
          rw [af_get_arr hd hμ hk (2 * M) (by omega)]
          simp only [show ¬ 2 * M < 2 * (d * k) by omega, ite_false]
          have : (t₁ : ℝ) < 1 := by exact_mod_cast ht₁_lt
          linarith
        · change t < ((R[2 * M]'(by omega)).departure : ℝ)
          rw [af_get_dep hd hμ hk (2 * M) (by omega)]
          simp only [show ¬ 2 * M < 2 * (d * k) by omega, ite_false]
          exact hhi
  have hspan : span R = ((t₁ + μ : ℚ) : ℝ) := by
    rw [span_eq_volume_real, hact, Real.volume_real_Ico, sub_zero, max_eq_left]
    exact_mod_cast (by linarith : (0 : ℚ) ≤ t₁ + μ)
  refine ⟨⟨hsort, hdur⟩, List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_⟩
  · refine ⟨R[0]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, af_get_arr hd hμ hk 0 (by omega), af_get_dep hd hμ hk 0 (by omega)]
    simp [show 0 < 2 * (d * k) by omega]
  · refine ⟨R[2 * M]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, af_get_arr hd hμ hk (2 * M) (by omega),
      af_get_dep hd hμ hk (2 * M) (by omega)]
    simp [show ¬ 2 * M < 2 * (d * k) by omega]
  · rw [hact, hspan]

private theorem anyFitLBInstance_opt_le (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (k : ℕ) (hk : 2 ≤ k) :
    opt (anyFitLBInstance d hd μ hμ k hk) ≤ (k : ℝ) + (μ : ℝ) + 1 := by
  set R := anyFitLBInstance d hd μ hμ k hk
  let M := d * k
  have hMpos : 0 < M := by unfold M; nlinarith
  have hlen : R.length = 3 * M := anyFitLBInstance_length d hd μ hμ k hk
  have hlen' : (anyFitLBInstance d hd μ hμ k hk).length = 3 * M := hlen
  have hMdef : M = d * k := rfl
  have hb := afEps_bounds hd hk
  have hε0 : 0 < afEps d k := afEps_pos d k
  have hε'0 : 0 < afEps' d k := afEps'_pos d k
  let t₁ : ℚ := 1 - 1 / (k : ℚ)
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  let assign : Fin R.length → Fin (k + 1) := fun idx ↦
    if idx.1 < 2 * M ∧ idx.1 % 2 = 0 then
      ⟨(idx.1 / 2) % k, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩
    else ⟨k, Nat.lt_succ_self k⟩
  have hfeas : ∀ (b : Fin (k + 1)) (t : ℝ) (c : Fin d),
      ∑ idx ∈ (activeIndices R t).filter (fun idx ↦ assign idx = b), R[idx].size c ≤ 1 := by
    intro b t c
    have hsub_all : ∑ idx ∈ (activeIndices R t).filter (fun idx ↦ assign idx = b), R[idx].size c ≤
        ∑ idx ∈ (Finset.univ : Finset (Fin R.length)).filter (fun idx ↦ assign idx = b),
          R[idx].size c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
        fun idx _ _ ↦ R[idx].size_nonneg c
    refine le_trans hsub_all ?_
    let S := (Finset.univ : Finset (Fin R.length)).filter (fun idx ↦ assign idx = b)
    by_cases hbk : b.1 < k
    · -- Bin `b.1 < k` gets at most `d` even-indexed items `{2*(i*k + b.1) | i < d}`.
      have hcond_of : ∀ idx ∈ S, idx.1 < 2 * M ∧ idx.1 % 2 = 0 := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        by_contra hnot
        simp only [assign, hnot, ite_false] at has
        have : k = b.1 := congrArg Fin.val has
        omega
      have hmap : ∑ idx ∈ S, R[idx].size c =
          ∑ i : Fin d, (if c.1 = i.1 then 1 - (d : ℝ) * afEps d k else afEps d k) := by
        refine Finset.sum_bij (fun idx hidx ↦ ⟨(idx.1 / 2) / k, by
          have hc := hcond_of idx hidx
          have hdiv : idx.1 / 2 < d * k := by omega
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hdiv⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro idx₁ h₁ idx₂ h₂ heq
          have hc1 := hcond_of idx₁ h₁
          have hc2 := hcond_of idx₂ h₂
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          simp only [assign, hc1, hc2, and_self, ite_true] at h1 h2
          have hm1 : (idx₁.1 / 2) % k = b.1 := congrArg Fin.val h1
          have hm2 : (idx₂.1 / 2) % k = b.1 := congrArg Fin.val h2
          have hd12 : (idx₁.1 / 2) / k = (idx₂.1 / 2) / k := Fin.mk.inj heq
          have hdiv : idx₁.1 / 2 = idx₂.1 / 2 := by
            rw [← Nat.div_add_mod (idx₁.1 / 2) k, ← Nat.div_add_mod (idx₂.1 / 2) k, hd12, hm1, hm2]
          exact Fin.ext (by omega)
        · intro i _
          let m := 2 * (i.1 * k + b.1)
          have hmlt : m < 2 * M := by
            have h1 : (i.1 + 1) * k ≤ d * k := Nat.mul_le_mul_right k i.2
            have : i.1 * k + b.1 < M := by unfold M; nlinarith
            omega
          have hmem : (⟨m, by omega⟩ : Fin R.length) ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hc : m < 2 * M ∧ m % 2 = 0 := ⟨hmlt, by omega⟩
            simp only [assign, hc, and_self, ite_true]
            apply Fin.ext
            change (2 * (i.1 * k + b.1) / 2) % k = b.1
            rw [Nat.mul_div_right _ (by omega), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbk]
          refine ⟨⟨m, by omega⟩, hmem, ?_⟩
          apply Fin.ext
          change (2 * (i.1 * k + b.1) / 2) / k = i.1
          rw [Nat.mul_div_right _ (by omega), Nat.mul_comm i.1 k, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hbk, add_zero]
        · intro idx hidx
          have hc := hcond_of idx hidx
          have hsz := af_get_size hd hμ hk idx.1 idx.2 c
          have hc' : idx.1 < 2 * (d * k) := hc.1
          simp only [hc', hc.2, ite_true] at hsz
          exact hsz
      rw [hmap]
      have hsum_val : (∑ i : Fin d,
          if c.1 = i.1 then 1 - (d : ℝ) * afEps d k else afEps d k) =
          1 - afEps d k := by
        have hsplit : (∑ i : Fin d,
            if c.1 = i.1 then 1 - (d : ℝ) * afEps d k else afEps d k) =
            (∑ _i : Fin d, afEps d k) +
              ∑ i : Fin d, if c.1 = i.1 then (1 - (d : ℝ) * afEps d k - afEps d k) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsing : (∑ i : Fin d,
            if c.1 = i.1 then (1 - (d : ℝ) * afEps d k - afEps d k) else 0) =
            1 - (d : ℝ) * afEps d k - afEps d k := by
          let val := 1 - (d : ℝ) * afEps d k - afEps d k
          have : (fun i : Fin d ↦ if c.1 = i.1 then val else 0) =
              fun i : Fin d ↦ if i = c then val else 0 := by
            funext i
            by_cases h : i = c
            · subst h; simp
            · have hne : c.1 ≠ i.1 := fun heq ↦ h (Fin.ext heq.symm)
              simp [h, hne]
          rw [this, Finset.sum_ite_eq' Finset.univ c]
          simp [val]
        rw [hsing]
        ring
      rw [hsum_val]
      linarith
    · -- Bin `k` holds `G₀` (`M` items of size `d*ε - ε'`) and `R₁` (`M` items of size `ε'`).
      have hbk_eq : b.1 = k := by omega
      let S₁ := S.filter (fun idx ↦ idx.1 < 2 * M)
      let S₂ := S.filter (fun idx ↦ ¬ idx.1 < 2 * M)
      have hpart : ∑ idx ∈ S, R[idx].size c =
          (∑ idx ∈ S₁, R[idx].size c) + ∑ idx ∈ S₂, R[idx].size c :=
        (Finset.sum_filter_add_sum_filter_not S (fun idx : Fin R.length ↦ idx.1 < 2 * M)
          (fun idx ↦ R[idx].size c)).symm
      rw [hpart]
      have hS₁_le : ∑ idx ∈ S₁, R[idx].size c ≤
          (M : ℝ) * ((d : ℝ) * afEps d k - afEps' d k) := by
        have hconst : ∀ idx ∈ S₁, R[idx].size c = (d : ℝ) * afEps d k - afEps' d k := by
          intro idx hidx
          have hS := (Finset.mem_filter.mp hidx).1
          have hlt := (Finset.mem_filter.mp hidx).2
          have has := (Finset.mem_filter.mp hS).2
          have hodd : idx.1 % 2 ≠ 0 := by
            intro heven
            simp only [assign, hlt, heven, and_self, ite_true] at has
            have hval : (idx.1 / 2) % k = b.1 := congrArg Fin.val has
            have := Nat.mod_lt (idx.1 / 2) (by omega : 0 < k)
            omega
          have hsz := af_get_size hd hμ hk idx.1 idx.2 c
          have hlt' : idx.1 < 2 * (d * k) := hlt
          simp only [hlt', hodd, ite_true, ite_false] at hsz
          exact hsz
        have hcard : S₁.card ≤ M := by
          have hinj : S₁.card ≤ (Finset.range M).card := by
            refine Finset.card_le_card_of_injOn (fun idx : Fin R.length ↦ idx.1 / 2) ?_ ?_
            · intro idx hidx
              have hlt := (Finset.mem_filter.mp hidx).2
              dsimp only
              exact Finset.mem_range.mpr (by omega)
            · intro idx₁ h₁ idx₂ h₂ heq
              dsimp only at heq
              have hlt1 := (Finset.mem_filter.mp h₁).2
              have hlt2 := (Finset.mem_filter.mp h₂).2
              have has1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
              have has2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
              have hodd1 : idx₁.1 % 2 = 1 := by
                by_contra hne
                have hev : idx₁.1 % 2 = 0 := by omega
                simp only [assign, hlt1, hev, and_self, ite_true] at has1
                have hval : (idx₁.1 / 2) % k = b.1 := congrArg Fin.val has1
                have := Nat.mod_lt (idx₁.1 / 2) (by omega : 0 < k); omega
              have hodd2 : idx₂.1 % 2 = 1 := by
                by_contra hne
                have hev : idx₂.1 % 2 = 0 := by omega
                simp only [assign, hlt2, hev, and_self, ite_true] at has2
                have hval : (idx₂.1 / 2) % k = b.1 := congrArg Fin.val has2
                have := Nat.mod_lt (idx₂.1 / 2) (by omega : 0 < k); omega
              exact Fin.ext (by omega)
          simpa using hinj
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith [hb.2.1])
      have hS₂_le : ∑ idx ∈ S₂, R[idx].size c ≤ (M : ℝ) * afEps' d k := by
        have hconst : ∀ idx ∈ S₂, R[idx].size c = afEps' d k := by
          intro idx hidx
          have hge := (Finset.mem_filter.mp hidx).2
          have hsz := af_get_size hd hμ hk idx.1 idx.2 c
          have hge' : ¬ idx.1 < 2 * (d * k) := hge
          simp only [hge', ite_false] at hsz
          exact hsz
        have hcard : S₂.card ≤ M := by
          have hinj : S₂.card ≤ (Finset.univ : Finset (Fin M)).card := by
            refine Finset.card_le_card_of_injOn
              (fun idx ↦ ⟨idx.1 - 2 * M, by have := idx.2; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_
            intro idx₁ h₁ idx₂ h₂ heq
            have hge1 := (Finset.mem_filter.mp h₁).2
            have hge2 := (Finset.mem_filter.mp h₂).2
            have hsub := Fin.mk.inj heq
            exact Fin.ext (by omega)
          simpa using hinj
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hε'0)
      have htot : (M : ℝ) * ((d : ℝ) * afEps d k - afEps' d k) +
          (M : ℝ) * afEps' d k = ((d : ℝ) ^ 2 * (k : ℝ)) * afEps d k := by
        simp only [M]; push_cast; ring
      linarith [hb.2.2.1]
  let P : Packing R := { numBins := k + 1, assign := assign, feasible := hfeas }
  have hcost_le : P.cost ≤ (k : ℝ) + (μ : ℝ) + 1 := by
    rw [Packing.cost_eq_sum_binSpan, Fin.sum_univ_castSucc]
    have hfirst : ∑ b : Fin k, P.binSpan b.castSucc ≤ (k : ℝ) := by
      have hle1 : ∀ b : Fin k, P.binSpan b.castSucc ≤ 1 := by
        intro b
        have hsub : P.binActiveSet b.castSucc ⊆ Set.Ico (0 : ℝ) 1 := by
          intro t ht
          rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
          have hlt : idx.1 < 2 * M := by
            by_contra hge
            have : assign idx = ⟨k, Nat.lt_succ_self k⟩ := by
              simp only [assign, hge, false_and, ite_false]
            have hval : (assign idx).1 = b.1 := congrArg Fin.val hidx_bin
            rw [this] at hval
            exact (ne_of_lt b.2) hval.symm
          have harr : (R[idx.1]'idx.2).arrival = 0 := by
            rw [af_get_arr hd hμ hk idx.1 idx.2]; simp [show idx.1 < 2 * (d * k) by omega]
          have hdep : (R[idx.1]'idx.2).departure = 1 := by
            rw [af_get_dep hd hμ hk idx.1 idx.2]; simp [show idx.1 < 2 * (d * k) by omega]
          exact ⟨by simpa [harr] using hidx_int.1, by simpa [hdep] using hidx_int.2⟩
        simpa using packing_binSpan_le_of_subset P b.castSucc zero_le_one hsub
      calc ∑ b : Fin k, P.binSpan b.castSucc ≤ ∑ _b : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ hle1 b
        _ = (k : ℝ) := by simp
    have hlast : P.binSpan (Fin.last k) ≤ (μ : ℝ) + 1 := by
      have hsub : P.binActiveSet (Fin.last k) ⊆ Set.Ico (0 : ℝ) ((μ : ℝ) + 1) := by
        intro t ht
        rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, _, hidx_int⟩
        have h1 : (0 : ℝ) ≤ (R[idx].arrival : ℝ) := by exact_mod_cast R[idx].arrival_nonneg
        have h2 : ((R[idx.1]'idx.2).departure : ℝ) ≤ (μ : ℝ) + 1 := by
          rw [af_get_dep hd hμ hk idx.1 idx.2]
          split_ifs
          · have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
            norm_num; linarith
          · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have : (0 : ℝ) < 1 / (k : ℝ) := div_pos zero_lt_one hkR
            push_cast; linarith
        exact ⟨le_trans h1 hidx_int.1, lt_of_lt_of_le hidx_int.2 h2⟩
      have h0le : (0 : ℝ) ≤ (μ : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
        linarith
      simpa using packing_binSpan_le_of_subset P (Fin.last k) h0le hsub
    linarith
  exact le_trans P.opt_le_cost hcost_le

private theorem anyFitLBInstance_cost_ge (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (k : ℕ) (hk : 2 ≤ k) (A : AnyFitAlgorithm d) :
    let hsort := (anyFitLBInstance_normalized d hd μ hμ k hk).1.1
    (d : ℝ) * (k : ℝ) * ((μ : ℝ) + 1 - 1 / (k : ℝ)) ≤ (A.packing hsort).cost := by
  set R := anyFitLBInstance d hd μ hμ k hk
  let M := d * k
  have hMpos : 0 < M := by unfold M; nlinarith
  have hnorm := anyFitLBInstance_normalized d hd μ hμ k hk
  have hsort := hnorm.1.1
  have hlen : R.length = 3 * M := anyFitLBInstance_length d hd μ hμ k hk
  have hlen' : (anyFitLBInstance d hd μ hμ k hk).length = 3 * M := hlen
  have hMdef : M = d * k := rfl
  have hb := afEps_bounds hd hk
  have hε0 : 0 < afEps d k := afEps_pos d k
  have hε'0 : 0 < afEps' d k := afEps'_pos d k
  let t₁ : ℚ := 1 - 1 / (k : ℚ)
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have ht₁_lt : t₁ < 1 := by
    have : 0 < 1 / (k : ℚ) := div_pos zero_lt_one hkpos
    linarith
  -- Phase 1 (`R₀`): items `2*m` and `2*m + 1` are both placed in bin `m` (`0 ≤ m < M`).
  have hphase1 : ∀ (m : ℕ) (hm : m ≤ M),
      (A.trace R (2 * m)).nextBin = m ∧
      ∀ idx : ℕ, (hidx : idx < 2 * m) → A.binOf R ⟨idx, by omega⟩ = idx / 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simp [A.trace_zero], fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨hnext_m, hassign_m⟩ := ih (Nat.le_of_succ_le hm)
      have h2m_lt : 2 * m < R.length := by omega
      have h2m1_lt : 2 * m + 1 < R.length := by omega
      have h2m_arr : (R[2 * m]'h2m_lt).arrival = 0 := by
        rw [af_get_arr hd hμ hk (2 * m) h2m_lt]; simp [show 2 * m < 2 * (d * k) by omega]
      -- Step `2*m`: no earlier bin `b < m` fits `R[2*m]` (check coordinate `b / k`).
      have hstep_even : A.binOf R ⟨2 * m, h2m_lt⟩ = m ∧
          (A.trace R (2 * m + 1)).nextBin = m + 1 := by
        have hres := anyFit_step_new_bin_of_not_fit A hsort h2m_lt (fun b hopen ↦ ?_)
        · rwa [hnext_m] at hres
        · rw [h2m_arr] at hopen
          rw [isBinOpenAt_trace_iff_of_assign A (by omega : 2 * m ≤ R.length) (· / 2)
            (fun i hi ↦ hassign_m i hi)] at hopen
          rcases hopen with ⟨i₀, hi₀b, _⟩
          have hblt : b < m := by omega
          have hcoord_lt : b / k < d :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
          let c : Fin d := ⟨b / k, hcoord_lt⟩
          refine ⟨c, ?_⟩
          rw [h2m_arr, binLoadAt_trace_eq_of_assign A (by omega : 2 * m ≤ R.length) (· / 2)
            (fun i hi ↦ hassign_m i hi)]
          let u₀ : Fin (2 * m) := ⟨2 * b, by omega⟩
          let u₁ : Fin (2 * m) := ⟨2 * b + 1, by omega⟩
          have hfilt : (Finset.univ : Finset (Fin (2 * m))).filter
              (fun i : Fin (2 * m) ↦ i.1 / 2 = b ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) =
              {u₀, u₁} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
            have hdep1 : (0 : ℚ) < (R[i.1]'(by omega)).departure := by
              rw [af_get_dep hd hμ hk i.1 (by omega)]
              simp [show i.1 < 2 * (d * k) by omega]
            constructor
            · intro h; omega
            · rintro (h | h) <;> exact ⟨by omega, hdep1⟩
          rw [hfilt, Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
          have hs₀ : (R[2 * b]'(by omega)).size c = 1 - (d : ℝ) * afEps d k := by
            rw [af_get_size hd hμ hk (2 * b) (by omega) c]
            simp [show 2 * b < 2 * (d * k) by omega, c]
          have hs₁ : (R[2 * b + 1]'(by omega)).size c = (d : ℝ) * afEps d k - afEps' d k := by
            rw [af_get_size hd hμ hk (2 * b + 1) (by omega) c]
            simp [show 2 * b + 1 < 2 * (d * k) by omega]
          have hs_cur : afEps d k ≤ (R[2 * m]'h2m_lt).size c := by
            rw [af_get_size hd hμ hk (2 * m) h2m_lt c]
            simp only [show 2 * m < 2 * (d * k) by omega, show 2 * m % 2 = 0 by omega, ite_true]
            split_ifs
            · linarith [hb.2.2.2.1]
            · exact le_rfl
          dsimp only [u₀, u₁]
          rw [hs₀, hs₁]
          linarith [hb.1]
      have hassign_m1 : ∀ idx : ℕ, (hidx : idx < 2 * m + 1) →
          A.binOf R ⟨idx, by omega⟩ = idx / 2 := by
        intro idx hidx
        by_cases hlt : idx < 2 * m
        · exact hassign_m idx hlt
        · have heq : idx = 2 * m := by omega
          subst heq
          simpa using hstep_even.1
      have h2m1_arr : (R[2 * m + 1]'h2m1_lt).arrival = 0 := by
        rw [af_get_arr hd hμ hk (2 * m + 1) h2m1_lt]; simp [show 2 * m + 1 < 2 * (d * k) by omega]
      have h2m1_size : ∀ c : Fin d,
          (R[2 * m + 1]'h2m1_lt).size c = (d : ℝ) * afEps d k - afEps' d k := by
        intro c
        rw [af_get_size hd hμ hk (2 * m + 1) h2m1_lt c]
        simp [show 2 * m + 1 < 2 * (d * k) by omega]
      have hstep_odd : A.binOf R ⟨2 * m + 1, h2m1_lt⟩ = m ∧
          (A.trace R (2 * m + 2)).nextBin = m + 1 := by
        have hres := anyFit_step_unique_bin A hsort h2m1_lt m ?_ ?_ ?_
        · rwa [hstep_even.2] at hres
        · rw [h2m1_arr, isBinOpenAt_trace_iff_of_assign A (by omega : 2 * m + 1 ≤ R.length)
            (· / 2) (fun i hi ↦ hassign_m1 i hi)]
          refine ⟨⟨2 * m, by omega⟩, by dsimp only; omega, ?_⟩
          rw [af_get_dep hd hμ hk (2 * m) (by omega)]
          simp [show 2 * m < 2 * (d * k) by omega]
        · intro c
          rw [h2m1_arr, h2m1_size c, binLoadAt_trace_eq_of_assign A
            (by omega : 2 * m + 1 ≤ R.length) (· / 2) (fun i hi ↦ hassign_m1 i hi)]
          have hfilt : (Finset.univ : Finset (Fin (2 * m + 1))).filter
              (fun i : Fin (2 * m + 1) ↦ i.1 / 2 = m ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) =
              {⟨2 * m, by omega⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            have hdep1 : (0 : ℚ) < (R[i.1]'(by omega)).departure := by
              rw [af_get_dep hd hμ hk i.1 (by omega)]; simp [show i.1 < 2 * (d * k) by omega]
            exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, hdep1⟩⟩
          rw [hfilt, Finset.sum_singleton, af_get_size hd hμ hk (2 * m) (by omega) c]
          simp only [show 2 * m < 2 * (d * k) by omega, show 2 * m % 2 = 0 by omega, ite_true]
          split_ifs
          · linarith
          · linarith [hb.2.2.2.1]
        · intro b hne hopen
          rw [h2m1_arr, isBinOpenAt_trace_iff_of_assign A (by omega : 2 * m + 1 ≤ R.length)
            (· / 2) (fun i hi ↦ hassign_m1 i hi)] at hopen
          rcases hopen with ⟨i₀, hi₀b, _⟩
          have hblt : b < m := by omega
          have hcoord_lt : b / k < d :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
          let c : Fin d := ⟨b / k, hcoord_lt⟩
          refine ⟨c, ?_⟩
          rw [h2m1_arr, h2m1_size c, binLoadAt_trace_eq_of_assign A
            (by omega : 2 * m + 1 ≤ R.length) (· / 2) (fun i hi ↦ hassign_m1 i hi)]
          let u₀ : Fin (2 * m + 1) := ⟨2 * b, by omega⟩
          let u₁ : Fin (2 * m + 1) := ⟨2 * b + 1, by omega⟩
          have hfilt : (Finset.univ : Finset (Fin (2 * m + 1))).filter
              (fun i : Fin (2 * m + 1) ↦ i.1 / 2 = b ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) =
              {u₀, u₁} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
            have hdep1 : (0 : ℚ) < (R[i.1]'(by omega)).departure := by
              rw [af_get_dep hd hμ hk i.1 (by omega)]; simp [show i.1 < 2 * (d * k) by omega]
            constructor
            · intro h; omega
            · rintro (h | h) <;> exact ⟨by omega, hdep1⟩
          rw [hfilt, Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
          have hs₀ : (R[2 * b]'(by omega)).size c = 1 - (d : ℝ) * afEps d k := by
            rw [af_get_size hd hμ hk (2 * b) (by omega) c]
            simp [show 2 * b < 2 * (d * k) by omega, c]
          have hs₁ : (R[2 * b + 1]'(by omega)).size c = (d : ℝ) * afEps d k - afEps' d k := by
            rw [af_get_size hd hμ hk (2 * b + 1) (by omega) c]
            simp [show 2 * b + 1 < 2 * (d * k) by omega]
          dsimp only [u₀, u₁]
          rw [hs₀, hs₁]
          linarith [hb.2.1]
      refine ⟨hstep_odd.2, fun idx hidx ↦ ?_⟩
      by_cases hlt : idx < 2 * m + 1
      · exact hassign_m1 idx hlt
      · have heq : idx = 2 * m + 1 := by omega
        subst heq
        simpa [show (2 * m + 1) / 2 = m by omega] using hstep_odd.1
  obtain ⟨hnext_p1, hassign_p1⟩ := hphase1 M le_rfl
  -- Phase 2 (`R₁`): the `M` items of `R₁` are placed injectively into bins `0 .. M - 1`.
  have hphase2 : ∀ (r : ℕ) (hr : r ≤ M),
      (A.trace R (2 * M + r)).nextBin = M ∧
      (∀ u : ℕ, (hu : u < r) → A.binOf R ⟨2 * M + u, by omega⟩ < M) ∧
      (∀ u₁ u₂ : ℕ, (h₁ : u₁ < r) → (h₂ : u₂ < r) →
        A.binOf R ⟨2 * M + u₁, by omega⟩ = A.binOf R ⟨2 * M + u₂, by omega⟩ → u₁ = u₂) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨hnext_p1, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ _ h _ _ ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ r ih =>
      intro hr
      obtain ⟨hnext_r, hlt_r, hinj_r⟩ := ih (Nat.le_of_succ_le hr)
      have hidx_lt : 2 * M + r < R.length := by omega
      let f : ℕ → ℕ := fun i ↦ if h : i < R.length then A.binOf R ⟨i, h⟩ else 0
      have hf : ∀ i : ℕ, (hi : i < 2 * M + r) → A.binOf R ⟨i, by omega⟩ = f i := by
        intro i hi
        simp [f, show i < R.length by omega]
      let used : Finset (Fin M) := (Finset.univ : Finset (Fin r)).image fun u ↦
        ⟨A.binOf R ⟨2 * M + u.1, by omega⟩, hlt_r u.1 u.2⟩
      have hcard_lt : used.card < (Finset.univ : Finset (Fin M)).card := by
        calc used.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := by simp
          _ < M := by omega
          _ = (Finset.univ : Finset (Fin M)).card := by simp
      rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨b₀, _, hb₀_not⟩
      have harr_r : (R[2 * M + r]'hidx_lt).arrival = t₁ := by
        rw [af_get_arr hd hμ hk (2 * M + r) hidx_lt]
        simp [show ¬ 2 * M + r < 2 * (d * k) by omega, t₁]
      have hsize_r : ∀ c : Fin d, (R[2 * M + r]'hidx_lt).size c = afEps' d k := by
        intro c
        rw [af_get_size hd hμ hk (2 * M + r) hidx_lt c]
        simp [show ¬ 2 * M + r < 2 * (d * k) by omega]
      have hall_dep : ∀ (i : ℕ) (hi : i < 2 * M + r), t₁ < (R[i]'(by omega)).departure := by
        intro i hi
        rw [af_get_dep hd hμ hk i (by omega)]
        split_ifs
        · exact ht₁_lt
        · linarith
      have hb₀_open : isBinOpenAt (A.trace R (2 * M + r)).placed t₁ b₀.1 := by
        rw [isBinOpenAt_trace_iff_of_assign A (by omega) f hf]
        refine ⟨⟨2 * b₀.1, by omega⟩, ?_, hall_dep _ (by omega)⟩
        rw [← hf (2 * b₀.1) (by omega), hassign_p1 (2 * b₀.1) (by omega)]
        omega
      have hb₀_fit : ∀ c : Fin d,
          binLoadAt (A.trace R (2 * M + r)).placed t₁ b₀.1 c + afEps' d k ≤ 1 := by
        intro c
        rw [binLoadAt_trace_eq_of_assign A (by omega) f hf]
        let u₀ : Fin (2 * M + r) := ⟨2 * b₀.1, by omega⟩
        let u₁ : Fin (2 * M + r) := ⟨2 * b₀.1 + 1, by omega⟩
        have hfilt : (Finset.univ : Finset (Fin (2 * M + r))).filter
            (fun i ↦ f i.1 = b₀.1 ∧ t₁ < (R[i.1]'(by omega)).departure) = {u₀, u₁} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
          constructor
          · rintro ⟨hfi, _⟩
            rw [← hf i.1 i.2] at hfi
            by_cases hi : i.1 < 2 * M
            · rw [hassign_p1 i.1 hi] at hfi
              omega
            · exfalso
              apply hb₀_not
              refine Finset.mem_image.mpr ⟨⟨i.1 - 2 * M, by omega⟩, Finset.mem_univ _, ?_⟩
              apply Fin.ext
              simpa [show 2 * M + (i.1 - 2 * M) = i.1 by omega] using hfi
          · rintro (h | h)
            · refine ⟨?_, hall_dep i.1 i.2⟩
              rw [← hf i.1 i.2, hassign_p1 i.1 (by omega)]; omega
            · refine ⟨?_, hall_dep i.1 i.2⟩
              rw [← hf i.1 i.2, hassign_p1 i.1 (by omega)]; omega
        rw [hfilt, Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
        have hs₀ : (R[2 * b₀.1]'(by omega)).size c ≤ 1 - (d : ℝ) * afEps d k ∨
            (R[2 * b₀.1]'(by omega)).size c = afEps d k := by
          rw [af_get_size hd hμ hk (2 * b₀.1) (by omega) c]
          simp only [show 2 * b₀.1 < 2 * (d * k) by omega, show 2 * b₀.1 % 2 = 0 by omega, ite_true]
          split_ifs
          · exact Or.inl le_rfl
          · exact Or.inr rfl
        have hs₁ : (R[2 * b₀.1 + 1]'(by omega)).size c = (d : ℝ) * afEps d k - afEps' d k := by
          rw [af_get_size hd hμ hk (2 * b₀.1 + 1) (by omega) c]
          simp [show 2 * b₀.1 + 1 < 2 * (d * k) by omega]
        dsimp only [u₀, u₁]
        rw [hs₁]
        rcases hs₀ with hle | heq
        · linarith
        · rw [heq]; linarith [hb.2.2.2.1]
      obtain ⟨hb_open, hb_fit, hnext_r1⟩ := anyFit_step_select_some_of_exists_fit A hsort hidx_lt
        ⟨b₀.1, by rwa [harr_r], fun c ↦ by rw [harr_r, hsize_r c]; exact hb₀_fit c⟩
      let bNew := A.binOf R ⟨2 * M + r, hidx_lt⟩
      have hbNew_lt : bNew < M := by
        rw [← hnext_r]
        rcases hb_open with ⟨p, hp, hpb, _⟩
        have hlt := A.trace_bin_lt_nextBin hsort (by omega : 2 * M + r ≤ R.length) hp
        rwa [hpb] at hlt
      -- `bNew` cannot collide with any earlier `u < r` (that bin already has load `1` in `b/k`).
      have hbNew_fresh : ∀ (u : ℕ) (hu : u < r), A.binOf R ⟨2 * M + u, by omega⟩ ≠ bNew := by
        intro u hu heq
        have hcoord_lt : bNew / k < d :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
        let c : Fin d := ⟨bNew / k, hcoord_lt⟩
        have hfc := hb_fit c
        rw [harr_r, hsize_r c, binLoadAt_trace_eq_of_assign A (by omega) f hf] at hfc
        let u₀ : Fin (2 * M + r) := ⟨2 * bNew, by omega⟩
        let u₁ : Fin (2 * M + r) := ⟨2 * bNew + 1, by omega⟩
        let u₂ : Fin (2 * M + r) := ⟨2 * M + u, by omega⟩
        let T : Finset (Fin (2 * M + r)) := {u₀, u₁, u₂}
        have hTsub : T ⊆ (Finset.univ : Finset (Fin (2 * M + r))).filter
            (fun i ↦ f i.1 = bNew ∧ t₁ < (R[i.1]'(by omega)).departure) := by
          intro i hi
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hall_dep i.1 i.2⟩
          rcases hi with rfl | rfl | rfl
          · dsimp only [u₀]; rw [← hf _ (by omega), hassign_p1 _ (by omega)]; omega
          · dsimp only [u₁]; rw [← hf _ (by omega), hassign_p1 _ (by omega)]; omega
          · rw [← hf _ (by omega)]; exact heq
        have hsum_ge : (R[2 * bNew]'(by omega)).size c + (R[2 * bNew + 1]'(by omega)).size c +
            (R[2 * M + u]'(by omega)).size c ≤
            ∑ i ∈ (Finset.univ : Finset (Fin (2 * M + r))).filter
              (fun i ↦ f i.1 = bNew ∧ t₁ < (R[i.1]'(by omega)).departure),
              (R[i.1]'(by omega)).size c := by
          have hTsum : ∑ i ∈ T, (R[i.1]'(by omega)).size c =
              (R[2 * bNew]'(by omega)).size c + (R[2 * bNew + 1]'(by omega)).size c +
                (R[2 * M + u]'(by omega)).size c := by
            have h01 : u₀ ≠ u₁ := fun h ↦ by have := Fin.mk.inj h; omega
            have h02 : u₀ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
            have h12 : u₁ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
            have h0_not : u₀ ∉ ({u₁, u₂} : Finset (Fin (2 * M + r))) := by simp [h01, h02]
            have h1_not : u₁ ∉ ({u₂} : Finset (Fin (2 * M + r))) := by simp [h12]
            rw [show T = insert u₀ (insert u₁ {u₂}) from rfl, Finset.sum_insert h0_not,
              Finset.sum_insert h1_not, Finset.sum_singleton]
            dsimp only [u₀, u₁, u₂]
            ring
          rw [← hTsum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hTsub
            fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c
        have hs₀ : (R[2 * bNew]'(by omega)).size c = 1 - (d : ℝ) * afEps d k := by
          rw [af_get_size hd hμ hk (2 * bNew) (by omega) c]
          simp [show 2 * bNew < 2 * (d * k) by omega, c]
        have hs₁ : (R[2 * bNew + 1]'(by omega)).size c = (d : ℝ) * afEps d k - afEps' d k := by
          rw [af_get_size hd hμ hk (2 * bNew + 1) (by omega) c]
          simp [show 2 * bNew + 1 < 2 * (d * k) by omega]
        have hs₂ : (R[2 * M + u]'(by omega)).size c = afEps' d k := by
          rw [af_get_size hd hμ hk (2 * M + u) (by omega) c]
          simp [show ¬ 2 * M + u < 2 * (d * k) by omega]
        rw [hs₀, hs₁, hs₂] at hsum_ge
        linarith
      refine ⟨hnext_r1.trans hnext_r, fun u hu ↦ ?_, fun u₁ u₂ h₁ h₂ heq ↦ ?_⟩
      · by_cases hlt : u < r
        · exact hlt_r u hlt
        · have heq : u = r := by omega
          subst heq
          exact hbNew_lt
      · by_cases h1r : u₁ < r <;> by_cases h2r : u₂ < r
        · exact hinj_r u₁ u₂ h1r h2r heq
        · have h2eq : u₂ = r := by omega
          subst h2eq
          exact (hbNew_fresh u₁ h1r heq).elim
        · have h1eq : u₁ = r := by omega
          subst h1eq
          exact (hbNew_fresh u₂ h2r heq.symm).elim
        · omega
  obtain ⟨hnext_end, hlt_end, hinj_end⟩ := hphase2 M le_rfl
  have hsurj : Function.Surjective (fun u : Fin M ↦
      (⟨A.binOf R ⟨2 * M + u.1, by omega⟩, hlt_end u.1 u.2⟩ : Fin M)) :=
    Finite.injective_iff_surjective.mp fun u₁ u₂ h ↦
      Fin.ext (hinj_end u₁.1 u₂.1 u₁.2 u₂.2 (Fin.mk.inj h))
  have hnum : (A.packing hsort).numBins = M := by
    rw [A.packing_numBins hsort, A.run_eq_trace, hlen]
    simpa [show 2 * M + M = 3 * M by omega] using hnext_end
  have hcost := packing_cost_ge_of_binSpan_ge (A.packing hsort) (k := M) (le_of_eq hnum.symm)
    (c := (μ : ℝ) + 1 - 1 / (k : ℝ)) fun b hb ↦ ?_
  · have hcast : (M : ℝ) = (d : ℝ) * (k : ℝ) := by simp [M]
    rwa [hcast] at hcost
  · rcases hsurj ⟨b.1, hb⟩ with ⟨u, hu⟩
    have hsub : Set.Ico (0 : ℝ) ((t₁ + μ : ℚ) : ℝ) ⊆ (A.packing hsort).binActiveSet b := by
      intro t ht
      by_cases ht1 : t < 1
      · refine ((A.packing hsort).mem_binActiveSet_iff b t).mpr ⟨⟨2 * b.1, by omega⟩, ?_, ?_⟩
        · apply Fin.ext
          rw [A.packing_assign_val, hassign_p1 (2 * b.1) (by omega)]
          omega
        · have harr : (R[2 * b.1]'(by omega)).arrival = 0 := by
            rw [af_get_arr hd hμ hk (2 * b.1) (by omega)]
            simp [show 2 * b.1 < 2 * (d * k) by omega]
          have hdep : (R[2 * b.1]'(by omega)).departure = 1 := by
            rw [af_get_dep hd hμ hk (2 * b.1) (by omega)]
            simp [show 2 * b.1 < 2 * (d * k) by omega]
          exact ⟨by change ((R[2 * b.1]'(by omega)).arrival : ℝ) ≤ t; rw [harr]; simpa using ht.1,
            by change t < ((R[2 * b.1]'(by omega)).departure : ℝ); rw [hdep]; simpa using ht1⟩
      · refine ((A.packing hsort).mem_binActiveSet_iff b t).mpr
          ⟨⟨2 * M + u.1, by omega⟩, ?_, ?_⟩
        · apply Fin.ext
          rw [A.packing_assign_val]
          exact Fin.mk.inj hu
        · have harr : (R[2 * M + u.1]'(by omega)).arrival = t₁ := by
            rw [af_get_arr hd hμ hk (2 * M + u.1) (by omega)]
            simp [show ¬ 2 * M + u.1 < 2 * (d * k) by omega, t₁]
          have hdep : (R[2 * M + u.1]'(by omega)).departure = t₁ + μ := by
            rw [af_get_dep hd hμ hk (2 * M + u.1) (by omega)]
            simp [show ¬ 2 * M + u.1 < 2 * (d * k) by omega, t₁]
          have ht1R : (t₁ : ℝ) < 1 := by exact_mod_cast ht₁_lt
          exact ⟨by change ((R[2 * M + u.1]'(by omega)).arrival : ℝ) ≤ t; rw [harr]; linarith,
            by change t < ((R[2 * M + u.1]'(by omega)).departure : ℝ); rw [hdep]; exact ht.2⟩
    have h0le : (0 : ℝ) ≤ ((t₁ + μ : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ t₁ + μ := by
        have : 1 / (k : ℚ) ≤ 1 := by rw [div_le_one hkpos]; exact_mod_cast (by omega : 1 ≤ k)
        linarith
      exact_mod_cast this
    have hge := packing_binSpan_ge_of_subset (A.packing hsort) b h0le hsub
    have heq_rhs : ((t₁ + μ : ℚ) : ℝ) - 0 = (μ : ℝ) + 1 - 1 / (k : ℝ) := by
      simp only [t₁, sub_zero]
      push_cast
      ring
    rwa [heq_rhs] at hge

/-- Theorem 4 (`thm:lb-anyfit`, normalized form): every Any Fit packing algorithm `A` has
competitive ratio at least `(μ + 1) * d` even when restricted to normalized instances. -/
theorem thm_lb_anyfit_normalized {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    (A : AnyFitAlgorithm d) {α : ℝ} (hcomp : IsCompetitiveNormalized A μ α) :
    ((μ : ℝ) + 1) * (d : ℝ) ≤ α := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := ((μ : ℝ) + 1) * (d : ℝ) - α
  have hδ : 0 < δ := sub_pos.mpr hlt
  rcases exists_nat_gt ((|α| * ((μ : ℝ) + 1) + (d : ℝ)) / δ) with ⟨k₀, hk₀⟩
  let k : ℕ := max 2 k₀
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR := anyFitLBInstance_normalized d hd μ hμ k hk2
  have hcost := anyFitLBInstance_cost_ge d hd μ hμ k hk2 A
  have hopt := anyFitLBInstance_opt_le d hd μ hμ k hk2
  have hcr := hcomp _ hR
  have hα0 : 0 ≤ α := by
    have hcost_pos : 0 < (d : ℝ) * (k : ℝ) * ((μ : ℝ) + 1 - 1 / (k : ℝ)) := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
      have h1k : 1 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast (by omega : 1 ≤ k))
      have hdk : 0 < (d : ℝ) * (k : ℝ) := mul_pos (by linarith) hkpos
      exact mul_pos hdk (by linarith)
    have hopt_nn : 0 ≤ opt (anyFitLBInstance d hd μ hμ k hk2) :=
      le_trans (by rw [span_eq_volume_real]; exact MeasureTheory.measureReal_nonneg)
        (lem_lb_opt_span _)
    by_contra hneg
    have : α * opt (anyFitLBInstance d hd μ hμ k hk2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) hopt_nn
    linarith
  have hineq : (d : ℝ) * (k : ℝ) * ((μ : ℝ) + 1 - 1 / (k : ℝ)) ≤ α * ((k : ℝ) + (μ : ℝ) + 1) :=
    le_trans hcost (le_trans hcr (mul_le_mul_of_nonneg_left hopt hα0))
  have hsimp : (d : ℝ) * (k : ℝ) * ((μ : ℝ) + 1 - 1 / (k : ℝ)) =
      ((μ : ℝ) + 1) * (d : ℝ) * (k : ℝ) - (d : ℝ) := by
    field_simp
  rw [hsimp] at hineq
  have hk_gt : (|α| * ((μ : ℝ) + 1) + (d : ℝ)) / δ < (k : ℝ) :=
    lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 2 k₀)
  have hmul := (div_lt_iff₀ hδ).mp hk_gt
  rw [abs_of_nonneg hα0] at hmul
  dsimp only [δ] at hmul
  linarith

/-- Theorem 4 (`thm:lb-anyfit`): the competitive ratio of any Any Fit packing algorithm for the
MinUsageTime Dynamic Vector Bin Packing problem in `d ≥ 1` dimensions is at least `(μ + 1) * d`. -/
theorem thm_lb_anyfit {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    (A : AnyFitAlgorithm d) {α : ℝ} (hcomp : IsCompetitive A μ α) :
    ((μ : ℝ) + 1) * (d : ℝ) ≤ α :=
  thm_lb_anyfit_normalized hd hμ A hcomp.toNormalized

end Papers.arxiv_2304_08648
