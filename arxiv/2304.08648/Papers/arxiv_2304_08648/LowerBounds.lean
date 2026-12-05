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

public import Papers.arxiv_2304_08648.AnyFitLowerBound
public import Papers.arxiv_2304_08648.NextFit

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower Bounds for Next Fit and Move To Front

This module formalizes Theorems 5 (`thm:lb-nextfit`) and 7 (`thm:lb-mtf`) together with Remark 1
from Section 6 (`sec:lb`) of Murhekar, Arbour, Mai, and Rao, *"Dynamic Vector Bin Packing for
Online Resource Allocation in the Cloud"* (`arXiv:2304.08648`).

## Main definitions

- `nextFitLBInstance`: normalized adversarial item sequence family for Theorem 5 (`thm:lb-nextfit`).
- `mtfLBInstance`: normalized adversarial item sequence family for Theorem 7 (`thm:lb-mtf`).

## Main results

- `thm_lb_nextfit_normalized`, `thm_lb_nextfit`: Theorem 5 (`thm:lb-nextfit`), Next Fit has
  competitive ratio at least `2 * μ * d`.
- `thm_lb_mtf_two_mu`, `thm_lb_mtf_normalized`, `thm_lb_mtf`: Theorem 7 (`thm:lb-mtf`), Move To
  Front has competitive ratio at least `max (2 * μ) ((μ + 1) * d)`.
- `remark_mtf_lb_one_dim`, `remark_mtf_lb_ge_two`: Remark 1 evaluating `max (2 * μ) ((μ + 1) * d)`
  for `d = 1` and `d ≥ 2`.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Theorem 5 (`thm:lb-nextfit`): Lower Bound `2 * μ * d` for Next Fit -/

private noncomputable def nfEps' (d k : ℕ) : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
private noncomputable def nfEps (d k : ℕ) : ℝ := 1 / (12 * (d : ℝ) ^ 2 * (k : ℝ))

private theorem nfEps_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    0 < nfEps d k ∧
    0 < nfEps' d k ∧
    2 * (d : ℝ) * nfEps d k < nfEps' d k ∧
    nfEps' d k * (d : ℝ) * (k : ℝ) < 1 ∧
    (d : ℝ) * nfEps d k < 1 / 2 ∧
    nfEps d k + 2 * nfEps' d k < 1 / 2 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdk : 0 < (d : ℝ) * (k : ℝ) := by positivity
  have h1 : 0 < nfEps d k := by unfold nfEps; positivity
  have h2 : 0 < nfEps' d k := by unfold nfEps'; positivity
  have h3 : 2 * (d : ℝ) * nfEps d k < nfEps' d k := by
    unfold nfEps nfEps'
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [show 2 * (d : ℝ) * (1 / (12 * (d : ℝ) ^ 2 * (k : ℝ))) = 1 / (6 * (d : ℝ) * (k : ℝ)) by
      field_simp; ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : nfEps' d k * (d : ℝ) * (k : ℝ) < 1 := by
    unfold nfEps'
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [show 1 / (4 * (d : ℝ) * (k : ℝ)) * (d : ℝ) * (k : ℝ) = 1 / 4 by field_simp]
    norm_num
  have h5 : (d : ℝ) * nfEps d k < 1 / 2 := by
    unfold nfEps
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [show (d : ℝ) * (1 / (12 * (d : ℝ) ^ 2 * (k : ℝ))) = 1 / (12 * (d : ℝ) * (k : ℝ)) by
      field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h6 : nfEps d k + 2 * nfEps' d k < 1 / 2 := by
    have hε_le : nfEps d k ≤ 1 / 24 := by
      unfold nfEps
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hε'_le : nfEps' d k ≤ 1 / 8 := by
      unfold nfEps'
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Adversarial item sequence of length `2 * (d * (2 * m))` for Theorem 5 (`thm:lb-nextfit`). -/
public noncomputable def nextFitLBInstance (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 1 ≤ m) : List (Item d) :=
  let k := 2 * m
  have hk : 2 ≤ k := by omega
  have hb := nfEps_bounds hd hk
  let ε := nfEps d k
  let ε' := nfEps' d k
  List.ofFn fun idx : Fin (2 * (d * k)) ↦
    if idx.1 % 2 = 0 then
      let g : ℕ := (idx.1 / 2) / k
      { arrival := 0
        departure := 1
        size := fun j : Fin d ↦ if j.1 = g then 1 / 2 - (d : ℝ) * ε else ε
        arrival_nonneg := le_rfl
        arrival_lt_departure := by norm_num
        size_nonneg := fun j ↦ by
          split_ifs
          · linarith [hb.2.2.2.2.1]
          · exact le_of_lt hb.1
        size_le_one := fun j ↦ by
          split_ifs
          · have : 0 ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
            linarith
          · linarith [hb.2.2.2.2.2, hb.2.1] }
    else
      { arrival := 0
        departure := μ
        size := fun _ ↦ ε'
        arrival_nonneg := le_rfl
        arrival_lt_departure := by linarith
        size_nonneg := fun _ ↦ le_of_lt hb.2.1
        size_le_one := fun _ ↦ by linarith [hb.2.2.2.2.2, hb.1] }

private theorem nextFitLBInstance_length (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 1 ≤ m) :
    (nextFitLBInstance d hd μ hμ m hm).length = 2 * (d * (2 * m)) := by
  simp [nextFitLBInstance]

private theorem nf_get_arr {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {m : ℕ} (hm : 1 ≤ m)
    (i : ℕ) (hi : i < (nextFitLBInstance d hd μ hμ m hm).length) :
    (nextFitLBInstance d hd μ hμ m hm)[i].arrival = 0 := by
  simp only [nextFitLBInstance, List.getElem_ofFn]; split_ifs <;> rfl

private theorem nf_get_dep {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {m : ℕ} (hm : 1 ≤ m)
    (i : ℕ) (hi : i < (nextFitLBInstance d hd μ hμ m hm).length) :
    (nextFitLBInstance d hd μ hμ m hm)[i].departure = if i % 2 = 0 then 1 else μ := by
  simp only [nextFitLBInstance, List.getElem_ofFn]; split_ifs <;> rfl

private theorem nf_get_size {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) {m : ℕ} (hm : 1 ≤ m)
    (i : ℕ) (hi : i < (nextFitLBInstance d hd μ hμ m hm).length) (c : Fin d) :
    (nextFitLBInstance d hd μ hμ m hm)[i].size c =
      if i % 2 = 0 then
        if c.1 = (i / 2) / (2 * m) then 1 / 2 - (d : ℝ) * nfEps d (2 * m) else nfEps d (2 * m)
      else nfEps' d (2 * m) := by
  simp only [nextFitLBInstance, List.getElem_ofFn]; split_ifs <;> simp [*]

private theorem nextFitLBInstance_normalized (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 1 ≤ m) :
    IsNormalizedInstance d μ (nextFitLBInstance d hd μ hμ m hm) := by
  set R := nextFitLBInstance d hd μ hμ m hm
  let M := d * (2 * m)
  have hMpos : 0 < M := by unfold M; nlinarith
  have hlen : R.length = 2 * M := nextFitLBInstance_length d hd μ hμ m hm
  have hlen' : (nextFitLBInstance d hd μ hμ m hm).length = 2 * M := hlen
  have hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    rw [nf_get_arr hd hμ hm i hi, nf_get_arr hd hμ hm j hj]
  have hdur : ∀ r ∈ R, 1 ≤ r.duration ∧ r.duration ≤ μ := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    rw [Item.duration_eq_sub, nf_get_arr hd hμ hm i hi, nf_get_dep hd hμ hm i hi]
    split_ifs <;> [exact ⟨by norm_num, by linarith⟩; exact ⟨by linarith, by linarith⟩]
  have hact : activeUnion R = Set.Ico (0 : ℝ) (μ : ℝ) := by
    ext t
    simp only [mem_activeUnion_iff_exists, Item.mem_activeInterval_iff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hlo, hhi⟩
      have hlo' : ((R[i.1]'i.2).arrival : ℝ) ≤ t := hlo
      have hhi' : t < ((R[i.1]'i.2).departure : ℝ) := hhi
      rw [nf_get_arr hd hμ hm i.1 i.2] at hlo'
      rw [nf_get_dep hd hμ hm i.1 i.2] at hhi'
      split_ifs at hhi'
      · exact ⟨by simpa using hlo', lt_of_lt_of_le (by simpa using hhi') (by exact_mod_cast hμ)⟩
      · exact ⟨by simpa using hlo', hhi'⟩
    · intro ht
      refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · change ((R[1]'(by omega)).arrival : ℝ) ≤ t
        rw [nf_get_arr hd hμ hm 1 (by omega)]; simpa using ht.1
      · change t < ((R[1]'(by omega)).departure : ℝ)
        rw [nf_get_dep hd hμ hm 1 (by omega)]; simpa using ht.2
  have hspan : span R = (μ : ℝ) := by
    rw [span_eq_volume_real, hact, Real.volume_real_Ico, sub_zero, max_eq_left]
    exact_mod_cast le_trans zero_le_one hμ
  refine ⟨⟨hsort, hdur⟩, List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_⟩
  · refine ⟨R[0]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, nf_get_arr hd hμ hm 0 (by omega), nf_get_dep hd hμ hm 0 (by omega)]
    simp
  · refine ⟨R[1]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, nf_get_arr hd hμ hm 1 (by omega), nf_get_dep hd hμ hm 1 (by omega)]
    simp
  · rw [hact, hspan]

private theorem nextFitLBInstance_opt_le (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 1 ≤ m) :
    opt (nextFitLBInstance d hd μ hμ m hm) ≤ (μ : ℝ) + (m : ℝ) := by
  set R := nextFitLBInstance d hd μ hμ m hm
  let k := 2 * m
  let M := d * k
  have hk : 2 ≤ k := by omega
  have hMpos : 0 < M := by unfold M; nlinarith
  have hlen : R.length = 2 * M := nextFitLBInstance_length d hd μ hμ m hm
  have hlen' : (nextFitLBInstance d hd μ hμ m hm).length = 2 * M := hlen
  have hMdef : M = d * k := rfl
  have hb := nfEps_bounds hd hk
  -- Explicit `(m + 1)`-bin packing: bin `p < m` holds 2 items from each `G_i`; bin `m` holds `G₀`.
  let assign : Fin R.length → Fin (m + 1) := fun idx ↦
    if idx.1 % 2 = 0 then
      ⟨((idx.1 / 2) % k) / 2, Nat.lt_succ_of_lt (by
        have := Nat.mod_lt (idx.1 / 2) (by omega : 0 < k); omega)⟩
    else ⟨m, Nat.lt_succ_self m⟩
  have hfeas : ∀ (b : Fin (m + 1)) (t : ℝ) (c : Fin d),
      ∑ idx ∈ (activeIndices R t).filter (fun idx ↦ assign idx = b), R[idx].size c ≤ 1 := by
    intro b t c
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.subset_univ _))
      fun idx _ _ ↦ R[idx].size_nonneg c) ?_
    let S := (Finset.univ : Finset (Fin R.length)).filter (fun idx ↦ assign idx = b)
    by_cases hbm : b.1 < m
    · have hev_of : ∀ idx ∈ S, idx.1 % 2 = 0 := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        by_contra hne
        simp only [assign, hne, ite_false] at has
        have : m = b.1 := congrArg Fin.val has
        omega
      have hmap : ∑ idx ∈ S, R[idx].size c =
          ∑ p : Fin d × Fin 2,
            (if c.1 = p.1.1 then 1 / 2 - (d : ℝ) * nfEps d k else nfEps d k) := by
        refine Finset.sum_bij (fun idx _ ↦ (⟨(idx.1 / 2) / k, by
            have hdiv : idx.1 / 2 < d * k := by have := idx.2; omega
            exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hdiv⟩,
            ⟨((idx.1 / 2) % k) % 2, Nat.mod_lt _ (by omega)⟩))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro idx₁ h₁ idx₂ h₂ heq
          have hev1 := hev_of idx₁ h₁
          have hev2 := hev_of idx₂ h₂
          have has1 := (Finset.mem_filter.mp h₁).2
          have has2 := (Finset.mem_filter.mp h₂).2
          simp only [assign, hev1, hev2, ite_true] at has1 has2
          have hq1 : ((idx₁.1 / 2) % k) / 2 = b.1 := congrArg Fin.val has1
          have hq2 : ((idx₂.1 / 2) % k) / 2 = b.1 := congrArg Fin.val has2
          have hd12 : (idx₁.1 / 2) / k = (idx₂.1 / 2) / k := Fin.mk.inj (congrArg Prod.fst heq)
          have hr12 : ((idx₁.1 / 2) % k) % 2 = ((idx₂.1 / 2) % k) % 2 :=
            Fin.mk.inj (congrArg Prod.snd heq)
          have hmod : (idx₁.1 / 2) % k = (idx₂.1 / 2) % k := by omega
          have hdiv : idx₁.1 / 2 = idx₂.1 / 2 := by
            rw [← Nat.div_add_mod (idx₁.1 / 2) k, ← Nat.div_add_mod (idx₂.1 / 2) k, hd12, hmod]
          exact Fin.ext (by omega)
        · intro p _
          let idxVal := 2 * (p.1.1 * k + (2 * b.1 + p.2.1))
          have hq_lt : 2 * b.1 + p.2.1 < k := by omega
          have hlt : idxVal < 2 * M := by
            have h1 : (p.1.1 + 1) * k ≤ d * k := Nat.mul_le_mul_right k p.1.2
            have : p.1.1 * k + (2 * b.1 + p.2.1) < M := by unfold M; nlinarith
            omega
          have hmem : (⟨idxVal, by omega⟩ : Fin R.length) ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hev : idxVal % 2 = 0 := by omega
            simp only [assign, hev, ite_true]
            apply Fin.ext
            change ((2 * (p.1.1 * k + (2 * b.1 + p.2.1)) / 2) % k) / 2 = b.1
            rw [Nat.mul_div_right _ (by omega), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_lt]
            omega
          refine ⟨⟨idxVal, by omega⟩, hmem, Prod.ext ?_ ?_⟩
          · apply Fin.ext
            change (2 * (p.1.1 * k + (2 * b.1 + p.2.1)) / 2) / k = p.1.1
            rw [Nat.mul_div_right _ (by omega), Nat.mul_comm p.1.1 k, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt hq_lt, add_zero]
          · apply Fin.ext
            change ((2 * (p.1.1 * k + (2 * b.1 + p.2.1)) / 2) % k) % 2 = p.2.1
            rw [Nat.mul_div_right _ (by omega), Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hq_lt]
            omega
        · intro idx hidx
          have hev := hev_of idx hidx
          have hsz := nf_get_size hd hμ hm idx.1 idx.2 c
          simp only [hev, ite_true] at hsz
          exact hsz
      rw [hmap, Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d,
          (∑ _r : Fin 2, if c.1 = i.1 then 1 / 2 - (d : ℝ) * nfEps d k else nfEps d k) =
          if c.1 = i.1 then 1 - 2 * (d : ℝ) * nfEps d k else 2 * nfEps d k := by
        intro i
        rw [Fin.sum_univ_two]
        split_ifs <;> ring
      simp_rw [hinner]
      have hsum_val : (∑ i : Fin d,
          if c.1 = i.1 then 1 - 2 * (d : ℝ) * nfEps d k else 2 * nfEps d k) =
          1 - 2 * nfEps d k := by
        have hsplit : (∑ i : Fin d,
            if c.1 = i.1 then 1 - 2 * (d : ℝ) * nfEps d k else 2 * nfEps d k) =
            (∑ _i : Fin d, 2 * nfEps d k) +
              ∑ i : Fin d,
                if c.1 = i.1 then (1 - 2 * (d : ℝ) * nfEps d k - 2 * nfEps d k) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsing : (∑ i : Fin d,
            if c.1 = i.1 then (1 - 2 * (d : ℝ) * nfEps d k - 2 * nfEps d k) else 0) =
            1 - 2 * (d : ℝ) * nfEps d k - 2 * nfEps d k := by
          let val := 1 - 2 * (d : ℝ) * nfEps d k - 2 * nfEps d k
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
      linarith [hb.1]
    · have hbm_eq : b.1 = m := by omega
      have hconst : ∀ idx ∈ S, R[idx].size c = nfEps' d k := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        have hodd : idx.1 % 2 ≠ 0 := by
          intro hev
          simp only [assign, hev, ite_true] at has
          have hval : ((idx.1 / 2) % k) / 2 = b.1 := congrArg Fin.val has
          have := Nat.mod_lt (idx.1 / 2) (by omega : 0 < k)
          omega
        have hsz := nf_get_size hd hμ hm idx.1 idx.2 c
        simp only [hodd, ite_false] at hsz
        exact hsz
      have hcard : S.card ≤ M := by
        have hinj : S.card ≤ (Finset.range M).card := by
          refine Finset.card_le_card_of_injOn (fun idx : Fin R.length ↦ idx.1 / 2)
            (fun idx _ ↦ by dsimp only; exact Finset.mem_range.mpr (by have := idx.2; omega)) ?_
          intro idx₁ h₁ idx₂ h₂ heq
          dsimp only at heq
          have has1 := (Finset.mem_filter.mp h₁).2
          have has2 := (Finset.mem_filter.mp h₂).2
          have hodd1 : idx₁.1 % 2 = 1 := by
            by_contra hne; have hev : idx₁.1 % 2 = 0 := by omega
            simp only [assign, hev, ite_true] at has1
            have hval : ((idx₁.1 / 2) % k) / 2 = b.1 := congrArg Fin.val has1
            have := Nat.mod_lt (idx₁.1 / 2) (by omega : 0 < k); omega
          have hodd2 : idx₂.1 % 2 = 1 := by
            by_contra hne; have hev : idx₂.1 % 2 = 0 := by omega
            simp only [assign, hev, ite_true] at has2
            have hval : ((idx₂.1 / 2) % k) / 2 = b.1 := congrArg Fin.val has2
            have := Nat.mod_lt (idx₂.1 / 2) (by omega : 0 < k); omega
          exact Fin.ext (by omega)
        simpa using hinj
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      calc (S.card : ℝ) * nfEps' d k ≤ (M : ℝ) * nfEps' d k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hb.2.1)
        _ = nfEps' d k * (d : ℝ) * (k : ℝ) := by simp only [M]; push_cast; ring
        _ ≤ 1 := le_of_lt hb.2.2.2.1
  let P : Packing R := { numBins := m + 1, assign := assign, feasible := hfeas }
  have hcost_le : P.cost ≤ (μ : ℝ) + (m : ℝ) := by
    rw [Packing.cost_eq_sum_binSpan, Fin.sum_univ_castSucc]
    have hfirst : ∑ b : Fin m, P.binSpan b.castSucc ≤ (m : ℝ) := by
      have hle1 : ∀ b : Fin m, P.binSpan b.castSucc ≤ 1 := by
        intro b
        have hsub : P.binActiveSet b.castSucc ⊆ Set.Ico (0 : ℝ) 1 := by
          intro t ht
          rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
          have hev : idx.1 % 2 = 0 := by
            by_contra hodd
            have : assign idx = ⟨m, Nat.lt_succ_self m⟩ := by simp only [assign, hodd, ite_false]
            have hval : (assign idx).1 = b.1 := congrArg Fin.val hidx_bin
            rw [this] at hval; exact (ne_of_lt b.2) hval.symm
          have harr : (R[idx.1]'idx.2).arrival = 0 := nf_get_arr hd hμ hm idx.1 idx.2
          have hdep : (R[idx.1]'idx.2).departure = 1 := by
            rw [nf_get_dep hd hμ hm idx.1 idx.2]; simp [hev]
          exact ⟨by simpa [harr] using hidx_int.1, by simpa [hdep] using hidx_int.2⟩
        simpa using packing_binSpan_le_of_subset P b.castSucc zero_le_one hsub
      calc ∑ b : Fin m, P.binSpan b.castSucc ≤ ∑ _b : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ hle1 b
        _ = (m : ℝ) := by simp
    have hlast : P.binSpan (Fin.last m) ≤ (μ : ℝ) := by
      have hsub : P.binActiveSet (Fin.last m) ⊆ Set.Ico (0 : ℝ) (μ : ℝ) := by
        intro t ht
        rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, _, hidx_int⟩
        have harr : (R[idx.1]'idx.2).arrival = 0 := nf_get_arr hd hμ hm idx.1 idx.2
        have hdep : ((R[idx.1]'idx.2).departure : ℝ) ≤ (μ : ℝ) := by
          rw [nf_get_dep hd hμ hm idx.1 idx.2]
          split_ifs
          · exact_mod_cast hμ
          · exact le_rfl
        exact ⟨by simpa [harr] using hidx_int.1, lt_of_lt_of_le hidx_int.2 hdep⟩
      simpa using packing_binSpan_le_of_subset P (Fin.last m)
        (by exact_mod_cast le_trans zero_le_one hμ) hsub
    linarith
  exact le_trans P.opt_le_cost hcost_le

/-- Expected Next Fit bin index for pair `t ∈ {0, ..., d*k - 1}` in Theorem 5. -/
private def nfExpectedBin (k t : ℕ) : ℕ := (t / k) * (k - 1) + (t % k)

/-- Monotonicity helper: if `t₁ < t₂` and `t₂ % k ≠ 0`, then
`nfExpectedBin k t₁ < nfExpectedBin k t₂`. -/
private theorem nfExpectedBin_lt_of_mod_pos {k t₁ t₂ : ℕ} (hk : 2 ≤ k)
    (h12 : t₁ < t₂) (hmod : 0 < t₂ % k) :
    nfExpectedBin k t₁ < nfExpectedBin k t₂ := by
  have hdiv_le : t₁ / k ≤ t₂ / k := Nat.div_le_div_right (le_of_lt h12)
  have hm1 : t₁ % k < k := Nat.mod_lt t₁ (by omega)
  simp only [nfExpectedBin]
  rcases eq_or_lt_of_le hdiv_le with hdeq | hdlt
  · have h1 := Nat.div_add_mod t₁ k
    have h2 := Nat.div_add_mod t₂ k
    rw [hdeq] at h1 ⊢
    omega
  · have hmul : (t₁ / k + 1) * (k - 1) ≤ (t₂ / k) * (k - 1) := Nat.mul_le_mul_right (k - 1) hdlt
    have := Nat.add_mul (t₁ / k) 1 (k - 1)
    omega

private theorem nextFitLBInstance_cost_ge (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 1 ≤ m) :
    ((1 + (2 * m - 1) * d : ℕ) : ℝ) * (μ : ℝ) ≤
      (nextFitPacking (nextFitLBInstance d hd μ hμ m hm)).cost := by
  set R := nextFitLBInstance d hd μ hμ m hm
  let k := 2 * m
  let M := d * k
  have hk : 2 ≤ k := by omega
  have hMpos : 0 < M := by unfold M; nlinarith
  have hlen : R.length = 2 * M := nextFitLBInstance_length d hd μ hμ m hm
  have hlen' : (nextFitLBInstance d hd μ hμ m hm).length = 2 * M := hlen
  have hMdef : M = d * k := rfl
  have hb := nfEps_bounds hd hk
  have hdep0 : ∀ (i : ℕ) (hi : i < R.length), (0 : ℚ) < (R[i]'hi).departure := by
    intro i hi
    rw [nf_get_dep hd hμ hm i hi]
    split_ifs <;> [norm_num; linarith]
  have hnf_load : ∀ (s : ℕ) (hs : s ≤ R.length) (f : ℕ → ℕ)
      (_ : ∀ i : ℕ, (hi : i < s) → nextFitBinOf R ⟨i, lt_of_lt_of_le hi hs⟩ = f i)
      (b : ℕ) (c : Fin d),
      binLoadAt (nextFitTrace R s).placed 0 b c =
        ∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i : Fin s ↦ f i.1 = b),
          (R[i.1]'(lt_of_lt_of_le i.2 hs)).size c := by
    intro s hs f hf b c
    classical
    rw [binLoadAt_eq_finset_sum]
    have hplen : (nextFitTrace R s).placed.length = s := nextFitTrace_placed_length R hs
    refine Finset.sum_nbij (fun u ↦ ⟨u.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hus : u.1 < s := by omega
      have hget := nextFitTrace_placed_getElem R le_rfl hs u.1 hus
      rw [← hf u.1 hus, nextFitBinOf_eq_trace_placed]
      change ((nextFitTrace R R.length).placed[u.1]'(by
        rw [nextFitTrace_placed_length R le_rfl]; exact lt_of_lt_of_le hus hs)).2 = b
      rw [← hget]
      exact hu.1
    · intro u₁ _ u₂ _ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let u : Fin (nextFitTrace R s).placed.length := ⟨i.1, by omega⟩
      refine ⟨u, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := nextFitTrace_placed_getElem R le_rfl hs i.1 i.2
      have hitem := nextFitTrace_placed_item R hs i.1 i.2
      refine ⟨?_, ?_⟩
      · change ((nextFitTrace R s).placed[i.1]'(by omega)).2 = b
        have hbin := hf i.1 i.2
        rw [nextFitBinOf_eq_trace_placed] at hbin
        rw [← hi, ← hbin]
        exact congrArg Prod.snd hget
      · change (0 : ℚ) < ((nextFitTrace R s).placed[i.1]'(by omega)).1.departure
        rw [hitem]
        exact hdep0 i.1 (lt_of_lt_of_le i.2 hs)
    · intro u _
      exact congrArg (fun r : Item d ↦ r.size c) (nextFitTrace_placed_item R hs u.1 (by omega))
  -- Main induction on `t ≤ M`: pair `(2*u, 2*u + 1)` lands in `nfExpectedBin k u`.
  have htrace : ∀ (t : ℕ) (ht : t ≤ M),
      (∀ i : ℕ, (hi : i < 2 * t) → nextFitBinOf R ⟨i, by omega⟩ = nfExpectedBin k (i / 2)) ∧
      (t = 0 → (nextFitTrace R (2 * t)).nextBin = 0) ∧
      (∀ ht0 : 0 < t, (nextFitTrace R (2 * t)).nextBin = nfExpectedBin k (t - 1) + 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ ↦ by simp [nextFitTrace_zero], fun h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨hassign_t, _, hnbpos⟩ := ih (Nat.le_of_succ_le ht)
      have h2t_lt : 2 * t < R.length := by omega
      have h2t1_lt : 2 * t + 1 < R.length := by omega
      have h2t_arr : (R[2 * t]'h2t_lt).arrival = 0 := nf_get_arr hd hμ hm (2 * t) h2t_lt
      have h2t1_arr : (R[2 * t + 1]'h2t1_lt).arrival = 0 := nf_get_arr hd hμ hm (2 * t + 1) h2t1_lt
      have h2t_size : ∀ c : Fin d,
          (R[2 * t]'h2t_lt).size c =
            if c.1 = t / k then 1 / 2 - (d : ℝ) * nfEps d k else nfEps d k := by
        intro c
        rw [nf_get_size hd hμ hm (2 * t) h2t_lt c]
        simp [show 2 * t % 2 = 0 by omega, k]
      have h2t1_size : ∀ c : Fin d, (R[2 * t + 1]'h2t1_lt).size c = nfEps' d k := by
        intro c
        rw [nf_get_size hd hμ hm (2 * t + 1) h2t1_lt c]
        simp [k]
      have hstep_even : nextFitBinOf R ⟨2 * t, h2t_lt⟩ = nfExpectedBin k t := by
        by_cases ht0 : t = 0
        · subst ht0
          have h0 : (nextFitTrace R 0).currentBin = none := by simp [nextFitTrace_zero]
          rw [nextFitBinOf_of_currentBin_none R ⟨0, h2t_lt⟩ h0]
          simp [nextFitTrace_zero, nfExpectedBin]
        · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
          have hnb : (nextFitTrace R (2 * t)).nextBin = nfExpectedBin k (t - 1) + 1 := hnbpos htpos
          have hcur : (nextFitTrace R (2 * t)).currentBin = some (nfExpectedBin k (t - 1)) := by
            have h := nextFitTrace_currentBin_of_pos R
              (by omega : 0 < (nextFitTrace R (2 * t)).nextBin)
            rw [hnb] at h; simpa using h
          let bPrev := nfExpectedBin k (t - 1)
          have hopen : isBinOpenAt (nextFitTrace R (2 * t)).placed 0 bPrev := by
            have hplen := nextFitTrace_placed_length R (by omega : 2 * t ≤ R.length)
            have hget := nextFitTrace_placed_getElem R le_rfl (by omega : 2 * t ≤ R.length)
              (2 * (t - 1)) (by omega)
            have hitem := nextFitTrace_placed_item R (by omega : 2 * t ≤ R.length)
              (2 * (t - 1)) (by omega)
            refine ⟨(nextFitTrace R (2 * t)).placed[2 * (t - 1)]'(by omega),
              List.getElem_mem _, ?_, ?_⟩
            · have hbin := hassign_t (2 * (t - 1)) (by omega)
              rw [nextFitBinOf_eq_trace_placed] at hbin
              rw [hget]
              simpa [bPrev, show 2 * (t - 1) / 2 = t - 1 by omega] using hbin
            · have : ((nextFitTrace R (2 * t)).placed[2 * (t - 1)]'(by omega)).1.departure =
                  (R[2 * (t - 1)]'(by omega)).departure := congrArg Item.departure hitem
              rw [this]; exact hdep0 _ (by omega)
          by_cases hq0 : t % k = 0
          · -- Phase boundary (`t = i * k`, `i ≥ 1`): `bPrev = nfExpectedBin k t`, `R[2*t]` fits.
            have hdt : t = k * (t / k) := by have := Nat.div_add_mod t k; omega
            have hpd : 0 < t / k := by
              by_contra h0
              have h0' : t / k = 0 := Nat.eq_zero_of_not_pos h0
              rw [h0', mul_zero] at hdt
              omega
            have ht1_eq : t - 1 = k * (t / k - 1) + (k - 1) := by
              have h1 := Nat.mul_sub k (t / k) 1
              rw [mul_one] at h1
              have hle : k ≤ k * (t / k) := Nat.le_mul_of_pos_right k hpd
              omega
            have hdiv_prev : (t - 1) / k = t / k - 1 := by
              rw [ht1_eq, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
            have hmod_prev : (t - 1) % k = k - 1 := by
              rw [ht1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have hbeq : bPrev = nfExpectedBin k t := by
              simp only [bPrev, nfExpectedBin, hdiv_prev, hmod_prev, hq0, add_zero]
              have h1 := Nat.sub_mul (t / k) 1 (k - 1)
              rw [one_mul] at h1
              have hle : k - 1 ≤ (t / k) * (k - 1) := Nat.le_mul_of_pos_left (k - 1) hpd
              omega
            have hfit : ∀ c : Fin d, binLoadAt (nextFitTrace R (2 * t)).placed 0 bPrev c +
                (R[2 * t]'h2t_lt).size c ≤ 1 := by
              intro c
              rw [hnf_load (2 * t) (by omega) (fun i ↦ nfExpectedBin k (i / 2))
                (fun i hi ↦ hassign_t i hi)]
              let u₀ : Fin (2 * t) := ⟨2 * (t - 1), by omega⟩
              let u₁ : Fin (2 * t) := ⟨2 * (t - 1) + 1, by omega⟩
              have hfilt : (Finset.univ : Finset (Fin (2 * t))).filter
                  (fun i : Fin (2 * t) ↦ nfExpectedBin k (i.1 / 2) = bPrev) = {u₀, u₁} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
                constructor
                · intro heq
                  by_contra hne
                  have hstrict : i.1 / 2 < t - 1 := by omega
                  have hlt_b := nfExpectedBin_lt_of_mod_pos hk hstrict (by omega)
                  omega
                · rintro (h | h) <;> simp [bPrev, h, show 2 * (t - 1) / 2 = t - 1 by omega,
                    show (2 * (t - 1) + 1) / 2 = t - 1 by omega]
              rw [hfilt, Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
              have hs₀ : (R[2 * (t - 1)]'(by omega)).size c =
                  if c.1 = (t - 1) / k then 1 / 2 - (d : ℝ) * nfEps d k else nfEps d k := by
                rw [nf_get_size hd hμ hm (2 * (t - 1)) (by omega) c]
                simp [show 2 * (t - 1) % 2 = 0 by omega, show 2 * (t - 1) / 2 = t - 1 by omega, k]
              have hs₁ : (R[2 * (t - 1) + 1]'(by omega)).size c = nfEps' d k := by
                rw [nf_get_size hd hμ hm (2 * (t - 1) + 1) (by omega) c]
                simp [k]
              dsimp only [u₀, u₁]
              rw [hs₀, hs₁, h2t_size c]
              split_ifs with h1 h2
              · omega
              · have : 0 ≤ (d : ℝ) * nfEps d k := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
                linarith [hb.2.2.2.2.2, hb.2.1]
              · have : 0 ≤ (d : ℝ) * nfEps d k := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
                linarith [hb.2.2.2.2.2, hb.2.1]
              · linarith [hb.2.2.2.2.2, hb.1, hb.2.1]
            have hbin := nextFitBinOf_of_currentBin_some_fit R ⟨2 * t, h2t_lt⟩ hcur
              (by change isBinOpenAt _ (R[2 * t]'h2t_lt).arrival bPrev; rwa [h2t_arr])
              (fun j ↦ by
                change binLoadAt _ (R[2 * t]'h2t_lt).arrival bPrev j + (R[2 * t]'h2t_lt).size j ≤ 1
                rw [h2t_arr]; exact hfit j)
            exact hbin.trans hbeq
          · -- Within a phase (`t % k > 0`): `R[2*t]` fails to fit in `bPrev`, opens `bPrev + 1`.
            have ht1_eq : t - 1 = k * (t / k) + (t % k - 1) := by
              have := Nat.div_add_mod t k; omega
            have hmod_lt : t % k < k := Nat.mod_lt t (by omega)
            have hdiv_eq : (t - 1) / k = t / k := by
              rw [ht1_eq, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : t % k - 1 < k), add_zero]
            have hmod_eq : (t - 1) % k = t % k - 1 := by
              rw [ht1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t % k - 1 < k)]
            have hbeq : bPrev + 1 = nfExpectedBin k t := by
              simp only [bPrev, nfExpectedBin, hdiv_eq, hmod_eq]; omega
            have hnotfit : ¬ ∀ c : Fin d, binLoadAt (nextFitTrace R (2 * t)).placed 0 bPrev c +
                (R[2 * t]'h2t_lt).size c ≤ 1 := by
              intro hall
              have hdiv_lt : t / k < d :=
                (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
              let c : Fin d := ⟨t / k, hdiv_lt⟩
              have hfc := hall c
              rw [hnf_load (2 * t) (by omega) (fun i ↦ nfExpectedBin k (i / 2))
                (fun i hi ↦ hassign_t i hi)] at hfc
              let u₀ : Fin (2 * t) := ⟨2 * (t - 1), by omega⟩
              let u₁ : Fin (2 * t) := ⟨2 * (t - 1) + 1, by omega⟩
              have hsub : ({u₀, u₁} : Finset (Fin (2 * t))) ⊆
                  (Finset.univ : Finset (Fin (2 * t))).filter
                    (fun i : Fin (2 * t) ↦ nfExpectedBin k (i.1 / 2) = bPrev) := by
                intro i hi
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hi with rfl | rfl <;> simp [bPrev, u₀, u₁,
                  show 2 * (t - 1) / 2 = t - 1 by omega,
                  show (2 * (t - 1) + 1) / 2 = t - 1 by omega]
              have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c
              rw [Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)] at hge
              have hs₀ : (R[2 * (t - 1)]'(by omega)).size c = 1 / 2 - (d : ℝ) * nfEps d k := by
                rw [nf_get_size hd hμ hm (2 * (t - 1)) (by omega) c]
                simp [show 2 * (t - 1) % 2 = 0 by omega, show 2 * (t - 1) / 2 = t - 1 by omega,
                  c, hdiv_eq, k]
              have hs₁ : (R[2 * (t - 1) + 1]'(by omega)).size c = nfEps' d k := by
                rw [nf_get_size hd hμ hm (2 * (t - 1) + 1) (by omega) c]
                simp [k]
              have hs_cur : (R[2 * t]'h2t_lt).size c = 1 / 2 - (d : ℝ) * nfEps d k := by
                rw [h2t_size c]; simp [c]
              dsimp only [u₀, u₁] at hge
              rw [hs₀, hs₁] at hge
              rw [hs_cur] at hfc
              linarith [hb.2.2.1]
            have hbin := nextFitBinOf_of_currentBin_some_not_fit R ⟨2 * t, h2t_lt⟩ hcur (fun h ↦ by
              apply hnotfit
              intro j
              have hj := h.2 j
              change binLoadAt _ (R[2 * t]'h2t_lt).arrival bPrev j +
                (R[2 * t]'h2t_lt).size j ≤ 1 at hj
              rwa [h2t_arr] at hj)
            exact (hbin.trans hnb).trans hbeq
      have hnb_mid : (nextFitTrace R (2 * t + 1)).nextBin = nfExpectedBin k t + 1 := by
        have := nextFitBinOf_eq_nextBin_sub_one R ⟨2 * t, h2t_lt⟩
        dsimp only at this
        rw [hstep_even] at this; omega
      have hassign_t1 : ∀ i : ℕ, (hi : i < 2 * t + 1) →
          nextFitBinOf R ⟨i, by omega⟩ = nfExpectedBin k (i / 2) := by
        intro i hi
        by_cases hlt : i < 2 * t
        · exact hassign_t i hlt
        · have heq : i = 2 * t := by omega
          subst heq
          simpa using hstep_even
      have hstep_odd : nextFitBinOf R ⟨2 * t + 1, h2t1_lt⟩ = nfExpectedBin k t := by
        have hcur : (nextFitTrace R (2 * t + 1)).currentBin = some (nfExpectedBin k t) := by
          have h := nextFitTrace_currentBin_of_pos R
            (by omega : 0 < (nextFitTrace R (2 * t + 1)).nextBin)
          rw [hnb_mid] at h; simpa using h
        have hopen : isBinOpenAt (nextFitTrace R (2 * t + 1)).placed 0 (nfExpectedBin k t) := by
          have hplen := nextFitTrace_placed_length R (by omega : 2 * t + 1 ≤ R.length)
          have hget := nextFitTrace_placed_getElem R le_rfl (by omega : 2 * t + 1 ≤ R.length)
            (2 * t) (by omega)
          have hitem := nextFitTrace_placed_item R (by omega : 2 * t + 1 ≤ R.length)
            (2 * t) (by omega)
          refine ⟨(nextFitTrace R (2 * t + 1)).placed[2 * t]'(by omega),
            List.getElem_mem _, ?_, ?_⟩
          · have hbin := hstep_even
            rw [nextFitBinOf_eq_trace_placed] at hbin
            rw [hget]; exact hbin
          · have : ((nextFitTrace R (2 * t + 1)).placed[2 * t]'(by omega)).1.departure =
                (R[2 * t]'(by omega)).departure := congrArg Item.departure hitem
            rw [this]; exact hdep0 _ (by omega)
        have hfit : ∀ c : Fin d, binLoadAt (nextFitTrace R (2 * t + 1)).placed 0
            (nfExpectedBin k t) c + (R[2 * t + 1]'h2t1_lt).size c ≤ 1 := by
          intro c
          rw [hnf_load (2 * t + 1) (by omega) (fun i ↦ nfExpectedBin k (i / 2))
            (fun i hi ↦ hassign_t1 i hi), h2t1_size c]
          by_cases hbd : 0 < t ∧ t % k = 0
          · -- Boundary step: at most `{2*(t-1), 2*(t-1)+1, 2*t}` lie in bin `nfExpectedBin k t`.
            have hdt : t = k * (t / k) := by have := Nat.div_add_mod t k; omega
            have hpd : 0 < t / k := by
              by_contra h0
              have h0' : t / k = 0 := Nat.eq_zero_of_not_pos h0
              rw [h0', mul_zero] at hdt
              omega
            have ht1_eq : t - 1 = k * (t / k - 1) + (k - 1) := by
              have h1 := Nat.mul_sub k (t / k) 1
              rw [mul_one] at h1
              have hle : k ≤ k * (t / k) := Nat.le_mul_of_pos_right k hpd
              omega
            have hdiv_prev : (t - 1) / k = t / k - 1 := by
              rw [ht1_eq, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
            have hmod_prev : (t - 1) % k = k - 1 := by
              rw [ht1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have hb_eq : nfExpectedBin k (t - 1) = nfExpectedBin k t := by
              simp only [nfExpectedBin, hdiv_prev, hmod_prev, hbd.2, add_zero]
              have h1 := Nat.sub_mul (t / k) 1 (k - 1)
              rw [one_mul] at h1
              have hle : k - 1 ≤ (t / k) * (k - 1) := Nat.le_mul_of_pos_left (k - 1) hpd
              omega
            let u₀ : Fin (2 * t + 1) := ⟨2 * (t - 1), by omega⟩
            let u₁ : Fin (2 * t + 1) := ⟨2 * (t - 1) + 1, by omega⟩
            let u₂ : Fin (2 * t + 1) := ⟨2 * t, by omega⟩
            have hsub : (Finset.univ : Finset (Fin (2 * t + 1))).filter
                (fun i : Fin (2 * t + 1) ↦ nfExpectedBin k (i.1 / 2) = nfExpectedBin k t) ⊆
                {u₀, u₁, u₂} := by
              intro i hi
              have heq := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁, u₂]
              by_contra hne
              have hstrict : i.1 / 2 < t - 1 := by omega
              have hlt_b := nfExpectedBin_lt_of_mod_pos hk hstrict (by omega)
              omega
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c
            have h01 : u₀ ≠ u₁ := fun h ↦ by have := Fin.mk.inj h; omega
            have h02 : u₀ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
            have h12 : u₁ ≠ u₂ := fun h ↦ by have := Fin.mk.inj h; omega
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hle
            have hs₀ : (R[2 * (t - 1)]'(by omega)).size c =
                if c.1 = (t - 1) / k then 1 / 2 - (d : ℝ) * nfEps d k else nfEps d k := by
              rw [nf_get_size hd hμ hm (2 * (t - 1)) (by omega) c]
              simp [show 2 * (t - 1) % 2 = 0 by omega, show 2 * (t - 1) / 2 = t - 1 by omega, k]
            have hs₁ : (R[2 * (t - 1) + 1]'(by omega)).size c = nfEps' d k := by
              rw [nf_get_size hd hμ hm (2 * (t - 1) + 1) (by omega) c]
              simp [k]
            dsimp only [u₀, u₁, u₂] at hle
            rw [hs₀, hs₁, h2t_size c] at hle
            split_ifs at hle with h1 h2
            · omega
            · have : 0 ≤ (d : ℝ) * nfEps d k := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
              linarith [hb.2.2.2.2.2]
            · have : 0 ≤ (d : ℝ) * nfEps d k := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
              linarith [hb.2.2.2.2.2]
            · linarith [hb.2.2.2.2.2, hb.1]
          · have hsub : (Finset.univ : Finset (Fin (2 * t + 1))).filter
                (fun i : Fin (2 * t + 1) ↦ nfExpectedBin k (i.1 / 2) = nfExpectedBin k t) ⊆
                {⟨2 * t, by omega⟩} := by
              intro i hi
              have heq := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_singleton, Fin.ext_iff]
              by_contra hne
              have hstrict : i.1 / 2 < t := by omega
              have hqpos : 0 < t % k := by omega
              have hlt_b := nfExpectedBin_lt_of_mod_pos hk hstrict hqpos
              omega
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c
            rw [Finset.sum_singleton] at hle
            have hs₂ := h2t_size c
            dsimp only at hle
            rw [hs₂] at hle
            split_ifs at hle
            · have : 0 ≤ (d : ℝ) * nfEps d k := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hb.1)
              linarith [hb.2.2.2.2.2, hb.1, hb.2.1]
            · linarith [hb.2.2.2.2.2, hb.2.1]
        exact nextFitBinOf_of_currentBin_some_fit R ⟨2 * t + 1, h2t1_lt⟩ hcur
          (by change isBinOpenAt _ (R[2 * t + 1]'h2t1_lt).arrival _; rwa [h2t1_arr])
          (fun j ↦ by
            change binLoadAt _ (R[2 * t + 1]'h2t1_lt).arrival _ j +
              (R[2 * t + 1]'h2t1_lt).size j ≤ 1
            rw [h2t1_arr]; exact hfit j)
      have hnb_end : (nextFitTrace R (2 * (t + 1))).nextBin = nfExpectedBin k t + 1 := by
        have := nextFitBinOf_eq_nextBin_sub_one R ⟨2 * t + 1, h2t1_lt⟩
        dsimp only at this
        rw [hstep_odd] at this
        simpa [show 2 * (t + 1) = 2 * t + 1 + 1 by omega] using
          (by omega : (nextFitTrace R (2 * t + 1 + 1)).nextBin = nfExpectedBin k t + 1)
      refine ⟨fun i hi ↦ ?_, fun h ↦ by omega, fun _ ↦ by simpa using hnb_end⟩
      by_cases hlt : i < 2 * t + 1
      · exact hassign_t1 i hlt
      · have heq : i = 2 * t + 1 := by omega
        subst heq
        simpa [show (2 * t + 1) / 2 = t by omega] using hstep_odd
  obtain ⟨hassign_all, _, hnb_all⟩ := htrace M le_rfl
  -- Compute final bin count: `nfExpectedBin k (M - 1) + 1 = 1 + (2 * m - 1) * d`.
  have hlast_bin : nfExpectedBin k (M - 1) + 1 = 1 + (2 * m - 1) * d := by
    have h1 : M - 1 = k * (d - 1) + (k - 1) := by
      have hmc : M = k * d := Nat.mul_comm d k
      have hsub := Nat.mul_sub k d 1
      rw [mul_one] at hsub
      have hle : k ≤ k * d := Nat.le_mul_of_pos_right k (by omega)
      omega
    have hdiv : (M - 1) / k = d - 1 := by
      rw [h1, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
    have hmod : (M - 1) % k = k - 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    simp only [nfExpectedBin, hdiv, hmod]
    have hsm := Nat.sub_mul d 1 (k - 1)
    rw [one_mul] at hsm
    have hle : k - 1 ≤ d * (k - 1) := Nat.le_mul_of_pos_left (k - 1) (by omega)
    have hmc := Nat.mul_comm d (k - 1)
    change (d - 1) * (k - 1) + (k - 1) + 1 = 1 + (k - 1) * d
    omega
  have hnum : (nextFitPacking R).numBins = 1 + (2 * m - 1) * d := by
    rw [nextFitPacking_numBins, nextFitRun_eq_trace, hlen]
    exact (hnb_all hMpos).trans hlast_bin
  -- Every bin `b < 1 + (2*m - 1)*d` receives an odd-indexed item active on `[0, μ)`.
  refine packing_cost_ge_of_binSpan_ge (nextFitPacking R) (le_of_eq hnum.symm) fun b _ ↦ ?_
  have hex_t : ∃ t < M, nfExpectedBin k t = b.1 := by
    by_cases hb0 : b.1 = 0
    · exact ⟨0, hMpos, by simp [nfExpectedBin, hb0]⟩
    · let q0 := (b.1 - 1) % (k - 1)
      let i0 := (b.1 - 1) / (k - 1)
      have hi0_lt : i0 < d := by
        have hblt : b.1 - 1 < d * (k - 1) := by
          have hlt := lt_of_lt_of_eq b.2 hnum
          change b.1 < 1 + (k - 1) * d at hlt
          rw [Nat.mul_comm]; omega
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k - 1)).mpr hblt
      let t := i0 * k + (q0 + 1)
      have hq1_lt : q0 + 1 < k := by
        have := Nat.mod_lt (b.1 - 1) (by omega : 0 < k - 1); omega
      have ht_lt : t < M := by
        have h1 : (i0 + 1) * k ≤ d * k := Nat.mul_le_mul_right k hi0_lt
        unfold M; dsimp only [t]; nlinarith
      refine ⟨t, ht_lt, ?_⟩
      simp only [nfExpectedBin, t]
      rw [Nat.mul_comm i0 k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq1_lt, add_zero,
        Nat.mul_comm k i0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1_lt]
      have := Nat.div_add_mod (b.1 - 1) (k - 1)
      have : i0 * (k - 1) + q0 = b.1 - 1 := by simpa [i0, q0, Nat.mul_comm] using this
      omega
  rcases hex_t with ⟨t, ht_lt, hbt⟩
  have hsub : Set.Ico (0 : ℝ) (μ : ℝ) ⊆ (nextFitPacking R).binActiveSet b := by
    intro x hx
    refine ((nextFitPacking R).mem_binActiveSet_iff b x).mpr ⟨⟨2 * t + 1, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      rw [nextFitPacking_assign_val, hassign_all (2 * t + 1) (by omega)]
      simpa [show (2 * t + 1) / 2 = t by omega] using hbt
    · have harr : (R[2 * t + 1]'(by omega)).arrival = 0 :=
        nf_get_arr hd hμ hm (2 * t + 1) (by omega)
      have hdep : (R[2 * t + 1]'(by omega)).departure = μ := by
        rw [nf_get_dep hd hμ hm (2 * t + 1) (by omega)]; simp
      exact ⟨by change ((R[2 * t + 1]'(by omega)).arrival : ℝ) ≤ x; rw [harr]; simpa using hx.1,
        by change x < ((R[2 * t + 1]'(by omega)).departure : ℝ); rw [hdep]; exact hx.2⟩
  simpa using packing_binSpan_ge_of_subset (nextFitPacking R) b
    (by exact_mod_cast le_trans zero_le_one hμ) hsub

/-- Theorem 5 (`thm:lb-nextfit`, normalized form): Next Fit has competitive ratio at least
`2 * μ * d` even when restricted to normalized instances. -/
theorem thm_lb_nextfit_normalized {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {α : ℝ} (hcomp : IsNextFitCompetitiveNormalized d μ α) :
    2 * (μ : ℝ) * (d : ℝ) ≤ α := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 2 * (μ : ℝ) * (d : ℝ) - α
  have hδ : 0 < δ := sub_pos.mpr hlt
  rcases exists_nat_gt (((|α| + (d : ℝ)) * (μ : ℝ)) / δ) with ⟨m₀, hm₀⟩
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left _ _
  have hR := nextFitLBInstance_normalized d hd μ hμ m hm1
  have hcost := nextFitLBInstance_cost_ge d hd μ hμ m hm1
  have hopt := nextFitLBInstance_opt_le d hd μ hμ m hm1
  have hcr := hcomp _ hR
  have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα0 : 0 ≤ α := by
    have hcost_pos : 0 < ((1 + (2 * m - 1) * d : ℕ) : ℝ) * (μ : ℝ) := by
      have h1 : 1 ≤ 1 + (2 * m - 1) * d := by omega
      have : (1 : ℝ) ≤ ((1 + (2 * m - 1) * d : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith
    have hopt_nn : 0 ≤ opt (nextFitLBInstance d hd μ hμ m hm1) :=
      le_trans (by rw [span_eq_volume_real]; exact MeasureTheory.measureReal_nonneg)
        (lem_lb_opt_span _)
    by_contra hneg
    have : α * opt (nextFitLBInstance d hd μ hμ m hm1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) hopt_nn
    linarith
  have hineq : ((1 + (2 * m - 1) * d : ℕ) : ℝ) * (μ : ℝ) ≤ α * ((μ : ℝ) + (m : ℝ)) :=
    le_trans hcost (le_trans hcr (mul_le_mul_of_nonneg_left hopt hα0))
  have hcast : ((1 + (2 * m - 1) * d : ℕ) : ℝ) = 1 + (2 * (m : ℝ) - 1) * (d : ℝ) := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  rw [hcast] at hineq
  have hm_gt : ((|α| + (d : ℝ)) * (μ : ℝ)) / δ < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 1 m₀)
  have hmul := (div_lt_iff₀ hδ).mp hm_gt
  rw [abs_of_nonneg hα0] at hmul
  dsimp only [δ] at hmul
  nlinarith

/-- Theorem 5 (`thm:lb-nextfit`): the competitive ratio of Next Fit for the MinUsageTime Dynamic
Vector Bin Packing problem in `d ≥ 1` dimensions is at least `2 * μ * d`. -/
theorem thm_lb_nextfit {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {α : ℝ} (hcomp : IsNextFitCompetitive d μ α) :
    2 * (μ : ℝ) * (d : ℝ) ≤ α :=
  thm_lb_nextfit_normalized hd hμ hcomp.toNormalized

/-! ### Theorem 7 (`thm:lb-mtf`) and Remark 1: Lower Bound for Move To Front -/

/-- Adversarial item sequence of length `4 * n` for Theorem 7 (`thm:lb-mtf`). Even 0-based indices
have size `1/2` in coordinate `0` (active `[0, 1)`); odd 0-based indices have size `1/(2*n)` in
coordinate `0` (active `[0, μ)`). -/
public noncomputable def mtfLBInstance (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (n : ℕ) (hn : 1 ≤ n) : List (Item d) :=
  List.ofFn fun idx : Fin (4 * n) ↦
    if idx.1 % 2 = 0 then
      { arrival := 0
        departure := 1
        size := fun j : Fin d ↦ if j.1 = 0 then (1 : ℝ) / 2 else 0
        arrival_nonneg := le_rfl
        arrival_lt_departure := by norm_num
        size_nonneg := fun j ↦ by split_ifs <;> norm_num
        size_le_one := fun j ↦ by split_ifs <;> norm_num }
    else
      { arrival := 0
        departure := μ
        size := fun j : Fin d ↦ if j.1 = 0 then (1 : ℝ) / (2 * (n : ℝ)) else 0
        arrival_nonneg := le_rfl
        arrival_lt_departure := by linarith
        size_nonneg := fun j ↦ by
          split_ifs
          · positivity
          · exact le_rfl
        size_le_one := fun j ↦ by
          split_ifs
          · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [div_le_one (by positivity)]; linarith
          · exact zero_le_one }

private theorem mtfLBInstance_length (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (n : ℕ) (hn : 1 ≤ n) :
    (mtfLBInstance d μ hμ n hn).length = 4 * n := by
  simp [mtfLBInstance]

private theorem mtf_get_arr {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) (hi : i < (mtfLBInstance d μ hμ n hn).length) :
    (mtfLBInstance d μ hμ n hn)[i].arrival = 0 := by
  simp only [mtfLBInstance, List.getElem_ofFn]; split_ifs <;> rfl

private theorem mtf_get_dep {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) (hi : i < (mtfLBInstance d μ hμ n hn).length) :
    (mtfLBInstance d μ hμ n hn)[i].departure = if i % 2 = 0 then 1 else μ := by
  simp only [mtfLBInstance, List.getElem_ofFn]; split_ifs <;> rfl

private theorem mtf_get_size {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) (hi : i < (mtfLBInstance d μ hμ n hn).length) (c : Fin d) :
    (mtfLBInstance d μ hμ n hn)[i].size c =
      if i % 2 = 0 then
        if c.1 = 0 then (1 : ℝ) / 2 else 0
      else
        if c.1 = 0 then (1 : ℝ) / (2 * (n : ℝ)) else 0 := by
  simp only [mtfLBInstance, List.getElem_ofFn]; split_ifs <;> simp [*]

private theorem mtfLBInstance_normalized (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (n : ℕ) (hn : 1 ≤ n) :
    IsNormalizedInstance d μ (mtfLBInstance d μ hμ n hn) := by
  set R := mtfLBInstance d μ hμ n hn
  have hlen : R.length = 4 * n := mtfLBInstance_length d μ hμ n hn
  have hlen' : (mtfLBInstance d μ hμ n hn).length = 4 * n := hlen
  have hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    rw [mtf_get_arr hμ hn i hi, mtf_get_arr hμ hn j hj]
  have hdur : ∀ r ∈ R, 1 ≤ r.duration ∧ r.duration ≤ μ := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    rw [Item.duration_eq_sub, mtf_get_arr hμ hn i hi, mtf_get_dep hμ hn i hi]
    split_ifs <;> [exact ⟨by norm_num, by linarith⟩; exact ⟨by linarith, by linarith⟩]
  have hact : activeUnion R = Set.Ico (0 : ℝ) (μ : ℝ) := by
    ext t
    simp only [mem_activeUnion_iff_exists, Item.mem_activeInterval_iff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hlo, hhi⟩
      have hlo' : ((R[i.1]'i.2).arrival : ℝ) ≤ t := hlo
      have hhi' : t < ((R[i.1]'i.2).departure : ℝ) := hhi
      rw [mtf_get_arr hμ hn i.1 i.2] at hlo'
      rw [mtf_get_dep hμ hn i.1 i.2] at hhi'
      split_ifs at hhi'
      · exact ⟨by simpa using hlo', lt_of_lt_of_le (by simpa using hhi') (by exact_mod_cast hμ)⟩
      · exact ⟨by simpa using hlo', hhi'⟩
    · intro ht
      refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · change ((R[1]'(by omega)).arrival : ℝ) ≤ t
        rw [mtf_get_arr hμ hn 1 (by omega)]; simpa using ht.1
      · change t < ((R[1]'(by omega)).departure : ℝ)
        rw [mtf_get_dep hμ hn 1 (by omega)]; simpa using ht.2
  have hspan : span R = (μ : ℝ) := by
    rw [span_eq_volume_real, hact, Real.volume_real_Ico, sub_zero, max_eq_left]
    exact_mod_cast le_trans zero_le_one hμ
  refine ⟨⟨hsort, hdur⟩, List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_⟩
  · refine ⟨R[0]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, mtf_get_arr hμ hn 0 (by omega), mtf_get_dep hμ hn 0 (by omega)]; simp
  · refine ⟨R[1]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, mtf_get_arr hμ hn 1 (by omega), mtf_get_dep hμ hn 1 (by omega)]; simp
  · rw [hact, hspan]

private theorem mtfLBInstance_opt_le (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (n : ℕ) (hn : 1 ≤ n) :
    opt (mtfLBInstance d μ hμ n hn) ≤ (μ : ℝ) + (n : ℝ) := by
  set R := mtfLBInstance d μ hμ n hn
  have hlen : R.length = 4 * n := mtfLBInstance_length d μ hμ n hn
  have hlen' : (mtfLBInstance d μ hμ n hn).length = 4 * n := hlen
  let assign : Fin R.length → Fin (n + 1) := fun idx ↦
    if idx.1 % 2 = 0 then ⟨idx.1 / 4, Nat.lt_succ_of_lt (by omega)⟩
    else ⟨n, Nat.lt_succ_self n⟩
  have hfeas : ∀ (b : Fin (n + 1)) (t : ℝ) (c : Fin d),
      ∑ idx ∈ (activeIndices R t).filter (fun idx ↦ assign idx = b), R[idx].size c ≤ 1 := by
    intro b t c
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.subset_univ _))
      fun idx _ _ ↦ R[idx].size_nonneg c) ?_
    let S := (Finset.univ : Finset (Fin R.length)).filter (fun idx ↦ assign idx = b)
    by_cases hbn : b.1 < n
    · let u₀ : Fin R.length := ⟨4 * b.1, by omega⟩
      let u₁ : Fin R.length := ⟨4 * b.1 + 2, by omega⟩
      have hsub : S ⊆ {u₀, u₁} := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        have hev : idx.1 % 2 = 0 := by
          by_contra hodd; simp only [assign, hodd, ite_false] at has
          have : n = b.1 := congrArg Fin.val has; omega
        simp only [assign, hev, ite_true] at has
        have hq : idx.1 / 4 = b.1 := congrArg Fin.val has
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
        omega
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun idx _ _ ↦ R[idx].size_nonneg c) ?_
      rw [Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
      have hs₀ : (R[4 * b.1]'(by omega)).size c ≤ (1 : ℝ) / 2 := by
        rw [mtf_get_size hμ hn (4 * b.1) (by omega) c]
        simp only [show (4 * b.1) % 2 = 0 by omega, ite_true]
        split_ifs <;> norm_num
      have hs₁ : (R[4 * b.1 + 2]'(by omega)).size c ≤ (1 : ℝ) / 2 := by
        rw [mtf_get_size hμ hn (4 * b.1 + 2) (by omega) c]
        simp only [show (4 * b.1 + 2) % 2 = 0 by omega, ite_true]
        split_ifs <;> norm_num
      change (R[4 * b.1]'(by omega)).size c + (R[4 * b.1 + 2]'(by omega)).size c ≤ 1
      linarith
    · have hbn_eq : b.1 = n := by omega
      have hle_each : ∀ idx ∈ S, R[idx].size c ≤ (1 : ℝ) / (2 * (n : ℝ)) := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        have hodd : idx.1 % 2 ≠ 0 := by
          intro hev; simp only [assign, hev, ite_true] at has
          have hq : idx.1 / 4 = b.1 := congrArg Fin.val has
          have := idx.2; omega
        have hsz := mtf_get_size hμ hn idx.1 idx.2 c
        simp only [hodd, ite_false] at hsz
        rw [show R[idx].size c = (R[idx.1]'idx.2).size c from rfl, hsz]
        split_ifs
        · exact le_rfl
        · positivity
      have hcard : S.card ≤ 2 * n := by
        have hinj : S.card ≤ (Finset.range (2 * n)).card := by
          refine Finset.card_le_card_of_injOn (fun idx : Fin R.length ↦ idx.1 / 2)
            (fun idx _ ↦ by dsimp only; exact Finset.mem_range.mpr (by have := idx.2; omega)) ?_
          intro idx₁ h₁ idx₂ h₂ heq
          dsimp only at heq
          have has1 := (Finset.mem_filter.mp h₁).2
          have has2 := (Finset.mem_filter.mp h₂).2
          have hodd1 : idx₁.1 % 2 = 1 := by
            by_contra hne; have hev : idx₁.1 % 2 = 0 := by omega
            simp only [assign, hev, ite_true] at has1
            have : idx₁.1 / 4 = b.1 := congrArg Fin.val has1; have := idx₁.2; omega
          have hodd2 : idx₂.1 % 2 = 1 := by
            by_contra hne; have hev : idx₂.1 % 2 = 0 := by omega
            simp only [assign, hev, ite_true] at has2
            have : idx₂.1 / 4 = b.1 := congrArg Fin.val has2; have := idx₂.2; omega
          exact Fin.ext (by omega)
        simpa using hinj
      calc ∑ idx ∈ S, R[idx].size c ≤ ∑ _idx ∈ S, (1 : ℝ) / (2 * (n : ℝ)) :=
            Finset.sum_le_sum hle_each
        _ = (S.card : ℝ) * ((1 : ℝ) / (2 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * n : ℕ) : ℝ) * ((1 : ℝ) / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 1 := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            push_cast; field_simp
  let P : Packing R := { numBins := n + 1, assign := assign, feasible := hfeas }
  have hcost_le : P.cost ≤ (μ : ℝ) + (n : ℝ) := by
    rw [Packing.cost_eq_sum_binSpan, Fin.sum_univ_castSucc]
    have hfirst : ∑ b : Fin n, P.binSpan b.castSucc ≤ (n : ℝ) := by
      have hle1 : ∀ b : Fin n, P.binSpan b.castSucc ≤ 1 := by
        intro b
        have hsub : P.binActiveSet b.castSucc ⊆ Set.Ico (0 : ℝ) 1 := by
          intro t ht
          rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
          have hev : idx.1 % 2 = 0 := by
            by_contra hodd
            have : assign idx = ⟨n, Nat.lt_succ_self n⟩ := by simp only [assign, hodd, ite_false]
            have hval : (assign idx).1 = b.1 := congrArg Fin.val hidx_bin
            rw [this] at hval; exact (ne_of_lt b.2) hval.symm
          have harr : (R[idx.1]'idx.2).arrival = 0 := mtf_get_arr hμ hn idx.1 idx.2
          have hdep : (R[idx.1]'idx.2).departure = 1 := by
            rw [mtf_get_dep hμ hn idx.1 idx.2]; simp [hev]
          exact ⟨by simpa [harr] using hidx_int.1, by simpa [hdep] using hidx_int.2⟩
        simpa using packing_binSpan_le_of_subset P b.castSucc zero_le_one hsub
      calc ∑ b : Fin n, P.binSpan b.castSucc ≤ ∑ _b : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ hle1 b
        _ = (n : ℝ) := by simp
    have hlast : P.binSpan (Fin.last n) ≤ (μ : ℝ) := by
      have hsub : P.binActiveSet (Fin.last n) ⊆ Set.Ico (0 : ℝ) (μ : ℝ) := by
        intro t ht
        rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, _, hidx_int⟩
        have harr : (R[idx.1]'idx.2).arrival = 0 := mtf_get_arr hμ hn idx.1 idx.2
        have hdep : ((R[idx.1]'idx.2).departure : ℝ) ≤ (μ : ℝ) := by
          rw [mtf_get_dep hμ hn idx.1 idx.2]
          split_ifs
          · exact_mod_cast hμ
          · exact le_rfl
        exact ⟨by simpa [harr] using hidx_int.1, lt_of_lt_of_le hidx_int.2 hdep⟩
      simpa using packing_binSpan_le_of_subset P (Fin.last n)
        (by exact_mod_cast le_trans zero_le_one hμ) hsub
    linarith
  exact le_trans P.opt_le_cost hcost_le

private theorem mtfLBInstance_cost_ge (d : ℕ) (hd : 1 ≤ d) (μ : ℚ) (hμ : 1 ≤ μ)
    (n : ℕ) (hn : 1 ≤ n) :
    let hsort := (mtfLBInstance_normalized d μ hμ n hn).1.1
    2 * (n : ℝ) * (μ : ℝ) ≤ ((moveToFrontAlg d).packing hsort).cost := by
  set R := mtfLBInstance d μ hμ n hn
  have hsort := (mtfLBInstance_normalized d μ hμ n hn).1.1
  have hlen : R.length = 4 * n := mtfLBInstance_length d μ hμ n hn
  have hlen' : (mtfLBInstance d μ hμ n hn).length = 4 * n := hlen
  let c₀ : Fin d := ⟨0, by omega⟩
  have hdep0 : ∀ (i : ℕ) (hi : i < R.length), (0 : ℚ) < (R[i]'hi).departure := by
    intro i hi
    rw [mtf_get_dep hμ hn i hi]; split_ifs <;> [norm_num; linarith]
  have htrace : ∀ (t : ℕ) (ht : t ≤ 2 * n),
      ((moveToFrontAlg d).trace R (2 * t)).nextBin = t ∧
      ∀ i : ℕ, (hi : i < 2 * t) → (moveToFrontAlg d).binOf R ⟨i, by omega⟩ = i / 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨by simp [(moveToFrontAlg d).trace_zero], fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨hnext_t, hassign_t⟩ := ih (Nat.le_of_succ_le ht)
      have h2t_lt : 2 * t < R.length := by omega
      have h2t1_lt : 2 * t + 1 < R.length := by omega
      have h2t_arr : (R[2 * t]'h2t_lt).arrival = 0 := mtf_get_arr hμ hn (2 * t) h2t_lt
      have h2t1_arr : (R[2 * t + 1]'h2t1_lt).arrival = 0 :=
        mtf_get_arr hμ hn (2 * t + 1) h2t1_lt
      -- Step `2*t`: every open bin `b < t` has load `1/2 + 1/(2*n)` in coord `0`.
      have hstep_even : (moveToFrontAlg d).binOf R ⟨2 * t, h2t_lt⟩ = t ∧
          ((moveToFrontAlg d).trace R (2 * t + 1)).nextBin = t + 1 := by
        have hres := anyFit_step_new_bin_of_not_fit (moveToFrontAlg d) hsort h2t_lt
          (fun b hopen ↦ ?_)
        · rwa [hnext_t] at hres
        · rw [h2t_arr, isBinOpenAt_trace_iff_of_assign (moveToFrontAlg d)
            (by omega : 2 * t ≤ R.length) (· / 2) (fun i hi ↦ hassign_t i hi)] at hopen
          rcases hopen with ⟨i₀, hi₀b, _⟩
          have hblt : b < t := by omega
          refine ⟨c₀, ?_⟩
          rw [h2t_arr, binLoadAt_trace_eq_of_assign (moveToFrontAlg d)
            (by omega : 2 * t ≤ R.length) (· / 2) (fun i hi ↦ hassign_t i hi)]
          let u₀ : Fin (2 * t) := ⟨2 * b, by omega⟩
          let u₁ : Fin (2 * t) := ⟨2 * b + 1, by omega⟩
          have hfilt : (Finset.univ : Finset (Fin (2 * t))).filter
              (fun i : Fin (2 * t) ↦ i.1 / 2 = b ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) =
              {u₀, u₁} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, u₀, u₁]
            constructor
            · intro h; omega
            · rintro (h | h) <;> exact ⟨by omega, hdep0 _ (by omega)⟩
          rw [hfilt, Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)]
          have hs₀ : (R[2 * b]'(by omega)).size c₀ = (1 : ℝ) / 2 := by
            rw [mtf_get_size hμ hn (2 * b) (by omega) c₀]; simp [c₀]
          have hs₁ : (R[2 * b + 1]'(by omega)).size c₀ = (1 : ℝ) / (2 * (n : ℝ)) := by
            rw [mtf_get_size hμ hn (2 * b + 1) (by omega) c₀]
            simp [c₀]
          have hs_cur : (R[2 * t]'h2t_lt).size c₀ = (1 : ℝ) / 2 := by
            rw [mtf_get_size hμ hn (2 * t) h2t_lt c₀]; simp [c₀]
          dsimp only [u₀, u₁]
          rw [hs₀, hs₁, hs_cur]
          have hpos_n : (0 : ℝ) < (1 : ℝ) / (2 * (n : ℝ)) := by positivity
          linarith
      have hassign_t1 : ∀ i : ℕ, (hi : i < 2 * t + 1) →
          (moveToFrontAlg d).binOf R ⟨i, by omega⟩ = i / 2 := by
        intro i hi
        by_cases hlt : i < 2 * t
        · exact hassign_t i hlt
        · have heq : i = 2 * t := by omega
          subst heq
          simpa using hstep_even.1
      -- Step `2*t + 1`: bin `t` is at the HEAD of `openList` and fits `R[2*t + 1]`.
      have hhead : ∃ rest, ((moveToFrontAlg d).trace R (2 * t + 1)).openList = t :: rest := by
        rw [(moveToFrontAlg d).trace_openList_succ_eq R ⟨2 * t, h2t_lt⟩, moveToFrontAlg_updateList,
          hstep_even.1]
        exact ⟨_, rfl⟩
      rcases hhead with ⟨rest, hopenL⟩
      have ht_open : isBinOpenAt ((moveToFrontAlg d).trace R (2 * t + 1)).placed 0 t := by
        rw [isBinOpenAt_trace_iff_of_assign (moveToFrontAlg d) (by omega : 2 * t + 1 ≤ R.length)
          (· / 2) (fun i hi ↦ hassign_t1 i hi)]
        exact ⟨⟨2 * t, by omega⟩, by dsimp only; omega, hdep0 _ (by omega)⟩
      have hopenB_head :
          (openBinsBefore ((moveToFrontAlg d).trace R (2 * t + 1)) R[2 * t + 1]).head? =
          some t :=
        openBinsBefore_head?_cons_of_open hopenL (by rwa [h2t1_arr])
      rcases List.head?_eq_some_iff.mp hopenB_head with ⟨tailL, hopenB_eq⟩
      have ht_fit : ∀ c : Fin d,
          binLoadAt ((moveToFrontAlg d).trace R (2 * t + 1)).placed R[2 * t + 1].arrival t c +
            R[2 * t + 1].size c ≤ 1 := by
        intro c
        rw [h2t1_arr, binLoadAt_trace_eq_of_assign (moveToFrontAlg d)
          (by omega : 2 * t + 1 ≤ R.length) (· / 2) (fun i hi ↦ hassign_t1 i hi)]
        have hfilt : (Finset.univ : Finset (Fin (2 * t + 1))).filter
            (fun i : Fin (2 * t + 1) ↦ i.1 / 2 = t ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) =
            {⟨2 * t, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, hdep0 _ (by omega)⟩⟩
        rw [hfilt, Finset.sum_singleton]
        dsimp only
        rw [mtf_get_size hμ hn (2 * t) (by omega) c, mtf_get_size hμ hn (2 * t + 1) h2t1_lt c]
        simp only [show 2 * t % 2 = 0 by omega, show (2 * t + 1) % 2 ≠ 0 by omega,
          ite_true, ite_false]
        split_ifs
        · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hle : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        · norm_num
      have hsel : (moveToFrontAlg d).select
          ((openBinsBefore ((moveToFrontAlg d).trace R (2 * t + 1)) R[2 * t + 1]).map
            (fun x ↦ (x, binLoadAt ((moveToFrontAlg d).trace R (2 * t + 1)).placed
              R[2 * t + 1].arrival x))) R[2 * t + 1].size = some t := by
        rw [hopenB_eq, List.map_cons]
        exact moveToFrontAlg_select_cons_of_fit ht_fit
      have hbin_odd : (moveToFrontAlg d).binOf R ⟨2 * t + 1, h2t1_lt⟩ = t :=
        (moveToFrontAlg d).binOf_eq_step_select_some R ⟨2 * t + 1, h2t1_lt⟩ hsel
      have hnext_odd : ((moveToFrontAlg d).trace R (2 * (t + 1))).nextBin = t + 1 := by
        have hst := (moveToFrontAlg d).trace_succ_of_lt R h2t1_lt
        rw [(moveToFrontAlg d).step_of_select_some _ _ hsel] at hst
        have hstep_nb : ((moveToFrontAlg d).trace R (2 * t + 1 + 1)).nextBin = t + 1 := by
          rw [hst]; exact hstep_even.2
        simpa [show 2 * (t + 1) = 2 * t + 1 + 1 by omega] using hstep_nb
      refine ⟨hnext_odd, fun i hi ↦ ?_⟩
      by_cases hlt : i < 2 * t + 1
      · exact hassign_t1 i hlt
      · have heq : i = 2 * t + 1 := by omega
        subst heq
        simpa [show (2 * t + 1) / 2 = t by omega] using hbin_odd
  obtain ⟨hnext_end, hassign_end⟩ := htrace (2 * n) le_rfl
  have hnum : ((moveToFrontAlg d).packing hsort).numBins = 2 * n := by
    rw [(moveToFrontAlg d).packing_numBins hsort, (moveToFrontAlg d).run_eq_trace, hlen]
    simpa [show 2 * (2 * n) = 4 * n by omega] using hnext_end
  have hcost := packing_cost_ge_of_binSpan_ge ((moveToFrontAlg d).packing hsort) (k := 2 * n)
    (le_of_eq hnum.symm) (c := (μ : ℝ)) fun b hb ↦ ?_
  · have hcast : ((2 * n : ℕ) : ℝ) * (μ : ℝ) = 2 * (n : ℝ) * (μ : ℝ) := by push_cast; ring
    rwa [hcast] at hcost
  · have hsub : Set.Ico (0 : ℝ) (μ : ℝ) ⊆ ((moveToFrontAlg d).packing hsort).binActiveSet b := by
      intro x hx
      refine (((moveToFrontAlg d).packing hsort).mem_binActiveSet_iff b x).mpr
        ⟨⟨2 * b.1 + 1, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        rw [(moveToFrontAlg d).packing_assign_val, hassign_end (2 * b.1 + 1) (by omega)]
        omega
      · have harr : (R[2 * b.1 + 1]'(by omega)).arrival = 0 :=
          mtf_get_arr hμ hn (2 * b.1 + 1) (by omega)
        have hdep : (R[2 * b.1 + 1]'(by omega)).departure = μ := by
          rw [mtf_get_dep hμ hn (2 * b.1 + 1) (by omega)]
          simp
        exact ⟨by change ((R[2 * b.1 + 1]'(by omega)).arrival : ℝ) ≤ x; rw [harr]; simpa using hx.1,
          by change x < ((R[2 * b.1 + 1]'(by omega)).departure : ℝ); rw [hdep]; exact hx.2⟩
    simpa using packing_binSpan_ge_of_subset ((moveToFrontAlg d).packing hsort) b
      (by exact_mod_cast le_trans zero_le_one hμ) hsub

/-- Lower bound `2 * μ ≤ α` for Move To Front (second branch of Theorem 7). -/
theorem thm_lb_mtf_two_mu {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {α : ℝ} (hcomp : IsCompetitiveNormalized (moveToFrontAlg d) μ α) :
    2 * (μ : ℝ) ≤ α := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 2 * (μ : ℝ) - α
  have hδ : 0 < δ := sub_pos.mpr hlt
  rcases exists_nat_gt ((|α| * (μ : ℝ)) / δ) with ⟨n₀, hn₀⟩
  let n : ℕ := max 1 n₀
  have hn1 : 1 ≤ n := le_max_left _ _
  have hR := mtfLBInstance_normalized d μ hμ n hn1
  have hcost := mtfLBInstance_cost_ge d hd μ hμ n hn1
  have hopt := mtfLBInstance_opt_le d μ hμ n hn1
  have hcr := hcomp _ hR
  have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hα0 : 0 ≤ α := by
    have hcost_pos : 0 < 2 * (n : ℝ) * (μ : ℝ) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hopt_nn : 0 ≤ opt (mtfLBInstance d μ hμ n hn1) :=
      le_trans (by rw [span_eq_volume_real]; exact MeasureTheory.measureReal_nonneg)
        (lem_lb_opt_span _)
    by_contra hneg
    have : α * opt (mtfLBInstance d μ hμ n hn1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) hopt_nn
    linarith
  have hineq : 2 * (n : ℝ) * (μ : ℝ) ≤ α * ((μ : ℝ) + (n : ℝ)) :=
    le_trans hcost (le_trans hcr (mul_le_mul_of_nonneg_left hopt hα0))
  have hn_gt : (|α| * (μ : ℝ)) / δ < (n : ℝ) :=
    lt_of_lt_of_le hn₀ (by exact_mod_cast le_max_right 1 n₀)
  have hmul := (div_lt_iff₀ hδ).mp hn_gt
  rw [abs_of_nonneg hα0] at hmul
  dsimp only [δ] at hmul
  nlinarith

/-- Theorem 7 (`thm:lb-mtf`, normalized form): Move To Front has competitive ratio at least
`max (2 * μ) ((μ + 1) * d)` even when restricted to normalized instances. -/
theorem thm_lb_mtf_normalized {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {α : ℝ} (hcomp : IsCompetitiveNormalized (moveToFrontAlg d) μ α) :
    max (2 * (μ : ℝ)) (((μ : ℝ) + 1) * (d : ℝ)) ≤ α :=
  max_le (thm_lb_mtf_two_mu hd hμ hcomp) (thm_lb_anyfit_normalized hd hμ (moveToFrontAlg d) hcomp)

/-- Theorem 7 (`thm:lb-mtf`): the competitive ratio of Move To Front for the MinUsageTime Dynamic
Vector Bin Packing problem is at least `max (2 * μ) ((μ + 1) * d)`. -/
theorem thm_lb_mtf {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {α : ℝ} (hcomp : IsCompetitive (moveToFrontAlg d) μ α) :
    max (2 * (μ : ℝ)) (((μ : ℝ) + 1) * (d : ℝ)) ≤ α :=
  thm_lb_mtf_normalized hd hμ hcomp.toNormalized

/-- Remark 1 (case `d = 1`): for `μ ≥ 1`, `max (2 * μ) ((μ + 1) * 1) = 2 * μ`. -/
theorem remark_mtf_lb_one_dim {μ : ℚ} (hμ : 1 ≤ μ) :
    max (2 * (μ : ℝ)) (((μ : ℝ) + 1) * ((1 : ℕ) : ℝ)) = 2 * (μ : ℝ) := by
  have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  rw [Nat.cast_one, mul_one, max_eq_left]
  linarith

/-- Remark 1 (case `d ≥ 2`): for `μ ≥ 1` and `d ≥ 2`, `max (2 * μ) ((μ + 1) * d) = (μ + 1) * d`. -/
theorem remark_mtf_lb_ge_two {d : ℕ} (hd : 2 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ) :
    max (2 * (μ : ℝ)) (((μ : ℝ) + 1) * (d : ℝ)) = ((μ : ℝ) + 1) * (d : ℝ) := by
  have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [max_eq_right]
  nlinarith

end Papers.arxiv_2304_08648
