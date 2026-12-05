module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.TruncatedSSQV

import Mathlib.Data.Finset.Sort

/-!
# Truncated Spectral Convergence (`truncSSQVOp` to `wholeLineSSQVOp`)

This module proves merge-tag stabilization, ascending eigenvalue convergence, and sign-aligned
Sobolev (`H¹`), `L²`, and uniform (`C⁰`) eigenvector convergence for the truncated operators
`truncSSQVOp α N` as `N → ∞` (`Section 3`, `Theorem 2` of Rimerman and Strawn, *Numerical
Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*, `arXiv:2304.13239`,
`numericalAndrews.tex`), using standard Lean axioms:

1. **`truncMergeTag_eventually_inl` / `truncMergeTag_eventually_inr`**: for every mode index
   `m : ℕ`, the sector tag `truncMergeTag α N ⟨m, hN⟩` eventually stabilizes to the exact same
   even (`inl j`) or odd (`inr k`) mode tag as `ssqvMergeEquiv hα m`.
2. **`tendsto_truncSSQVEigenvalue`**: the `m`-th ascending nonzero eigenvalue of
   `truncSSQVOp α N` converges to `(wholeLineSSQVOp α).sortedEigenvalue m`.
3. **`exists_sign_aligned_tendsto_truncSSQVEigenSobolev` and
   `tendsto_truncSSQVEigenSobolev_canonical`**: any sequence of unit-`L²` Sobolev eigenfunctions of
   `truncSSQVOp α N` for the `m`-th eigenvalue admits signs `ξ N ∈ {1, -1}` such that
   `ξ N • φSeq N` converges to `ssqvEigenSobolev hα m` in `AddCircle.Sobolev 1 1` (`H¹`),
   `Lp ℝ 2 haarAddCircle` (`L²`), and `C(AddCircle 1, ℝ)` (`C⁰`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneTruncConv : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def mergeJMax {α : ℝ} (hα : 0 < α) (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup fun t ↦
    match ssqvMergeEquiv hα t with | Sum.inl j => j + 1 | Sum.inr _ => 0

private def mergeKMax {α : ℝ} (hα : 0 < α) (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup fun t ↦
    match ssqvMergeEquiv hα t with | Sum.inr k => k + 1 | Sum.inl _ => 0

private lemma ssqvMergeEquiv_sublevel_bounds {α : ℝ} (hα : 0 < α) (m : ℕ) :
    mergeJMax hα m ≤ m + 1 ∧ mergeKMax hα m ≤ m + 1 ∧
      (∀ t : Fin (m + 1), match ssqvMergeEquiv hα t.1 with
        | Sum.inl j => j < mergeJMax hα m
        | Sum.inr k => k < mergeKMax hα m) ∧
      (∀ j < mergeJMax hα m, ∃ t : Fin (m + 1), ssqvMergeEquiv hα t.1 = Sum.inl j) ∧
      (∀ k < mergeKMax hα m, ∃ t : Fin (m + 1), ssqvMergeEquiv hα t.1 = Sum.inr k) ∧
      (∀ j : ℕ, mergeJMax hα m ≤ j →
        ∀ t : Fin (m + 1), ssqvEigenvalue hα t.1 < (opEven α).sortedEigenvalue j) ∧
      (∀ k : ℕ, mergeKMax hα m ≤ k →
        ∀ t : Fin (m + 1), ssqvEigenvalue hα t.1 < (opOdd α).sortedEigenvalue k) := by
  have hmono := ssqvEigenvalue_strictMono hα
  have hmonoE := strictMono_sortedEigenvalue_opEven hα
  have hmonoO := strictMono_sortedEigenvalue_opOdd hα
  have hE_le : ∀ {t j₀ : ℕ}, t ≤ m → ssqvMergeEquiv hα t = Sum.inl j₀ → j₀ + 1 ≤ m + 1 :=
    fun {t j₀} ht hEt ↦ by
      let f : Fin (j₀ + 1) → Fin (m + 1) := fun j' ↦
        ⟨(ssqvMergeEquiv hα).symm (Sum.inl j'.1), Nat.lt_succ_of_le (by
          have hle :
              ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inl j'.1)) ≤
                ssqvEigenvalue hα m := by
            rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inl]
            have h1 : (opEven α).sortedEigenvalue j'.1 ≤ (opEven α).sortedEigenvalue j₀ :=
              hmonoE.monotone (Nat.lt_succ_iff.mp j'.2)
            have h2 : (opEven α).sortedEigenvalue j₀ = ssqvEigenvalue hα t := by
              rw [ssqvEigenvalue_def, hEt, Sum.elim_inl]
            exact h1.trans (h2.symm ▸ hmono.monotone ht)
          exact hmono.le_iff_le.mp hle)⟩
      have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <|
        Sum.inl.inj ((ssqvMergeEquiv hα).symm.injective (congrArg Fin.val hab))
      have hcard := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_fin] using hcard
  have hO_le : ∀ {t k₀ : ℕ}, t ≤ m → ssqvMergeEquiv hα t = Sum.inr k₀ → k₀ + 1 ≤ m + 1 :=
    fun {t k₀} ht hEt ↦ by
      let f : Fin (k₀ + 1) → Fin (m + 1) := fun k' ↦
        ⟨(ssqvMergeEquiv hα).symm (Sum.inr k'.1), Nat.lt_succ_of_le (by
          have hle :
              ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inr k'.1)) ≤
                ssqvEigenvalue hα m := by
            rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inr]
            have h1 : (opOdd α).sortedEigenvalue k'.1 ≤ (opOdd α).sortedEigenvalue k₀ :=
              hmonoO.monotone (Nat.lt_succ_iff.mp k'.2)
            have h2 : (opOdd α).sortedEigenvalue k₀ = ssqvEigenvalue hα t := by
              rw [ssqvEigenvalue_def, hEt, Sum.elim_inr]
            exact h1.trans (h2.symm ▸ hmono.monotone ht)
          exact hmono.le_iff_le.mp hle)⟩
      have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <|
        Sum.inr.inj ((ssqvMergeEquiv hα).symm.injective (congrArg Fin.val hab))
      have hcard := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_fin] using hcard
  have hjMax : mergeJMax hα m ≤ m + 1 := by
    refine Finset.sup_le fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    cases hEt : ssqvMergeEquiv hα t with
    | inl j₀ => exact hE_le htm hEt
    | inr _ => exact Nat.zero_le _
  have hkMax : mergeKMax hα m ≤ m + 1 := by
    refine Finset.sup_le fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    cases hEt : ssqvMergeEquiv hα t with
    | inl _ => exact Nat.zero_le _
    | inr k₀ => exact hO_le htm hEt
  have htag_lt : ∀ t : Fin (m + 1), match ssqvMergeEquiv hα t.1 with
      | Sum.inl j => j < mergeJMax hα m | Sum.inr k => k < mergeKMax hα m := fun t ↦ by
    have ht_mem : t.1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr t.2
    cases hEt : ssqvMergeEquiv hα t.1 with
    | inl j =>
      have hle := Finset.le_sup (f := fun s ↦
        match ssqvMergeEquiv hα s with | Sum.inl j => j + 1 | Sum.inr _ => 0) ht_mem
      change (match ssqvMergeEquiv hα t.1 with | Sum.inl j => j + 1 | Sum.inr _ => 0) ≤
        mergeJMax hα m at hle
      rw [hEt] at hle
      exact Nat.lt_of_succ_le hle
    | inr k =>
      have hle := Finset.le_sup (f := fun s ↦
        match ssqvMergeEquiv hα s with | Sum.inr k => k + 1 | Sum.inl _ => 0) ht_mem
      change (match ssqvMergeEquiv hα t.1 with | Sum.inr k => k + 1 | Sum.inl _ => 0) ≤
        mergeKMax hα m at hle
      rw [hEt] at hle
      exact Nat.lt_of_succ_le hle
  have hj_hit : ∀ j < mergeJMax hα m,
      ∃ t : Fin (m + 1), ssqvMergeEquiv hα t.1 = Sum.inl j := fun j hj ↦ by
    obtain ⟨t₀, ht₀_mem, hlt₀⟩ : ∃ t₀ ∈ Finset.range (m + 1),
        j < match ssqvMergeEquiv hα t₀ with | Sum.inl j₀ => j₀ + 1 | Sum.inr _ => 0 := by
      by_contra! hnot
      have hle : mergeJMax hα m ≤ j := Finset.sup_le fun t₀ ht₀ ↦ hnot t₀ ht₀
      omega
    cases hEt₀ : ssqvMergeEquiv hα t₀ with
    | inr _ =>
      rw [hEt₀] at hlt₀
      dsimp only at hlt₀
      omega
    | inl j₀ =>
      rw [hEt₀] at hlt₀
      dsimp only at hlt₀
      have hjj₀ : j ≤ j₀ := Nat.lt_succ_iff.mp hlt₀
      have hle_m :
          ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inl j)) ≤ ssqvEigenvalue hα m := by
        rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inl]
        have h1 : (opEven α).sortedEigenvalue j ≤ (opEven α).sortedEigenvalue j₀ :=
          hmonoE.monotone hjj₀
        have h2 : (opEven α).sortedEigenvalue j₀ = ssqvEigenvalue hα t₀ := by
          rw [ssqvEigenvalue_def, hEt₀, Sum.elim_inl]
        have ht₀m : t₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
        exact h1.trans (h2.symm ▸ hmono.monotone ht₀m)
      have htm : (ssqvMergeEquiv hα).symm (Sum.inl j) < m + 1 :=
        Nat.lt_succ_of_le (hmono.le_iff_le.mp hle_m)
      exact ⟨⟨(ssqvMergeEquiv hα).symm (Sum.inl j), htm⟩,
        (ssqvMergeEquiv hα).apply_symm_apply (Sum.inl j)⟩
  have hk_hit : ∀ k < mergeKMax hα m,
      ∃ t : Fin (m + 1), ssqvMergeEquiv hα t.1 = Sum.inr k := fun k hk ↦ by
    obtain ⟨t₀, ht₀_mem, hlt₀⟩ : ∃ t₀ ∈ Finset.range (m + 1),
        k < match ssqvMergeEquiv hα t₀ with | Sum.inr k₀ => k₀ + 1 | Sum.inl _ => 0 := by
      by_contra! hnot
      have hle : mergeKMax hα m ≤ k := Finset.sup_le fun t₀ ht₀ ↦ hnot t₀ ht₀
      omega
    cases hEt₀ : ssqvMergeEquiv hα t₀ with
    | inl _ =>
      rw [hEt₀] at hlt₀
      dsimp only at hlt₀
      omega
    | inr k₀ =>
      rw [hEt₀] at hlt₀
      dsimp only at hlt₀
      have hkk₀ : k ≤ k₀ := Nat.lt_succ_iff.mp hlt₀
      have hle_m :
          ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inr k)) ≤ ssqvEigenvalue hα m := by
        rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inr]
        have h1 : (opOdd α).sortedEigenvalue k ≤ (opOdd α).sortedEigenvalue k₀ :=
          hmonoO.monotone hkk₀
        have h2 : (opOdd α).sortedEigenvalue k₀ = ssqvEigenvalue hα t₀ := by
          rw [ssqvEigenvalue_def, hEt₀, Sum.elim_inr]
        have ht₀m : t₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
        exact h1.trans (h2.symm ▸ hmono.monotone ht₀m)
      have htm : (ssqvMergeEquiv hα).symm (Sum.inr k) < m + 1 :=
        Nat.lt_succ_of_le (hmono.le_iff_le.mp hle_m)
      exact ⟨⟨(ssqvMergeEquiv hα).symm (Sum.inr k), htm⟩,
        (ssqvMergeEquiv hα).apply_symm_apply (Sum.inr k)⟩
  have hj_gt : ∀ j : ℕ, mergeJMax hα m ≤ j →
      ∀ t : Fin (m + 1), ssqvEigenvalue hα t.1 < (opEven α).sortedEigenvalue j := fun j hj t ↦ by
    have hm_lt : m < (ssqvMergeEquiv hα).symm (Sum.inl j) := by
      by_contra! hle
      have hlt := htag_lt ⟨(ssqvMergeEquiv hα).symm (Sum.inl j), Nat.lt_succ_of_le hle⟩
      rw [(ssqvMergeEquiv hα).apply_symm_apply] at hlt
      dsimp only at hlt
      omega
    have ht_lt : t.1 < (ssqvMergeEquiv hα).symm (Sum.inl j) := lt_of_lt_of_le t.2 hm_lt
    have hval := hmono ht_lt
    have hrhs : ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inl j)) =
        (opEven α).sortedEigenvalue j := by
      rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inl]
    exact hval.trans_eq hrhs
  have hk_gt : ∀ k : ℕ, mergeKMax hα m ≤ k →
      ∀ t : Fin (m + 1), ssqvEigenvalue hα t.1 < (opOdd α).sortedEigenvalue k := fun k hk t ↦ by
    have hm_lt : m < (ssqvMergeEquiv hα).symm (Sum.inr k) := by
      by_contra! hle
      have hlt := htag_lt ⟨(ssqvMergeEquiv hα).symm (Sum.inr k), Nat.lt_succ_of_le hle⟩
      rw [(ssqvMergeEquiv hα).apply_symm_apply] at hlt
      dsimp only at hlt
      omega
    have ht_lt : t.1 < (ssqvMergeEquiv hα).symm (Sum.inr k) := lt_of_lt_of_le t.2 hm_lt
    have hval := hmono ht_lt
    have hrhs : ssqvEigenvalue hα ((ssqvMergeEquiv hα).symm (Sum.inr k)) =
        (opOdd α).sortedEigenvalue k := by
      rw [ssqvEigenvalue_def, (ssqvMergeEquiv hα).apply_symm_apply, Sum.elim_inr]
    exact hval.trans_eq hrhs
  exact ⟨hjMax, hkMax, htag_lt, hj_hit, hk_hit, hj_gt, hk_gt⟩

private lemma strictMono_fin_eq_id {K : ℕ} {σ : Fin K → Fin K} (hσ : StrictMono σ)
    (t : Fin K) : σ t = t := by
  have hle : ∀ s : Fin K, s.1 ≤ (σ s).1 := by
    intro s
    obtain ⟨n, hn⟩ := s
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : σ ⟨n, Nat.lt_of_succ_lt hn⟩ < σ ⟨n + 1, hn⟩ :=
        hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have ih' := ih (Nat.lt_of_succ_lt hn)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih' hlt)
  have hbij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσ.injective
  let e : Fin K ≃ Fin K := Equiv.ofBijective σ hbij
  have hsum : ∑ s : Fin K, (σ s).1 = ∑ s : Fin K, s.1 :=
    e.sum_comp (fun s : Fin K ↦ s.1)
  have hzero : ∑ s : Fin K, ((σ s).1 - s.1) = 0 := by
    have hadd : ∑ s : Fin K, (((σ s).1 - s.1) + s.1) = ∑ s : Fin K, (σ s).1 :=
      Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (hle s)
    rw [Finset.sum_add_distrib, hsum] at hadd
    exact Nat.add_right_cancel (hadd.trans (zero_add _).symm)
  have ht0 := Finset.sum_eq_zero_iff.mp hzero t (Finset.mem_univ t)
  exact Fin.ext (le_antisymm (Nat.sub_eq_zero_iff_le.mp ht0) (hle t))

private lemma truncMergeTag_stabilizes_aux {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ N₀ : ℕ, m + 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : m < 2 * N + 1), N₀ ≤ N →
      (match ssqvMergeEquiv hα m with
        | Sum.inl j => ∃ hj : j < N + 1, truncMergeTag α N ⟨m, hN⟩ = Sum.inl ⟨j, hj⟩
        | Sum.inr k => ∃ hk : k < N, truncMergeTag α N ⟨m, hN⟩ = Sum.inr ⟨k, hk⟩) := by
  obtain ⟨hjMax_le, hkMax_le, htag_lt, hj_hit, hk_hit, hj_gt, hk_gt⟩ :=
    ssqvMergeEquiv_sublevel_bounds hα m
  let lift : ∀ N : ℕ, m + 1 ≤ N → Fin (m + 1) → Fin (N + 1) ⊕ Fin N := fun N _ t ↦
    match ssqvMergeEquiv hα t.1 with
    | Sum.inl j =>
      if hj : j < N + 1 then Sum.inl ⟨j, hj⟩ else Sum.inl ⟨0, Nat.zero_lt_succ N⟩
    | Sum.inr k =>
      if hk : k < N then Sum.inr ⟨k, hk⟩ else Sum.inl ⟨0, Nat.zero_lt_succ N⟩
  have hlift_inl : ∀ (N : ℕ) (hN : m + 1 ≤ N) (t : Fin (m + 1)) {j : ℕ},
      ssqvMergeEquiv hα t.1 = Sum.inl j →
      ∃ hj : j < N + 1, lift N hN t = Sum.inl ⟨j, hj⟩ := fun N hN t {j} hEt ↦ by
    have h1 : j < mergeJMax hα m := by simpa [hEt] using htag_lt t
    have hj : j < N + 1 := by omega
    refine ⟨hj, ?_⟩
    dsimp only [lift]
    rw [hEt]
    exact dite_eq_left hj
  have hlift_inr : ∀ (N : ℕ) (hN : m + 1 ≤ N) (t : Fin (m + 1)) {k : ℕ},
      ssqvMergeEquiv hα t.1 = Sum.inr k →
      ∃ hk : k < N, lift N hN t = Sum.inr ⟨k, hk⟩ := fun N hN t {k} hEt ↦ by
    have h1 : k < mergeKMax hα m := by simpa [hEt] using htag_lt t
    have hk : k < N := by omega
    refine ⟨hk, ?_⟩
    dsimp only [lift]
    rw [hEt]
    exact dite_eq_left hk
  have hlift_val : ∀ (N : ℕ) (hN : m + 1 ≤ N) (t : Fin (m + 1)),
      truncSectorVal α N (lift N hN t) =
        match ssqvMergeEquiv hα t.1 with
        | Sum.inl j => finiteEvenEigenvalue α (N + 1) j
        | Sum.inr k => finiteOddEigenvalue α N k := fun N hN t ↦ by
    cases hEt : ssqvMergeEquiv hα t.1 with
    | inl j =>
      obtain ⟨_, hEq⟩ := hlift_inl N hN t hEt
      rw [hEq, truncSectorVal_def, Sum.elim_inl]
    | inr k =>
      obtain ⟨_, hEq⟩ := hlift_inr N hN t hEt
      rw [hEq, truncSectorVal_def, Sum.elim_inr]
  have htend_lift : ∀ t : Fin (m + 1),
      Tendsto (fun N : ℕ ↦
        if hN : m + 1 ≤ N then truncSectorVal α N (lift N hN t) else 0)
        atTop (𝓝 (ssqvEigenvalue hα t.1)) := fun t ↦ by
    rw [ssqvEigenvalue_def]
    cases hEt : ssqvMergeEquiv hα t.1 with
    | inl j =>
      simp only [Sum.elim_inl]
      have hconv := ((finiteEvenEigenvalue_down_tendsto hα j).2.1).comp
        (tendsto_add_atTop_nat 1)
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      rw [dite_eq_left hN, hlift_val N hN t, hEt]
      rfl
    | inr k =>
      simp only [Sum.elim_inr]
      have hconv := (finiteOddEigenvalue_down_tendsto hα k).2.1
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      rw [dite_eq_left hN, hlift_val N hN t, hEt]
  have hev_mono : ∀ᶠ N : ℕ in atTop,
      ∀ p : Fin (m + 1) × Fin (m + 1), p.1 < p.2 →
        ∀ hN : m + 1 ≤ N,
          truncSectorVal α N (lift N hN p.1) < truncSectorVal α N (lift N hN p.2) := by
    rw [eventually_all]
    intro ⟨s, t⟩
    by_cases hst : s < t
    · have hlt_lim : ssqvEigenvalue hα s.1 < ssqvEigenvalue hα t.1 :=
        ssqvEigenvalue_strictMono hα hst
      filter_upwards [eventually_ge_atTop (m + 1),
        (htend_lift s).eventually_lt (htend_lift t) hlt_lim] with N hN hlt _ hN'
      have h1 : (if h : m + 1 ≤ N then truncSectorVal α N (lift N h s) else 0) =
          truncSectorVal α N (lift N hN' s) := dite_eq_left hN'
      have h2 : (if h : m + 1 ≤ N then truncSectorVal α N (lift N h t) else 0) =
          truncSectorVal α N (lift N hN' t) := dite_eq_left hN'
      rwa [h1, h2] at hlt
    · exact Eventually.of_forall fun _ h ↦ absurd h hst
  have hev_cut : ∀ᶠ N : ℕ in atTop,
      ∀ t : Fin (m + 1), ∀ hN : m + 1 ≤ N,
        truncSectorVal α N (lift N hN t) < (opEven α).sortedEigenvalue (mergeJMax hα m) ∧
          truncSectorVal α N (lift N hN t) < (opOdd α).sortedEigenvalue (mergeKMax hα m) := by
    rw [eventually_all]
    intro t
    have hltE : ssqvEigenvalue hα t.1 < (opEven α).sortedEigenvalue (mergeJMax hα m) :=
      hj_gt (mergeJMax hα m) le_rfl t
    have hltO : ssqvEigenvalue hα t.1 < (opOdd α).sortedEigenvalue (mergeKMax hα m) :=
      hk_gt (mergeKMax hα m) le_rfl t
    filter_upwards [eventually_ge_atTop (m + 1),
      (htend_lift t).eventually_lt tendsto_const_nhds hltE,
      (htend_lift t).eventually_lt tendsto_const_nhds hltO] with N hN hE hO hN'
    have h1 : (if h : m + 1 ≤ N then truncSectorVal α N (lift N h t) else 0) =
        truncSectorVal α N (lift N hN' t) := dite_eq_left hN'
    rw [h1] at hE hO
    exact ⟨hE, hO⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (m + 1)).and (hev_mono.and hev_cut))
  refine ⟨N₀, (hN₀ N₀ le_rfl).1, fun N hN_lt hNN₀ ↦ ?_⟩
  obtain ⟨hmN, hmono_N, hcut_N⟩ := hN₀ N hNN₀
  have houtside : ∀ (t : Fin (m + 1)) (x : Fin (N + 1) ⊕ Fin N),
      x ∉ Set.range (lift N hmN) →
        truncSectorVal α N (lift N hmN t) < truncSectorVal α N x := by
    intro t x hx
    cases x with
    | inl j =>
      have hj_ge : mergeJMax hα m ≤ j.1 := by
        by_contra! hj_lt
        obtain ⟨s, hs⟩ := hj_hit j.1 hj_lt
        obtain ⟨_, hlift_eq⟩ := hlift_inl N hmN s hs
        exact hx ⟨s, hlift_eq.trans (congrArg Sum.inl (Fin.ext rfl))⟩
      have h1 : (opEven α).sortedEigenvalue (mergeJMax hα m) ≤
          (opEven α).sortedEigenvalue j.1 :=
        (strictMono_sortedEigenvalue_opEven hα).monotone hj_ge
      have h2 : (opEven α).sortedEigenvalue j.1 ≤ finiteEvenEigenvalue α (N + 1) j.1 :=
        (finiteEvenEigenvalue_down_tendsto hα j.1).2.2 (N + 1) j.2
      calc truncSectorVal α N (lift N hmN t)
          < (opEven α).sortedEigenvalue (mergeJMax hα m) := (hcut_N t hmN).1
        _ ≤ finiteEvenEigenvalue α (N + 1) j.1 := h1.trans h2
        _ = truncSectorVal α N (Sum.inl j) := by rw [truncSectorVal_def, Sum.elim_inl]
    | inr k =>
      have hk_ge : mergeKMax hα m ≤ k.1 := by
        by_contra! hk_lt
        obtain ⟨s, hs⟩ := hk_hit k.1 hk_lt
        obtain ⟨_, hlift_eq⟩ := hlift_inr N hmN s hs
        exact hx ⟨s, hlift_eq.trans (congrArg Sum.inr (Fin.ext rfl))⟩
      have h1 : (opOdd α).sortedEigenvalue (mergeKMax hα m) ≤
          (opOdd α).sortedEigenvalue k.1 :=
        (strictMono_sortedEigenvalue_opOdd hα).monotone hk_ge
      have h2 : (opOdd α).sortedEigenvalue k.1 ≤ finiteOddEigenvalue α N k.1 :=
        (finiteOddEigenvalue_down_tendsto hα k.1).2.2 N k.2
      calc truncSectorVal α N (lift N hmN t)
          < (opOdd α).sortedEigenvalue (mergeKMax hα m) := (hcut_N t hmN).2
        _ ≤ finiteOddEigenvalue α N k.1 := h1.trans h2
        _ = truncSectorVal α N (Sum.inr k) := by rw [truncSectorVal_def, Sum.elim_inr]
  let tagInv := (truncMergeTag α N).symm
  let g : Fin (m + 1) → Fin (2 * N + 1) := fun t ↦ tagInv (lift N hmN t)
  have hval_g : ∀ t : Fin (m + 1),
      truncSSQVEigenvalue α N (g t) = truncSectorVal α N (lift N hmN t) := fun t ↦ by
    rw [truncSSQVEigenvalue_def]
    simp [g, tagInv]
  have hg_mono : StrictMono g := fun s t hst ↦ by
    have hlt := hmono_N (s, t) hst hmN
    rw [← hval_g s, ← hval_g t] at hlt
    by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · exact absurd ((strictMono_truncSSQVEigenvalue α N hgt).trans hlt) (lt_irrefl _)
  have hg_lt_bound : ∀ t : Fin (m + 1), (g t).1 < m + 1 := by
    let P : Finset (Fin (2 * N + 1)) := Finset.univ.image g
    let L : Finset (Fin (2 * N + 1)) :=
      Finset.univ.filter fun y : Fin (2 * N + 1) ↦ y.1 < m + 1
    have hL_sub : L ⊆ P := by
      intro y hy
      by_contra hyP
      have hy_not : truncMergeTag α N y ∉ Set.range (lift N hmN) := by
        rintro ⟨t, ht⟩
        apply hyP
        rw [Finset.mem_image]
        refine ⟨t, Finset.mem_univ _, ?_⟩
        simp [g, tagInv, ht]
      have hlt_all : ∀ t : Fin (m + 1), g t < y := fun t ↦ by
        have hlt := houtside t (truncMergeTag α N y) hy_not
        rw [← hval_g t, ← truncSSQVEigenvalue_def] at hlt
        by_contra! hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq] at hlt; exact lt_irrefl _ hlt
        · exact absurd ((strictMono_truncSSQVEigenvalue α N hgt).trans hlt) (lt_irrefl _)
      have hP_sub : P ⊆ Finset.Iio y := fun z hz ↦ by
        rw [Finset.mem_image] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact Finset.mem_Iio.mpr (hlt_all t)
      have hP_card : P.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hIio_card : (Finset.Iio y).card = y.1 := Fin.card_Iio y
      have hy_lt : y.1 < m + 1 := (Finset.mem_filter.mp hy).2
      have hcard_le := Finset.card_le_card hP_sub
      omega
    have hL_card : L.card = m + 1 := by
      let emb : Fin (m + 1) ↪ Fin (2 * N + 1) :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      have hL_eq : L = Finset.univ.map emb := by
        ext y
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hy; exact ⟨⟨y.1, hy⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hL_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hP_card : P.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hLP : L = P := Finset.eq_of_subset_of_card_le hL_sub (by rw [hL_card, hP_card])
    intro t
    have htP : g t ∈ P := Finset.mem_image_of_mem g (Finset.mem_univ t)
    rw [← hLP] at htP
    exact (Finset.mem_filter.mp htP).2
  let σ : Fin (m + 1) → Fin (m + 1) := fun t ↦ ⟨(g t).1, hg_lt_bound t⟩
  have hσ_mono : StrictMono σ := fun s t hst ↦ Fin.mk_lt_mk.mpr (hg_mono hst)
  have hm_eq := congrArg Fin.val (strictMono_fin_eq_id hσ_mono ⟨m, Nat.lt_succ_self m⟩)
  have hg_eq : g ⟨m, Nat.lt_succ_self m⟩ = ⟨m, hN_lt⟩ := Fin.ext hm_eq
  have htag_eq : truncMergeTag α N ⟨m, hN_lt⟩ = lift N hmN ⟨m, Nat.lt_succ_self m⟩ := by
    rw [← hg_eq]
    exact (truncMergeTag α N).apply_symm_apply _
  rw [htag_eq]
  cases hEm : ssqvMergeEquiv hα m with
  | inl j =>
    obtain ⟨hj_lt, hlift_eq⟩ := hlift_inl N hmN ⟨m, Nat.lt_succ_self m⟩ hEm
    exact ⟨hj_lt, hlift_eq⟩
  | inr k =>
    obtain ⟨hk_lt, hlift_eq⟩ := hlift_inr N hmN ⟨m, Nat.lt_succ_self m⟩ hEm
    exact ⟨hk_lt, hlift_eq⟩

/-- Eventually in `N`, if the `m`-th merged eigenvalue of `wholeLineSSQVOp α` comes from
`opEven α` at index `j`, then `truncMergeTag α N ⟨m, hN⟩` stabilizes to `Sum.inl ⟨j, hj⟩`. -/
theorem truncMergeTag_eventually_inl {α : ℝ} (hα : 0 < α) {m j : ℕ}
    (hm : ssqvMergeEquiv hα m = Sum.inl j) :
    ∃ N₀ : ℕ, m + 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : m < 2 * N + 1), N₀ ≤ N →
      ∃ hj : j < N + 1, truncMergeTag α N ⟨m, hN⟩ = Sum.inl ⟨j, hj⟩ := by
  obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_stabilizes_aux hα m
  refine ⟨N₀, hN₀, fun N hN hNN₀ ↦ ?_⟩
  have h := hstab N hN hNN₀
  rwa [hm] at h

/-- Eventually in `N`, if the `m`-th merged eigenvalue of `wholeLineSSQVOp α` comes from
`opOdd α` at index `k`, then `truncMergeTag α N ⟨m, hN⟩` stabilizes to `Sum.inr ⟨k, hk⟩`. -/
theorem truncMergeTag_eventually_inr {α : ℝ} (hα : 0 < α) {m k : ℕ}
    (hm : ssqvMergeEquiv hα m = Sum.inr k) :
    ∃ N₀ : ℕ, m + 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : m < 2 * N + 1), N₀ ≤ N →
      ∃ hk : k < N, truncMergeTag α N ⟨m, hN⟩ = Sum.inr ⟨k, hk⟩ := by
  obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_stabilizes_aux hα m
  refine ⟨N₀, hN₀, fun N hN hNN₀ ↦ ?_⟩
  have h := hstab N hN hNN₀
  rwa [hm] at h

/-- **Truncated eigenvalue convergence**: for every `α > 0` and mode `m : ℕ`, the `m`-th
ascending nonzero eigenvalue of `truncSSQVOp α N` converges to
`(wholeLineSSQVOp α).sortedEigenvalue m`. -/
theorem tendsto_truncSSQVEigenvalue {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Tendsto
      (fun N : ℕ ↦ if hN : m < 2 * N + 1 then truncSSQVEigenvalue α N ⟨m, hN⟩ else 0)
      atTop (𝓝 ((wholeLineSSQVOp α).sortedEigenvalue m)) := by
  rw [sortedEigenvalue_wholeLineSSQVOp_eq hα, ssqvEigenvalue_def]
  cases hm : ssqvMergeEquiv hα m with
  | inl j =>
    rw [Sum.elim_inl]
    obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_eventually_inl hα hm
    have ht := ((finiteEvenEigenvalue_down_tendsto hα j).2.1).comp (tendsto_add_atTop_nat 1)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hNN₀
    have hN : m < 2 * N + 1 := by omega
    obtain ⟨hj, htag⟩ := hstab N hN hNN₀
    rw [dite_eq_left hN, truncSSQVEigenvalue_def, truncSectorVal_def, htag, Sum.elim_inl]
    rfl
  | inr k =>
    rw [Sum.elim_inr]
    obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_eventually_inr hα hm
    have ht := (finiteOddEigenvalue_down_tendsto hα k).2.1
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hNN₀
    have hN : m < 2 * N + 1 := by omega
    obtain ⟨hk, htag⟩ := hstab N hN hNN₀
    rw [dite_eq_left hN, truncSSQVEigenvalue_def, truncSectorVal_def, htag, Sum.elim_inr]

private lemma pmap_congr_fun_approx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h; rfl

private lemma wholeLineSSQVOp_apply_evenOdd_symm_approx {α : ℝ}
    {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ (opEven α).domain) (hy : y ∈ (opOdd α).domain) :
    ∃ hw : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈ (wholeLineSSQVOp α).domain,
      wholeLineSSQVOp α ⟨evenOddIsometry.symm (WithLp.toLp 2 (x, y)), hw⟩ =
        evenOddIsometry.symm (WithLp.toLp 2 (opEven α ⟨x, hx⟩, opOdd α ⟨y, hy⟩)) := by
  have hprod : WithLp.toLp 2 (x, y) ∈ (prodDirectOp (opEven α) (opOdd α)).domain :=
    mem_prodDirectOp_domain.mpr ⟨hx, hy⟩
  have hw' : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈
      (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm]
    simpa using hprod
  have hw : evenOddIsometry.symm (WithLp.toLp 2 (x, y)) ∈ (wholeLineSSQVOp α).domain := by
    rw [wholeLineSSQVOp_def]; exact hw'
  refine ⟨hw, ?_⟩
  have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
    (prodDirectOp (opEven α) (opOdd α)) ⟨_, hw'⟩
  have heq : (⟨evenOddIsometry.symm.symm (evenOddIsometry.symm (WithLp.toLp 2 (x, y))),
      (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
        (A := prodDirectOp (opEven α) (opOdd α))).mp hw'⟩ :
      (prodDirectOp (opEven α) (opOdd α)).domain) = ⟨WithLp.toLp 2 (x, y), hprod⟩ :=
    Subtype.ext (by simp)
  rw [heq, prodDirectOp_apply_toLp ⟨x, hx⟩ ⟨y, hy⟩] at huc
  exact (pmap_congr_fun_approx (wholeLineSSQVOp_def α) hw hw').trans huc

private lemma jacobiBEven_quad_bound_approx {α : ℝ} (n : ℕ) :
    α * (n : ℝ) ^ 2 + 2 ≤ jacobiBEven α n := by
  rw [jacobiBEven_apply]

private lemma jacobiBOdd_quad_bound_approx {α : ℝ} (hα : 0 < α) (n : ℕ) :
    α * (n : ℝ) ^ 2 + 2 ≤ jacobiBOdd α n := by
  rw [jacobiBOdd_apply]
  have hsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [mul_le_mul_of_nonneg_left hsq hα.le]

/-- **Sign-aligned eigenfunction convergence (`H¹`, `L²`, `C⁰`)**: given any sequence of unit-`L²`
functions `φSeq N hN : AddCircle.Sobolev 1 1` whose Fourier sequences satisfy
`truncSSQVOp α N (φSeq N hN)^ = truncSSQVEigenvalue α N ⟨m, hN⟩ • (φSeq N hN)^` for
`m < 2N + 1`, there exists a sign sequence `ξ : ℕ → ℝ` (`ξ N ∈ {1, -1}`) such that
`ξ N • φSeq N hN` converges to `ssqvEigenSobolev hα m` in `AddCircle.Sobolev 1 1` (`H¹`),
`Lp ℝ 2 haarAddCircle` (`L²`), and `C(AddCircle 1, ℝ)` (`C⁰`). -/
theorem exists_sign_aligned_tendsto_truncSSQVEigenSobolev {α : ℝ} (hα : 0 < α) (m : ℕ)
    (Nmin : ℕ)
    (φSeq : ∀ N : ℕ, Nmin ≤ N → AddCircle.Sobolev 1 1)
    (hm_lt : ∀ N : ℕ, Nmin ≤ N → m < 2 * N + 1)
    (hnorm : ∀ (N : ℕ) (hN : Nmin ≤ N), ‖AddCircle.Sobolev.toLp 1 1 (φSeq N hN)‖ = 1)
    (heig : ∀ (N : ℕ) (hN : Nmin ≤ N),
      truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN))) =
        (truncSSQVEigenvalue α N ⟨m, hm_lt N hN⟩ : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN))) :
    ∃ ξ : ℕ → ℝ, (∀ N : ℕ, ξ N = 1 ∨ ξ N = -1) ∧
      Tendsto
        (fun N : ℕ ↦ if hN : Nmin ≤ N then ξ N • φSeq N hN else 0)
        atTop (𝓝 (ssqvEigenSobolev hα m)) ∧
      Tendsto
        (fun N : ℕ ↦ AddCircle.Sobolev.toLp 1 1
          (if hN : Nmin ≤ N then ξ N • φSeq N hN else 0))
        atTop (𝓝 (AddCircle.Sobolev.toLp 1 1 (ssqvEigenSobolev hα m))) ∧
      Tendsto
        (fun N : ℕ ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl
          (if hN : Nmin ≤ N then ξ N • φSeq N hN else 0))
        atTop (𝓝 (AddCircle.Sobolev.toContinuousMap 1 le_rfl (ssqvEigenSobolev hα m))) := by
  classical
  have hs_pm : ∀ (N : ℕ) (hN : Nmin ≤ N),
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (s : ℝ) • φSeq N hN = truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ := fun N hN ↦ by
    let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN))
    have hψ_norm : ‖ψ‖ = 1 := by
      dsimp only [ψ]
      rw [fourierSeqCLM.norm_map, ← (AddCircle.Sobolev.equivLpZero 1).norm_map,
        ← AddCircle.Sobolev.toLp_zero 1, AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1),
        hnorm N hN]
    have hψ_herm : ∀ k : ℤ, ψ (-k) = star (ψ k) := fun k ↦ fourierSeqCLM_neg _ k
    rcases truncSSQVOp_hermitian_unit_eigenvector_eq hα N hψ_norm hψ_herm (heig N hN) with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_smul]
      refine AddCircle.Sobolev.ext_coeff fun k ↦ ?_
      have hk := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) h
      simpa [ψ, fourierSeqCLM_apply, truncSSQVEigenSobolev_coeff] using hk
    · refine ⟨-1, Or.inr rfl, ?_⟩
      refine AddCircle.Sobolev.ext_coeff fun k ↦ ?_
      have hk := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) h
      rw [AddCircle.Sobolev.coeff_smul, Complex.real_smul]
      simp only [ψ, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion] at hk
      rw [truncSSQVEigenSobolev_coeff, hk]
      simp only [lp.coeFn_neg, Pi.neg_apply]
      push_cast
      ring
  let sAlign : ℕ → ℝ := fun N ↦ if hN : Nmin ≤ N then (hs_pm N hN).choose else 1
  have hsAlign_pm : ∀ N : ℕ, sAlign N = 1 ∨ sAlign N = -1 := fun N ↦ by
    dsimp only [sAlign]; split_ifs with hN
    · exact (hs_pm N hN).choose_spec.1
    · exact Or.inl rfl
  have hsAlign_eq : ∀ (N : ℕ) (hN : Nmin ≤ N),
      sAlign N • φSeq N hN = truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ := fun N hN ↦ by
    dsimp only [sAlign]
    rw [dite_eq_left hN]
    exact (hs_pm N hN).choose_spec.2
  have hcan : ∃ η : ℕ → ℝ, (∀ N : ℕ, η N = 1 ∨ η N = -1) ∧
      Tendsto
        (fun N : ℕ ↦
          if hN : Nmin ≤ N then η N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0)
        atTop (𝓝 (ssqvEigenSobolev hα m)) := by
    cases hm : ssqvMergeEquiv hα m with
    | inl j =>
      obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_eventually_inl hα hm
      let u := (evenOddIsometry (ssqvEigenbasis hα m)).fst
      obtain ⟨hu_dom, hsnd0, hu_norm, hu_im, hu_eig⟩ :=
        evenOddIsometry_ssqvEigenbasis_inl hα hm
      let vSeq : ∀ M : ℕ, Fin M → ℝ := fun M ↦
        if hjM : j < M then (finiteEvenEigenvector α M ⟨j, hjM⟩).ofLp else 0
      have hv_norm : ∀ M : ℕ, j < M → ‖WithLp.toLp 2 (vSeq M)‖ = 1 := fun M hjM ↦ by
        simp only [vSeq, dite_eq_left hjM, WithLp.toLp_ofLp]
        exact (orthonormal_finiteEvenEigenvector α M).1 ⟨j, hjM⟩
      have hv_eig : ∀ M : ℕ, j < M →
          JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) M *ᵥ vSeq M =
            JacobiOperator.finiteJacobiEigenvalue jacobiAEven (jacobiBEven α) M j • vSeq M :=
        fun M hjM ↦ by
          simp only [vSeq, dite_eq_left hjM]
          simpa only [finiteEvenMat_def, finiteEvenEigenvalue_def] using
            finiteEvenMat_mulVec_eigenvector α M ⟨j, hjM⟩
      have hu_dom' :
          u ∈ (JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).domain := by
        rwa [← opEven_def]
      have hu_eig' :
          JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α) ⟨u, hu_dom'⟩ =
            ((JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).sortedEigenvalue
              j : ℂ) • u := by
        rw [← pmap_congr_fun_approx (opEven_def α) hu_dom hu_dom']
        simpa only [← opEven_def] using hu_eig
      obtain ⟨η₀, hη₀_pm, htend_l2, htend_op⟩ :=
        exists_sign_aligned_tendsto_to_real_eigenvector jacobiAEven_ne_zero abs_jacobiAEven_le
          hα jacobiBEven_quad_bound_approx j vSeq hv_norm hv_eig u hu_dom' hu_norm hu_im
          hu_eig'
      let η : ℕ → ℝ := fun N ↦ η₀ (N + 1)
      have hη_pm : ∀ N : ℕ, η N = 1 ∨ η N = -1 := fun N ↦ hη₀_pm (N + 1)
      refine ⟨η, hη_pm, ?_⟩
      let seq : ℕ → AddCircle.Sobolev 1 1 := fun N ↦
        if hN : Nmin ≤ N then η N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0
      let ψSeq : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun N ↦
        fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (seq N))
      have hψ_dom : ∀ N : ℕ, ψSeq N ∈ (wholeLineSSQVOp α).domain := fun N ↦ by
        dsimp only [ψSeq, seq]
        split_ifs with hN
        · rw [map_smul, map_smul, fourierSeqCLM_truncSSQVEigenSobolev]
          exact (wholeLineSSQVOp α).domain.smul_mem _
            (mem_wholeLineSSQVOp_domain_of_support α N fun _ hk ↦
              truncSSQVEigenvector_support α N ⟨m, hm_lt N hN⟩ hk)
        · simp only [map_zero]; exact (wholeLineSSQVOp α).domain.zero_mem
      have hs_dom : ssqvEigenbasis hα m ∈ (wholeLineSSQVOp α).domain :=
        (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m
      have hs_eq_symm : ssqvEigenbasis hα m = evenOddIsometry.symm (WithLp.toLp 2 (u, 0)) := by
        refine evenOddIsometry.injective ?_
        rw [evenOddIsometry.apply_symm_apply]
        exact WithLp.ofLp_injective 2 (Prod.ext rfl hsnd0)
      have hψ_eq_ev : ∀ᶠ N : ℕ in atTop,
          ψSeq N = evenOddIsometry.symm (WithLp.toLp 2
            ((η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1)), 0)) := by
        filter_upwards [eventually_ge_atTop (max Nmin N₀)] with N hNmax
        have hN : Nmin ≤ N := (le_max_left _ _).trans hNmax
        have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hNmax
        obtain ⟨hj, htag⟩ := hstab N (hm_lt N hN) hNN₀
        dsimp only [ψSeq, seq, η]
        rw [dite_eq_left hN, map_smul, map_smul, fourierSeqCLM_truncSSQVEigenSobolev,
          truncSSQVEigenvector_inl htag]
        refine ((Complex.coe_smul (η₀ (N + 1)) _).symm).trans ?_
        rw [← map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero, vSeq, dite_eq_left hj]
      have hψ_l2 : Tendsto ψSeq atTop (𝓝 (ssqvEigenbasis hα m)) := by
        have ht1 : Tendsto (fun N : ℕ ↦
            ‖(η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1)) - u‖)
            atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp htend_l2).comp (tendsto_add_atTop_nat 1)
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht1
        filter_upwards [hψ_eq_ev] with N hψN
        rw [hψN, hs_eq_symm, ← map_sub, evenOddIsometry.symm.norm_map]
        have hdiff : WithLp.toLp 2
            ((η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1)),
              (0 : lp (fun _ : ℕ ↦ ℂ) 2)) - WithLp.toLp 2 (u, 0) =
            WithLp.toLp 2
              ((η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1)) - u, 0) := by
          apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_sub]
        rw [hdiff, WithLp.norm_toLp_fst]
      have hψ_op : Tendsto (fun N : ℕ ↦ wholeLineSSQVOp α ⟨ψSeq N, hψ_dom N⟩) atTop
          (𝓝 (wholeLineSSQVOp α ⟨ssqvEigenbasis hα m, hs_dom⟩)) := by
        have ht2 : Tendsto (fun N : ℕ ↦
            ‖JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)
                ⟨(η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1)),
                  Submodule.smul_mem _ _
                    (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ _)⟩ -
              ((JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).sortedEigenvalue
                j : ℂ) • u‖) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp htend_op).comp (tendsto_add_atTop_nat 1)
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht2
        filter_upwards [hψ_eq_ev] with N hψN
        let xN : lp (fun _ : ℕ ↦ ℂ) 2 :=
          (η₀ (N + 1) : ℂ) • JacobiOperator.padFinVecToLp (vSeq (N + 1))
        have hxN_dom : xN ∈ (opEven α).domain :=
          (opEven α).domain.smul_mem _ (padFinVecToLp_mem_opEven_domain α (vSeq (N + 1)))
        have hxN_dom' : xN ∈
            (JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).domain := by
          rwa [← opEven_def]
        obtain ⟨hwN, happlyN⟩ := wholeLineSSQVOp_apply_evenOdd_symm_approx hxN_dom
          (opOdd α).domain.zero_mem
        obtain ⟨hws, happlys⟩ := wholeLineSSQVOp_apply_evenOdd_symm_approx hu_dom
          (opOdd α).domain.zero_mem
        have hsubN : (⟨ψSeq N, hψ_dom N⟩ : (wholeLineSSQVOp α).domain) =
            ⟨evenOddIsometry.symm (WithLp.toLp 2 (xN, 0)), hwN⟩ := Subtype.ext hψN
        have hsubs : (⟨ssqvEigenbasis hα m, hs_dom⟩ : (wholeLineSSQVOp α).domain) =
            ⟨evenOddIsometry.symm (WithLp.toLp 2 (u, 0)), hws⟩ := Subtype.ext hs_eq_symm
        rw [hsubN, hsubs, happlyN, happlys, ← map_sub, evenOddIsometry.symm.norm_map]
        have hzO : (opOdd α ⟨0, (opOdd α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
          (opOdd α).map_zero
        rw [hzO]
        have hdiff : WithLp.toLp 2 (opEven α ⟨xN, hxN_dom⟩, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) -
            WithLp.toLp 2 (opEven α ⟨u, hu_dom⟩, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) =
            WithLp.toLp 2 (opEven α ⟨xN, hxN_dom⟩ - opEven α ⟨u, hu_dom⟩, 0) := by
          apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_sub]
        rw [hdiff, WithLp.norm_toLp_fst,
          pmap_congr_fun_approx (opEven_def α) hxN_dom hxN_dom',
          pmap_congr_fun_approx (opEven_def α) hu_dom hu_dom', hu_eig']
      have hsq_tend :
          Tendsto (fun N : ℕ ↦ ‖seq N - ssqvEigenSobolev hα m‖ ^ 2) atTop (𝓝 0) := by
        have hrhs : Tendsto (fun N : ℕ ↦
            ‖ψSeq N - ssqvEigenbasis hα m‖ ^ 2 + (4 * Real.pi ^ 2 / α) *
              (‖ψSeq N - ssqvEigenbasis hα m‖ *
                ‖wholeLineSSQVOp α ⟨ψSeq N, hψ_dom N⟩ -
                  wholeLineSSQVOp α ⟨ssqvEigenbasis hα m, hs_dom⟩‖)) atTop (𝓝 0) := by
          have hl1 := (tendsto_iff_norm_sub_tendsto_zero.mp hψ_l2).pow 2
          have hl2 := tendsto_iff_norm_sub_tendsto_zero.mp hψ_l2
          have hl3 := tendsto_iff_norm_sub_tendsto_zero.mp hψ_op
          simpa using hl1.add (tendsto_const_nhds.mul (hl2.mul hl3))
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs
        exact sobolev_norm_sub_sq_le_wholeLineSSQVOp hα (seq N) (ssqvEigenSobolev hα m)
          (hψ_dom N) hs_dom
          (fun k ↦ by
            dsimp only [ψSeq]; rw [fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion])
          (fun k ↦ ssqvEigenSobolev_coeff hα m k)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      change Tendsto (fun N : ℕ ↦ ‖seq N - ssqvEigenSobolev hα m‖) atTop (𝓝 0)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
    | inr k =>
      obtain ⟨N₀, hN₀, hstab⟩ := truncMergeTag_eventually_inr hα hm
      let v := (evenOddIsometry (ssqvEigenbasis hα m)).snd
      obtain ⟨hv_dom, hfst0, hv_norm1, hv_im, hv_eig⟩ :=
        evenOddIsometry_ssqvEigenbasis_inr hα hm
      let vSeq : ∀ M : ℕ, Fin M → ℝ := fun M ↦
        if hkM : k < M then (finiteOddEigenvector α M ⟨k, hkM⟩).ofLp else 0
      have hv_norm : ∀ M : ℕ, k < M → ‖WithLp.toLp 2 (vSeq M)‖ = 1 := fun M hkM ↦ by
        simp only [vSeq, dite_eq_left hkM, WithLp.toLp_ofLp]
        exact (orthonormal_finiteOddEigenvector α M).1 ⟨k, hkM⟩
      have hv_eig' : ∀ M : ℕ, k < M →
          JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) M *ᵥ vSeq M =
            JacobiOperator.finiteJacobiEigenvalue jacobiAOdd (jacobiBOdd α) M k • vSeq M :=
        fun M hkM ↦ by
          simp only [vSeq, dite_eq_left hkM]
          simpa only [finiteOddMat_def, finiteOddEigenvalue_def] using
            finiteOddMat_mulVec_eigenvector α M ⟨k, hkM⟩
      have hv_dom' :
          v ∈ (JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).domain := by
        rwa [← opOdd_def]
      have hv_eig'' :
          JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α) ⟨v, hv_dom'⟩ =
            ((JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).sortedEigenvalue
              k : ℂ) • v := by
        rw [← pmap_congr_fun_approx (opOdd_def α) hv_dom hv_dom']
        simpa only [← opOdd_def] using hv_eig
      obtain ⟨η, hη_pm, htend_l2, htend_op⟩ :=
        exists_sign_aligned_tendsto_to_real_eigenvector jacobiAOdd_ne_zero abs_jacobiAOdd_le
          hα (jacobiBOdd_quad_bound_approx hα) k vSeq hv_norm hv_eig' v hv_dom' hv_norm1 hv_im
          hv_eig''
      refine ⟨η, hη_pm, ?_⟩
      let seq : ℕ → AddCircle.Sobolev 1 1 := fun N ↦
        if hN : Nmin ≤ N then η N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0
      let ψSeq : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun N ↦
        fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (seq N))
      have hψ_dom : ∀ N : ℕ, ψSeq N ∈ (wholeLineSSQVOp α).domain := fun N ↦ by
        dsimp only [ψSeq, seq]
        split_ifs with hN
        · rw [map_smul, map_smul, fourierSeqCLM_truncSSQVEigenSobolev]
          exact (wholeLineSSQVOp α).domain.smul_mem _
            (mem_wholeLineSSQVOp_domain_of_support α N fun _ hk ↦
              truncSSQVEigenvector_support α N ⟨m, hm_lt N hN⟩ hk)
        · simp only [map_zero]; exact (wholeLineSSQVOp α).domain.zero_mem
      have hs_dom : ssqvEigenbasis hα m ∈ (wholeLineSSQVOp α).domain :=
        (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m
      have hs_eq_symm : ssqvEigenbasis hα m = evenOddIsometry.symm (WithLp.toLp 2 (0, v)) := by
        refine evenOddIsometry.injective ?_
        rw [evenOddIsometry.apply_symm_apply]
        exact WithLp.ofLp_injective 2 (Prod.ext hfst0 rfl)
      have hψ_eq_ev : ∀ᶠ N : ℕ in atTop,
          ψSeq N = evenOddIsometry.symm (WithLp.toLp 2
            (0, (η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N))) := by
        filter_upwards [eventually_ge_atTop (max Nmin N₀)] with N hNmax
        have hN : Nmin ≤ N := (le_max_left _ _).trans hNmax
        have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hNmax
        obtain ⟨hk, htag⟩ := hstab N (hm_lt N hN) hNN₀
        dsimp only [ψSeq, seq]
        rw [dite_eq_left hN, map_smul, map_smul, fourierSeqCLM_truncSSQVEigenSobolev,
          truncSSQVEigenvector_inr htag]
        refine ((Complex.coe_smul (η N) _).symm).trans ?_
        rw [← map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero, vSeq, dite_eq_left hk]
      have hψ_l2 : Tendsto ψSeq atTop (𝓝 (ssqvEigenbasis hα m)) := by
        have ht1 : Tendsto (fun N : ℕ ↦
            ‖(η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N) - v‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htend_l2
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht1
        filter_upwards [hψ_eq_ev] with N hψN
        rw [hψN, hs_eq_symm, ← map_sub, evenOddIsometry.symm.norm_map]
        have hdiff : WithLp.toLp 2
            ((0 : lp (fun _ : ℕ ↦ ℂ) 2), (η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) -
            WithLp.toLp 2 (0, v) =
            WithLp.toLp 2 (0, (η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N) - v) := by
          apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_sub]
        rw [hdiff, WithLp.norm_toLp_snd]
      have hψ_op : Tendsto (fun N : ℕ ↦ wholeLineSSQVOp α ⟨ψSeq N, hψ_dom N⟩) atTop
          (𝓝 (wholeLineSSQVOp α ⟨ssqvEigenbasis hα m, hs_dom⟩)) := by
        have ht2 : Tendsto (fun N : ℕ ↦
            ‖JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)
                ⟨(η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
                  Submodule.smul_mem _ _
                    (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ _)⟩ -
              ((JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).sortedEigenvalue
                k : ℂ) • v‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htend_op
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht2
        filter_upwards [hψ_eq_ev] with N hψN
        let yN : lp (fun _ : ℕ ↦ ℂ) 2 := (η N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)
        have hyN_dom : yN ∈ (opOdd α).domain :=
          (opOdd α).domain.smul_mem _ (padFinVecToLp_mem_opOdd_domain α (vSeq N))
        have hyN_dom' : yN ∈
            (JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).domain := by
          rwa [← opOdd_def]
        obtain ⟨hwN, happlyN⟩ := wholeLineSSQVOp_apply_evenOdd_symm_approx
          (opEven α).domain.zero_mem hyN_dom
        obtain ⟨hws, happlys⟩ := wholeLineSSQVOp_apply_evenOdd_symm_approx
          (opEven α).domain.zero_mem hv_dom
        have hsubN : (⟨ψSeq N, hψ_dom N⟩ : (wholeLineSSQVOp α).domain) =
            ⟨evenOddIsometry.symm (WithLp.toLp 2 (0, yN)), hwN⟩ := Subtype.ext hψN
        have hsubs : (⟨ssqvEigenbasis hα m, hs_dom⟩ : (wholeLineSSQVOp α).domain) =
            ⟨evenOddIsometry.symm (WithLp.toLp 2 (0, v)), hws⟩ := Subtype.ext hs_eq_symm
        rw [hsubN, hsubs, happlyN, happlys, ← map_sub, evenOddIsometry.symm.norm_map]
        have hzE : (opEven α ⟨0, (opEven α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
          (opEven α).map_zero
        rw [hzE]
        have hdiff : WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2), opOdd α ⟨yN, hyN_dom⟩) -
            WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2), opOdd α ⟨v, hv_dom⟩) =
            WithLp.toLp 2 (0, opOdd α ⟨yN, hyN_dom⟩ - opOdd α ⟨v, hv_dom⟩) := by
          apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_sub]
        rw [hdiff, WithLp.norm_toLp_snd,
          pmap_congr_fun_approx (opOdd_def α) hyN_dom hyN_dom',
          pmap_congr_fun_approx (opOdd_def α) hv_dom hv_dom', hv_eig'']
      have hsq_tend :
          Tendsto (fun N : ℕ ↦ ‖seq N - ssqvEigenSobolev hα m‖ ^ 2) atTop (𝓝 0) := by
        have hrhs : Tendsto (fun N : ℕ ↦
            ‖ψSeq N - ssqvEigenbasis hα m‖ ^ 2 + (4 * Real.pi ^ 2 / α) *
              (‖ψSeq N - ssqvEigenbasis hα m‖ *
                ‖wholeLineSSQVOp α ⟨ψSeq N, hψ_dom N⟩ -
                  wholeLineSSQVOp α ⟨ssqvEigenbasis hα m, hs_dom⟩‖)) atTop (𝓝 0) := by
          have hl1 := (tendsto_iff_norm_sub_tendsto_zero.mp hψ_l2).pow 2
          have hl2 := tendsto_iff_norm_sub_tendsto_zero.mp hψ_l2
          have hl3 := tendsto_iff_norm_sub_tendsto_zero.mp hψ_op
          simpa using hl1.add (tendsto_const_nhds.mul (hl2.mul hl3))
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs
        exact sobolev_norm_sub_sq_le_wholeLineSSQVOp hα (seq N) (ssqvEigenSobolev hα m)
          (hψ_dom N) hs_dom
          (fun k ↦ by
            dsimp only [ψSeq]; rw [fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion])
          (fun k ↦ ssqvEigenSobolev_coeff hα m k)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      change Tendsto (fun N : ℕ ↦ ‖seq N - ssqvEigenSobolev hα m‖) atTop (𝓝 0)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨η, hη_pm, htend_H1⟩ := hcan
  let ξ : ℕ → ℝ := fun N ↦ η N * sAlign N
  have hξ_pm : ∀ N : ℕ, ξ N = 1 ∨ ξ N = -1 := fun N ↦ by
    rcases hη_pm N with h1 | h1 <;> rcases hsAlign_pm N with h2 | h2 <;> simp [ξ, h1, h2]
  have hseq_eq : (fun N : ℕ ↦ if hN : Nmin ≤ N then ξ N • φSeq N hN else 0) =
      fun N : ℕ ↦ if hN : Nmin ≤ N then η N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0 :=
    by
    funext N
    by_cases hN : Nmin ≤ N
    · simp only [dite_eq_left hN, ξ, mul_smul, hsAlign_eq N hN]
    · simp only [dite_eq_right hN]
  have htend_ξ :
      Tendsto (fun N : ℕ ↦ if hN : Nmin ≤ N then ξ N • φSeq N hN else 0)
        atTop (𝓝 (ssqvEigenSobolev hα m)) := by
    rw [hseq_eq]
    exact htend_H1
  exact ⟨ξ, hξ_pm, htend_ξ,
    (AddCircle.Sobolev.toLp 1 1).continuous.continuousAt.tendsto.comp htend_ξ,
    (AddCircle.Sobolev.toContinuousMap 1 le_rfl).continuous.continuousAt.tendsto.comp htend_ξ⟩

/-- Specialization of `exists_sign_aligned_tendsto_truncSSQVEigenSobolev` to the canonical
truncated Sobolev eigenfunctions `truncSSQVEigenSobolev hα N ⟨m, hN⟩`. -/
theorem tendsto_truncSSQVEigenSobolev_canonical {α : ℝ} (hα : 0 < α) (m : ℕ) (Nmin : ℕ)
    (hm_lt : ∀ N : ℕ, Nmin ≤ N → m < 2 * N + 1) :
    ∃ ξ : ℕ → ℝ, (∀ N : ℕ, ξ N = 1 ∨ ξ N = -1) ∧
      Tendsto
        (fun N : ℕ ↦
          if hN : Nmin ≤ N then ξ N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0)
        atTop (𝓝 (ssqvEigenSobolev hα m)) ∧
      Tendsto
        (fun N : ℕ ↦ AddCircle.Sobolev.toLp 1 1
          (if hN : Nmin ≤ N then ξ N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0))
        atTop (𝓝 (AddCircle.Sobolev.toLp 1 1 (ssqvEigenSobolev hα m))) ∧
      Tendsto
        (fun N : ℕ ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl
          (if hN : Nmin ≤ N then ξ N • truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩ else 0))
        atTop (𝓝 (AddCircle.Sobolev.toContinuousMap 1 le_rfl (ssqvEigenSobolev hα m))) := by
  refine exists_sign_aligned_tendsto_truncSSQVEigenSobolev hα m Nmin
    (fun N hN ↦ truncSSQVEigenSobolev hα N ⟨m, hm_lt N hN⟩) hm_lt
    (fun N hN ↦ (orthonormal_toLp_truncSSQVEigenSobolev hα N).1 ⟨m, hm_lt N hN⟩)
    (fun N hN ↦ ?_)
  rw [fourierSeqCLM_truncSSQVEigenSobolev]
  exact truncSSQVOp_eigenvector α N ⟨m, hm_lt N hN⟩

end Papers.arxiv_2304_13239
