module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_09940.PoissonLimitBase
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Poisson Process Scaling Limits: Partition and Laplace Approximation Bridges

This module establishes the general interval partition lemmas (`exists_disjoint_Icc_partition`,
`exists_disjoint_Ioo_partition`), independent-trial rectangle Laplace transform convergence
(`tendsto_rect_laplace_of_expected_count`), and simple-rectangle Laplace approximation bridge
(`tendsto_laplace_of_simple_rect_approx`) for Section 4.2 (Theorem 5) of Fontes, Machado, and
Schinazi, *Does genetic diversity help survival?* (`arXiv:2307.09940`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2307_09940.exists_disjoint_Icc_partition`
* `Papers.arxiv_2307_09940.exists_disjoint_Ioo_partition`
* `Papers.arxiv_2307_09940.tendsto_rect_laplace_of_expected_count`
* `Papers.arxiv_2307_09940.tendsto_laplace_of_simple_rect_approx`
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

/-- Partition of `[δ, S]` (`δ < S`) into pairwise disjoint closed subintervals `[w j, z j]`
of width `< r` and `N + 1` closed gap intervals `[u q, v q]` of total length `≤ ε_gap`. -/
theorem exists_disjoint_Icc_partition {δ S r ε_gap : ℝ}
    (hδS : δ < S) (hr : 0 < r) (hε : 0 < ε_gap) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (w z : Fin N → ℝ) (u v : Fin (N + 1) → ℝ),
      (∀ j, δ < w j ∧ w j < z j ∧ z j < S ∧ z j - w j < r) ∧
      Pairwise (Disjoint on fun j ↦ Set.Icc (w j) (z j)) ∧
      (∀ q, δ ≤ u q ∧ u q ≤ v q ∧ v q ≤ S) ∧
      ∑ q, (v q - u q) ≤ ε_gap ∧
      ∀ s ∈ Set.Icc δ S, s ∉ (⋃ j, Set.Icc (w j) (z j)) →
        ∃ q, s ∈ Set.Icc (u q) (v q) := by
  have hlen : 0 < S - δ := sub_pos.mpr hδS
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (div_pos hr hlen)
  let N : ℕ := N0 + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le N0)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let h : ℝ := (S - δ) / N
  have hh_pos : 0 < h := div_pos hlen hNpos
  have hh_lt : h < r := by
    have h1 : 1 / (N : ℝ) < r / (S - δ) := by simpa [N] using hN0
    calc h = (S - δ) * (1 / (N : ℝ)) := by ring
      _ < (S - δ) * (r / (S - δ)) := mul_lt_mul_of_pos_left h1 hlen
      _ = r := mul_div_cancel₀ r hlen.ne'
  let η : ℝ := min (h / 4) (ε_gap / (2 * (N + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_h : η ≤ h / 4 := min_le_left _ _
  have hη_ε : η ≤ ε_gap / (2 * (N + 1)) := min_le_right _ _
  let w : Fin N → ℝ := fun j ↦ δ + (j : ℝ) * h + η
  let z : Fin N → ℝ := fun j ↦ δ + ((j : ℝ) + 1) * h - η
  let u : Fin (N + 1) → ℝ := fun q ↦ max δ (δ + (q.1 : ℝ) * h - η)
  let v : Fin (N + 1) → ℝ := fun q ↦ min S (δ + (q.1 : ℝ) * h + η)
  have hNh : (N : ℝ) * h = S - δ := mul_div_cancel₀ (S - δ) hNpos.ne'
  refine ⟨N, hN1, w, z, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
    have hj1_h : ((j : ℝ) + 1) * h ≤ S - δ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hh_pos.le).trans_eq hNh
    refine ⟨by nlinarith, ?_, by linarith, by linarith⟩
    dsimp only [w, z]; linarith
  · have haux : ∀ {j₁ j₂ : Fin N}, j₁.1 < j₂.1 → Disjoint (Set.Icc (w j₁) (z j₁))
        (Set.Icc (w j₂) (z j₂)) := fun {j₁ j₂} hlt ↦ by
      rw [Set.disjoint_left]
      intro s hs₁ hs₂
      have hmul : ((j₁ : ℝ) + 1) * h ≤ (j₂ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh_pos.le
      have hzw : z j₁ < w j₂ := by dsimp only [z, w]; linarith
      linarith [hs₁.2, hs₂.1]
    intro j₁ j₂ hij
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    exacts [haux hlt, False.elim (hij (Fin.ext heq)), (haux hgt).symm]
  · intro q
    have hq_h_nn : 0 ≤ (q.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg q.1) hh_pos.le
    have hq_h_le : (q.1 : ℝ) * h ≤ S - δ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ q.isLt)
        hh_pos.le).trans_eq hNh
    exact ⟨le_max_left _ _, max_le (le_min hδS.le (by linarith))
      (le_min (by linarith) (by linarith)), min_le_left _ _⟩
  · calc ∑ q : Fin (N + 1), (v q - u q)
        ≤ ∑ _q : Fin (N + 1), (2 * η) := Finset.sum_le_sum fun q _ ↦ by
          linarith [min_le_right S (δ + (q.1 : ℝ) * h + η),
            le_max_right δ (δ + (q.1 : ℝ) * h - η)]
      _ = ((N + 1 : ℕ) : ℝ) * (2 * η) := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * (2 * (ε_gap / (2 * (N + 1)))) := by gcongr
      _ = ε_gap := by
          have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp
  · intro s ⟨hsδ, hsS⟩ hs_not
    have hcell : ∀ k : ℕ, k < N → s ≤ δ + ((k : ℝ) + 1) * h →
        ∃ j : Fin N, δ + (j : ℝ) * h ≤ s ∧ s ≤ δ + ((j : ℝ) + 1) * h := by
      intro k
      induction k with
      | zero => intro hk hle; exact ⟨⟨0, hk⟩, by simpa using hsδ, hle⟩
      | succ k ih =>
        intro hk hle
        by_cases hle' : s ≤ δ + ((k : ℝ) + 1) * h
        · exact ih (Nat.lt_of_succ_lt hk) hle'
        · exact ⟨⟨k + 1, hk⟩, by push_cast; linarith, hle⟩
    obtain ⟨j, hj_lo, hj_hi⟩ := hcell N0 (Nat.lt_succ_self N0) (by
      have hNh' : ((N0 : ℝ) + 1) * h = S - δ := by simpa [N] using hNh
      linarith)
    have hnot_j : s ∉ Set.Icc (w j) (z j) := fun hm ↦ hs_not (Set.mem_iUnion.mpr ⟨j, hm⟩)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_j
    rcases hnot_j with hlt_w | hgt_z
    · refine ⟨j.castSucc, max_le hsδ (by dsimp only [Fin.val_castSucc]; linarith), le_min hsS ?_⟩
      dsimp only [Fin.val_castSucc, w] at hlt_w ⊢; exact hlt_w.le
    · refine ⟨j.succ, max_le hsδ ?_, le_min hsS ?_⟩
      · dsimp only [Fin.val_succ, z] at hgt_z ⊢; push_cast; exact hgt_z.le
      · dsimp only [Fin.val_succ]; push_cast; linarith

/-- Partition of `[y₀, T]` (`y₀ < T`) into pairwise disjoint open subintervals `(a k, b k)` of
width `< r` covering all of `[y₀, T]` except `{T}` and `{a k}`. -/
theorem exists_disjoint_Ioo_partition {y₀ T r : ℝ} (hyT : y₀ < T) (hr : 0 < r) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (a b : Fin M → ℝ),
      (∀ k, y₀ ≤ a k ∧ a k < b k ∧ b k ≤ T ∧ b k - a k < r) ∧
      Pairwise (Disjoint on fun k ↦ Set.Ioo (a k) (b k)) ∧
      ∀ y ∈ Set.Icc y₀ T, y ∉ (⋃ k, Set.Ioo (a k) (b k)) →
        y = T ∨ ∃ k, y = a k := by
  have hlen : 0 < T - y₀ := sub_pos.mpr hyT
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt (div_pos hr hlen)
  let M : ℕ := M0 + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le M0)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let h : ℝ := (T - y₀) / M
  have hh_pos : 0 < h := div_pos hlen hMpos
  have hh_lt : h < r := by
    have h1 : 1 / (M : ℝ) < r / (T - y₀) := by simpa [M] using hM0
    calc h = (T - y₀) * (1 / (M : ℝ)) := by ring
      _ < (T - y₀) * (r / (T - y₀)) := mul_lt_mul_of_pos_left h1 hlen
      _ = r := mul_div_cancel₀ r hlen.ne'
  have hMh : (M : ℝ) * h = T - y₀ := mul_div_cancel₀ (T - y₀) hMpos.ne'
  let a : Fin M → ℝ := fun k ↦ y₀ + (k : ℝ) * h
  let b : Fin M → ℝ := fun k ↦ y₀ + ((k : ℝ) + 1) * h
  refine ⟨M, hM1, a, b, ?_, ?_, ?_⟩
  · intro k
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
    have hk1_h : ((k : ℝ) + 1) * h ≤ T - y₀ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) hh_pos.le).trans_eq hMh
    refine ⟨by nlinarith, ?_, by linarith, by dsimp [a, b]; linarith⟩
    dsimp [a, b]; linarith
  · have haux : ∀ {k₁ k₂ : Fin M}, k₁.1 < k₂.1 → Disjoint (Set.Ioo (a k₁) (b k₁))
        (Set.Ioo (a k₂) (b k₂)) := fun {k₁ k₂} hlt ↦ by
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hmul : ((k₁ : ℝ) + 1) * h ≤ (k₂ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh_pos.le
      have hba : b k₁ ≤ a k₂ := by dsimp [b, a]; linarith
      linarith [hy₁.2, hy₂.1]
    intro k₁ k₂ hik
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    exacts [haux hlt, False.elim (hik (Fin.ext heq)), (haux hgt).symm]
  · intro y ⟨hy0, hyT'⟩ hy_not
    have hcell : ∀ m : ℕ, m < M → y ≤ y₀ + ((m : ℝ) + 1) * h →
        ∃ k : Fin M, y₀ + (k : ℝ) * h ≤ y ∧ y ≤ y₀ + ((k : ℝ) + 1) * h := by
      intro m
      induction m with
      | zero => intro hm hle; exact ⟨⟨0, hm⟩, by simpa using hy0, hle⟩
      | succ m ih =>
        intro hm hle
        by_cases hle' : y ≤ y₀ + ((m : ℝ) + 1) * h
        · exact ih (Nat.lt_of_succ_lt hm) hle'
        · exact ⟨⟨m + 1, hm⟩, by push_cast; linarith, hle⟩
    obtain ⟨k, hk_lo, hk_hi⟩ := hcell M0 (Nat.lt_succ_self M0) (by
      have hMh' : ((M0 : ℝ) + 1) * h = T - y₀ := by simpa [M] using hMh
      linarith)
    have hnot_k : y ∉ Set.Ioo (a k) (b k) := fun hm ↦ hy_not (Set.mem_iUnion.mpr ⟨k, hm⟩)
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot_k
    rcases hnot_k with hle_a | hge_b
    · exact Or.inr ⟨k, le_antisymm hle_a hk_lo⟩
    · have hyb : y = b k := le_antisymm hk_hi hge_b
      by_cases hk1 : k.1 + 1 < M
      · exact Or.inr ⟨⟨k.1 + 1, hk1⟩, by rw [hyb]; dsimp [a, b]; push_cast; ring⟩
      · left
        have hkM : k.1 + 1 = M := by omega
        rw [hyb]; dsimp [b]
        have hkh : ((k.1 : ℝ) + 1) * h = T - y₀ := by
          have : ((k.1 : ℝ) + 1) = (M : ℝ) := by exact_mod_cast hkM
          rw [this, hMh]
        linarith

/-- General Poisson-limit Laplace convergence on disjoint rectangles from independent trials and
expected rectangle count limits. -/
theorem tendsto_rect_laplace_of_expected_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (hwz : ∀ j, w j < z j)
    (hI_disj : Pairwise (Disjoint on fun j ↦ Set.Icc (w j) (z j)))
    {ι : Type*} [Fintype ι]
    {u v : ℝ → ι → ℝ}
    (huv_disj : ∀ᶠ L : ℝ in atTop, Pairwise (Disjoint on fun q : ι ↦ Set.Ioo (u L q) (v L q)))
    {t : Fin m → ι → ℝ} (ht : ∀ j q, 0 ≤ t j q)
    {lam : Fin m → ι → ℝ}
    (hcount_lim : ∀ j q, Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q)}) atTop (𝓝 (lam j q)))
    {ε : ℝ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    (hprob_le : ∀ᶠ L : ℝ in atTop, ∀ ℓ : ℕ,
      ∑ q : ι, P.real {ω | c ℓ ω ∈ Set.Ioo (u L q) (v L q)} ≤ ε L) :
    Tendsto (fun L : ℝ ↦ ∫ ω, Real.exp (- ∑ j : Fin m, ∑ q : ι,
      t j q * ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
        if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0) ∂P)
      atTop
      (𝓝 (Real.exp (- ∑ j : Fin m, ∑ q : ι, (1 - Real.exp (-t j q)) * lam j q))) := by
  classical
  let Zbound : ℝ := ((Finset.univ.sup (fun j : Fin m ↦ Real.toNNReal (z j)) : ℝ≥0) : ℝ)
  have hz_le : ∀ j : Fin m, z j ≤ Zbound := fun j ↦ by
    calc z j = ((Real.toNNReal (z j) : ℝ≥0) : ℝ) :=
          (Real.coe_toNNReal (z j) ((hw j).le.trans (hwz j).le)).symm
      _ ≤ Zbound := NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j : Fin m ↦ Real.toNNReal (z j)) (Finset.mem_univ j))
  let S : ℝ → Finset ℕ := fun L ↦ Finset.range (⌊L * Zbound⌋₊ + 1)
  let F_ind : ℝ → ι → ℕ → Ω → ℝ := fun L q ℓ ω ↦
    if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q) then 1 else 0
  let Y : ℝ → ℕ → Ω → ℝ := fun L ℓ ω ↦
    ∑ j : Fin m, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then
      ∑ q : ι, t j q * F_ind L q ℓ ω else 0
  have hY_nn : ∀ L ℓ ω, 0 ≤ Y L ℓ ω := fun L ℓ ω ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact Finset.sum_nonneg fun q _ ↦
        mul_nonneg (ht j q) (by dsimp [F_ind]; split_ifs <;> norm_num)
    · exact le_rfl
  have hrect_rewrite : ∀ {L : ℝ} (hL : 0 < L) (j : Fin m) (q : ι) (ω : Ω),
      (∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
        F_ind L q ℓ ω) =
      ∑ ℓ ∈ S L, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then F_ind L q ℓ ω else 0 := by
    intro L hL j q ω
    rw [Finset.sum_filter]
    have hcongr_range : (∑ ℓ ∈ Finset.range (⌊L * z j⌋₊ + 1),
          if L * w j ≤ (ℓ : ℝ) then F_ind L q ℓ ω else 0) =
        ∑ ℓ ∈ Finset.range (⌊L * z j⌋₊ + 1),
          if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then F_ind L q ℓ ω else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hℓ
      have hLz : (ℓ : ℝ) ≤ L * z j :=
        ((div_le_iff₀ hL).mp
          ((div_le_iff_le_natFloor hL ((hw j).le.trans (hwz j).le)).mpr hℓ)).trans_eq
          (mul_comm (z j) L)
      by_cases hLw : L * w j ≤ (ℓ : ℝ) <;> simp [hLw, hLz]
    rw [hcongr_range]
    refine Finset.sum_subset (fun ℓ hℓ ↦ ?_) (fun ℓ _ hnmem ↦ ?_)
    · rw [Finset.mem_range] at hℓ ⊢
      exact Nat.lt_of_lt_of_le hℓ
        (Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (hz_le j) hL.le)) 1)
    · simp only [Finset.mem_range, not_lt] at hnmem
      have hlt : L * z j < (ℓ : ℝ) := by
        have := Nat.lt_floor_add_one (L * z j)
        have hcast : ((⌊L * z j⌋₊ + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hnmem
        rw [Nat.cast_add, Nat.cast_one] at hcast
        linarith
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle.2 (not_le.mpr hlt)
  have h1mexp : ∀ {L : ℝ} (hL : 0 < L),
      Pairwise (Disjoint on fun q : ι ↦ Set.Ioo (u L q) (v L q)) →
      ∀ (ℓ : ℕ) (ω : Ω),
        1 - Real.exp (-Y L ℓ ω) =
          ∑ j : Fin m, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then
            ∑ q : ι, (1 - Real.exp (-t j q)) * F_ind L q ℓ ω else 0 := by
    intro L hL hdisj ℓ ω
    by_cases hex_j : ∃ j₀ : Fin m, L * w j₀ ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j₀
    · obtain ⟨j₀, hj₀⟩ := hex_j
      have hj_uniq : ∀ j : Fin m, j ≠ j₀ → ¬(L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j) := by
        intro j hjj₀ hj
        have hmem : (ℓ : ℝ) / L ∈ Set.Icc (w j) (z j) :=
          ⟨(le_div_iff₀ hL).mpr (by linarith [hj.1]), (div_le_iff₀ hL).mpr (by linarith [hj.2])⟩
        have hmem₀ : (ℓ : ℝ) / L ∈ Set.Icc (w j₀) (z j₀) :=
          ⟨(le_div_iff₀ hL).mpr (by linarith [hj₀.1]), (div_le_iff₀ hL).mpr (by linarith [hj₀.2])⟩
        exact Set.disjoint_left.mp (hI_disj hjj₀) hmem hmem₀
      rw [show Y L ℓ ω = ∑ q : ι, t j₀ q * F_ind L q ℓ ω by
        dsimp only [Y]
        rw [Finset.sum_eq_single j₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h
        · intro j _ hjj₀; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj_uniq j hjj₀)
        · intro h; exact absurd (Finset.mem_univ j₀) h]
      rw [show (∑ j : Fin m, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then
            ∑ q : ι, (1 - Real.exp (-t j q)) * F_ind L q ℓ ω else 0) =
          ∑ q : ι, (1 - Real.exp (-t j₀ q)) * F_ind L q ℓ ω by
        rw [Finset.sum_eq_single j₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h
        · intro j _ hjj₀; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj_uniq j hjj₀)
        · intro h; exact absurd (Finset.mem_univ j₀) h]
      by_cases hex_q : ∃ q₀ : ι, ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q₀) (v L q₀)
      · obtain ⟨q₀, hq₀⟩ := hex_q
        have hq_uniq : ∀ q : ι, q ≠ q₀ →
            ¬(ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q)) := fun q hqq₀ hq ↦
          Set.disjoint_left.mp (hdisj hqq₀) hq.2 hq₀.2
        have hF0 : F_ind L q₀ ℓ ω = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hq₀ h
        have hFq : ∀ q : ι, q ≠ q₀ → F_ind L q ℓ ω = 0 := fun q hqq₀ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hq_uniq q hqq₀)
        rw [Finset.sum_eq_single q₀, Finset.sum_eq_single q₀]
        · simp [hF0]
        · intro q _ hqq₀; rw [hFq q hqq₀, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q₀) h
        · intro q _ hqq₀; rw [hFq q hqq₀, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q₀) h
      · push Not at hex_q
        have hFq : ∀ q : ι, F_ind L q ℓ ω = 0 := fun q ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hex_q q h.1)
        simp [hFq]
    · push Not at hex_j
      have hY0 : Y L ℓ ω = 0 := Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (hex_j j h.1))
      have hR0 : (∑ j : Fin m, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then
          ∑ q : ι, (1 - Real.exp (-t j q)) * F_ind L q ℓ ω else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (hex_j j h.1))
      rw [hY0, hR0]; simp
  let p : ℝ → ℕ → ℝ := fun L ℓ ↦ ∫ ω, (1 - Real.exp (-Y L ℓ ω)) ∂P
  have hint_expY : ∀ L ℓ, Integrable (fun ω ↦ Real.exp (-Y L ℓ ω)) P := fun L ℓ ↦
    Integrable.of_bound (Measurable.aestronglyMeasurable (by
      refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
      split_ifs
      · refine Finset.measurable_fun_sum Finset.univ fun q _ ↦ measurable_const.mul ?_
        exact Measurable.ite ((measurableSet_le measurable_const (hG_meas ℓ)).inter
          ((hc_meas ℓ) measurableSet_Ioo)) measurable_const measurable_const
      · exact measurable_const))
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn L ℓ ω)))
  have hprod_eq : ∀ᶠ L : ℝ in atTop,
      (∫ ω, Real.exp (- ∑ j : Fin m, ∑ q : ι,
        t j q * ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
          if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0) ∂P) =
      ∏ ℓ ∈ S L, (1 - p L ℓ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have heq_fn : (fun ω ↦ Real.exp (- ∑ j : Fin m, ∑ q : ι,
          t j q * ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
            if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0)) =
        fun ω ↦ ∏ ℓ ∈ S L, Real.exp (-Y L ℓ ω) := by
      ext ω
      have hsum_ω : (∑ j : Fin m, ∑ q : ι,
            t j q * ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
              F_ind L q ℓ ω) = ∑ ℓ ∈ S L, Y L ℓ ω := by
        simp_rw [hrect_rewrite hL, Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := S L)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      change Real.exp (- ∑ j : Fin m, ∑ q : ι,
        t j q * ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
          F_ind L q ℓ ω) = _
      rw [hsum_ω, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [heq_fn]
    let g : ℕ → ℝ × ℕ → ℝ := fun ℓ x ↦
      Real.exp (- ∑ j : Fin m, if L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j then
        ∑ q : ι, t j q *
          (if ℓ ≤ x.2 ∧ x.1 ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0) else 0)
    have hg_meas : ∀ ℓ : ℕ, Measurable (g ℓ) := fun ℓ ↦ by
      refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
      split_ifs
      · refine Finset.measurable_fun_sum Finset.univ fun q _ ↦ measurable_const.mul ?_
        have hs : MeasurableSet {x : ℝ × ℕ | ℓ ≤ x.2 ∧ x.1 ∈ Set.Ioo (u L q) (v L q)} :=
          (measurableSet_le measurable_const measurable_snd).inter
            (measurable_fst measurableSet_Ioo)
        exact Measurable.ite hs measurable_const measurable_const
      · exact measurable_const
    have hprod_ind : ∫ ω, (∏ ℓ : S L, g ℓ.1 (c ℓ.1 ω, G ℓ.1 ω)) ∂P =
        ∏ ℓ : S L, ∫ ω, g ℓ.1 (c ℓ.1 ω, G ℓ.1 ω) ∂P :=
      (hindep.precomp Subtype.coe_injective).integral_fun_prod_comp
        (fun ℓ ↦ ((hc_meas ℓ.1).prodMk (hG_meas ℓ.1)).aemeasurable)
        (fun (ℓ : S L) ↦ (hg_meas ℓ.1).aestronglyMeasurable)
    have hprod_ind' : ∫ ω, (∏ ℓ : S L, Real.exp (-Y L ℓ.1 ω)) ∂P =
        ∏ ℓ : S L, ∫ ω, Real.exp (-Y L ℓ.1 ω) ∂P := hprod_ind
    simp_rw [← Finset.prod_coe_sort (S L), hprod_ind']
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    dsimp only [p]
    rw [integral_sub (integrable_const 1) (hint_expY L ℓ), integral_const]
    simp
  refine Tendsto.congr' (EventuallyEq.symm hprod_eq) ?_
  have hp_nn : ∀ L, ∀ ℓ ∈ S L, 0 ≤ p L ℓ := fun L ℓ _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn L ℓ ω)))
  have hp_le : ∀ᶠ L : ℝ in atTop, ∀ ℓ ∈ S L, p L ℓ ≤ ε L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), huv_disj, hprob_le] with L hL hdisj hpr ℓ _
    have hpt : ∀ ω, 1 - Real.exp (-Y L ℓ ω) ≤
        ∑ q : ι, if c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0 := by
      intro ω
      rw [h1mexp hL hdisj ℓ ω]
      by_cases hex_j : ∃ j₀ : Fin m, L * w j₀ ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j₀
      · obtain ⟨j₀, hj₀⟩ := hex_j
        have hj_uniq : ∀ j : Fin m, j ≠ j₀ → ¬(L * w j ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z j) := by
          intro j hjj₀ hj
          have hmem : (ℓ : ℝ) / L ∈ Set.Icc (w j) (z j) :=
            ⟨(le_div_iff₀ hL).mpr (by linarith [hj.1]), (div_le_iff₀ hL).mpr (by linarith [hj.2])⟩
          have hmem₀ : (ℓ : ℝ) / L ∈ Set.Icc (w j₀) (z j₀) :=
            ⟨(le_div_iff₀ hL).mpr (by linarith [hj₀.1]), (div_le_iff₀ hL).mpr (by linarith [hj₀.2])⟩
          exact Set.disjoint_left.mp (hI_disj hjj₀) hmem hmem₀
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have h1 : 1 - Real.exp (-t j₀ q) ≤ 1 := by linarith [Real.exp_pos (-t j₀ q)]
          by_cases hc : c ℓ ω ∈ Set.Ioo (u L q) (v L q)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
            by_cases hG : ℓ ≤ G ℓ ω
            · simp only [F_ind, hG, hc, and_self, ↓reduceIte, mul_one]
              exact h1
            · simp [F_ind, hG]
          · dsimp only [F_ind]
            rw [Set.mem_Ioo] at hc
            simp [hc]
        · intro j _ hjj₀; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj_uniq j hjj₀)
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · push Not at hex_j
        rw [Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (hex_j j h.1))]
        exact Finset.sum_nonneg fun q _ ↦ by split_ifs <;> norm_num
    have hint_q : ∀ q : ι, Integrable
        (fun ω ↦ if c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0) P := fun q ↦
      Integrable.of_bound (Measurable.aestronglyMeasurable
        (Measurable.ite ((hc_meas ℓ) measurableSet_Ioo) measurable_const measurable_const))
        1 (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
    calc p L ℓ
        ≤ ∫ ω, ∑ q : ι, if c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0 ∂P :=
          integral_mono ((integrable_const 1).sub (hint_expY L ℓ))
            (integrable_finsetSum Finset.univ fun q _ ↦ hint_q q) hpt
      _ = ∑ q : ι, P.real {ω | c ℓ ω ∈ Set.Ioo (u L q) (v L q)} := by
          rw [integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have heq_ind : (fun ω ↦ if c ℓ ω ∈ Set.Ioo (u L q) (v L q) then (1 : ℝ) else 0) =
              (c ℓ ⁻¹' Set.Ioo (u L q) (v L q)).indicator (fun _ ↦ (1 : ℝ)) := by
            ext ω; simp [Set.indicator]
          rw [heq_ind, integral_indicator (hc_meas ℓ measurableSet_Ioo), setIntegral_const,
            smul_eq_mul, mul_one]
          rfl
      _ ≤ ε L := hpr ℓ
  have hsum_lim : Tendsto (fun L : ℝ ↦ ∑ ℓ ∈ S L, p L ℓ) atTop
      (𝓝 (∑ j : Fin m, ∑ q : ι, (1 - Real.exp (-t j q)) * lam j q)) := by
    have hsum_eq : ∀ᶠ L : ℝ in atTop, (∑ ℓ ∈ S L, p L ℓ) =
        ∑ j : Fin m, ∑ q : ι, (1 - Real.exp (-t j q)) *
          ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
            P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q)} := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), huv_disj] with L hL hdisj
      dsimp only [p]
      have hint_p : ∀ ℓ ∈ S L, Integrable (fun ω ↦ 1 - Real.exp (-Y L ℓ ω)) P :=
        fun ℓ _ ↦ (integrable_const 1).sub (hint_expY L ℓ)
      rw [← integral_finsetSum (S L) hint_p]
      have hpt_sum : (fun ω ↦ ∑ ℓ ∈ S L, (1 - Real.exp (-Y L ℓ ω))) =
          fun ω ↦ ∑ j : Fin m, ∑ q : ι, (1 - Real.exp (-t j q)) *
            ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
              F_ind L q ℓ ω := by
        ext ω
        simp_rw [h1mexp hL hdisj, hrect_rewrite hL, Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := S L)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hpt_sum]
      have hint_F : ∀ ℓ : ℕ, ∀ q : ι, Integrable (fun ω ↦ F_ind L q ℓ ω) P := fun ℓ q ↦
        Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
          ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo))
          measurable_const measurable_const))
          1 (ae_of_all _ fun ω ↦ by dsimp [F_ind]; split_ifs <;> norm_num)
      have hint_sum_F : ∀ j : Fin m, ∀ q : ι,
          Integrable (fun ω ↦ ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter
            (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)), F_ind L q ℓ ω) P := fun j q ↦
        integrable_finsetSum _ fun ℓ _ ↦ hint_F ℓ q
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ (hint_sum_F j q).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun q _ ↦ (hint_sum_F j q).const_mul _]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum _ fun ℓ _ ↦ hint_F ℓ q]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have heq_ind : (fun ω ↦ F_ind L q ℓ ω) =
          ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo (u L q) (v L q)).indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext ω
        dsimp only [F_ind]
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      have hset_eq : ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo (u L q) (v L q)) =
          {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L q) (v L q)} := by
        ext ω; rfl
      rw [heq_ind, integral_indicator
        ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo)),
        setIntegral_const, smul_eq_mul, mul_one, hset_eq]
    refine Tendsto.congr' (EventuallyEq.symm hsum_eq) ?_
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun q _ ↦ tendsto_const_nhds.mul (hcount_lim j q)
  exact tendsto_prod_one_sub_eq_exp_neg hp_nn hp_le hε_lim hsum_lim

private lemma abs_exp_neg_sub_exp_neg_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := fun u v hu huv ↦ by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]
    rw [hfac]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 b a hb hba

/-- Laplace functional convergence of random locally finite measures from simple-rectangle
approximations on compact sets. -/
theorem tendsto_laplace_of_simple_rect_approx
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure X} (hξ : ∀ L, Measurable (ξ L))
    {Λ : Measure X} [IsLocallyFiniteMeasure Λ]
    {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x)
    {K : Set X} (hK : IsCompact K) (hfs : tsupport f ⊆ K)
    {Mf C₀ : ℝ} (hMf1 : 1 ≤ Mf) (hf_le : ∀ x, f x ≤ Mf) (hC₀ : 0 ≤ C₀)
    (happrox : ∀ ε > 0, ∃ (P_cnt : ℕ) (R : Fin P_cnt → Set X) (c_p : Fin P_cnt → ℝ)
      (E_bad : Set X),
      (∀ p, MeasurableSet (R p) ∧ R p ⊆ K ∧ 0 ≤ c_p p ∧ c_p p ≤ Mf) ∧
      Pairwise (Disjoint on R) ∧
      MeasurableSet E_bad ∧ E_bad ⊆ K ∧
      (∀ x ∈ K, x ∉ E_bad →
        |f x - ∑ p, (R p).indicator (fun _ ↦ c_p p) x| ≤ ε) ∧
      Λ.real K ≤ C₀ ∧ Λ.real E_bad ≤ ε ∧
      (∀ᶠ L : ℕ in atTop,
        Integrable (fun ω ↦ (ξ L ω : Measure X).real K) P ∧
        Integrable (fun ω ↦ (ξ L ω : Measure X).real E_bad) P ∧
        (∫ ω, (ξ L ω : Measure X).real K ∂P ≤ C₀) ∧
        (∫ ω, (ξ L ω : Measure X).real E_bad ∂P ≤ ε)) ∧
      Tendsto (fun L : ℕ ↦
        ∫ ω, Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p)) ∂P)
        atTop (𝓝 (Real.exp (- ∑ p, (1 - Real.exp (-c_p p)) * Λ.real (R p))))) :
    Tendsto (fun L : ℕ ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) ∂P) atTop
      (𝓝 (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ))) := by
  classical
  have hMf : 0 < Mf := lt_of_lt_of_le zero_lt_one hMf1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let scale : ℝ := 2 * C₀ + 2 * Mf + 1
  have hscale_pos : 0 < scale := by positivity
  let ε : ℝ := δ / scale
  have hε_pos : 0 < ε := div_pos hδ hscale_pos
  obtain ⟨P_cnt, R, c_p, E_bad, hR, hR_disj, hE_meas, hEK, hfg_pt,
    hΛK, hΛE, hξ_ev, hstep_lim⟩ := happrox ε hε_pos
  let g : X → ℝ := fun x ↦ ∑ p, (R p).indicator (fun _ ↦ c_p p) x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ (hR p).2.2.1) x
  have hg_le : ∀ x, g x ≤ Mf := fun x ↦ by
    by_cases hex : ∃ p₀, x ∈ R p₀
    · obtain ⟨p₀, hp₀⟩ := hex
      have huniq : ∀ p, p ≠ p₀ → x ∉ R p := fun p hpp₀ hp ↦
        Set.disjoint_left.mp (hR_disj hpp₀) hp hp₀
      have hgeq : g x = c_p p₀ := by
        dsimp only [g]
        rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hp₀ _
        · intro p _ hpp₀; exact Set.indicator_of_notMem (huniq p hpp₀) _
        · intro h; exact absurd (Finset.mem_univ p₀) h
      exact hgeq ▸ (hR p₀).2.2.2
    · push Not at hex
      rw [show g x = 0 from Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (hex p) _]
      exact hMf.le
  have hg_out : ∀ x, x ∉ K → g x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (fun hp ↦ hx ((hR p).2.1 hp)) _
  have hf_out : ∀ x, x ∉ K → f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hfs hm))
  have hint_g_of_fin : ∀ (ν : Measure X), ν K < ∞ → Integrable g ν := fun ν hνK ↦ by
    have hg_meas : Measurable g :=
      Finset.measurable_fun_sum Finset.univ fun p _ ↦ measurable_const.indicator (hR p).1
    refine (integrableOn_iff_integrable_of_support_subset (fun x hx ↦ by
      by_contra hxK; exact hx (hg_out x hxK))).mp ?_
    exact IntegrableOn.of_bound hνK hg_meas.aestronglyMeasurable Mf
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le x)
  have hdiff_le_of_fin : ∀ (ν : Measure X), ν K < ∞ →
      ∀ (h₁ h₂ : X → ℝ), Integrable h₁ ν → Integrable h₂ ν →
        (∀ x, x ∉ K → h₁ x = 0) → (∀ x, x ∉ K → h₂ x = 0) →
        (∀ x ∈ K, 0 ≤ h₁ x ∧ h₁ x ≤ Mf) → (∀ x ∈ K, 0 ≤ h₂ x ∧ h₂ x ≤ Mf) →
        (∀ x ∈ K, x ∉ E_bad → |h₁ x - h₂ x| ≤ ε) →
        |∫ x, h₁ x ∂ν - ∫ x, h₂ x ∂ν| ≤ ε * ν.real K + Mf * ν.real E_bad := by
    intro ν hνK h₁ h₂ hh₁ hh₂ h1out h2out h1K h2K h12
    have hE_fin : ν E_bad < ∞ := (measure_mono hEK).trans_lt hνK
    have hint_K_ind : Integrable (K.indicator (fun _ ↦ ε)) ν :=
      IntegrableOn.integrable_indicator (integrableOn_const hνK.ne) hK.measurableSet
    have hint_E_ind : Integrable (fun x ↦ Mf * E_bad.indicator (fun _ ↦ (1 : ℝ)) x) ν :=
      (IntegrableOn.integrable_indicator (integrableOn_const hE_fin.ne) hE_meas).const_mul Mf
    have hint_bound : Integrable
        (fun x ↦ K.indicator (fun _ ↦ ε) x + Mf * E_bad.indicator (fun _ ↦ (1 : ℝ)) x) ν :=
      hint_K_ind.add hint_E_ind
    have hpt_le : ∀ x, |h₁ x - h₂ x| ≤
        K.indicator (fun _ ↦ ε) x + Mf * E_bad.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        by_cases hxE : x ∈ E_bad
        · rw [Set.indicator_of_mem hxE, mul_one]
          have habs := abs_sub_le_of_nonneg_of_le (h1K x hxK).1 (h1K x hxK).2
            (h2K x hxK).1 (h2K x hxK).2
          linarith [hε_pos]
        · rw [Set.indicator_of_notMem hxE, mul_zero, add_zero]
          exact h12 x hxK hxE
      · have hxE : x ∉ E_bad := fun hm ↦ hxK (hEK hm)
        rw [h1out x hxK, h2out x hxK, sub_zero, abs_zero,
          Set.indicator_of_notMem hxK, Set.indicator_of_notMem hxE, mul_zero, add_zero]
    rw [← integral_sub hh₁ hh₂]
    calc |∫ x, (h₁ x - h₂ x) ∂ν|
        ≤ ∫ x, |h₁ x - h₂ x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, (K.indicator (fun _ ↦ ε) x + Mf * E_bad.indicator (fun _ ↦ (1 : ℝ)) x) ∂ν :=
          integral_mono (hh₁.sub hh₂).norm hint_bound hpt_le
      _ = ∫ x, K.indicator (fun _ ↦ ε) x ∂ν +
            ∫ x, Mf * E_bad.indicator (fun _ ↦ (1 : ℝ)) x ∂ν :=
          integral_add hint_K_ind hint_E_ind
      _ = ε * ν.real K + Mf * ν.real E_bad := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm,
            integral_const_mul, integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
            mul_one]
  have hint_g_eval : ∀ (ν : Measure X), ν K < ∞ →
      ∫ x, g x ∂ν = ∑ p, c_p p * ν.real (R p) := fun ν hνK ↦ by
    dsimp only [g]
    rw [integral_finsetSum Finset.univ fun p _ ↦
      IntegrableOn.integrable_indicator
        (integrableOn_const ((measure_mono (hR p).2.1).trans_lt hνK).ne) (hR p).1]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [integral_indicator (hR p).1, setIntegral_const, smul_eq_mul, mul_comm]
  have h1mexp_g_eq : ∀ x, 1 - Real.exp (-g x) =
      ∑ p, (R p).indicator (fun _ ↦ 1 - Real.exp (-c_p p)) x := fun x ↦ by
    by_cases hex : ∃ p₀, x ∈ R p₀
    · obtain ⟨p₀, hp₀⟩ := hex
      have huniq : ∀ p, p ≠ p₀ → x ∉ R p := fun p hpp₀ hp ↦
        Set.disjoint_left.mp (hR_disj hpp₀) hp hp₀
      have hgeq : g x = c_p p₀ := by
        dsimp only [g]
        rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hp₀ _
        · intro p _ hpp₀; exact Set.indicator_of_notMem (huniq p hpp₀) _
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hgeq, Finset.sum_eq_single p₀]
      · exact (Set.indicator_of_mem hp₀ (fun _ ↦ 1 - Real.exp (-c_p p₀))).symm
      · intro p _ hpp₀
        exact Set.indicator_of_notMem (huniq p hpp₀) (fun _ ↦ 1 - Real.exp (-c_p p))
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · push Not at hex
      rw [show g x = 0 from Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (hex p) _,
        neg_zero, Real.exp_zero, sub_self]
      exact (Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (hex p) _).symm
  have hΛ_1mexp_g : ∫ x, (1 - Real.exp (-g x)) ∂Λ =
      ∑ p, (1 - Real.exp (-c_p p)) * Λ.real (R p) := by
    simp_rw [h1mexp_g_eq]
    rw [integral_finsetSum Finset.univ fun p _ ↦
      IntegrableOn.integrable_indicator
        (integrableOn_const ((measure_mono (hR p).2.1).trans_lt hK.measure_lt_top).ne)
        (hR p).1]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [integral_indicator (hR p).1, setIntegral_const, smul_eq_mul, mul_comm]
  have hΛ_err : |Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ) -
      Real.exp (- ∑ p, (1 - Real.exp (-c_p p)) * Λ.real (R p))| ≤ (C₀ + Mf) * ε := by
    rw [← hΛ_1mexp_g]
    have hint_1mf : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ :=
      (by fun_prop : Continuous (fun x ↦ 1 - Real.exp (-f x))).integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp))
    have hint_1mg : Integrable (fun x ↦ 1 - Real.exp (-g x)) Λ := by
      simp_rw [h1mexp_g_eq]
      exact integrable_finsetSum Finset.univ fun p _ ↦
        IntegrableOn.integrable_indicator
          (integrableOn_const ((measure_mono (hR p).2.1).trans_lt hK.measure_lt_top).ne)
          (hR p).1
    have hnn_1mf : 0 ≤ ∫ x, (1 - Real.exp (-f x)) ∂Λ :=
      integral_nonneg fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
    have hnn_1mg : 0 ≤ ∫ x, (1 - Real.exp (-g x)) ∂Λ :=
      integral_nonneg fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_nn x)))
    have hle_diff := hdiff_le_of_fin Λ hK.measure_lt_top
      (fun x ↦ 1 - Real.exp (-f x)) (fun x ↦ 1 - Real.exp (-g x)) hint_1mf hint_1mg
      (fun x hx ↦ by simp [hf_out x hx]) (fun x hx ↦ by simp [hg_out x hx])
      (fun x _ ↦ ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))),
        by linarith [Real.exp_pos (-f x), hMf1]⟩)
      (fun x _ ↦ ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_nn x))),
        by linarith [Real.exp_pos (-g x), hMf1]⟩)
      (fun x hxK hxE ↦ by
        rw [show (1 - Real.exp (-f x)) - (1 - Real.exp (-g x)) =
          Real.exp (-g x) - Real.exp (-f x) by ring]
        exact (abs_exp_neg_sub_exp_neg_le_of_nonneg (hg_nn x) (hf x)).trans
          (by rw [abs_sub_comm]; exact hfg_pt x hxK hxE))
    calc |Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ) -
            Real.exp (- ∫ x, (1 - Real.exp (-g x)) ∂Λ)|
        ≤ |∫ x, (1 - Real.exp (-f x)) ∂Λ - ∫ x, (1 - Real.exp (-g x)) ∂Λ| :=
          abs_exp_neg_sub_exp_neg_le_of_nonneg hnn_1mf hnn_1mg
      _ ≤ ε * Λ.real K + Mf * Λ.real E_bad := hle_diff
      _ ≤ ε * C₀ + Mf * ε := by gcongr
      _ = (C₀ + Mf) * ε := by ring
  filter_upwards [hξ_ev, Metric.tendsto_nhds.mp hstep_lim ε hε_pos] with L
    ⟨hint_K, hint_E, hLK, hLE⟩ hLstep
  rw [Real.dist_eq] at hLstep ⊢
  have hint_exp_f : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X))) P :=
    Integrable.of_bound
      ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp
        (hξ L)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
  have hint_exp_g : Integrable
      (fun ω ↦ Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p))) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (Measurable.neg
      (Finset.measurable_fun_sum Finset.univ fun p _ ↦ measurable_const.mul
        ((Measure.measurable_coe (hR p).1).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (hξ L))).ennreal_toReal))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hR p).2.2.1 measureReal_nonneg)))
  have hξ_err : |∫ ω, Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) ∂P -
      ∫ ω, Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p)) ∂P| ≤
      (C₀ + Mf) * ε := by
    rw [← integral_sub hint_exp_f hint_exp_g]
    calc |∫ ω, (Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) -
            Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p))) ∂P|
        ≤ ∫ ω, |Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) -
            Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p))| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε * (ξ L ω : Measure X).real K + Mf * (ξ L ω : Measure X).real E_bad) ∂P := by
          refine integral_mono (hint_exp_f.sub hint_exp_g).norm
            ((hint_K.const_mul ε).add (hint_E.const_mul Mf)) fun ω ↦ ?_
          have hνK : (ξ L ω : Measure X) K < ∞ := hK.measure_lt_top
          rw [← hint_g_eval (ξ L ω : Measure X) hνK]
          calc |Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) -
                  Real.exp (- ∫ x, g x ∂(ξ L ω : Measure X))|
              ≤ |∫ x, f x ∂(ξ L ω : Measure X) - ∫ x, g x ∂(ξ L ω : Measure X)| :=
                abs_exp_neg_sub_exp_neg_le_of_nonneg (integral_nonneg hf) (integral_nonneg hg_nn)
            _ ≤ ε * (ξ L ω : Measure X).real K + Mf * (ξ L ω : Measure X).real E_bad :=
                hdiff_le_of_fin (ξ L ω : Measure X) hνK f g f.integrable
                  (hint_g_of_fin (ξ L ω : Measure X) hνK) hf_out hg_out
                  (fun x _ ↦ ⟨hf x, hf_le x⟩) (fun x _ ↦ ⟨hg_nn x, hg_le x⟩) hfg_pt
      _ = ε * ∫ ω, (ξ L ω : Measure X).real K ∂P +
            Mf * ∫ ω, (ξ L ω : Measure X).real E_bad ∂P := by
          rw [integral_add (hint_K.const_mul ε) (hint_E.const_mul Mf),
            integral_const_mul, integral_const_mul]
      _ ≤ ε * C₀ + Mf * ε := by gcongr
      _ = (C₀ + Mf) * ε := by ring
  have htri1 := abs_sub_le
    (∫ ω, Real.exp (- ∫ x, f x ∂(ξ L ω : Measure X)) ∂P)
    (∫ ω, Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p)) ∂P)
    (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ))
  have htri2 := abs_sub_le
    (∫ ω, Real.exp (- ∑ p, c_p p * (ξ L ω : Measure X).real (R p)) ∂P)
    (Real.exp (- ∑ p, (1 - Real.exp (-c_p p)) * Λ.real (R p)))
    (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ))
  rw [abs_sub_comm] at hΛ_err
  have hscale_eq : (C₀ + Mf) * ε + (ε + (C₀ + Mf) * ε) = δ := by
    dsimp only [ε, scale]
    field_simp [hscale_pos.ne']
    ring
  linarith

end Papers.arxiv_2307_09940
