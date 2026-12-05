module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Papers.arxiv_2306_15126.PlanarBridgeFlow

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Embedding Theorem for Stacked Bridge Surfaces `Σ^l`

Proves that for every integer $l \ge 2$, the stacked bridge map
`bridgeEmbed l : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is a proper $C^\infty$ embedding
(`isSmoothEmbedding_bridgeEmbed`):

1. **Injectivity (`bridgeEmbed_injective`)**: separates integer height levels
   $z = l - 1 - j$ ($0 \le j < l$) from interior bridge heights $z \in (l - 2 - m, l - 1 - m)$,
   using cosine symmetry and `cellDrop_lt_half` / `cellDrop_gt_half` inside each bridge cell
   $[2m - 1, 2m + 1]$, and monotonicity of `bridgeWave l` on each flat sheet.
2. **Immersion (`isImmersion_bridgeEmbed`)**: shows that at every $(u_0, v) \in \mathbb{R}^2$,
   either the horizontal wave velocity $\partial_u \mathrm{bridgeWave}_l(u_0) \ne 0$ or
   $u_0 = 2m$ ($m < l - 1$), where $\partial_u \mathrm{cellDrop}_m(2m, v) =
   \sqrt{2}\pi \sqrt{v^2 + 1/2} \ne 0$.
3. **Topological embedding (`isClosedEmbedding_bridgeEmbed`, `isSmoothEmbedding_bridgeEmbed`)**:
   proves properness (preimages of bounded sets are compact) to deduce that `bridgeEmbed l` is a
   closed embedding.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Cell height separation and injectivity of `bridgeEmbed l` -/

section BridgeInjectivity

/-- Sum of cell height drops `∑_{m < l - 1} cellDrop m u v`. -/
noncomputable def sumCellDrop (l : ℕ) (u v : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (l - 1), cellDrop m u v

lemma bridgeHeight_eq_sub_sumCellDrop (l : ℕ) (u v : ℝ) :
    bridgeHeight l u v = ((l : ℝ) - 1) - sumCellDrop l u v := rfl

lemma sumCellDrop_eq_of_mem_Icc {l m : ℕ} (hm : m < l - 1) {u v : ℝ}
    (hu1 : 2 * (m : ℝ) - 1 ≤ u) (hu2 : u ≤ 2 * (m : ℝ) + 1) :
    sumCellDrop l u v = (m : ℝ) + cellDrop m u v := by
  dsimp only [sumCellDrop]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (l - 1)) (· < m)]
  have hlt_set : (Finset.range (l - 1)).filter (· < m) = Finset.range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hlt_set]
  have h1 : ∑ k ∈ Finset.range m, cellDrop k u v = (m : ℝ) := by
    have hterm : ∀ k ∈ Finset.range m, cellDrop k u v = 1 := by
      intro k hk
      have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      exact cellDrop_of_ge (by linarith)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hmem : m ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m) := by
    simp only [Finset.mem_filter, Finset.mem_range, not_lt]
    exact ⟨hm, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ k ∈ ((Finset.range (l - 1)).filter (fun k ↦ ¬ k < m)).erase m,
      cellDrop k u v = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ m := (Finset.mem_erase.mp hk).1
    have hge : ¬ k < m := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by
      have : m + 1 ≤ k := by omega
      exact_mod_cast this
    exact cellDrop_of_le (by linarith)
  rw [h1, hrest, add_zero]

lemma sumCellDrop_of_le_neg_one (l : ℕ) {u v : ℝ} (hu : u ≤ -1) :
    sumCellDrop l u v = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact cellDrop_of_le (by linarith)

lemma sumCellDrop_of_ge_top {l : ℕ} (hl : 2 ≤ l) {u v : ℝ} (hu : 2 * (l : ℝ) - 3 ≤ u) :
    sumCellDrop l u v = (l : ℝ) - 1 := by
  have hterm : ∀ m ∈ Finset.range (l - 1), cellDrop m u v = 1 := by
    intro m hm
    have hm_lt : m < l - 1 := Finset.mem_range.mp hm
    have hm_le : (m : ℝ) + 2 ≤ (l : ℝ) := by
      have : m + 2 ≤ l := by omega
      exact_mod_cast this
    exact cellDrop_of_ge (by linarith)
  dsimp only [sumCellDrop]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]

lemma sumCellDrop_mem_Icc {l : ℕ} (hl : 2 ≤ l) (u v : ℝ) :
    sumCellDrop l u v ∈ Icc (0 : ℝ) ((l : ℝ) - 1) := by
  have h0 : 0 ≤ sumCellDrop l u v :=
    Finset.sum_nonneg fun m _ ↦ (cellDrop_mem_Icc m u v).1
  have h1 : sumCellDrop l u v ≤ (l : ℝ) - 1 := by
    have hle : sumCellDrop l u v ≤ ∑ _m ∈ Finset.range (l - 1), (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ (cellDrop_mem_Icc m u v).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hle
    exact hle
  exact ⟨h0, h1⟩

private lemma exists_cell_of_mem_Ioo {l : ℕ} (hl : 2 ≤ l) (u : ℝ)
    (hu1 : -1 < u) (hu2 : u < 2 * (l : ℝ) - 3) :
    ∃ m < l - 1, 2 * (m : ℝ) - 1 ≤ u ∧ u ≤ 2 * (m : ℝ) + 1 := by
  have hpos : 0 ≤ (u + 1) / 2 := by linarith
  set m : ℕ := Nat.floor ((u + 1) / 2)
  have hm_le : (m : ℝ) ≤ (u + 1) / 2 := Nat.floor_le hpos
  have hm_gt : (u + 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_lt : m < l - 1 := by
    have hlt_r : (m : ℝ) < (l : ℝ) - 1 := by linarith
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ l)] at hlt_r
    exact Nat.cast_lt.mp hlt_r
  exact ⟨m, hm_lt, by linarith, by linarith⟩

lemma sumCellDrop_eq_zero_imp {l : ℕ} (hl : 2 ≤ l) {u v : ℝ} (h : sumCellDrop l u v = 0) :
    u ≤ 0 := by
  by_contra hnot
  push Not at hnot
  have hmem0 : 0 ∈ Finset.range (l - 1) := Finset.mem_range.mpr (by omega)
  have h0_eq : cellDrop 0 u v = 0 := by
    have hsum_nonneg : ∀ m ∈ Finset.range (l - 1), 0 ≤ cellDrop m u v :=
      fun m _ ↦ (cellDrop_mem_Icc m u v).1
    exact (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp h 0 hmem0
  have hgt := cellDrop_gt_half (m := 0) (v := v) (by simpa using hnot)
  linarith

lemma sumCellDrop_eq_top_imp {l : ℕ} (hl : 2 ≤ l) {u v : ℝ}
    (h : sumCellDrop l u v = (l : ℝ) - 1) :
    2 * (l : ℝ) - 4 ≤ u := by
  by_contra hnot
  push Not at hnot
  have hmem_last : l - 2 ∈ Finset.range (l - 1) := Finset.mem_range.mpr (by omega)
  have hlast_lt : cellDrop (l - 2) u v < 1 := by
    have hlt := cellDrop_lt_half (m := l - 2) (v := v) (by
      have : (l - 2 : ℕ) + 2 = l := by omega
      have hcast : ((l - 2 : ℕ) : ℝ) + 2 = (l : ℝ) := by exact_mod_cast this
      linarith)
    linarith
  have hsum_lt : sumCellDrop l u v < (l : ℝ) - 1 := by
    have h1 : sumCellDrop l u v =
        cellDrop (l - 2) u v + ∑ m ∈ (Finset.range (l - 1)).erase (l - 2), cellDrop m u v :=
      (Finset.add_sum_erase _ _ hmem_last).symm
    have h2 : ∑ m ∈ (Finset.range (l - 1)).erase (l - 2), cellDrop m u v ≤
        ∑ _m ∈ (Finset.range (l - 1)).erase (l - 2), (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ (cellDrop_mem_Icc m u v).2
    rw [Finset.sum_const, Finset.card_erase_of_mem hmem_last, Finset.card_range,
      nsmul_eq_mul, mul_one] at h2
    have hcard : ((l - 1 - 1 : ℕ) : ℝ) = (l : ℝ) - 2 := by
      have : l - 1 - 1 + 2 = l := by omega
      have hcast : ((l - 1 - 1 : ℕ) : ℝ) + 2 = (l : ℝ) := by exact_mod_cast this
      linarith
    linarith
  linarith

lemma sumCellDrop_eq_nat_imp {l m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < l - 1) {u v : ℝ}
    (h : sumCellDrop l u v = (m : ℝ)) :
    2 * (m : ℝ) - 2 ≤ u ∧ u ≤ 2 * (m : ℝ) := by
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hsplit : sumCellDrop l u v =
      (∑ k ∈ Finset.range m, cellDrop k u v) +
        ∑ k ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m), cellDrop k u v := by
    dsimp only [sumCellDrop]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (l - 1)) (· < m)]
    congr 1
    have hset : (Finset.range (l - 1)).filter (· < m) = Finset.range m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
  have hprev_one : cellDrop (m - 1) u v = 1 := by
    rcases le_or_gt u (2 * (m : ℝ) - 1) with hle | hgt
    · have htail_zero : ∑ k ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m),
          cellDrop k u v = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hge : m ≤ k := Nat.not_lt.mp (Finset.mem_filter.mp hk).2
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        exact cellDrop_of_le (by linarith)
      by_contra hne
      have hlt1 : cellDrop (m - 1) u v < 1 :=
        lt_of_le_of_ne (cellDrop_mem_Icc (m - 1) u v).2 hne
      have hprev_in : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hhead_lt : ∑ k ∈ Finset.range m, cellDrop k u v < (m : ℝ) := by
        rw [← Finset.add_sum_erase _ _ hprev_in]
        have hrest : ∑ k ∈ (Finset.range m).erase (m - 1), cellDrop k u v ≤
            ∑ _k ∈ (Finset.range m).erase (m - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (cellDrop_mem_Icc k u v).2
        rw [Finset.sum_const, Finset.card_erase_of_mem hprev_in, Finset.card_range,
          nsmul_eq_mul, mul_one] at hrest
        linarith
      linarith
    · exact cellDrop_of_ge (by linarith)
  have hcurr_zero : cellDrop m u v = 0 := by
    rcases lt_or_ge u (2 * (m : ℝ) - 1) with hlt | hge
    · exact cellDrop_of_le hlt.le
    · have hhead_eq : ∑ k ∈ Finset.range m, cellDrop k u v = (m : ℝ) := by
        have hterm : ∀ k ∈ Finset.range m, cellDrop k u v = 1 := by
          intro k hk
          have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
          exact cellDrop_of_ge (by linarith)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have htail_zero : ∑ k ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m),
          cellDrop k u v = 0 := by linarith
      have hm_in : m ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_lt]
        exact ⟨hm2, le_rfl⟩
      have hnonneg : ∀ k ∈ (Finset.range (l - 1)).filter (fun k ↦ ¬ k < m),
          0 ≤ cellDrop k u v := fun k _ ↦ (cellDrop_mem_Icc k u v).1
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htail_zero m hm_in
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlt_half := cellDrop_lt_half (m := m - 1) (v := v) (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have hgt_half := cellDrop_gt_half (m := m) (v := v) hgt
    linarith

lemma sumCellDrop_non_int_imp {l : ℕ} (hl : 2 ≤ l) {u v : ℝ}
    (hnon : ∀ j : Fin l, sumCellDrop l u v ≠ (j : ℝ)) :
    ∃ m < l - 1, 2 * (m : ℝ) - 1 < u ∧ u < 2 * (m : ℝ) + 1 ∧
      sumCellDrop l u v = (m : ℝ) + cellDrop m u v := by
  have hu1 : -1 < u := by
    by_contra hle; push Not at hle
    exact hnon ⟨0, by omega⟩ (by simpa using sumCellDrop_of_le_neg_one l hle)
  have hu2 : u < 2 * (l : ℝ) - 3 := by
    by_contra hge; push Not at hge
    have htop := sumCellDrop_of_ge_top hl (v := v) hge
    have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact hnon ⟨l - 1, by omega⟩ (htop.trans hcast.symm)
  obtain ⟨m, hm_lt, hm1, hm2⟩ := exists_cell_of_mem_Ioo hl u hu1 hu2
  have hsum := sumCellDrop_eq_of_mem_Icc hm_lt (v := v) hm1 hm2
  have hu1' : 2 * (m : ℝ) - 1 < u := by
    rcases lt_or_eq_of_le hm1 with hlt | rfl
    · exact hlt
    · exfalso
      rw [cellDrop_of_le le_rfl, add_zero] at hsum
      exact hnon ⟨m, by omega⟩ hsum
  have hu2' : u < 2 * (m : ℝ) + 1 := by
    rcases lt_or_eq_of_le hm2 with hlt | rfl
    · exact hlt
    · exfalso
      rw [cellDrop_of_ge le_rfl] at hsum
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      exact hnon ⟨m + 1, by omega⟩ (hsum.trans hcast.symm)
  exact ⟨m, hm_lt, hu1', hu2', hsum⟩

private lemma cos_add_nat_mul_pi (x : ℝ) (m : ℕ) :
    Real.cos (x + (m : ℝ) * Real.pi) = ((-1 : ℝ) ^ m) * Real.cos x := by
  induction m with
  | zero => simp
  | succ n ihn =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ihn, pow_succ]
    ring

private lemma sin_eq_imp_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h : Real.sin a = Real.sin b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two ha.1 hb.2 hlt]
  · rfl
  · linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two hb.1 ha.2 hgt]

/-- For every `l ≥ 2`, `bridgeEmbed l : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is injective. -/
theorem bridgeEmbed_injective {l : ℕ} (hl : 2 ≤ l) : Function.Injective (bridgeEmbed l) := by
  intro u u' h
  have hv : u 1 = u' 1 := congr_fun h 1
  set v : ℝ := u 1
  have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1 / 2) := by positivity
  have hw : bridgeWave l (u 0) = bridgeWave l (u' 0) := by
    have h0 := congr_fun h 0
    rw [bridgeEmbed_apply_zero, bridgeEmbed_apply_zero, ← hv] at h0
    exact mul_right_cancel₀ hsqrt_pos.ne' h0
  have hs : sumCellDrop l (u 0) v = sumCellDrop l (u' 0) v := by
    have h2 := congr_fun h 2
    rw [bridgeEmbed_apply_two, bridgeEmbed_apply_two, ← hv,
      bridgeHeight_eq_sub_sumCellDrop, bridgeHeight_eq_sub_sumCellDrop] at h2
    linarith
  have hu0 : u 0 = u' 0 := by
    by_cases hint : ∃ j : Fin l, sumCellDrop l (u 0) v = (j : ℝ)
    · obtain ⟨j, hj⟩ := hint
      have hj' : sumCellDrop l (u' 0) v = (j : ℝ) := hs.symm.trans hj
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have h0 : sumCellDrop l (u 0) v = 0 := by simpa [hj0] using hj
        have h0' : sumCellDrop l (u' 0) v = 0 := by simpa [hj0] using hj'
        have hu_le := sumCellDrop_eq_zero_imp hl h0
        have hu'_le := sumCellDrop_eq_zero_imp hl h0'
        exact (bridgeWave_strictAnti_on_Iic_zero hl).injOn hu_le hu'_le hw
      · by_cases hj_top : j.1 = l - 1
        · have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have htop : sumCellDrop l (u 0) v = (l : ℝ) - 1 := by
            rw [hj, hj_top, hcast]
          have htop' : sumCellDrop l (u' 0) v = (l : ℝ) - 1 := by
            rw [hj', hj_top, hcast]
          have hu_ge := sumCellDrop_eq_top_imp hl htop
          have hu'_ge := sumCellDrop_eq_top_imp hl htop'
          have hw_scaled : ((-1 : ℝ) ^ l) * bridgeWave l (u 0) =
              ((-1 : ℝ) ^ l) * bridgeWave l (u' 0) := congr_arg _ hw
          exact (bridgeWave_strictMono_or_anti_right hl).injOn hu_ge hu'_ge hw_scaled
        · have hj_lt : j.1 < l - 1 := by omega
          obtain ⟨hu1, hu2⟩ := sumCellDrop_eq_nat_imp hjpos hj_lt hj
          obtain ⟨hu1', hu2'⟩ := sumCellDrop_eq_nat_imp hjpos hj_lt hj'
          have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
          have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
          have hj_le : (j : ℝ) + 2 ≤ (l : ℝ) := by
            have : j.1 + 2 ≤ l := by omega
            exact_mod_cast this
          rw [bridgeWave_eq_neg_cos hl (by linarith) (by linarith),
            bridgeWave_eq_neg_cos hl (by linarith) (by linarith)] at hw
          have hcos_eq : Real.cos ((Real.pi / 2) * (u 0)) = Real.cos ((Real.pi / 2) * (u' 0)) := by
            linarith
          have hsin_eq : Real.sin ((Real.pi / 2) * (u 0 - (2 * (j : ℝ) - 1))) =
              Real.sin ((Real.pi / 2) * (u' 0 - (2 * (j : ℝ) - 1))) := by
            have h1 : Real.cos ((Real.pi / 2) * (u 0)) =
                ((-1 : ℝ) ^ j.1) * Real.sin ((Real.pi / 2) * (u 0 - (2 * (j : ℝ) - 1))) := by
              have harg : (Real.pi / 2) * (u 0) =
                  ((Real.pi / 2) * (u 0 - (2 * (j : ℝ) - 1)) - Real.pi / 2) +
                    (j : ℝ) * Real.pi := by ring
              rw [harg, cos_add_nat_mul_pi, Real.cos_sub_pi_div_two]
            have h2 : Real.cos ((Real.pi / 2) * (u' 0)) =
                ((-1 : ℝ) ^ j.1) * Real.sin ((Real.pi / 2) * (u' 0 - (2 * (j : ℝ) - 1))) := by
              have harg : (Real.pi / 2) * (u' 0) =
                  ((Real.pi / 2) * (u' 0 - (2 * (j : ℝ) - 1)) - Real.pi / 2) +
                    (j : ℝ) * Real.pi := by ring
              rw [harg, cos_add_nat_mul_pi, Real.cos_sub_pi_div_two]
            rw [h1, h2] at hcos_eq
            have hpow_ne : ((-1 : ℝ) ^ j.1) ≠ 0 := pow_ne_zero _ (by norm_num)
            exact mul_left_cancel₀ hpow_ne hcos_eq
          have hmem1 : (Real.pi / 2) * (u 0 - (2 * (j : ℝ) - 1)) ∈
              Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          have hmem2 : (Real.pi / 2) * (u' 0 - (2 * (j : ℝ) - 1)) ∈
              Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          have harg_eq : (Real.pi / 2) * (u 0 - (2 * (j : ℝ) - 1)) =
              (Real.pi / 2) * (u' 0 - (2 * (j : ℝ) - 1)) :=
            sin_eq_imp_of_mem_Icc hmem1 hmem2 hsin_eq
          have hpi_ne : (Real.pi / 2) ≠ 0 := by positivity
          have hsub_eq := mul_left_cancel₀ hpi_ne harg_eq
          linarith
    · push Not at hint
      obtain ⟨m, hm_lt, hu1, hu2, hsum⟩ := sumCellDrop_non_int_imp hl hint
      have hint' : ∀ j : Fin l, sumCellDrop l (u' 0) v ≠ (j : ℝ) := fun j hj ↦ hint j (hs.trans hj)
      obtain ⟨m', hm'_lt, hu1', hu2', hsum'⟩ := sumCellDrop_non_int_imp hl hint'
      have hm_eq : m = m' := by
        have hc1 := cellDrop_mem_Icc m (u 0) v
        have hc2 := cellDrop_mem_Icc m' (u' 0) v
        have hc1_pos : 0 < cellDrop m (u 0) v := by
          rcases lt_or_eq_of_le hc1.1 with hlt | heq
          · exact hlt
          · exfalso; rw [← heq, add_zero] at hsum; exact hint ⟨m, by omega⟩ hsum
        have hc1_lt : cellDrop m (u 0) v < 1 := by
          rcases lt_or_eq_of_le hc1.2 with hlt | heq
          · exact hlt
          · exfalso
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [heq] at hsum; exact hint ⟨m + 1, by omega⟩ (hsum.trans hcast.symm)
        have hc2_pos : 0 < cellDrop m' (u' 0) v := by
          rcases lt_or_eq_of_le hc2.1 with hlt | heq
          · exact hlt
          · exfalso; rw [← heq, add_zero] at hsum'; exact hint' ⟨m', by omega⟩ hsum'
        have hc2_lt : cellDrop m' (u' 0) v < 1 := by
          rcases lt_or_eq_of_le hc2.2 with hlt | heq
          · exact hlt
          · exfalso
            have hcast : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
            rw [heq] at hsum'; exact hint' ⟨m' + 1, by omega⟩ (hsum'.trans hcast.symm)
        have hlt1 : (m : ℝ) < (m' : ℝ) + 1 := by linarith
        have hlt2 : (m' : ℝ) < (m : ℝ) + 1 := by linarith
        have h1_n : m < m' + 1 := by exact_mod_cast hlt1
        have h2_n : m' < m + 1 := by exact_mod_cast hlt2
        omega
      subst hm_eq
      have hcd_eq : cellDrop m (u 0) v = cellDrop m (u' 0) v := by linarith
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
      have hm_ge0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_le : (m : ℝ) + 2 ≤ (l : ℝ) := by
        have : m + 2 ≤ l := by omega
        exact_mod_cast this
      rw [bridgeWave_eq_neg_cos hl (by linarith) (by linarith),
        bridgeWave_eq_neg_cos hl (by linarith) (by linarith)] at hw
      have hcos_shift : ∀ r : ℝ, Real.cos ((Real.pi / 2) * r) =
          ((-1 : ℝ) ^ m) * Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) := by
        intro r
        have harg : (Real.pi / 2) * r =
            (Real.pi / 2) * (r - 2 * (m : ℝ)) + (m : ℝ) * Real.pi := by ring
        rw [harg, cos_add_nat_mul_pi]
      rw [hcos_shift (u 0), hcos_shift (u' 0)] at hw
      have hpow_ne : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcos_eq : Real.cos ((Real.pi / 2) * (u 0 - 2 * (m : ℝ))) =
          Real.cos ((Real.pi / 2) * (u' 0 - 2 * (m : ℝ))) :=
        mul_left_cancel₀ hpow_ne (by linarith)
      rcases lt_trichotomy (u 0) (2 * (m : ℝ)) with hlt | heq | hgt
      · have hlt' : u' 0 < 2 * (m : ℝ) := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq' | hgt'
          · rw [← heq'] at hcd_eq
            linarith [cellDrop_lt_half (m := m) (v := v) hlt, cellDrop_mid m v]
          · linarith [cellDrop_lt_half (m := m) (v := v) hlt,
              cellDrop_gt_half (m := m) (v := v) hgt']
        have hsin_eq : Real.sin ((Real.pi / 2) * (u 0 - 2 * (m : ℝ)) + Real.pi / 2) =
            Real.sin ((Real.pi / 2) * (u' 0 - 2 * (m : ℝ)) + Real.pi / 2) := by
          rw [Real.sin_add_pi_div_two, Real.sin_add_pi_div_two, hcos_eq]
        have hmem1 : (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) + Real.pi / 2 ∈
            Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hmem2 : (Real.pi / 2) * (u' 0 - 2 * (m : ℝ)) + Real.pi / 2 ∈
            Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have harg := sin_eq_imp_of_mem_Icc hmem1 hmem2 hsin_eq
        have hpi_ne : (Real.pi / 2) ≠ 0 := by positivity
        have hsub : u 0 - 2 * (m : ℝ) = u' 0 - 2 * (m : ℝ) :=
          mul_left_cancel₀ hpi_ne (by linarith)
        linarith
      · have heq' : u' 0 = 2 * (m : ℝ) := by
          rcases lt_trichotomy (u' 0) (2 * (m : ℝ)) with hlt' | heq' | hgt'
          · exfalso; rw [heq] at hcd_eq
            linarith [cellDrop_mid m v, cellDrop_lt_half (m := m) (v := v) hlt']
          · exact heq'
          · exfalso; rw [heq] at hcd_eq
            linarith [cellDrop_mid m v, cellDrop_gt_half (m := m) (v := v) hgt']
        linarith
      · have hgt' : 2 * (m : ℝ) < u' 0 := by
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · linarith [cellDrop_gt_half (m := m) (v := v) hgt,
              cellDrop_lt_half (m := m) (v := v) hlt']
          · rw [heq'] at hcd_eq
            linarith [cellDrop_gt_half (m := m) (v := v) hgt, cellDrop_mid m v]
        have hsin_eq : Real.sin (Real.pi / 2 - (Real.pi / 2) * (u 0 - 2 * (m : ℝ))) =
            Real.sin (Real.pi / 2 - (Real.pi / 2) * (u' 0 - 2 * (m : ℝ))) := by
          rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub, hcos_eq]
        have hmem1 : Real.pi / 2 - (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) ∈
            Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hmem2 : Real.pi / 2 - (Real.pi / 2) * (u' 0 - 2 * (m : ℝ)) ∈
            Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have harg := sin_eq_imp_of_mem_Icc hmem1 hmem2 hsin_eq
        have hpi_ne : (Real.pi / 2) ≠ 0 := by positivity
        have hsub : u 0 - 2 * (m : ℝ) = u' 0 - 2 * (m : ℝ) :=
          mul_left_cancel₀ hpi_ne (by linarith)
        linarith
  ext i
  fin_cases i
  · exact hu0
  · exact hv

end BridgeInjectivity

/-! ### 2. Immersion and proper closed embedding of `bridgeEmbed l` -/

section BridgeImmersionAndEmbedding

private lemma deriv_smoothTransition_half : deriv Real.smoothTransition (1 / 2) = 2 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun x : ℝ ↦ Real.exp (-x⁻¹) / (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact Real.smoothTransition_eq_exp_div hx.1 hx.2
  have hinv1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-((1 / 2 : ℝ) ^ 2)⁻¹) (1 / 2) :=
    hasDerivAt_inv (by norm_num)
  have hexp1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹))
      (Real.exp (-((1 / 2 : ℝ)⁻¹)) * (-(-((1 / 2 : ℝ) ^ 2)⁻¹))) (1 / 2) :=
    (Real.hasDerivAt_exp _).comp (1 / 2) hinv1.neg
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 2) :=
    (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hinv2 : HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) (-((1 - (1 / 2 : ℝ)) ^ 2)⁻¹ * (-1)) (1 / 2) :=
    (hasDerivAt_inv (by norm_num : (1 - (1 / 2 : ℝ)) ≠ 0)).comp (1 / 2) hsub
  have hexp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 - x)⁻¹))
      (Real.exp (-((1 - (1 / 2 : ℝ))⁻¹)) * (-(-((1 - (1 / 2 : ℝ)) ^ 2)⁻¹ * (-1)))) (1 / 2) :=
    (Real.hasDerivAt_exp _).comp (1 / 2) hinv2.neg
  have hden_ne : Real.exp (-((1 / 2 : ℝ)⁻¹)) + Real.exp (-((1 - (1 / 2 : ℝ))⁻¹)) ≠ 0 := by
    positivity
  have hdiv := (hexp1.div (hexp1.add hexp2) hden_ne).congr_of_eventuallyEq hev
  rw [hdiv.deriv]
  have hexp_ne : Real.exp (-2) ≠ 0 := Real.exp_ne_zero (-2)
  norm_num [Pi.add_apply]
  field_simp [hexp_ne]
  norm_num

private lemma deriv_smoothTransition_zero : deriv Real.smoothTransition 0 = 0 := by
  have hdiff : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 0) 0 :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) 0).hasDerivAt
  have htend0 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have htend : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0
      (Eventually.of_forall fun n ↦ neg_ne_zero.mpr (by positivity))
  have hlim := hdiff.tendsto_slope_zero.comp htend
  have hzero : (fun n : ℕ ↦ (-((n : ℝ) + 1)⁻¹)⁻¹ •
      (Real.smoothTransition (0 + -((n : ℝ) + 1)⁻¹) - Real.smoothTransition 0)) = fun _ ↦ 0 := by
    ext n
    have hpos : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 0 + -((n : ℝ) + 1)⁻¹ ≤ 0),
      Real.smoothTransition.zero_of_nonpos le_rfl, sub_self, smul_zero]
  change Tendsto (fun n : ℕ ↦ (-((n : ℝ) + 1)⁻¹)⁻¹ •
      (Real.smoothTransition (0 + -((n : ℝ) + 1)⁻¹) - Real.smoothTransition 0))
    atTop (𝓝 (deriv Real.smoothTransition 0)) at hlim
  rw [hzero] at hlim
  exact (tendsto_const_nhds_iff.mp hlim).symm

private lemma deriv_bridgeWave_neg_of_le_neg_one {l : ℕ} (hl : 2 ≤ l) {u₀ : ℝ} (hu : u₀ ≤ -1) :
    deriv (bridgeWave l) u₀ < 0 := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  rcases lt_or_eq_of_le hu with hlt_neg1 | rfl
  · rcases lt_trichotomy u₀ (-2) with hlt_neg2 | rfl | hgt_neg2
    · have hev : bridgeWave l =ᶠ[𝓝 u₀] fun x : ℝ ↦ (Real.pi / 2) * (-x - 1) := by
        filter_upwards [Iio_mem_nhds hlt_neg2] with x hx
        exact bridgeWave_of_le_neg_two hx.le
      have hd : HasDerivAt (fun x : ℝ ↦ (Real.pi / 2) * (-x - 1)) (-(Real.pi / 2)) u₀ := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x - 1) (-1) u₀ := (hasDerivAt_id u₀).neg.sub_const 1
        convert h1.const_mul (Real.pi / 2) using 1
        ring
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      linarith [Real.pi_pos]
    · let f : ℝ → ℝ := fun x ↦ (Real.pi / 2) * (-x - 1)
      let g : ℝ → ℝ := fun x ↦ -Real.cos ((Real.pi / 2) * x)
      let b : ℝ → ℝ := smoothBlend (-2) (-1) f g
      have hev : bridgeWave l =ᶠ[𝓝 (-2 : ℝ)] b := by
        filter_upwards [Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1)] with x hx
        exact bridgeWave_eq_smoothBlend_left hl hx.le
      have hf_d : HasDerivAt f (-(Real.pi / 2)) (-2) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) (-2) :=
          (hasDerivAt_id (-2 : ℝ)).neg.sub_const 1
        convert h1.const_mul (Real.pi / 2) using 1
        ring
      have hg_d : HasDerivAt g ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (-2))) (-2) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) (-2) := by
          simpa using (hasDerivAt_id (-2 : ℝ)).const_mul (Real.pi / 2)
        have h2 := ((Real.hasDerivAt_cos ((Real.pi / 2) * (-2))).comp (-2) h1).neg
        convert h2 using 1
        · rfl
        · ring
      have hs_arg : HasDerivAt (fun t : ℝ ↦ (t - (-2)) / (-1 - (-2))) 1 (-2) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - (-2)) 1 (-2) :=
          (hasDerivAt_id (-2 : ℝ)).sub_const (-2)
        convert h1.div_const (-1 - (-2)) using 1
        norm_num
      have hs_d : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition ((t - (-2)) / (-1 - (-2))))
          (deriv Real.smoothTransition (((-2 : ℝ) - (-2)) / (-1 - (-2))) * 1) (-2) :=
        hs_arg.smoothTransition
      have hb_d := ((hasDerivAt_const (-2 : ℝ) (1 : ℝ)).sub hs_d |>.mul hf_d).add (hs_d.mul hg_d)
      rw [(hb_d.congr_of_eventuallyEq hev).deriv]
      dsimp only [Pi.sub_apply]
      have harg0 : ((-2 : ℝ) - (-2)) / (-1 - (-2)) = 0 := by norm_num
      rw [harg0, Real.smoothTransition.zero_of_nonpos le_rfl, deriv_smoothTransition_zero]
      linarith [Real.pi_pos]
    · let f : ℝ → ℝ := fun x ↦ (Real.pi / 2) * (-x - 1)
      let g : ℝ → ℝ := fun x ↦ -Real.cos ((Real.pi / 2) * x)
      let b : ℝ → ℝ := smoothBlend (-2) (-1) f g
      have hev : bridgeWave l =ᶠ[𝓝 u₀] b := by
        filter_upwards [Ioo_mem_nhds hgt_neg2 hlt_neg1] with x hx
        exact bridgeWave_eq_smoothBlend_left hl hx.2.le
      have hf_d : HasDerivAt f (-(Real.pi / 2)) u₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) u₀ := (hasDerivAt_id u₀).neg.sub_const 1
        convert h1.const_mul (Real.pi / 2) using 1
        ring
      have hg_d : HasDerivAt g ((Real.pi / 2) * Real.sin ((Real.pi / 2) * u₀)) u₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) u₀ := by
          simpa using (hasDerivAt_id u₀).const_mul (Real.pi / 2)
        have h2 := ((Real.hasDerivAt_cos ((Real.pi / 2) * u₀)).comp u₀ h1).neg
        convert h2 using 1
        · rfl
        · ring
      have hs_arg : HasDerivAt (fun t : ℝ ↦ (t - (-2)) / (-1 - (-2))) 1 u₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - (-2)) 1 u₀ := (hasDerivAt_id u₀).sub_const (-2)
        convert h1.div_const (-1 - (-2)) using 1
        norm_num
      have hs_d : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition ((t - (-2)) / (-1 - (-2))))
          (deriv Real.smoothTransition ((u₀ - (-2)) / (-1 - (-2))) * 1) u₀ :=
        hs_arg.smoothTransition
      have hb_d := ((hasDerivAt_const u₀ (1 : ℝ)).sub hs_d |>.mul hf_d).add (hs_d.mul hg_d)
      rw [(hb_d.congr_of_eventuallyEq hev).deriv]
      dsimp only [Pi.sub_apply]
      set s := Real.smoothTransition ((u₀ - (-2)) / (-1 - (-2)))
      set ds := deriv Real.smoothTransition ((u₀ - (-2)) / (-1 - (-2)))
      have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
      have hds0 : 0 ≤ ds := Real.smoothTransition.monotone.deriv_nonneg
      have hsin_neg : Real.sin ((Real.pi / 2) * u₀) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hfg : 0 ≤ f u₀ - g u₀ := by
        let h : ℝ → ℝ := fun t ↦ f t - g t
        have hcos_cd : ContDiff ℝ ∞ g :=
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
        have hh_anti : Antitone h := by
          refine antitone_of_deriv_nonpos (fun t ↦ ?_) (fun t ↦ ?_)
          · have hlin : ContDiff ℝ ∞ (fun r : ℝ ↦ (Real.pi / 2) * (-r - 1)) :=
              contDiff_const.mul (contDiff_id.neg.sub contDiff_const)
            exact (hlin.sub hcos_cd).differentiable (by decide) t
          · have hd : HasDerivAt h
                (-(Real.pi / 2) - (Real.pi / 2) * Real.sin ((Real.pi / 2) * t)) t := by
              have h1 : HasDerivAt (fun r : ℝ ↦ -r - 1) (-1) t := (hasDerivAt_id t).neg.sub_const 1
              have h2 : HasDerivAt (fun r : ℝ ↦ (Real.pi / 2) * r) (Real.pi / 2) t := by
                simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
              convert (h1.const_mul (Real.pi / 2)).sub
                (((Real.hasDerivAt_cos ((Real.pi / 2) * t)).comp t h2).neg) using 1
              · rfl
              · ring
            rw [hd.deriv]
            have hsin_ge : -1 ≤ Real.sin ((Real.pi / 2) * t) := Real.neg_one_le_sin _
            nlinarith [Real.pi_pos]
        have hh_neg1 : h (-1) = 0 := by
          dsimp only [h, f, g]
          have hcos : Real.cos ((Real.pi / 2) * (-1)) = 0 := by
            rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring,
              Real.cos_neg, Real.cos_pi_div_two]
          rw [hcos]; ring
        have hle := hh_anti hlt_neg1.le
        rw [hh_neg1] at hle
        exact hle
      have hpi : 0 < Real.pi / 2 := by positivity
      have hneg_term : -(1 - s) + s * Real.sin ((Real.pi / 2) * u₀) < 0 := by
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · rw [← hs_zero]; ring_nf; norm_num
        · have hprod : s * Real.sin ((Real.pi / 2) * u₀) < 0 :=
            mul_neg_of_pos_of_neg hs_pos hsin_neg
          linarith
      have hcomb : (1 - s) * (-(Real.pi / 2)) +
          s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * u₀)) < 0 := by
        have hfac : (1 - s) * (-(Real.pi / 2)) +
            s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * u₀)) =
            (Real.pi / 2) * (-(1 - s) + s * Real.sin ((Real.pi / 2) * u₀)) := by ring
        rw [hfac]
        exact mul_neg_of_pos_of_neg hpi hneg_term
      nlinarith
  · have hwithin : HasDerivWithinAt (bridgeWave l)
        ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (-1)))
        (Icc (-1 : ℝ) (2 * (l : ℝ) - 3)) (-1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ -Real.cos ((Real.pi / 2) * x))
          ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (-1))) (-1) := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (Real.pi / 2) * x) (Real.pi / 2) (-1) := by
          simpa using (hasDerivAt_id (-1 : ℝ)).const_mul (Real.pi / 2)
        have h2 := ((Real.hasDerivAt_cos ((Real.pi / 2) * (-1))).comp (-1) h1).neg
        convert h2 using 1
        · rfl
        · ring
      exact hd.hasDerivWithinAt.congr
        (fun x hx ↦ bridgeWave_eq_neg_cos hl hx.1 hx.2)
        (bridgeWave_eq_neg_cos hl le_rfl (by linarith))
    have hdiff : HasDerivAt (bridgeWave l) (deriv (bridgeWave l) (-1)) (-1) :=
      ((contDiff_bridgeWave l).differentiable (by decide) (-1)).hasDerivAt
    have hu := uniqueDiffOn_Icc (by linarith : (-1 : ℝ) < 2 * (l : ℝ) - 3)
      (-1) ⟨le_rfl, by linarith⟩
    rw [← hdiff.hasDerivWithinAt.derivWithin hu, hwithin.derivWithin hu]
    have hsin : Real.sin ((Real.pi / 2) * (-1)) = -1 := by
      rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two]
    rw [hsin]
    linarith [Real.pi_pos]

private lemma deriv_bridgeWave_ne_zero {l : ℕ} (hl : 2 ≤ l) {u₀ : ℝ}
    (hnot : ∀ m < l - 1, u₀ ≠ 2 * (m : ℝ)) :
    deriv (bridgeWave l) u₀ ≠ 0 := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  rcases le_or_gt u₀ (-1) with hu1 | hu1
  · exact (deriv_bridgeWave_neg_of_le_neg_one hl hu1).ne
  · rcases lt_or_ge u₀ (2 * (l : ℝ) - 3) with hu2 | hu2
    · have hwithin : HasDerivWithinAt (bridgeWave l)
          ((Real.pi / 2) * Real.sin ((Real.pi / 2) * u₀))
          (Icc (-1 : ℝ) (2 * (l : ℝ) - 3)) u₀ := by
        have hd : HasDerivAt (fun x : ℝ ↦ -Real.cos ((Real.pi / 2) * x))
            ((Real.pi / 2) * Real.sin ((Real.pi / 2) * u₀)) u₀ := by
          have h1 : HasDerivAt (fun x : ℝ ↦ (Real.pi / 2) * x) (Real.pi / 2) u₀ := by
            simpa using (hasDerivAt_id u₀).const_mul (Real.pi / 2)
          have h2 := ((Real.hasDerivAt_cos ((Real.pi / 2) * u₀)).comp u₀ h1).neg
          convert h2 using 1
          · rfl
          · ring
        exact hd.hasDerivWithinAt.congr
          (fun x hx ↦ bridgeWave_eq_neg_cos hl hx.1 hx.2)
          (bridgeWave_eq_neg_cos hl hu1.le hu2.le)
      have hdiff : HasDerivAt (bridgeWave l) (deriv (bridgeWave l) u₀) u₀ :=
        ((contDiff_bridgeWave l).differentiable (by decide) u₀).hasDerivAt
      have hu := uniqueDiffOn_Icc (by linarith : (-1 : ℝ) < 2 * (l : ℝ) - 3) u₀ ⟨hu1.le, hu2.le⟩
      rw [← hdiff.hasDerivWithinAt.derivWithin hu, hwithin.derivWithin hu]
      intro hzero
      have hpi_ne : (Real.pi / 2) ≠ 0 := by positivity
      have hsin_zero : Real.sin ((Real.pi / 2) * u₀) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hpi_ne
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_zero
      have hu0_eq : u₀ = 2 * (k : ℝ) := by
        have hmul : (Real.pi / 2) * u₀ = (Real.pi / 2) * (2 * (k : ℝ)) := by linarith
        exact mul_left_cancel₀ hpi_ne hmul
      have hk_ge : (0 : ℤ) ≤ k := by
        have : (-1 : ℝ) < 2 * (k : ℝ) := by linarith
        by_contra hlt
        have hk_le : k ≤ -1 := by omega
        have : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
        linarith
      lift k to ℕ using hk_ge
      have hm_lt : k < l - 1 := by
        have hk_bound : 2 * (k : ℝ) < 2 * (l : ℝ) - 3 := hu0_eq ▸ hu2
        have hlt_r : (k : ℝ) < (l : ℝ) - 1 := by linarith
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ l)] at hlt_r
        exact Nat.cast_lt.mp hlt_r
      exact hnot k hm_lt hu0_eq
    · set u₁ : ℝ := 2 * (l : ℝ) - 4 - u₀
      have hu1_le : u₁ ≤ -1 := by dsimp [u₁]; linarith
      have hneg := deriv_bridgeWave_neg_of_le_neg_one hl hu1_le
      have hfn : (fun y : ℝ ↦ ((-1 : ℝ) ^ l) * (bridgeWave l ∘ fun x ↦ 2 * (l : ℝ) - 4 - x) y) =
          bridgeWave l := by
        ext x
        dsimp only [Function.comp_apply]
        rw [bridgeWave_reflect hl x, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * (l : ℝ) - 4 - x) (-1) u₀ :=
        (hasDerivAt_id u₀).const_sub (2 * (l : ℝ) - 4)
      have hd2 : HasDerivAt (bridgeWave l) (deriv (bridgeWave l) u₁) u₁ :=
        ((contDiff_bridgeWave l).differentiable (by decide) u₁).hasDerivAt
      have hd3 := (hd2.comp u₀ hd1).const_mul ((-1 : ℝ) ^ l)
      rw [hfn] at hd3
      rw [hd3.deriv]
      have hpow_ne : ((-1 : ℝ) ^ l) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_ne_zero hpow_ne (mul_ne_zero hneg.ne (by norm_num))

private lemma deriv_bridgeHeight_at_even {l m : ℕ} (hm : m < l - 1) (v : ℝ) :
    deriv (fun t ↦ bridgeHeight l (2 * (m : ℝ) + t) v) 0 ≠ 0 := by
  have hev : (fun t ↦ bridgeHeight l (2 * (m : ℝ) + t) v) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ((l : ℝ) - 1 - (m : ℝ)) -
        Real.smoothTransition (cellBridgeCoord m (2 * (m : ℝ) + t) v + 1 / 2) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [bridgeHeight_eq_sub_sumCellDrop,
      sumCellDrop_eq_of_mem_Icc hm (v := v) (by linarith [ht.1]) (by linarith [ht.2]),
      cellDrop_eq_cellDropAux_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]),
      cellDropAux_def]
    ring
  have hsin_d : HasDerivAt
      (fun t : ℝ ↦ Real.sin ((Real.pi / 2) * ((2 * (m : ℝ) + t) - 2 * (m : ℝ))))
      (Real.pi / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)
    have h2 := (Real.hasDerivAt_sin ((Real.pi / 2) * 0)).comp (0 : ℝ) h1
    convert h2 using 1
    · ext t; dsimp only [Function.comp_apply]; ring_nf
    · simp
  set c : ℝ := Real.sqrt 2 * (Real.pi / 2) * Real.sqrt (v ^ 2 + 1 / 2)
  have hc_pos : 0 < c := by positivity
  have hcoord_d : HasDerivAt (fun t : ℝ ↦ cellBridgeCoord m (2 * (m : ℝ) + t) v + 1 / 2) c 0 := by
    have hmul := (hsin_d.const_mul (Real.sqrt 2)).mul_const (Real.sqrt (v ^ 2 + 1 / 2))
    convert hmul.add_const (1 / 2 : ℝ) using 1
    funext t
    simp only [cellBridgeCoord_def, mul_assoc]
  have hst_d : HasDerivAt
      (fun t : ℝ ↦ Real.smoothTransition (cellBridgeCoord m (2 * (m : ℝ) + t) v + 1 / 2))
      (deriv Real.smoothTransition (1 / 2) * c) 0 := by
    have h0 : cellBridgeCoord m (2 * (m : ℝ) + 0) v + 1 / 2 = 1 / 2 := by
      rw [cellBridgeCoord_def]
      simp
    have hd := hcoord_d.smoothTransition
    rwa [h0] at hd
  have hfull :=
    ((hasDerivAt_const (0 : ℝ) ((l : ℝ) - 1 - (m : ℝ))).sub hst_d).congr_of_eventuallyEq hev
  rw [hfull.deriv, deriv_smoothTransition_half]
  linarith

/-- For every `l ≥ 2`, `bridgeEmbed l` is an immersion (injective differential everywhere). -/
theorem isImmersion_bridgeEmbed {l : ℕ} (hl : 2 ≤ l) (u : Fin 2 → ℝ) :
    Function.Injective (fderiv ℝ (bridgeEmbed l) u) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hfderiv : HasFDerivAt (bridgeEmbed l) (fderiv ℝ (bridgeEmbed l) u) u :=
    ((contDiff_bridgeEmbed l).differentiable (by decide) u).hasFDerivAt
  have hw1 : w 1 = 0 := by
    have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ bridgeEmbed l x 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp
      u hfderiv
    have heq := hcomp.unique hp1
    have happ := DFunLike.congr_fun heq w
    simpa [hw] using happ.symm
  have hw_eq : w = (w 0) • (![1, 0] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [hw1]
  have hw0 : w 0 = 0 := by
    by_contra hne
    have hdir_zero : fderiv ℝ (bridgeEmbed l) u ![1, 0] = 0 := by
      rw [hw_eq, map_smul] at hw
      exact (smul_eq_zero.mp hw).resolve_left hne
    let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![u 0 + t, u 1]
    have hγ0 : γ 0 = u := by ext i; fin_cases i <;> simp [γ]
    have hγ : HasDerivAt γ ![1, 0] 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ γ t 0) 1 0 := by
        simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_add (u 0)
      have h1 : HasDerivAt (fun t : ℝ ↦ γ t 1) 0 0 := by
        simpa [γ] using hasDerivAt_const (0 : ℝ) (u 1)
      have hpi : HasFDerivAt (fun t (i : Fin 2) ↦ γ t i)
          (ContinuousLinearMap.pi fun i ↦
            ContinuousLinearMap.toSpanSingleton ℝ ((![1, 0] : Fin 2 → ℝ) i)) 0 :=
        hasFDerivAt_pi.mpr fun i ↦ by
          fin_cases i
          · exact h0.hasFDerivAt
          · exact h1.hasFDerivAt
      convert hpi.hasDerivAt using 1
      ext i; fin_cases i <;> simp
    have hcomp : HasDerivAt (bridgeEmbed l ∘ γ) (fderiv ℝ (bridgeEmbed l) u ![1, 0]) 0 := by
      have hf0 : HasFDerivAt (bridgeEmbed l) (fderiv ℝ (bridgeEmbed l) u) (γ 0) := by
        rwa [hγ0]
      exact hf0.comp_hasDerivAt 0 hγ
    rw [hdir_zero] at hcomp
    by_cases heven : ∃ m < l - 1, u 0 = 2 * (m : ℝ)
    · obtain ⟨m, hm, hu0_eq⟩ := heven
      have hp2 : HasDerivAt (fun t : ℝ ↦ bridgeEmbed l (γ t) 2) 0 0 := by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
          (x := bridgeEmbed l (γ 0))
        convert hproj.comp_hasDerivAt 0 hcomp using 1
        · rfl
        · simp
      have hfn2 : (fun t : ℝ ↦ bridgeEmbed l (γ t) 2) =
          fun t : ℝ ↦ bridgeHeight l (2 * (m : ℝ) + t) (u 1) := by
        ext t
        rw [bridgeEmbed_apply_two]
        simp [γ, hu0_eq]
      rw [hfn2] at hp2
      exact deriv_bridgeHeight_at_even hm (u 1) hp2.deriv
    · push Not at heven
      have hp0 : HasDerivAt (fun t : ℝ ↦ bridgeEmbed l (γ t) 0) 0 0 := by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
          (x := bridgeEmbed l (γ 0))
        convert hproj.comp_hasDerivAt 0 hcomp using 1
        · rfl
        · simp
      have hfn0 : (fun t : ℝ ↦ bridgeEmbed l (γ t) 0) =
          fun t : ℝ ↦ bridgeWave l (u 0 + t) * Real.sqrt (u 1 ^ 2 + 1 / 2) := by
        ext t
        rw [bridgeEmbed_apply_zero]
        simp [γ]
      rw [hfn0] at hp0
      have hd_wave : HasDerivAt (fun t : ℝ ↦ bridgeWave l (u 0 + t))
          (deriv (bridgeWave l) (u 0)) 0 := by
        have hadd : HasDerivAt (fun t : ℝ ↦ u 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (u 0)
        have hw0 : HasDerivAt (bridgeWave l) (deriv (bridgeWave l) (u 0)) (u 0 + 0) := by
          simpa using ((contDiff_bridgeWave l).differentiable (by decide) (u 0)).hasDerivAt
        convert hw0.comp (0 : ℝ) hadd using 1
        · rfl
        · ring
      have hprod := hd_wave.mul_const (Real.sqrt (u 1 ^ 2 + 1 / 2))
      have hprod_zero := hprod.unique hp0
      have hsqrt_ne : Real.sqrt (u 1 ^ 2 + 1 / 2) ≠ 0 := by positivity
      exact deriv_bridgeWave_ne_zero hl heven ((mul_eq_zero.mp hprod_zero).resolve_right hsqrt_ne)
  ext i
  fin_cases i
  · exact hw0
  · exact hw1

/-- `bridgeEmbed l` is a topological closed embedding for every `l ≥ 2`. -/
theorem isClosedEmbedding_bridgeEmbed {l : ℕ} (hl : 2 ≤ l) :
    Topology.IsClosedEmbedding (bridgeEmbed l) := by
  have hcont : Continuous (bridgeEmbed l) := (contDiff_bridgeEmbed l).continuous
  have hproper : IsProperMap (bridgeEmbed l) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let B : ℝ := Real.sqrt 2 * max R 0
    let M : ℝ := max (max R 0) (max (1 + (2 / Real.pi) * B) (2 * (l : ℝ) + (2 / Real.pi) * B))
    have hsub : (bridgeEmbed l) ⁻¹' K ⊆ Metric.closedBall 0 M := by
      intro u hu
      have hmem : bridgeEmbed l u ∈ Metric.closedBall 0 R := hR hu
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by
        have h0 : ‖bridgeEmbed l u‖ ≤ R := by simpa [dist_zero_right] using hmem
        exact le_trans (norm_nonneg _) h0)] at hmem
      have hu1_le : |u 1| ≤ max R 0 :=
        le_trans (by simpa [bridgeEmbed_apply_one] using hmem 1) (le_max_left R 0)
      have h0_le : |bridgeWave l (u 0)| * Real.sqrt (u 1 ^ 2 + 1 / 2) ≤ max R 0 := by
        have h0 := hmem 0
        rw [bridgeEmbed_apply_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < Real.sqrt (u 1 ^ 2 + 1 / 2))] at h0
        exact le_trans h0 (le_max_left R 0)
      have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (u 1 ^ 2 + 1 / 2) := by
        rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 1)])
      have hwave_le : |bridgeWave l (u 0)| ≤ B := by
        have h1 : |bridgeWave l (u 0)| * (1 / Real.sqrt 2) ≤ max R 0 :=
          le_trans (mul_le_mul_of_nonneg_left hsqrt_ge (abs_nonneg _)) h0_le
        have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        dsimp only [B]
        calc |bridgeWave l (u 0)|
            = (|bridgeWave l (u 0)| * (1 / Real.sqrt 2)) * Real.sqrt 2 := by
                field_simp [hsq2_pos.ne']
          _ ≤ max R 0 * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_right h1 hsq2_pos.le
          _ = Real.sqrt 2 * max R 0 := mul_comm _ _
      have hu0_le : |u 0| ≤ M := by
        have hpi_pos : 0 < Real.pi / 2 := by positivity
        rcases le_or_gt (u 0) (-2) with hlo | hlo
        · rw [bridgeWave_of_le_neg_two hlo, abs_mul,
            abs_of_pos hpi_pos, abs_of_nonneg (by linarith)] at hwave_le
          have hbound : -u 0 - 1 ≤ (2 / Real.pi) * B := by
            calc -u 0 - 1 = ((Real.pi / 2) * (-u 0 - 1)) * (2 / Real.pi) := by
                  field_simp [Real.pi_ne_zero]
              _ ≤ B * (2 / Real.pi) :=
                  mul_le_mul_of_nonneg_right hwave_le (by positivity)
              _ = (2 / Real.pi) * B := mul_comm _ _
          rw [abs_of_nonpos (by linarith)]
          exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        · rcases le_or_gt (2 * (l : ℝ) - 2) (u 0) with hhi | hhi
          · have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
            rw [bridgeWave_of_ge_top hl hhi, abs_mul, abs_mul,
              abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos hpi_pos, abs_of_nonneg (by linarith)] at hwave_le
            have hbound : u 0 - (2 * (l : ℝ) - 3) ≤ (2 / Real.pi) * B := by
              calc u 0 - (2 * (l : ℝ) - 3)
                  = ((Real.pi / 2) * (u 0 - (2 * (l : ℝ) - 3))) * (2 / Real.pi) := by
                      field_simp [Real.pi_ne_zero]
                _ ≤ B * (2 / Real.pi) :=
                      mul_le_mul_of_nonneg_right hwave_le (by positivity)
                _ = (2 / Real.pi) * B := mul_comm _ _
            rw [abs_of_nonneg (by linarith)]
            exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
          · have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
            have hB0 : 0 ≤ (2 / Real.pi) * B := by dsimp [B]; positivity
            have hM : 2 * (l : ℝ) ≤ M :=
              le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
            rw [abs_le]
            refine ⟨by linarith, by linarith⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) hu0_le)]
      intro i
      fin_cases i
      · simpa using hu0_le
      · exact le_trans hu1_le (le_max_left (max R 0) _)
    exact (isCompact_closedBall (0 : Fin 2 → ℝ) M).of_isClosed_subset
      (hK.isClosed.preimage hcont) hsub
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont (bridgeEmbed_injective hl) hproper.isClosedMap

/-- For every `l ≥ 2`, `bridgeEmbed l : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is a `C^∞` embedding. -/
theorem isSmoothEmbedding_bridgeEmbed {l : ℕ} (hl : 2 ≤ l) :
    IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (bridgeEmbed l) :=
  isSmoothEmbedding_of_contDiff (contDiff_bridgeEmbed l)
    (isImmersion_bridgeEmbed hl) (isClosedEmbedding_bridgeEmbed hl).isEmbedding

end BridgeImmersionAndEmbedding

end Papers.arxiv_2306_15126
