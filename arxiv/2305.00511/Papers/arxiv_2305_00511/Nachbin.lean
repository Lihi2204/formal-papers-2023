module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, "Monotonic Extensions of
   Lipschitz Maps", arXiv:2305.00511 (v1), https://arxiv.org/abs/2305.00511v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00511.Defs

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.Compact

/-!
# The Nachbin Extension Theorem and Linearly Ordered Metric Posets

This module formalizes the Nachbin monotone continuous extension theorem (for both preordered and
partially ordered spaces, as well as a general bounded closed-closure extension criterion), Mehta's
normal-order theorem for total preorders and linear orders, and the resulting compact monotone
continuous extension property on linearly ordered metric posets under standard Lean axioms, built
on `Order.IsNormallyOrderedSpace` and `Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc`
from `PaperLib.Topology.Order.Nachbin`.

## Main declarations

* `Papers.arxiv_2305_00511.exists_continuous_monotone_extension_of_closed_closures`,
  `Papers.arxiv_2305_00511.nachbin_extension_preorder`,
  `Papers.arxiv_2305_00511.nachbin_extension`,
  `Papers.arxiv_2305_00511.nachbin_extension_eqOn`:
  bounded monotone continuous extension from subsets with closed decreasing/increasing closures of
  closed traces, and the Nachbin extension theorem for compact subsets.
* `Papers.arxiv_2305_00511.isNormallyOrderedSpace_of_total`,
  `Papers.arxiv_2305_00511.isNormallyOrderedSpace_of_linearOrder`,
  `Papers.arxiv_2305_00511.isNormallyOrderedPoset_of_linearOrder`,
  `Papers.arxiv_2305_00511.metric_loset_compact_monotone_extension`:
  Mehta's theorem for total preorders and linear orders, and compact monotone continuous extension
  on linearly ordered metric posets.

## Source correspondence

* `arXiv:2305.00511v1`, Section 2.2 (Normally Ordered Topological Posets):
  `nachbin_extension_preorder`, `nachbin_extension`, and `nachbin_extension_eqOn`.
* `arXiv:2305.00511v1`, Section 3, Remark 2:
  `isNormallyOrderedSpace_of_total`, `isNormallyOrderedSpace_of_linearOrder`,
  `isNormallyOrderedPoset_of_linearOrder`, and `metric_loset_compact_monotone_extension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00511

/-! ### Clamped Uniform Approximation and The Nachbin Extension Theorem -/

section NachbinExtension

open BoundedContinuousFunction Filter Topology

/-- Uniform step approximation of a `[0, 1]`-valued continuous monotone function on `S` by a global
continuous monotone `[0, 1]`-valued function within uniform error `1 / N` on `S`. -/
private theorem exists_uniform_step_approx {X : Type*} [TopologicalSpace X] [Preorder X]
    [Order.IsNormallyOrderedSpace X] {S : Set X}
    (hClos : ∀ E : Set S, IsClosed E →
      IsClosed (decreasingClosure ((Subtype.val : S → X) '' E)) ∧
      IsClosed (increasingClosure ((Subtype.val : S → X) '' E)))
    {g : S → ℝ} (hgCont : Continuous g) (hgMono : Monotone g)
    (hgIcc : ∀ s : S, g s ∈ Set.Icc 0 1) {N : ℕ} (hN : 2 ≤ N) :
    ∃ G : X →ᵇ ℝ, Monotone G ∧ (∀ x : X, G x ∈ Set.Icc 0 1) ∧
      ∀ s : S, |G s - g s| ≤ 1 / (N : ℝ) := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hStep : ∀ k : ℕ, ∃ h : X → ℝ, Continuous h ∧ Monotone h ∧
      (∀ x, h x ∈ Set.Icc 0 (1 / (N : ℝ))) ∧
      (1 ≤ k → k < N →
        (∀ s : S, g s ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) → h s = 0) ∧
        (∀ s : S, (k : ℝ) / (N : ℝ) ≤ g s → h s = 1 / (N : ℝ))) := by
    intro k
    by_cases hk : 1 ≤ k ∧ k < N
    · let E₀ : Set S := {s : S | g s ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ)}
      let E₁ : Set S := {s : S | (k : ℝ) / (N : ℝ) ≤ g s}
      have hE₀Cl : IsClosed E₀ := isClosed_Iic.preimage hgCont
      have hE₁Cl : IsClosed E₁ := isClosed_Ici.preimage hgCont
      let A : Set X := decreasingClosure ((Subtype.val : S → X) '' E₀)
      let B : Set X := increasingClosure ((Subtype.val : S → X) '' E₁)
      have hACl : IsClosed A := (hClos E₀ hE₀Cl).1
      have hBCl : IsClosed B := (hClos E₁ hE₁Cl).2
      have hDisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro z hzA hzB
        rcases mem_decreasingClosure_iff.mp hzA with ⟨_, ⟨a, haE₀, rfl⟩, hza⟩
        rcases mem_increasingClosure_iff.mp hzB with ⟨_, ⟨b, hbE₁, rfl⟩, hbz⟩
        have hgba : g b ≤ g a := hgMono (hbz.trans hza)
        have hga : g a ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) := haE₀
        have hgb : (k : ℝ) / (N : ℝ) ≤ g b := hbE₁
        have hlt : ((k - 1 : ℕ) : ℝ) / (N : ℝ) < (k : ℝ) / (N : ℝ) := by
          apply div_lt_div_of_pos_right _ hNPos
          exact_mod_cast Nat.sub_lt hk.1 zero_lt_one
        linarith
      obtain ⟨u, huCont, huMono, huIcc, huA, huB⟩ :=
        Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc hACl
          (isLowerSet_decreasingClosure _) hBCl (isUpperSet_increasingClosure _) hDisj
      refine ⟨fun x ↦ (1 / (N : ℝ)) * u x, continuous_const.mul huCont,
        huMono.const_mul (by positivity), fun x ↦ ?_, fun _ _ ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
      · refine ⟨mul_nonneg (by positivity) (huIcc x).1, ?_⟩
        calc (1 / (N : ℝ)) * u x ≤ (1 / (N : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (huIcc x).2 (by positivity)
          _ = 1 / (N : ℝ) := mul_one _
      · have hsA : (s : X) ∈ A := subset_decreasingClosure _ ⟨s, hs, rfl⟩
        simp [huA s hsA]
      · have hsB : (s : X) ∈ B := subset_increasingClosure _ ⟨s, hs, rfl⟩
        simp [huB s hsB]
    · exact ⟨fun _ ↦ 0, continuous_const, monotone_const,
        fun _ ↦ ⟨le_rfl, by positivity⟩, fun hk1 hkN ↦ (hk ⟨hk1, hkN⟩).elim⟩
  choose hFun hCont hMono hIcc hSpec using hStep
  let GFun : X → ℝ := fun x ↦ ∑ k ∈ Finset.Ico 1 N, hFun k x
  have hGCont : Continuous GFun := by
    unfold GFun
    fun_prop
  have hGMono : Monotone GFun := fun _ _ hxy ↦ Finset.sum_le_sum fun k _ ↦ hMono k hxy
  have hGIcc : ∀ x : X, GFun x ∈ Set.Icc 0 1 := by
    intro x
    refine ⟨Finset.sum_nonneg fun k _ ↦ (hIcc k x).1, ?_⟩
    calc GFun x ≤ ∑ _k ∈ Finset.Ico 1 N, (1 / (N : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ (hIcc k x).2
      _ = ((Finset.Ico 1 N).card : ℝ) * (1 / (N : ℝ)) := by simp
      _ = ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by rw [Nat.card_Ico, mul_one_div]
      _ ≤ (N : ℝ) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hNPos.le
          exact_mod_cast Nat.sub_le N 1
      _ = 1 := div_self hNPos.ne'
  let G : X →ᵇ ℝ := ofNormedAddCommGroup GFun hGCont 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hGIcc x).1]
    exact (hGIcc x).2
  refine ⟨G, hGMono, hGIcc, fun s ↦ ?_⟩
  have hgs0 : 0 ≤ g s := (hgIcc s).1
  have hgs1 : g s ≤ 1 := (hgIcc s).2
  let m : ℕ := min (Nat.floor (g s * (N : ℝ))) (N - 1)
  have hm_lt_N : m < N := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hm_le_gs : (m : ℝ) / (N : ℝ) ≤ g s := by
    rw [div_le_iff₀ hNPos]
    rcases le_total (Nat.floor (g s * (N : ℝ))) (N - 1) with hle | hle
    · have hmEq : m = Nat.floor (g s * (N : ℝ)) := min_eq_left hle
      rw [hmEq]
      exact Nat.floor_le (mul_nonneg hgs0 hNPos.le)
    · have hmEq : m = N - 1 := min_eq_right hle
      have hfl : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor (g s * (N : ℝ)) : ℝ) := by exact_mod_cast hle
      exact (hmEq ▸ hfl).trans (Nat.floor_le (mul_nonneg hgs0 hNPos.le))
  have hgs_le_m1 : g s ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNPos]
    by_cases hfl_lt : Nat.floor (g s * (N : ℝ)) < N - 1
    · have hmEq : m = Nat.floor (g s * (N : ℝ)) := min_eq_left hfl_lt.le
      rw [hmEq, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (g s * (N : ℝ))).le
    · have hmEq : m = N - 1 := min_eq_right (le_of_not_gt hfl_lt)
      have hm1 : m + 1 = N := by omega
      rw [hm1]
      nlinarith
  have hLower : (m : ℝ) / (N : ℝ) ≤ GFun s := by
    have hSubIco : Finset.Ico 1 (m + 1) ⊆ Finset.Ico 1 N :=
      Finset.Ico_subset_Ico_right (by omega)
    calc (m : ℝ) / (N : ℝ)
        = ((Finset.Ico 1 (m + 1)).card : ℝ) * (1 / (N : ℝ)) := by
            rw [Nat.card_Ico, Nat.add_sub_cancel, mul_one_div]
      _ = ∑ _k ∈ Finset.Ico 1 (m + 1), (1 / (N : ℝ)) := by simp
      _ = ∑ k ∈ Finset.Ico 1 (m + 1), hFun k s := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkN : k ∈ Finset.Ico 1 N := hSubIco hk
            have hkIco := Finset.mem_Ico.mp hkN
            have hkm : k ≤ m := by
              have := (Finset.mem_Ico.mp hk).2
              omega
            have hkle : (k : ℝ) / (N : ℝ) ≤ g s :=
              (div_le_div_of_nonneg_right (by exact_mod_cast hkm) hNPos.le).trans hm_le_gs
            exact ((hSpec k hkIco.1 hkIco.2).2 s hkle).symm
      _ ≤ ∑ k ∈ Finset.Ico 1 N, hFun k s :=
            Finset.sum_le_sum_of_subset_of_nonneg hSubIco fun k _ _ ↦ (hIcc k s).1
  have hUpper : GFun s ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
    calc ∑ k ∈ Finset.Ico 1 N, hFun k s
        ≤ ∑ k ∈ Finset.Ico 1 (m + 2), hFun k s := by
            by_cases hm2 : m + 2 ≤ N
            · have hSplit : ∑ k ∈ Finset.Ico (m + 2) N, hFun k s = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hkIco := Finset.mem_Ico.mp hk
                have hk1 : m + 1 ≤ k - 1 := by omega
                have hgs_le_k1 : g s ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) :=
                  hgs_le_m1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk1) hNPos.le)
                exact (hSpec k (by omega) hkIco.2).1 s hgs_le_k1
              have hUnion : Finset.Ico 1 N =
                  Finset.Ico 1 (m + 2) ∪ Finset.Ico (m + 2) N :=
                (Finset.Ico_union_Ico_eq_Ico (by omega) hm2).symm
              rw [hUnion, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (m + 2) N),
                hSplit, add_zero]
            · exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right (by omega)) fun k _ _ ↦ (hIcc k s).1
      _ ≤ ∑ _k ∈ Finset.Ico 1 (m + 2), (1 / (N : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ (hIcc k s).2
      _ = ((Finset.Ico 1 (m + 2)).card : ℝ) * (1 / (N : ℝ)) := by simp
      _ = ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [Nat.card_Ico, show m + 2 - 1 = m + 1 by omega, mul_one_div]
  change |GFun s - g s| ≤ 1 / (N : ℝ)
  have hDiff : ((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  rw [abs_le]
  constructor <;> linarith

/-- Clamped step construction for `[0, 1]`-valued continuous monotone extensions. -/
private theorem exists_continuous_monotone_Icc_extension_of_closed_closures {X : Type*}
    [TopologicalSpace X] [Preorder X] [Order.IsNormallyOrderedSpace X] {S : Set X}
    (hClos : ∀ E : Set S, IsClosed E →
      IsClosed (decreasingClosure ((Subtype.val : S → X) '' E)) ∧
      IsClosed (increasingClosure ((Subtype.val : S → X) '' E)))
    {g : S → ℝ} (hgCont : Continuous g) (hgMono : Monotone g)
    (hgIcc : ∀ s : S, g s ∈ Set.Icc 0 1) :
    ∃ H : X →ᵇ ℝ, Monotone H ∧ ∀ s : S, H s = g s := by
  have hStepN : ∀ n : ℕ, ∃ G : X →ᵇ ℝ, Monotone G ∧
      ∀ s : S, |G s - g s| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨G, hGMono, _, hGErr⟩ :=
      exists_uniform_step_approx hClos hgCont hgMono hgIcc h2
    refine ⟨G, hGMono, fun s ↦ (hGErr s).trans_eq ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
  choose G hGMono hGErr using hStepN
  let rad : ℕ → ℝ := fun n ↦ 3 * (1 / 2 : ℝ) ^ (n + 1)
  let clampNext : ℕ → (X →ᵇ ℝ) → (X →ᵇ ℝ) := fun n H ↦
    (H - BoundedContinuousFunction.const X (rad n)) ⊔
      (G n ⊓ (H + BoundedContinuousFunction.const X (rad n)))
  let H : ℕ → (X →ᵇ ℝ) := fun n ↦ Nat.recOn n (G 0) clampNext
  have hHMono : ∀ n : ℕ, Monotone (H n) := by
    intro n
    induction n with
    | zero => exact hGMono 0
    | succ n ihn =>
      intro x y hxy
      change max (H n x - rad n) (min (G n x) (H n x + rad n)) ≤
        max (H n y - rad n) (min (G n y) (H n y + rad n))
      exact max_le_max (sub_le_sub_right (ihn hxy) _)
        (min_le_min (hGMono n hxy) (add_le_add_left (ihn hxy) _))
  have hHErr : ∀ n : ℕ, ∀ s : S, |H n s - g s| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro s
      exact (hGErr 0 s).trans (by norm_num)
    | succ n ihn =>
      intro s
      have hGs : |G n s - g s| ≤ (1 / 2 : ℝ) ^ (n + 1) := hGErr n s
      have hHs : |H n s - g s| ≤ (1 / 2 : ℝ) ^ n := ihn s
      have hDiff : |G n s - H n s| ≤ rad n := by
        have hTri : |G n s - H n s| ≤ |G n s - g s| + |H n s - g s| := by
          calc |G n s - H n s| = |(G n s - g s) - (H n s - g s)| := by ring_nf
            _ ≤ |G n s - g s| + |H n s - g s| := abs_sub _ _
        have hRadEq : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n = rad n := by
          dsimp [rad]
          ring
        linarith
      have hEqG : H (n + 1) s = G n s := by
        change max (H n s - rad n) (min (G n s) (H n s + rad n)) = G n s
        rw [abs_le] at hDiff
        have hMin : min (G n s) (H n s + rad n) = G n s := min_eq_left (by linarith)
        rw [hMin]
        exact max_eq_right (by linarith)
      rw [hEqG]
      exact hGs
  have hHDist : ∀ n : ℕ, dist (H n) (H (n + 1)) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hRadNonneg : 0 ≤ rad n := by
      dsimp [rad]
      positivity
    have hRadEq : rad n = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      dsimp [rad]
      ring
    rw [← hRadEq, dist_comm]
    refine (BoundedContinuousFunction.dist_le hRadNonneg).mpr fun x ↦ ?_
    rw [Real.dist_eq, abs_le]
    change -rad n ≤ max (H n x - rad n) (min (G n x) (H n x + rad n)) - H n x ∧
      max (H n x - rad n) (min (G n x) (H n x + rad n)) - H n x ≤ rad n
    constructor
    · have h1 : H n x - rad n ≤ max (H n x - rad n) (min (G n x) (H n x + rad n)) :=
        le_max_left _ _
      linarith
    · have h2 : max (H n x - rad n) (min (G n x) (H n x + rad n)) ≤ H n x + rad n :=
        max_le (by linarith) (min_le_right _ _)
      linarith
  have hCau : CauchySeq H :=
    cauchySeq_of_le_geometric (1 / 2) (3 / 2) (by norm_num) hHDist
  let HLim : X →ᵇ ℝ := limUnder atTop H
  have hTendsto : Tendsto H atTop (𝓝 HLim) := hCau.tendsto_limUnder
  have hPtwise : ∀ x : X, Tendsto (fun n ↦ H n x) atTop (𝓝 (HLim x)) :=
    fun x ↦ ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto HLim).comp
      hTendsto
  have hLimMono : Monotone HLim := by
    intro x y hxy
    exact le_of_tendsto_of_tendsto (hPtwise x) (hPtwise y)
      (Eventually.of_forall fun n ↦ hHMono n hxy)
  refine ⟨HLim, hLimMono, fun s ↦ ?_⟩
  refine tendsto_nhds_unique (hPtwise s) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Real.dist_eq]
  exact hHErr n s

/-- Bounded monotone continuous extension from a subset `S` whose closed subsets have closed
decreasing and increasing closures in a normally ordered preordered topological space `X`. -/
theorem exists_continuous_monotone_extension_of_closed_closures {X : Type*}
    [TopologicalSpace X] [Preorder X] [Order.IsNormallyOrderedSpace X] {S : Set X}
    (hClos : ∀ E : Set S, IsClosed E →
      IsClosed (decreasingClosure ((Subtype.val : S → X) '' E)) ∧
      IsClosed (increasingClosure ((Subtype.val : S → X) '' E)))
    {f : S → ℝ} (hfCont : Continuous f) (hfMono : Monotone f)
    (hLow : BddBelow (Set.range f)) (hHigh : BddAbove (Set.range f)) :
    ∃ F : X → ℝ, Continuous F ∧ Monotone F ∧
      Bornology.IsBounded (Set.range F) ∧ ∀ s : S, F s = f s := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · refine ⟨(0 : X →ᵇ ℝ), (0 : X →ᵇ ℝ).continuous, monotone_const,
      (0 : X →ᵇ ℝ).isBounded_range, fun s ↦ s.2.elim⟩
  · rcases hLow with ⟨a, ha⟩
    rcases hHigh with ⟨b, hb⟩
    let M : ℝ := max (b - a) 1
    have hMPos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let g : S → ℝ := fun s ↦ (f s - a) / M
    have hgCont : Continuous g := (hfCont.sub continuous_const).div_const M
    have hgMono : Monotone g := fun s₁ s₂ hs ↦
      div_le_div_of_nonneg_right (sub_le_sub_right (hfMono hs) a) hMPos.le
    have hgIcc : ∀ s : S, g s ∈ Set.Icc 0 1 := by
      intro s
      have hfa : a ≤ f s := ha (Set.mem_range_self s)
      have hfb : f s ≤ b := hb (Set.mem_range_self s)
      have hbaM : b - a ≤ M := le_max_left _ _
      refine ⟨div_nonneg (sub_nonneg.mpr hfa) hMPos.le, (div_le_one hMPos).mpr ?_⟩
      linarith
    obtain ⟨H, hHMono, hHEq⟩ :=
      exists_continuous_monotone_Icc_extension_of_closed_closures hClos hgCont hgMono hgIcc
    let F : X →ᵇ ℝ := M • H + BoundedContinuousFunction.const X a
    refine ⟨F, F.continuous, fun x y hxy ↦ ?_, F.isBounded_range, fun s ↦ ?_⟩
    · change M * H x + a ≤ M * H y + a
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hHMono hxy) hMPos.le) a
    · change M * H s + a = f s
      rw [hHEq s]
      dsimp [g]
      rw [mul_div_cancel₀ _ hMPos.ne', sub_add_cancel]

/-- The Nachbin extension theorem for normally ordered preordered spaces with a closed order
relation: every continuous monotone real-valued map on a compact subset `S ⊆ X` extends to a
continuous monotone map on all of `X`. -/
theorem nachbin_extension_preorder {X : Type*} [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] [Order.IsNormallyOrderedSpace X]
    {S : Set X} (hS : IsCompact S) {f : S → ℝ} (hfCont : Continuous f) (hfMono : Monotone f) :
    ∃ F : X → ℝ, Continuous F ∧ Monotone F ∧ ∀ s : S, F s = f s := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hRangeComp : IsCompact (Set.range f) := isCompact_range hfCont
  have hClos : ∀ E : Set S, IsClosed E →
      IsClosed (decreasingClosure ((Subtype.val : S → X) '' E)) ∧
      IsClosed (increasingClosure ((Subtype.val : S → X) '' E)) := by
    intro E hE
    have hEComp : IsCompact ((Subtype.val : S → X) '' E) :=
      hE.isCompact.image continuous_subtype_val
    exact ⟨by simpa [decreasingClosure_eq_lowerClosure] using hEComp.isClosed_lowerClosure,
      by simpa [increasingClosure_eq_upperClosure] using hEComp.isClosed_upperClosure⟩
  obtain ⟨F, hFCont, hFMono, _, hFEq⟩ :=
    exists_continuous_monotone_extension_of_closed_closures hClos hfCont hfMono
      hRangeComp.bddBelow hRangeComp.bddAbove
  exact ⟨F, hFCont, hFMono, hFEq⟩

/-- The Nachbin extension theorem: in a normally ordered topological poset `X`, every continuous
monotone real-valued map on a compact subset `S ⊆ X` extends to a continuous monotone map
`F : X → ℝ` satisfying `∀ s : S, F s = f s`. -/
theorem nachbin_extension {X : Type*} [TopologicalSpace X] [PartialOrder X]
    (hPoset : IsNormallyOrderedPoset X) {S : Set X} (hS : IsCompact S)
    {f : S → ℝ} (hfCont : Continuous f) (hfMono : Monotone f) :
    ∃ F : X → ℝ, Continuous F ∧ Monotone F ∧ ∀ s : S, F s = f s := by
  obtain ⟨hNorm, _⟩ := (isNormallyOrderedPoset_iff X).mp hPoset
  exact @nachbin_extension_preorder X _ _ _ hNorm S hS f hfCont hfMono

/-- Unbundled `Set.EqOn` form of the Nachbin extension theorem on a normally ordered topological
poset. -/
theorem nachbin_extension_eqOn {X : Type*} [TopologicalSpace X] [PartialOrder X]
    (hPoset : IsNormallyOrderedPoset X) {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hfCont : ContinuousOn f S) (hfMono : MonotoneOn f S) :
    ∃ F : X → ℝ, Continuous F ∧ Monotone F ∧ Set.EqOn F f S := by
  obtain ⟨F, hFCont, hFMono, hFEq⟩ :=
    nachbin_extension hPoset hS (continuousOn_iff_continuous_domRestrict.mp hfCont)
      (fun a b hab ↦ hfMono a.2 b.2 hab)
  exact ⟨F, hFCont, hFMono, fun x hx ↦ hFEq ⟨x, hx⟩⟩

end NachbinExtension

/-! ### Mehta's Theorem for Total Preorders and Linearly Ordered Metric Posets -/

section MehtaAndLinearOrder

/-- Mehta's theorem for total preorders: every topological space equipped with a total preorder
whose graph is closed in `X × X` satisfies `Order.IsNormallyOrderedSpace`. -/
theorem isNormallyOrderedSpace_of_total (X : Type*) [TopologicalSpace X] [Preorder X]
    [hTot : Std.Total (α := X) (· ≤ ·)] [OrderClosedTopology X] :
    Order.IsNormallyOrderedSpace X := by
  rw [Order.isNormallyOrderedSpace_iff]
  intro A B hACl hALow hBCl hBUp hDisj
  by_cases hUniv : ∃ z : X, z ∉ A ∪ B
  · rcases hUniv with ⟨z, hz⟩
    have hzA : z ∉ A := fun h ↦ hz (Or.inl h)
    have hzB : z ∉ B := fun h ↦ hz (Or.inr h)
    let O : Set X := {x : X | ¬ z ≤ x}
    let U : Set X := {x : X | ¬ x ≤ z}
    have hOOpen : IsOpen O := (isClosed_Ici (a := z)).isOpen_compl
    have hUOpen : IsOpen U := (isClosed_Iic (a := z)).isOpen_compl
    have hOLow : IsLowerSet O := fun a b hba ha hzb ↦ ha (hzb.trans hba)
    have hUUp : IsUpperSet U := fun a b hab ha hbz ↦ ha (hab.trans hbz)
    have hAO : A ⊆ O := fun x hx hzx ↦ hzA (hALow hzx hx)
    have hBU : B ⊆ U := fun x hx hxz ↦ hzB (hBUp hxz hx)
    have hOUDisj : Disjoint O U := by
      rw [Set.disjoint_left]
      intro x hxO hxU
      rcases hTot.total z x with hzx | hxz
      · exact hxO hzx
      · exact hxU hxz
    exact ⟨O, U, hOOpen, hOLow, hUOpen, hUUp, hAO, hBU, hOUDisj⟩
  · push Not at hUniv
    have hBOEq : Bᶜ = A := by
      ext x
      constructor
      · intro hxB
        exact (hUniv x).resolve_right hxB
      · intro hxA
        exact Set.disjoint_left.mp hDisj hxA
    have hAUEq : Aᶜ = B := by
      ext x
      constructor
      · intro hxA
        exact (hUniv x).resolve_left hxA
      · intro hxB
        exact Set.disjoint_right.mp hDisj hxB
    refine ⟨Bᶜ, Aᶜ, hBCl.isOpen_compl, hBOEq.symm ▸ hALow,
      hACl.isOpen_compl, hAUEq.symm ▸ hBUp,
      hDisj.subset_compl_right, hDisj.subset_compl_left, ?_⟩
    rw [hBOEq]
    exact disjoint_compl_right

/-- Mehta's theorem for linearly ordered topological posets: every linearly ordered topological
poset satisfies `Order.IsNormallyOrderedSpace`. -/
theorem isNormallyOrderedSpace_of_linearOrder {X : Type*} [TopologicalSpace X] [LinearOrder X]
    (hTop : IsTopologicalPoset X) :
    Order.IsNormallyOrderedSpace X := by
  have : OrderClosedTopology X := (isTopologicalPoset_iff_orderClosedTopology X).mp hTop
  exact isNormallyOrderedSpace_of_total X

/-- Every linearly ordered topological poset is a normally ordered topological poset. -/
theorem isNormallyOrderedPoset_of_linearOrder {X : Type*} [TopologicalSpace X] [LinearOrder X]
    (hTop : IsTopologicalPoset X) :
    IsNormallyOrderedPoset X :=
  (isNormallyOrderedPoset_def X).mpr ⟨isNormallyOrderedSpace_of_linearOrder hTop, hTop⟩

/-- Monotone continuous extension on linearly ordered metric posets: given any linearly ordered
metric poset `X`, any compact subset `S ⊆ X`, and any continuous monotone map `f : S → ℝ`, there
exists a continuous monotone map `F : X → ℝ` extending `f`. -/
theorem metric_loset_compact_monotone_extension {X : Type*} [MetricSpace X] [LinearOrder X]
    (hMet : IsMetricPoset X) {S : Set X} (hS : IsCompact S)
    {f : S → ℝ} (hfCont : Continuous f) (hfMono : Monotone f) :
    ∃ F : X → ℝ, Continuous F ∧ Monotone F ∧ ∀ s : S, F s = f s :=
  nachbin_extension
    (isNormallyOrderedPoset_of_linearOrder ((isMetricPoset_def X).mp hMet)) hS hfCont hfMono

end MehtaAndLinearOrder

end Papers.arxiv_2305_00511
