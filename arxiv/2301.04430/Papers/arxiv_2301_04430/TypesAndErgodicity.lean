module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.Model

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Log
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Empirical Types, Sequence-Dependent Convexity Reduction, and Markov Chain Ergodicity

Empirical types, joint and conditional empirical distributions, finite-support empirical
expectations over arbitrary alphabets, sequence-dependent dominance by stationary policies via
Jensen's inequality, strongly typical sets, the Typical Averaging Lemma, non-reversible Markov
chain Chernoff concentration, all-suffix typical-set tail bounds, and stopping-round upper bounds
from Appendix III of `arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Empirical types and expectations**: `jointEmpiricalType`, `condEmpiricalType`,
  `empiricalExpect`, `condEmpiricalExpect`, `empiricalExpect_eq_avg`,
  `condEmpiricalExpect_eq_filter_avg`, `empiricalExpect_condEmpiricalExpect_bivar`,
  `empiricalExpect_condEmpiricalExpect`.
- **Convexity reduction & typicality**: `exists_stationaryPolicy_sum_le`,
  `exists_stationaryPolicy_policyWallClockTime_le`, `TypicalSet`, `IsTypicalPrefix`,
  `typical_averaging_seq_bounds`, `typical_averaging_bounds`.
- **Ergodicity & stopping-round bound**: `MarkovNetworkAssump.measurePreserving_shift_iterate`,
  `markovChain_chernoff_network`, `ergodicity_typical_tail_le`, `ergodicity_uniform_typical_tail`,
  `minConvRound_le_one_add_mul_avg`, `minConvRound_stationaryPolicy_le_one_add_mul_avg`.

## Source correspondence

- `def:type`, `def:joint-type`, empirical expectation (`main.tex` L1286–1319):
  `ProbabilityTheory.empiricalType`, `jointEmpiricalType`, `condEmpiricalType`, `empiricalExpect`,
  `condEmpiricalExpect`, `empiricalExpect_eq_iSup_finset`, `empiricalExpect_eq_avg`,
  `condEmpiricalExpect_eq_filter_avg`, `empiricalExpect_condEmpiricalExpect`.
- `prop:delay_convexity` (`main.tex` L1321–1406): `exists_stationaryPolicy_sum_le`,
  `exists_stationaryPolicy_policyWallClockTime_le`.
- Typical set, `lm:typical_averaging_lemma`, `th:markov_chain_chernoff`, `prop:ergodicity`,
  `prop:r_ub` (`main.tex` L1408–1433, L1501–1554): `TypicalSet`, `IsTypicalPrefix`,
  `typical_averaging_bounds`, `markovChain_chernoff_network`, `ergodicity_typical_tail_le`,
  `ergodicity_uniform_typical_tail`, `minConvRound_le_one_add_mul_avg`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Empirical Types, Joint/Conditional Types, and Empirical Expectations -/

section EmpiricalSingle
variable {X : Type*} [DecidableEq X] {r : ℕ}
/-- Empirical expectation of `g : X → E` with respect to `x : Fin r → X`, summed over `univ.image x`
so `X` may be arbitrary (including uncountable `Fin m → ℝ`). -/
def empiricalExpect {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin r → X) (g : X → E) : E :=
  ∑ vx ∈ Finset.univ.image x, ProbabilityTheory.empiricalType x vx • g vx
theorem empiricalExpect_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin r → X)
    (g : X → E) : empiricalExpect x g =
      ∑ vx ∈ Finset.univ.image x, ProbabilityTheory.empiricalType x vx • g vx := rfl
/-- On a finite alphabet `X`, `empiricalExpect` coincides with the full sum over `X`. -/
theorem empiricalExpect_eq_fintype_sum [Fintype X] (x : Fin r → X) (g : X → ℝ) :
    empiricalExpect x g = ∑ vx : X, ProbabilityTheory.empiricalType x vx * g vx := by
  rw [empiricalExpect_def]; simp only [smul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun vx _ hvx ↦ ?_
  have hcard : (Finset.univ.filter fun k : Fin r ↦ x k = vx) = ∅ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun heq ↦ hvx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq⟩)
  simp [ProbabilityTheory.empiricalType_apply, hcard]
/-- For nonnegative `g : X → ℝ`, `empiricalExpect x g` equals the supremum over finite `F ⊆ X`. -/
theorem empiricalExpect_eq_iSup_finset (x : Fin r → X) {g : X → ℝ} (hg : ∀ vx, 0 ≤ g vx) :
    empiricalExpect x g =
      ⨆ F : Finset X, ∑ vx ∈ F, ProbabilityTheory.empiricalType x vx * g vx := by
  have hle (F : Finset X) :
      ∑ vx ∈ F, ProbabilityTheory.empiricalType x vx * g vx ≤ empiricalExpect x g := by
    rw [empiricalExpect_def]; simp only [smul_eq_mul]
    refine (Finset.sum_subset Finset.inter_subset_left fun vx hvF hvnot ↦ ?_).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun vx _ _ ↦
        mul_nonneg (ProbabilityTheory.empiricalType_nonneg x vx) (hg vx))
    have hcard : (Finset.univ.filter fun k : Fin r ↦ x k = vx) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun heq ↦ hvnot (mem_inter.mpr ⟨hvF, mem_image.mpr ⟨k, mem_univ k, heq⟩⟩)
    simp [ProbabilityTheory.empiricalType_apply, hcard]
  exact le_antisymm ((le_ciSup ⟨empiricalExpect x g, Set.forall_mem_range.mpr hle⟩
    (Finset.univ.image x)).trans_eq' (by simp [empiricalExpect_def])) (ciSup_le hle)
/-- For `0 < r`, the empirical expectation equals the sample average `(1 / r) • ∑ k, g (x k)`. -/
theorem empiricalExpect_eq_avg {E : Type*} [AddCommMonoid E] [Module ℝ E] (hr : 0 < r)
    (x : Fin r → X) (g : X → E) : empiricalExpect x g = (1 / (r : ℝ)) • ∑ k : Fin r, g (x k) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hmul : (r : ℝ) • empiricalExpect x g = ∑ k : Fin r, g (x k) := by
    rw [empiricalExpect_def, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to
      (fun k _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ k)) (fun k ↦ g (x k))]
    refine Finset.sum_congr rfl fun vx _ ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ congrArg g (Finset.mem_filter.mp hk).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ProbabilityTheory.empiricalType_apply,
      mul_div_cancel₀ _ hr_ne]
  rw [← hmul, one_div, inv_smul_smul₀ hr_ne]
end EmpiricalSingle

section EmpiricalJoint
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] {r : ℕ}
/-- Empirical joint distribution (joint type) of `x : Fin r → X` and `y : Fin r → Y`. -/
def jointEmpiricalType (x : Fin r → X) (y : Fin r → Y) (p : X × Y) : ℝ :=
  ProbabilityTheory.empiricalType (fun k : Fin r ↦ (x k, y k)) p
theorem jointEmpiricalType_def (x : Fin r → X) (y : Fin r → Y) :
    jointEmpiricalType x y = ProbabilityTheory.empiricalType (fun k : Fin r ↦ (x k, y k)) := rfl
@[simp, grind =] theorem jointEmpiricalType_apply (x : Fin r → X) (y : Fin r → Y) (vx : X)
    (vy : Y) : jointEmpiricalType x y (vx, vy) =
      ((Finset.univ.filter fun k : Fin r ↦ x k = vx ∧ y k = vy).card : ℝ) / (r : ℝ) := by
  simp only [jointEmpiricalType_def, ProbabilityTheory.empiricalType_apply, Prod.mk.injEq]
theorem jointEmpiricalType_mem_Icc (x : Fin r → X) (y : Fin r → Y) (p : X × Y) :
    jointEmpiricalType x y p ∈ Set.Icc 0 1 :=
  ⟨ProbabilityTheory.empiricalType_nonneg _ p, ProbabilityTheory.empiricalType_le_one _ p⟩
/-- Conditional empirical distribution `p̂(vx | vy ; x, y) = p̂(vx, vy ; x, y) / p̂(vy ; y)`. -/
def condEmpiricalType (x : Fin r → X) (y : Fin r → Y) (vx : X) (vy : Y) : ℝ :=
  jointEmpiricalType x y (vx, vy) / ProbabilityTheory.empiricalType y vy
theorem condEmpiricalType_def (x : Fin r → X) (y : Fin r → Y) (vx : X) (vy : Y) :
    condEmpiricalType x y vx vy =
      jointEmpiricalType x y (vx, vy) / ProbabilityTheory.empiricalType y vy := rfl
theorem condEmpiricalType_nonneg (x : Fin r → X) (y : Fin r → Y) (vx : X) (vy : Y) :
    0 ≤ condEmpiricalType x y vx vy :=
  div_nonneg (jointEmpiricalType_mem_Icc x y (vx, vy)).1
    (ProbabilityTheory.empiricalType_nonneg y vy)
/-- Ratio-of-counts formula for `condEmpiricalType` whenever `vy` occurs at least once in `y`. -/
theorem condEmpiricalType_eq_card_div (x : Fin r → X) (y : Fin r → Y) (vx : X) {vy : Y}
    (hvy : (Finset.univ.filter fun k : Fin r ↦ y k = vy).Nonempty) :
    condEmpiricalType x y vx vy = ((Finset.univ.filter fun k : Fin r ↦ x k = vx ∧ y k = vy).card :
      ℝ) / ((Finset.univ.filter fun k : Fin r ↦ y k = vy).card : ℝ) := by
  obtain ⟨k₀, _⟩ := hvy
  rw [condEmpiricalType_def, jointEmpiricalType_apply, ProbabilityTheory.empiricalType_apply,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr fun h0 ↦ Fin.elim0 (h0 ▸ k₀))]
/-- Conditional empirical expectation of `l : X → E` given `Y = vy` with respect to `(x, y)`. -/
def condEmpiricalExpect {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin r → X)
    (y : Fin r → Y) (l : X → E) (vy : Y) : E :=
  ∑ vx ∈ Finset.univ.image x, condEmpiricalType x y vx vy • l vx
theorem condEmpiricalExpect_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin r → X)
    (y : Fin r → Y) (l : X → E) (vy : Y) : condEmpiricalExpect x y l vy =
      ∑ vx ∈ Finset.univ.image x, condEmpiricalType x y vx vy • l vx := rfl
/-- Uniform filter-average formula for `condEmpiricalExpect` whenever `vy` is visited along `y`. -/
theorem condEmpiricalExpect_eq_filter_avg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin r → X) (y : Fin r → Y) (l : X → E) {vy : Y}
    (hvy : (Finset.univ.filter fun k : Fin r ↦ y k = vy).Nonempty) :
    let S := Finset.univ.filter fun k : Fin r ↦ y k = vy
    condEmpiricalExpect x y l vy = (1 / (S.card : ℝ)) • ∑ k ∈ S, l (x k) := by
  intro S; rw [condEmpiricalExpect_def, ← Finset.sum_fiberwise_of_maps_to (s := S)
    (fun k _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ k)) (fun k ↦ l (x k)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun vx _ ↦ ?_
  have hfib : S.filter (fun k : Fin r ↦ x k = vx) =
      Finset.univ.filter (fun k : Fin r ↦ x k = vx ∧ y k = vy) := by ext k; simp [S, and_comm]
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg l (Finset.mem_filter.mp hk).2, Finset.sum_const,
    hfib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, condEmpiricalType_eq_card_div x y vx hvy,
    one_div_mul_eq_div]
/-- Empirical conditional weights sum to `1` over `Finset.univ.image x` when `vy` is visited. -/
theorem sum_condEmpiricalType_eq_one (x : Fin r → X) (y : Fin r → Y) {vy : Y}
    (hvy : (Finset.univ.filter fun k : Fin r ↦ y k = vy).Nonempty) :
    ∑ vx ∈ Finset.univ.image x, condEmpiricalType x y vx vy = 1 := by
  simpa [condEmpiricalExpect_def, (Nat.cast_ne_zero.mpr hvy.card_pos.ne' : (_ : ℝ) ≠ 0)] using
    condEmpiricalExpect_eq_filter_avg x y (fun _ ↦ (1 : ℝ)) hvy
/-- Bivariate empirical tower rule for `(vx, vy) ↦ L vx vy` under `(x, y)`. -/
theorem empiricalExpect_condEmpiricalExpect_bivar {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin r → X) (y : Fin r → Y) (L : X → Y → E) :
    empiricalExpect y (fun vy ↦ condEmpiricalExpect x y (fun vx ↦ L vx vy) vy) =
      empiricalExpect (fun k : Fin r ↦ (x k, y k)) (fun p ↦ L p.1 p.2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp [empiricalExpect_def]
  rw [empiricalExpect_eq_avg hr (fun k ↦ (x k, y k)), empiricalExpect_def,
    ← Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ k))
      (fun k ↦ L (x k) (y k)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun vy hvy_img ↦ ?_
  obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hvy_img
  have hvy : (Finset.univ.filter fun k : Fin r ↦ y k = y k₀).Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩⟩
  have hcard_ne : ((Finset.univ.filter fun k : Fin r ↦ y k = y k₀).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hvy.card_pos.ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [condEmpiricalExpect_eq_filter_avg x y (fun vx ↦ L vx (y k₀)) hvy, smul_smul,
    ProbabilityTheory.empiricalType_apply,
    show ((Finset.univ.filter fun k : Fin r ↦ y k = y k₀).card : ℝ) / (r : ℝ) *
      (1 / ((Finset.univ.filter fun k : Fin r ↦ y k = y k₀).card : ℝ)) = 1 / (r : ℝ) by
      field_simp [hcard_ne, hr_ne]]
  exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2])
/-- Empirical tower rule: `empiricalExpect y (condEmpiricalExpect x y l) = empiricalExpect x l`. -/
theorem empiricalExpect_condEmpiricalExpect {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin r → X) (y : Fin r → Y) (l : X → E) :
    empiricalExpect y (fun vy ↦ condEmpiricalExpect x y l vy) = empiricalExpect x l := by
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp [empiricalExpect_def]
  rw [empiricalExpect_condEmpiricalExpect_bivar x y (fun vx _ ↦ l vx),
    empiricalExpect_eq_avg hr, empiricalExpect_eq_avg hr]
end EmpiricalJoint

/-! ### 2. Convexity Dominance by Sequence-Dependent Stationary Policies -/

/-- For any observed network-state trajectory `c_seq`, valid compression sequence `q_seq` on the
first `r` rounds, and weak round-duration convexity, there exists a stationary policy dominating
`q_seq` in cumulative transformed norm and cumulative round duration over `Finset.range r`. -/
theorem exists_stationaryPolicy_sum_le {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (c_seq : ℕ → C) {q_seq : ℕ → Fin m → ℝ} {r : ℕ}
    (hq : ∀ k < r, q_seq k ∈ CompVecSet m q_max) :
    ∃ π : C → Fin m → ℝ, IsStationaryPolicy q_max π ∧
      ∑ k ∈ Finset.range r, N (vecMap h (π (c_seq k))) ≤
        ∑ k ∈ Finset.range r, N (vecMap h (q_seq k)) ∧
      ∑ k ∈ Finset.range r, d_dur (π (c_seq k)) (c_seq k) ≤
        ∑ k ∈ Finset.range r, d_dur (q_seq k) (c_seq k) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun _ ↦ zero_mem_compVecSet hass.hq_max.le, by simp, by simp⟩
  set q_pre : Fin r → Fin m → ℝ := fun k ↦ q_seq k.1
  set c_pre : Fin r → C := fun k ↦ c_seq k.1
  let π : C → Fin m → ℝ := fun c ↦ if c ∈ Finset.univ.image c_pre then
    vecInv q_max h (condEmpiricalExpect q_pre c_pre (vecMap h) c) else 0
  have hπ_stat : IsStationaryPolicy q_max π := by
    rw [isStationaryPolicy_iff_mem_compVecSet]; intro c; dsimp only [π]; split_ifs
    · exact hass.vecInv_mem_compVecSet _
    · exact zero_mem_compVecSet hass.hq_max.le
  have hq_img : ∀ vx ∈ Finset.univ.image q_pre, vx ∈ CompVecSet m q_max := by
    intro vx hvx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvx; exact hq k.1 k.2
  have hr_img : ∀ vx ∈ Finset.univ.image q_pre, vecMap h vx ∈ RVecSet m h q_max :=
    fun vx hvx ↦ hass.vecMap_mem_rVecSet (hq_img vx hvx)
  have hvis (c : C) (hc : c ∈ Finset.univ.image c_pre) :
      N (vecMap h (π c)) ≤ condEmpiricalExpect q_pre c_pre (fun q ↦ N (vecMap h q)) c ∧
      d_dur (π c) c ≤ condEmpiricalExpect q_pre c_pre (fun q ↦ d_dur q c) c := by
    obtain ⟨k₀, _, hck₀⟩ := Finset.mem_image.mp hc
    have hne : (Finset.univ.filter fun k : Fin r ↦ c_pre k = c).Nonempty :=
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hck₀⟩⟩
    have hw0 : ∀ vx ∈ Finset.univ.image q_pre, 0 ≤ condEmpiricalType q_pre c_pre vx c :=
      fun vx _ ↦ condEmpiricalType_nonneg q_pre c_pre vx c
    have hw1 := sum_condEmpiricalType_eq_one q_pre c_pre hne
    set r_bar := condEmpiricalExpect q_pre c_pre (vecMap h) c
    have hr_bar_mem : r_bar ∈ RVecSet m h q_max := (convex_rVecSet m h q_max).sum_mem hw0 hw1 hr_img
    have hπc : π c = vecInv q_max h r_bar := by simp only [π, hc, ↓reduceIte]; rfl
    refine ⟨?_, ?_⟩
    · rw [hπc, hass.vecMap_vecInv hr_bar_mem]; dsimp only [r_bar]
      rw [condEmpiricalExpect_def, condEmpiricalExpect_def]
      exact hass.hN.convexOn_univ.map_sum_le hw0 hw1 fun _ _ ↦ Set.mem_univ _
    · rw [hπc, condEmpiricalExpect_def]
      exact ((hd.convex c).map_sum_le hw0 hw1 hr_img).trans_eq
        (Finset.sum_congr rfl fun vx hvx ↦ by rw [hass.vecInv_vecMap (hq_img vx hvx)])
  have havg (L : (Fin m → ℝ) → C → ℝ) (hL : ∀ c ∈ Finset.univ.image c_pre,
      L (π c) c ≤ condEmpiricalExpect q_pre c_pre (fun q ↦ L q c) c) :
      ∑ k ∈ Finset.range r, L (π (c_seq k)) (c_seq k) ≤
        ∑ k ∈ Finset.range r, L (q_seq k) (c_seq k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ L (π (c_seq k)) (c_seq k)) r,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ L (q_seq k) (c_seq k)) r]
    have hle : (1 / (r : ℝ)) * ∑ k : Fin r, L (π (c_pre k)) (c_pre k) ≤
        (1 / (r : ℝ)) * ∑ k : Fin r, L (q_pre k) (c_pre k) := by
      rw [← smul_eq_mul, ← empiricalExpect_eq_avg hr c_pre (fun c ↦ L (π c) c), ← smul_eq_mul,
        ← empiricalExpect_eq_avg hr (fun k ↦ (q_pre k, c_pre k)) (fun p : (Fin m → ℝ) × C ↦
          L p.1 p.2), ← empiricalExpect_condEmpiricalExpect_bivar q_pre c_pre L,
        empiricalExpect_def, empiricalExpect_def]
      exact Finset.sum_le_sum fun c hc ↦
        mul_le_mul_of_nonneg_left (hL c hc) (ProbabilityTheory.empiricalType_nonneg c_pre c)
    exact le_of_mul_le_mul_left (by simpa [c_pre, q_pre] using hle)
      (one_div_pos.mpr (Nat.cast_pos.mpr hr))
  exact ⟨π, hπ_stat, havg (fun q _ ↦ N (vecMap h q)) fun c hc ↦ (hvis c hc).1,
    havg d_dur fun c hc ↦ (hvis c hc).2⟩

/-- For any trajectory `c_seq` and valid `q_seq` in `CompVecSet m q_max`, there exists a
stationary policy `π` converging in at most `minConvRound N h q_seq` rounds with less-or-equal
wall-clock time. -/
theorem exists_stationaryPolicy_policyWallClockTime_le {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    (c_seq : ℕ → C) {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    ∃ π : C → Fin m → ℝ, IsStationaryPolicy q_max π ∧
      minConvRound N h (fun k ↦ π (c_seq k)) ≤ minConvRound N h q_seq ∧
      policyWallClockTime N h d_dur π c_seq ≤
        wallClockTimeFixed d_dur q_seq c_seq (minConvRound N h q_seq) := by
  set r_q := minConvRound N h q_seq
  obtain ⟨π, hπ, hN_le, hd_le⟩ := exists_stationaryPolicy_sum_le hass hd c_seq fun k _ ↦ hq k
  obtain ⟨hr1, hlt⟩ := hass.hasConvergedByRound_minConvRound hq
  have hr_π_le : minConvRound N h (fun k ↦ π (c_seq k)) ≤ r_q :=
    Nat.sInf_le ⟨hr1, (div_le_div_of_nonneg_right hN_le (Nat.cast_pos.mpr hr1).le).trans_lt hlt⟩
  exact ⟨π, hπ, hr_π_le, (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_π_le)
    fun k _ _ ↦ (hd.pos (hπ (c_seq k)) (c_seq k)).le).trans hd_le⟩

/-! ### 3. Typical Sets and the Typical Averaging Lemma -/

section TypicalSetSection
variable {C : Type*} [DecidableEq C]
/-- Typical set `𝒯_ν^r(p)` of length-`r` sequences within relative factor `ν` of `p`. -/
def TypicalSet (p : C → ℝ) (r : ℕ) (ν : ℝ) : Set (Fin r → C) :=
  {x | ProbabilityTheory.IsTypicalSeq p ν x}
theorem typicalSet_def (p : C → ℝ) (r : ℕ) (ν : ℝ) :
    TypicalSet p r ν = {x | ProbabilityTheory.IsTypicalSeq p ν x} := rfl
@[simp, grind =] theorem mem_typicalSet_iff {p : C → ℝ} {r : ℕ} {ν : ℝ} {x : Fin r → C} :
    x ∈ TypicalSet p r ν ↔ ProbabilityTheory.IsTypicalSeq p ν x := Iff.rfl
/-- Predicate that `(ω 0, …, ω (r - 1))` belongs to `TypicalSet p r ν`. -/
def IsTypicalPrefix (p : C → ℝ) (ν : ℝ) (r : ℕ) (ω : ℕ → C) : Prop :=
  ProbabilityTheory.IsTypicalSeq p ν (fun k : Fin r ↦ ω k)
theorem isTypicalPrefix_def (p : C → ℝ) (ν : ℝ) (r : ℕ) (ω : ℕ → C) :
    IsTypicalPrefix p ν r ω = ProbabilityTheory.IsTypicalSeq p ν (fun k : Fin r ↦ ω k) := rfl
@[simp, grind =] theorem isTypicalPrefix_iff {p : C → ℝ} {ν : ℝ} {r : ℕ} {ω : ℕ → C} :
    IsTypicalPrefix p ν r ω ↔
      ∀ c : C, |ProbabilityTheory.empiricalType (fun k : Fin r ↦ ω k) c - p c| ≤ ν * p c :=
  ProbabilityTheory.isTypicalSeq_iff p ν _
theorem isTypicalPrefix_iff_mem_typicalSet {p : C → ℝ} {ν : ℝ} {r : ℕ} {ω : ℕ → C} :
    IsTypicalPrefix p ν r ω ↔ (fun k : Fin r ↦ ω k) ∈ TypicalSet p r ν := Iff.rfl
/-- Two-sided **Typical Averaging** bounds for `x ∈ TypicalSet p r ν` and nonnegative `g`. -/
theorem typical_averaging_seq_bounds [Fintype C] {p g : C → ℝ} {ν : ℝ} {r : ℕ} {x : Fin r → C}
    (hg : ∀ c, 0 ≤ g c) (hx : x ∈ TypicalSet p r ν) :
    (1 - ν) * (∑ c : C, p c * g c) ≤ (∑ k : Fin r, g (x k)) / (r : ℝ) ∧
      (∑ k : Fin r, g (x k)) / (r : ℝ) ≤ (1 + ν) * (∑ c : C, p c * g c) :=
  ⟨ProbabilityTheory.typical_averaging_ge_le hg hx, ProbabilityTheory.typical_averaging_le hg hx⟩
/-- Two-sided **Typical Averaging** bounds for the `r`-round sample average along `ω : ℕ → C`. -/
theorem typical_averaging_bounds [Fintype C] {p g : C → ℝ} {ν : ℝ} {r : ℕ} {ω : ℕ → C}
    (hg : ∀ c, 0 ≤ g c) (htyp : IsTypicalPrefix p ν r ω) :
    (1 - ν) * (∑ c : C, p c * g c) ≤ (∑ k ∈ Finset.range r, g (ω k)) / (r : ℝ) ∧
      (∑ k ∈ Finset.range r, g (ω k)) / (r : ℝ) ≤ (1 + ν) * (∑ c : C, p c * g c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (ω k)) r]; exact typical_averaging_seq_bounds hg htyp
end TypicalSetSection

/-! ### 4. Markov Chain Chernoff Concentration and Uniform Typical-Set Ergodicity -/

private lemma stationary_sum_eq {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix C C ℝ}
    {μ : C → ℝ} (hM : MarkovNetworkAssump C M μ) (v : C) : ∑ u : C, μ u * M u v = μ v := by
  simpa [Matrix.vecMul, dotProduct] using
    congrFun ((ProbabilityTheory.isStationaryMeasure_iff M μ).mp hM.stat) v

section BlockDev
variable {C : Type*} [DecidableEq C]
private def blockDev (μ : C → ℝ) (a L : ℕ) (ω : ℕ → C) (c : C) : ℝ :=
  (∑ k ∈ Finset.range L, if ω (a + k) = c then (1 : ℝ) else 0) - μ c * (L : ℝ)
private lemma blockDev_zero (μ : C → ℝ) (a : ℕ) (ω : ℕ → C) (c : C) :
    blockDev μ a 0 ω c = 0 := by simp [blockDev]
private lemma blockDev_add (μ : C → ℝ) (a L₁ L₂ : ℕ) (ω : ℕ → C) (c : C) :
    blockDev μ a (L₁ + L₂) ω c = blockDev μ a L₁ ω c + blockDev μ (a + L₁) L₂ ω c := by
  simp only [blockDev, Finset.sum_range_add, Nat.add_assoc, Nat.cast_add]; ring
private lemma empiricalType_shift_sub_eq (μ : C → ℝ) (a : ℕ) {L : ℕ} (hL : 1 ≤ L) (ω : ℕ → C)
    (c : C) : ProbabilityTheory.empiricalType (fun i : Fin L ↦ ω (a + i.1)) c - μ c =
      blockDev μ a L ω c / (L : ℝ) := by
  rw [ProbabilityTheory.empiricalType_apply, blockDev, sub_div,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hL).ne']; congr 2
  rw [show ((Finset.univ.filter fun i : Fin L ↦ ω (a + i.1) = c).card : ℝ) =
      ∑ i : Fin L, if ω (a + i.1) = c then (1 : ℝ) else 0 by simp,
    Fin.sum_univ_eq_sum_range (fun k ↦ if ω (a + k) = c then (1 : ℝ) else 0) L]
private lemma dyadic_tree_dev_le (μ : C → ℝ) :
    ∀ (j a₀ : ℕ) {β : ℕ → ℝ}, (∀ l, 0 ≤ β l) → ∀ (ω : ℕ → C) (c : C), 0 ≤ μ c →
      (∀ l < j, ∀ b < 2 ^ (j - l), |blockDev μ (a₀ + b * 2 ^ l) (2 ^ l) ω c| ≤ β l * μ c) →
      ∀ m < 2 ^ j, |blockDev μ a₀ m ω c| ≤ (∑ l ∈ Finset.range j, β l) * μ c
  | 0, a₀, _, _, ω, c, _, _, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; simp [blockDev_zero]
  | j + 1, a₀, β, hβ, ω, c, hμc, hblk, m, hm => by
      rw [Finset.sum_range_succ, add_mul]
      by_cases hlt : m < 2 ^ j
      · linarith [dyadic_tree_dev_le μ j a₀ hβ ω c hμc (fun l _ b hb ↦ hblk l (by omega) b
          (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))) m hlt,
          mul_nonneg (hβ j) hμc]
      · set m' := m - 2 ^ j
        rw [show m = 2 ^ j + m' by omega, blockDev_add]
        have htop : |blockDev μ a₀ (2 ^ j) ω c| ≤ β j * μ c := by
          simpa using hblk j (Nat.lt_succ_self j) 0 (by positivity)
        have hright : |blockDev μ (a₀ + 2 ^ j) m' ω c| ≤ (∑ l ∈ Finset.range j, β l) * μ c := by
          refine dyadic_tree_dev_le μ j (a₀ + 2 ^ j) hβ ω c hμc (fun l _ b' hb' ↦ ?_) m'
            (by rw [Nat.pow_succ] at hm; omega)
          rw [show a₀ + 2 ^ j + b' * 2 ^ l = a₀ + (2 ^ (j - l) + b') * 2 ^ l by
            rw [← show 2 ^ (j - l) * 2 ^ l = 2 ^ j by
              rw [← pow_add, show j - l + l = j by omega]]; ring]
          exact hblk l (by omega) _
            (by rw [show j + 1 - l = (j - l) + 1 by omega, Nat.pow_succ]; omega)
        linarith [abs_add_le (blockDev μ a₀ (2 ^ j) ω c) (blockDev μ (a₀ + 2 ^ j) m' ω c)]
end BlockDev
private lemma sum_pow_sub_eq (q : ℝ) (hq : q ≠ 1) :
    ∀ j : ℕ, ∑ l ∈ Finset.range j, q ^ (j - l) = q * (1 - q ^ j) / (1 - q)
  | 0 => by simp
  | j + 1 => by
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      rw [Finset.sum_range_succ',
        Finset.sum_congr rfl (fun k _ ↦ show q ^ (j + 1 - (k + 1)) = q ^ (j - k) by
          rw [Nat.succ_sub_succ_eq_sub]), sum_pow_sub_eq q hq j, Nat.sub_zero, pow_succ]
      field_simp [h1q]; ring
private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (by norm_num : (4 : ℝ) = 2 * 2).trans_le
    ((mul_le_mul h1 h1 (by norm_num) (Real.exp_pos 1).le).trans_eq
      (by rw [← Real.exp_add]; norm_num))
private def chainC0 (C : Type*) [Fintype C] : ℝ := (Fintype.card C : ℝ) * (2 * Real.exp 1)

section MarkovErgodicity
variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
  {M : Matrix C C ℝ} {μ : C → ℝ}
private def statInit (hM : MarkovNetworkAssump C M μ) : Measure C :=
  ProbabilityTheory.probVecMeasure μ hM.prob.nonneg hM.prob.sum_eq_one
private instance instProbStatInit (hM : MarkovNetworkAssump C M μ) :
    IsProbabilityMeasure (statInit hM) := by unfold statInit; infer_instance
private def statKer (hM : MarkovNetworkAssump C M μ) : Kernel C C :=
  ProbabilityTheory.stochasticMatrixKernel M hM.stoch.nonneg hM.stoch.row_sum
private instance instMarkovStatKer (hM : MarkovNetworkAssump C M μ) :
    IsMarkovKernel (statKer hM) := by unfold statKer; infer_instance
private lemma statKer_toReal (hM : MarkovNetworkAssump C M μ) (u v : C) :
    (statKer hM u {v}).toReal = M u v := by
  rw [statKer, ProbabilityTheory.stochasticMatrixKernel_apply_singleton,
    ENNReal.toReal_ofReal (hM.stoch.nonneg u v)]
private lemma statInit_toReal (hM : MarkovNetworkAssump C M μ) (v : C) :
    (statInit hM {v}).toReal = μ v := by
  rw [statInit, ProbabilityTheory.probVecMeasure_apply_singleton,
    ENNReal.toReal_ofReal (hM.mu_nonneg v)]
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma exists_mix_one_eighth (hM : MarkovNetworkAssump C M μ) :
    ∃ t : ℕ, ProbabilityTheory.mixingDist M μ t ≤ 1 / 8 :=
  ⟨M.mixingTime μ (1 / 8), ProbabilityTheory.mixingDist_eq_maxTvDist M μ _ ▸
    hM.isPrimitive.maxTvDist_mixingTime_le hM.stoch hM.stat hM.prob (by norm_num)⟩
private lemma stationary_l2_density_le_one (hM : MarkovNetworkAssump C M μ) :
    ProbabilityTheory.weightedL2Norm μ (fun v ↦ (statInit hM {v}).toReal / μ v) ≤ 1 := by
  rw [ProbabilityTheory.weightedL2Norm_def, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun v _ ↦ ?_).trans_eq hM.sum_mu)
  rw [statInit_toReal hM v, div_self (hM.mu_pos v).ne', one_pow, mul_one]

private lemma stationary_prefactor_le (hM : MarkovNetworkAssump C M μ) :
    (Fintype.card C : ℝ) * (2 * Real.exp 1 *
      ProbabilityTheory.weightedL2Norm μ (fun v ↦ (statInit hM {v}).toReal / μ v)) ≤ chainC0 C :=
  (by dsimp only [chainC0]; ring : _ = chainC0 C * _).trans_le
    ((mul_le_mul_of_nonneg_left (stationary_l2_density_le_one hM)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))).trans_eq (mul_one _))

/-- Under `MarkovNetworkAssump`, the `a`-step path shift `(fun ω k ↦ ω (k + a))` is
measure-preserving on `hM.networkChainLaw`. -/
theorem MarkovNetworkAssump.measurePreserving_shift_iterate (hM : MarkovNetworkAssump C M μ)
    (a : ℕ) : MeasurePreserving ((TauCeti.Probability.shift C)^[a])
      hM.networkChainLaw hM.networkChainLaw := by
  have hinv : (statKer hM).Invariant (statInit hM) := by
    rw [ProbabilityTheory.Kernel.invariant_iff_singleton]; intro y; rw [tsum_fintype]
    refine ((Finset.sum_congr rfl fun x _ ↦ ?_).trans (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (hM.mu_nonneg x) (hM.stoch.nonneg x y)).symm).trans ?_
    · rw [statInit, statKer, ProbabilityTheory.probVecMeasure_apply_singleton,
        ProbabilityTheory.stochasticMatrixKernel_apply_singleton,
        ← ENNReal.ofReal_mul (hM.mu_nonneg x)]
    · rw [stationary_sum_eq hM y, statInit, ProbabilityTheory.probVecMeasure_apply_singleton]
  refine (MeasurePreserving.mk (TauCeti.Probability.measurable_shift_iterate 1) ?_).iterate a
  have hstep := MeasureTheory.Measure.markovChainLaw_map_shift_iterate (statInit hM) (statKer hM) 1
  rw [Function.iterate_one, pow_one] at hstep
  exact hstep.trans (congrArg (fun ρ ↦ TauCeti.Probability.markovChainLaw ρ (statKer hM)) hinv)

/-- Multiplicative Chernoff concentration for `[0, 1]`-valued observables along the stationary
irreducible aperiodic network Markov chain `hM.networkChainLaw`. -/
theorem markovChain_chernoff_network (hM : MarkovNetworkAssump C M μ) :
    ∃ κ_c > 0, ∀ (f : C → ℝ), (∀ c, f c ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {ν : ℝ}, ν ∈ Set.Icc (0 : ℝ) 1 → ∀ (r : ℕ),
        let μ_f := ∑ c : C, μ c * f c
        let r_mix := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
        (hM.networkChainLaw).real
            {ω | ν * μ_f ≤ |(∑ k ∈ Finset.range r, f (ω k)) / (r : ℝ) - μ_f|} ≤
          κ_c * Real.exp (-ν ^ 2 * μ_f * (r : ℝ) / (72 * (r_mix : ℝ))) :=
  ⟨2 * Real.exp 1, by positivity, fun f hf _ hν r ↦
    ProbabilityTheory.stationary_markovChain_chernoff_le (statInit hM) (statKer hM)
      (statKer_toReal hM) (statInit_toReal hM) (stationary_sum_eq hM)
      (exists_mix_one_eighth hM) hf hν.1 hν.2 r⟩

/-- Explicit geometric-series all-suffix typical-set tail bound on `(0, 1]`: with
`κ = |C| * (2 * e)` and `κ₂ = μ_min / (72 * max 1 r_mix)`, the probability of ever leaving the
typical set at or after round `r` is at most `(κ / (1 - exp (-κ₂ * ν^2))) * exp (-κ₂ * ν^2 * r)`. -/
theorem ergodicity_typical_tail_le (hM : MarkovNetworkAssump C M μ) :
    let hne : (Finset.univ : Finset C).Nonempty := by
      have := hM.nonempty; exact Finset.univ_nonempty
    let μ_min := Finset.univ.inf' hne μ
    let r_mix := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
    let κ := (Fintype.card C : ℝ) * (2 * Real.exp 1)
    let κ₂ := μ_min / (72 * (r_mix : ℝ))
    0 < κ ∧ 0 < κ₂ ∧ ∀ {ν : ℝ}, ν ∈ Set.Ioc (0 : ℝ) 1 → ∀ (r : ℕ),
      (hM.networkChainLaw).real {ω | ∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω} ≤
        (κ / (1 - Real.exp (-κ₂ * ν ^ 2))) * Real.exp (-κ₂ * ν ^ 2 * (r : ℝ)) := by
  have : Nonempty C := hM.nonempty
  intro hne μ_min r_mix κ κ₂
  have hrmix_pos : (0 : ℝ) < (r_mix : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hκ₂_pos : 0 < κ₂ := div_pos ((Finset.lt_inf'_iff hne).mpr fun c _ ↦ hM.mu_pos c)
    (by positivity)
  refine ⟨mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity), hκ₂_pos, fun {ν} hν r ↦ ?_⟩
  have h1_sub : 0 < 1 - Real.exp (-κ₂ * ν ^ 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hκ₂_pos, sq_pos_of_pos hν.1]))
  exact (ProbabilityTheory.markovChainLaw_typical_tail_le_of_isPrimitive (statInit hM) (statKer hM)
    (statKer_toReal hM) hM.isPrimitive hM.mu_nonneg hM.sum_mu (stationary_sum_eq hM)
    hν.1 hν.2 r).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (stationary_prefactor_le hM) h1_sub.le) (Real.exp_pos _).le)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private def chainAlpha (hM : MarkovNetworkAssump C M μ) : ℝ :=
  (Finset.univ.inf' (by have := hM.nonempty; exact Finset.univ_nonempty) μ) ^ 3 /
    (72 * ((max 1 (ProbabilityTheory.mixingTime M μ (1 / 8)) : ℕ) : ℝ))

private lemma single_block_dev_prob_le (hM : MarkovNetworkAssump C M μ) (a : ℕ) {L : ℕ}
    (hL : 1 ≤ L) {θ : ℝ} (hθ : 0 < θ) :
    (hM.networkChainLaw).real {ω | ∃ c : C, θ * μ c * (L : ℝ) < |blockDev μ a L ω c|} ≤
      chainC0 C * Real.exp (-chainAlpha hM * θ ^ 2 * (L : ℝ)) := by
  have : Nonempty C := hM.nonempty
  set μ_min := Finset.univ.inf' Finset.univ_nonempty μ
  set T := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
  have hC₀_nonneg : 0 ≤ chainC0 C := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hμ_min_le (c : C) : μ_min ≤ μ c := Finset.inf'_le μ (Finset.mem_univ c)
  have hμ_le_one (c : C) : μ c ≤ 1 :=
    hM.sum_mu ▸ Finset.single_le_sum (fun x _ ↦ hM.mu_nonneg x) (Finset.mem_univ c)
  have hμ_min_pos : 0 < μ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ hM.mu_pos c
  by_cases hbig : 1 < θ * μ_min
  · have hemp : {ω : ℕ → C | ∃ c : C, θ * μ c * (L : ℝ) < |blockDev μ a L ω c|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro c; have h1 : |ProbabilityTheory.empiricalType (fun i : Fin L ↦ ω (a + i.1)) c - μ c| ≤
          1 := abs_le.mpr
        ⟨by linarith [ProbabilityTheory.empiricalType_nonneg (fun i : Fin L ↦ ω (a + i.1)) c,
            hμ_le_one c],
         by linarith [ProbabilityTheory.empiricalType_le_one (fun i : Fin L ↦ ω (a + i.1)) c,
            hM.mu_nonneg c]⟩
      rw [empiricalType_shift_sub_eq μ a hL ω c, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos,
        one_mul] at h1
      nlinarith [hbig.trans_le (mul_le_mul_of_nonneg_left (hμ_min_le c) hθ.le)]
    rw [hemp, measureReal_empty]; exact mul_nonneg hC₀_nonneg (Real.exp_pos _).le
  · push Not at hbig; set θ_t := min θ 1
    have hθ_t_ge : μ_min * θ ≤ θ_t := le_min
      (by nlinarith [hμ_min_le (Classical.arbitrary C), hμ_le_one (Classical.arbitrary C)])
      (by linarith)
    let E : Set (ℕ → C) := {ω | ¬ ProbabilityTheory.IsTypicalSeq μ θ_t (fun i : Fin L ↦ ω i.1)}
    have hproj : Measurable (fun ω : ℕ → C ↦ fun i : Fin L ↦ ω i.1) :=
      Measurable.of_eval fun i : Fin L ↦ measurable_pi_apply i.1
    have hE_meas : MeasurableSet E := hproj
      (Set.to_countable {w : Fin L → C | ¬ ProbabilityTheory.IsTypicalSeq μ θ_t w}).measurableSet
    have hsub : {ω : ℕ → C | ∃ c : C, θ * μ c * (L : ℝ) < |blockDev μ a L ω c|} ⊆
        ((TauCeti.Probability.shift C)^[a]) ⁻¹' E := by
      intro ω ⟨c, hc⟩
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, ProbabilityTheory.isTypicalSeq_iff,
        not_forall, not_le]; refine ⟨c, ?_⟩
      rw [show (fun i : Fin L ↦ ((TauCeti.Probability.shift C)^[a] ω) i.1) =
          (fun i : Fin L ↦ ω (a + i.1)) by ext i; simp [TauCeti.Probability.shift_iterate_apply,
            add_comm], empiricalType_shift_sub_eq μ a hL ω c, abs_div, abs_of_pos hL_pos,
        lt_div_iff₀ hL_pos]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left θ 1) (hM.mu_nonneg c)) hL_pos.le).trans_lt hc
    have hpre : (hM.networkChainLaw).real (((TauCeti.Probability.shift C)^[a]) ⁻¹' E) =
        (hM.networkChainLaw).real E := by
      simp only [Measure.real,
        (hM.measurePreserving_shift_iterate a).measure_preimage hE_meas.nullMeasurableSet]
    have hE_le : (hM.networkChainLaw).real E ≤
        chainC0 C * Real.exp (-θ_t ^ 2 * μ_min * (L : ℝ) / (72 * (T : ℝ))) :=
      (ProbabilityTheory.markovChainLaw_not_isTypicalSeq_le (statInit hM) (statKer hM)
        (statKer_toReal hM) hM.mu_nonneg hM.sum_mu (stationary_sum_eq hM)
        (fun v hv ↦ absurd hv (hM.mu_pos v).ne') (exists_mix_one_eighth hM) hμ_min_le
        (le_min hθ.le zero_le_one) (min_le_right θ 1) L).trans
        (mul_le_mul_of_nonneg_right (stationary_prefactor_le hM) (Real.exp_pos _).le)
    refine (measureReal_mono hsub).trans (hpre.trans_le (hE_le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_nonneg)))
    have hsq : (μ_min * θ) ^ 2 ≤ θ_t ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμ_min_pos.le hθ.le) hθ_t_ge 2
    have hnum : chainAlpha hM * θ ^ 2 * (L : ℝ) ≤ (θ_t ^ 2 * μ_min * (L : ℝ)) / (72 * (T : ℝ)) :=
      (by dsimp only [chainAlpha, μ_min, T]; ring :
          chainAlpha hM * θ ^ 2 * (L : ℝ) = ((μ_min * θ) ^ 2 * μ_min * (L : ℝ)) / _).trans_le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq hμ_min_pos.le) hL_pos.le) (by positivity))
    linarith [show -θ_t ^ 2 * μ_min * (L : ℝ) / (72 * (T : ℝ)) =
        -((θ_t ^ 2 * μ_min * (L : ℝ)) / (72 * (T : ℝ))) by ring,
      show -chainAlpha hM * θ ^ 2 * (L : ℝ) = -(chainAlpha hM * θ ^ 2 * (L : ℝ)) by ring]
private lemma dyadic_shell_prob_le (hM : MarkovNetworkAssump C M μ) {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    let U := (chainAlpha hM / 36) * ν ^ 2 * (2 ^ j : ℝ)
    16 ≤ U → (hM.networkChainLaw).real {ω | ∃ m < 2 ^ j, ¬ IsTypicalPrefix μ ν (2 ^ j + m) ω} ≤
      2 * chainC0 C * Real.exp (-U) := by
  intro U hU16; set P := hM.networkChainLaw
  have hC₀_nonneg : 0 ≤ chainC0 C := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  let Btop : Set (ℕ → C) :=
    {ω | ∃ c : C, (ν / 2) * μ c * ((2 ^ j : ℕ) : ℝ) < |blockDev μ 0 (2 ^ j) ω c|}
  let Bblk (l b : ℕ) : Set (ℕ → C) :=
    {ω | ∃ c : C, ((1 / 6 : ℝ) * (3 / 2 : ℝ) ^ (j - l) * ν) * μ c * ((2 ^ l : ℕ) : ℝ) <
      |blockDev μ (2 ^ j + b * 2 ^ l) (2 ^ l) ω c|}
  have hcover : {ω : ℕ → C | ∃ m < 2 ^ j, ¬ IsTypicalPrefix μ ν (2 ^ j + m) ω} ⊆
      Btop ∪ ⋃ l ∈ Finset.range j, ⋃ b ∈ Finset.range (2 ^ (j - l)), Bblk l b := by
    intro ω ⟨m, hm, hnot⟩; by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hgood
    obtain ⟨htop_good, htree_good⟩ := hgood
    simp only [Btop, Set.mem_ofPred_eq, not_exists, not_lt] at htop_good
    have htree_le (c : C) (l : ℕ) (hl : l < j) (b : ℕ) (hb : b < 2 ^ (j - l)) :
        |blockDev μ (2 ^ j + b * 2 ^ l) (2 ^ l) ω c| ≤
          ((1 / 6 : ℝ) * (3 / 4 : ℝ) ^ (j - l) * ν * (2 ^ j : ℝ)) * μ c := by
      have hnb := htree_good l hl b hb
      simp only [Bblk, Set.mem_ofPred_eq, not_exists, not_lt] at hnb
      have hpow : (3 / 2 : ℝ) ^ (j - l) * ((2 ^ l : ℕ) : ℝ) =
          (3 / 4 : ℝ) ^ (j - l) * (2 ^ j : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ j = (2 : ℝ) ^ (j - l) * (2 : ℝ) ^ l by
            rw [← pow_add, show j - l + l = j by omega],
          show (3 / 4 : ℝ) ^ (j - l) * ((2 : ℝ) ^ (j - l) * (2 : ℝ) ^ l) =
            ((3 / 4 : ℝ) * 2) ^ (j - l) * (2 : ℝ) ^ l by rw [mul_pow]; ring]; norm_num
      exact (hnb c).trans_eq
        (by push_cast at hpow ⊢; linear_combination (1 / 6 : ℝ) * ν * μ c * hpow)
    apply hnot; rw [isTypicalPrefix_iff]; intro c; set r' := 2 ^ j + m
    have hr'_1 : 1 ≤ r' := le_trans (Nat.one_le_pow j 2 (by decide)) (Nat.le_add_right _ _)
    have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr hr'_1
    have hemp := empiricalType_shift_sub_eq μ 0 hr'_1 ω c; simp only [Nat.zero_add] at hemp
    rw [hemp, abs_div, abs_of_pos hr'_pos, div_le_iff₀ hr'_pos]
    have hdya := dyadic_tree_dev_le μ j (2 ^ j)
      (β := fun l ↦ (1 / 6 : ℝ) * (3 / 4 : ℝ) ^ (j - l) * ν * (2 ^ j : ℝ))
      (fun _ ↦ by positivity) ω c (hM.mu_nonneg c) (htree_le c) m hm
    have hsum_β : (∑ l ∈ Finset.range j, (1 / 6 : ℝ) * (3 / 4 : ℝ) ^ (j - l) * ν * (2 ^ j : ℝ)) ≤
        (1 / 2 : ℝ) * ν * (2 ^ j : ℝ) := by
      rw [show ∑ l ∈ Finset.range j, (1 / 6 : ℝ) * (3 / 4 : ℝ) ^ (j - l) * ν * (2 ^ j : ℝ) =
          ((1 / 6 : ℝ) * (ν * (2 ^ j : ℝ))) * ∑ l ∈ Finset.range j, (3 / 4 : ℝ) ^ (j - l) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_pow_sub_eq (3 / 4) (by norm_num) j, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
      nlinarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ j by positivity,
        show (0 : ℝ) ≤ ν * (2 ^ j : ℝ) by positivity]
    have htop_c := htop_good c; push_cast at htop_c
    have h2j_le : (2 ^ j : ℝ) ≤ (r' : ℝ) := by exact_mod_cast Nat.le_add_right (2 ^ j) m
    have hsplit : blockDev μ 0 r' ω c = blockDev μ 0 (2 ^ j) ω c + blockDev μ (2 ^ j) m ω c := by
      simpa using blockDev_add μ 0 (2 ^ j) m ω c
    exact ((hsplit ▸ abs_add_le _ _).trans (add_le_add htop_c
      (hdya.trans (mul_le_mul_of_nonneg_right hsum_β (hM.mu_nonneg c))))).trans
      ((by ring : _ = ν * μ c * (2 ^ j : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left h2j_le (mul_nonneg hν.le (hM.mu_nonneg c))))
  have htop_prob : P.real Btop ≤ chainC0 C * Real.exp (-U) := by
    refine (single_block_dev_prob_le hM 0 (Nat.one_le_pow j 2 (by decide)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_nonneg)
    have heq : chainAlpha hM * (ν / 2) ^ 2 * ((2 ^ j : ℕ) : ℝ) = 9 * U := by
      dsimp only [U]; push_cast; ring
    linarith [show -chainAlpha hM * (ν / 2) ^ 2 * ((2 ^ j : ℕ) : ℝ) =
      -(chainAlpha hM * (ν / 2) ^ 2 * ((2 ^ j : ℕ) : ℝ)) by ring]
  have hblk_prob (l : ℕ) (hl : l ∈ Finset.range j) (b : ℕ) :
      P.real (Bblk l b) ≤ chainC0 C * Real.exp (-U) * Real.exp (-2 * ((j - l : ℕ) : ℝ)) := by
    have hlj : l < j := Finset.mem_range.mp hl; set d := j - l
    refine (single_block_dev_prob_le hM (2 ^ j + b * 2 ^ l) (Nat.one_le_pow l 2 (by decide))
      (θ := (1 / 6 : ℝ) * (3 / 2 : ℝ) ^ d * ν) (by positivity)).trans ?_
    rw [mul_assoc (chainC0 C), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_nonneg
    have hexp_id : chainAlpha hM * ((1 / 6 : ℝ) * (3 / 2 : ℝ) ^ d * ν) ^ 2 * ((2 ^ l : ℕ) : ℝ) =
        (9 / 8 : ℝ) ^ d * U := by
      dsimp only [U]; push_cast; rw [mul_pow, mul_pow,
        show (2 : ℝ) ^ j = (2 : ℝ) ^ d * (2 : ℝ) ^ l by rw [← pow_add, show d + l = j by omega],
        show ((3 / 2 : ℝ) ^ d) ^ 2 = (9 / 8 : ℝ) ^ d * (2 : ℝ) ^ d by
          rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]; norm_num]; ring
    have hbern : 1 + (d : ℝ) * (1 / 8 : ℝ) ≤ (9 / 8 : ℝ) ^ d := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) d; norm_num at h ⊢; linarith
    have hprod : U + 2 * (d : ℝ) ≤ (9 / 8 : ℝ) ^ d * U := by
      nlinarith [mul_le_mul_of_nonneg_right hbern (by linarith : 0 ≤ U),
        Nat.cast_nonneg (α := ℝ) d]
    linarith [show -chainAlpha hM * ((1 / 6 : ℝ) * (3 / 2 : ℝ) ^ d * ν) ^ 2 * ((2 ^ l : ℕ) : ℝ) =
      -(chainAlpha hM * ((1 / 6 : ℝ) * (3 / 2 : ℝ) ^ d * ν) ^ 2 * ((2 ^ l : ℕ) : ℝ)) by ring]
  have h2_exp : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]; linarith [four_le_exp_two]
  have hsum_half : ∑ l ∈ Finset.range j, (1 / 2 : ℝ) ^ (j - l) ≤ 1 := by
    rw [sum_pow_sub_eq (1 / 2) (by norm_num) j, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
  have htree_prob : P.real (⋃ l ∈ Finset.range j, ⋃ b ∈ Finset.range (2 ^ (j - l)), Bblk l b) ≤
      chainC0 C * Real.exp (-U) * ∑ l ∈ Finset.range j, (1 / 2 : ℝ) ^ (j - l) := by
    rw [Finset.mul_sum]
    refine ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)).trans
      (Finset.sum_le_sum fun l hl ↦ (Finset.sum_le_sum fun b _ ↦ hblk_prob l hl b).trans ?_)
    set d := j - l; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hd_pow : ((2 ^ d : ℕ) : ℝ) * Real.exp (-2 * (d : ℝ)) ≤ (1 / 2 : ℝ) ^ d := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show -2 * (d : ℝ) = (d : ℝ) * (-2) by ring,
        Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2_exp d
    exact (by ring : _ = chainC0 C * Real.exp (-U) * _).trans_le
      (mul_le_mul_of_nonneg_left hd_pow (mul_nonneg hC₀_nonneg (Real.exp_pos _).le))
  refine ((measureReal_mono hcover).trans (measureReal_union_le _ _)).trans ?_
  linarith [htop_prob, htree_prob,
    mul_le_mul_of_nonneg_left hsum_half (mul_nonneg hC₀_nonneg (Real.exp_pos (-U)).le)]

/-- Uniform all-suffix typical-set ergodicity: there exist constants `κ₁ > 0` and `κ₂ > 0`
independent of `ν` and `r` such that for every `ν > 0` and `r : ℕ`,
`P(∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω) ≤ κ₁ * exp (-κ₂ * ν^2 * r)`. -/
theorem ergodicity_uniform_typical_tail (hM : MarkovNetworkAssump C M μ) :
    ∃ κ₁ > 0, ∃ κ₂ > 0, ∀ {ν : ℝ}, 0 < ν → ∀ (r : ℕ),
      (hM.networkChainLaw).real {ω | ∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω} ≤
        κ₁ * Real.exp (-κ₂ * ν ^ 2 * (r : ℝ)) := by
  have : Nonempty C := hM.nonempty; set P := hM.networkChainLaw
  have hC₀_pos : 0 < chainC0 C := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
  have hμ_min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty μ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ hM.mu_pos c
  have hT_pos : (0 : ℝ) < ((max 1 (ProbabilityTheory.mixingTime M μ (1 / 8)) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  set γ := chainAlpha hM / 36; have hγ_pos : 0 < γ := by dsimp only [γ, chainAlpha]; positivity
  set κ₁ := max (4 * chainC0 C) (Real.exp 16); set κ₂ := γ / 2
  have hκ₁_pos : 0 < κ₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨κ₁, hκ₁_pos, κ₂, half_pos hγ_pos, fun {ν} hν r ↦ ?_⟩
  have hP_le_one : P.real {ω | ∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω} ≤ 1 := by
    simpa [Measure.real] using measureReal_mono (μ := P) (Set.subset_univ _)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact hP_le_one.trans ((Real.one_le_exp (by norm_num)).trans (le_max_right _ _))
  set j₀ := Nat.log 2 r; set U₀ := γ * ν ^ 2 * (2 ^ j₀ : ℝ)
  have hr_hi : r < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hκ₂_le_U₀ : κ₂ * ν ^ 2 * (r : ℝ) ≤ U₀ := by
    have hr_real : (r : ℝ) ≤ 2 * (2 ^ j₀ : ℝ) := by
      simpa [pow_succ, mul_comm] using (Nat.cast_le (α := ℝ)).mpr hr_hi.le
    dsimp only [κ₂, U₀]; nlinarith [show 0 ≤ (γ / 2) * ν ^ 2 by positivity]
  by_cases hU₀ : U₀ < 16
  · exact hP_le_one.trans ((by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
        (1 : ℝ) = Real.exp 16 * Real.exp (-16)).trans_le
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le hκ₁_pos.le))
  · push Not at hU₀
    let Shell (k : ℕ) : Set (ℕ → C) :=
      {ω | ∃ m < 2 ^ (j₀ + k), ¬ IsTypicalPrefix μ ν (2 ^ (j₀ + k) + m) ω}
    have hsub_shells : {ω : ℕ → C | ∃ r' ≥ r, ¬ IsTypicalPrefix μ ν r' ω} ⊆ ⋃ k : ℕ, Shell k := by
      intro ω ⟨r', hr', hnot⟩; have hr'_pos : 0 < r' := lt_of_lt_of_le hr_pos hr'
      set j := Nat.log 2 r'; refine Set.mem_iUnion.mpr ⟨j - j₀, ?_⟩
      have hj_ge : j₀ ≤ j := Nat.log_mono_right hr'
      have hj_lo : 2 ^ j ≤ r' := Nat.pow_log_le_self 2 hr'_pos.ne'
      have hj_hi : r' < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) r'
      simp only [Shell, show j₀ + (j - j₀) = j by omega, Set.mem_ofPred_eq]
      exact ⟨r' - 2 ^ j, by rw [Nat.pow_succ] at hj_hi; omega, by rwa [Nat.add_sub_cancel' hj_lo]⟩
    have hShell_bound (k : ℕ) :
        P.real (Shell k) ≤ 2 * chainC0 C * Real.exp (-U₀) * (1 / 2 : ℝ) ^ k := by
      have h1_le_2k : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        simpa [add_comm, show (1 : ℝ) + 1 = 2 by norm_num] using
          one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 : ℝ)) k
      have hUk_eq : γ * ν ^ 2 * (2 ^ (j₀ + k) : ℝ) = (2 : ℝ) ^ k * U₀ := by
        dsimp only [U₀]; rw [pow_add]; ring
      have hsh : P.real (Shell k) ≤ 2 * chainC0 C * Real.exp (-((2 : ℝ) ^ k * U₀)) := by
        have h := dyadic_shell_prob_le hM hν (j₀ + k)
          (by rw [hUk_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        rwa [hUk_eq] at h
      have hle1 : -((2 : ℝ) ^ k * U₀) ≤ -U₀ + (k : ℝ) * (-2) := by
        have hmul := mul_le_mul_of_nonneg_right h1_le_2k (by linarith : 0 ≤ U₀)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hhalf : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith [four_le_exp_two]
      have hexp_le : Real.exp (-((2 : ℝ) ^ k * U₀)) ≤ Real.exp (-U₀) * (1 / 2 : ℝ) ^ k :=
        (Real.exp_le_exp.mpr hle1).trans ((by rw [Real.exp_add, Real.exp_nat_mul] :
            Real.exp (-U₀ + (k : ℝ) * (-2)) = _).trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hhalf k)
            (Real.exp_pos _).le))
      exact (hsh.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq
        (mul_assoc _ _ _).symm
    have hgeo := hasSum_geometric_two.mul_left (2 * chainC0 C * Real.exp (-U₀))
    have hsum_enn : ∑' k : ℕ, P (Shell k) ≤ ENNReal.ofReal (4 * chainC0 C * Real.exp (-U₀)) :=
      ((tsum_le_tsum fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (Shell k))) ▸
          ENNReal.ofReal_le_ofReal (hShell_bound k)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeo.summable).symm).trans_eq
        (by rw [hgeo.tsum_eq]; congr 1; ring)
    have hprob_u : P.real (⋃ k : ℕ, Shell k) ≤ 4 * chainC0 C * Real.exp (-U₀) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_iUnion_le Shell).trans hsum_enn)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    exact ((measureReal_mono hsub_shells).trans hprob_u).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le hκ₁_pos.le)
end MarkovErgodicity

/-! ### 5. Stopping-Round Upper Bound via Pre-Convergence Minimality -/

/-- When `2 * (1 + ν) / ν < rMin N h` (`ν > 0`), `r_ε = minConvRound N h q_seq` of any compression
sequence in `CompVecSet m q_max` satisfies
`r_ε ≤ (1 + ν) * ((∑_{k < r_ε} N (vecMap h (q_seq k))) / r_ε)`. -/
theorem minConvRound_le_one_add_mul_avg {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) {ν : ℝ} (hν : 0 < ν)
    (hr_min : 2 * (1 + ν) / ν < rMin N h) {q_seq : ℕ → Fin m → ℝ}
    (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) :
    let r_ε := minConvRound N h q_seq
    (r_ε : ℝ) ≤ (1 + ν) * ((∑ k ∈ Finset.range r_ε, N (vecMap h (q_seq k))) / (r_ε : ℝ)) := by
  intro r_ε; have hr_gt : 2 * (1 + ν) / ν < (r_ε : ℝ) := hr_min.trans (hass.rMin_lt_minConvRound hq)
  have h2_lt_real : (2 : ℝ) < (r_ε : ℝ) := ((lt_div_iff₀ hν).mpr (by linarith)).trans hr_gt
  have h2_lt_nat : 2 < r_ε := by exact_mod_cast h2_lt_real
  set r₁ := r_ε - 1; have hr₁_ge : 1 ≤ r₁ := by omega
  have hr₁_lt : r₁ < r_ε := by omega
  have hr₁_cast : (r₁ : ℝ) = (r_ε : ℝ) - 1 := by
    have hcast : ((r₁ + 1 : ℕ) : ℝ) = (r_ε : ℝ) := congrArg Nat.cast (show r₁ + 1 = r_ε by omega)
    push_cast at hcast; linarith
  have hr₁_pos : 0 < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁_ge
  have hr_pos : 0 < (r_ε : ℝ) := by linarith
  set S := ∑ k ∈ Finset.range r_ε, N (vecMap h (q_seq k))
  have hsum_mono : ∑ k ∈ Finset.range r₁, N (vecMap h (q_seq k)) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr₁_lt.le) fun _ _ _ ↦ hass.hN.nonneg _
  have hstep1 : (r₁ : ℝ) ≤ ((r_ε : ℝ) / (r₁ : ℝ)) * (S / (r_ε : ℝ)) :=
    ((le_avg_of_lt_minConvRound hr₁_ge hr₁_lt).trans (div_le_div_of_nonneg_right hsum_mono
      hr₁_pos.le)).trans_eq (by field_simp [hr₁_pos.ne', hr_pos.ne'])
  have hstep2 : (r_ε : ℝ) ≤ ((r_ε : ℝ) / (r₁ : ℝ)) ^ 2 * (S / (r_ε : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (div_pos hr_pos hr₁_pos).le
    rwa [div_mul_cancel₀ _ hr₁_pos.ne', ← mul_assoc, ← sq] at hmul
  have hratio_lt : (r_ε : ℝ) / (r₁ : ℝ) < (2 + 2 * ν) / (2 + ν) := by
    rw [hr₁_cast, div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith [(div_lt_iff₀ hν).mp hr_gt]
  have hsq_le : ((r_ε : ℝ) / (r₁ : ℝ)) ^ 2 ≤ 1 + ν :=
    (pow_le_pow_left₀ (div_pos hr_pos hr₁_pos).le hratio_lt.le 2).trans
      (by rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ν])
  exact hstep2.trans (mul_le_mul_of_nonneg_right hsq_le
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hass.hN.nonneg _) hr_pos.le))

/-- Stationary-policy specialization of `minConvRound_le_one_add_mul_avg` along `ω : ℕ → C`. -/
theorem minConvRound_stationaryPolicy_le_one_add_mul_avg {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    {ν : ℝ} (hν : 0 < ν) (hr_min : 2 * (1 + ν) / ν < rMin N h)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) (ω : ℕ → C) :
    let r_ε := minConvRound N h (fun k ↦ π (ω k))
    (r_ε : ℝ) ≤ (1 + ν) * ((∑ k ∈ Finset.range r_ε, N (vecMap h (π (ω k)))) / (r_ε : ℝ)) :=
  minConvRound_le_one_add_mul_avg hass hν hr_min fun k ↦ hπ (ω k)

end Papers.arxiv_2301_04430
