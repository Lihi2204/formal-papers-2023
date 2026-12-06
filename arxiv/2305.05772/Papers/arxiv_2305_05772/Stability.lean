module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v1), https://arxiv.org/abs/2305.05772v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import Papers.arxiv_2305_05772.LIF

import Papers.arxiv_2305_05772.Quantization

/-!
# Single-Neuron Additive Spike Errors and Lipschitz-Style Bounds

Formalizes the single-neuron additive perturbation bound and Lipschitz-style
inequality from Section 3.3 and Appendix F of Moser & Lunglmayr (`arXiv:2305.05772v1`).

## Main declarations

* `Papers.arxiv_2305_05772.lif_additive_bound_top`,
  `Papers.arxiv_2305_05772.lif_additive_bound_zero`,
  `Papers.arxiv_2305_05772.lif_additive_bound`: additive perturbation bound
  `‖LIF_{ϑ, α}(η + ν) - LIF_{ϑ, α}(η)‖_{A, α} ≤ ϑ` for `‖ν‖_{A, α} ≤ ϑ` at `α ∈ {0, ⊤}`.
* `Papers.arxiv_2305_05772.lifLipConst`, `Papers.arxiv_2305_05772.lifLipConst_def`,
  `Papers.arxiv_2305_05772.lifLipConst_nonneg`: optimal threshold-independent Lipschitz-style
  amplification factor `γ(α)`.
* `Papers.arxiv_2305_05772.lifLipConst_le_three`,
  `Papers.arxiv_2305_05772.lifLipConst_eq_sSup_scaled`,
  `Papers.arxiv_2305_05772.lif_lipschitz_bound`,
  `Papers.arxiv_2305_05772.iSup_lif_lipschitz_bound`,
  `Papers.arxiv_2305_05772.lifLipConst_zero`,
  `Papers.arxiv_2305_05772.lifLipConst_top`: single-neuron Lipschitz-style upper bound, universal
  bound `γ(α) ≤ 3`, scale invariance, and exact endpoints `γ(0) = γ(⊤) = 1`.

## Source correspondence

* `AlexSNN.tex` (Section 3.3, lines 707–851; Appendix F, lines 1269–1315):
  - Lemma 2, Eq. (27): `lif_additive_bound_top`, `lif_additive_bound_zero`,
    `lif_additive_bound`.
  - Theorem 3, Eq. (28)–(30): `lifLipConst`, `lifLipConst_def`,
    `lifLipConst_nonneg`, `lifLipConst_le_three`, `lifLipConst_eq_sSup_scaled`,
    `lif_lipschitz_bound`, `iSup_lif_lipschitz_bound`, `lifLipConst_zero`, `lifLipConst_top`.

## Formalization notes

None.
-/

public section

open Finset Function Set MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

/-! ### Additive Error Bound for `α ∈ {0, ⊤}` -/

/-- Lemma 2 (Eq. (27), case `α = ⊤`): for `resetToMod` LIF with `ϑ > 0` and
`‖ν‖_{A, ⊤} ≤ ϑ`, `‖LIF_{ϑ, ⊤}(η + ν) - LIF_{ϑ, ⊤}(η)‖_{A, ⊤} ≤ ϑ`. -/
theorem lif_additive_bound_top {ϑ : ℝ} (hϑ : 0 < ϑ) (η ν : ℝ →₀ ℝ)
    (hν : alexiewiczNorm ⊤ ν ≤ ϑ) :
    alexiewiczNorm ⊤ (lif .resetToMod ϑ ⊤ (η + ν) - lif .resetToMod ϑ ⊤ η) ≤ ϑ := by
  have hpoint : ∀ μ : ℝ →₀ ℝ, ∀ t : ℝ,
      lif .resetToMod ϑ ⊤ μ t = Real.truncZero (μ t / ϑ) * ϑ := by
    intro μ t
    by_cases ht : t ∈ μ.support
    · have htS : t ∈ (μ.support : Set ℝ) := Finset.mem_coe.mpr ht
      rw [← Finset.range_orderEmbOfFin μ.support rfl] at htS
      obtain ⟨idx, rfl⟩ := htS
      rw [lif_apply_orderEmbOfFin]
      rcases idx with ⟨_ | k, hk⟩
      · rw [lifTrace_zero, fireSpike_resetToMod_eq hϑ]
      · rw [lifTrace_succ]
        dsimp only
        rw [dampedKernel_top,
          ite_eq_right (sub_ne_zero.mpr ((μ.support.orderEmbOfFin rfl).strictMono.injective.ne
            (Fin.ne_of_val_ne (Nat.succ_ne_self k)))),
          mul_zero, zero_add, fireSpike_resetToMod_eq hϑ]
    · have h0 : μ t = 0 := Finsupp.notMem_support_iff.mp ht
      rw [lif_apply_of_notMem_support _ _ _ _ ht, h0, zero_div, Real.truncZero_zero,
        Int.cast_zero, zero_mul]
  refine alexiewiczNorm_le_iff.mpr fun t ↦ ?_
  rw [dampedPartialSum_top_param, Finsupp.sub_apply, hpoint (η + ν) t, hpoint η t, ← sub_mul,
    abs_mul, abs_of_pos hϑ, Finsupp.add_apply, add_div]
  have hνt : |ν t / ϑ| ≤ 1 := by
    rw [abs_div, abs_of_pos hϑ, div_le_one hϑ]
    calc
      |ν t| = |dampedPartialSum ⊤ ν t| := by rw [dampedPartialSum_top_param]
      _ ≤ alexiewiczNorm ⊤ ν := abs_dampedPartialSum_le_alexiewiczNorm ⊤ ν t
      _ ≤ ϑ := hν
  have habs_int : |(η t / ϑ + ν t / ϑ).truncZero - (η t / ϑ).truncZero| ≤ 1 :=
    Real.abs_truncZero_add_sub_truncZero_le_one hνt
  have habs_real :
      |(Real.truncZero (η t / ϑ + ν t / ϑ) : ℝ) - Real.truncZero (η t / ϑ)| ≤ 1 := by
    exact_mod_cast habs_int
  calc
    |(Real.truncZero (η t / ϑ + ν t / ϑ) : ℝ) - Real.truncZero (η t / ϑ)| * ϑ
      ≤ 1 * ϑ := mul_le_mul_of_nonneg_right habs_real hϑ.le
    _ = ϑ := one_mul ϑ

/-- Unit-threshold case (`ϑ = 1`, `α = 0`) of : if `‖ν‖_{A, 0} ≤ 1`, then
`‖LIF_{1, 0}(η + ν) - LIF_{1, 0}(η)‖_{A, 0} ≤ 1`. -/
private theorem lif_additive_bound_zero_one (η ν : ℝ →₀ ℝ) (hν : alexiewiczNorm 0 ν ≤ 1) :
    alexiewiczNorm 0 (lif .resetToMod 1 0 (η + ν) - lif .resetToMod 1 0 η) ≤ 1 := by
  have hupper : ∀ (η' ν' : ℝ →₀ ℝ), alexiewiczNorm 0 ν' ≤ 1 → ∀ u : ℝ,
      dampedPartialSum 0 (lif .resetToMod 1 0 (η' + ν') - lif .resetToMod 1 0 η') u ≤ 1 := by
    intro η' ν' hν'
    let G : Finset ℝ := η'.support ∪ ν'.support
    let ψ₁ := lif .resetToMod 1 0 η'
    let ψ₂ := lif .resetToMod 1 0 (η' + ν')
    have hsupp_η : η'.support ⊆ G := Finset.subset_union_left
    have hsupp_ην : (η' + ν').support ⊆ G := Finsupp.support_add
    have hsupp_ψ₁ : ψ₁.support ⊆ G := (lif_support_subset _ _ _ _).trans hsupp_η
    have hsupp_ψ₂ : ψ₂.support ⊆ G := (lif_support_subset _ _ _ _).trans hsupp_ην
    have hsupp_diff : (ψ₂ - ψ₁).support ⊆ G :=
      Finsupp.support_sub.trans (Finset.union_subset hsupp_ψ₂ hsupp_ψ₁)
    let t := G.orderEmbOfFin rfl
    let r₁ : Fin G.card → ℝ := fun k ↦ dampedPartialSum 0 (η' - ψ₁) (t k)
    let r₂ : Fin G.card → ℝ := fun k ↦ dampedPartialSum 0 ((η' + ν') - ψ₂) (t k)
    let D : Fin G.card → ℝ := fun k ↦ dampedPartialSum 0 (ψ₂ - ψ₁) (t k)
    have hfilt0 : ∀ hk : 0 < G.card, G.filter (· ≤ t ⟨0, hk⟩) = {t ⟨0, hk⟩} := by
      intro hk
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hu, hle⟩
        have huS : u ∈ (G : Set ℝ) := Finset.mem_coe.mpr hu
        rw [← Finset.range_orderEmbOfFin G rfl] at huS
        obtain ⟨j, rfl⟩ := huS
        have hj0 : j.1 = 0 := by
          by_contra hne
          have hlt := (G.orderEmbOfFin rfl).strictMono
            (show (⟨0, hk⟩ : Fin G.card) < j from Nat.pos_of_ne_zero hne)
          linarith
        exact congrArg t (Fin.ext hj0)
      · rintro rfl; exact ⟨Finset.orderEmbOfFin_mem G rfl ⟨0, hk⟩, le_rfl⟩
    have hstep_G : ∀ (μ : ℝ →₀ ℝ) (hμ : μ.support ⊆ G) (k : ℕ) (hk : k + 1 < G.card),
        dampedPartialSum 0 μ (t ⟨k + 1, hk⟩) =
          dampedPartialSum 0 μ (t ⟨k, by omega⟩) + μ (t ⟨k + 1, hk⟩) := by
      intro μ hμ k hk
      have hst : t ⟨k, by omega⟩ < t ⟨k + 1, hk⟩ :=
        (G.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self k)
      rw [dampedPartialSum_step 0 μ hst (fun u hu ↦ by
        have huS : u ∈ (G : Set ℝ) := Finset.mem_coe.mpr (hμ hu)
        rw [← Finset.range_orderEmbOfFin G rfl] at huS
        obtain ⟨j, rfl⟩ := huS
        rcases le_or_gt j.1 k with hjk | hjk
        · exact Or.inl ((G.orderEmbOfFin rfl).monotone hjk)
        · exact Or.inr ((G.orderEmbOfFin rfl).monotone (Nat.succ_le_of_lt hjk))),
        dampedKernel_zero_param, one_mul]
    have hr₁_lt : ∀ k : Fin G.card, |r₁ k| < 1 := fun k ↦ by
      have hq : alexiewiczNorm 0 (η' - ψ₁) < 1 := by
        rw [← alexiewiczNorm_neg, neg_sub]
        exact lif_resetToMod_quantization zero_lt_one 0 η'
      exact (abs_dampedPartialSum_le_alexiewiczNorm 0 (η' - ψ₁) (t k)).trans_lt hq
    have hr₂_lt : ∀ k : Fin G.card, |r₂ k| < 1 := fun k ↦ by
      have hq : alexiewiczNorm 0 ((η' + ν') - ψ₂) < 1 := by
        rw [← alexiewiczNorm_neg, neg_sub]
        exact lif_resetToMod_quantization zero_lt_one 0 (η' + ν')
      exact (abs_dampedPartialSum_le_alexiewiczNorm 0 ((η' + ν') - ψ₂) (t k)).trans_lt hq
    have hD_rel : ∀ k : Fin G.card, D k = dampedPartialSum 0 ν' (t k) + r₁ k - r₂ k := fun k ↦ by
      dsimp only [D, r₁, r₂]
      rw [dampedPartialSum_sub, dampedPartialSum_sub, dampedPartialSum_sub, dampedPartialSum_add]
      ring
    have hψ_step : ∀ (μ : ℝ →₀ ℝ) (k : Fin G.card),
        lif .resetToMod 1 0 μ (t k) =
          Real.truncZero (dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t k) -
            (μ (t k) - lif .resetToMod 1 0 μ (t k)) + μ (t k)) := by
      intro μ k
      by_cases hmem : t k ∈ μ.support
      · have htkS : t k ∈ (μ.support : Set ℝ) := Finset.mem_coe.mpr hmem
        rw [← Finset.range_orderEmbOfFin μ.support rfl] at htkS
        obtain ⟨idx, hidx⟩ := htkS
        rcases idx with ⟨_ | m, hm⟩
        · have h0 := dampedPartialSum_sub_lif_resetToMod_orderEmbOfFin zero_lt_one 0 μ ⟨0, hm⟩
          have hstep0 :
              dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t k) -
                (μ (t k) - lif .resetToMod 1 0 μ (t k)) = 0 := by
            rw [← hidx, h0, lif_apply_orderEmbOfFin, lifTrace_zero,
              fireSpike_resetToMod_eq zero_lt_one]
            dsimp only
            ring
          rw [hstep0, zero_add, ← hidx, lif_apply_orderEmbOfFin, lifTrace_zero,
            fireSpike_resetToMod_eq zero_lt_one, div_one, mul_one]
        · have h1 := dampedPartialSum_sub_lif_resetToMod_orderEmbOfFin zero_lt_one 0 μ ⟨m + 1, hm⟩
          have hstep1 :
              dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t k) -
                (μ (t k) - lif .resetToMod 1 0 μ (t k)) =
              (lifTrace .resetToMod 1 0 μ ⟨m, by omega⟩).2 := by
            rw [← hidx, h1, lif_apply_orderEmbOfFin, lifTrace_succ]
            dsimp only
            rw [dampedKernel_zero_param, mul_one, fireSpike_resetToMod_eq zero_lt_one]
            dsimp only
            ring
          rw [hstep1, ← hidx, lif_apply_orderEmbOfFin, lifTrace_succ]
          dsimp only
          rw [dampedKernel_zero_param, mul_one,
            fireSpike_resetToMod_eq zero_lt_one, div_one, mul_one]
      · have hμ0 : μ (t k) = 0 := Finsupp.notMem_support_iff.mp hmem
        have hlif0 : lif .resetToMod 1 0 μ (t k) = 0 :=
          lif_apply_of_notMem_support _ _ _ _ hmem
        rw [hμ0, hlif0, sub_zero, sub_zero, add_zero]
        have hlt1 : |dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t k)| < 1 := by
          have hq : alexiewiczNorm 0 (μ - lif .resetToMod 1 0 μ) < 1 := by
            rw [← alexiewiczNorm_neg, neg_sub]
            exact lif_resetToMod_quantization zero_lt_one 0 μ
          exact (abs_dampedPartialSum_le_alexiewiczNorm 0 _ (t k)).trans_lt hq
        rw [Real.truncZero_eq_sign_mul_floor_abs,
          Int.floor_eq_zero_iff.mpr ⟨abs_nonneg _, hlt1⟩, mul_zero, Int.cast_zero]
    have hr_zero : ∀ (μ : ℝ →₀ ℝ) (hμ : μ.support ⊆ G) (hk : 0 < G.card),
        dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨0, hk⟩) =
          μ (t ⟨0, hk⟩) - Real.truncZero (μ (t ⟨0, hk⟩)) := by
      intro μ hμ hk
      have hsub_supp : (μ - lif .resetToMod 1 0 μ).support ⊆ G :=
        Finsupp.support_sub.trans (Finset.union_subset hμ ((lif_support_subset _ _ _ _).trans hμ))
      have hr0 : dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨0, hk⟩) =
          μ (t ⟨0, hk⟩) - lif .resetToMod 1 0 μ (t ⟨0, hk⟩) := by
        rw [dampedPartialSum_eq_sum_finset 0 hsub_supp, hfilt0 hk, Finset.sum_singleton, sub_self,
          dampedKernel_zero, mul_one, Finsupp.sub_apply]
      have h := hψ_step μ ⟨0, hk⟩
      rw [hr0, sub_self, zero_add] at h
      rw [hr0, h]
    have hr_succ : ∀ (μ : ℝ →₀ ℝ) (hμ : μ.support ⊆ G) (k : ℕ) (hk : k + 1 < G.card),
        dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k + 1, hk⟩) =
          (dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k, by omega⟩) + μ (t ⟨k + 1, hk⟩)) -
            Real.truncZero (dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k, by omega⟩) +
              μ (t ⟨k + 1, hk⟩)) := by
      intro μ hμ k hk
      have hsub_supp : (μ - lif .resetToMod 1 0 μ).support ⊆ G :=
        Finsupp.support_sub.trans (Finset.union_subset hμ ((lif_support_subset _ _ _ _).trans hμ))
      have hr_step : dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k + 1, hk⟩) =
          dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k, by omega⟩) +
            (μ (t ⟨k + 1, hk⟩) - lif .resetToMod 1 0 μ (t ⟨k + 1, hk⟩)) := by
        rw [hstep_G (μ - lif .resetToMod 1 0 μ) hsub_supp k hk, Finsupp.sub_apply]
      have h := hψ_step μ ⟨k + 1, hk⟩
      have hsub_eq : dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k + 1, hk⟩) -
          (μ (t ⟨k + 1, hk⟩) - lif .resetToMod 1 0 μ (t ⟨k + 1, hk⟩)) =
          dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k, by omega⟩) := by linarith
      rw [hsub_eq] at h
      rw [hr_step, h]; ring
    have hψ_zero : ∀ (μ : ℝ →₀ ℝ) (hμ : μ.support ⊆ G) (hk : 0 < G.card),
        lif .resetToMod 1 0 μ (t ⟨0, hk⟩) = (Real.truncZero (μ (t ⟨0, hk⟩)) : ℝ) := by
      intro μ hμ hk
      have hsub_supp : (μ - lif .resetToMod 1 0 μ).support ⊆ G :=
        Finsupp.support_sub.trans (Finset.union_subset hμ ((lif_support_subset _ _ _ _).trans hμ))
      have := hr_zero μ hμ hk
      rw [dampedPartialSum_eq_sum_finset 0 hsub_supp, hfilt0 hk, Finset.sum_singleton, sub_self,
        dampedKernel_zero, mul_one, Finsupp.sub_apply] at this
      linarith
    have hψ_succ : ∀ (μ : ℝ →₀ ℝ) (hμ : μ.support ⊆ G) (k : ℕ) (hk : k + 1 < G.card),
        lif .resetToMod 1 0 μ (t ⟨k + 1, hk⟩) =
          (Real.truncZero (dampedPartialSum 0 (μ - lif .resetToMod 1 0 μ) (t ⟨k, by omega⟩) +
            μ (t ⟨k + 1, hk⟩)) : ℝ) := by
      intro μ hμ k hk
      have hsub_supp : (μ - lif .resetToMod 1 0 μ).support ⊆ G :=
        Finsupp.support_sub.trans (Finset.union_subset hμ ((lif_support_subset _ _ _ _).trans hμ))
      have := hr_succ μ hμ k hk
      rw [hstep_G (μ - lif .resetToMod 1 0 μ) hsub_supp k hk, Finsupp.sub_apply] at this
      linarith
    have hD_int : ∀ k : Fin G.card, ∃ z : ℤ, D k = (z : ℝ) := by
      rintro ⟨k, hk⟩
      induction k with
      | zero =>
        refine ⟨Real.truncZero ((η' + ν') (t ⟨0, hk⟩)) - Real.truncZero (η' (t ⟨0, hk⟩)), ?_⟩
        dsimp only [D]
        rw [dampedPartialSum_eq_sum_finset 0 hsupp_diff, hfilt0 hk, Finset.sum_singleton, sub_self,
          dampedKernel_zero, mul_one, Finsupp.sub_apply, hψ_zero η' hsupp_η hk,
          hψ_zero (η' + ν') hsupp_ην hk, Int.cast_sub]
      | succ k ih =>
        obtain ⟨z_prev, hz_prev⟩ := ih (by omega)
        refine ⟨z_prev + (Real.truncZero (r₂ ⟨k, by omega⟩ + (η' + ν') (t ⟨k + 1, hk⟩)) -
            Real.truncZero (r₁ ⟨k, by omega⟩ + η' (t ⟨k + 1, hk⟩))), ?_⟩
        dsimp only [D]
        rw [hstep_G (ψ₂ - ψ₁) hsupp_diff k hk, Finsupp.sub_apply]
        change D ⟨k, by omega⟩ + (ψ₂ (t ⟨k + 1, hk⟩) - ψ₁ (t ⟨k + 1, hk⟩)) = _
        rw [hz_prev, hψ_succ η' hsupp_η k hk, hψ_succ (η' + ν') hsupp_ην k hk,
          Int.cast_add, Int.cast_sub]
    have hD_contra : ∀ j : Fin G.card, ¬(D j ≤ 1) → D j = 2 ∧ 0 < r₁ j ∧ r₂ j < 0 := by
      intro j hnot
      obtain ⟨z, hz⟩ := hD_int j
      have hlt3 : D j < 3 := by
        rw [hD_rel]
        have hνj : dampedPartialSum 0 ν' (t j) ≤ 1 :=
          (le_abs_self _).trans ((abs_dampedPartialSum_le_alexiewiczNorm 0 ν' _).trans hν')
        have hr1 : r₁ j < 1 := (abs_lt.mp (hr₁_lt j)).2
        have hr2 : -1 < r₂ j := (abs_lt.mp (hr₂_lt j)).1
        linarith
      have hz_le2 : z ≤ 2 := by
        have hz3' : z < 3 := by exact_mod_cast (hz ▸ hlt3 : (z : ℝ) < 3)
        omega
      have hz_ge2 : 2 ≤ z := by
        have hz1' : 1 < z := by exact_mod_cast (hz ▸ not_le.mp hnot : (1 : ℝ) < (z : ℝ))
        omega
      have hz_eq2 : D j = 2 := by rw [hz, le_antisymm hz_le2 hz_ge2]; norm_num
      have hνj : dampedPartialSum 0 ν' (t j) ≤ 1 :=
        (le_abs_self _).trans ((abs_dampedPartialSum_le_alexiewiczNorm 0 ν' _).trans hν')
      have hr1_hi : r₁ j < 1 := (abs_lt.mp (hr₁_lt j)).2
      have hr2_lo : -1 < r₂ j := (abs_lt.mp (hr₂_lt j)).1
      have hr_diff : 1 ≤ r₁ j - r₂ j := by linarith [hD_rel j]
      exact ⟨hz_eq2, by linarith, by linarith⟩
    have hD_le_one : ∀ (k : ℕ) (hk : k < G.card), D ⟨k, hk⟩ ≤ 1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        by_contra hnot
        obtain ⟨hz_eq2, hr1_pos, hr2_neg⟩ := hD_contra ⟨0, hk⟩ hnot
        have hu1_pos : 0 < η' (t ⟨0, hk⟩) := by
          by_contra hle; push Not at hle
          have hnp := Real.sub_truncZero_nonpos_of_nonpos hle
          linarith [hr_zero η' hsupp_η hk]
        have hu2_neg : (η' + ν') (t ⟨0, hk⟩) < 0 := by
          by_contra hge; push Not at hge
          have hnn := Real.sub_truncZero_nonneg_of_nonneg hge
          linarith [hr_zero (η' + ν') hsupp_ην hk]
        have hD0_le : D ⟨0, hk⟩ ≤ 0 := by
          dsimp only [D]
          rw [dampedPartialSum_eq_sum_finset 0 hsupp_diff, hfilt0 hk, Finset.sum_singleton,
            sub_self, dampedKernel_zero, mul_one, Finsupp.sub_apply, hψ_zero η' hsupp_η hk,
            hψ_zero (η' + ν') hsupp_ην hk]
          have htr1 : (0 : ℝ) ≤ Real.truncZero (η' (t ⟨0, hk⟩)) := by
            rw [Real.truncZero_of_nonneg hu1_pos.le]
            exact_mod_cast Int.floor_nonneg.mpr hu1_pos.le
          have htr2 : (Real.truncZero ((η' + ν') (t ⟨0, hk⟩)) : ℝ) ≤ 0 := by
            rw [Real.truncZero_of_neg hu2_neg]
            exact_mod_cast Int.neg_nonpos_of_nonneg (Int.floor_nonneg.mpr (by linarith))
          linarith
        linarith
      | succ k ih =>
        intro hk
        have hprev_le : D ⟨k, by omega⟩ ≤ 1 := ih (by omega)
        by_contra hnot
        obtain ⟨hz_eq2, hr1_pos, hr2_neg⟩ := hD_contra ⟨k + 1, hk⟩ hnot
        let u₁ := r₁ ⟨k, by omega⟩ + η' (t ⟨k + 1, hk⟩)
        let u₂ := r₂ ⟨k, by omega⟩ + (η' + ν') (t ⟨k + 1, hk⟩)
        have hu1_pos : 0 < u₁ := by
          by_contra hle; push Not at hle
          have hnp := Real.sub_truncZero_nonpos_of_nonpos hle
          have := hr_succ η' hsupp_η k hk
          change r₁ ⟨k + 1, hk⟩ = u₁ - Real.truncZero u₁ at this
          linarith
        have hu2_neg : u₂ < 0 := by
          by_contra hge; push Not at hge
          have hnn := Real.sub_truncZero_nonneg_of_nonneg hge
          have := hr_succ (η' + ν') hsupp_ην k hk
          change r₂ ⟨k + 1, hk⟩ = u₂ - Real.truncZero u₂ at this
          linarith
        have hstep_D : D ⟨k + 1, hk⟩ =
            D ⟨k, by omega⟩ + ((Real.truncZero u₂ : ℝ) - (Real.truncZero u₁ : ℝ)) := by
          dsimp only [D]
          rw [hstep_G (ψ₂ - ψ₁) hsupp_diff k hk, Finsupp.sub_apply, hψ_succ η' hsupp_η k hk,
            hψ_succ (η' + ν') hsupp_ην k hk]
        have htr1 : (0 : ℝ) ≤ Real.truncZero u₁ := by
          rw [Real.truncZero_of_nonneg hu1_pos.le]
          exact_mod_cast Int.floor_nonneg.mpr hu1_pos.le
        have htr2 : (Real.truncZero u₂ : ℝ) ≤ 0 := by
          rw [Real.truncZero_of_neg hu2_neg]
          exact_mod_cast Int.neg_nonpos_of_nonneg (Int.floor_nonneg.mpr (by linarith))
        linarith
    intro u
    by_cases hlt : ∃ s ∈ G, s ≤ u
    · let S_le := G.filter (· ≤ u)
      have hSne : S_le.Nonempty := by
        obtain ⟨s, hs, hsu⟩ := hlt; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsu⟩⟩
      let s₀ := S_le.max' hSne
      have hs₀_mem : s₀ ∈ G := (Finset.mem_filter.mp (Finset.max'_mem S_le hSne)).1
      have hs₀_le : s₀ ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S_le hSne)).2
      have hs₀S : s₀ ∈ (G : Set ℝ) := Finset.mem_coe.mpr hs₀_mem
      rw [← Finset.range_orderEmbOfFin G rfl] at hs₀S
      obtain ⟨idx, hidx⟩ := hs₀S
      have heq_ps : dampedPartialSum 0 (ψ₂ - ψ₁) u = D idx := by
        dsimp only [D]
        rw [hidx]
        rcases eq_or_lt_of_le hs₀_le with heq | hs₀_lt
        · rw [heq]
        · rw [dampedPartialSum_step 0 (ψ₂ - ψ₁) hs₀_lt (fun w hw ↦ by
            have hwG : w ∈ G := hsupp_diff hw
            rcases le_or_gt w u with hwu | hwu
            · exact Or.inl (Finset.le_max' S_le w (Finset.mem_filter.mpr ⟨hwG, hwu⟩))
            · exact Or.inr hwu.le), dampedKernel_zero_param, one_mul]
          have h0 : (ψ₂ - ψ₁) u = 0 := by
            refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
            have hu_le : u ≤ s₀ :=
              Finset.le_max' S_le u (Finset.mem_filter.mpr ⟨hsupp_diff hm, le_rfl⟩)
            linarith
          rw [h0, add_zero]
      rw [heq_ps]
      exact hD_le_one idx.1 idx.2
    · push Not at hlt
      have h0 : dampedPartialSum 0 (ψ₂ - ψ₁) u = 0 := by
        rw [dampedPartialSum_eq_sum_finset 0 hsupp_diff]
        have hemp : G.filter (· ≤ u) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun s hs ↦ not_le.mpr (hlt s hs)
        rw [hemp, Finset.sum_empty]
      rw [h0]; exact zero_le_one
  refine alexiewiczNorm_le_iff.mpr fun u ↦ ?_
  rw [abs_le]
  refine ⟨?_, hupper η ν hν u⟩
  have hneg_ν : alexiewiczNorm 0 (-ν) ≤ 1 := by rwa [alexiewiczNorm_neg]
  have hneg_up := hupper (-η) (-ν) hneg_ν u
  have hneg_eq : lif .resetToMod 1 0 (-η + -ν) - lif .resetToMod 1 0 (-η) =
      -(lif .resetToMod 1 0 (η + ν) - lif .resetToMod 1 0 η) := by
    rw [← neg_add, lif_neg _ zero_lt_one, lif_neg _ zero_lt_one]
    abel
  rw [hneg_eq, dampedPartialSum_neg] at hneg_up
  linarith

/-- Lemma 2 (Eq. (27), case `α = 0`): for `resetToMod` LIF with `ϑ > 0` and
`‖ν‖_{A, 0} ≤ ϑ`, `‖LIF_{ϑ, 0}(η + ν) - LIF_{ϑ, 0}(η)‖_{A, 0} ≤ ϑ`. -/
theorem lif_additive_bound_zero {ϑ : ℝ} (hϑ : 0 < ϑ) (η ν : ℝ →₀ ℝ)
    (hν : alexiewiczNorm 0 ν ≤ ϑ) :
    alexiewiczNorm 0 (lif .resetToMod ϑ 0 (η + ν) - lif .resetToMod ϑ 0 η) ≤ ϑ := by
  let η₁ := ϑ⁻¹ • η
  let ν₁ := ϑ⁻¹ • ν
  have hν₁ : alexiewiczNorm 0 ν₁ ≤ 1 := by
    dsimp only [ν₁]
    rw [alexiewiczNorm_smul, abs_of_pos (inv_pos.mpr hϑ)]
    exact (mul_le_mul_of_nonneg_left hν (inv_nonneg.mpr hϑ.le)).trans
      (inv_mul_cancel₀ hϑ.ne').le
  have hscale : lif .resetToMod ϑ 0 (η + ν) - lif .resetToMod ϑ 0 η =
      ϑ • (lif .resetToMod 1 0 (η₁ + ν₁) - lif .resetToMod 1 0 η₁) := by
    have h1 := lif_scale .resetToMod hϑ zero_lt_one 0 (η₁ + ν₁)
    have h2 := lif_scale .resetToMod hϑ zero_lt_one 0 η₁
    rw [mul_one, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hϑ.ne', one_smul, one_smul] at h1
    rw [mul_one, smul_smul, mul_inv_cancel₀ hϑ.ne', one_smul] at h2
    rw [h1, h2, smul_sub]
  rw [hscale, alexiewiczNorm_smul, abs_of_pos hϑ]
  calc
    ϑ * alexiewiczNorm 0 (lif .resetToMod 1 0 (η₁ + ν₁) - lif .resetToMod 1 0 η₁)
      ≤ ϑ * 1 := mul_le_mul_of_nonneg_left (lif_additive_bound_zero_one η₁ ν₁ hν₁) hϑ.le
    _ = ϑ := mul_one ϑ

/-- Lemma: for `resetToMod` LIF with `ϑ > 0`,
`α ∈ {0, ⊤}`, and `‖ν‖_{A, α} ≤ ϑ`, `‖LIF_{ϑ, α}(η + ν) - LIF_{ϑ, α}(η)‖_{A, α} ≤ ϑ`. -/
theorem lif_additive_bound {ϑ : ℝ} (hϑ : 0 < ϑ) {α : ℝ≥0∞} (hα : α = 0 ∨ α = ⊤)
    (η ν : ℝ →₀ ℝ) (hν : alexiewiczNorm α ν ≤ ϑ) :
    alexiewiczNorm α (lif .resetToMod ϑ α (η + ν) - lif .resetToMod ϑ α η) ≤ ϑ := by
  rcases hα with rfl | rfl
  · exact lif_additive_bound_zero hϑ η ν hν
  · exact lif_additive_bound_top hϑ η ν hν

/-! ### Lipschitz-Style Amplification Constant `γ(α)` -/

/-- Optimal threshold-independent Lipschitz-style constant `γ(α)`. -/
@[nolint defsWithUnderscore]
noncomputable def lifLipConst (α : ℝ≥0∞) : ℝ :=
  sSup (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
    alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
      (Nat.ceil (alexiewiczNorm α p.2) : ℝ))

theorem lifLipConst_def (α : ℝ≥0∞) :
    lifLipConst α =
      sSup (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
        alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
          (Nat.ceil (alexiewiczNorm α p.2) : ℝ)) := by
  rfl

private lemma lifLipConst_term_le_three (α : ℝ≥0∞) (η ν : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif .resetToMod 1 α (η + ν) - lif .resetToMod 1 α η) /
      (Nat.ceil (alexiewiczNorm α ν) : ℝ) ≤ 3 := by
  by_cases hν : ν = 0
  · subst hν
    rw [add_zero, sub_self, alexiewiczNorm_zero, zero_div]
    norm_num
  · have hnorm_pos : 0 < alexiewiczNorm α ν :=
      lt_of_le_of_ne (alexiewiczNorm_nonneg α ν) (Ne.symm (mt alexiewiczNorm_eq_zero.mp hν))
    let m : ℕ := Nat.ceil (alexiewiczNorm α ν)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr hnorm_pos
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hnorm_le_m : alexiewiczNorm α ν ≤ (m : ℝ) := Nat.le_ceil _
    have hq1 : alexiewiczNorm α (lif .resetToMod 1 α (η + ν) - (η + ν)) ≤ 1 :=
      (lif_resetToMod_quantization zero_lt_one α (η + ν)).le
    have hq2 : alexiewiczNorm α (η - lif .resetToMod 1 α η) ≤ 1 := by
      rw [alexiewiczNorm_sub_comm]
      exact (lif_resetToMod_quantization zero_lt_one α η).le
    have hnum : alexiewiczNorm α (lif .resetToMod 1 α (η + ν) - lif .resetToMod 1 α η) ≤
        3 * (m : ℝ) := by
      let a := lif .resetToMod 1 α (η + ν) - (η + ν)
      let b := η - lif .resetToMod 1 α η
      have hdecomp : lif .resetToMod 1 α (η + ν) - lif .resetToMod 1 α η = (a + ν) + b := by
        dsimp only [a, b]; abel
      have htri1 := alexiewiczNorm_add_le α (a + ν) b
      have htri2 := alexiewiczNorm_add_le α a ν
      rw [hdecomp]
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr hnum

private lemma lifLipConst_bddAbove (α : ℝ≥0∞) :
    BddAbove (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
      alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
        (Nat.ceil (alexiewiczNorm α p.2) : ℝ)) := by
  refine ⟨3, ?_⟩
  rintro _ ⟨⟨η, ν⟩, rfl⟩
  exact lifLipConst_term_le_three α η ν

theorem lifLipConst_nonneg (α : ℝ≥0∞) : 0 ≤ lifLipConst α := by
  have hmem : (0 : ℝ) ∈ Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
      alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
        (Nat.ceil (alexiewiczNorm α p.2) : ℝ) :=
    ⟨(0, 0), by simp only [add_zero, sub_self, alexiewiczNorm_zero, zero_div]⟩
  exact le_csSup (lifLipConst_bddAbove α) hmem

/-- Universal upper bound `γ(α) ≤ 3` for all `α ∈ [0, ∞]`. -/
theorem lifLipConst_le_three (α : ℝ≥0∞) : lifLipConst α ≤ 3 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨η, ν⟩, rfl⟩
  exact lifLipConst_term_le_three α η ν

private lemma lifLipConst_scaled_term {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η ν : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif .resetToMod ϑ α (η + ν) - lif .resetToMod ϑ α η) /
      ((Nat.ceil (alexiewiczNorm α ν / ϑ) : ℝ) * ϑ) =
    alexiewiczNorm α (lif .resetToMod 1 α (ϑ⁻¹ • η + ϑ⁻¹ • ν) -
      lif .resetToMod 1 α (ϑ⁻¹ • η)) /
      (Nat.ceil (alexiewiczNorm α (ϑ⁻¹ • ν)) : ℝ) := by
  have h1 := lif_scale .resetToMod hϑ zero_lt_one α (ϑ⁻¹ • η + ϑ⁻¹ • ν)
  have h2 := lif_scale .resetToMod hϑ zero_lt_one α (ϑ⁻¹ • η)
  rw [mul_one, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hϑ.ne', one_smul, one_smul] at h1
  rw [mul_one, smul_smul, mul_inv_cancel₀ hϑ.ne', one_smul] at h2
  rw [h1, h2, ← smul_sub, alexiewiczNorm_smul, abs_of_pos hϑ, alexiewiczNorm_smul,
    abs_of_pos (inv_pos.mpr hϑ), inv_mul_eq_div, mul_comm ϑ,
    mul_div_mul_right _ _ hϑ.ne']

/-- Scale invariance: the supremum ratio `ξ(ϑ, α)` equals
`γ(α) = ξ(1, α)` for every `ϑ > 0`. -/
theorem lifLipConst_eq_sSup_scaled {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) :
    sSup (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
      alexiewiczNorm α (lif .resetToMod ϑ α (p.1 + p.2) - lif .resetToMod ϑ α p.1) /
        ((Nat.ceil (alexiewiczNorm α p.2 / ϑ) : ℝ) * ϑ)) = lifLipConst α := by
  have hrange : (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
      alexiewiczNorm α (lif .resetToMod ϑ α (p.1 + p.2) - lif .resetToMod ϑ α p.1) /
        ((Nat.ceil (alexiewiczNorm α p.2 / ϑ) : ℝ) * ϑ)) =
      (Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
        alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
          (Nat.ceil (alexiewiczNorm α p.2) : ℝ)) := by
    ext y; simp only [Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨η, ν, rfl⟩; exact ⟨ϑ⁻¹ • η, ϑ⁻¹ • ν, (lifLipConst_scaled_term hϑ α η ν).symm⟩
    · rintro ⟨η', ν', rfl⟩
      refine ⟨ϑ • η', ϑ • ν', ?_⟩
      rw [lifLipConst_scaled_term hϑ α]
      simp [smul_smul, inv_mul_cancel₀ hϑ.ne']
  rw [hrange, lifLipConst_def]

/-- Theorem 3 (`AlexSNN.tex:720-734`): global Lipschitz-style
upper bound for a `resetToMod` LIF neuron with `ϑ > 0` and `α ∈ [0, ∞]`. -/
theorem lif_lipschitz_bound {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η ν : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif .resetToMod ϑ α (η + ν) - lif .resetToMod ϑ α η) ≤
      lifLipConst α * (Nat.ceil (alexiewiczNorm α ν / ϑ) : ℝ) * ϑ := by
  by_cases hν : ν = 0
  · subst hν
    simp only [add_zero, sub_self, alexiewiczNorm_zero, zero_div, Nat.ceil_zero, CharP.cast_eq_zero,
      mul_zero, zero_mul, le_refl]
  · have hnorm_pos : 0 < alexiewiczNorm α ν :=
      lt_of_le_of_ne (alexiewiczNorm_nonneg α ν) (Ne.symm (mt alexiewiczNorm_eq_zero.mp hν))
    let m : ℕ := Nat.ceil (alexiewiczNorm α ν / ϑ)
    have hden_pos : 0 < (m : ℝ) * ϑ :=
      mul_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hnorm_pos hϑ))) hϑ
    have hle_sSup : alexiewiczNorm α (lif .resetToMod ϑ α (η + ν) - lif .resetToMod ϑ α η) /
        ((m : ℝ) * ϑ) ≤ lifLipConst α := by
      rw [lifLipConst_scaled_term hϑ α η ν]
      exact le_csSup (lifLipConst_bddAbove α) ⟨(ϑ⁻¹ • η, ϑ⁻¹ • ν), rfl⟩
    have hmul := (div_le_iff₀ hden_pos).mp hle_sSup
    linarith [mul_assoc (lifLipConst α) (m : ℝ) ϑ]

/-- Supremum form of Theorem 3:
`sup_η ‖LIF_{ϑ, α}(η + ν) - LIF_{ϑ, α}(η)‖_{A, α} ≤ γ(α) ⌈‖ν‖_{A, α} / ϑ⌉ ϑ`. -/
theorem iSup_lif_lipschitz_bound {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (ν : ℝ →₀ ℝ) :
    (⨆ η : ℝ →₀ ℝ, alexiewiczNorm α (lif .resetToMod ϑ α (η + ν) - lif .resetToMod ϑ α η)) ≤
      lifLipConst α * (Nat.ceil (alexiewiczNorm α ν / ϑ) : ℝ) * ϑ :=
  ciSup_le fun η ↦ lif_lipschitz_bound hϑ α η ν

/-- Telescoping sub-additivity from unit-ball additive stability to
arbitrary `ν` (Lemma 2, cases `α ∈ {0, ⊤}`). -/
private lemma lifLipConst_eq_one_of_unit_bound (α : ℝ≥0∞)
    (hunit : ∀ η ν : ℝ →₀ ℝ, alexiewiczNorm α ν ≤ 1 →
      alexiewiczNorm α (lif .resetToMod 1 α (η + ν) - lif .resetToMod 1 α η) ≤ 1) :
    lifLipConst α = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨η, ν⟩, rfl⟩
    by_cases hν : ν = 0
    · subst hν
      simp only [add_zero, sub_self, alexiewiczNorm_zero, zero_div, zero_le_one]
    · have hnorm_pos : 0 < alexiewiczNorm α ν :=
        lt_of_le_of_ne (alexiewiczNorm_nonneg α ν) (Ne.symm (mt alexiewiczNorm_eq_zero.mp hν))
      let m : ℕ := Nat.ceil (alexiewiczNorm α ν)
      have hm_pos : 0 < m := Nat.ceil_pos.mpr hnorm_pos
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      let δ : ℝ →₀ ℝ := (m : ℝ)⁻¹ • ν
      have hδ_norm : alexiewiczNorm α δ ≤ 1 := by
        dsimp only [δ]
        rw [alexiewiczNorm_smul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hm_pos)),
          inv_mul_eq_div]
        exact (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.le_ceil _)
      have htele : ∀ k : ℕ,
          alexiewiczNorm α (lif .resetToMod 1 α (η + (k : ℝ) • δ) - lif .resetToMod 1 α η) ≤
            (k : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : η + ((k + 1 : ℕ) : ℝ) • δ = (η + (k : ℝ) • δ) + δ := by
            push_cast; rw [add_smul, one_smul, add_assoc]
          calc
            alexiewiczNorm α (lif .resetToMod 1 α (η + ((k + 1 : ℕ) : ℝ) • δ) -
                lif .resetToMod 1 α η)
              = alexiewiczNorm α ((lif .resetToMod 1 α ((η + (k : ℝ) • δ) + δ) -
                  lif .resetToMod 1 α (η + (k : ℝ) • δ)) +
                  (lif .resetToMod 1 α (η + (k : ℝ) • δ) - lif .resetToMod 1 α η)) := by
                    rw [hstep]; congr 1; abel
            _ ≤ alexiewiczNorm α (lif .resetToMod 1 α ((η + (k : ℝ) • δ) + δ) -
                  lif .resetToMod 1 α (η + (k : ℝ) • δ)) +
                alexiewiczNorm α (lif .resetToMod 1 α (η + (k : ℝ) • δ) -
                  lif .resetToMod 1 α η) := alexiewiczNorm_add_le α _ _
            _ ≤ 1 + (k : ℝ) := add_le_add (hunit _ δ hδ_norm) ih
            _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hmδ : (m : ℝ) • δ = ν := by
        dsimp only [δ]; rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
      have hm_bound := htele m
      rw [hmδ] at hm_bound
      exact (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr hm_bound
  · have hmem : (1 : ℝ) ∈ Set.range fun p : (ℝ →₀ ℝ) × (ℝ →₀ ℝ) ↦
        alexiewiczNorm α (lif .resetToMod 1 α (p.1 + p.2) - lif .resetToMod 1 α p.1) /
          (Nat.ceil (alexiewiczNorm α p.2) : ℝ) := by
      refine ⟨(0, Finsupp.single 0 1), ?_⟩
      dsimp only
      rw [zero_add, lif_zero, sub_zero, lif_single .resetToMod zero_lt_one α 0 1,
        fireSpike_resetToMod_eq zero_lt_one, div_one,
        show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast, Int.cast_one,
        one_mul, alexiewiczNorm_single, abs_one, Nat.ceil_one, Nat.cast_one, div_one]
    exact le_csSup (lifLipConst_bddAbove α) hmem

/-- Exact constant `γ(0) = 1`. -/
theorem lifLipConst_zero : lifLipConst 0 = 1 :=
  lifLipConst_eq_one_of_unit_bound 0 fun η ν hν ↦ lif_additive_bound_zero zero_lt_one η ν hν

/-- Exact constant `γ(⊤) = 1`. -/
theorem lifLipConst_top : lifLipConst ⊤ = 1 :=
  lifLipConst_eq_one_of_unit_bound ⊤ fun η ν hν ↦ lif_additive_bound_top zero_lt_one η ν hν

end Papers.arxiv_2305_05772
