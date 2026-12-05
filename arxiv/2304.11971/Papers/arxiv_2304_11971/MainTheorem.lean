module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_11971.SmallBeta
public import Papers.arxiv_2304_11971.LargeBeta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Instances.Nat

/-!
# Main Strong Switchover Theorem and Non-Vacuity Witness

Formalization of Theorem 2.14 (`t:main`) from
`swtichover_2023_april.tex`, combining the small-beta and
large-beta lower bounds under uniform second degree moment and induced edge-expansion hypotheses,
together with an elementary intended-domain non-vacuity witness constructed from random
permutation expanders. All results hold under standard Lean axioms.

## Main declarations

- **Average degree decomposition**: `avgDeg_univ_eq_add_compl`.
- **Main theorem (`t:main`)**: `isStrongSwitchover_of_edgeExpansion`.
- **Intended-domain non-vacuity witness**: `exists_nontrivial_strongSwitchover_witness`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - Theorem 2.14 (`t:main`, lines 481–496; proof lines 878–925):
    `isStrongSwitchover_of_edgeExpansion`.
-/

public section

namespace Papers.arxiv_2304_11971

section MainTheorem

/-- Partition formula expressing the global average degree as the convex combination of the
average degrees on a vertex subset `C` and its complement `Cᶜ`. -/
theorem avgDeg_univ_eq_add_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) :
    avgDeg G Finset.univ =
      ((C.card : ℝ) / (Fintype.card V : ℝ)) * avgDeg G C +
      ((Cᶜ.card : ℝ) / (Fintype.card V : ℝ)) * avgDeg G Cᶜ := by
  by_cases hV : Fintype.card V = 0
  · have hC : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v _
      exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
    have hCc : Cᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v _
      exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
    have hU : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp (by simpa using hV)
    simp [hU, hC]
  · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    have h := card_mul_avgDeg_univ_eq_add G C
    have hdiv := congrArg (fun x : ℝ ↦ x / (Fintype.card V : ℝ)) h
    rw [mul_div_cancel_left₀ _ hn_ne, add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
    exact hdiv

/-- Main strong switchover theorem: a sequence of finite graphs with `|V(G_m)| → ∞`, uniformly
bounded exterior average degree `≤ bmax`, central fraction `c_m ≤ 1 - ε`, seed fraction
`ε ≤ s_m ≤ (1 - c_m) c_m / 2`, eventual `(bmax + ε, q)` edge-expansion of the induced subgraph
`G_m[C_m]` for every `0 < q < 1 / 3`, and uniformly bounded second degree moment exhibits the
strong switchover phenomenon. -/
theorem isStrongSwitchover_of_edgeExpansion {V : ℕ → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (G : ∀ m, SimpleGraph (V m)) (C : ∀ m, Finset (V m)) (k : ℕ → ℕ)
    {bmax ε M : ℝ} (hε : 0 < ε)
    (hn_top : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (havg : ∀ᶠ m in Filter.atTop, avgDeg (G m) (C m)ᶜ ≤ bmax)
    (hc_hi : ∀ᶠ m in Filter.atTop,
      ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) ≤ 1 - ε)
    (hs_lo : ∀ᶠ m in Filter.atTop,
      ε ≤ (k m : ℝ) / (Fintype.card (V m) : ℝ))
    (hs_hi : ∀ᶠ m in Filter.atTop,
      (k m : ℝ) / (Fintype.card (V m) : ℝ) ≤
        (1 - ((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) *
          (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) / 2)
    (hexp : ∀ q : ℝ, 0 < q → q < 1 / 3 →
      ∀ᶠ m in Filter.atTop, HasEdgeExpansion ((G m).induce ((C m) : Set (V m))) (bmax + ε) q)
    (hsq : ∀ᶠ m in Filter.atTop, avgSqDeg (G m) Finset.univ ≤ M) :
    IsStrongSwitchover G C k := by
  have hbmax_nn : 0 ≤ bmax := by
    obtain ⟨m, hm⟩ := havg.exists
    exact (avgDeg_nonneg (G m) (C m)ᶜ).trans hm
  have hc_lo_and_diff : ∀ᶠ m in Filter.atTop,
      2 * ε ≤ ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) ∧
      ε ≤ ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) -
        (k m : ℝ) / (Fintype.card (V m) : ℝ) := by
    filter_upwards [hs_lo, hs_hi, hn_top.eventually_gt_atTop 0] with m hsm_lo hsm_hi hnm
    set c : ℝ := ((C m).card : ℝ) / (Fintype.card (V m) : ℝ)
    set s : ℝ := (k m : ℝ) / (Fintype.card (V m) : ℝ)
    have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hnm.le
    have hprod : (1 - c) * c / 2 ≤ c / 2 := by nlinarith
    have hs_le : s ≤ c / 2 := hsm_hi.trans hprod
    exact ⟨by linarith, by linarith⟩
  have hcs_lo : ∀ᶠ m in Filter.atTop,
      2 * ε - ε ≤ ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) -
        (k m : ℝ) / (Fintype.card (V m) : ℝ) := by
    filter_upwards [hc_lo_and_diff] with m hm
    linarith [hm.2]
  have h1mε_pos : 0 < 1 - ε := by
    obtain ⟨m, hhi, hlo, _⟩ := (hc_hi.and hc_lo_and_diff).exists
    linarith
  have h1mε_lt : 1 - ε < 1 := by linarith
  have hC_top : Filter.Tendsto (fun m ↦ ((C m).card : ℝ)) Filter.atTop Filter.atTop := by
    have hge : ∀ᶠ m in Filter.atTop,
        2 * ε * (Fintype.card (V m) : ℝ) ≤ ((C m).card : ℝ) := by
      filter_upwards [hc_lo_and_diff, hn_top.eventually_gt_atTop 0] with m hm hnm
      exact (le_div_iff₀ hnm).mp hm.1
    exact Filter.tendsto_atTop_mono' Filter.atTop hge
      (Filter.Tendsto.const_mul_atTop (by positivity) hn_top)
  obtain ⟨β₁, δ₁, hβ₁_mem, hδ₁_pos, hlarge⟩ :=
    eventually_expectedInfectedRand_sub_ge_of_largeBeta G C k hbmax_nn (by linarith) hε
      (by linarith) h1mε_pos h1mε_lt hn_top havg hs_lo hc_hi hcs_lo hexp
  have hexp4 : ∀ᶠ m in Filter.atTop,
      HasEdgeExpansion ((G m).induce ((C m) : Set (V m))) (bmax + ε) (1 / 4) :=
    hexp (1 / 4) (by norm_num) (by norm_num)
  have havgC_ev : ∀ᶠ m in Filter.atTop, 2 * bmax + ε ≤ avgDeg (G m) (C m) := by
    filter_upwards [hexp4, hC_top.eventually_ge_atTop (max 4 (4 * (bmax + ε) / ε))] with
      m hexpm hCm
    have hC4 : (4 : ℝ) ≤ ((C m).card : ℝ) := (le_max_left _ _).trans hCm
    have hC4_nat : 4 ≤ (C m).card := by exact_mod_cast hC4
    have hcard_eq : Fintype.card ((C m) : Set (V m)) = (C m).card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hN2 : 2 ≤ Fintype.card ((C m) : Set (V m)) := by omega
    have hqm : (1 / 4 : ℝ) * (Fintype.card ((C m) : Set (V m)) : ℝ) <
        ((Fintype.card ((C m) : Set (V m)) / 2 : ℕ) : ℝ) := by
      rw [hcard_eq]
      have hlt : (C m).card < 4 * ((C m).card / 2) := by omega
      have hlt' : ((C m).card : ℝ) < 4 * (((C m).card / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    have hclaim := avgDeg_ge_of_hasEdgeExpansion ((G m).induce ((C m) : Set (V m))) hexpm hN2 hqm
    have hind := avgDeg_induce_le_avgDeg (G m) (C m)
    rw [hcard_eq] at hclaim
    set r : ℝ := ((C m).card : ℝ)
    have hr_bound : 4 * (bmax + ε) / ε ≤ r := (le_max_right _ _).trans hCm
    have h4_le : 4 * (bmax + ε) ≤ ε * (r + 1) := by
      have h1 : 4 * (bmax + ε) ≤ ε * r := by
        have := (div_le_iff₀ hε).mp hr_bound
        linarith
      linarith
    have hrp1_pos : 0 < r + 1 := by linarith
    have hfrac : 2 * bmax + ε ≤ 2 * (bmax + ε) * (r - 1) / (r + 1) := by
      rw [le_div_iff₀ hrp1_pos]
      linarith
    exact hfrac.trans (hclaim.trans hind)
  have hsq_pos_ev : ∀ᶠ m in Filter.atTop, 0 < avgSqDeg (G m) Finset.univ := by
    filter_upwards [havgC_ev, hc_lo_and_diff, hn_top.eventually_gt_atTop 0] with m havgCm hcm hnm
    have hc_pos : 0 < ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) := by linarith [hcm.1]
    have havgC_pos : 0 < avgDeg (G m) (C m) := by linarith
    have hpart := avgDeg_univ_eq_add_compl (G m) (C m)
    have hcompl_nn : 0 ≤ (((C m)ᶜ.card : ℝ) / (Fintype.card (V m) : ℝ)) *
        avgDeg (G m) (C m)ᶜ :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnm.le) (avgDeg_nonneg (G m) (C m)ᶜ)
    have hV_pos : 0 < avgDeg (G m) Finset.univ := by
      rw [hpart]
      have : 0 < (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) * avgDeg (G m) (C m) :=
        mul_pos hc_pos havgC_pos
      linarith
    exact hV_pos.trans_le (avgDeg_le_avgSqDeg (G m) Finset.univ)
  have hM_pos : 0 < M := by
    obtain ⟨m, hpos, hle⟩ := (hsq_pos_ev.and hsq).exists
    exact hpos.trans_le hle
  let b₂ : ℝ := min (1 / 2) ((1 / 4) * ((ε ^ 2 / 2) / M) * ε)
  have hb₂_pos : 0 < b₂ := lt_min (by norm_num) (by positivity)
  have hb₂_lt : b₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let β₂ : unitInterval := ⟨b₂, ⟨hb₂_pos.le, hb₂_lt.le⟩⟩
  have hsmall : ∀ᶠ m in Filter.atTop,
      expectedInfectedRand (G m) β₂ (C m) (k m) -
        expectedInfectedRand (G m) β₂ Finset.univ (k m) ≥
        ((1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) * ε) * (Fintype.card (V m) : ℝ) := by
    filter_upwards [hn_top.eventually_ge_atTop (max 2 (1 / ε)), hC_top.eventually_ge_atTop 2,
      havg, hc_hi, hs_lo, hs_hi, hc_lo_and_diff, havgC_ev, hsq_pos_ev, hsq] with
      m hnm_ge hCm_ge havgm hc_him hs_lom hs_him hcm_lo havgCm hsq_posm hsqm
    set n : ℝ := (Fintype.card (V m) : ℝ)
    set r : ℝ := ((C m).card : ℝ)
    set c : ℝ := r / n
    set s : ℝ := (k m : ℝ) / n
    have hn_pos : 0 < n := by linarith [(le_max_left (2 : ℝ) (1 / ε)).trans hnm_ge]
    have hn_ge2 : (2 : ℝ) ≤ n := (le_max_left (2 : ℝ) (1 / ε)).trans hnm_ge
    have hC2 : 2 ≤ (C m).card :=
      (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_ofNat]; exact hCm_ge)
    have hk1 : 1 ≤ k m := by
      have h1 : 1 / ε ≤ n := (le_max_right (2 : ℝ) (1 / ε)).trans hnm_ge
      have h2 : 1 ≤ ε * n := by
        have := (div_le_iff₀ hε).mp h1
        linarith
      have h3 : ε * n ≤ (k m : ℝ) := (le_div_iff₀ hn_pos).mp hs_lom
      exact_mod_cast h2.trans h3
    have hkC : k m ≤ (C m).card := by
      have hlt : s < c := by linarith [hcm_lo.2]
      have hlt' : (k m : ℝ) < r := (div_lt_div_iff_of_pos_right hn_pos).mp hlt
      exact Nat.cast_le.mp (show ((k m : ℕ) : ℝ) ≤ ((C m).card : ℝ) from hlt'.le)
    have hrm1_pos : 0 < r - 1 := by linarith
    have hr_pos : 0 < r := by linarith
    have hnm1_pos : 0 < n - 1 := by linarith
    have hc_pos : 0 < c := by linarith [hcm_lo.1]
    have h1mc_ge : ε ≤ 1 - c := by linarith
    have hcompl_div : ((C m)ᶜ.card : ℝ) / n = 1 - c := by
      have hcard_c : (C m)ᶜ.card = Fintype.card (V m) - (C m).card := by
        simpa only [Finset.card_univ] using Finset.card_compl (C m)
      have hCn : (C m).card ≤ Fintype.card (V m) := by
        simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ (C m))
      have hcast : ((C m)ᶜ.card : ℝ) = n - r := by
        rw [hcard_c, Nat.cast_sub hCn]
      rw [hcast]
      dsimp only [c]
      field_simp [hn_pos.ne']
    have havgV_le : avgDeg (G m) Finset.univ ≤ c * avgDeg (G m) (C m) + (1 - c) * bmax := by
      rw [avgDeg_univ_eq_add_compl (G m) (C m), hcompl_div]
      have h1 : (1 - c) * avgDeg (G m) (C m)ᶜ ≤ (1 - c) * bmax :=
        mul_le_mul_of_nonneg_left havgm (by linarith)
      linarith
    have hCcoeff : 1 - s / c ≤ (r - (k m : ℝ)) / (r - 1) := by
      have h1 : (r - (k m : ℝ)) / r ≤ (r - (k m : ℝ)) / (r - 1) := by
        have hrk_nn : 0 ≤ r - (k m : ℝ) := by
          have : (k m : ℝ) ≤ r := Nat.cast_le.mpr hkC
          linarith
        exact div_le_div_of_nonneg_left hrk_nn hrm1_pos (by linarith)
      have h2 : 1 - s / c = (r - (k m : ℝ)) / r := by
        dsimp only [s, c]
        field_simp [hn_pos.ne', hr_pos.ne']
      linarith
    have hVcoeff : (n - (k m : ℝ)) / (n - 1) ≤ 1 := by
      rw [div_le_one hnm1_pos]
      have : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk1
      linarith
    have hs_div_c : s / c ≤ (1 - c) / 2 := by
      rw [div_le_iff₀ hc_pos]
      linarith
    have hdeg_gap : (r - (k m : ℝ)) / (r - 1) * avgDeg (G m) (C m) -
        (n - (k m : ℝ)) / (n - 1) * avgDeg (G m) Finset.univ ≥ ε ^ 2 / 2 := by
      have havgC_nn : 0 ≤ avgDeg (G m) (C m) := avgDeg_nonneg (G m) (C m)
      have havgV_nn : 0 ≤ avgDeg (G m) Finset.univ := avgDeg_nonneg (G m) Finset.univ
      have hterm1 : (1 - s / c) * avgDeg (G m) (C m) ≤
          (r - (k m : ℝ)) / (r - 1) * avgDeg (G m) (C m) :=
        mul_le_mul_of_nonneg_right hCcoeff havgC_nn
      have hterm2 : (n - (k m : ℝ)) / (n - 1) * avgDeg (G m) Finset.univ ≤
          avgDeg (G m) Finset.univ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hVcoeff havgV_nn
      have hterm3 : ((1 - c) / 2) * avgDeg (G m) (C m) ≤
          (1 - c - s / c) * avgDeg (G m) (C m) :=
        mul_le_mul_of_nonneg_right (by linarith) havgC_nn
      have hterm4 : ε * (ε / 2) ≤ (1 - c) * (avgDeg (G m) (C m) / 2 - bmax) :=
        mul_le_mul h1mc_ge (by linarith) (by positivity) (by linarith)
      linarith
    have hβ₂_le : (β₂ : ℝ) ≤ (1 / 4 : ℝ) * ((ε ^ 2 / 2) / avgSqDeg (G m) Finset.univ) * s := by
      have h1 : (β₂ : ℝ) ≤ (1 / 4) * ((ε ^ 2 / 2) / M) * ε := min_le_right _ _
      have h2 : (ε ^ 2 / 2) / M ≤ (ε ^ 2 / 2) / avgSqDeg (G m) Finset.univ :=
        div_le_div_of_nonneg_left (by positivity) hsq_posm hsqm
      have h3 : (1 / 4 : ℝ) * ((ε ^ 2 / 2) / M) * ε ≤
          (1 / 4 : ℝ) * ((ε ^ 2 / 2) / avgSqDeg (G m) Finset.univ) * s :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hs_lom hε.le (by positivity)
      exact h1.trans h3
    have hbd := expectedInfectedRand_sub_ge_of_smallBeta_density (G m) hC2 hk1 hkC
      (by positivity : (0 : ℝ) < ε ^ 2 / 2) hdeg_gap hb₂_pos hβ₂_le
    have hmono : ((1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) * ε) * n ≤
        (1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) * s * n := by
      have hcoef : 0 ≤ (1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_lom hcoef) hn_pos.le
      linarith
    exact hmono.trans hbd
  let δ : ℝ := min δ₁ ((1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) * ε)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  rw [isStrongSwitchover_def]
  refine ⟨δ, hδ_pos, fun _ ↦ β₁, fun _ ↦ β₂, ?_⟩
  filter_upwards [hlarge, hsmall] with m hlargem hsmallm
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le2 : δ ≤ (1 / 2) * (ε ^ 2 / 2) * (β₂ : ℝ) * ε := min_le_right _ _
  have hn_nn : 0 ≤ (Fintype.card (V m) : ℝ) := Nat.cast_nonneg _
  refine ⟨hβ₁_mem, ⟨hb₂_pos, hb₂_lt⟩, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hδ_le1 hn_nn
    linarith
  · have := mul_le_mul_of_nonneg_right hδ_le2 hn_nn
    linarith

end MainTheorem

section NonVacuityWitness

/-- Simple graph on `Fin N` formed as the union of 16 permutations (removing self-loops and
symmetrizing). -/
private def permGraph {N : ℕ} (π : Fin 16 → Equiv.Perm (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 16, π i u = v ∨ π i v = u
  symm := ⟨by
    rintro u v ⟨hne, i, h | h⟩
    · exact ⟨hne.symm, i, Or.inr h⟩
    · exact ⟨hne.symm, i, Or.inl h⟩⟩
  loopless := ⟨fun u hu ↦ hu.1 rfl⟩

/-- Every vertex in `permGraph π` has degree at most 32. -/
private theorem ncard_neighborSet_permGraph_le {N : ℕ} (π : Fin 16 → Equiv.Perm (Fin N))
    (v : Fin N) : ((permGraph π).neighborSet v).ncard ≤ 32 := by
  classical
  let S : Finset (Fin N) := Finset.univ.biUnion fun i : Fin 16 ↦ {π i v, (π i).symm v}
  have hsub : (permGraph π).neighborSet v ⊆ (S : Set (Fin N)) := by
    intro w hw
    rcases hw with ⟨_, i, h | h⟩
    · simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨i, Or.inl h.symm⟩
    · simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨i, Or.inr ((Equiv.symm_apply_eq (π i)).mpr h.symm).symm⟩
  have hcard : S.card ≤ 32 := by
    calc
      S.card ≤ ∑ i : Fin 16, ({π i v, (π i).symm v} : Finset (Fin N)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 16, 2 := Finset.sum_le_sum fun i _ ↦ Finset.card_le_two
      _ = 32 := by simp
  calc
    ((permGraph π).neighborSet v).ncard ≤ (S : Set (Fin N)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ 32 := hcard

/-- Permutations sending fewer than `|X| / 16` elements of `X` outside `X`. -/
private def badPerm {N : ℕ} (X : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ ↦ 16 * (X.filter fun u ↦ σ u ∉ X).card < X.card

/-- Each coordinate permutation `π i` injects the elements of `X` mapped outside `X` into the
edge boundary of `X` in `permGraph π`. -/
private theorem card_filter_notMem_le_edgeBoundarySet {N : ℕ}
    (π : Fin 16 → Equiv.Perm (Fin N)) (X : Finset (Fin N)) (i : Fin 16) :
    (X.filter fun u ↦ π i u ∉ X).card ≤
      ((permGraph π).edgeBoundarySet (X : Set (Fin N))).ncard := by
  let S : Finset (Fin N) := X.filter fun u ↦ π i u ∉ X
  have hmaps : Set.MapsTo (fun u ↦ s(u, π i u)) (S : Set (Fin N))
      ((permGraph π).edgeBoundarySet (X : Set (Fin N))) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [SimpleGraph.mem_edgeBoundarySet_mk]
    refine ⟨⟨?_, i, Or.inl rfl⟩, Or.inl ⟨hu.1, hu.2⟩⟩
    intro heq
    exact hu.2 (heq ▸ hu.1)
  have hinj : Set.InjOn (fun u ↦ s(u, π i u)) (S : Set (Fin N)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd (h ▸ hu₁.1) hu₂.2
  classical
  calc
    S.card = (S.image fun u ↦ s(u, π i u)).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((S.image fun u ↦ s(u, π i u) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ ((permGraph π).edgeBoundarySet (X : Set (Fin N))).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rw [Finset.coe_image]
      exact hmaps.image_subset

/-- For a permutation `σ`, the number of elements of `X` mapped outside `X` equals `|σ(X) \ X|`. -/
private theorem card_filter_notMem_eq_card_sdiff {N : ℕ} (X : Finset (Fin N))
    (σ : Equiv.Perm (Fin N)) :
    (X.filter fun u ↦ σ u ∉ X).card = (X.map σ.toEmbedding \ X).card := by
  have hset : X.map σ.toEmbedding \ X = (X.filter fun u ↦ σ u ∉ X).map σ.toEmbedding := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, ⟨hu, hy⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hσu⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hσu⟩
  rw [hset, Finset.card_map]

/-- The number of permutations mapping a `k`-subset `X` onto a fixed `k`-subset `Y` equals
`k! * (N - k)!`. -/
private theorem card_perm_map_eq {N : ℕ} (X Y : Finset (Fin N)) (hcard : X.card = Y.card) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ X.map σ.toEmbedding = Y).card =
      X.card.factorial * (N - X.card).factorial := by
  classical
  have hcardX : Fintype.card {u : Fin N // u ∈ X} = X.card := Fintype.card_coe X
  have hcardY : Fintype.card {v : Fin N // v ∈ Y} = Y.card := Fintype.card_coe Y
  have hcardXc : Fintype.card {u : Fin N // u ∉ X} = N - X.card := by
    have h1 : Fintype.card {u : Fin N // u ∈ Xᶜ} = Xᶜ.card := Fintype.card_coe Xᶜ
    have h2 : Xᶜ.card = N - X.card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_compl X
    have h3 : {u : Fin N // u ∉ X} ≃ {u : Fin N // u ∈ Xᶜ} :=
      Equiv.subtypeEquivRight fun u ↦ (Finset.mem_compl).symm
    rw [Fintype.card_congr h3, h1, h2]
  have hcardYc : Fintype.card {v : Fin N // v ∉ Y} = N - Y.card := by
    have h1 : Fintype.card {v : Fin N // v ∈ Yᶜ} = Yᶜ.card := Fintype.card_coe Yᶜ
    have h2 : Yᶜ.card = N - Y.card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_compl Y
    have h3 : {v : Fin N // v ∉ Y} ≃ {v : Fin N // v ∈ Yᶜ} :=
      Equiv.subtypeEquivRight fun v ↦ (Finset.mem_compl).symm
    rw [Fintype.card_congr h3, h1, h2]
  let e : {σ : Equiv.Perm (Fin N) // X.map σ.toEmbedding = Y} ≃
      ({u : Fin N // u ∈ X} ≃ {v : Fin N // v ∈ Y}) ×
      ({u : Fin N // u ∉ X} ≃ {v : Fin N // v ∉ Y}) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hiff : ∀ u : Fin N, u ∈ X ↔ σ u ∈ Y := by
          intro u
          rw [← hσ, Finset.mem_map]
          constructor
          · intro hu; exact ⟨u, hu, rfl⟩
          · rintro ⟨u', hu', h'⟩
            exact (σ.injective h') ▸ hu'
        (Equiv.subtypeEquiv σ hiff, Equiv.subtypeEquiv σ fun u ↦ not_congr (hiff u))
      invFun := fun ⟨e₁, e₂⟩ ↦
        let σ : Equiv.Perm (Fin N) :=
          (Equiv.sumCompl (· ∈ X)).symm.trans
            ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Y)))
        ⟨σ, by
          ext v
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have : σ u = (e₁ ⟨u, hu⟩).1 := by
              simp [σ, Equiv.sumCompl_symm_apply_of_pos hu]
            rw [this]
            exact (e₁ ⟨u, hu⟩).2
          · intro hv
            refine ⟨(e₁.symm ⟨v, hv⟩).1, (e₁.symm ⟨v, hv⟩).2, ?_⟩
            have hu : (e₁.symm ⟨v, hv⟩).1 ∈ X := (e₁.symm ⟨v, hv⟩).2
            simp [σ, Equiv.sumCompl_symm_apply_of_pos hu]⟩
      left_inv := by
        rintro ⟨σ, hσ⟩
        apply Subtype.ext
        ext u
        by_cases hu : u ∈ X
        · simp [Equiv.sumCompl_symm_apply_of_pos hu]
        · simp [Equiv.sumCompl_symm_apply_of_neg hu]
      right_inv := by
        rintro ⟨e₁, e₂⟩
        ext ⟨u, hu⟩
        · simp [Equiv.sumCompl_symm_apply_of_pos hu]
        · simp [Equiv.sumCompl_symm_apply_of_neg hu] }
  have hfib : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ X.map σ.toEmbedding = Y).card =
      Fintype.card {σ : Equiv.Perm (Fin N) // X.map σ.toEmbedding = Y} := by
    rw [Fintype.card_subtype]
  rw [hfib, Fintype.card_congr e, Fintype.card_prod]
  have eX : ({u : Fin N // u ∈ X} ≃ {v : Fin N // v ∈ Y}) ≃
      Equiv.Perm {u : Fin N // u ∈ X} :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (by omega))
  have eXc : ({u : Fin N // u ∉ X} ≃ {v : Fin N // v ∉ Y}) ≃
      Equiv.Perm {u : Fin N // u ∉ X} :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (by omega))
  rw [Fintype.card_congr eX, Fintype.card_congr eXc, Fintype.card_perm, Fintype.card_perm,
    hcardX, hcardXc]

/-- Number of `k`-subsets `Y` of `Fin N` having `|Y \ X| = t` equals `C(k, t) * C(N - k, t)`. -/
private theorem card_powersetCard_sdiff_eq {N : ℕ} (X : Finset (Fin N)) (t : ℕ)
    (ht : t ≤ X.card) :
    ((Finset.univ.powersetCard X.card).filter fun Y ↦ (Y \ X).card = t).card =
      X.card.choose t * (N - X.card).choose t := by
  let S := (Finset.univ.powersetCard X.card).filter fun Y ↦ (Y \ X).card = t
  let T := (X.powersetCard (X.card - t)) ×ˢ (Xᶜ.powersetCard t)
  have hcard_eq : S.card = T.card := by
    refine Finset.card_nbij (fun Y ↦ (Y ∩ X, Y \ X)) ?_ ?_ ?_
    · intro Y hY
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hY
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hsum : (Y ∩ X).card + (Y \ X).card = Y.card := Finset.card_inter_add_card_sdiff Y X
      refine ⟨⟨Finset.inter_subset_right, show (Y ∩ X).card = X.card - t by omega⟩, ⟨?_, hY.2⟩⟩
      intro v hv
      rw [Finset.mem_sdiff] at hv
      exact Finset.mem_compl.mpr hv.2
    · intro Y₁ _ Y₂ _ heq
      have h1 : Y₁ ∩ X = Y₂ ∩ X := congrArg Prod.fst heq
      have h2 : Y₁ \ X = Y₂ \ X := congrArg Prod.snd heq
      ext v
      by_cases hv : v ∈ X
      · have := Finset.ext_iff.mp h1 v
        simp only [Finset.mem_inter, hv, and_true] at this
        exact this
      · have := Finset.ext_iff.mp h2 v
        simp only [Finset.mem_sdiff, hv, not_false_eq_true, and_true] at this
        exact this
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        at hAB
      refine ⟨A ∪ B, ?_, ?_⟩
      · have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact (Finset.mem_compl.mp (hAB.2.1 hvB)) (hAB.1.1 hvA)
        have hdiff : (A ∪ B) \ X = B := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hvA | hvB, hvX⟩
            · exact absurd (hAB.1.1 hvA) hvX
            · exact hvB
          · intro hvB
            exact ⟨Or.inr hvB, Finset.mem_compl.mp (hAB.2.1 hvB)⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hdiff, hAB.2.2]⟩
        rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]
        omega
      · ext v
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hvA | hvB, hvX⟩
            · exact hvA
            · exact absurd hvX (Finset.mem_compl.mp (hAB.2.1 hvB))
          · intro hvA
            exact ⟨Or.inl hvA, hAB.1.1 hvA⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hvA | hvB, hvX⟩
            · exact absurd (hAB.1.1 hvA) hvX
            · exact hvB
          · intro hvB
            exact ⟨Or.inr hvB, Finset.mem_compl.mp (hAB.2.1 hvB)⟩
  rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Nat.choose_symm ht]
  have hXc : Xᶜ.card = N - X.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_compl X
  rw [hXc]

/-- Exact probability formula for `badPerm X` via hypergeometric counts. -/
private theorem badPerm_card_div_factorial {N : ℕ} (X : Finset (Fin N)) :
    ((badPerm X).card : ℝ) / (N.factorial : ℝ) =
      (∑ t ∈ (Finset.range (X.card + 1)).filter (fun t ↦ 16 * t < X.card),
        (X.card.choose t * (N - X.card).choose t : ℝ)) / (N.choose X.card : ℝ) := by
  let k := X.card
  let badSets : Finset (Finset (Fin N)) :=
    (Finset.univ.powersetCard k).filter fun Y ↦ 16 * (Y \ X).card < k
  have hmap_mem : ∀ σ ∈ badPerm X, X.map σ.toEmbedding ∈ badSets := by
    intro σ hσ
    rw [badPerm, Finset.mem_filter] at hσ
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by simp [k]⟩, ?_⟩
    rw [← card_filter_notMem_eq_card_sdiff X σ]
    exact hσ.2
  have hfib_sum : (badPerm X).card =
      ∑ Y ∈ badSets, ((badPerm X).filter fun σ ↦ X.map σ.toEmbedding = Y).card :=
    Finset.card_eq_sum_card_fiberwise hmap_mem
  have hfib_const : ∀ Y ∈ badSets,
      ((badPerm X).filter fun σ ↦ X.map σ.toEmbedding = Y).card =
        k.factorial * (N - k).factorial := by
    intro Y hY
    have hY' := Finset.mem_filter.mp hY
    have hYcard : X.card = Y.card := ((Finset.mem_powersetCard.mp hY'.1).2).symm
    have hfilt : ((badPerm X).filter fun σ ↦ X.map σ.toEmbedding = Y) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ X.map σ.toEmbedding = Y := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPerm]
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨?_, h⟩
        rw [card_filter_notMem_eq_card_sdiff X σ, h]
        exact hY'.2
    rw [hfilt, card_perm_map_eq X Y hYcard]
  have hbadPerm_card : (badPerm X).card = badSets.card * (k.factorial * (N - k).factorial) := by
    rw [hfib_sum, Finset.sum_congr rfl hfib_const, Finset.sum_const, smul_eq_mul]
  have hset_fib : badSets.card =
      ∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ 16 * t < k),
        k.choose t * (N - k).choose t := by
    have hmap2 : ∀ Y ∈ badSets, (Y \ X).card ∈
        (Finset.range (k + 1)).filter (fun t ↦ 16 * t < k) := by
      intro Y hY
      rw [Finset.mem_filter] at hY ⊢
      have hYcard : Y.card = k := (Finset.mem_powersetCard.mp hY.1).2
      have hle : (Y \ X).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hYcard.le
      exact ⟨Finset.mem_range.mpr (by omega), hY.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap2]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have hfilt2 : (badSets.filter fun Y ↦ (Y \ X).card = t) =
        (Finset.univ.powersetCard k).filter fun Y ↦ (Y \ X).card = t := by
      ext Y
      simp only [badSets, Finset.mem_filter]
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · rintro ⟨hY1, hY2⟩
        exact ⟨⟨hY1, hY2.symm ▸ ht.2⟩, hY2⟩
    rw [hfilt2, card_powersetCard_sdiff_eq X t (by omega)]
  have hk_le_N : k ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ X)
  have hchoose_mul : N.choose k * k.factorial * (N - k).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk_le_N
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by positivity
  have hNfact_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hchoose_ne : (N.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le_N).ne'
  rw [hbadPerm_card, hset_fib]
  have hcast : ((N.factorial : ℝ)) =
      (N.choose k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
    have : N.factorial = N.choose k * (k.factorial * (N - k).factorial) := by
      rw [← hchoose_mul, mul_assoc]
    exact_mod_cast this
  rw [hcast]
  dsimp only [k] at hchoose_ne hfact_pos ⊢
  push_cast
  field_simp [hchoose_ne, hfact_pos.ne']

/-- Lower bound `N ≤ C(N, k)` for `1 ≤ k ≤ N / 2`. -/
private theorem le_choose_of_le_half {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    N ≤ N.choose k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hih : N ≤ N.choose k := ih hk_pos (by omega)
      have hstep : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
        have hk_le : k + 1 ≤ N := by omega
        have hA := Nat.choose_mul_factorial_mul_factorial hk_le
        have hB := Nat.choose_mul_factorial_mul_factorial (show k ≤ N by omega)
        have hsub : N - k = (N - (k + 1)) + 1 := by omega
        have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        have hf2 : (N - k).factorial = (N - k) * (N - (k + 1)).factorial := by
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hmul : ((k + 1) * N.choose (k + 1)) * (k.factorial * (N - (k + 1)).factorial) =
            ((N - k) * N.choose k) * (k.factorial * (N - (k + 1)).factorial) := by
          calc
            ((k + 1) * N.choose (k + 1)) * (k.factorial * (N - (k + 1)).factorial)
                = N.choose (k + 1) * ((k + 1) * k.factorial) * (N - (k + 1)).factorial := by
                  ring
            _ = N.choose (k + 1) * (k + 1).factorial * (N - (k + 1)).factorial := by rw [hf1]
            _ = N.factorial := hA
            _ = N.choose k * k.factorial * (N - k).factorial := hB.symm
            _ = N.choose k * k.factorial * ((N - k) * (N - (k + 1)).factorial) := by rw [hf2]
            _ = ((N - k) * N.choose k) * (k.factorial * (N - (k + 1)).factorial) := by ring
        exact (Nat.mul_left_inj (mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _))).mp hmul
      have hle : N.choose k ≤ N.choose (k + 1) := by
        have hge : k + 1 ≤ N - k := by omega
        have hmul : (k + 1) * N.choose k ≤ (k + 1) * N.choose (k + 1) := by
          rw [hstep]
          exact Nat.mul_le_mul_right _ hge
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
      exact hih.trans hle

/-- Elementary upper bound `C(N, k) ≤ (6 * ((N - k) / k)) ^ k` for `1 ≤ k ≤ N / 2`. -/
private theorem choose_le_six_mul_div_pow {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    (N.choose k : ℝ) ≤ (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : N.choose k * k.factorial ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hdesc_r : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    exact_mod_cast hdesc
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle := Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem
    exact hle.trans hsum
  have hexp_le : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 k
  have hN_le : (N : ℝ) / (k : ℝ) ≤ 2 * (((N - k : ℕ) : ℝ) / (k : ℝ)) := by
    have hnat : N ≤ 2 * (N - k) := by omega
    have hreal : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by exact_mod_cast hnat
    calc
      (N : ℝ) / (k : ℝ) ≤ (2 * ((N - k : ℕ) : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right hreal hk_pos.le
      _ = 2 * (((N - k : ℕ) : ℝ) / (k : ℝ)) := by ring
  have hsplit : (N : ℝ) ^ k / (k.factorial : ℝ) =
      ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [hk_pos.ne', hfact_pos.ne']
  calc
    (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := hdesc_r
    _ = ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := hsplit
    _ ≤ (2 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k * (3 : ℝ) ^ k :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hN_le k) (hexp_term.trans hexp_le)
        (by positivity) (by positivity)
    _ = (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
      rw [← mul_pow]
      congr 1
      ring

/-- Key quantitative bound: for `N ≥ 3` and `1 ≤ |X| ≤ N / 2`, the 16th power of the bad
permutation fraction satisfies `C(N, |X|) * p^16 ≤ (1 / 4) / N`. -/
private theorem choose_mul_badPerm_prob_pow16_le {N : ℕ} (hN3 : 3 ≤ N) (X : Finset (Fin N))
    (hk1 : 1 ≤ X.card) (hk2 : 2 * X.card ≤ N) :
    (N.choose X.card : ℝ) * (((badPerm X).card : ℝ) / (N.factorial : ℝ)) ^ 16 ≤
      (1 / 4 : ℝ) / (N : ℝ) := by
  let k := X.card
  let p : ℝ := ((badPerm X).card : ℝ) / (N.factorial : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_ge_N : (N : ℝ) ≤ (N.choose k : ℝ) := by
    exact_mod_cast le_choose_of_le_half hk1 hk2
  have hC_ge_3 : (3 : ℝ) ≤ (N.choose k : ℝ) := (by exact_mod_cast hN3 : (3 : ℝ) ≤ N).trans hC_ge_N
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by linarith
  have hp_eq : p = (∑ t ∈ (Finset.range (k + 1)).filter (fun t ↦ 16 * t < k),
      (k.choose t * (N - k).choose t : ℝ)) / (N.choose k : ℝ) :=
    badPerm_card_div_factorial X
  by_cases hk16 : k < 16
  · have hfilt : (Finset.range (k + 1)).filter (fun t ↦ 16 * t < k) = {0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    have hp1 : p = 1 / (N.choose k : ℝ) := by
      rw [hp_eq, hfilt]
      simp
    have hpow14 : (4 : ℝ) ≤ (N.choose k : ℝ) ^ 14 := by
      have h1 : (3 : ℝ) ^ 14 ≤ (N.choose k : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hC_ge_3 14
      linarith [show (4 : ℝ) ≤ (3 : ℝ) ^ 14 by norm_num]
    have hpow15 : 4 * (N : ℝ) ≤ (N.choose k : ℝ) ^ 15 := by
      calc
        4 * (N : ℝ) ≤ (N.choose k : ℝ) ^ 14 * (N.choose k : ℝ) :=
          mul_le_mul hpow14 hC_ge_N hN_pos.le (by positivity)
        _ = (N.choose k : ℝ) ^ 15 := by ring
    have hlhs : (N.choose k : ℝ) * p ^ 16 = 1 / (N.choose k : ℝ) ^ 15 := by
      rw [hp1]
      field_simp [hC_pos.ne']
    rw [hlhs]
    calc
      1 / (N.choose k : ℝ) ^ 15 ≤ 1 / (4 * (N : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hpow15
      _ = (1 / 4 : ℝ) / (N : ℝ) := by ring
  · push Not at hk16
    let s : ℕ := (k - 1) / 16
    let M : ℕ := k / 4
    let f : ℕ → ℝ := fun r ↦ (k.choose r * (N - k).choose r : ℝ)
    let R : ℝ := 9 * (((N - k : ℕ) : ℝ) / (k : ℝ))
    have hsM : s ≤ M := by omega
    have h8Ms : k ≤ 8 * (M - s) := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_ge9 : 9 ≤ R := by
      have h1 : (k : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast (show k ≤ N - k by omega)
      have h2 : 1 ≤ ((N - k : ℕ) : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr h1
      dsimp only [R]
      linarith
    have hR_pos : 0 < R := by linarith
    have hstep : ∀ r : ℕ, r < M → R * f r ≤ f (r + 1) := by
      intro r hr
      have h4r : 4 * (r + 1) ≤ k := by omega
      have hkr : 3 * k ≤ 4 * (k - r) := by omega
      have hNkr : 3 * (N - k) ≤ 4 * (N - k - r) := by omega
      have hch1 : (r + 1) * k.choose (r + 1) = (k - r) * k.choose r := by
        have hA := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ k by omega)
        have hB := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
        have hsub : k - r = (k - (r + 1)) + 1 := by omega
        have hf1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        have hf2 : (k - r).factorial = (k - r) * (k - (r + 1)).factorial := by
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hmul : ((r + 1) * k.choose (r + 1)) * (r.factorial * (k - (r + 1)).factorial) =
            ((k - r) * k.choose r) * (r.factorial * (k - (r + 1)).factorial) := by
          calc
            ((r + 1) * k.choose (r + 1)) * (r.factorial * (k - (r + 1)).factorial)
                = k.choose (r + 1) * ((r + 1) * r.factorial) * (k - (r + 1)).factorial := by ring
            _ = k.choose (r + 1) * (r + 1).factorial * (k - (r + 1)).factorial := by rw [hf1]
            _ = k.factorial := hA
            _ = k.choose r * r.factorial * (k - r).factorial := hB.symm
            _ = k.choose r * r.factorial * ((k - r) * (k - (r + 1)).factorial) := by rw [hf2]
            _ = ((k - r) * k.choose r) * (r.factorial * (k - (r + 1)).factorial) := by ring
        exact (Nat.mul_left_inj (mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _))).mp hmul
      have hch2 : (r + 1) * (N - k).choose (r + 1) = (N - k - r) * (N - k).choose r := by
        have hA := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ N - k by omega)
        have hB := Nat.choose_mul_factorial_mul_factorial (show r ≤ N - k by omega)
        have hsub : N - k - r = (N - k - (r + 1)) + 1 := by omega
        have hf1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        have hf2 : (N - k - r).factorial = (N - k - r) * (N - k - (r + 1)).factorial := by
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hmul : ((r + 1) * (N - k).choose (r + 1)) *
              (r.factorial * (N - k - (r + 1)).factorial) =
            ((N - k - r) * (N - k).choose r) *
              (r.factorial * (N - k - (r + 1)).factorial) := by
          calc
            ((r + 1) * (N - k).choose (r + 1)) * (r.factorial * (N - k - (r + 1)).factorial)
                = (N - k).choose (r + 1) * ((r + 1) * r.factorial) *
                    (N - k - (r + 1)).factorial := by ring
            _ = (N - k).choose (r + 1) * (r + 1).factorial *
                  (N - k - (r + 1)).factorial := by rw [hf1]
            _ = (N - k).factorial := hA
            _ = (N - k).choose r * r.factorial * (N - k - r).factorial := hB.symm
            _ = (N - k).choose r * r.factorial *
                  ((N - k - r) * (N - k - (r + 1)).factorial) := by rw [hf2]
            _ = ((N - k - r) * (N - k).choose r) *
                  (r.factorial * (N - k - (r + 1)).factorial) := by ring
        exact (Nat.mul_left_inj (mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _))).mp hmul
      have hnat_ineq : 9 * k * (N - k) * (k.choose r * (N - k).choose r) ≤
          k * k * (k.choose (r + 1) * (N - k).choose (r + 1)) := by
        have h1 : 9 * k * (N - k) ≤ (4 * (k - r)) * (4 * (N - k - r)) := by
          calc
            9 * k * (N - k) = (3 * k) * (3 * (N - k)) := by ring
            _ ≤ (4 * (k - r)) * (4 * (N - k - r)) := Nat.mul_le_mul hkr hNkr
        have h2 : (4 * (r + 1)) * (4 * (r + 1)) ≤ k * k := Nat.mul_le_mul h4r h4r
        calc
          9 * k * (N - k) * (k.choose r * (N - k).choose r)
              ≤ (4 * (k - r)) * (4 * (N - k - r)) * (k.choose r * (N - k).choose r) :=
            Nat.mul_le_mul_right _ h1
          _ = 16 * (((k - r) * k.choose r) * ((N - k - r) * (N - k).choose r)) := by ring
          _ = 16 * (((r + 1) * k.choose (r + 1)) * ((r + 1) * (N - k).choose (r + 1))) := by
            rw [hch1, hch2]
          _ = ((4 * (r + 1)) * (4 * (r + 1))) *
                (k.choose (r + 1) * (N - k).choose (r + 1)) := by ring
          _ ≤ k * k * (k.choose (r + 1) * (N - k).choose (r + 1)) :=
            Nat.mul_le_mul_right _ h2
      have hreal : 9 * (k : ℝ) * ((N - k : ℕ) : ℝ) * f r ≤ (k : ℝ) * (k : ℝ) * f (r + 1) := by
        dsimp only [f]
        exact_mod_cast hnat_ineq
      have hkk_pos : 0 < (k : ℝ) * (k : ℝ) := mul_pos hk_pos hk_pos
      have hdiv : (9 * (k : ℝ) * ((N - k : ℕ) : ℝ) * f r) / ((k : ℝ) * (k : ℝ)) ≤ f (r + 1) :=
        (div_le_iff₀' hkk_pos).mpr hreal
      have hEq : (9 * (k : ℝ) * ((N - k : ℕ) : ℝ) * f r) / ((k : ℝ) * (k : ℝ)) = R * f r := by
        dsimp only [R]
        field_simp [hk_pos.ne']
      linarith
    have hsum_le : ∀ j : ℕ, j ≤ s → ∑ t ∈ Finset.range (j + 1), f t ≤ 2 * f j := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Finset.sum_range_one]
        have : 0 ≤ f 0 := by positivity
        linarith
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ]
        have h1 : ∑ t ∈ Finset.range (j + 1), f t ≤ 2 * f j := ih (by omega)
        have h2 : R * f j ≤ f (j + 1) := hstep j (by omega)
        have hf_nn : 0 ≤ f j := by positivity
        have h3 : 2 * f j ≤ R * f j := mul_le_mul_of_nonneg_right (by linarith) hf_nn
        linarith
    have hpow_le : ∀ d : ℕ, s + d ≤ M → R ^ d * f s ≤ f (s + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hd
        have h1 : R ^ d * f s ≤ f (s + d) := ih (by omega)
        have h2 : R * f (s + d) ≤ f (s + d + 1) := hstep (s + d) (by omega)
        have h3 : R ^ (d + 1) * f s = R * (R ^ d * f s) := by ring
        rw [h3, ← add_assoc]
        exact (mul_le_mul_of_nonneg_left h1 hR_pos.le).trans h2
    have hfs_bound : R ^ (M - s) * f s ≤ f M := by
      have h := hpow_le (M - s) (by omega)
      rwa [Nat.add_sub_of_le hsM] at h
    have hfM_le : f M ≤ (N.choose k : ℝ) := by
      have hnat : k.choose M * (N - k).choose M ≤ N.choose k := by
        have hv : N.choose k =
            ∑ i ∈ Finset.antidiagonal k, k.choose i.1 * (N - k).choose i.2 := by
          have hadd : k + (N - k) = N := Nat.add_sub_of_le (by omega)
          conv_lhs => rw [← hadd]
          exact Nat.add_choose_eq k (N - k) k
        rw [hv, ← Nat.choose_symm (show M ≤ k by omega)]
        exact Finset.single_le_sum (a := (k - M, M))
          (f := fun i : ℕ × ℕ ↦ k.choose i.1 * (N - k).choose i.2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal.mpr (by omega))
      dsimp only [f]
      exact_mod_cast hnat
    have hfilt_eq : (Finset.range (k + 1)).filter (fun t ↦ 16 * t < k) = Finset.range (s + 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, s]
      omega
    have hp_le : p ≤ 2 / R ^ (M - s) := by
      rw [hp_eq, hfilt_eq]
      have hnum : ∑ t ∈ Finset.range (s + 1), f t ≤ 2 * (N.choose k : ℝ) / R ^ (M - s) := by
        have h1 : ∑ t ∈ Finset.range (s + 1), f t ≤ 2 * f s := hsum_le s le_rfl
        have h2 : f s ≤ (N.choose k : ℝ) / R ^ (M - s) := by
          rw [le_div_iff₀ (pow_pos hR_pos _)]
          linarith [hfs_bound.trans hfM_le]
        calc
          ∑ t ∈ Finset.range (s + 1), f t ≤ 2 * f s := h1
          _ ≤ 2 * ((N.choose k : ℝ) / R ^ (M - s)) := by linarith
          _ = 2 * (N.choose k : ℝ) / R ^ (M - s) := by ring
      calc
        (∑ t ∈ Finset.range (s + 1), f t) / (N.choose k : ℝ)
            ≤ (2 * (N.choose k : ℝ) / R ^ (M - s)) / (N.choose k : ℝ) :=
          div_le_div_of_nonneg_right hnum hC_pos.le
        _ = 2 / R ^ (M - s) := by field_simp [hC_pos.ne']
    have hp_nn : 0 ≤ p := by positivity
    have hp8_le : p ^ 8 ≤ (1 / 2 : ℝ) / (N.choose k : ℝ) := by
      have h1 : p ^ 8 ≤ (2 / R ^ (M - s)) ^ 8 := pow_le_pow_left₀ hp_nn hp_le 8
      have h2 : (2 / R ^ (M - s)) ^ 8 = (2 : ℝ) ^ 8 / R ^ (8 * (M - s)) := by
        rw [div_pow, ← pow_mul, mul_comm (M - s) 8]
      have h3 : R ^ k ≤ R ^ (8 * (M - s)) :=
        pow_le_pow_right₀ (by linarith) h8Ms
      have h4 : (2 : ℝ) ^ 8 / R ^ (8 * (M - s)) ≤ (2 : ℝ) ^ 8 / R ^ k :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hR_pos k) h3
      have hR_split : R ^ k = (3 / 2 : ℝ) ^ k * (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
        rw [← mul_pow]
        congr 1
        dsimp only [R]
        ring
      have hch_ub : (N.choose k : ℝ) ≤ (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k :=
        choose_le_six_mul_div_pow hk1 hk2
      have hconst : (2 : ℝ) ^ 8 * (2 / 3 : ℝ) ^ k ≤ 1 / 2 := by
        have hpow_dec : (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ 16 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk16
        have hnum : (2 : ℝ) ^ 8 * (2 / 3 : ℝ) ^ 16 ≤ 1 / 2 := by norm_num
        linarith [mul_le_mul_of_nonneg_left hpow_dec (by positivity : (0 : ℝ) ≤ 2 ^ 8)]
      have h5 : (2 : ℝ) ^ 8 / R ^ k ≤ (1 / 2 : ℝ) / (N.choose k : ℝ) := by
        rw [hR_split]
        have hden_le : (3 / 2 : ℝ) ^ k * (N.choose k : ℝ) ≤
            (3 / 2 : ℝ) ^ k * (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left hch_ub (by positivity)
        have hstep1 : (2 : ℝ) ^ 8 / ((3 / 2 : ℝ) ^ k * (6 * (((N - k : ℕ) : ℝ) / (k : ℝ))) ^ k) ≤
            (2 : ℝ) ^ 8 / ((3 / 2 : ℝ) ^ k * (N.choose k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        have hstep2 : (2 : ℝ) ^ 8 / ((3 / 2 : ℝ) ^ k * (N.choose k : ℝ)) =
            ((2 : ℝ) ^ 8 * (2 / 3 : ℝ) ^ k) / (N.choose k : ℝ) := by
          have hinv : (2 / 3 : ℝ) ^ k = ((3 / 2 : ℝ) ^ k)⁻¹ := by
            rw [← inv_pow]
            norm_num
          rw [hinv]
          field_simp [hC_pos.ne']
        exact hstep1.trans (hstep2.le.trans (div_le_div_of_nonneg_right hconst hC_pos.le))
      exact h1.trans (h2.le.trans (h4.trans h5))
    have hp16_le : p ^ 16 ≤ ((1 / 2 : ℝ) / (N.choose k : ℝ)) ^ 2 := by
      have : p ^ 16 = (p ^ 8) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hp8_le 2
    calc
      (N.choose k : ℝ) * p ^ 16
          ≤ (N.choose k : ℝ) * ((1 / 2 : ℝ) / (N.choose k : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hp16_le hC_pos.le
      _ = (1 / 4 : ℝ) / (N.choose k : ℝ) := by field_simp [hC_pos.ne']; ring
      _ ≤ (1 / 4 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_left (by norm_num) hN_pos hC_ge_N

/-- Elementary finite-counting existence of a bounded-degree expander on `Fin N` for `N ≥ 3`. -/
private theorem exists_bounded_expander (N : ℕ) (hN3 : 3 ≤ N) :
    ∃ H : SimpleGraph (Fin N),
      HasEdgeExpansion H (1 / 16) 0 ∧
      ∀ v : Fin N, (H.neighborSet v).ncard ≤ 32 := by
  classical
  let badTuples : Finset (Fin 16 → Equiv.Perm (Fin N)) :=
    (Finset.Icc 1 (N / 2)).biUnion fun k ↦
      ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun X ↦
        Fintype.piFinset (fun _ : Fin 16 ↦ badPerm X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) ^ 16 := by positivity
  have hcard_lt : badTuples.card < Fintype.card (Fin 16 → Equiv.Perm (Fin N)) := by
    have htotal : Fintype.card (Fin 16 → Equiv.Perm (Fin N)) = N.factorial ^ 16 := by
      simp [Fintype.card_pi, Fintype.card_perm]
    rw [htotal]
    suffices h : (badTuples.card : ℝ) / ((N.factorial : ℝ) ^ 16) < 1 by
      have h1 : (badTuples.card : ℝ) < (N.factorial : ℝ) ^ 16 := (div_lt_one hfact_pos).mp h
      exact_mod_cast h1
    have hbad_le : (badTuples.card : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (N / 2),
          ∑ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            ((badPerm X).card : ℝ) ^ 16 := by
      have hnat : badTuples.card ≤
          ∑ k ∈ Finset.Icc 1 (N / 2),
            ∑ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              (badPerm X).card ^ 16 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ ↦ ?_)
        simp [Fintype.card_piFinset]
      exact_mod_cast hnat
    calc
      (badTuples.card : ℝ) / (N.factorial : ℝ) ^ 16
          ≤ (∑ k ∈ Finset.Icc 1 (N / 2),
              ∑ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
                ((badPerm X).card : ℝ) ^ 16) / (N.factorial : ℝ) ^ 16 :=
        div_le_div_of_nonneg_right hbad_le hfact_pos.le
      _ = ∑ k ∈ Finset.Icc 1 (N / 2),
            ∑ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              (((badPerm X).card : ℝ) / (N.factorial : ℝ)) ^ 16 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [div_pow]
      _ ≤ ∑ k ∈ Finset.Icc 1 (N / 2), (1 / 4 : ℝ) / (N : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hC_pos : (0 : ℝ) < (N.choose k : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hterm : ∀ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (((badPerm X).card : ℝ) / (N.factorial : ℝ)) ^ 16 ≤
              ((1 / 4 : ℝ) / (N : ℝ)) / (N.choose k : ℝ) := by
          intro X hX
          have hXcard : X.card = k := (Finset.mem_powersetCard.mp hX).2
          have hbd := choose_mul_badPerm_prob_pow16_le hN3 X (by omega) (by omega)
          rw [hXcard] at hbd
          rw [le_div_iff₀' hC_pos]
          exact hbd
        calc
          ∑ X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              (((badPerm X).card : ℝ) / (N.factorial : ℝ)) ^ 16
              ≤ ∑ _X ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
                  ((1 / 4 : ℝ) / (N : ℝ)) / (N.choose k : ℝ) :=
            Finset.sum_le_sum hterm
          _ = (((Finset.univ : Finset (Fin N)).powersetCard k).card : ℝ) *
                (((1 / 4 : ℝ) / (N : ℝ)) / (N.choose k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = (1 / 4 : ℝ) / (N : ℝ) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            field_simp [hC_pos.ne']
      _ = ((Finset.Icc 1 (N / 2)).card : ℝ) * ((1 / 4 : ℝ) / (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((1 / 4 : ℝ) / (N : ℝ)) := by
        have hIcc : ((Finset.Icc 1 (N / 2)).card : ℝ) ≤ (N : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show N / 2 + 1 - 1 ≤ N by omega)
        exact mul_le_mul_of_nonneg_right hIcc (by positivity)
      _ = 1 / 4 := by field_simp [hN_pos.ne']
      _ < 1 := by norm_num
  have hlt_univ : badTuples.card < (Finset.univ : Finset (Fin 16 → Equiv.Perm (Fin N))).card := by
    simpa only [Finset.card_univ] using hcard_lt
  obtain ⟨π, -, hπ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨permGraph π, ?_, ncard_neighborSet_permGraph_le π⟩
  rw [hasEdgeExpansion_iff]
  refine ⟨by norm_num, le_rfl, by norm_num, fun X hXlo hXhi ↦ ?_⟩
  rw [zero_mul] at hXlo
  have hX1 : 1 ≤ X.card := by
    have : 0 < X.card := by exact_mod_cast hXlo
    omega
  have hXhalf : X.card ≤ N / 2 := by
    rw [Fintype.card_fin] at hXhi
    have : 2 * (X.card : ℝ) ≤ (N : ℝ) := by linarith
    have : 2 * X.card ≤ N := by exact_mod_cast this
    omega
  by_contra hlt
  push Not at hlt
  have hlt_nat : 16 * ((permGraph π).edgeBoundarySet (X : Set (Fin N))).ncard < X.card := by
    have : 16 * (((permGraph π).edgeBoundarySet (X : Set (Fin N))).ncard : ℝ) < (X.card : ℝ) := by
      linarith
    exact_mod_cast this
  have hmem : π ∈ badTuples := by
    rw [Finset.mem_biUnion]
    refine ⟨X.card, Finset.mem_Icc.mpr ⟨hX1, hXhalf⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [badPerm, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle := card_filter_notMem_le_edgeBoundarySet π X i
    omega
  exact hπ_not hmem

/-- Edge-expansion transfers across graph isomorphisms. -/
private theorem hasEdgeExpansion_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {a q : ℝ}
    (hH : HasEdgeExpansion H a q) : HasEdgeExpansion G a q := by
  classical
  rw [hasEdgeExpansion_iff] at hH ⊢
  refine ⟨hH.1, hH.2.1, hH.2.2.1, fun X hXlo hXhi ↦ ?_⟩
  let Y : Finset W := X.map e.toEquiv.toEmbedding
  have hcard_eq : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hYcard : Y.card = X.card := Finset.card_map _
  have hYlo : q * (Fintype.card W : ℝ) < (Y.card : ℝ) := by
    simpa only [hcard_eq, hYcard] using hXlo
  have hYhi : (Y.card : ℝ) ≤ (Fintype.card W : ℝ) / 2 := by
    simpa only [hcard_eq, hYcard] using hXhi
  have hbd := hH.2.2.2 Y hYlo hYhi
  have hncard : (H.edgeBoundarySet (Y : Set W)).ncard =
      (G.edgeBoundarySet (X : Set V)).ncard := by
    refine Set.ncard_congr (fun s _ ↦ Sym2.map e.symm s) ?_ ?_ ?_
    · intro s hs
      refine Sym2.ind (fun u v h ↦ ?_) s hs
      change s(e.symm u, e.symm v) ∈ G.edgeBoundarySet (X : Set V)
      rw [SimpleGraph.mem_edgeBoundarySet_mk] at h ⊢
      have hiff : ∀ w : W, w ∈ (Y : Set W) ↔ e.symm w ∈ (X : Set V) := by
        intro w
        simp only [Finset.mem_coe, Y, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hx
          exact ⟨e.symm w, hx, e.apply_symm_apply w⟩
      refine ⟨(e.symm.map_rel_iff).mpr h.1, ?_⟩
      rcases h.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl ⟨(hiff u).mp hu, mt (hiff v).mpr hv⟩
      · exact Or.inr ⟨(hiff v).mp hv, mt (hiff u).mpr hu⟩
    · intro s₁ s₂ _ _ h
      have h1 : Sym2.map e (Sym2.map e.symm s₁) = Sym2.map e (Sym2.map e.symm s₂) :=
        congrArg (Sym2.map e) h
      simpa [Sym2.map_map] using h1
    · intro s hs
      refine ⟨Sym2.map e s, ?_, by simp [Sym2.map_map]⟩
      refine Sym2.ind (fun x y h ↦ ?_) s hs
      change s(e x, e y) ∈ H.edgeBoundarySet (Y : Set W)
      rw [SimpleGraph.mem_edgeBoundarySet_mk] at h ⊢
      have hiff : ∀ x : V, e x ∈ (Y : Set W) ↔ x ∈ (X : Set V) := by
        intro x
        simp only [Finset.mem_coe, Y, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x', hx', h'⟩
          exact (e.injective h') ▸ hx'
        · intro hx
          exact ⟨x, hx, rfl⟩
      refine ⟨e.map_rel_iff.mpr h.1, ?_⟩
      rcases h.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact Or.inl ⟨(hiff x).mpr hx, mt (hiff y).mp hy⟩
      · exact Or.inr ⟨(hiff y).mpr hy, mt (hiff x).mp hx⟩
  rw [← hncard, ← hYcard]
  exact hbd

/-- Intended-domain non-vacuity witness: there exists a genuine family of finite graphs on
`Fin (10 * (m + 1))` with expanding induced subgraphs and uniformly bounded second degree moment
satisfying all hypotheses of `isStrongSwitchover_of_edgeExpansion`, and hence exhibiting the
strong switchover phenomenon. -/
theorem exists_nontrivial_strongSwitchover_witness :
    ∃ (G : ∀ m, SimpleGraph (Fin (10 * (m + 1))))
      (C : ∀ m, Finset (Fin (10 * (m + 1))))
      (k : ℕ → ℕ) (bmax ε M : ℝ),
      0 < ε ∧
      Filter.Tendsto (fun m ↦ (Fintype.card (Fin (10 * (m + 1))) : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ m, avgDeg (G m) (C m)ᶜ ≤ bmax) ∧
      (∀ m, ((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) ≤ 1 - ε) ∧
      (∀ m, ε ≤ (k m : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ)) ∧
      (∀ m, (k m : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) ≤
        (1 - ((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ)) *
          (((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ)) / 2) ∧
      (∀ q : ℝ, 0 < q → q < 1 / 3 →
        ∀ m, HasEdgeExpansion ((G m).induce ((C m) : Set (Fin (10 * (m + 1))))) (bmax + ε) q) ∧
      (∀ m, avgSqDeg (G m) Finset.univ ≤ M) ∧
      IsStrongSwitchover G C k := by
  let H : ∀ m, SimpleGraph (Fin (5 * (m + 1))) :=
    fun m ↦ (exists_bounded_expander (5 * (m + 1)) (by omega)).choose
  have hH_exp : ∀ m, HasEdgeExpansion (H m) (1 / 16) 0 :=
    fun m ↦ (exists_bounded_expander (5 * (m + 1)) (by omega)).choose_spec.1
  have hH_deg : ∀ m (v : Fin (5 * (m + 1))), ((H m).neighborSet v).ncard ≤ 32 :=
    fun m ↦ (exists_bounded_expander (5 * (m + 1)) (by omega)).choose_spec.2
  let G : ∀ m, SimpleGraph (Fin (10 * (m + 1))) := fun m ↦
    { Adj := fun u v ↦ ∃ (hu : u.val < 5 * (m + 1)) (hv : v.val < 5 * (m + 1)),
        (H m).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      symm := ⟨by rintro u v ⟨hu, hv, hadj⟩; exact ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun u ⟨hu, _, hadj⟩ ↦ (H m).loopless.irrefl ⟨u.val, hu⟩ hadj⟩ }
  let C : ∀ m, Finset (Fin (10 * (m + 1))) := fun m ↦
    Finset.univ.filter fun i : Fin (10 * (m + 1)) ↦ i.val < 5 * (m + 1)
  let k : ℕ → ℕ := fun m ↦ m + 1
  have hC_card : ∀ m, (C m).card = 5 * (m + 1) := by
    intro m
    let e : Fin (5 * (m + 1)) ↪ Fin (10 * (m + 1)) :=
      ⟨fun x ↦ ⟨x.val, by omega⟩, fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : C m = Finset.univ.map e := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.isLt
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcm_eq : ∀ m, ((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) = 1 / 2 := by
    intro m
    rw [hC_card m, Fintype.card_fin]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    push_cast
    field_simp [hpos.ne']
    ring
  have hsm_eq : ∀ m, (k m : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) = 1 / 10 := by
    intro m
    rw [Fintype.card_fin]
    dsimp only [k]
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    push_cast
    field_simp [hpos.ne']
  have hn_top : Filter.Tendsto (fun m ↦ (Fintype.card (Fin (10 * (m + 1))) : ℝ))
      Filter.atTop Filter.atTop := by
    have hge : ∀ m : ℕ, (m : ℝ) ≤ (Fintype.card (Fin (10 * (m + 1))) : ℝ) := by
      intro m
      rw [Fintype.card_fin]
      exact_mod_cast (show m ≤ 10 * (m + 1) by omega)
    exact Filter.tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  have havg : ∀ m, avgDeg (G m) (C m)ᶜ ≤ 0 := by
    intro m
    rw [avgDeg_def]
    have hsum : ∑ v ∈ (C m)ᶜ, (((G m).neighborSet v).ncard : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_compl, Finset.mem_filter] at hv
      have hnot : ¬ (v.val < 5 * (m + 1)) := fun h ↦ hv ⟨Finset.mem_univ v, h⟩
      have hempty : (G m).neighborSet v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hv', _, _⟩
        exact hnot hv'
      simp [hempty]
    rw [hsum, zero_div]
  have hc_hi : ∀ m, ((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) ≤
      1 - (1 / 16 : ℝ) := by
    intro m
    rw [hcm_eq m]
    norm_num
  have hs_lo : ∀ m, (1 / 16 : ℝ) ≤ (k m : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) := by
    intro m
    rw [hsm_eq m]
    norm_num
  have hs_hi : ∀ m, (k m : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ) ≤
      (1 - ((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ)) *
        (((C m).card : ℝ) / (Fintype.card (Fin (10 * (m + 1))) : ℝ)) / 2 := by
    intro m
    rw [hcm_eq m, hsm_eq m]
    norm_num
  have hexp : ∀ q : ℝ, 0 < q → q < 1 / 3 →
      ∀ m, HasEdgeExpansion ((G m).induce ((C m) : Set (Fin (10 * (m + 1)))))
        ((0 : ℝ) + (1 / 16 : ℝ)) q := by
    intro q hq0 hq3 m
    let iso : ((G m).induce ((C m) : Set (Fin (10 * (m + 1))))) ≃g H m :=
      { toFun := fun u ↦ ⟨u.1.val, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun x ↦ ⟨⟨x.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := by
          intro u v
          constructor
          · intro hadj
            exact ⟨(Finset.mem_filter.mp u.2).2, (Finset.mem_filter.mp v.2).2, hadj⟩
          · rintro ⟨_, _, hadj⟩
            exact hadj }
    have hH_mono : HasEdgeExpansion (H m) ((0 : ℝ) + (1 / 16 : ℝ)) q :=
      (hH_exp m).mono (by norm_num) (by norm_num) hq0.le (by linarith)
    exact hasEdgeExpansion_of_iso iso hH_mono
  have hsq : ∀ m, avgSqDeg (G m) Finset.univ ≤ 1024 := by
    intro m
    rw [avgSqDeg_def]
    have hdeg_le : ∀ v : Fin (10 * (m + 1)), ((G m).neighborSet v).ncard ≤ 32 := by
      intro v
      by_cases hv : v.val < 5 * (m + 1)
      · have hncard : ((G m).neighborSet v).ncard =
            ((H m).neighborSet ⟨v.val, hv⟩).ncard := by
          refine Set.ncard_congr (fun w hw ↦ ⟨w.val, hw.2.choose⟩) ?_ ?_ ?_
          · intro w hw
            exact hw.2.choose_spec
          · intro w₁ w₂ _ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro x hx
            refine ⟨⟨x.val, by omega⟩, ⟨hv, x.isLt, hx⟩, rfl⟩
        rw [hncard]
        exact hH_deg m ⟨v.val, hv⟩
      · have hempty : (G m).neighborSet v = ∅ := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hv', _, _⟩
          exact hv hv'
        simp [hempty]
    have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin (10 * (m + 1)))).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hcard_pos]
    calc
      ∑ v ∈ (Finset.univ : Finset (Fin (10 * (m + 1)))), (((G m).neighborSet v).ncard : ℝ) ^ 2
          ≤ ∑ _v ∈ (Finset.univ : Finset (Fin (10 * (m + 1)))), (1024 : ℝ) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h1 : (((G m).neighborSet v).ncard : ℝ) ≤ 32 := by exact_mod_cast hdeg_le v
        nlinarith
      _ = 1024 * ((Finset.univ : Finset (Fin (10 * (m + 1)))).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsw : IsStrongSwitchover G C k :=
    isStrongSwitchover_of_edgeExpansion G C k (by norm_num : (0 : ℝ) < 1 / 16) hn_top
      (Filter.Eventually.of_forall havg) (Filter.Eventually.of_forall hc_hi)
      (Filter.Eventually.of_forall hs_lo) (Filter.Eventually.of_forall hs_hi)
      (fun q hq0 hq3 ↦ Filter.Eventually.of_forall (hexp q hq0 hq3))
      (Filter.Eventually.of_forall hsq)
  exact ⟨G, C, k, 0, 1 / 16, 1024, by norm_num, hn_top, havg, hc_hi, hs_lo, hs_hi,
    hexp, hsq, hsw⟩

end NonVacuityWitness

end Papers.arxiv_2304_11971
