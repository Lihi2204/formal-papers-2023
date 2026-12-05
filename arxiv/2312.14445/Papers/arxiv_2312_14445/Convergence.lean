module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Superhedging.Upcrossing
public import Papers.arxiv_2312_14445.Conditions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Doob's Pointwise Supermartingale Convergence

This module formalizes Section 5 of Bender–Ferrando–Gajewski–Gonzalez
(*Superhedging Supermartingales*, `arXiv:2312.14445`), establishing the global nonnegativity of
the constructive supermartingale decomposition portfolio under `(H.1)` and the resulting
trajectorial version of Doob's pointwise supermartingale convergence theorem under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2312_14445.lemma_positive_martingale`: under `(L)`-a.e. and `(H.1)`, the
  constructive decomposition portfolio associated with any nonnegative real-valued supermartingale
  and summable positive error sequence `δ` remains nonnegative at every node.
* `Papers.arxiv_2312_14445.theorem_doob_convergence`: under `(L)`-a.e. and `(H.1)`, every
  nonnegative real-valued supermartingale converges pointwise in `ℝ` outside an `Ī`-null set.

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* `\label{lem:positive_martingale}`: `lemma_positive_martingale`.
* `\label{doobConvergence}`: `theorem_doob_convergence`.

## Formalization Notes

In the proof of `\label{lem:positive_martingale}` (`arXiv:2312.14445`, final case where
`(S, τ^#(S) - 1)` is an up-down node and `(L_{(S, τ^#(S))})` fails), the labels `S^0` and `S^1`
are transposed when multiplying `S^0_{τ^#(S)} ≤ S_{τ^#(S)} ≤ S^1_{τ^#(S)}` by the sign of
`H_{τ^#(S) - 1}(S)`: the lower bound uses `S^0` when `H_{τ^#(S) - 1}(S) ≥ 0` and `S^1` when
`H_{τ^#(S) - 1}(S) < 0`. The statement of the lemma is unaffected.
-/

public section

namespace Papers.arxiv_2312_14445

open Filter Topology PaperLib.ProbabilityTheory.Superhedging

private lemma isNonAnticipativeSeq_of_coe {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal))) :
    IsNonAnticipativeSeq 𝒮 f :=
  fun j S hS T hT ↦ EReal.coe_eq_coe_iff.mp (hf.1 j S hS T hT)

private lemma enat_succ_le_of_lt {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) < x) :
    ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe m =>
    rw [ENat.natCast_lt_natCast] at h
    exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt h)

private lemma sum_step_telescope {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf_na : IsNonAnticipativeSeq 𝒮 f) {δ : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ j)
    {S : ℕ → ℝ} (hS : S ∈ 𝒮) {m : ℕ} (hm : ((m + 1 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S) :
    f m S - f 0 S ≤
      (∑ j ∈ Finset.range m, δ j) +
        ∑ j ∈ Finset.range m, decompPortfolio 𝒮 f δ j S * delta S j := by
  have htel : f m S - f 0 S = ∑ j ∈ Finset.range m, (f (j + 1) S - f j S) :=
    (Finset.sum_range_sub (fun j ↦ f j S) m).symm
  rw [htel, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hstop : ((j + 2 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S :=
    (ENat.natCast_le_natCast.mpr (by omega)).trans hm
  exact decompPortfolio_step_bound_of_two_le hf_na hS (hδ_pos j) hstop

private lemma nonneg_last_step_via_continuation {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf_na : IsNonAnticipativeSeq 𝒮 f) (hf_nonneg : ∀ i, ∀ T ∈ 𝒮, 0 ≤ f i T)
    {δ : ℕ → ℝ} {S S' : ℕ → ℝ} {m : ℕ} (hS : S ∈ 𝒮) (hS' : S' ∈ condSpace 𝒮 S m)
    (hδ : 0 < δ m) (hlt : (m : ℕ∞) < decompStopTime 𝒮 f S)
    (hud : IsUpDownNode 𝒮 S m) (hL' : PropertyL 𝒮 S' (m + 1)) :
    0 ≤ f m S + δ m + decompPortfolio 𝒮 f δ m S * delta S' m := by
  have hlt' : (m : ℕ∞) < decompStopTime 𝒮 f S' :=
    ((isStoppingTime_decompStopTime hf_na).lt_iff_lt_of_eq_upto hS'.1 hS hS'.2).mpr hlt
  have hstop' : ((m + 1 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S' := enat_succ_le_of_lt hlt'
  have hud' : IsUpDownNode 𝒮 S' m := (isUpDownNode_congr hS' hS).mpr hud
  have hstep := decompPortfolio_step_bound hf_na hS'.1 hδ hstop' hL' (Or.inl hud')
  have hf_eq : f m S' = f m S := hf_na m S hS S' hS'
  have hH_eq : decompPortfolio 𝒮 f δ m S' = decompPortfolio 𝒮 f δ m S :=
    isNonAnticipativeSeq_decompPortfolio 𝒮 f δ m S hS S' hS'
  have hfn : 0 ≤ f (m + 1) S' := hf_nonneg (m + 1) S' hS'.1
  rw [hf_eq, hH_eq] at hstep
  linarith

/-- Under `(L)`-a.e. and `(H.1)`, the constructive supermartingale decomposition portfolio
associated with a nonnegative real-valued supermartingale `(f_j)_{j ≥ 0}` and a summable positive
sequence `δ` satisfies
`0 ≤ f 0 S + ∑' j, δ j + ∑ j ∈ Finset.range i, decompPortfolio 𝒮 f δ j S * delta S j`
for every `S ∈ 𝒮` and every `i : ℕ`. -/
theorem lemma_positive_martingale {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    (hH1 : ConditionH1 𝒮) {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)))
    (hf_nonneg : ∀ i, ∀ S ∈ 𝒮, 0 ≤ f i S)
    {δ : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ j) (hδ_sum : Summable δ)
    {S : ℕ → ℝ} (hS : S ∈ 𝒮) (i : ℕ) :
    0 ≤ f 0 S + (∑' j, δ j) + ∑ j ∈ Finset.range i, decompPortfolio 𝒮 f δ j S * delta S j := by
  have hf_na : IsNonAnticipativeSeq 𝒮 f := isNonAnticipativeSeq_of_coe hf
  have hδ_nonneg : ∀ j, 0 ≤ δ j := fun j ↦ (hδ_pos j).le
  by_cases hlt : (i : ℕ∞) < decompStopTime 𝒮 f S
  · have htel := sum_step_telescope hf_na hδ_pos hS (enat_succ_le_of_lt hlt)
    have hsum_le : ∑ j ∈ Finset.range i, δ j ≤ ∑' j, δ j :=
      hδ_sum.sum_le_tsum (Finset.range i) fun j _ ↦ hδ_nonneg j
    have hfi : 0 ≤ f i S := hf_nonneg i S hS
    linarith
  · have hle : decompStopTime 𝒮 f S ≤ (i : ℕ∞) := le_of_not_gt hlt
    have hne_top : decompStopTime 𝒮 f S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top i))
    rcases ENat.ne_top_iff_exists.mp hne_top with ⟨k, hk_eq⟩
    have hk_le_i : k ≤ i := ENat.natCast_le_natCast.mp (hk_eq ▸ hle)
    have h1_le_k : 1 ≤ k := ENat.natCast_le_natCast.mp (hk_eq ▸ one_le_decompStopTime hLAE hf hS)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hstop_eq : decompStopTime 𝒮 f S = ((m + 1 : ℕ) : ℕ∞) := hk_eq.symm
    have hsum_trunc :
        ∑ j ∈ Finset.range i, decompPortfolio 𝒮 f δ j S * delta S j =
          ∑ j ∈ Finset.range (m + 1), decompPortfolio 𝒮 f δ j S * delta S j := by
      refine (Finset.sum_subset (Finset.range_mono hk_le_i) ?_).symm
      intro j _ hj_not
      have hge : m + 1 ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj_not)
      have hstop_le : decompStopTime 𝒮 f S ≤ (j : ℕ∞) :=
        hstop_eq ▸ ENat.natCast_le_natCast.mpr hge
      rw [decompPortfolio_eq_zero_of_stop_le hf_na δ hS hstop_le, zero_mul]
    rw [hsum_trunc, Finset.sum_range_succ]
    have htel := sum_step_telescope hf_na hδ_pos hS (le_of_eq hstop_eq.symm)
    have hsum_le : ∑ j ∈ Finset.range (m + 1), δ j ≤ ∑' j, δ j :=
      hδ_sum.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦ hδ_nonneg j
    rw [Finset.sum_range_succ] at hsum_le
    suffices hlast : 0 ≤ f m S + δ m + decompPortfolio 𝒮 f δ m S * delta S m by linarith
    by_cases hud : IsUpDownNode 𝒮 S m
    · by_cases hL1 : PropertyL 𝒮 S (m + 1)
      · have hstep := decompPortfolio_step_bound hf_na hS (hδ_pos m)
          (le_of_eq hstop_eq.symm) hL1 (Or.inl hud)
        have hfm1 : 0 ≤ f (m + 1) S := hf_nonneg (m + 1) S hS
        linarith
      · have hlt_m : (m : ℕ∞) < decompStopTime 𝒮 f S := by
          rw [hstop_eq, ENat.natCast_lt_natCast]
          exact Nat.lt_succ_self m
        have hLm : PropertyL 𝒮 S m := propertyL_of_lt_decompStopTime hlt_m
        rcases (conditionH1_def 𝒮).mp hH1 S hS m hud hLm hL1 with
          ⟨S1, hS1, S0, hS0, hS0_le, hle_S1, hL0, hL1'⟩
        rcases le_or_gt 0 (decompPortfolio 𝒮 f δ m S) with hH_nonneg | hH_neg
        · have hbase := nonneg_last_step_via_continuation hf_na hf_nonneg hS hS0 (hδ_pos m)
            hlt_m hud hL0
          have hdel_le : delta S0 m ≤ delta S m := by
            rw [delta_def, delta_def, hS0.2 m le_rfl]
            linarith
          have hmul : decompPortfolio 𝒮 f δ m S * delta S0 m ≤
              decompPortfolio 𝒮 f δ m S * delta S m :=
            mul_le_mul_of_nonneg_left hdel_le hH_nonneg
          linarith
        · have hbase := nonneg_last_step_via_continuation hf_na hf_nonneg hS hS1 (hδ_pos m)
            hlt_m hud hL1'
          have hdel_le : delta S m ≤ delta S1 m := by
            rw [delta_def, delta_def, hS1.2 m le_rfl]
            linarith
          have hmul : decompPortfolio 𝒮 f δ m S * delta S1 m ≤
              decompPortfolio 𝒮 f δ m S * delta S m :=
            mul_le_mul_of_nonpos_left hdel_le hH_neg.le
          linarith
    · rw [decompPortfolio_eq_zero_of_not_upDown f δ hS hud, zero_mul, add_zero]
      have hfm : 0 ≤ f m S := hf_nonneg m S hS
      linarith [hδ_pos m]

/-- Doob's pointwise supermartingale convergence theorem: under `(L)`-a.e. and `(H.1)`, every
nonnegative real-valued supermartingale `(f_i)_{i ≥ 0}` converges pointwise in `ℝ` outside an
`Ī`-null set `N_div`. -/
theorem theorem_doob_convergence {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    (hH1 : ConditionH1 𝒮) {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsSupermartingale 𝒮 (fun i S ↦ (f i S : EReal)))
    (hf_nonneg : ∀ i, ∀ S ∈ 𝒮, 0 ≤ f i S) :
    ∃ N_div : Set (ℕ → ℝ), IsNullSet 𝒮 N_div ∧
      ∀ S ∈ 𝒮.carrier \ N_div, ∃ L : ℝ, Tendsto (fun i ↦ f i S) atTop (nhds L) := by
  by_cases hne : 𝒮.carrier.Nonempty
  · rcases hne with ⟨S_base, hS_base⟩
    have hf_na : IsNonAnticipativeSeq 𝒮 f := isNonAnticipativeSeq_of_coe hf
    let δ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
    have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by dsimp only [δ]; positivity
    have hδ_sum : Summable δ := by
      have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hfun : δ = fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        ext j
        dsimp only [δ]
        rw [pow_succ']
      rw [hfun]
      exact hgeom.mul_left (1 / 2 : ℝ)
    let V : ℝ := f 0 S_base + ∑' j, δ j
    let H : ℕ → (ℕ → ℝ) → ℝ := decompPortfolio 𝒮 f δ
    let A : ℕ → (ℕ → ℝ) → ℝ := decompCompensator 𝒮 f δ
    have hH : IsNonAnticipativeSeq 𝒮 H := isNonAnticipativeSeq_decompPortfolio 𝒮 f δ
    have hPi_eq : ∀ n, ∀ S ∈ 𝒮,
        portfolioVal V H 0 n S =
          f 0 S + (∑' j, δ j) + ∑ j ∈ Finset.range n, H j S * delta S j := by
      intro n S hS
      have hmem0 : S ∈ condSpace 𝒮 S_base 0 := by
        rw [condSpace_zero hS_base]
        exact hS
      have hf0 : f 0 S = f 0 S_base := hf_na 0 S_base hS_base S hmem0
      rw [portfolioVal_def, Nat.Ico_zero_eq_range]
      dsimp only [V]
      rw [hf0]
    have hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S := by
      intro n S hS
      rw [hPi_eq n S hS]
      exact lemma_positive_martingale hLAE hH1 hf hf_nonneg hδ_pos hδ_sum hS n
    obtain ⟨N₀, hN₀_null, hN₀_conv⟩ := nonneg_portfolio_ae_converges hH hnonneg
    let Nf : Set (ℕ → ℝ) := {S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤}
    have hNf_null : IsNullSet 𝒮 Nf := isNullSet_decompStopTime_lt_top hLAE hf
    refine ⟨N₀ ∪ Nf, isNullSet_union hN₀_null hNf_null, ?_⟩
    rintro S ⟨hS, hnot_mem⟩
    have hnot_N₀ : S ∉ N₀ := fun h ↦ hnot_mem (Or.inl h)
    have hnot_Nf : S ∉ Nf := fun h ↦ hnot_mem (Or.inr h)
    have htop : decompStopTime 𝒮 f S = ⊤ :=
      top_unique (le_of_not_gt fun hlt ↦ hnot_Nf ⟨hS, hlt⟩)
    obtain ⟨L_Pi, _, hPi_lim⟩ := hN₀_conv S ⟨hS, hnot_N₀⟩
    have hdecomp : ∀ i,
        f i S = portfolioVal V H 0 i S - (∑' j, δ j) - A i S +
          ∑ j ∈ Finset.range i, δ j := by
      intro i
      have h1 := decomp_eq_of_decompStopTime_eq_top hf_na hδ_pos hS htop i
      have h2 := hPi_eq i S hS
      dsimp only [H, A] at h2 ⊢
      linarith
    have hA_le_Pi : ∀ i, A i S ≤ portfolioVal V H 0 i S := by
      intro i
      have hsum_le : ∑ j ∈ Finset.range i, δ j ≤ ∑' j, δ j :=
        hδ_sum.sum_le_tsum (Finset.range i) fun j _ ↦ (hδ_pos j).le
      have hfi : 0 ≤ f i S := hf_nonneg i S hS
      linarith [hdecomp i]
    have hPi_bdd : BddAbove (Set.range (fun i ↦ portfolioVal V H 0 i S)) :=
      hPi_lim.bddAbove_range
    have hA_bdd : BddAbove (Set.range (fun i ↦ A i S)) := by
      rcases hPi_bdd with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (hA_le_Pi i).trans (hM ⟨i, rfl⟩)
    have hA_lim : Tendsto (fun i ↦ A i S) atTop (nhds (⨆ i, A i S)) :=
      tendsto_atTop_ciSup (monotone_decompCompensator 𝒮 f δ S) hA_bdd
    have hδ_lim : Tendsto (fun i ↦ ∑ j ∈ Finset.range i, δ j) atTop (nhds (∑' j, δ j)) :=
      hδ_sum.hasSum.tendsto_sum_nat
    refine ⟨L_Pi - (∑' j, δ j) - (⨆ i, A i S) + ∑' j, δ j, ?_⟩
    have hcomb := ((hPi_lim.sub (tendsto_const_nhds (x := ∑' j, δ j))).sub hA_lim).add hδ_lim
    exact hcomb.congr fun i ↦ (hdecomp i).symm
  · refine ⟨∅, isNullSet_empty 𝒮, ?_⟩
    rintro S ⟨hS, _⟩
    exact absurd ⟨S, hS⟩ hne

end Papers.arxiv_2312_14445
