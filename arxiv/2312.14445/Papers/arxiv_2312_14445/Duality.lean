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

public import Papers.arxiv_2312_14445.Convergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relation Between the Two Superhedging Operators

This module formalizes Section 6 of Bender–Ferrando–Gajewski–Gonzalez
(*Superhedging Supermartingales*, `arXiv:2312.14445`) under standard Lean axioms. It proves that
the conditional superhedging operator `σ̄_j` admits a finite-valued supermartingale modification
under `(L)`-a.e., characterizes `σ̄_j` as the minimal superhedging price within simple portfolios
up to `Ī`-null sets, and establishes the equivalence between global equality `Ī_j f(S) = σ̄_j f(S)`
for nonnegative finite-maturity payoffs and continuity from below `(L_{(S, j)})` at every node.

## Main declarations

* `Papers.arxiv_2312_14445.lemma_sigma_is_correct`: under `(L)`-a.e., if `f` is bounded below
  by `c : ℝ` and `σ̄ f < ∞`, then there is a `[c, ∞)`-valued supermartingale `g` with
  `σ̄_j f = g_j` a.e. for every `j`.
* `Papers.arxiv_2312_14445.theorem_sigma_is_correct_forward`: forward superhedging
  representation of `σ̄_j f` by a simple non-anticipative portfolio up to `ε` and an `Ī`-null set.
* `Papers.arxiv_2312_14445.theorem_sigma_is_correct_converse`: converse bound showing that any
  simple-portfolio superhedge `V` with maturity `j` satisfies `σ̄_j f ≤ V` a.e.
* `Papers.arxiv_2312_14445.theorem_sigma_is_correct_inf`: infimum formula characterizing
  `σ̄ f` via simple non-anticipative portfolios holding a.e.
* `Papers.arxiv_2312_14445.theorem_K`: equivalence between `Ī_j f(S) = σ̄_j f(S)` for all
  nonnegative finite-maturity `f` and all nodes `(S, j)`, and `PropertyL 𝒮 S j` at every node.

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* `\label{lem:sigma_is_correct}`: `lemma_sigma_is_correct`.
* `\label{thm:sigma_is_correct}`: `theorem_sigma_is_correct_forward`,
  `theorem_sigma_is_correct_converse`, `theorem_sigma_is_correct_inf`.
* `\label{thm:K}`: `theorem_K`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14445

open Filter Set PaperLib.ProbabilityTheory.Superhedging

/-! ### Auxiliary extended-real and stopping-time lemmas -/

private lemma ereal_eq_bot_of_forall_le {x : EReal} (h : ∀ r : ℝ, x ≤ (r : EReal)) :
    x = ⊥ := by
  induction x with
  | bot => rfl
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe a =>
    have h1 := h (a - 1)
    rw [EReal.coe_le_coe_iff] at h1
    linarith

private lemma ereal_le_of_forall_add_pos {x : EReal} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((a + ε : ℝ) : EReal)) :
    x ≤ (a : EReal) := by
  induction x with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe b =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    have hstep := h ((b - a) / 2) (by linarith)
    rw [EReal.coe_le_coe_iff] at hstep
    linarith

private lemma mem_condSpace_init_iff {𝒮 : TrajectorySpace} {T : ℕ → ℝ} :
    T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0 ↔ T ∈ 𝒮 := by
  refine ⟨fun hT ↦ hT.1, fun hT ↦ ⟨hT, fun k hk ↦ ?_⟩⟩
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  exact 𝒮.eval_zero hT

private lemma exists_of_holdsAE_of_propertyL0 {𝒮 : TrajectorySpace} (hL0 : PropertyL0 𝒮)
    {P : (ℕ → ℝ) → Prop} (hP : HoldsAE 𝒮 P) :
    ∃ S₀ ∈ 𝒮, P S₀ := by
  by_contra hnone
  push Not at hnone
  refine not_isNullSet_carrier_of_propertyL0 hL0 (isNullSet_subset ?_ hP)
  rintro T ⟨hT, _⟩
  exact ⟨hT, hnone T hT⟩

private lemma upDown_or_delta_eq_zero_of_lt_zeroStopTime {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) {i p : ℕ} (hpi : p < i)
    (hlt : (i : ℕ∞) < decompStopTime 𝒮 (fun _ _ ↦ 0) S) :
    IsUpDownNode 𝒮 S p ∨ delta S p = 0 := by
  have hlt_p : (p : ℕ∞) < decompStopTime 𝒮 (fun _ _ ↦ 0) S :=
    lt_trans (ENat.natCast_lt_natCast.mpr hpi) hlt
  have hlt_p1 : ((p + 1 : ℕ) : ℕ∞) < decompStopTime 𝒮 (fun _ _ ↦ 0) S :=
    lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hpi)) hlt
  rcases node_four_way_classification hS p with hud | hfl | hI | hII
  · exact Or.inl hud
  · rw [isFlatNode_def] at hfl
    exact Or.inr (hfl.2 S (self_mem_condSpace hS p))
  · by_cases hd : delta S p = 0
    · exact Or.inr hd
    · exact absurd (Or.inr (Or.inr ⟨p, rfl, hI, hd⟩))
        (not_decompBadAt_of_lt_decompStopTime hlt_p1)
  · exact absurd (propertyL_of_lt_decompStopTime hlt_p) (not_propertyL_of_typeII hII)

/-! ### Stopping-time modification of `(σ̄_i f)` -/

/-- Under `(L)`-a.e., if `f` is bounded below by `c : ℝ` on `𝒮` and satisfies `σ̄ f < ∞`, then
there exists a real-valued supermartingale `(g_i)_{i ≥ 0}` taking values in `[c, ∞)` such that
`σ̄_j f = g_j` holds `Ī`-almost everywhere for every `j : ℕ`. -/
theorem lemma_sigma_is_correct {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : (ℕ → ℝ) → EReal} {c : ℝ} (hc : ∀ S ∈ 𝒮, (c : EReal) ≤ f S)
    (hfin : overlineSigma0 𝒮 f < ⊤) :
    ∃ g : ℕ → (ℕ → ℝ) → ℝ,
      IsSupermartingale 𝒮 (fun i S ↦ (g i S : EReal)) ∧
      (∀ i, ∀ S ∈ 𝒮, c ≤ g i S) ∧
      (∀ j, HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j f S = (g j S : EReal))) := by
  rw [overlineSigma0_def, overlineSigma_def, sInf_lt_iff] at hfin
  rcases hfin with ⟨_, ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩, hcost_lt⟩
  have hV_nonneg : ∀ m, 0 ≤ V m := fun m ↦ (hnp m).2.1
  have hser_lt : nonnegSeries (fun m ↦ (V m : EReal)) < ⊤ := by
    by_contra hge
    have htop : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤ := top_unique (le_of_not_gt hge)
    rw [htop, upperAdd_top] at hcost_lt
    exact lt_irrefl ⊤ hcost_lt
  have hV_sum : Summable V := (nonnegSeries_lt_top_iff hV_nonneg).mp hser_lt
  let zeroSeq : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
  have hzero_sup : IsSupermartingale 𝒮 (fun i S ↦ (zeroSeq i S : EReal)) :=
    ⟨fun _ _ _ _ _ ↦ rfl, fun j ↦ holdsAE_of_forall fun S _ ↦ overlineSigma_zero_le 𝒮 j S⟩
  let τ := decompStopTime 𝒮 zeroSeq
  let g : ℕ → (ℕ → ℝ) → ℝ :=
    stPortfolio τ (fun i S ↦ (overlineSigma 𝒮 i f S).toReal) (fun _ _ ↦ c)
  have hg_na : IsNonAnticipativeSeq 𝒮 g := by
    refine isNonAnticipativeSeq_stPortfolio
      (isStoppingTime_decompStopTime (fun _ _ _ _ _ ↦ rfl)) ?_ (fun _ _ _ _ _ ↦ rfl)
    intro i S hS T hT
    exact congr_arg EReal.toReal (hasMaturity_overlineSigma 𝒮 i f S hS T hT)
  have hlt_bounds : ∀ i : ℕ, ∀ S ∈ 𝒮, (i : ℕ∞) < τ S →
      (c : EReal) ≤ overlineSigma 𝒮 i f S ∧ overlineSigma 𝒮 i f S < ⊤ := by
    intro i S hS hlt
    have hLi : PropertyL 𝒮 S i := propertyL_of_lt_decompStopTime hlt
    have hlb : (c : EReal) ≤ overlineSigma 𝒮 i f S := by
      have hc_eq := (overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL (le_refl i) hLi
        (f := fun _ ↦ (c : EReal)) (fun _ _ ↦ rfl)).2
      exact hc_eq.symm.trans_le (overlineSigma_mono hc S)
    have hS0 : S ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0 := mem_condSpace_init_iff.mpr hS
    let H0' : ℕ → (ℕ → ℝ) → ℝ := fun k U ↦ if k < n0 then H0 k U else 0
    have hcp0' : IsCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 H0' := hcp0.truncate n0
    have hcp0_i : IsCondPortfolio 𝒮 S i H0' := hcp0'.mono (Nat.zero_le i) hS0
    have hnp_i : ∀ m, IsNonnegCondPortfolio 𝒮 S i (portfolioVal (V m) (H m) 0 i S) (H m) :=
      fun m ↦ (hnp m).shift (Nat.zero_le i) hS0
    have hcov_i : ∀ T ∈ condSpace 𝒮 S i,
        f T ≤ upperAdd (portfolioVal (portfolioVal V0 H0' 0 i S) H0' i (max i n0) T : EReal)
          (nonnegSeries (fun m ↦ liminfPortfolio (portfolioVal (V m) (H m) 0 i S) (H m) i T)) := by
      intro T hT
      have hT0 : T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0 := mem_condSpace_init_iff.mpr hT.1
      have hbase := hcov T hT0
      have hv0_eq : portfolioVal V0 H0 0 n0 T =
          portfolioVal (portfolioVal V0 H0' 0 i S) H0' i (max i n0) T := by
        have htr : portfolioVal V0 H0' 0 (max i n0) T = portfolioVal V0 H0 0 n0 T := by
          simpa [H0'] using portfolioVal_truncate_max V0 H0 (j := 0) (n1 := n0) (n0 := max i n0)
            (by simp) T
        have hsp : portfolioVal V0 H0' 0 (max i n0) T =
            portfolioVal (portfolioVal V0 H0' 0 i T) H0' i (max i n0) T :=
          portfolioVal_split V0 H0' (Nat.zero_le i) (le_max_left i n0) T
        have hcongr : portfolioVal V0 H0' 0 i T = portfolioVal V0 H0' 0 i S :=
          portfolioVal_congr_on_condSpace hcp0' V0 hT0 hS0 hT.2
        rw [← htr, hsp, hcongr]
      have hvm_eq : ∀ m, liminfPortfolio (V m) (H m) 0 T =
          liminfPortfolio (portfolioVal (V m) (H m) 0 i S) (H m) i T := fun m ↦ by
        rw [liminfPortfolio_shift (V m) (H m) (Nat.zero_le i) T,
          portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT0 hS0 hT.2]
      simpa only [hv0_eq, hvm_eq] using hbase
    have hsig_le : overlineSigma 𝒮 i f S ≤
        upperAdd (portfolioVal V0 H0' 0 i S : EReal)
          (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) 0 i S : EReal))) := by
      rw [overlineSigma_def]
      exact sInf_le ⟨portfolioVal V0 H0' 0 i S, H0', max i n0,
        fun m ↦ portfolioVal (V m) (H m) 0 i S, H, hcp0_i, hnp_i, hcov_i, rfl⟩
    have hval_sum : Summable (fun m ↦ portfolioVal (V m) (H m) 0 i S) :=
      summable_portfolioVal_of_upDown_or_flat hnp hV_sum (Nat.zero_le i) hS0
        (fun p _ hpi ↦ upDown_or_delta_eq_zero_of_lt_zeroStopTime hS hpi hlt)
    have hval_nonneg : ∀ m, 0 ≤ portfolioVal (V m) (H m) 0 i S :=
      fun m ↦ (hnp m).2.2 i (Nat.zero_le i) S hS0
    rw [nonnegSeries_coe_eq_tsum hval_nonneg hval_sum, upperAdd_coe] at hsig_le
    exact ⟨hlb, lt_of_le_of_lt hsig_le (EReal.coe_lt_top _)⟩
  have hcoe_eq_of_lt : ∀ i : ℕ, ∀ S ∈ 𝒮, (i : ℕ∞) < τ S →
      (g i S : EReal) = overlineSigma 𝒮 i f S := by
    intro i S hS hlt
    rcases hlt_bounds i S hS hlt with ⟨hlb, hub⟩
    have hne_bot : overlineSigma 𝒮 i f S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe c) hlb)
    have hne_top : overlineSigma 𝒮 i f S ≠ ⊤ := ne_of_lt hub
    dsimp only [g]
    rw [stPortfolio_of_lt hlt, EReal.coe_toReal hne_top hne_bot]
  have hg_lb : ∀ i, ∀ S ∈ 𝒮, c ≤ g i S := by
    intro i S hS
    by_cases hlt : (i : ℕ∞) < τ S
    · have hle := (hlt_bounds i S hS hlt).1
      rw [← hcoe_eq_of_lt i S hS hlt, EReal.coe_le_coe_iff] at hle
      exact hle
    · dsimp only [g]
      rw [stPortfolio_of_le (le_of_not_gt hlt)]
  have hg_ae : ∀ j, HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j f S = (g j S : EReal)) := by
    intro j
    rw [holdsAE_def]
    refine isNullSet_subset ?_ (isNullSet_decompStopTime_lt_top hLAE hzero_sup)
    rintro S ⟨⟨hS, hne⟩, _⟩
    refine ⟨hS, ?_⟩
    by_contra hnot_lt
    have htop : τ S = ⊤ := top_unique (le_of_not_gt hnot_lt)
    exact hne (hcoe_eq_of_lt j S hS (htop ▸ ENat.natCast_lt_top j)).symm
  refine ⟨g, ?_, hg_lb, hg_ae⟩
  rw [isSupermartingale_def]
  refine ⟨fun i S hS T hT ↦ congr_arg Real.toEReal (hg_na i S hS T hT), fun j ↦ ?_⟩
  have h1 : HoldsAE 𝒮 (fun S ↦ (g (j + 1) S : EReal) ≤ overlineSigma 𝒮 (j + 1) f S) :=
    holdsAE_mono (fun _ _ heq ↦ le_of_eq heq.symm) (hg_ae (j + 1))
  exact holdsAE_mono (fun S _ ⟨hstep, heq⟩ ↦
    hstep.trans ((overlineSigma_overlineSigma_le (Nat.le_succ j) f S).trans (le_of_eq heq)))
    (holdsAE_and (overlineSigma_mono_of_ae_le j h1) (hg_ae j))

/-! ### Minimal superhedging characterization of `σ̄_j` -/

/-- Forward superhedging representation: under `(L)`-a.e., if `f` has maturity `nf`, is bounded
below by `c : ℝ`, and satisfies `σ̄ f < ∞`, then for every `j ≤ nf` and `ε > 0`, there exist an
`Ī`-null set `Nf` and a non-anticipative sequence `H` such that
`f S ≤ (σ̄_j f S + ε) + ∑ i ∈ Finset.Ico j nf, H i S * delta S i` on `𝒮 \ Nf`. -/
theorem theorem_sigma_is_correct_forward {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {nf j : ℕ} (hj : j ≤ nf) {f : (ℕ → ℝ) → EReal} (hf : HasMaturity 𝒮 nf f)
    {c : ℝ} (hc : ∀ S ∈ 𝒮, (c : EReal) ≤ f S) (hfin : overlineSigma0 𝒮 f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Nf : Set (ℕ → ℝ)) (H : ℕ → (ℕ → ℝ) → ℝ),
      IsNullSet 𝒮 Nf ∧ IsNonAnticipativeSeq 𝒮 H ∧
      ∀ S ∈ 𝒮.carrier \ Nf,
        f S ≤ upperAdd (upperAdd (overlineSigma 𝒮 j f S) (ε : EReal))
          ((∑ i ∈ Finset.Ico j nf, H i S * delta S i : ℝ) : EReal) := by
  obtain ⟨g, hg_sup, _, hg_ae⟩ := lemma_sigma_is_correct hLAE hc hfin
  have hg_na : IsNonAnticipativeSeq 𝒮 g :=
    fun i S hS T hT ↦ EReal.coe_eq_coe_iff.mp (hg_sup.1 i S hS T hT)
  let δ : ℕ → ℝ := fun _ ↦ ε / ((nf - j : ℕ) + 1 : ℝ)
  have hδ_pos : ∀ i, 0 < δ i := fun _ ↦ by dsimp only [δ]; positivity
  have hδ_sum_le : ∑ i ∈ Finset.Ico j nf, δ i ≤ ε := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hden_pos : (0 : ℝ) < ((nf - j : ℕ) : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  let H : ℕ → (ℕ → ℝ) → ℝ := decompPortfolio 𝒮 g δ
  let N_dec : Set (ℕ → ℝ) := {S ∈ 𝒮 | decompStopTime 𝒮 g S < ⊤}
  let N_j : Set (ℕ → ℝ) := {S ∈ 𝒮 | ¬ overlineSigma 𝒮 j f S = (g j S : EReal)}
  let N_nf : Set (ℕ → ℝ) := {S ∈ 𝒮 | ¬ overlineSigma 𝒮 nf f S = (g nf S : EReal)}
  let N_L : Set (ℕ → ℝ) := {S ∈ 𝒮 | ¬ PropertyL 𝒮 S nf}
  let Nf : Set (ℕ → ℝ) := (N_dec ∪ N_j) ∪ (N_nf ∪ N_L)
  have hNf_null : IsNullSet 𝒮 Nf :=
    isNullSet_union
      (isNullSet_union (isNullSet_decompStopTime_lt_top hLAE hg_sup) (hg_ae j))
      (isNullSet_union (hg_ae nf) (holdsAE_propertyL_of_assumptionLAE hLAE nf))
  refine ⟨Nf, H, hNf_null, isNonAnticipativeSeq_decompPortfolio 𝒮 g δ, ?_⟩
  rintro S ⟨hS, hnot⟩
  have htop : decompStopTime 𝒮 g S = ⊤ :=
    top_unique (le_of_not_gt fun hlt ↦ hnot (Or.inl (Or.inl ⟨hS, hlt⟩)))
  have hgj : overlineSigma 𝒮 j f S = (g j S : EReal) :=
    by_contra fun hne ↦ hnot (Or.inl (Or.inr ⟨hS, hne⟩))
  have hgnf : overlineSigma 𝒮 nf f S = (g nf S : EReal) :=
    by_contra fun hne ↦ hnot (Or.inr (Or.inl ⟨hS, hne⟩))
  have hLnf : PropertyL 𝒮 S nf :=
    by_contra fun hnL ↦ hnot (Or.inr (Or.inr ⟨hS, hnL⟩))
  have hfnf : f S = (g nf S : EReal) := by
    rw [← hgnf, (overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL (le_refl nf) hLnf
      (hf S hS)).2]
  have hdec_nf := decomp_eq_of_decompStopTime_eq_top hg_na hδ_pos hS htop nf
  have hdec_j := decomp_eq_of_decompStopTime_eq_top hg_na hδ_pos hS htop j
  have hsum_H : ∑ i ∈ Finset.range nf, H i S * delta S i =
      (∑ i ∈ Finset.range j, H i S * delta S i) + ∑ i ∈ Finset.Ico j nf, H i S * delta S i :=
    (Finset.sum_range_add_sum_Ico (fun i ↦ H i S * delta S i) hj).symm
  have hsum_δ : ∑ i ∈ Finset.range nf, δ i =
      (∑ i ∈ Finset.range j, δ i) + ∑ i ∈ Finset.Ico j nf, δ i :=
    (Finset.sum_range_add_sum_Ico δ hj).symm
  have hA_mono : decompCompensator 𝒮 g δ j S ≤ decompCompensator 𝒮 g δ nf S :=
    monotone_decompCompensator 𝒮 g δ S hj
  have hineq : g nf S ≤ g j S + ε + ∑ i ∈ Finset.Ico j nf, H i S * delta S i := by
    dsimp only [H] at hsum_H ⊢
    linarith
  rw [hfnf, hgj, upperAdd_coe, upperAdd_coe, EReal.coe_le_coe_iff]
  exact hineq

/-- Converse superhedging bound: if `V` has maturity `j`, `H` is non-anticipative, `N_tilde`
is `Ī`-null, and `f S ≤ V S + ∑ i ∈ Finset.Ico j nf, H i S * delta S i` on `𝒮 \ N_tilde`, then
`σ̄_j f ≤ V` holds `Ī`-almost everywhere. -/
theorem theorem_sigma_is_correct_converse {𝒮 : TrajectorySpace} {nf j : ℕ}
    {f V : (ℕ → ℝ) → EReal} (hV : HasMaturity 𝒮 j V) {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsNonAnticipativeSeq 𝒮 H) {N_tilde : Set (ℕ → ℝ)} (hN : IsNullSet 𝒮 N_tilde)
    (hdom : ∀ S ∈ 𝒮.carrier \ N_tilde,
      f S ≤ upperAdd (V S) ((∑ i ∈ Finset.Ico j nf, H i S * delta S i : ℝ) : EReal)) :
    HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j f S ≤ V S) := by
  refine holdsAE_mono (fun S hS hcond_null ↦ ?_) (holdsAE_isCondNullSet_of_isNullSet hN j)
  have hbound_real : ∀ r : ℝ,
      (∀ T ∈ condSpace 𝒮 S j, T ∉ N_tilde → f T ≤ (portfolioVal r H j nf T : EReal)) →
      overlineSigma 𝒮 j f S ≤ (r : EReal) := by
    intro r hr
    have hcond_ae : HoldsCondAE 𝒮 S j (fun T ↦ f T ≤ (portfolioVal r H j nf T : EReal)) := by
      rw [holdsCondAE_def]
      refine isCondNullSet_subset ?_ hcond_null
      rintro T ⟨⟨hT, hnle⟩, _⟩
      by_contra hnot
      exact hnle (hr T hT hnot)
    exact (overlineSigma_mono_of_condAE_le hcond_ae).trans
      (overlineSigma_le_of_portfolioVal (hH.isCondPortfolio S j) fun _ _ ↦ le_rfl)
  induction hVS : V S with
  | top => exact le_top
  | coe r =>
    refine hbound_real r fun T hT hnot ↦ ?_
    have hVT : V T = (r : EReal) := (hV S hS T hT).trans hVS
    have hstep := hdom T ⟨hT.1, hnot⟩
    rwa [hVT, upperAdd_coe, ← portfolioVal_def] at hstep
  | bot =>
    refine le_of_eq (ereal_eq_bot_of_forall_le fun r ↦ hbound_real r fun T hT hnot ↦ ?_)
    have hVT : V T = ⊥ := (hV S hS T hT).trans hVS
    have hstep := hdom T ⟨hT.1, hnot⟩
    rw [hVT, bot_upperAdd_of_ne_top (EReal.coe_ne_top _)] at hstep
    exact hstep.trans bot_le

/-- Infimum characterization of `σ̄ f`: under `(L)`-a.e., if `f` has maturity `nf`, is bounded
below by `c : ℝ`, and satisfies `σ̄ f < ∞`, then `σ̄ f` equals the infimum of initial capitals
`V ∈ ℝ` admitting a non-anticipative portfolio `H` superhedging `f` at maturity `nf` a.e. -/
theorem theorem_sigma_is_correct_inf {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {nf : ℕ} {f : (ℕ → ℝ) → EReal} (hf : HasMaturity 𝒮 nf f)
    {c : ℝ} (hc : ∀ S ∈ 𝒮, (c : EReal) ≤ f S) (hfin : overlineSigma0 𝒮 f < ⊤) :
    overlineSigma0 𝒮 f =
      sInf {(V : EReal) | ∃ (V_r : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ),
        V = (V_r : EReal) ∧ IsNonAnticipativeSeq 𝒮 H ∧
        HoldsAE 𝒮
          (fun S ↦ f S ≤ ((V_r + ∑ j ∈ Finset.range nf, H j S * delta S j : ℝ) : EReal))} := by
  let A : Set EReal := {(V : EReal) | ∃ (V_r : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ),
    V = (V_r : EReal) ∧ IsNonAnticipativeSeq 𝒮 H ∧
    HoldsAE 𝒮 (fun S ↦ f S ≤ ((V_r + ∑ j ∈ Finset.range nf, H j S * delta S j : ℝ) : EReal))}
  change overlineSigma0 𝒮 f = sInf A
  by_cases hne : 𝒮.carrier.Nonempty
  · rcases hne with ⟨S_base, hS_base⟩
    have hL0 : PropertyL0 𝒮 := hLAE.1
    have hlb : (c : EReal) ≤ overlineSigma0 𝒮 f := by
      have hLS : PropertyL 𝒮 S_base 0 := (propertyL_zero_iff hS_base).mpr hL0
      have hc_eq := (overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL (le_refl 0) hLS
        (f := fun _ ↦ (c : EReal)) (fun _ _ ↦ rfl)).2
      rw [← overlineSigma_zero_eq hS_base]
      exact hc_eq.symm.trans_le (overlineSigma_mono hc S_base)
    have hne_bot : overlineSigma0 𝒮 f ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe c) hlb)
    have hne_top : overlineSigma0 𝒮 f ≠ ⊤ := ne_of_lt hfin
    let σ : ℝ := (overlineSigma0 𝒮 f).toReal
    have hσ_eq : overlineSigma0 𝒮 f = (σ : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨V_r, H, rfl, hH, hdom_ae⟩
      have hconv := theorem_sigma_is_correct_converse (f := f) (nf := nf)
        (hasMaturity_const 𝒮 0 (V_r : EReal)) hH hdom_ae (by
          rintro S ⟨hS, hnot⟩
          have hle : f S ≤ ((V_r + ∑ j ∈ Finset.range nf, H j S * delta S j : ℝ) : EReal) :=
            by_contra fun h ↦ hnot ⟨hS, h⟩
          rw [Nat.Ico_zero_eq_range, upperAdd_coe]
          exact hle)
      obtain ⟨S₀, hS₀, hle0⟩ := exists_of_holdsAE_of_propertyL0 hL0 hconv
      rwa [overlineSigma_zero_eq hS₀] at hle0
    · rw [hσ_eq]
      refine ereal_le_of_forall_add_pos fun ε hε ↦ ?_
      obtain ⟨Nf, H, hNf_null, hH, hdom⟩ :=
        theorem_sigma_is_correct_forward hLAE (Nat.zero_le nf) hf hc hfin hε
      refine sInf_le ⟨σ + ε, H, rfl, hH, ?_⟩
      rw [holdsAE_def]
      refine isNullSet_subset ?_ hNf_null
      rintro S ⟨⟨hS, hnle⟩, _⟩
      by_contra hnot
      apply hnle
      have hstep := hdom S ⟨hS, hnot⟩
      rwa [overlineSigma_zero_eq hS, hσ_eq, Nat.Ico_zero_eq_range, upperAdd_coe,
        upperAdd_coe] at hstep
  · have hbot_left : overlineSigma0 𝒮 f = ⊥ :=
      ereal_eq_bot_of_forall_le fun r ↦ by
        rw [overlineSigma0_def]
        exact overlineSigma_le_of_portfolioVal (n0 := 0) (V0 := r)
          (isCondPortfolio_zero 𝒮 _ 0) fun T hT ↦ absurd ⟨T, hT.1⟩ hne
    have hbot_right : sInf A = ⊥ :=
      ereal_eq_bot_of_forall_le fun r ↦
        sInf_le ⟨r, fun _ _ ↦ 0, rfl, fun _ _ _ _ _ ↦ rfl,
          holdsAE_of_forall fun S hS ↦ absurd ⟨S, hS⟩ hne⟩
    rw [hbot_left, hbot_right]

/-! ### Equivalence of `Ī_j = σ̄_j` and nodewise continuity from below `(L)` -/

private lemma liminf_add_left (u : ℕ → EReal) (j : ℕ) :
    liminf (fun n ↦ u (j + n)) atTop = liminf u atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨j + N, fun m hm ↦ ?_⟩
    have h1 := hN (m - j) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at h1
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN (j + n) (by omega)⟩

private lemma overlineI0_eq_overlineSigma0_of_forall_propertyL {𝒮 : TrajectorySpace}
    (hne : 𝒮.carrier.Nonempty) (hL : ∀ S ∈ 𝒮, ∀ j : ℕ, PropertyL 𝒮 S j)
    {f : (ℕ → ℝ) → EReal} (hf_nonneg : ∀ S ∈ 𝒮, 0 ≤ f S) (hf_fin : IsFiniteMaturity 𝒮 f) :
    overlineI0 𝒮 f = overlineSigma0 𝒮 f := by
  refine le_antisymm ?_ (overlineSigma_le_overlineI 𝒮 0 f (fun _ ↦ 𝒮.s0))
  by_cases htop : overlineSigma0 𝒮 f = ⊤
  · rw [htop]; exact le_top
  have hfin : overlineSigma0 𝒮 f < ⊤ := lt_top_iff_ne_top.mpr htop
  rcases hne with ⟨S_base, hS_base⟩
  have hL0 : PropertyL0 𝒮 := (propertyL_zero_iff hS_base).mp (hL S_base hS_base 0)
  have hbad_empty : IsNullSet 𝒮 (badLSet 𝒮) := by
    refine isNullSet_subset ?_ (isNullSet_empty 𝒮)
    rintro S ⟨⟨hS, j, hnL⟩, _⟩
    exact absurd (hL S hS j) hnL
  have hLAE : AssumptionLAE 𝒮 := ⟨hL0, hbad_empty⟩
  have hH1 : ConditionH1 𝒮 := conditionH1_of_forall_propertyL hL
  rcases hf_fin with ⟨nf, hf_mat⟩
  obtain ⟨g, hg_sup, hg_nonneg, hg_ae⟩ := lemma_sigma_is_correct hLAE (c := 0) hf_nonneg hfin
  have hg_na : IsNonAnticipativeSeq 𝒮 g :=
    fun i S hS T hT ↦ EReal.coe_eq_coe_iff.mp (hg_sup.1 i S hS T hT)
  obtain ⟨S₀, hS₀, heq0⟩ := exists_of_holdsAE_of_propertyL0 hL0 (hg_ae 0)
  have hsig_eq : overlineSigma0 𝒮 f = (g 0 S_base : EReal) := by
    have hmem : S₀ ∈ condSpace 𝒮 S_base 0 := (condSpace_zero hS_base).symm ▸ hS₀
    rw [← overlineSigma_zero_eq hS₀, heq0, hg_na 0 S_base hS_base S₀ hmem]
  rw [hsig_eq]
  refine ereal_le_of_forall_add_pos fun ε hε ↦ ?_
  let δ : ℕ → ℝ := fun i ↦ ε * (1 / 2 : ℝ) ^ (i + 1)
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by dsimp only [δ]; positivity
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hδ_eq : δ = fun i : ℕ ↦ (ε * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ i := by
    ext i
    dsimp only [δ]
    rw [pow_succ', mul_assoc]
  have hδ_sum : Summable δ := by
    rw [hδ_eq]
    exact hgeom.mul_left (ε * (1 / 2 : ℝ))
  have hδ_tsum : ∑' i, δ i = ε := by
    rw [hδ_eq, tsum_mul_left, tsum_geometric_two]
    ring
  let V0 : ℝ := g 0 S_base + ∑' i, δ i
  have hV0_eq : V0 = g 0 S_base + ε := by dsimp only [V0]; rw [hδ_tsum]
  have hV0_nonneg : 0 ≤ V0 := by
    rw [hV0_eq]
    linarith [hg_nonneg 0 S_base hS_base]
  let H_raw : ℕ → (ℕ → ℝ) → ℝ := decompPortfolio 𝒮 g δ
  let H0 : ℕ → (ℕ → ℝ) → ℝ := fun i T ↦ if i < nf then H_raw i T else 0
  have hnp_raw : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 V0 H_raw := by
    rw [isNonnegCondPortfolio_def]
    refine ⟨(isNonAnticipativeSeq_decompPortfolio 𝒮 g δ).isCondPortfolio _ 0, hV0_nonneg,
      fun n _ T hT ↦ ?_⟩
    have hT_mem : T ∈ 𝒮 := hT.1
    have hT0 : T ∈ condSpace 𝒮 S_base 0 := (condSpace_zero hS_base).symm ▸ hT_mem
    have hg0 : g 0 T = g 0 S_base := hg_na 0 S_base hS_base T hT0
    rw [portfolioVal_def, Nat.Ico_zero_eq_range]
    dsimp only [V0]
    rw [← hg0]
    exact lemma_positive_martingale hLAE hH1 hg_sup hg_nonneg hδ_pos hδ_sum hT_mem n
  have hnp0 : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 V0 H0 :=
    hnp_raw.truncate (Nat.zero_le nf)
  let N_dec : Set (ℕ → ℝ) := {T ∈ 𝒮 | decompStopTime 𝒮 g T < ⊤}
  let N_nf : Set (ℕ → ℝ) := {T ∈ 𝒮 | ¬ overlineSigma 𝒮 nf f T = (g nf T : EReal)}
  let Nf : Set (ℕ → ℝ) := N_dec ∪ N_nf
  have hNf_null : IsNullSet 𝒮 Nf :=
    isNullSet_union (isNullSet_decompStopTime_lt_top hLAE hg_sup) (hg_ae nf)
  have hcov_all : ∀ T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0,
      f T ≤ upperAdd (liminfPortfolio V0 H0 0 T) (⊤ * indicatorEReal Nf T) := by
    intro T hT
    by_cases hmem : T ∈ Nf
    · rw [indicatorEReal_of_mem hmem, mul_one, upperAdd_top]
      exact le_top
    · rw [indicatorEReal_of_notMem hmem, mul_zero, upperAdd_zero,
        liminfPortfolio_eq_of_truncate V0 H_raw (Nat.zero_le nf) T]
      have hT_mem : T ∈ 𝒮 := hT.1
      have htop_T : decompStopTime 𝒮 g T = ⊤ :=
        top_unique (le_of_not_gt fun hlt ↦ hmem (Or.inl ⟨hT_mem, hlt⟩))
      have hgnf_T : overlineSigma 𝒮 nf f T = (g nf T : EReal) :=
        by_contra fun hne' ↦ hmem (Or.inr ⟨hT_mem, hne'⟩)
      have hfnf_T : f T = (g nf T : EReal) := by
        rw [← hgnf_T, (overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL (le_refl nf)
          (hL T hT_mem nf) (hf_mat T hT_mem)).2]
      have hdec := decomp_eq_of_decompStopTime_eq_top hg_na hδ_pos hT_mem htop_T nf
      have hA_nonneg : 0 ≤ decompCompensator 𝒮 g δ nf T := by
        simpa using monotone_decompCompensator 𝒮 g δ T (Nat.zero_le nf)
      have hsum_le : ∑ i ∈ Finset.range nf, δ i ≤ ∑' i, δ i :=
        hδ_sum.sum_le_tsum (Finset.range nf) fun i _ ↦ (hδ_pos i).le
      have hT0 : T ∈ condSpace 𝒮 S_base 0 := (condSpace_zero hS_base).symm ▸ hT_mem
      have hg0 : g 0 T = g 0 S_base := hg_na 0 S_base hS_base T hT0
      rw [hfnf_T, portfolioVal_def, Nat.Ico_zero_eq_range, EReal.coe_le_coe_iff]
      dsimp only [V0, H_raw]
      linarith
  have hI_H0 : overlineI0 𝒮 (fun T ↦ liminfPortfolio V0 H0 0 T) ≤ (V0 : EReal) := by
    let V_seq : ℕ → ℝ := fun m ↦ if m = 0 then V0 else 0
    let H_seq : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m ↦ if m = 0 then H0 else fun _ _ ↦ 0
    have hnp_seq : ∀ m, IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (V_seq m) (H_seq m) := by
      intro m
      by_cases hm : m = 0
      · simpa [V_seq, H_seq, hm] using hnp0
      · simpa [V_seq, H_seq, hm] using isNonnegCondPortfolio_const (𝒮 := 𝒮)
          (S := fun _ ↦ 𝒮.s0) (j := 0) (le_refl (0 : ℝ))
    have hcov_seq : ∀ T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0,
        liminfPortfolio V0 H0 0 T ≤
          nonnegSeries (fun m ↦ liminfPortfolio (V_seq m) (H_seq m) 0 T) := fun T _ ↦ by
      simpa [V_seq, H_seq] using
        le_nonnegSeries (fun m ↦ liminfPortfolio (V_seq m) (H_seq m) 0 T) 0
    have hser_eq : nonnegSeries (fun m ↦ (V_seq m : EReal)) = (V0 : EReal) := by
      have hfun : (fun m ↦ (V_seq m : EReal)) = fun m ↦ if m = 0 then (V0 : EReal) else 0 := by
        ext m; dsimp only [V_seq]; split_ifs <;> simp
      rw [hfun, nonnegSeries_single 0 (EReal.coe_nonneg.mpr hV0_nonneg)]
    rw [overlineI0_def, ← hser_eq]
    exact overlineI_le_of_cover hnp_seq hcov_seq
  have hI_null : overlineI0 𝒮 (fun T ↦ ⊤ * indicatorEReal Nf T) = 0 := by
    have hnf_fn : IsCondNullFn 𝒮 (fun _ ↦ 𝒮.s0) 0 (fun T ↦ ⊤ * indicatorEReal Nf T) :=
      isCondNullFn_top_indicator_iff.mpr hNf_null
    rw [isCondNullFn_def,
      condNorm_eq_overlineI_of_nonneg (fun T _ ↦ top_mul_indicatorEReal_nonneg Nf T)] at hnf_fn
    exact hnf_fn
  calc
    overlineI0 𝒮 f ≤
        overlineI0 𝒮 (fun T ↦ upperAdd (liminfPortfolio V0 H0 0 T) (⊤ * indicatorEReal Nf T)) :=
      overlineI_mono_on_condSpace hcov_all
    _ ≤ upperAdd (overlineI0 𝒮 (fun T ↦ liminfPortfolio V0 H0 0 T))
          (overlineI0 𝒮 (fun T ↦ ⊤ * indicatorEReal Nf T)) :=
      overlineI_upperAdd_le 𝒮 0 (fun T hT ↦ liminfPortfolio_nonneg hnp0 hT)
        (fun T _ ↦ top_mul_indicatorEReal_nonneg Nf T)
    _ ≤ upperAdd (V0 : EReal) 0 := by
      rw [hI_null]
      exact upperAdd_le_upperAdd hI_H0 le_rfl
    _ = ((g 0 S_base + ε : ℝ) : EReal) := by rw [upperAdd_zero, hV0_eq]

private def shiftPort (S : ℕ → ℝ) (j : ℕ) (H : ℕ → (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  fun i U ↦ H (j + i) (unshiftTraj S j U)

private def unshiftPort (j : ℕ) (K : ℕ → (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  fun i T ↦ if j ≤ i then K (i - j) (fun m ↦ T (j + m)) else 0

private lemma portfolioVal_shiftPort (S : ℕ → ℝ) (j n : ℕ) (V : ℝ)
    (H : ℕ → (ℕ → ℝ) → ℝ) (U : ℕ → ℝ) :
    portfolioVal V (shiftPort S j H) 0 n U =
      portfolioVal V H j (j + n) (unshiftTraj S j U) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [portfolioVal_succ _ _ (Nat.zero_le k), ih, Nat.add_succ,
      portfolioVal_succ _ _ (Nat.le_add_right j k)]
    have hdel : delta (unshiftTraj S j U) (j + k) = delta U k := by
      rw [delta_def, delta_def, Nat.add_assoc, unshiftTraj_add, unshiftTraj_add]
    rw [hdel]
    rfl

private lemma liminfPortfolio_shiftPort (S : ℕ → ℝ) (j : ℕ) (V : ℝ)
    (H : ℕ → (ℕ → ℝ) → ℝ) (U : ℕ → ℝ) :
    liminfPortfolio V (shiftPort S j H) 0 U =
      liminfPortfolio V H j (unshiftTraj S j U) := by
  rw [liminfPortfolio_def, liminfPortfolio_def]
  simp_rw [portfolioVal_shiftPort S j _ V H U]
  exact liminf_add_left (fun n ↦ (portfolioVal V H j n (unshiftTraj S j U) : EReal)) j

private lemma isCondPortfolio_shiftPort {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsCondPortfolio 𝒮 S j H) :
    IsCondPortfolio (shiftSpace 𝒮 S j) (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 (shiftPort S j H) := by
  rw [isCondPortfolio_def]
  intro i _ U hU W hW hUW
  have hTU : unshiftTraj S j U ∈ condSpace 𝒮 S j := unshiftTraj_mem_condSpace hU.1
  have hTW : unshiftTraj S j W ∈ condSpace 𝒮 S j := unshiftTraj_mem_condSpace hW.1
  refine hH (j + i) (Nat.le_add_right j i) _ hTU _ hTW fun m hm ↦ ?_
  rw [unshiftTraj_def, unshiftTraj_def]
  dsimp only
  split_ifs with hmj
  · rfl
  · exact hUW (m - j) (by omega)

private lemma isNonnegCondPortfolio_shiftPort {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {V : ℝ} {H : ℕ → (ℕ → ℝ) → ℝ} (hnp : IsNonnegCondPortfolio 𝒮 S j V H) :
    IsNonnegCondPortfolio (shiftSpace 𝒮 S j) (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0
      V (shiftPort S j H) := by
  rw [isNonnegCondPortfolio_def]
  refine ⟨isCondPortfolio_shiftPort hnp.1, hnp.2.1, fun n _ U hU ↦ ?_⟩
  rw [portfolioVal_shiftPort S j n V H U]
  exact hnp.2.2 (j + n) (Nat.le_add_right j n) _ (unshiftTraj_mem_condSpace hU.1)

private lemma portfolioVal_unshiftPort (j k n : ℕ) (V : ℝ)
    (K : ℕ → (ℕ → ℝ) → ℝ) (T : ℕ → ℝ) :
    portfolioVal V (unshiftPort j K) (j + k) (j + n) T =
      portfolioVal V K k n (fun m ↦ T (j + m)) := by
  by_cases hkn : k ≤ n
  · induction n, hkn using Nat.le_induction with
    | base => simp
    | succ r hkr ih =>
      rw [Nat.add_succ, portfolioVal_succ _ _ (Nat.add_le_add_left hkr j), ih,
        portfolioVal_succ _ _ hkr]
      dsimp only [unshiftPort]
      split_ifs with hjr
      · rw [Nat.add_sub_cancel_left, delta_shift]
      · exact absurd (Nat.le_add_right j r) hjr
  · have hnk : n ≤ k := le_of_not_ge hkn
    rw [portfolioVal_of_le _ _ (Nat.add_le_add_left hnk j), portfolioVal_of_le _ _ hnk]

private lemma liminfPortfolio_unshiftPort (j k : ℕ) (V : ℝ)
    (K : ℕ → (ℕ → ℝ) → ℝ) (T : ℕ → ℝ) :
    liminfPortfolio V (unshiftPort j K) (j + k) T =
      liminfPortfolio V K k (fun m ↦ T (j + m)) := by
  rw [liminfPortfolio_def, liminfPortfolio_def,
    ← liminf_add_left (fun n ↦ (portfolioVal V (unshiftPort j K) (j + k) n T : EReal)) j]
  simp_rw [portfolioVal_unshiftPort j k _ V K T]

private lemma isCondPortfolio_unshiftPort {𝒮 : TrajectorySpace} {S U : ℕ → ℝ} {j k : ℕ}
    (hU : U ∈ shiftSpace 𝒮 S j) {K : ℕ → (ℕ → ℝ) → ℝ}
    (hK : IsCondPortfolio (shiftSpace 𝒮 S j) U k K) :
    IsCondPortfolio 𝒮 (unshiftTraj S j U) (j + k) (unshiftPort j K) := by
  rw [isCondPortfolio_def]
  intro i hi T₁ hT₁ T₂ hT₂ hagree
  have hji : j ≤ i := (Nat.le_add_right j k).trans hi
  dsimp only [unshiftPort]
  split_ifs
  have hW₁ : (fun m ↦ T₁ (j + m)) ∈ condSpace (shiftSpace 𝒮 S j) U k :=
    (mem_condSpace_shiftSpace_iff hU).mpr ⟨T₁, hT₁, rfl⟩
  have hW₂ : (fun m ↦ T₂ (j + m)) ∈ condSpace (shiftSpace 𝒮 S j) U k :=
    (mem_condSpace_shiftSpace_iff hU).mpr ⟨T₂, hT₂, rfl⟩
  exact hK (i - j) (by omega) _ hW₁ _ hW₂ fun m hm ↦ hagree (j + m) (by omega)

private lemma isNonnegCondPortfolio_unshiftPort {𝒮 : TrajectorySpace} {S U : ℕ → ℝ} {j k : ℕ}
    (hU : U ∈ shiftSpace 𝒮 S j) {V : ℝ} {K : ℕ → (ℕ → ℝ) → ℝ}
    (hnp : IsNonnegCondPortfolio (shiftSpace 𝒮 S j) U k V K) :
    IsNonnegCondPortfolio 𝒮 (unshiftTraj S j U) (j + k) V (unshiftPort j K) := by
  rw [isNonnegCondPortfolio_def]
  refine ⟨isCondPortfolio_unshiftPort hU hnp.1, hnp.2.1, fun n hn T hT ↦ ?_⟩
  have hW : (fun m ↦ T (j + m)) ∈ condSpace (shiftSpace 𝒮 S j) U k :=
    (mem_condSpace_shiftSpace_iff hU).mpr ⟨T, hT, rfl⟩
  have hnj : j + (n - j) = n := by omega
  rw [← hnj, portfolioVal_unshiftPort j k (n - j) V K T]
  exact hnp.2.2 (n - j) (by omega) _ hW

private lemma isCondPortfolio_unshiftPort_init {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (j : ℕ) {K : ℕ → (ℕ → ℝ) → ℝ}
    (hK : IsCondPortfolio (shiftSpace 𝒮 S j) (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 K) :
    IsCondPortfolio 𝒮 S j (unshiftPort j K) := by
  let U₀ : ℕ → ℝ := fun i ↦ S (j + i)
  have hU₀ : U₀ ∈ shiftSpace 𝒮 S j := mem_shiftSpace_iff.mpr ⟨S, self_mem_condSpace hS j, rfl⟩
  have hun_U₀ : unshiftTraj S j U₀ = S := unshiftTraj_shift (self_mem_condSpace hS j)
  have hcond_eq : condSpace (shiftSpace 𝒮 S j) U₀ 0 =
      condSpace (shiftSpace 𝒮 S j) (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 := by
    ext W
    rw [condSpace_zero hU₀, mem_condSpace_init_iff]
    rfl
  have hK_U₀ : IsCondPortfolio (shiftSpace 𝒮 S j) U₀ 0 K := fun i hi W₁ hW₁ W₂ hW₂ hagree ↦
    hK i hi W₁ (hcond_eq ▸ hW₁) W₂ (hcond_eq ▸ hW₂) hagree
  simpa only [hun_U₀, Nat.add_zero] using isCondPortfolio_unshiftPort hU₀ hK_U₀

private lemma isNonnegCondPortfolio_unshiftPort_init {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) (j : ℕ) {V : ℝ} {K : ℕ → (ℕ → ℝ) → ℝ}
    (hnp : IsNonnegCondPortfolio (shiftSpace 𝒮 S j) (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 V K) :
    IsNonnegCondPortfolio 𝒮 S j V (unshiftPort j K) := by
  rw [isNonnegCondPortfolio_def]
  refine ⟨isCondPortfolio_unshiftPort_init hS j hnp.1, hnp.2.1, fun n hn T hT ↦ ?_⟩
  have hnj : j + (n - j) = n := by omega
  have hW : (fun m ↦ T (j + m)) ∈ condSpace (shiftSpace 𝒮 S j)
      (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 :=
    mem_condSpace_init_iff.mpr (mem_shiftSpace_iff.mpr ⟨T, hT, rfl⟩)
  have hval : portfolioVal V (unshiftPort j K) j n T =
      portfolioVal V K 0 (n - j) (fun m ↦ T (j + m)) := by
    simpa only [Nat.add_zero, hnj] using portfolioVal_unshiftPort j 0 (n - j) V K T
  rw [hval]
  exact hnp.2.2 (n - j) (Nat.zero_le _) _ hW

private lemma overlineI0_shiftSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ)
    (f : (ℕ → ℝ) → EReal) :
    overlineI0 (shiftSpace 𝒮 S j) (fun U ↦ f (unshiftTraj S j U)) = overlineI 𝒮 j f S := by
  refine le_antisymm ?_ ?_
  · rw [overlineI0_def, overlineI_def, overlineI_def]
    refine le_sInf ?_
    rintro _ ⟨V, H, hnp, hcov, rfl⟩
    refine sInf_le ⟨V, fun m ↦ shiftPort S j (H m),
      fun m ↦ isNonnegCondPortfolio_shiftPort (hnp m), ?_, rfl⟩
    intro U hU
    simpa only [liminfPortfolio_shiftPort S j] using hcov _ (unshiftTraj_mem_condSpace hU.1)
  · rw [overlineI0_def, overlineI_def, overlineI_def]
    refine le_sInf ?_
    rintro _ ⟨V, K, hnp, hcov, rfl⟩
    refine sInf_le ⟨V, fun m ↦ unshiftPort j (K m),
      fun m ↦ isNonnegCondPortfolio_unshiftPort_init hS j (hnp m), ?_, rfl⟩
    intro T hT
    have hW : (fun m ↦ T (j + m)) ∈ condSpace (shiftSpace 𝒮 S j)
        (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 :=
      mem_condSpace_init_iff.mpr (mem_shiftSpace_iff.mpr ⟨T, hT, rfl⟩)
    have hstep := hcov _ hW
    rw [unshiftTraj_shift hT] at hstep
    have hlim : ∀ m, liminfPortfolio (V m) (unshiftPort j (K m)) j T =
        liminfPortfolio (V m) (K m) 0 (fun r ↦ T (j + r)) := fun m ↦ by
      simpa only [Nat.add_zero] using liminfPortfolio_unshiftPort j 0 (V m) (K m) T
    simpa only [hlim] using hstep

private lemma overlineSigma0_shiftSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ)
    (f : (ℕ → ℝ) → EReal) :
    overlineSigma0 (shiftSpace 𝒮 S j) (fun U ↦ f (unshiftTraj S j U)) = overlineSigma 𝒮 j f S := by
  refine le_antisymm ?_ ?_
  · rw [overlineSigma0_def, overlineSigma_def, overlineSigma_def]
    refine le_sInf ?_
    rintro _ ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩
    refine sInf_le ⟨V0, shiftPort S j H0, n0 - j, V, fun m ↦ shiftPort S j (H m),
      isCondPortfolio_shiftPort hcp0, fun m ↦ isNonnegCondPortfolio_shiftPort (hnp m), ?_, rfl⟩
    intro U hU
    have hTU : unshiftTraj S j U ∈ condSpace 𝒮 S j := unshiftTraj_mem_condSpace hU.1
    have hv0 : portfolioVal V0 (shiftPort S j H0) 0 (n0 - j) U =
        portfolioVal V0 H0 j n0 (unshiftTraj S j U) := by
      rw [portfolioVal_shiftPort S j (n0 - j) V0 H0 U]
      by_cases hjn : j ≤ n0
      · rw [Nat.add_sub_of_le hjn]
      · have hle : n0 ≤ j := le_of_not_ge hjn
        rw [Nat.sub_eq_zero_of_le hle, Nat.add_zero, portfolioVal_self,
          portfolioVal_of_le V0 H0 hle]
    simpa only [hv0, liminfPortfolio_shiftPort S j] using hcov _ hTU
  · rw [overlineSigma0_def, overlineSigma_def, overlineSigma_def]
    refine le_sInf ?_
    rintro _ ⟨V0, K0, n0, V, K, hcp0, hnp, hcov, rfl⟩
    refine sInf_le ⟨V0, unshiftPort j K0, j + n0, V, fun m ↦ unshiftPort j (K m),
      isCondPortfolio_unshiftPort_init hS j hcp0,
      fun m ↦ isNonnegCondPortfolio_unshiftPort_init hS j (hnp m), ?_, rfl⟩
    intro T hT
    have hW : (fun m ↦ T (j + m)) ∈ condSpace (shiftSpace 𝒮 S j)
        (fun _ ↦ (shiftSpace 𝒮 S j).s0) 0 :=
      mem_condSpace_init_iff.mpr (mem_shiftSpace_iff.mpr ⟨T, hT, rfl⟩)
    have hstep := hcov _ hW
    rw [unshiftTraj_shift hT] at hstep
    have hv0 : portfolioVal V0 (unshiftPort j K0) j (j + n0) T =
        portfolioVal V0 K0 0 n0 (fun m ↦ T (j + m)) := by
      simpa only [Nat.add_zero] using portfolioVal_unshiftPort j 0 n0 V0 K0 T
    have hlim : ∀ m, liminfPortfolio (V m) (unshiftPort j (K m)) j T =
        liminfPortfolio (V m) (K m) 0 (fun r ↦ T (j + r)) := fun m ↦ by
      simpa only [Nat.add_zero] using liminfPortfolio_unshiftPort j 0 (V m) (K m) T
    simpa only [hv0, hlim] using hstep

private lemma propertyL_shiftSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : ∀ T ∈ 𝒮, ∀ k : ℕ, PropertyL 𝒮 T k) :
    ∀ U ∈ shiftSpace 𝒮 S j, ∀ k : ℕ, PropertyL (shiftSpace 𝒮 S j) U k := by
  intro U hU k
  rw [propertyL_def]
  intro V0 K0 nf V K hcp0 hnp hcov
  have hTU : unshiftTraj S j U ∈ condSpace 𝒮 S j := unshiftTraj_mem_condSpace hU
  refine hL _ hTU.1 (j + k) V0 (unshiftPort j K0) (j + nf) V (fun m ↦ unshiftPort j (K m))
    (isCondPortfolio_unshiftPort hU hcp0)
    (fun m ↦ isNonnegCondPortfolio_unshiftPort hU (hnp m)) ?_
  intro T hT
  have hW : (fun m ↦ T (j + m)) ∈ condSpace (shiftSpace 𝒮 S j) U k :=
    (mem_condSpace_shiftSpace_iff hU).mpr ⟨T, hT, rfl⟩
  simpa only [portfolioVal_unshiftPort j k nf, liminfPortfolio_unshiftPort j k] using hcov _ hW

private lemma isFiniteMaturity_shiftSpace {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {f : (ℕ → ℝ) → EReal} (hf : IsFiniteMaturity 𝒮 f) :
    IsFiniteMaturity (shiftSpace 𝒮 S j) (fun U ↦ f (unshiftTraj S j U)) := by
  rcases hf with ⟨nf, hf_mat⟩
  refine ⟨nf - j, fun U hU W hW ↦ ?_⟩
  rcases (mem_condSpace_shiftSpace_iff hU).mp hW with ⟨T, hT, rfl⟩
  have hTU : unshiftTraj S j U ∈ condSpace 𝒮 S j := unshiftTraj_mem_condSpace hU
  have hT_S : T ∈ condSpace 𝒮 S j := by
    have hT_j : T ∈ condSpace 𝒮 (unshiftTraj S j U) j :=
      condSpace_mono (Nat.le_add_right j (nf - j)) hT
    rwa [condSpace_eq_of_mem hTU] at hT_j
  dsimp only
  rw [unshiftTraj_shift hT_S]
  exact hf_mat _ hTU.1 T (condSpace_mono (by omega) hT)

/-- Equivalence of the two conditional superhedging operators: `Ī_j f(S) = σ̄_j f(S)` holds for
every nonnegative finite-maturity function `f` and every node `(S, j)` if and only if conditional
continuity from below `(L_{(S, j)})` holds at every node `(S, j)`. -/
theorem theorem_K (𝒮 : TrajectorySpace) :
    (∀ f : (ℕ → ℝ) → EReal, (∀ S ∈ 𝒮, 0 ≤ f S) → IsFiniteMaturity 𝒮 f →
      ∀ S ∈ 𝒮, ∀ j : ℕ, overlineI 𝒮 j f S = overlineSigma 𝒮 j f S) ↔
    (∀ S ∈ 𝒮, ∀ j : ℕ, PropertyL 𝒮 S j) := by
  constructor
  · intro hEq S hS j
    have h0 : overlineSigma 𝒮 j (fun _ ↦ 0) S = 0 := by
      rw [← hEq (fun _ ↦ 0) (fun _ _ ↦ le_rfl) ⟨0, hasMaturity_const 𝒮 0 0⟩ S hS j,
        overlineI_zero]
    exact propertyL_of_overlineSigma_zero_eq_zero h0
  · intro hL f hf_nonneg hf_fin S hS j
    have hne : (shiftSpace 𝒮 S j).carrier.Nonempty :=
      ⟨fun i ↦ S (j + i), mem_shiftSpace_iff.mpr ⟨S, self_mem_condSpace hS j, rfl⟩⟩
    have hstep := overlineI0_eq_overlineSigma0_of_forall_propertyL hne
      (propertyL_shiftSpace hL)
      (fun U hU ↦ hf_nonneg _ (unshiftTraj_mem_condSpace hU).1)
      (isFiniteMaturity_shiftSpace hf_fin)
    rwa [overlineI0_shiftSpace hS j f, overlineSigma0_shiftSpace hS j f] at hstep

end Papers.arxiv_2312_14445
