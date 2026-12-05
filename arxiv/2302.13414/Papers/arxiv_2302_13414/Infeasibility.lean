module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.Algorithm

import Mathlib.Tactic.Linarith

/-!
# Infeasibility Soundness for Algorithm 1 (Section 3.4)

Exact infeasibility certification for Algorithm 1 (`algoStep` and `algoTrace`): whenever the
algorithm returns `.infeasible`, the subproblem has no feasible deviation vector under
`IsSpecInterval` (and in particular under `(SPEC-LU)`), from Theorem 10 (`Infeasibility` part) of
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse
optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.not_isFeasibleProblem_of_algoStep_infeasible`: single-step
  infeasibility soundness for all 10 infeasible exit cases.
- `Papers.arxiv_2302_13414.not_isFeasibleProblem_of_algoTrace_infeasible`: trace-level
  infeasibility soundness under `IsSpecInterval`.

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`,
  , lines 856–1044).

## Formalization Notes

- Includes Case 1 (`c1_eq_infeasible`) when `μ(F_i) = μ(F*)` and `F_i \ S₀ = F* \ S₀`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Infeasibility soundness of Algorithm 1 -/

section Infeasibility

variable {S : Type*} [DecidableEq S]

private lemma feasible_cost_sub_le {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} {p : S → ℝ}
    (hp : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p)
    {F : Finset S} (hF : F ∈ ℱ) :
    setCost c FStar - setCost c F ≤
      ∑ s ∈ (FStar \ F) \ b.S₀, p s - ∑ s ∈ (F \ FStar) \ b.S₀, p s := by
  have hp0 : ∀ s ∈ b.S₀, p s = 0 := fun s hs ↦ by
    have hps := hp.2 s
    simp only [SpecLUBounds.lower_of_mem_S₀ _ _ _ hs, SpecLUBounds.upper_of_mem_S₀ _ _ _ hs,
      inBound_iff, botLe_coe, leTop_coe] at hps
    exact le_antisymm hps.2 hps.1
  have hsum_sdiff : ∀ A : Finset S, setCost p A = ∑ s ∈ A \ b.S₀, p s := fun A ↦ by
    have hdisj : Disjoint (A ∩ b.S₀) (A \ b.S₀) :=
      Finset.disjoint_left.mpr fun s hs1 hs2 ↦
        (Finset.mem_sdiff.mp hs2).2 (Finset.mem_inter.mp hs1).2
    have hunion : (A ∩ b.S₀) ∪ (A \ b.S₀) = A := by
      ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [← hunion, setCost_def, Finset.sum_union hdisj]
    rw [Finset.sum_eq_zero (fun s hs ↦ hp0 s (Finset.mem_inter.mp hs).2), zero_add]
  have hle : setCost (fun s ↦ c s - p s) FStar - setCost (fun s ↦ c s - p s) F ≤ 0 :=
    sub_nonpos.mpr (hp.1.2 F hF)
  simp only [setCost_sub] at hle
  have hpsub := setCost_sub_setCost p FStar F
  rw [hsum_sdiff (FStar \ F), hsum_sdiff (F \ FStar)] at hpsub
  linarith

private lemma sum_p_le_uin_mul {b : SpecLUBounds S} {FStar F : Finset S} {w p : S → ℝ}
    {uin : ℝ} (huin : b.uin = (uin : WithTop ℝ))
    (hp : ∀ s, inBound (b.lower FStar w s) (b.upper FStar w s) (p s)) :
    ∑ s ∈ (FStar \ F) \ b.S₀, p s ≤ uin * mu w b.S₀ (FStar \ F) := by
  simp only [mu_def, invWeightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hsF := (Finset.mem_sdiff.mp hsFF).1
  have hps := (hp s).2
  rw [SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF, huin, scaleTop_coe, leTop_coe,
    mul_comm (w s)⁻¹ uin] at hps
  exact hps

private lemma lout_mul_le_sum_p {b : SpecLUBounds S} {FStar F : Finset S} {w p : S → ℝ}
    {lout : ℝ} (hlout : b.lout = (lout : WithBot ℝ))
    (hp : ∀ s, inBound (b.lower FStar w s) (b.upper FStar w s) (p s)) :
    lout * mu w b.S₀ (F \ FStar) ≤ ∑ s ∈ (F \ FStar) \ b.S₀, p s := by
  simp only [mu_def, invWeightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hsF := (Finset.mem_sdiff.mp hsFF).2
  have hps := (hp s).1
  rw [SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF, hlout, scaleBot_coe, botLe_coe,
    mul_comm (w s)⁻¹ lout] at hps
  exact hps

private lemma sdiff_sdiff_empty {A B S₀ : Finset S} (h : A \ S₀ ⊆ B \ S₀) :
    (A \ B) \ S₀ = ∅ := by
  ext s
  simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
  intro hsAB hs₀
  exact hsAB.2 (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hsAB.1, hs₀⟩))).1

private lemma infeasible_of_f4 {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} {p : S → ℝ} (hw : ∀ s, 0 < w s)
    (hp : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p)
    {st : AlgoState S} (hF : st.F ∈ ℱ)
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    {uin lout : ℝ} (huin : b.uin = (uin : WithTop ℝ)) (hlout : b.lout = (lout : WithBot ℝ))
    (hsub : ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀))
    (hlt : st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F < lout) :
    False := by
  have hpos : 0 < mu w b.S₀ (st.F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hmul : f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F *
      mu w b.S₀ (st.F \ FStar) < (lout - st.D) * mu w b.S₀ (st.F \ FStar) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [f4_def, div_mul_cancel₀ _ hpos.ne'] at hmul
  have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
  have hmu := mu_sub_mu w b.S₀ FStar st.F
  rw [hmu, mul_sub] at hcur
  rw [sub_mul, sub_mul, sub_mul] at hmul
  have hfeas := feasible_cost_sub_le hp hF
  have h1 := sum_p_le_uin_mul huin hp.2 (F := st.F)
  have h2 := lout_mul_le_sum_p hlout hp.2 (F := st.F)
  linarith

private lemma infeasible_of_subset_uin {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} {p : S → ℝ} (hw : ∀ s, 0 < w s)
    (hp : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p)
    {st : AlgoState S} (hF : st.F ∈ ℱ)
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    (hmu : mu w b.S₀ st.F < mu w b.S₀ FStar) (hsub : st.F \ b.S₀ ⊆ FStar \ b.S₀)
    {uin : ℝ} (huin : b.uin = (uin : WithTop ℝ))
    (hlt : uin < st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) :
    False := by
  have hpos : 0 < mu w b.S₀ FStar - mu w b.S₀ st.F := sub_pos.mpr hmu
  have hmul : (uin - st.d - st.D) * (mu w b.S₀ FStar - mu w b.S₀ st.F) <
      f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F *
        (mu w b.S₀ FStar - mu w b.S₀ st.F) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [f3_mul _ hpos.ne'] at hmul
  have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
  have hempty : (st.F \ FStar) \ b.S₀ = ∅ := sdiff_sdiff_empty hsub
  have hmu0 : mu w b.S₀ (st.F \ FStar) = 0 := mu_sdiff_empty_of_subset hsub
  have hmu' : mu w b.S₀ FStar - mu w b.S₀ st.F = mu w b.S₀ (FStar \ st.F) := by
    linarith [mu_sub_mu w b.S₀ FStar st.F]
  rw [hmu'] at hcur hmul
  rw [sub_mul, sub_mul] at hmul
  have hfeas := feasible_cost_sub_le hp hF
  rw [hempty, Finset.sum_empty, sub_zero] at hfeas
  have h1 := sum_p_le_uin_mul huin hp.2 (F := st.F)
  linarith

private lemma infeasible_of_f9 {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} {p : S → ℝ} (hw : ∀ s, 0 < w s)
    (hp : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p)
    {st : AlgoState S} (hF : st.F ∈ ℱ)
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    {uin lout : ℝ} (huin : b.uin = (uin : WithTop ℝ)) (hlout : b.lout = (lout : WithBot ℝ))
    (hsub : ¬ (FStar \ b.S₀ ⊆ st.F \ b.S₀))
    (hlt : uin < st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F + lout) :
    False := by
  have hpos : 0 < mu w b.S₀ (FStar \ st.F) := mu_sdiff_pos_of_not_subset hw hsub
  have hmul : (uin - st.d - lout) * mu w b.S₀ (FStar \ st.F) <
      f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F *
        mu w b.S₀ (FStar \ st.F) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [f9_mul hw hsub] at hmul
  have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
  have hmu := mu_sub_mu w b.S₀ FStar st.F
  rw [hmu, mul_sub] at hcur
  rw [hmu, mul_sub, sub_mul] at hmul
  rw [sub_mul, sub_mul] at hmul
  have hfeas := feasible_cost_sub_le hp hF
  have h1 := sum_p_le_uin_mul huin hp.2 (F := st.F)
  have h2 := lout_mul_le_sum_p hlout hp.2 (F := st.F)
  linarith

private lemma infeasible_of_subset_lout {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} {p : S → ℝ} (hw : ∀ s, 0 < w s)
    (hp : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p)
    {st : AlgoState S} (hF : st.F ∈ ℱ)
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    (hmu : mu w b.S₀ FStar < mu w b.S₀ st.F) (hsub : FStar \ b.S₀ ⊆ st.F \ b.S₀)
    {lout : ℝ} (hlout : b.lout = (lout : WithBot ℝ))
    (hlt : st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F < lout) :
    False := by
  have hpos : 0 < mu w b.S₀ (st.F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hmul : f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F * mu w b.S₀ (st.F \ FStar) <
      (lout - st.D) * mu w b.S₀ (st.F \ FStar) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
  have hempty : (FStar \ st.F) \ b.S₀ = ∅ := sdiff_sdiff_empty hsub
  have hmu0 : mu w b.S₀ (FStar \ st.F) = 0 := mu_sdiff_empty_of_subset hsub
  have hmu' : mu w b.S₀ FStar - mu w b.S₀ st.F = -mu w b.S₀ (st.F \ FStar) := by
    linarith [mu_sub_mu w b.S₀ FStar st.F]
  have hf3m : f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F *
      (-mu w b.S₀ (st.F \ FStar)) =
      setCost (curCost b FStar c w st.d st.D) FStar -
        setCost (curCost b FStar c w st.d st.D) st.F := by
    rw [← hmu']
    exact f3_mul _ (sub_ne_zero.mpr hmu.ne)
  rw [hmu', mul_neg] at hcur
  rw [hmu0, mul_zero, sub_zero] at hcur
  rw [sub_mul] at hmul
  have hfeas := feasible_cost_sub_le hp hF
  rw [hempty, Finset.sum_empty, zero_sub] at hfeas
  have h2 := lout_mul_le_sum_p hlout hp.2 (F := st.F)
  linarith

/-- Single-step infeasibility soundness: if `algoStep` exits with `.infeasible case` from a
valid `AlgoStateInv` state, then the subproblem has no feasible deviation. -/
theorem not_isFeasibleProblem_of_algoStep_infeasible {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle) {st : AlgoState S}
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    (hF : st.F = oracle (curCost b FStar c w st.d st.D))
    {case : AlgoCase} (hstep : algoStep oracle b FStar c w st = .infeasible case) :
    ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
  rintro ⟨p, hp⟩
  have hstF : st.F ∈ ℱ := by rw [hF]; exact (hor _).1
  obtain ⟨hlt, _, hspec⟩ := algoStep_infeasible_spec hstep
  cases case with
  | c1_1 | c1_2_1 | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1
  | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1
  | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1
  | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 => exact False.elim hspec
  | c1_eq_infeasible =>
    rcases hspec with ⟨hmu, heq⟩
    have he1 : (FStar \ st.F) \ b.S₀ = ∅ := sdiff_sdiff_empty heq.symm.subset
    have he2 : (st.F \ FStar) \ b.S₀ = ∅ := sdiff_sdiff_empty heq.subset
    have hmu0 : mu w b.S₀ (FStar \ st.F) = 0 := mu_sdiff_empty_of_subset heq.symm.subset
    have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
    have hfeas := feasible_cost_sub_le hp hstF
    rw [he1, he2, Finset.sum_empty, sub_zero] at hfeas
    rw [hmu, sub_self, mul_zero, hmu0, mul_zero, sub_zero, sub_zero] at hcur
    linarith
  | c1_2_2 =>
    rcases hspec with ⟨hmu, hne, uin, lout, huin, hlout, hltIn, hltOut⟩
    have hpos : 0 < mu w b.S₀ (FStar \ st.F) := mu_sdiff_pos_of_ne_of_mu_eq hw hmu hne
    have hlt_in : uin - lout < st.d + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F := by
      rw [f2_def, ← f1_def] at hltOut
      linarith
    have hmul : (uin - lout) * mu w b.S₀ (FStar \ st.F) <
        (st.d + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) *
          mu w b.S₀ (FStar \ st.F) :=
      mul_lt_mul_of_pos_right hlt_in hpos
    rw [add_mul, sub_mul, f1_mul hw _ hmu hne] at hmul
    have hcur := setCost_curCost_sub FStar st.F c hw hin hout (b := b)
    have hmu' : mu w b.S₀ (st.F \ FStar) = mu w b.S₀ (FStar \ st.F) := by
      linarith [mu_sub_mu w b.S₀ FStar st.F]
    have hfeas := feasible_cost_sub_le hp hstF
    have h1 := sum_p_le_uin_mul huin hp.2 (F := st.F)
    have h2 := lout_mul_le_sum_p hlout hp.2 (F := st.F)
    rw [hmu'] at h2
    rw [hmu, sub_self, mul_zero, sub_zero] at hcur
    linarith
  | c2_1_2_2 =>
    rcases hspec with ⟨hmu, _, uin, huin, hltIn, hsub | ⟨lout, hlout, hltOut⟩⟩
    · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub huin hltIn
    · by_cases hsub' : st.F \ b.S₀ ⊆ FStar \ b.S₀
      · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub' huin hltIn
      · exact infeasible_of_f4 hw hp hstF hin hout huin hlout hsub' hltOut
  | c2_2_2_2 =>
    rcases hspec with ⟨hmu, _, uout, uin, _, huin, hltOut, hltIn, hsub | ⟨lout, hlout, hlt4⟩⟩
    · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub huin
        (by rw [← f6_add_sub_eq_f3_of_subset hw hmu hsub uout _ st.D]; linarith)
    · by_cases hsub' : st.F \ b.S₀ ⊆ FStar \ b.S₀
      · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub' huin
          (by rw [← f6_add_sub_eq_f3_of_subset hw hmu hsub' uout _ st.D]; linarith)
      · exact infeasible_of_f4 hw hp hstF hin hout huin hlout hsub' hlt4
  | c3_1_2_2 =>
    rcases hspec with ⟨hmu, Z, _, uin, huin, hltIn, hsub | ⟨lout, hlout, hlt4⟩⟩
    · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub huin
        (by rw [← f7_add_f8_eq_f3_of_subset _ hmu hsub]; linarith)
    · by_cases hsub' : st.F \ b.S₀ ⊆ FStar \ b.S₀
      · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub' huin
          (by rw [← f7_add_f8_eq_f3_of_subset _ hmu hsub']; linarith)
      · exact infeasible_of_f4 hw hp hstF hin hout huin hlout hsub' hlt4
  | c3_2_2_2 =>
    rcases hspec with ⟨hmu, Z, _, uout, uin, _, huin, hltOut, hltIn,
        hsub | ⟨lout, hlout, hlt4⟩⟩
    · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub huin
        (by rw [← f6_add_sub_eq_f3_of_subset hw hmu hsub uout _ st.D]; linarith)
    · by_cases hsub' : st.F \ b.S₀ ⊆ FStar \ b.S₀
      · exact infeasible_of_subset_uin hw hp hstF hin hout hmu hsub' huin
          (by rw [← f6_add_sub_eq_f3_of_subset hw hmu hsub' uout _ st.D]; linarith)
      · exact infeasible_of_f4 hw hp hstF hin hout huin hlout hsub' hlt4
  | c4_1_2_2 =>
    rcases hspec with ⟨hmu, _, lout, hlout, hltOut, hsub | ⟨uin, huin, hltIn⟩⟩
    · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub hlout hltOut
    · by_cases hsub' : FStar \ b.S₀ ⊆ st.F \ b.S₀
      · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub' hlout hltOut
      · exact infeasible_of_f9 hw hp hstF hin hout huin hlout hsub' hltIn
  | c4_2_2_2 =>
    rcases hspec with ⟨hmu, _, lin, lout, _, hlout, _, hltOut, hsub | ⟨uin, huin, hltIn⟩⟩
    · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub hlout
        (by rw [← f10_eq_f3_of_subset hw hmu hsub lin _ st.d st.D]; exact hltOut)
    · by_cases hsub' : FStar \ b.S₀ ⊆ st.F \ b.S₀
      · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub' hlout
          (by rw [← f10_eq_f3_of_subset hw hmu hsub' lin _ st.d st.D]; exact hltOut)
      · exact infeasible_of_f9 hw hp hstF hin hout huin hlout hsub' hltIn
  | c5_1_2_2 =>
    rcases hspec with ⟨hmu, X, _, lout, hlout, hltOut, hsub | ⟨uin, huin, hltIn⟩⟩
    · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub hlout
        (by rw [← f12_eq_f3_of_subset _ hsub]; exact hltOut)
    · by_cases hsub' : FStar \ b.S₀ ⊆ st.F \ b.S₀
      · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub' hlout
          (by rw [← f12_eq_f3_of_subset _ hsub']; exact hltOut)
      · exact infeasible_of_f9 hw hp hstF hin hout huin hlout hsub' hltIn
  | c5_2_2_2 =>
    rcases hspec with ⟨hmu, X, _, lin, lout, _, hlout, _, hltOut, hsub | ⟨uin, huin, hltIn⟩⟩
    · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub hlout
        (by rw [← f10_eq_f3_of_subset hw hmu hsub lin _ st.d st.D]; exact hltOut)
    · by_cases hsub' : FStar \ b.S₀ ⊆ st.F \ b.S₀
      · exact infeasible_of_subset_lout hw hp hstF hin hout hmu hsub' hlout
          (by rw [← f10_eq_f3_of_subset hw hmu hsub' lin _ st.d st.D]; exact hltOut)
      · exact infeasible_of_f9 hw hp hstF hin hout huin hlout hsub' hltIn

/-- Trace infeasibility soundness: if `algoTrace ... i = .infeasible`, then the subproblem has no
feasible deviation (under `IsSpecInterval`, and in particular under `(SPEC-LU)`). -/
theorem not_isFeasibleProblem_of_algoTrace_infeasible {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle) :
    ∀ {i : ℕ}, algoTrace oracle b FStar c w i = .infeasible →
      ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)
  | 0, h => by simp at h
  | i + 1, h => by
    rw [algoTrace_succ] at h
    cases ht : algoTrace oracle b FStar c w i with
    | optimal _ _ => rw [ht] at h; simp at h
    | infeasible => exact not_isFeasibleProblem_of_algoTrace_infeasible hb hw hor ht
    | running st =>
      rw [ht] at h
      dsimp only at h
      cases hs : algoStep oracle b FStar c w st with
      | cont _ _ _ _ => rw [hs] at h; simp at h
      | optimal _ _ => rw [hs] at h; simp at h
      | infeasible case =>
        have hinv := (algoTrace_invariant hb hw hor i).1 st ht
        exact not_isFeasibleProblem_of_algoTrace_infeasible_aux hinv hs
where
  not_isFeasibleProblem_of_algoTrace_infeasible_aux {st : AlgoState S} {case : AlgoCase}
      (hinv : AlgoStateInv ℱ oracle b FStar c w st)
      (hs : algoStep oracle b FStar c w st = .infeasible case) :
      ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) :=
    not_isFeasibleProblem_of_algoStep_infeasible hw hor hinv.1 hinv.2.1 hinv.2.2.2.1 hs

end Infeasibility

end Papers.arxiv_2302_13414
