module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.ComplexityDisc
public import Papers.arxiv_2312_13912.TreewidthSolver
public import Papers.arxiv_2312_13912.Subexp

/-!
# Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses

This module constructs an explicit 2-state, 2-action rational polytopic RMDP `exampleRatRMDP`
with non-singleton interval uncertainty polytopes at every state-action pair and non-trivial
rational rewards, and proves exact values and joint non-vacuity witnesses for all headline
definitions and theorems of `arXiv:2312.13912`:

* `exampleRatRMDP_isValid`: decidable well-formedness (`M.isValid = true`);
* `exampleRMDP_nontrivial_vertices`: the uncertainty polytope at `(0, 0)` contains two distinct
  distributions `(1/4, 3/4)` and `(3/4, 1/4)`;
* `exampleRMDP_optValLimAvg`: exact long-run average optimal value `rmdpOptValLimAvg = 1`;
* `exampleRMDP_optValDisc`: exact `1/2`-discounted optimal value `rmdpOptValDisc = 22 / 7`;
* Positive and negative membership witnesses for `rmdpThresholdLang` (Corollary 2) and
  `rmdpDiscThresholdLang` (Remark 1 / Appendix C);
* Concrete instantiations of Theorem 3 (`reduceRatRMDP`), Corollary 3
  (`rmdp_subexp_randomized_solver`), Corollary 4 (`rmdp_treewidth_quasipoly_solver`), and
  Theorem 4 (`rppi_correct`).
-/

public section

open Finset

namespace Papers.arxiv_2312_13912

section NonVacuityWitnesses

/-- Concrete 2-state, 2-action rational polytopic RMDP with non-singleton 2-vertex uncertainty
polytopes at every state-action pair:
* Rewards: `r(0, 0) = 2`, `r(0, 1) = 1/2`, `r(1, 0) = 1`, `r(1, 1) = 0`.
* Uncertainty vertices:
  - `V_{0, 0} = {(1/4, 3/4), (3/4, 1/4)}`
  - `V_{0, 1} = {(1/2, 1/2), (1, 0)}`
  - `V_{1, 0} = {(1/2, 1/2), (0, 1)}`
  - `V_{1, 1} = {(0, 1), (1/2, 1/2)}`
* Initial state `s₀ = 0`. -/
@[expose] def exampleRatRMDP : RatPolytopicRMDP where
  nStates := 2
  nActions := 2
  init := 0
  rewards := [[(2, 1), (1, 2)], [(1, 1), (0, 1)]]
  vertices := [
    [[[1, 3], [3, 1]], [[1, 1], [1, 0]]],
    [[[1, 1], [0, 1]], [[0, 1], [1, 1]]]
  ]

/-- `exampleRatRMDP` satisfies the decidable validity predicate `RatPolytopicRMDP.isValid`. -/
theorem exampleRatRMDP_isValid : exampleRatRMDP.isValid = true := by decide

/-- The concrete polytopic RMDP induced by `exampleRatRMDP`. -/
noncomputable def exampleRMDP : PolytopicRMDP (Fin 2) (Fin 2) :=
  exampleRatRMDP.toPolytopicRMDP exampleRatRMDP_isValid

private lemma ex_reward (s a : Fin 2) :
    exampleRMDP.reward s a =
      ((exampleRatRMDP.rewardAt s.1 a.1).1 : ℝ) / ((exampleRatRMDP.rewardAt s.1 a.1).2 : ℝ) :=
  RatPolytopicRMDP.reward_toPolytopicRMDP exampleRatRMDP exampleRatRMDP_isValid s a

private lemma ex_reward_eq (s a : Fin 2) :
    exampleRMDP.reward s a =
      match s, a with
      | 0, 0 => 2
      | 0, 1 => 1 / 2
      | 1, 0 => 1
      | 1, 1 => 0 := by
  have h00 : exampleRatRMDP.rewardAt 0 0 = (2, 1) := by decide
  have h01 : exampleRatRMDP.rewardAt 0 1 = (1, 2) := by decide
  have h10 : exampleRatRMDP.rewardAt 1 0 = (1, 1) := by decide
  have h11 : exampleRatRMDP.rewardAt 1 1 = (0, 1) := by decide
  fin_cases s <;> fin_cases a <;> rw [ex_reward] <;> simp only [h00, h01, h10, h11] <;> norm_num

private lemma ex_verts_00 : exampleRatRMDP.vertsAt 0 0 = [[1, 3], [3, 1]] := by decide
private lemma ex_verts_10 : exampleRatRMDP.vertsAt 1 0 = [[1, 1], [0, 1]] := by decide

private lemma ex_init : exampleRMDP.init = (0 : Fin 2) :=
  RatPolytopicRMDP.init_toPolytopicRMDP exampleRatRMDP exampleRatRMDP_isValid

private lemma ex_verts_valid (s a : Fin 2) {w : List ℤ} (hw : w ∈ exampleRatRMDP.vertsAt s.1 a.1) :
    w.length = 2 ∧ (∀ x ∈ w, 0 ≤ x) ∧ 0 < w.sum :=
  exampleRatRMDP.vertsAt_valid exampleRatRMDP_isValid s a hw

private lemma ex_mem_verts (s a : Fin 2) (d : PMF (Fin 2)) :
    d ∈ exampleRMDP.vertices s a ↔
      ∃ (w : List ℤ) (hw : w ∈ exampleRatRMDP.vertsAt s.1 a.1),
        let hv := ex_verts_valid s a hw
        d = ratWeightsToPMF 2 w hv.1 hv.2.1 hv.2.2 :=
  RatPolytopicRMDP.mem_vertices_toPolytopicRMDP exampleRatRMDP exampleRatRMDP_isValid s a d

private lemma ex_pmf (w : List ℤ) (h1 : w.length = 2) (h2 : ∀ x ∈ w, 0 ≤ x) (h3 : 0 < w.sum)
    (j : Fin 2) :
    pmfToReal (ratWeightsToPMF 2 w h1 h2 h3) j = (w.getD j.1 0 : ℝ) / (w.sum : ℝ) :=
  pmfToReal_ratWeightsToPMF 2 w h1 h2 h3 j

/-- Non-degeneracy: the uncertainty polytope of `exampleRMDP` at `(0, 0)` has at least two
distinct transition distributions `(1/4, 3/4)` and `(3/4, 1/4)`. -/
theorem exampleRMDP_nontrivial_vertices :
    ∃ p₁ p₂ : PMF (Fin 2),
      p₁ ∈ exampleRMDP.vertices 0 0 ∧ p₂ ∈ exampleRMDP.vertices 0 0 ∧ p₁ ≠ p₂ := by
  have hv1 : ([1, 3] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 0 := by decide
  have hv2 : ([3, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 0 := by decide
  have hval1 := ex_verts_valid 0 0 hv1
  have hval2 := ex_verts_valid 0 0 hv2
  let p₁ := ratWeightsToPMF 2 [1, 3] hval1.1 hval1.2.1 hval1.2.2
  let p₂ := ratWeightsToPMF 2 [3, 1] hval2.1 hval2.2.1 hval2.2.2
  refine ⟨p₁, p₂,
    (ex_mem_verts 0 0 p₁).mpr ⟨[1, 3], hv1, rfl⟩,
    (ex_mem_verts 0 0 p₂).mpr ⟨[3, 1], hv2, rfl⟩,
    ?_⟩
  intro heq
  have h0 : pmfToReal p₁ 0 = pmfToReal p₂ 0 := congrArg (fun p ↦ pmfToReal p 0) heq
  simp only [p₁, p₂, ex_pmf] at h0
  norm_num at h0

/-- Exact long-run average optimal value `rmdpOptValLimAvg exampleRMDP = 1`. -/
theorem exampleRMDP_optValLimAvg : rmdpOptValLimAvg exampleRMDP = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hlt_all : ∀ δ : ℝ, 0 < δ → rmdpOptValLimAvg exampleRMDP < 1 + δ := by
      intro δ hδ
      rw [rmdpOptValLimAvg_lt_iff_exists_bellman]
      have hv00 : ([1, 3] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 0 := by decide
      have hv01 : ([1, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 1 := by decide
      have hv10 : ([0, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 1 0 := by decide
      have hv11 : ([0, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 1 1 := by decide
      let π : ∀ (s a : Fin 2), {v : PMF (Fin 2) // v ∈ exampleRMDP.vertices s a} := fun s a ↦
        match s, a with
        | 0, 0 => ⟨ratWeightsToPMF 2 [1, 3] (ex_verts_valid 0 0 hv00).1
            (ex_verts_valid 0 0 hv00).2.1 (ex_verts_valid 0 0 hv00).2.2,
            (ex_mem_verts 0 0 _).mpr ⟨[1, 3], hv00, rfl⟩⟩
        | 0, 1 => ⟨ratWeightsToPMF 2 [1, 1] (ex_verts_valid 0 1 hv01).1
            (ex_verts_valid 0 1 hv01).2.1 (ex_verts_valid 0 1 hv01).2.2,
            (ex_mem_verts 0 1 _).mpr ⟨[1, 1], hv01, rfl⟩⟩
        | 1, 0 => ⟨ratWeightsToPMF 2 [0, 1] (ex_verts_valid 1 0 hv10).1
            (ex_verts_valid 1 0 hv10).2.1 (ex_verts_valid 1 0 hv10).2.2,
            (ex_mem_verts 1 0 _).mpr ⟨[0, 1], hv10, rfl⟩⟩
        | 1, 1 => ⟨ratWeightsToPMF 2 [0, 1] (ex_verts_valid 1 1 hv11).1
            (ex_verts_valid 1 1 hv11).2.1 (ex_verts_valid 1 1 hv11).2.2,
            (ex_mem_verts 1 1 _).mpr ⟨[0, 1], hv11, rfl⟩⟩
      let t : ℝ := max 1 (1 / δ)
      have ht1 : 1 ≤ t := le_max_left _ _
      have htδ : 1 ≤ t * δ := by
        have h1 : 1 / δ ≤ t := le_max_right _ _
        calc (1 : ℝ) = (1 / δ) * δ := by field_simp
          _ ≤ t * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      refine ⟨π, fun _ ↦ t, fun s ↦ if s = 0 then (4 / 3 : ℝ) * t else 0, t, ht1, ?_, ?_⟩
      · linarith
      · intro s a
        fin_cases s <;> fin_cases a <;>
          simp only [π, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            ex_pmf, ex_reward_eq, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
          (constructor <;> norm_num <;> linarith)
    have h1 := hlt_all ((rmdpOptValLimAvg exampleRMDP - 1) / 2) (by linarith)
    linarith
  · rw [rmdpOptValLimAvg_ge_iff_exists_bellman]
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun s ↦ if s = 0 then (4 / 3 : ℝ) else 0, le_rfl, fun s w hw ↦ ?_⟩
    obtain ⟨wv, hwv, rfl⟩ := (ex_mem_verts s 0 w).mp hw
    fin_cases s
    · have hcases : wv = [1, 3] ∨ wv = [3, 1] := by
        simpa [ex_verts_00] using hwv
      rcases hcases with rfl | rfl <;>
        simp only [Fin.sum_univ_two, Fin.isValue, ex_pmf, ex_reward_eq, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
        (constructor <;> norm_num)
    · have hcases : wv = [1, 1] ∨ wv = [0, 1] := by
        simpa [ex_verts_10] using hwv
      rcases hcases with rfl | rfl <;>
        simp only [Fin.sum_univ_two, Fin.isValue, ex_pmf, ex_reward_eq, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
        (constructor <;> norm_num)

/-- Exact `1/2`-discounted optimal value `rmdpOptValDisc exampleRMDP (1 / 2) = 22 / 7`. -/
theorem exampleRMDP_optValDisc : rmdpOptValDisc exampleRMDP (1 / 2) = 22 / 7 := by
  have hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hlt_all : ∀ δ : ℝ, 0 < δ → rmdpOptValDisc exampleRMDP (1 / 2) < 22 / 7 + δ := by
      intro δ hδ
      rw [rmdpOptValDisc_lt_iff_exists_bellman _ hγ0 hγ1]
      have hv00 : ([1, 3] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 0 := by decide
      have hv01 : ([1, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 0 1 := by decide
      have hv10 : ([0, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 1 0 := by decide
      have hv11 : ([0, 1] : List ℤ) ∈ exampleRatRMDP.vertsAt 1 1 := by decide
      let π : ∀ (s a : Fin 2), {v : PMF (Fin 2) // v ∈ exampleRMDP.vertices s a} := fun s a ↦
        match s, a with
        | 0, 0 => ⟨ratWeightsToPMF 2 [1, 3] (ex_verts_valid 0 0 hv00).1
            (ex_verts_valid 0 0 hv00).2.1 (ex_verts_valid 0 0 hv00).2.2,
            (ex_mem_verts 0 0 _).mpr ⟨[1, 3], hv00, rfl⟩⟩
        | 0, 1 => ⟨ratWeightsToPMF 2 [1, 1] (ex_verts_valid 0 1 hv01).1
            (ex_verts_valid 0 1 hv01).2.1 (ex_verts_valid 0 1 hv01).2.2,
            (ex_mem_verts 0 1 _).mpr ⟨[1, 1], hv01, rfl⟩⟩
        | 1, 0 => ⟨ratWeightsToPMF 2 [0, 1] (ex_verts_valid 1 0 hv10).1
            (ex_verts_valid 1 0 hv10).2.1 (ex_verts_valid 1 0 hv10).2.2,
            (ex_mem_verts 1 0 _).mpr ⟨[0, 1], hv10, rfl⟩⟩
        | 1, 1 => ⟨ratWeightsToPMF 2 [0, 1] (ex_verts_valid 1 1 hv11).1
            (ex_verts_valid 1 1 hv11).2.1 (ex_verts_valid 1 1 hv11).2.2,
            (ex_mem_verts 1 1 _).mpr ⟨[0, 1], hv11, rfl⟩⟩
      let t : ℝ := max 1 (1 / δ)
      have ht1 : 1 ≤ t := le_max_left _ _
      have htδ : 1 ≤ t * δ := by
        have h1 : 1 / δ ≤ t := le_max_right _ _
        calc (1 : ℝ) = (1 / δ) * δ := by field_simp
          _ ≤ t * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      refine ⟨π, fun s ↦ if s = 0 then (22 / 7 : ℝ) * t else 2 * t, t, ht1, ?_, ?_⟩
      · rw [ex_init]; simp only [↓reduceIte]; linarith
      · intro s a
        fin_cases s <;> fin_cases a <;>
          simp only [π, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            ex_pmf, ex_reward_eq, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
          (norm_num; linarith)
    have h1 := hlt_all ((rmdpOptValDisc exampleRMDP (1 / 2) - 22 / 7) / 2) (by linarith)
    linarith
  · rw [rmdpOptValDisc_ge_iff_exists_bellman _ hγ0 hγ1]
    refine ⟨fun _ ↦ 0, fun s ↦ if s = 0 then (22 / 7 : ℝ) else 2, ?_, fun s w hw ↦ ?_⟩
    · rw [ex_init]; simp
    · obtain ⟨wv, hwv, rfl⟩ := (ex_mem_verts s 0 w).mp hw
      fin_cases s
      · have hcases : wv = [1, 3] ∨ wv = [3, 1] := by
          simpa [ex_verts_00] using hwv
        rcases hcases with rfl | rfl <;>
          simp only [Fin.sum_univ_two, Fin.isValue, ex_pmf, ex_reward_eq, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
          norm_num
      · have hcases : wv = [1, 1] ∨ wv = [0, 1] := by
          simpa [ex_verts_10] using hwv
        rcases hcases with rfl | rfl <;>
          simp only [Fin.sum_univ_two, Fin.isValue, ex_pmf, ex_reward_eq, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
          norm_num

/-- Positive and negative membership witnesses for Corollary 2 (`rmdpThresholdLang`). -/
theorem exampleRatRMDP_thresholdLang_witnesses :
    ⟨exampleRatRMDP, 1, 1⟩ ∈ rmdpThresholdLang ∧
    ⟨exampleRatRMDP, 2, 1⟩ ∉ rmdpThresholdLang := by
  rw [mem_rmdpThresholdLang, mem_rmdpThresholdLang]
  refine ⟨⟨exampleRatRMDP_isValid, by norm_num, ?_⟩, ?_⟩
  · dsimp only
    have hval : rmdpOptValLimAvg (exampleRatRMDP.toPolytopicRMDP exampleRatRMDP_isValid) = 1 :=
      exampleRMDP_optValLimAvg
    rw [hval]; norm_num
  · rintro ⟨hM, _, hle⟩
    dsimp only at hle
    have hval : rmdpOptValLimAvg (exampleRatRMDP.toPolytopicRMDP hM) = 1 :=
      exampleRMDP_optValLimAvg
    rw [hval] at hle
    norm_num at hle

/-- Positive and negative membership witnesses for Discounted Corollary 2
(`rmdpDiscThresholdLang`). -/
theorem exampleRatRMDP_discThresholdLang_witnesses :
    ⟨exampleRatRMDP, 1, 2, 22, 7⟩ ∈ rmdpDiscThresholdLang ∧
    ⟨exampleRatRMDP, 1, 2, 4, 1⟩ ∉ rmdpDiscThresholdLang := by
  rw [mem_rmdpDiscThresholdLang, mem_rmdpDiscThresholdLang]
  refine ⟨⟨exampleRatRMDP_isValid, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · dsimp only
    have hval : rmdpOptValDisc (exampleRatRMDP.toPolytopicRMDP exampleRatRMDP_isValid)
        (1 / 2) = 22 / 7 := exampleRMDP_optValDisc
    push_cast; rw [hval]
  · rintro ⟨hM, _, _, _, hle⟩
    dsimp only at hle
    have hval : rmdpOptValDisc (exampleRatRMDP.toPolytopicRMDP hM) (1 / 2) = 22 / 7 :=
      exampleRMDP_optValDisc
    push_cast at hle; rw [hval] at hle
    norm_num at hle

/-- Concrete non-vacuity witness for Theorem 3 (`reduceRatRMDP`), Theorem 4 (`rppiSolve`),
Corollary 3 (`rmdp_subexp_randomized_solver`), and Corollary 4 (`rmdp_treewidth_quasipoly_solver`)
on `exampleRatRMDP`. -/
theorem exampleRatRMDP_algorithmic_witnesses :
    (reduceRatRMDP exampleRatRMDP).totalSize ≤ 4 * exampleRatRMDP.totalSize ∧
    (rppiSolve exampleRMDP).1 = 1 ∧
    (∃ p : PMF (PurePosMaxPolicy (inducedTBSG exampleRMDP) × ℕ),
      expectedMinMDPCalls p ≤ Real.exp (2 * Real.sqrt 2)) ∧
    (∃ vHat : ℝ,
      |(1 - exampleRatRMDP.quantBlackwellGamma) * vHat - 1| <
        1 / (2 * (exampleRatRMDP.blackwellPolyBound : ℝ) ^ 2)) := by
  refine ⟨(reduceRatRMDP_size_bounds exampleRatRMDP exampleRatRMDP_isValid).2.2.2.2.2, ?_, ?_, ?_⟩
  · rw [(rppi_correct exampleRMDP).1, exampleRMDP_optValLimAvg]
  · obtain ⟨p, _, _, hbin⟩ := rmdp_subexp_randomized_solver exampleRatRMDP exampleRatRMDP_isValid
    exact ⟨p, hbin (by decide)⟩
  · obtain ⟨_, vHat, _, happrox, _, _⟩ :=
      rmdp_treewidth_quasipoly_solver exampleRatRMDP exampleRatRMDP_isValid
    have hval : rmdpOptValLimAvg (exampleRatRMDP.toPolytopicRMDP exampleRatRMDP_isValid) = 1 :=
      exampleRMDP_optValLimAvg
    rw [hval] at happrox
    exact ⟨vHat, happrox⟩

end NonVacuityWitnesses

end Papers.arxiv_2312_13912
