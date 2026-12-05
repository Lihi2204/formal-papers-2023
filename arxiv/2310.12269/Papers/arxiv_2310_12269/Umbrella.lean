module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Defs
public import Papers.arxiv_2310_12269.GaleShapley
public import Papers.arxiv_2310_12269.Algorithm
public import Papers.arxiv_2310_12269.TightExamples
public import Papers.arxiv_2310_12269.Discrete
public import Papers.arxiv_2310_12269.SMTIHardness
public import Papers.arxiv_2310_12269.WeakPopGadget
public import Papers.arxiv_2310_12269.WeakPopHardness
public import Papers.arxiv_2310_12269.InapproxGadget
public import Papers.arxiv_2310_12269.InapproxGraph
public import Papers.arxiv_2310_12269.Inapproximability
public import Papers.arxiv_2310_12269.PM0110Tools
public import Papers.arxiv_2310_12269.PM0110Construction
public import Papers.arxiv_2310_12269.PM0110Completeness
public import Papers.arxiv_2310_12269.PM0110Hardness
public import Papers.arxiv_2310_12269.SuperPopGadget
public import Papers.arxiv_2310_12269.SuperPopHardness
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable Matchings

Lean 4 formalization of Gergely Csáji and Frederik Glitzner, *"Weakly-Popular and Super-Popular
Matchings with Ties and Their Connection to Stable Matchings"* (`arXiv:2310.12269`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero megatheorem axioms. Theorem 5 (`theorem_weak_pop_inapprox`) explicitly takes the
conditional gap-hardness hypothesis `DudyczEMMInapproxHypothesis` (Theorem 4 of Dudycz,
Manurangsi, and Marcinkowski, ICALP 2022, which assumes strong-UGC or SSEH) as an explicit `Prop`
binder. All other theorems — including the NP-hardness of `MaxWeakPM_OneSided` (Theorem 2) and
`SuperPM_TwoTies` (Theorem 6) — are proved unconditionally from `CookLevin.SAT_npHard` and
`ThreeSAT_npHard`.

## Modules

* `Papers.arxiv_2310_12269.Defs`: core bipartite preference instances, $\gamma$-instances,
  stability and popularity definitions, and **Theorem 1** (`IsGammaMinStable.isGammaPopular`).
* `Papers.arxiv_2310_12269.GaleShapley`: constructive Gale–Shapley algorithm, 6-copy
  duplication, **Claim 3**, and literal counterexamples for Claim 3 points 2 and 6.
* `Papers.arxiv_2310_12269.Algorithm`: **Claims 4–7**, `approxAlgorithm`, **Theorem 3**
  (`theorem_approx_algorithm`), and weak-popularity specialization.
* `Papers.arxiv_2310_12269.TightExamples`: **Examples 1–3** with literal counterexamples for
  Examples 1 and 3.
* `Papers.arxiv_2310_12269.Discrete`: polynomial-time encodable `DiscretePrefInstance`,
  `PrefInstanceIso`, and decision problems `MaxSMTI_OneSided`, `MaxWeakPM`,
  `MaxWeakPM_OneSided`, `SuperPM_TwoTies`.
* `Papers.arxiv_2310_12269.SMTIHardness`: unconditional `maxSMTI_oneSided_npHard` from `SAT`.
* `Papers.arxiv_2310_12269.WeakPopGadget`: Section 3 $Z$-gadget, literal counterexample to
  Claim 1's equality, and repaired **Claim 1**.
* `Papers.arxiv_2310_12269.WeakPopHardness`: **Claim 2** and unconditional **Theorem 2**
  (`theorem_weak_pop_npHard`).
* `Papers.arxiv_2310_12269.InapproxGadget`: Section 5 Figure 1 gadget, **Claims 8–9**, and
  arithmetic threshold analysis for `main.tex:549`.
* `Papers.arxiv_2310_12269.InapproxGraph`: `BalancedBipGraph`, `GapBipartiteEMM`,
  `GapMaxWeakPM`, `DudyczEMMInapproxHypothesis`, and graph duplication.
* `Papers.arxiv_2310_12269.Inapproximability`: polynomial-time gap reduction and **Theorem 5**
  (`theorem_weak_pop_inapprox`).
* `Papers.arxiv_2310_12269.PM0110Tools`, `PM0110Construction`, `PM0110Completeness`,
  `PM0110Hardness`: unconditional NP-hardness of `PM0110` via `ThreeSAT ≤_p PM0110`.
* `Papers.arxiv_2310_12269.SuperPopGadget`, `SuperPopHardness`: Section 6 gadget,
  **Claims 10–11**, and unconditional **Theorem 6** (`theorem_super_pop_npHard`).
-/

open Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2310_12269

public section

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness that `MaxSMTI_OneSided` and `MaxWeakPM_OneSided` are inhabited on a
`2 × 2` simple one-sided-ties instance with a genuine tie on side $W$ and a weakly stable
(hence weakly popular) perfect matching of size `2`, and its image under `thm2Reduce` lies in
`MaxWeakPM_OneSided`. -/
theorem witness_maxSMTI_and_maxWeakPM_oneSided :
    ∃ p ∈ MaxSMTI_OneSided,
      p.1.nU = 2 ∧ p.1.nW = 2 ∧ p.2 = 2 ∧
      p ∈ MaxWeakPM_OneSided ∧
      thm2Reduce p ∈ MaxWeakPM_OneSided := by
  let I₀ : DiscretePrefInstance := ⟨2, 2, [(0, 0, 2, 1), (0, 1, 1, 1), (1, 1, 1, 1)]⟩
  let e0 : I₀.Edge := ⟨⟨0, by decide⟩, by decide⟩
  let e2 : I₀.Edge := ⟨⟨2, by decide⟩, by decide⟩
  have hSimp : I₀.Simple := by
    intro a b hu hw
    rcases a with ⟨⟨i, hi⟩, _⟩; rcases b with ⟨⟨j, hj⟩, _⟩
    have hi3 : i < 3 := hi; have hj3 : j < 3 := hj
    have hu' := congrArg Fin.val hu; have hw' := congrArg Fin.val hw
    apply Subtype.ext; apply Fin.ext
    interval_cases i <;> interval_cases j <;>
      first | rfl | simp [I₀] at hu' hw'
  have hOne : I₀.OneSidedTies := by
    intro a b hne hu hv
    rcases a with ⟨⟨i, hi⟩, _⟩; rcases b with ⟨⟨j, hj⟩, _⟩
    have hi3 : i < 3 := hi; have hj3 : j < 3 := hj
    have hu' := congrArg Fin.val hu
    interval_cases i <;> interval_cases j
    all_goals first
      | exact hne rfl
      | (simp [I₀] at hu'; done)
      | simp [I₀] at hv
  let M : Finset I₀.Edge := {e0, e2}
  have hM : I₀.toPrefInstance.graph.IsMatching M := by
    refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
    · simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd (congrArg Fin.val hu) (by decide)
      · exact absurd (congrArg Fin.val hu) (by decide)
      · rfl
    · simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd (congrArg Fin.val hw) (by decide)
      · exact absurd (congrArg Fin.val hw) (by decide)
      · rfl
  have hStab : I₀.toPrefInstance.IsWeaklyStable M := by
    refine ⟨hM, fun e ⟨heNot, hu, hw⟩ => ?_⟩
    rcases e with ⟨⟨i, hi⟩, hbd⟩
    have hi3 : i < 3 := hi
    interval_cases i
    · exact heNot (Finset.mem_insert_self _ _)
    · have hp : I₀.toPrefInstance.graph.partnerU M ⟨0, by decide⟩ = some e0 :=
        (I₀.toPrefInstance.graph.partnerU_eq_some_iff hM).2 ⟨Finset.mem_insert_self _ _, rfl⟩
      change I₀.toPrefInstance.valOptU ⟨0, by decide⟩
          (I₀.toPrefInstance.graph.partnerU M ⟨0, by decide⟩) <
          I₀.toPrefInstance.valU ⟨⟨1, hi⟩, hbd⟩ at hu
      rw [hp, PrefInstance.valOptU_some] at hu
      simp only [DiscretePrefInstance.toPrefInstance_valU, I₀, e0] at hu
      norm_num at hu
    · exact heNot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne02 : e0 ≠ e2 := by intro h; exact absurd (congrArg (fun x => x.1.1) h) (by decide)
  have hcard : 2 ≤ M.card := by rw [Finset.card_pair hne02]
  have hSMTI : (I₀, 2) ∈ MaxSMTI_OneSided := ⟨hSimp, hOne, M, hStab, hcard⟩
  have hWeak : (I₀, 2) ∈ MaxWeakPM_OneSided :=
    ⟨hSimp, hOne, M, hStab.isWeaklyPopular, hcard⟩
  exact ⟨(I₀, 2), hSMTI, rfl, rfl, rfl, hWeak, (thm2Reduce_mem_iff (I₀, 2)).2 hSMTI⟩

/-- Non-degenerate witness that `PM0110` and `SuperPM_TwoTies` are jointly inhabited on strict
and two-tie bipartite instances with at least `18` agents per side. -/
theorem witness_pm0110_and_superPM_twoTies :
    ∃ P ∈ PM0110,
      18 ≤ P.inst.nU ∧ 18 ≤ P.inst.nW ∧
      superReduce P ∈ SuperPM_TwoTies ∧
      20 ≤ (superReduce P).nU ∧ 20 ≤ (superReduce P).nW := by
  let φ₀ : CNF ℕ := [[(0, true)]]
  have h3SAT : φ₀ ∈ ThreeSAT :=
    ⟨fun c hc => by simp only [φ₀, List.mem_singleton] at hc; subst hc; decide,
     ⟨fun _ => true, by simp [φ₀, CNF.eval, Clause.eval, Literal.eval]⟩⟩
  have hPM : threeSatToPM0110 φ₀ ∈ PM0110 := threeSatToPM0110_mem_of_mem_ThreeSAT h3SAT
  have hSup : superReduce (threeSatToPM0110 φ₀) ∈ SuperPM_TwoTies :=
    (superReduce_mem_iff (threeSatToPM0110 φ₀)).2 hPM
  have hV : (threeSatToPM0110 φ₀).checkValid = true :=
    (PM0110Instance.checkValid_eq_true_iff _).2 hPM.1
  refine ⟨threeSatToPM0110 φ₀, hPM, ?_, ?_, hSup, ?_, ?_⟩
  · decide
  · decide
  · rw [superReduce_of_valid hV, superReduceValid_nU]; decide
  · rw [superReduce_of_valid hV, superReduceValid_nW]; decide

/-- Non-degenerate witness that `GapBipartiteEMM δ` has both a YES-instance and a NO-instance on
simple balanced bipartite graphs with `n = 2` for every `0 < δ < 1 / 4`. -/
theorem witness_gapBipartiteEMM_yes_no {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ Gyes Gno : BalancedBipGraph,
      Gyes.n = 2 ∧ Gno.n = 2 ∧
      Gyes ∈ (GapBipartiteEMM δ).yes ∧ Gno ∈ (GapBipartiteEMM δ).no := by
  let Gyes : BalancedBipGraph := ⟨2, [(0, 0), (1, 1), (0, 1)]⟩
  let Gno : BalancedBipGraph := ⟨2, [(0, 0), (1, 1)]⟩
  have hSy : Gyes.Simple := ⟨by decide, by decide⟩
  have hSn : Gno.Simple := ⟨by decide, by decide⟩
  have hMyes : Gyes.minMaximalMatchingCard ≤ 1 := by
    let e2 : Gyes.Edge := ⟨⟨2, by decide⟩, by decide⟩
    have hM : Gyes.toBipGraph.IsMaximalMatching ({e2} : Finset Gyes.Edge) := by
      rw [BipartiteGraph.isMaximalMatching_iff]
      refine ⟨⟨fun a ha b hb _ => by simp only [Finset.mem_singleton] at ha hb; rw [ha, hb],
               fun a ha b hb _ => by simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]⟩,
        fun e => ?_⟩
      rcases e with ⟨⟨i, hi⟩, hbd⟩
      have hi3 : i < 3 := hi
      interval_cases i
      · left; exact BipartiteGraph.matchedU_iff.2 ⟨e2, Finset.mem_singleton_self _, rfl⟩
      · right; exact BipartiteGraph.matchedW_iff.2 ⟨e2, Finset.mem_singleton_self _, rfl⟩
      · left; exact BipartiteGraph.matchedU_iff.2 ⟨e2, Finset.mem_singleton_self _, rfl⟩
    exact le_trans (Gyes.minMaximalMatchingCard_le hM) (by simp)
  have hMno : 2 ≤ Gno.minMaximalMatchingCard := by
    obtain ⟨M, hM, hcard⟩ := Gno.minMaximalMatchingCard_attained
    rw [← hcard]
    let e0 : Gno.Edge := ⟨⟨0, by decide⟩, by decide⟩
    let e1 : Gno.Edge := ⟨⟨1, by decide⟩, by decide⟩
    have h0 : e0 ∈ M := by
      rcases (BipartiteGraph.isMaximalMatching_iff.1 hM).2 e0 with hu | hw
      · obtain ⟨e, heM, heu⟩ := BipartiteGraph.matchedU_iff.1 hu
        rcases e with ⟨⟨i, hi⟩, hbd⟩; have hi2 : i < 2 := hi; interval_cases i
        · exact heM
        · have h := congrArg Fin.val heu; simp [Gno, e0] at h
      · obtain ⟨e, heM, hew⟩ := BipartiteGraph.matchedW_iff.1 hw
        rcases e with ⟨⟨i, hi⟩, hbd⟩; have hi2 : i < 2 := hi; interval_cases i
        · exact heM
        · have h := congrArg Fin.val hew; simp [Gno, e0] at h
    have h1 : e1 ∈ M := by
      rcases (BipartiteGraph.isMaximalMatching_iff.1 hM).2 e1 with hu | hw
      · obtain ⟨e, heM, heu⟩ := BipartiteGraph.matchedU_iff.1 hu
        rcases e with ⟨⟨i, hi⟩, hbd⟩; have hi2 : i < 2 := hi; interval_cases i
        · have h := congrArg Fin.val heu; simp [Gno, e1] at h
        · exact heM
      · obtain ⟨e, heM, hew⟩ := BipartiteGraph.matchedW_iff.1 hw
        rcases e with ⟨⟨i, hi⟩, hbd⟩; have hi2 : i < 2 := hi; interval_cases i
        · have h := congrArg Fin.val hew; simp [Gno, e1] at h
        · exact heM
    have hsub : ({e0, e1} : Finset Gno.Edge) ⊆ M := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    have hne : e0 ≠ e1 := by intro h; exact absurd (congrArg (fun x => x.1.1) h) (by decide)
    calc 2 = ({e0, e1} : Finset Gno.Edge).card := (Finset.card_pair hne).symm
      _ ≤ M.card := Finset.card_le_card hsub
  refine ⟨Gyes, Gno, rfl, rfl, ?_, ?_⟩
  · rw [mem_yes_gapBipartiteEMM_iff]
    refine ⟨?_, hSy, by decide⟩
    have : (Gyes.minMaximalMatchingCard : ℝ) ≤ 1 := by exact_mod_cast hMyes
    change (Gyes.minMaximalMatchingCard : ℝ) ≤ (1 / 2 + δ) * (2 : ℝ)
    linarith
  · rw [mem_no_gapBipartiteEMM_iff]
    refine ⟨⟨?_, ?_⟩, hSn, by decide⟩
    · have : (2 : ℝ) ≤ (Gno.minMaximalMatchingCard : ℝ) := by exact_mod_cast hMno
      change (1 - δ) * (2 : ℝ) ≤ (Gno.minMaximalMatchingCard : ℝ)
      linarith
    · change (1 / 2 + δ) * (2 : ℝ) < (1 - δ) * (2 : ℝ)
      linarith

/-- Non-degenerate witness that `example2Instance` (`4` agents per side, `7` edges, genuine ties
on side $W$) admits a $\gamma$-popular matching of size `3`. -/
theorem witness_gammaPopular_nondegenerate :
    ∃ M : Finset (Fin 7), example2Instance.IsGammaPopular M ∧ 3 ≤ M.card := by
  obtain ⟨_, _, hStab, hProj, _⟩ := example2_tight_three_fourths
  exact ⟨{4, 5, 6}, hProj ▸ approx_isGammaPopular hStab, by decide⟩

end

end Papers.arxiv_2310_12269
