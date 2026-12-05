module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.ArrivalConcentration
public import Papers.arxiv_2307_03732.DegreeConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2307_03732.GrandCoupling

/-!
# Pairwise Edge-Linking, Block-Clique Master Bound, and Constant-Step Clique Growth

Formalizes the pairwise edge-linking probability bound, the general block-clique lower-tail
master theorem for arbitrary edge-step functions `IsEdgeStepFun f`, and Theorem 5 (`[ARS17]`
Theorem 1) on polynomial clique growth in constant-step preferential attachment multigraphs
$G_t(p)$ for $p \in (0, 1)$ from Alves, Ribeiro, and Sanchis, *Clustering and Cliques in P.A
random graphs with edge insertion* (`arXiv:2307.03732v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2307.03732».one_le_degree_of_mem_vertexSet_paGraph`: every vertex in
  $V(G_t(f)(\omega))$ has multigraph degree at least `1`.
- `Papers.«arxiv-2307.03732».one_le_multigraphCliqueNum_paGraph`: every realization
  $G_t(f)(\omega)$ has clique number at least `1`.
- `Papers.«arxiv-2307.03732».paMeasure_real_not_adj_paGraph_le`: exponential upper bound on the
  probability that two high-degree vertices at step $s_1$ remain non-adjacent at step $t$.
- `Papers.«arxiv-2307.03732».paMeasure_real_multigraphCliqueNum_ge_of_blocks`: general
  block-clique and edge-linking lower-tail bound for arbitrary `IsEdgeStepFun f`.
- `Papers.«arxiv-2307.03732».exists_paMeasure_real_const_clique_lt_le`: quantitative polynomial
  lower-tail rate for $\omega(G_t(p))$ when $p \in (0, 1)$.
- `Papers.«arxiv-2307.03732».tendsto_paMeasure_real_const_clique_ge` and
  `Papers.«arxiv-2307.03732».tendsto_paMeasure_real_const_collapseGraph_clique_ge`:
  high-probability polynomial lower bound
  $\omega(G_t(p)) \ge t^{(1 - \varepsilon)(1 - p)/(2 - p)}$
  (`\label{teo:community}`, `[ARS17]` Theorem 1).

## Source correspondence

Corresponds to `large_cliques.tex` (`arXiv:2307.03732v1`):
`\label{teo:community}` (`[ARS17]` Theorem 1) and the block-clique / edge-linking proof
architecture supporting `\label{t:largecliques}`.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

/-! ### 1. Vertex Degree Positivity and Pairwise Edge-Linking Upper Bound -/

/-- Every vertex in $V(G_t(f)(\omega))$ has multigraph degree at least `1`. -/
theorem one_le_degree_of_mem_vertexSet_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) {v : ℕ}
    (hv : v ∈ V(paGraph f t ω)) : 1 ≤ (paGraph f t ω).degree v := by
  induction t with
  | zero =>
    rw [paGraph_zero, vertexSet_initialPAGraph, mem_singleton_iff] at hv
    subst hv; simp
  | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs
    · rw [paGraph_one, vertexSet_initialPAGraph, mem_singleton_iff] at hv
      subst hv; simp
    · have he : s + 1 ∉ E(paGraph f s ω) := by
        rw [edgeSet_paGraph, max_eq_right hs]; simp
      rw [paGraph_succ f hs ω] at hv ⊢
      dsimp only at hv ⊢
      split_ifs at hv ⊢ with hcoin
      · rw [vertexSet_addLink he] at hv
        rw [degree_addLink (finite_edgeSet_paGraph f s ω) he]
        rcases mem_insert_iff.mp hv with rfl | hv'
        · split_ifs <;> omega
        · rcases mem_insert_iff.mp hv' with rfl | hv''
          · split_ifs <;> omega
          · have := ih hv''; split_ifs <;> omega
      · rw [vertexSet_addLink he] at hv
        rw [degree_addLink (finite_edgeSet_paGraph f s ω) he]
        rcases mem_insert_iff.mp hv with rfl | hv'
        · split_ifs <;> omega
        · rcases mem_insert_iff.mp hv' with rfl | hv''
          · split_ifs <;> omega
          · have := ih hv''; split_ifs <;> omega

/-- Every realization $G_t(f)(\omega)$ has multigraph clique number at least `1`. -/
theorem one_le_multigraphCliqueNum_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    1 ≤ multigraphCliqueNum (paGraph f t ω) := by
  classical
  have h1 : 1 ∈ V(paGraph f t ω) := by rw [vertexSet_paGraph]; exact Or.inl rfl
  let _ : Finite V(paGraph f t ω) := (finite_vertexSet_paGraph f t ω).to_subtype
  have hcl : (paGraph f t ω).toSimpleGraph.IsClique ({⟨1, h1⟩} : Finset V(paGraph f t ω)) := by
    simp
  rw [multigraphCliqueNum_def]
  exact (Finset.card_singleton (⟨1, h1⟩ : V(paGraph f t ω))).symm.trans_le hcl.card_le_cliqueNum

private lemma degree_paGraph_mono (f : ℝ → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (v : ℕ) (ω : PASample) :
    (paGraph f s₁ ω).degree v ≤ (paGraph f s₂ ω).degree v := by
  refine Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans ?_) s₂ hs
  rcases k.eq_zero_or_pos with rfl | hk; · simp
  have he : k + 1 ∉ E(paGraph f k ω) := by rw [edgeSet_paGraph, max_eq_right hk]; simp
  rw [paGraph_succ f hk ω]; dsimp only
  split_ifs <;> · rw [degree_addLink (finite_edgeSet_paGraph f k ω) he]; omega

private lemma stepMeasure_real_box_gt_eq_eq {p : ℝ} {G : Graph ℕ ℕ} {s : ℕ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hD : 0 < cumDegree G (s + 1))
    {u₀ v₀ : ℕ} (hu₀ : u₀ ∈ Finset.Icc 1 s) (hv₀ : v₀ ∈ Finset.Icc 1 s) :
    stepMeasure.real {x : StepSample |
        p < x 0 ∧ sampleByDegree G s (x 1) = u₀ ∧ sampleByDegree G s (x 2) = v₀} =
      (1 - p) * ((G.degree u₀ : ℝ) / (cumDegree G (s + 1) : ℝ)) *
        ((G.degree v₀ : ℝ) / (cumDegree G (s + 1) : ℝ)) := by
  let S₀ : Set ℝ := Ioi p
  let S₁ : Set ℝ := {x : ℝ | sampleByDegree G s x = u₀}
  let S₂ : Set ℝ := {x : ℝ | sampleByDegree G s x = v₀}
  have hS₀ : MeasurableSet S₀ := measurableSet_Ioi
  have hS₁ : MeasurableSet S₁ := (measurable_sampleByDegree G s) (measurableSet_singleton u₀)
  have hS₂ : MeasurableSet S₂ := (measurable_sampleByDegree G s) (measurableSet_singleton v₀)
  have hbox : {x : StepSample |
      p < x 0 ∧ sampleByDegree G s (x 1) = u₀ ∧ sampleByDegree G s (x 2) = v₀} =
      univ.pi ![S₀, S₁, S₂] := by
    ext x; rw [mem_univ_pi]
    refine ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2],
      fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  have hμ : stepMeasure (univ.pi ![S₀, S₁, S₂]) =
      unitUniform S₀ * unitUniform S₁ * unitUniform S₂ := by
    rw [stepMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
    simp [mul_assoc]
  have h0_eq : unitUniform.real S₀ = 1 - p := by
    have hcompl : S₀ = (Iic p)ᶜ := by ext x; simp [S₀]
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, unitUniform_real_Iic hp]
  rw [hbox, measureReal_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← measureReal_def, h0_eq,
    unitUniform_real_sampleByDegree_eq hD hu₀, unitUniform_real_sampleByDegree_eq hD hv₀]

/-- **Pairwise edge-linking upper bound**: if `f` is an edge-step function bounded by
`p_max ∈ [0, 1)` on `{s₁ + 1, ..., t}` (`1 ≤ s₁ ≤ t`), and `1 ≤ u, v ≤ s₁`, then for any
`L > 0`, the probability that both `u` and `v` have multigraph degree at least `L` at step `s₁`
yet remain non-adjacent at step `t` is at most
`exp(-((1 - p_max) * L^2 / (4 * t^2)) * (t - s₁))`. -/
theorem paMeasure_real_not_adj_paGraph_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    {s₁ t u v : ℕ} (hs₁ : 1 ≤ s₁) (hs₁t : s₁ ≤ t) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (hus₁ : u ≤ s₁) (hvs₁ : v ≤ s₁) {L p_max : ℝ} (hL : 0 < L) (hp : p_max ∈ Ico (0 : ℝ) 1)
    (hf_le : ∀ s ∈ Finset.Icc (s₁ + 1) t, f (s : ℝ) ≤ p_max) :
    paMeasure.real {ω : PASample |
      L ≤ ((paGraph f s₁ ω).degree u : ℝ) ∧ L ≤ ((paGraph f s₁ ω).degree v : ℝ) ∧
      ¬ (paGraph f t ω).Adj u v} ≤
      Real.exp (-((1 - p_max) * L ^ 2 / (4 * (t : ℝ) ^ 2)) * ((t - s₁ : ℕ) : ℝ)) := by
  let Good (s : ℕ) : Set PASample := {ω : PASample |
    L ≤ ((paGraph f s₁ ω).degree u : ℝ) ∧ L ≤ ((paGraph f s₁ ω).degree v : ℝ) ∧
    ¬ (paGraph f s ω).Adj u v}
  change paMeasure.real (Good t) ≤ _
  by_cases hL_le : L ≤ 2 * (s₁ : ℝ)
  · set ρ : ℝ := (1 - p_max) * L ^ 2 / (4 * (t : ℝ) ^ 2)
    have ht1 : 1 ≤ t := hs₁.trans hs₁t
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have h1p_nn : 0 ≤ 1 - p_max := sub_nonneg.mpr hp.2.le
    have h1p_le1 : 1 - p_max ≤ 1 := by linarith [hp.1]
    have hL_le_2t : L ≤ 2 * (t : ℝ) := hL_le.trans (by gcongr)
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_le1 : ρ ≤ 1 := by
      dsimp only [ρ]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg L]
    have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le1
    have hGood_meas : ∀ s : ℕ, MeasurableSet (Good s) := fun s ↦ by
      have h1 : MeasurableSet (paGraph f s₁ ⁻¹'
          {G : Graph ℕ ℕ | L ≤ (G.degree u : ℝ) ∧ L ≤ (G.degree v : ℝ)}) :=
        (measurable_paGraph f s₁) trivial
      have h2 : MeasurableSet (paGraph f s ⁻¹' {G : Graph ℕ ℕ | ¬ G.Adj u v}) :=
        (measurable_paGraph f s) trivial
      convert h1.inter h2 using 1
      ext ω; simp [Good, and_assoc]
    have hstep : ∀ s : ℕ, s₁ ≤ s → s < t →
        paMeasure.real (Good (s + 1)) ≤ (1 - ρ) * paMeasure.real (Good s) := by
      intro s hs₁s hst
      have hs : 1 ≤ s := hs₁.trans hs₁s
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
      let R : Finset (Graph ℕ ℕ) := (finite_range_paGraph f s).toFinset
      let E (G : Graph ℕ ℕ) : Set PASample := Good s ∩ {ω | paGraph f s ω = G}
      have hE_meas : ∀ G : Graph ℕ ℕ, MeasurableSet (E G) := fun G ↦
        (hGood_meas s).inter ((measurable_paGraph f s) (measurableSet_singleton G))
      have hE_pref : ∀ G : Graph ℕ ℕ, ∀ ω₁ ω₂ : PASample, (∀ i ≤ s, ω₁ i = ω₂ i) →
          (ω₁ ∈ E G ↔ ω₂ ∈ E G) := fun G ω₁ ω₂ hpref ↦ by
        have h1 := paGraph_eq_of_prefix_eq f (fun i hi ↦ hpref i (hi.trans hs₁s)) (ω₁ := ω₁)
        have h2 := paGraph_eq_of_prefix_eq f hpref (ω₁ := ω₁)
        simp only [E, Good, mem_inter_iff, mem_ofPred_eq, h1, h2]
      have hGood_eq : Good s = ⋃ G ∈ R, E G := by
        ext ω; simp only [R, E, mem_iUnion, Finite.mem_toFinset, mem_range, mem_inter_iff,
          mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨paGraph f s ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      have hDiff_eq : Good s \ Good (s + 1) = ⋃ G ∈ R, (E G \ Good (s + 1)) := by
        ext ω; simp only [hGood_eq, Set.mem_sdiff, mem_iUnion]
        exact ⟨fun ⟨⟨G, hGR, hEG⟩, hn⟩ ↦ ⟨G, hGR, hEG, hn⟩,
          fun ⟨G, hGR, hEG, hn⟩ ↦ ⟨⟨G, hGR, hEG⟩, hn⟩⟩
      have hdisj_E : (R : Set (Graph ℕ ℕ)).PairwiseDisjoint E := fun G₁ _ G₂ _ hne ↦
        disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
      have hdisj_D : (R : Set (Graph ℕ ℕ)).PairwiseDisjoint (fun G ↦ E G \ Good (s + 1)) :=
        fun G₁ _ G₂ _ hne ↦ disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.2.symm.trans h₂.1.2)
      have hterm : ∀ G ∈ R, ρ * paMeasure.real (E G) ≤ paMeasure.real (E G \ Good (s + 1)) := by
        intro G _
        by_cases hne : (E G).Nonempty
        · obtain ⟨ω₀, hω₀_good, hω₀_G⟩ := hne
          have hD_eq : cumDegree G (s + 1) = 2 * s := by
            rw [← hω₀_G]; have := cumDegree_paGraph f s ω₀; rwa [max_eq_right hs] at this
          have hD : 0 < cumDegree G (s + 1) := by omega
          have he_notE : s + 1 ∉ E(G) := by
            rw [← hω₀_G, edgeSet_paGraph, max_eq_right hs]; simp
          have hdeg_u : L ≤ (G.degree u : ℝ) := hω₀_good.1.trans
            (Nat.cast_le.mpr (hω₀_G ▸ degree_paGraph_mono f hs₁s u ω₀))
          have hdeg_v : L ≤ (G.degree v : ℝ) := hω₀_good.2.1.trans
            (Nat.cast_le.mpr (hω₀_G ▸ degree_paGraph_mono f hs₁s v ω₀))
          let C : Set StepSample := {x : StepSample |
            f (((s + 1 : ℕ) : ℝ)) < x 0 ∧
            sampleByDegree G s (x 1) = u ∧ sampleByDegree G s (x 2) = v}
          have hC_meas : MeasurableSet C := by
            have hm0 : MeasurableSet {x : StepSample | f (((s + 1 : ℕ) : ℝ)) < x 0} :=
              (measurable_pi_apply 0) measurableSet_Ioi
            have hm1 : MeasurableSet {x : StepSample | sampleByDegree G s (x 1) = u} :=
              ((measurable_sampleByDegree G s).comp (measurable_pi_apply 1))
                (measurableSet_singleton u)
            have hm2 : MeasurableSet {x : StepSample | sampleByDegree G s (x 2) = v} :=
              ((measurable_sampleByDegree G s).comp (measurable_pi_apply 2))
                (measurableSet_singleton v)
            exact hm0.inter (hm1.inter hm2)
          have hsub_C : E G ∩ (fun ω : PASample ↦ ω (s + 1)) ⁻¹' C ⊆ E G \ Good (s + 1) := by
            rintro ω ⟨hωE, hωC⟩
            refine ⟨hωE, fun hgood1 ↦ hgood1.2.2 ?_⟩
            have hG_eq : paGraph f s ω = G := hωE.2
            have hnot_le : ¬ coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) := not_le.mpr hωC.1
            have hstep_G : paGraph f (s + 1) ω = addLink G (s + 1) u v := by
              rw [paGraph_succ f hs ω]; dsimp only
              rw [hG_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]
              exact congrArg₂ (addLink G (s + 1)) hωC.2.1 hωC.2.2
            rw [hstep_G]
            exact ⟨s + 1, (isLink_addLink he_notE u v).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          have hmeas_le : paMeasure.real (E G) * stepMeasure.real C ≤
              paMeasure.real (E G \ Good (s + 1)) := by
            have hENN := (paMeasure_inter_step_succ_of_prefix (hE_meas G) (hE_pref G)
              hC_meas).symm.trans_le (measure_mono hsub_C)
            have htoReal := ENNReal.toReal_mono (measure_ne_top paMeasure _) hENN
            rwa [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
              ← measureReal_def] at htoReal
          have hf_mem : f (((s + 1 : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 :=
            hf (((s + 1 : ℕ) : ℝ)) (by positivity)
          have hf_s1_le : f (((s + 1 : ℕ) : ℝ)) ≤ p_max :=
            hf_le (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hC_ge : ρ ≤ stepMeasure.real C := by
            rw [stepMeasure_real_box_gt_eq_eq hf_mem hD
              (Finset.mem_Icc.mpr ⟨hu1, hus₁.trans hs₁s⟩)
              (Finset.mem_Icc.mpr ⟨hv1, hvs₁.trans hs₁s⟩), hD_eq]
            push_cast at hf_mem hf_s1_le ⊢
            have hu_ge : L / (2 * (t : ℝ)) ≤ (G.degree u : ℝ) / (2 * (s : ℝ)) :=
              (div_le_div_of_nonneg_left hL.le (by positivity) (by gcongr)).trans
                (div_le_div_of_nonneg_right hdeg_u (by positivity))
            have hv_ge : L / (2 * (t : ℝ)) ≤ (G.degree v : ℝ) / (2 * (s : ℝ)) :=
              (div_le_div_of_nonneg_left hL.le (by positivity) (by gcongr)).trans
                (div_le_div_of_nonneg_right hdeg_v (by positivity))
            have hρ_eq : ρ = (1 - p_max) * (L / (2 * (t : ℝ))) * (L / (2 * (t : ℝ))) := by
              dsimp only [ρ]; ring
            rw [hρ_eq]
            exact mul_le_mul (mul_le_mul (by linarith) hu_ge (by positivity)
              (sub_nonneg.mpr hf_mem.2)) hv_ge (by positivity)
              (mul_nonneg (sub_nonneg.mpr hf_mem.2) (by positivity))
          exact (mul_le_mul_of_nonneg_right hC_ge measureReal_nonneg).trans
            ((mul_comm _ _).trans_le hmeas_le)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      have hdiff_ge : ρ * paMeasure.real (Good s) ≤ paMeasure.real (Good s \ Good (s + 1)) := by
        conv_lhs => rw [hGood_eq]
        conv_rhs => rw [hDiff_eq]
        rw [measureReal_biUnion_finset hdisj_E (fun G _ ↦ hE_meas G),
          measureReal_biUnion_finset hdisj_D (fun G _ ↦ (hE_meas G).diff (hGood_meas (s + 1))),
          Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hsub_s : Good (s + 1) ⊆ Good s := fun ω hω ↦
        ⟨hω.1, hω.2.1, fun hadj ↦ hω.2.2 (hadj.mono (paGraph_mono f (Nat.le_succ s) ω))⟩
      have hpart : paMeasure.real (Good s) =
          paMeasure.real (Good (s + 1)) + paMeasure.real (Good s \ Good (s + 1)) := by
        have hunion : Good s = Good (s + 1) ∪ (Good s \ Good (s + 1)) :=
          (Set.union_sdiff_cancel hsub_s).symm
        conv_lhs => rw [hunion]
        exact measureReal_union disjoint_sdiff_self_right
          ((hGood_meas s).diff (hGood_meas (s + 1)))
      linarith
    have hind : ∀ k : ℕ, s₁ + k ≤ t →
        paMeasure.real (Good (s₁ + k)) ≤ (1 - ρ) ^ k * paMeasure.real (Good s₁) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← add_assoc]
        exact (hstep (s₁ + k) (Nat.le_add_right s₁ k) (by omega)).trans
          ((mul_le_mul_of_nonneg_left (ih (by omega)) h1ρ_nn).trans_eq (by ring))
    have hfinal := hind (t - s₁) (by omega)
    rw [Nat.add_sub_of_le hs₁t] at hfinal
    refine hfinal.trans
      ((mul_le_of_le_one_right (pow_nonneg h1ρ_nn _) measureReal_le_one).trans ?_)
    have hexp1 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
    exact (pow_le_pow_left₀ h1ρ_nn hexp1 (t - s₁)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  · have hemp : Good t = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      have hu_mem : u ∈ Finset.Icc 1 (max 1 s₁) := by
        rw [max_eq_right hs₁]; exact Finset.mem_Icc.mpr ⟨hu1, hus₁⟩
      have hdeg_le := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu_mem).trans_eq
        (sum_degree_Icc_paGraph f s₁ ω)
      rw [max_eq_right hs₁] at hdeg_le
      have hdeg_cast : ((paGraph f s₁ ω).degree u : ℝ) ≤ 2 * (s₁ : ℝ) := by exact_mod_cast hdeg_le
      exact hL_le (hω.1.trans hdeg_cast)
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le

/-! ### 2. Block-Clique and Edge-Linking Master Theorem -/

private def graphBlockVerts (G : Graph ℕ ℕ) (n m k : ℕ) [DecidablePred (· ∈ V(G))] : Finset ℕ :=
  ((((Finset.Icc 1 n).filter (· ∈ V(G))).sort (· ≤ ·)).drop (k * m)).take m |>.toFinset

private lemma graphBlockVerts_mem {G : Graph ℕ ℕ} [DecidablePred (· ∈ V(G))] {n m k x : ℕ}
    (hx : x ∈ graphBlockVerts G n m k) : x ∈ Finset.Icc 1 n ∧ x ∈ V(G) := by
  dsimp only [graphBlockVerts] at hx
  rw [List.mem_toFinset] at hx
  have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  rw [Finset.mem_sort] at hx'
  exact Finset.mem_filter.mp hx'

private lemma graphBlockVerts_card {G : Graph ℕ ℕ} [DecidablePred (· ∈ V(G))] {n m k : ℕ}
    (hV : V(G) ⊆ ↑(Finset.Icc 1 n)) (hcard : (k + 1) * m ≤ V(G).ncard) :
    (graphBlockVerts G n m k).card = m := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ V(G))
  have hS_set : (S : Set ℕ) = V(G) := by
    ext x; simp only [S, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_coe.mp (hV h), h⟩⟩
  have hS_card : S.card = V(G).ncard := by rw [← Set.ncard_coe_finset, hS_set]
  let l : List ℕ := S.sort (· ≤ ·)
  have hl_nodup : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_len : l.length = V(G).ncard := (S.length_sort (· ≤ ·)).trans hS_card
  have hsub_nodup : ((l.drop (k * m)).take m).Nodup :=
    (hl_nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  dsimp only [graphBlockVerts]
  rw [List.toFinset_card_of_nodup hsub_nodup, List.length_take, List.length_drop, hl_len]
  have hmul : k * m + m ≤ V(G).ncard := by linarith [show (k + 1) * m = k * m + m by ring]
  omega

private lemma graphBlockVerts_disjoint {G : Graph ℕ ℕ} [DecidablePred (· ∈ V(G))]
    (n m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (graphBlockVerts G n m k₁) (graphBlockVerts G n m k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [graphBlockVerts] at hx₁ hx₂
  rw [List.mem_toFinset, List.mem_iff_getElem] at hx₁ hx₂
  obtain ⟨i₁, hi₁, hget₁⟩ := hx₁
  obtain ⟨i₂, hi₂, hget₂⟩ := hx₂
  rw [List.length_take, List.length_drop, Nat.lt_min] at hi₁ hi₂
  rw [List.getElem_take, List.getElem_drop] at hget₁ hget₂
  let S : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ V(G))
  have hidx : k₁ * m + i₁ = k₂ * m + i₂ :=
    (S.sort_nodup (· ≤ ·)).getElem_inj_iff.mp (hget₁.trans hget₂.symm)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have : (k₁ + 1) * m ≤ k₂ * m := Nat.mul_le_mul_right m hlt
    have : k₁ * m + m = (k₁ + 1) * m := by ring
    omega
  · have : (k₂ + 1) * m ≤ k₁ * m := Nat.mul_le_mul_right m hgt
    have : k₂ * m + m = (k₂ + 1) * m := by ring
    omega

/-- **Block-clique & edge-linking master theorem**: for any edge-step function `f`, there exists
`c_deg > 0` such that for `1 ≤ n ≤ s₁ ≤ t`, `1 ≤ m`, `1 ≤ K`, and `p_max ∈ [0, 1)` bounding
`f(s)` on `{s₁ + 1, ..., t}`, the probability that `G_n(f)` has at least `K * m` vertices while
`G_t(f)` has clique number `< K` is at most
`K * exp(-c_deg * m) + n^2 * exp(-ρ * (t - s₁))`, where
`L = (1 / 2) * (φ(s₁) / φ(n))` and `ρ = (1 - p_max) * L^2 / (4 * t^2)`. -/
theorem paMeasure_real_multigraphCliqueNum_ge_of_blocks {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ c_deg > 0, ∀ {n s₁ t m K : ℕ}, 1 ≤ n → n ≤ s₁ → s₁ ≤ t → 1 ≤ m → 1 ≤ K →
      ∀ {p_max : ℝ}, p_max ∈ Ico (0 : ℝ) 1 →
      (∀ s ∈ Finset.Icc (s₁ + 1) t, f (s : ℝ) ≤ p_max) →
      let L : ℝ := (1 / 2) * (paPhi f s₁ / paPhi f n)
      let ρ : ℝ := (1 - p_max) * L ^ 2 / (4 * (t : ℝ) ^ 2)
      paMeasure.real {ω : PASample |
        K * m ≤ vertexCount f n ω ∧ multigraphCliqueNum (paGraph f t ω) < K} ≤
        (K : ℝ) * Real.exp (-c_deg * (m : ℝ)) +
          (n : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) := by
  classical
  obtain ⟨c_deg, hc_deg_pos, hc_deg⟩ := measureReal_exists_subsetGraphDeg_le_of_ge hf
  refine ⟨c_deg, hc_deg_pos, fun {n s₁ t m K} hn hns₁ hs₁t hm _ {p_max} hp hf_le ↦ ?_⟩
  let L : ℝ := (1 / 2) * (paPhi f s₁ / paPhi f n)
  let ρ : ℝ := (1 - p_max) * L ^ 2 / (4 * (t : ℝ) ^ 2)
  have hs₁ : 1 ≤ s₁ := hn.trans hns₁
  have hL_pos : 0 < L := by
    dsimp only [L]; have := hf.paPhi_pos s₁; have := hf.paPhi_pos n; positivity
  let E : Set PASample := {ω : PASample | K * m ≤ vertexCount f n ω}
  have hE_meas : MeasurableSet[paFiltration n] E :=
    (measurable_vertexCount_paFiltration f n) (measurableSet_Ici (a := K * m))
  let B (a : Fin K) (ω : PASample) : Finset ℕ := graphBlockVerts (paGraph f n ω) n m a.1
  have hB_meas : ∀ a : Fin K, Measurable[paFiltration n] (B a) := fun a ↦
    measurable_paFiltration_comp_paGraph f n (fun G ↦ graphBlockVerts G n m a.1)
  have hV_sub : ∀ ω : PASample, V(paGraph f n ω) ⊆ ↑(Finset.Icc 1 n) := fun ω ↦ by
    have := vertexSet_paGraph_subset_Icc f n ω; rwa [max_eq_right hn] at this
  have hB_card : ∀ a : Fin K, ∀ ω ∈ E, (B a ω).card = m := fun a ω hω ↦
    graphBlockVerts_card (hV_sub ω) ((Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.2)).trans hω)
  have hEB : ∀ a : Fin K, ∀ ω ∈ E,
      B a ω ⊆ Finset.Icc 1 n ∧ (m : ℝ) ≤ (subsetGraphDeg (paGraph f n ω) (B a ω) : ℝ) := by
    intro a ω hω
    refine ⟨fun x hx ↦ (graphBlockVerts_mem hx).1, ?_⟩
    rw [subsetGraphDeg_def]
    have hsum : ∑ _x ∈ B a ω, (1 : ℕ) ≤ ∑ x ∈ B a ω, (paGraph f n ω).degree x :=
      Finset.sum_le_sum fun x hx ↦
        one_le_degree_of_mem_vertexSet_paGraph f n ω (graphBlockVerts_mem hx).2
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hB_card a ω hω] at hsum
    exact_mod_cast hsum
  let BadDeg (a : Fin K) : Set PASample := E ∩ {ω : PASample | ∃ s : ℕ, n ≤ s ∧
    (subsetGraphDeg (paGraph f s ω) (B a ω) : ℝ) < ((m : ℝ) / 2) * (paPhi f s / paPhi f n)}
  have hBadDeg_le : ∀ a : Fin K, paMeasure.real (BadDeg a) ≤ Real.exp (-c_deg * (m : ℝ)) :=
    fun a ↦ (hc_deg hn (Nat.cast_pos.mpr hm) hE_meas (hB_meas a) (hEB a)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one)
  let BadDegAll : Set PASample := ⋃ a : Fin K, BadDeg a
  have hBadDegAll_le : paMeasure.real BadDegAll ≤ (K : ℝ) * Real.exp (-c_deg * (m : ℝ)) :=
    (measureReal_iUnion_fintype_le BadDeg).trans
      ((Finset.sum_le_sum fun a _ ↦ hBadDeg_le a).trans_eq (by simp))
  let Pairs : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let PairBad (p : ℕ × ℕ) : Set PASample := {ω : PASample |
    L ≤ ((paGraph f s₁ ω).degree p.1 : ℝ) ∧ L ≤ ((paGraph f s₁ ω).degree p.2 : ℝ) ∧
    ¬ (paGraph f t ω).Adj p.1 p.2}
  have hPairBad_le : ∀ p ∈ Pairs, paMeasure.real (PairBad p) ≤
      Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) := by
    intro p hp_mem
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
    rw [Finset.mem_Icc] at hp1 hp2
    exact paMeasure_real_not_adj_paGraph_le hf hs₁ hs₁t hp1.1 hp2.1
      (hp1.2.trans hns₁) (hp2.2.trans hns₁) hL_pos hp hf_le
  let PairBadAll : Set PASample := ⋃ p ∈ Pairs, PairBad p
  have hPairBadAll_le : paMeasure.real PairBadAll ≤
      (n : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ : ℕ) : ℝ)) :=
    (measureReal_biUnion_finset_le Pairs PairBad).trans
      ((Finset.sum_le_sum hPairBad_le).trans_eq (by simp [Pairs, sq, mul_assoc]))
  have hsub : {ω : PASample |
      K * m ≤ vertexCount f n ω ∧ multigraphCliqueNum (paGraph f t ω) < K} ⊆
      BadDegAll ∪ PairBadAll := by
    rintro ω ⟨hωE, hltK⟩
    by_cases hbad1 : ω ∈ BadDegAll
    · exact Or.inl hbad1
    · right
      have hex_u : ∀ a : Fin K, ∃ u ∈ B a ω, L ≤ ((paGraph f s₁ ω).degree u : ℝ) := by
        intro a
        have hnot_a : ω ∉ BadDeg a := fun ha ↦ hbad1 (mem_iUnion.mpr ⟨a, ha⟩)
        have hdeg_ge : (m : ℝ) * L ≤ (subsetGraphDeg (paGraph f s₁ ω) (B a ω) : ℝ) := by
          have hge : ¬ (subsetGraphDeg (paGraph f s₁ ω) (B a ω) : ℝ) <
              ((m : ℝ) / 2) * (paPhi f s₁ / paPhi f n) := fun hlt ↦
            hnot_a ⟨hωE, s₁, hns₁, hlt⟩
          linarith [not_lt.mp hge, show ((m : ℝ) / 2) * (paPhi f s₁ / paPhi f n) = (m : ℝ) * L by
            dsimp only [L]; ring]
        have hne : (B a ω).Nonempty := Finset.card_pos.mp (by rw [hB_card a ω hωE]; omega)
        by_contra! hall
        have hlt_sum := Finset.sum_lt_sum_of_nonempty hne hall
        rw [Finset.sum_const, hB_card a ω hωE, nsmul_eq_mul, ← Nat.cast_sum,
          ← subsetGraphDeg_def] at hlt_sum
        linarith
      let u : Fin K → ℕ := fun a ↦ Classical.choose (hex_u a)
      have hu_mem : ∀ a : Fin K, u a ∈ B a ω := fun a ↦ (Classical.choose_spec (hex_u a)).1
      have hu_deg : ∀ a : Fin K, L ≤ ((paGraph f s₁ ω).degree (u a) : ℝ) :=
        fun a ↦ (Classical.choose_spec (hex_u a)).2
      have hu_Icc : ∀ a : Fin K, u a ∈ Finset.Icc 1 n :=
        fun a ↦ (graphBlockVerts_mem (hu_mem a)).1
      have hu_Vt : ∀ a : Fin K, u a ∈ V(paGraph f t ω) := fun a ↦
        (paGraph_mono f (hns₁.trans hs₁t) ω).vertexSet_mono (graphBlockVerts_mem (hu_mem a)).2
      have hu_inj : Function.Injective u := fun a b hab ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (graphBlockVerts_disjoint n m (Fin.val_ne_of_ne hne))
          (hu_mem a) (hab ▸ hu_mem b)
      let fV : Fin K → V(paGraph f t ω) := fun a ↦ ⟨u a, hu_Vt a⟩
      have hfV_inj : Function.Injective fV := fun a b hab ↦ hu_inj (congrArg Subtype.val hab)
      let S_V : Finset V(paGraph f t ω) := Finset.univ.image fV
      have hSV_card : S_V.card = K := by
        rw [Finset.card_image_of_injective _ hfV_inj, Finset.card_univ, Fintype.card_fin]
      let _ : Finite V(paGraph f t ω) := (finite_vertexSet_paGraph f t ω).to_subtype
      have hnot_cl : ¬ (paGraph f t ω).toSimpleGraph.IsClique S_V := fun hcl ↦ by
        have hle := hSV_card ▸ hcl.card_le_cliqueNum
        rw [← multigraphCliqueNum_def] at hle
        omega
      rw [SimpleGraph.isClique_iff, Set.Pairwise] at hnot_cl
      push Not at hnot_cl
      obtain ⟨x, hx, y, hy, hne_xy, hnadj⟩ := hnot_cl
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Graph.toSimpleGraph_adj] at hnadj
      have hnadj_G : ¬ (paGraph f t ω).Adj (u a) (u b) := fun hadj ↦ hnadj ⟨hne_xy, hadj⟩
      exact mem_iUnion₂.mpr ⟨(u a, u b), Finset.mem_product.mpr ⟨hu_Icc a, hu_Icc b⟩,
        hu_deg a, hu_deg b, hnadj_G⟩
  exact (measureReal_mono hsub (measure_ne_top paMeasure _)).trans
    ((measureReal_union_le BadDegAll PairBadAll).trans (add_le_add hBadDegAll_le hPairBadAll_le))

/-! ### 3. Theorem 5 (`[ARS17]` Theorem 1): Constant-Step Clique Growth -/

private lemma tendsto_log_div_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) := by
    have hbd := (isLittleO_log_rpow_atTop (half_pos hr)).bound zero_lt_one
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (half_pos hr))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (zero_le_one.trans hx) r)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with x hx hle
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (Real.log_nonneg hx), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hle
      refine (div_le_div_of_nonneg_right hle (Real.rpow_nonneg hx_pos.le r)).trans_eq ?_
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_mul_exp_neg_mul_rpow_atTop (a : ℝ) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ a * Real.exp (-c * (t : ℝ) ^ b)) atTop (𝓝 0) := by
  let k : ℕ := ⌈max a 0 / b⌉₊ + 1
  have ha_le : a ≤ (k : ℝ) * b := by
    have h1 : max a 0 ≤ (⌈max a 0 / b⌉₊ : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have h2 : (⌈max a 0 / b⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    exact (le_max_left a 0).trans (h1.trans (mul_le_mul_of_nonneg_right h2 hb.le))
  let y : ℕ → ℝ := fun t ↦ c * (t : ℝ) ^ b
  have hy_top : Tendsto y atTop atTop :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hlim : Tendsto (fun t : ℕ ↦ (c⁻¹) ^ k * ((y t) ^ k * Real.exp (-(y t)))) atTop (𝓝 0) := by
    simpa using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hy_top).const_mul ((c⁻¹) ^ k)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun t ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) a) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_pos : (0 : ℝ) < t := zero_lt_one.trans_le ht1
    have hpow : (t : ℝ) ^ a ≤ (c⁻¹) ^ k * (y t) ^ k := by
      refine (Real.rpow_le_rpow_of_exponent_le ht1 ha_le).trans_eq ?_
      rw [mul_comm (k : ℝ) b, Real.rpow_mul ht_pos.le, Real.rpow_natCast, ← mul_pow]
      dsimp only [y]; rw [inv_mul_cancel_left₀ hc.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-c * (t : ℝ) ^ b)).le).trans_eq
      (by dsimp only [y]; ring)

/-- **Quantitative polynomial lower tail for constant-step clique number**: for every
$p \in (0, 1)$ and $\varepsilon > 0$, there exists $C > 0$ such that for all $t \ge 1$,
$\mathbb{P}(\omega(G_t(p)) < t^{(1 - \varepsilon)(1 - p)/(2 - p)}) \le C / t^2$. -/
theorem exists_paMeasure_real_const_clique_lt_le {p ε : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      paMeasure.real {ω : PASample |
        (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) <
          (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p))} ≤ C / (t : ℝ) ^ 2 := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hexp_np : (1 - ε) * (1 - p) / (2 - p) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) h1p.le)
        h2p.le
    have hemp : {ω : PASample |
        (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) <
          (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have h1 : (1 : ℝ) ≤ (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) := by
          exact_mod_cast one_le_multigraphCliqueNum_paGraph (fun _ ↦ p) t ω
        have h2 : (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht) hexp_np
        linarith [show (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) <
          (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) from hω]
    rw [hemp, measureReal_empty]
    positivity
  · have hε_lt1 : ε < 1 := not_le.mp hε1
    have hf : IsEdgeStepFun (fun _ ↦ p) := isEdgeStepFun_const ⟨hp0.le, hp1.le⟩
    obtain ⟨c_deg, hc_deg_pos, hblocks⟩ := paMeasure_real_multigraphCliqueNum_ge_of_blocks hf
    obtain ⟨c₁, hc₁, c₂, hc₂, hphi⟩ := exists_paPhi_const_rpow_bounds hp
    let α : ℝ := (1 - ε) * (1 - p) / (2 - p)
    let ε' : ℝ := ε / 2
    let α' : ℝ := (1 - ε') * (1 - p) / (2 - p)
    let β : ℝ := 1 - p / 2
    let η : ℝ := ε' * (1 - p)
    have hε'0 : 0 < ε' := half_pos hε
    have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
    have hα_pos : 0 < α := div_pos (mul_pos (sub_pos.mpr hε_lt1) h1p) h2p
    have hα'_pos : 0 < α' := div_pos (mul_pos (sub_pos.mpr hε'1) h1p) h2p
    have hα_lt_α' : α < α' := by
      dsimp only [α, α', ε']
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h1p) h2p
    have hα'_lt_half : α' < 1 / 2 := by
      dsimp only [α']
      rw [div_lt_div_iff₀ h2p two_pos]
      nlinarith
    have hα'_lt1 : α' < 1 := hα'_lt_half.trans (by norm_num)
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hη_pos : 0 < η := mul_pos hε'0 h1p
    have hexp_rel : (1 - α') * β = (1 + η) / 2 := by
      dsimp only [α', β, η]; field_simp [h2p.ne']; ring
    let n : ℕ → ℕ := fun t ↦ ⌈(2 / p) * (t : ℝ) ^ α'⌉₊
    let s₁ : ℕ → ℕ := fun t ↦ t / 2
    let m : ℕ → ℕ := fun t ↦ ⌈(4 / c_deg) * Real.log (t : ℝ)⌉₊
    let K : ℕ → ℕ := fun t ↦ ⌈(t : ℝ) ^ α⌉₊
    let c_L : ℝ := (1 / 2) * (c₁ * (1 / 4) ^ β) / (c₂ * (3 / p) ^ β)
    have hc_L : 0 < c_L := by positivity
    let c_ρ : ℝ := (1 - p) * c_L ^ 2 / 8
    have hc_ρ : 0 < c_ρ := by positivity
    have hlim_ns : Tendsto (fun t : ℕ ↦ (3 / p) * (t : ℝ) ^ α' / (t : ℝ)) atTop (𝓝 0) := by
      have heq : (fun t : ℕ ↦ (3 / p) * (t : ℝ) ^ α' / (t : ℝ)) =ᶠ[atTop]
          fun t : ℕ ↦ (3 / p) * (t : ℝ) ^ (-(1 - α')) := by
        filter_upwards [eventually_ge_atTop 1] with t ht
        have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
        rw [mul_div_assoc, div_eq_mul_inv ((t : ℝ) ^ α') (t : ℝ), ← Real.rpow_neg_one (t : ℝ),
          ← Real.rpow_add ht_pos]
        congr 2; ring
      rw [tendsto_congr' heq]
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hα'_lt1)).comp
        tendsto_natCast_atTop_atTop).const_mul (3 / p)
    have hlim_km : Tendsto
        (fun t : ℕ ↦ 2 * (4 / c_deg + 1) * (Real.log (t : ℝ) / (t : ℝ) ^ (α' - α)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow_atTop (sub_pos.mpr hα_lt_α')).const_mul
        (2 * (4 / c_deg + 1))
    have hlim_t1 : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 4) * (t : ℝ) ^ α'))
        atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_rpow_atTop (2 : ℝ) hα'_pos (c := 1 / 4) (by norm_num)
    have hlim_t3 : Tendsto
        (fun t : ℕ ↦ (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α' + 2) * Real.exp (-c_ρ * (t : ℝ) ^ η)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_rpow_atTop (2 * α' + 2) hη_pos hc_ρ).const_mul
        ((3 / p) ^ 2)
    have hev : ∀ᶠ t : ℕ in atTop,
        paMeasure.real {ω : PASample |
          (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) < (t : ℝ) ^ α} ≤
          3 / (t : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 4,
        hlim_ns.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        hlim_km.eventually (Iic_mem_nhds zero_lt_one),
        hlim_t1.eventually (Iic_mem_nhds zero_lt_one),
        hlim_t3.eventually (Iic_mem_nhds zero_lt_one)] with t ht4 hns hkm ht1_bd ht3_bd
      have ht1 : 1 ≤ t := by omega
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
      have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have hlog_gt1 : 1 < Real.log (t : ℝ) := by
        rw [Real.lt_log_iff_exp_lt ht_pos]
        linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ t by exact_mod_cast ht4]
      have hK1 : 1 ≤ K t :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht_pos α)).ne'
      have hm1 : 1 ≤ m t :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := hlog_gt1; positivity)).ne'
      have hn1 : 1 ≤ n t :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hs₁_ge : (t : ℝ) / 4 ≤ (s₁ t : ℝ) := by
        have hdiv := Nat.div_add_mod t 2
        have hmod : t % 2 < 2 := Nat.mod_lt t two_pos
        have hcast : 2 * (s₁ t : ℝ) + (t % 2 : ℕ) = (t : ℝ) := by exact_mod_cast hdiv
        have hmod_le : ((t % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : t % 2 ≤ 1)
        linarith [show (4 : ℝ) ≤ t by exact_mod_cast ht4]
      have hn_le_real : (n t : ℝ) ≤ (3 / p) * (t : ℝ) ^ α' := by
        have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 / p) * (t : ℝ) ^ α')).le
        have hpow1 : (1 : ℝ) ≤ (t : ℝ) ^ α' := Real.one_le_rpow ht_ge1 hα'_pos.le
        have h1_le : (1 : ℝ) ≤ (1 / p) * (t : ℝ) ^ α' := by
          have : 1 ≤ 1 / p := one_le_one_div hp0 hp1.le
          nlinarith
        calc (n t : ℝ) ≤ (2 / p) * (t : ℝ) ^ α' + 1 := hceil
          _ ≤ (2 / p) * (t : ℝ) ^ α' + (1 / p) * (t : ℝ) ^ α' := by linarith
          _ = (3 / p) * (t : ℝ) ^ α' := by ring
      have hn_le_s₁ : n t ≤ s₁ t := by
        rw [div_le_iff₀ ht_pos] at hns
        exact Nat.cast_le.mp (hn_le_real.trans (by linarith))
      have hs₁_le_t : s₁ t ≤ t := Nat.div_le_self t 2
      have hK_le : (K t : ℝ) ≤ 2 * (t : ℝ) ^ α := by
        have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg ht_pos.le α)).le
        have hpow1 : (1 : ℝ) ≤ (t : ℝ) ^ α := Real.one_le_rpow ht_ge1 hα_pos.le
        linarith
      have hm_le : (m t : ℝ) ≤ (4 / c_deg + 1) * Real.log (t : ℝ) := by
        have hlog0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht_ge1
        have hceil :=
          (Nat.ceil_lt_add_one (a := (4 / c_deg) * Real.log (t : ℝ)) (by positivity)).le
        linarith
      have hKm_le : ((K t * m t : ℕ) : ℝ) ≤ (t : ℝ) ^ α' := by
        rw [Nat.cast_mul]
        have hmul_log : 2 * (4 / c_deg + 1) * Real.log (t : ℝ) ≤ (t : ℝ) ^ (α' - α) := by
          have := mul_le_mul_of_nonneg_right hkm (Real.rpow_nonneg ht_pos.le (α' - α))
          rwa [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht_pos _).ne', one_mul] at this
        calc (K t : ℝ) * (m t : ℝ)
            ≤ (2 * (t : ℝ) ^ α) * ((4 / c_deg + 1) * Real.log (t : ℝ)) :=
              mul_le_mul hK_le hm_le (Nat.cast_nonneg _) (by positivity)
          _ = (t : ℝ) ^ α * (2 * (4 / c_deg + 1) * Real.log (t : ℝ)) := by ring
          _ ≤ (t : ℝ) ^ α * (t : ℝ) ^ (α' - α) :=
              mul_le_mul_of_nonneg_left hmul_log (Real.rpow_nonneg ht_pos.le α)
          _ = (t : ℝ) ^ α' := by rw [← Real.rpow_add ht_pos, add_sub_cancel]
      have hterm1 : paMeasure.real {ω : PASample | vertexCount (fun _ ↦ p) (n t) ω < K t * m t} ≤
          1 / (t : ℝ) ^ 2 := by
        have hF_ge : 2 * (t : ℝ) ^ α' ≤ expectedVertexSum (fun _ ↦ p) (n t : ℝ) := by
          rw [expectedVertexSum_const p hn1]
          have hpn : (2 / p) * (t : ℝ) ^ α' ≤ (n t : ℝ) := Nat.le_ceil _
          have hp_mul : 2 * (t : ℝ) ^ α' ≤ p * (n t : ℝ) := by
            have := mul_le_mul_of_nonneg_left hpn hp0.le
            rwa [← mul_assoc, mul_div_cancel₀ _ hp0.ne'] at this
          nlinarith
        have hsub_vc : {ω : PASample | vertexCount (fun _ ↦ p) (n t) ω < K t * m t} ⊆
            {ω : PASample | (vertexCount (fun _ ↦ p) (n t) ω : ℝ) ≤
              (1 - 1 / 2) * expectedVertexSum (fun _ ↦ p) (n t : ℝ)} := fun ω hω ↦ by
          simp only [mem_ofPred_eq] at hω ⊢
          have hcast : (vertexCount (fun _ ↦ p) (n t) ω : ℝ) ≤ ((K t * m t : ℕ) : ℝ) := by
            exact_mod_cast hω.le
          linarith
        have hch := (measureReal_mono hsub_vc (measure_ne_top paMeasure _)).trans
          (paMeasure_real_vertexCount_le_one_sub_mul_le hf hn1 (η := 1 / 2) (by norm_num))
        have hexp_le : Real.exp (-expectedVertexSum (fun _ ↦ p) (n t : ℝ) * (1 / 2) ^ 2 / 2) ≤
            Real.exp (-(1 / 4) * (t : ℝ) ^ α') :=
          Real.exp_le_exp.mpr (by linarith)
        have ht1_bd' : Real.exp (-(1 / 4) * (t : ℝ) ^ α') * (t : ℝ) ^ 2 ≤ 1 := by
          rw [mul_comm, ← Real.rpow_natCast]
          exact ht1_bd
        exact (hch.trans hexp_le).trans ((le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr ht1_bd')
      have hterm2 : (K t : ℝ) * Real.exp (-c_deg * (m t : ℝ)) ≤ 1 / (t : ℝ) ^ 2 := by
        have hm_ge : (4 / c_deg) * Real.log (t : ℝ) ≤ (m t : ℝ) := Nat.le_ceil _
        have hcm : 4 * Real.log (t : ℝ) ≤ c_deg * (m t : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_ge hc_deg_pos.le
          rwa [← mul_assoc, mul_div_cancel₀ _ hc_deg_pos.ne'] at this
        have hexp_m : Real.exp (-c_deg * (m t : ℝ)) ≤ ((t : ℝ) ^ 4)⁻¹ := by
          have hexp_le : Real.exp (-c_deg * (m t : ℝ)) ≤ Real.exp (-(4 * Real.log (t : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          refine hexp_le.trans_eq ?_
          rw [Real.exp_neg,
            show 4 * Real.log (t : ℝ) = ((4 : ℕ) : ℝ) * Real.log (t : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log ht_pos]
        have hK_le_2t : (K t : ℝ) ≤ 2 * (t : ℝ) :=
          hK_le.trans (mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le ht_ge1 (hα_lt_α'.trans hα'_lt1).le).trans_eq
              (Real.rpow_one (t : ℝ))) zero_le_two)
        calc (K t : ℝ) * Real.exp (-c_deg * (m t : ℝ))
            ≤ (2 * (t : ℝ)) * ((t : ℝ) ^ 4)⁻¹ :=
              mul_le_mul hK_le_2t hexp_m (Real.exp_pos _).le (by positivity)
          _ = 2 / (t : ℝ) ^ 3 := by field_simp [ht_pos.ne']
          _ ≤ (t : ℝ) / (t : ℝ) ^ 3 :=
              div_le_div_of_nonneg_right (by linarith [show (4 : ℝ) ≤ t by exact_mod_cast ht4])
                (by positivity)
          _ = 1 / (t : ℝ) ^ 2 := by field_simp [ht_pos.ne']
      let L : ℝ := (1 / 2) * (paPhi (fun _ ↦ p) (s₁ t) / paPhi (fun _ ↦ p) (n t))
      let ρ : ℝ := (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2)
      have hterm3 : (n t : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ t : ℕ) : ℝ)) ≤ 1 / (t : ℝ) ^ 2 := by
        have hs₁_1 : 1 ≤ s₁ t := hn1.trans hn_le_s₁
        have hphi_s₁ : c₁ * (1 / 4) ^ β * (t : ℝ) ^ β ≤ paPhi (fun _ ↦ p) (s₁ t) := by
          calc c₁ * (1 / 4) ^ β * (t : ℝ) ^ β
              = c₁ * ((1 / 4) * (t : ℝ)) ^ β := by
                rw [Real.mul_rpow (by positivity) ht_pos.le, mul_assoc]
            _ ≤ c₁ * (s₁ t : ℝ) ^ β :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) (by linarith [hs₁_ge]) hβ_pos.le) hc₁.le
            _ ≤ paPhi (fun _ ↦ p) (s₁ t) := (hphi (s₁ t) hs₁_1).1
        have hphi_n : paPhi (fun _ ↦ p) (n t) ≤ c₂ * (3 / p) ^ β * (t : ℝ) ^ (α' * β) := by
          refine (hphi (n t) hn1).2.trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hc₂.le
          calc ((n t : ℝ) ^ β) ≤ ((3 / p) * (t : ℝ) ^ α') ^ β :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_real hβ_pos.le
            _ = (3 / p) ^ β * (t : ℝ) ^ (α' * β) := by
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le α'),
                  Real.rpow_mul ht_pos.le]
        have hL_ge : c_L * (t : ℝ) ^ ((1 + η) / 2) ≤ L := by
          have hdiv := div_le_div₀ (hf.paPhi_pos (s₁ t)).le hphi_s₁ (hf.paPhi_pos (n t)) hphi_n
          have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / 2)
          refine hmul.trans_eq' ?_
          dsimp only [c_L]
          rw [← hexp_rel, sub_mul, one_mul, Real.rpow_sub ht_pos β (α' * β)]
          ring
        have hL2_ge : c_L ^ 2 * (t : ℝ) ^ (1 + η) ≤ L ^ 2 := by
          calc c_L ^ 2 * (t : ℝ) ^ (1 + η)
              = (c_L * (t : ℝ) ^ ((1 + η) / 2)) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]
                congr 2; push_cast; ring
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
        have hdiff_ge : (t : ℝ) / 2 ≤ ((t - s₁ t : ℕ) : ℝ) := by
          have hdiv := Nat.div_add_mod t 2
          have hmod_le : ((t % 2 : ℕ) : ℝ) ≤ 1 := by
            exact_mod_cast (by omega : t % 2 ≤ 1)
          have hsub_cast : ((t - s₁ t : ℕ) : ℝ) = (t : ℝ) - (s₁ t : ℝ) :=
            Nat.cast_sub hs₁_le_t
          have hcast : 2 * (s₁ t : ℝ) + ((t % 2 : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast hdiv
          linarith [show (4 : ℝ) ≤ t by exact_mod_cast ht4]
        have hρ_diff_ge : c_ρ * (t : ℝ) ^ η ≤ ρ * ((t - s₁ t : ℕ) : ℝ) := by
          have hρ_ge : c_ρ * 2 * (t : ℝ) ^ (η - 1) ≤ ρ := by
            dsimp only [ρ, c_ρ]
            have hpow_eq : (t : ℝ) ^ (1 + η) / (t : ℝ) ^ 2 = (t : ℝ) ^ (η - 1) := by
              rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_sub ht_pos]
              congr 1; ring
            calc (1 - p) * c_L ^ 2 / 8 * 2 * (t : ℝ) ^ (η - 1)
                = (1 - p) * (c_L ^ 2 * (t : ℝ) ^ (1 + η)) / (4 * (t : ℝ) ^ 2) := by
                  rw [← hpow_eq]; ring
              _ ≤ (1 - p) * L ^ 2 / (4 * (t : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_ge h1p.le)
                    (by positivity)
          calc c_ρ * (t : ℝ) ^ η
              = (c_ρ * 2 * (t : ℝ) ^ (η - 1)) * ((t : ℝ) / 2) := by
                rw [show (t : ℝ) ^ η = (t : ℝ) ^ (η - 1) * (t : ℝ) by
                  conv_lhs => rw [show η = (η - 1) + 1 by ring]
                  rw [Real.rpow_add ht_pos, Real.rpow_one]]
                ring
            _ ≤ ρ * ((t - s₁ t : ℕ) : ℝ) :=
                mul_le_mul hρ_ge hdiff_ge (by positivity) (by positivity)
        have hn2_le : (n t : ℝ) ^ 2 ≤ (3 / p) ^ 2 * (t : ℝ) ^ (2 * α') := by
          calc (n t : ℝ) ^ 2 ≤ ((3 / p) * (t : ℝ) ^ α') ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_real 2
            _ = (3 / p) ^ 2 * (t : ℝ) ^ (2 * α') := by
                rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le]
                congr 2; push_cast; ring
        have hprod_le : (n t : ℝ) ^ 2 * Real.exp (-ρ * ((t - s₁ t : ℕ) : ℝ)) ≤
            (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α') * Real.exp (-c_ρ * (t : ℝ) ^ η)) := by
          have hexp_le : Real.exp (-ρ * ((t - s₁ t : ℕ) : ℝ)) ≤ Real.exp (-c_ρ * (t : ℝ) ^ η) :=
            Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_mul hn2_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
        refine hprod_le.trans ((le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr ?_)
        calc (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α') * Real.exp (-c_ρ * (t : ℝ) ^ η)) * (t : ℝ) ^ 2
            = (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α' + 2) * Real.exp (-c_ρ * (t : ℝ) ^ η)) := by
              rw [← Real.rpow_natCast (t : ℝ) 2]
              have : (t : ℝ) ^ (2 * α') * (t : ℝ) ^ (2 : ℝ) = (t : ℝ) ^ (2 * α' + 2) := by
                rw [← Real.rpow_add ht_pos]
              calc (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α') * Real.exp (-c_ρ * (t : ℝ) ^ η)) *
                    (t : ℝ) ^ (2 : ℝ)
                  = (3 / p) ^ 2 * (((t : ℝ) ^ (2 * α') * (t : ℝ) ^ (2 : ℝ)) *
                    Real.exp (-c_ρ * (t : ℝ) ^ η)) := by ring
                _ = (3 / p) ^ 2 * ((t : ℝ) ^ (2 * α' + 2) * Real.exp (-c_ρ * (t : ℝ) ^ η)) := by
                    rw [this]
          _ ≤ 1 := ht3_bd
      have hsub_ev : {ω : PASample |
          (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) < (t : ℝ) ^ α} ⊆
          {ω : PASample | vertexCount (fun _ ↦ p) (n t) ω < K t * m t} ∪
          {ω : PASample | K t * m t ≤ vertexCount (fun _ ↦ p) (n t) ω ∧
            multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) < K t} := by
        intro ω hω
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_cases hvc : vertexCount (fun _ ↦ p) (n t) ω < K t * m t
        · exact Or.inl hvc
        · refine Or.inr ⟨not_lt.mp hvc, ?_⟩
          have hlt_K : (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) < (K t : ℝ) :=
            hω.trans_le (Nat.le_ceil _)
          exact_mod_cast hlt_K
      have hb_app := hblocks hn1 hn_le_s₁ hs₁_le_t hm1 hK1 ⟨hp0.le, hp1⟩
        (fun _ _ ↦ le_rfl)
      have hunion := (measureReal_mono hsub_ev (measure_ne_top paMeasure _)).trans
        ((measureReal_union_le _ _).trans (add_le_add hterm1 hb_app))
      linarith [show (1 : ℝ) / (t : ℝ) ^ 2 + (1 / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2) =
        3 / (t : ℝ) ^ 2 by ring]
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T₁ : ℕ := max 1 T₀
    refine ⟨max 3 ((T₁ : ℝ) ^ 2), by positivity, fun t ht ↦ ?_⟩
    rcases le_or_gt T₁ t with hle | hlt
    · exact (hT₀ t ((le_max_right 1 T₀).trans hle)).trans
        (div_le_div_of_nonneg_right (le_max_left 3 _) (sq_nonneg _))
    · have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
      have h1 : paMeasure.real {ω : PASample |
          (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) <
            (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p))} ≤ 1 := measureReal_le_one
      have h2 : (1 : ℝ) ≤ (T₁ : ℝ) ^ 2 / (t : ℝ) ^ 2 :=
        (one_le_div (sq_pos_of_pos ht_pos)).mpr
          (pow_le_pow_left₀ ht_pos.le (by exact_mod_cast hlt.le) 2)
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right (le_max_right 3 _) (sq_nonneg _)))

/-- **Theorem 5 (`\label{teo:community}`, `[ARS17]` Theorem 1)**: for every $\varepsilon > 0$ and
every $p \in (0, 1)$,
$$\lim_{t \to \infty}
  \mathbb{P}\left(\omega(G_t(p)) \ge t^{(1 - \varepsilon)\frac{1 - p}{2 - p}}\right) = 1.$$
-/
theorem tendsto_paMeasure_real_const_clique_ge {p ε : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    Tendsto (fun t : ℕ ↦ paMeasure.real {ω : PASample |
      (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤
        (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ)}) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_paMeasure_real_const_clique_lt_le hp hε
  have hlim0 : Tendsto (fun t : ℕ ↦ 1 - C / (t : ℝ) ^ 2) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℕ ↦ C / (t : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with t ht
  let A : Set PASample := {ω : PASample |
    (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤
      (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ)}
  have hA_meas : MeasurableSet A := by
    change MeasurableSet (paGraph (fun _ ↦ p) t ⁻¹'
      {G : Graph ℕ ℕ | (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ (multigraphCliqueNum G : ℝ)})
    exact (measurable_paGraph (fun _ ↦ p) t) trivial
  have hAc : Aᶜ = {ω : PASample |
      (multigraphCliqueNum (paGraph (fun _ ↦ p) t ω) : ℝ) <
        (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p))} := by
    ext ω; simp [A]
  have hcomp := measureReal_compl (μ := paMeasure) hA_meas
  rw [probReal_univ, hAc] at hcomp
  linarith [hC t ht]

/-- Grand-coupling version of Theorem 5 (`[ARS17]` Theorem 1) for
`collapseGraph (fun _ ↦ p) t`. -/
theorem tendsto_paMeasure_real_const_collapseGraph_clique_ge {p ε : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) :
    Tendsto (fun t : ℕ ↦ paMeasure.real {ω : PASample |
      (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤
        (multigraphCliqueNum (collapseGraph (fun _ ↦ p) t ω) : ℝ)}) atTop (𝓝 1) := by
  refine (tendsto_paMeasure_real_const_clique_ge hp hε).congr fun t ↦ ?_
  let S : Set (Graph ℕ ℕ) := {G : Graph ℕ ℕ |
    (t : ℝ) ^ ((1 - ε) * (1 - p) / (2 - p)) ≤ (multigraphCliqueNum G : ℝ)}
  have hmS : MeasurableSet S := trivial
  simp only [measureReal_def]
  congr 1
  change paMeasure (paGraph (fun _ ↦ p) t ⁻¹' S) = paMeasure (collapseGraph (fun _ ↦ p) t ⁻¹' S)
  rw [← Measure.map_apply (measurable_paGraph (fun _ ↦ p) t) hmS, ← paGraphLaw_def,
    ← collapseGraphLaw_eq_paGraphLaw (fun _ ↦ p) t, collapseGraphLaw_def,
    Measure.map_apply (measurable_collapseGraph (fun _ ↦ p) t) hmS]

end Papers.arxiv_2307_03732
