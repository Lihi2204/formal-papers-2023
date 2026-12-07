module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07606.ChainsCaseThree

import Mathlib.Tactic.FinCases

/-!
# Minimum Degree Two Chains: Main Theorem, Lemma 3 Counterexamples, and Examples

Formalization of the main theorem (Theorem 12), explicit counterexamples to the literal
inaccuracies in Lemma 3 (`Singleton_Coalition_15_April_2023.tex:942-993`), the Section 1
introductory examples ($C_4$, $C_5$, $P_3$), and intended-domain non-vacuity witnesses for
"Singleton Coalition Graph Chains" by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan
(`arXiv:2304.07606v1`), proved under standard Lean axioms.

## Main declarations

- **Counterexamples to literal Lemma 3**:
  - `k23_scChain_counterexample` (Lemma 3 part (f), `Singleton_Coalition_15_April_2023.tex:951,986`:
    $\mathrm{CG}(K_{2,3}, \Gamma_1) \cong K_2 + \overline{K}_3$ is not an SP-graph and is not
    isomorphic to $\overline{K}_2 + K_3$);
  - `lemma3CounterexampleG` & `lemma3_literal_counterexample_h_to_u` (a literal $\mathcal{F}_2^3$
    graph on 6 vertices with $B \in \mathcal{H}_2^3$, $\delta(B) = 2$, $|W'| = 3$, whose
    $\mathrm{CG}(B, \Gamma_1)$ is not an SP-graph, refuting literal Lemma 3 parts (h)--(u),
    `Singleton_Coalition_15_April_2023.tex:954-968`);
  - `lemma3wCounterexampleG` & `lemma3_literal_counterexample_w` (a literal $\mathcal{F}_2^3$
    graph on 6 vertices with $B \cong (K_1 \cup K_2) + \overline{K}_3$, whose third chain term is
    $K_1 \cup (K_2 + \overline{K}_3) \not\cong K_1 \cup K_{2,3}$, refuting literal Lemma 3 part (w),
    `Singleton_Coalition_15_April_2023.tex:970`).
- **Main Theorem**:
  `sccLength_eq_top_or_le_five_of_minDegree_two_no_universal`.
- **Section 1 examples**: `hasMaxSCChain2_cycleGraph_four`, `sccLength_cycleGraph_four`,
  `hasInfiniteConstSCChain_cycleGraph_five`, `sccLength_cycleGraph_five`,
  `hasInfiniteAltSCChain_pathGraph_three`, `sccLength_pathGraph_three`.
- **Non-vacuity**: `nonvacuity_minDegree_two_infinite`.

## Source correspondence

Corresponds to Subsection 4.3 (lines 942--1001) and Section 1 (lines 234--245) of
`arXiv:2304.07606v1` (`Singleton_Coalition_15_April_2023.tex`):
- Theorem 12 (lines 998--1001, verbatim):
  `sccLength_eq_top_or_le_five_of_minDegree_two_no_universal`.
- Section 1 examples ($C_4, C_5, P_3$): `sccLength_cycleGraph_four`, `sccLength_cycleGraph_five`,
  `sccLength_pathGraph_three`.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Counterexamples to Literal Lemma 3 parts (f), (h)--(u), and (w) -/

section Lemma3Counterexamples

/-- For `K_{2,3} = \overline{K}_3 + \overline{K}_2`, its singleton coalition graph is isomorphic to
`K_2 + \overline{K}_3`, which is not an SP-graph (refuting Lemma 3 part (f),
`Singleton_Coalition_15_April_2023.tex:951,986`, which claims
`CG(K_{2,3}, Γ₁) ≅ \overline{K}_2 + K_3` and chain length 3). -/
theorem k23_scChain_counterexample :
    IsSingletonPartitionGraph (completeBipartiteGraph (Fin 2) (Fin 3)) ∧
    Nonempty (singletonCoalitionGraph (completeBipartiteGraph (Fin 2) (Fin 3)) ≃g
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3)))) ∧
    ¬ IsSingletonPartitionGraph
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))) ∧
    IsEmpty (singletonCoalitionGraph (completeBipartiteGraph (Fin 2) (Fin 3)) ≃g
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))) := by
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  let J := (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))
  have hnu_l : ∀ i : Fin 2, ¬ K.IsUniversal (.inl i) := fun i h ↦ by
    have hne : (Sum.inl i : Fin 2 ⊕ Fin 3) ≠ .inl (if i = 0 then 1 else 0) := by
      fin_cases i <;> simp
    exact by simpa [K] using h hne
  have hnu_r : ∀ j : Fin 3, ¬ K.IsUniversal (.inr j) := fun j h ↦ by
    have hne : (Sum.inr j : Fin 2 ⊕ Fin 3) ≠ .inr (if j = 0 then 1 else 0) := by
      fin_cases j <;> simp
    exact by simpa [K] using h hne
  have h01 : K.IsCoalition ({Sum.inl 0} : Set _) ({Sum.inl 1} : Set _) :=
    isCoalition_singleton_of_forall' (by simp) (hnu_l 0) (hnu_l 1) fun w ↦ by
      rcases w with i | j
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (by simp [K]))
  have hlr : ∀ (i : Fin 2) (j : Fin 3),
      K.IsCoalition ({Sum.inl i} : Set _) ({Sum.inr j} : Set _) := fun i j ↦
    isCoalition_singleton_of_forall' (by simp) (hnu_l i) (hnu_r j) fun w ↦ by
      rcases w with a | b
      · exact Or.inr (Or.inr (Or.inr (by simp [K])))
      · exact Or.inr (Or.inl (by simp [K]))
  have hmap : ∀ u v : Fin 2 ⊕ Fin 3, J.Adj u v ↔ K.IsCoalition ({u} : Set _) ({v} : Set _) := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i'
      · exact ⟨fun h ↦ by simp [J] at h, fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
      · exact ⟨fun _ ↦ h01, fun _ ↦ by simp [J]⟩
      · exact ⟨fun _ ↦ h01.symm, fun _ ↦ by simp [J]⟩
      · exact ⟨fun h ↦ by simp [J] at h, fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
    · exact ⟨fun _ ↦ hlr i j', fun _ ↦ by simp [J]⟩
    · exact ⟨fun _ ↦ (hlr i' j).symm, fun _ ↦ by simp [J]⟩
    · refine ⟨fun h ↦ by simp [J] at h, fun hc ↦ ?_⟩
      let j'' : Fin 3 := if j ≠ 0 ∧ j' ≠ 0 then 0 else if j ≠ 1 ∧ j' ≠ 1 then 1 else 2
      have h1 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr j := by
        fin_cases j <;> fin_cases j' <;> simp [j'']
      have h2 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr j' := by
        fin_cases j <;> fin_cases j' <;> simp [j'']
      exact (not_isCoalition_singleton_of_witness' h1 h2 (by simp [K]) (by simp [K]) hc).elim
  have eKJ : singletonCoalitionGraph K ≃g J :=
    { toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} ↦ hmap u v }
  have hspK : IsSingletonPartitionGraph K := (isSingletonPartitionGraph_iff_forall K).mpr fun u ↦ by
    rcases u with i | j
    · exact Or.inr ⟨.inr 0, hlr i 0⟩
    · exact Or.inr ⟨.inl 0, (hlr 0 j).symm⟩
  have hnspJ : ¬ IsSingletonPartitionGraph J := by decide
  refine ⟨hspK, ⟨eKJ⟩, hnspJ, ⟨fun e ↦ ?_⟩⟩
  have hsp1 : IsSingletonPartitionGraph
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3))) := by decide
  exact hnspJ (isSingletonPartitionGraph_of_iso eKJ (isSingletonPartitionGraph_of_iso e.symm hsp1))

/-- Explicit 6-vertex graph `G` in literal $\mathcal{F}_2^3$ with $\delta(G) = 2$ and no full
vertex whose SC-graph `B = CG(G, Γ₁) ∈ H_2^3` is an SP-graph with $\delta(B) = 2$ and $|W'| = 3$,
yet `CG(B, Γ₁)` is NOT an SP-graph (refuting literal Lemma 3 parts (h)--(u),
`Singleton_Coalition_15_April_2023.tex:954-968`). -/
def lemma3CounterexampleG : SimpleGraph (Fin 6) where
  Adj u v :=
    pairNatAdj 0 2 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 0 5 u v ∨
    pairNatAdj 1 2 u v ∨ pairNatAdj 1 3 u v ∨ pairNatAdj 1 5 u v ∨
    pairNatAdj 2 3 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 3 4 u v
  symm := ⟨fun _ _ h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm
      pairNatAdj_symm⟩
  loopless := ⟨fun _ h ↦ by simp only [pairNatAdj_iff] at h; omega⟩

@[simp, grind =]
lemma lemma3CounterexampleG_adj_iff (u v : Fin 6) :
    lemma3CounterexampleG.Adj u v ↔
      pairNatAdj 0 2 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 0 5 u v ∨
      pairNatAdj 1 2 u v ∨ pairNatAdj 1 3 u v ∨ pairNatAdj 1 5 u v ∨
      pairNatAdj 2 3 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 3 4 u v := Iff.rfl

instance instDecidableRelLemma3CounterexampleGAdj : DecidableRel lemma3CounterexampleG.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (pairNatAdj 0 2 u v ∨ pairNatAdj 0 4 u v ∨ pairNatAdj 0 5 u v ∨
      pairNatAdj 1 2 u v ∨ pairNatAdj 1 3 u v ∨ pairNatAdj 1 5 u v ∨
      pairNatAdj 2 3 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 3 4 u v)

/-- `lemma3CounterexampleG` lies in literal $\mathcal{F}_2^3$ with SP-graph `B = CG(G, Γ₁)` having
`δ(B) = 2` and `B ∈ H_2^3`, and `L_SCC(G) = 2` with `CG(B, Γ₁)` non-SP (degree sequence
`(1,1,1,2,2,3)`), matching none of the chains (a)--(w) in literal Lemma 3
(`Singleton_Coalition_15_April_2023.tex:942-972`). -/
theorem lemma3_literal_counterexample_h_to_u :
    IsInF23 lemma3CounterexampleG ∧
    IsSingletonPartitionGraph lemma3CounterexampleG ∧
    graphMinDegree lemma3CounterexampleG = 2 ∧
    (∀ u : Fin 6, ¬ lemma3CounterexampleG.IsUniversal u) ∧
    IsInH23 (singletonCoalitionGraph lemma3CounterexampleG) ∧
    IsSingletonPartitionGraph (singletonCoalitionGraph lemma3CounterexampleG) ∧
    graphMinDegree (singletonCoalitionGraph lemma3CounterexampleG) = 2 ∧
    ¬ IsSingletonPartitionGraph
      (singletonCoalitionGraph (singletonCoalitionGraph lemma3CounterexampleG)) ∧
    sccLength lemma3CounterexampleG = 2 := by
  have hF23 : IsInF23 lemma3CounterexampleG := by
    rw [isInF23_def]
    refine ⟨5, 0, 1, {4}, {2}, {3}, ∅, {2, 3, 4}, ⟨4, rfl⟩, ⟨3, rfl⟩, ?_⟩
    rw [isInF23Core_def]
    refine ⟨by decide, by decide, by decide, by simp, by simp, by simp, by simp, by simp,
      by simp, ?_, ?_, ?_, by simp, ⟨2, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by decide⟩
    · rw [Set.disjoint_left]; intro v hv1 hv2; fin_cases v <;> simp at hv1 hv2
    · ext v; fin_cases v <;> simp
    · intro v hv; fin_cases v <;> simp at hv ⊢
    · ext v; fin_cases v <;> simp [lemma3CounterexampleG, pairNatAdj_iff]
    · intro u hu v hv hne; fin_cases u <;> fin_cases v <;>
        simp [lemma3CounterexampleG, pairNatAdj_iff] at hu hv hne ⊢
    · intro w hw u hu hne; fin_cases w <;> fin_cases u <;>
        simp [lemma3CounterexampleG, pairNatAdj_iff] at hw hu hne ⊢
    · intro u hu; fin_cases u <;> simp [lemma3CounterexampleG, pairNatAdj_iff] at hu ⊢
    · intro u hu; fin_cases u <;> simp [lemma3CounterexampleG, pairNatAdj_iff] at hu ⊢
    · intro u hu; fin_cases u <;> simp [lemma3CounterexampleG, pairNatAdj_iff] at hu ⊢
    · intro u hu; fin_cases u <;> simp [lemma3CounterexampleG, pairNatAdj_iff] at hu ⊢
    · intro r hr; fin_cases r <;> simp [lemma3CounterexampleG, pairNatAdj_iff] at hr ⊢
    · left; refine ⟨by decide, ?_, ?_⟩ <;>
        (intro u hu v hv hne; fin_cases u <;> fin_cases v <;> simp at hu hv hne)
    · rw [graphMinDegree_eq]
      refine le_antisymm ((lemma3CounterexampleG.minDegree_le_degree 5).trans (by decide))
        (le_minDegree_of_forall_le_degree _ 2 fun v ↦ by fin_cases v <;> decide)
  have hspG : IsSingletonPartitionGraph lemma3CounterexampleG := by decide
  have hspB : IsSingletonPartitionGraph (singletonCoalitionGraph lemma3CounterexampleG) := by decide
  have hnspC : ¬ IsSingletonPartitionGraph
      (singletonCoalitionGraph (singletonCoalitionGraph lemma3CounterexampleG)) := by decide
  have hmax : IsMaxFiniteSCChain lemma3CounterexampleG 2 := by
    rw [isMaxFiniteSCChain_def]
    refine ⟨fun i hi ↦ ?_, by simpa only [iterSingletonCoalitionGraph_succ,
      iterSingletonCoalitionGraph_zero] using hnspC⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hspG
    · exact hspB
  have hmdG : graphMinDegree lemma3CounterexampleG = 2 := by
    rw [graphMinDegree_eq]
    refine le_antisymm ((lemma3CounterexampleG.minDegree_le_degree 5).trans (by decide))
      (le_minDegree_of_forall_le_degree _ 2 fun v ↦ by fin_cases v <;> decide)
  have hmdB : graphMinDegree (singletonCoalitionGraph lemma3CounterexampleG) = 2 := by
    rw [graphMinDegree_eq]
    refine le_antisymm
      (((singletonCoalitionGraph lemma3CounterexampleG).minDegree_le_degree 3).trans (by decide))
      (le_minDegree_of_forall_le_degree _ 2 fun v ↦ by fin_cases v <;> decide)
  exact ⟨hF23, hspG, hmdG, by decide,
    hF23.isInF23Repaired.isSingletonPartitionGraph_and_isInH23.2, hspB, hmdB, hnspC,
    sccLength_eq_of_isMaxFiniteSCChain hmax⟩

/-- Explicit 6-vertex graph `G` in literal $\mathcal{F}_2^3$ with $B = \mathrm{CG}(G, \Gamma_1)
\cong (K_1 \cup K_2) + \overline{K}_3$, whose third chain graph is
`K_1 ∪ (K_2 + \overline{K}_3)` (having 7 edges) rather than `K_1 ∪ K_{2,3}` (having 6 edges),
refuting the terminal graph in literal Lemma 3 part (w)
(`Singleton_Coalition_15_April_2023.tex:970`). -/
def lemma3wCounterexampleG : SimpleGraph (Fin 6) where
  Adj u v :=
    pairNatAdj 0 1 u v ∨ pairNatAdj 0 2 u v ∨ pairNatAdj 1 2 u v ∨
    pairNatAdj 1 3 u v ∨ pairNatAdj 1 4 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 2 5 u v ∨
    pairNatAdj 3 4 u v ∨ pairNatAdj 3 5 u v ∨ pairNatAdj 4 5 u v
  symm := ⟨fun _ _ h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp pairNatAdj_symm pairNatAdj_symm⟩
  loopless := ⟨fun _ h ↦ by simp only [pairNatAdj_iff] at h; omega⟩

@[simp, grind =]
lemma lemma3wCounterexampleG_adj_iff (u v : Fin 6) :
    lemma3wCounterexampleG.Adj u v ↔
      pairNatAdj 0 1 u v ∨ pairNatAdj 0 2 u v ∨ pairNatAdj 1 2 u v ∨
      pairNatAdj 1 3 u v ∨ pairNatAdj 1 4 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 2 5 u v ∨
      pairNatAdj 3 4 u v ∨ pairNatAdj 3 5 u v ∨ pairNatAdj 4 5 u v := Iff.rfl

instance instDecidableRelLemma3wCounterexampleGAdj : DecidableRel lemma3wCounterexampleG.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (pairNatAdj 0 1 u v ∨ pairNatAdj 0 2 u v ∨ pairNatAdj 1 2 u v ∨
      pairNatAdj 1 3 u v ∨ pairNatAdj 1 4 u v ∨ pairNatAdj 2 4 u v ∨ pairNatAdj 2 5 u v ∨
      pairNatAdj 3 4 u v ∨ pairNatAdj 3 5 u v ∨ pairNatAdj 4 5 u v)

private lemma lemma3w_isInF23 : IsInF23 lemma3wCounterexampleG := by
  rw [isInF23_def]
  refine ⟨0, 1, 2, {3}, {4}, {5}, ∅, {3, 4, 5}, ⟨3, rfl⟩, ⟨5, rfl⟩, ?_⟩
  rw [isInF23Core_def]
  refine ⟨by decide, by decide, by decide, by simp, by simp, by simp, by simp, by simp,
    by simp, ?_, ?_, ?_, by simp, ⟨3, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, by decide⟩
  · rw [Set.disjoint_left]; intro v hv1 hv2; fin_cases v <;> simp at hv1 hv2
  · ext v; fin_cases v <;> simp
  · intro v hv; fin_cases v <;> simp at hv ⊢
  · ext v; fin_cases v <;> simp [lemma3wCounterexampleG, pairNatAdj_iff]
  · intro u hu v hv hne; fin_cases u <;> fin_cases v <;>
      simp [lemma3wCounterexampleG, pairNatAdj_iff] at hu hv hne ⊢
  · intro w hw u hu hne; fin_cases w <;> fin_cases u <;>
      simp [lemma3wCounterexampleG, pairNatAdj_iff] at hw hu hne ⊢
  · intro u hu; fin_cases u <;> simp [lemma3wCounterexampleG, pairNatAdj_iff] at hu ⊢
  · intro u hu; fin_cases u <;> simp [lemma3wCounterexampleG, pairNatAdj_iff] at hu ⊢
  · intro u hu; fin_cases u <;> simp [lemma3wCounterexampleG, pairNatAdj_iff] at hu ⊢
  · intro u hu; fin_cases u <;> simp [lemma3wCounterexampleG, pairNatAdj_iff] at hu ⊢
  · intro r hr; fin_cases r <;> simp [lemma3wCounterexampleG, pairNatAdj_iff] at hr ⊢
  · right; refine ⟨by decide, ?_, ?_⟩
    · intro l hl; left; intro l' hl' hne; fin_cases l <;> fin_cases l' <;> simp at hl hl' hne
    · intro r₂ hr₂; right; intro r₂' hr₂' hne; fin_cases r₂ <;> fin_cases r₂' <;>
        simp at hr₂ hr₂' hne
  · rw [graphMinDegree_eq]
    refine le_antisymm ((lemma3wCounterexampleG.minDegree_le_degree 0).trans (by decide))
      (le_minDegree_of_forall_le_degree _ 2 fun v ↦ by fin_cases v <;> decide)

private def lemma3wCgIso :
    singletonCoalitionGraph lemma3wCounterexampleG ≃g
      (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
        (⊥ : SimpleGraph (Fin 3))) where
  toFun := fun | 0 => .inl (.inl 0) | 1 => .inl (.inr 0) | 2 => .inl (.inr 1)
               | 3 => .inr 0 | 4 => .inr 1 | 5 => .inr 2
  invFun := fun | .inl (.inl _) => 0 | .inl (.inr 0) => 1 | .inl (.inr 1) => 2
                | .inr 0 => 3 | .inr 1 => 4 | .inr 2 => 5
  left_inv := fun i ↦ by fin_cases i <;> rfl
  right_inv := by
    rintro ((a | i) | j)
    · simp [Subsingleton.elim a 0]
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide

/-- `lemma3wCounterexampleG` lies in literal $\mathcal{F}_2^3$ with
`B ≃g (K_1 ∪ K_2) + \overline{K}_3`, yet `iterSingletonCoalitionGraph G 3` is isomorphic to
`K_1 ∪ (K_2 + \overline{K}_3)` and NOT isomorphic to `K_1 ∪ K_{2,3}` (since
`K_2 + \overline{K}_3` has a triangle whereas `K_{2,3}` is bipartite / triangle-free). -/
theorem lemma3_literal_counterexample_w :
    IsInF23 lemma3wCounterexampleG ∧
    HasMaxSCChain3 lemma3wCounterexampleG
      (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join (⊥ : SimpleGraph (Fin 3)))
      ((pathGraph 3).join (⊥ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 1)) ⊕g
        ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3)))) ∧
    IsEmpty (iterSingletonCoalitionGraph lemma3wCounterexampleG 3 ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 2) (Fin 3))) := by
  have hspG : IsSingletonPartitionGraph lemma3wCounterexampleG :=
    lemma3w_isInF23.isInF23Repaired.isSingletonPartitionGraph_and_isInH23.1
  obtain ⟨hsp1, hsp2, ⟨e2⟩, ⟨e3⟩, hnsp3⟩ := k1SumK2JoinBot_chain_props (k := 3) (by omega)
  have hch := hasMaxSCChain3_of_iso hspG hsp1 hsp2 lemma3wCgIso e2 e3 hnsp3
  have hno_tri : ∀ x y z : Fin 1 ⊕ (Fin 2 ⊕ Fin 3),
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 2) (Fin 3)).Adj x y →
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 2) (Fin 3)).Adj y z →
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 2) (Fin 3)).Adj x z → False := by
    rintro (_ | (_ | _)) (_ | (_ | _)) (_ | (_ | _)) h12 h23 h13 <;>
      simp [completeBipartiteGraph] at h12 h23 h13
  refine ⟨lemma3w_isInF23, hch, ⟨fun f ↦ ?_⟩⟩
  rw [hasMaxSCChain3_def] at hch
  obtain ⟨e3'⟩ := hch.2.2.2
  let g : (((⊥ : SimpleGraph (Fin 1)) ⊕g
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3)))) ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 2) (Fin 3))) := e3'.symm.trans f
  exact hno_tri (g (.inr (.inl 0))) (g (.inr (.inl 1))) (g (.inr (.inr 0)))
    (g.map_adj_iff.mpr (by simp)) (g.map_adj_iff.mpr (by simp)) (g.map_adj_iff.mpr (by simp))

end Lemma3Counterexamples

/-! ### 2. Main Theorem -/

section MainTheorem

variable {V : Type*}

/-- **Theorem**: If $G$ is an SP-graph with $\delta(G) = 2$ and no full
vertex, then $L_{\mathrm{SCC}}(G) = \infty$ or $L_{\mathrm{SCC}}(G) \le 5$. -/
theorem sccLength_eq_top_or_le_five_of_minDegree_two_no_universal [Fintype V] {G : SimpleGraph V}
    (hspG : IsSingletonPartitionGraph G) (hmdG : graphMinDegree G = 2)
    (hnuG : ∀ u : V, ¬ G.IsUniversal u) :
    sccLength G = ⊤ ∨ sccLength G ≤ 5 := by
  let B := singletonCoalitionGraph G
  by_cases hspB : IsSingletonPartitionGraph B
  · have hH2 : IsInH2 B :=
      (isSingletonPartitionGraph_and_isInH2_of_isInF2Repaired
        (isInF2Repaired_of_minDegree_two hspG hmdG hnuG)).2
    rw [isInH2_def] at hH2
    rcases hH2 with hH21 | hH22 | hH23
    · rcases scChain_of_isInH21 hspG hspB hH21 with h | h | h | h <;>
        exact Or.inr (by rw [h.sccLength_eq]; decide)
    · rcases scChain_of_isInH22 hspG hspB hH22 with
        ⟨_, _, h⟩ | h | ⟨_, h⟩ | h | h | h | h | h | h | h <;>
        exact Or.inr (by rw [h.sccLength_eq]; decide)
    · rcases scChain_of_isInH23 hspG hmdG hnuG hspB hH23 with
        ⟨_, _, h⟩ | h | ⟨_, h⟩ | h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · by_cases hiso : Nonempty (G ≃g cycleGraph 5)
        · exact Or.inr (by rw [h.sccLength_eq_zero_of_iso hiso]; decide)
        · exact Or.inl (h.sccLength_eq_top_of_not_iso (not_nonempty_iff.mp hiso))
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
      · by_cases hiso :
            Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin (Fintype.card V - 3)))
        · exact Or.inr (by rw [h.sccLength_eq_zero_of_iso hiso]; decide)
        · exact Or.inl (h.sccLength_eq_top_of_not_iso (not_nonempty_iff.mp hiso))
      · exact Or.inr (by rw [h.sccLength_eq]; decide)
  · have hmax : IsMaxFiniteSCChain G 1 := by
      rw [isMaxFiniteSCChain_def]
      refine ⟨fun i hi ↦ ?_, by simpa only [iterSingletonCoalitionGraph_succ,
        iterSingletonCoalitionGraph_zero] using hspB⟩
      obtain rfl : i = 0 := by omega
      exact hspG
    exact Or.inr (by rw [sccLength_eq_of_isMaxFiniteSCChain hmax]; decide)

end MainTheorem

/-! ### 3. Section 1 Introductory Examples ($C_4$, $C_5$, $P_3$) and Non-Vacuity Witnesses -/

section IntroExamples

/-- The 4-cycle has maximal SC-chain $C_4 \to K_4 \to \overline{K}_4$ of length `2`. -/
theorem hasMaxSCChain2_cycleGraph_four :
    HasMaxSCChain2 (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) := by
  obtain ⟨e1⟩ := singletonCoalitionGraph_cycleGraph_four_iso
  obtain ⟨e2⟩ := singletonCoalitionGraph_top_fin_four_iso
  exact hasMaxSCChain2_of_iso (by decide) (by decide) e1 e2
    not_isSingletonPartitionGraph_bot_fin_four

/-- The 4-cycle satisfies $L_{\mathrm{SCC}}(C_4) = 2$. -/
theorem sccLength_cycleGraph_four : sccLength (cycleGraph 4) = 2 :=
  hasMaxSCChain2_cycleGraph_four.sccLength_eq

/-- The 5-cycle has infinite constant SC-chain $C_5 \to C_5 \to C_5 \to \cdots$. -/
theorem hasInfiniteConstSCChain_cycleGraph_five :
    HasInfiniteConstSCChain (cycleGraph 5) (cycleGraph 5) := by
  obtain ⟨hsp, ⟨efix⟩⟩ := cycleGraph_five_chain_props
  exact hasInfiniteConstSCChain_of_fixed hsp hsp efix efix

/-- The 5-cycle satisfies $L_{\mathrm{SCC}}(C_5) = 0$ (all graphs in its infinite SC-chain are
isomorphic to $C_5$). -/
theorem sccLength_cycleGraph_five : sccLength (cycleGraph 5) = 0 :=
  hasInfiniteConstSCChain_cycleGraph_five.sccLength_eq_zero_of_iso ⟨Iso.refl⟩

/-- The 3-path has infinite alternating SC-chain
$P_3 \to K_1 \cup K_2 \to P_3 \to K_1 \cup K_2 \to \cdots$ of period `2`. -/
theorem hasInfiniteAltSCChain_pathGraph_three :
    HasInfiniteAltSCChain (pathGraph 3) (pathGraph 3)
      ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  have e01 : singletonCoalitionGraph (pathGraph 3) ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
    { toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
      invFun := fun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (a | i)
        · simp [Subsingleton.elim a 0]
        · fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }
  have e10 : singletonCoalitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) ≃g
      pathGraph 3 :=
    { toFun := fun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2
      invFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
      left_inv := by
        rintro (a | i)
        · simp [Subsingleton.elim a 0]
        · fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        rcases u with a | i <;> rcases v with b | j
        · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0; decide
        · obtain rfl := Subsingleton.elim a 0; fin_cases j <;> decide
        · obtain rfl := Subsingleton.elim b 0; fin_cases i <;> decide
        · fin_cases i <;> fin_cases j <;> decide }
  exact hasInfiniteAltSCChain_of_period_two Iso.refl (by decide) (by decide) e01 e10

/-- The 3-path satisfies $L_{\mathrm{SCC}}(P_3) = \infty$ (showing infinite alternating SC-chains
exist). -/
theorem sccLength_pathGraph_three : sccLength (pathGraph 3) = ⊤ := by
  refine hasInfiniteAltSCChain_pathGraph_three.sccLength_eq_top ⟨fun e ↦ ?_⟩
  generalize hu : e.symm (.inl 0) = u
  have h1 : (pathGraph 3).Adj u (if u.1 = 1 then 0 else 1) := by
    fin_cases u <;> decide
  have hadj := e.map_adj_iff.mpr h1
  change (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))).Adj
    (e u) (e (if u.1 = 1 then 0 else 1)) at hadj
  have heu : e u = .inl 0 := by rw [← hu, e.apply_symm_apply]
  rw [heu] at hadj
  cases h' : e (if u.1 = 1 then 0 else 1) <;> simp [h'] at hadj

/-- Intended-domain non-vacuity witness for
`sccLength_eq_top_or_le_five_of_minDegree_two_no_universal`: `K_3 ∪ K_3` (`twoTrianglesDisjoint`)
satisfies all hypotheses and realizes `L_SCC(G) = ⊤`
(since `CG(K_3 ∪ K_3, Γ₁) ≃g K_{3,3} ≄ K_3 ∪ K_3`). -/
theorem nonvacuity_minDegree_two_infinite :
    IsSingletonPartitionGraph twoTrianglesDisjoint ∧
    graphMinDegree twoTrianglesDisjoint = 2 ∧
    (∀ u : Fin 3 ⊕ Fin 3, ¬ twoTrianglesDisjoint.IsUniversal u) ∧
    sccLength twoTrianglesDisjoint = ⊤ := by
  have hsp := isSingletonPartitionGraph_twoTrianglesDisjoint
  have hmd := graphMinDegree_twoTrianglesDisjoint
  have hnu := not_isUniversal_twoTrianglesDisjoint
  have htd_eq : twoTrianglesDisjoint = ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) :=
    rfl
  have e1 : singletonCoalitionGraph twoTrianglesDisjoint ≃g
      completeBipartiteGraph (Fin 3) (Fin 3) :=
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (a | b) <;> rfl
      right_inv := by rintro (a | b) <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        have hcoal_lr : ∀ (a b : Fin 3),
            twoTrianglesDisjoint.IsCoalition ({.inl a} : Set _) ({.inr b} : Set _) := fun a b ↦
          isCoalition_singleton_of_forall' (by simp) (hnu (.inl a)) (hnu (.inr b)) fun w ↦ by
            rcases w with c | d
            · exact if hca : c = a then Or.inl (by simp [hca])
                else Or.inr (Or.inl (by rw [htd_eq]; simp [Ne.symm hca]))
            · exact if hdb : d = b then Or.inr (Or.inr (Or.inl (by simp [hdb])))
                else Or.inr (Or.inr (Or.inr (by rw [htd_eq]; simp [Ne.symm hdb])))
        rcases u with a | b <;> rcases v with a' | b'
        · simp only [Equiv.coe_fn_mk, singletonCoalitionGraph_adj_iff]
          refine ⟨fun h ↦ by simp at h, fun hc ↦ ?_⟩
          exact (not_isCoalition_singleton_of_witness' (w := .inr 0) (by simp) (by simp)
            (by rw [htd_eq]; simp) (by rw [htd_eq]; simp) hc).elim
        · exact ⟨fun _ ↦ hcoal_lr a b', fun _ ↦ by simp⟩
        · exact ⟨fun _ ↦ (hcoal_lr a' b).symm, fun _ ↦ by simp⟩
        · simp only [Equiv.coe_fn_mk, singletonCoalitionGraph_adj_iff]
          refine ⟨fun h ↦ by simp at h, fun hc ↦ ?_⟩
          exact (not_isCoalition_singleton_of_witness' (w := .inl 0) (by simp) (by simp)
            (by rw [htd_eq]; simp) (by rw [htd_eq]; simp) hc).elim }
  obtain ⟨hspK, ⟨efix⟩⟩ := completeBipartiteGraph_three_chain_props (k := 3) (by omega)
  have hch := hasInfiniteConstSCChain_of_fixed hsp hspK e1 efix
  refine ⟨hsp, hmd, hnu, hch.sccLength_eq_top_of_not_iso ⟨fun f ↦ ?_⟩⟩
  have h01 := f.map_adj_iff.mpr
    (show twoTrianglesDisjoint.Adj (.inl 0) (.inl 1) by rw [htd_eq]; simp)
  have h12 := f.map_adj_iff.mpr
    (show twoTrianglesDisjoint.Adj (.inl 1) (.inl 2) by rw [htd_eq]; simp)
  have h02 := f.map_adj_iff.mpr
    (show twoTrianglesDisjoint.Adj (.inl 0) (.inl 2) by rw [htd_eq]; simp)
  cases ha : f (.inl 0) <;> cases hb : f (.inl 1) <;> cases hc : f (.inl 2) <;>
    simp_all [completeBipartiteGraph]

end IntroExamples

end Papers.arxiv_2304_07606
