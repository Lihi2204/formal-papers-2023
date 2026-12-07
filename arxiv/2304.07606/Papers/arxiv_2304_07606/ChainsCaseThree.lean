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

public import Papers.arxiv_2304_07606.ChainsCaseTwo

import Mathlib.Tactic.FinCases

/-!
# Minimum Degree Two Chains: The Family $\mathcal{H}_2^3$ (Repaired Lemma 3)

Formalization of repaired Lemma 3 (`Singleton_Coalition_15_April_2023.tex:942-993`;
classification of singleton coalition graph chains when $\delta(G) = 2$, $G$ has no full vertex,
and $\mathrm{CG}(G, \Gamma_1) \in \mathcal{H}_2^3$ is an SP-graph) for "Singleton Coalition Graph
Chains" by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan (`arXiv:2304.07606v1`),
proved under standard Lean axioms.

## Main declarations

- **Concrete chains for $C_5$, $K_{3, n-3}$, and $(K_1 \cup K_2) + \overline{K}_{n-3}$**:
  `cycleGraph_five_chain_props`, `completeBipartiteGraph_three_chain_props`,
  `not_isSingletonPartitionGraph_k1_sum_k2_join_bot`, `k1SumK2JoinBot_chain_props`.
- **Repaired Lemma 3**: `scChain_of_isInH23`.

## Source correspondence

Corresponds to Subsection 4.3, Lemma 3 (lines 942--993) of `arXiv:2304.07606v1`
(`Singleton_Coalition_15_April_2023.tex`). Main Theorem 12 (lines 998--1001), counterexamples to
literal Lemma 3 parts (f), (h)--(u), and (w), and Section 1 introductory examples
($C_4$, $C_5$, $P_3$) live in `Papers.arxiv_2304_07606.ChainsMinDegreeTwo`.

## Formalization Notes addressed

1. **Lemma 3 part (f)** (`Singleton_Coalition_15_April_2023.tex:951,986`):
   $\mathrm{CG}(K_{2,3}, \Gamma_1) \cong K_2 + \overline{K}_3$ (not $\overline{K}_2 + K_3$) is
   not an SP-graph.
2. **Lemma 3 parts (h)--(u)** (`Singleton_Coalition_15_April_2023.tex:954-968,988-990`): When
   $\delta(B) = 2$, $|W'| \ge 3$, and $X' = \emptyset$, $\mathrm{CG}(B, \Gamma_1)$ is never an
   SP-graph (`h23_deg_two_large_not_sp`), yielding a maximal length-2 chain
   `HasMaxSCChain2 G B (CG(B, Γ₁))`.
3. **Lemma 3 part (w)** (`Singleton_Coalition_15_April_2023.tex:970,992`):
   $\mathrm{CG}(P_3 + \overline{K}_{n-3}, \Gamma_1) \cong K_1 \cup (K_2 + \overline{K}_{n-3})$
   rather than $K_1 \cup K_{2, n-3}$; the terminal graph is still non-SP, so chain length remains
   `3`.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Concrete Chains for $C_5$, $K_{3, n-3}$, and $(K_1 \cup K_2) + \overline{K}_{n-3}$ -/

section CaseH23Chains

variable {V : Type*}

/-- `C_5` is an SP-graph isomorphic to its own singleton coalition graph. -/
lemma cycleGraph_five_chain_props :
    IsSingletonPartitionGraph (cycleGraph 5) ∧
    Nonempty (singletonCoalitionGraph (cycleGraph 5) ≃g cycleGraph 5) := by
  refine ⟨by decide, ⟨{
    toFun := fun | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3
    invFun := fun | 0 => 0 | 2 => 1 | 4 => 2 | 1 => 3 | 3 => 4
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩⟩

/-- For every `k ≥ 3`, `K_{3, k}` is an SP-graph isomorphic to its own SC-graph. -/
lemma completeBipartiteGraph_three_chain_props {k : ℕ} (hk : 3 ≤ k) :
    IsSingletonPartitionGraph (completeBipartiteGraph (Fin 3) (Fin k)) ∧
    Nonempty (singletonCoalitionGraph (completeBipartiteGraph (Fin 3) (Fin k)) ≃g
      completeBipartiteGraph (Fin 3) (Fin k)) := by
  let G := completeBipartiteGraph (Fin 3) (Fin k)
  have hnu : ∀ u : Fin 3 ⊕ Fin k, ¬ G.IsUniversal u := by
    intro u hu
    rcases u with i | j
    · let i' : Fin 3 := if i.1 = 0 then 1 else 0
      have hne : (Sum.inl i : Fin 3 ⊕ Fin k) ≠ Sum.inl i' := by
        intro h; have hi := congrArg Fin.val (Sum.inl.inj h)
        by_cases h0 : i.1 = 0 <;> simp [i', h0] at hi
      have hadj := hu hne; simp [G] at hadj
    · let j' : Fin k := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : (Sum.inr j : Fin 3 ⊕ Fin k) ≠ Sum.inr j' := by
        intro h; have hj := congrArg Fin.val (Sum.inr.inj h)
        by_cases h0 : j.1 = 0 <;> simp [j', h0] at hj
      have hadj := hu hne; simp [G] at hadj
  have hcoal_iff : ∀ u v : Fin 3 ⊕ Fin k,
      G.Adj u v ↔ G.IsCoalition ({u} : Set _) ({v} : Set _) := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · refine ⟨fun h ↦ by simp [G] at h, fun hc ↦ ?_⟩
      let i'' : Fin 3 :=
        if i.1 ≠ 0 ∧ i'.1 ≠ 0 then 0 else if i.1 ≠ 1 ∧ i'.1 ≠ 1 then 1 else 2
      have hi'' : i''.1 ≠ i.1 ∧ i''.1 ≠ i'.1 := by
        fin_cases i <;> fin_cases i' <;> simp [i'']
      exact (not_isCoalition_singleton_of_witness'
        (fun h ↦ hi''.1 (congrArg Fin.val (Sum.inl.inj h)))
        (fun h ↦ hi''.2 (congrArg Fin.val (Sum.inl.inj h)))
        (by simp [G]) (by simp [G]) hc).elim
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp [G]⟩
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with a | b
      · exact Or.inr (Or.inr (Or.inr (by simp [G])))
      · exact Or.inr (Or.inl (by simp [G]))
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp [G]⟩
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with a | b
      · exact Or.inr (Or.inl (by simp [G]))
      · exact Or.inr (Or.inr (Or.inr (by simp [G])))
    · refine ⟨fun h ↦ by simp [G] at h, fun hc ↦ ?_⟩
      let j'' : Fin k :=
        if j.1 ≠ 0 ∧ j'.1 ≠ 0 then ⟨0, by omega⟩
        else if j.1 ≠ 1 ∧ j'.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hj'' : j''.1 ≠ j.1 ∧ j''.1 ≠ j'.1 := by
        by_cases h0 : j.1 ≠ 0 ∧ j'.1 ≠ 0
        · simp [j'', h0]; omega
        · by_cases h1 : j.1 ≠ 1 ∧ j'.1 ≠ 1
          · simp [j'', h0, h1]; omega
          · simp [j'', h0, h1]; omega
      exact (not_isCoalition_singleton_of_witness'
        (fun h ↦ hj''.1 (congrArg Fin.val (Sum.inr.inj h)))
        (fun h ↦ hj''.2 (congrArg Fin.val (Sum.inr.inj h)))
        (by simp [G]) (by simp [G]) hc).elim
  refine ⟨(isSingletonPartitionGraph_iff_forall G).mpr fun u ↦ ?_,
    ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} ↦ hcoal_iff u v }⟩⟩
  rcases u with i | j
  · exact Or.inr ⟨.inr ⟨0, by omega⟩, (hcoal_iff _ _).mp (by simp [G])⟩
  · exact Or.inr ⟨.inl 0, (hcoal_iff _ _).mp (by simp [G])⟩

/-- `K_1 ∪ (K_2 + \overline{K}_k)` is not an SP-graph for `k ≥ 3`. -/
lemma not_isSingletonPartitionGraph_k1_sum_k2_join_bot {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin k)))) := by
  intro hsp
  let G := (⊥ : SimpleGraph (Fin 1)) ⊕g ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin k)))
  have hmd : graphMinDegree G = 0 := by
    classical
    rw [graphMinDegree_eq, minDegree_eq_zero_iff]
    exact ⟨.inl 0, fun w hadj ↦ by cases w <;> simp [G] at hadj⟩
  obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
  let v₀ : Fin 1 ⊕ (Fin 2 ⊕ Fin k) := .inr (.inr ⟨0, by omega⟩)
  let v₁ : Fin 1 ⊕ (Fin 2 ⊕ Fin k) := .inr (.inr ⟨1, by omega⟩)
  have he_inl : e (.inl 0) = .inl 0 := by
    cases h : e (.inl 0) with
    | inl a => exact congrArg Sum.inl (Subsingleton.elim a 0)
    | inr i =>
      exfalso
      have hcard : 2 ≤ Fintype.card (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) - 1 := by simp
      let j : Fin (Fintype.card (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) - 1) :=
        if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        intro heq; have hj := congrArg Fin.val heq
        by_cases h0 : i.1 = 0 <;> simp [j, h0] at hj
      have hadj := e.symm.map_adj_iff.mpr (show ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph _)).Adj (e (.inl 0)) (.inr j) by rw [h]; simp [hij])
      rw [e.symm_apply_apply] at hadj
      cases h' : e.symm (.inr j) <;> simp [G, h'] at hadj
  have hne : ∀ v : Fin 1 ⊕ (Fin 2 ⊕ Fin k), v ≠ .inl 0 → ∃ i, e v = .inr i := fun v hv ↦ by
    cases h : e v with
    | inl a =>
      exact absurd (e.injective ((h.trans (congrArg Sum.inl (Subsingleton.elim a 0))).trans
        he_inl.symm)) hv
    | inr i => exact ⟨i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hne v₀ (by simp [v₀])
  obtain ⟨i₁, hi₁⟩ := hne v₁ (by simp [v₁])
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have : v₀ = v₁ := e.injective (by rw [hi₀, hi₁, h]); simp [v₀, v₁, Fin.ext_iff] at this
  have hadj : G.Adj v₀ v₁ := e.map_adj_iff.mp (by rw [hi₀, hi₁]; simp [hi01])
  simp [G, v₀, v₁] at hadj

/-- For every `k ≥ 3`, `(K_1 ∪ K_2) + \overline{K}_k` has the maximal length-3 chain
`(K_1 ∪ K_2) + \overline{K}_k → P_3 + \overline{K}_k → K_1 ∪ (K_2 + \overline{K}_k)`. -/
lemma k1SumK2JoinBot_chain_props {k : ℕ} (hk : 3 ≤ k) :
    let H₁ := ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
      (⊥ : SimpleGraph (Fin k))
    let H₂ := (pathGraph 3).join (⊥ : SimpleGraph (Fin k))
    let H₃ := (⊥ : SimpleGraph (Fin 1)) ⊕g
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin k)))
    IsSingletonPartitionGraph H₁ ∧ IsSingletonPartitionGraph H₂ ∧
    Nonempty (singletonCoalitionGraph H₁ ≃g H₂) ∧
    Nonempty (singletonCoalitionGraph H₂ ≃g H₃) ∧
    ¬ IsSingletonPartitionGraph H₃ := by
  dsimp only
  let H₁ := ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
    (⊥ : SimpleGraph (Fin k))
  let H₂ := (pathGraph 3).join (⊥ : SimpleGraph (Fin k))
  let H₃ := (⊥ : SimpleGraph (Fin 1)) ⊕g
    ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin k)))
  have hnu1 : ∀ u : (Fin 1 ⊕ Fin 2) ⊕ Fin k, ¬ H₁.IsUniversal u := by
    intro u hu
    rcases u with (a | i) | j
    · exact by simpa [H₁] using hu (show Sum.inl (Sum.inl a) ≠ Sum.inl (Sum.inr 0) by simp)
    · exact by simpa [H₁] using hu (show Sum.inl (Sum.inr i) ≠ Sum.inl (Sum.inl 0) by simp)
    · let j' : Fin k := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : (Sum.inr j : (Fin 1 ⊕ Fin 2) ⊕ Fin k) ≠ Sum.inr j' := by
        intro h; have hj := congrArg Fin.val (Sum.inr.inj h)
        by_cases h0 : j.1 = 0 <;> simp [j', h0] at hj
      exact by simpa [H₁] using hu hne
  let e1Equiv : ((Fin 1 ⊕ Fin 2) ⊕ Fin k) ≃ (Fin 3 ⊕ Fin k) :=
    { toFun := fun | .inl (.inl _) => .inl 1 | .inl (.inr 0) => .inl 0
                   | .inl (.inr 1) => .inl 2 | .inr j => .inr j
      invFun := fun | .inl 0 => .inl (.inr 0) | .inl 1 => .inl (.inl 0)
                    | .inl 2 => .inl (.inr 1) | .inr j => .inr j
      left_inv := by
        rintro ((a | i) | j)
        · simp [Subsingleton.elim a 0]
        · fin_cases i <;> rfl
        · rfl
      right_inv := by
        rintro (i | j)
        · fin_cases i <;> rfl
        · rfl }
  have hmap1 : ∀ u v : (Fin 1 ⊕ Fin 2) ⊕ Fin k,
      H₂.Adj (e1Equiv u) (e1Equiv v) ↔ H₁.IsCoalition ({u} : Set _) ({v} : Set _) := by
    have hcoal_inl0_inr : ∀ i : Fin 2,
        H₁.IsCoalition ({Sum.inl (Sum.inl 0)} : Set _) ({Sum.inl (Sum.inr i)} : Set _) := fun i ↦
      isCoalition_singleton_of_forall' (by simp) (hnu1 _) (hnu1 _) fun w ↦ by
        rcases w with (a | i') | j
        · exact Or.inl (by simp [Subsingleton.elim a 0])
        · by_cases hi : i' = i
          · exact Or.inr (Or.inr (Or.inl (by simp [hi])))
          · exact Or.inr (Or.inr (Or.inr (by simp [H₁, Ne.symm hi])))
        · exact Or.inr (Or.inl (by simp [H₁]))
    have hcoal_left_right : ∀ a : Fin 1 ⊕ Fin 2, ∀ j : Fin k,
        H₁.IsCoalition ({Sum.inl a} : Set _) ({Sum.inr j} : Set _) := fun a j ↦
      isCoalition_singleton_of_forall' (by simp) (hnu1 _) (hnu1 _) fun w ↦ by
        rcases w with a' | j'
        · exact Or.inr (Or.inr (Or.inr (by simp [H₁])))
        · exact Or.inr (Or.inl (by simp [H₁]))
    intro u v
    rcases u with (a | i) | j <;> rcases v with (b | i') | j'
    · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0
      exact ⟨fun h ↦ by simp [H₂, e1Equiv] at h,
        fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
    · obtain rfl := Subsingleton.elim a 0
      fin_cases i' <;>
        exact ⟨fun _ ↦ hcoal_inl0_inr _, fun _ ↦ by simp [H₂, e1Equiv, pathGraph_adj]⟩
    · obtain rfl := Subsingleton.elim a 0
      exact ⟨fun _ ↦ hcoal_left_right _ _, fun _ ↦ by simp [H₂, e1Equiv]⟩
    · obtain rfl := Subsingleton.elim b 0
      fin_cases i <;>
        exact ⟨fun _ ↦ (hcoal_inl0_inr _).symm, fun _ ↦ by simp [H₂, e1Equiv, pathGraph_adj]⟩
    · fin_cases i <;> fin_cases i'
      · exact ⟨fun h ↦ by simp [H₂, e1Equiv] at h,
          fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
      · exact ⟨fun h ↦ by simp [H₂, e1Equiv, pathGraph_adj] at h,
          fun hc ↦ (not_isCoalition_singleton_of_witness' (w := Sum.inl (Sum.inl 0))
            (by simp) (by simp) (by simp [H₁]) (by simp [H₁]) hc).elim⟩
      · exact ⟨fun h ↦ by simp [H₂, e1Equiv, pathGraph_adj] at h,
          fun hc ↦ (not_isCoalition_singleton_of_witness' (w := Sum.inl (Sum.inl 0))
            (by simp) (by simp) (by simp [H₁]) (by simp [H₁]) hc).elim⟩
      · exact ⟨fun h ↦ by simp [H₂, e1Equiv] at h,
          fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
    · exact ⟨fun _ ↦ hcoal_left_right _ _, fun _ ↦ by fin_cases i <;> simp [H₂, e1Equiv]⟩
    · obtain rfl := Subsingleton.elim b 0
      exact ⟨fun _ ↦ (hcoal_left_right _ _).symm, fun _ ↦ by simp [H₂, e1Equiv]⟩
    · exact ⟨fun _ ↦ (hcoal_left_right _ _).symm, fun _ ↦ by fin_cases i' <;> simp [H₂, e1Equiv]⟩
    · refine ⟨fun h ↦ by simp [H₂, e1Equiv] at h, fun hc ↦ ?_⟩
      let j'' : Fin k :=
        if j.1 ≠ 0 ∧ j'.1 ≠ 0 then ⟨0, by omega⟩
        else if j.1 ≠ 1 ∧ j'.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hj'' : j''.1 ≠ j.1 ∧ j''.1 ≠ j'.1 := by
        by_cases h0 : j.1 ≠ 0 ∧ j'.1 ≠ 0
        · simp [j'', h0]; omega
        · by_cases h1 : j.1 ≠ 1 ∧ j'.1 ≠ 1
          · simp [j'', h0, h1]; omega
          · simp [j'', h0, h1]; omega
      exact (not_isCoalition_singleton_of_witness'
        (fun h ↦ hj''.1 (congrArg Fin.val (Sum.inr.inj h)))
        (fun h ↦ hj''.2 (congrArg Fin.val (Sum.inr.inj h)))
        (by simp [H₁]) (by simp [H₁]) hc).elim
  have hsp1 : IsSingletonPartitionGraph H₁ :=
    (isSingletonPartitionGraph_iff_forall H₁).mpr fun u ↦ by
      rcases u with a | j
      · exact Or.inr ⟨.inr ⟨0, by omega⟩, (hmap1 _ _).mp (by
          rcases a with a | i <;> [simp [H₂, e1Equiv]; fin_cases i <;> simp [H₂, e1Equiv]])⟩
      · exact Or.inr ⟨.inl (.inl 0), (hmap1 _ _).mp (by simp [H₂, e1Equiv])⟩
  have huniv1 : H₂.IsUniversal (.inl 1) := by
    intro w hne
    rcases w with i | j
    · have hi : i ≠ 1 := fun h ↦ hne (congrArg Sum.inl h.symm)
      fin_cases i
      · simp [H₂, pathGraph_adj]
      · exact (hi rfl).elim
      · simp [H₂, pathGraph_adj]
    · simp [H₂]
  have hnu2_0 : ¬ H₂.IsUniversal (.inl 0) := fun h ↦ by
    have hadj := h (show (Sum.inl 0 : Fin 3 ⊕ Fin k) ≠ Sum.inl 2 by simp)
    simp [H₂, pathGraph_adj] at hadj
  have hnu2_2 : ¬ H₂.IsUniversal (.inl 2) := fun h ↦ by
    have hadj := h (show (Sum.inl 2 : Fin 3 ⊕ Fin k) ≠ Sum.inl 0 by simp)
    simp [H₂, pathGraph_adj] at hadj
  have hnu2_r : ∀ j : Fin k, ¬ H₂.IsUniversal (.inr j) := fun j h ↦ by
    let j' : Fin k := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : (Sum.inr j : Fin 3 ⊕ Fin k) ≠ Sum.inr j' := by
      intro heq; have hj := congrArg Fin.val (Sum.inr.inj heq)
      by_cases h0 : j.1 = 0 <;> simp [j', h0] at hj
    exact by simpa [H₂] using h hne
  let e2Equiv : (Fin 3 ⊕ Fin k) ≃ (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
    { toFun := fun | .inl 1 => .inl 0 | .inl 0 => .inr (.inl 0)
                   | .inl 2 => .inr (.inl 1) | .inr j => .inr (.inr j)
      invFun := fun | .inl _ => .inl 1 | .inr (.inl 0) => .inl 0
                    | .inr (.inl 1) => .inl 2 | .inr (.inr j) => .inr j
      left_inv := by
        rintro (i | j)
        · fin_cases i <;> rfl
        · rfl
      right_inv := by
        rintro (a | (i | j))
        · simp [Subsingleton.elim a 0]
        · fin_cases i <;> rfl
        · rfl }
  have hmap2 : ∀ u v : Fin 3 ⊕ Fin k,
      H₃.Adj (e2Equiv u) (e2Equiv v) ↔ H₂.IsCoalition ({u} : Set _) ({v} : Set _) := by
    have hcoal_02 : H₂.IsCoalition ({Sum.inl 0} : Set _) ({Sum.inl 2} : Set _) :=
      isCoalition_singleton_of_forall' (by simp) hnu2_0 hnu2_2 fun w ↦ by
        rcases w with i | j
        · fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp [H₂, pathGraph_adj]))
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl (by simp [H₂]))
    have hcoal_0r : ∀ j : Fin k, H₂.IsCoalition ({Sum.inl 0} : Set _) ({Sum.inr j} : Set _) :=
      fun j ↦ isCoalition_singleton_of_forall' (by simp) hnu2_0 (hnu2_r j) fun w ↦ by
        rcases w with i | j'
        · exact Or.inr (Or.inr (Or.inr (by simp [H₂])))
        · exact Or.inr (Or.inl (by simp [H₂]))
    have hcoal_2r : ∀ j : Fin k, H₂.IsCoalition ({Sum.inl 2} : Set _) ({Sum.inr j} : Set _) :=
      fun j ↦ isCoalition_singleton_of_forall' (by simp) hnu2_2 (hnu2_r j) fun w ↦ by
        rcases w with i | j'
        · exact Or.inr (Or.inr (Or.inr (by simp [H₂])))
        · exact Or.inr (Or.inl (by simp [H₂]))
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i'
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun _ ↦ hcoal_02, fun _ ↦ by simp [H₃, e2Equiv]⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun _ ↦ hcoal_02.symm, fun _ ↦ by simp [H₃, e2Equiv]⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (Set.disjoint_singleton.mp hc.1 rfl).elim⟩
    · fin_cases i
      · exact ⟨fun _ ↦ hcoal_0r j', fun _ ↦ by simp [H₃, e2Equiv]⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun _ ↦ hcoal_2r j', fun _ ↦ by simp [H₃, e2Equiv]⟩
    · fin_cases i'
      · exact ⟨fun _ ↦ (hcoal_0r j).symm, fun _ ↦ by simp [H₃, e2Equiv]⟩
      · exact ⟨fun h ↦ by simp [H₃, e2Equiv] at h,
          fun hc ↦ (hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal H₂ _).mpr huniv1)).elim⟩
      · exact ⟨fun _ ↦ (hcoal_2r j).symm, fun _ ↦ by simp [H₃, e2Equiv]⟩
    · refine ⟨fun h ↦ by simp [H₃, e2Equiv] at h, fun hc ↦ ?_⟩
      let j'' : Fin k :=
        if j.1 ≠ 0 ∧ j'.1 ≠ 0 then ⟨0, by omega⟩
        else if j.1 ≠ 1 ∧ j'.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hj'' : j''.1 ≠ j.1 ∧ j''.1 ≠ j'.1 := by
        by_cases h0 : j.1 ≠ 0 ∧ j'.1 ≠ 0
        · simp [j'', h0]; omega
        · by_cases h1 : j.1 ≠ 1 ∧ j'.1 ≠ 1
          · simp [j'', h0, h1]; omega
          · simp [j'', h0, h1]; omega
      exact (not_isCoalition_singleton_of_witness'
        (fun h ↦ hj''.1 (congrArg Fin.val (Sum.inr.inj h)))
        (fun h ↦ hj''.2 (congrArg Fin.val (Sum.inr.inj h)))
        (by simp [H₂]) (by simp [H₂]) hc).elim
  have hsp2 : IsSingletonPartitionGraph H₂ :=
    (isSingletonPartitionGraph_iff_forall H₂).mpr fun u ↦ by
      rcases u with i | j
      · fin_cases i
        · exact Or.inr ⟨.inl 2, (hmap2 _ _).mp (by simp [H₃, e2Equiv])⟩
        · exact Or.inl huniv1
        · exact Or.inr ⟨.inl 0, (hmap2 _ _).mp (by simp [H₃, e2Equiv])⟩
      · exact Or.inr ⟨.inl 0, (hmap2 _ _).mp (by simp [H₃, e2Equiv])⟩
  exact ⟨hsp1, hsp2, ⟨⟨e1Equiv, fun {u v} ↦ hmap1 u v⟩⟩, ⟨⟨e2Equiv, fun {u v} ↦ hmap2 u v⟩⟩,
    not_isSingletonPartitionGraph_k1_sum_k2_join_bot hk⟩

end CaseH23Chains

/-! ### 2. Structural Classification for $B \in \mathcal{H}_2^3$ (Repaired Lemma 3) -/

section CaseH23Main

variable {V : Type*}

/-- Every graph `H ∈ H_2^1` has at least two universal vertices (`y'` and `z'`). -/
private lemma isInH21_exists_two_universal {H : SimpleGraph V} (h : IsInH21 H) :
    ∃ u v : V, u ≠ v ∧ H.IsUniversal u ∧ H.IsUniversal v := by
  rw [isInH21_def] at h
  rcases h with ⟨x', y', z', R₁', hxy, hxz, hyz, _, huniv, _, hclq, _, hR⟩
  refine ⟨y', z', hyz, fun w hwy ↦ ?_, fun w hwz ↦ ?_⟩
  · have hm : w ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ w
    rcases hm with (rfl | rfl | rfl) | hr
    · exact hclq (by simp) (by simp) hxy.symm
    · exact (hwy rfl).elim
    · exact hclq (by simp) (by simp) hyz
    · exact (hR w hr).1
  · have hm : w ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ w
    rcases hm with (rfl | rfl | rfl) | hr
    · exact hclq (by simp) (by simp) hxz.symm
    · exact hclq (by simp) (by simp) hyz.symm
    · exact (hwz rfl).elim
    · exact (hR w hr).2

/-- A graph `H ∈ H_2^3` cannot have two distinct universal vertices. -/
private lemma not_exists_two_universal_of_isInH23 {H : SimpleGraph V} (h : IsInH23 H) :
    ¬ ∃ u v : V, u ≠ v ∧ H.IsUniversal u ∧ H.IsUniversal v := by
  rintro ⟨u, v, huv, hu, hv⟩
  rw [isInH23_def] at h
  rcases h with ⟨x', y', z', L₁', R₁', R₂', W', hxy, hxz, hyz, _, _, _, _, _, _, hdxyz, huniv,
    hWne, hind, hnxy, hnxz, _, _, _⟩
  have hnu_not : ∀ a : V, H.IsUniversal a → a ∉ ({x', y', z'} : Set V) := by
    intro a ha hm
    rcases hm with rfl | rfl | rfl
    · exact hnxy (ha hxy)
    · exact hnxy (ha hxy.symm).symm
    · exact hnxz (ha hxz.symm).symm
  have hcov_rest : ∀ a : V, H.IsUniversal a → a ∈ L₁' ∪ R₁' ∪ R₂' ∪ W' := by
    intro a ha
    have hm : a ∈ ({x', y', z'} ∪ L₁' ∪ R₁' ∪ R₂' ∪ W' : Set V) := huniv ▸ Set.mem_univ a
    rcases hm with ((((hxyz | h1) | h2) | h3) | h4)
    · exact (hnu_not a ha hxyz).elim
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4
  exact hind (hcov_rest u hu) (hcov_rest v hv) huv (hu huv)

/-- For any SP-graph `B` on `V = {x', y', z'} ∪ W'` with `W'` independent, `|W'| ≥ 3`,
`¬ B.Adj x' y'`, `¬ B.Adj x' z'`, `∀ w ∈ W', B.Adj x' w`, and `δ(B) = 2`, the singleton coalition
graph `CG(B, Γ₁)` is never an SP-graph (correcting Lemma 3 parts (h)--(u),
`Singleton_Coalition_15_April_2023.tex:954-968`). -/
private lemma h23_deg_two_large_not_sp [Fintype V] {B : SimpleGraph V}
    (hspB : IsSingletonPartitionGraph B) {x' y' z' : V} {W' : Set V}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z')
    (hdW : Disjoint ({x', y', z'} : Set V) W') (huniv : {x', y', z'} ∪ W' = Set.univ)
    (hind : B.IsIndepSet W') (hnxy : ¬ B.Adj x' y') (hnxz : ¬ B.Adj x' z')
    (hxW : ∀ w ∈ W', B.Adj x' w) (hmd : graphMinDegree B = 2) (hW3 : 3 ≤ W'.ncard) :
    ¬ IsSingletonPartitionGraph (singletonCoalitionGraph B) := by
  classical
  have hmin : B.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hcov : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v ∈ W' := fun v ↦ by
    have hm : v ∈ ({x', y', z'} ∪ W' : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with (h1 | h2 | h3) | hw
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr hw))
  have hnotW : ∀ {w : V}, w ∈ W' → w ≠ x' ∧ w ≠ y' ∧ w ≠ z' := by
    intro w hw
    have hm : w ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdW h hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hw_yz : ∀ w ∈ W', B.Adj y' w ∨ B.Adj z' w := fun w hw ↦ by
    by_contra hnot; push Not at hnot
    have hsub : B.neighborFinset w ⊆ {x'} := fun u hu ↦ by
      have hadj : B.Adj w u := (B.mem_neighborFinset w u).mp hu
      rcases hcov u with rfl | rfl | rfl | hw'
      · exact Finset.mem_singleton.mpr rfl
      · exact absurd hadj.symm hnot.1
      · exact absurd hadj.symm hnot.2
      · exact absurd hadj (hind hw hw' (B.ne_of_adj hadj))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton, B.card_neighborFinset_eq_degree] at hc
    have := hmin ▸ B.minDegree_le_degree w; omega
  have hnuB : ∀ v : V, ¬ B.IsUniversal v := fun v hv ↦ by
    rcases hcov v with rfl | rfl | rfl | hw
    · exact hnxy (hv hxy)
    · exact hnxy (hv hxy.symm).symm
    · exact hnxz (hv hxz.symm).symm
    · have hpos : 0 < (W' \ {v}).ncard := by
        have := Set.ncard_sdiff_singleton_of_mem (a := v) (s := W') hw; omega
      obtain ⟨w, hw', hne⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact hind hw hw' (Ne.symm hne) (hv (Ne.symm hne))
  have hW_indep_CG : ∀ u ∈ W', ∀ v ∈ W', ¬ B.IsCoalition ({u} : Set V) ({v} : Set V) :=
    fun u hu v hv hc ↦ by
      have hpos : 0 < (W' \ {u, v}).ncard := by
        have hs : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
        have hcov' : W' ⊆ (W' \ {u, v}) ∪ {u, v} := fun w hw ↦
          if h : w ∈ ({u, v} : Set V) then Or.inr h else Or.inl ⟨hw, h⟩
        have hle := (Set.ncard_le_ncard hcov' (Set.toFinite _)).trans
          (Set.ncard_union_le (W' \ {u, v}) {u, v})
        omega
      obtain ⟨w, hw, hwn⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwn
      exact not_isCoalition_singleton_of_witness' hwn.1 hwn.2
        (hind hu hw (Ne.symm hwn.1)) (hind hv hw (Ne.symm hwn.2)) hc
  have hex_miss : ∃ w₀ ∈ W', ¬ B.Adj y' w₀ ∨ ¬ B.Adj z' w₀ := by
    by_contra hall; push Not at hall
    have hx_ge3 : 3 ≤ B.degree x' := by
      have hsub : W'.toFinset ⊆ B.neighborFinset x' := fun w hw ↦ by
        rw [B.mem_neighborFinset]; exact hxW w (Set.mem_toFinset.mp hw)
      have hc := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card' W', B.card_neighborFinset_eq_degree] at hc; omega
    have hy_ge3 : 3 ≤ B.degree y' := by
      have hsub : W'.toFinset ⊆ B.neighborFinset y' := fun w hw ↦ by
        rw [B.mem_neighborFinset]; exact (hall w (Set.mem_toFinset.mp hw)).1
      have hc := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card' W', B.card_neighborFinset_eq_degree] at hc; omega
    have hz_ge3 : 3 ≤ B.degree z' := by
      have hsub : W'.toFinset ⊆ B.neighborFinset z' := fun w hw ↦ by
        rw [B.mem_neighborFinset]; exact (hall w (Set.mem_toFinset.mp hw)).2
      have hc := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card' W', B.card_neighborFinset_eq_degree] at hc; omega
    have hw_ge3 : ∀ w ∈ W', 3 ≤ B.degree w := fun w hw ↦ by
      have hsub : ({x', y', z'} : Finset V) ⊆ B.neighborFinset w := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [B.mem_neighborFinset]
        rcases hu with rfl | rfl | rfl
        · exact (hxW w hw).symm
        · exact (hall w hw).1.symm
        · exact (hall w hw).2.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
        B.card_neighborFinset_eq_degree] at hc; omega
    have : Nonempty V := ⟨x'⟩
    obtain ⟨v₀, hv₀⟩ := B.exists_minimal_degree_vertex
    have hdeg2 : B.degree v₀ = 2 := by rw [← hv₀, hmin]
    rcases hcov v₀ with rfl | rfl | rfl | hw
    · omega
    · omega
    · omega
    · have := hw_ge3 v₀ hw; omega
  have hex_both : ∃ w_c ∈ W', B.Adj y' w_c ∧ B.Adj z' w_c := by
    by_contra hno; push Not at hno
    let A : Set V := {w ∈ W' | B.Adj y' w}
    let Bset : Set V := {w ∈ W' | B.Adj z' w}
    have hAB_disj : Disjoint A Bset := Set.disjoint_left.mpr fun w ha hb ↦ hno w ha.1 ha.2 hb.2
    have hAB_eq : A ∪ Bset = W' := by
      ext w; refine ⟨fun h ↦ h.elim (fun ha ↦ ha.1) (fun hb ↦ hb.1), fun hw ↦ ?_⟩
      rcases hw_yz w hw with hy | hz
      · exact Or.inl ⟨hw, hy⟩
      · exact Or.inr ⟨hw, hz⟩
    have hsum : A.ncard + Bset.ncard = W'.ncard := by
      rw [← Set.ncard_union_eq hAB_disj (Set.toFinite A) (Set.toFinite Bset), hAB_eq]
    have hGe2 : ∀ (p q : V) (S₁ S₂ : Set V),
        ((p = y' ∧ q = z' ∧ S₁ = A ∧ S₂ = Bset) ∨ (p = z' ∧ q = y' ∧ S₁ = Bset ∧ S₂ = A)) →
        2 ≤ S₁.ncard → False := by
      intro p q S₁ S₂ hpq hS1
      have hxp : ¬ B.Adj x' p := hpq.elim (fun h ↦ h.1 ▸ hnxy) (fun h ↦ h.1 ▸ hnxz)
      have hxq : ¬ B.Adj x' q := hpq.elim (fun h ↦ h.2.1 ▸ hnxz) (fun h ↦ h.2.1 ▸ hnxy)
      have hS1_sub : S₁ ⊆ W' := hpq.elim (fun h ↦ h.2.2.1 ▸ fun w hw ↦ hw.1)
        (fun h ↦ h.2.2.1 ▸ fun w hw ↦ hw.1)
      have hS2_sub : S₂ ⊆ W' := hpq.elim (fun h ↦ h.2.2.2 ▸ fun w hw ↦ hw.1)
        (fun h ↦ h.2.2.2 ▸ fun w hw ↦ hw.1)
      have hS1_p : ∀ w ∈ S₁, B.Adj p w := hpq.elim (fun h ↦ h.1 ▸ h.2.2.1 ▸ fun w hw ↦ hw.2)
        (fun h ↦ h.1 ▸ h.2.2.1 ▸ fun w hw ↦ hw.2)
      have hS1_nq : ∀ w ∈ S₁, ¬ B.Adj q w := hpq.elim
        (fun h ↦ h.2.1 ▸ h.2.2.1 ▸ fun w hw ↦ hno w hw.1 hw.2)
        (fun h ↦ h.2.1 ▸ h.2.2.1 ▸ fun w hw hadj ↦ hno w hw.1 hadj hw.2)
      have hS2_np : ∀ w ∈ S₂, ¬ B.Adj p w := hpq.elim
        (fun h ↦ h.1 ▸ h.2.2.2 ▸ fun w hw hadj ↦ hno w hw.1 hadj hw.2)
        (fun h ↦ h.1 ▸ h.2.2.2 ▸ fun w hw ↦ hno w hw.1 hw.2)
      have hS1_S2 : S₁ ∪ S₂ = W' := hpq.elim
        (fun h ↦ h.2.2.1 ▸ h.2.2.2 ▸ hAB_eq)
        (fun h ↦ h.2.2.1 ▸ h.2.2.2 ▸ (Set.union_comm Bset A).trans hAB_eq)
      obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos (Set.toFinite S₁)).mp (by omega)
      have hpos2 : 0 < (S₁ \ {w₁}).ncard := by
        have := Set.ncard_sdiff_singleton_of_mem (a := w₁) (s := S₁) hw₁; omega
      obtain ⟨w₂, hw₂, hw21⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos2
      have hnw₁ := hnotW (hS1_sub hw₁)
      have hnw₂ := hnotW (hS1_sub hw₂)
      have hxq_ne : x' ≠ q := hpq.elim (fun h ↦ h.2.1 ▸ hxz) (fun h ↦ h.2.1 ▸ hxy)
      have hw1_nq : w₁ ≠ q := hpq.elim (fun h ↦ h.2.1 ▸ hnw₁.2.2) (fun h ↦ h.2.1 ▸ hnw₁.2.1)
      have hw2_nq : w₂ ≠ q := hpq.elim (fun h ↦ h.2.1 ▸ hnw₂.2.2) (fun h ↦ h.2.1 ▸ hnw₂.2.1)
      rcases (isSingletonPartitionGraph_iff_forall B).mp hspB w₁ with hu | ⟨u, hc⟩
      · exact hnuB w₁ hu
      · have hux : u ≠ x' := fun h ↦ by
          subst h
          exact not_isCoalition_singleton_of_witness' (w := q) hw1_nq.symm hxq_ne.symm
            (fun ha ↦ hS1_nq w₁ hw₁ ha.symm) hxq hc
        have huq : u ≠ q := fun h ↦ by
          subst h
          exact not_isCoalition_singleton_of_witness' (w := w₂) hw21 hw2_nq
            (hind (hS1_sub hw₁) (hS1_sub hw₂) (Ne.symm hw21)) (hS1_nq w₂ hw₂) hc
        have hup : p = u := by
          rcases hcov u with rfl | rfl | rfl | hw
          · exact (hux rfl).elim
          · rcases hpq with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩
            · exact h1
            · exact (huq h2.symm).elim
          · rcases hpq with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
            · exact (huq h2.symm).elim
            · exact h1
          · exact (hW_indep_CG w₁ (hS1_sub hw₁) u hw hc).elim
        subst hup
        have hS2_emp : S₂ = ∅ := by
          by_contra hne
          obtain ⟨w', hw'⟩ := Set.nonempty_iff_ne_empty.mpr hne
          have hne1 : w' ≠ w₁ := fun h ↦ hS2_np w' hw' (h ▸ hS1_p w₁ hw₁)
          have hnw' := hnotW (hS2_sub hw')
          have hw'_np : w' ≠ p := hpq.elim (fun h ↦ h.1 ▸ hnw'.2.1) (fun h ↦ h.1 ▸ hnw'.2.2)
          exact not_isCoalition_singleton_of_witness' hne1 hw'_np
            (hind (hS1_sub hw₁) (hS2_sub hw') (Ne.symm hne1)) (hS2_np w' hw') hc
        have hq_sub : B.neighborFinset q ⊆ {p} := fun v hv ↦ by
          have hadj : B.Adj q v := (B.mem_neighborFinset q v).mp hv
          rcases hcov v with rfl | rfl | rfl | hw
          · exact absurd hadj.symm hxq
          · rcases hpq with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩
            · exact Finset.mem_singleton.mpr h1.symm
            · exact absurd (h2.symm ▸ hadj) (B.loopless.irrefl q)
          · rcases hpq with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
            · exact absurd (h2.symm ▸ hadj) (B.loopless.irrefl q)
            · exact Finset.mem_singleton.mpr h1.symm
          · have hw1' : v ∈ S₁ := by
              have : v ∈ S₁ ∪ S₂ := hS1_S2.symm ▸ hw
              simpa [hS2_emp] using this
            exact absurd hadj (hS1_nq v hw1')
        have hc_deg := Finset.card_le_card hq_sub
        rw [Finset.card_singleton, B.card_neighborFinset_eq_degree] at hc_deg
        have := hmin ▸ B.minDegree_le_degree q; omega
    by_cases hA2 : 2 ≤ A.ncard
    · exact hGe2 y' z' A Bset (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hA2
    · exact hGe2 z' y' Bset A (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by omega)
  obtain ⟨w₀, hw₀, hmiss⟩ := hex_miss
  obtain ⟨w_c, hwc, hywc, hzwc⟩ := hex_both
  let C := singletonCoalitionGraph B
  have hMain : ∀ (p q : V), ((p = y' ∧ q = z') ∨ (p = z' ∧ q = y')) → ¬ B.Adj p w₀ →
      ¬ IsSingletonPartitionGraph C := by
    intro p q hpq hnpw0 hspC
    have hpq_ne : p ≠ q := hpq.elim (fun h ↦ h.1 ▸ h.2 ▸ hyz) (fun h ↦ h.1 ▸ h.2 ▸ hyz.symm)
    have hxp_ne : x' ≠ p := hpq.elim (fun h ↦ h.1 ▸ hxy) (fun h ↦ h.1 ▸ hxz)
    have hxq_ne : x' ≠ q := hpq.elim (fun h ↦ h.2 ▸ hxz) (fun h ↦ h.2 ▸ hxy)
    have hxp : ¬ B.Adj x' p := hpq.elim (fun h ↦ h.1 ▸ hnxy) (fun h ↦ h.1 ▸ hnxz)
    have hxq : ¬ B.Adj x' q := hpq.elim (fun h ↦ h.2 ▸ hnxz) (fun h ↦ h.2 ▸ hnxy)
    have hpwc : B.Adj p w_c := hpq.elim (fun h ↦ h.1 ▸ hywc) (fun h ↦ h.1 ▸ hzwc)
    have hw0c : w₀ ≠ w_c := fun h ↦ hnpw0 (h ▸ hpwc)
    have hnw0 := hnotW hw₀; have hnwc := hnotW hwc
    have hw0_np : w₀ ≠ p := hpq.elim (fun h ↦ h.1 ▸ hnw0.2.1) (fun h ↦ h.1 ▸ hnw0.2.2)
    have hwc_np : w_c ≠ p := hpq.elim (fun h ↦ h.1 ▸ hnwc.2.1) (fun h ↦ h.1 ▸ hnwc.2.2)
    have hpos3 : 0 < (W' \ {w_c, w₀}).ncard := by
      have hs : ({w_c, w₀} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      have hcov' : W' ⊆ (W' \ {w_c, w₀}) ∪ {w_c, w₀} := fun w hw ↦
        if h : w ∈ ({w_c, w₀} : Set V) then Or.inr h else Or.inl ⟨hw, h⟩
      have hle := (Set.ncard_le_ncard hcov' (Set.toFinite _)).trans
        (Set.ncard_union_le (W' \ {w_c, w₀}) {w_c, w₀})
      omega
    obtain ⟨w₃, hw₃, hw3n⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw3n
    have hnw3 := hnotW hw₃
    have hw3_np : w₃ ≠ p := hpq.elim (fun h ↦ h.1 ▸ hnw3.2.1) (fun h ↦ h.1 ▸ hnw3.2.2)
    have hC_nwc_p : ¬ C.Adj w_c p :=
      not_isCoalition_singleton_of_witness' (w := w₀) hw0c hw0_np
        (hind hwc hw₀ hw0c.symm) hnpw0
    have hC_nx_w0 : ¬ C.Adj x' w₀ :=
      not_isCoalition_singleton_of_witness' (w := p) hxp_ne.symm hw0_np.symm hxp
        (fun h ↦ hnpw0 h.symm)
    have hC_nq_p : ¬ C.Adj q p :=
      not_isCoalition_singleton_of_witness' (w := x') hxq_ne hxp_ne
        (fun h ↦ hxq h.symm) (fun h ↦ hxp h.symm)
    have hC_np_w3 : ¬ C.Adj p w₃ :=
      not_isCoalition_singleton_of_witness' (w := w₀) hw0_np (Ne.symm hw3n.2)
        hnpw0 (hind hw₃ hw₀ hw3n.2)
    have hnuC_wc : ¬ C.IsUniversal w_c := fun h ↦ hC_nwc_p (h hwc_np)
    rcases (isSingletonPartitionGraph_iff_forall C).mp hspC w_c with hu | ⟨u, hc⟩
    · exact hnuC_wc hu
    · rcases hcov u with rfl | rfl | rfl | hw
      · exact not_isCoalition_singleton_of_witness' (w := w₀) hw0c hnw0.1
          (hW_indep_CG w_c hwc w₀ hw₀) hC_nx_w0 hc
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_isCoalition_singleton_of_witness' (w := w₃) hw3n.1 hw3_np
            (hW_indep_CG w_c hwc w₃ hw₃) (fun h ↦ hC_np_w3 h) hc
        · exact not_isCoalition_singleton_of_witness' (w := p) hwc_np.symm hpq_ne
            hC_nwc_p hC_nq_p hc
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_isCoalition_singleton_of_witness' (w := p) hwc_np.symm hpq_ne
            hC_nwc_p hC_nq_p hc
        · exact not_isCoalition_singleton_of_witness' (w := w₃) hw3n.1 hw3_np
            (hW_indep_CG w_c hwc w₃ hw₃) (fun h ↦ hC_np_w3 h) hc
      · have hposu : 0 < (W' \ {w_c, u}).ncard := by
          have hs : ({w_c, u} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
          have hcov' : W' ⊆ (W' \ {w_c, u}) ∪ {w_c, u} := fun w hw' ↦
            if h : w ∈ ({w_c, u} : Set V) then Or.inr h else Or.inl ⟨hw', h⟩
          have hle := (Set.ncard_le_ncard hcov' (Set.toFinite _)).trans
            (Set.ncard_union_le (W' \ {w_c, u}) {w_c, u})
          omega
        obtain ⟨w', hw', hw'n⟩ := (Set.ncard_pos (Set.toFinite _)).mp hposu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw'n
        exact not_isCoalition_singleton_of_witness' hw'n.1 hw'n.2
          (hW_indep_CG w_c hwc w' hw') (hW_indep_CG u hw w' hw') hc
  rcases hmiss with hny | hnz
  · exact hMain y' z' (Or.inl ⟨rfl, rfl⟩) hny
  · exact hMain z' y' (Or.inr ⟨rfl, rfl⟩) hnz

/-- Parametrized 5-vertex candidate graph on `Fin 5` (`0=x', 1=y', 2=z', 3=w₁, 4=w₂`) with fixed
edges `0-3, 0-4`, fixed non-edges `0-1, 0-2, 3-4`, and five boolean edge flags `(1-2, 1-3, 1-4,
2-3, 2-4)`. -/
private def h23SmallCand (eyz ey1 ey2 ez1 ez2 : Bool) : SimpleGraph (Fin 5) where
  Adj u v :=
    pairNatAdj 0 3 u v ∨ pairNatAdj 0 4 u v ∨
    (eyz = true ∧ pairNatAdj 1 2 u v) ∨
    (ey1 = true ∧ pairNatAdj 1 3 u v) ∨ (ey2 = true ∧ pairNatAdj 1 4 u v) ∨
    (ez1 = true ∧ pairNatAdj 2 3 u v) ∨ (ez2 = true ∧ pairNatAdj 2 4 u v)
  symm := ⟨fun _ _ h ↦ h.imp pairNatAdj_symm fun h ↦ h.imp pairNatAdj_symm fun h ↦
    h.imp (fun ⟨a, b⟩ ↦ ⟨a, pairNatAdj_symm b⟩) fun h ↦
    h.imp (fun ⟨a, b⟩ ↦ ⟨a, pairNatAdj_symm b⟩) fun h ↦
    h.imp (fun ⟨a, b⟩ ↦ ⟨a, pairNatAdj_symm b⟩) fun h ↦
    h.imp (fun ⟨a, b⟩ ↦ ⟨a, pairNatAdj_symm b⟩) fun ⟨a, b⟩ ↦ ⟨a, pairNatAdj_symm b⟩⟩
  loopless := ⟨fun _ h ↦ by simp only [pairNatAdj_iff] at h; omega⟩

private instance instDecidableRelH23SmallCandAdj (eyz ey1 ey2 ez1 ez2 : Bool) :
    DecidableRel (h23SmallCand eyz ey1 ey2 ez1 ez2).Adj := fun u v ↦
  inferInstanceAs <| Decidable
    (pairNatAdj 0 3 u v ∨ pairNatAdj 0 4 u v ∨
      (eyz = true ∧ pairNatAdj 1 2 u v) ∨
      (ey1 = true ∧ pairNatAdj 1 3 u v) ∨ (ey2 = true ∧ pairNatAdj 1 4 u v) ∨
      (ez1 = true ∧ pairNatAdj 2 3 u v) ∨ (ez2 = true ∧ pairNatAdj 2 4 u v))

private lemma h23SmallCand_classify :
    ∀ eyz ey1 ey2 ez1 ez2 : Bool,
      IsSingletonPartitionGraph (h23SmallCand eyz ey1 ey2 ez1 ez2) →
      (h23SmallCand eyz ey1 ey2 ez1 ez2).minDegree = 2 →
      (eyz = true ∧ ey1 = false ∧ ey2 = true ∧ ez1 = true ∧ ez2 = false) ∨
      (eyz = true ∧ ey1 = true ∧ ey2 = false ∧ ez1 = false ∧ ez2 = true) ∨
      (eyz = true ∧ ey1 = true ∧ ey2 = true ∧ ez1 = true ∧ ez2 = false) ∨
      (eyz = true ∧ ey1 = true ∧ ey2 = true ∧ ez1 = false ∧ ez2 = true) ∨
      (eyz = true ∧ ey1 = true ∧ ey2 = false ∧ ez1 = true ∧ ez2 = true) ∨
      (eyz = true ∧ ey1 = false ∧ ey2 = true ∧ ez1 = true ∧ ez2 = true) ∨
      (eyz = false ∧ ey1 = true ∧ ey2 = true ∧ ez1 = true ∧ ez2 = true) ∨
      (eyz = true ∧ ey1 = true ∧ ey2 = true ∧ ez1 = true ∧ ez2 = true) := by
  intro eyz ey1 ey2 ez1 ez2
  cases eyz <;> cases ey1 <;> cases ey2 <;> cases ez1 <;> cases ez2 <;> decide

/-- Classification of 5-vertex SP-graphs `B` on `V = {x', y', z', w₁, w₂}` with `δ(B) = 2`,
`¬ B.Adj x' y'`, `¬ B.Adj x' z'`, `B.Adj x' w₁`, `B.Adj x' w₂`, `¬ B.Adj w₁ w₂`:
`B` is isomorphic to `C_5`, `M_1`, `K_{2,3}`, or `\overline{K}_2 + (K_1 ∪ K_2)`. -/
private lemma h23_deg_two_small_cases [Fintype V] {B : SimpleGraph V}
    (hspB : IsSingletonPartitionGraph B) {x' y' z' w₁ w₂ : V}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z')
    (hw1x : w₁ ≠ x') (hw1y : w₁ ≠ y') (hw1z : w₁ ≠ z')
    (hw2x : w₂ ≠ x') (hw2y : w₂ ≠ y') (hw2z : w₂ ≠ z') (hw12 : w₁ ≠ w₂)
    (hcov : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v = w₁ ∨ v = w₂)
    (hnxy : ¬ B.Adj x' y') (hnxz : ¬ B.Adj x' z') (hxw1 : B.Adj x' w₁) (hxw2 : B.Adj x' w₂)
    (hnw12 : ¬ B.Adj w₁ w₂) (hmd : graphMinDegree B = 2) :
    Nonempty (B ≃g cycleGraph 5) ∨ Nonempty (B ≃g m1Graph) ∨
    Nonempty (B ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
    Nonempty (B ≃g ((⊥ : SimpleGraph (Fin 2)).join
      ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  classical
  let fwd : Fin 5 → V
    | 0 => x' | 1 => y' | 2 => z' | 3 => w₁ | 4 => w₂
  let bwd : V → Fin 5 := fun v ↦
    if v = x' then 0 else if v = y' then 1 else if v = z' then 2
    else if v = w₁ then 3 else 4
  let e : Fin 5 ≃ V :=
    { toFun := fwd, invFun := bwd
      left_inv := fun i ↦ by
        fin_cases i
        · simp [fwd, bwd]
        · simp [fwd, bwd, hxy.symm]
        · simp [fwd, bwd, hxz.symm, hyz.symm]
        · simp [fwd, bwd, hw1x, hw1y, hw1z]
        · simp [fwd, bwd, hw2x, hw2y, hw2z, hw12.symm]
      right_inv := fun v ↦ by
        rcases hcov v with rfl | rfl | rfl | rfl | rfl
        · simp [fwd, bwd]
        · simp [fwd, bwd, hxy.symm]
        · simp [fwd, bwd, hxz.symm, hyz.symm]
        · simp [fwd, bwd, hw1x, hw1y, hw1z]
        · simp [fwd, bwd, hw2x, hw2y, hw2z, hw12.symm] }
  let H : SimpleGraph (Fin 5) := B.comap e
  have eiso : B ≃g H := RelIso.symm ⟨e, fun {_ _} ↦ Iff.rfl⟩
  have hspH : IsSingletonPartitionGraph H := isSingletonPartitionGraph_of_iso eiso hspB
  have hmdH : graphMinDegree H = 2 := (graphMinDegree_eq_of_iso eiso).symm.trans hmd
  let b_yz : Bool := decide (H.Adj 1 2)
  let b_y1 : Bool := decide (H.Adj 1 3)
  let b_y2 : Bool := decide (H.Adj 1 4)
  let b_z1 : Bool := decide (H.Adj 2 3)
  let b_z2 : Bool := decide (H.Adj 2 4)
  have hnyx : ¬ B.Adj y' x' := fun h ↦ hnxy h.symm
  have hnzx : ¬ B.Adj z' x' := fun h ↦ hnxz h.symm
  have hnw21 : ¬ B.Adj w₂ w₁ := fun h ↦ hnw12 h.symm
  have hH_eq : H = h23SmallCand b_yz b_y1 b_y2 b_z1 b_z2 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [H, h23SmallCand, e, fwd, b_yz, b_y1, b_y2, b_z1, b_z2, pairNatAdj_iff, hnxy, hnxz,
        hxw1, hxw2, hnw12, adj_comm]
  rw [hH_eq] at hspH hmdH
  rw [graphMinDegree_eq] at hmdH
  have hIsoH : H ≃g h23SmallCand b_yz b_y1 b_y2 b_z1 b_z2 := Iso.refl.trans (hH_eq ▸ Iso.refl)
  have eB : B ≃g h23SmallCand b_yz b_y1 b_y2 b_z1 b_z2 := eiso.trans hIsoH
  rcases h23SmallCand_classify b_yz b_y1 b_y2 b_z1 b_z2 hspH hmdH with
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ <;>
    rw [h1, h2, h3, h4, h5] at eB
  · exact Or.inl ⟨eB.trans {
      toFun := fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 1
      invFun := fun | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩
  · exact Or.inl ⟨eB.trans {
      toFun := fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4
      invFun := fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩
  · exact Or.inr (Or.inl ⟨eB.trans {
      toFun := fun | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 3
      invFun := fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 4 | 4 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩)
  · exact Or.inr (Or.inl ⟨eB.trans {
      toFun := fun | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 3 | 4 => 1
      invFun := fun | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩)
  · exact Or.inr (Or.inl ⟨eB.trans {
      toFun := fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 1 | 4 => 3
      invFun := fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 4 | 4 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩)
  · exact Or.inr (Or.inl ⟨eB.trans {
      toFun := fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 1
      invFun := fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eB.trans {
      toFun := fun | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inl 0 | 4 => .inl 1
      invFun := fun | .inl 0 => 3 | .inl 1 => 4 | .inr 0 => 0 | .inr 1 => 1 | .inr 2 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [h23SmallCand, pairNatAdj_iff] }⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eB.trans {
      toFun := fun | 0 => .inr (.inl 0) | 1 => .inr (.inr 0) | 2 => .inr (.inr 1)
                   | 3 => .inl 0 | 4 => .inl 1
      invFun := fun | .inl 0 => 3 | .inl 1 => 4 | .inr (.inl _) => 0
                    | .inr (.inr 0) => 1 | .inr (.inr 1) => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (i | (a | j))
        · fin_cases i <;> rfl
        · simp [Subsingleton.elim a 0]
        · fin_cases j <;> rfl
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩))

/-- For `B ∈ H_2^3` with `X' = ∅` and `δ(B) = 3`, `|W'| ≥ 3` and `B` is isomorphic to either
`K_{3, n-3}` (when `¬ B.Adj y' z'`) or `(K_1 ∪ K_2) + \overline{K}_{n-3}` (when `B.Adj y' z'`). -/
private lemma h23_deg_three_cases [Fintype V] {B : SimpleGraph V} {x' y' z' : V} {W' : Set V}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z')
    (hdW : Disjoint ({x', y', z'} : Set V) W') (huniv : {x', y', z'} ∪ W' = Set.univ)
    (hind : B.IsIndepSet W') (hnxy : ¬ B.Adj x' y') (hnxz : ¬ B.Adj x' z')
    (hxW : ∀ w ∈ W', B.Adj x' w) (hmd : graphMinDegree B = 3) :
    6 ≤ Fintype.card V ∧
    (Nonempty (B ≃g completeBipartiteGraph (Fin 3) (Fin (Fintype.card V - 3))) ∨
      Nonempty (B ≃g (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
        (⊥ : SimpleGraph (Fin (Fintype.card V - 3)))))) := by
  classical
  have hmin : B.minDegree = 3 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hcov : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v ∈ W' := fun v ↦ by
    have hm : v ∈ ({x', y', z'} ∪ W' : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with (h1 | h2 | h3) | hw
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr hw))
  have hnotW : ∀ {w : V}, w ∈ W' → w ≠ x' ∧ w ≠ y' ∧ w ≠ z' := by
    intro w hw
    have hm : w ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdW h hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hNx' : B.neighborFinset x' = W'.toFinset := by
    ext v; simp only [B.mem_neighborFinset, Set.mem_toFinset]
    refine ⟨fun hadj ↦ ?_, fun hw ↦ hxW v hw⟩
    rcases hcov v with rfl | rfl | rfl | hw
    · exact (B.loopless.irrefl v hadj).elim
    · exact (hnxy hadj).elim
    · exact (hnxz hadj).elim
    · exact hw
  have hWcard_ge3 : 3 ≤ W'.toFinset.card := by
    rw [← hNx', B.card_neighborFinset_eq_degree]; exact hmin ▸ B.minDegree_le_degree x'
  have hdisjF : Disjoint ({x', y', z'} : Finset V) W'.toFinset := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact Set.disjoint_left.mp hdW (by simpa using hv1) (Set.mem_toFinset.mp hv2)
  have hunivF : ({x', y', z'} : Finset V) ∪ W'.toFinset = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Set.mem_toFinset,
      Finset.mem_univ, iff_true]
    rcases hcov v with rfl | rfl | rfl | hw
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr hw
  have hcardW : W'.toFinset.card = Fintype.card V - 3 := by
    have hc : ({x', y', z'} : Finset V).card + W'.toFinset.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisjF, hunivF, Finset.card_univ]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at hc; omega
  have hcard6 : 6 ≤ Fintype.card V := by omega
  have hW_all : ∀ w ∈ W', B.Adj y' w ∧ B.Adj z' w := fun w hw ↦ by
    have hsub : B.neighborFinset w ⊆ {x', y', z'} := fun u hu ↦ by
      have hadj : B.Adj w u := (B.mem_neighborFinset w u).mp hu
      rcases hcov u with rfl | rfl | rfl | hw'
      · simp
      · simp
      · simp
      · exact absurd hadj (hind hw hw' (B.ne_of_adj hadj))
    have hc3 : ({x', y', z'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have hdeg3 : 3 ≤ (B.neighborFinset w).card := by
      rw [B.card_neighborFinset_eq_degree]; exact hmin ▸ B.minDegree_le_degree w
    have heq : B.neighborFinset w = {x', y', z'} := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨((B.mem_neighborFinset w y').mp (heq ▸ by simp)).symm,
      ((B.mem_neighborFinset w z').mp (heq ▸ by simp)).symm⟩
  let eW : W'.toFinset ≃ Fin (Fintype.card V - 3) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe W'.toFinset).trans hcardW)
  refine ⟨hcard6, ?_⟩
  by_cases hyz_adj : B.Adj y' z'
  · right
    let fwd : (Fin 1 ⊕ Fin 2) ⊕ Fin (Fintype.card V - 3) → V
      | .inl (.inl _) => x' | .inl (.inr 0) => y' | .inl (.inr 1) => z'
      | .inr j => (eW.symm j).1
    let bwd : V → (Fin 1 ⊕ Fin 2) ⊕ Fin (Fintype.card V - 3) := fun v ↦
      if h0 : v = x' then .inl (.inl 0) else if h1 : v = y' then .inl (.inr 0)
      else if h2 : v = z' then .inl (.inr 1)
      else .inr (eW ⟨v, by
        rw [Set.mem_toFinset]
        rcases hcov v with h | h | h | hw <;> [exact (h0 h).elim; exact (h1 h).elim;
          exact (h2 h).elim; exact hw]⟩)
    let e : (Fin 1 ⊕ Fin 2) ⊕ Fin (Fintype.card V - 3) ≃ V :=
      { toFun := fwd, invFun := bwd
        left_inv := fun u ↦ by
          rcases u with (a | i) | j
          · simp [fwd, bwd, Subsingleton.elim a 0]
          · fin_cases i <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm]
          · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
            simp [fwd, bwd, (hnotW hm).1, (hnotW hm).2.1, (hnotW hm).2.2]
        right_inv := fun v ↦ by
          dsimp only [bwd]
          split_ifs with h0 h1 h2
          · simp [fwd, h0]
          · simp [fwd, h1]
          · simp [fwd, h2]
          · simp [fwd] }
    have hmap : ∀ u v : (Fin 1 ⊕ Fin 2) ⊕ Fin (Fintype.card V - 3),
        B.Adj (fwd u) (fwd v) ↔
          (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
            (⊥ : SimpleGraph (Fin (Fintype.card V - 3)))).Adj u v := by
      intro u v
      rcases u with (a | i) | j <;> rcases v with (b | i') | j'
      · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0
        simp [fwd]
      · obtain rfl := Subsingleton.elim a 0
        fin_cases i' <;> simp [fwd, hnxy, hnxz]
      · obtain rfl := Subsingleton.elim a 0
        have hm : (eW.symm j').1 ∈ W' := Set.mem_toFinset.mp (eW.symm j').2
        simp [fwd, hxW _ hm]
      · obtain rfl := Subsingleton.elim b 0
        fin_cases i <;> simp [fwd, hnxy, hnxz, adj_comm]
      · fin_cases i <;> fin_cases i' <;> simp [fwd, hyz_adj, hyz_adj.symm]
      · have hm : (eW.symm j').1 ∈ W' := Set.mem_toFinset.mp (eW.symm j').2
        fin_cases i <;> simp [fwd, (hW_all _ hm).1, (hW_all _ hm).2]
      · obtain rfl := Subsingleton.elim b 0
        have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
        simp [fwd, (hxW _ hm).symm]
      · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
        fin_cases i' <;> simp [fwd, (hW_all _ hm).1.symm, (hW_all _ hm).2.symm]
      · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
        have hm' : (eW.symm j').1 ∈ W' := Set.mem_toFinset.mp (eW.symm j').2
        refine ⟨fun hadj ↦ (hind hm hm' (B.ne_of_adj hadj) hadj).elim, fun h ↦ by simp at h⟩
    exact ⟨RelIso.symm ⟨e, fun {u v} ↦ hmap u v⟩⟩
  · left
    let fwd : Fin 3 ⊕ Fin (Fintype.card V - 3) → V
      | .inl 0 => x' | .inl 1 => y' | .inl 2 => z' | .inr j => (eW.symm j).1
    let bwd : V → Fin 3 ⊕ Fin (Fintype.card V - 3) := fun v ↦
      if h0 : v = x' then .inl 0 else if h1 : v = y' then .inl 1
      else if h2 : v = z' then .inl 2
      else .inr (eW ⟨v, by
        rw [Set.mem_toFinset]
        rcases hcov v with h | h | h | hw <;> [exact (h0 h).elim; exact (h1 h).elim;
          exact (h2 h).elim; exact hw]⟩)
    let e : Fin 3 ⊕ Fin (Fintype.card V - 3) ≃ V :=
      { toFun := fwd, invFun := bwd
        left_inv := fun u ↦ by
          rcases u with i | j
          · fin_cases i <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm]
          · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
            simp [fwd, bwd, (hnotW hm).1, (hnotW hm).2.1, (hnotW hm).2.2]
        right_inv := fun v ↦ by
          dsimp only [bwd]
          split_ifs with h0 h1 h2
          · simp [fwd, h0]
          · simp [fwd, h1]
          · simp [fwd, h2]
          · simp [fwd] }
    have hmap : ∀ u v : Fin 3 ⊕ Fin (Fintype.card V - 3),
        B.Adj (fwd u) (fwd v) ↔
          (completeBipartiteGraph (Fin 3) (Fin (Fintype.card V - 3))).Adj u v := by
      intro u v
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i' <;>
          simp [fwd, hnxy, hnxz, hyz_adj, adj_comm]
      · have hm : (eW.symm j').1 ∈ W' := Set.mem_toFinset.mp (eW.symm j').2
        fin_cases i <;> simp [fwd, hxW _ hm, (hW_all _ hm).1, (hW_all _ hm).2]
      · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
        fin_cases i' <;> simp [fwd, (hxW _ hm).symm, (hW_all _ hm).1.symm, (hW_all _ hm).2.symm]
      · have hm : (eW.symm j).1 ∈ W' := Set.mem_toFinset.mp (eW.symm j).2
        have hm' : (eW.symm j').1 ∈ W' := Set.mem_toFinset.mp (eW.symm j').2
        refine ⟨fun hadj ↦ (hind hm hm' (B.ne_of_adj hadj) hadj).elim, fun h ↦ by simp at h⟩
    exact ⟨RelIso.symm ⟨e, fun {u v} ↦ hmap u v⟩⟩

/-- **Repaired Lemma**: Characterization of the $G$-SC chain when $G$ is
an SP-graph with $\delta(G) = 2$ and no full vertex, and $B = \mathrm{CG}(G, \Gamma_1) \in
\mathcal{H}_2^3$ is an SP-graph.

Includes the exact repairs to compiled Lemma 3 (`Singleton_Coalition_15_April_2023.tex:942-993`)
parts (f), (h)--(u), and (w):
- In case $\delta(B) = 2$, $|W'| \ge 3$, $X' = \emptyset$, $\mathrm{CG}(B, \Gamma_1)$ is never an
  SP-graph, giving the maximal length-2 chain `HasMaxSCChain2 G B (CG(B, Γ₁))` (also covering the
  length-2 terminal branches when $G \in \mathcal{F}_2^2$ with $B \in \mathcal{H}_2^2 \cap
  \mathcal{H}_2^3$).
- In case $\delta(B) = 3$ with $y'z' \in E(B)$, the third chain graph is
  $K_1 \cup (K_2 + \overline{K}_{n-3})$ (not $K_1 \cup K_{2, n-3}$). -/
theorem scChain_of_isInH23 [Fintype V] {G : SimpleGraph V}
    (hspG : IsSingletonPartitionGraph G) (hmdG : graphMinDegree G = 2)
    (hnuG : ∀ u : V, ¬ G.IsUniversal u)
    (hspB : IsSingletonPartitionGraph (singletonCoalitionGraph G))
    (hB : IsInH23 (singletonCoalitionGraph G)) :
    (∃ H₁ : SimpleGraph V, IsInH1 H₁ ∧ HasMaxSCChain2 G (singletonCoalitionGraph G) H₁) ∨
    HasMaxSCChain4 G (singletonCoalitionGraph G) (cycleGraph 4)
      (⊤ : SimpleGraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) ∨
    (∃ h5 : 5 ≤ Fintype.card V,
      HasMaxSCChain3 G (singletonCoalitionGraph G)
        (completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2)))
        ((⊥ : SimpleGraph (Fin 1)).join
          (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V - 1))))) ∨
    HasInfiniteConstSCChain G (cycleGraph 5) ∨
    HasMaxSCChain4 G m1Graph
      ((⊥ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain3 G
      ((⊥ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      (singletonCoalitionGraph (singletonCoalitionGraph G)) ∨
    (6 ≤ Fintype.card V ∧
      HasInfiniteConstSCChain G (completeBipartiteGraph (Fin 3) (Fin (Fintype.card V - 3)))) ∨
    (6 ≤ Fintype.card V ∧
      HasMaxSCChain3 G
        (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))).join
          (⊥ : SimpleGraph (Fin (Fintype.card V - 3))))
        ((pathGraph 3).join (⊥ : SimpleGraph (Fin (Fintype.card V - 3))))
        ((⊥ : SimpleGraph (Fin 1)) ⊕g
          ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (Fintype.card V - 3)))))) := by
  let B := singletonCoalitionGraph G
  have hF2 := isInF2Repaired_of_minDegree_two hspG hmdG hnuG
  rw [isInF2Repaired_def] at hF2
  rcases hF2 with hF21 | hF22 | hF23
  · exact (not_exists_two_universal_of_isInH23 hB
      (isInH21_exists_two_universal hF21.isSingletonPartitionGraph_and_isInH21.2)).elim
  · have hH22 : IsInH22 B := hF22.isSingletonPartitionGraph_and_isInH22.2
    rcases scChain_of_isInH22 hspG hspB hH22 with
      h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [hasMaxSCChain3_def] at h
      obtain ⟨hmax, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := h
      have eM2 : m2Graph ≃g
          ((⊥ : SimpleGraph (Fin 2)).join
            ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) :=
        { toFun := fun | 0 => .inl 0 | 1 => .inr (.inr 0) | 2 => .inl 1
                       | 3 => .inr (.inl 0) | 4 => .inr (.inr 1)
          invFun := fun | .inl 0 => 0 | .inl 1 => 2 | .inr (.inl _) => 3
                        | .inr (.inr 0) => 1 | .inr (.inr 1) => 4
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := by
            rintro (i | (a | j))
            · fin_cases i <;> rfl
            · obtain rfl := Subsingleton.elim a 0; rfl
            · fin_cases j <;> rfl
          map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [hasMaxSCChain3_def]
      exact ⟨hmax, ⟨e1.trans eM2⟩, ⟨e2⟩, ⟨e3⟩⟩
    · rw [hasMaxSCChain2_def] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [hasMaxSCChain2_def]; exact ⟨h.1, h.2.1, ⟨Iso.refl⟩⟩)))))))
    · rw [hasMaxSCChain2_def] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [hasMaxSCChain2_def]; exact ⟨h.1, h.2.1, ⟨Iso.refl⟩⟩)))))))
    · rw [hasMaxSCChain2_def] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [hasMaxSCChain2_def]; exact ⟨h.1, h.2.1, ⟨Iso.refl⟩⟩)))))))
    · rw [hasMaxSCChain2_def] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [hasMaxSCChain2_def]; exact ⟨h.1, h.2.1, ⟨Iso.refl⟩⟩)))))))
    · rw [hasMaxSCChain2_def] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [hasMaxSCChain2_def]; exact ⟨h.1, h.2.1, ⟨Iso.refl⟩⟩)))))))
  · classical
    rw [isInF23Repaired_def] at hF23
    rcases hF23 with ⟨x, y, z, L₁, R₁, R₂, L₂, W, hL, hR, hcore⟩
    obtain ⟨_, _, hL2W', _, hxy, hxz, hyz, _, d2, _, _, _, _, hdxyz, hunivB, hW'ne, hindB,
      hnxyB, hnxzB, hxW', hnxX', _⟩ := isInF23Repaired_witness_isInH23 hcore hL hR
    rw [isInF23Core_def] at hcore
    rcases hcore with ⟨_, _, _, _, dL1R2, _, _, _, _, _, _, _, _, _, hNxG, _, _,
      _, hny2, _, hnz2, _, _, _, _⟩
    let W' : Set V := {w : V | w ∈ L₁ ∪ R₁ ∪ R₂ ∪ L₂ ∧ G.IsCoalition ({x} : Set V) ({w} : Set V)}
    let X' : Set V := (L₁ \ W') ∪ (R₁ \ W') ∪ (R₂ \ W')
    have hX'_sub : X' ⊆ L₁ ∪ R₁ ∪ R₂ := fun u hu ↦ by
      rcases hu with (h | h) | h <;> [exact Or.inl (Or.inl h.1); exact Or.inl (Or.inr h.1);
        exact Or.inr h.1]
    have hdisjXW' : Disjoint X' W' := Set.disjoint_left.mpr fun u hu hw ↦ by
      rcases hu with (h | h) | h <;> exact h.2 hw
    have hdX' : Disjoint ({x, y, z} : Set V) X' :=
      hdxyz.mono_right (Set.subset_union_left (s := X') (t := W'))
    have hdW' : Disjoint ({x, y, z} : Set V) W' :=
      hdxyz.mono_right (Set.subset_union_right (s := X') (t := W'))
    have hcovB : ∀ v : V, v = x ∨ v = y ∨ v = z ∨ v ∈ X' ∨ v ∈ W' := fun v ↦ by
      have hm : v ∈ ({x, y, z} ∪ (L₁ \ W') ∪ (R₁ \ W') ∪ (R₂ \ W') ∪ W' : Set V) :=
        hunivB ▸ Set.mem_univ v
      rcases hm with ((((hxyz | h1) | h2) | h3) | hw)
      · rcases hxyz with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr (Or.inl h))]
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hw)))
    have hX'_emp : X' = ∅ := by
      by_contra hXne
      have hX_pos : 1 ≤ X'.ncard :=
        (Set.ncard_pos (Set.toFinite X')).mpr (Set.nonempty_iff_ne_empty.mpr hXne)
      by_cases hX1 : X'.ncard = 1
      · obtain ⟨g, hgX⟩ := Set.nonempty_iff_ne_empty.mpr hXne
        have hX_uniq : ∀ u ∈ X', u = g := fun u hu ↦ by
          by_contra hne
          have hc : ({g, u} : Set V).ncard ≤ X'.ncard :=
            Set.ncard_le_ncard (fun v hv ↦ by rcases hv with rfl | rfl <;> assumption)
              (Set.toFinite X')
          rw [Set.ncard_pair (Ne.symm hne)] at hc; omega
        have hgx : g ≠ x := fun h ↦ Set.disjoint_left.mp hdX' (by simp [h]) hgX
        have hxyG : G.Adj x y := (G.mem_neighborSet x y).mp (hNxG ▸ by simp)
        have hxzG : G.Adj x z := (G.mem_neighborSet x z).mp (hNxG ▸ by simp)
        have hcoal_xg : G.IsCoalition ({x} : Set V) ({g} : Set V) :=
          isCoalition_singleton_of_forall' hgx.symm (hnuG x) (hnuG g) fun v ↦ by
            rcases hcovB v with hvx | hvy | hvz | hvX | hvW'
            · exact Or.inl hvx
            · exact Or.inr (Or.inl (hvy ▸ hxyG))
            · exact Or.inr (Or.inl (hvz ▸ hxzG))
            · exact Or.inr (Or.inr (Or.inl (hX_uniq v hvX)))
            · have hv_ne_g : g ≠ v := fun h ↦ Set.disjoint_left.mp hdisjXW' hgX (h ▸ hvW')
              have hgnx : ¬ G.Adj x g := fun h ↦ by
                have hm : g ∈ ({y, z} : Set V) := hNxG ▸ h
                exact Set.disjoint_left.mp hdX' (by rcases hm with rfl | rfl <;> simp) hgX
              have hdom := hvW'.2.isDominatingSet_union g (by
                simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hgx, hv_ne_g⟩)
              obtain ⟨u, hu, hgu⟩ := hdom
              rcases hu with rfl | rfl
              · exact absurd hgu.symm hgnx
              · exact Or.inr (Or.inr (Or.inr hgu))
        have hgW' : g ∈ W' := ⟨Or.inl (hX'_sub hgX), hcoal_xg⟩
        exact Set.disjoint_left.mp hdisjXW' hgX hgW'
      · have hX2 : 2 ≤ X'.ncard := by omega
        obtain ⟨q₁, hq1⟩ := Set.nonempty_iff_ne_empty.mpr hXne
        have hpos2 : 0 < (X' \ {q₁}).ncard := by
          have := Set.ncard_sdiff_singleton_of_mem (a := q₁) (s := X') hq1; omega
        obtain ⟨q₂, hq2, hq21⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos2
        have hnq1 : q₁ ≠ x ∧ q₁ ≠ y ∧ q₁ ≠ z := by
          have hm : q₁ ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hdX' h hq1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
        have hnq2 : q₂ ≠ x ∧ q₂ ≠ y ∧ q₂ ≠ z := by
          have hm : q₂ ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hdX' h hq2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
        have hnu_q1 : ¬ B.IsUniversal q₁ := fun hu ↦ hnxX' q₁ hq1 (hu hnq1.1).symm
        rcases (isSingletonPartitionGraph_iff_forall B).mp hspB q₁ with hu | ⟨u, hc⟩
        · exact hnu_q1 hu
        · rcases hcovB u with rfl | rfl | rfl | huX | huW'
          · exact not_isCoalition_singleton_of_witness' (w := q₂) hq21 hnq2.1
              (hindB (Or.inl hq1) (Or.inl hq2) (Ne.symm hq21)) (hnxX' q₂ hq2) hc
          · exact not_isCoalition_singleton_of_witness' (w := x) hnq1.1.symm hxy
              (fun h ↦ hnxX' q₁ hq1 h.symm) (fun h ↦ hnxyB h.symm) hc
          · exact not_isCoalition_singleton_of_witness' (w := x) hnq1.1.symm hxz
              (fun h ↦ hnxX' q₁ hq1 h.symm) (fun h ↦ hnxzB h.symm) hc
          · have hnu' : x ≠ u := fun h ↦ Set.disjoint_left.mp hdX' (by simp [h]) huX
            exact not_isCoalition_singleton_of_witness' (w := x) hnq1.1.symm hnu'
              (fun h ↦ hnxX' q₁ hq1 h.symm) (fun h ↦ hnxX' u huX h.symm) hc
          · have hq2u : q₂ ≠ u := fun h ↦ Set.disjoint_left.mp hdisjXW' hq2 (h ▸ huW')
            exact not_isCoalition_singleton_of_witness' (w := q₂) hq21 hq2u
              (hindB (Or.inl hq1) (Or.inl hq2) (Ne.symm hq21))
              (hindB (Or.inr huW') (Or.inl hq2) hq2u.symm) hc
    have hunivW' : ({x, y, z} : Set V) ∪ W' = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      rcases hcovB v with h | h | h | hX | hW'
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact (hX'_emp ▸ hX).elim
      · exact Or.inr hW'
    have hindW' : B.IsIndepSet W' := hindB.mono Set.subset_union_right
    have hW2 : 2 ≤ W'.ncard := by
      by_contra hlt
      have hpos : 1 ≤ W'.ncard := (Set.ncard_pos (Set.toFinite W')).mpr hW'ne
      obtain ⟨w₀, hw₀⟩ := hW'ne
      have hW_uniq : ∀ w ∈ W', w = w₀ := fun w hw ↦ by
        by_contra hne
        have hc : ({w₀, w} : Set V).ncard ≤ W'.ncard :=
          Set.ncard_le_ncard (fun v hv ↦ by rcases hv with rfl | rfl <;> assumption)
            (Set.toFinite W')
        rw [Set.ncard_pair (Ne.symm hne)] at hc; omega
      have hL1_sub : L₁ ⊆ W' := fun u hu ↦ by
        by_contra hnw
        have hm : u ∈ X' := Or.inl (Or.inl ⟨hu, hnw⟩)
        exact (hX'_emp ▸ hm).elim
      have hR2_sub : R₂ ⊆ W' := fun u hu ↦ by
        by_contra hnw
        have hm : u ∈ X' := Or.inr ⟨hu, hnw⟩
        exact (hX'_emp ▸ hm).elim
      obtain ⟨a, ha⟩ := hL; obtain ⟨b, hb⟩ := hR
      have haw0 : a = w₀ := hW_uniq a (ha.elim (fun h ↦ hL1_sub h) (fun h ↦ hL2W' h))
      have hbw0 : b = w₀ := hW_uniq b (hb.elim (fun h ↦ hR2_sub h) (fun h ↦ hL2W' h))
      subst haw0
      have hw0_L2 : a ∈ L₂ := by
        rcases ha with ha1 | ha2
        · rcases hb with hb1 | hb2
          · exact (Set.disjoint_left.mp dL1R2 ha1 (hbw0 ▸ hb1)).elim
          · exact hbw0 ▸ hb2
        · exact ha2
      have hdeg0 : G.degree a = 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hadj : G.Adj a u := (G.mem_neighborFinset a u).mp hu
        have hm : u ∈ ({x, y, z} ∪ W' : Set V) := hunivW' ▸ Set.mem_univ u
        rcases hm with (rfl | rfl | rfl) | huW'
        · have : a ∈ ({y, z} : Set V) := hNxG ▸ hadj.symm
          exact Set.disjoint_left.mp hdW' (by rcases this with rfl | rfl <;> simp) hw₀
        · exact hny2 a (Or.inr hw0_L2) hadj.symm
        · exact hnz2 a (Or.inr hw0_L2) hadj.symm
        · exact G.loopless.irrefl a (hW_uniq u huW' ▸ hadj)
      have hminG : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmdG; exact hmdG
      have := hminG ▸ G.minDegree_le_degree a; omega
    have hnuB : ∀ u : V, ¬ B.IsUniversal u := fun u hu ↦ by
      have hm : u ∈ ({x, y, z} ∪ W' : Set V) := hunivW' ▸ Set.mem_univ u
      rcases hm with (rfl | rfl | rfl) | hw
      · exact hnxyB (hu hxy)
      · exact hnxyB (hu hxy.symm).symm
      · exact hnxzB (hu hxz.symm).symm
      · have hpos : 0 < (W' \ {u}).ncard := by
          have := Set.ncard_sdiff_singleton_of_mem (a := u) (s := W') hw; omega
        obtain ⟨w, hw', hne⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        exact hindW' hw hw' (Ne.symm hne) (hu (Ne.symm hne))
    have hmd_le3 : graphMinDegree B ≤ 3 := by
      obtain ⟨w₀, hw₀⟩ := hW'ne
      have hsub : B.neighborFinset w₀ ⊆ {x, y, z} := fun u hu ↦ by
        have hadj : B.Adj w₀ u := (B.mem_neighborFinset w₀ u).mp hu
        have hm : u ∈ ({x, y, z} ∪ W' : Set V) := hunivW' ▸ Set.mem_univ u
        rcases hm with (rfl | rfl | rfl) | hw'
        · simp
        · simp
        · simp
        · exact absurd hadj (hindW' hw₀ hw' (B.ne_of_adj hadj))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
        B.card_neighborFinset_eq_degree] at hc
      rw [graphMinDegree_eq]; exact (B.minDegree_le_degree w₀).trans hc
    have hmd_ne0 : graphMinDegree B ≠ 0 := by
      intro h0
      have : Nonempty V := ⟨x⟩
      obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero B h0).mp hspB
      have hex_iso : ∀ v : V, ¬ B.Adj x v → v ≠ x → e v = .inl 0 := fun v hna hne ↦ by
        cases hx' : e x with
        | inl a =>
          exfalso
          obtain ⟨w₀, hw₀⟩ := hW'ne
          have hadj := e.map_adj_iff.mpr (hxW' w₀ hw₀)
          rw [hx'] at hadj; cases h' : e w₀ <;> simp [h'] at hadj
        | inr ix =>
          cases hv' : e v with
          | inl a => exact congrArg Sum.inl (Subsingleton.elim a 0)
          | inr iv =>
            exfalso
            have hixv : ix ≠ iv := fun h ↦ hne (e.injective (by rw [hx', hv', h])).symm
            exact hna (e.map_adj_iff.mp (by rw [hx', hv']; simp [hixv]))
      exact hyz (e.injective ((hex_iso y hnxyB hxy.symm).trans (hex_iso z hnxzB hxz.symm).symm))
    rcases (show graphMinDegree B = 1 ∨ graphMinDegree B = 2 ∨ graphMinDegree B = 3 by omega) with
      hmd1 | hmd2 | hmd3
    · rcases scChain_minDegree_one_no_universal hspB hmd1 hnuB with ⟨H₁, hH₁, hch⟩ | hch | ⟨h5, hch⟩
      · exact Or.inl ⟨H₁, hH₁, hasMaxSCChain2_of_step hspG ⟨Iso.refl⟩ hch⟩
      · exact Or.inr (Or.inl (hasMaxSCChain4_of_step hspG ⟨Iso.refl⟩ hch))
      · exact Or.inr (Or.inr (Or.inl ⟨h5, hasMaxSCChain3_of_step hspG ⟨Iso.refl⟩ hch⟩))
    · by_cases hW3 : 3 ≤ W'.ncard
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hasMaxSCChain2_of_iso hspG hspB Iso.refl Iso.refl
            (h23_deg_two_large_not_sp hspB hxy hxz hyz hdW' hunivW' hindW' hnxyB hnxzB hxW' hmd2
              hW3))))))))
      · have hWeq2 : W'.ncard = 2 := by omega
        obtain ⟨w₁, hw₁⟩ := hW'ne
        have hpos2 : 0 < (W' \ {w₁}).ncard := by
          have := Set.ncard_sdiff_singleton_of_mem (a := w₁) (s := W') hw₁; omega
        obtain ⟨w₂, hw₂, hw21⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos2
        have hw12 : w₁ ≠ w₂ := fun h ↦ hw21 (h ▸ Set.mem_singleton w₁)
        have hcov5 : ∀ v : V, v = x ∨ v = y ∨ v = z ∨ v = w₁ ∨ v = w₂ := fun v ↦ by
          have hm : v ∈ ({x, y, z} ∪ W' : Set V) := hunivW' ▸ Set.mem_univ v
          rcases hm with (rfl | rfl | rfl) | hw
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · by_contra hnot; push Not at hnot
            have hc : ({w₁, w₂, v} : Set V).ncard ≤ W'.ncard :=
              Set.ncard_le_ncard (fun u hu ↦ by
                rcases hu with rfl | rfl | rfl <;> assumption) (Set.toFinite W')
            rw [Set.ncard_insert_of_notMem (by simp [hw12, Ne.symm hnot.2.2.2.1]),
              Set.ncard_pair (Ne.symm hnot.2.2.2.2)] at hc; omega
        have hnw1 : w₁ ≠ x ∧ w₁ ≠ y ∧ w₁ ≠ z := by
          have hm : w₁ ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hdW' h hw₁
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
        have hnw2 : w₂ ≠ x ∧ w₂ ≠ y ∧ w₂ ≠ z := by
          have hm : w₂ ∉ ({x, y, z} : Set V) := fun h ↦ Set.disjoint_left.mp hdW' h hw₂
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
        rcases h23_deg_two_small_cases hspB hxy hxz hyz hnw1.1 hnw1.2.1 hnw1.2.2 hnw2.1 hnw2.2.1
          hnw2.2.2 hw12 hcov5 hnxyB hnxzB (hxW' w₁ hw₁) (hxW' w₂ hw₂)
          (hindW' hw₁ hw₂ hw12) hmd2 with he1 | he1 | he1 | he1
        · obtain ⟨e1⟩ := he1
          obtain ⟨hsp5, ⟨efix⟩⟩ := cycleGraph_five_chain_props
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (hasInfiniteConstSCChain_of_fixed hspG hsp5 e1 efix))))
        · obtain ⟨e1⟩ := he1
          obtain ⟨hsp1, ⟨e2⟩⟩ := m1Graph_chain_props
          obtain ⟨hsp2, ⟨e3⟩⟩ := k2JoinK1SumK2_chain_props
          obtain ⟨hsp3, ⟨e4⟩, hnsp4⟩ := k2PlusK3_chain_props
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (hasMaxSCChain4_of_iso hspG hsp1 hsp2 hsp3 e1 e2 e3 e4 hnsp4)))))
        · obtain ⟨e1⟩ := he1
          have hnspK23 : ¬ IsSingletonPartitionGraph (singletonCoalitionGraph
              (completeBipartiteGraph (Fin 2) (Fin 3))) := by
            intro hspK23
            let K := completeBipartiteGraph (Fin 2) (Fin 3)
            let CK := singletonCoalitionGraph K
            have hCK_01 : CK.Adj (.inl 0) (.inl 1) :=
              isCoalition_singleton_of_forall' (by simp)
                (fun h ↦ by simpa [K] using h (show (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1 by simp))
                (fun h ↦ by simpa [K] using h (show (Sum.inl 1 : Fin 2 ⊕ Fin 3) ≠ .inl 0 by simp))
                fun w ↦ by
                  rcases w with i | j
                  · fin_cases i
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inl (by simp [K]))
            have hCK_lr : ∀ (i : Fin 2) (j : Fin 3), CK.Adj (.inl i) (.inr j) := fun i j ↦
              isCoalition_singleton_of_forall' (by simp)
                (fun h ↦ by
                  have hne : (Sum.inl i : Fin 2 ⊕ Fin 3) ≠ .inl (if i = 0 then 1 else 0) := by
                    fin_cases i <;> simp
                  simpa [K] using h hne)
                (fun h ↦ by
                  have hne : (Sum.inr j : Fin 2 ⊕ Fin 3) ≠ .inr (if j = 0 then 1 else 0) := by
                    fin_cases j <;> simp
                  simpa [K] using h hne)
                fun w ↦ by
                  rcases w with a | b
                  · exact Or.inr (Or.inr (Or.inr (by simp [K])))
                  · exact Or.inr (Or.inl (by simp [K]))
            have hCK_indep : ∀ j j' : Fin 3, ¬ CK.Adj (.inr j) (.inr j') := fun j j' hc ↦ by
              let j'' : Fin 3 := if j ≠ 0 ∧ j' ≠ 0 then 0 else if j ≠ 1 ∧ j' ≠ 1 then 1 else 2
              have h1 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr j := by
                fin_cases j <;> fin_cases j' <;> simp [j'']
              have h2 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr j' := by
                fin_cases j <;> fin_cases j' <;> simp [j'']
              exact not_isCoalition_singleton_of_witness' h1 h2 (by simp [K]) (by simp [K]) hc
            have hnu_r0 : ¬ CK.IsUniversal (.inr 0) := fun h ↦
              hCK_indep 0 1 (h (by simp))
            rcases (isSingletonPartitionGraph_iff_forall CK).mp hspK23 (.inr 0) with hu | ⟨u, hc⟩
            · exact hnu_r0 hu
            · rcases u with i | j
              · have huniv_i : CK.IsUniversal (.inl i) := fun w hw ↦ by
                  rcases w with i' | j'
                  · fin_cases i <;> fin_cases i'
                    · exact (hw rfl).elim
                    · exact hCK_01
                    · exact hCK_01.symm
                    · exact (hw rfl).elim
                  · exact hCK_lr i j'
                exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal CK _).mpr huniv_i)
              · let j'' : Fin 3 := if j ≠ 1 then 1 else 2
                have h1 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr 0 := by fin_cases j <;> simp [j'']
                have h2 : (Sum.inr j'' : Fin 2 ⊕ Fin 3) ≠ .inr j := by fin_cases j <;> simp [j'']
                exact not_isCoalition_singleton_of_witness' h1 h2
                  (hCK_indep 0 j'') (hCK_indep j j'') hc
          have hnspC : ¬ IsSingletonPartitionGraph (singletonCoalitionGraph B) := fun h ↦
            hnspK23 (isSingletonPartitionGraph_of_iso (singletonCoalitionGraphIso e1) h)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (hasMaxSCChain2_of_iso hspG hspB Iso.refl Iso.refl hnspC)))))))
        · obtain ⟨e1⟩ := he1
          obtain ⟨hsp1, ⟨e2⟩⟩ := k2JoinK1SumK2_chain_props
          obtain ⟨hsp2, ⟨e3⟩, hnsp3⟩ := k2PlusK3_chain_props
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (hasMaxSCChain3_of_iso hspG hsp1 hsp2 e1 e2 e3 hnsp3))))))
    · obtain ⟨hcard6, h3case⟩ :=
        h23_deg_three_cases hxy hxz hyz hdW' hunivW' hindW' hnxyB hnxzB hxW' hmd3
      rcases h3case with he1 | he1
      · obtain ⟨e1⟩ := he1
        obtain ⟨hspK, ⟨efix⟩⟩ := completeBipartiteGraph_three_chain_props (k := Fintype.card V - 3)
          (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hcard6, hasInfiniteConstSCChain_of_fixed hspG hspK e1 efix⟩)))))))
      · obtain ⟨e1⟩ := he1
        obtain ⟨hsp1, hsp2, ⟨e2⟩, ⟨e3⟩, hnsp3⟩ := k1SumK2JoinBot_chain_props
          (k := Fintype.card V - 3) (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hcard6, hasMaxSCChain3_of_iso hspG hsp1 hsp2 e1 e2 e3 hnsp3⟩)))))))

end CaseH23Main

end Papers.arxiv_2304_07606
