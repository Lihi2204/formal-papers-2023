module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Circumference
public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2304_10202.Defs

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bounded-Circumference Maximum Weight Directed Cut Bounds (`arXiv:2304.10202`, Section 5)

This module formalizes Section 5 (`main.tex`, lines 995–1083) of
Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou, *Bounds on Maximum
Weight Directed Cut* (`arXiv:2304.10202`), under standard Lean axioms:

1. **Bondy's chromatic-circumference theorem and singleton boundary**: proper
   `D.circumference`-colorability and chromatic-number bound for finite strongly connected
   loopless digraphs on at least two vertices
   (`colorable_toSimpleGraphInclusive_circumference_of_isStronglyConnected`,
   `chromaticNumber_le_circumference_of_isStronglyConnected`), together with the `Fin 1` singleton
   counterexample (`bondy_singleton_counterexample`).
2. **Intra-SCC and inter-SCC spanning subdigraph decomposition**: `strongCompSubdigraph` ($D[A_s]$)
   and `acyclicPartSubdigraph` ($D[A_a]$), additivity of `totalWeight`, collapse on acyclic
   digraphs, and the unit-arc-weight dichotomy `totalWeight D w = 0 ∨ 1 ≤ totalWeight D w`.
3. **Conditional transfer from acyclic power bounds to bounded-circumference digraphs**: the
   predicate `AcyclicPowerBound`, the condensation contraction inequality, the symmetrized
   balanced-split coloring inequality across strong components, the combined bounded-circumference
   lower bound (`mac_ge_of_acyclicPowerBound`), and the unified power-law corollary for digraphs
   of circumference at most `l` (`mac_ge_rpow_of_circumference_le`,
   `exists_pos_mac_ge_of_acyclicPowerBound_rpow`).

## Main declarations

- `Papers.arxiv_2304_10202.colorable_toSimpleGraphInclusive_circumference_of_isStronglyConnected`,
  `Papers.arxiv_2304_10202.chromaticNumber_le_circumference_of_isStronglyConnected`,
  `Papers.arxiv_2304_10202.bondy_singleton_counterexample`
- `Papers.arxiv_2304_10202.strongCompSubdigraph`,
  `Papers.arxiv_2304_10202.acyclicPartSubdigraph`,
  `Papers.arxiv_2304_10202.totalWeight_eq_acyclicPart_add_strongComp`,
  `Papers.arxiv_2304_10202.strongCompSubdigraph_eq_bot_of_isAcyclic`,
  `Papers.arxiv_2304_10202.acyclicPartSubdigraph_eq_of_isAcyclic`,
  `Papers.arxiv_2304_10202.totalWeight_eq_zero_or_one_le`
- `Papers.arxiv_2304_10202.AcyclicPowerBound`,
  `Papers.arxiv_2304_10202.acyclicPowerBound_iff_one_le`,
  `Papers.arxiv_2304_10202.mac_ge_of_acyclicPowerBound`,
  `Papers.arxiv_2304_10202.mac_ge_rpow_of_circumference_le`,
  `Papers.arxiv_2304_10202.exists_pos_mac_ge_of_acyclicPowerBound_rpow`

## Source correspondence

- `main.tex` (`arXiv:2304.10202`):
  -  (lines 999–1001):
    `colorable_toSimpleGraphInclusive_circumference_of_isStronglyConnected`,
    `chromaticNumber_le_circumference_of_isStronglyConnected`, `bondy_singleton_counterexample`.
  -  (lines 1005–1049): `strongCompSubdigraph`, `acyclicPartSubdigraph`,
    `totalWeight_eq_acyclicPart_add_strongComp`, `AcyclicPowerBound`,
    `mac_ge_of_acyclicPowerBound`.
  -  (lines 1054–1076): `mac_ge_rpow_of_circumference_le`.
  - Bounded-circumference `w(D)^\alpha` specialization (lines 1078–1082):
    `exists_pos_mac_ge_of_acyclicPowerBound_rpow`.

## Formalization Notes

In  (`main.tex:999–1001`), Bondy's inequality $\chi(D) \le \mathrm{circ}(D)$
requires at least two vertices (`[Nontrivial V]`): on a singleton vertex set (`Fin 1`), the empty
digraph is loopless and strongly connected with $\chi(D) = 1 > 0 = \mathrm{circ}(D)$
(`bondy_singleton_counterexample`).
-/

public section

open Finset

namespace Papers.arxiv_2304_10202

/-! ### Section 1: Bondy's Chromatic–Circumference Theorem and Singleton Boundary -/

section BondyTheorem

/-- **Bondy's theorem (colorability form)**: for any finite strongly connected loopless digraph
`D` on at least two vertices, the inclusive underlying simple graph `D.toSimpleGraphInclusive` is
properly `D.circumference`-colorable. -/
theorem colorable_toSimpleGraphInclusive_circumference_of_isStronglyConnected {V : Type*}
    [Finite V] [Nontrivial V] {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    D.toSimpleGraphInclusive.Colorable D.circumference :=
  hsc.colorable_toSimpleGraphInclusive_circumference hloop

/-- **Bondy's theorem (chromatic-number form)**: for any finite strongly connected loopless digraph
`D` on at least two vertices, the chromatic number of `D.toSimpleGraphInclusive` is at most
`D.circumference`. -/
theorem chromaticNumber_le_circumference_of_isStronglyConnected {V : Type*}
    [Finite V] [Nontrivial V] {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    D.toSimpleGraphInclusive.chromaticNumber ≤ D.circumference :=
  hsc.chromaticNumber_toSimpleGraphInclusive_le_circumference hloop

/-- Singleton boundary witness on `Fin 1`: the empty digraph `(⊥ : Digraph (Fin 1))` is loopless
and strongly connected, yet `chromaticNumber = 1 > 0 = circumference`, showing `[Nontrivial V]`
cannot be dropped in Bondy's theorem. -/
theorem bondy_singleton_counterexample :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧ (⊥ : Digraph (Fin 1)).IsStronglyConnected ∧
      ¬ ((⊥ : Digraph (Fin 1)).toSimpleGraphInclusive.chromaticNumber ≤
          ((⊥ : Digraph (Fin 1)).circumference : ℕ∞)) := by
  refine ⟨Digraph.isLoopless_bot, Digraph.isStronglyConnected_of_subsingleton ⊥, ?_⟩
  rw [Digraph.chromaticNumber_toSimpleGraphInclusive_bot_fin_one, Digraph.circumference_bot]
  simp

end BondyTheorem

/-! ### Section 2: Intra-SCC and Inter-SCC Spanning Subdigraph Decomposition -/

section ComponentDecomposition
variable {V : Type*}

/-- Spanning subdigraph $D[A_s]$ consisting of all directed arcs of `D` whose endpoints lie in the
same strongly connected component of `D`. -/
def strongCompSubdigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ D.toSCC u = D.toSCC v

lemma strongCompSubdigraph_def (D : Digraph V) :
    strongCompSubdigraph D = ⟨fun u v ↦ D.Adj u v ∧ D.toSCC u = D.toSCC v⟩ := by rfl

@[simp, grind =]
theorem strongCompSubdigraph_adj (D : Digraph V) (u v : V) :
    (strongCompSubdigraph D).Adj u v ↔ D.Adj u v ∧ D.toSCC u = D.toSCC v := by rfl

/-- The intra-component subdigraph $D[A_s]$ is a spanning subdigraph of `D`. -/
theorem strongCompSubdigraph_le (D : Digraph V) : strongCompSubdigraph D ≤ D :=
  fun _ _ h ↦ h.1

@[simp]
theorem strongCompSubdigraph_bot : strongCompSubdigraph (⊥ : Digraph V) = ⊥ := by
  ext u v; simp

/-- Spanning subdigraph $D[A_a]$ consisting of all directed arcs of `D` between distinct strongly
connected components of `D`. -/
def acyclicPartSubdigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ D.toSCC u ≠ D.toSCC v

lemma acyclicPartSubdigraph_def (D : Digraph V) :
    acyclicPartSubdigraph D = ⟨fun u v ↦ D.Adj u v ∧ D.toSCC u ≠ D.toSCC v⟩ := by rfl

@[simp, grind =]
theorem acyclicPartSubdigraph_adj (D : Digraph V) (u v : V) :
    (acyclicPartSubdigraph D).Adj u v ↔ D.Adj u v ∧ D.toSCC u ≠ D.toSCC v := by rfl

/-- The inter-component subdigraph $D[A_a]$ is a spanning subdigraph of `D`. -/
theorem acyclicPartSubdigraph_le (D : Digraph V) : acyclicPartSubdigraph D ≤ D :=
  fun _ _ h ↦ h.1

@[simp]
theorem acyclicPartSubdigraph_bot : acyclicPartSubdigraph (⊥ : Digraph V) = ⊥ := by
  ext u v; simp

/-- The inter-component subdigraph $D[A_a]$ is always acyclic, via projection to `D.condensation`.
-/
theorem isAcyclic_acyclicPartSubdigraph (D : Digraph V) :
    (acyclicPartSubdigraph D).IsAcyclic := by
  let φ : (acyclicPartSubdigraph D).Hom D.condensation :=
    ⟨D.toSCC, fun {u v} hadj ↦ ⟨hadj.2, u, v, rfl, rfl, hadj.1⟩⟩
  exact Digraph.Hom.isAcyclic_of_codomain φ (Digraph.isAcyclic_condensation D)

/-- Partition identity $w(D) = w(D[A_a]) + w(D[A_s])$ splitting total arc weight into inter-SCC
and intra-SCC parts. -/
theorem totalWeight_eq_acyclicPart_add_strongComp [Fintype V] (D : Digraph V)
    (w : V → V → ℝ) :
    totalWeight D w =
      totalWeight (acyclicPartSubdigraph D) w + totalWeight (strongCompSubdigraph D) w := by
  classical
  rw [totalWeight_eq_sum, totalWeight_eq_sum, totalWeight_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hadj : D.Adj u v
  · by_cases hscc : D.toSCC u = D.toSCC v <;> simp [hadj, hscc]
  · simp [hadj]

/-- Every acyclic digraph has empty intra-SCC subdigraph $D[A_s] = \bot$. -/
theorem strongCompSubdigraph_eq_bot_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic) :
    strongCompSubdigraph D = ⊥ := by
  ext u v
  simp only [strongCompSubdigraph_adj, Digraph.bot_adj, iff_false, not_and]
  intro huv hscc
  obtain ⟨huv_rt, hvu_rt⟩ := Digraph.toSCC_eq_iff.mp hscc
  have heq : u = v := hacyc.eq_of_reflTransGen huv_rt hvu_rt
  exact hacyc.isLoopless u (heq ▸ huv)

/-- For every acyclic digraph `D`, the inter-SCC subdigraph $D[A_a]$ equals `D`. -/
theorem acyclicPartSubdigraph_eq_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic) :
    acyclicPartSubdigraph D = D := by
  ext u v
  simp only [acyclicPartSubdigraph_adj, and_iff_left_iff_imp]
  intro huv hscc
  obtain ⟨huv_rt, hvu_rt⟩ := Digraph.toSCC_eq_iff.mp hscc
  have heq : u = v := hacyc.eq_of_reflTransGen huv_rt hvu_rt
  exact hacyc.isLoopless u (heq ▸ huv)

/-- For any finite weighted digraph whose arcs all have weight at least `1`, the total weight is
either `0` (no arcs) or at least `1`. -/
theorem totalWeight_eq_zero_or_one_le [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsGeOneArcWeight D w) : totalWeight D w = 0 ∨ 1 ≤ totalWeight D w := by
  classical
  by_cases hex : ∃ u v : V, D.Adj u v
  · obtain ⟨u, v, huv⟩ := hex
    right
    rw [totalWeight_eq_sum]
    have hnonneg : ∀ x y : V, 0 ≤ if D.Adj x y then w x y else 0 := fun x y ↦ by
      split_ifs with h
      · exact (isGeOneArcWeight_iff.mp hw h).trans' zero_le_one
      · exact le_rfl
    have h1 : w u v ≤ ∑ y : V, (if D.Adj u y then w u y else 0) := by
      simpa [huv] using Finset.single_le_sum (fun y _ ↦ hnonneg u y) (mem_univ v)
    have h2 : (∑ y : V, (if D.Adj u y then w u y else 0)) ≤
        ∑ x : V, ∑ y : V, (if D.Adj x y then w x y else 0) :=
      Finset.single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ hnonneg x y) (mem_univ u)
    exact (isGeOneArcWeight_iff.mp hw huv).trans (h1.trans h2)
  · left
    push Not at hex
    rw [totalWeight_eq_sum]
    exact sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ by simp [hex u v]

end ComponentDecomposition

/-! ### Section 3: Acyclic Power Bounds and Condensation Contraction -/

section AcyclicPowerAndContraction

/-- Hypothesis predicate asserting that every finite acyclic weighted digraph `(H, wH)` with all
arc weights at least `1` satisfies $\mathrm{mac}(H) \ge w(H)/4 + k \cdot w(H)^\alpha$. -/
def AcyclicPowerBound (k α : ℝ) : Prop :=
  ∀ (m : ℕ) (H : Digraph (Fin m)) (wH : Fin m → Fin m → ℝ),
    H.IsAcyclic → InWeightClassOmega H wH (totalWeight H wH) →
      totalWeight H wH / 4 + k * (totalWeight H wH) ^ α ≤ mac H wH

lemma acyclicPowerBound_def (k α : ℝ) :
    AcyclicPowerBound k α =
      (∀ (m : ℕ) (H : Digraph (Fin m)) (wH : Fin m → Fin m → ℝ),
        H.IsAcyclic → InWeightClassOmega H wH (totalWeight H wH) →
          totalWeight H wH / 4 + k * (totalWeight H wH) ^ α ≤ mac H wH) := by rfl

@[grind =]
theorem acyclicPowerBound_iff {k α : ℝ} :
    AcyclicPowerBound k α ↔
      ∀ (m : ℕ) (H : Digraph (Fin m)) (wH : Fin m → Fin m → ℝ),
        H.IsAcyclic → InWeightClassOmega H wH (totalWeight H wH) →
          totalWeight H wH / 4 + k * (totalWeight H wH) ^ α ≤ mac H wH := by rfl

/-- When $0 < \alpha$, `AcyclicPowerBound k α` is equivalent to restricting to weighted acyclic
digraphs with total weight at least `1`, since every weighted digraph in $\mathcal{D}_\omega$ with
total weight strictly less than `1` has zero arcs and zero weight. -/
theorem acyclicPowerBound_iff_one_le {k α : ℝ} (hα0 : 0 < α) :
    AcyclicPowerBound k α ↔
      ∀ (m : ℕ) (H : Digraph (Fin m)) (wH : Fin m → Fin m → ℝ),
        H.IsAcyclic → InWeightClassOmega H wH (totalWeight H wH) →
          1 ≤ totalWeight H wH →
            totalWeight H wH / 4 + k * (totalWeight H wH) ^ α ≤ mac H wH := by
  refine ⟨fun h m H wH hacyc hω _ ↦ h m H wH hacyc hω, fun h m H wH hacyc hω ↦ ?_⟩
  rcases totalWeight_eq_zero_or_one_le (inWeightClassOmega_iff.mp hω).2.1 with h0 | h1
  · rw [h0, zero_div, zero_add, Real.zero_rpow hα0.ne', mul_zero]
    exact mac_nonneg H wH
  · exact h m H wH hacyc hω h1

/-- Condensation step: contracting each strongly connected component of `D` yields an acyclic
weighted digraph $(D_a, w_a)$ on `Fin r` with $w_a(D_a) = w(D[A_a])$ and
$\mathrm{mac}(D_a) \le \mathrm{mac}(D)$, proving inequality (3). -/
private lemma mac_acyclicPart_lower_bound {V : Type*} [Fintype V] {D : Digraph V}
    {w : V → V → ℝ} {k α : ℝ} (hα0 : 0 < α) (hw : IsGeOneArcWeight D w)
    (hacyc_bound : AcyclicPowerBound k α) :
    totalWeight (acyclicPartSubdigraph D) w / 4 +
      k * (totalWeight (acyclicPartSubdigraph D) w) ^ α ≤ mac D w := by
  classical
  have hfinSCC : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  let instSCC : Fintype D.SCC := Fintype.ofFinite D.SCC
  let r : ℕ := Fintype.card D.SCC
  let e : D.SCC ≃ Fin r := Fintype.equivFin D.SCC
  let D_a : Digraph (Fin r) :=
    { Adj := fun i j ↦
        ∃ u ∈ (e.symm i).finset, ∃ v ∈ (e.symm j).finset, (acyclicPartSubdigraph D).Adj u v }
  let w_a : Fin r → Fin r → ℝ := fun i j ↦
    ∑ u ∈ (e.symm i).finset, ∑ v ∈ (e.symm j).finset,
      if (acyclicPartSubdigraph D).Adj u v then w u v else 0
  have hDa_eq : D_a = D.condensation.mapEquiv e := by
    ext i j
    simp only [D_a, Digraph.mapEquiv_adj, Digraph.condensation_adj,
      acyclicPartSubdigraph_adj, Digraph.SCC.mem_finset]
    constructor
    · rintro ⟨u, hu, v, hv, huv, hne⟩
      exact ⟨fun heq ↦ hne (hu.trans (heq.trans hv.symm)), u, v, hu, hv, huv⟩
    · rintro ⟨hne, u, v, hu, hv, huv⟩
      exact ⟨u, hu, v, hv, huv, fun heq ↦ hne (hu.symm.trans (heq.trans hv))⟩
  have hDa_acyc : D_a.IsAcyclic := by
    rw [hDa_eq]
    exact (Digraph.isoMapEquiv D.condensation e).isAcyclic_iff.mp (Digraph.isAcyclic_condensation D)
  have hDa_ge1 : IsGeOneArcWeight D_a w_a := by
    rw [isGeOneArcWeight_iff]
    rintro i j ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
    have hnonneg : ∀ u v : V, 0 ≤ if (acyclicPartSubdigraph D).Adj u v then w u v else 0 := by
      intro u v
      split_ifs with h
      · exact (isGeOneArcWeight_iff.mp hw h.1).trans' zero_le_one
      · exact le_rfl
    have h1 : w u₀ v₀ ≤ ∑ v ∈ (e.symm j).finset,
        (if (acyclicPartSubdigraph D).Adj u₀ v then w u₀ v else 0) := by
      have hle := Finset.single_le_sum (fun v _ ↦ hnonneg u₀ v) hv₀
      split_ifs at hle
      exact hle
    have h2 : (∑ v ∈ (e.symm j).finset,
        (if (acyclicPartSubdigraph D).Adj u₀ v then w u₀ v else 0)) ≤ w_a i j :=
      Finset.single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦ hnonneg u v) hu₀
    exact (isGeOneArcWeight_iff.mp hw huv₀.1).trans (h1.trans h2)
  have hwa_zero : ∀ i j : Fin r, ¬ D_a.Adj i j → w_a i j = 0 := by
    intro i j hnadj
    refine sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ ?_
    have hn : ¬ (acyclicPartSubdigraph D).Adj u v := fun h ↦ hnadj ⟨u, hu, v, hv, h⟩
    split_ifs
    rfl
  have hite_wa : ∀ i j : Fin r, (if D_a.Adj i j then w_a i j else 0) = w_a i j := by
    intro i j
    split_ifs with h
    · rfl
    · exact (hwa_zero i j h).symm
  have hU_disj : ∀ (S : Finset (Fin r)),
      (S : Set (Fin r)).PairwiseDisjoint fun i ↦ (e.symm i).finset := by
    intro S i _ j _ hij
    exact Digraph.SCC.disjoint_finset_of_ne (e.symm.injective.ne hij)
  have hW_eq : totalWeight D_a w_a = totalWeight (acyclicPartSubdigraph D) w := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum]
    simp_rw [hite_wa]
    have hbi_univ : (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ (e.symm i).finset) =
        Finset.univ := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, Digraph.SCC.mem_finset, iff_true]
      exact ⟨e (D.toSCC v), (e.symm_apply_apply _).symm⟩
    calc
      ∑ i : Fin r, ∑ j : Fin r, w_a i j
          = ∑ i : Fin r, ∑ u ∈ (e.symm i).finset, ∑ j : Fin r, ∑ v ∈ (e.symm j).finset,
              (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
            refine sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ i : Fin r, ∑ u ∈ (e.symm i).finset, ∑ v : V,
            (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
            refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ ?_
            rw [← sum_biUnion (hU_disj univ), hbi_univ]
      _ = ∑ u : V, ∑ v : V, (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
            rw [← sum_biUnion (hU_disj univ), hbi_univ]
  have hmac_le : mac D_a w_a ≤ mac D w := by
    rw [mac_le_iff]
    intro Y
    let X : Finset V := univ.filter fun u ↦ e (D.toSCC u) ∈ Y
    have hX_bi : Y.biUnion (fun i ↦ (e.symm i).finset) = X := by
      ext u
      simp only [mem_biUnion, Digraph.SCC.mem_finset, X, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ (e.eq_symm_apply.mp heq) ▸ hi,
        fun hu ↦ ⟨e (D.toSCC u), hu, (e.symm_apply_apply _).symm⟩⟩
    have hXc_bi : Yᶜ.biUnion (fun j ↦ (e.symm j).finset) = Xᶜ := by
      ext v
      simp only [mem_biUnion, mem_compl, Digraph.SCC.mem_finset, X, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ (e.eq_symm_apply.mp heq) ▸ hj,
        fun hv ↦ ⟨e (D.toSCC v), hv, (e.symm_apply_apply _).symm⟩⟩
    have hd_eq : dicutWeight D_a w_a Y Yᶜ = dicutWeight (acyclicPartSubdigraph D) w X Xᶜ := by
      rw [dicutWeight_eq_sum, dicutWeight_eq_sum]
      simp_rw [hite_wa]
      calc
        ∑ i ∈ Y, ∑ j ∈ Yᶜ, w_a i j
            = ∑ i ∈ Y, ∑ u ∈ (e.symm i).finset, ∑ j ∈ Yᶜ, ∑ v ∈ (e.symm j).finset,
                (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
              refine sum_congr rfl fun i _ ↦ sum_comm
        _ = ∑ i ∈ Y, ∑ u ∈ (e.symm i).finset, ∑ v ∈ Xᶜ,
              (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
              refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ ?_
              rw [← sum_biUnion (hU_disj Yᶜ), hXc_bi]
        _ = ∑ u ∈ X, ∑ v ∈ Xᶜ, (if (acyclicPartSubdigraph D).Adj u v then w u v else 0) := by
              rw [← sum_biUnion (hU_disj Y), hX_bi]
    calc
      dicutWeight D_a w_a Y Yᶜ = dicutWeight (acyclicPartSubdigraph D) w X Xᶜ := hd_eq
      _ ≤ dicutWeight D w X Xᶜ :=
        dicutWeight_mono_digraph (acyclicPartSubdigraph_le D) hw.isNonnegArcWeight X Xᶜ
      _ ≤ mac D w := dicutWeight_compl_le_mac D w X
  have hω_da : InWeightClassOmega D_a w_a (totalWeight D_a w_a) :=
    inWeightClassOmega_iff.mpr ⟨hDa_acyc.isLoopless, hDa_ge1, rfl⟩
  have hbound : totalWeight D_a w_a / 4 + k * (totalWeight D_a w_a) ^ α ≤ mac D_a w_a := by
    rcases totalWeight_eq_zero_or_one_le hDa_ge1 with h0 | h1
    · rw [h0, zero_div, zero_add, Real.zero_rpow hα0.ne', mul_zero]
      exact mac_nonneg D_a w_a
    · exact (acyclicPowerBound_iff_one_le hα0).mp hacyc_bound r D_a w_a hDa_acyc hω_da h1
  rw [hW_eq] at hbound
  exact hbound.trans hmac_le

end AcyclicPowerAndContraction

/-! ### Section 4: Symmetrized Balanced-Split Coloring Bound (Inequality (4)) -/

section BalancedSplitBound

private lemma card_powersetCard_mem_notMem {k t : ℕ} (ht : 1 ≤ t) {a b : Fin k} (hab : a ≠ b) :
    #((univ.powersetCard t).filter fun S : Finset (Fin k) ↦ a ∈ S ∧ b ∉ S) =
      (k - 2).choose (t - 1) := by
  let U : Finset (Fin k) := (univ.erase b).erase a
  have hU_card : #U = k - 2 := by
    have ha : a ∈ (univ : Finset (Fin k)).erase b := mem_erase.mpr ⟨hab, mem_univ a⟩
    rw [card_erase_of_mem ha, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega
  rw [← hU_card, ← card_powersetCard (t - 1) U]; symm
  refine card_bij (fun T _ ↦ insert a T) ?_ ?_ ?_
  · intro T hT
    rw [mem_powersetCard] at hT
    have haT : a ∉ T := fun h ↦ (mem_erase.mp (hT.1 h)).1 rfl
    have hbT : b ∉ T := fun h ↦ (mem_erase.mp (mem_erase.mp (hT.1 h)).2).1 rfl
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self a T,
      by rw [mem_insert, not_or]; exact ⟨hab.symm, hbT⟩⟩
    rw [card_insert_of_notMem haT, hT.2]; omega
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [mem_powersetCard] at hT₁ hT₂
    have haT₁ : a ∉ T₁ := fun h ↦ (mem_erase.mp (hT₁.1 h)).1 rfl
    have haT₂ : a ∉ T₂ := fun h ↦ (mem_erase.mp (hT₂.1 h)).1 rfl
    simpa [erase_insert haT₁, erase_insert haT₂] using
      congrArg (fun S : Finset (Fin k) ↦ S.erase a) heq
  · intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hScard⟩, haS, hbS⟩
    refine ⟨S.erase a, mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, insert_erase haS⟩
    · rw [mem_erase] at hx
      exact mem_erase.mpr ⟨hx.1, mem_erase.mpr ⟨fun hxb ↦ hbS (hxb ▸ hx.2), mem_univ x⟩⟩
    · rw [card_erase_of_mem haS, hScard]

private lemma mul_choose_sub_two_eq {k t : ℕ} (hk : 2 ≤ k) (ht1 : 1 ≤ t) :
    k * (k - 1) * (k - 2).choose (t - 1) = t * (k - t) * k.choose t := by
  have h1 : (k - 1) * (k - 2).choose (t - 1) = (k - 1).choose t * t := by
    have h := Nat.add_one_mul_choose_eq (k - 2) (t - 1)
    rwa [show k - 2 + 1 = k - 1 by omega, show t - 1 + 1 = t by omega] at h
  have h2 : (k - 1).choose t * k = k.choose t * (k - t) := by
    have h := Nat.choose_mul_succ_eq (k - 1) t
    rwa [show k - 1 + 1 = k by omega] at h
  calc k * (k - 1) * (k - 2).choose (t - 1) = k * ((k - 1) * (k - 2).choose (t - 1)) := by ring
    _ = t * ((k - 1).choose t * k) := by rw [h1]; ring
    _ = t * (k - t) * k.choose t := by rw [h2]; ring

private lemma choose_balanced_ineq {l : ℕ} (hl : 2 ≤ l) :
    (l + 1) * l.choose (l / 2) ≤ 4 * l * (l - 2).choose (l / 2 - 1) := by
  let t : ℕ := l / 2
  have ht1 : 1 ≤ t := by omega
  have hdiv : (l + 1) * (l - 1) ≤ 4 * t * (l - t) := by
    rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht_eq : t = m := by omega
      rw [ht_eq, show l = 2 * m by omega, show 2 * m - m = m by omega]
      zify [show 1 ≤ 2 * m by omega]
      nlinarith
    · have ht_eq : t = m := by omega
      rw [ht_eq, hm, show 2 * m + 1 - m = m + 1 by omega]
      zify [show 1 ≤ 2 * m + 1 by omega]
      nlinarith
  have hmul : (l + 1) * l.choose t * (l - 1) ≤ 4 * l * (l - 2).choose (t - 1) * (l - 1) := by
    calc (l + 1) * l.choose t * (l - 1)
        = ((l + 1) * (l - 1)) * l.choose t := by ring
      _ ≤ (4 * t * (l - t)) * l.choose t := Nat.mul_le_mul_right _ hdiv
      _ = 4 * (t * (l - t) * l.choose t) := by ring
      _ = 4 * (l * (l - 1) * (l - 2).choose (t - 1)) := by rw [mul_choose_sub_two_eq hl ht1]
      _ = 4 * l * (l - 2).choose (t - 1) * (l - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma card_filter_pi_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (a₀ : α) (P : β → Prop) [DecidablePred P] :
    #(univ.filter fun σ : α → β ↦ P (σ a₀)) =
      #(univ.filter P) * Fintype.card ({a : α // a ≠ a₀} → β) := by
  classical
  rw [← Finset.card_univ, ← card_product]
  refine card_bij (fun σ _ ↦ (σ a₀, fun a ↦ σ a.1)) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, mem_univ _⟩
  · intro σ₁ _ σ₂ _ h
    funext a
    by_cases ha : a = a₀
    · subst ha; exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨a, ha⟩
  · intro p hp
    rw [mem_product, mem_filter] at hp
    refine ⟨fun a ↦ if h : a = a₀ then p.1 else p.2 ⟨a, h⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, ↓reduceDIte]
      exact hp.1.2
    · ext x
      · simp
      · simp [x.2]

private lemma card_filter_pi_two {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) (P₁ P₂ : β → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    #(univ.filter fun σ : α → β ↦ P₁ (σ a₁) ∧ P₂ (σ a₂)) =
      #(univ.filter P₁) * #(univ.filter P₂) *
        Fintype.card ({a : α // a ≠ a₁ ∧ a ≠ a₂} → β) := by
  classical
  rw [← Finset.card_univ, mul_assoc, ← card_product, ← card_product]
  refine card_bij (fun σ _ ↦ (σ a₁, σ a₂, fun a ↦ σ a.1)) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ.1⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ.2⟩, mem_univ _⟩⟩
  · intro σ₁ _ σ₂ _ h
    funext a
    by_cases h1 : a = a₁
    · subst h1; exact congrArg Prod.fst h
    · by_cases h2 : a = a₂
      · subst h2; exact congrArg (fun x ↦ x.2.1) h
      · exact congrFun (congrArg (fun x ↦ x.2.2) h) ⟨a, h1, h2⟩
  · intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp23⟩
    rcases mem_product.mp hp23 with ⟨hp2, _⟩
    rw [mem_filter] at hp1 hp2
    refine ⟨fun a ↦ if h1 : a = a₁ then p.1 else if h2 : a = a₂ then p.2.1 else p.2.2 ⟨a, h1, h2⟩,
      ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, ↓reduceDIte, hne.symm]
      exact ⟨hp1.2, hp2.2⟩
    · refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) ?_)
      funext a
      simp [a.2.1, a.2.2]

private lemma sum_dicutWeight_compl_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ)
    (I : Finset ι) (cutSet : ι → Finset V) :
    ∑ i ∈ I, dicutWeight D w (cutSet i) (cutSet i)ᶜ =
      ∑ u : V, ∑ v : V,
        (#(I.filter fun i ↦ u ∈ cutSet i ∧ v ∉ cutSet i) : ℝ) *
          (if D.Adj u v then w u v else 0) := by
  have hsingle : ∀ X : Finset V, dicutWeight D w X Xᶜ =
      ∑ u : V, ∑ v : V, if u ∈ X ∧ v ∉ X then (if D.Adj u v then w u v else 0) else 0 := by
    intro X
    have h1 : ∑ u ∈ X, ∑ v ∈ Xᶜ, (if D.Adj u v then w u v else 0) =
        ∑ u ∈ X, ∑ v : V, if v ∉ X then (if D.Adj u v then w u v else 0) else 0 :=
      sum_congr rfl fun u _ ↦ by
        have hXc : Xᶜ = univ.filter (· ∉ X) := by ext x; simp
        rw [hXc, sum_filter]
    have hX : X = univ.filter (· ∈ X) := by ext x; simp
    rw [dicutWeight_eq_sum, h1, hX, sum_filter]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ X <;> simp [hu]
  simp_rw [hsingle]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

private lemma scc_colorable_circumference {V : Type*} [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (hnot : ¬ D.IsAcyclic) (C : D.SCC) :
    (D.induce C.carrier).toSimpleGraphInclusive.Colorable D.circumference := by
  have hl2 : 2 ≤ D.circumference := Digraph.two_le_circumference_of_not_isAcyclic hloop hnot
  rcases subsingleton_or_nontrivial C.carrier with hsub | hnt
  · refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, by omega⟩) fun {u v} huv ↦ ?_⟩
    exact False.elim (huv.ne (Subsingleton.elim u v))
  · have hsc := Digraph.isStronglyConnected_induce_scc C
    have hcol := hsc.colorable_toSimpleGraphInclusive_circumference (hloop.induce C.carrier)
    exact hcol.mono (Digraph.circumference_induce_le D C.carrier)

/-- Balanced random-coloring bound across strongly connected components, proving inequality (4).
-/
private lemma mac_strongComp_lower_bound {V : Type*} [Fintype V] {D : Digraph V}
    {w : V → V → ℝ} (hloop : D.IsLoopless) (hw : IsNonnegArcWeight D w) (hnot : ¬ D.IsAcyclic) :
    totalWeight D w / 4 + totalWeight (strongCompSubdigraph D) w / (4 * (D.circumference : ℝ)) ≤
      mac D w := by
  classical
  let l : ℕ := D.circumference
  have hl2 : 2 ≤ l := Digraph.two_le_circumference_of_not_isAcyclic hloop hnot
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℕ := l / 2
  have ht1 : 1 ≤ t := by omega
  let famA : Finset (Finset (Fin l)) := (univ : Finset (Fin l)).powersetCard t
  let S_fam : Finset (Finset (Fin l) × Bool) := famA ×ˢ (univ : Finset Bool)
  let partSet : Finset (Fin l) × Bool → Finset (Fin l) := fun p ↦ if p.2 then p.1 else p.1ᶜ
  have hS_card : #S_fam = 2 * l.choose t := by
    simp [S_fam, famA, card_product, card_powersetCard, Fintype.card_fin, mul_comm]
  let Elem := {p : Finset (Fin l) × Bool // p ∈ S_fam}
  have hM_eq : Fintype.card Elem = 2 * l.choose t := by
    rw [Fintype.card_coe, hS_card]
  have hM_pos : 0 < Fintype.card Elem := by
    rw [hM_eq]
    have hch : 0 < l.choose t := Nat.choose_pos (by omega)
    omega
  have hhalf_cnt : ∀ c : Fin l,
      2 * #(univ.filter fun q : Elem ↦ c ∈ partSet q.1) = Fintype.card Elem := by
    intro c
    let flip : Elem → Elem := fun q ↦
      ⟨(q.1.1, !q.1.2), by
        rcases mem_product.mp q.2 with ⟨hq1, _⟩
        exact mem_product.mpr ⟨hq1, mem_univ _⟩⟩
    have hflip_mem : ∀ q : Elem, c ∈ partSet (flip q).1 ↔ c ∉ partSet q.1 := by
      intro ⟨⟨A, b⟩, _⟩
      cases b <;> simp [flip, partSet]
    have hbij : #(univ.filter fun q : Elem ↦ c ∈ partSet q.1) =
        #(univ.filter fun q : Elem ↦ c ∉ partSet q.1) := by
      refine card_bij (fun q _ ↦ flip q) ?_ ?_ ?_
      · intro q hq
        rw [mem_filter] at hq ⊢
        exact ⟨mem_univ _, fun h ↦ ((hflip_mem q).mp h) hq.2⟩
      · intro q₁ _ q₂ _ heq
        have heq' := Prod.mk.inj (Subtype.ext_iff.mp heq)
        apply Subtype.ext; apply Prod.ext
        · exact heq'.1
        · have hb := heq'.2
          dsimp [flip] at hb
          cases h1 : q₁.1.2 <;> cases h2 : q₂.1.2
          · rfl
          · rw [h1, h2] at hb; simp at hb
          · rw [h1, h2] at hb; simp at hb
          · rfl
      · intro q hq
        rw [mem_filter] at hq
        refine ⟨flip q, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rcases q with ⟨⟨A, b⟩, hq_mem⟩
          cases b <;> simpa [flip, partSet] using hq.2
        · rcases q with ⟨⟨A, b⟩, hq_mem⟩
          apply Subtype.ext; simp [flip]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset Elem))
      (fun q ↦ c ∈ partSet q.1)
    rw [card_univ] at hsum
    omega
  have hhalf_not_cnt : ∀ c : Fin l,
      2 * #(univ.filter fun q : Elem ↦ c ∉ partSet q.1) = Fintype.card Elem := by
    intro c
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset Elem))
      (fun q ↦ c ∈ partSet q.1)
    rw [card_univ] at hsum
    have h1 := hhalf_cnt c
    omega
  have hpair_cnt : ∀ {c₁ c₂ : Fin l}, c₁ ≠ c₂ →
      #(univ.filter fun q : Elem ↦ c₁ ∈ partSet q.1 ∧ c₂ ∉ partSet q.1) =
        2 * (l - 2).choose (t - 1) := by
    intro c₁ c₂ hcne
    let F := univ.filter fun q : Elem ↦ c₁ ∈ partSet q.1 ∧ c₂ ∉ partSet q.1
    let F_true := F.filter fun q : Elem ↦ q.1.2 = true
    let F_false := F.filter fun q : Elem ↦ q.1.2 = false
    have hsplit : #F = #F_true + #F_false := by
      have h := card_filter_add_card_filter_not (s := F) (fun q ↦ q.1.2 = true)
      have hnot : F.filter (fun q ↦ ¬ q.1.2 = true) = F_false := by
        ext q; simp [F_false]
      rw [← hnot, h]
    have hcardT : #F_true = (l - 2).choose (t - 1) := by
      rw [← card_powersetCard_mem_notMem ht1 hcne]
      refine card_bij (fun q _ ↦ q.1.1) ?_ ?_ ?_
      · intro q hq
        rw [mem_filter] at hq
        have hqF := (mem_filter.mp hq.1).2
        have hqA := (mem_product.mp q.2).1
        dsimp only [partSet] at hqF
        rw [hq.2] at hqF
        exact mem_filter.mpr ⟨hqA, by simpa using hqF⟩
      · intro q₁ h₁ q₂ h₂ heq
        rw [mem_filter] at h₁ h₂
        exact Subtype.ext (Prod.ext heq (h₁.2.trans h₂.2.symm))
      · intro A hA
        rw [mem_filter] at hA
        refine ⟨⟨(A, true), mem_product.mpr ⟨hA.1, mem_univ _⟩⟩, ?_, rfl⟩
        simp [F_true, F, partSet, hA.2]
    have hcardF : #F_false = (l - 2).choose (t - 1) := by
      rw [← card_powersetCard_mem_notMem ht1 hcne.symm]
      refine card_bij (fun q _ ↦ q.1.1) ?_ ?_ ?_
      · intro q hq
        rw [mem_filter] at hq
        have hqF := (mem_filter.mp hq.1).2
        have hqA := (mem_product.mp q.2).1
        simp only [partSet, hq.2, Bool.false_eq_true, ↓reduceIte, mem_compl, not_not] at hqF
        exact mem_filter.mpr ⟨hqA, hqF.2, hqF.1⟩
      · intro q₁ h₁ q₂ h₂ heq
        rw [mem_filter] at h₁ h₂
        exact Subtype.ext (Prod.ext heq (h₁.2.trans h₂.2.symm))
      · intro A hA
        rw [mem_filter] at hA
        refine ⟨⟨(A, false), mem_product.mpr ⟨hA.1, mem_univ _⟩⟩, ?_, rfl⟩
        simp [F_false, F, partSet, hA.2]
    rw [hsplit, hcardT, hcardF, two_mul]
  have hfinSCC : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  let instSCC : Fintype D.SCC := Fintype.ofFinite D.SCC
  let col : ∀ C : D.SCC, (D.induce C.carrier).toSimpleGraphInclusive.Coloring (Fin l) :=
    fun C ↦ Classical.choice (scc_colorable_circumference hloop hnot C)
  let c : V → Fin l := fun v ↦ col (D.toSCC v) ⟨v, Digraph.SCC.mem_carrier_self D v⟩
  have hcol_congr : ∀ {C₁ C₂ : D.SCC} (h : C₁ = C₂) (x : V)
      (hx₁ : x ∈ C₁.carrier) (hx₂ : x ∈ C₂.carrier), col C₁ ⟨x, hx₁⟩ = col C₂ ⟨x, hx₂⟩ := by
    intro C₁ C₂ h x hx₁ hx₂
    subst h
    rfl
  have hc_ne_of_same : ∀ {u v : V}, D.Adj u v → D.toSCC u = D.toSCC v → c u ≠ c v := by
    intro u v huv hsame
    have hne : u ≠ v := hloop.ne_of_adj huv
    have hadj : (D.induce (D.toSCC u).carrier).toSimpleGraphInclusive.Adj
        ⟨u, Digraph.SCC.mem_carrier_self D u⟩ ⟨v, hsame.symm⟩ :=
      ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inl (Digraph.induce_adj.mpr huv)⟩
    have hval := (col (D.toSCC u)).valid hadj
    change col (D.toSCC u) ⟨u, Digraph.SCC.mem_carrier_self D u⟩ ≠
      col (D.toSCC u) ⟨v, hsame.symm⟩ at hval
    have hvc : col (D.toSCC u) ⟨v, hsame.symm⟩ =
        col (D.toSCC v) ⟨v, Digraph.SCC.mem_carrier_self D v⟩ :=
      hcol_congr hsame v hsame.symm (Digraph.SCC.mem_carrier_self D v)
    simpa [c, hvc] using hval
  let Ω := D.SCC → Elem
  let N : ℝ := (Fintype.card Ω : ℝ)
  have hN_pos : 0 < N := by
    have : Nonempty Elem := Fintype.card_pos_iff.mp hM_pos
    have : Nonempty Ω := ⟨fun _ ↦ Classical.arbitrary Elem⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let cutSet : Ω → Finset V := fun σ ↦ univ.filter fun v ↦ c v ∈ partSet (σ (D.toSCC v)).1
  have hsum_le : ∑ σ : Ω, dicutWeight D w (cutSet σ) (cutSet σ)ᶜ ≤ N * mac D w :=
    (sum_le_sum fun σ _ ↦ dicutWeight_compl_le_mac D w (cutSet σ)).trans (by simp [N])
  have hsum_ge :
      (totalWeight D w / 4 + totalWeight (strongCompSubdigraph D) w / (4 * (l : ℝ))) * N ≤
        ∑ σ : Ω, dicutWeight D w (cutSet σ) (cutSet σ)ᶜ := by
    rw [sum_dicutWeight_compl_eq, totalWeight_eq_sum, totalWeight_eq_sum]
    have hlhs : ((∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) / 4 +
          (∑ u : V, ∑ v : V, if (strongCompSubdigraph D).Adj u v then w u v else 0) /
            (4 * (l : ℝ))) * N =
        ∑ u : V, ∑ v : V, ((if D.Adj u v then w u v else 0) * (N / 4) +
          (if (strongCompSubdigraph D).Adj u v then w u v else 0) * (N / (4 * (l : ℝ)))) := by
      have hdiv : ((∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) / 4 +
            (∑ u : V, ∑ v : V, if (strongCompSubdigraph D).Adj u v then w u v else 0) /
              (4 * (l : ℝ))) * N =
          (∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) * (N / 4) +
            (∑ u : V, ∑ v : V, if (strongCompSubdigraph D).Adj u v then w u v else 0) *
              (N / (4 * (l : ℝ))) := by ring
      rw [hdiv, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_mul, sum_mul, ← sum_add_distrib]
    rw [hlhs]
    refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    by_cases huv : D.Adj u v
    · have hw_uv : 0 ≤ w u v := isNonnegArcWeight_iff.mp hw huv
      by_cases hsame : D.toSCC u = D.toSCC v
      · have hcne : c u ≠ c v := hc_ne_of_same huv hsame
        have hfilt : (univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            (univ.filter fun σ : Ω ↦
              c u ∈ partSet (σ (D.toSCC u)).1 ∧ c v ∉ partSet (σ (D.toSCC u)).1) := by
          ext σ; simp [cutSet, hsame]
        have hcard_Ω : Fintype.card Ω =
            Fintype.card Elem * Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem) := by
          have h := card_filter_pi_one (β := Elem) (D.toSCC u) (fun _ ↦ True)
          have huniv : (univ.filter fun _ : D.SCC → Elem ↦ True) = univ := by ext; simp
          have helem : #(univ.filter fun _ : Elem ↦ True) = Fintype.card Elem := by simp
          rw [huniv, card_univ, helem] at h
          exact h
        have hcard_ev : #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            2 * (l - 2).choose (t - 1) *
              Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem) := by
          rw [hfilt, card_filter_pi_one (β := Elem) (D.toSCC u)
            (fun q ↦ c u ∈ partSet q.1 ∧ c v ∉ partSet q.1), hpair_cnt hcne]
        have hineq_nat : (l + 1) * Fintype.card Ω ≤
            4 * l * #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) := by
          rw [hcard_Ω, hcard_ev, hM_eq]
          calc (l + 1) * (2 * l.choose t * Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem))
              = 2 * ((l + 1) * l.choose t) * Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem) :=
                by ring
            _ ≤ 2 * (4 * l * (l - 2).choose (t - 1)) *
                  Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (choose_balanced_ineq hl2))
            _ = 4 * l * (2 * (l - 2).choose (t - 1) *
                  Fintype.card ({a : D.SCC // a ≠ D.toSCC u} → Elem)) := by ring
        have hineq_real : ((l : ℝ) + 1) * N ≤
            4 * (l : ℝ) * (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) := by
          dsimp only [N]
          exact_mod_cast hineq_nat
        have hprob : (N / 4 + N / (4 * (l : ℝ))) ≤
            (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) := by
          have h4l : (0 : ℝ) < 4 * (l : ℝ) := by positivity
          rw [show N / 4 + N / (4 * (l : ℝ)) = ((l : ℝ) + 1) * N / (4 * (l : ℝ)) by
            field_simp [hl_pos.ne']]
          exact (div_le_iff₀ h4l).mpr (by linarith)
        simp only [huv, strongCompSubdigraph_adj, hsame, and_self, ite_true]
        nlinarith
      · have hfilt : (univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            (univ.filter fun σ : Ω ↦
              c u ∈ partSet (σ (D.toSCC u)).1 ∧ c v ∉ partSet (σ (D.toSCC v)).1) := by
          ext σ; simp [cutSet]
        have hcard_Ω : Fintype.card Ω = Fintype.card Elem * Fintype.card Elem *
            Fintype.card ({a : D.SCC // a ≠ D.toSCC u ∧ a ≠ D.toSCC v} → Elem) := by
          have h := card_filter_pi_two (β := Elem) hsame (fun _ ↦ True) (fun _ ↦ True)
          have huniv : (univ.filter fun _ : D.SCC → Elem ↦ True ∧ True) = univ := by ext; simp
          have helem : #(univ.filter fun _ : Elem ↦ True) = Fintype.card Elem := by simp
          rw [huniv, card_univ, helem] at h
          exact h
        have hcard_ev : 4 * #(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            Fintype.card Ω := by
          rw [hfilt, card_filter_pi_two (β := Elem) hsame
            (fun q ↦ c u ∈ partSet q.1) (fun q ↦ c v ∉ partSet q.1), hcard_Ω]
          calc 4 * (#(univ.filter fun q : Elem ↦ c u ∈ partSet q.1) *
                  #(univ.filter fun q : Elem ↦ c v ∉ partSet q.1) *
                  Fintype.card ({a : D.SCC // a ≠ D.toSCC u ∧ a ≠ D.toSCC v} → Elem))
              = (2 * #(univ.filter fun q : Elem ↦ c u ∈ partSet q.1)) *
                  (2 * #(univ.filter fun q : Elem ↦ c v ∉ partSet q.1)) *
                  Fintype.card ({a : D.SCC // a ≠ D.toSCC u ∧ a ≠ D.toSCC v} → Elem) := by ring
            _ = Fintype.card Elem * Fintype.card Elem *
                  Fintype.card ({a : D.SCC // a ≠ D.toSCC u ∧ a ≠ D.toSCC v} → Elem) := by
                rw [hhalf_cnt (c u), hhalf_not_cnt (c v)]
        have hprob : (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) = N / 4 := by
          have hcast : (4 : ℝ) *
              (#(univ.filter fun σ : Ω ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) : ℝ) = N := by
            dsimp [N]; exact_mod_cast hcard_ev
          linarith
        simp only [huv, strongCompSubdigraph_adj, hsame, and_false, ite_true, ite_false, hprob]
        linarith
    · simp [huv]
  exact le_of_mul_le_mul_right (by linarith) hN_pos

end BalancedSplitBound

/-! ### Section 5: Bounded-Circumference Main Theorem and Corollaries -/

section MainTheorems

/-- **Main bounded-circumference theorem**: if every finite acyclic weighted digraph `(H, wH)` in
$\mathcal{D}_\omega$ satisfies $\mathrm{mac}(H) \ge w(H)/4 + k \cdot w(H)^\alpha$ for some
constants $k > 0$ and $\alpha > 0$, then every finite weighted digraph `(D, w)` in
$\mathcal{D}_\omega(W)$ satisfies
$$\mathrm{mac}(D) \ge \frac{w(D)}{4} +
\frac{k}{(4k+1)\,\mathrm{circ}(D) + 1}\bigl(w(D[A_a])^\alpha + w(D[A_s])\bigr).$$ -/
theorem mac_ge_of_acyclicPowerBound {V : Type*} [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    {W k α : ℝ} (hk : 0 < k) (hα0 : 0 < α)
    (hacyc_bound : AcyclicPowerBound k α) (hω : InWeightClassOmega D w W) :
    totalWeight D w / 4 +
      (k / ((4 * k + 1) * (D.circumference : ℝ) + 1)) *
        ((totalWeight (acyclicPartSubdigraph D) w) ^ α +
          totalWeight (strongCompSubdigraph D) w) ≤ mac D w := by
  obtain ⟨hloop, hw, _⟩ := inWeightClassOmega_iff.mp hω
  have hpart := totalWeight_eq_acyclicPart_add_strongComp D w
  have heq3 := mac_acyclicPart_lower_bound hα0 hw hacyc_bound
  by_cases hacyc : D.IsAcyclic
  · have hcirc0 : D.circumference = 0 := Digraph.circumference_eq_zero_of_isAcyclic hacyc
    have hsc_bot : strongCompSubdigraph D = ⊥ := strongCompSubdigraph_eq_bot_of_isAcyclic hacyc
    have ha_eq : acyclicPartSubdigraph D = D := acyclicPartSubdigraph_eq_of_isAcyclic hacyc
    rw [hcirc0, hsc_bot, ha_eq, totalWeight_bot, add_zero]
    rw [ha_eq] at heq3
    simpa using heq3
  · have hl2 : 2 ≤ D.circumference := Digraph.two_le_circumference_of_not_isAcyclic hloop hacyc
    have hl_pos : (0 : ℝ) < (D.circumference : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq4 := mac_strongComp_lower_bound hloop hw.isNonnegArcWeight hacyc
    let l : ℝ := (D.circumference : ℝ)
    let C : ℝ := (4 * k + 1) * l + 1
    have hC_pos : 0 < C := by positivity
    have hmul_nonneg : 0 ≤ 4 * l * k + l := by positivity
    have hcomb := add_le_add heq3 (mul_le_mul_of_nonneg_left heq4 hmul_nonneg)
    have hlhs : totalWeight (acyclicPartSubdigraph D) w / 4 +
          k * (totalWeight (acyclicPartSubdigraph D) w) ^ α +
          (4 * l * k + l) *
            (totalWeight D w / 4 + totalWeight (strongCompSubdigraph D) w / (4 * l)) =
        C * (totalWeight D w / 4) +
          k * ((totalWeight (acyclicPartSubdigraph D) w) ^ α +
            totalWeight (strongCompSubdigraph D) w) := by
      have hsub : totalWeight (acyclicPartSubdigraph D) w =
          totalWeight D w - totalWeight (strongCompSubdigraph D) w := by linarith
      rw [hsub]
      dsimp [C, l] at *
      field_simp [hl_pos.ne']
      ring
    have hrhs : mac D w + (4 * l * k + l) * mac D w = C * mac D w := by
      dsimp [C, l]; ring
    rw [hlhs, hrhs] at hcomb
    have hdiv := div_le_div_of_nonneg_right hcomb hC_pos.le
    have hdiv_lhs : (C * (totalWeight D w / 4) +
          k * ((totalWeight (acyclicPartSubdigraph D) w) ^ α +
            totalWeight (strongCompSubdigraph D) w)) / C =
        totalWeight D w / 4 +
          (k / C) * ((totalWeight (acyclicPartSubdigraph D) w) ^ α +
            totalWeight (strongCompSubdigraph D) w) := by
      field_simp [hC_pos.ne']
    have hdiv_rhs : (C * mac D w) / C = mac D w := by field_simp [hC_pos.ne']
    rw [hdiv_lhs, hdiv_rhs] at hdiv
    exact hdiv

/-- **Bounded-circumference power-law corollary**: under the hypotheses of the main
bounded-circumference theorem, every finite weighted digraph `(D, w)` in $\mathcal{D}_\omega(W)$
with $\mathrm{circ}(D) \le l$ satisfies
$$\mathrm{mac}(D) \ge \frac{w(D)}{4} + \frac{k}{(4k+1)l + 1} w(D)^\alpha.$$ -/
theorem mac_ge_rpow_of_circumference_le {V : Type*} [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    {W k α : ℝ} {l : ℕ} (hk : 0 < k) (hα0 : 0 < α) (hα1 : α < 1)
    (hacyc_bound : AcyclicPowerBound k α) (hω : InWeightClassOmega D w W)
    (hcirc : D.circumference ≤ l) :
    totalWeight D w / 4 + (k / ((4 * k + 1) * (l : ℝ) + 1)) * (totalWeight D w) ^ α ≤
      mac D w := by
  obtain ⟨-, hw, _⟩ := inWeightClassOmega_iff.mp hω
  let a : ℝ := totalWeight (acyclicPartSubdigraph D) w
  let s : ℝ := totalWeight (strongCompSubdigraph D) w
  have ha_nonneg : 0 ≤ a :=
    totalWeight_nonneg (hw.isNonnegArcWeight.mono (acyclicPartSubdigraph_le D))
  have hs_nonneg : 0 ≤ s :=
    totalWeight_nonneg (hw.isNonnegArcWeight.mono (strongCompSubdigraph_le D))
  have hrpow_sub : (totalWeight D w) ^ α ≤ a ^ α + s ^ α := by
    rw [totalWeight_eq_acyclicPart_add_strongComp D w]
    exact Real.rpow_add_le_add_rpow ha_nonneg hs_nonneg hα0.le hα1.le
  have hs_le : s ^ α ≤ s := by
    rcases totalWeight_eq_zero_or_one_le (hw.mono (strongCompSubdigraph_le D)) with hs0 | hs1
    · change s = 0 at hs0
      rw [hs0, Real.zero_rpow hα0.ne']
    · exact Real.rpow_le_self_of_one_le hs1 hα1.le
  have hrpow_le : (totalWeight D w) ^ α ≤ a ^ α + s := hrpow_sub.trans (by linarith)
  have hden_pos : 0 < (4 * k + 1) * (D.circumference : ℝ) + 1 := by positivity
  have hden_le : (4 * k + 1) * (D.circumference : ℝ) + 1 ≤ (4 * k + 1) * (l : ℝ) + 1 := by
    have hcast : (D.circumference : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hcirc
    nlinarith
  have hcoeff_le : k / ((4 * k + 1) * (l : ℝ) + 1) ≤
      k / ((4 * k + 1) * (D.circumference : ℝ) + 1) :=
    div_le_div_of_nonneg_left hk.le hden_pos hden_le
  have hcoeff_nonneg : 0 ≤ k / ((4 * k + 1) * (l : ℝ) + 1) := by positivity
  have ha_pow_nonneg : 0 ≤ a ^ α + s := by
    have : 0 ≤ a ^ α := Real.rpow_nonneg ha_nonneg α
    linarith
  have hstep1 : (k / ((4 * k + 1) * (l : ℝ) + 1)) * (totalWeight D w) ^ α ≤
      (k / ((4 * k + 1) * (l : ℝ) + 1)) * (a ^ α + s) :=
    mul_le_mul_of_nonneg_left hrpow_le hcoeff_nonneg
  have hstep2 : (k / ((4 * k + 1) * (l : ℝ) + 1)) * (a ^ α + s) ≤
      (k / ((4 * k + 1) * (D.circumference : ℝ) + 1)) * (a ^ α + s) :=
    mul_le_mul_of_nonneg_right hcoeff_le ha_pow_nonneg
  have hmain := mac_ge_of_acyclicPowerBound hk hα0 hacyc_bound hω
  exact (add_le_add_right (hstep1.trans hstep2) (totalWeight D w / 4)).trans hmain

/-- Existence form of the bounded-circumference power-law corollary: for any `AcyclicPowerBound k α`
with `k > 0`, `0 < α < 1`, and any circumference bound `l : ℕ`, there exists a constant $c > 0$
depending only on `k` and `l` such that every finite loopless weighted digraph with arc weights at
least `1` and $\mathrm{circ}(D) \le l$ satisfies
$\mathrm{mac}(D) \ge w(D)/4 + c \cdot w(D)^\alpha$. -/
theorem exists_pos_mac_ge_of_acyclicPowerBound_rpow {k α : ℝ} (hk : 0 < k)
    (hα0 : 0 < α) (hα1 : α < 1) (hacyc_bound : AcyclicPowerBound k α) (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V) (w : V → V → ℝ),
        D.IsLoopless → IsGeOneArcWeight D w → D.circumference ≤ l →
          totalWeight D w / 4 + c * (totalWeight D w) ^ α ≤ mac D w := by
  refine ⟨k / ((4 * k + 1) * (l : ℝ) + 1), by positivity, fun D w hloop hw hcirc ↦ ?_⟩
  exact mac_ge_rpow_of_circumference_le hk hα0 hα1 hacyc_bound
    (inWeightClassOmega_iff.mpr ⟨hloop, hw, rfl⟩) hcirc

end MainTheorems

end Papers.arxiv_2304_10202
