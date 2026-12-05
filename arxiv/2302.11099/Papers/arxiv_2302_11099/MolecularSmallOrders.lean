module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2302_11099.Defs
public import Papers.arxiv_2302_11099.MolecularMinimum

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11099.DegreeEquations
import Papers.arxiv_2302_11099.TreeExtremals
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Minimum Harmonic-Arithmetic Molecular Trees of Exceptional Orders `n = 6, 7, 10`

Complete formalization under standard Lean axioms of the exceptional small orders `n = 6, 7, 10`
and unified classification in the characterization of molecular trees minimizing the
harmonic-arithmetic (HA) index from `arXiv:2302.11099` ("Harmonic-Arithmetic Index of
(Molecular) Trees" by A. M. Albalahi, A. Ali, A. M. Alanazi, A. A. Bhatti, and A. E. Hamza).

## Main declarations

- **Order `n = 6`**: `minMolecularTreeSix`, `instDecidableRelMinMolecularTreeSixAdj`,
  `minMolecularTreeSix_adj`, `isMolecularTree_minMolecularTreeSix`, `gammaHA_minMolecularTreeSix`,
  `harmonicArithmeticIndex_minMolecularTreeSix`, `molecularTree_six_dichotomy`,
  `molecularTree_six_harmonicArithmeticIndex_ge`,
  `molecularTree_six_harmonicArithmeticIndex_eq_iff`, `molecularTree_six_isMin_iff`.
- **Order `n = 7`**: `minMolecularTreeSeven`, `instDecidableRelMinMolecularTreeSevenAdj`,
  `minMolecularTreeSeven_adj`, `isMolecularTree_minMolecularTreeSeven`,
  `gammaHA_minMolecularTreeSeven`, `harmonicArithmeticIndex_minMolecularTreeSeven`,
  `molecularTree_seven_dichotomy`, `molecularTree_seven_harmonicArithmeticIndex_ge`,
  `molecularTree_seven_harmonicArithmeticIndex_eq_iff`, `molecularTree_seven_isMin_iff`.
- **Order `n = 10`**: `minMolecularTreeTen`, `instDecidableRelMinMolecularTreeTenAdj`,
  `minMolecularTreeTen_adj`, `isMolecularTree_minMolecularTreeTen`, `gammaHA_minMolecularTreeTen`,
  `harmonicArithmeticIndex_minMolecularTreeTen`, `molecularTree_ten_gammaHA_gt_of_not_iso`,
  `molecularTree_ten_harmonicArithmeticIndex_ge`,
  `molecularTree_ten_harmonicArithmeticIndex_eq_iff`, `molecularTree_ten_isMin_iff`.
- **Unified Theorem 2.2 classification**:
  `molecularTree_min_harmonicArithmeticIndex_classification` and `exists_min_molecularTree`.

## Source correspondence

Corresponds to `CM-Template.tex` (`arXiv:2302.11099`), Section 2,
Theorem 2.2 (unlabelled `\begin{theorem}`, lines 417--438):
- Statement and Figure 1(a)--(c) (, lines 436, 441--446): `minMolecularTreeSix`,
  `minMolecularTreeSeven`, `minMolecularTreeTen`, their HA-minimization equivalences, and the
  unified classification `molecularTree_min_harmonicArithmeticIndex_classification`.
- Proofs for `n = 6` (, lines 489--493), `n = 7` (, lines 501--503),
  and `n = 10` (, lines 505--520): the dichotomy, `gammaHA`, and optimality
  characterizations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### Combinatorial and Degree-Multiplicity Helpers -/

private def IsLeafAt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a u : V) : Prop := G.degree a = 1 ∧ G.Adj a u ∧ ∀ z : V, G.Adj a z ↔ z = u

section GraphHelpers
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_le_degreeCount {S : Finset V} {d : ℕ} (h : ∀ x ∈ S, G.degree x = d) :
    S.card ≤ G.degreeCount d := by
  rw [G.degreeCount_def]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hx⟩
private lemma one_le_degreeCount_of_degree_eq {v : V} {d : ℕ} (hv : G.degree v = d) :
    1 ≤ G.degreeCount d := by
  classical simpa using card_le_degreeCount (G := G) (S := {v}) (by simp [hv])
private lemma degree_ne_of_degreeCount_eq_zero {d : ℕ} (hd : G.degreeCount d = 0) (v : V) :
    G.degree v ≠ d := fun hv ↦ by have := one_le_degreeCount_of_degree_eq hv; omega
private lemma existsUnique_of_degreeCount_eq_one {d : ℕ} (hd : G.degreeCount d = 1) :
    ∃! u : V, G.degree u = d := by
  rw [G.degreeCount_def, Finset.card_eq_one] at hd; obtain ⟨u, hu⟩ := hd
  have hiff : ∀ v : V, G.degree v = d ↔ v = u := fun v ↦ by
    simpa [Finset.mem_singleton] using congrArg (v ∈ ·) hu
  exact ⟨u, (hiff u).mpr rfl, fun v hv ↦ (hiff v).mp hv⟩
private lemma exists_pair_of_degreeCount_eq_two {d : ℕ} (hd : G.degreeCount d = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.degree u₁ = d ∧ G.degree u₂ = d ∧
      ∀ v : V, G.degree v = d ↔ v = u₁ ∨ v = u₂ := by
  classical
  rw [G.degreeCount_def, Finset.card_eq_two] at hd; obtain ⟨u₁, u₂, hne, hset⟩ := hd
  have hiff : ∀ v : V, G.degree v = d ↔ v = u₁ ∨ v = u₂ := fun v ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using congrArg (v ∈ ·) hset
  exact ⟨u₁, u₂, hne, (hiff u₁).mpr (Or.inl rfl), (hiff u₂).mpr (Or.inr rfl), hiff⟩

private lemma mem_edgeDegreeFilter {u v : V} (huv : G.Adj u v) {i j : ℕ}
    (hu : G.degree u = i) (hv : G.degree v = j) :
    s(u, v) ∈ G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(i, j)) := by
  refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, ?_⟩
  change s(G.degree u, G.degree v) = s(i, j); rw [hu, hv]
private lemma one_le_edgeDegreeCount_of_adj {u v : V} (huv : G.Adj u v) {i j : ℕ}
    (hu : G.degree u = i) (hv : G.degree v = j) : 1 ≤ G.edgeDegreeCount i j := by
  rw [G.edgeDegreeCount_def]
  exact Finset.one_le_card.mpr ⟨s(u, v), mem_edgeDegreeFilter huv hu hv⟩
private lemma not_adj_of_edgeDegreeCount_eq_zero {i j : ℕ} (hzero : G.edgeDegreeCount i j = 0)
    {u v : V} (huv : G.Adj u v) (hu : G.degree u = i) (hv : G.degree v = j) : False := by
  have := one_le_edgeDegreeCount_of_adj huv hu hv; omega
private lemma two_le_edgeDegreeCount_of_adj_pair {u v₁ v₂ : V} {i j : ℕ} (h₁ : G.Adj u v₁)
    (h₂ : G.Adj u v₂) (hne : v₁ ≠ v₂) (hu : G.degree u = i) (hv₁ : G.degree v₁ = j)
    (hv₂ : G.degree v₂ = j) : 2 ≤ G.edgeDegreeCount i j := by
  classical
  have hne_e : s(u, v₁) ≠ s(u, v₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hne rfl
    · exact G.ne_of_adj h₂ rfl
  rw [G.edgeDegreeCount_def, ← Finset.card_pair hne_e]
  refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_insert.mp he with rfl | he'
  · exact mem_edgeDegreeFilter h₁ hu hv₁
  · exact Finset.mem_singleton.mp he' ▸ mem_edgeDegreeFilter h₂ hu hv₂
private lemma exists_adj_of_edgeDegreeCount_pos {i j : ℕ} (hpos : 0 < G.edgeDegreeCount i j) :
    ∃ u v : V, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j := by
  rw [G.edgeDegreeCount_def, Finset.card_pos] at hpos
  obtain ⟨e, he⟩ := hpos; obtain ⟨he_edge, hmap⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
    have huv := G.mem_edgeFinset.mp he_edge; change s(G.degree u, G.degree v) = s(i, j) at hmap
    rcases Sym2.eq_iff.mp hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, huv, hu, hv⟩
    · exact ⟨v, u, huv.symm, hv, hu⟩
private lemma edgeDegreeFilter_subset {i j : ℕ} {E : Finset (Sym2 V)}
    (h : ∀ u v : V, G.Adj u v → G.degree u = i → G.degree v = j → s(u, v) ∈ E) :
    G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(i, j)) ⊆ E := by
  intro e he; obtain ⟨he_in, hmap⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
    have huv := G.mem_edgeFinset.mp he_in; change s(G.degree u, G.degree v) = s(i, j) at hmap
    rcases Sym2.eq_iff.mp hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact h u v huv hu hv
    · rw [Sym2.eq_swap]; exact h v u huv.symm hv hu
private lemma edgeDegreeCount_self_eq_zero_of_degreeCount_le_one {d : ℕ}
    (hd : G.degreeCount d ≤ 1) : G.edgeDegreeCount d d = 0 := by
  classical
  by_contra h
  obtain ⟨u, v, huv, hu, hv⟩ := exists_adj_of_edgeDegreeCount_pos (Nat.pos_of_ne_zero h)
  have h2 : 2 ≤ G.degreeCount d := by
    rw [← Finset.card_pair (G.ne_of_adj huv)]; exact card_le_degreeCount (by simp [hu, hv])
  omega
private lemma edgeDegreeCount_self_le_one_of_degreeCount_le_two {d : ℕ}
    (hd : G.degreeCount d ≤ 2) : G.edgeDegreeCount d d ≤ 1 := by
  classical
  by_cases h1 : G.degreeCount d ≤ 1
  · rw [edgeDegreeCount_self_eq_zero_of_degreeCount_le_one h1]; omega
  · obtain ⟨u₁, u₂, _, _, _, hiff⟩ :=
      exists_pair_of_degreeCount_eq_two (G := G) (d := d) (by omega)
    rw [G.edgeDegreeCount_def]
    refine (Finset.card_le_card (edgeDegreeFilter_subset (E := {s(u₁, u₂)}) ?_)).trans (by simp)
    intro x y hxy hx hy; have hne := G.ne_of_adj hxy; rw [Finset.mem_singleton, Sym2.eq_iff]
    rcases (hiff x).mp hx with rfl | rfl <;> rcases (hiff y).mp hy with rfl | rfl <;> simp_all

private lemma molecularTree_degree_bounds (hM : IsMolecularTree G) (hc : 2 ≤ Fintype.card V)
    (x : V) : 1 ≤ G.degree x ∧ G.degree x ≤ 4 :=
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hc
  ⟨hM.isTree.connected.one_le_degree_of_nontrivial x, hM.degree_le_four x⟩
private lemma molecularTree_eqs (hM : IsMolecularTree G) (hc : 3 ≤ Fintype.card V) :
    G.degreeCount 1 + G.degreeCount 2 + G.degreeCount 3 + G.degreeCount 4 = Fintype.card V ∧
      G.degreeCount 2 + 2 * G.degreeCount 3 + 3 * G.degreeCount 4 = Fintype.card V - 2 ∧
      G.edgeDegreeCount 1 2 + G.edgeDegreeCount 1 3 + G.edgeDegreeCount 1 4 = G.degreeCount 1 ∧
      G.edgeDegreeCount 1 2 + 2 * G.edgeDegreeCount 2 2 + G.edgeDegreeCount 2 3 +
        G.edgeDegreeCount 2 4 = 2 * G.degreeCount 2 ∧
      G.edgeDegreeCount 1 3 + G.edgeDegreeCount 2 3 + 2 * G.edgeDegreeCount 3 3 +
        G.edgeDegreeCount 3 4 = 3 * G.degreeCount 3 ∧
      G.edgeDegreeCount 1 4 + G.edgeDegreeCount 2 4 + G.edgeDegreeCount 3 4 +
        2 * G.edgeDegreeCount 4 4 = 4 * G.degreeCount 4 := by
  have hm11 := Connected.edgeDegreeCount_one_one_eq_zero hM.isTree.connected hc
  have he1 := molecularTree_edgeDegreeCount_one_eq hM
  exact ⟨molecularTree_sum_degreeCount hM (by omega),
    molecularTree_degreeCount_two_three_four_eq hM (by omega), by omega,
    molecularTree_edgeDegreeCount_two_eq hM, molecularTree_edgeDegreeCount_three_eq hM,
    molecularTree_edgeDegreeCount_four_eq hM⟩

private lemma adj_iff_eq_of_degree_eq_one {x r : V} (hdeg : G.degree x = 1) (hxr : G.Adj x r)
    (y : V) : G.Adj x y ↔ y = r := by
  obtain ⟨z, _, hz⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hdeg
  obtain rfl : z = r := (hz r hxr).symm; exact ⟨fun hy ↦ hz y hy, fun hy ↦ hy ▸ hxr⟩
private lemma degree_two_other_neighbor {u v : V} (hu : G.degree u = 2) (huv : G.Adj u v) :
    ∃ w : V, w ≠ v ∧ G.Adj u w ∧ (∀ z : V, G.Adj u z ↔ z = v ∨ z = w) := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hu])
  have hm := Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)
  have hnu : G.neighborFinset u = {v, w} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u v).mpr huv), hw]
  exact ⟨w, hm.1, (G.mem_neighborFinset u w).mp hm.2,
    fun z ↦ by simp [← G.mem_neighborFinset, hnu]⟩
private lemma degree_three_other_neighbors {u v : V} (hu : G.degree u = 3) (huv : G.Adj u v) :
    ∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ b₁ ≠ v ∧ b₂ ≠ v ∧ G.Adj u b₁ ∧ G.Adj u b₂ ∧
      (∀ z : V, G.Adj u z ↔ z = v ∨ z = b₁ ∨ z = b₂) := by
  classical
  obtain ⟨b₁, b₂, hb₁₂, hb⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hu])
  have hm₁ := Finset.mem_erase.mp (hb ▸ Finset.mem_insert_self b₁ {b₂})
  have hm₂ := Finset.mem_erase.mp (hb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
  have hnu : G.neighborFinset u = {v, b₁, b₂} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u v).mpr huv), hb]
  exact ⟨b₁, b₂, hb₁₂, hm₁.1, hm₂.1, (G.mem_neighborFinset u b₁).mp hm₁.2,
    (G.mem_neighborFinset u b₂).mp hm₂.2, fun z ↦ by simp [← G.mem_neighborFinset, hnu]⟩
private lemma degree_four_three_leaves {u v : V} (hu_deg : G.degree u = 4) (huv : G.Adj u v)
    (hleaf : ∀ x : V, G.Adj u x → x ≠ v → G.degree x = 1) :
    ∃ a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      (∀ z : V, G.Adj u z ↔ z = v ∨ z = a₁ ∨ z = a₂ ∨ z = a₃) ∧
      IsLeafAt G a₁ u ∧ IsLeafAt G a₂ u ∧ IsLeafAt G a₃ u := by
  classical
  obtain ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, heq⟩ := Finset.card_eq_three.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hu_deg])
  have hnu : G.neighborFinset u = {v, a₁, a₂, a₃} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u v).mpr huv), heq]
  have hprop : ∀ a ∈ ({a₁, a₂, a₃} : Finset V), IsLeafAt G a u := fun a ha ↦ by
    have hin := Finset.mem_erase.mp (heq ▸ ha)
    have hua := (G.mem_neighborFinset u a).mp hin.2
    have hdeg := hleaf a hua hin.1
    exact ⟨hdeg, hua.symm, adj_iff_eq_of_degree_eq_one hdeg hua.symm⟩
  exact ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, fun z ↦ by simp [← G.mem_neighborFinset, hnu],
    hprop a₁ (by simp), hprop a₂ (by simp), hprop a₃ (by simp)⟩
private lemma unique_four_partner {d d' : ℕ} (hc : 2 ≤ Fintype.card V) (hM : IsMolecularTree G)
    (hn4 : G.degreeCount 4 = 1) (hnd : G.degreeCount d = 1) (hnd' : G.degreeCount d' = 0)
    (hm : G.edgeDegreeCount d 4 = 1) (hd_ne : d ≠ 4)
    (hd_exhaust : ∀ k, 1 ≤ k → k ≤ 4 → k ≠ 4 → k ≠ d → k ≠ d' → k = 1) :
    ∃ u₀ u₁ a₁ a₂ a₃ : V, u₀ ≠ u₁ ∧ G.degree u₀ = 4 ∧ G.degree u₁ = d ∧ G.Adj u₀ u₁ ∧
      (∀ x : V, x ≠ u₀ → x ≠ u₁ → G.degree x = 1) ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      (∀ z : V, G.Adj u₀ z ↔ z = u₁ ∨ z = a₁ ∨ z = a₂ ∨ z = a₃) ∧
      IsLeafAt G a₁ u₀ ∧ IsLeafAt G a₂ u₀ ∧ IsLeafAt G a₃ u₀ := by
  obtain ⟨u₀, hu₀_deg, hu₀_uniq⟩ := existsUnique_of_degreeCount_eq_one hn4
  obtain ⟨u₁, hu₁_deg, hu₁_uniq⟩ := existsUnique_of_degreeCount_eq_one hnd
  have hu₀₁_ne : u₀ ≠ u₁ := fun h ↦ hd_ne (hu₁_deg.symm.trans (h ▸ hu₀_deg))
  have hu₀₁_adj : G.Adj u₀ u₁ := by
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      exists_adj_of_edgeDegreeCount_pos (G := G) (i := d) (j := 4) (by omega)
    rw [← hu₀_uniq y hy, ← hu₁_uniq x hx]; exact hxy.symm
  have hleaf : ∀ x : V, x ≠ u₀ → x ≠ u₁ → G.degree x = 1 := fun x hx₀ hx₁ ↦ by
    obtain ⟨h1, h4⟩ := molecularTree_degree_bounds hM hc x
    exact hd_exhaust _ h1 h4 (fun h ↦ hx₀ (hu₀_uniq x h)) (fun h ↦ hx₁ (hu₁_uniq x h))
      (degree_ne_of_degreeCount_eq_zero hnd' x)
  obtain ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, hu₀_iff, hp₁, hp₂, hp₃⟩ :=
    degree_four_three_leaves hu₀_deg hu₀₁_adj fun x hux hxv ↦ hleaf x (G.ne_of_adj hux).symm hxv
  exact ⟨u₀, u₁, a₁, a₂, a₃, hu₀₁_ne, hu₀_deg, hu₁_deg, hu₀₁_adj, hleaf, ha₁₂, ha₁₃, ha₂₃,
    hu₀_iff, hp₁, hp₂, hp₃⟩
end GraphHelpers

private lemma nodup_append_sep {V : Type*} (P : V → Prop) {l₁ l₂ : List V}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hp₁ : ∀ x ∈ l₁, P x) (hp₂ : ∀ y ∈ l₂, ¬ P y) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx y hy hxy ↦ hp₂ y hy (hxy ▸ hp₁ x hx)⟩

section FinIsoHelpers
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}

private lemma nonempty_iso_of_fn [Fintype V] {M : SimpleGraph (Fin k)}
    (hinj : Function.Injective f) (hcard : Fintype.card V = k)
    (hadj : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ M.Adj i j) : Nonempty (G ≃g M) :=
  ⟨({ toEquiv := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
      map_rel_iff' := fun {i j} ↦ hadj i j } : M ≃g G).symm⟩
private lemma leaf_adj_iff (hinj : Function.Injective f) {a : V} (p : Fin k) {j : Fin k}
    {P : Fin k → Prop} (ha : ∀ z, G.Adj a z ↔ z = f p) (hP : ∀ m, (m = p) ↔ P m) :
    G.Adj a (f j) ↔ P j := (ha _).trans (hinj.eq_iff.trans (hP j))
private lemma deg2_adj_iff (hinj : Function.Injective f) {u : V} (p₁ p₂ : Fin k) {j : Fin k}
    {P : Fin k → Prop} (hu : ∀ z, G.Adj u z ↔ z = f p₁ ∨ z = f p₂)
    (hP : ∀ m, (m = p₁ ∨ m = p₂) ↔ P m) : G.Adj u (f j) ↔ P j := by
  rw [hu, hinj.eq_iff, hinj.eq_iff]; exact hP j
private lemma deg3_adj_iff (hinj : Function.Injective f) {u : V} (p₁ p₂ p₃ : Fin k) {j : Fin k}
    {P : Fin k → Prop} (hu : ∀ z, G.Adj u z ↔ z = f p₁ ∨ z = f p₂ ∨ z = f p₃)
    (hP : ∀ m, (m = p₁ ∨ m = p₂ ∨ m = p₃) ↔ P m) : G.Adj u (f j) ↔ P j := by
  rw [hu, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]; exact hP j
private lemma deg4_adj_iff (hinj : Function.Injective f) {u : V} (p₁ p₂ p₃ p₄ : Fin k)
    {j : Fin k} {P : Fin k → Prop}
    (hu : ∀ z, G.Adj u z ↔ z = f p₁ ∨ z = f p₂ ∨ z = f p₃ ∨ z = f p₄)
    (hP : ∀ m, (m = p₁ ∨ m = p₂ ∨ m = p₃ ∨ m = p₄) ↔ P m) : G.Adj u (f j) ↔ P j := by
  rw [hu, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]; exact hP j
end FinIsoHelpers

private lemma not_triangle_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  classical
  exact hT.isAcyclic.cliqueFree_three {u, v, w} (G.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
private lemma eq_of_common_neighbors_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u₁ u₂ w₁ w₂ : V} (hu : u₁ ≠ u₂) (h11 : G.Adj u₁ w₁) (h12 : G.Adj w₁ u₂)
    (h21 : G.Adj u₁ w₂) (h22 : G.Adj w₂ u₂) : w₁ = w₂ := by
  let p₁ : G.Walk u₁ u₂ := Walk.cons h11 (Walk.cons h12 Walk.nil)
  let p₂ : G.Walk u₁ u₂ := Walk.cons h21 (Walk.cons h22 Walk.nil)
  have hp₁ : p₁.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]; simp [G.ne_of_adj h12, G.ne_of_adj h11, hu]
  have hp₂ : p₂.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]; simp [G.ne_of_adj h22, G.ne_of_adj h21, hu]
  simpa [p₁, p₂] using congrArg Walk.support ((hT.existsUnique_path u₁ u₂).unique hp₁ hp₂)
private lemma isMolecularTree_of_fin {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 4) (hedge : #G.edgeFinset = k)
    (hreach : ∀ v : Fin (k + 1), G.Reachable 0 v) : IsMolecularTree G := by
  rw [isMolecularTree_iff_forall_degree_le_four]; refine ⟨?_, hdeg⟩
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← G.edgeFinset_card, Fintype.card_fin, hedge]
  exact ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, rfl⟩
private lemma min_char {V : Type*} [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = k) {M : SimpleGraph (Fin k)} [DecidableRel M.Adj]
    (hMM : IsMolecularTree M) {val : ℝ} (hval : harmonicArithmeticIndex M = val)
    (hlt : ∀ {H : SimpleGraph V} [DecidableRel H.Adj],
      IsMolecularTree H → ¬ Nonempty (H ≃g M) → val < harmonicArithmeticIndex H)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    (val ≤ harmonicArithmeticIndex G) ∧ (harmonicArithmeticIndex G = val ↔ Nonempty (G ≃g M)) ∧
      ((∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
        Nonempty (G ≃g M)) := by
  have hge_any : ∀ {H : SimpleGraph V} [DecidableRel H.Adj],
      IsMolecularTree H → val ≤ harmonicArithmeticIndex H := fun {H} _ hMH ↦ by
    by_cases hiso : Nonempty (H ≃g M)
    · obtain ⟨e⟩ := hiso; rw [Iso.harmonicArithmeticIndex_eq e, hval]
    · exact (hlt hMH hiso).le
  have hge : val ≤ harmonicArithmeticIndex G := hge_any hM
  have heq_iff : harmonicArithmeticIndex G = val ↔ Nonempty (G ≃g M) :=
    ⟨fun heq ↦ by by_contra hnot; exact (hlt hM hnot).ne' heq,
      fun ⟨e⟩ ↦ by rw [Iso.harmonicArithmeticIndex_eq e, hval]⟩
  refine ⟨hge, heq_iff, ⟨fun hmin ↦ ?_, fun ⟨e⟩ H _ hMH ↦ ?_⟩⟩
  · classical
    let isoH₀ := SimpleGraph.Iso.comap (Fintype.equivFinOfCardEq hcard) M
    exact heq_iff.mp (le_antisymm ((hmin _ ((Iso.isMolecularTree_iff isoH₀).mpr hMM)).trans_eq
      ((Iso.harmonicArithmeticIndex_eq isoH₀).trans hval)) hge)
  · rw [Iso.harmonicArithmeticIndex_eq e, hval]; exact hge_any hMH

/-! ### 1. Exceptional Order `n = 6` -/

/-- The unique molecular tree on `6` vertices minimizing the harmonic-arithmetic index: vertex `0`
has degree `4` (adjacent to `1, 2, 3, 4`) and vertex `1` has degree `2` (adjacent to `0, 5`), with
leaves `2, 3, 4, 5`. -/
def minMolecularTreeSix : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency instance for `minMolecularTreeSix`. -/
instance instDecidableRelMinMolecularTreeSixAdj : DecidableRel minMolecularTreeSix.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5)))

/-- Explicit adjacency characterization for `minMolecularTreeSix`. -/
theorem minMolecularTreeSix_adj (u v : Fin 6) : minMolecularTreeSix.Adj u v ↔
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) := Iff.rfl

/-- The graph `minMolecularTreeSix` is a molecular tree. -/
theorem isMolecularTree_minMolecularTreeSix : IsMolecularTree minMolecularTreeSix := by
  refine isMolecularTree_of_fin (by decide) (by decide) fun v ↦ ?_
  fin_cases v; · exact Reachable.refl 0
  all_goals first
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))

/-- Evaluation of the excess `gammaHA` on `minMolecularTreeSix`: `gammaHA = 17 / 45`. -/
theorem gammaHA_minMolecularTreeSix : gammaHA minMolecularTreeSix = 17 / 45 := by
  let M := minMolecularTreeSix
  rw [gammaHA_def, show M.edgeDegreeCount 1 2 = 1 by decide,
    show M.edgeDegreeCount 1 3 = 0 by decide, show M.edgeDegreeCount 2 2 = 0 by decide,
    show M.edgeDegreeCount 2 3 = 0 by decide, show M.edgeDegreeCount 2 4 = 1 by decide,
    show M.edgeDegreeCount 3 3 = 0 by decide, show M.edgeDegreeCount 3 4 = 0 by decide]; norm_num

/-- The harmonic-arithmetic index of `minMolecularTreeSix` equals `832 / 225`. -/
theorem harmonicArithmeticIndex_minMolecularTreeSix :
    harmonicArithmeticIndex minMolecularTreeSix = 832 / 225 := by
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA isMolecularTree_minMolecularTreeSix
      (by simp), gammaHA_minMolecularTreeSix, Fintype.card_fin]; norm_num

private lemma nonempty_iso_minMolecularTreeSix {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hM : IsMolecularTree G)
    (hn4 : G.degreeCount 4 = 1) (hn3 : G.degreeCount 3 = 0) (hn2 : G.degreeCount 2 = 1)
    (hm24 : G.edgeDegreeCount 2 4 = 1) : Nonempty (G ≃g minMolecularTreeSix) := by
  classical
  obtain ⟨u₀, u₁, a₁, a₂, a₃, hu₀₁_ne, hu₀_deg, hu₁_deg, hu₀₁_adj, hdeg_leaf, ha₁₂, ha₁₃, ha₂₃,
      hu₀_iff, ⟨ha₁_deg, ha₁_u₀, ha₁_iff⟩, ⟨ha₂_deg, ha₂_u₀, ha₂_iff⟩,
      ⟨ha₃_deg, ha₃_u₀, ha₃_iff⟩⟩ :=
    unique_four_partner (by omega) hM hn4 hn2 hn3 hm24 (by decide) (by omega)
  obtain ⟨ℓ, hℓ_ne_u₀, hu₁ℓ, hu₁_iff⟩ := degree_two_other_neighbor hu₁_deg hu₀₁_adj.symm
  have hℓ_deg := hdeg_leaf ℓ hℓ_ne_u₀ (G.ne_of_adj hu₁ℓ).symm
  have hℓ_iff := adj_iff_eq_of_degree_eq_one hℓ_deg hu₁ℓ.symm
  have hleaves : [a₁, a₂, a₃, ℓ].Nodup :=
    nodup_append_sep (G.Adj · u₀) (l₁ := [a₁, a₂, a₃]) (l₂ := [ℓ]) (by simp [ha₁₂, ha₁₃, ha₂₃])
      (by simp) (by simp [ha₁_u₀, ha₂_u₀, ha₃_u₀]) (by simp [hℓ_iff, hu₀₁_ne])
  have hnodup : [u₀, u₁, a₁, a₂, a₃, ℓ].Nodup :=
    nodup_append_sep (2 ≤ G.degree ·) (l₁ := [u₀, u₁]) (l₂ := [a₁, a₂, a₃, ℓ])
      (by simp [hu₀₁_ne]) hleaves (by simp [hu₀_deg, hu₁_deg])
      (by simp [ha₁_deg, ha₂_deg, ha₃_deg, hℓ_deg])
  let f : Fin 6 → V := [u₀, u₁, a₁, a₂, a₃, ℓ].get
  have hinj : Function.Injective f := List.nodup_iff_injective_get.mp hnodup
  refine nonempty_iso_of_fn hinj hcard fun i j ↦ ?_
  fin_cases i
  · exact deg4_adj_iff hinj 1 2 3 4 hu₀_iff (by decide)
  · exact deg2_adj_iff hinj 0 5 hu₁_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₁_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₂_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₃_iff (by decide)
  · exact leaf_adj_iff hinj 1 hℓ_iff (by decide)

/-- Every molecular tree `G` of order `6` is either isomorphic to `pathGraph 6`, isomorphic to
`minMolecularTreeSix`, or satisfies `3 ≤ G.edgeDegreeCount 1 2 + G.edgeDegreeCount 1 3`. -/
theorem molecularTree_six_dichotomy {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hM : IsMolecularTree G) :
    Nonempty (G ≃g pathGraph 6) ∨ Nonempty (G ≃g minMolecularTreeSix) ∨
      3 ≤ G.edgeDegreeCount 1 2 + G.edgeDegreeCount 1 3 := by
  obtain ⟨hsum, h234, he1, he2, he3, he4⟩ := molecularTree_eqs hM (by omega)
  rw [hcard] at hsum h234
  rcases Nat.eq_zero_or_pos (G.degreeCount 4) with hn4 | hn4
  · rcases Nat.eq_zero_or_pos (G.degreeCount 3) with hn3 | hn3
    · left
      obtain ⟨e⟩ := hM.isTree.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
        have := hM.degree_le_four v; have := degree_ne_of_degreeCount_eq_zero hn3 v
        have := degree_ne_of_degreeCount_eq_zero hn4 v; omega
      rw [hcard] at e; exact ⟨e⟩
    · right; right; omega
  · right; left
    have hm44 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := G) (d := 4) (by omega)
    have hm22 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := G) (d := 2) (by omega)
    rw [hm22] at he2; rw [hm44] at he4
    have hm24 : G.edgeDegreeCount 2 4 = 1 := by
      generalize G.degreeCount 1 = n1, G.degreeCount 2 = n2, G.degreeCount 3 = n3,
        G.degreeCount 4 = n4, G.edgeDegreeCount 1 2 = m12, G.edgeDegreeCount 1 3 = m13,
        G.edgeDegreeCount 1 4 = m14, G.edgeDegreeCount 2 3 = m23, G.edgeDegreeCount 2 4 = m24,
        G.edgeDegreeCount 3 3 = m33, G.edgeDegreeCount 3 4 = m34 at *
      have : n4 = 1 := by omega
      omega
    exact nonempty_iso_minMolecularTreeSix hcard hM (by omega) (by omega) (by omega) hm24

private lemma six_lt {V : Type*} [Fintype V] (hcard : Fintype.card V = 6) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hM : IsMolecularTree G) (hnot : ¬ Nonempty (G ≃g minMolecularTreeSix)) :
    (832 / 225 : ℝ) < harmonicArithmeticIndex G := by
  rcases molecularTree_six_dichotomy hcard hM with hp | hiso | h3
  · obtain ⟨e⟩ := hp
    rw [Iso.harmonicArithmeticIndex_eq e, harmonicArithmeticIndex_pathGraph (by decide)]; norm_num
  · exact False.elim (hnot hiso)
  · rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM (by omega), hcard, gammaHA_def]
    have hnn := fun i j ↦ Nat.cast_nonneg (α := ℝ) (G.edgeDegreeCount i j)
    have hsum : (3 : ℝ) ≤ (G.edgeDegreeCount 1 2 : ℝ) + (G.edgeDegreeCount 1 3 : ℝ) := by
      exact_mod_cast h3
    linarith [hnn 1 2, hnn 1 3, hnn 2 2, hnn 2 3, hnn 2 4, hnn 3 3, hnn 3 4]

/-- Every molecular tree of order `6` has harmonic-arithmetic index at least `832 / 225`. -/
theorem molecularTree_six_harmonicArithmeticIndex_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hM : IsMolecularTree G) :
    (832 / 225 : ℝ) ≤ harmonicArithmeticIndex G :=
  (min_char hcard isMolecularTree_minMolecularTreeSix harmonicArithmeticIndex_minMolecularTreeSix
    (six_lt hcard) hM).1

/-- A molecular tree of order `6` has harmonic-arithmetic index equal to `832 / 225` if and only
if it is isomorphic to `minMolecularTreeSix`. -/
theorem molecularTree_six_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 6)
    (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G = 832 / 225 ↔ Nonempty (G ≃g minMolecularTreeSix) :=
  (min_char hcard isMolecularTree_minMolecularTreeSix harmonicArithmeticIndex_minMolecularTreeSix
    (six_lt hcard) hM).2.1

/-- Among all molecular trees on a `6`-element vertex type `V`, `G` minimizes the
harmonic-arithmetic index if and only if `G` is isomorphic to `minMolecularTreeSix`. -/
theorem molecularTree_six_isMin_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
      Nonempty (G ≃g minMolecularTreeSix) :=
  (min_char hcard isMolecularTree_minMolecularTreeSix harmonicArithmeticIndex_minMolecularTreeSix
    (six_lt hcard) hM).2.2

/-! ### 2. Exceptional Order `n = 7` -/

/-- The unique molecular tree on `7` vertices minimizing the harmonic-arithmetic index: vertex `0`
has degree `4` (adjacent to `1, 2, 3, 4`) and vertex `1` has degree `3` (adjacent to `0, 5, 6`),
with leaves `2, 3, 4, 5, 6`. -/
def minMolecularTreeSeven : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency instance for `minMolecularTreeSeven`. -/
instance instDecidableRelMinMolecularTreeSevenAdj : DecidableRel minMolecularTreeSeven.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6)))

/-- Explicit adjacency characterization for `minMolecularTreeSeven`. -/
theorem minMolecularTreeSeven_adj (u v : Fin 7) : minMolecularTreeSeven.Adj u v ↔
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) := Iff.rfl

/-- The graph `minMolecularTreeSeven` is a molecular tree. -/
theorem isMolecularTree_minMolecularTreeSeven : IsMolecularTree minMolecularTreeSeven := by
  refine isMolecularTree_of_fin (by decide) (by decide) fun v ↦ ?_
  fin_cases v; · exact Reachable.refl 0
  all_goals first
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))

/-- Evaluation of the excess `gammaHA` on `minMolecularTreeSeven`: `gammaHA = 783 / 2450`. -/
theorem gammaHA_minMolecularTreeSeven : gammaHA minMolecularTreeSeven = 783 / 2450 := by
  let M := minMolecularTreeSeven
  rw [gammaHA_def, show M.edgeDegreeCount 1 2 = 0 by decide,
    show M.edgeDegreeCount 1 3 = 2 by decide, show M.edgeDegreeCount 2 2 = 0 by decide,
    show M.edgeDegreeCount 2 3 = 0 by decide, show M.edgeDegreeCount 2 4 = 0 by decide,
    show M.edgeDegreeCount 3 3 = 0 by decide, show M.edgeDegreeCount 3 4 = 1 by decide]; norm_num

/-- The harmonic-arithmetic index of `minMolecularTreeSeven` equals `10779 / 2450`. -/
theorem harmonicArithmeticIndex_minMolecularTreeSeven :
    harmonicArithmeticIndex minMolecularTreeSeven = 10779 / 2450 := by
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA isMolecularTree_minMolecularTreeSeven
      (by simp), gammaHA_minMolecularTreeSeven, Fintype.card_fin]; norm_num

private lemma nonempty_iso_minMolecularTreeSeven {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 7) (hM : IsMolecularTree G)
    (hn4 : G.degreeCount 4 = 1) (hn3 : G.degreeCount 3 = 1) (hn2 : G.degreeCount 2 = 0)
    (hm34 : G.edgeDegreeCount 3 4 = 1) : Nonempty (G ≃g minMolecularTreeSeven) := by
  classical
  obtain ⟨u₀, u₁, a₁, a₂, a₃, hu₀₁_ne, hu₀_deg, hu₁_deg, hu₀₁_adj, hdeg_leaf, ha₁₂, ha₁₃, ha₂₃,
      hu₀_iff, ⟨ha₁_deg, ha₁_u₀, ha₁_iff⟩, ⟨ha₂_deg, ha₂_u₀, ha₂_iff⟩,
      ⟨ha₃_deg, ha₃_u₀, ha₃_iff⟩⟩ :=
    unique_four_partner (by omega) hM hn4 hn3 hn2 hm34 (by decide) (by omega)
  obtain ⟨b₁, b₂, hb₁₂, hb₁_ne_u₀, hb₂_ne_u₀, hu₁b₁, hu₁b₂, hu₁_iff⟩ :=
    degree_three_other_neighbors hu₁_deg hu₀₁_adj.symm
  have hb₁_deg := hdeg_leaf b₁ hb₁_ne_u₀ (G.ne_of_adj hu₁b₁).symm
  have hb₂_deg := hdeg_leaf b₂ hb₂_ne_u₀ (G.ne_of_adj hu₁b₂).symm
  have hb₁_iff := adj_iff_eq_of_degree_eq_one hb₁_deg hu₁b₁.symm
  have hb₂_iff := adj_iff_eq_of_degree_eq_one hb₂_deg hu₁b₂.symm
  have hleaves : [a₁, a₂, a₃, b₁, b₂].Nodup :=
    nodup_append_sep (G.Adj · u₀) (l₁ := [a₁, a₂, a₃]) (l₂ := [b₁, b₂])
      (by simp [ha₁₂, ha₁₃, ha₂₃]) (by simp [hb₁₂])
      (by simp [ha₁_u₀, ha₂_u₀, ha₃_u₀]) (by simp [hb₁_iff, hb₂_iff, hu₀₁_ne])
  have hnodup : [u₀, u₁, a₁, a₂, a₃, b₁, b₂].Nodup :=
    nodup_append_sep (2 ≤ G.degree ·) (l₁ := [u₀, u₁]) (l₂ := [a₁, a₂, a₃, b₁, b₂])
      (by simp [hu₀₁_ne]) hleaves (by simp [hu₀_deg, hu₁_deg])
      (by simp [ha₁_deg, ha₂_deg, ha₃_deg, hb₁_deg, hb₂_deg])
  let f : Fin 7 → V := [u₀, u₁, a₁, a₂, a₃, b₁, b₂].get
  have hinj : Function.Injective f := List.nodup_iff_injective_get.mp hnodup
  refine nonempty_iso_of_fn hinj hcard fun i j ↦ ?_
  fin_cases i
  · exact deg4_adj_iff hinj 1 2 3 4 hu₀_iff (by decide)
  · exact deg3_adj_iff hinj 0 5 6 hu₁_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₁_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₂_iff (by decide)
  · exact leaf_adj_iff hinj 0 ha₃_iff (by decide)
  · exact leaf_adj_iff hinj 1 hb₁_iff (by decide)
  · exact leaf_adj_iff hinj 1 hb₂_iff (by decide)

/-- Every molecular tree `G` of order `7` is either isomorphic to `minMolecularTreeSeven` or
satisfies `(1 ≤ G.edgeDegreeCount 1 2 ∧ 1 ≤ G.edgeDegreeCount 2 2) ∨ 2 ≤ G.edgeDegreeCount 1 2
∨ 3 ≤ G.edgeDegreeCount 1 3`. -/
theorem molecularTree_seven_dichotomy {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 7) (hM : IsMolecularTree G) :
    Nonempty (G ≃g minMolecularTreeSeven) ∨
      (1 ≤ G.edgeDegreeCount 1 2 ∧ 1 ≤ G.edgeDegreeCount 2 2) ∨
      2 ≤ G.edgeDegreeCount 1 2 ∨ 3 ≤ G.edgeDegreeCount 1 3 := by
  obtain ⟨hsum, h234, he1, he2, he3, he4⟩ := molecularTree_eqs hM (by omega)
  rw [hcard] at hsum h234
  have hm44 : G.degreeCount 4 ≤ 1 → G.edgeDegreeCount 4 4 = 0 :=
    edgeDegreeCount_self_eq_zero_of_degreeCount_le_one
  have hm33 : G.degreeCount 3 ≤ 1 → G.edgeDegreeCount 3 3 = 0 :=
    edgeDegreeCount_self_eq_zero_of_degreeCount_le_one
  have hm22 : G.degreeCount 2 ≤ 2 → G.edgeDegreeCount 2 2 ≤ 1 :=
    edgeDegreeCount_self_le_one_of_degreeCount_le_two
  have harith : (G.degreeCount 4 = 1 ∧ G.degreeCount 3 = 1 ∧ G.degreeCount 2 = 0 ∧
        G.edgeDegreeCount 3 4 = 1) ∨
      (1 ≤ G.edgeDegreeCount 1 2 ∧ 1 ≤ G.edgeDegreeCount 2 2) ∨
      2 ≤ G.edgeDegreeCount 1 2 ∨ 3 ≤ G.edgeDegreeCount 1 3 := by
    generalize G.degreeCount 1 = n1, G.degreeCount 2 = n2, G.degreeCount 3 = n3,
      G.degreeCount 4 = n4, G.edgeDegreeCount 1 2 = m12, G.edgeDegreeCount 1 3 = m13,
      G.edgeDegreeCount 1 4 = m14, G.edgeDegreeCount 2 2 = m22, G.edgeDegreeCount 2 3 = m23,
      G.edgeDegreeCount 2 4 = m24, G.edgeDegreeCount 3 3 = m33, G.edgeDegreeCount 3 4 = m34,
      G.edgeDegreeCount 4 4 = m44 at *
    rcases n4 with _ | n4; · right; omega
    rcases n3 with _ | n3; · right; omega
    left; omega
  rcases harith with ⟨hn4, hn3, hn2, hm34⟩ | h
  · exact Or.inl (nonempty_iso_minMolecularTreeSeven hcard hM hn4 hn3 hn2 hm34)
  · exact Or.inr h

private lemma seven_lt {V : Type*} [Fintype V] (hcard : Fintype.card V = 7) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hnot : ¬ Nonempty (G ≃g minMolecularTreeSeven)) :
    (10779 / 2450 : ℝ) < harmonicArithmeticIndex G := by
  have h6 : 6 ≤ 3 * G.edgeDegreeCount 1 2 + 2 * G.edgeDegreeCount 1 3 +
      3 * G.edgeDegreeCount 2 2 := by
    rcases molecularTree_seven_dichotomy hcard hM with hiso | h
    · exact False.elim (hnot hiso)
    · omega
  have h6r : (6 : ℝ) ≤ 3 * (G.edgeDegreeCount 1 2 : ℝ) + 2 * G.edgeDegreeCount 1 3 +
      3 * G.edgeDegreeCount 2 2 := by exact_mod_cast h6
  have hnn := fun i j ↦ Nat.cast_nonneg (α := ℝ) (G.edgeDegreeCount i j)
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM (by omega), hcard, gammaHA_def]
  linarith [hnn 1 2, hnn 1 3, hnn 2 2, hnn 2 3, hnn 2 4, hnn 3 3, hnn 3 4]

/-- Every molecular tree of order `7` has harmonic-arithmetic index at least `10779 / 2450`. -/
theorem molecularTree_seven_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (hM : IsMolecularTree G) : (10779 / 2450 : ℝ) ≤ harmonicArithmeticIndex G :=
  (min_char hcard isMolecularTree_minMolecularTreeSeven
    harmonicArithmeticIndex_minMolecularTreeSeven (seven_lt hcard) hM).1

/-- A molecular tree of order `7` has harmonic-arithmetic index equal to `10779 / 2450` if and
only if it is isomorphic to `minMolecularTreeSeven`. -/
theorem molecularTree_seven_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G = 10779 / 2450 ↔ Nonempty (G ≃g minMolecularTreeSeven) :=
  (min_char hcard isMolecularTree_minMolecularTreeSeven
    harmonicArithmeticIndex_minMolecularTreeSeven (seven_lt hcard) hM).2.1

/-- Among all molecular trees on a `7`-element vertex type `V`, `G` minimizes the
harmonic-arithmetic index if and only if `G` is isomorphic to `minMolecularTreeSeven`. -/
theorem molecularTree_seven_isMin_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 7) (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
      Nonempty (G ≃g minMolecularTreeSeven) :=
  (min_char hcard isMolecularTree_minMolecularTreeSeven
    harmonicArithmeticIndex_minMolecularTreeSeven (seven_lt hcard) hM).2.2

/-! ### 3. Exceptional Order `n = 10` -/

/-- The unique molecular tree on `10` vertices minimizing the harmonic-arithmetic index: vertex
`0` has degree `3` (adjacent to `1, 2, 3`), vertex `1` has degree `4` (adjacent to `0, 4, 5, 6`),
and vertex `2` has degree `4` (adjacent to `0, 7, 8, 9`), with leaves `3, 4, 5, 6, 7, 8, 9`. -/
def minMolecularTreeTen : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) ∨
    s(u, v) = s(2, 7) ∨ s(u, v) = s(2, 8) ∨ s(u, v) = s(2, 9)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency instance for `minMolecularTreeTen`. -/
instance instDecidableRelMinMolecularTreeTenAdj : DecidableRel minMolecularTreeTen.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) ∨
    s(u, v) = s(2, 7) ∨ s(u, v) = s(2, 8) ∨ s(u, v) = s(2, 9)))

/-- Explicit adjacency characterization for `minMolecularTreeTen`. -/
theorem minMolecularTreeTen_adj (u v : Fin 10) : minMolecularTreeTen.Adj u v ↔
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) ∨
      s(u, v) = s(2, 7) ∨ s(u, v) = s(2, 8) ∨ s(u, v) = s(2, 9) := Iff.rfl

/-- The graph `minMolecularTreeTen` is a molecular tree. -/
theorem isMolecularTree_minMolecularTreeTen : IsMolecularTree minMolecularTreeTen := by
  refine isMolecularTree_of_fin (by decide) (by decide) fun v ↦ ?_
  fin_cases v; · exact Reachable.refl 0
  all_goals first
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
    | exact (Adj.reachable (v := 2) (by decide)).trans (Adj.reachable (by decide))

/-- Evaluation of the excess `gammaHA` on `minMolecularTreeTen`: `gammaHA = 927 / 4900`. -/
theorem gammaHA_minMolecularTreeTen : gammaHA minMolecularTreeTen = 927 / 4900 := by
  let M := minMolecularTreeTen
  rw [gammaHA_def, show M.edgeDegreeCount 1 2 = 0 by decide,
    show M.edgeDegreeCount 1 3 = 1 by decide, show M.edgeDegreeCount 2 2 = 0 by decide,
    show M.edgeDegreeCount 2 3 = 0 by decide, show M.edgeDegreeCount 2 4 = 0 by decide,
    show M.edgeDegreeCount 3 3 = 0 by decide, show M.edgeDegreeCount 3 4 = 2 by decide]; norm_num

/-- The harmonic-arithmetic index of `minMolecularTreeTen` equals `32091 / 4900`. -/
theorem harmonicArithmeticIndex_minMolecularTreeTen :
    harmonicArithmeticIndex minMolecularTreeTen = 32091 / 4900 := by
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA isMolecularTree_minMolecularTreeTen
      (by simp), gammaHA_minMolecularTreeTen, Fintype.card_fin]; norm_num

section OrderTenHelpers
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma molecularTree_ten_m13_pos_of_m23_eq_one (hcard : Fintype.card V = 10)
    (hM : IsMolecularTree G) (hm12 : G.edgeDegreeCount 1 2 = 0)
    (hm22 : G.edgeDegreeCount 2 2 = 0) (hm23 : G.edgeDegreeCount 2 3 = 1) :
    1 ≤ G.edgeDegreeCount 1 3 := by
  classical
  obtain ⟨u, v, huv, hu_deg, hv_deg⟩ :=
    exists_adj_of_edgeDegreeCount_pos (G := G) (by omega : 0 < G.edgeDegreeCount 2 3)
  obtain ⟨w, hw_ne_v, huw, _⟩ := degree_two_other_neighbor hu_deg huv
  have hw_deg : G.degree w = 4 := by
    obtain ⟨h1, h4⟩ := molecularTree_degree_bounds hM (by omega) w
    have : G.degree w ≠ 1 := fun h ↦ not_adj_of_edgeDegreeCount_eq_zero hm12 huw.symm h hu_deg
    have : G.degree w ≠ 2 := fun h ↦ not_adj_of_edgeDegreeCount_eq_zero hm22 huw hu_deg h
    have : G.degree w ≠ 3 := fun h3 ↦ by
      have := two_le_edgeDegreeCount_of_adj_pair huv huw hw_ne_v.symm hu_deg hv_deg h3; omega
    omega
  have := one_le_degreeCount_of_degree_eq hu_deg; have := one_le_degreeCount_of_degree_eq hv_deg
  have := one_le_degreeCount_of_degree_eq hw_deg
  have h234 := molecularTree_degreeCount_two_three_four_eq hM (by omega)
  have hn3_le : G.degreeCount 3 ≤ 2 := by omega
  obtain ⟨w', _, hw'_u⟩ := existsUnique_of_degreeCount_eq_one (G := G) (d := 4) (by omega)
  have hw_uniq : ∀ z, G.degree z = 4 → z = w := fun z hz ↦ (hw'_u z hz).trans (hw'_u w hw_deg).symm
  obtain ⟨y₁, y₂, hy_ne, hy₁_ne_u, hy₂_ne_u, hvy₁, hvy₂, _⟩ :=
    degree_three_other_neighbors hv_deg huv.symm
  have hy_cases : ∀ y, y ≠ u → G.Adj v y → G.degree y = 1 ∨ G.degree y = 3 := fun y hy hvy ↦ by
    obtain ⟨h1, h4⟩ := molecularTree_degree_bounds hM (by omega) y
    have : G.degree y ≠ 4 := fun h ↦ not_triangle_of_isTree hM.isTree huv (hw_uniq y h ▸ hvy) huw
    have : G.degree y ≠ 2 := fun hy2 ↦ by
      have := G.edgeDegreeCount_comm 3 2 ▸
        two_le_edgeDegreeCount_of_adj_pair huv.symm hvy hy.symm hv_deg hu_deg hy2; omega
    omega
  rcases hy_cases y₁ hy₁_ne_u hvy₁ with hy₁_1 | hy₁_3
  · exact one_le_edgeDegreeCount_of_adj hvy₁.symm hy₁_1 hv_deg
  · rcases hy_cases y₂ hy₂_ne_u hvy₂ with hy₂_1 | hy₂_3
    · exact one_le_edgeDegreeCount_of_adj hvy₂.symm hy₂_1 hv_deg
    · have hcard3 : ({v, y₁, y₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvy₁, G.ne_of_adj hvy₂]),
          Finset.card_pair hy_ne]
      have hge3 : 3 ≤ G.degreeCount 3 := calc
        3 = ({v, y₁, y₂} : Finset V).card := hcard3.symm
        _ ≤ G.degreeCount 3 := card_le_degreeCount (G := G) (by simp [hv_deg, hy₁_3, hy₂_3])
      omega
private lemma molecularTree_ten_degreeCount_two_eq_zero (hcard : Fintype.card V = 10)
    (hM : IsMolecularTree G) (hm12 : G.edgeDegreeCount 1 2 = 0)
    (hm22 : G.edgeDegreeCount 2 2 = 0) (hm23 : G.edgeDegreeCount 2 3 = 0) :
    G.degreeCount 2 = 0 := by
  classical
  by_contra hn2_ne; let S₄ := Finset.univ.filter (fun x : V ↦ G.degree x = 4)
  have hnbr_sub : ∀ w : V, G.degree w = 2 → G.neighborFinset w ⊆ S₄ := fun w hw x hx ↦ by
    have hwx := (G.mem_neighborFinset w x).mp hx
    obtain ⟨h1, h4⟩ := molecularTree_degree_bounds hM (by omega) x
    have : G.degree x ≠ 1 := fun h ↦ not_adj_of_edgeDegreeCount_eq_zero hm12 hwx.symm h hw
    have : G.degree x ≠ 2 := fun h ↦ not_adj_of_edgeDegreeCount_eq_zero hm22 hwx hw h
    have : G.degree x ≠ 3 := fun h ↦ not_adj_of_edgeDegreeCount_eq_zero hm23 hwx hw h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (G.degreeCount_def 2 ▸ Nat.pos_of_ne_zero hn2_ne)
  have hw₀_deg : G.degree w₀ = 2 := (Finset.mem_filter.mp hw₀).2
  have hn4_ge : 2 ≤ G.degreeCount 4 := by
    rw [G.degreeCount_def, ← hw₀_deg, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (hnbr_sub _ hw₀_deg)
  have h234 := molecularTree_degreeCount_two_three_four_eq hM (by omega)
  have hn2_pos := Nat.pos_of_ne_zero hn2_ne
  have hn4_eq : S₄.card = 2 := by rw [← G.degreeCount_def]; omega
  obtain ⟨u₁, u₂, hu_ne, hS₄⟩ := Finset.card_eq_two.mp hn4_eq
  obtain ⟨w₁, w₂, hw_ne, hw₁_deg, hw₂_deg, _⟩ :=
    exists_pair_of_degreeCount_eq_two (G := G) (d := 2) (by omega)
  have hadj : ∀ w, G.degree w = 2 → G.Adj u₁ w ∧ G.Adj w u₂ := fun w hw ↦ by
    have hnw : G.neighborFinset w = {u₁, u₂} := hS₄ ▸ Finset.eq_of_subset_of_card_le
      (hnbr_sub w hw) (by rw [G.card_neighborFinset_eq_degree, hw, hn4_eq])
    exact ⟨((G.mem_neighborFinset w u₁).mp (hnw ▸ by simp)).symm,
      (G.mem_neighborFinset w u₂).mp (hnw ▸ by simp)⟩
  exact hw_ne (eq_of_common_neighbors_of_isTree hM.isTree hu_ne (hadj w₁ hw₁_deg).1
    (hadj w₁ hw₁_deg).2 (hadj w₂ hw₂_deg).1 (hadj w₂ hw₂_deg).2)
private lemma nonempty_iso_minMolecularTreeTen (hcard : Fintype.card V = 10)
    (hM : IsMolecularTree G) (hm12 : G.edgeDegreeCount 1 2 = 0)
    (hm22 : G.edgeDegreeCount 2 2 = 0) (hm23 : G.edgeDegreeCount 2 3 = 0)
    (hm13 : G.edgeDegreeCount 1 3 ≤ 1) : Nonempty (G ≃g minMolecularTreeTen) := by
  classical
  have hn2 := molecularTree_ten_degreeCount_two_eq_zero hcard hM hm12 hm22 hm23
  obtain ⟨hsum, h234, he1, he2, he3, he4⟩ := molecularTree_eqs hM (by omega)
  rw [hcard] at hsum h234; have hm24 : G.edgeDegreeCount 2 4 = 0 := by omega
  have hn3 : G.degreeCount 3 = 1 := by omega
  have hn4 : G.degreeCount 4 = 2 := by omega
  have hm33 := edgeDegreeCount_self_eq_zero_of_degreeCount_le_one (G := G) (d := 3) (by omega)
  obtain ⟨u₀, hu₀_deg, hu₀_uniq⟩ := existsUnique_of_degreeCount_eq_one hn3
  obtain ⟨u₁, u₂, hu₁₂_ne, hu₁_deg, hu₂_deg, hu₄_iff⟩ := exists_pair_of_degreeCount_eq_two hn4
  have hsub : G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(3, 4)) ⊆
      {s(u₀, u₁), s(u₀, u₂)} := edgeDegreeFilter_subset fun x y _ hx hy ↦ by
    rw [hu₀_uniq x hx]; rcases (hu₄_iff y).mp hy with rfl | rfl <;> simp
  have hm34 : G.edgeDegreeCount 3 4 = 2 := by
    have : G.edgeDegreeCount 3 4 ≤ 2 := by
      rw [G.edgeDegreeCount_def]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hm44 : G.edgeDegreeCount 4 4 = 0 := by
    generalize G.degreeCount 1 = n1, G.edgeDegreeCount 1 3 = m13,
      G.edgeDegreeCount 1 4 = m14, G.edgeDegreeCount 4 4 = m44 at *; omega
  have hu₀₁_ne : u₀ ≠ u₁ := fun h ↦ by rw [h, hu₁_deg] at hu₀_deg; omega
  have hu₀₂_ne : u₀ ≠ u₂ := fun h ↦ by rw [h, hu₂_deg] at hu₀_deg; omega
  have hnadj_u₁₂ : ¬ G.Adj u₁ u₂ := fun h ↦
    not_adj_of_edgeDegreeCount_eq_zero hm44 h hu₁_deg hu₂_deg
  have hF := Finset.eq_of_subset_of_card_le hsub
    (by rw [← G.edgeDegreeCount_def, hm34]; exact Finset.card_le_two)
  have hu₀₁_adj := G.mem_edgeFinset.mp (Finset.mem_filter.mp (hF ▸ Finset.mem_insert_self _ _)).1
  have hu₀₂_adj := G.mem_edgeFinset.mp (Finset.mem_filter.mp
    (hF ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hdeg_leaf : ∀ x : V, x ≠ u₀ → x ≠ u₁ → x ≠ u₂ → G.degree x = 1 := fun x hx₀ hx₁ hx₂ ↦ by
    obtain ⟨h1, h4⟩ := molecularTree_degree_bounds hM (by omega) x
    have := degree_ne_of_degreeCount_eq_zero hn2 x
    have : G.degree x ≠ 3 := fun h ↦ hx₀ (hu₀_uniq x h)
    have : G.degree x ≠ 4 := fun h ↦ by rcases (hu₄_iff x).mp h with rfl | rfl <;> contradiction
    omega
  have hu₁_er := Finset.mem_erase.mpr ⟨hu₁₂_ne, (G.mem_neighborFinset u₀ u₁).mpr hu₀₁_adj⟩
  obtain ⟨ℓ₀, hN₀_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hu₁_er, Finset.card_erase_of_mem
      ((G.mem_neighborFinset u₀ u₂).mpr hu₀₂_adj), G.card_neighborFinset_eq_degree, hu₀_deg])
  have hnu₀ : G.neighborFinset u₀ = {u₂, u₁, ℓ₀} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u₀ u₂).mpr hu₀₂_adj),
      ← Finset.insert_erase hu₁_er, hN₀_eq]
  have hℓ₀_er := Finset.mem_erase.mp (hN₀_eq ▸ Finset.mem_singleton_self ℓ₀)
  have hu₀ℓ₀ : G.Adj u₀ ℓ₀ := (G.mem_neighborFinset u₀ ℓ₀).mp (Finset.mem_erase.mp hℓ₀_er.2).2
  have hℓ₀_deg := hdeg_leaf ℓ₀ (G.ne_of_adj hu₀ℓ₀).symm hℓ₀_er.1 (Finset.mem_erase.mp hℓ₀_er.2).1
  have hℓ₀_iff := adj_iff_eq_of_degree_eq_one hℓ₀_deg hu₀ℓ₀.symm
  obtain ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, hu₁_iff, ⟨ha₁_deg, ha₁_u₁, ha₁_iff⟩,
      ⟨ha₂_deg, ha₂_u₁, ha₂_iff⟩, ⟨ha₃_deg, ha₃_u₁, ha₃_iff⟩⟩ :=
    degree_four_three_leaves hu₁_deg hu₀₁_adj.symm fun x hux hxu₀ ↦
      hdeg_leaf x hxu₀ (G.ne_of_adj hux).symm (fun h ↦ hnadj_u₁₂ (h ▸ hux))
  obtain ⟨b₁, b₂, b₃, hb₁₂, hb₁₃, hb₂₃, hu₂_iff, ⟨hb₁_deg, _, hb₁_iff⟩,
      ⟨hb₂_deg, _, hb₂_iff⟩, ⟨hb₃_deg, _, hb₃_iff⟩⟩ :=
    degree_four_three_leaves hu₂_deg hu₀₂_adj.symm fun x hux hxu₀ ↦
      hdeg_leaf x hxu₀ (fun h ↦ hnadj_u₁₂ (h ▸ hux).symm) (G.ne_of_adj hux).symm
  have hab : [a₁, a₂, a₃, b₁, b₂, b₃].Nodup :=
    nodup_append_sep (G.Adj · u₁) (l₁ := [a₁, a₂, a₃]) (l₂ := [b₁, b₂, b₃])
      (by simp [ha₁₂, ha₁₃, ha₂₃]) (by simp [hb₁₂, hb₁₃, hb₂₃])
      (by simp [ha₁_u₁, ha₂_u₁, ha₃_u₁]) (by simp [hb₁_iff, hb₂_iff, hb₃_iff, hu₁₂_ne])
  have hleaves : [ℓ₀, a₁, a₂, a₃, b₁, b₂, b₃].Nodup :=
    nodup_append_sep (G.Adj · u₀) (l₁ := [ℓ₀]) (l₂ := [a₁, a₂, a₃, b₁, b₂, b₃]) (by simp) hab
      (by simp [hu₀ℓ₀.symm])
      (by simp [ha₁_iff, ha₂_iff, ha₃_iff, hb₁_iff, hb₂_iff, hb₃_iff, hu₀₁_ne, hu₀₂_ne])
  have hnodup : [u₀, u₁, u₂, ℓ₀, a₁, a₂, a₃, b₁, b₂, b₃].Nodup :=
    nodup_append_sep (2 ≤ G.degree ·) (l₁ := [u₀, u₁, u₂]) (l₂ := [ℓ₀, a₁, a₂, a₃, b₁, b₂, b₃])
      (by simp [hu₀₁_ne, hu₀₂_ne, hu₁₂_ne]) hleaves (by simp [hu₀_deg, hu₁_deg, hu₂_deg])
      (by simp [hℓ₀_deg, ha₁_deg, ha₂_deg, ha₃_deg, hb₁_deg, hb₂_deg, hb₃_deg])
  let f : Fin 10 → V := [u₀, u₁, u₂, ℓ₀, a₁, a₂, a₃, b₁, b₂, b₃].get
  have hinj : Function.Injective f := List.nodup_iff_injective_get.mp hnodup
  have hu₀_iff : ∀ z : V, G.Adj u₀ z ↔ z = u₂ ∨ z = u₁ ∨ z = ℓ₀ :=
    fun z ↦ by simp [← G.mem_neighborFinset, hnu₀]
  refine nonempty_iso_of_fn hinj hcard fun i j ↦ ?_
  fin_cases i
  · exact deg3_adj_iff hinj 2 1 3 hu₀_iff (by decide)
  · exact deg4_adj_iff hinj 0 4 5 6 hu₁_iff (by decide)
  · exact deg4_adj_iff hinj 0 7 8 9 hu₂_iff (by decide)
  · exact leaf_adj_iff hinj 0 hℓ₀_iff (by decide)
  · exact leaf_adj_iff hinj 1 ha₁_iff (by decide)
  · exact leaf_adj_iff hinj 1 ha₂_iff (by decide)
  · exact leaf_adj_iff hinj 1 ha₃_iff (by decide)
  · exact leaf_adj_iff hinj 2 hb₁_iff (by decide)
  · exact leaf_adj_iff hinj 2 hb₂_iff (by decide)
  · exact leaf_adj_iff hinj 2 hb₃_iff (by decide)
end OrderTenHelpers

/-- Every molecular tree `G` of order `10` not isomorphic to `minMolecularTreeTen` satisfies the
strict excess bound `(927 / 4900 : ℝ) < gammaHA G`. -/
theorem molecularTree_ten_gammaHA_gt_of_not_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 10) (hM : IsMolecularTree G)
    (hnot : ¬ Nonempty (G ≃g minMolecularTreeTen)) :
    (927 / 4900 : ℝ) < gammaHA G := by
  have h6 : 6 ≤ 6 * G.edgeDegreeCount 1 2 + 3 * G.edgeDegreeCount 1 3 +
      6 * G.edgeDegreeCount 2 2 + 3 * G.edgeDegreeCount 2 3 + 2 * G.edgeDegreeCount 3 3 := by
    by_cases hlarge :
        1 ≤ G.edgeDegreeCount 1 2 ∨ 1 ≤ G.edgeDegreeCount 2 2 ∨
        2 ≤ G.edgeDegreeCount 2 3 ∨ 2 ≤ G.edgeDegreeCount 1 3 ∨ 3 ≤ G.edgeDegreeCount 3 3
    · omega
    · have hm12 : G.edgeDegreeCount 1 2 = 0 := by omega
      have hm22 : G.edgeDegreeCount 2 2 = 0 := by omega
      rcases Nat.eq_zero_or_pos (G.edgeDegreeCount 2 3) with hm23 | hm23_pos
      · exact False.elim (hnot (nonempty_iso_minMolecularTreeTen hcard hM hm12 hm22 hm23
          (by omega)))
      · have hm23 : G.edgeDegreeCount 2 3 = 1 := by omega
        have := molecularTree_ten_m13_pos_of_m23_eq_one hcard hM hm12 hm22 hm23; omega
  have h6r : (6 : ℝ) ≤ 6 * (G.edgeDegreeCount 1 2 : ℝ) + 3 * G.edgeDegreeCount 1 3 +
      6 * G.edgeDegreeCount 2 2 + 3 * G.edgeDegreeCount 2 3 + 2 * G.edgeDegreeCount 3 3 := by
    exact_mod_cast h6
  have hnn := fun i j ↦ Nat.cast_nonneg (α := ℝ) (G.edgeDegreeCount i j)
  rw [gammaHA_def]
  linarith [hnn 1 2, hnn 1 3, hnn 2 2, hnn 2 3, hnn 2 4, hnn 3 3, hnn 3 4]

private lemma ten_lt {V : Type*} [Fintype V] (hcard : Fintype.card V = 10) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hM : IsMolecularTree G) (hnot : ¬ Nonempty (G ≃g minMolecularTreeTen)) :
    (32091 / 4900 : ℝ) < harmonicArithmeticIndex G := by
  have hgt := molecularTree_ten_gammaHA_gt_of_not_iso hcard hM hnot
  rw [molecularTree_harmonicArithmeticIndex_eq_add_gammaHA hM (by omega), hcard]; linarith

/-- Every molecular tree of order `10` has harmonic-arithmetic index at least `32091 / 4900`. -/
theorem molecularTree_ten_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 10)
    (hM : IsMolecularTree G) : (32091 / 4900 : ℝ) ≤ harmonicArithmeticIndex G :=
  (min_char hcard isMolecularTree_minMolecularTreeTen harmonicArithmeticIndex_minMolecularTreeTen
    (ten_lt hcard) hM).1

/-- A molecular tree of order `10` has harmonic-arithmetic index equal to `32091 / 4900` if and
only if it is isomorphic to `minMolecularTreeTen`. -/
theorem molecularTree_ten_harmonicArithmeticIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 10)
    (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G = 32091 / 4900 ↔ Nonempty (G ≃g minMolecularTreeTen) :=
  (min_char hcard isMolecularTree_minMolecularTreeTen harmonicArithmeticIndex_minMolecularTreeTen
    (ten_lt hcard) hM).2.1

/-- Among all molecular trees on a `10`-element vertex type `V`, `G` minimizes the
harmonic-arithmetic index if and only if `G` is isomorphic to `minMolecularTreeTen`. -/
theorem molecularTree_ten_isMin_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 10) (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
      Nonempty (G ≃g minMolecularTreeTen) :=
  (min_char hcard isMolecularTree_minMolecularTreeTen harmonicArithmeticIndex_minMolecularTreeTen
    (ten_lt hcard) hM).2.2

/-! ### 4. Unified Theorem 2.2 Classification for `n ≥ 6` -/

/-- Complete classification of minimum harmonic-arithmetic index molecular trees of order
`n ≥ 6` across all residue classes modulo `3` and the exceptional orders `n = 6, 7, 10`. -/
theorem molecularTree_min_harmonicArithmeticIndex_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 6 ≤ Fintype.card V)
    (hM : IsMolecularTree G) :
    ((Fintype.card V % 3 = 0 ∧ Fintype.card V ≠ 6) →
      (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225 ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 4 / 225 ↔
          IsMinMolecularTreeModZero G)) ∧
    ((Fintype.card V % 3 = 1 ∧ Fintype.card V ≠ 7 ∧ Fintype.card V ≠ 10) →
      (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + 8 / 225 ↔
          IsMinMolecularTreeModOne G)) ∧
    (Fintype.card V % 3 = 2 →
      (19 * (Fintype.card V : ℝ) - 31) / 25 ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 ↔
          IsMinMolecularTreeModTwo G)) ∧
    (Fintype.card V = 6 →
      (832 / 225 : ℝ) ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = 832 / 225 ↔ Nonempty (G ≃g minMolecularTreeSix))) ∧
    (Fintype.card V = 7 →
      (10779 / 2450 : ℝ) ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = 10779 / 2450 ↔ Nonempty (G ≃g minMolecularTreeSeven))) ∧
    (Fintype.card V = 10 →
      (32091 / 4900 : ℝ) ≤ harmonicArithmeticIndex G ∧
        (harmonicArithmeticIndex G = 32091 / 4900 ↔ Nonempty (G ≃g minMolecularTreeTen))) :=
  ⟨fun ⟨hmod, _⟩ ↦ ⟨molecularTree_mod_zero_harmonicArithmeticIndex_ge hM (by omega) hmod,
      molecularTree_mod_zero_harmonicArithmeticIndex_eq_iff hM (by omega) hmod⟩,
    fun ⟨hmod, _, _⟩ ↦ ⟨molecularTree_mod_one_harmonicArithmeticIndex_ge hM (by omega) hmod,
      molecularTree_mod_one_harmonicArithmeticIndex_eq_iff hM (by omega) hmod⟩,
    fun _ ↦ ⟨molecularTree_mod_two_harmonicArithmeticIndex_ge hM (by omega),
      molecularTree_mod_two_harmonicArithmeticIndex_eq_iff hM (by omega)⟩,
    fun h6 ↦ ⟨molecularTree_six_harmonicArithmeticIndex_ge h6 hM,
      molecularTree_six_harmonicArithmeticIndex_eq_iff h6 hM⟩,
    fun h7 ↦ ⟨molecularTree_seven_harmonicArithmeticIndex_ge h7 hM,
      molecularTree_seven_harmonicArithmeticIndex_eq_iff h7 hM⟩,
    fun h10 ↦ ⟨molecularTree_ten_harmonicArithmeticIndex_ge h10 hM,
      molecularTree_ten_harmonicArithmeticIndex_eq_iff h10 hM⟩⟩

/-- For every finite vertex type `V` of cardinality `n ≥ 6`, there exists a molecular tree `G` on
`V` minimizing `harmonicArithmeticIndex` among all molecular trees on `V`. -/
theorem exists_min_molecularTree {V : Type*} [Fintype V] (hcard : 6 ≤ Fintype.card V) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsMolecularTree G ∧
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          IsMolecularTree H → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H := by
  classical
  have hcases : Fintype.card V = 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 10 ∨
      (Fintype.card V % 3 = 0 ∧ Fintype.card V ≠ 6) ∨
      (Fintype.card V % 3 = 1 ∧ Fintype.card V ≠ 7 ∧ Fintype.card V ≠ 10) ∨
      Fintype.card V % 3 = 2 := by omega
  rcases hcases with h6 | h7 | h10 | ⟨hmod0, hne6⟩ | ⟨hmod1, hne7, hne10⟩ | hmod2
  · let iso := SimpleGraph.Iso.comap (Fintype.equivFinOfCardEq h6) minMolecularTreeSix
    have hM := (Iso.isMolecularTree_iff iso).mpr isMolecularTree_minMolecularTreeSix
    exact ⟨_, inferInstance, hM, (molecularTree_six_isMin_iff h6 hM).mpr ⟨iso⟩⟩
  · let iso := SimpleGraph.Iso.comap (Fintype.equivFinOfCardEq h7) minMolecularTreeSeven
    have hM := (Iso.isMolecularTree_iff iso).mpr isMolecularTree_minMolecularTreeSeven
    exact ⟨_, inferInstance, hM, (molecularTree_seven_isMin_iff h7 hM).mpr ⟨iso⟩⟩
  · let iso := SimpleGraph.Iso.comap (Fintype.equivFinOfCardEq h10) minMolecularTreeTen
    have hM := (Iso.isMolecularTree_iff iso).mpr isMolecularTree_minMolecularTreeTen
    exact ⟨_, inferInstance, hM, (molecularTree_ten_isMin_iff h10 hM).mpr ⟨iso⟩⟩
  · obtain ⟨G, instG, hM, hMin, _⟩ := exists_isMinMolecularTreeModZero hcard hmod0 hne6
    exact ⟨G, instG, hM, (molecularTree_mod_zero_isMin_iff hcard hmod0 hne6 hM).mpr hMin⟩
  · obtain ⟨G, instG, hM, hMin, _⟩ := exists_isMinMolecularTreeModOne hcard hmod1 hne7 hne10
    exact ⟨G, instG, hM, (molecularTree_mod_one_isMin_iff hcard hmod1 hne7 hne10 hM).mpr hMin⟩
  · obtain ⟨G, instG, hM, hMin, _⟩ := exists_isMinMolecularTreeModTwo hcard hmod2
    exact ⟨G, instG, hM, (molecularTree_mod_two_isMin_iff hcard hmod2 hM).mpr hMin⟩

end Papers.arxiv_2302_11099
