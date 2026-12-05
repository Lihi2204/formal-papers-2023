module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04588.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 2 Preliminaries and Generalized Sun Graphs (`arXiv:2303.04588v2`)

Formalizes Section 2 of Qianfen Liao and Weijun Liu, *The group vertex magicness of unicyclic
graphs and bicyclic graphs* (`arXiv:2303.04588v2`):
- Support-vertex magic-constant rigidity (lines 120–121),
- Generalized sun graphs and their `attachPendants` characterization (Definition 2.1),
- Group vertex magicness of regular graphs (Proposition 2.2),
- Kamatchi's neighborhood-intersection obstruction (Lemma 2.3),
- Nonzero sum decompositions in abelian groups of order at least `3` (Lemma 2.4),
- Degree-parity characterization of `(ZMod 2)`-vertex magic graphs (line 158),
- Complete `A`-vertex magic and group vertex magic characterizations of generalized sun graphs
  (Lemma 2.5),
- Cauchy's theorem and finite-group element-order helpers (Lemma 2.6).

All results are proved under standard Lean axioms.

## Main declarations

- `prop_2_2_regular_isGroupVertexMagic`
- `lemma_2_3_not_isVertexMagic`
- `lemma_2_4_exists_nonzero_sum_of_two_le`, `lemma_2_4_exists_nonzero_sum_of_one_le`
- `isVertexMagic_zmod_two_iff_same_degree_parity` (Section 2 remark, line 158)
- `isGeneralizedSun_iff_exists_iso_attachPendants`, `lemma_2_5_isGeneralizedSun_isVertexMagic_iff`,
  `lemma_2_5_isGeneralizedSun_isGroupVertexMagic_iff`
- `lemma_2_6_cauchy`, `lemma_2_6_cauchy_add`, `exists_isInvolution_iff_even_card`,
  `exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one`

## Source correspondence

Section 2 (lines 117–205) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

None in Section 2.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Support-Vertex Observation, Regular Graphs, and Neighborhood Obstruction -/

section BasicPreliminaries

variable {V A : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Section 2 (line 120): under an `A`-vertex magic labeling `ℓ` with magic constant `μ`, every
support vertex `v` satisfies `ℓ v = μ`. -/
theorem apply_eq_magicConstant_of_isSupportVertex [AddCommGroup A] {ℓ : V → A} {μ : A}
    (hℓ : G.IsVertexMagicLabeling ℓ μ) {v : V} (hv : G.IsSupportVertex v) : ℓ v = μ :=
  hℓ.apply_eq_of_isSupportVertex hv

/-- Section 2 (line 121): if `G` admits an `A`-vertex magic labeling with magic constant `μ` and
contains a support vertex, then `μ ≠ 0`. -/
theorem magicConstant_ne_zero_of_exists_isSupportVertex [AddCommGroup A] {ℓ : V → A} {μ : A}
    (hℓ : G.IsVertexMagicLabeling ℓ μ) (hsup : ∃ v : V, G.IsSupportVertex v) : μ ≠ 0 := by
  obtain ⟨v, hv⟩ := hsup
  exact hℓ.magicConstant_ne_zero_of_isSupportVertex hv

/-- Proposition 2.2: any regular finite simple graph is group vertex magic. -/
theorem prop_2_2_regular_isGroupVertexMagic {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.IsGroupVertexMagic :=
  hreg.isGroupVertexMagic

/-- Lemma 2.3: if `G` has two vertices `u, v` with
`|N(u) ∩ N(v)| = deg(v)` and `deg(u) = deg(v) + 1` (i.e. `deg(u) - 1 = deg(v)` in `ℤ`), then `G`
is not `A`-vertex magic for any additive abelian group `A`. -/
theorem lemma_2_3_not_isVertexMagic [DecidableEq V] [AddCommGroup A] {u v : V}
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).card = G.degree v)
    (hdeg : G.degree u = G.degree v + 1) : ¬ G.IsVertexMagic A :=
  G.not_isVertexMagic_of_card_inter_neighborFinset hinter hdeg

/-- Section 2 (line 158): `G` is `(ZMod 2)`-vertex magic if and only if the degrees of all vertices
of `G` have the same parity. -/
theorem isVertexMagic_zmod_two_iff_same_degree_parity :
    G.IsVertexMagic (ZMod 2) ↔ ∀ u v : V, G.degree u % 2 = G.degree v % 2 :=
  G.isVertexMagic_zmod_two_iff

end BasicPreliminaries

/-! ### 2. Lemma 2.4: Nonzero Sum Decomposition in Abelian Groups with `|A| ≥ 3` -/

section NonzeroSumDecomposition

/-- General form of Lemma 2.4 (`\label{lem1}`, first sentence), applicable to both finite and
infinite additive abelian groups containing at least two distinct nonzero elements: for every
`g : A` and every `n ≥ 2`, `g` is a sum of `n` nonzero elements of `A`. -/
theorem exists_nonzero_sum_of_two_le_of_exists_pair {A : Type*} [AddCommGroup A]
    (hA : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) (g : A) :
    ∀ {n : ℕ}, 2 ≤ n → ∃ f : Fin n → A, (∀ i : Fin n, f i ≠ 0) ∧ ∑ i : Fin n, f i = g := by
  have htwo : ∀ x : A, ∃ x₁ x₂ : A, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ + x₂ = x := by
    intro x
    obtain ⟨a, b, ha0, hb0, hab⟩ := hA
    by_cases hax : a = x
    · refine ⟨b, x - b, hb0, sub_ne_zero.mpr ?_, add_sub_cancel b x⟩
      rintro rfl
      exact hab hax
    · exact ⟨a, x - a, ha0, sub_ne_zero.mpr (Ne.symm hax), add_sub_cancel a x⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  induction m generalizing g with
  | zero =>
    obtain ⟨g₁, g₂, hg₁, hg₂, hsum⟩ := htwo g
    refine ⟨![g₁, g₂], fun i ↦ ?_, by simp [Fin.sum_univ_two, hsum]⟩
    fin_cases i <;> assumption
  | succ m ih =>
    obtain ⟨f₀, hf₀_ne, hf₀_sum⟩ := ih g (by omega)
    obtain ⟨y₁, y₂, hy₁, hy₂, hy_sum⟩ := htwo (f₀ 0)
    refine ⟨Fin.cons y₁ (Fin.cons y₂ (fun i : Fin (m + 1) ↦ f₀ i.succ)), ?_, ?_⟩
    · intro i
      refine Fin.cases hy₁ (fun j ↦ Fin.cases hy₂ (fun k ↦ hf₀_ne k.succ) j) i
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← add_assoc, hy_sum, ← Fin.sum_univ_succ (f := fun j ↦ f₀ j.succ),
        ← Fin.sum_univ_succ (f := f₀)]
      exact hf₀_sum

/-- General form of Lemma 2.4 (`\label{lem1}`, second sentence): for any `g ≠ 0` and `n ≥ 1` in an
abelian group `A` with at least two distinct nonzero elements, `g` is a sum of `n` nonzero elements
of `A`. -/
theorem exists_nonzero_sum_of_one_le_of_exists_pair {A : Type*} [AddCommGroup A]
    (hA : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) {g : A} (hg : g ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : Fin n → A, (∀ i : Fin n, f i ≠ 0) ∧ ∑ i : Fin n, f i = g := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact ⟨fun _ ↦ g, fun _ ↦ hg, by simp⟩
  · exact exists_nonzero_sum_of_two_le_of_exists_pair hA g hgt

/-- Every additive abelian group `A` that is neither subsingleton nor of cardinality `2` contains
two distinct nonzero elements. -/
theorem exists_pair_ne_zero_of_three_le_card {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  classical
  have hcard : 2 ≤ (Finset.univ.erase (0 : A)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
  have ha := Finset.mem_erase.mp (hs_sub (Finset.mem_insert_self a {b}))
  have hb := Finset.mem_erase.mp (hs_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  exact ⟨a, b, ha.1, hb.1, hab⟩

/-- Lemma 2.4 (`\label{lem1}`, first sentence): if `A` is a finite abelian group with `|A| ≥ 3`
and `g : A`, then for every `n ≥ 2` there exist `g_1, …, g_n ∈ A \ {0}` summing to `g`. -/
theorem lemma_2_4_exists_nonzero_sum_of_two_le {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) (g : A) {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Fin n → A, (∀ i : Fin n, f i ≠ 0) ∧ ∑ i : Fin n, f i = g :=
  exists_nonzero_sum_of_two_le_of_exists_pair (exists_pair_ne_zero_of_three_le_card hA) g hn

/-- Lemma 2.4 (`\label{lem1}`, second sentence): if `A` is a finite abelian group with `|A| ≥ 3`,
`g ≠ 0`, and `n ≥ 1`, then there exist `g_1, …, g_n ∈ A \ {0}` summing to `g`. -/
theorem lemma_2_4_exists_nonzero_sum_of_one_le {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {g : A} (hg : g ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : Fin n → A, (∀ i : Fin n, f i ≠ 0) ∧ ∑ i : Fin n, f i = g :=
  exists_nonzero_sum_of_one_le_of_exists_pair (exists_pair_ne_zero_of_three_le_card hA) hg hn

end NonzeroSumDecomposition

/-! ### 3. Generalized Sun Structure and Lemma 2.5 -/

section GeneralizedSun

private lemma cycleGraph_isUnicyclic {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isUnicyclic_iff]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  have h2 := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin]
  omega

/-- Attaching pendants with `count : Fin k → ℕ` to `cycleGraph k` (`3 ≤ k`) with at least one
pendant produces a generalized sun graph. -/
theorem isGeneralizedSun_attachPendants_cycleGraph {k : ℕ} (hk : 3 ≤ k) (count : Fin k → ℕ)
    (hpos : ∃ i : Fin k, 0 < count i) :
    IsGeneralizedSun ((cycleGraph k).attachPendants count) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isGeneralizedSun_iff]
  have hUni : ((cycleGraph (m + 3)).attachPendants count).IsUnicyclic :=
    ((cycleGraph (m + 3)).isUnicyclic_attachPendants_iff count).mpr (cycleGraph_isUnicyclic hk)
  let emb : cycleGraph (m + 3) →g (cycleGraph (m + 3)).attachPendants count :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ (attachPendants_adj_inl_inl _ _ _ _).mpr h }
  have hemb_inj : Function.Injective emb := Sum.inl_injective
  let c := (cycleGraph.cycle m).map emb
  refine ⟨hUni, Sum.inl 0, c, (cycleGraph.isCycle_cycle (n := m)).map hemb_inj, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hpos
    rw [Walk.length_map, cycleGraph.length_cycle]
    have hcard : Fintype.card (Fin (m + 3) ⊕ Σ w : Fin (m + 3), Fin (count w)) =
        (m + 3) + ∑ w : Fin (m + 3), count w := by
      simp [Fintype.card_sum, Fintype.card_sigma]
    have hsum_pos : 0 < ∑ w : Fin (m + 3), count w :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    omega
  · rintro (u | p) hnotMem
    · exfalso
      apply hnotMem
      rw [Walk.support_map, List.mem_map]
      exact ⟨u, cycleGraph.mem_support_cycle u, rfl⟩
    · exact isPendant_attachPendants_inr (cycleGraph (m + 3)) count p

private lemma isGeneralizedSun_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (hG : IsGeneralizedSun G) : IsGeneralizedSun H := by
  obtain ⟨hUni, v, c, hc, hlt, hpend⟩ := isGeneralizedSun_iff.mp hG
  refine isGeneralizedSun_iff.mpr ⟨(φ.isUnicyclic_iff).mp hUni, φ v, c.map φ.toHom,
    hc.map φ.injective, ?_, ?_⟩
  · rw [Walk.length_map, ← Fintype.card_congr φ.toEquiv]
    exact hlt
  · intro w hw
    have hnot : φ.symm w ∉ c.support := by
      intro hm
      apply hw
      rw [Walk.support_map, List.mem_map]
      exact ⟨φ.symm w, hm, φ.apply_symm_apply w⟩
    have hp := (φ.isPendant_iff (φ.symm w)).mpr (hpend _ hnot)
    rwa [φ.apply_symm_apply] at hp

/-- Graph isomorphisms preserve generalized sun graphs. -/
theorem isGeneralizedSun_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : IsGeneralizedSun G ↔ IsGeneralizedSun H :=
  ⟨isGeneralizedSun_of_iso e, isGeneralizedSun_of_iso e.symm⟩

private lemma deletePendants_iso_cycleGraph_of_isGeneralizedSun {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hSun : IsGeneralizedSun G) :
    ∃ k : ℕ, 3 ≤ k ∧ k < Fintype.card V ∧ Nonempty (cycleGraph k ≃g G.deletePendants) := by
  classical
  obtain ⟨hUni, v, c, hc, hlt, hpend⟩ := isGeneralizedSun_iff.mp hSun
  set k := c.length with hk_def
  have hk3 : 3 ≤ k := hc.three_le_length
  have hmem_np : ∀ i : Fin k, c.getVert i.1 ∈ G.nonPendantSet := fun i ↦
    G.mem_nonPendantSet_of_mem_cycle_support hc (c.getVert_mem_support i.1)
  let toNP : Fin k → G.nonPendantSet := fun i ↦ ⟨c.getVert i.1, hmem_np i⟩
  have htoNP_inj : Function.Injective toNP := by
    intro i j hij
    have hval : c.getVert i.1 = c.getVert j.1 := congrArg Subtype.val hij
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = k := by
      have := c.length_support
      simp [List.length_tail, hk_def] at this ⊢
    have hget : ∀ (r : ℕ) (_hr : r < k), c.getVert (r + 1) = c.support.tail[r]'(by omega) := by
      intro r hr
      rw [c.getVert_eq_support_getElem (by rw [← hk_def]; omega)]
      simp [List.getElem_tail]
    have hg0 : c.getVert 0 = v := c.getVert_zero
    have hgk : c.getVert k = v := c.getVert_length
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · ext; omega
      · exfalso
        have h1 : c.support.tail[k - 1]'(by omega) = c.support.tail[j.1 - 1]'(by omega) := by
          rw [← hget (k - 1) (by omega), ← hget (j.1 - 1) (by omega)]
          have hk1 : k - 1 + 1 = k := by omega
          have hj1 : j.1 - 1 + 1 = j.1 := by omega
          rw [hk1, hj1]
          exact hgk.trans (hg0.symm.trans (by rw [← hi0, hval]))
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
        omega
    · by_cases hj0 : j.1 = 0
      · exfalso
        have h1 : c.support.tail[i.1 - 1]'(by omega) = c.support.tail[k - 1]'(by omega) := by
          rw [← hget (i.1 - 1) (by omega), ← hget (k - 1) (by omega)]
          have hi1 : i.1 - 1 + 1 = i.1 := by omega
          have hk1 : k - 1 + 1 = k := by omega
          rw [hi1, hk1]
          exact hval.trans (by rw [hj0, hg0, hgk])
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
        omega
      · have h1 : c.support.tail[i.1 - 1]'(by omega) = c.support.tail[j.1 - 1]'(by omega) := by
          rw [← hget (i.1 - 1) (by omega), ← hget (j.1 - 1) (by omega)]
          have hi1 : i.1 - 1 + 1 = i.1 := by omega
          have hj1 : j.1 - 1 + 1 = j.1 := by omega
          rw [hi1, hj1, hval]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
        ext; omega
  have htoNP_surj : Function.Surjective toNP := by
    rintro ⟨u, hu⟩
    have hu' : ¬ G.IsPendant u := mem_nonPendantSet_iff.mp hu
    have hmem : u ∈ c.support := by
      by_contra hnot
      exact hu' (hpend u hnot)
    obtain ⟨r, rfl, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    by_cases hrk : r < k
    · exact ⟨⟨r, hrk⟩, rfl⟩
    · have hr_eq : r = k := by omega
      subst hr_eq
      exact ⟨⟨0, by omega⟩, Subtype.ext (c.getVert_zero.trans c.getVert_length.symm)⟩
  let eqv : Fin k ≃ G.nonPendantSet := Equiv.ofBijective toNP ⟨htoNP_inj, htoNP_surj⟩
  have heqv_val : ∀ x : Fin k, (eqv x).1 = c.getVert x.1 := fun _ ↦ rfl
  have hadj_fwd : ∀ i j : Fin k, (cycleGraph k).Adj i j →
      (G.deletePendants).Adj (eqv i) (eqv j) := by
    have hstep : ∀ r : ℕ, (hr : r < k) → G.Adj (c.getVert r) (c.getVert ((r + 1) % k)) := by
      intro r hr
      have hadj_succ : G.Adj (c.getVert r) (c.getVert (r + 1)) := c.adj_getVert_succ hr
      by_cases hr1 : r + 1 < k
      · rwa [Nat.mod_eq_of_lt hr1]
      · have hr_eq : r + 1 = k := by omega
        rw [hr_eq, Nat.mod_self, c.getVert_zero]
        rw [hr_eq, c.getVert_length] at hadj_succ
        exact hadj_succ
    have : NeZero k := ⟨by omega⟩
    intro i j hij
    rw [deletePendants_adj, heqv_val, heqv_val]
    rw [cycleGraph_adj'] at hij
    have h1val : (1 : Fin k).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hmod : i.1 = (j.1 + 1) % k ∨ j.1 = (i.1 + 1) % k := by
      rcases hij with h1 | h2
      · left
        have heq1 : i - j = (1 : Fin k) := Fin.ext (h1.trans h1val.symm)
        have heq2 : i = j + 1 := add_comm (1 : Fin k) j ▸ sub_eq_iff_eq_add.mp heq1
        rw [heq2, Fin.val_add, h1val]
      · right
        have heq1 : j - i = (1 : Fin k) := Fin.ext (h2.trans h1val.symm)
        have heq2 : j = i + 1 := add_comm (1 : Fin k) i ▸ sub_eq_iff_eq_add.mp heq1
        rw [heq2, Fin.val_add, h1val]
    rcases hmod with hi_eq | hj_eq
    · rw [hi_eq]
      exact (hstep j.1 j.2).symm
    · rw [hj_eq]
      exact hstep i.1 i.2
  let G' : SimpleGraph (Fin k) := (G.deletePendants).comap eqv
  have hle : cycleGraph k ≤ G' := fun i j hij ↦ hadj_fwd i j hij
  have hUni_del : (G.deletePendants).IsUnicyclic := hUni.deletePendants
  have hcard_G' : G'.edgeFinset.card = k := by
    have hcard_del : (G.deletePendants).edgeFinset.card = Fintype.card G.nonPendantSet :=
      (isUnicyclic_iff.mp hUni_del).2
    have hcard_np : Fintype.card G.nonPendantSet = k := by
      rw [← Fintype.card_congr eqv, Fintype.card_fin]
    let isoG' : G' ≃g G.deletePendants :=
      { toEquiv := eqv, map_rel_iff' := Iff.rfl }
    rw [isoG'.card_edgeFinset_eq, hcard_del, hcard_np]
  have hcard_cyc : (cycleGraph k).edgeFinset.card = k := by
    have := (isUnicyclic_iff.mp (cycleGraph_isUnicyclic hk3)).2
    simpa using this
  have heq_edges : (cycleGraph k).edgeFinset = G'.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hle) (by rw [hcard_G', hcard_cyc])
  have heq_graph : cycleGraph k = G' := edgeFinset_inj.mp heq_edges
  refine ⟨k, hk3, hlt, ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change G'.Adj i j ↔ (cycleGraph k).Adj i j
  rw [heq_graph]

/-- A finite simple graph `G` is a generalized sun if and only if `G` is isomorphic to
`(cycleGraph k).attachPendants count` for some `k ≥ 3` and `count : Fin k → ℕ` with at least one
positive entry. -/
theorem isGeneralizedSun_iff_exists_iso_attachPendants {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGeneralizedSun G ↔
      ∃ (k : ℕ) (count : Fin k → ℕ),
        3 ≤ k ∧ (∃ i : Fin k, 0 < count i) ∧
          Nonempty (G ≃g (cycleGraph k).attachPendants count) := by
  refine ⟨fun hSun ↦ ?_, fun ⟨k, count, hk, hpos, ⟨e⟩⟩ ↦
    (isGeneralizedSun_iff_of_iso e).mpr (isGeneralizedSun_attachPendants_cycleGraph hk count hpos)⟩
  obtain ⟨k, hk3, hlt, ⟨eDel⟩⟩ := deletePendants_iso_cycleGraph_of_isGeneralizedSun hSun
  obtain ⟨hUni, _⟩ := isGeneralizedSun_iff.mp hSun
  obtain ⟨eAtt⟩ := G.exists_iso_attachPendants_deletePendants hUni.1 hUni.not_isAcyclic
  let count : Fin k → ℕ := fun i ↦
    G.degree (eDel i).1 - (G.deletePendants).degree (eDel i)
  let eCongr : (cycleGraph k).attachPendants count ≃g
      (G.deletePendants).attachPendants (fun v ↦ G.degree v.1 - (G.deletePendants).degree v) :=
    attachPendantsCongr eDel (fun _ ↦ rfl)
  let eTot : G ≃g (cycleGraph k).attachPendants count := eAtt.trans eCongr.symm
  have hpos : ∃ i : Fin k, 0 < count i := by
    by_contra hall
    push Not at hall
    have hc0 : count = fun _ ↦ 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hall i)
    have hcard : Fintype.card V = Fintype.card (Fin k ⊕ Σ w : Fin k, Fin (count w)) :=
      Fintype.card_congr eTot.toEquiv
    rw [hc0] at hcard
    have hcard_rhs : Fintype.card (Fin k ⊕ Σ w : Fin k, Fin ((fun _ ↦ 0) w)) = k := by
      simp [Fintype.card_sum]
    omega
  exact ⟨k, count, hk3, hpos, ⟨eTot⟩⟩

/-- Lemma 2.5 (`\label{lem2}`, part 1, general abelian group with `≥ 2` nonzero elements): a
generalized sun graph `G` is `A`-vertex magic if and only if every non-pendant vertex of `G` is a
support vertex. -/
theorem isGeneralizedSun_isVertexMagic_iff_of_exists_pair {V A : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [AddCommGroup A]
    (hA : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) (hSun : IsGeneralizedSun G) :
    G.IsVertexMagic A ↔ ∀ v : V, ¬ G.IsPendant v → G.IsSupportVertex v := by
  obtain ⟨k, count, hk3, ⟨i₀, hi₀⟩, ⟨e⟩⟩ := isGeneralizedSun_iff_exists_iso_attachPendants.mp hSun
  have hMin : ∀ u : Fin k, 2 ≤ (cycleGraph k).degree u := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
    intro u
    rw [cycleGraph_degree_three_le]
  have htr : (∀ v : V, ¬ G.IsPendant v → G.IsSupportVertex v) ↔ ∀ i : Fin k, 0 < count i := by
    refine ⟨fun hall i ↦ ?_, fun hall v hv ↦ ?_⟩
    · have hnp : ¬ ((cycleGraph k).attachPendants count).IsPendant (Sum.inl i) := by
        rw [isPendant_iff, (cycleGraph k).degree_attachPendants_inl count i]
        have := hMin i
        omega
      have hv_np : ¬ G.IsPendant (e.symm (Sum.inl i)) := fun hp ↦
        hnp (by simpa using (e.isPendant_iff (e.symm (Sum.inl i))).mpr hp)
      have hsup : ((cycleGraph k).attachPendants count).IsSupportVertex (Sum.inl i) := by
        simpa using (e.isSupportVertex_iff (e.symm (Sum.inl i))).mp (hall _ hv_np)
      exact (isSupportVertex_attachPendants_inl_iff hMin count i).mp hsup
    · rcases h : e v with i | p
      · have hsup := (isSupportVertex_attachPendants_inl_iff hMin count i).mpr (hall i)
        exact (e.isSupportVertex_iff v).mpr (h ▸ hsup)
      · exfalso
        have hp : ((cycleGraph k).attachPendants count).IsPendant (e v) :=
          h ▸ isPendant_attachPendants_inr (cycleGraph k) count p
        exact hv ((e.isPendant_iff v).mp hp)
  rw [e.isVertexMagic_iff, htr]
  refine ⟨fun hMagic i ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnotPos
    obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
    let S : Finset (Fin (m + 3)) := Finset.univ.filter fun j ↦ 0 < count j
    have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    have hi_notMem : i ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hConn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
    obtain ⟨pWalk⟩ := hConn.preconnected i₀ i
    have hexEdge : ∃ u w : Fin (m + 3), (cycleGraph (m + 3)).Adj u w ∧ u ∈ S ∧ w ∉ S := by
      clear hsum hne0 hℓ hi₀ hnotPos
      induction pWalk with
      | nil => exact absurd hi₀_mem hi_notMem
      | @cons a b c hab hbc ih =>
        by_cases hb : b ∈ S
        · exact ih hb hi_notMem
        · exact ⟨a, b, hab, hi₀_mem, hb⟩
    obtain ⟨u, w, huw, huS, hwS⟩ := hexEdge
    have hu_pos : 0 < count u := (Finset.mem_filter.mp huS).2
    have hw_zero : count w = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hwS
      exact hwS
    have hℓu : ℓ (Sum.inl u) = g :=
      hℓ.apply_eq_of_isSupportVertex
        ((isSupportVertex_attachPendants_inl_iff hMin count u).mpr hu_pos)
    have hsum_w := hsum (Sum.inl w)
    rw [neighborSum_attachPendants_inl] at hsum_w
    have hp_empty : ∑ j : Fin (count w), ℓ (Sum.inr ⟨w, j⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (by have := j.2; omega)
    rw [hp_empty, add_zero, neighborSum_def] at hsum_w
    have hcard_nb : ((cycleGraph (m + 3)).neighborFinset w).card = 2 := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    obtain ⟨x₁, x₂, hx12, hnb_eq⟩ := Finset.card_eq_two.mp hcard_nb
    rw [hnb_eq, Finset.sum_pair hx12] at hsum_w
    have hu_mem : u = x₁ ∨ u = x₂ := by
      have : u ∈ (cycleGraph (m + 3)).neighborFinset w :=
        (mem_neighborFinset _ _ _).mpr huw.symm
      rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    rcases hu_mem with rfl | rfl
    · rw [hℓu] at hsum_w
      exact hne0 (Sum.inl x₂) (by simpa using congrArg (fun x ↦ -g + x) hsum_w)
    · rw [hℓu] at hsum_w
      exact hne0 (Sum.inl x₁) (by simpa using congrArg (fun x ↦ x - g) hsum_w)
  · have ⟨a, _, ha0, _, _⟩ := hA
    have hneg : -a ≠ 0 := neg_ne_zero.mpr ha0
    have hex : ∀ i : Fin k, ∃ f : Fin (count i) → A,
        (∀ j, f j ≠ 0) ∧ ∑ j, f j = -a := fun i ↦
      exists_nonzero_sum_of_one_le_of_exists_pair hA hneg (hall i)
    choose fp hfp_ne hfp_sum using hex
    let ℓ : (Fin k ⊕ Σ w : Fin k, Fin (count w)) → A := fun x ↦ match x with
      | Sum.inl _ => a
      | Sum.inr ⟨w, j⟩ => fp w j
    refine isVertexMagic_iff.mpr ⟨ℓ, a, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro (i | ⟨w, j⟩)
      · exact ha0
      · exact hfp_ne w j
    · rintro (i | ⟨w, j⟩)
      · rw [neighborSum_attachPendants_inl]
        have hbase : (cycleGraph k).neighborSum (fun _ ↦ a) i = 2 • a := by
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
          rw [neighborSum_const, cycleGraph_degree_three_le]
        change (cycleGraph k).neighborSum (fun _ ↦ a) i + ∑ j : Fin (count i), fp i j = a
        rw [hbase, hfp_sum i, two_nsmul, add_neg_cancel_right]
      · simp [ℓ]

/-- Lemma 2.5 (`\label{lem2}`, part 1): for any finite abelian group `A` with `|A| ≥ 3`, a
generalized sun graph `G` is `A`-vertex magic if and only if each non-pendant vertex of `G` is a
support vertex. -/
theorem lemma_2_5_isGeneralizedSun_isVertexMagic_iff {V A : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) (hSun : IsGeneralizedSun G) :
    G.IsVertexMagic A ↔ ∀ v : V, ¬ G.IsPendant v → G.IsSupportVertex v :=
  isGeneralizedSun_isVertexMagic_iff_of_exists_pair (exists_pair_ne_zero_of_three_le_card hA) hSun

private lemma exists_pair_or_iso_zmod_two (A : Type*) [AddCommGroup A] [Nontrivial A] :
    (∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∨ Nonempty (ZMod 2 ≃+ A) := by
  classical
  obtain ⟨a, ha0⟩ := exists_ne (0 : A)
  by_cases hall : ∀ x : A, x ≠ 0 → x = a
  · right
    have h2 : a + a = 0 := by
      by_contra hne
      have heq := hall (a + a) hne
      exact ha0 (by simpa using congrArg (· - a) heq)
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    let toA : ZMod 2 → A := fun z ↦ z.val • a
    refine ⟨{
      toFun := toA
      invFun := fun x ↦ if x = 0 then 0 else 1
      left_inv := fun z ↦ by
        have hlt := z.val_lt
        rcases (by omega : z.val = 0 ∨ z.val = 1) with hz0 | hz1
        · have hz : z = 0 := ZMod.val_injective 2 (hz0.trans hv0.symm)
          subst hz
          simp [toA, hv0]
        · have hz : z = 1 := ZMod.val_injective 2 (hz1.trans hv1.symm)
          subst hz
          simp [toA, hv1, ha0]
      right_inv := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          simp [toA, hv0]
        · rw [hall x hx]
          simp [toA, hv1, ha0]
      map_add' := fun z₁ z₂ ↦ by
        have hlt1 := z₁.val_lt
        have hlt2 := z₂.val_lt
        rcases (by omega : z₁.val = 0 ∨ z₁.val = 1) with hz₁ | hz₁ <;>
          rcases (by omega : z₂.val = 0 ∨ z₂.val = 1) with hz₂ | hz₂
        · have h1 : z₁ = 0 := ZMod.val_injective 2 (hz₁.trans hv0.symm)
          have h2' : z₂ = 0 := ZMod.val_injective 2 (hz₂.trans hv0.symm)
          subst h1; subst h2'; simp [toA, hv0]
        · have h1 : z₁ = 0 := ZMod.val_injective 2 (hz₁.trans hv0.symm)
          subst h1; simp [toA, hv0]
        · have h2' : z₂ = 0 := ZMod.val_injective 2 (hz₂.trans hv0.symm)
          subst h2'; simp [toA, hv0]
        · have h1 : z₁ = 1 := ZMod.val_injective 2 (hz₁.trans hv1.symm)
          have h2' : z₂ = 1 := ZMod.val_injective 2 (hz₂.trans hv1.symm)
          subst h1; subst h2'
          have h11 : (1 + 1 : ZMod 2) = 0 := rfl
          simp [toA, h11, hv0, hv1, h2] }⟩
  · left
    push Not at hall
    obtain ⟨b, hb0, hba⟩ := hall
    exact ⟨a, b, ha0, hb0, hba.symm⟩

/-- Lemma 2.5 (`\label{lem2}`, part 2, iff): a generalized sun graph `G` is group vertex magic if
and only if every non-pendant vertex of `G` is an odd support vertex. -/
theorem lemma_2_5_isGeneralizedSun_isGroupVertexMagic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hSun : IsGeneralizedSun G) :
    G.IsGroupVertexMagic ↔
      ∀ v : V, ¬ G.IsPendant v → Odd (G.degree v) ∧ G.IsSupportVertex v := by
  obtain ⟨_, _, _, _, hlt, hpend⟩ := isGeneralizedSun_iff.mp hSun
  obtain ⟨k, count, hk3, ⟨i₀, hi₀⟩, ⟨e⟩⟩ := isGeneralizedSun_iff_exists_iso_attachPendants.mp hSun
  have hp₀ : G.IsPendant (e.symm (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩)) :=
    (e.isPendant_iff (e.symm (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩))).mp (by
      rw [e.apply_symm_apply]
      exact isPendant_attachPendants_inr (cycleGraph k) count ⟨i₀, ⟨0, hi₀⟩⟩)
  refine ⟨fun hG v hv ↦ ?_, fun hall ↦ isGroupVertexMagic_iff.mpr fun A _ _ ↦ ?_⟩
  · have hZ3 : G.IsVertexMagic (ZMod 3) := hG.isVertexMagic (ZMod 3)
    have hsup := (lemma_2_5_isGeneralizedSun_isVertexMagic_iff
      (by decide : 3 ≤ Fintype.card (ZMod 3)) hSun).mp hZ3 v hv
    have hZ2 := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
      v (e.symm (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩))
    rw [isPendant_iff.mp hp₀] at hZ2
    exact ⟨Nat.odd_iff.mpr hZ2, hsup⟩
  · rcases exists_pair_or_iso_zmod_two A with hpair | hIsoZ2
    · exact (isGeneralizedSun_isVertexMagic_iff_of_exists_pair hpair hSun).mpr
        fun v hv ↦ (hall v hv).2
    · obtain ⟨isoZ2⟩ := hIsoZ2
      have hZ2 : G.IsVertexMagic (ZMod 2) := by
        rw [isVertexMagic_zmod_two_iff]
        intro u w
        have hpar : ∀ x : V, G.degree x % 2 = 1 := by
          intro x
          by_cases hx : G.IsPendant x
          · rw [isPendant_iff.mp hx]
          · exact Nat.odd_iff.mp (hall x hx).1
        rw [hpar u, hpar w]
      exact hZ2.of_injective_addMonoidHom (ι := isoZ2.toAddMonoidHom) isoZ2.injective

/-- Direct `attachPendants` corollary of Lemma 2.5: for `3 ≤ k` and `∃ i, 0 < count i`,
`(cycleGraph k).attachPendants count` is group vertex magic if and only if `Odd (count i)` for
every `i : Fin k`. -/
theorem attachPendants_cycleGraph_isGroupVertexMagic_iff {k : ℕ} (hk : 3 ≤ k)
    (count : Fin k → ℕ) (hpos : ∃ i : Fin k, 0 < count i) :
    ((cycleGraph k).attachPendants count).IsGroupVertexMagic ↔ ∀ i : Fin k, Odd (count i) := by
  have hSun := isGeneralizedSun_attachPendants_cycleGraph hk count hpos
  rw [lemma_2_5_isGeneralizedSun_isGroupVertexMagic_iff hSun]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  have hMin : ∀ u : Fin (m + 3), 2 ≤ (cycleGraph (m + 3)).degree u := fun u ↦ by
    rw [cycleGraph_degree_three_le]
  refine ⟨fun hall i ↦ ?_, fun hodd v hv ↦ ?_⟩
  · have hnp : ¬ ((cycleGraph (m + 3)).attachPendants count).IsPendant (Sum.inl i) := by
      rw [isPendant_iff, (cycleGraph (m + 3)).degree_attachPendants_inl count i]
      have := hMin i
      omega
    obtain ⟨hdeg_odd, _⟩ := hall (Sum.inl i) hnp
    rw [(cycleGraph (m + 3)).degree_attachPendants_inl count i, cycleGraph_degree_three_le]
      at hdeg_odd
    obtain ⟨r, hr⟩ := hdeg_odd
    exact ⟨r - 1, by omega⟩
  · rcases v with i | p
    · have hc_odd := hodd i
      have hc_pos : 0 < count i := by obtain ⟨r, hr⟩ := hc_odd; omega
      refine ⟨?_, (isSupportVertex_attachPendants_inl_iff hMin count i).mpr hc_pos⟩
      rw [(cycleGraph (m + 3)).degree_attachPendants_inl count i, cycleGraph_degree_three_le]
      obtain ⟨r, hr⟩ := hc_odd
      exact ⟨r + 1, by omega⟩
    · exact absurd (isPendant_attachPendants_inr (cycleGraph (m + 3)) count p) hv

end GeneralizedSun

/-! ### 4. Lemma 2.6: Cauchy's Theorem and Finite Abelian Order Helpers -/

section CauchyHelpers

/-- Lemma 2.6 (`\label{lem3}`, multiplicative): Cauchy's theorem for finite groups. -/
theorem lemma_2_6_cauchy {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Fintype.card G) : ∃ x : G, orderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card p hdvd

/-- Lemma 2.6 (`\label{lem3}`, additive): Cauchy's theorem for finite additive groups. -/
theorem lemma_2_6_cauchy_add {A : Type*} [AddGroup A] [Fintype A] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Fintype.card A) : ∃ x : A, addOrderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_prime_addOrderOf_dvd_card p hdvd

/-- A finite additive abelian group `A` contains an involution if and only if `|A|` is even. -/
theorem exists_isInvolution_iff_even_card {A : Type*} [AddCommGroup A] [Fintype A] :
    (∃ h : A, IsInvolution h) ↔ Even (Fintype.card A) := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hEven ↦ ?_⟩
  · have h2 : 2 ∣ Fintype.card A := by
      rw [← isInvolution_iff_addOrderOf_eq_two.mp hh]
      exact addOrderOf_dvd_card (x := h)
    exact even_iff_two_dvd.mpr h2
  · obtain ⟨h, hh⟩ := lemma_2_6_cauchy_add Nat.prime_two (even_iff_two_dvd.mp hEven)
    exact ⟨h, isInvolution_iff_addOrderOf_eq_two.mpr hh⟩

/-- For a finite additive abelian group `A` and `m : ℕ`, there exists `g : A` with `g ≠ 0` and
`m • g = 0` if and only if `Nat.gcd m (Fintype.card A) ≠ 1`. -/
theorem exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one {A : Type*} [AddCommGroup A] [Fintype A]
    (m : ℕ) :
    (∃ g : A, g ≠ 0 ∧ m • g = 0) ↔ Nat.gcd m (Fintype.card A) ≠ 1 := by
  refine ⟨fun ⟨g, hg0, hmg⟩ hgcd1 ↦ ?_, fun hgcd ↦ ?_⟩
  · have hd1 : addOrderOf g ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmg
    have hd2 : addOrderOf g ∣ Fintype.card A := addOrderOf_dvd_card (x := g)
    have hd_gcd : addOrderOf g ∣ Nat.gcd m (Fintype.card A) := Nat.dvd_gcd hd1 hd2
    rw [hgcd1, Nat.dvd_one] at hd_gcd
    exact hg0 (one_nsmul g ▸ hd_gcd ▸ addOrderOf_nsmul_eq_zero g)
  · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hp_m : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_left m (Fintype.card A))
    have hp_card : p ∣ Fintype.card A := hp_dvd.trans (Nat.gcd_dvd_right m (Fintype.card A))
    obtain ⟨g, hg_ord⟩ := lemma_2_6_cauchy_add hp_prime hp_card
    refine ⟨g, ?_, ?_⟩
    · intro hg0
      rw [hg0, addOrderOf_zero] at hg_ord
      exact hp_prime.ne_one hg_ord.symm
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hg_ord.symm ▸ hp_m)

end CauchyHelpers

end Papers.arxiv_2303_04588
