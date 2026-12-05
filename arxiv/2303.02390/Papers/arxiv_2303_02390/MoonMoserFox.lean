module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_02390.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moon–Moser Bound, Theorem 3 (Fox et al.), Algorithm 1 Superset Correctness, and Clique-Sum Bounds

Proves all sound combinatorial theorems of `arXiv:2303.02390` unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Moon–Moser bound** (`card_maximalCliquesFinset_le_moonMoser`): every finite simple graph on `n`
  vertices has at most `3 ^ (n / 3)` maximal cliques (cited in `main.tex:322`).
- **Three-way maximal-clique partition** (`main.tex:154-158`) and **Fox et al. weakly `c`-closed
  clique bound** (`card_maximalCliquesFinset_le_of_isWeaklyCClosedOrdering`): every weakly
  `c`-closed graph on `n ≥ 1` vertices (`c ≥ 1`) has at most `3 ^ ((c - 1) / 3) * n ^ 2` maximal
  cliques.
- **Theorem 3** (`main.tex:148-151`): proves both Fox et al.'s sharp bound
  `F(n, c) ≤ 3 ^ ((c - 1) / 3) * n ^ 2` (`fox_bound_sharp`) and the literal inequality
  `F(n, c) ≤ 3 ^ (c - 1 / 3) * n ^ 2` (`theorem_fox_clique_bound`).
- **Algorithm 1 (`CClosedClique`, `main.tex:99-122, 160`) superset correctness**:
  `maximalCliquesFinset_subset_alg1Cliques`.
- **Unconditional subgraph clique-sum bound** (`sum_card_wedgeMaximalCliques_le_stepUnion`,
  `sum_card_wedgeMaximalCliques_le_stepInduced`): `∑_{u ∈ A_i} β_u ≤ |A_i| * α_i ≤ n * α_i`
  for both `stepUnionGraph` and `stepInducedGraph`, proved directly by injectivity without relying
  on the refuted Theorems 4 and 5.
- **Type-3 partial characterization** (`exists_other_wedgeNeighbors_of_type3_extension`): explains
  the exact restriction under which the conclusion of Theorem 4 holds.
-/

public section

namespace Papers.arxiv_2303_02390

/-! ### Elementary Exponential Inequality and Moon–Moser Bound -/

section MoonMoser

/-- Elementary integer bound `k ^ 3 ≤ 3 ^ k` for all `k : ℕ`. -/
theorem pow_three_le_three_pow (k : ℕ) : k ^ 3 ≤ 3 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m' + 3 =>
      have hstep : (m' + 3 + 1) ^ 3 ≤ 3 * (m' + 3) ^ 3 := by
        have hdiff : (m' + 3 + 1) ^ 3 + (2 * m' ^ 3 + 15 * m' ^ 2 + 33 * m' + 17) =
            3 * (m' + 3) ^ 3 := by ring
        omega
      calc (m' + 3 + 1) ^ 3
          ≤ 3 * (m' + 3) ^ 3 := hstep
        _ ≤ 3 * 3 ^ (m' + 3) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (m' + 3 + 1) := by ring

/-- Real form of `k ^ 3 ≤ 3 ^ k`: `(k : ℝ) ≤ 3 ^ ((k : ℝ) / 3)` for every `k : ℕ`. -/
theorem nat_le_three_rpow_div_three (k : ℕ) :
    (k : ℝ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by positivity
  have hpow : ((k : ℝ)) ^ 3 ≤ ((3 : ℝ) ^ ((k : ℝ) / 3)) ^ 3 := by
    have hr : ((3 : ℝ) ^ ((k : ℝ) / 3)) ^ (3 : ℕ) = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((k : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      have hdiv : ((k : ℝ) / 3) * (3 : ℕ) = (k : ℝ) := by norm_num
      rw [hdiv, Real.rpow_natCast]
    rw [hr]
    exact_mod_cast pow_three_le_three_pow k
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) h3pos hpow

/-- Maximal cliques of `G` containing `u` inject into maximal cliques of `G.induce (N(u))`. -/
private lemma card_maximalCliquesFinset_filter_mem_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) [Fintype (G.neighborSet u)] :
    (G.maximalCliquesFinset.filter fun C ↦ u ∈ C).card ≤
      (G.induce (G.neighborSet u)).maximalCliquesFinset.card := by
  classical
  let f : Finset V → Finset (G.neighborSet u) :=
    fun C ↦ (C.erase u).subtype (· ∈ G.neighborSet u)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro C hC
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hC
    rcases hC with ⟨⟨hCcl, hCmax⟩, huC⟩
    rw [Finset.mem_coe, SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hx hy
      exact hCcl hx.2 hy.2 (Subtype.coe_ne_coe.mpr hxy)
    · intro x hx
      have hxC : x.1 ∉ C := by
        intro hxC
        apply hx
        simp only [f, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
        exact ⟨G.ne_of_adj x.2 |>.symm, hxC⟩
      rcases hCmax x.1 hxC with ⟨y, hyC, hna⟩
      have hyu : y ≠ u := by
        intro rfl
        exact hna x.2.symm
      have hyN : y ∈ G.neighborSet u := hCcl huC hyC hyu.symm
      refine ⟨⟨y, hyN⟩, ?_, hna⟩
      simp only [f, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
      exact ⟨hyu, hyC⟩
  · intro C₁ hC₁ C₂ hC₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_maximalCliquesFinset_iff] at hC₁ hC₂
    have herase : C₁.erase u = C₂.erase u := by
      ext x
      constructor
      · intro hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hxN : x ∈ G.neighborSet u := hC₁.1.prop hC₁.2 (Finset.mem_erase.mp hx).2 hxu.symm
        have h1 : (⟨x, hxN⟩ : G.neighborSet u) ∈ f C₁ := Finset.mem_subtype.mpr hx
        rw [hfeq] at h1
        exact Finset.mem_subtype.mp h1
      · intro hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hxN : x ∈ G.neighborSet u := hC₂.1.prop hC₂.2 (Finset.mem_erase.mp hx).2 hxu.symm
        have h2 : (⟨x, hxN⟩ : G.neighborSet u) ∈ f C₂ := Finset.mem_subtype.mpr hx
        rw [← hfeq] at h2
        exact Finset.mem_subtype.mp h2
    rw [← Finset.insert_erase hC₁.2, ← Finset.insert_erase hC₂.2, herase]

/-- Strong induction helper for the Moon–Moser theorem. -/
private lemma card_maximalCliquesFinset_le_moonMoser_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      (G.maximalCliquesFinset.card : ℝ) ≤ (3 : ℝ) ^ ((n : ℝ) / 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn
    classical
    by_cases h0 : n = 0
    · subst h0
      have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hsub : G.maximalCliquesFinset ⊆ {∅} := by
        intro C _
        rw [Finset.mem_singleton]
        exact Finset.eq_empty_of_isEmpty C
      have hcard : G.maximalCliquesFinset.card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hle : (G.maximalCliquesFinset.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using hle
    · have hne : (Finset.univ : Finset V).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact Fintype.card_pos_iff.mp (hn ▸ Nat.pos_of_ne_zero h0)
      obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) hne
      let S : Finset V := (G.neighborFinset v)ᶜ
      have hvS : v ∈ S := by simp [S]
      have hk_pos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      have hdeg_add : G.degree v + S.card = n := by
        rw [← hn, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_add_card_compl (G.neighborFinset v)
      have hcover : G.maximalCliquesFinset ⊆
          S.biUnion fun u ↦ G.maximalCliquesFinset.filter (u ∈ ·) := by
        intro C hC
        rw [Finset.mem_biUnion]
        by_cases hvC : v ∈ C
        · exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hC, hvC⟩⟩
        · have hmax := SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp
            (SimpleGraph.mem_maximalCliquesFinset_iff.mp hC)
          obtain ⟨u, huC, hna⟩ := hmax.2 v hvC
          refine ⟨u, ?_, Finset.mem_filter.mpr ⟨hC, huC⟩⟩
          simp [S, hna]
      have hcard_le : (G.maximalCliquesFinset.card : ℝ) ≤
          ∑ u ∈ S, ((G.maximalCliquesFinset.filter (u ∈ ·)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have hterm : ∀ u ∈ S,
          ((G.maximalCliquesFinset.filter (u ∈ ·)).card : ℝ) ≤
            (3 : ℝ) ^ (((n - S.card : ℕ) : ℝ) / 3) := by
        intro u _
        have hdu_le : G.degree u ≤ n - S.card := by
          have h1 : G.degree u ≤ G.degree v := hvmax u (Finset.mem_univ u)
          omega
        have hdu_lt : G.degree u < n := by omega
        have hcard_u : Fintype.card (G.neighborSet u) = G.degree u :=
          SimpleGraph.card_neighborSet_eq_degree (G := G) (v := u)
        calc ((G.maximalCliquesFinset.filter (u ∈ ·)).card : ℝ)
            ≤ ((G.induce (G.neighborSet u)).maximalCliquesFinset.card : ℝ) := by
              exact_mod_cast card_maximalCliquesFinset_filter_mem_le G u
          _ ≤ (3 : ℝ) ^ ((G.degree u : ℝ) / 3) := ih (G.degree u) hdu_lt _ hcard_u
          _ ≤ (3 : ℝ) ^ (((n - S.card : ℕ) : ℝ) / 3) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hdu_le' : (G.degree u : ℝ) ≤ ((n - S.card : ℕ) : ℝ) := by exact_mod_cast hdu_le
              linarith
      calc (G.maximalCliquesFinset.card : ℝ)
          ≤ ∑ u ∈ S, ((G.maximalCliquesFinset.filter (u ∈ ·)).card : ℝ) := hcard_le
        _ ≤ ∑ _u ∈ S, (3 : ℝ) ^ (((n - S.card : ℕ) : ℝ) / 3) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (3 : ℝ) ^ (((n - S.card : ℕ) : ℝ) / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 : ℝ) ^ ((S.card : ℝ) / 3) * (3 : ℝ) ^ (((n - S.card : ℕ) : ℝ) / 3) := by
            gcongr
            exact nat_le_three_rpow_div_three S.card
        _ = (3 : ℝ) ^ ((n : ℝ) / 3) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            have hle : S.card ≤ n := by omega
            rw [Nat.cast_sub hle]
            ring

/-- **Moon–Moser Theorem** (Moon & Moser 1965, cited in `main.tex:322`): every finite simple graph
on `n` vertices has at most `3 ^ (n / 3)` maximal cliques. -/
theorem card_maximalCliquesFinset_le_moonMoser {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.maximalCliquesFinset.card : ℝ) ≤ (3 : ℝ) ^ ((Fintype.card V : ℝ) / 3) :=
  card_maximalCliquesFinset_le_moonMoser_aux (Fintype.card V) G rfl

end MoonMoser

/-! ### Three-Way Maximal-Clique Classification and Theorem 3 (`main.tex:148-158`) -/

section FoxBound

/-- Three-way partition bound (`main.tex:154-158`): deleting a vertex `v` bounds
`|M(G)| ≤ |M(G \ {v})| + ∑_{u ∉ N[v]} |M(G[N(v) ∩ N(u)])|`. -/
theorem card_maximalCliquesFinset_le_erase_add_sum_commonNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    let _ : Fintype ({x : V | x ≠ v} : Set V) := Fintype.ofFinite _
    let _ : DecidableEq V := Classical.decEq V
    G.maximalCliquesFinset.card ≤
      (G.induce ({x : V | x ≠ v} : Set V)).maximalCliquesFinset.card +
        ∑ u ∈ (G.neighborFinset v)ᶜ.erase v,
          let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
          (G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card := by
  classical
  let V' : Set V := {x : V | x ≠ v}
  let _ : Fintype V' := Fintype.ofFinite _
  let proj : Finset V → Finset V' := fun C ↦ (C.erase v).subtype (· ∈ V')
  let T12 : Finset (Finset V) :=
    G.maximalCliquesFinset.filter fun C ↦ proj C ∈ (G.induce V').maximalCliquesFinset
  let T3 : Finset (Finset V) :=
    G.maximalCliquesFinset.filter fun C ↦ proj C ∉ (G.induce V').maximalCliquesFinset
  have hpart : G.maximalCliquesFinset.card = T12.card + T3.card := by
    simpa [T12, T3] using (Finset.card_filter_add_card_filter_not
      (s := G.maximalCliquesFinset) (p := fun C ↦ proj C ∈ (G.induce V').maximalCliquesFinset)).symm
  -- Bound on Types 1 and 2 combined: `proj` is injective on `T12`.
  have hT12 : T12.card ≤ (G.induce V').maximalCliquesFinset.card := by
    refine Finset.card_le_card_of_injOn proj (fun C hC ↦ (Finset.mem_filter.mp hC).2) ?_
    intro C₁ hC₁ C₂ hC₂ hpeq
    have hM1 := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC₁).1
    have hM2 := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC₂).1
    have herase : C₁.erase v = C₂.erase v := by
      ext x
      by_cases hxv : x = v
      · simp [hxv]
      · have hxV' : x ∈ V' := hxv
        have h1 : (⟨x, hxV'⟩ : V') ∈ proj C₁ ↔ x ∈ C₁.erase v := Finset.mem_subtype
        have h2 : (⟨x, hxV'⟩ : V') ∈ proj C₂ ↔ x ∈ C₂.erase v := Finset.mem_subtype
        rw [← h1, hpeq, h2]
    by_cases hv1 : v ∈ C₁ <;> by_cases hv2 : v ∈ C₂
    · rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, herase]
    · exfalso
      have hsub : (C₂ : Set V) ⊆ (C₁ : Set V) := by
        intro x hx
        have hxv : x ≠ v := fun h ↦ hv2 (h ▸ hx)
        have : x ∈ C₂.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        rw [← herase] at this
        exact (Finset.mem_erase.mp this).2
      exact hv2 (hM2.2 hM1.1 hsub hv1)
    · exfalso
      have hsub : (C₁ : Set V) ⊆ (C₂ : Set V) := by
        intro x hx
        have hxv : x ≠ v := fun h ↦ hv1 (h ▸ hx)
        have : x ∈ C₁.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        rw [herase] at this
        exact (Finset.mem_erase.mp this).2
      exact hv1 (hM1.2 hM2.1 hsub hv2)
    · rw [← Finset.erase_eq_of_notMem hv1, ← Finset.erase_eq_of_notMem hv2, herase]
  -- Bound on Type 3: every `C ∈ T3` contains `v` and yields a maximal clique in some `N(v) ∩ N(u)`.
  let A : Finset V := (G.neighborFinset v)ᶜ.erase v
  let B : V → Finset (Finset V) := fun u ↦
    T3.filter fun C ↦ (∀ x ∈ C.erase v, G.Adj u x)
  have hT3_cover : T3 ⊆ A.biUnion B := by
    intro C hC
    have hCM : Maximal G.IsClique (C : Set V) :=
      SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC).1
    have hnotM : proj C ∉ (G.induce V').maximalCliquesFinset := (Finset.mem_filter.mp hC).2
    have hproj_cl : (G.induce V').IsClique (proj C : Set V') := by
      intro x hx y hy hxy
      simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hx hy
      exact hCM.1 hx.2 hy.2 (Subtype.coe_ne_coe.mpr hxy)
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hnotM
    push Not at hnotM
    obtain ⟨⟨u, huv⟩, hu_not_proj, hu_adj_all⟩ := hnotM hproj_cl
    have huC : u ∉ C := by
      intro huC
      apply hu_not_proj
      simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
      exact ⟨huv, huC⟩
    have hvC : v ∈ C := by
      by_contra hvC
      obtain ⟨y, hyC, hna⟩ :=
        (SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp hCM).2 u huC
      have hyv : y ≠ v := fun h ↦ hvC (h ▸ hyC)
      have hy_proj : (⟨y, hyv⟩ : V') ∈ (proj C : Set V') := by
        simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
        exact ⟨hyv, hyC⟩
      exact hna (hu_adj_all ⟨y, hyv⟩ hy_proj)
    have hna_vu : ¬ G.Adj v u := by
      intro hadj
      obtain ⟨y, hyC, hna⟩ :=
        (SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp hCM).2 u huC
      by_cases hyv : y = v
      · subst hyv
        exact hna hadj.symm
      · have hy_proj : (⟨y, hyv⟩ : V') ∈ (proj C : Set V') := by
          simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
          exact ⟨hyv, hyC⟩
        exact hna (hu_adj_all ⟨y, hyv⟩ hy_proj)
    rw [Finset.mem_biUnion]
    refine ⟨u, ?_, Finset.mem_filter.mpr ⟨hC, ?_⟩⟩
    · exact Finset.mem_erase.mpr ⟨huv, by simp [hna_vu]⟩
    · intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hx_proj : (⟨x, hxv⟩ : V') ∈ (proj C : Set V') := by
        simp only [proj, Finset.mem_coe, Finset.mem_subtype]
        exact hx
      exact hu_adj_all ⟨x, hxv⟩ hx_proj
  have hB_card : ∀ u ∈ A,
      (B u).card ≤
        let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
        (G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card := by
    intro u _
    let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
    let g : Finset V → Finset (G.commonNeighbors v u) :=
      fun C ↦ (C.erase v).subtype (· ∈ G.commonNeighbors v u)
    have hvC_of_T3 : ∀ C ∈ T3, v ∈ C := by
      intro C hC
      have hCM := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC).1
      have hnotM := (Finset.mem_filter.mp hC).2
      by_contra hvC
      apply hnotM
      rw [SimpleGraph.mem_maximalCliquesFinset_iff,
        SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hx hy
        exact hCM.1 hx.2 hy.2 (Subtype.coe_ne_coe.mpr hxy)
      · intro x hx
        have hxC : x.1 ∉ C := by
          intro hxC
          apply hx
          simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
          exact ⟨x.2, hxC⟩
        obtain ⟨y, hyC, hna⟩ :=
          (SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp hCM).2 x.1 hxC
        have hyv : y ≠ v := fun h ↦ hvC (h ▸ hyC)
        refine ⟨⟨y, hyv⟩, ?_, hna⟩
        simp only [proj, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
        exact ⟨hyv, hyC⟩
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCT3, hu_all⟩
      have hCM := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hCT3).1
      have hvC := hvC_of_T3 C hCT3
      rw [Finset.mem_coe, SimpleGraph.mem_maximalCliquesFinset_iff,
        SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [g, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hx hy
        exact hCM.1 hx.2 hy.2 (Subtype.coe_ne_coe.mpr hxy)
      · intro w hw
        have hwv : w.1 ≠ v := (G.ne_of_adj w.2.1).symm
        have hwC : w.1 ∉ C := by
          intro hwC
          apply hw
          simp only [g, Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase]
          exact ⟨hwv, hwC⟩
        obtain ⟨y, hyC, hna⟩ :=
          (SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp hCM).2 w.1 hwC
        have hyv : y ≠ v := by
          intro rfl
          exact hna w.2.1.symm
        have hy_erase : y ∈ C.erase v := Finset.mem_erase.mpr ⟨hyv, hyC⟩
        have hy_cn : y ∈ G.commonNeighbors v u :=
          ⟨hCM.1 hvC hyC hyv.symm, hu_all y hy_erase⟩
        refine ⟨⟨y, hy_cn⟩, ?_, hna⟩
        simp only [g, Finset.mem_coe, Finset.mem_subtype]
        exact hy_erase
    · intro C₁ hC₁ C₂ hC₂ hgeq
      rcases Finset.mem_filter.mp hC₁ with ⟨hC₁T3, hu1⟩
      rcases Finset.mem_filter.mp hC₂ with ⟨hC₂T3, hu2⟩
      have hM1 := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC₁T3).1
      have hM2 := SimpleGraph.mem_maximalCliquesFinset_iff.mp (Finset.mem_filter.mp hC₂T3).1
      have hv1 := hvC_of_T3 C₁ hC₁T3
      have hv2 := hvC_of_T3 C₂ hC₂T3
      have herase : C₁.erase v = C₂.erase v := by
        ext x
        constructor
        · intro hx
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hcn : x ∈ G.commonNeighbors v u :=
            ⟨hM1.1 hv1 (Finset.mem_erase.mp hx).2 hxv.symm, hu1 x hx⟩
          have h1 : (⟨x, hcn⟩ : G.commonNeighbors v u) ∈ g C₁ := Finset.mem_subtype.mpr hx
          rw [hgeq] at h1
          exact Finset.mem_subtype.mp h1
        · intro hx
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hcn : x ∈ G.commonNeighbors v u :=
            ⟨hM2.1 hv2 (Finset.mem_erase.mp hx).2 hxv.symm, hu2 x hx⟩
          have h2 : (⟨x, hcn⟩ : G.commonNeighbors v u) ∈ g C₂ := Finset.mem_subtype.mpr hx
          rw [← hgeq] at h2
          exact Finset.mem_subtype.mp h2
      rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, herase]
  have hT3 : T3.card ≤ ∑ u ∈ A,
      let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
      (G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card :=
    (Finset.card_le_card hT3_cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hB_card))
  exact hpart ▸ Nat.add_le_add hT12 hT3

/-- Inductive helper for the sharp Fox et al. bound on weakly `c`-closed graphs. -/
private lemma card_maximalCliquesFinset_le_weaklyCClosed_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℕ},
      1 ≤ c → 1 ≤ n → ∀ (σ : Fin n ≃ V),
      IsWeaklyCClosedOrdering G c σ →
      (G.maximalCliquesFinset.card : ℝ) ≤
        1 + (((n * (n - 1) / 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ hn _ _
    omega
  | succ m ih =>
    intro V _ G c hc _ σ hσ
    classical
    by_cases hm : m = 0
    · subst hm
      have hcardV : Fintype.card V = 1 := by
        rw [← Fintype.card_fin 1]
        exact Fintype.card_congr σ.symm
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcardV
      have _ : Unique V := ⟨⟨x⟩, hx⟩
      have hsub : G.maximalCliquesFinset ⊆ {Finset.univ} := by
        intro C hC
        rw [Finset.mem_singleton]
        have hM := SimpleGraph.mem_maximalCliquesFinset_iff.mp hC
        ext y
        simp only [Finset.mem_univ, iff_true]
        have hcl_univ : G.IsClique (Set.univ : Set V) := by
          intro a _ b _ hab
          exact absurd (Subsingleton.elim a b) hab
        exact hM.2 hcl_univ (Set.subset_univ _) (Set.mem_univ y)
      have hle : G.maximalCliquesFinset.card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hleR : (G.maximalCliquesFinset.card : ℝ) ≤ 1 := by exact_mod_cast hle
      have hnonneg : (0 : ℝ) ≤
          (((1 * (1 - 1) / 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by positivity
      linarith
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
      let v : V := σ 0
      let V' : Set V := {x : V | x ≠ v}
      let _ : Fintype V' := Fintype.ofFinite _
      let σ' : Fin m ≃ V' :=
        { toFun := fun j ↦ ⟨σ j.succ, fun h ↦ Fin.succ_ne_zero j (σ.injective h)⟩
          invFun := fun x ↦ (σ.symm x.1).pred (fun h ↦ x.2 (by
            have := congrArg σ h; simpa [v] using this))
          left_inv := fun j ↦ by simp
          right_inv := fun x ↦ by
            apply Subtype.ext
            simp }
      have hσ' : IsWeaklyCClosedOrdering (G.induce V') c σ' := by
        rw [isWeaklyCClosedOrdering_iff_no_badPair]
        intro j x ⟨hne, hna, hcn⟩
        have hS_eq : Subtype.val '' (suffixSet σ' j) = suffixSet σ j.succ := by
          ext w
          simp only [Set.mem_image, mem_suffixSet_iff, Subtype.exists]
          constructor
          · rintro ⟨w', hw', hle, rfl⟩
            have hnz : σ.symm w' ≠ 0 := fun h ↦ hw' (by
              have := congrArg σ h; simpa [v] using this)
            have hsym : σ'.symm ⟨w', hw'⟩ = (σ.symm w').pred hnz := rfl
            rw [hsym] at hle
            exact Fin.le_def.mpr (by
              have hpos : 0 < (σ.symm w').val := Fin.pos_of_ne_zero hnz
              have hle' : j.val ≤ (σ.symm w').val - 1 := hle
              change j.val + 1 ≤ (σ.symm w').val
              omega)
          · intro hle
            have hw' : w ∈ V' := by
              intro rfl
              simp [v] at hle
            refine ⟨w, hw', ?_, rfl⟩
            change j.val ≤ (σ.symm w).val - 1
            have hle' : j.val + 1 ≤ (σ.symm w).val := hle
            omega
        have hsub_cn : (Subtype.val ∘ Subtype.val) ''
            (((G.induce V').induce (suffixSet σ' j)).commonNeighbors
              ⟨σ' j, mem_suffixSet_self σ' j⟩ x) ⊆
            Subtype.val ''
              ((G.induce (suffixSet σ j.succ)).commonNeighbors
                ⟨σ j.succ, mem_suffixSet_self σ j.succ⟩
                ⟨x.1.1, by rw [← hS_eq]; exact ⟨x.1, x.2, rfl⟩⟩) := by
          rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
          have hwS : w.1.1 ∈ suffixSet σ j.succ := by
            rw [← hS_eq]
            exact ⟨w.1, w.2, rfl⟩
          exact ⟨⟨w.1.1, hwS⟩, ⟨hw1, hw2⟩, rfl⟩
        have hinj : Function.Injective (Subtype.val ∘ Subtype.val :
            suffixSet σ' j → V) := Subtype.val_injective.comp Subtype.val_injective
        have hcn_le :
            (((G.induce V').induce (suffixSet σ' j)).commonNeighbors
              ⟨σ' j, mem_suffixSet_self σ' j⟩ x).encard ≤
            ((G.induce (suffixSet σ j.succ)).commonNeighbors
              ⟨σ j.succ, mem_suffixSet_self σ j.succ⟩
              ⟨x.1.1, by rw [← hS_eq]; exact ⟨x.1, x.2, rfl⟩⟩).encard := by
          calc _ = ((Subtype.val ∘ Subtype.val) '' _).encard := (hinj.encard_image _).symm
            _ ≤ (Subtype.val '' _).encard := Set.encard_le_encard hsub_cn
            _ = _ := Subtype.val_injective.encard_image _
        have hne' : (⟨σ j.succ, mem_suffixSet_self σ j.succ⟩ : suffixSet σ j.succ) ≠
            ⟨x.1.1, by rw [← hS_eq]; exact ⟨x.1, x.2, rfl⟩⟩ := by
          intro h
          apply hne
          apply Subtype.ext
          apply Subtype.ext
          exact Subtype.mk.inj h
        exact (isWeaklyCClosedOrdering_iff_no_badPair.mp hσ) j.succ
          ⟨x.1.1, by rw [← hS_eq]; exact ⟨x.1, x.2, rfl⟩⟩ ⟨hne', hna, le_trans hcn hcn_le⟩
      have hrec := card_maximalCliquesFinset_le_erase_add_sum_commonNeighbors G v
      have hrecR : (G.maximalCliquesFinset.card : ℝ) ≤
          ((G.induce V').maximalCliquesFinset.card : ℝ) +
            ∑ u ∈ (G.neighborFinset v)ᶜ.erase v,
              let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
              ((G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℝ) := by
        have h1 : (G.maximalCliquesFinset.card : ℝ) ≤
            (((G.induce V').maximalCliquesFinset.card +
              ∑ u ∈ (G.neighborFinset v)ᶜ.erase v,
                let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
                (G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hrec
        simpa [Nat.cast_add, Nat.cast_sum] using h1
      have hih : ((G.induce V').maximalCliquesFinset.card : ℝ) ≤
          1 + (((m * (m - 1) / 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) :=
        ih (G.induce V') hc hm_pos σ' hσ'
      have hsum : (∑ u ∈ (G.neighborFinset v)ᶜ.erase v,
            let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
            ((G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℝ)) ≤
          (m : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
        have hterm : ∀ u ∈ (G.neighborFinset v)ᶜ.erase v,
            let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
            ((G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℝ) ≤
              (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
          intro u hu
          let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          have hna : ¬ G.Adj v u := by
            have := (Finset.mem_erase.mp hu).2
            simpa using this
          have hcn_lt : (G.commonNeighbors v u).encard < (c : ℕ∞) := by
            have hnb := (isWeaklyCClosedOrdering_iff_no_badPair.mp hσ) 0
              ⟨u, by rw [suffixSet_zero]; trivial⟩
            by_contra hge
            push Not at hge
            have hcn_ind :
                ((G.induce (suffixSet σ 0)).commonNeighbors
                  ⟨σ 0, mem_suffixSet_self σ 0⟩
                  ⟨u, by rw [suffixSet_zero]; trivial⟩).encard =
                (G.commonNeighbors v u).encard := by
              rw [← Subtype.val_injective.encard_image]
              congr 1
              ext w
              simp [v, suffixSet_zero, SimpleGraph.mem_commonNeighbors]
            have hne0 : (⟨σ 0, mem_suffixSet_self σ 0⟩ : suffixSet σ 0) ≠
                ⟨u, by rw [suffixSet_zero]; trivial⟩ := by
              intro h
              exact huv (congrArg Subtype.val h).symm
            exact hnb ⟨hne0, hna, by rwa [hcn_ind]⟩
          have hcard_lt : Fintype.card (G.commonNeighbors v u) < c := by
            rw [← Nat.cast_lt (α := ℕ∞)]
            have henc : (G.commonNeighbors v u).encard =
                (Fintype.card (G.commonNeighbors v u) : ℕ∞) := by
              rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
            rwa [← henc]
          have hcard_le : Fintype.card (G.commonNeighbors v u) ≤ c - 1 := by omega
          calc ((G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℝ)
              ≤ (3 : ℝ) ^ ((Fintype.card (G.commonNeighbors v u) : ℝ) / 3) :=
                card_maximalCliquesFinset_le_moonMoser _
            _ ≤ (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have : (Fintype.card (G.commonNeighbors v u) : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by
                  exact_mod_cast hcard_le
                linarith
        have hA_card : ((G.neighborFinset v)ᶜ.erase v).card ≤ m := by
          have hcardV : Fintype.card V = m + 1 := by
            rw [← Fintype.card_fin (m + 1)]
            exact Fintype.card_congr σ.symm
          have hv_mem : v ∈ (G.neighborFinset v)ᶜ := by simp
          have hle1 : ((G.neighborFinset v)ᶜ.erase v).card + 1 ≤ Fintype.card V := by
            rw [Finset.card_erase_add_one hv_mem]
            exact Finset.card_le_univ _
          omega
        calc (∑ u ∈ (G.neighborFinset v)ᶜ.erase v,
              let _ : Fintype (G.commonNeighbors v u) := Fintype.ofFinite _
              ((G.induce (G.commonNeighbors v u)).maximalCliquesFinset.card : ℝ))
            ≤ ∑ _u ∈ (G.neighborFinset v)ᶜ.erase v, (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) :=
              Finset.sum_le_sum hterm
          _ = (((G.neighborFinset v)ᶜ.erase v).card : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
              gcongr
      have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        have hdiv : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
        have hdiv2 : 2 ∣ (m + 1) * m := by
          simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
        have heq : 2 * (m * (m - 1) / 2 + m) = 2 * ((m + 1) * m / 2) := by
          rw [Nat.mul_add, Nat.mul_div_cancel' hdiv, Nat.mul_div_cancel' hdiv2]
          cases m with
          | zero => omega
          | succ k => simp; ring
        omega
      calc (G.maximalCliquesFinset.card : ℝ)
          ≤ 1 + (((m * (m - 1) / 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) +
              (m : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by linarith
        _ = 1 + (((m * (m - 1) / 2 + m : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
            push_cast
            ring
        _ = 1 + ((((m + 1) * (m + 1 - 1) / 2 : ℕ) : ℝ)) *
              (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
            rw [Nat.add_sub_cancel, htri]

/-- **Sharp Fox–Roughgarden–Seshadhri–Wei–Wein bound** for weakly `c`-closed graphs: every weakly
`c`-closed graph on `n ≥ 1` vertices (`c ≥ 1`) has at most `3 ^ ((c - 1) / 3) * n ^ 2` maximal
cliques. -/
theorem card_maximalCliquesFinset_le_of_isWeaklyCClosed {V : Type*} [Fintype V]
    (G : SimpleGraph V) {c : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ Fintype.card V)
    (hG : IsWeaklyCClosed G c) :
    (G.maximalCliquesFinset.card : ℝ) ≤
      (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) * (Fintype.card V : ℝ) ^ 2 := by
  rcases isWeaklyCClosed_iff_exists_ordering.mp hG with ⟨n, σ, hσ⟩
  have hcard : Fintype.card V = n := by
    rw [← Fintype.card_fin n]
    exact Fintype.card_congr σ.symm
  rw [hcard] at hn ⊢
  have h1 := card_maximalCliquesFinset_le_weaklyCClosed_aux n G hc hn σ hσ
  have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hquad : (1 : ℕ) + n * (n - 1) / 2 ≤ n ^ 2 := by
    have hle : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
    cases n with
    | zero => omega
    | succ k =>
      have : (k + 1) * k / 2 ≤ k * (k + 1) := by
        rw [Nat.mul_comm]
        exact Nat.div_le_self _ _
      rw [Nat.add_sub_cancel]
      nlinarith
  have hquadR : (1 : ℝ) + ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hquad
  calc (G.maximalCliquesFinset.card : ℝ)
      ≤ 1 + ((n * (n - 1) / 2 : ℕ) : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := h1
    _ ≤ (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) +
          ((n * (n - 1) / 2 : ℕ) : ℝ) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by linarith
    _ = (1 + ((n * (n - 1) / 2 : ℕ) : ℝ)) * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by ring
    _ ≤ (n : ℝ) ^ 2 * (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) := by gcongr
    _ = (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) * (n : ℝ) ^ 2 := by ring

/-- Sharp Fox et al. bound on `F(n, c)`: for all positive integers `c, n`,
`F(n, c) ≤ 3 ^ ((c - 1) / 3) * n ^ 2`. -/
theorem fox_bound_sharp {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    (maxMaximalCliquesCClosed n c : ℝ) ≤
      (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) * (n : ℝ) ^ 2 := by
  obtain ⟨G, hG, hcard⟩ := exists_graph_card_eq_maxMaximalCliquesCClosed n c
  rw [← hcard]
  have hfin : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  simpa using card_maximalCliquesFinset_le_of_isWeaklyCClosed G hc hfin hG.isWeaklyCClosed

/-- **Theorem 3** (`main.tex:148-151`, literal statement): for all positive integers `c, n`,
`F(n, c) ≤ 3 ^ (c - 1 / 3) * n ^ 2`. Follows immediately from `fox_bound_sharp` since
`(c - 1) / 3 ≤ c - 1 / 3` for all `c ≥ 1`. -/
theorem theorem_fox_clique_bound {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    (maxMaximalCliquesCClosed n c : ℝ) ≤ (3 : ℝ) ^ ((c : ℝ) - 1 / 3) * (n : ℝ) ^ 2 := by
  calc (maxMaximalCliquesCClosed n c : ℝ)
      ≤ (3 : ℝ) ^ (((c - 1 : ℕ) : ℝ) / 3) * (n : ℝ) ^ 2 := fox_bound_sharp hc hn
    _ ≤ (3 : ℝ) ^ ((c : ℝ) - 1 / 3) * (n : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub hc, Nat.cast_one]
        have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith

end FoxBound

/-! ### Algorithm 1 Superset Correctness (`main.tex:99-122, 160`) -/

section Alg1Correctness

/-- Inductive invariant for `alg1SuffixCliques`: every emitted set is a clique inside
`suffixSet σ k`, and every maximal clique of `G[V_k]` is emitted. -/
private lemma alg1SuffixCliques_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    ∀ (m : ℕ) (k : ℕ) (hk : k < n), n - k = m →
      (∀ K ∈ alg1SuffixCliques G σ k hk,
        (K : Set V) ⊆ suffixSet σ ⟨k, hk⟩ ∧ G.IsClique (K : Set V)) ∧
      (∀ K : Finset V,
        (K : Set V) ⊆ suffixSet σ ⟨k, hk⟩ →
        G.IsClique (K : Set V) →
        (∀ w ∈ suffixSet σ ⟨k, hk⟩, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y) →
        K ∈ alg1SuffixCliques G σ k hk) := by
  intro m
  induction m with
  | zero =>
    intro k hk hm
    omega
  | succ m' ih =>
    intro k hk hm
    by_cases hlast : k + 1 = n
    · rw [alg1SuffixCliques_last G σ hk hlast]
      constructor
      · intro K hK
        rw [Finset.mem_singleton] at hK
        subst hK
        refine ⟨?_, by simp⟩
        intro x hx
        rw [Finset.mem_coe, Finset.mem_singleton] at hx
        subst hx
        exact mem_suffixSet_self σ ⟨k, hk⟩
      · intro K hsub _ hmax
        rw [Finset.mem_singleton]
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          have hxS := hsub hx
          rw [mem_suffixSet_iff] at hxS
          have hle : k ≤ (σ.symm x).val := hxS
          have hlt : (σ.symm x).val < n := (σ.symm x).isLt
          have heq : σ.symm x = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [← σ.apply_symm_apply x, heq]
        · rintro rfl
          by_contra hnot
          obtain ⟨y, hyK, hna⟩ := hmax (σ ⟨k, hk⟩) (mem_suffixSet_self σ ⟨k, hk⟩) hnot
          have hyS := hsub hyK
          rw [mem_suffixSet_iff] at hyS
          have hle : k ≤ (σ.symm y).val := hyS
          have hlt : (σ.symm y).val < n := (σ.symm y).isLt
          have heq : σ.symm y = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          have hyv : y = σ ⟨k, hk⟩ := by rw [← σ.apply_symm_apply y, heq]
          exact hnot (hyv ▸ hyK)
    · have hkn : k + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hk) hlast
      rw [alg1SuffixCliques_step G σ hk hkn]
      have hih := ih (k + 1) hkn (by omega)
      set v := σ ⟨k, hk⟩
      have hS_sub : suffixSet σ ⟨k + 1, hkn⟩ ⊆ suffixSet σ ⟨k, hk⟩ := by
        intro x hx
        rw [mem_suffixSet_iff] at hx ⊢
        exact le_trans (Fin.le_def.mpr (Nat.le_succ k)) hx
      constructor
      · intro K hK
        rw [Finset.mem_union] at hK
        rcases hK with hF | hR
        · rcases Finset.mem_image.mp hF with ⟨K', hK', rfl⟩
          have ⟨hK'sub, hK'cl⟩ := hih.1 K' hK'
          split_ifs with hadj
          · refine ⟨?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact mem_suffixSet_self σ ⟨k, hk⟩
              · exact hS_sub (hK'sub hx')
            · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
              exact ⟨hK'cl, fun x hx _ ↦ hadj x hx⟩
          · exact ⟨hK'sub.trans hS_sub, hK'cl⟩
        · rcases Finset.mem_biUnion.mp hR with ⟨u, _, hKu⟩
          rcases Finset.mem_image.mp hKu with ⟨K', hK', rfl⟩
          rw [mem_wedgeMaximalCliques_iff] at hK'
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact mem_suffixSet_self σ ⟨k, hk⟩
            · exact (mem_stepWedgeNeighbors_iff G σ ⟨k, hk⟩ u).mp (hK'.1 hx') |>.1
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            refine ⟨hK'.2.1, fun x hx _ ↦ ?_⟩
            exact (mem_stepWedgeNeighbors_iff G σ ⟨k, hk⟩ u).mp (hK'.1 hx) |>.2.1
      · intro K hsub hcl hmax
        rw [Finset.mem_union]
        by_cases hvK : v ∈ K
        · let K' := K.erase v
          have hK'sub : (K' : Set V) ⊆ suffixSet σ ⟨k + 1, hkn⟩ := by
            intro x hx
            have hx_ne : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxS : x ∈ suffixSet σ ⟨k, hk⟩ := hsub (Finset.mem_erase.mp hx).2
            rw [mem_suffixSet_iff] at hxS ⊢
            have hne_idx : σ.symm x ≠ ⟨k, hk⟩ := by
              intro heq
              exact hx_ne (by rw [← σ.apply_symm_apply x, heq])
            have hlt : k < (σ.symm x).val := lt_of_le_of_ne hxS (fun h ↦ hne_idx (Fin.ext h.symm))
            exact Nat.succ_le_of_lt hlt
          have hK'cl : G.IsClique (K' : Set V) :=
            hcl.subset (by intro x hx; exact (Finset.mem_erase.mp hx).2)
          have hv_adj_K' : ∀ x ∈ K', G.Adj v x := by
            intro x hx
            exact hcl hvK (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
          by_cases hK'max : ∀ w ∈ suffixSet σ ⟨k + 1, hkn⟩, w ∉ K' → ∃ y ∈ K', ¬ G.Adj w y
          · -- Type 2
            left
            rw [Finset.mem_image]
            refine ⟨K', hih.2 K' hK'sub hK'cl hK'max, ?_⟩
            split_ifs
            exact Finset.insert_erase hvK
          · -- Type 3
            right
            push Not at hK'max
            obtain ⟨u, huS, huK', hu_adj_K'⟩ := hK'max
            have huv : u ≠ v := by
              intro rfl
              rw [mem_suffixSet_iff] at huS
              simp [v] at huS
            have huK : u ∉ K := fun h ↦ huK' (Finset.mem_erase.mpr ⟨huv, h⟩)
            have hna_vu : ¬ G.Adj v u := by
              intro hadj
              obtain ⟨y, hyK, hna⟩ := hmax u (hS_sub huS) huK
              by_cases hyv : y = v
              · subst hyv
                exact hna hadj.symm
              · exact hna (hu_adj_K' y (Finset.mem_erase.mpr ⟨hyv, hyK⟩))
            have huA : u ∈ stepNonNeighbors G σ ⟨k, hk⟩ := by
              rw [mem_stepNonNeighbors_iff]
              rw [mem_suffixSet_iff] at huS
              exact ⟨Nat.lt_of_succ_le huS, hna_vu⟩
            rw [Finset.mem_biUnion]
            refine ⟨u, huA, Finset.mem_image.mpr ⟨K', ?_, Finset.insert_erase hvK⟩⟩
            rw [mem_wedgeMaximalCliques_iff]
            refine ⟨?_, hK'cl, ?_⟩
            · intro x hx
              rw [mem_stepWedgeNeighbors_iff]
              exact ⟨hS_sub (hK'sub hx), hv_adj_K' x hx, hu_adj_K' x hx⟩
            · intro w hwW hwK'
              have hw := (mem_stepWedgeNeighbors_iff G σ ⟨k, hk⟩ u).mp hwW
              have hwv : w ≠ v := (G.ne_of_adj hw.2.1).symm
              have hwK : w ∉ K := fun h ↦ hwK' (Finset.mem_erase.mpr ⟨hwv, h⟩)
              obtain ⟨y, hyK, hna⟩ := hmax w hw.1 hwK
              have hyv : y ≠ v := by
                intro rfl
                exact hna hw.2.1.symm
              exact ⟨y, Finset.mem_erase.mpr ⟨hyv, hyK⟩, hna⟩
        · -- Type 1
          left
          have hKsub' : (K : Set V) ⊆ suffixSet σ ⟨k + 1, hkn⟩ := by
            intro x hx
            have hxv : x ≠ v := fun h ↦ hvK (h ▸ hx)
            have hxS : x ∈ suffixSet σ ⟨k, hk⟩ := hsub hx
            rw [mem_suffixSet_iff] at hxS ⊢
            have hne_idx : σ.symm x ≠ ⟨k, hk⟩ := fun heq ↦
              hxv (by rw [← σ.apply_symm_apply x, heq])
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hxS (fun h ↦ hne_idx (Fin.ext h.symm)))
          have hKmax' : ∀ w ∈ suffixSet σ ⟨k + 1, hkn⟩, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y :=
            fun w hw ↦ hmax w (hS_sub hw)
          have hnot_all : ¬ ∀ x ∈ K, G.Adj v x := by
            intro hall
            obtain ⟨y, hyK, hna⟩ := hmax v (mem_suffixSet_self σ ⟨k, hk⟩) hvK
            exact hna (hall y hyK)
          rw [Finset.mem_image]
          exact ⟨K, hih.2 K hKsub' hcl hKmax', by simp [hnot_all]⟩

/-- **Algorithm 1 (`CClosedClique`, `main.tex:99-122, 160`) superset correctness**:
every maximal clique of `G` is returned by Algorithm 1, and every returned set is a clique. -/
theorem maximalCliquesFinset_subset_alg1Cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) :
    G.maximalCliquesFinset ⊆ alg1Cliques G hn σ ∧
      ∀ K ∈ alg1Cliques G hn σ, G.IsClique (K : Set V) := by
  rw [alg1Cliques_eq_suffixZero]
  have hspec := alg1SuffixCliques_spec G σ n 0 hn (Nat.sub_zero n)
  refine ⟨?_, fun K hK ↦ (hspec.1 K hK).2⟩
  intro K hK
  have hM := SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj.mp
    (SimpleGraph.mem_maximalCliquesFinset_iff.mp hK)
  exact hspec.2 K (by rw [suffixSet_zero_mk hn]; exact Set.subset_univ _) hM.1
    (fun w _ hw ↦ hM.2 w hw)

end Alg1Correctness

/-! ### Unconditional Subgraph Clique-Sum Bounds and Type-3 Partial Rescue -/

section SubgraphCliqueBounds

variable {V : Type*} {n : ℕ}

/-- Every `G[N_H(u)]` (`u ∈ A_i`) has at most as many maximal cliques as `G_{v_i}` under the
graph-union definition (`stepUnionGraph`), proved directly by injectivity without using Theorems
4 or 5. -/
theorem card_wedgeMaximalCliques_le_stepUnionMaximalCliques [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) {u : V}
    (hu : u ∈ stepNonNeighbors G σ i) :
    (wedgeMaximalCliques G σ i u).card ≤ (stepUnionMaximalCliques G σ i).card := by
  classical
  let U := stepVertexUnion G σ i
  let _ : Fintype (U : Set V) := Finset.fintypeCoeSort _
  have hsubU : stepWedgeNeighbors G σ i u ⊆ U :=
    fun w hw ↦ (mem_stepVertexUnion_iff G σ i).mpr ⟨u, hu, hw⟩
  have hex : ∀ K ∈ wedgeMaximalCliques G σ i u,
      ∃ C ∈ (stepUnionGraph G σ i).maximalCliquesFinset,
        K ⊆ C.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro K hK
    rw [mem_wedgeMaximalCliques_iff] at hK
    let Ku : Finset (U : Set V) := K.attach.map
      ⟨fun x ↦ ⟨x.1, hsubU (hK.1 x.2)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hKu_cl : (stepUnionGraph G σ i).IsClique (Ku : Set (U : Set V)) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, -, rfl⟩
      rw [stepUnionGraph_adj_iff]
      exact ⟨hK.2.1 a.2 b.2 (fun h ↦ hxy (Subtype.ext h)), u, hu, hK.1 a.2, hK.1 b.2⟩
    obtain ⟨C, hCM, hKuC⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hKu_cl
    refine ⟨C, hCM, ?_⟩
    intro x hx
    rw [Finset.mem_map]
    refine ⟨⟨x, hsubU (hK.1 hx)⟩, hKuC ?_, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  choose f hfM hfsub using hex
  rw [card_stepUnionMaximalCliques]
  refine Finset.card_le_card_of_injOn (fun K ↦ if h : K ∈ wedgeMaximalCliques G σ i u then
      f K h else ∅) ?_ ?_
  · intro K hK
    simp only [Finset.mem_coe] at hK ⊢
    simp only [hK, ↓reduceDIte]
    exact hfM K hK
  · intro K₁ hK₁ K₂ hK₂ hfeq
    simp only [Finset.mem_coe] at hK₁ hK₂
    simp only [hK₁, hK₂, ↓reduceDIte] at hfeq
    have h1 := (mem_wedgeMaximalCliques_iff G σ i u).mp hK₁
    have h2 := (mem_wedgeMaximalCliques_iff G σ i u).mp hK₂
    have hCcl := SimpleGraph.isClique_of_mem_maximalCliquesFinset (hfM K₁ hK₁)
    have hsub1 : K₁ ⊆ (f K₁ hK₁).map ⟨Subtype.val, Subtype.val_injective⟩ := hfsub K₁ hK₁
    have hsub2 : K₂ ⊆ (f K₁ hK₁).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      hfeq ▸ hfsub K₂ hK₂
    have hall : ∀ x ∈ K₁, ∀ y ∈ K₂, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (hsub1 hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp (hsub2 hy) with ⟨y', hy', rfl⟩
      exact ((stepUnionGraph_adj_iff G σ i x' y').mp
        (hCcl hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)))).1
    have hK₂_sub : K₂ ⊆ K₁ := by
      intro w hw
      by_contra hw1
      obtain ⟨y, hy1, hna⟩ := h1.2.2 w (h2.1 hw) hw1
      exact hna (hall y hy1 w hw (fun h ↦ hw1 (h ▸ hy1))).symm
    have hK₁_sub : K₁ ⊆ K₂ := by
      intro w hw
      by_contra hw2
      obtain ⟨y, hy2, hna⟩ := h2.2.2 w (h1.1 hw) hw2
      exact hna (hall w hw y hy2 (fun h ↦ hw2 (h ▸ hy2)))
    exact Finset.Subset.antisymm hK₁_sub hK₂_sub

/-- Every `G[N_H(u)]` (`u ∈ A_i`) has at most as many maximal cliques as `G_{v_i}` under the
induced-subgraph definition (`stepInducedGraph`). -/
theorem card_wedgeMaximalCliques_le_stepInducedMaximalCliques [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) {u : V}
    (hu : u ∈ stepNonNeighbors G σ i) :
    (wedgeMaximalCliques G σ i u).card ≤ (stepInducedMaximalCliques G σ i).card := by
  classical
  let U := stepVertexUnion G σ i
  let _ : Fintype (U : Set V) := Finset.fintypeCoeSort _
  have hsubU : stepWedgeNeighbors G σ i u ⊆ U :=
    fun w hw ↦ (mem_stepVertexUnion_iff G σ i).mpr ⟨u, hu, hw⟩
  have hex : ∀ K ∈ wedgeMaximalCliques G σ i u,
      ∃ C ∈ (stepInducedGraph G σ i).maximalCliquesFinset,
        K ⊆ C.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro K hK
    rw [mem_wedgeMaximalCliques_iff] at hK
    let Ku : Finset (U : Set V) := K.attach.map
      ⟨fun x ↦ ⟨x.1, hsubU (hK.1 x.2)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hKu_cl : (stepInducedGraph G σ i).IsClique (Ku : Set (U : Set V)) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, -, rfl⟩
      rw [stepInducedGraph_adj_iff]
      exact hK.2.1 a.2 b.2 (fun h ↦ hxy (Subtype.ext h))
    obtain ⟨C, hCM, hKuC⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hKu_cl
    refine ⟨C, hCM, ?_⟩
    intro x hx
    rw [Finset.mem_map]
    refine ⟨⟨x, hsubU (hK.1 hx)⟩, hKuC ?_, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  choose f hfM hfsub using hex
  rw [card_stepInducedMaximalCliques]
  refine Finset.card_le_card_of_injOn (fun K ↦ if h : K ∈ wedgeMaximalCliques G σ i u then
      f K h else ∅) ?_ ?_
  · intro K hK
    simp only [Finset.mem_coe] at hK ⊢
    simp only [hK, ↓reduceDIte]
    exact hfM K hK
  · intro K₁ hK₁ K₂ hK₂ hfeq
    simp only [Finset.mem_coe] at hK₁ hK₂
    simp only [hK₁, hK₂, ↓reduceDIte] at hfeq
    have h1 := (mem_wedgeMaximalCliques_iff G σ i u).mp hK₁
    have h2 := (mem_wedgeMaximalCliques_iff G σ i u).mp hK₂
    have hCcl := SimpleGraph.isClique_of_mem_maximalCliquesFinset (hfM K₁ hK₁)
    have hsub1 : K₁ ⊆ (f K₁ hK₁).map ⟨Subtype.val, Subtype.val_injective⟩ := hfsub K₁ hK₁
    have hsub2 : K₂ ⊆ (f K₁ hK₁).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      hfeq ▸ hfsub K₂ hK₂
    have hall : ∀ x ∈ K₁, ∀ y ∈ K₂, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (hsub1 hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp (hsub2 hy) with ⟨y', hy', rfl⟩
      exact (stepInducedGraph_adj_iff G σ i x' y').mp
        (hCcl hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)))
    have hK₂_sub : K₂ ⊆ K₁ := by
      intro w hw
      by_contra hw1
      obtain ⟨y, hy1, hna⟩ := h1.2.2 w (h2.1 hw) hw1
      exact hna (hall y hy1 w hw (fun h ↦ hw1 (h ▸ hy1))).symm
    have hK₁_sub : K₁ ⊆ K₂ := by
      intro w hw
      by_contra hw2
      obtain ⟨y, hy2, hna⟩ := h2.2.2 w (h1.1 hw) hw2
      exact hna (hall w hw y hy2 (fun h ↦ hw2 (h ▸ hy2)))
    exact Finset.Subset.antisymm hK₁_sub hK₂_sub

/-- Unconditional sum bound (`main.tex:334`, sharpened from `n c α_i` to `|A_i| α_i ≤ n α_i`):
under `stepUnionGraph`, `∑_{u ∈ A_i} |M(G[N_H(u)])| ≤ n * |M(G_{v_i})|`. -/
theorem sum_card_wedgeMaximalCliques_le_stepUnion [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card ≤
      n * (stepUnionMaximalCliques G σ i).card := by
  calc ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card
      ≤ ∑ _u ∈ stepNonNeighbors G σ i, (stepUnionMaximalCliques G σ i).card :=
        Finset.sum_le_sum fun u hu ↦ card_wedgeMaximalCliques_le_stepUnionMaximalCliques G σ i hu
    _ = (stepNonNeighbors G σ i).card * (stepUnionMaximalCliques G σ i).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * (stepUnionMaximalCliques G σ i).card :=
        Nat.mul_le_mul_right _ (card_stepNonNeighbors_le G σ i)

/-- Unconditional sum bound under `stepInducedGraph`:
`∑_{u ∈ A_i} |M(G[N_H(u)])| ≤ n * |M(G_{v_i})|`. -/
theorem sum_card_wedgeMaximalCliques_le_stepInduced [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card ≤
      n * (stepInducedMaximalCliques G σ i).card := by
  calc ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card
      ≤ ∑ _u ∈ stepNonNeighbors G σ i, (stepInducedMaximalCliques G σ i).card :=
        Finset.sum_le_sum fun u hu ↦
          card_wedgeMaximalCliques_le_stepInducedMaximalCliques G σ i hu
    _ = (stepNonNeighbors G σ i).card * (stepInducedMaximalCliques G σ i).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * (stepInducedMaximalCliques G σ i).card :=
        Nat.mul_le_mul_right _ (card_stepNonNeighbors_le G σ i)

/-- Partial Type-3 characterization clarifying Theorem 4 (`\label{mainth}`, `main.tex:176-180`):
if `K` is maximal in `G[N_H(u)]` and strictly extends to a clique `K'` inside `G[V_i]` such that
`K' ∪ {v_i}` is a Type-3 maximal clique of `G[V_i]` (meaning `K'` is not maximal in
`G[V_i \ {v_i}]`), then there exists `u' ∈ A_i` with `u' ≠ u` and `K ⊂ K' ⊆ N_H(u')`. -/
theorem exists_other_wedgeNeighbors_of_type3_extension [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) {u : V}
    {K K' : Finset V}
    (hK : K ∈ wedgeMaximalCliques G σ i u)
    (hKK' : K ⊂ K')
    (hK'_cl : G.IsClique (K' : Set V))
    (hK'_sub : (K' : Set V) ⊆ suffixSet σ i)
    (hK'_adj_v : ∀ x ∈ K', G.Adj (σ i) x)
    (hK'_not_max : ∃ u' ∈ suffixSet σ i, u' ≠ σ i ∧ u' ∉ K' ∧ ∀ x ∈ K', G.Adj u' x)
    (hK'_max_G : ∀ w ∈ suffixSet σ i, w ∉ insert (σ i) K' → ∃ y ∈ insert (σ i) K', ¬ G.Adj w y) :
    ∃ u' ∈ stepNonNeighbors G σ i, u' ≠ u ∧ K' ⊆ stepWedgeNeighbors G σ i u' := by
  obtain ⟨u', hu'S, hu'ne_v, hu'notK', hu'adj⟩ := hK'_not_max
  have hu'not_ins : u' ∉ insert (σ i) K' := by
    simp [hu'ne_v, hu'notK']
  have hna_vu' : ¬ G.Adj (σ i) u' := by
    intro hadj
    obtain ⟨y, hy, hna⟩ := hK'_max_G u' hu'S hu'not_ins
    rcases Finset.mem_insert.mp hy with rfl | hyK'
    · exact hna hadj.symm
    · exact hna (hu'adj y hyK')
  have hu'A : u' ∈ stepNonNeighbors G σ i := by
    rw [mem_stepNonNeighbors_iff]
    rw [mem_suffixSet_iff] at hu'S
    have hne_idx : σ.symm u' ≠ i := fun h ↦ hu'ne_v (by rw [← σ.apply_symm_apply u', h])
    exact ⟨lt_of_le_of_ne hu'S hne_idx.symm, hna_vu'⟩
  have hK'_sub_u' : K' ⊆ stepWedgeNeighbors G σ i u' := by
    intro x hx
    rw [mem_stepWedgeNeighbors_iff]
    exact ⟨hK'_sub hx, hK'_adj_v x hx, hu'adj x hx⟩
  have hu'_ne_u : u' ≠ u := by
    intro rfl
    obtain ⟨w, hwK', hwK⟩ := Finset.exists_of_ssubset hKK'
    have hKm := (mem_wedgeMaximalCliques_iff G σ i u').mp hK
    obtain ⟨y, hyK, hna⟩ := hKm.2.2 w (hK'_sub_u' hwK') hwK
    exact hna (hK'_cl hwK' (hKK'.1 hyK) (fun h ↦ hwK (h ▸ hyK)))
  exact ⟨u', hu'A, hu'_ne_u, hK'_sub_u'⟩

end SubgraphCliqueBounds

end Papers.arxiv_2303_02390
