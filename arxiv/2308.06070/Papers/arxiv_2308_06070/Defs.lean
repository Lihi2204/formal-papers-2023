module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.RamseyTuran.Defs
public import PaperLib.Combinatorics.RamseyTuran.Extremal
public import PaperLib.Combinatorics.RamseyTuran.QuadraticBound
public import PaperLib.Combinatorics.RamseyTuran.Symmetrization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Moulds, Symmetrisation, and Minimal Counterexamples

Foundational definitions and basic structural facts for Tomasz Łuczak, Joanna Polcyn, and
Christian Reiher, *The next case of Andrásfai's conjecture* (`arXiv:2308.06070`):
- `andrasfaiQuad_four` and Conjecture 1.1 (`andrasfaiRamseyTuranConjecture_iff_andrasfaiQuad`,
  characterizing the canonical `SimpleGraph.AndrasfaiRamseyTuranConjecture`);
- Definition 2.1 (`fortress`), Definition 2.2 (`Imprint`), Definition 2.3 (`Mould`);
- Fact 2.4 (`Mould.neighborFinset_eq_φ`, `Mould.neighborSet_eq_φ`), Fact 2.5 (`Mould.disjoint_ψ`),
  Fact 2.6 (`Mould.tfae_ψ_subset`), Fact 2.7 (`Mould.adj_of_mem_ψ_iff`,
  `Mould.isBlowupOf_induce_biUnion`);
- Lemma 2.9 (`isRamseyTuranExtremal_genZykovSymm_of_matching`), Corollary 2.10
  (`exists_genZykovSymm_extremal`);
- Fact 3.1 (`fortress_cliqueFree_three`), Lemma 3.2 (`exists_disjoint_isNIndepSet_of_extremal`);
- Definition 3.3 (`delta`, `IsMinCounterexample`) and its basic arithmetic consequences.
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph

/-! ### Section 1: Quadratic Bound for `k = 4` and Conjecture 1.1 -/

/-- Explicit polynomial formula `g_4(n, s) = 6 n^2 - 32 n s + 44 s^2` for `k = 4`. -/
theorem andrasfaiQuad_four (n s : ℕ) :
    SimpleGraph.andrasfaiQuad 4 n s =
      6 * (n : ℤ) ^ 2 - 32 * (n : ℤ) * (s : ℤ) + 44 * (s : ℤ) ^ 2 := by
  have h := SimpleGraph.two_mul_andrasfaiQuad 4 n s
  norm_num at h
  linarith

/-- Conjecture 1.1 (`c:1`, Andrásfai's conjecture): the canonical
`SimpleGraph.AndrasfaiRamseyTuranConjecture` is equivalent to `ex(n, s) = g_k(n, s)` for all
`k ≥ 2` and `n, s : ℕ` with `k n / (3 k - 1) ≤ s ≤ (k - 1) n / (3 k - 4)`. -/
theorem andrasfaiRamseyTuranConjecture_iff_andrasfaiQuad :
    SimpleGraph.AndrasfaiRamseyTuranConjecture ↔
      ∀ k n s : ℕ, 2 ≤ k →
        (k : ℝ) / (3 * (k : ℝ) - 1) * (n : ℝ) ≤ (s : ℝ) →
        (s : ℝ) ≤ ((k : ℝ) - 1) / (3 * (k : ℝ) - 4) * (n : ℝ) →
        (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) = SimpleGraph.andrasfaiQuad k n s := by
  constructor
  · intro hconj k n s hk hlo hhi
    have hge := SimpleGraph.andrasfaiQuad_le_ramseyTuranNumber_three hk hlo hhi
    by_cases hlt : (s : ℝ) < ((k : ℝ) - 1) / (3 * (k : ℝ) - 4) * (n : ℝ)
    · by_cases hzero : n = 0
      · subst hzero
        have hs_le : s ≤ 0 := by
          have : (s : ℝ) ≤ 0 := by simpa using hhi
          exact_mod_cast this
        have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs_le
        subst hs0
        have h0 := SimpleGraph.ramseyTuranNumber_zero_vertices 3 0
        have hq := SimpleGraph.two_mul_andrasfaiQuad k 0 0
        omega
      · have hsn : s ≤ n := by
          have h3k4_pos : (0 : ℝ) < 3 * (k : ℝ) - 4 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hk_le : ((k : ℝ) - 1) / (3 * (k : ℝ) - 4) ≤ 1 := by
            rw [div_le_one h3k4_pos]
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have : (s : ℝ) ≤ (n : ℝ) := hhi.trans (by nlinarith)
          exact_mod_cast this
        rw [SimpleGraph.andrasfaiRamseyTuranConjecture_def] at hconj
        have hle_r := hconj n s hsn
        rw [SimpleGraph.andrasfaiExtremalBound_of_mem_Ico hk hlo hlt] at hle_r
        have hle :
            (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ≤ SimpleGraph.andrasfaiQuad k n s := by
          exact_mod_cast hle_r
        exact le_antisymm hle hge
    · have hnot : (s : ℝ) ∉ Set.Ioo ((k : ℝ) / (3 * (k : ℝ) - 1) * (n : ℝ))
          (((k : ℝ) - 1) / (3 * (k : ℝ) - 4) * (n : ℝ)) := by
        intro hm
        exact hlt hm.2
      exact le_antisymm
        (SimpleGraph.ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo hk hnot) hge
  · intro hconj
    rw [SimpleGraph.andrasfaiRamseyTuranConjecture_def]
    intro n s _hsn
    by_cases h1 : (s : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)
    · rw [SimpleGraph.andrasfaiExtremalBound_of_le_third h1]
      exact SimpleGraph.ramseyTuranNumber_three_le_half n s
    · push Not at h1
      by_cases h2 : (1 / 2 : ℝ) * (n : ℝ) ≤ (s : ℝ)
      · rw [SimpleGraph.andrasfaiExtremalBound_of_half_le h2]
        have hle : n ≤ 2 * s := by
          have : (n : ℝ) ≤ 2 * (s : ℝ) := by linarith
          exact_mod_cast this
        rw [SimpleGraph.ramseyTuranNumber_three_eq_of_le_two_mul hle]
      · push Not at h2
        have h3sn_pos : 0 < 3 * s - n := by
          have hlt : n < 3 * s := by
            have : (n : ℝ) < 3 * (s : ℝ) := by linarith
            exact_mod_cast this
          omega
        set k : ℕ := (s - 1) / (3 * s - n) + 1
        have h2s_lt : 2 * s < n := by
          have : 2 * (s : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        have hdiv_ge : 1 ≤ (s - 1) / (3 * s - n) :=
          Nat.div_pos (by omega) h3sn_pos
        have hk2 : 2 ≤ k := by omega
        have hk_sub : (k - 1) * (3 * s - n) ≤ s - 1 := by
          simpa [k] using Nat.div_mul_le_self (s - 1) (3 * s - n)
        have hs_lt : s - 1 < k * (3 * s - n) := by
          have := Nat.lt_mul_div_succ (s - 1) h3sn_pos
          simpa [k, mul_comm] using this
        have h3k1_pos : (0 : ℝ) < 3 * (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have h3k4_pos : (0 : ℝ) < 3 * (k : ℝ) - 4 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hlo_nat : k * n ≤ (3 * k - 1) * s := by
          have h1' : s ≤ k * (3 * s - n) := by omega
          have h2' : k * (3 * s - n) + k * n = 3 * k * s := by
            have hle : n ≤ 3 * s := by omega
            zify [hle]
            ring
          have h3' : (3 * k - 1) * s + s = 3 * k * s := by
            have : 1 ≤ 3 * k := by omega
            zify [this]
            ring
          omega
        have hhi_nat : (3 * k - 4) * s < (k - 1) * n := by
          have h1' : (k - 1) * (3 * s - n) < s := by omega
          have hle1 : n ≤ 3 * s := by omega
          have hle2 : 1 ≤ k := by omega
          have hle3 : 4 ≤ 3 * k := by omega
          zify [hle1, hle2, hle3] at h1' ⊢
          nlinarith
        have hlo_real : (k : ℝ) / (3 * (k : ℝ) - 1) * (n : ℝ) ≤ (s : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h3k1_pos]
          have hlo_r : ((k * n : ℕ) : ℝ) ≤ (((3 * k - 1) * s : ℕ) : ℝ) := by
            exact_mod_cast hlo_nat
          have hle : 1 ≤ 3 * k := by omega
          push_cast [hle] at hlo_r
          linarith
        have hhi_real : (s : ℝ) < ((k : ℝ) - 1) / (3 * (k : ℝ) - 4) * (n : ℝ) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ h3k4_pos]
          have hhi_r : (((3 * k - 4) * s : ℕ) : ℝ) < (((k - 1) * n : ℕ) : ℝ) := by
            exact_mod_cast hhi_nat
          have hle1 : 4 ≤ 3 * k := by omega
          have hle2 : 1 ≤ k := by omega
          push_cast [hle1, hle2] at hhi_r
          linarith
        rw [SimpleGraph.andrasfaiExtremalBound_of_mem_Ico hk2 hlo_real hhi_real]
        have heq := hconj k n s hk2 hlo_real hhi_real.le
        exact_mod_cast heq.le

/-! ### Section 2: Fortress, Imprints, and Moulds -/

/-- Definition 2.1: The fortress `F_G` of a graph `G` at parameter `s` has vertex set consisting
of all independent sets of size `s` in `G`, with two distinct vertices adjacent iff they are
disjoint. -/
def fortress {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    SimpleGraph { X : Finset V // G.IsNIndepSet s X } where
  Adj X Y := X ≠ Y ∧ Disjoint X.1 Y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `fortress G s`. -/
@[simp]
theorem fortress_adj {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {X Y : { X : Finset V // G.IsNIndepSet s X }} :
    (fortress G s).Adj X Y ↔ X ≠ Y ∧ Disjoint X.1 Y.1 := by
  rfl

/-- Decidability of adjacency in `fortress G s`. -/
instance instDecidableRelFortressAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : ℕ) :
    DecidableRel (fortress G s).Adj := fun _ _ ↦
  decidable_of_iff _ fortress_adj.symm

/-- When `0 < s`, disjoint independent sets of size `s` are automatically distinct, so adjacency
in `fortress G s` is simply disjointness. -/
theorem fortress_adj_iff_disjoint {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 0 < s)
    {X Y : { X : Finset V // G.IsNIndepSet s X }} :
    (fortress G s).Adj X Y ↔ Disjoint X.1 Y.1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro hXY
  subst hXY
  have hcard : X.1.card = s := X.2.card_eq
  have hemp : X.1 = ∅ := disjoint_self.mp h
  rw [hemp, Finset.card_empty] at hcard
  omega

/-- Definition 2.2 (`df:prehypo`): An imprint of `H` in `G` (at parameter `s`) is an embedding
of `H` into the fortress `fortress G s`. -/
abbrev Imprint {V W : Type*} (G : SimpleGraph V) (s : ℕ) (H : SimpleGraph W) :=
  H ↪g fortress G s

/-- Definition 2.3 (`df:hypos`): An `H`-mould for `G` (at parameter `s`) is a pair `(φ, ψ)` where
`φ` is an imprint of `H` in `G`, each `ψ x` is an independent set of size `3 * s - |V|`, and
every vertex of `φ x` is adjacent to every vertex of `ψ x`. -/
structure Mould {V W : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) (H : SimpleGraph W) where
  /-- The imprint embedding `φ : H ↪g fortress G s`. -/
  φ : Imprint G s H
  /-- The associated vertex classes `ψ : W → Finset V`. -/
  ψ : W → Finset V
  /-- Condition (M2): each `ψ x` is an independent set of size `3 * s - Fintype.card V`. -/
  ψ_isNIndepSet : ∀ x : W, G.IsNIndepSet (3 * s - Fintype.card V) (ψ x)
  /-- Condition (M3): `K(φ x, ψ x) ⊆ E(G)`. -/
  adj_φ_ψ : ∀ x : W, ∀ a ∈ (φ x).1, ∀ b ∈ ψ x, G.Adj a b

/-- Fact 2.4 (`f:24`): In a triangle-free graph with `G.indepNum ≤ s`, every vertex `z ∈ M.ψ x`
of a mould has neighborhood equal to `(M.φ x).1`. -/
theorem Mould.neighborFinset_eq_φ {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (M : Mould G s H)
    {x : W} {z : V} (hz : z ∈ M.ψ x) :
    G.neighborFinset z = (M.φ x).1 := by
  have hsub : (M.φ x).1 ⊆ G.neighborFinset z := by
    intro a ha
    exact (G.mem_neighborFinset z a).mpr (M.adj_φ_ψ x a ha z hz).symm
  have hle : (G.neighborFinset z).card ≤ (M.φ x).1.card := by
    rw [(M.φ x).2.card_eq, G.card_neighborFinset_eq_degree]
    exact (hcf.degree_le_indepNum z).trans hind
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

/-- Fact 2.4 (`f:24`): Neighborhood characterization of `M.ψ x` without `DecidableRel`: for
`z ∈ M.ψ x`, `G.neighborSet z = ((M.φ x).1 : Set V)`. -/
theorem Mould.neighborSet_eq_φ {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (M : Mould G s H)
    {x : W} {z : V} (hz : z ∈ M.ψ x) :
    G.neighborSet z = ((M.φ x).1 : Set V) := by
  classical
  have h := M.neighborFinset_eq_φ hcf hind hz
  ext a
  have ha : a ∈ G.neighborFinset z ↔ a ∈ (M.φ x).1 := by rw [h]
  simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet] using ha

/-- Fact 2.5 (`f:00`): If `(φ, ψ)` is an `H`-mould for `G ∈ 𝔉(n, s)`, then distinct vertices
`x ≠ y` of `H` have disjoint classes `ψ x` and `ψ y`. -/
theorem Mould.disjoint_ψ {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} {H : SimpleGraph W} (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s)
    (M : Mould G s H) {x y : W} (hxy : x ≠ y) :
    Disjoint (M.ψ x) (M.ψ y) := by
  rw [Finset.disjoint_left]
  intro v hvx hvy
  have hx : G.neighborSet v = ((M.φ x).1 : Set V) := M.neighborSet_eq_φ hcf hind hvx
  have hy : G.neighborSet v = ((M.φ y).1 : Set V) := M.neighborSet_eq_φ hcf hind hvy
  have hcoe : ((M.φ x).1 : Set V) = ((M.φ y).1 : Set V) := hx.symm.trans hy
  have hφ : M.φ x = M.φ y := Subtype.ext (Finset.coe_injective hcoe)
  exact hxy (M.φ.injective hφ)

/-- Fact 2.6 (`f:45`): For an `H`-mould `(φ, ψ)` of `G ∈ 𝔉(n, s)` with `n < 3 * s`, any fortress
vertex `X` and `y ∈ V(H)` satisfy `ψ y ⊆ X ↔ (ψ y ∩ X).Nonempty ↔ Disjoint (φ y) X`. -/
theorem Mould.tfae_ψ_subset {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) (X : { X : Finset V // G.IsNIndepSet s X }) (y : W) :
    List.TFAE [M.ψ y ⊆ X.1, (M.ψ y ∩ X.1).Nonempty, Disjoint (M.φ y).1 X.1] := by
  tfae_have 1 → 2 := by
    intro hsub
    have hpos : 0 < (M.ψ y).card := by
      rw [(M.ψ_isNIndepSet y).card_eq]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_inter.mpr ⟨hv, hsub hv⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    rw [Finset.disjoint_left]
    intro a ha haX
    have hadj : G.Adj a v := M.adj_φ_ψ y a ha v hv.1
    exact X.2.1 haX hv.2 hadj.ne hadj
  tfae_have 3 → 1 := by
    intro hdisj
    have hunion : G.IsIndepSet (((M.ψ y ∪ X.1 : Finset V) : Set V)) := by
      intro u hu v hv hne hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
      rcases hu with huψ | huX <;> rcases hv with hvψ | hvX
      · exact (M.ψ_isNIndepSet y).1 huψ hvψ hne hadj
      · have hv_mem : v ∈ G.neighborSet u := hadj
        rw [M.neighborSet_eq_φ hcf hind huψ, Finset.mem_coe] at hv_mem
        exact Finset.disjoint_left.mp hdisj hv_mem hvX
      · have hu_mem : u ∈ G.neighborSet v := hadj.symm
        rw [M.neighborSet_eq_φ hcf hind hvψ, Finset.mem_coe] at hu_mem
        exact Finset.disjoint_left.mp hdisj hu_mem huX
      · exact X.2.1 huX hvX hne hadj
    have hcard_le : (M.ψ y ∪ X.1).card ≤ X.1.card := by
      rw [X.2.card_eq]
      exact hunion.card_le_indepNum.trans hind
    have heq : X.1 = M.ψ y ∪ X.1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
    intro v hv
    rw [heq]
    exact Finset.mem_union_left X.1 hv
  tfae_finish

/-- Helper extracting `(M.ψ y ⊆ X.1) ↔ Disjoint (M.φ y).1 X.1` from Fact 2.6. -/
theorem Mould.ψ_subset_iff_disjoint_φ {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) (X : { X : Finset V // G.IsNIndepSet s X }) (y : W) :
    M.ψ y ⊆ X.1 ↔ Disjoint (M.φ y).1 X.1 := by
  classical
  exact (M.tfae_ψ_subset hcf hind h3s X y).out 1 3

/-- Helper extracting `(M.ψ y ∩ X.1).Nonempty ↔ Disjoint (M.φ y).1 X.1` from Fact 2.6. -/
theorem Mould.inter_ψ_nonempty_iff_disjoint_φ {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) (X : { X : Finset V // G.IsNIndepSet s X }) (y : W) :
    (M.ψ y ∩ X.1).Nonempty ↔ Disjoint (M.φ y).1 X.1 :=
  (M.tfae_ψ_subset hcf hind h3s X y).out 2 3

/-- Fact 2.7 (`f:use`), part (a) & (b): For an `H`-mould `(φ, ψ)` of `G ∈ 𝔉(n, s)` with
`n < 3 * s`, and any `x, y : W`, `u ∈ M.ψ x`, `v ∈ M.ψ y`, `G.Adj u v ↔ H.Adj x y`. -/
theorem Mould.adj_of_mem_ψ_iff {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) {x y : W} {u v : V} (hu : u ∈ M.ψ x) (hv : v ∈ M.ψ y) :
    G.Adj u v ↔ H.Adj x y := by
  classical
  have hs_pos : 0 < s := by omega
  constructor
  · intro huv
    have hdisj : Disjoint (M.φ x).1 (M.φ y).1 := by
      rw [Finset.disjoint_left]
      intro w hwx hwy
      have hwu : G.Adj w u := M.adj_φ_ψ x w hwx u hu
      have hwv : G.Adj w v := M.adj_φ_ψ y w hwy v hv
      have htri : G.IsNClique 3 ({u, v, w} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact huv
          · exact hwu.symm
          · exact huv.symm
          · exact absurd rfl hab
          · exact hwv.symm
          · exact hwu
          · exact hwv
          · exact absurd rfl hab
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hwv.ne.symm]
          · simp [huv.ne, hwu.ne.symm]
      exact hcf {u, v, w} htri
    exact M.φ.map_adj_iff.mp ((fortress_adj_iff_disjoint hs_pos).mpr hdisj)
  · intro hxy
    have hdisj : Disjoint (M.φ x).1 (M.φ y).1 := (M.φ.map_adj_iff.mpr hxy).2
    have hsub : M.ψ x ⊆ (M.φ y).1 :=
      (M.ψ_subset_iff_disjoint_φ hcf hind h3s (M.φ y) x).mpr hdisj
    exact M.adj_φ_ψ y u (hsub hu) v hv

/-- Fact 2.7 (`f:use`): For an `H`-mould `(φ, ψ)` of `G ∈ 𝔉(n, s)` with `n < 3 * s`, the
subgraph of `G` induced by `⋃ v : W, M.ψ v` is a blow-up of `H` whose fiber over each `v : W`
is `M.ψ v` (of cardinality `3 * s - Fintype.card V`). -/
theorem Mould.isBlowupOf_induce_biUnion {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {H : SimpleGraph W}
    (hcf : G.CliqueFree 3) (hind : G.indepNum ≤ s) (h3s : Fintype.card V < 3 * s)
    (M : Mould G s H) :
    let U : Finset V := Finset.univ.biUnion M.ψ
    ∃ f : ↥(U : Set V) → W,
      PaperLib.SimpleGraph.IsBlowupOf (G.induce (U : Set V)) H f ∧
      (∀ w : W, ∀ u : ↥(U : Set V), f u = w ↔ u.1 ∈ M.ψ w) ∧
      (∀ w : W, (M.ψ w).card = 3 * s - Fintype.card V) := by
  classical
  intro U
  have hex : ∀ u : ↥(U : Set V), ∃ w : W, u.1 ∈ M.ψ w := by
    intro u
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp u.2
    exact ⟨w, hw⟩
  let f : ↥(U : Set V) → W := fun u ↦ (hex u).choose
  have hf_mem : ∀ u : ↥(U : Set V), u.1 ∈ M.ψ (f u) := fun u ↦ (hex u).choose_spec
  have hf_iff : ∀ w : W, ∀ u : ↥(U : Set V), f u = w ↔ u.1 ∈ M.ψ w := by
    intro w u
    constructor
    · rintro rfl; exact hf_mem u
    · intro huw
      by_contra hne
      exact Finset.disjoint_left.mp (M.disjoint_ψ hcf hind hne) (hf_mem u) huw
  refine ⟨f, ?_, hf_iff, fun w ↦ (M.ψ_isNIndepSet w).card_eq⟩
  rw [PaperLib.SimpleGraph.isBlowupOf_iff]
  intro u v
  exact M.adj_of_mem_ψ_iff hcf hind h3s (hf_mem u) (hf_mem v)

/-! ### Section 2 (cont.): Symmetrisation Lemmas (Lemma 2.9 & Corollary 2.10) -/

/-- Lemma 2.9 (`lem:B''`): Given `n ≥ 0`, `s ∈ [n/3, n/2]`, `G ∈ 𝔈(n, s)`, disjoint independent
sets `A₁, A₂` of size `s`, a maximum bipartite matching `M` between `V \ (A₁ ∪ A₂)` and `A₂`,
and any `B' ⊆ A₂ \ V(M)`, the generalised Zykov symmetrisation `G.genZykovSymm A₁ B'` is again
in `𝔈(n, s)`. -/
theorem isRamseyTuranExtremal_genZykovSymm_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (h2s : 2 * s ≤ Fintype.card V) (hG : G.IsRamseyTuranExtremal 3 s)
    {A₁ A₂ : Finset V} (hdisj : Disjoint A₁ A₂)
    (hA₁ : G.IsNIndepSet s A₁) (hA₂ : G.IsNIndepSet s A₂)
    {M : G.Subgraph}
    (hM : M.IsMaxBipartiteMatchingBetween (((A₁ ∪ A₂ : Finset V) : Set V)ᶜ) (A₂ : Set V))
    {B' : Finset V} (hB' : (B' : Set V) ⊆ (A₂ : Set V) \ M.verts)
    [d' : DecidableRel (G.genZykovSymm (A₁ : Set V) (B' : Set V)).Adj] :
    (G.genZykovSymm (A₁ : Set V) (B' : Set V)).IsRamseyTuranExtremal 3 s := by
  obtain ⟨hcf, hind_le, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  have hind_eq : G.indepNum = s := hG.indepNum_eq h2s
  have hB'_sub_A₂ : B' ⊆ A₂ := fun b hb ↦ (hB' hb).1
  have hA₁B' : Disjoint A₁ B' := hdisj.mono_right hB'_sub_A₂
  have hA₁B'_coe : Disjoint (A₁ : Set V) (B' : Set V) := Finset.disjoint_coe.mpr hA₁B'
  have hcf' : (G.genZykovSymm (A₁ : Set V) (B' : Set V)).CliqueFree 3 :=
    hcf.genZykovSymm_three hA₁B'_coe hA₁.1
  have hind' : (G.genZykovSymm (A₁ : Set V) (B' : Set V)).indepNum = s := by
    have h := SimpleGraph.indepNum_genZykovSymm_eq hdisj hA₁.1 hA₂.1
      (hA₁.card_eq.trans hind_eq.symm) (hA₂.card_eq.trans hind_eq.symm) hM hB'
    exact h.trans hind_eq
  have hdeg : ∀ b ∈ B', G.degree b ≤ A₁.card := fun b _ ↦ by
    rw [hA₁.card_eq]
    exact (hcf.degree_le_indepNum b).trans hind_le
  have hle_edges :
      #G.edgeFinset ≤ #(G.genZykovSymm (A₁ : Set V) (B' : Set V)).edgeFinset := by
    have h := SimpleGraph.card_edgeFinset_le_genZykovSymm hA₁B' hdeg
    convert h using 2
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  have hge_edges :
      #(G.genZykovSymm (A₁ : Set V) (B' : Set V)).edgeFinset ≤
        SimpleGraph.ramseyTuranNumber 3 (Fintype.card V) s :=
    SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf' hind'.le
  rw [SimpleGraph.isRamseyTuranExtremal_iff]
  refine ⟨hcf', hind'.le, le_antisymm hge_edges ?_⟩
  rw [← hedges]
  exact hle_edges

/-- Corollary 2.10 (`lem:B'`): If `s ∈ [n/3, n/2]`, `G ∈ 𝔈(n, s)`, and `A₁, A₂` are disjoint
independent sets of size `s`, then there exists `B ⊆ A₂` of size `3 * s - n` such that
`G.genZykovSymm A₁ B` is in `𝔈(n, s)`. -/
theorem exists_genZykovSymm_extremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (h2s : 2 * s ≤ Fintype.card V) (hG : G.IsRamseyTuranExtremal 3 s)
    {A₁ A₂ : Finset V} (hdisj : Disjoint A₁ A₂)
    (hA₁ : G.IsNIndepSet s A₁) (hA₂ : G.IsNIndepSet s A₂) :
    ∃ B : Finset V, B ⊆ A₂ ∧ B.card = 3 * s - Fintype.card V ∧
      ∀ [DecidableRel (G.genZykovSymm (A₁ : Set V) (B : Set V)).Adj],
        (G.genZykovSymm (A₁ : Set V) (B : Set V)).IsRamseyTuranExtremal 3 s := by
  classical
  have hRS : Disjoint (((A₁ ∪ A₂ : Finset V) : Set V)ᶜ) (A₂ : Set V) :=
    disjoint_compl_left.mono_left
      (Set.compl_subset_compl.mpr (by rw [Finset.coe_union]; exact Set.subset_union_right))
  obtain ⟨M, hM⟩ := SimpleGraph.exists_isMaxBipartiteMatchingBetween G hRS
  have hMB := hM.isBipartiteMatchingBetween
  have hcard_R : (((A₁ ∪ A₂ : Finset V) : Set V)ᶜ).ncard = Fintype.card V - 2 * s := by
    have hfin : (Finset.univ \ (A₁ ∪ A₂)).card = Fintype.card V - 2 * s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj, hA₁.card_eq, hA₂.card_eq]
      omega
    have hset : (((A₁ ∪ A₂ : Finset V) : Set V)ᶜ) =
        ((Finset.univ \ (A₁ ∪ A₂) : Finset V) : Set V) := by
      ext v
      simp
    rw [hset, Set.ncard_coe_finset, hfin]
  have hM_le : (M.verts ∩ (A₂ : Set V)).ncard ≤ Fintype.card V - 2 * s := by
    rw [hMB.ncard_verts_inter_right, ← hcard_R]
    exact hMB.ncard_edgeSet_le_left
  let U : Finset V := A₂.filter (· ∉ M.verts)
  have hU_sub : U ⊆ A₂ := Finset.filter_subset _ _
  have hU_coe : (U : Set V) = (A₂ : Set V) \ M.verts := by
    ext v
    simp [U]
  have hU_card : 3 * s - Fintype.card V ≤ U.card := by
    have hsplit : (A₂ : Set V) \ M.verts ∪ (M.verts ∩ (A₂ : Set V)) = (A₂ : Set V) := by
      ext v
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hdisj_s : Disjoint ((A₂ : Set V) \ M.verts) (M.verts ∩ (A₂ : Set V)) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      exact hv1.2 hv2.1
    have hadd : ((A₂ : Set V) \ M.verts).ncard + (M.verts ∩ (A₂ : Set V)).ncard = s := by
      rw [← Set.ncard_union_eq hdisj_s (Set.toFinite _) (Set.toFinite _), hsplit,
        Set.ncard_coe_finset, hA₂.card_eq]
    rw [← Set.ncard_coe_finset, hU_coe]
    omega
  obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq hU_card
  refine ⟨B, hBU.trans hU_sub, hBcard, ?_⟩
  intro _
  have hB_coe : (B : Set V) ⊆ (A₂ : Set V) \ M.verts := by
    rw [← hU_coe]
    exact Finset.coe_subset.mpr hBU
  exact isRamseyTuranExtremal_genZykovSymm_of_matching h2s hG hdisj hA₁ hA₂ hM hB_coe

/-! ### Section 3: Basic Fortress Facts and Minimal Counterexamples -/

/-- Fact 3.1 (`fact:c3`): Whenever `n < 3 * s`, the fortress `fortress G s` is triangle-free. -/
theorem fortress_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (h3s : Fintype.card V < 3 * s) :
    (fortress G s).CliqueFree 3 := by
  classical
  intro t ht
  have hcard : t.card = 3 := ht.card_eq
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := Finset.card_eq_three.mp hcard
  have hXY_adj : (fortress G s).Adj X Y := ht.1 (by simp) (by simp) hXY
  have hXZ_adj : (fortress G s).Adj X Z := ht.1 (by simp) (by simp) hXZ
  have hYZ_adj : (fortress G s).Adj Y Z := ht.1 (by simp) (by simp) hYZ
  have hdisj_XY : Disjoint X.1 Y.1 := hXY_adj.2
  have hdisj_XY_Z : Disjoint (X.1 ∪ Y.1) Z.1 :=
    Finset.disjoint_union_left.mpr ⟨hXZ_adj.2, hYZ_adj.2⟩
  have hunion_card : (X.1 ∪ Y.1 ∪ Z.1).card = 3 * s := by
    rw [Finset.card_union_of_disjoint hdisj_XY_Z, Finset.card_union_of_disjoint hdisj_XY,
      X.2.card_eq, Y.2.card_eq, Z.2.card_eq]
    omega
  have hle : (X.1 ∪ Y.1 ∪ Z.1).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Lemma 3.2 (`lem:twosets`): If `2 * s ≤ n`, then every graph `G ∈ 𝔈(n, s)` contains two
disjoint independent sets of size `s`. -/
theorem exists_disjoint_isNIndepSet_of_extremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (h2s : 2 * s ≤ Fintype.card V) (hG : G.IsRamseyTuranExtremal 3 s) :
    ∃ X Y : { X : Finset V // G.IsNIndepSet s X }, Disjoint X.1 Y.1 := by
  obtain ⟨A, B, hAB, hA, hB, hAcard, hBcard⟩ := hG.exists_disjoint_isIndepSet_card_eq h2s
  exact ⟨⟨A, hA, hAcard⟩, ⟨B, hB, hBcard⟩, hAB⟩

/-- Definition 3.3 (first part): The induction parameter `δ(n, s) = 11 * s - 4 * n`. -/
def delta (n s : ℕ) : ℤ :=
  11 * (s : ℤ) - 4 * (n : ℤ)

/-- Unfolding characterization of `delta`. -/
@[simp]
theorem delta_def (n s : ℕ) : delta n s = 11 * (s : ℤ) - 4 * (n : ℤ) := by
  rfl

/-- Definition 3.3 (second part): A pair `(n, s)` is a minimal counterexample if
`ex(n, s) > g_4(n, s)` and `ex(n', s') ≤ g_4(n', s')` for all `(n', s')` with
`δ(n', s') < δ(n, s)`. -/
def IsMinCounterexample (n s : ℕ) : Prop :=
  SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ∧
    ∀ n' s' : ℕ, delta n' s' < delta n s →
      (SimpleGraph.ramseyTuranNumber 3 n' s' : ℤ) ≤ SimpleGraph.andrasfaiQuad 4 n' s'

/-- Unfolding characterization of `IsMinCounterexample`. -/
theorem isMinCounterexample_def (n s : ℕ) :
    IsMinCounterexample n s ↔
      SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ∧
        ∀ n' s' : ℕ, delta n' s' < delta n s →
          (SimpleGraph.ramseyTuranNumber 3 n' s' : ℤ) ≤ SimpleGraph.andrasfaiQuad 4 n' s' :=
  Iff.rfl

/-- Any pair `(n, s)` violating `ex(n, s) ≤ g_4(n, s)` satisfies `4 * n < 11 * s` and
`8 * s < 3 * n` (equation `(3.1)` / `eq:4711`). -/
theorem bounds_of_andrasfaiQuad_four_lt {n s : ℕ}
    (hlt : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ)) :
    4 * n < 11 * s ∧ 8 * s < 3 * n := by
  by_contra hnot
  have hnotIoo : (s : ℝ) ∉ Set.Ioo ((4 : ℝ) / (3 * (4 : ℕ) - 1 : ℝ) * (n : ℝ))
      (((4 : ℕ) - 1 : ℝ) / (3 * (4 : ℕ) - 4 : ℝ) * (n : ℝ)) := by
    intro hm
    have h1 : 4 * (n : ℝ) < 11 * (s : ℝ) := by
      have hm1 := hm.1
      norm_num at hm1
      linarith
    have h2 : 8 * (s : ℝ) < 3 * (n : ℝ) := by
      have hm2 := hm.2
      norm_num at hm2
      linarith
    exact hnot ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hle := SimpleGraph.ramseyTuranNumber_three_le_andrasfaiQuad_of_notMem_Ioo
    (k := 4) (n := n) (s := s) (by omega) hnotIoo
  omega

/-- A minimal counterexample satisfies `4 * n < 11 * s` (part of `(3.1)`). -/
theorem IsMinCounterexample.four_mul_lt_eleven_mul {n s : ℕ} (h : IsMinCounterexample n s) :
    4 * n < 11 * s :=
  (bounds_of_andrasfaiQuad_four_lt h.1).1

/-- A minimal counterexample satisfies `8 * s < 3 * n` (part of `(3.1)`). -/
theorem IsMinCounterexample.eight_mul_lt_three_mul {n s : ℕ} (h : IsMinCounterexample n s) :
    8 * s < 3 * n :=
  (bounds_of_andrasfaiQuad_four_lt h.1).2

/-- A minimal counterexample satisfies `0 < delta n s`. -/
theorem IsMinCounterexample.delta_pos {n s : ℕ} (h : IsMinCounterexample n s) :
    0 < delta n s := by
  have := h.four_mul_lt_eleven_mul
  rw [delta_def]
  omega

/-- A minimal counterexample satisfies `n < 3 * s`. -/
theorem IsMinCounterexample.lt_three_mul {n s : ℕ} (h : IsMinCounterexample n s) :
    n < 3 * s := by
  have := h.four_mul_lt_eleven_mul
  omega

/-- A minimal counterexample satisfies `2 * s < n`. -/
theorem IsMinCounterexample.two_mul_lt {n s : ℕ} (h : IsMinCounterexample n s) :
    2 * s < n := by
  have := h.eight_mul_lt_three_mul
  omega

/-- A minimal counterexample satisfies `19 ≤ n` and `7 ≤ s`. -/
theorem IsMinCounterexample.ge_nineteen_and_seven {n s : ℕ} (h : IsMinCounterexample n s) :
    19 ≤ n ∧ 7 ≤ s := by
  have h1 := h.four_mul_lt_eleven_mul
  have h2 := h.eight_mul_lt_three_mul
  omega

/-- Minimality application for `IsMinCounterexample`. -/
theorem IsMinCounterexample.le_of_delta_lt {n s n' s' : ℕ} (h : IsMinCounterexample n s)
    (hδ : delta n' s' < delta n s) :
    (SimpleGraph.ramseyTuranNumber 3 n' s' : ℤ) ≤ SimpleGraph.andrasfaiQuad 4 n' s' :=
  h.2 n' s' hδ

/-- If any pair `(n₀, s₀)` violates `ex(n₀, s₀) ≤ g_4(n₀, s₀)`, then a minimal counterexample
exists. -/
theorem exists_isMinCounterexample_of_lt {n₀ s₀ : ℕ}
    (hlt : SimpleGraph.andrasfaiQuad 4 n₀ s₀ < (SimpleGraph.ramseyTuranNumber 3 n₀ s₀ : ℤ)) :
    ∃ n s : ℕ, IsMinCounterexample n s := by
  classical
  let P : ℕ → Prop := fun d ↦
    ∃ n s : ℕ, delta n s = (d : ℤ) ∧
      SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ)
  have hex : ∃ d : ℕ, P d := by
    have h1 := (bounds_of_andrasfaiQuad_four_lt hlt).1
    refine ⟨11 * s₀ - 4 * n₀, n₀, s₀, ?_, hlt⟩
    rw [delta_def]
    omega
  let d₀ := Nat.find hex
  obtain ⟨n, s, hδ, hce⟩ := Nat.find_spec hex
  refine ⟨n, s, hce, fun n' s' hlt' ↦ ?_⟩
  by_contra hbad
  push Not at hbad
  have h1' := (bounds_of_andrasfaiQuad_four_lt hbad).1
  have hP' : P (11 * s' - 4 * n') := by
    refine ⟨n', s', ?_, hbad⟩
    rw [delta_def]
    omega
  have hle : d₀ ≤ 11 * s' - 4 * n' := Nat.find_min' hex hP'
  simp only [delta_def] at hlt' hδ
  omega

end Papers.arxiv_2308_06070
