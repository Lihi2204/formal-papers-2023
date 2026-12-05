module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.KruskalKatona
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSupersaturation
public import Papers.arxiv_2312_08265.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Preliminary Supersaturation Lemmas for Clique Supersaturation (`arXiv:2312.08265`)

This module formalizes the preliminary extremal and supersaturation lemmas from Section 1 of
Dubroff–Gunby–Narayanan–Spiro, *Clique Supersaturation*
(`Temp_Clique_Supersaturation.tex`, `arXiv:2312.08265`,
SIAM J. Discrete Math. 2025), all isolated inside `namespace Papers.arxiv_2312_08265`:

1. **Trivial generalized Turán threshold (`copyCount_pos_of_generalizedExtremalNumber_lt`)**: if
   `G.copyCount H > ex(n, H, F)`, then `G` contains at least one copy of `F`.
2. **Erdős–Simonovits supersaturation for `K_{s, t}` (`erdos_simonovits_kst_supersat`)**: for
   `1 ≤ s ≤ t`, there exist constants `C, c > 0` such that every sufficiently large `n`-vertex
   graph `G` with `k * n ^ (2 - 1 / s)` edges (`k ≥ C`) contains at least `c * k ^ (s * t) * n ^ s`
   unlabelled copies of `K_{s, t}`.
3. **Kruskal–Katona supersaturation and sharpness for small pattern graphs
   (`kruskal_katona_small_graph_supersat`, `kruskal_katona_small_graph_upper`)**: for any graph `F`
   with `v(F) ≤ r`, every graph `G` satisfies `N(F, G) ≥ c * N(K_r, G) ^ (v(F) / r)`, and when
   `2 ≤ r` and `F` has no isolated vertices, a clique of size `Θ(N ^ (1 / r))` achieves
   `N(K_r, G) ≥ N` and `N(F, G) ≤ c₂ * N ^ (v(F) / r)`.

## Main declarations

- `copyCount_pos_of_generalizedExtremalNumber_lt`
- `erdos_simonovits_kst_supersat`
- `kruskal_katona_small_graph_supersat`
- `kruskal_katona_small_graph_upper`

## Source correspondence

Corresponds to `Temp_Clique_Supersaturation.tex`:

- Line 160: `copyCount_pos_of_generalizedExtremalNumber_lt`.
- Lines 171–173: `erdos_simonovits_kst_supersat`.
- Lines 180–183: `kruskal_katona_small_graph_supersat`,
  `kruskal_katona_small_graph_upper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics FinsetFamily

/-! ### 1. Trivial Generalized Turán Supersaturation Threshold -/

section GeneralizedTuranThreshold

/-- If a finite simple graph `G` has strictly more unlabelled copies of `H` than the generalized
Turán number `ex(v(G), H, F)`, then `G` contains at least one unlabelled copy of `F`. -/
theorem copyCount_pos_of_generalizedExtremalNumber_lt {V W U : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph U}
    (h : generalizedExtremalNumber (Fintype.card V) H F < G.copyCount H) :
    0 < G.copyCount F := by
  by_contra h0
  have hfree : F.Free G := copyCount_eq_zero.mp (by omega)
  exact not_le_of_gt h (copyCount_le_generalizedExtremalNumber rfl hfree)

end GeneralizedTuranThreshold

/-! ### 2. Erdős–Simonovits Supersaturation for `K_{s, t}` -/

section ErdosSimonovitsKst

private def orderedBipartiteSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : G.Subgraph where
  verts := (A ∪ B : Finset V)
  Adj u v := (u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert h := by
    rw [Finset.mem_coe, Finset.mem_union]
    rcases h.1 with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact Or.inl hu
    · exact Or.inr hu
  symm := ⟨fun _ _ h ↦
    ⟨h.1.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩), h.2.symm⟩⟩

private lemma orderedBipartiteSubgraph_iso_completeBipartiteGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {s t : ℕ} {A B : Finset V}
    (hA : A.card = s) (hB : B.card = t) (hdisj : Disjoint A B)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g (orderedBipartiteSubgraph G A B).coe) := by
  classical
  let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let f : Fin s ⊕ Fin t → (orderedBipartiteSubgraph G A B).verts
    | .inl i => ⟨(eA i).1, Finset.mem_coe.mpr (Finset.mem_union_left _ (eA i).2)⟩
    | .inr j => ⟨(eB j).1, Finset.mem_coe.mpr (Finset.mem_union_right _ (eB j).2)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · have hval : (eA i).1 = (eA i').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact congrArg Sum.inl (eA.injective (Subtype.ext hval))
    · exfalso
      have hval : (eA i).1 = (eB j').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact Finset.disjoint_left.mp hdisj (eA i).2 (hval ▸ (eB j').2)
    · exfalso
      have hval : (eB j).1 = (eA i').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact Finset.disjoint_left.mp hdisj (eA i').2 (hval ▸ (eB j).2)
    · have hval : (eB j).1 = (eB j').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact congrArg Sum.inr (eB.injective (Subtype.ext hval))
  let instFinVerts : Fintype (orderedBipartiteSubgraph G A B).verts := Finset.fintypeCoeSort (A ∪ B)
  have hcard_eq : Fintype.card (Fin s ⊕ Fin t) =
      @Fintype.card (orderedBipartiteSubgraph G A B).verts instFinVerts := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    change s + t = @Fintype.card (A ∪ B : Finset V) (Finset.fintypeCoeSort (A ∪ B))
    rw [Fintype.card_coe (A ∪ B), Finset.card_union_of_disjoint hdisj, hA, hB]
  let eqv : Fin s ⊕ Fin t ≃ (orderedBipartiteSubgraph G A B).verts :=
    Equiv.ofBijective f
      ((@Fintype.bijective_iff_injective_and_card _ _ _ instFinVerts f).mpr ⟨hinj, hcard_eq⟩)
  refine ⟨⟨eqv, ?_⟩⟩
  intro x y
  rcases x with i | j <;> rcases y with i' | j'
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
      and_false, false_and, or_self, iff_false]
    rintro ⟨⟨_, hi'⟩ | ⟨hi, _⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj (eA i').2 hi'
    · exact Finset.disjoint_left.mp hdisj (eA i).2 hi
  · simp only [Subgraph.coe_adj, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
      and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
    exact ⟨Or.inl ⟨(eA i).2, (eB j').2⟩, hadj _ (eA i).2 _ (eB j').2⟩
  · simp only [Subgraph.coe_adj, completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
      Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
    exact ⟨Or.inr ⟨(eB j).2, (eA i').2⟩, (hadj _ (eA i').2 _ (eB j).2).symm⟩
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
      false_and, and_false, or_self, iff_false]
    rintro ⟨⟨hj, _⟩ | ⟨_, hj'⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj hj (eB j).2
    · exact Finset.disjoint_left.mp hdisj hj' (eB j').2

private lemma orderedBipartiteSubgraph_eq_imp_pair_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    {A B A' B' : Finset V}
    (hA : A.card = s) (hB : B.card = t) (hdisj : Disjoint A B)
    (hA' : A'.card = s) (hB' : B'.card = t) (hadj' : ∀ u ∈ A', ∀ v ∈ B', G.Adj u v)
    (heq : orderedBipartiteSubgraph G A' B' = orderedBipartiteSubgraph G A B) :
    (A', B') ∈ ({(A, B), (B, A)} : Finset (Finset V × Finset V)) := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
  have hverts : (A' ∪ B' : Finset V) = A ∪ B := by
    have hv : ((A' ∪ B' : Finset V) : Set V) = ((A ∪ B : Finset V) : Set V) :=
      congrArg Subgraph.verts heq
    exact Finset.coe_inj.mp hv
  have ha₀_union : a₀ ∈ A ∪ B := hverts ▸ Finset.mem_union_left _ ha₀
  have hadj_in_AB : ∀ u ∈ A', ∀ v ∈ B', u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
    intro u hu v hv
    have h1 : (orderedBipartiteSubgraph G A' B').Adj u v := ⟨Or.inl ⟨hu, hv⟩, hadj' u hu v hv⟩
    rw [heq] at h1
    exact h1.1
  rcases Finset.mem_union.mp ha₀_union with ha₀A | ha₀B
  · have hB'_sub : B' ⊆ B := by
      intro v hv
      rcases hadj_in_AB a₀ ha₀ v hv with ⟨_, hvB⟩ | ⟨ha₀B, _⟩
      · exact hvB
      · exact absurd ha₀B (Finset.disjoint_left.mp hdisj ha₀A)
    have hB'_eq : B' = B := Finset.eq_of_subset_of_card_le hB'_sub (by omega)
    have hb₀B : b₀ ∈ B := hB'_eq ▸ hb₀
    have hA'_sub : A' ⊆ A := by
      intro u hu
      rcases hadj_in_AB u hu b₀ hb₀ with ⟨huA, _⟩ | ⟨_, hb₀A⟩
      · exact huA
      · exact absurd hb₀B (Finset.disjoint_left.mp hdisj hb₀A)
    have hA'_eq : A' = A := Finset.eq_of_subset_of_card_le hA'_sub (by omega)
    simp [hA'_eq, hB'_eq]
  · have hB'_sub : B' ⊆ A := by
      intro v hv
      rcases hadj_in_AB a₀ ha₀ v hv with ⟨ha₀A, _⟩ | ⟨_, hvA⟩
      · exact absurd ha₀B (Finset.disjoint_left.mp hdisj ha₀A)
      · exact hvA
    have hts : t ≤ s := by
      have := Finset.card_le_card hB'_sub
      omega
    have hB'_eq : B' = A := Finset.eq_of_subset_of_card_le hB'_sub (by omega)
    have hb₀A : b₀ ∈ A := hB'_eq ▸ hb₀
    have hA'_sub : A' ⊆ B := by
      intro u hu
      rcases hadj_in_AB u hu b₀ hb₀ with ⟨_, hb₀B⟩ | ⟨huB, _⟩
      · exact absurd hb₀B (Finset.disjoint_left.mp hdisj hb₀A)
      · exact huB
    have hA'_eq : A' = B := Finset.eq_of_subset_of_card_le hA'_sub (by omega)
    simp [hA'_eq, hB'_eq]

private lemma card_ordered_kst_le_two_mul_copyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    [DecidablePred fun P : Finset V × Finset V ↦
      P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
        ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v] :
    (Finset.univ.filter fun P : Finset V × Finset V ↦
      P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
        ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card ≤
      2 * G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) := by
  let S_ord := Finset.univ.filter fun P : Finset V × Finset V ↦
    P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
      ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v
  classical
  let π : Finset V × Finset V → G.Subgraph := fun P ↦ orderedBipartiteSubgraph G P.1 P.2
  have hfib : ∀ H ∈ S_ord.image π, (S_ord.filter fun P ↦ π P = H).card ≤ 2 := by
    intro H hH
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hH
    have hP₀_spec := (Finset.mem_filter.mp hP₀).2
    have hsub : (S_ord.filter fun P ↦ π P = π P₀) ⊆ ({(P₀.1, P₀.2), (P₀.2, P₀.1)} : Finset _) := by
      intro P hP
      obtain ⟨hPS, hPeq⟩ := Finset.mem_filter.mp hP
      have hP_spec := (Finset.mem_filter.mp hPS).2
      exact orderedBipartiteSubgraph_eq_imp_pair_mem hs hst hP₀_spec.1 hP₀_spec.2.1
        hP₀_spec.2.2.1 hP_spec.1 hP_spec.2.1 hP_spec.2.2.2 hPeq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have himg_le :
      (S_ord.image π).card ≤ G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) := by
    let g : {H : G.Subgraph // H ∈ S_ord.image π} →
        {H : G.Subgraph // Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g H.coe)} := fun x ↦
      let h := Finset.mem_image.mp x.2
      let hP_spec := (Finset.mem_filter.mp h.choose_spec.1).2
      ⟨x.1, h.choose_spec.2 ▸ orderedBipartiteSubgraph_iso_completeBipartiteGraph G
        hP_spec.1 hP_spec.2.1 hP_spec.2.2.1 hP_spec.2.2.2⟩
    have hginj : Function.Injective g := fun _ _ h ↦
      Subtype.ext (congrArg (fun z :
        {H : G.Subgraph // Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g H.coe)} ↦ z.1) h)
    rw [copyCount, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
    refine (Nat.card_le_card_of_injective g hginj).trans_eq' ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmul := Finset.card_le_mul_card_image S_ord 2 hfib
  exact hmul.trans (Nat.mul_le_mul_left 2 himg_le)

/-- **Erdős–Simonovits supersaturation for complete bipartite graphs**:
for all `1 ≤ s ≤ t`, there exist constants `C, c > 0` such that for all sufficiently large `n`,
every `n`-vertex graph `G` with `k * n ^ (2 - 1 / s)` edges (`k ≥ C`) has at least
`c * k ^ (s * t) * n ^ s` unlabelled copies of `K_{s, t}`. -/
theorem erdos_simonovits_kst_supersat (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
          C ≤ k →
          (G.edgeSet.ncard : ℝ) = k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) →
          c * k ^ (s * t) * (n : ℝ) ^ s ≤
            (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  obtain ⟨C, c₀, hC, hc₀, hsup⟩ :=
    SimpleGraph.exists_supersaturation_complete_bipartite s t (by omega : 0 < s) hst
  refine ⟨C, hC, c₀ / 2, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2 G k hk hedge
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have hc2_le_sq : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have hnat : n.choose 2 ≤ n ^ 2 := by
      have h1 : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hsub : n * (n - 1) ≤ n ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    exact_mod_cast hnat
  have hedge_fin : (G.edgeFinset.card : ℝ) = k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hedge
  let p : ℝ := (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)
  have hp_eq : (G.edgeFinset.card : ℝ) = p * ((Fintype.card (Fin n)).choose 2 : ℝ) := by
    rw [Fintype.card_fin]
    dsimp [p]
    exact (div_mul_cancel₀ _ hc2_pos.ne').symm
  have hk_pos : 0 < k := lt_of_lt_of_le hC hk
  have hn_rpow_split :
      (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) =
        (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hp_ge_kn : k * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) ≤ p := by
    have hnum_pos : 0 ≤ k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by positivity
    calc k * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))
        = (k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) / (n : ℝ) ^ (2 : ℕ) := by
            rw [hn_rpow_split, mul_left_comm, mul_div_cancel_left₀ _ (by positivity)]
      _ ≤ (k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) / (n.choose 2 : ℝ) :=
            div_le_div_of_nonneg_left hnum_pos hc2_pos hc2_le_sq
      _ = p := by dsimp [p]; rw [hedge_fin]
  have hp_ge_C : C * (Fintype.card (Fin n) : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) ≤ p := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans hp_ge_kn
  have hord := hsup G p (by simpa using hn2) hp_eq hp_ge_C
  rw [Fintype.card_fin] at hord
  have hpow_le : (k * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (s * t) ≤ p ^ (s * t) :=
    pow_le_pow_left₀ (by positivity) hp_ge_kn (s * t)
  have hexp_cancel :
      ((n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (s * t) * (n : ℝ) ^ (s + t) = (n : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (n : ℝ) (s + t), ← Real.rpow_natCast (n : ℝ) s,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1
    push_cast
    field_simp
    ring
  have hord_cast :
      ((Finset.univ.filter fun P : Finset (Fin n) × Finset (Fin n) ↦
        P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
          ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card : ℝ) ≤
        2 * (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
    exact_mod_cast card_ordered_kst_le_two_mul_copyCount G hs hst
  calc (c₀ / 2) * k ^ (s * t) * (n : ℝ) ^ s
      = (c₀ * (k ^ (s * t) * ((n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (s * t)) *
          (n : ℝ) ^ (s + t)) / 2 := by
          rw [mul_assoc c₀, mul_assoc (k ^ (s * t)), hexp_cancel]; ring
    _ = (c₀ * (k * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (s * t) * (n : ℝ) ^ (s + t)) / 2 := by
          rw [mul_pow]
    _ ≤ (c₀ * p ^ (s * t) * (n : ℝ) ^ (s + t)) / 2 := by gcongr
    _ ≤ ((Finset.univ.filter fun P : Finset (Fin n) × Finset (Fin n) ↦
          P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
            ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card : ℝ) / 2 := by
          convert div_le_div_of_nonneg_right hord (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by linarith

end ErdosSimonovitsKst

/-! ### 3. Kruskal–Katona Clique Supersaturation and Sharpness -/

section KruskalKatonaSmallGraph

private lemma macaulayShadow_le_cliqueCount_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) {i : ℕ} (hi : 2 ≤ i) :
    Nat.macaulayShadow i (cliqueCount G i) ≤ cliqueCount G (i - 1) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb : Finset V ↪ Finset (Fin (Fintype.card V)) :=
    ⟨fun S ↦ S.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
  let 𝒜 : Finset (Finset (Fin (Fintype.card V))) := (G.cliqueFinset i).map emb
  have h𝒜_card : 𝒜.card = cliqueCount G i := by
    rw [Finset.card_map, cliqueCount_eq_card_cliqueFinset]
  have h𝒜_sized : (𝒜 : Set (Finset (Fin (Fintype.card V)))).Sized i := by
    intro σ hσ
    dsimp [𝒜] at hσ
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hσ)
    dsimp [emb]
    rw [Finset.card_map, (G.mem_cliqueFinset_iff.mp hS).card_eq]
  have hsh_sub : ∂ 𝒜 ⊆ (G.cliqueFinset (i - 1)).map emb := by
    intro τ hτ
    obtain ⟨σ, hσ, a', ha', rfl⟩ := Finset.mem_shadow_iff.mp hτ
    dsimp [𝒜] at hσ
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hσ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
    have hSN := G.mem_cliqueFinset_iff.mp hS
    have hS'_clq : G.IsNClique (i - 1) (S.erase a) :=
      ⟨hSN.1.subset (Finset.erase_subset _ _), by rw [Finset.card_erase_of_mem ha, hSN.2]⟩
    refine Finset.mem_map.mpr ⟨S.erase a, G.mem_cliqueFinset_iff.mpr hS'_clq, ?_⟩
    ext x
    simp only [emb, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨hyne, hyS⟩, rfl⟩
      exact ⟨fun h ↦ hyne (e.injective h), y, hyS, rfl⟩
    · rintro ⟨hxne, y, hyS, rfl⟩
      exact ⟨y, ⟨fun h ↦ hxne (congrArg e h), hyS⟩, rfl⟩
  have hkk := Finset.macaulayShadow_card_le_card_shadow (by omega : 1 ≤ i) h𝒜_sized
  rw [h𝒜_card] at hkk
  calc Nat.macaulayShadow i (cliqueCount G i) ≤ (∂ 𝒜).card := hkk
    _ ≤ ((G.cliqueFinset (i - 1)).map emb).card := Finset.card_le_card hsh_sub
    _ = cliqueCount G (i - 1) := by rw [Finset.card_map, cliqueCount_eq_card_cliqueFinset]

private lemma exists_rpow_le_macaulayShadow {i : ℕ} (hi : 2 ≤ i) :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, c * (N : ℝ) ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) ≤ (Nat.macaulayShadow i N : ℝ) := by
  let K : ℝ := (i : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hexp_ne : (((i - 1 : ℕ) : ℝ) / (i : ℝ)) ≠ 0 := by
      have hnum : ((i - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : i - 1 ≠ 0)
      have hden : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      exact div_ne_zero hnum hden
    simp [Real.zero_rpow hexp_ne]
  · obtain ⟨d', rfl⟩ : ∃ d', i = d' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hm_ge, hm_le, hm_lt⟩ := Nat.findGreatest_choose_spec d' (by omega : N ≠ 0)
    set m := Nat.findGreatest (fun k ↦ k.choose (d' + 2) ≤ N) (N + d' + 2)
    have hsh_ge : m.choose (d' + 1) ≤ Nat.macaulayShadow (d' + 2) N := by
      have h1 := Nat.macaulayShadow_choose (d := d' + 2) (m := m) (by omega) hm_ge
      rw [show d' + 2 - 1 = d' + 1 by omega] at h1
      exact h1 ▸ Nat.macaulayShadow_mono (d' + 2) hm_le
    have hN_pow : N ≤ (m + 1) ^ (d' + 2) := by
      have h1 : (m + 1).choose (d' + 2) ≤ (m + 1) ^ (d' + 2) := by
        calc (m + 1).choose (d' + 2) ≤ (d' + 2).factorial * (m + 1).choose (d' + 2) :=
              Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
          _ = (m + 1).descFactorial (d' + 2) :=
              (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
          _ ≤ (m + 1) ^ (d' + 2) := Nat.descFactorial_le_pow _ _
      exact hm_lt.le.trans h1
    have hpow_le_choose : (m + 1) ^ (d' + 1) ≤
        ((d' + 2) ^ (d' + 1) * (d' + 1).factorial) * m.choose (d' + 1) := by
      have hprod : (m + 1) ^ (d' + 1) ≤ (d' + 2) ^ (d' + 1) * m.descFactorial (d' + 1) := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (m + 1) ^ (d' + 1) = ∏ _j ∈ Finset.range (d' + 1), (m + 1) := by simp
          _ ≤ ∏ j ∈ Finset.range (d' + 1), ((d' + 2) * (m - j)) := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              have hjlt : j < d' + 1 := Finset.mem_range.mp hj
              have hsub : m - j + j = m := Nat.sub_add_cancel (by omega)
              nlinarith
          _ = (∏ _j ∈ Finset.range (d' + 1), (d' + 2)) * ∏ j ∈ Finset.range (d' + 1), (m - j) :=
              Finset.prod_mul_distrib
          _ = (d' + 2) ^ (d' + 1) * ∏ j ∈ Finset.range (d' + 1), (m - j) := by simp
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
      calc (m + 1) ^ (d' + 1) ≤ (d' + 2) ^ (d' + 1) * ((d' + 1).factorial * m.choose (d' + 1)) :=
            hprod
        _ = ((d' + 2) ^ (d' + 1) * (d' + 1).factorial) * m.choose (d' + 1) := by ring
    have hN_rpow : (N : ℝ) ^ (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ)) ≤
        ((m + 1 : ℝ)) ^ (d' + 1) := by
      have h1 : (N : ℝ) ≤ ((m + 1 : ℝ)) ^ (d' + 2) := by exact_mod_cast hN_pow
      have hexp_nonneg : (0 : ℝ) ≤ (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ)) := by positivity
      calc (N : ℝ) ^ (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ))
          ≤ (((m + 1 : ℝ)) ^ (d' + 2)) ^ (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hexp_nonneg
        _ = ((m + 1 : ℝ)) ^ (((d' + 2 : ℕ) : ℝ) *
              (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = ((m + 1 : ℝ)) ^ ((d' + 1 : ℕ) : ℝ) := by
              congr 1
              have hden : ((d' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
        _ = ((m + 1 : ℝ)) ^ (d' + 1) := Real.rpow_natCast _ _
    have hpow_cast : ((m + 1 : ℝ)) ^ (d' + 1) ≤ K * (m.choose (d' + 1) : ℝ) := by
      dsimp [K]
      exact_mod_cast hpow_le_choose
    have hsh_cast : (m.choose (d' + 1) : ℝ) ≤ (Nat.macaulayShadow (d' + 2) N : ℝ) :=
      Nat.cast_le.mpr hsh_ge
    calc K⁻¹ * (N : ℝ) ^ (((d' + 2 - 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ))
        = K⁻¹ * (N : ℝ) ^ (((d' + 1 : ℕ) : ℝ) / ((d' + 2 : ℕ) : ℝ)) := by
            rw [show d' + 2 - 1 = d' + 1 by omega]
      _ ≤ K⁻¹ * (K * (m.choose (d' + 1) : ℝ)) := by gcongr; exact hN_rpow.trans hpow_cast
      _ = (m.choose (d' + 1) : ℝ) := inv_mul_cancel_left₀ hK_pos.ne' _
      _ ≤ (Nat.macaulayShadow (d' + 2) N : ℝ) := hsh_cast

private lemma exists_cliqueCount_supersat_of_pos {s r : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        c * (cliqueCount G r : ℝ) ^ ((s : ℝ) / (r : ℝ)) ≤ (cliqueCount G s : ℝ) := by
  induction r, hsr using Nat.le_induction with
  | base =>
    refine ⟨1, zero_lt_one, fun G ↦ ?_⟩
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    rw [div_self hs_ne, Real.rpow_one, one_mul]
  | succ r hsr ih =>
    obtain ⟨c₁, hc₁, hih⟩ := ih
    obtain ⟨c₂, hc₂, hstep⟩ := exists_rpow_le_macaulayShadow (i := r + 1) (by omega)
    have hexp1 : (0 : ℝ) ≤ (s : ℝ) / (r : ℝ) := by positivity
    refine ⟨c₁ * c₂ ^ ((s : ℝ) / (r : ℝ)), by positivity, fun G ↦ ?_⟩
    have hkk :
        (Nat.macaulayShadow (r + 1) (cliqueCount G (r + 1)) : ℝ) ≤ (cliqueCount G r : ℝ) := by
      have := macaulayShadow_le_cliqueCount_pred G (i := r + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have h2 : c₂ * (cliqueCount G (r + 1) : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
        (cliqueCount G r : ℝ) := by
      have := hstep (cliqueCount G (r + 1))
      rw [Nat.add_sub_cancel] at this
      exact this.trans hkk
    have h2_pow :
        (c₂ * (cliqueCount G (r + 1) : ℝ) ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ))) ^
            ((s : ℝ) / (r : ℝ)) ≤
          (cliqueCount G r : ℝ) ^ ((s : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2 hexp1
    rw [Real.mul_rpow hc₂.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)] at h2_pow
    have hexp_prod : ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((s : ℝ) / (r : ℝ)) =
        (s : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp
    rw [hexp_prod] at h2_pow
    calc c₁ * c₂ ^ ((s : ℝ) / (r : ℝ)) *
            (cliqueCount G (r + 1) : ℝ) ^ ((s : ℝ) / ((r + 1 : ℕ) : ℝ))
        = c₁ * (c₂ ^ ((s : ℝ) / (r : ℝ)) *
            (cliqueCount G (r + 1) : ℝ) ^ ((s : ℝ) / ((r + 1 : ℕ) : ℝ))) := by ring
      _ ≤ c₁ * (cliqueCount G r : ℝ) ^ ((s : ℝ) / (r : ℝ)) := by gcongr
      _ ≤ (cliqueCount G s : ℝ) := hih G

/-- **Kruskal–Katona supersaturation lower bound for small graphs** (`\label{lem:Kruskal}`, lower
bound): if `1 ≤ r` and `F` is a finite simple graph with `v(F) ≤ r`, there exists `c > 0` such that
every finite simple graph `G` satisfies `c * N(K_r, G) ^ (v(F) / r) ≤ N(F, G)`. -/
theorem kruskal_katona_small_graph_supersat {W : Type*} [Fintype W] (F : SimpleGraph W)
    {r : ℕ} (hr : 1 ≤ r) (hW : Fintype.card W ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        c * (cliqueCount G r : ℝ) ^ ((Fintype.card W : ℝ) / (r : ℝ)) ≤ (G.copyCount F : ℝ) := by
  have hr_pos : 0 < r := hr
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · refine ⟨1, zero_lt_one, fun G ↦ ?_⟩
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    rw [hW0, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    have h1 : (1 : ℝ) ≤ (cliqueCount G 0 : ℝ) := by rw [cliqueCount_zero]; norm_num
    exact h1.trans (Nat.cast_le.mpr (cliqueCount_le_copyCount_of_card_eq G F hW0))
  · obtain ⟨c, hc, hclq⟩ := exists_cliqueCount_supersat_of_pos hWpos hW
    refine ⟨c, hc, fun G ↦ ?_⟩
    exact (hclq G).trans (Nat.cast_le.mpr (cliqueCount_le_copyCount_of_card_eq G F rfl))

private lemma copyCount_top_le_pow {W : Type*} [Fintype W] (F : SimpleGraph W) (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).copyCount F ≤ m ^ Fintype.card W := by
  have hcopy_le_lab :
      (⊤ : SimpleGraph (Fin m)).copyCount F ≤ (⊤ : SimpleGraph (Fin m)).labelledCopyCount F := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount]
    have hfin : Finite (F ≃g F) :=
      Finite.of_injective (fun e : F ≃g F ↦ (e : W → W)) DFunLike.coe_injective
    have hpos : 1 ≤ Nat.card (F ≃g F) := Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, hfin⟩
    exact Nat.le_mul_of_pos_left _ hpos
  let toFun : {φ : F →g (⊤ : SimpleGraph (Fin m)) // Function.Injective φ} → (W → Fin m) :=
    fun φ w ↦ φ.1 w
  have hinj : Function.Injective toFun := fun _ _ h ↦
    Subtype.ext (DFunLike.ext _ _ fun w ↦ congrFun h w)
  have hlab_le : (⊤ : SimpleGraph (Fin m)).labelledCopyCount F ≤ m ^ Fintype.card W := by
    rw [← card_injective_hom_eq_labelledCopyCount]
    refine (Nat.card_le_card_of_injective toFun hinj).trans_eq ?_
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hcopy_le_lab.trans hlab_le

/-- **Sharpness construction for small-graph clique supersaturation** (`\label{lem:Kruskal}`, upper
bound): for `1 ≤ r` and any graph `F` with `v(F) ≤ r`, there exists `c₂ > 0` such that for all
`1 ≤ N`, a clique `K_m` of size `m = Θ(N ^ (1 / r))` has at least `N` copies of `K_r` and at most
`c₂ * N ^ (v(F) / r)` copies of `F`. -/
theorem kruskal_katona_small_graph_upper {W : Type*} [Fintype W] (F : SimpleGraph W)
    {r : ℕ} (hr : 1 ≤ r) (hW : Fintype.card W ≤ r) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ m : ℕ,
          (N : ℝ) ≤ (cliqueCount (⊤ : SimpleGraph (Fin m)) r : ℝ) ∧
          ((⊤ : SimpleGraph (Fin m)).copyCount F : ℝ) ≤
            c₂ * (N : ℝ) ^ ((Fintype.card W : ℝ) / (r : ℝ)) := by
  let s := Fintype.card W
  have hs_le : s ≤ r := hW
  let K : ℝ := (r + 1 : ℝ) ^ r * (r.factorial : ℝ)
  have hK_pos : 0 < K := by positivity
  let c₂ : ℝ := K ^ ((s : ℝ) / (r : ℝ))
  refine ⟨c₂, by positivity, fun N hN1 ↦ ?_⟩
  have hex : ∃ k : ℕ, N ≤ k.choose r := by
    refine ⟨N + r, ?_⟩
    clear hN1
    induction N with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Nat.succ_add]
      have hrec : (n + r + 1).choose r = (n + r).choose (r - 1) + (n + r).choose r := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.choose_succ_succ]
      have hpos : 0 < (n + r).choose (r - 1) := Nat.choose_pos (by omega)
      rw [Nat.succ_eq_add_one, hrec]
      omega
  obtain ⟨m, hm_spec, hm_min⟩ :
      ∃ m, N ≤ m.choose r ∧ (∀ k < m, ¬ N ≤ k.choose r) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  have hm_ge_r : r ≤ m := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hm_spec
    omega
  refine ⟨m, ?_, ?_⟩
  · rw [cliqueCount_top]
    exact Nat.cast_le.mpr hm_spec
  · have hm_pow_r : m ^ r ≤ ((r + 1) ^ r * r.factorial) * N := by
      rcases eq_or_lt_of_le hm_ge_r with rfl | hgt
      · have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
        have h2 : r ^ r ≤ (r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
        calc r ^ r ≤ (r + 1) ^ r := h2
          _ = (r + 1) ^ r * 1 * 1 := by ring
          _ ≤ (r + 1) ^ r * r.factorial * N := by gcongr
      · have hm1_lt : m - 1 < m := by omega
        have hm1_choose : (m - 1).choose r < N := not_le.mp (hm_min (m - 1) hm1_lt)
        have hprod : m ^ r ≤ (r + 1) ^ r * (m - 1).descFactorial r := by
          rw [Nat.descFactorial_eq_prod_range]
          calc m ^ r = ∏ _j ∈ Finset.range r, m := by simp
            _ ≤ ∏ j ∈ Finset.range r, ((r + 1) * (m - 1 - j)) := by
                refine Finset.prod_le_prod fun j hj ↦ ?_
                have hjlt : j < r := Finset.mem_range.mp hj
                have hsub : m - 1 - j + (1 + j) = m := by omega
                nlinarith
            _ = (∏ _j ∈ Finset.range r, (r + 1)) * ∏ j ∈ Finset.range r, (m - 1 - j) :=
                Finset.prod_mul_distrib
            _ = (r + 1) ^ r * ∏ j ∈ Finset.range r, (m - 1 - j) := by simp
        rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
        calc m ^ r ≤ (r + 1) ^ r * (r.factorial * (m - 1).choose r) := hprod
          _ = ((r + 1) ^ r * r.factorial) * (m - 1).choose r := by ring
          _ ≤ ((r + 1) ^ r * r.factorial) * N := Nat.mul_le_mul_left _ hm1_choose.le
    have hm_pow_r_real : (m : ℝ) ^ r ≤ K * (N : ℝ) := by
      dsimp [K]
      exact_mod_cast hm_pow_r
    have hexp_nonneg : (0 : ℝ) ≤ (s : ℝ) / (r : ℝ) := by positivity
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hm_pow_s_real : (m : ℝ) ^ s ≤ c₂ * (N : ℝ) ^ ((s : ℝ) / (r : ℝ)) := by
      calc (m : ℝ) ^ s = ((m : ℝ) ^ r) ^ ((s : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast (m : ℝ) r,
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1
            field_simp
        _ ≤ (K * (N : ℝ)) ^ ((s : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hm_pow_r_real hexp_nonneg
        _ = c₂ * (N : ℝ) ^ ((s : ℝ) / (r : ℝ)) := by
            rw [Real.mul_rpow hK_pos.le (Nat.cast_nonneg _)]
    have hcopy_real : ((⊤ : SimpleGraph (Fin m)).copyCount F : ℝ) ≤ (m : ℝ) ^ s := by
      exact_mod_cast copyCount_top_le_pow F m
    exact hcopy_real.trans hm_pow_s_real

end KruskalKatonaSmallGraph

end Papers.arxiv_2312_08265
