module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Papers.arxiv_2305_05045.CycleLemmas
public import Papers.arxiv_2305_05045.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Pretransversals and Base Claims

This module develops maximum pretransversals and proves Claims 1, 2, and 4 from Section 2 of
Kierstead and Ren, "Improved upper bounds on longest-path and maximal-subdivision transversals".

## Main declarations

* `Papers.arxiv_2305_05045.IsMaxPretransversal`: a pretransversal `(X, Y)` maximizing `X.card`,
  together with `exists_isMaxPretransversal`, `IsMaxPretransversal.exists_disjoint_of_ne_univ`,
  `IsMaxPretransversal.maxSubdivisionSet_induce_subset`,
  `IsMaxPretransversal.isPairwiseIntersecting_induce`, `IsMaxPretransversal.no_nonempty_induce`,
  `IsMaxPretransversal.transversalNum_add_card`, and `IsMaxPretransversal.card_snd_le_rpow`.
* `Papers.arxiv_2305_05045.claim_sep`: Menger-type vertex-disjoint connector estimate between
  disjoint vertex sets in the reduced graph `G - X`.
* `Papers.arxiv_2305_05045.IsCycle.verts_ncard_eq_length`: the vertex count of a cycle equals its
  length.
* `Papers.arxiv_2305_05045.claim_base`: existence of a long cycle in `G - X` under the
  contradiction hypothesis.
* `Papers.arxiv_2305_05045.claim_small`: shortening a cycle of length exceeding `4 * n^(2/3)` in
  `G - X` to a cycle of strictly smaller length exceeding half the original length.

## Source correspondence

* `IsMaxPretransversal`, `no_nonempty_induce`, `transversalNum_add_card`: Section 2,
  pretransversal setup and equation `(Max)`.
* `claim_sep`: Section 2, Claim 1 (`Sep`).
* `claim_base`: Section 2, Claim 2 (`base`).
* `claim_small`: Section 2, Claim 4 (`small`).
-/

public section

open SimpleGraph Graph Set

namespace Papers.arxiv_2305_05045

section MaxPretransversals

variable {W F V : Type*}

/-- A `G`-pretransversal `(X, Y)` is maximum if no `G`-pretransversal `(X', Y')` has strictly
larger first component `X'`. -/
def IsMaxPretransversal (M : Graph W F) (G : SimpleGraph V)
    (X Y : Finset V) : Prop :=
  IsPretransversal M G X Y ∧
    ∀ X' Y' : Finset V, IsPretransversal M G X' Y' → X'.card ≤ X.card

lemma isMaxPretransversal_def {M : Graph W F} {G : SimpleGraph V}
    {X Y : Finset V} :
    IsMaxPretransversal M G X Y ↔
      IsPretransversal M G X Y ∧
        ∀ X' Y' : Finset V, IsPretransversal M G X' Y' → X'.card ≤ X.card :=
  Iff.rfl

lemma IsMaxPretransversal.isPretransversal {M : Graph W F} {G : SimpleGraph V}
    {X Y : Finset V} (h : IsMaxPretransversal M G X Y) :
    IsPretransversal M G X Y :=
  h.1

lemma IsMaxPretransversal.card_le {M : Graph W F} {G : SimpleGraph V}
    {X Y : Finset V} (h : IsMaxPretransversal M G X Y) {X' Y' : Finset V}
    (h' : IsPretransversal M G X' Y') : X'.card ≤ X.card :=
  h.2 X' Y' h'

/-- Every finite graph admits a maximum `G`-pretransversal. -/
theorem exists_isMaxPretransversal [Finite V] (M : Graph W F) (G : SimpleGraph V) :
    ∃ X Y : Finset V, IsMaxPretransversal M G X Y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cands : Finset (Finset V × Finset V) :=
    Finset.univ.filter fun p => IsPretransversal M G p.1 p.2
  have hne : cands.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPretransversal_empty M G⟩⟩
  obtain ⟨⟨X, Y⟩, hmem, hmax⟩ := cands.exists_max_image (fun p => p.1.card) hne
  refine ⟨X, Y, (Finset.mem_filter.mp hmem).2, fun X' Y' h' => ?_⟩
  exact hmax (X', Y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

/-- If `(X, Y)` is a maximum `G`-pretransversal with `X ≠ Finset.univ`, then some maximum
`M`-subdivision in `G` is disjoint from `X`. -/
theorem IsMaxPretransversal.exists_disjoint_of_ne_univ [Fintype V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ) :
    ∃ Q ∈ maxSubdivisionSet M G, Disjoint Q.verts (X : Set V) := by
  by_contra hnone
  push Not at hnone
  have huniv : IsPretransversal M G Finset.univ Y := by
    refine ⟨Finset.Subset.trans hmax.1.1 (Finset.subset_univ _), ?_, fun Q hQ => ?_⟩
    · have hle : X.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ X
      calc
        Y.card ^ 3 * Nat.card V ≤ X.card ^ 3 := hmax.1.2.1
        _ ≤ (Finset.univ : Finset V).card ^ 3 := Nat.pow_le_pow_left hle 3
    · rcases hmax.1.2.2 Q hQ with hdisj | hinter
      · exact (hnone Q hQ hdisj).elim
      · exact Or.inr hinter
  have hcard : (Finset.univ : Finset V).card ≤ X.card := hmax.card_le huniv
  exact hX (Finset.eq_univ_of_card X (le_antisymm (Finset.card_le_univ X) hcard))

/-- If `(X, Y)` is a maximum `G`-pretransversal with `X ≠ Finset.univ` and `M` is connected, then
`G - X` has at least one maximum `M`-subdivision. -/
theorem IsMaxPretransversal.exists_maxSubdivision_induce [Fintype V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ) (hM : M.Connected) :
    (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)).Nonempty := by
  obtain ⟨Q₀, hQ₀, hQ₀_disj⟩ := hmax.exists_disjoint_of_ne_univ hX
  have hQ₀_sub : Q₀.verts ⊆ (X : Set V)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hQ₀_disj
  obtain ⟨w₀⟩ := hQ₀.1
  have hne : ((X : Set V)ᶜ).Nonempty := (w₀.verts_nonempty hM).mono hQ₀_sub
  let Q₀' := Q₀.comap (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom
  refine ⟨Q₀', hQ₀.1.induce _ hQ₀_sub hne, fun R hR => ?_⟩
  have hle := hQ₀.2 _ (hR.map_embedding (SimpleGraph.Embedding.induce (X : Set V)ᶜ))
  rw [ncard_edgeSet_map_embedding] at hle
  rwa [ncard_edgeSet_comap_induce _ Q₀ hQ₀_sub]

/-- Every maximum `M`-subdivision in `G - X` pushes forward to a maximum `M`-subdivision in `G`
when `(X, Y)` is a maximum `G`-pretransversal with `X ≠ Finset.univ` and `M` is connected. -/
theorem IsMaxPretransversal.maxSubdivisionSet_induce_subset [Fintype V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ) (hM : M.Connected) :
    ∀ Q' ∈ maxSubdivisionSet M (G.induce (X : Set V)ᶜ),
      Q'.map (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom ∈ maxSubdivisionSet M G :=
  _root_.Papers.arxiv_2305_05045.maxSubdivisionSet_induce_subset hM X
    (hmax.exists_disjoint_of_ne_univ hX)

private lemma isPairwiseIntersecting_induce_of_ne_univ [Fintype V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ) (hM : M.Connected)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G)) :
    IsPairwiseIntersecting (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)) := by
  intro Q₁ hQ₁ Q₂ hQ₂
  have h1 := hmax.maxSubdivisionSet_induce_subset hX hM Q₁ hQ₁
  have h2 := hmax.maxSubdivisionSet_induce_subset hX hM Q₂ hQ₂
  obtain ⟨v, hv1, hv2⟩ := hinter _ h1 _ h2
  simp only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Embedding.coe_toHom,
    Set.mem_image, Subtype.exists] at hv1 hv2
  obtain ⟨v1, hv1_c, hv1Q, hv1_eq⟩ := hv1
  obtain ⟨v2, hv2_c, hv2Q, hv2_eq⟩ := hv2
  have hv12 : v1 = v2 := hv1_eq.trans hv2_eq.symm
  subst hv12
  exact ⟨⟨v1, hv1_c⟩, hv1Q, hv2Q⟩

/-- If `maxSubdivisionSet M G` is pairwise intersecting, then so is
`maxSubdivisionSet M (G.induce (X : Set V)ᶜ)` for any maximum `G`-pretransversal `(X, Y)` when `M`
is connected. -/
theorem IsMaxPretransversal.isPairwiseIntersecting_induce [Finite V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hmax : IsMaxPretransversal M G X Y) (hM : M.Connected)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G)) :
    IsPairwiseIntersecting (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)) := by
  have : Fintype V := Fintype.ofFinite V
  by_cases hX : X = Finset.univ
  · intro Q₁ hQ₁
    obtain ⟨w₁⟩ := hQ₁.1
    obtain ⟨⟨v, hv⟩, -⟩ := w₁.verts_nonempty hM
    exact (hv (hX ▸ Finset.mem_univ v)).elim
  · exact isPairwiseIntersecting_induce_of_ne_univ hmax hX hM hinter

/-- Maximality of `(X, Y)` prevents `G - X` from having any pretransversal with nonempty first
component. -/
theorem IsMaxPretransversal.no_nonempty_induce [Fintype V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hM : M.Connected) (hmax : IsMaxPretransversal M G X Y)
    {X' Y' : Finset ↥((X : Set V)ᶜ)}
    (hX'Y' : IsPretransversalWith (Fintype.card V) M (G.induce (X : Set V)ᶜ) X' Y') :
    X' = ∅ := by
  classical
  rw [← Nat.card_eq_fintype_card] at hX'Y'
  have hunion := IsPretransversal.union_induce hM hmax.1 hX'Y'
  have hle : (X ∪ X'.map (Function.Embedding.subtype _)).card ≤ X.card := hmax.card_le hunion
  have hdisj : Disjoint X (X'.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_left]
    intro v hvX hvX'
    rw [Finset.mem_map] at hvX'
    obtain ⟨⟨v', hv'⟩, _, rfl⟩ := hvX'
    exact hv' hvX
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hle
  exact Finset.card_eq_zero.mp (by omega)

/-- Lifting an `H`-transversal by `Y` yields a `G`-transversal, so `τ(M, G) ≤ τ(M, G - X) + |Y|`.
-/
theorem IsMaxPretransversal.transversalNum_add_card [Finite V] {M : Graph W F}
    {G : SimpleGraph V} {X Y : Finset V}
    (hM : M.Connected) (hmax : IsMaxPretransversal M G X Y) :
    transversalNum M G ≤ transversalNum M (G.induce (X : Set V)ᶜ) + Y.card := by
  classical
  obtain ⟨S, hS_trans, hS_card⟩ :=
    exists_min_transversal (G := G.induce (X : Set V)ᶜ) hM
  let T : Finset V := S.map (Function.Embedding.subtype _) ∪ Y
  have hT_trans : IsTransversal (maxSubdivisionSet M G) (T : Set V) := by
    intro Q hQ
    rcases hmax.1.2.2 Q hQ with hdisj | hinter
    · have hQ_sub : Q.verts ⊆ (X : Set V)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
      obtain ⟨w⟩ := hQ.1
      have hne : ((X : Set V)ᶜ).Nonempty := (w.verts_nonempty hM).mono hQ_sub
      let Q' := Q.comap (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom
      have hQ'_max : Q' ∈ maxSubdivisionSet M (G.induce (X : Set V)ᶜ) := by
        refine ⟨hQ.1.induce _ hQ_sub hne, fun R' hR' => ?_⟩
        have hR := hQ.2 _ (hR'.map_embedding (SimpleGraph.Embedding.induce (X : Set V)ᶜ))
        rw [ncard_edgeSet_map_embedding] at hR
        rwa [ncard_edgeSet_comap_induce _ Q hQ_sub]
      obtain ⟨⟨v, hv_c⟩, hvQ', hvS⟩ := hS_trans Q' hQ'_max
      refine ⟨v, by simpa [Q'] using hvQ', Finset.mem_coe.mpr (Finset.mem_union_left _ ?_)⟩
      exact Finset.mem_map.mpr ⟨⟨v, hv_c⟩, hvS, rfl⟩
    · obtain ⟨v, hvQ, hvY⟩ := hinter
      exact ⟨v, hvQ, Finset.mem_coe.mpr (Finset.mem_union_right _ hvY)⟩
  calc
    transversalNum M G ≤ T.card := transversalNum_le_of_isTransversal hT_trans
    _ ≤ (S.map (Function.Embedding.subtype _)).card + Y.card := Finset.card_union_le _ _
    _ = S.card + Y.card := by rw [Finset.card_map]
    _ = transversalNum M (G.induce (X : Set V)ᶜ) + Y.card := by rw [hS_card]

/-- Any `G`-pretransversal `(X, Y)` satisfies `|Y| ≤ |V|^(2/3)`. -/
theorem IsPretransversal.card_snd_le_rpow [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    {X Y : Finset V} (hXY : IsPretransversal M G X Y) :
    (Y.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) := by
  have hle_univ : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have hbound : Y.card ^ 3 * Fintype.card V ≤ Fintype.card V ^ 3 := by
    have h := hXY.2.1
    rw [Nat.card_eq_fintype_card] at h
    exact le_trans h (Nat.pow_le_pow_left hle_univ 3)
  by_cases hV : Fintype.card V = 0
  · have hX0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
    have hY0 : Y = ∅ := Finset.subset_empty.mp (hX0 ▸ hXY.1)
    simp [hY0, hV]
  · have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    have hle2 : Y.card ^ 3 ≤ Fintype.card V ^ 2 := by
      have hmul : Y.card ^ 3 * Fintype.card V ≤ Fintype.card V ^ 2 * Fintype.card V := by
        calc
          Y.card ^ 3 * Fintype.card V ≤ Fintype.card V ^ 3 := hbound
          _ = Fintype.card V ^ 2 * Fintype.card V := by ring
      exact Nat.le_of_mul_le_mul_right hmul hVpos
    have h1 : (0 : ℝ) ≤ (Y.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hpow : ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (Fintype.card V : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hr : (Y.card : ℝ) ^ 3 ≤ ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [hpow]
      exact_mod_cast hle2
    exact (pow_le_pow_iff_left₀ h1 h2 (by norm_num : 3 ≠ 0)).mp hr

/-- Any maximum `G`-pretransversal `(X, Y)` satisfies `|Y| ≤ |V|^(2/3)`. -/
theorem IsMaxPretransversal.card_snd_le_rpow [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) :
    (Y.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) :=
  hmax.1.card_snd_le_rpow

end MaxPretransversals

section ClaimSep

/-- For any disjoint sets `A, B ⊆ V(H)` in `H = G - X` with `s = min |A| |B|`, there exists a
family `T` of `t` pairwise vertex-disjoint `A, B`-paths of positive length in `H` with
`s ≤ t * n^(1/3)`, and strictly `s < t * n^(1/3)` whenever `1 ≤ s`. -/
theorem claim_sep {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (A B : Finset ↥((X : Set V)ᶜ)) (hAB : Disjoint A B) :
    ∃ (t : ℕ) (a b : Fin t → ↥((X : Set V)ᶜ))
      (T : ∀ i : Fin t, (G.induce (X : Set V)ᶜ).Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (T i).IsPath) ∧
      (∀ i, 1 ≤ (T i).length) ∧
      (∀ i, ∀ v ∈ (T i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      (Pairwise fun i j ↦ (T i).support.Disjoint (T j).support) ∧
      ((min A.card B.card : ℕ) : ℝ) ≤ (t : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) ∧
      (1 ≤ min A.card B.card →
        ((min A.card B.card : ℕ) : ℝ) < (t : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  let H := G.induce (X : Set V)ᶜ
  let n := Fintype.card V
  let s := min A.card B.card
  obtain ⟨t, a, b, T, Y', ha, hb, hT_path, hT_int, hT_disj, hY'_sep, hY'_card⟩ :=
    SimpleGraph.exists_paths_setSeparator_card_eq (G := H) A B
  have hT_len : ∀ i, 1 ≤ (T i).length := fun i =>
    SimpleGraph.Walk.not_nil_iff_lt_length.mp
      (SimpleGraph.Walk.not_nil_of_ne fun heq =>
        Finset.disjoint_left.mp hAB (ha i) (heq ▸ hb i))
  have hstrict : 1 ≤ s → (s : ℝ) < (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    intro hs_pos
    by_contra hle
    push Not at hle
    have hY'_bound : Y'.card ^ 3 * n ≤ s ^ 3 := by
      have h1 : (0 : ℝ) ≤ (Y'.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
      have hpow : ((Y'.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (Y'.card : ℝ) ^ 3 * (n : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hr : (Y'.card : ℝ) ^ 3 * (n : ℝ) ≤ (s : ℝ) ^ 3 := by
        rw [← hpow]
        exact pow_le_pow_left₀ h1 (hY'_card ▸ hle) 3
      exact_mod_cast hr
    have hinterH : IsPairwiseIntersecting (maxSubdivisionSet M H) :=
      isPairwiseIntersecting_induce_of_ne_univ hmax hX hM hinter
    by_cases hQ0 : ∃ Q₀ ∈ maxSubdivisionSet M H, Disjoint Q₀.verts (Y' : Set ↥((X : Set V)ᶜ))
    · obtain ⟨Q₀, hQ₀, hQ₀_disj⟩ := hQ0
      obtain ⟨w₀⟩ := hQ₀.1
      have hQ₀_conn : Q₀.Connected := w₀.connected hM
      obtain ⟨v₀, hv₀Q⟩ := hQ₀_conn.nonempty
      have hv₀Y' : v₀ ∉ Y' := Set.disjoint_left.mp hQ₀_disj hv₀Q
      let H' := H.induce (Y' : Set ↥((X : Set V)ᶜ))ᶜ
      let C : Finset ↥((X : Set V)ᶜ) :=
        Finset.univ.filter fun v => ∃ hv : v ∉ Y', H'.Reachable ⟨v₀, hv₀Y'⟩ ⟨v, hv⟩
      let X' : Finset ↥((X : Set V)ᶜ) := Finset.univ \ C
      have hY'_sub : Y' ⊆ X' := by
        intro y hy
        simp only [X', C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
        rintro ⟨hy_nmem, _⟩
        exact hy_nmem hy
      have hsub_to_reach : ∀ {Q : H.Subgraph} (hQ_conn : Q.Connected)
          (hQ_disj : Disjoint Q.verts (Y' : Set ↥((X : Set V)ᶜ)))
          {x z : ↥((X : Set V)ᶜ)} (hx : x ∈ Q.verts) (hz : z ∈ Q.verts),
          H'.Reachable ⟨x, Set.disjoint_left.mp hQ_disj hx⟩
            ⟨z, Set.disjoint_left.mp hQ_disj hz⟩ := by
        intro Q hQ_conn hQ_disj x z hx hz
        obtain ⟨p, hp⟩ := (Q.connected_iff_forall_exists_walk_subgraph.mp hQ_conn).2 hx hz
        have hp_nmem : ∀ u ∈ p.support, u ∈ (Y' : Set ↥((X : Set V)ᶜ))ᶜ := fun u hu =>
          Set.disjoint_left.mp hQ_disj (hp.1 (p.mem_verts_toSubgraph.mpr hu))
        exact ⟨p.induce _ hp_nmem⟩
      have hQ_all : ∀ Q ∈ maxSubdivisionSet M H,
          Disjoint Q.verts (X' : Set ↥((X : Set V)ᶜ)) ∨
            (Q.verts ∩ (Y' : Set ↥((X : Set V)ᶜ))).Nonempty := by
        intro Q hQ
        by_cases hQ_meet : (Q.verts ∩ (Y' : Set ↥((X : Set V)ᶜ))).Nonempty
        · exact Or.inr hQ_meet
        · left
          have hQ_disj : Disjoint Q.verts (Y' : Set ↥((X : Set V)ᶜ)) :=
            Set.not_nonempty_iff_eq_empty.mp hQ_meet |> Set.disjoint_iff_inter_eq_empty.mpr
          obtain ⟨w⟩ := hQ.1
          have hQ_conn : Q.Connected := w.connected hM
          obtain ⟨z, hzQ₀, hzQ⟩ := hinterH Q₀ hQ₀ Q hQ
          rw [Set.disjoint_left]
          intro u huQ huX'
          have hreach₁ : H'.Reachable ⟨v₀, hv₀Y'⟩ ⟨z, Set.disjoint_left.mp hQ₀_disj hzQ₀⟩ :=
            hsub_to_reach hQ₀_conn hQ₀_disj hv₀Q hzQ₀
          have hreach₂ : H'.Reachable ⟨z, Set.disjoint_left.mp hQ_disj hzQ⟩
              ⟨u, Set.disjoint_left.mp hQ_disj huQ⟩ :=
            hsub_to_reach hQ_conn hQ_disj hzQ huQ
          have hreach : H'.Reachable ⟨v₀, hv₀Y'⟩ ⟨u, Set.disjoint_left.mp hQ_disj huQ⟩ :=
            hreach₁.trans hreach₂
          have huC : u ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.disjoint_left.mp hQ_disj huQ, hreach⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huX')).2 huC
      have hAB_sub : A ⊆ X' ∨ B ⊆ X' := by
        by_contra hnot
        push Not at hnot
        rw [Finset.not_subset, Finset.not_subset] at hnot
        obtain ⟨⟨a₀, ha₀A, ha₀X'⟩, ⟨b₀, hb₀B, hb₀X'⟩⟩ := hnot
        have ha₀C : a₀ ∈ C := by
          by_contra ha₀C
          exact ha₀X' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₀C⟩)
        have hb₀C : b₀ ∈ C := by
          by_contra hb₀C
          exact hb₀X' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb₀C⟩)
        obtain ⟨ha₀Y', ha₀_reach⟩ := (Finset.mem_filter.mp ha₀C).2
        obtain ⟨hb₀Y', hb₀_reach⟩ := (Finset.mem_filter.mp hb₀C).2
        have hab_reach :
            (H.induce (Y' : Set ↥((X : Set V)ᶜ))ᶜ).Reachable ⟨a₀, ha₀Y'⟩ ⟨b₀, hb₀Y'⟩ :=
          ha₀_reach.symm.trans hb₀_reach
        obtain ⟨p'⟩ := hab_reach
        let p := p'.map (SimpleGraph.Embedding.induce (Y' : Set ↥((X : Set V)ᶜ))ᶜ).toHom
        obtain ⟨v, hv_supp, hvY'⟩ := hY'_sep a₀ ha₀A b₀ hb₀B p
        change v ∈ (p'.map
          (SimpleGraph.Embedding.induce (Y' : Set ↥((X : Set V)ᶜ))ᶜ).toHom).support at hv_supp
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hv_supp
        obtain ⟨⟨v', hv'_nmem⟩, _, rfl⟩ := hv_supp
        exact hv'_nmem hvY'
      have hs_le_X' : s ≤ X'.card := by
        rcases hAB_sub with hAX' | hBX'
        · exact le_trans (min_le_left _ _) (Finset.card_le_card hAX')
        · exact le_trans (min_le_right _ _) (Finset.card_le_card hBX')
      have hpre : IsPretransversalWith n M H X' Y' :=
        ⟨hY'_sub, le_trans hY'_bound (Nat.pow_le_pow_left hs_le_X' 3), hQ_all⟩
      have hX'_empty : X' = ∅ := hmax.no_nonempty_induce hM hpre
      have hX'_pos : 0 < X'.card := lt_of_lt_of_le (by omega) hs_le_X'
      simp [hX'_empty] at hX'_pos
    · push Not at hQ0
      let X' : Finset ↥((X : Set V)ᶜ) := Finset.univ
      have hs_le_X' : s ≤ X'.card := le_trans (min_le_left _ _) (Finset.card_le_univ A)
      have hQ_all : ∀ Q ∈ maxSubdivisionSet M H,
          Disjoint Q.verts (X' : Set ↥((X : Set V)ᶜ)) ∨
            (Q.verts ∩ (Y' : Set ↥((X : Set V)ᶜ))).Nonempty := by
        intro Q hQ
        right
        by_contra hnot
        have hdisj : Disjoint Q.verts (Y' : Set ↥((X : Set V)ᶜ)) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
        exact hQ0 Q hQ hdisj
      have hpre : IsPretransversalWith n M H X' Y' :=
        ⟨Finset.subset_univ Y', le_trans hY'_bound (Nat.pow_le_pow_left hs_le_X' 3), hQ_all⟩
      have hX'_empty : X' = ∅ := hmax.no_nonempty_induce hM hpre
      have hX'_pos : 0 < X'.card := lt_of_lt_of_le (by omega) hs_le_X'
      simp [hX'_empty] at hX'_pos
  have hweak : (s : ℝ) ≤ (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_cases hs : s = 0
    · rw [hs, Nat.cast_zero]
      positivity
    · exact le_of_lt (hstrict (Nat.pos_of_ne_zero hs))
  exact ⟨t, a, b, T, ha, hb, hT_path, hT_len, hT_int, hT_disj, hweak, hstrict⟩

end ClaimSep

section CycleHelpers

/-- The vertex cardinality of a cycle's subgraph equals the cycle's length. -/
theorem IsCycle.verts_ncard_eq_length {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    c.toSubgraph.verts.ncard = c.length := by
  classical
  have hc_mem : u ∈ c.support.tail := by
    cases hc_eq : c with
    | nil => exact (hc.not_nil (hc_eq ▸ SimpleGraph.Walk.Nil.nil)).elim
    | cons _ q => simp [SimpleGraph.Walk.support_cons, List.tail_cons]
  have hsupp_eq : c.toSubgraph.verts = (c.support.tail.toFinset : Set V) := by
    ext z
    rw [SimpleGraph.Walk.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset]
    conv_lhs => rw [← SimpleGraph.Walk.cons_tail_support c]
    simp only [List.mem_cons]
    exact ⟨fun hz => hz.elim (fun hzx => hzx ▸ hc_mem) id, Or.inr⟩
  rw [hsupp_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup]
  have hlen : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have htail := congrArg List.length (SimpleGraph.Walk.cons_tail_support c)
  simp only [List.length_cons] at htail
  omega

end CycleHelpers

section ClaimBase

private def subpath {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) : G.Walk (p.getVert i) (p.getVert j) :=
  ((p.take j).drop i).copy (by simp [Nat.min_eq_right hij]) rfl

private lemma subpath_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) : (subpath p i j hij).IsPath := by
  rw [subpath, SimpleGraph.Walk.isPath_copy]
  exact ((hp.take j).drop i)

private lemma subpath_length {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) : (subpath p i j hij).length = j - i := by
  simp [subpath, Nat.min_eq_left hj]

private lemma mem_subpath_support_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) {z : V} :
    z ∈ (subpath p i j hij).support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = z := by
  rw [subpath, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_iff_exists_getVert]
  simp only [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length,
    Nat.min_eq_left hj, SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert]
  constructor
  · rintro ⟨m, hm_eq, hm_le⟩
    refine ⟨i + m, Nat.le_add_right i m, by omega, ?_⟩
    rwa [Nat.min_eq_right (by omega : i + m ≤ j)] at hm_eq
  · rintro ⟨k, hik, hkj, hkeq⟩
    refine ⟨k - i, ?_, by omega⟩
    rw [Nat.add_sub_cancel' hik, Nat.min_eq_right hkj, hkeq]

private lemma drop_take_support_toFinset_eq_subpath {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} {i j : ℕ} (hij : i ≤ j) :
    ((p.take j).drop i).support.toFinset = (subpath p i j hij).support.toFinset := by
  simp [subpath]

private lemma drop_take_support_subset {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i j : ℕ) : ((p.take j).drop i).support ⊆ p.support :=
  ((SimpleGraph.Walk.isSubwalk_drop _ _).trans
    (SimpleGraph.Walk.isSubwalk_take _ _)).support_subset

private lemma subpath_support_toFinset_erase_left {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    (subpath p i j hij.le).support.toFinset \ {p.getVert i} =
      (subpath p (i + 1) j hij).support.toFinset := by
  ext z
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton,
    mem_subpath_support_iff hij.le hj, mem_subpath_support_iff (p := p) hij hj]
  constructor
  · rintro ⟨⟨k, hik, hkj, rfl⟩, hne⟩
    have hki : i < k := by
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact (hne rfl).elim
      · exact hlt
    exact ⟨k, hki, hkj, rfl⟩
  · rintro ⟨k, hik, hkj, rfl⟩
    refine ⟨⟨k, by omega, hkj, rfl⟩, fun heq => ?_⟩
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega

private lemma subpath_support_toFinset_erase_right {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    (subpath p i j hij.le).support.toFinset \ {p.getVert j} =
      (subpath p i (j - 1) (by omega)).support.toFinset := by
  have hij1 : i ≤ j - 1 := by omega
  have hj1 : j - 1 ≤ p.length := by omega
  ext z
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton,
    mem_subpath_support_iff hij.le hj,
    mem_subpath_support_iff (p := p) hij1 hj1]
  constructor
  · rintro ⟨⟨k, hik, hkj, rfl⟩, hne⟩
    have hlt : k < j := by
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact (hne rfl).elim
      · exact hlt
    exact ⟨k, hik, by omega, rfl⟩
  · rintro ⟨k, hik, hkj, rfl⟩
    refine ⟨⟨k, hik, by omega, rfl⟩, fun heq => ?_⟩
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega

private lemma subpath_support_toFinset_zero_length {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} :
    (subpath p 0 p.length (Nat.zero_le _)).support.toFinset = p.support.toFinset := by
  ext z
  simp only [List.mem_toFinset, mem_subpath_support_iff (Nat.zero_le _) le_rfl,
    SimpleGraph.Walk.mem_support_iff_exists_getVert]
  exact ⟨fun ⟨k, _, hkj, hkeq⟩ => ⟨k, hkeq, hkj⟩,
    fun ⟨k, hkeq, hkj⟩ => ⟨k, Nat.zero_le _, hkj, hkeq⟩⟩

/-- Under `m^2 * n^(1/3) < τ(M, H)`, the reduced graph `H = G - X` contains a cycle of length
strictly exceeding `m * n^(1/3)`. -/
theorem claim_base {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty) (hEfin : E(M).Finite)
    (hn : 1 ≤ Fintype.card V) (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (hcontra : (E(M).ncard : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) <
      (transversalNum M (G.induce (X : Set V)ᶜ) : ℝ)) :
    ∃ (u : ↥((X : Set V)ᶜ)) (c : (G.induce (X : Set V)ᶜ).Walk u u),
      c.IsCycle ∧ (E(M).ncard : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) < (c.length : ℝ) := by
  classical
  let H := G.induce (X : Set V)ᶜ
  let n := Fintype.card V
  let m := E(M).ncard
  have hm_pos : 1 ≤ m := (Set.ncard_pos hEfin).mpr hE
  have hinterH : IsPairwiseIntersecting (maxSubdivisionSet M H) :=
    hmax.isPairwiseIntersecting_induce hM hinter
  obtain ⟨Q, hQ⟩ := hmax.exists_maxSubdivision_induce hX hM
  obtain ⟨w⟩ := hQ.1
  let QV : Finset ↥((X : Set V)ᶜ) := (Set.toFinite Q.verts).toFinset
  have hQV_trans : IsTransversal (maxSubdivisionSet M H) (QV : Set ↥((X : Set V)ᶜ)) := by
    intro R hR
    simpa [QV] using hinterH R hR Q hQ
  let cands : Finset (Finset ↥((X : Set V)ᶜ)) :=
    QV.powerset.filter fun S' => IsTransversal (maxSubdivisionSet M H) (S' : Set ↥((X : Set V)ᶜ))
  have hQV_mem : QV ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hQV_trans⟩
  obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image Finset.card ⟨QV, hQV_mem⟩
  have hS_sub : S ⊆ QV := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_trans : IsTransversal (maxSubdivisionSet M H) (S : Set ↥((X : Set V)ᶜ)) :=
    (Finset.mem_filter.mp hS_mem).2
  have hS_gt : (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le hcontra (Nat.cast_le.mpr (transversalNum_le_of_isTransversal hS_trans))
  let Efin : Finset F := hEfin.toFinset
  have hEfin_card : Efin.card = m := by
    rw [← Set.ncard_coe_finset]
    simp [Efin, m]
  have hS_cover : S ⊆ Efin.attach.biUnion fun e =>
      S ∩ (w.edgeWalk e.1 (hEfin.mem_toFinset.mp e.2)).support.toFinset := by
    intro v hvS
    have hvQ : v ∈ Q.verts := by
      simpa [QV] using hS_sub hvS
    obtain ⟨e, he, hve⟩ := w.exists_edge_mem_support hM hE hvQ
    exact Finset.mem_biUnion.mpr ⟨⟨e, hEfin.mem_toFinset.mpr he⟩, Finset.mem_attach _ _,
      Finset.mem_inter.mpr ⟨hvS, List.mem_toFinset.mpr hve⟩⟩
  have hS_sum : S.card ≤ ∑ e ∈ Efin.attach,
      (S ∩ (w.edgeWalk e.1 (hEfin.mem_toFinset.mp e.2)).support.toFinset).card :=
    le_trans (Finset.card_le_card hS_cover) Finset.card_biUnion_le
  have hex_edge : ∃ (e : F) (he : e ∈ E(M)),
      (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) <
        ((S ∩ (w.edgeWalk e he).support.toFinset).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsum_le : (S.card : ℝ) ≤ ∑ e ∈ Efin.attach,
        ((S ∩ (w.edgeWalk e.1 (hEfin.mem_toFinset.mp e.2)).support.toFinset).card : ℝ) := by
      exact_mod_cast hS_sum
    have hsum_bound : ∑ e ∈ Efin.attach,
        ((S ∩ (w.edgeWalk e.1 (hEfin.mem_toFinset.mp e.2)).support.toFinset).card : ℝ) ≤
          ∑ _e ∈ Efin.attach, (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      Finset.sum_le_sum fun e _ => hnone e.1 (hEfin.mem_toFinset.mp e.2)
    have hconst : ∑ _e ∈ Efin.attach, (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
        (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Finset.sum_const, Finset.card_attach, hEfin_card, nsmul_eq_mul]
      ring
    linarith
  obtain ⟨e, he, he_gt⟩ := hex_edge
  by_cases hep : (w.ep e).1 = (w.ep e).2
  · let c := (w.edgeWalk e he).copy rfl (congrArg w.branch hep.symm)
    have hc : c.IsCycle := (w.edgeWalk_isPath_or_isCycle e he).2 hep
    refine ⟨w.branch (w.ep e).1, c, hc, ?_⟩
    have hle : (S ∩ (w.edgeWalk e he).support.toFinset).card ≤ c.length := by
      rw [← IsCycle.verts_ncard_eq_length hc, SimpleGraph.Walk.verts_toSubgraph]
      have hc_verts : {z | z ∈ c.support} = (c.support.toFinset : Set ↥((X : Set V)ᶜ)) := by
        ext z; simp
      rw [hc_verts, Set.ncard_coe_finset]
      refine Finset.card_le_card fun z hz => ?_
      rw [List.mem_toFinset, SimpleGraph.Walk.support_copy]
      exact List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
    exact lt_of_lt_of_le he_gt (Nat.cast_le.mpr hle)
  · let p := w.edgeWalk e he
    have hp : p.IsPath := (w.edgeWalk_isPath_or_isCycle e he).1 hep
    let subSupp (i j : ℕ) : Finset ↥((X : Set V)ᶜ) := ((p.take j).drop i).support.toFinset
    let pairs : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 p.length ×ˢ Finset.Icc 0 p.length).filter fun ab =>
        ab.1 ≤ ab.2 ∧
          IsTransversal (maxSubdivisionSet M H)
            ((S \ p.support.toFinset ∪ subSupp ab.1 ab.2 : Finset ↥((X : Set V)ᶜ)) :
              Set ↥((X : Set V)ᶜ))
    have h0_subSupp : subSupp 0 p.length = p.support.toFinset := by
      dsimp [subSupp]
      rw [drop_take_support_toFinset_eq_subpath (Nat.zero_le p.length)]
      exact subpath_support_toFinset_zero_length (p := p)
    have h0_mem : (0, p.length) ∈ pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.left_mem_Icc.mpr (Nat.zero_le _), Finset.right_mem_Icc.mpr (Nat.zero_le _)⟩,
        Nat.zero_le _, ?_⟩
      rw [h0_subSupp]
      intro R hR
      obtain ⟨v, hvR, hvS⟩ := hS_trans R hR
      refine ⟨v, hvR, Finset.mem_coe.mpr ?_⟩
      by_cases hvp : v ∈ p.support.toFinset
      · exact Finset.mem_union_right _ hvp
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS, hvp⟩)
    obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ :=
      pairs.exists_min_image (fun ab => ab.2 - ab.1) ⟨(0, p.length), h0_mem⟩
    have hij_prod := (Finset.mem_filter.mp hij_mem).1
    have hj_le : j ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_product.mp hij_prod).2).2
    have hij_le : i ≤ j := (Finset.mem_filter.mp hij_mem).2.1
    let T : Finset ↥((X : Set V)ᶜ) := S \ p.support.toFinset ∪ subSupp i j
    have hT_trans : IsTransversal (maxSubdivisionSet M H) (T : Set ↥((X : Set V)ᶜ)) :=
      (Finset.mem_filter.mp hij_mem).2.2
    have hT_sub : T ⊆ QV := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzS | hzSub
      · exact hS_sub (Finset.mem_sdiff.mp hzS).1
      · have hzp : z ∈ p.support := drop_take_support_subset p i j (List.mem_toFinset.mp hzSub)
        have hzQ : z ∈ Q.verts := w.edgeWalk_support_subset he hzp
        simpa [QV] using hzQ
    have hS_le_T : S.card ≤ T.card :=
      hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_sub, hT_trans⟩)
    have hinter_le : (S ∩ p.support.toFinset).card ≤ (subSupp i j).card := by
      have hcard_T : T.card ≤ (S \ p.support.toFinset).card + (subSupp i j).card :=
        Finset.card_union_le _ _
      have hsplit : (S \ p.support.toFinset).card + (S ∩ p.support.toFinset).card = S.card :=
        Finset.card_sdiff_add_card_inter S p.support.toFinset
      omega
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      nlinarith
    have hcard_ge2 : 2 ≤ (subSupp i j).card := by
      have h1 : (1 : ℝ) < ((S ∩ p.support.toFinset).card : ℝ) := lt_of_le_of_lt hmn_ge1 he_gt
      have h2 : 1 < (S ∩ p.support.toFinset).card := by exact_mod_cast h1
      omega
    let P := subpath p i j hij_le
    have hP_path : P.IsPath := subpath_isPath hp hij_le
    have hP_len : P.length = j - i := subpath_length hij_le hj_le
    have hP_supp : P.support.toFinset = subSupp i j :=
      (drop_take_support_toFinset_eq_subpath hij_le).symm
    have hsub_card : (subSupp i j).card = j - i + 1 := by
      rw [← hP_supp, List.toFinset_card_of_nodup hP_path.support_nodup,
        SimpleGraph.Walk.length_support, hP_len]
    have hij_lt : i < j := by omega
    let u₁ := p.getVert i
    let u₂ := p.getVert j
    have hu₁₂ : u₁ ≠ u₂ := fun heq => by
      have hidx := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
      omega
    have hR_witness : ∀ {k₁ k₂ : ℕ} (hk₁ : 0 ≤ k₁) (hk₂ : k₂ ≤ p.length) (hk : k₁ ≤ k₂)
        (hlt : k₂ - k₁ < j - i) {v : ↥((X : Set V)ᶜ)}
        (hsdiff : subSupp k₁ k₂ = subSupp i j \ {v}),
        ∃ R ∈ maxSubdivisionSet M H,
          v ∈ R.verts ∧ ∀ z ∈ subSupp i j, z ∈ R.verts → z = v := by
      intro k₁ k₂ hk₁ hk₂ hk hlt v hsdiff
      have hnot_mem : (k₁, k₂) ∉ pairs := fun hmem => by
        have := hij_min (k₁, k₂) hmem
        omega
      have hprod : (k₁, k₂) ∈ Finset.Icc 0 p.length ×ˢ Finset.Icc 0 p.length :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk₁, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, hk₂⟩⟩
      have hnot_trans : ¬ IsTransversal (maxSubdivisionSet M H)
          ((S \ p.support.toFinset ∪ subSupp k₁ k₂ : Finset ↥((X : Set V)ᶜ)) :
            Set ↥((X : Set V)ᶜ)) := by
        intro htr
        exact hnot_mem (Finset.mem_filter.mpr ⟨hprod, hk, htr⟩)
      have hex_disj : ∃ R ∈ maxSubdivisionSet M H,
          R.verts ∩ ((S \ p.support.toFinset ∪ subSupp k₁ k₂ : Finset ↥((X : Set V)ᶜ)) :
            Set ↥((X : Set V)ᶜ)) = ∅ := by
        by_contra hnone
        push Not at hnone
        exact hnot_trans hnone
      obtain ⟨R, hR, hR_empty⟩ := hex_disj
      have hR_disj : Disjoint R.verts
          ((S \ p.support.toFinset ∪ subSupp k₁ k₂ : Finset ↥((X : Set V)ᶜ)) :
            Set ↥((X : Set V)ᶜ)) :=
        Set.disjoint_iff_inter_eq_empty.mpr hR_empty
      obtain ⟨z₀, hz₀R, hz₀T⟩ := hT_trans R hR
      have hz₀_eq : z₀ = v := by
        by_contra hne
        have hz₀_in : z₀ ∈ S \ p.support.toFinset ∪ subSupp k₁ k₂ := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz₀T) with hzS | hzSub
          · exact Finset.mem_union_left _ hzS
          · exact Finset.mem_union_right _ (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hzSub, by simp [hne]⟩)
        exact Set.disjoint_left.mp hR_disj hz₀R (Finset.mem_coe.mpr hz₀_in)
      refine ⟨R, hR, hz₀_eq ▸ hz₀R, fun z hzSub hzR => ?_⟩
      by_contra hzv
      have hz_in : z ∈ S \ p.support.toFinset ∪ subSupp k₁ k₂ :=
        Finset.mem_union_right _ (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hzSub, by simp [hzv]⟩)
      exact Set.disjoint_left.mp hR_disj hzR (Finset.mem_coe.mpr hz_in)
    have hdiff1 : subSupp (i + 1) j = subSupp i j \ {u₁} := by
      dsimp [subSupp]
      rw [drop_take_support_toFinset_eq_subpath hij_lt,
        drop_take_support_toFinset_eq_subpath hij_le]
      exact (subpath_support_toFinset_erase_left hp hij_lt hj_le).symm
    have hdiff2 : subSupp i (j - 1) = subSupp i j \ {u₂} := by
      dsimp [subSupp]
      rw [drop_take_support_toFinset_eq_subpath (by omega : i ≤ j - 1),
        drop_take_support_toFinset_eq_subpath hij_le]
      exact (subpath_support_toFinset_erase_right hp hij_lt hj_le).symm
    obtain ⟨R₁, hR₁, hu₁R₁, hR₁_only⟩ :=
      hR_witness (Nat.zero_le _) hj_le hij_lt (by omega) hdiff1
    obtain ⟨R₂, hR₂, hu₂R₂, hR₂_only⟩ :=
      hR_witness (Nat.zero_le _) (by omega) (by omega) (by omega) hdiff2
    obtain ⟨w₁⟩ := hR₁.1
    obtain ⟨w₂⟩ := hR₂.1
    have hsup_conn : (R₁ ⊔ R₂).Connected :=
      SimpleGraph.Subgraph.connected_sup (w₁.connected hM).preconnected
        (w₂.connected hM).preconnected (hinterH R₁ hR₁ R₂ hR₂)
    obtain ⟨q, hq_sub⟩ :=
      (SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph (R₁ ⊔ R₂)).mp hsup_conn
        |>.2 (Or.inl hu₁R₁) (Or.inr hu₂R₂)
    let R := q.bypass
    have hR_path : R.IsPath := q.bypass_isPath
    have hR_sub : R.toSubgraph ≤ R₁ ⊔ R₂ := le_trans q.toSubgraph_bypass_le_toSubgraph hq_sub
    have hPR_disj : P.InternallyDisjoint R := by
      rw [SimpleGraph.Walk.internallyDisjoint_def]
      intro z hzP hzR
      have hzSub : z ∈ subSupp i j := hP_supp ▸ List.mem_toFinset.mpr hzP
      have hz_sup : z ∈ (R₁ ⊔ R₂).verts := hR_sub.1 (R.mem_verts_toSubgraph.mpr hzR)
      rcases hz_sup with hzR₁ | hzR₂
      · exact Or.inl (hR₁_only z hzSub hzR₁)
      · exact Or.inr (hR₂_only z hzSub hzR₂)
    have hR_len2 : 2 ≤ R.length := by
      by_contra hlt2
      push Not at hlt2
      have hR_ne0 : R.length ≠ 0 := by
        intro h0
        exact hu₁₂ (SimpleGraph.Walk.eq_of_length_eq_zero h0)
      have hR_len1 : R.length = 1 := by omega
      have hR_adj : R.toSubgraph.Adj u₁ u₂ := by
        have hadj := R.toSubgraph_adj_getVert (i := 0) (by omega)
        rwa [R.getVert_zero, zero_add, ← hR_len1, R.getVert_length] at hadj
      have hsup_adj : (R₁ ⊔ R₂).Adj u₁ u₂ := hR_sub.2 hR_adj
      rcases hsup_adj with hadj1 | hadj2
      · have hu₂R₁ : u₂ ∈ R₁.verts := R₁.edge_vert hadj1.symm
        have hu₂_sub : u₂ ∈ subSupp i j := hP_supp ▸ List.mem_toFinset.mpr P.end_mem_support
        exact hu₁₂ (hR₁_only u₂ hu₂_sub hu₂R₁).symm
      · have hu₁R₂ : u₁ ∈ R₂.verts := R₂.edge_vert hadj2
        have hu₁_sub : u₁ ∈ subSupp i j := hP_supp ▸ List.mem_toFinset.mpr P.start_mem_support
        exact hu₁₂ (hR₂_only u₁ hu₁_sub hu₁R₂)
    have hP_ne_R : P ≠ R := by
      intro hPR
      have hP_len2 : 2 ≤ P.length := hPR ▸ hR_len2
      have hmemP : P.getVert 1 ∈ P.support := P.getVert_mem_support 1
      have hmemR : P.getVert 1 ∈ R.support := hPR ▸ hmemP
      rcases SimpleGraph.Walk.internallyDisjoint_def.mp hPR_disj (P.getVert 1) hmemP hmemR with
        h1 | h2
      · have h0 := hP_path.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) (h1.trans P.getVert_zero.symm)
        omega
      · have hl := hP_path.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by simp) (h2.trans (P.getVert_length).symm)
        omega
    let C₀ := P.append R.reverse
    have hC₀ : C₀.IsCycle := hPR_disj.isCycle_append_reverse hP_path hR_path hP_ne_R
    have hC₀_len : C₀.length = P.length + R.length := by
      simp [C₀, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have hC₀_gt : (S ∩ p.support.toFinset).card < C₀.length := by
      omega
    exact ⟨u₁, C₀, hC₀, lt_of_lt_of_le he_gt (Nat.cast_le.mpr hC₀_gt.le)⟩

end ClaimBase

section ClaimSmall

/-- Any cycle `c` in `H = G - X` of length strictly greater than `4 * n^(2/3)` can be
shortened to a cycle `c'` with `c.length < 2 * c'.length` and `c'.length < c.length`. -/
theorem claim_small {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (hn : 1 ≤ Fintype.card V) {u : ↥((X : Set V)ᶜ)}
    {c : (G.induce (X : Set V)ᶜ).Walk u u} (hc : c.IsCycle)
    (hc_len : (4 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) < (c.length : ℝ)) :
    ∃ (v : ↥((X : Set V)ᶜ)) (c' : (G.induce (X : Set V)ᶜ).Walk v v),
      c'.IsCycle ∧ c.length < 2 * c'.length ∧ c'.length < c.length := by
  classical
  let H := G.induce (X : Set V)ᶜ
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hclen4 : 4 < c.length := by
    have h4 : (4 : ℝ) < (c.length : ℝ) := by linarith
    exact_mod_cast h4
  let k := c.length / 4
  have hk : 1 ≤ k := by omega
  have h4k : 4 * k ≤ c.length := Nat.mul_div_le c.length 4
  have hk_gt : (n : ℝ) ^ (2 / 3 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have hlt4 : c.length < 4 * (k + 1) := by omega
    have hlt4r : (c.length : ℝ) < (4 : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hlt4
    linarith
  obtain ⟨P₁, P₃, hP₁, hP₃, hdisj, hcard₁, hcard₃, hdist⟩ :=
    IsCycle.exists_separated_subpaths hc hk h4k
  obtain ⟨t, a, b, T, ha, hb, hT_path, _, _, hT_disj, _, hstrict⟩ :=
    claim_sep hM hinter hmax hX P₁ P₃ hdisj
  have hmin : min P₁.card P₃.card = k + 1 := by omega
  have ht_lt : ((k + 1 : ℕ) : ℝ) < (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    simpa [hmin] using hstrict (by omega)
  have ht_pos : 0 < t := by
    by_contra ht0
    have hteq : t = 0 := by omega
    rw [hteq] at ht_lt
    simp only [Nat.cast_zero, zero_mul] at ht_lt
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hnr13 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hnr23 : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hnr1 : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have ht_gt_n13 : (n : ℝ) ^ (1 / 3 : ℝ) < (t : ℝ) := by
    have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) <
        (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← hnr23]
      exact lt_trans hk_gt ht_lt
    exact (mul_lt_mul_iff_left₀ hnr13).mp hmul
  let suppCard (i : Fin t) : ℕ := (T i).support.toFinset.card
  have hsum_le_n : ∑ i : Fin t, suppCard i ≤ n := by
    have hdisj' : Pairwise fun i j : Fin t =>
        Disjoint (T i).support.toFinset (T j).support.toFinset := fun i j hij => by
      dsimp only
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact List.disjoint_left.mp (hT_disj hij)
        (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
    calc
      ∑ i : Fin t, suppCard i
        = (Finset.univ.biUnion fun i : Fin t => (T i).support.toFinset).card :=
          (Finset.card_biUnion fun i _ j _ hij => hdisj' hij).symm
      _ ≤ Fintype.card ↥((X : Set V)ᶜ) := Finset.card_le_univ _
      _ ≤ Fintype.card V := Fintype.card_subtype_le _
  have hfin_ne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin t)) suppCard hfin_ne
  have hti_le_n : t * suppCard i ≤ n := by
    have hsum : t * suppCard i = ∑ _j : Fin t, suppCard i := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      t * suppCard i = ∑ _j : Fin t, suppCard i := hsum
      _ ≤ ∑ j : Fin t, suppCard j := Finset.sum_le_sum fun j _ => hi_min j (Finset.mem_univ j)
      _ ≤ n := hsum_le_n
  have hsupp_eq : suppCard i = (T i).length + 1 := by
    dsimp [suppCard]
    rw [List.toFinset_card_of_nodup (hT_path i).support_nodup,
      SimpleGraph.Walk.length_support]
  have hTi_lt_k : (T i).length < k := by
    have hprod_le : (((T i).length + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      rw [← hsupp_eq, mul_comm]
      exact_mod_cast hti_le_n
    have hlen_pos : (0 : ℝ) < (((T i).length + 1 : ℕ) : ℝ) := by positivity
    have hprod_lt : (((T i).length + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) <
        (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (((T i).length + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
          < (((T i).length + 1 : ℕ) : ℝ) * (t : ℝ) := mul_lt_mul_of_pos_left ht_gt_n13 hlen_pos
        _ ≤ (n : ℝ) := hprod_le
        _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := hnr1
    have hlen_lt_n23 : (((T i).length + 1 : ℕ) : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) :=
      (mul_lt_mul_iff_left₀ hnr13).mp hprod_lt
    have hlen_lt_k1 : (T i).length + 1 < k + 1 := by
      exact_mod_cast lt_trans hlen_lt_n23 hk_gt
    omega
  have hTi_lt_dist : (T i).length <
      c.toSubgraph.coe.dist
        ⟨a i, c.mem_verts_toSubgraph.mpr (hP₁ (a i) (ha i))⟩
        ⟨b i, c.mem_verts_toSubgraph.mpr (hP₃ (b i) (hb i))⟩ :=
    lt_of_lt_of_le hTi_lt_k (hdist (a i) (ha i) (b i) (hb i))
  obtain ⟨v, c', hc', -, hc'_low, hc'_high⟩ :=
    short_cycle hc (hP₁ (a i) (ha i)) (hP₃ (b i) (hb i)) (hT_path i) hTi_lt_dist
  exact ⟨v, c', hc', hc'_low, hc'_high⟩

end ClaimSmall

end Papers.arxiv_2305_05045
