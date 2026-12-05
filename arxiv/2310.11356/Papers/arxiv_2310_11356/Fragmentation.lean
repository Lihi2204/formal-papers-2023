module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11356.Defs
public import Papers.arxiv_2310_11356.DualAndNaslund
public import Papers.arxiv_2310_11356.RankBasics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The Fragmentation Technique and Illustrative Examples

This module formalizes Section 2 (the fragmentation technique and its examples) together with
the linear lower bound remark after Question 1.2 from Thomas Karam's *The interplay between
bounded ranks of tensors arising from partitions* (`arXiv:2310.11356`), under standard Lean
axioms:

1. **Slice partition-rank lemmas**: whenever no part of `P` contains `J`, every slice along
   `s \ J` of a `{P}`-rank-`1` tensor has partition rank at most `1`
   (`slice_hasRRankOne_R_pr_of_not_contained`). Applied to `J = J_max(R₁ ∪ R₂)` and tensors of
   `R_minus`-rank `1`, this yields `slice_hasRRankOne_R_pr_of_R_minus_jMax` and
   `mulSplit_slice_hasRRankOne_R_prime`.
2. **Proposition 2.5 (Fragmentation)**: given two equal decompositions along `J = J_max(R₁ ∪ R₂)`
   with jointly linearly independent `A₁, A₂`, `fragmentation_span` constructs a support set `U`
   of size `r₁ + r₂` whose sliced products together with `F₁` span `T` and have `R_prime`-rank at
   most `1`, yielding `hasRRankLe_R_prime_of_fragmentation` and `fragmentation_rank_bound`.
3. **Section 1.2 linear lower bound and Section 2.1 examples**: `naslund_order4_linear_lower_bound`,
   `example1_fragmentation_order3`, `example2_fragmentation_flattenings`,
   `example3_fragmentation_order4`, and `example4_fragmentation_counterexample`.
-/

namespace Papers.arxiv_2310_11356

section SlicePartitionRank

private theorem parts_top_eq_singleton {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  apply Finset.Subset.antisymm (Finpartition.parts_top_subset s)
  rcases (⊤ : Finpartition s).parts_nonempty hs.ne_empty with ⟨J, hJ⟩
  have hJs : J = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hJ)
  exact Finset.singleton_subset_iff.mpr (hJs ▸ hJ)

private theorem extendBipartition_top_top_mem_R_pr {ι : Type*} [DecidableEq ι]
    {s A : Finset ι} (hA : A ⊆ s) (hAne : A.Nonempty) (hAne' : (s \ A).Nonempty) :
    extendBipartition hA (⊤ : Finpartition (s \ A)) (⊤ : Finpartition A) ∈ R_pr s := by
  rw [mem_R_pr, parts_extendBipartition, parts_top_eq_singleton hAne', parts_top_eq_singleton hAne]
  have hne : s \ A ≠ A := by
    intro h
    rcases hAne with ⟨x, hx⟩
    exact (Finset.mem_sdiff.mp (h.symm ▸ hx)).2 hx
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem]
  · simp
  · simpa using hne.symm

public section

/-- If no part of a partition `P` of `s` contains a nonempty subset `J ⊆ s`, then every slice
along `s \ J` of a tensor of `{P}`-rank at most `1` has partition rank at most `1` on `J`. -/
theorem slice_hasRRankOne_R_pr_of_not_contained
    {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*} [CommMonoid F]
    {s J : Finset ι} (hJ : J ⊆ s) (hJne : J.Nonempty)
    {P : Finpartition s} (hP : ∀ K ∈ P.parts, ¬(J ⊆ K))
    {T : Tensor X F s} (hT : HasPartRankOne P T)
    (u : ∀ j : ↥(s \ J), X j) :
    HasRRankOne (R_pr J) (slice hJ T u) := by
  rcases hJne with ⟨j₀, hj₀⟩
  rcases P.exists_mem (hJ hj₀) with ⟨K₀, hK₀, hj₀K₀⟩
  let J₁ : Finset ι := J ∩ K₀
  have hJ₁sub : J₁ ⊆ J := Finset.inter_subset_left
  have hJ₁ne : J₁.Nonempty := ⟨j₀, Finset.mem_inter.mpr ⟨hj₀, hj₀K₀⟩⟩
  have hJ₂ne : (J \ J₁).Nonempty := by
    have hnot : ¬(J ⊆ K₀) := hP K₀ hK₀
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨j₁, hj₁J, hj₁K₀⟩
    exact ⟨j₁, Finset.mem_sdiff.mpr ⟨hj₁J, fun h => hj₁K₀ (Finset.mem_inter.mp h).2⟩⟩
  rw [hasPartRankOne_def] at hT
  rcases hT with ⟨a, ha⟩
  let pK₀ : P.parts := ⟨K₀, hK₀⟩
  let g₁ : Tensor X F J₁ := fun z₁ =>
    a pK₀ (fun j =>
      if hj : j.1 ∈ J then z₁ ⟨j.1, Finset.mem_inter.mpr ⟨hj, j.2⟩⟩
      else u ⟨j.1, Finset.mem_sdiff.mpr ⟨P.subset hK₀ j.2, hj⟩⟩)
  let g₂ : Tensor X F (J \ J₁) := fun z₂ =>
    ∏ K ∈ (Finset.univ.erase pK₀).attach,
      a K.1 (fun j =>
        if hj : j.1 ∈ J then
          z₂ ⟨j.1, Finset.mem_sdiff.mpr ⟨hj, fun hmem =>
            Finset.disjoint_left.mp (P.disjoint K.1.2 hK₀
              (fun heq => (Finset.mem_erase.mp K.2).1 (Subtype.ext heq)))
              j.2 (Finset.mem_inter.mp hmem).2⟩⟩
        else u ⟨j.1, Finset.mem_sdiff.mpr ⟨P.subset K.1.2 j.2, hj⟩⟩)
  have hslice_eq : slice hJ T u = mulSplit hJ₁sub g₂ g₁ := by
    funext z
    rw [slice_apply, ha (glue hJ u z), mulSplit_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pK₀), mul_comm]
    congr 1
    · rw [← Finset.prod_attach (Finset.univ.erase pK₀)]
      refine Finset.prod_congr rfl fun K _ => ?_
      congr 1
      funext j
      by_cases hj : j.1 ∈ J
      · simp [restrict_apply, glue_apply_mem, hj]
      · simp [restrict_apply, glue_apply_notMem, hj]
    · congr 1
      funext j
      by_cases hj : j.1 ∈ J
      · simp [restrict_apply, glue_apply_mem, hj]
      · simp [restrict_apply, glue_apply_notMem, hj]
  rw [hslice_eq, hasRRankOne_def]
  exact ⟨extendBipartition hJ₁sub ⊤ ⊤,
    extendBipartition_top_top_mem_R_pr hJ₁sub hJ₁ne hJ₂ne,
    hasPartRankOne_extendBipartition hJ₁sub (hasPartRankOne_top hJ₂ne g₂)
      (hasPartRankOne_top hJ₁ne g₁)⟩

/-- If `R ⊆ R_union` and `J = jMax R_union`, then every slice along `s \ J` of a tensor of
`R_minus R J`-rank at most `1` has partition rank at most `1` on `J`. -/
theorem slice_hasRRankOne_R_pr_of_R_minus_subset
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} {F : Type*} [CommMonoid F]
    {s : Finset ι} (hs : s.Nonempty)
    {R R_union : Finset (Finpartition s)} (hRsub : R ⊆ R_union) (hRunion : R_union.Nonempty)
    {J : Finset ι} (hJeq : J = jMax R_union hRunion hs) (hJ : J ⊆ s)
    {T : Tensor X F s} (hT : HasRRankOne (R_minus R J) T)
    (u : ∀ j : ↥(s \ J), X j) :
    HasRRankOne (R_pr J) (slice hJ T u) := by
  have hJne : J.Nonempty := by
    have hmem : J ∈ allParts R_union := hJeq ▸ jMax_mem R_union hRunion hs
    rcases mem_allParts.mp hmem with ⟨Q, _, hJQ⟩
    exact Q.nonempty_of_mem_parts hJQ
  rcases (hasRRankOne_def _ _).mp hT with ⟨P, hP, hPT⟩
  rcases mem_R_minus.mp hP with ⟨hPR, hJnot⟩
  have hnot : ∀ K ∈ P.parts, ¬(J ⊆ K) := by
    intro K hKP hJK
    have hJneK : J ≠ K := fun h => hJnot (h ▸ hKP)
    have hlt : subsetKey J < subsetKey K :=
      subsetKey_lt_of_card_lt (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hJK, hJneK⟩))
    have hle : subsetKey K ≤ subsetKey J := by
      rw [hJeq]
      exact subsetKey_le_jMax R_union hRunion hs (mem_allParts.mpr ⟨P, hRsub hPR, hKP⟩)
    exact not_lt_of_ge hle hlt
  exact slice_hasRRankOne_R_pr_of_not_contained hJ hJne hnot hPT u

/-- For `J = jMax (R₁ ∪ R₂)`, every slice along `s \ J` of a tensor of `R_minus R₁ J`-rank at
most `1` has partition rank at most `1` on `J`. -/
theorem slice_hasRRankOne_R_pr_of_R_minus_jMax
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} {F : Type*} [CommMonoid F]
    {s : Finset ι} (hs : s.Nonempty)
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty)
    {J : Finset ι} (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left) hs)
    (hJ : J ⊆ s) {T : Tensor X F s} (hT : HasRRankOne (R_minus R₁ J) T)
    (u : ∀ j : ↥(s \ J), X j) :
    HasRRankOne (R_pr J) (slice hJ T u) :=
  slice_hasRRankOne_R_pr_of_R_minus_subset hs Finset.subset_union_left
    (hR₁.mono Finset.subset_union_left) hJeq hJ hT u

/-- For `J = jMax (R₁ ∪ R₂)` and `R ⊆ R₁ ∪ R₂`, multiplying an `R_comp R₁ J`-rank-`1` tensor on
`s \ J` by any slice along `s \ J` of an `R_minus R J`-rank-`1` tensor produces a tensor of
`R_prime R₁ J hJ`-rank at most `1`. -/
theorem mulSplit_slice_hasRRankOne_R_prime
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} {F : Type*} [CommMonoid F]
    {s : Finset ι} (hs : s.Nonempty)
    {R₁ R₂ R : Finset (Finpartition s)} (hR₁ : R₁.Nonempty) (hRsub : R ⊆ R₁ ∪ R₂)
    {J : Finset ι} (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left) hs)
    (hJ : J ⊆ s) {A : Tensor X F (s \ J)} {F' : Tensor X F s}
    (hA : HasRRankOne (R_comp R₁ J) A) (hF' : HasRRankOne (R_minus R J) F')
    (u : ∀ j : ↥(s \ J), X j) :
    HasRRankOne (R_prime R₁ J hJ) (mulSplit hJ A (slice hJ F' u)) :=
  hasRRankOne_R_prime_of_mulSplit hJ hA
    (slice_hasRRankOne_R_pr_of_R_minus_subset hs hRsub
      (hR₁.mono Finset.subset_union_left) hJeq hJ hF' u)

end

end SlicePartitionRank

section PropositionFragmentation

private theorem frag_rank_arith {r₁ s₁ r₂ s₂ k₁ k₂ : ℕ}
    (hk₁ : r₁ + s₁ ≤ k₁) (hk₂ : r₂ + s₂ ≤ k₂) :
    r₁ * s₁ * (r₁ + r₂) + r₁ * s₂ * (r₁ + r₂) + s₁ ≤ k₁ * ((k₁ + k₂) ^ 2 + 1) := by
  have hr₁ : r₁ ≤ k₁ := by omega
  have hs₁ : s₁ ≤ k₁ := by omega
  have hsum_s : s₁ + s₂ ≤ k₁ + k₂ := by omega
  have hsum_r : r₁ + r₂ ≤ k₁ + k₂ := by omega
  calc
    r₁ * s₁ * (r₁ + r₂) + r₁ * s₂ * (r₁ + r₂) + s₁
        = r₁ * (s₁ + s₂) * (r₁ + r₂) + s₁ := by ring
    _ ≤ k₁ * (k₁ + k₂) * (k₁ + k₂) + k₁ := by
          gcongr
    _ = k₁ * ((k₁ + k₂) ^ 2 + 1) := by ring

public section

/-- Fragmentation (span and explicit rank-bound form): given two decompositions of `T` along
`J = J_max(R₁ ∪ R₂)` whose `s \ J`-factors `A₁, A₂` are jointly linearly independent, there
exists a subset `U` of size `r₁ + r₂` such that all sliced products `A₁ i * (F₁ i')_u`,
`A₁ i * (F₂ i')_u`, and all `F₁ i` have `R_prime R₁ J hJ`-rank at most `1`, span `T`, and give an
`R_prime R₁ J hJ`-rank decomposition of length `r₁ * s₁ * (r₁ + r₂) + r₁ * s₂ * (r₁ + r₂) + s₁`. -/
theorem fragmentation_span
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} [∀ j, Finite (X j)]
    {F : Type*} [Field F] {s : Finset ι} (hs : 2 ≤ s.card)
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty)
    {J : Finset ι}
    (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left)
      (Finset.card_pos.mp (by omega)))
    (hJ : J ⊆ s)
    {r₁ s₁ r₂ s₂ : ℕ}
    (A₁ : Fin r₁ → Tensor X F (s \ J)) (B₁ : Fin r₁ → Tensor X F J)
    (F₁ : Fin s₁ → Tensor X F s)
    (A₂ : Fin r₂ → Tensor X F (s \ J)) (B₂ : Fin r₂ → Tensor X F J)
    (F₂ : Fin s₂ → Tensor X F s)
    (T : Tensor X F s)
    (hT₁ : T = ∑ i, mulSplit hJ (A₁ i) (B₁ i) + ∑ i, F₁ i)
    (hT₂ : T = ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, F₂ i)
    (hIndep : LinearIndependent F (Fin.append A₁ A₂))
    (hA₁ : ∀ i, HasRRankOne (R_comp R₁ J) (A₁ i))
    (hF₁ : ∀ i, HasRRankOne (R_minus R₁ J) (F₁ i))
    (hF₂ : ∀ i, HasRRankOne (R_minus R₂ J) (F₂ i)) :
    ∃ U : Finset (∀ j : ↥(s \ J), X j),
      U.card = r₁ + r₂ ∧
      (∀ i : Fin r₁, ∀ i' : Fin s₁, ∀ u ∈ U,
        HasRRankOne (R_prime R₁ J hJ) (mulSplit hJ (A₁ i) (slice hJ (F₁ i') u))) ∧
      (∀ i : Fin r₁, ∀ i' : Fin s₂, ∀ u ∈ U,
        HasRRankOne (R_prime R₁ J hJ) (mulSplit hJ (A₁ i) (slice hJ (F₂ i') u))) ∧
      (∀ i : Fin s₁, HasRRankOne (R_prime R₁ J hJ) (F₁ i)) ∧
      T ∈ Submodule.span F
        (Set.range (fun p : Fin r₁ × Fin s₁ × U =>
            mulSplit hJ (A₁ p.1) (slice hJ (F₁ p.2.1) p.2.2.1)) ∪
          Set.range (fun p : Fin r₁ × Fin s₂ × U =>
            mulSplit hJ (A₁ p.1) (slice hJ (F₂ p.2.1) p.2.2.1)) ∪
          Set.range F₁) ∧
      HasRRankLe (R_prime R₁ J hJ)
        (r₁ * s₁ * (r₁ + r₂) + r₁ * s₂ * (r₁ + r₂) + s₁) T := by
  classical
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_dual_family_supported (X := ∀ j : ↥(s \ J), X j) (Fin.append A₁ A₂) hIndep with
    ⟨U, Astar, hUcard, hsupp, hdual⟩
  let aStar₁ : Fin r₁ → Tensor X F (s \ J) := fun i => Astar (Fin.castAdd r₂ i)
  have hB₁_eq : ∀ (i : Fin r₁) (z : ∀ j : J, X j),
      B₁ i z =
        (∑ i' : Fin s₂, ∑ u : U, aStar₁ i u.1 * slice hJ (F₂ i') u.1 z) -
        (∑ i' : Fin s₁, ∑ u : U, aStar₁ i u.1 * slice hJ (F₁ i') u.1 z) := by
    intro i z
    have hsum_supp : ∀ (G : Tensor X F s),
        (∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * G (glue hJ y z)) =
          ∑ u : U, aStar₁ i u.1 * slice hJ G u.1 z := by
      intro G
      calc
        ∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * G (glue hJ y z)
            = ∑ y ∈ U, aStar₁ i y * G (glue hJ y z) := by
              refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
              intro y _ hy
              simp [aStar₁, hsupp (Fin.castAdd r₂ i) y hy]
        _ = ∑ u : U, aStar₁ i u.1 * slice hJ G u.1 z := by
              simp_rw [slice_apply]
              exact (Finset.sum_coe_sort U _).symm
    have hlhs :
        (∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * T (glue hJ y z)) =
          B₁ i z + ∑ i' : Fin s₁, ∑ u : U, aStar₁ i u.1 * slice hJ (F₁ i') u.1 z := by
      calc
        ∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * T (glue hJ y z)
            = (∑ y, aStar₁ i y * (∑ j : Fin r₁, mulSplit hJ (A₁ j) (B₁ j) (glue hJ y z))) +
              (∑ y, aStar₁ i y * (∑ i' : Fin s₁, F₁ i' (glue hJ y z))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hT₁, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, mul_add]
        _ = (∑ j : Fin r₁, (∑ y, aStar₁ i y * A₁ j y) * B₁ j z) +
            (∑ i' : Fin s₁, ∑ y, aStar₁ i y * F₁ i' (glue hJ y z)) := by
              congr 1
              · calc
                  ∑ y, aStar₁ i y * (∑ j : Fin r₁, mulSplit hJ (A₁ j) (B₁ j) (glue hJ y z))
                      = ∑ y, ∑ j : Fin r₁, (aStar₁ i y * A₁ j y) * B₁ j z := by
                        refine Finset.sum_congr rfl fun y _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [mulSplit_glue, mul_assoc]
                  _ = ∑ j : Fin r₁, ∑ y, (aStar₁ i y * A₁ j y) * B₁ j z := Finset.sum_comm
                  _ = ∑ j : Fin r₁, (∑ y, aStar₁ i y * A₁ j y) * B₁ j z := by
                        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
              · calc
                  ∑ y, aStar₁ i y * (∑ i' : Fin s₁, F₁ i' (glue hJ y z))
                      = ∑ y, ∑ i' : Fin s₁, aStar₁ i y * F₁ i' (glue hJ y z) := by
                        refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
                  _ = ∑ i' : Fin s₁, ∑ y, aStar₁ i y * F₁ i' (glue hJ y z) := Finset.sum_comm
        _ = B₁ i z + ∑ i' : Fin s₁, ∑ u : U, aStar₁ i u.1 * slice hJ (F₁ i') u.1 z := by
              congr 1
              · have hdiag : ∀ j : Fin r₁,
                    (∑ y : ∀ k : ↥(s \ J), X k, aStar₁ i y * A₁ j y) =
                      if i = j then 1 else 0 := by
                  intro j
                  have hd := hdual (Fin.castAdd r₂ i) (Fin.castAdd r₂ j)
                  have hApp : Fin.append A₁ A₂ (Fin.castAdd r₂ j) = A₁ j := Fin.append_left A₁ A₂ j
                  rw [hApp] at hd
                  simpa [aStar₁] using hd
                simp [hdiag]
              · refine Finset.sum_congr rfl fun i' _ => hsum_supp (F₁ i')
    have hrhs :
        (∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * T (glue hJ y z)) =
          ∑ i' : Fin s₂, ∑ u : U, aStar₁ i u.1 * slice hJ (F₂ i') u.1 z := by
      calc
        ∑ y : ∀ j : ↥(s \ J), X j, aStar₁ i y * T (glue hJ y z)
            = (∑ y, aStar₁ i y * (∑ j : Fin r₂, mulSplit hJ (A₂ j) (B₂ j) (glue hJ y z))) +
              (∑ y, aStar₁ i y * (∑ i' : Fin s₂, F₂ i' (glue hJ y z))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hT₂, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, mul_add]
        _ = (∑ j : Fin r₂, (∑ y, aStar₁ i y * A₂ j y) * B₂ j z) +
            (∑ i' : Fin s₂, ∑ y, aStar₁ i y * F₂ i' (glue hJ y z)) := by
              congr 1
              · calc
                  ∑ y, aStar₁ i y * (∑ j : Fin r₂, mulSplit hJ (A₂ j) (B₂ j) (glue hJ y z))
                      = ∑ y, ∑ j : Fin r₂, (aStar₁ i y * A₂ j y) * B₂ j z := by
                        refine Finset.sum_congr rfl fun y _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [mulSplit_glue, mul_assoc]
                  _ = ∑ j : Fin r₂, ∑ y, (aStar₁ i y * A₂ j y) * B₂ j z := Finset.sum_comm
                  _ = ∑ j : Fin r₂, (∑ y, aStar₁ i y * A₂ j y) * B₂ j z := by
                        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
              · calc
                  ∑ y, aStar₁ i y * (∑ i' : Fin s₂, F₂ i' (glue hJ y z))
                      = ∑ y, ∑ i' : Fin s₂, aStar₁ i y * F₂ i' (glue hJ y z) := by
                        refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
                  _ = ∑ i' : Fin s₂, ∑ y, aStar₁ i y * F₂ i' (glue hJ y z) := Finset.sum_comm
        _ = 0 + ∑ i' : Fin s₂, ∑ u : U, aStar₁ i u.1 * slice hJ (F₂ i') u.1 z := by
              congr 1
              · refine Finset.sum_eq_zero fun j _ => ?_
                have hd := hdual (Fin.castAdd r₂ i) (Fin.natAdd r₁ j)
                have hne : Fin.castAdd r₂ i ≠ Fin.natAdd r₁ j := by
                  intro h
                  have hval := congrArg Fin.val h
                  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
                  omega
                have hApp : Fin.append A₁ A₂ (Fin.natAdd r₁ j) = A₂ j := Fin.append_right A₁ A₂ j
                rw [hApp] at hd
                have h0 : ∑ y : ∀ k : ↥(s \ J), X k, aStar₁ i y * A₂ j y = 0 := by
                  simpa [aStar₁, hne] using hd
                rw [h0, zero_mul]
              · refine Finset.sum_congr rfl fun i' _ => hsum_supp (F₂ i')
        _ = ∑ i' : Fin s₂, ∑ u : U, aStar₁ i u.1 * slice hJ (F₂ i') u.1 z := zero_add _
    exact eq_sub_of_add_eq (hlhs.symm.trans hrhs)
  let g₁₁ : Fin r₁ × Fin s₁ × U → Tensor X F s :=
    fun p => (-aStar₁ p.1 p.2.2.1) • mulSplit hJ (A₁ p.1) (slice hJ (F₁ p.2.1) p.2.2.1)
  let g₁₂ : Fin r₁ × Fin s₂ × U → Tensor X F s :=
    fun p => (aStar₁ p.1 p.2.2.1) • mulSplit hJ (A₁ p.1) (slice hJ (F₂ p.2.1) p.2.2.1)
  have hT_decomp : T = (∑ p, g₁₁ p) + (∑ p, g₁₂ p) + ∑ i', F₁ i' := by
    funext x
    rw [hT₁]
    simp only [Pi.add_apply, Finset.sum_apply, mulSplit_apply, g₁₁, g₁₂, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hfirst :
        (∑ i : Fin r₁, A₁ i (restrict Finset.sdiff_subset x) * B₁ i (restrict hJ x)) =
          (∑ i : Fin r₁, ∑ i' : Fin s₁, ∑ u : U,
              -aStar₁ i u.1 *
                (A₁ i (restrict Finset.sdiff_subset x) *
                  slice hJ (F₁ i') u.1 (restrict hJ x))) +
          (∑ i : Fin r₁, ∑ i' : Fin s₂, ∑ u : U,
              aStar₁ i u.1 *
                (A₁ i (restrict Finset.sdiff_subset x) *
                  slice hJ (F₂ i') u.1 (restrict hJ x))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB₁_eq i (restrict hJ x), mul_sub, sub_eq_neg_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      · refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    rw [hfirst]
  have hR11 : ∀ i : Fin r₁, ∀ i' : Fin s₁, ∀ u ∈ U,
      HasRRankOne (R_prime R₁ J hJ) (mulSplit hJ (A₁ i) (slice hJ (F₁ i') u)) :=
    fun i i' u _ =>
      mulSplit_slice_hasRRankOne_R_prime hsne hR₁ Finset.subset_union_left hJeq hJ (hA₁ i)
        (hF₁ i') u
  have hR12 : ∀ i : Fin r₁, ∀ i' : Fin s₂, ∀ u ∈ U,
      HasRRankOne (R_prime R₁ J hJ) (mulSplit hJ (A₁ i) (slice hJ (F₂ i') u)) :=
    fun i i' u _ =>
      mulSplit_slice_hasRRankOne_R_prime hsne hR₁ Finset.subset_union_right hJeq hJ (hA₁ i)
        (hF₂ i') u
  have hRF₁ : ∀ i : Fin s₁, HasRRankOne (R_prime R₁ J hJ) (F₁ i) :=
    fun i =>
      hasRRankOne_mono (familyRefines_of_subset fun _ hP => (mem_R_prime hJ).mpr (Or.inl hP))
        (hF₁ i)
  refine ⟨U, hUcard, hR11, hR12, hRF₁, ?_, ?_⟩
  · rw [hT_decomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Or.inl (Or.inl ⟨p, rfl⟩))
    · refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Or.inl (Or.inr ⟨p, rfl⟩))
    · refine Submodule.sum_mem _ fun i' _ => ?_
      exact Submodule.subset_span (Or.inr ⟨i', rfl⟩)
  · have h11 : HasRRankLe (R_prime R₁ J hJ) (r₁ * s₁ * (r₁ + r₂)) (∑ p, g₁₁ p) := by
      have hcard : (Finset.univ : Finset (Fin r₁ × Fin s₁ × U)).card = r₁ * s₁ * (r₁ + r₂) := by
        simp [Fintype.card_prod, Fintype.card_coe, hUcard, mul_assoc]
      rw [← hcard]
      exact hasRRankLe_sum Finset.univ g₁₁ fun p _ =>
        hasRRankOne_smul hsne _ (hR11 p.1 p.2.1 p.2.2.1 p.2.2.2)
    have h12 : HasRRankLe (R_prime R₁ J hJ) (r₁ * s₂ * (r₁ + r₂)) (∑ p, g₁₂ p) := by
      have hcard : (Finset.univ : Finset (Fin r₁ × Fin s₂ × U)).card = r₁ * s₂ * (r₁ + r₂) := by
        simp [Fintype.card_prod, Fintype.card_coe, hUcard, mul_assoc]
      rw [← hcard]
      exact hasRRankLe_sum Finset.univ g₁₂ fun p _ =>
        hasRRankOne_smul hsne _ (hR12 p.1 p.2.1 p.2.2.1 p.2.2.2)
    have hF1sum : HasRRankLe (R_prime R₁ J hJ) s₁ (∑ i', F₁ i') :=
      (hasRRankLe_def _ _ _).mpr ⟨F₁, hRF₁, rfl⟩
    rw [hT_decomp]
    exact hasRRankLe_add (hasRRankLe_add h11 h12) hF1sum

/-- Quantitative fragmentation decomposition bound: under the hypotheses of `fragmentation_span`
with `R₁ ∪ R₂ ≠ R_tr s`, `r₁ + s₁ ≤ k₁`, and `r₂ + s₂ ≤ k₂`, the tensor `T` satisfies
`HasRRankLe (R_prime R₁ J hJ) (k₁ * ((k₁ + k₂) ^ 2 + 1)) T`. -/
theorem hasRRankLe_R_prime_of_fragmentation
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} [∀ j, Finite (X j)]
    {F : Type*} [Field F] {s : Finset ι} (hs : 2 ≤ s.card)
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty)
    (hRne : R₁ ∪ R₂ ≠ R_tr s)
    {J : Finset ι}
    (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left)
      (Finset.card_pos.mp (by omega)))
    (hJ : J ⊆ s)
    {r₁ s₁ r₂ s₂ k₁ k₂ : ℕ}
    (A₁ : Fin r₁ → Tensor X F (s \ J)) (B₁ : Fin r₁ → Tensor X F J)
    (F₁ : Fin s₁ → Tensor X F s)
    (A₂ : Fin r₂ → Tensor X F (s \ J)) (B₂ : Fin r₂ → Tensor X F J)
    (F₂ : Fin s₂ → Tensor X F s)
    (T : Tensor X F s)
    (hT₁ : T = ∑ i, mulSplit hJ (A₁ i) (B₁ i) + ∑ i, F₁ i)
    (hT₂ : T = ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, F₂ i)
    (hIndep : LinearIndependent F (Fin.append A₁ A₂))
    (hA₁ : ∀ i, HasRRankOne (R_comp R₁ J) (A₁ i))
    (hF₁ : ∀ i, HasRRankOne (R_minus R₁ J) (F₁ i))
    (hF₂ : ∀ i, HasRRankOne (R_minus R₂ J) (F₂ i))
    (hk₁ : r₁ + s₁ ≤ k₁) (hk₂ : r₂ + s₂ ≤ k₂) :
    HasRRankLe (R_prime R₁ J hJ) (k₁ * ((k₁ + k₂) ^ 2 + 1)) T := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hJ2 : 2 ≤ J.card := by
    rw [hJeq]
    exact jMax_card_ge_two_of_ne_R_tr (hR₁.mono Finset.subset_union_left) hsne hRne
  rcases fragmentation_span hs hR₁ hJeq hJ A₁ B₁ F₁ A₂ B₂ F₂ T
      hT₁ hT₂ hIndep hA₁ hF₁ hF₂ with
    ⟨_, _, _, _, _, _, hrank⟩
  exact hasRRankLe_mono_rank hsne (R_prime_nonempty hJ hJ2 hR₁)
    (frag_rank_arith hk₁ hk₂) hrank

/-- Quantitative fragmentation rank bound: under the hypotheses of `fragmentation_span` with
`r₁ + s₁ ≤ k₁` and `r₂ + s₂ ≤ k₂`, the `R_prime R₁ J hJ`-rank of `T` is at most
`k₁ * ((k₁ + k₂) ^ 2 + 1)`. -/
theorem fragmentation_rank_bound
    {ι : Type*} [LinearOrder ι] {X : ι → Type*} [∀ j, Finite (X j)]
    {F : Type*} [Field F] {s : Finset ι} (hs : 2 ≤ s.card)
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty)
    {J : Finset ι}
    (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left)
      (Finset.card_pos.mp (by omega)))
    (hJ : J ⊆ s)
    {r₁ s₁ r₂ s₂ k₁ k₂ : ℕ}
    (A₁ : Fin r₁ → Tensor X F (s \ J)) (B₁ : Fin r₁ → Tensor X F J)
    (F₁ : Fin s₁ → Tensor X F s)
    (A₂ : Fin r₂ → Tensor X F (s \ J)) (B₂ : Fin r₂ → Tensor X F J)
    (F₂ : Fin s₂ → Tensor X F s)
    (T : Tensor X F s)
    (hT₁ : T = ∑ i, mulSplit hJ (A₁ i) (B₁ i) + ∑ i, F₁ i)
    (hT₂ : T = ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, F₂ i)
    (hIndep : LinearIndependent F (Fin.append A₁ A₂))
    (hA₁ : ∀ i, HasRRankOne (R_comp R₁ J) (A₁ i))
    (hF₁ : ∀ i, HasRRankOne (R_minus R₁ J) (F₁ i))
    (hF₂ : ∀ i, HasRRankOne (R_minus R₂ J) (F₂ i))
    (hk₁ : r₁ + s₁ ≤ k₁) (hk₂ : r₂ + s₂ ≤ k₂) :
    rRank (R_prime R₁ J hJ) T ≤ k₁ * ((k₁ + k₂) ^ 2 + 1) := by
  rcases fragmentation_span hs hR₁ hJeq hJ A₁ B₁ F₁ A₂ B₂ F₂ T
      hT₁ hT₂ hIndep hA₁ hF₁ hF₂ with
    ⟨_, _, _, _, _, _, hrank⟩
  exact (rRank_le_of_hasRRankLe hrank).trans (frag_rank_arith hk₁ hk₂)

end

end PropositionFragmentation

section ExamplesAndLowerBound

private theorem hasPartRankOne_bot {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {F : Type*} [CommMonoid F] {s : Finset ι} (g : ∀ j : s, X j → F) :
    HasPartRankOne (⊥ : Finpartition s) (fun x => ∏ j : s, g j (x j)) := by
  rw [hasPartRankOne_def]
  have hmem : ∀ J : (⊥ : Finpartition s).parts, ∃ j : s, J.1 = {j.1} := by
    intro J
    have hJ : J.1 ∈ s.map ⟨singleton, Finset.singleton_injective⟩ := by
      rw [← Finpartition.parts_bot]
      exact J.2
    rcases Finset.mem_map.mp hJ with ⟨a, ha, hEq⟩
    exact ⟨⟨a, ha⟩, hEq.symm⟩
  choose φ hφ using hmem
  let a : ∀ J : (⊥ : Finpartition s).parts, Tensor X F J.1 := fun J z =>
    g (φ J) (z ⟨(φ J).1, by rw [hφ J]; exact Finset.mem_singleton_self _⟩)
  refine ⟨a, fun x => ?_⟩
  symm
  refine Finset.prod_bij (fun J _ => φ J) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro J₁ _ J₂ _ hEq
    apply Subtype.ext
    rw [hφ J₁, hφ J₂, hEq]
  · intro j _
    have hj_mem : ({j.1} : Finset ι) ∈ (⊥ : Finpartition s).parts := by
      rw [Finpartition.parts_bot, Finset.mem_map]
      exact ⟨j.1, j.2, rfl⟩
    refine ⟨⟨{j.1}, hj_mem⟩, Finset.mem_univ _, ?_⟩
    have hsing : ({j.1} : Finset ι) = {(φ ⟨{j.1}, hj_mem⟩).1} := hφ ⟨{j.1}, hj_mem⟩
    exact Subtype.ext (Finset.singleton_injective hsing).symm
  · intro J _
    simp [a, restrict_apply]

private theorem slice_sum {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {F : Type*} [AddCommMonoid F] {s J : Finset ι} (hJ : J ⊆ s)
    {κ : Type*} (u : Finset κ) (f : κ → Tensor X F s) (y : ∀ j : ↥(s \ J), X j) :
    slice hJ (∑ i ∈ u, f i) y = ∑ i ∈ u, slice hJ (f i) y := by
  funext z
  simp [slice_apply, Finset.sum_apply]

public section

/-- The bipartition `{{0, 1}, {2, 3}}` of `Finset.univ : Finset (Fin 4)`. -/
def part01_23 : Finpartition (Finset.univ : Finset (Fin 4)) :=
  extendBipartition (Finset.subset_univ ({2, 3} : Finset (Fin 4))) ⊤ ⊤

/-- The bipartition `{{0, 2}, {1, 3}}` of `Finset.univ : Finset (Fin 4)`. -/
def part02_13 : Finpartition (Finset.univ : Finset (Fin 4)) :=
  extendBipartition (Finset.subset_univ ({1, 3} : Finset (Fin 4))) ⊤ ⊤

/-- The bipartition `{{0}, {1, 2, 3}}` of `Finset.univ : Finset (Fin 4)`. -/
def part0_123 : Finpartition (Finset.univ : Finset (Fin 4)) :=
  extendBipartition (Finset.subset_univ ({1, 2, 3} : Finset (Fin 4))) ⊤ ⊤

@[simp]
theorem parts_part01_23 :
    part01_23.parts = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  rw [part01_23, parts_extendBipartition, parts_top_eq_singleton (by decide),
    parts_top_eq_singleton (by decide)]
  decide

@[simp]
theorem parts_part02_13 :
    part02_13.parts = ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
  rw [part02_13, parts_extendBipartition, parts_top_eq_singleton (by decide),
    parts_top_eq_singleton (by decide)]
  decide

@[simp]
theorem parts_part0_123 :
    part0_123.parts = ({{0}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  rw [part0_123, parts_extendBipartition, parts_top_eq_singleton (by decide),
    parts_top_eq_singleton (by decide)]
  decide

/-- The order-4 tensor `T(x₀, x₁, x₂, x₃) = 1_{x₀ = x₃} · 1_{x₁ = x₂}` from Naslund's
order-4 rank question. -/
def naslundOrder4Tensor (F : Type*) [Zero F] [One F] [Mul F] (n : ℕ) :
    Tensor (fun _ : Fin 4 => Fin n) F Finset.univ :=
  fun x =>
    (if x ⟨0, Finset.mem_univ _⟩ = x ⟨3, Finset.mem_univ _⟩ then (1 : F) else 0) *
    (if x ⟨1, Finset.mem_univ _⟩ = x ⟨2, Finset.mem_univ _⟩ then (1 : F) else 0)

@[simp]
theorem naslundOrder4Tensor_apply (F : Type*) [Zero F] [One F] [Mul F] (n : ℕ)
    (x : ∀ _ : (Finset.univ : Finset (Fin 4)), Fin n) :
    naslundOrder4Tensor F n x =
      (if x ⟨0, Finset.mem_univ _⟩ = x ⟨3, Finset.mem_univ _⟩ then (1 : F) else 0) *
      (if x ⟨1, Finset.mem_univ _⟩ = x ⟨2, Finset.mem_univ _⟩ then (1 : F) else 0) := by rfl

/-- Linear lower bound for Naslund's order-4 tensor: for `R = {{{0,1},{2,3}}, {{0,2},{1,3}}}`
and `T(x) = 1_{x₀ = x₃} · 1_{x₁ = x₂}` on `(Fin n)^4`, we have `n ≤ rRank R T`. -/
theorem naslund_order4_linear_lower_bound {F : Type*} [Field F] (n : ℕ) :
    n ≤ rRank ({part01_23, part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
      (naslundOrder4Tensor F n) := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  let R : Finset (Finpartition (Finset.univ : Finset (Fin 4))) := {part01_23, part02_13}
  let J : Finset (Fin 4) := {1, 2}
  have hJ : J ⊆ Finset.univ := Finset.subset_univ J
  have hJne : J.Nonempty := by decide
  have hJ2 : 2 ≤ J.card := by decide
  let a₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let u : ∀ j : ↥((Finset.univ : Finset (Fin 4)) \ J), (fun _ : Fin 4 => Fin n) j := fun _ => a₀
  have hsliceT : slice hJ (naslundOrder4Tensor F n) u = deltaId F (α := Fin n) J := by
    funext z
    rw [slice_apply, naslundOrder4Tensor_apply, deltaId_apply]
    have h0 : (0 : Fin 4) ∉ J := by decide
    have h3 : (3 : Fin 4) ∉ J := by decide
    have h1 : (1 : Fin 4) ∈ J := by decide
    have h2 : (2 : Fin 4) ∈ J := by decide
    rw [glue_apply_notMem (X := fun _ => Fin n) hJ u z ⟨0, Finset.mem_univ _⟩ h0,
      glue_apply_notMem (X := fun _ => Fin n) hJ u z ⟨3, Finset.mem_univ _⟩ h3,
      glue_apply_mem (X := fun _ => Fin n) hJ u z ⟨1, Finset.mem_univ _⟩ h1,
      glue_apply_mem (X := fun _ => Fin n) hJ u z ⟨2, Finset.mem_univ _⟩ h2]
    simp only [u, ↓reduceIte, one_mul]
    have hiff : (z ⟨1, h1⟩ = z ⟨2, h2⟩) ↔ ∀ i j : J, z i = z j := by
      constructor
      · intro h i j
        have hi : i = ⟨1, h1⟩ ∨ i = ⟨2, h2⟩ := by
          rcases Finset.mem_insert.mp i.2 with h1' | h2'
          · exact Or.inl (Subtype.ext h1')
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2'))
        have hj : j = ⟨1, h1⟩ ∨ j = ⟨2, h2⟩ := by
          rcases Finset.mem_insert.mp j.2 with h1' | h2'
          · exact Or.inl (Subtype.ext h1')
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2'))
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | rfl | exact h | exact h.symm
      · intro hall; exact hall ⟨1, h1⟩ ⟨2, h2⟩
    by_cases h12 : z ⟨1, h1⟩ = z ⟨2, h2⟩
    · rw [ite_eq_left_iff.mpr fun h => absurd h12 h,
        ite_eq_left_iff.mpr fun h => absurd (hiff.mp h12) h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h12,
        ite_eq_right_iff.mpr fun h => absurd (hiff.mpr h) h12]
  have hdecomp : HasRRankLe R (rRank R (naslundOrder4Tensor F n)) (naslundOrder4Tensor F n) :=
    hasRRankLe_rRank Finset.univ_nonempty (Finset.insert_nonempty _ _) _
  rcases (hasRRankLe_def _ _ _).mp hdecomp with ⟨f, hf, hsum⟩
  have hnot : ∀ P ∈ R, ∀ K ∈ P.parts, ¬(J ⊆ K) := by
    intro P hP K hKP
    rcases Finset.mem_insert.mp hP with rfl | hP2
    · rw [parts_part01_23] at hKP
      rcases Finset.mem_insert.mp hKP with rfl | hK2
      · decide
      · rw [Finset.mem_singleton.mp hK2]; decide
    · rw [Finset.mem_singleton.mp hP2, parts_part02_13] at hKP
      rcases Finset.mem_insert.mp hKP with rfl | hK2
      · decide
      · rw [Finset.mem_singleton.mp hK2]; decide
  have hslice_le : HasRRankLe (R_pr J) (rRank R (naslundOrder4Tensor F n))
      (deltaId F (α := Fin n) J) := by
    rw [hasRRankLe_def]
    refine ⟨fun i => slice hJ (f i) u, fun i => ?_, ?_⟩
    · rcases (hasRRankOne_def _ _).mp (hf i) with ⟨P, hPR, hPf⟩
      exact slice_hasRRankOne_R_pr_of_not_contained hJ hJne (hnot P hPR) hPf u
    · exact hsliceT.symm.trans
        ((congrArg (fun S => slice hJ S u) hsum).trans (slice_sum hJ Finset.univ f u))
  simpa using hasRRankLe_R_pr_deltaId_ge (F := F) hJ2 hslice_le

/-- Order-3 fragmentation example: if `T(x, y, z) = ∑ i, a i x * b i y z = ∑ j, c j y * d j x z`
with `a` linearly independent, then the tensor rank of `T` is at most `r * s`. -/
theorem example1_fragmentation_order3
    {X : Fin 3 → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F] {r s : ℕ}
    (a : Fin r → X 0 → F) (b : Fin r → X 1 → X 2 → F)
    (c : Fin s → X 1 → F) (d : Fin s → X 0 → X 2 → F)
    (T : Tensor X F Finset.univ)
    (hT₁ : ∀ x, T x = ∑ i : Fin r,
      a i (x ⟨0, Finset.mem_univ _⟩) *
        b i (x ⟨1, Finset.mem_univ _⟩) (x ⟨2, Finset.mem_univ _⟩))
    (hT₂ : ∀ x, T x = ∑ j : Fin s,
      c j (x ⟨1, Finset.mem_univ _⟩) *
        d j (x ⟨0, Finset.mem_univ _⟩) (x ⟨2, Finset.mem_univ _⟩))
    (ha : LinearIndependent F a) :
    tensorRank T ≤ r * s := by
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  rcases exists_dual_family_supported a ha with ⟨_, aStar, _, _, hdual⟩
  let mk3 : X 0 → X 1 → X 2 → (∀ k : (Finset.univ : Finset (Fin 3)), X k) :=
    fun x₀ x₁ x₂ k =>
      match k.1 with
      | ⟨0, _⟩ => x₀
      | ⟨1, _⟩ => x₁
      | ⟨2, _⟩ => x₂
  let e : Fin r → Fin s → X 2 → F := fun i j x₂ => ∑ x₀ : X 0, aStar i x₀ * d j x₀ x₂
  have hb_eq : ∀ (i : Fin r) (x₁ : X 1) (x₂ : X 2),
      b i x₁ x₂ = ∑ j : Fin s, c j x₁ * e i j x₂ := by
    intro i x₁ x₂
    have hlhs : ∑ x₀ : X 0, aStar i x₀ * T (mk3 x₀ x₁ x₂) = b i x₁ x₂ := by
      calc
        ∑ x₀ : X 0, aStar i x₀ * T (mk3 x₀ x₁ x₂)
            = ∑ x₀ : X 0, ∑ i' : Fin r, (aStar i x₀ * a i' x₀) * b i' x₁ x₂ := by
              refine Finset.sum_congr rfl fun x₀ _ => ?_
              rw [hT₁ (mk3 x₀ x₁ x₂), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => by
                simp only [mk3, mul_assoc]
        _ = ∑ i' : Fin r, (∑ x₀ : X 0, aStar i x₀ * a i' x₀) * b i' x₁ x₂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
        _ = b i x₁ x₂ := by
              simp [hdual]
    have hrhs : ∑ x₀ : X 0, aStar i x₀ * T (mk3 x₀ x₁ x₂) = ∑ j : Fin s, c j x₁ * e i j x₂ := by
      calc
        ∑ x₀ : X 0, aStar i x₀ * T (mk3 x₀ x₁ x₂)
            = ∑ x₀ : X 0, ∑ j : Fin s, c j x₁ * (aStar i x₀ * d j x₀ x₂) := by
              refine Finset.sum_congr rfl fun x₀ _ => ?_
              rw [hT₂ (mk3 x₀ x₁ x₂), Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                simp only [mk3]; ring
        _ = ∑ j : Fin s, ∑ x₀ : X 0, c j x₁ * (aStar i x₀ * d j x₀ x₂) := Finset.sum_comm
        _ = ∑ j : Fin s, c j x₁ * e i j x₂ := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    exact hlhs.symm.trans hrhs
  let g : Fin r × Fin s → ∀ k : (Finset.univ : Finset (Fin 3)), X k → F := fun p k =>
    match k with
    | ⟨⟨0, _⟩, _⟩ => a p.1
    | ⟨⟨1, _⟩, _⟩ => c p.2
    | ⟨⟨2, _⟩, _⟩ => e p.1 p.2
  let term : Fin r × Fin s → Tensor X F Finset.univ := fun p x =>
    ∏ k : (Finset.univ : Finset (Fin 3)), g p k (x k)
  have hT_eq : T = ∑ p : Fin r × Fin s, term p := by
    funext x
    rw [hT₁ x, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_eq i (x ⟨1, Finset.mem_univ _⟩) (x ⟨2, Finset.mem_univ _⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have huniv : (Finset.univ : Finset (Finset.univ : Finset (Fin 3))) =
        {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
  rw [tensorRank_def]
  have hle : HasRRankLe (R_tr (Finset.univ : Finset (Fin 3))) (r * s) T := by
    have hcard : (Finset.univ : Finset (Fin r × Fin s)).card = r * s := by
      simp [Fintype.card_prod]
    rw [← hcard, hT_eq]
    refine hasRRankLe_sum Finset.univ term fun p _ => ?_
    exact (hasRRankOne_def _ _).mpr ⟨⊥, mem_R_tr.mpr rfl, hasPartRankOne_bot (g p)⟩
  exact rRank_le_of_hasRRankLe hle

/-- Flattening-rank fragmentation example: if an order-`|s|` tensor `T` has `j`-flattening rank
at most `k j` for every coordinate `j ∈ s.erase j₀` (for some `j₀ ∈ s`), then its tensor rank is
at most `∏ j ∈ s.erase j₀, k j`. -/
theorem example2_fragmentation_flattenings
    {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, Finite (X j)]
    {F : Type*} [Field F] {s : Finset ι} {j₀ : ι} (hj₀ : j₀ ∈ s) (hs : 2 ≤ s.card)
    (k : ι → ℕ) (T : Tensor X F s)
    (hflat : ∀ j ∈ s.erase j₀, flatteningRank j T ≤ k j) :
    tensorRank T ≤ ∏ j ∈ s.erase j₀, k j := by
  classical
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hmem_sdiff_of_flat : ∀ {j₁ : ι} (hj₁ : j₁ ∈ s.erase j₀) {P : Finpartition s},
      P ∈ R_flat s j₁ → s \ {j₁} ∈ P.parts := by
    intro j₁ hj₁ P hP
    rcases mem_R_flat.mp hP with ⟨hcard, hsing⟩
    have herase : (P.parts.erase {j₁}).card = 1 := by
      rw [Finset.card_erase_of_mem hsing, hcard]
    rcases Finset.card_eq_one.mp herase with ⟨K, hKeq⟩
    have hKmem : K ∈ P.parts :=
      Finset.mem_of_mem_erase (hKeq ▸ Finset.mem_singleton_self K)
    have hKne : K ≠ {j₁} := fun h =>
      Finset.notMem_erase {j₁} P.parts (hKeq ▸ h ▸ Finset.mem_singleton_self K)
    have hparts : P.parts = {{j₁}, K} := by
      rw [← Finset.insert_erase hsing, hKeq]
    have hunion : {j₁} ∪ K = s := by
      have hsup := P.sup_parts
      rw [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
      exact hsup
    have hdisj : Disjoint {j₁} K := P.disjoint hsing hKmem hKne.symm
    have hK_sdiff : K = s \ {j₁} := by
      ext x
      rw [← hunion, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inr hx, Finset.disjoint_right.mp hdisj hx⟩
      · rintro ⟨hx | hx, hnot⟩
        · exact absurd hx hnot
        · exact hx
    exact hK_sdiff ▸ hKmem
  have hind : ∀ (t : Finset ι) (ht : t ⊆ s.erase j₀),
      ∃ (m : ℕ) (a : Fin m → ∀ j : t, X j → F) (b : Fin m → Tensor X F (s \ t)),
        m ≤ ∏ j ∈ t, k j ∧
        ∀ x, T x = ∑ i : Fin m,
          (∏ j : t, a i j (x ⟨j.1, Finset.mem_of_mem_erase (ht j.2)⟩)) *
          b i (restrict Finset.sdiff_subset x) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun _ j => (Finset.notMem_empty j.1 j.2).elim,
        fun _ y => T (fun j => y ⟨j.1, by simp [j.2]⟩), by simp, fun x => ?_⟩
      simp [restrict_apply]
    | insert j₁ t hj₁t ih =>
      intro hsub
      have hj₁_er : j₁ ∈ s.erase j₀ := hsub (Finset.mem_insert_self j₁ t)
      have hj₁s : j₁ ∈ s := Finset.mem_of_mem_erase hj₁_er
      have hj₁ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁_er).1
      have ht_sub : t ⊆ s.erase j₀ :=
        (Finset.subset_insert j₁ t).trans hsub
      rcases ih ht_sub with ⟨m, a, b, hm_le, hT_ih⟩
      let J : Finset ι := s \ {j₁}
      have hJs : J ⊆ s := Finset.sdiff_subset
      have hflat_ne : (R_flat s j₁).Nonempty := by
        have hJne : J.Nonempty :=
          ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀, fun h => hj₁ne (Finset.mem_singleton.mp h).symm⟩⟩
        have hsdiffJ : s \ J = {j₁} := by
          ext x
          simp only [J, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨hxs, hnot⟩; by_contra hne; exact hnot ⟨hxs, hne⟩
          · rintro rfl; exact ⟨hj₁s, fun h => h.2 rfl⟩
        let P₀ : Finpartition s := extendBipartition hJs ⊤ ⊤
        refine ⟨P₀, mem_R_flat.mpr ⟨?_, ?_⟩⟩
        · have hmem : P₀ ∈ R_pr s :=
            extendBipartition_top_top_mem_R_pr hJs hJne (hsdiffJ ▸ Finset.singleton_nonempty j₁)
          exact mem_R_pr.mp hmem
        · rw [mem_parts_extendBipartition,
            parts_top_eq_singleton (hsdiffJ ▸ Finset.singleton_nonempty j₁), hsdiffJ]
          exact Or.inl (Finset.mem_singleton_self {j₁})
      have hflat_le : HasRRankLe (R_flat s j₁) (k j₁) T :=
        (rRank_le_iff hsne hflat_ne).mp ((flatteningRank_def j₁ T) ▸ hflat j₁ hj₁_er)
      rcases exists_split_decomp hJs hflat_le with
        ⟨r, s', A, B, F_, hrs', hli, _, hF_, hT_split⟩
      have hs'0 : s' = 0 := by
        by_contra hne
        let i₀ : Fin s' := ⟨0, Nat.pos_of_ne_zero hne⟩
        rcases (hasRRankOne_def _ _).mp (hF_ i₀) with ⟨P, hP, _⟩
        rcases mem_R_minus.mp hP with ⟨hPflat, hJnot⟩
        exact hJnot (hmem_sdiff_of_flat hj₁_er hPflat)
      have hT_flat : T = ∑ i : Fin r, mulSplit hJs (A i) (B i) := by
        subst hs'0
        simpa using hT_split
      rcases exists_dual_family_supported (X := ∀ j : ↥(s \ J), X j) A hli with
        ⟨_, Astar, _, _, hdual⟩
      have hsdiffJ : s \ J = {j₁} := by
        ext x
        simp only [J, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxs, hnot⟩; by_contra hne; exact hnot ⟨hxs, hne⟩
        · rintro rfl; exact ⟨hj₁s, fun h => h.2 rfl⟩
      have hB_eq : ∀ (i : Fin r) (y : ∀ l : J, X l),
          B i y = ∑ p : Fin m,
            (∏ j : t, a p j (y ⟨j.1, Finset.mem_sdiff.mpr
              ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩)) *
            (∑ w : ∀ l : ↥(s \ J), X l,
              Astar i w * b p (restrict Finset.sdiff_subset (glue hJs w y))) := by
        intro i y
        have hlhs : (∑ w : ∀ l : ↥(s \ J), X l, Astar i w * T (glue hJs w y)) = B i y := by
          calc
            ∑ w, Astar i w * T (glue hJs w y)
                = ∑ w, ∑ i' : Fin r, (Astar i w * A i' w) * B i' y := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [hT_flat, Finset.sum_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i' _ => by rw [mulSplit_glue, mul_assoc]
            _ = ∑ i' : Fin r, (∑ w, Astar i w * A i' w) * B i' y := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
            _ = B i y := by simp [hdual]
        have hrhs : (∑ w : ∀ l : ↥(s \ J), X l, Astar i w * T (glue hJs w y)) =
            ∑ p : Fin m,
              (∏ j : t, a p j (y ⟨j.1, Finset.mem_sdiff.mpr
                ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                  fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩)) *
              (∑ w : ∀ l : ↥(s \ J), X l,
                Astar i w * b p (restrict Finset.sdiff_subset (glue hJs w y))) := by
          calc
            ∑ w, Astar i w * T (glue hJs w y)
                = ∑ w, ∑ p : Fin m,
                    (∏ j : t, a p j (y ⟨j.1, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                        fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩)) *
                    (Astar i w * b p (restrict Finset.sdiff_subset (glue hJs w y))) := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [hT_ih (glue hJs w y), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  have hprod_eq :
                      (∏ j : t, a p j (glue hJs w y ⟨j.1, Finset.mem_of_mem_erase (ht_sub j.2)⟩)) =
                        ∏ j : t, a p j (y ⟨j.1, Finset.mem_sdiff.mpr
                          ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                            fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩) := by
                    refine Finset.prod_congr rfl fun j _ => ?_
                    have hjJ : j.1 ∈ J := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                        fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩
                    rw [glue_apply_mem hJs w y _ hjJ]
                  rw [hprod_eq]
                  ring
            _ = ∑ p : Fin m, ∑ w,
                    (∏ j : t, a p j (y ⟨j.1, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                        fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩)) *
                    (Astar i w * b p (restrict Finset.sdiff_subset (glue hJs w y))) :=
                  Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        exact hlhs.symm.trans hrhs
      let eProd : Fin (r * m) ≃ Fin r × Fin m := finProdFinEquiv.symm
      let a' : Fin (r * m) → ∀ j : ↥(insert j₁ t), X j → F := fun idx j v =>
        if hj : j.1 = j₁ then
          A (eProd idx).1 (fun l =>
            have hl : l.1 = j₁ := Finset.mem_singleton.mp (hsdiffJ ▸ l.2)
            cast (by rw [hl, hj]) v)
        else
          a (eProd idx).2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩ v
      let b' : Fin (r * m) → Tensor X F (s \ insert j₁ t) := fun idx z =>
        ∑ w : ∀ l : ↥(s \ J), X l,
          Astar (eProd idx).1 w *
            b (eProd idx).2 (fun l =>
              if hl : l.1 = j₁ then w ⟨l.1, hsdiffJ ▸ Finset.mem_singleton.mpr hl⟩
              else z ⟨l.1, Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp l.2).1, fun hmem =>
                  (Finset.mem_sdiff.mp l.2).2 ((Finset.mem_insert.mp hmem).resolve_left hl)⟩⟩)
      refine ⟨r * m, a', b', ?_, fun x => ?_⟩
      · rw [Finset.prod_insert hj₁t]
        exact Nat.mul_le_mul (by omega) hm_le
      · rw [hT_flat, Finset.sum_apply]
        have hstep :
            (∑ i : Fin r, mulSplit hJs (A i) (B i) x) =
              ∑ p : Fin r × Fin m,
                (∏ j : ↥(insert j₁ t),
                  a' (eProd.symm p) j (x ⟨j.1, Finset.mem_of_mem_erase (hsub j.2)⟩)) *
                b' (eProd.symm p) (restrict Finset.sdiff_subset x) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mulSplit_apply, hB_eq i (restrict hJs x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hprod_ins :
              (∏ j : ↥(insert j₁ t),
                a' (eProd.symm (i, p)) j (x ⟨j.1, Finset.mem_of_mem_erase (hsub j.2)⟩)) =
                A i (restrict Finset.sdiff_subset x) *
                  ∏ j : t, a p j (restrict hJs x ⟨j.1, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_of_mem_erase (ht_sub j.2),
                      fun h => hj₁t ((Finset.mem_singleton.mp h) ▸ j.2)⟩⟩) := by
            let j₁_sub : ↥(insert j₁ t) := ⟨j₁, Finset.mem_insert_self j₁ t⟩
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁_sub)]
            congr 1
            · simp only [a', j₁_sub, ↓reduceDIte, Equiv.apply_symm_apply]
              congr 1
              funext l
              have hl : l.1 = j₁ := Finset.mem_singleton.mp (hsdiffJ ▸ l.2)
              cases l with
              | mk lval hlmem =>
                dsimp only at hl ⊢
                subst hl
                simp [restrict_apply]
            · refine Finset.prod_bij
                (fun j hj => (⟨j.1, (Finset.mem_insert.mp j.2).resolve_left
                  (fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h))⟩ : t))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : t → ι) h))
                ?_ ?_
              · intro j _
                have hjne : j.1 ≠ j₁ := fun h => hj₁t (h ▸ j.2)
                exact ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
                  Finset.mem_erase.mpr ⟨fun h => hjne (congrArg Subtype.val h), Finset.mem_univ _⟩,
                  Subtype.ext rfl⟩
              · intro j hj
                have hjne : j.1 ≠ j₁ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                simp [a', hjne, restrict_apply]
          have hb'_eq :
              b' (eProd.symm (i, p)) (restrict Finset.sdiff_subset x) =
                ∑ w : ∀ l : ↥(s \ J), X l,
                  Astar i w * b p (restrict Finset.sdiff_subset (glue hJs w (restrict hJs x))) := by
            simp only [b', Equiv.apply_symm_apply]
            refine Finset.sum_congr rfl fun w _ => ?_
            congr 2
            funext l
            by_cases hl : l.1 = j₁
            · have hlnotJ : l.1 ∉ J := fun hJmem =>
                (Finset.mem_sdiff.mp hJmem).2 (Finset.mem_singleton.mpr hl)
              simp only [hl, ↓reduceDIte, restrict_apply]
              rw [glue_apply_notMem hJs w (restrict hJs x)
                ⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩ hlnotJ]
            · have hlJ : l.1 ∈ J := Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp l.2).1, fun h => hl (Finset.mem_singleton.mp h)⟩
              simp [hl, restrict_apply, glue_apply_mem, hlJ]
          rw [hprod_ins, hb'_eq, mul_assoc]
        rw [hstep]
        exact (Fintype.sum_equiv eProd _ _ fun idx => by simp).symm
  rcases hind (s.erase j₀) Finset.Subset.rfl with ⟨m, a, b, hm_le, hT_eq⟩
  have hsdiff_er : s \ s.erase j₀ = {j₀} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hxs, hnot⟩; by_contra hne; exact hnot ⟨hne, hxs⟩
    · rintro rfl; exact ⟨hj₀, fun h => h.1 rfl⟩
  let g : Fin m → ∀ j : s, X j → F := fun i j v =>
    if hj : j.1 = j₀ then
      b i (fun l =>
        have hl : l.1 = j₀ := Finset.mem_singleton.mp (hsdiff_er ▸ l.2)
        cast (by rw [hl, hj]) v)
    else
      a i ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩ v
  have hT_bot : T = ∑ i : Fin m, fun x => ∏ j : s, g i j (x j) := by
    funext x
    rw [hT_eq x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    let j₀_sub : s := ⟨j₀, hj₀⟩
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀_sub)]
    congr 1
    · refine Finset.prod_bij
        (fun j _ => (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : s))
        (fun j _ => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : s → ι) h))
        ?_ ?_
      · intro j hj
        have hjne : j.1 ≠ j₀ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
        exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hjne, j.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro j _
        have hjne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
        simp [g, hjne]
    · simp only [g, j₀_sub, ↓reduceDIte]
      congr 1
      funext l
      have hl : l.1 = j₀ := Finset.mem_singleton.mp (hsdiff_er ▸ l.2)
      cases l with
      | mk lval hlmem =>
        dsimp only at hl ⊢
        subst hl
        simp [restrict_apply]
  rw [tensorRank_def]
  have hle : HasRRankLe (R_tr s) m T := by
    rw [hasRRankLe_def]
    exact ⟨fun i x => ∏ j : s, g i j (x j),
      fun i => (hasRRankOne_def _ _).mpr ⟨⊥, mem_R_tr.mpr rfl, hasPartRankOne_bot (g i)⟩, hT_bot⟩
  exact (rRank_le_of_hasRRankLe hle).trans hm_le

/-- Eliminate linear dependencies from `b` while preserving linear independence of `a` and the
bilinear sum `∑ i, a i p * b i q`. -/
private theorem reduce_second_preserving_first_li {F α β : Type*} [Field F] :
    ∀ {r : ℕ} (a : Fin r → α → F) (b : Fin r → β → F),
      LinearIndependent F a →
      ∃ (r' : ℕ) (a' : Fin r' → α → F) (b' : Fin r' → β → F),
        r' ≤ r ∧ LinearIndependent F a' ∧ LinearIndependent F b' ∧
        ∀ p q, (∑ i : Fin r, a i p * b i q) = ∑ i : Fin r', a' i p * b' i q := by
  intro r
  induction r with
  | zero =>
    intro a b ha
    exact ⟨0, a, b, le_rfl, ha, linearIndependent_empty_type, fun _ _ => rfl⟩
  | succ m ih =>
    intro a b ha
    by_cases hb : LinearIndependent F b
    · exact ⟨m + 1, a, b, le_rfl, ha, hb, fun _ _ => rfl⟩
    · rw [Fintype.not_linearIndependent_iff] at hb
      rcases hb with ⟨c, hsum, i₀, hc₀⟩
      have hbi₀ : b i₀ =
          ∑ k : Fin m, (-(c i₀)⁻¹ * c (i₀.succAbove k)) • b (i₀.succAbove k) := by
        have hsplit : c i₀ • b i₀ + ∑ k : Fin m, c (i₀.succAbove k) • b (i₀.succAbove k) = 0 := by
          rwa [← Fin.sum_univ_succAbove (fun i => c i • b i) i₀]
        have h1 : c i₀ • b i₀ = -(∑ k : Fin m, c (i₀.succAbove k) • b (i₀.succAbove k)) :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg ((c i₀)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_neg, ← neg_smul, Finset.smul_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      let lam : Fin m → F := fun k => -(c i₀)⁻¹ * c (i₀.succAbove k)
      let a₁ : Fin m → α → F := fun k => a (i₀.succAbove k) + lam k • a i₀
      let b₁ : Fin m → β → F := fun k => b (i₀.succAbove k)
      have ha₁ : LinearIndependent F a₁ := by
        rw [Fintype.linearIndependent_iff]
        intro w hw
        let v : Fin (m + 1) → F := fun i =>
          if i = i₀ then ∑ k : Fin m, w k * lam k
          else ∑ k : Fin m, if i₀.succAbove k = i then w k else 0
        have hv0 : v i₀ = ∑ k : Fin m, w k * lam k := by simp [v]
        have hv_succ : ∀ k : Fin m, v (i₀.succAbove k) = w k := by
          intro k
          have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
          simp only [v, hne, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'
            have hne' : i₀.succAbove k' ≠ i₀.succAbove k :=
              Fin.succAbove_right_injective.ne hk'
            simp [hne']
          · intro hk; exact absurd (Finset.mem_univ k) hk
        have hvsum : ∑ i : Fin (m + 1), v i • a i = 0 := by
          rw [Fin.sum_univ_succAbove (fun i => v i • a i) i₀, hv0]
          simp_rw [hv_succ]
          calc
            (∑ k : Fin m, w k * lam k) • a i₀ + ∑ k : Fin m, w k • a (i₀.succAbove k)
                = ∑ k : Fin m, w k • (a (i₀.succAbove k) + lam k • a i₀) := by
                  rw [Finset.sum_smul, add_comm, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [smul_add, smul_smul]
            _ = ∑ k : Fin m, w k • a₁ k := rfl
            _ = 0 := hw
        have hv_zero := Fintype.linearIndependent_iff.mp ha v hvsum
        intro k
        simpa [hv_succ k] using hv_zero (i₀.succAbove k)
      have hsum_step : ∀ p q,
          (∑ i : Fin (m + 1), a i p * b i q) = ∑ k : Fin m, a₁ k p * b₁ k q := by
        intro p q
        rw [Fin.sum_univ_succAbove (fun i => a i p * b i q) i₀, hbi₀, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, a₁, b₁, Pi.add_apply]
        rw [Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rcases ih a₁ b₁ ha₁ with ⟨r', a', b', hr', ha', hb', hsum'⟩
      exact ⟨r', a', b', hr'.trans (Nat.le_succ m), ha', hb',
        fun p q => (hsum_step p q).trans (hsum' p q)⟩

private theorem example3_fragmentation_order4_aux
    {X : Fin 4 → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F] {r s : ℕ}
    (a : Fin r → X 0 × X 1 → F) (b : Fin r → X 2 × X 3 → F)
    (c : Fin s → X 1 × X 2 → F) (d : Fin s → X 0 × X 3 → F)
    (T : Tensor X F Finset.univ)
    (hT₁ : ∀ x, T x = ∑ i : Fin r,
      a i (x ⟨0, Finset.mem_univ _⟩, x ⟨1, Finset.mem_univ _⟩) *
        b i (x ⟨2, Finset.mem_univ _⟩, x ⟨3, Finset.mem_univ _⟩))
    (hT₂ : ∀ x, T x = ∑ j : Fin s,
      c j (x ⟨1, Finset.mem_univ _⟩, x ⟨2, Finset.mem_univ _⟩) *
        d j (x ⟨0, Finset.mem_univ _⟩, x ⟨3, Finset.mem_univ _⟩))
    (ha : LinearIndependent F a) (hb : LinearIndependent F b) :
    tensorRank T ≤ r ^ 2 * s ^ 2 := by
  classical
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  rcases exists_dual_family_supported a ha with ⟨U, aStar, hUcard, hUsupp, haDual⟩
  rcases exists_dual_family_supported b hb with ⟨V, bStar, hVcard, hVsupp, hbDual⟩
  let mk4 : X 0 → X 1 → X 2 → X 3 → (∀ k : (Finset.univ : Finset (Fin 4)), X k) :=
    fun x₀ x₁ x₂ x₃ k =>
      match k.1 with
      | ⟨0, _⟩ => x₀
      | ⟨1, _⟩ => x₁
      | ⟨2, _⟩ => x₂
      | ⟨3, _⟩ => x₃
  have hb_eq : ∀ (i : Fin r) (x₂ : X 2) (x₃ : X 3),
      b i (x₂, x₃) =
        ∑ j : Fin s, ∑ u : U, aStar i u.1 * c j (u.1.2, x₂) * d j (u.1.1, x₃) := by
    intro i x₂ x₃
    have hlhs : ∑ p : X 0 × X 1, aStar i p * T (mk4 p.1 p.2 x₂ x₃) = b i (x₂, x₃) := by
      calc
        ∑ p : X 0 × X 1, aStar i p * T (mk4 p.1 p.2 x₂ x₃)
            = ∑ p : X 0 × X 1, ∑ i' : Fin r, (aStar i p * a i' p) * b i' (x₂, x₃) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hT₁ (mk4 p.1 p.2 x₂ x₃), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => by simp only [mk4, mul_assoc]
        _ = ∑ i' : Fin r, (∑ p : X 0 × X 1, aStar i p * a i' p) * b i' (x₂, x₃) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
        _ = b i (x₂, x₃) := by simp [haDual]
    have hrhs : ∑ p : X 0 × X 1, aStar i p * T (mk4 p.1 p.2 x₂ x₃) =
        ∑ j : Fin s, ∑ u : U, aStar i u.1 * c j (u.1.2, x₂) * d j (u.1.1, x₃) := by
      calc
        ∑ p : X 0 × X 1, aStar i p * T (mk4 p.1 p.2 x₂ x₃)
            = ∑ p : X 0 × X 1, ∑ j : Fin s, aStar i p * c j (p.2, x₂) * d j (p.1, x₃) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hT₂ (mk4 p.1 p.2 x₂ x₃), Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by simp only [mk4, mul_assoc]
        _ = ∑ j : Fin s, ∑ p : X 0 × X 1, aStar i p * c j (p.2, x₂) * d j (p.1, x₃) :=
              Finset.sum_comm
        _ = ∑ j : Fin s, ∑ p ∈ U, aStar i p * c j (p.2, x₂) * d j (p.1, x₃) := by
              refine Finset.sum_congr rfl fun j _ =>
                (Finset.sum_subset (Finset.subset_univ U) fun p _ hp => by
                  simp [hUsupp i p hp]).symm
        _ = ∑ j : Fin s, ∑ u : U, aStar i u.1 * c j (u.1.2, x₂) * d j (u.1.1, x₃) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_coe_sort U _).symm
    exact hlhs.symm.trans hrhs
  have ha_eq : ∀ (i : Fin r) (x₀ : X 0) (x₁ : X 1),
      a i (x₀, x₁) =
        ∑ j : Fin s, ∑ v : V, bStar i v.1 * c j (x₁, v.1.1) * d j (x₀, v.1.2) := by
    intro i x₀ x₁
    have hlhs : ∑ q : X 2 × X 3, bStar i q * T (mk4 x₀ x₁ q.1 q.2) = a i (x₀, x₁) := by
      calc
        ∑ q : X 2 × X 3, bStar i q * T (mk4 x₀ x₁ q.1 q.2)
            = ∑ q : X 2 × X 3, ∑ i' : Fin r, (bStar i q * b i' q) * a i' (x₀, x₁) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hT₁ (mk4 x₀ x₁ q.1 q.2), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => by simp only [mk4]; ring
        _ = ∑ i' : Fin r, (∑ q : X 2 × X 3, bStar i q * b i' q) * a i' (x₀, x₁) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
        _ = a i (x₀, x₁) := by simp [hbDual]
    have hrhs : ∑ q : X 2 × X 3, bStar i q * T (mk4 x₀ x₁ q.1 q.2) =
        ∑ j : Fin s, ∑ v : V, bStar i v.1 * c j (x₁, v.1.1) * d j (x₀, v.1.2) := by
      calc
        ∑ q : X 2 × X 3, bStar i q * T (mk4 x₀ x₁ q.1 q.2)
            = ∑ q : X 2 × X 3, ∑ j : Fin s, bStar i q * c j (x₁, q.1) * d j (x₀, q.2) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hT₂ (mk4 x₀ x₁ q.1 q.2), Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by simp only [mk4, mul_assoc]
        _ = ∑ j : Fin s, ∑ q : X 2 × X 3, bStar i q * c j (x₁, q.1) * d j (x₀, q.2) :=
              Finset.sum_comm
        _ = ∑ j : Fin s, ∑ q ∈ V, bStar i q * c j (x₁, q.1) * d j (x₀, q.2) := by
              refine Finset.sum_congr rfl fun j _ =>
                (Finset.sum_subset (Finset.subset_univ V) fun q _ hq => by
                  simp [hVsupp i q hq]).symm
        _ = ∑ j : Fin s, ∑ v : V, bStar i v.1 * c j (x₁, v.1.1) * d j (x₀, v.1.2) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_coe_sort V _).symm
    exact hlhs.symm.trans hrhs
  let coeff : U → V → F := fun u v => ∑ i : Fin r, aStar i u.1 * bStar i v.1
  let g4 : U × V × Fin s × Fin s → ∀ k : (Finset.univ : Finset (Fin 4)), X k → F := fun p k =>
    match k with
    | ⟨⟨0, _⟩, _⟩ => fun x₀ => d p.2.2.1 (x₀, p.2.1.1.2)
    | ⟨⟨1, _⟩, _⟩ => fun x₁ => c p.2.2.1 (x₁, p.2.1.1.1)
    | ⟨⟨2, _⟩, _⟩ => fun x₂ => c p.2.2.2 (p.1.1.2, x₂)
    | ⟨⟨3, _⟩, _⟩ => fun x₃ => d p.2.2.2 (p.1.1.1, x₃)
  let prod4 : U × V × Fin s × Fin s → Tensor X F Finset.univ := fun p x =>
    ∏ k : (Finset.univ : Finset (Fin 4)), g4 p k (x k)
  let term : U × V × Fin s × Fin s → Tensor X F Finset.univ :=
    fun p => coeff p.1 p.2.1 • prod4 p
  have hprod4_eval : ∀ (p : U × V × Fin s × Fin s)
      (x : ∀ _ : (Finset.univ : Finset (Fin 4)), X _),
      prod4 p x =
        d p.2.2.1 (x ⟨0, Finset.mem_univ _⟩, p.2.1.1.2) *
        c p.2.2.1 (x ⟨1, Finset.mem_univ _⟩, p.2.1.1.1) *
        c p.2.2.2 (p.1.1.2, x ⟨2, Finset.mem_univ _⟩) *
        d p.2.2.2 (p.1.1.1, x ⟨3, Finset.mem_univ _⟩) := by
    intro p x
    dsimp only [prod4]
    have huniv : (Finset.univ : Finset (Finset.univ : Finset (Fin 4))) =
        {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩,
          ⟨2, Finset.mem_univ _⟩, ⟨3, Finset.mem_univ _⟩} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [g4]
    ring
  have hT_eq : T = ∑ p : U × V × Fin s × Fin s, term p := by
    funext x
    let x₀ := x ⟨0, Finset.mem_univ _⟩
    let x₁ := x ⟨1, Finset.mem_univ _⟩
    let x₂ := x ⟨2, Finset.mem_univ _⟩
    let x₃ := x ⟨3, Finset.mem_univ _⟩
    rw [hT₁ x, Finset.sum_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, term, Pi.smul_apply, smul_eq_mul, hprod4_eval]
    let ePerm : (Fin r × Fin s × V × Fin s × U) ≃ (U × V × Fin s × Fin s × Fin r) :=
      { toFun := fun q => (q.2.2.2.2, q.2.2.1, q.2.1, q.2.2.2.1, q.1)
        invFun := fun q => (q.2.2.2.2, q.2.2.1, q.2.1, q.2.2.2.1, q.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      ∑ i : Fin r, a i (x₀, x₁) * b i (x₂, x₃)
          = ∑ i : Fin r,
              (∑ j₁ : Fin s, ∑ v : V, bStar i v.1 * c j₁ (x₁, v.1.1) * d j₁ (x₀, v.1.2)) *
              (∑ j₂ : Fin s, ∑ u : U, aStar i u.1 * c j₂ (u.1.2, x₂) * d j₂ (u.1.1, x₃)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [ha_eq i x₀ x₁, hb_eq i x₂ x₃]
      _ = ∑ i : Fin r, ∑ j₁ : Fin s, ∑ v : V, ∑ j₂ : Fin s, ∑ u : U,
            (aStar i u.1 * bStar i v.1) *
              (d j₁ (x₀, v.1.2) * c j₁ (x₁, v.1.1) * c j₂ (u.1.2, x₂) * d j₂ (u.1.1, x₃)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ q : Fin r × Fin s × V × Fin s × U,
            (aStar q.1 q.2.2.2.2.1 * bStar q.1 q.2.2.1.1) *
              (d q.2.1 (x₀, q.2.2.1.1.2) * c q.2.1 (x₁, q.2.2.1.1.1) *
                c q.2.2.2.1 (q.2.2.2.2.1.2, x₂) * d q.2.2.2.1 (q.2.2.2.2.1.1, x₃)) := by
            simp_rw [Fintype.sum_prod_type]
      _ = ∑ q : U × V × Fin s × Fin s × Fin r,
            (aStar q.2.2.2.2 q.1.1 * bStar q.2.2.2.2 q.2.1.1) *
              (d q.2.2.1 (x₀, q.2.1.1.2) * c q.2.2.1 (x₁, q.2.1.1.1) *
                c q.2.2.2.1 (q.1.1.2, x₂) * d q.2.2.2.1 (q.1.1.1, x₃)) :=
            Fintype.sum_equiv ePerm _ _ fun _ => rfl
      _ = ∑ u : U, ∑ v : V, ∑ j₁ : Fin s, ∑ j₂ : Fin s, ∑ i : Fin r,
            (aStar i u.1 * bStar i v.1) *
              (d j₁ (x₀, v.1.2) * c j₁ (x₁, v.1.1) * c j₂ (u.1.2, x₂) * d j₂ (u.1.1, x₃)) := by
            simp_rw [Fintype.sum_prod_type]
      _ = ∑ u : U, ∑ v : V, ∑ j₁ : Fin s, ∑ j₂ : Fin s,
            coeff u v *
              (d j₁ (x₀, v.1.2) * c j₁ (x₁, v.1.1) * c j₂ (u.1.2, x₂) * d j₂ (u.1.1, x₃)) := by
            refine Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun j₁ _ =>
                  Finset.sum_congr rfl fun j₂ _ => (Finset.sum_mul _ _ _).symm
  rw [tensorRank_def]
  have hle : HasRRankLe (R_tr (Finset.univ : Finset (Fin 4))) (r ^ 2 * s ^ 2) T := by
    have hcard : (Finset.univ : Finset (U × V × Fin s × Fin s)).card = r ^ 2 * s ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_coe, hUcard, hVcard]
      ring
    rw [← hcard, hT_eq]
    refine hasRRankLe_sum Finset.univ term fun p _ => ?_
    exact hasRRankOne_smul Finset.univ_nonempty (coeff p.1 p.2.1)
      ((hasRRankOne_def _ _).mpr ⟨⊥, mem_R_tr.mpr rfl, hasPartRankOne_bot (g4 p)⟩)
  exact rRank_le_of_hasRRankLe hle

/-- Order-4 fragmentation example (`arXiv:2310.11356`, Example 2.3): if
`T(x, y, z, w) = ∑ i, a i (x, y) * b i (z, w) = ∑ j, c j (y, z) * d j (x, w)` with `a` linearly
independent, then the tensor rank of `T` is at most `r ^ 2 * s ^ 2`. -/
theorem example3_fragmentation_order4
    {X : Fin 4 → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F] {r s : ℕ}
    (a : Fin r → X 0 × X 1 → F) (b : Fin r → X 2 × X 3 → F)
    (c : Fin s → X 1 × X 2 → F) (d : Fin s → X 0 × X 3 → F)
    (T : Tensor X F Finset.univ)
    (hT₁ : ∀ x, T x = ∑ i : Fin r,
      a i (x ⟨0, Finset.mem_univ _⟩, x ⟨1, Finset.mem_univ _⟩) *
        b i (x ⟨2, Finset.mem_univ _⟩, x ⟨3, Finset.mem_univ _⟩))
    (hT₂ : ∀ x, T x = ∑ j : Fin s,
      c j (x ⟨1, Finset.mem_univ _⟩, x ⟨2, Finset.mem_univ _⟩) *
        d j (x ⟨0, Finset.mem_univ _⟩, x ⟨3, Finset.mem_univ _⟩))
    (ha : LinearIndependent F a) :
    tensorRank T ≤ r ^ 2 * s ^ 2 := by
  rcases reduce_second_preserving_first_li a b ha with ⟨r', a', b', hr', ha', hb', hsum⟩
  have hT₁' : ∀ x, T x = ∑ i : Fin r',
      a' i (x ⟨0, Finset.mem_univ _⟩, x ⟨1, Finset.mem_univ _⟩) *
        b' i (x ⟨2, Finset.mem_univ _⟩, x ⟨3, Finset.mem_univ _⟩) := fun x =>
    (hT₁ x).trans (hsum _ _)
  have hle := example3_fragmentation_order4_aux a' b' c d T hT₁' hT₂ ha' hb'
  exact hle.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr' 2))

/-- The order-4 counterexample tensor `T(x₀, x₁, x₂, x₃) = 1_{x₂ = x₃}` for non-maximal
fragmentation. -/
def example4Tensor (F : Type*) [Zero F] [One F] (n : ℕ) :
    Tensor (fun _ : Fin 4 => Fin n) F Finset.univ :=
  fun x => if x ⟨2, Finset.mem_univ _⟩ = x ⟨3, Finset.mem_univ _⟩ then (1 : F) else 0

@[simp]
theorem example4Tensor_apply (F : Type*) [Zero F] [One F] (n : ℕ)
    (x : ∀ _ : (Finset.univ : Finset (Fin 4)), Fin n) :
    example4Tensor F n x =
      if x ⟨2, Finset.mem_univ _⟩ = x ⟨3, Finset.mem_univ _⟩ then (1 : F) else 0 := by rfl

/-- Counterexample showing why `J` must be chosen maximal in fragmentation: the tensor
`T(x₀, x₁, x₂, x₃) = 1_{x₂ = x₃}` on `(Fin n)^4` has `{{{0,1},{2,3}}}`-rank at most `1` and
`{{{0},{1,2,3}}}`-rank at most `1`, yet its tensor rank is at least `n`. -/
theorem example4_fragmentation_counterexample {F : Type*} [Field F] (n : ℕ) :
    rRank ({part01_23} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
        (example4Tensor F n) ≤ 1 ∧
      rRank ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
        (example4Tensor F n) ≤ 1 ∧
      n ≤ tensorRank (example4Tensor F n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply rRank_le_one_of_hasRRankOne
    rw [hasRRankOne_def]
    refine ⟨part01_23, Finset.mem_singleton_self _, ?_⟩
    have h23 : ({2, 3} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hEq : example4Tensor F n =
        mulSplit h23 (fun _ => (1 : F))
          (fun z => if z ⟨2, by decide⟩ = z ⟨3, by decide⟩ then (1 : F) else 0) := by
      funext x
      simp [example4Tensor_apply, mulSplit_apply, restrict_apply]
    rw [hEq, part01_23]
    exact hasPartRankOne_extendBipartition h23 (hasPartRankOne_top (by decide) _)
      (hasPartRankOne_top (by decide) _)
  · apply rRank_le_one_of_hasRRankOne
    rw [hasRRankOne_def]
    refine ⟨part0_123, Finset.mem_singleton_self _, ?_⟩
    have h123 : ({1, 2, 3} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hEq : example4Tensor F n =
        mulSplit h123 (fun _ => (1 : F))
          (fun z => if z ⟨2, by decide⟩ = z ⟨3, by decide⟩ then (1 : F) else 0) := by
      funext x
      simp [example4Tensor_apply, mulSplit_apply, restrict_apply]
    rw [hEq, part0_123]
    exact hasPartRankOne_extendBipartition h123 (hasPartRankOne_top (by decide) _)
      (hasPartRankOne_top (by decide) _)
  · by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    let J : Finset (Fin 4) := {2, 3}
    have hJ : J ⊆ Finset.univ := Finset.subset_univ J
    have hJne : J.Nonempty := by decide
    have hJ2 : 2 ≤ J.card := by decide
    let a₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let u : ∀ j : ↥((Finset.univ : Finset (Fin 4)) \ J), (fun _ : Fin 4 => Fin n) j := fun _ => a₀
    have hsliceT : slice hJ (example4Tensor F n) u = deltaId F (α := Fin n) J := by
      funext z
      rw [slice_apply, example4Tensor_apply, deltaId_apply]
      have h2 : (2 : Fin 4) ∈ J := by decide
      have h3 : (3 : Fin 4) ∈ J := by decide
      rw [glue_apply_mem (X := fun _ => Fin n) hJ u z ⟨2, Finset.mem_univ _⟩ h2,
        glue_apply_mem (X := fun _ => Fin n) hJ u z ⟨3, Finset.mem_univ _⟩ h3]
      have hiff : (z ⟨2, h2⟩ = z ⟨3, h3⟩) ↔ ∀ i j : J, z i = z j := by
        constructor
        · intro h i j
          have hi : i = ⟨2, h2⟩ ∨ i = ⟨3, h3⟩ := by
            rcases Finset.mem_insert.mp i.2 with h2' | h3'
            · exact Or.inl (Subtype.ext h2')
            · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h3'))
          have hj : j = ⟨2, h2⟩ ∨ j = ⟨3, h3⟩ := by
            rcases Finset.mem_insert.mp j.2 with h2' | h3'
            · exact Or.inl (Subtype.ext h2')
            · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h3'))
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            first | rfl | exact h | exact h.symm
        · intro hall; exact hall ⟨2, h2⟩ ⟨3, h3⟩
      by_cases h23 : z ⟨2, h2⟩ = z ⟨3, h3⟩
      · rw [ite_eq_left_iff.mpr fun h => absurd h23 h,
          ite_eq_left_iff.mpr fun h => absurd (hiff.mp h23) h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h23,
          ite_eq_right_iff.mpr fun h => absurd (hiff.mpr h) h23]
    rw [tensorRank_def]
    have hdecomp : HasRRankLe (R_tr Finset.univ)
        (rRank (R_tr Finset.univ) (example4Tensor F n)) (example4Tensor F n) :=
      hasRRankLe_rRank Finset.univ_nonempty (R_tr_nonempty _) _
    rcases (hasRRankLe_def _ _ _).mp hdecomp with ⟨f, hf, hsum⟩
    have hnot : ∀ K ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts, ¬(J ⊆ K) := by
      intro K hK hJK
      rw [Finpartition.parts_bot, Finset.mem_map] at hK
      rcases hK with ⟨a, _, rfl⟩
      have hcard : J.card ≤ ({a} : Finset (Fin 4)).card := Finset.card_le_card hJK
      rw [Finset.card_singleton] at hcard
      omega
    have hslice_le : HasRRankLe (R_pr J)
        (rRank (R_tr Finset.univ) (example4Tensor F n)) (deltaId F (α := Fin n) J) := by
      rw [hasRRankLe_def]
      refine ⟨fun i => slice hJ (f i) u, fun i => ?_, ?_⟩
      · rcases (hasRRankOne_def _ _).mp (hf i) with ⟨P, hPR, hPf⟩
        rw [mem_R_tr.mp hPR] at hPf
        exact slice_hasRRankOne_R_pr_of_not_contained hJ hJne hnot hPf u
      · exact hsliceT.symm.trans
          ((congrArg (fun S => slice hJ S u) hsum).trans (slice_sum hJ Finset.univ f u))
    simpa using hasRRankLe_R_pr_deltaId_ge (F := F) hJ2 hslice_le

end

end ExamplesAndLowerBound

end Papers.arxiv_2310_11356
