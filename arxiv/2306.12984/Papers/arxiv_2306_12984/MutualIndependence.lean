module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Sublattice
public import Papers.arxiv_2306_12984.Defs

/-!
# Mutual Independence Patterns and Sublattice Structure

This module formalizes Section 2 and Appendices A and B of G. Marrelec and A. Giron, *Inferring
the finest
pattern of mutual independence from data*, `arXiv:2306.12984v1` (DOI
`10.1007/s00362-023-01455-8`, *Statistical Papers* 65, 1677–1702 (2024)), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Block restriction and coarsening (`IsMutualIndep.iIndepFun_of_disjoint_blocks`,
   `finPartition_iIndepFun_of_disjoint_blocks`, Proposition 1)**: if $\pi$ is a pattern of mutual
   independence on a collection $X$ of random variables and $(b_i)_{i \in \iota}$ are pairwise
   disjoint index sets no two of which intersect the same block of $\pi$, then the block
   subvariables $(X_{b_i})_{i \in \iota}$ are mutually independent.
2. **Monotonicity and coarsest element (`IsMutualIndep.mono`, `IsFinMutualIndep.mono`,
   `top_mem_mutualIndepSet`, Corollary 1)**: every coarsening $\pi' \ge \pi$ of a valid pattern
   $\pi \in \Pi(X)$ remains in $\Pi(X)$, and the trivial one-block partition $\top$ always belongs
   to $\Pi(X)$.
3. **Sublattice structure and finest pattern (`sup_mem_mutualIndepSet`, `inf_mem_mutualIndepSet`,
   `mutualIndepSetSublattice`, `finFinestMutualIndep_mem_finMutualIndepSet`,
   `finestMutualIndep_mem_mutualIndepSet`, Theorem 1 and Equation `\ref{eq:def:mu}`)**: $\Pi(X)$
   is closed under lattice join $\sqcup$ and meet $\sqcap$, forming a sublattice of $\Omega(N)$
   with top element $\top$ and bottom element $\mu(X) = \bigwedge_{\pi \in \Pi(X)} \pi \in \Pi(X)$
   (for finite index sets $N$).

## Main declarations

- `Papers.arxiv_2306_12984.IsMutualIndep.iIndepFun_of_disjoint_blocks`,
  `Papers.arxiv_2306_12984.IsFinMutualIndep.iIndepFun_of_disjoint_blocks`,
  `Papers.arxiv_2306_12984.finPartition_iIndepFun_of_disjoint_blocks`: Proposition 1 for
  `Setoid.Partitions N` and `Finpartition (Finset.univ : Finset N)`.
- `Papers.arxiv_2306_12984.IsMutualIndep.mono`,
  `Papers.arxiv_2306_12984.IsFinMutualIndep.mono`,
  `Papers.arxiv_2306_12984.top_mem_mutualIndepSet`,
  `Papers.arxiv_2306_12984.top_mem_finMutualIndepSet`: Corollary 1 and membership of the
  trivial one-block partition $\top$.
- `Papers.arxiv_2306_12984.sup_mem_mutualIndepSet`,
  `Papers.arxiv_2306_12984.inf_mem_mutualIndepSet`,
  `Papers.arxiv_2306_12984.mutualIndepSetSublattice`,
  `Papers.arxiv_2306_12984.finFinestMutualIndep_mem_finMutualIndepSet`,
  `Papers.arxiv_2306_12984.finestMutualIndep_mem_mutualIndepSet`,
  `Papers.arxiv_2306_12984.eq_finestMutualIndep_iff`,
  `Papers.arxiv_2306_12984.sSup_mutualIndepSet_eq_top`: Theorem 1 and Equation `\ref{eq:def:mu}`.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Section 2.3 (lines 112–123) and Appendix A (`\label{an:pr:prop:im}`, lines 597–619):
    `IsMutualIndep.iIndepFun_of_disjoint_blocks`,
    `IsFinMutualIndep.iIndepFun_of_disjoint_blocks`,
    `finPartition_iIndepFun_of_disjoint_blocks`, `top_mem_mutualIndepSet`,
    `top_mem_finMutualIndepSet`.
  - Section 2.4 (`\label{ss:tsomip}`, Corollary 1 `\label{prop:im:pfq}`, lines 263–265):
    `IsMutualIndep.mono`, `IsFinMutualIndep.mono`.
  - Section 2.4 (`\label{ss:tsomip}`, Theorem 1 `\label{th:Pi}`, Equation `\label{eq:def:mu}`,
    lines 272–277) and Appendix B (`\label{an:th:Pi}`, lines 620–653):
    `sup_mem_mutualIndepSet`, `inf_mem_mutualIndepSet`, `sup_mem_finMutualIndepSet`,
    `inf_mem_finMutualIndepSet`, `mutualIndepSetSublattice`,
    `finFinestMutualIndep_mem_finMutualIndepSet`, `finestMutualIndep_mem_mutualIndepSet`,
    `finestMutualIndep_le_of_mem`, `eq_finestMutualIndep_iff`, `sSup_mutualIndepSet_eq_top`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

namespace Papers.arxiv_2306_12984

open MeasureTheory ProbabilityTheory Set
open scoped Function

/-! ### 1. Private $\sigma$-Algebra and Partition-Lattice Helpers -/

section Helpers

private lemma measurableSet_bot_eq_empty_or_univ {Ω : Type*} {s : Set Ω}
    (hs : MeasurableSet[(⊥ : MeasurableSpace Ω)] s) :
    s = ∅ ∨ s = Set.univ :=
  MeasurableSpace.measurableSet_bot_iff.mp hs

private lemma measure_biInter_eq_prod_of_atMostOne_nontrivial {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Finset ι) {F : ι → Set Ω}
    (hF : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      F i = ∅ ∨ F i = Set.univ ∨ F j = ∅ ∨ F j = Set.univ) :
    P (⋂ i ∈ S, F i) = ∏ i ∈ S, P (F i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hFs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        F i = ∅ ∨ F i = Set.univ ∨ F j = ∅ ∨ F j = Set.univ :=
      fun i hi j hj hij ↦
        hF i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    by_cases ha0 : F a = ∅
    · simp [ha0]
    · by_cases ha1 : F a = Set.univ
      · simp [ha1, ih hFs]
      · have hs_triv : ∀ j ∈ s, F j = ∅ ∨ F j = Set.univ := by
          intro j hj
          have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
          rcases hF a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hne with
            h | h | h | h
          · exact absurd h ha0
          · exact absurd h ha1
          · exact Or.inl h
          · exact Or.inr h
        by_cases hex0 : ∃ j ∈ s, F j = ∅
        · obtain ⟨j₀, hj₀, hFj₀⟩ := hex0
          have hinter_empty : (⋂ j ∈ s, F j) = ∅ :=
            Set.eq_empty_of_forall_notMem fun ω hω ↦ by
              have hmem := Set.mem_iInter₂.mp hω j₀ hj₀
              rw [hFj₀] at hmem
              exact Set.notMem_empty ω hmem
          have hprod_zero : (∏ j ∈ s, P (F j)) = 0 :=
            Finset.prod_eq_zero hj₀ (by simp [hFj₀])
          simp [hinter_empty, hprod_zero]
        · push Not at hex0
          have hall1 : ∀ j ∈ s, F j = Set.univ :=
            fun j hj ↦ (hs_triv j hj).resolve_left (Set.nonempty_iff_ne_empty.mp (hex0 j hj))
          have hinter_univ : (⋂ j ∈ s, F j) = Set.univ := by
            ext ω
            simp only [Set.mem_iInter, Set.mem_univ, iff_true]
            exact fun j hj ↦ hall1 j hj ▸ Set.mem_univ ω
          have hprod_one : (∏ j ∈ s, P (F j)) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by simp [hall1 j hj]
          simp [hinter_univ, hprod_one]

private lemma iIndep_iSup_of_atMostOne_ne_bot {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : κ → MeasurableSpace Ω} (hm : iIndep m P)
    {n : ι → κ → MeasurableSpace Ω} (hn_le : ∀ i k, n i k ≤ mΩ) (hle : ∀ i k, n i k ≤ m k)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ k, n i₁ k = ⊥ ∨ n i₂ k = ⊥) :
    iIndep (fun i ↦ ⨆ k, n i k) P := by
  classical
  have : IsProbabilityMeasure P := hm.isProbabilityMeasure
  let π : ι → Set (Set Ω) :=
    fun i ↦ piiUnionInter (fun k ↦ {s | MeasurableSet[n i k] s}) Set.univ
  refine iIndepSets.iIndep (m := fun i ↦ ⨆ k, n i k)
    (fun i ↦ iSup_le fun k ↦ hn_le i k) π
    (fun i ↦ isPiSystem_piiUnionInter (fun k ↦ {s | MeasurableSet[n i k] s})
      (fun k _ hs _ ht _ ↦ hs.inter ht) Set.univ)
    (fun i ↦ ?_) ?_
  · have hgen := (generateFrom_piiUnionInter_measurableSet (n i) Set.univ).symm
    simpa only [iSup_univ] using hgen
  · rw [iIndepSets_iff]
    intro S f hf
    have hex : ∀ i : S, ∃ (T : Finset κ) (E : κ → Set Ω),
        (∀ k ∈ T, MeasurableSet[n i.1 k] (E k)) ∧ f i.1 = ⋂ k ∈ T, E k := by
      intro i
      rcases hf i.1 i.2 with ⟨T, -, E, hE, hfeq⟩
      exact ⟨T, E, hE, hfeq⟩
    let T : ι → Finset κ := fun i ↦ if hi : i ∈ S then (hex ⟨i, hi⟩).choose else ∅
    let E : ι → κ → Set Ω :=
      fun i k ↦ if hi : i ∈ S then (hex ⟨i, hi⟩).choose_spec.choose k else Set.univ
    have hE_meas : ∀ i ∈ S, ∀ k ∈ T i, MeasurableSet[n i k] (E i k) := by
      intro i hi k hk
      have hk' : k ∈ (hex ⟨i, hi⟩).choose := by simpa [T, hi] using hk
      simpa [E, hi] using (hex ⟨i, hi⟩).choose_spec.choose_spec.1 k hk'
    have hf_eq : ∀ i ∈ S, f i = ⋂ k ∈ T i, E i k := by
      intro i hi
      simpa [T, E, hi] using (hex ⟨i, hi⟩).choose_spec.choose_spec.2
    let K : Finset κ := S.biUnion T
    let G : κ → Set Ω := fun k ↦ ⋂ i ∈ S, if k ∈ T i then E i k else Set.univ
    have hG_meas : ∀ k ∈ K, MeasurableSet[m k] (G k) := by
      intro k _
      refine MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ ?_
      by_cases hk : k ∈ T i
      · simp only [hk, ↓reduceIte]
        exact hle i k _ (hE_meas i hi k hk)
      · simp only [hk, ↓reduceIte, MeasurableSet.univ]
    have hinter : (⋂ i ∈ S, f i) = ⋂ k ∈ K, G k := by
      ext ω
      simp only [Set.mem_iInter, G, K, Finset.mem_biUnion]
      constructor
      · intro hω k ⟨i₀, hi₀, hk₀⟩ i hi
        by_cases hki : k ∈ T i
        · simp only [hki, ↓reduceIte]
          have hfi := hω i hi
          rw [hf_eq i hi] at hfi
          exact Set.mem_iInter₂.mp hfi k hki
        · simp only [hki, ↓reduceIte, Set.mem_univ]
      · intro hω i hi
        rw [hf_eq i hi]
        refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
        have hmem := hω k ⟨i, hi, hk⟩ i hi
        simpa [hk] using hmem
    have hG_prod : ∀ k ∈ K, P (G k) = ∏ i ∈ S, P (if k ∈ T i then E i k else Set.univ) := by
      intro k _
      refine measure_biInter_eq_prod_of_atMostOne_nontrivial S fun i₁ _ i₂ _ hne ↦ ?_
      rcases hdisj i₁ i₂ hne k with hbot₁ | hbot₂
      · by_cases hk₁ : k ∈ T i₁
        · have hm₁ : MeasurableSet[(⊥ : MeasurableSpace Ω)] (E i₁ k) :=
            hbot₁ ▸ hE_meas i₁ ‹i₁ ∈ S› k hk₁
          rcases measurableSet_bot_eq_empty_or_univ hm₁ with h0 | h1
          · exact Or.inl (by simp [hk₁, h0])
          · exact Or.inr (Or.inl (by simp [hk₁, h1]))
        · exact Or.inr (Or.inl (by simp [hk₁]))
      · by_cases hk₂ : k ∈ T i₂
        · have hm₂ : MeasurableSet[(⊥ : MeasurableSpace Ω)] (E i₂ k) :=
            hbot₂ ▸ hE_meas i₂ ‹i₂ ∈ S› k hk₂
          rcases measurableSet_bot_eq_empty_or_univ hm₂ with h0 | h1
          · exact Or.inr (Or.inr (Or.inl (by simp [hk₂, h0])))
          · exact Or.inr (Or.inr (Or.inr (by simp [hk₂, h1])))
        · exact Or.inr (Or.inr (Or.inr (by simp [hk₂])))
    have hf_prod : ∀ i ∈ S, P (f i) = ∏ k ∈ K, P (if k ∈ T i then E i k else Set.univ) := by
      intro i hi
      rw [hf_eq i hi]
      have hsub : T i ⊆ K := Finset.subset_biUnion_of_mem T hi
      have h2 : (∏ k ∈ K, P (if k ∈ T i then E i k else Set.univ)) = ∏ k ∈ T i, P (E i k) := by
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          simp [hk]
        · intro k _ hk
          simp [hk]
      rw [hm.meas_biInter (fun k hk ↦ hle i k _ (hE_meas i hi k hk)), h2]
    rw [hinter, hm.meas_biInter hG_meas]
    calc ∏ k ∈ K, P (G k)
        = ∏ k ∈ K, ∏ i ∈ S, P (if k ∈ T i then E i k else Set.univ) :=
          Finset.prod_congr rfl hG_prod
      _ = ∏ i ∈ S, ∏ k ∈ K, P (if k ∈ T i then E i k else Set.univ) :=
          Finset.prod_comm
      _ = ∏ i ∈ S, P (f i) :=
          Finset.prod_congr rfl fun i hi ↦ (hf_prod i hi).symm

private lemma iIndep_prod_of_iIndep_iSup {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {m : ι → κ → MeasurableSpace Ω} (hm_le : ∀ i k, m i k ≤ mΩ)
    (hrow : ∀ i : ι, iIndep (fun k : κ ↦ m i k) P)
    (hcol : iIndep (fun i : ι ↦ ⨆ k : κ, m i k) P) :
    iIndep (fun p : ι × κ ↦ m p.1 p.2) P := by
  classical
  refine iIndepSets.iIndep (m := fun p : ι × κ ↦ m p.1 p.2)
    (fun p ↦ hm_le p.1 p.2)
    (fun p : ι × κ ↦ {s | MeasurableSet[m p.1 p.2] s})
    (fun _ _ hs _ ht _ ↦ hs.inter ht)
    (fun p ↦ (@MeasurableSpace.generateFrom_measurableSet Ω (m p.1 p.2)).symm) ?_
  rw [iIndepSets_iff]
  intro S f hf
  let I : Finset ι := S.image Prod.fst
  let K : ι → Finset κ := fun i ↦ (S.filter (fun p ↦ p.1 = i)).image Prod.snd
  let G : ι → Set Ω := fun i ↦ ⋂ k ∈ K i, f (i, k)
  have hG_meas : ∀ i ∈ I, MeasurableSet[⨆ k : κ, m i k] (G i) := by
    intro i _
    refine MeasurableSet.biInter (Finset.countable_toSet (K i)) fun k hk ↦ ?_
    simp only [K, Finset.mem_image, Finset.mem_filter] at hk
    obtain ⟨⟨i', k'⟩, ⟨hpS, rfl⟩, rfl⟩ := hk
    exact le_iSup (fun k'' ↦ m i' k'') k' _ (hf (i', k') hpS)
  have hinter : (⋂ p ∈ S, f p) = ⋂ i ∈ I, G i := by
    ext ω
    simp only [Set.mem_iInter, G, I, K, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hω i _ k ⟨⟨i', k'⟩, ⟨hpS, hi'⟩, hk'⟩
      subst hi' hk'
      exact hω (i', k') hpS
    · intro hω p hpS
      exact hω p.1 ⟨p, hpS, rfl⟩ p.2 ⟨p, ⟨hpS, rfl⟩, rfl⟩
  have hG_prod : ∀ i ∈ I, P (G i) = ∏ k ∈ K i, P (f (i, k)) := by
    intro i _
    refine (hrow i).meas_biInter fun k hk ↦ ?_
    simp only [K, Finset.mem_image, Finset.mem_filter] at hk
    obtain ⟨⟨i', k'⟩, ⟨hpS, rfl⟩, rfl⟩ := hk
    exact hf (i', k') hpS
  have hprod_eq : (∏ i ∈ I, ∏ k ∈ K i, P (f (i, k))) = ∏ p ∈ S, P (f p) := by
    have hinner : ∀ i ∈ I,
        (∏ k ∈ K i, P (f (i, k))) = ∏ p ∈ S.filter (fun q ↦ q.1 = i), P (f p) := by
      intro i _
      dsimp only [K]
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 = i := (Finset.mem_filter.mp hp).2
        rw [← hp1]
      · intro p₁ hp₁ p₂ hp₂ hsnd
        have hp₁1 : p₁.1 = i := (Finset.mem_filter.mp hp₁).2
        have hp₂1 : p₂.1 = i := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (hp₁1.trans hp₂1.symm) hsnd
    calc ∏ i ∈ I, ∏ k ∈ K i, P (f (i, k))
        = ∏ i ∈ I, ∏ p ∈ S.filter (fun q ↦ q.1 = i), P (f p) :=
          Finset.prod_congr rfl hinner
      _ = ∏ p ∈ S, P (f p) :=
          Finset.prod_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) _
  rw [hinter, hcol.meas_biInter hG_meas, Finset.prod_congr rfl hG_prod, hprod_eq]

private lemma comap_subvariable_mono {N Ω : Type*} {E : N → Type*} [∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) {a b : Set N} (hab : a ⊆ b) :
    MeasurableSpace.comap (subvariable X a) inferInstance ≤
      MeasurableSpace.comap (subvariable X b) inferInstance := by
  rw [comap_subvariable_eq_biSup, comap_subvariable_eq_biSup]
  exact biSup_mono hab

private lemma comap_subvariable_empty {N Ω : Type*} {E : N → Type*} [∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) :
    MeasurableSpace.comap (subvariable X (∅ : Set N)) inferInstance = ⊥ := by
  rw [comap_subvariable_eq_biSup]
  simp

private lemma comap_subvariable_eq_iSup_inter_partition {N Ω : Type*} {E : N → Type*}
    [∀ i, MeasurableSpace (E i)] (X : ∀ i : N, Ω → E i) (π : Setoid.Partitions N) (s : Set N) :
    MeasurableSpace.comap (subvariable X s) inferInstance =
      ⨆ c : π.toSet, MeasurableSpace.comap (subvariable X (s ∩ c.1)) inferInstance := by
  simp_rw [comap_subvariable_eq_biSup]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨c, ⟨hc, hxc⟩, -⟩ := π.isPartition.2 x
    exact le_iSup_of_le ⟨c, hc⟩ (le_iSup₂ (f := fun y (_ : y ∈ s ∩ c) ↦
      (‹∀ i, MeasurableSpace (E i)› y).comap (X y)) x ⟨hx, hxc⟩)
  · refine iSup_le fun c ↦ iSup₂_le fun x hx ↦ ?_
    exact le_iSup₂ (f := fun y (_ : y ∈ s) ↦
      (‹∀ i, MeasurableSpace (E i)› y).comap (X y)) x hx.1

end Helpers

/-! ### 2. Block Restriction and Coarsening (Proposition 1) -/

section PropositionOne

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- **Proposition 1**: if `π : Setoid.Partitions N` is a pattern of mutual
independence on measurable random variables `X` under `P` and `b : ι → Set N` is a family of
pairwise disjoint subsets of `N` such that no two distinct `b i₁, b i₂` intersect the same block
of `π`, then the block subvariables `(subvariable X (b i))_{i : ι}` are mutually independent
under `P`. -/
theorem IsMutualIndep.iIndepFun_of_disjoint_blocks {ι : Type*}
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π : Setoid.Partitions N} (hπ : IsMutualIndep X P π)
    {b : ι → Set N} (hb_disj : Pairwise (Disjoint on b))
    (hb_sep : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ c ∈ π.toSet,
      (b i₁ ∩ c).Nonempty → Disjoint (b i₂) c) :
    iIndepFun (fun i ↦ subvariable X (b i)) P := by
  rw [isMutualIndep_iff] at hπ
  rw [iIndepFun_iff_iIndep]
  have heq : (fun i : ι ↦ MeasurableSpace.comap (subvariable X (b i)) inferInstance) =
      fun i : ι ↦ ⨆ c : π.toSet,
        MeasurableSpace.comap (subvariable X (b i ∩ c.1)) inferInstance :=
    funext fun i ↦ comap_subvariable_eq_iSup_inter_partition X π (b i)
  rw [heq]
  refine iIndep_iSup_of_atMostOne_ne_bot hπ.iIndep
    (fun i c ↦ (measurable_subvariable hX (b i ∩ c.1)).comap_le)
    (fun i c ↦ comap_subvariable_mono X Set.inter_subset_right) ?_
  intro i₁ i₂ hne c
  by_cases hne₁ : (b i₁ ∩ c.1).Nonempty
  · right
    have hdisj₂ : Disjoint (b i₂) c.1 := hb_sep i₁ i₂ hne c.1 c.2 hne₁
    have hempty₂ : b i₂ ∩ c.1 = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj₂
    rw [hempty₂]
    exact comap_subvariable_empty X
  · left
    have hempty₁ : b i₁ ∩ c.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne₁
    have _ : Disjoint (b i₁) (b i₂) := hb_disj hne
    rw [hempty₁]
    exact comap_subvariable_empty X

/-- Finite-partition version of **Proposition 1**: if `π` is a finite pattern
of mutual independence on measurable random variables `X` under `P` and `b : ι → Finset N` are
pairwise disjoint finsets no two of which intersect the same part of `π`, then
`(finSubvariable X (b i))_{i : ι}` are mutually independent under `P`. -/
theorem IsFinMutualIndep.iIndepFun_of_disjoint_blocks [Fintype N] [DecidableEq N] {ι : Type*}
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π : Finpartition (Finset.univ : Finset N)} (hπ : IsFinMutualIndep X P π)
    {b : ι → Finset N} (hb_disj : Pairwise (Disjoint on b))
    (hb_sep : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ a ∈ π.parts,
      (b i₁ ∩ a).Nonempty → Disjoint (b i₂) a) :
    iIndepFun (fun i ↦ finSubvariable X (b i)) P := by
  have hπ' : IsMutualIndep X P (Finpartition.partitionsOrderIso π) :=
    (isFinMutualIndep_iff_isMutualIndep X P π).mp hπ
  have hres := hπ'.iIndepFun_of_disjoint_blocks hX (b := fun i ↦ (b i : Set N))
    (fun i₁ i₂ hne ↦ Finset.disjoint_coe.mpr (hb_disj hne)) ?_
  · simpa only [finSubvariable_def] using hres
  · intro i₁ i₂ hne c hc hne₁
    rw [Finpartition.partitionsOrderIso_apply] at hc
    obtain ⟨x, rfl⟩ := hc
    have hclass : {y : N | π.univSetoid y x} = (π.part x : Set N) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finpartition.univSetoid_rel_iff,
        π.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)]
    rw [hclass] at hne₁ ⊢
    rw [← Finset.coe_inter, Finset.coe_nonempty] at hne₁
    exact Finset.disjoint_coe.mpr
      (hb_sep i₁ i₂ hne (π.part x) (π.part_mem.mpr (Finset.mem_univ x)) hne₁)

/-- Top-level alias for `IsFinMutualIndep.iIndepFun_of_disjoint_blocks` (**Proposition 1**). -/
theorem finPartition_iIndepFun_of_disjoint_blocks [Fintype N] [DecidableEq N] {ι : Type*}
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π : Finpartition (Finset.univ : Finset N)} (hπ : IsFinMutualIndep X P π)
    {b : ι → Finset N} (hb_disj : Pairwise (Disjoint on b))
    (hb_sep : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ a ∈ π.parts,
      (b i₁ ∩ a).Nonempty → Disjoint (b i₂) a) :
    iIndepFun (fun i ↦ finSubvariable X (b i)) P :=
  hπ.iIndepFun_of_disjoint_blocks hX hb_disj hb_sep

end PropositionOne

/-! ### 3. Monotonicity and the Trivial One-Block Partition (Corollary 1) -/

section CorollaryOne

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- **Corollary 1**: if `π` is a pattern of mutual independence on `X`
under `P` and `π ≤ π'` (`π'` is coarser than `π`), then `π'` is also a pattern of mutual
independence on `X`. -/
theorem IsMutualIndep.mono {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π π' : Setoid.Partitions N} (hπ : IsMutualIndep X P π) (hle : π ≤ π') :
    IsMutualIndep X P π' := by
  rw [isMutualIndep_iff]
  refine hπ.iIndepFun_of_disjoint_blocks hX (b := fun c : π'.toSet ↦ c.1)
    (fun c₁ c₂ hne ↦ π'.isPartition.pairwiseDisjoint c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hne)) ?_
  intro c₁ c₂ hne d hd ⟨x, hxc₁, hxd⟩
  rw [Set.disjoint_left]
  intro y hyc₂ hyd
  have hrel_π : Setoid.mkClasses π.toSet π.isPartition.2 x y :=
    fun s hs hxs ↦ (Setoid.eq_of_mem_eqv_class π.isPartition.2 hs hxs hd hxd) ▸ hyd
  have hrel_π' : Setoid.mkClasses π'.toSet π'.isPartition.2 x y := hle hrel_π
  have hyc₁ : y ∈ c₁.1 := hrel_π' c₁.1 c₁.2 hxc₁
  exact hne (Subtype.ext (Setoid.eq_of_mem_eqv_class π'.isPartition.2 c₁.2 hyc₁ c₂.2 hyc₂))

/-- Finite-partition version of **Corollary 1**: mutual independence is
upward-closed in `Finpartition (Finset.univ : Finset N)`. -/
theorem IsFinMutualIndep.mono [Fintype N] [DecidableEq N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) {P : Measure Ω}
    {π π' : Finpartition (Finset.univ : Finset N)}
    (hπ : IsFinMutualIndep X P π) (hle : π ≤ π') :
    IsFinMutualIndep X P π' := by
  rw [isFinMutualIndep_iff_isMutualIndep] at hπ ⊢
  exact hπ.mono hX (Finpartition.partitionsOrderIso.monotone hle)

/-- The trivial one-block partition `⊤ : Setoid.Partitions N` always belongs to `mutualIndepSet X P`
(Section 2.3, line 122). -/
theorem top_mem_mutualIndepSet (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (⊤ : Setoid.Partitions N) ∈ mutualIndepSet X P := by
  rw [mem_mutualIndepSet_iff, isMutualIndep_iff]
  have hsub : Subsingleton (⊤ : Setoid.Partitions N).toSet := by
    refine ⟨fun c₁ c₂ ↦ Subtype.ext ?_⟩
    obtain ⟨x₁, hx₁⟩ := Setoid.nonempty_of_mem_partition (⊤ : Setoid.Partitions N).isPartition c₁.2
    obtain ⟨x₂, hx₂⟩ := Setoid.nonempty_of_mem_partition (⊤ : Setoid.Partitions N).isPartition c₂.2
    have hrel : Setoid.mkClasses (⊤ : Setoid.Partitions N).toSet
        (⊤ : Setoid.Partitions N).isPartition.2 x₁ x₂ := by
      have htop : Setoid.mkClasses (⊤ : Setoid.Partitions N).toSet
          (⊤ : Setoid.Partitions N).isPartition.2 = ⊤ :=
        (Setoid.Partition.orderIso N).symm_apply_eq.mpr
          (Setoid.Partition.orderIso N).map_top.symm
      rw [htop]
      trivial
    have hx₂c₁ : x₂ ∈ c₁.1 := hrel c₁.1 c₁.2 hx₁
    exact Setoid.eq_of_mem_eqv_class (⊤ : Setoid.Partitions N).isPartition.2 c₁.2 hx₂c₁ c₂.2 hx₂
  exact iIndepFun.of_subsingleton

/-- `mutualIndepSet X P` is always nonempty under a probability measure `P`. -/
theorem mutualIndepSet_nonempty (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (mutualIndepSet X P).Nonempty :=
  ⟨⊤, top_mem_mutualIndepSet X P⟩

/-- The trivial one-block finite partition `⊤` always belongs to `finMutualIndepSet X P`. -/
theorem top_mem_finMutualIndepSet [Fintype N] [DecidableEq N] (X : ∀ i : N, Ω → E i)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (⊤ : Finpartition (Finset.univ : Finset N)) ∈ finMutualIndepSet X P := by
  rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
    Finpartition.partitionsOrderIso.map_top, ← mem_mutualIndepSet_iff]
  exact top_mem_mutualIndepSet X P

/-- `finMutualIndepSet X P` is always nonempty under a probability measure `P`. -/
theorem finMutualIndepSet_nonempty [Fintype N] [DecidableEq N] (X : ∀ i : N, Ω → E i)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (finMutualIndepSet X P).Nonempty :=
  ⟨⊤, top_mem_finMutualIndepSet X P⟩

end CorollaryOne

/-! ### 4. Sublattice Structure and Finest Pattern (Theorem 1) -/

section TheoremOne

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- Stability of `mutualIndepSet X P` under join `⊔` (**Theorem 1**, Appendix B line 624). -/
theorem sup_mem_mutualIndepSet {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π₁ π₂ : Setoid.Partitions N}
    (h₁ : π₁ ∈ mutualIndepSet X P) (h₂ : π₂ ∈ mutualIndepSet X P) :
    π₁ ⊔ π₂ ∈ mutualIndepSet X P := by
  rw [mem_mutualIndepSet_iff] at h₁ h₂ ⊢
  have _ : IsMutualIndep X P π₂ := h₂
  exact h₁.mono hX le_sup_left

/-- Stability of `mutualIndepSet X P` under meet `⊓` (**Theorem 1**, Appendix B lines 626–650). -/
theorem inf_mem_mutualIndepSet {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} {π₁ π₂ : Setoid.Partitions N}
    (h₁ : π₁ ∈ mutualIndepSet X P) (h₂ : π₂ ∈ mutualIndepSet X P) :
    π₁ ⊓ π₂ ∈ mutualIndepSet X P := by
  rw [mem_mutualIndepSet_iff, isMutualIndep_iff] at h₁ h₂
  let m : π₁.toSet → π₂.toSet → MeasurableSpace Ω :=
    fun a b ↦ MeasurableSpace.comap (subvariable X (a.1 ∩ b.1)) inferInstance
  have hrow : ∀ a : π₁.toSet, iIndep (fun b : π₂.toSet ↦ m a b) P := by
    intro a
    rw [← iIndepFun_iff_iIndep]
    refine IsMutualIndep.iIndepFun_of_disjoint_blocks hX
      ((isMutualIndep_iff X P π₂).mpr h₂)
      (b := fun b : π₂.toSet ↦ a.1 ∩ b.1)
      (fun b₁ b₂ hne ↦ (π₂.isPartition.pairwiseDisjoint b₁.2 b₂.2
        (Subtype.coe_ne_coe.mpr hne)).mono Set.inter_subset_right Set.inter_subset_right) ?_
    intro b₁ b₂ hne c hc ⟨x, hx, hx_c⟩
    rw [Set.disjoint_left]
    intro y hy hy_c
    have hb₁_eq : b₁.1 = c :=
      Setoid.eq_of_mem_eqv_class π₂.isPartition.2 b₁.2 hx.2 hc hx_c
    have hb₂_eq : b₂.1 = c :=
      Setoid.eq_of_mem_eqv_class π₂.isPartition.2 b₂.2 hy.2 hc hy_c
    exact hne (Subtype.ext (hb₁_eq.trans hb₂_eq.symm))
  have hcol : iIndep (fun a : π₁.toSet ↦ ⨆ b : π₂.toSet, m a b) P := by
    refine iIndep_of_iIndep_of_le h₁.iIndep fun a ↦ iSup_le fun b ↦ ?_
    exact comap_subvariable_mono X Set.inter_subset_left
  have hprod : iIndep (fun p : π₁.toSet × π₂.toSet ↦ m p.1 p.2) P :=
    iIndep_prod_of_iIndep_iSup
      (fun a b ↦ (measurable_subvariable hX (a.1 ∩ b.1)).comap_le) hrow hcol
  have hblock : ∀ c : (π₁ ⊓ π₂).toSet,
      ∃ p : π₁.toSet × π₂.toSet, p.1.1 ∩ p.2.1 = c.1 := by
    intro c
    obtain ⟨x, hxc⟩ := Setoid.nonempty_of_mem_partition (π₁ ⊓ π₂).isPartition c.2
    obtain ⟨a, ⟨ha, hxa⟩, -⟩ := π₁.isPartition.2 x
    obtain ⟨b, ⟨hb, hxb⟩, -⟩ := π₂.isPartition.2 x
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
    ext y
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hya, hyb⟩
      have hrel₁ : (Setoid.Partition.orderIso N).symm π₁ x y :=
        fun s hs hxs ↦ (Setoid.eq_of_mem_eqv_class π₁.isPartition.2 hs hxs ha hxa) ▸ hya
      have hrel₂ : (Setoid.Partition.orderIso N).symm π₂ x y :=
        fun s hs hxs ↦ (Setoid.eq_of_mem_eqv_class π₂.isPartition.2 hs hxs hb hxb) ▸ hyb
      have hrel_inf : (Setoid.Partition.orderIso N).symm (π₁ ⊓ π₂) x y := by
        rw [map_inf]
        exact ⟨hrel₁, hrel₂⟩
      exact hrel_inf c.1 c.2 hxc
    · intro hyc
      have hrel_inf : (Setoid.Partition.orderIso N).symm (π₁ ⊓ π₂) x y :=
        fun s hs hxs ↦ (Setoid.eq_of_mem_eqv_class (π₁ ⊓ π₂).isPartition.2 hs hxs c.2 hxc) ▸ hyc
      have hle₁ : (Setoid.Partition.orderIso N).symm (π₁ ⊓ π₂) ≤
          (Setoid.Partition.orderIso N).symm π₁ :=
        (Setoid.Partition.orderIso N).symm.monotone inf_le_left
      have hle₂ : (Setoid.Partition.orderIso N).symm (π₁ ⊓ π₂) ≤
          (Setoid.Partition.orderIso N).symm π₂ :=
        (Setoid.Partition.orderIso N).symm.monotone inf_le_right
      exact ⟨hle₁ hrel_inf a ha hxa, hle₂ hrel_inf b hb hxb⟩
  let φ : (π₁ ⊓ π₂).toSet → π₁.toSet × π₂.toSet := fun c ↦ (hblock c).choose
  have hφ_eq : ∀ c : (π₁ ⊓ π₂).toSet, (φ c).1.1 ∩ (φ c).2.1 = c.1 :=
    fun c ↦ (hblock c).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    apply Subtype.ext
    rw [← hφ_eq c₁, ← hφ_eq c₂, h]
  rw [mem_mutualIndepSet_iff, isMutualIndep_iff, iIndepFun_iff_iIndep]
  have hpre := hprod.precomp hφ_inj
  refine Eq.mp (congrArg (fun ms ↦ iIndep ms P) (funext fun c ↦ ?_)) hpre
  dsimp only [Function.comp_def, m]
  rw [hφ_eq c]

/-- Stability of `finMutualIndepSet X P` under join (transported across
`Finpartition.partitionsOrderIso`). -/
theorem sup_mem_finMutualIndepSet [Fintype N] [DecidableEq N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) {P : Measure Ω}
    {π₁ π₂ : Finpartition (Finset.univ : Finset N)}
    (h₁ : π₁ ∈ finMutualIndepSet X P) (h₂ : π₂ ∈ finMutualIndepSet X P) :
    Finpartition.partitionsOrderIso.symm
        (Finpartition.partitionsOrderIso π₁ ⊔ Finpartition.partitionsOrderIso π₂) ∈
      finMutualIndepSet X P := by
  rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
    OrderIso.apply_symm_apply, ← mem_mutualIndepSet_iff]
  rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
    ← mem_mutualIndepSet_iff] at h₁ h₂
  exact sup_mem_mutualIndepSet hX h₁ h₂

/-- Stability of `finMutualIndepSet X P` under meet `⊓`. -/
theorem inf_mem_finMutualIndepSet [Fintype N] [DecidableEq N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) {P : Measure Ω}
    {π₁ π₂ : Finpartition (Finset.univ : Finset N)}
    (h₁ : π₁ ∈ finMutualIndepSet X P) (h₂ : π₂ ∈ finMutualIndepSet X P) :
    π₁ ⊓ π₂ ∈ finMutualIndepSet X P := by
  rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
    OrderIso.map_inf Finpartition.partitionsOrderIso π₁ π₂, ← mem_mutualIndepSet_iff]
  rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
    ← mem_mutualIndepSet_iff] at h₁ h₂
  exact inf_mem_mutualIndepSet hX h₁ h₂

/-- **Theorem 1**: the set $\Pi(X)$ of all mutual independence patterns on `X`
under `P` forms a `Sublattice` of `Setoid.Partitions N`. -/
def mutualIndepSetSublattice (X : ∀ i : N, Ω → E i) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) : Sublattice (Setoid.Partitions N) where
  carrier := mutualIndepSet X P
  supClosed' _ h₁ _ h₂ := sup_mem_mutualIndepSet hX h₁ h₂
  infClosed' _ h₁ _ h₂ := inf_mem_mutualIndepSet hX h₁ h₂

/-- Definitional unfolding of `mutualIndepSetSublattice`. -/
theorem mutualIndepSetSublattice_def (X : ∀ i : N, Ω → E i) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) :
    (mutualIndepSetSublattice X hX P : Set (Setoid.Partitions N)) = mutualIndepSet X P := by
  rfl

@[simp, grind =]
theorem mem_mutualIndepSetSublattice_iff (X : ∀ i : N, Ω → E i) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) (π : Setoid.Partitions N) :
    π ∈ mutualIndepSetSublattice X hX P ↔ IsMutualIndep X P π :=
  mem_mutualIndepSet_iff X P π

/-- **Theorem 1**: for a finite index set `N` and probability measure `P`, the
finite finest pattern `finFinestMutualIndep X P = (finMutualIndepSet X P).inf id` is itself a valid
pattern in `finMutualIndepSet X P`. -/
theorem finFinestMutualIndep_mem_finMutualIndepSet [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    finFinestMutualIndep X P ∈ finMutualIndepSet X P := by
  rw [finFinestMutualIndep_def]
  have hfold : ∀ s : Finset (Finpartition (Finset.univ : Finset N)),
      (∀ π ∈ s, π ∈ finMutualIndepSet X P) → s.inf id ∈ finMutualIndepSet X P := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      rw [Finset.inf_empty]
      exact top_mem_finMutualIndepSet X P
    | @insert π s ha ih =>
      intro hs
      rw [Finset.inf_insert]
      exact inf_mem_finMutualIndepSet hX (hs π (Finset.mem_insert_self π s))
        (ih fun π' hπ' ↦ hs π' (Finset.mem_insert_of_mem hπ'))
  exact hfold (finMutualIndepSet X P) fun _ hπ ↦ hπ

/-- `finFinestMutualIndep X P` refines every valid finite pattern `π ∈ finMutualIndepSet X P`. -/
theorem finFinestMutualIndep_le_of_mem [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} {P : Measure Ω}
    {π : Finpartition (Finset.univ : Finset N)} (hπ : π ∈ finMutualIndepSet X P) :
    finFinestMutualIndep X P ≤ π := by
  rw [finFinestMutualIndep_def]
  exact Finset.inf_le hπ

/-- **Theorem 1 (`\label{th:Pi}`, Equation `\ref{eq:def:mu}`)**: for a finite index type `N` and
probability measure `P`, the finest pattern `finestMutualIndep X P = sInf (mutualIndepSet X P)`
belongs to `mutualIndepSet X P`. -/
theorem finestMutualIndep_mem_mutualIndepSet [Finite N]
    (X : ∀ i : N, Ω → E i) (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    finestMutualIndep X P ∈ mutualIndepSet X P := by
  cases nonempty_fintype N
  classical
  rw [← partitionsOrderIso_finFinestMutualIndep X P, mem_mutualIndepSet_iff,
    ← isFinMutualIndep_iff_isMutualIndep, ← mem_finMutualIndepSet_iff]
  exact finFinestMutualIndep_mem_finMutualIndepSet X hX P

/-- `finestMutualIndep X P` refines every valid pattern `π ∈ mutualIndepSet X P`
(Equation `\ref{eq:def:mu}`). -/
theorem finestMutualIndep_le_of_mem {X : ∀ i : N, Ω → E i} {P : Measure Ω}
    {π : Setoid.Partitions N} (hπ : π ∈ mutualIndepSet X P) :
    finestMutualIndep X P ≤ π := by
  rw [finestMutualIndep_def]
  exact sInf_le hπ

/-- **Theorem 1**: characterization of `finestMutualIndep X P` as the unique
minimum (finest) element of `mutualIndepSet X P` for a finite index type `N`. -/
theorem eq_finestMutualIndep_iff [Finite N] {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} [IsProbabilityMeasure P] (π : Setoid.Partitions N) :
    π = finestMutualIndep X P ↔
      π ∈ mutualIndepSet X P ∧ ∀ π' ∈ mutualIndepSet X P, π ≤ π' := by
  constructor
  · rintro rfl
    exact ⟨finestMutualIndep_mem_mutualIndepSet X hX P, fun _ hπ' ↦ finestMutualIndep_le_of_mem hπ'⟩
  · rintro ⟨hmem, hmin⟩
    exact le_antisymm (hmin _ (finestMutualIndep_mem_mutualIndepSet X hX P))
      (finestMutualIndep_le_of_mem hmem)

/-- **Theorem 1**: the coarsest element of `mutualIndepSet X P` is `⊤`. -/
theorem sSup_mutualIndepSet_eq_top (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    sSup (mutualIndepSet X P) = ⊤ :=
  le_antisymm le_top (le_sSup (top_mem_mutualIndepSet X P))

end TheoremOne

end Papers.arxiv_2306_12984
