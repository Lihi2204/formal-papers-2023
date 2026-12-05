module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2309_08321.Directable

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# One-Point Singulars, Permutations, and Digraph Relations

First part of Section 6 of Rystsov and Szykuła, *Reset thresholds of transformation monoids*
(`arXiv:2309.08321`): structural properties of one-point and simple singulars, Lemma 4,
permutation groups, orbitals, digraph strong connectivity, and cyclic relations.

## Main definitions

- `duplicateState`, `injectiveStates`: the unique duplicate state `d_f` and injective image states
  `I_f = im(f) \ {d_f}` of a one-point singular `f`.
- `permInv`, `IsPermSubmonoid`: inverse of a permutation and permutation submonoids on `S`.
- `relImage`, `orbital`, `toDigraph`, `IsStronglyConnected`, `IsCyclicPair`, `cyclicPart`,
  `IsCyclicRel`: digraphs, orbitals, strong connectivity, and cyclic subrelations.

## Main results

- `corank_add_one_eq_ncard_preimage_duplicateState` (Eq. (6)): fiber cardinalities of a one-point
  singular.
- `isSimpleSingular_iff_isOnePointSingular_and_ncard_two`: characterization of simple singulars.
- `existsUnique_cycleState_of_isOnePointSingular`: existence and uniqueness of the cycle state
  `c_f ∈ f⁻¹(d_f) ∩ im(f)` in the same `f`-cycle as `d_f`.
- `augments_of_isOnePointSingular` (Lemma 4): a one-point singular `f` augments `T` whenever
  `d_f ∈ T` and `coim(f) ⊈ T`.
- `equivalence_reflTransGen_of_isCyclicRel`: reachability in a cyclic relation is an equivalence
  relation.
-/

public section

namespace Papers.arxiv_2309_08321

universe u

section OnePointSingular

/-- The unique duplicate state `d_f` of a one-point singular `f` (Section 6). -/
noncomputable def duplicateState {S : Type u} {f : Transform S} (hf : IsOnePointSingular f) : S :=
  (isOnePointSingular_iff.mp hf).2.choose

/-- Every pair of distinct states merged by a one-point singular `f` maps to `duplicateState hf`. -/
theorem eval_eq_duplicateState {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    {s t : S} (heq : eval f s = eval f t) (hne : s ≠ t) :
    eval f s = duplicateState hf :=
  (isOnePointSingular_iff.mp hf).2.choose_spec s t heq hne

/-- Uniqueness of the duplicate state of a one-point singular on a finite state set. -/
theorem duplicateState_unique {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) {d : S}
    (hd : ∀ s t : S, eval f s = eval f t → s ≠ t → eval f s = d) :
    d = duplicateState hf := by
  obtain ⟨s, t, hne, hst⟩ := isSingular_iff_exists_merge.mp (isOnePointSingular_iff.mp hf).1
  rw [← hd s t hst hne, eval_eq_duplicateState hf hst hne]

/-- The duplicate state lies in `im(f)` and has preimage of cardinality at least `2`. -/
theorem two_le_ncard_preimage_duplicateState {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) :
    2 ≤ (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard := by
  obtain ⟨s, t, hne, hst⟩ := isSingular_iff_exists_merge.mp (isOnePointSingular_iff.mp hf).1
  have hsd : eval f s = duplicateState hf := eval_eq_duplicateState hf hst hne
  have htd : eval f t = duplicateState hf := hst.symm.trans hsd
  have hsub : ({s, t} : Set S) ⊆ eval f ⁻¹' ({duplicateState hf} : Set S) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hsd
    · exact htd
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hle

/-- The duplicate state of a one-point singular lies in its image. -/
theorem duplicateState_mem_imageSet {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) :
    duplicateState hf ∈ imageSet f := by
  have hpos : 0 < (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard :=
    lt_of_lt_of_le (by omega) (two_le_ncard_preimage_duplicateState hf)
  obtain ⟨s, hs⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact mem_imageSet_iff.mpr ⟨s, hs⟩

/-- A one-point singular exists only when `2 ≤ |S|`. -/
theorem two_le_card_of_isOnePointSingular {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) :
    2 ≤ Nat.card S := by
  calc
    2 ≤ (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard :=
        two_le_ncard_preimage_duplicateState hf
    _ ≤ Nat.card S := Set.ncard_le_card _

/-- The set `I_f = im(f) \ {d_f}` of image states with singleton preimage (Section 6). -/
noncomputable def injectiveStates {S : Type u} {f : Transform S}
    (hf : IsOnePointSingular f) : Set S :=
  imageSet f \ {duplicateState hf}

theorem mem_injectiveStates_iff {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    {s : S} :
    s ∈ injectiveStates hf ↔ s ∈ imageSet f ∧ s ≠ duplicateState hf :=
  Iff.rfl

/-- Equation (6a): every excluded state `s ∈ coim(f)` has empty preimage. -/
theorem ncard_preimage_singleton_of_mem_coimageSet {S : Type u} {f : Transform S} {s : S}
    (hs : s ∈ coimageSet f) :
    (eval f ⁻¹' ({s} : Set S)).ncard = 0 := by
  have hempty : eval f ⁻¹' ({s} : Set S) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact mem_coimageSet_iff.mp hs x
  rw [hempty, Set.ncard_empty]

/-- Equation (6c): every state `s ∈ I_f = im(f) \ {d_f}` has preimage of cardinality `1`. -/
theorem ncard_preimage_singleton_of_mem_injectiveStates {S : Type u} {f : Transform S}
    (hf : IsOnePointSingular f) {s : S} (hs : s ∈ injectiveStates hf) :
    (eval f ⁻¹' ({s} : Set S)).ncard = 1 := by
  obtain ⟨him, hne⟩ := (mem_injectiveStates_iff hf).mp hs
  obtain ⟨x, hx⟩ := mem_imageSet_iff.mp him
  have heq : eval f ⁻¹' ({s} : Set S) = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hyx
      have hd := eval_eq_duplicateState hf (hy.trans hx.symm) hyx
      exact hne (hy.symm.trans hd)
    · rintro rfl
      exact hx
  rw [heq, Set.ncard_singleton]

/-- Fiber decomposition of preimage cardinality on a finite state set. -/
theorem ncard_preimage_eq_sum_fibers {S : Type u} [Finite S] (f : Transform S)
    (T : Set S) :
    (eval f ⁻¹' T).ncard =
      ∑ y ∈ (Set.toFinite T).toFinset, (eval f ⁻¹' ({y} : Set S)).ncard := by
  classical
  have := Fintype.ofFinite S
  have h1 : (eval f ⁻¹' T).ncard = ((Set.toFinite (eval f ⁻¹' T)).toFinset).card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  rw [h1]
  have hbi : (Set.toFinite (eval f ⁻¹' T)).toFinset =
      ((Set.toFinite T).toFinset).biUnion
        (fun y ↦ (Set.toFinite (eval f ⁻¹' ({y} : Set S))).toFinset) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_biUnion,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨eval f x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- Equation (6b): for a one-point singular `f`, `|coim(f)| + 1 = |(d_f)f⁻¹|`. -/
theorem corank_add_one_eq_ncard_preimage_duplicateState {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) :
    corank f + 1 = (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard := by
  classical
  have hsum := ncard_preimage_eq_sum_fibers f Set.univ
  rw [Set.preimage_univ, Set.ncard_univ] at hsum
  have hd_mem : duplicateState hf ∈ (Set.toFinite (Set.univ : Set S)).toFinset := by
    simp only [Set.Finite.mem_toFinset, Set.mem_univ]
  have hsplit : ∑ y ∈ (Set.toFinite (Set.univ : Set S)).toFinset,
        (eval f ⁻¹' ({y} : Set S)).ncard =
      (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard +
        ∑ y ∈ ((Set.toFinite (Set.univ : Set S)).toFinset).erase (duplicateState hf),
          (eval f ⁻¹' ({y} : Set S)).ncard :=
    (Finset.add_sum_erase _ _ hd_mem).symm
  have hrest : ∑ y ∈ ((Set.toFinite (Set.univ : Set S)).toFinset).erase (duplicateState hf),
        (eval f ⁻¹' ({y} : Set S)).ncard =
      (injectiveStates hf).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hsub : (Set.toFinite (injectiveStates hf)).toFinset ⊆
        ((Set.toFinite (Set.univ : Set S)).toFinset).erase (duplicateState hf) := by
      intro y hy
      rw [Set.Finite.mem_toFinset, mem_injectiveStates_iff] at hy
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hy.2, trivial⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Set.Finite.mem_toFinset] at hy
      exact ncard_preimage_singleton_of_mem_injectiveStates hf hy
    · intro y hy hnot
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
      rw [Set.Finite.mem_toFinset, mem_injectiveStates_iff] at hnot
      have hco : y ∈ coimageSet f := by
        rw [coimageSet_eq_compl_imageSet, Set.mem_compl_iff]
        intro him
        exact hnot ⟨him, hy.1⟩
      exact ncard_preimage_singleton_of_mem_coimageSet hco
  have him_split : (injectiveStates hf).ncard + 1 = rank f := by
    rw [rank_eq_ncard_imageSet, injectiveStates]
    exact Set.ncard_sdiff_singleton_add_one (duplicateState_mem_imageSet hf) (Set.toFinite _)
  have hrc := rank_add_corank f
  omega

/-- Every simple singular (`crk(f) = 1`) is a one-point singular with `|(d_f)f⁻¹| = 2`. -/
theorem isOnePointSingular_of_isSimpleSingular {S : Type u} [Finite S] {f : Transform S}
    (hf : IsSimpleSingular f) :
    IsOnePointSingular f := by
  classical
  have hcrk : corank f = 1 := isSimpleSingular_iff.mp hf
  have hsing : IsSingular f := isSingular_iff_corank_ne_zero.mpr (by omega)
  obtain ⟨u, v, huv, hfu⟩ := isSingular_iff_exists_merge.mp hsing
  rw [isOnePointSingular_iff]
  refine ⟨hsing, eval f u, fun s t hst hne ↦ ?_⟩
  by_contra hdiff
  set d₁ := eval f u
  set d₂ := eval f s
  have h12 : d₁ ≠ d₂ := Ne.symm hdiff
  have hcard1 : 2 ≤ (eval f ⁻¹' ({d₁} : Set S)).ncard := by
    have hsub : ({u, v} : Set S) ⊆ eval f ⁻¹' ({d₁} : Set S) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact rfl
      · exact hfu.symm
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair huv] at hle
  have hcard2 : 2 ≤ (eval f ⁻¹' ({d₂} : Set S)).ncard := by
    have hsub : ({s, t} : Set S) ⊆ eval f ⁻¹' ({d₂} : Set S) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact rfl
      · exact hst.symm
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne] at hle
  have hsum := ncard_preimage_eq_sum_fibers f (imageSet f)
  have hpre_im : eval f ⁻¹' imageSet f = Set.univ := by
    ext x
    simp only [Set.mem_preimage, mem_imageSet_iff, Set.mem_univ, iff_true]
    exact ⟨x, rfl⟩
  rw [hpre_im, Set.ncard_univ] at hsum
  have him_fin := Set.toFinite (imageSet f)
  have hd1_mem : d₁ ∈ him_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact mem_imageSet_iff.mpr ⟨u, rfl⟩
  have hd2_mem : d₂ ∈ him_fin.toFinset.erase d₁ := by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨Ne.symm h12, mem_imageSet_iff.mpr ⟨s, rfl⟩⟩
  have hge_one : ∀ y ∈ (him_fin.toFinset.erase d₁).erase d₂,
      1 ≤ (eval f ⁻¹' ({y} : Set S)).ncard := by
    intro y hy
    have hy' : y ∈ imageSet f := by
      rw [Finset.mem_erase, Finset.mem_erase, Set.Finite.mem_toFinset] at hy
      exact hy.2.2
    obtain ⟨w, hw⟩ := mem_imageSet_iff.mp hy'
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩)
  have hsum_ge :
      ((him_fin.toFinset.erase d₁).erase d₂).card ≤
        ∑ y ∈ (him_fin.toFinset.erase d₁).erase d₂, (eval f ⁻¹' ({y} : Set S)).ncard := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hge_one
  have hsplit1 : ∑ y ∈ him_fin.toFinset, (eval f ⁻¹' ({y} : Set S)).ncard =
      (eval f ⁻¹' ({d₁} : Set S)).ncard +
        ∑ y ∈ him_fin.toFinset.erase d₁, (eval f ⁻¹' ({y} : Set S)).ncard :=
    (Finset.add_sum_erase _ _ hd1_mem).symm
  have hsplit2 : ∑ y ∈ him_fin.toFinset.erase d₁, (eval f ⁻¹' ({y} : Set S)).ncard =
      (eval f ⁻¹' ({d₂} : Set S)).ncard +
        ∑ y ∈ (him_fin.toFinset.erase d₁).erase d₂, (eval f ⁻¹' ({y} : Set S)).ncard :=
    (Finset.add_sum_erase _ _ hd2_mem).symm
  have hcard_er : ((him_fin.toFinset.erase d₁).erase d₂).card + 2 = rank f := by
    rw [Finset.card_erase_of_mem hd2_mem, Finset.card_erase_of_mem hd1_mem]
    have h2le : 2 ≤ him_fin.toFinset.card := by
      have hpair : ({d₁, d₂} : Finset S) ⊆ him_fin.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hd1_mem
        · exact (Finset.mem_erase.mp hd2_mem).2
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair h12] at this
    have hreq : him_fin.toFinset.card = rank f := by
      rw [rank_eq_ncard_imageSet, Set.ncard_eq_toFinset_card _ him_fin]
    omega
  have hrc := rank_add_corank f
  omega

/-- A transformation is a simple singular iff it is a one-point singular whose duplicate state
has preimage of size `2`. -/
theorem isSimpleSingular_iff_isOnePointSingular_and_ncard_two {S : Type u} [Finite S]
    {f : Transform S} :
    IsSimpleSingular f ↔
      ∃ hf : IsOnePointSingular f, (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard = 2 := by
  constructor
  · intro hf
    have hop := isOnePointSingular_of_isSimpleSingular hf
    refine ⟨hop, ?_⟩
    have h := corank_add_one_eq_ncard_preimage_duplicateState hop
    rw [isSimpleSingular_iff] at hf
    omega
  · rintro ⟨hop, h2⟩
    have h := corank_add_one_eq_ncard_preimage_duplicateState hop
    rw [isSimpleSingular_iff]
    omega

/-- Existence and uniqueness of the cycle state `c_f ∈ f⁻¹(d_f) ∩ im(f)` lying in the same
`f`-cycle as `d_f` (Section 6). -/
theorem existsUnique_cycleState_of_isOnePointSingular {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) :
    ∃! c : S, eval f c = duplicateState hf ∧
      ∃ m : ℕ, 0 < m ∧ (eval f)^[m] (duplicateState hf) = c := by
  classical
  have := Fintype.ofFinite S
  have hrep : ∃ i j : ℕ, i < j ∧
      (eval f)^[i] (duplicateState hf) = (eval f)^[j] (duplicateState hf) := by
    have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ (eval f)^[n] (duplicateState hf)) :=
      fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  have hper : ∃ q : ℕ, 0 < q ∧ (eval f)^[q] (duplicateState hf) = duplicateState hf := by
    obtain ⟨i, j, hij, heq⟩ := hrep
    induction i generalizing j with
    | zero => exact ⟨j, hij, heq.symm⟩
    | succ i ih =>
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have heq' : eval f ((eval f)^[i] (duplicateState hf)) =
          eval f ((eval f)^[j'] (duplicateState hf)) := by
        simpa only [Function.iterate_succ_apply'] using heq
      by_cases hsame : (eval f)^[i] (duplicateState hf) = (eval f)^[j'] (duplicateState hf)
      · exact ih j' (by omega) hsame
      · have hd := eval_eq_duplicateState hf heq' hsame
        have hstep : (eval f)^[i + 1] (duplicateState hf) = duplicateState hf := by
          simpa only [Function.iterate_succ_apply'] using hd
        exact ⟨i + 1, Nat.succ_pos i, hstep⟩
  set p₀ := Nat.find hper
  have hp₀_spec : 0 < p₀ ∧ (eval f)^[p₀] (duplicateState hf) = duplicateState hf :=
    Nat.find_spec hper
  set c := (eval f)^[p₀ - 1] (duplicateState hf)
  have hfc : eval f c = duplicateState hf := by
    have h := hp₀_spec.2
    rw [← Nat.sub_add_cancel hp₀_spec.1, Function.iterate_succ_apply'] at h
    exact h
  have hcm : ∃ m : ℕ, 0 < m ∧ (eval f)^[m] (duplicateState hf) = c := by
    refine ⟨p₀ - 1 + p₀, by omega, ?_⟩
    rw [Function.iterate_add_apply, hp₀_spec.2]
  refine ⟨c, ⟨hfc, hcm⟩, ?_⟩
  rintro c' ⟨hfc', m, hm_pos, hcm'⟩
  have hm_per : ∀ k : ℕ, (eval f)^[k] (duplicateState hf) =
      (eval f)^[k % p₀] (duplicateState hf) := by
    intro k
    have hdiv : ∀ q : ℕ, (eval f)^[q * p₀] (duplicateState hf) = duplicateState hf := by
      intro q
      induction q with
      | zero => simp only [zero_mul, Function.iterate_zero, id_eq]
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hp₀_spec.2, ih]
    conv_lhs => rw [← Nat.div_add_mod k p₀, add_comm, mul_comm, Function.iterate_add_apply, hdiv]
  have hmod_step : (eval f)^[m % p₀ + 1] (duplicateState hf) = duplicateState hf := by
    rw [Function.iterate_succ_apply', ← hm_per m, hcm', hfc']
  have hlt : m % p₀ < p₀ := Nat.mod_lt m hp₀_spec.1
  have hge : p₀ ≤ m % p₀ + 1 := Nat.find_min' hper ⟨Nat.succ_pos _, hmod_step⟩
  have hmod_eq : m % p₀ = p₀ - 1 := by omega
  rw [← hcm', hm_per m, hmod_eq]

/-- Lemma 4: if `d_f ∈ T` and `coim(f) ⊈ T`, then the one-point singular `f` augments `T`. -/
theorem augments_of_isOnePointSingular {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) {T : Set S}
    (hd : duplicateState hf ∈ T) (hco : ¬ coimageSet f ⊆ T) :
    Augments f T := by
  classical
  rw [augments_iff, ncard_preimage_eq_sum_fibers f T]
  have hT_fin := Set.toFinite T
  have hd_mem : duplicateState hf ∈ hT_fin.toFinset := (Set.Finite.mem_toFinset hT_fin).mpr hd
  have hsplit : ∑ y ∈ hT_fin.toFinset, (eval f ⁻¹' ({y} : Set S)).ncard =
      (eval f ⁻¹' ({duplicateState hf} : Set S)).ncard +
        ∑ y ∈ hT_fin.toFinset.erase (duplicateState hf), (eval f ⁻¹' ({y} : Set S)).ncard :=
    (Finset.add_sum_erase _ _ hd_mem).symm
  have hrest : ∑ y ∈ hT_fin.toFinset.erase (duplicateState hf),
        (eval f ⁻¹' ({y} : Set S)).ncard =
      (T ∩ injectiveStates hf).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hsub : (Set.toFinite (T ∩ injectiveStates hf)).toFinset ⊆
        hT_fin.toFinset.erase (duplicateState hf) := by
      intro y hy
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_injectiveStates_iff] at hy
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hy.2.2, hy.1⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Set.Finite.mem_toFinset] at hy
      exact ncard_preimage_singleton_of_mem_injectiveStates hf hy.2
    · intro y hy hnot
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_injectiveStates_iff] at hnot
      have hco_y : y ∈ coimageSet f := by
        rw [coimageSet_eq_compl_imageSet, Set.mem_compl_iff]
        intro him
        exact hnot ⟨hy.2, him, hy.1⟩
      exact ncard_preimage_singleton_of_mem_coimageSet hco_y
  have hT_decomp : T.ncard =
      (T ∩ coimageSet f).ncard + 1 + (T ∩ injectiveStates hf).ncard := by
    have hpart : T = (T ∩ coimageSet f) ∪
        (insert (duplicateState hf) (T ∩ injectiveStates hf)) := by
      ext y
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, mem_injectiveStates_iff,
        coimageSet_eq_compl_imageSet, Set.mem_compl_iff]
      constructor
      · intro hy
        by_cases him : y ∈ imageSet f
        · by_cases hyd : y = duplicateState hf
          · exact Or.inr (Or.inl hyd)
          · exact Or.inr (Or.inr ⟨hy, him, hyd⟩)
        · exact Or.inl ⟨hy, him⟩
      · rintro (⟨hy, _⟩ | rfl | ⟨hy, _, _⟩)
        · exact hy
        · exact hd
        · exact hy
    have hdisj : Disjoint (T ∩ coimageSet f)
        (insert (duplicateState hf) (T ∩ injectiveStates hf)) := by
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hy_notim : y ∉ imageSet f := by
        rw [Set.mem_inter_iff, coimageSet_eq_compl_imageSet, Set.mem_compl_iff] at hy₁
        exact hy₁.2
      rcases hy₂ with rfl | ⟨_, him, _⟩
      · exact hy_notim (duplicateState_mem_imageSet hf)
      · exact hy_notim him
    have hd_notmem : duplicateState hf ∉ T ∩ injectiveStates hf := fun h ↦ h.2.2 rfl
    conv_lhs => rw [hpart]
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_insert_of_notMem hd_notmem (Set.toFinite _)]
    omega
  have hco_lt : (T ∩ coimageSet f).ncard < corank f := by
    rw [corank_eq_ncard_coimageSet]
    obtain ⟨e, he_co, he_notT⟩ : ∃ e ∈ coimageSet f, e ∉ T := by
      by_contra hall
      push Not at hall
      exact hco hall
    have hsub : T ∩ coimageSet f ⊆ coimageSet f \ {e} := by
      intro y hy
      refine ⟨hy.2, ?_⟩
      rintro rfl
      exact he_notT hy.1
    calc
      (T ∩ coimageSet f).ncard ≤ (coimageSet f \ {e}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ < (coimageSet f).ncard := Set.ncard_sdiff_singleton_lt_of_mem he_co (Set.toFinite _)
  have hk := corank_add_one_eq_ncard_preimage_duplicateState hf
  omega

end OnePointSingular

section PermutationsAndRelations

/-- The inverse transformation of a permutation `f`. -/
noncomputable def permInv {S : Type u} {f : Transform S} (hf : IsPermutation f) : Transform S :=
  ofFun (Equiv.ofBijective (eval f) (isPermutation_iff.mp hf)).symm

theorem eval_permInv_eval {S : Type u} {f : Transform S} (hf : IsPermutation f) (s : S) :
    eval (permInv hf) (eval f s) = s := by
  rw [permInv, eval_ofFun]
  exact (Equiv.ofBijective (eval f) (isPermutation_iff.mp hf)).symm_apply_apply s

theorem eval_eval_permInv {S : Type u} {f : Transform S} (hf : IsPermutation f) (s : S) :
    eval f (eval (permInv hf) s) = s := by
  rw [permInv, eval_ofFun]
  exact (Equiv.ofBijective (eval f) (isPermutation_iff.mp hf)).apply_symm_apply s

theorem mul_permInv {S : Type u} {f : Transform S} (hf : IsPermutation f) :
    f * permInv hf = 1 :=
  transform_ext fun s ↦ by rw [eval_mul, eval_permInv_eval, eval_one]

theorem permInv_mul {S : Type u} {f : Transform S} (hf : IsPermutation f) :
    permInv hf * f = 1 :=
  transform_ext fun s ↦ by rw [eval_mul, eval_eval_permInv, eval_one]

theorem isPermutation_permInv {S : Type u} {f : Transform S} (hf : IsPermutation f) :
    IsPermutation (permInv hf) := by
  rw [isPermutation_iff]
  have heq : eval (permInv hf) =
      ⇑(Equiv.ofBijective (eval f) (isPermutation_iff.mp hf)).symm :=
    funext fun s ↦ eval_ofFun _ s
  rw [heq]
  exact Equiv.bijective _

theorem ncard_preimage_eq_of_isPermutation {S : Type u} {g : Transform S}
    (hg : IsPermutation g) (T : Set S) :
    (eval g ⁻¹' T).ncard = T.ncard := by
  have hbij := isPermutation_iff.mp hg
  exact Set.ncard_preimage_of_injective_subset_range hbij.1
    (by rw [Set.range_eq_univ.mpr hbij.2]; exact Set.subset_univ T)

/-- A transformation submonoid whose elements are all permutations (hence a finite permutation
group when `S` is finite). -/
def IsPermSubmonoid {S : Type u} (G : Submonoid (Transform S)) : Prop :=
  ∀ g ∈ G, IsPermutation g

theorem isPermSubmonoid_iff {S : Type u} {G : Submonoid (Transform S)} :
    IsPermSubmonoid G ↔ ∀ g ∈ G, IsPermutation g :=
  Iff.rfl

theorem isPermSubmonoid_closure {S : Type u} {Y : Set (Transform S)}
    (hY : ∀ g ∈ Y, IsPermutation g) :
    IsPermSubmonoid (Submonoid.closure Y) := by
  intro g hg
  exact Submonoid.closure_induction (fun x hx ↦ hY x hx) isPermutation_one
    (fun _ _ _ _ hx hy ↦ isPermutation_mul hx hy) hg

/-- On a finite state set, every permutation in a submonoid `M` has its inverse in `M`. -/
theorem permInv_mem_submonoid {S : Type u} [Finite S] {M : Submonoid (Transform S)}
    {g : Transform S} (hgM : g ∈ M) (hg : IsPermutation g) :
    permInv hg ∈ M := by
  have : Finite (Transform S) := Finite.of_equiv (S → S) MulOpposite.opEquiv
  have hinv_pow : ∀ a : ℕ, IsPermutation (g ^ a) := by
    intro a
    induction a with
    | zero => simpa only [pow_zero] using isPermutation_one
    | succ a ih => simpa only [pow_succ] using isPermutation_mul ih hg
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ g ^ n) :=
    fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hpow_one : ∃ k : ℕ, 0 < k ∧ g ^ k = 1 := by
    have hcancel : ∀ a b : ℕ, a < b → g ^ a = g ^ b → g ^ (b - a) = 1 := by
      intro a b hab h
      have hmul : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, h]
      calc
        g ^ (b - a) = permInv (hinv_pow a) * (g ^ a * g ^ (b - a)) := by
          rw [← mul_assoc, permInv_mul, one_mul]
        _ = permInv (hinv_pow a) * (g ^ a * 1) := by rw [hmul]
        _ = 1 := by rw [mul_one, permInv_mul]
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨j - i, by omega, hcancel i j hlt hij_eq⟩
    · exact ⟨i - j, by omega, hcancel j i hgt hij_eq.symm⟩
  obtain ⟨k, hk_pos, hk_eq⟩ := hpow_one
  have heq : permInv hg = g ^ (k - 1) := by
    have hk' : g * g ^ (k - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos, hk_eq]
    calc
      permInv hg = permInv hg * (g * g ^ (k - 1)) := by rw [hk', mul_one]
      _ = g ^ (k - 1) := by rw [← mul_assoc, permInv_mul, one_mul]
  rw [heq]
  exact M.pow_mem hgM (k - 1)

/-- The image `(ρ)H = { ((a)g, (b)g) : (a, b) ∈ ρ, g ∈ H }` of a binary relation `ρ` under a set
of transformations `H`. -/
def relImage {S : Type u} (ρ : S → S → Prop) (H : Set (Transform S)) (u v : S) : Prop :=
  ∃ a b : S, ρ a b ∧ ∃ g ∈ H, eval g a = u ∧ eval g b = v

theorem relImage_iff {S : Type u} {ρ : S → S → Prop} {H : Set (Transform S)} {u v : S} :
    relImage ρ H u v ↔ ∃ a b : S, ρ a b ∧ ∃ g ∈ H, eval g a = u ∧ eval g b = v :=
  Iff.rfl

/-- The orbital `(s, t)G = { ((s)g, (t)g) : g ∈ G }` of a pair `(s, t)` under `G`. -/
def orbital {S : Type u} (G : Submonoid (Transform S)) (s t : S) (u v : S) : Prop :=
  ∃ g ∈ G, eval g s = u ∧ eval g t = v

theorem orbital_iff {S : Type u} {G : Submonoid (Transform S)} {s t u v : S} :
    orbital G s t u v ↔ ∃ g ∈ G, eval g s = u ∧ eval g t = v :=
  Iff.rfl

/-- The digraph `Γ(ρ) = (S, ρ)` associated to a binary relation `ρ` on `S`. -/
def toDigraph {S : Type u} (ρ : S → S → Prop) : Digraph S :=
  ⟨ρ⟩

@[simp]
theorem toDigraph_adj {S : Type u} (ρ : S → S → Prop) (u v : S) :
    (toDigraph ρ).Adj u v ↔ ρ u v :=
  Iff.rfl

/-- A binary relation `ρ` (and its digraph `Γ(ρ)`) is strongly connected if its reflexive-transitive
closure is universal (`∀ u v, ReflTransGen ρ u v`). -/
def IsStronglyConnected {S : Type u} (ρ : S → S → Prop) : Prop :=
  ∀ u v : S, Relation.ReflTransGen ρ u v

theorem isStronglyConnected_iff {S : Type u} {ρ : S → S → Prop} :
    IsStronglyConnected ρ ↔ ∀ u v : S, Relation.ReflTransGen ρ u v :=
  Iff.rfl

theorem isStronglyConnected_mono {S : Type u} {ρ σ : S → S → Prop}
    (hle : ∀ u v, ρ u v → σ u v) (hρ : IsStronglyConnected ρ) :
    IsStronglyConnected σ :=
  fun u v ↦ Relation.ReflTransGen.mono hle _ _ (hρ u v)

/-- On any state set with at least two states, strong connectivity via `ReflTransGen` coincides
with universality of the strict transitive closure `TransGen`. -/
theorem isStronglyConnected_iff_transGen {S : Type u} [Nontrivial S] {ρ : S → S → Prop} :
    IsStronglyConnected ρ ↔ ∀ u v : S, Relation.TransGen ρ u v := by
  constructor
  · intro hsc u v
    by_cases huv : u = v
    · subst huv
      obtain ⟨w, hwu⟩ := exists_ne u
      have h1 : Relation.TransGen ρ u w :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp (hsc u w)).resolve_left hwu
      have h2 : Relation.TransGen ρ w u :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp (hsc w u)).resolve_left (Ne.symm hwu)
      exact h1.trans h2
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp (hsc u v)).resolve_left (Ne.symm huv)
  · intro ht u v
    exact (ht u v).to_reflTransGen

/-- An arc `(s, t)` is cyclic in `ρ` if `(s, t) ∈ ρ` and `s` is reachable from `t` in `Γ(ρ)`. -/
def IsCyclicPair {S : Type u} (ρ : S → S → Prop) (s t : S) : Prop :=
  ρ s t ∧ Relation.ReflTransGen ρ t s

theorem isCyclicPair_iff {S : Type u} {ρ : S → S → Prop} {s t : S} :
    IsCyclicPair ρ s t ↔ ρ s t ∧ Relation.ReflTransGen ρ t s :=
  Iff.rfl

/-- The cyclic part `C(ρ)` of a binary relation `ρ`: the set of all cyclic pairs of `ρ`. -/
def cyclicPart {S : Type u} (ρ : S → S → Prop) (s t : S) : Prop :=
  IsCyclicPair ρ s t

theorem cyclicPart_iff {S : Type u} {ρ : S → S → Prop} {s t : S} :
    cyclicPart ρ s t ↔ IsCyclicPair ρ s t :=
  Iff.rfl

/-- A relation `ρ` is cyclic if every pair in `ρ` lies on a directed cycle of `Γ(ρ)`. -/
def IsCyclicRel {S : Type u} (ρ : S → S → Prop) : Prop :=
  ∀ s t : S, ρ s t → IsCyclicPair ρ s t

theorem isCyclicRel_cyclicPart {S : Type u} (ρ : S → S → Prop) :
    IsCyclicRel (cyclicPart ρ) := by
  intro s t hst
  obtain ⟨hρst, hpath⟩ := (cyclicPart_iff.mp hst)
  refine isCyclicPair_iff.mpr ⟨hst, ?_⟩
  have hcycle : ∀ a b, Relation.ReflTransGen ρ a b →
      Relation.ReflTransGen ρ b a → Relation.ReflTransGen (cyclicPart ρ) a b := by
    intro a b hab hba
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      have hxa : Relation.ReflTransGen ρ x a :=
        Relation.ReflTransGen.head hxy hba
      have hyx : Relation.ReflTransGen ρ y x :=
        hba.trans (‹Relation.ReflTransGen ρ a x›)
      exact Relation.ReflTransGen.tail (ih hxa) (cyclicPart_iff.mpr ⟨hxy, hyx⟩)
  exact hcycle t s hpath (Relation.ReflTransGen.single hρst)

theorem isCyclicRel_union {S : Type u} {ρ σ : S → S → Prop}
    (hρ : IsCyclicRel ρ) (hσ : IsCyclicRel σ) :
    IsCyclicRel (fun u v ↦ ρ u v ∨ σ u v) := by
  intro u v huv
  rcases huv with h | h
  · obtain ⟨_, hback⟩ := isCyclicPair_iff.mp (hρ u v h)
    exact isCyclicPair_iff.mpr
      ⟨Or.inl h, Relation.ReflTransGen.mono (fun _ _ ↦ Or.inl) _ _ hback⟩
  · obtain ⟨_, hback⟩ := isCyclicPair_iff.mp (hσ u v h)
    exact isCyclicPair_iff.mpr
      ⟨Or.inr h, Relation.ReflTransGen.mono (fun _ _ ↦ Or.inr) _ _ hback⟩

theorem isCyclicRel_relImage {S : Type u} {ρ : S → S → Prop} {Y : Set (Transform S)}
    (hρ : IsCyclicRel ρ) :
    IsCyclicRel (relImage ρ Y) := by
  intro u v huv
  obtain ⟨a, b, hab, g, hgY, rfl, rfl⟩ := relImage_iff.mp huv
  obtain ⟨_, hback⟩ := isCyclicPair_iff.mp (hρ a b hab)
  refine isCyclicPair_iff.mpr ⟨huv, ?_⟩
  have hlift : Relation.ReflTransGen ρ ≤
      Function.onFun (Relation.ReflTransGen (relImage ρ Y)) (eval g) :=
    Relation.ReflTransGen.lift (eval g) fun x y hxy ↦
      relImage_iff.mpr ⟨x, y, hxy, g, hgY, rfl, rfl⟩
  exact hlift b a hback

/-- For a cyclic relation `ρ`, reachability `ReflTransGen ρ` is an equivalence relation whose
classes are the strongly connected components of `Γ(ρ)`. -/
theorem equivalence_reflTransGen_of_isCyclicRel {S : Type u} {ρ : S → S → Prop}
    (hρ : IsCyclicRel ρ) :
    Equivalence (Relation.ReflTransGen ρ) := by
  refine ⟨fun _ ↦ Relation.ReflTransGen.refl, ?_, fun h₁ h₂ ↦ h₁.trans h₂⟩
  intro a b hab
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    exact ((isCyclicPair_iff.mp (hρ x y hxy)).2).trans ih

end PermutationsAndRelations

end Papers.arxiv_2309_08321
