module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table
public import Papers.arxiv_2309_14441.IdealAHU
public import Papers.arxiv_2309_14441.PrimesAndSieve

import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`PrimesAHU`): Correctness, Prime-Index Bounds, and FKS Hashing Bridge

This module formalizes Section 3.1 and Section 3.2(i) of Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`):

- **Algorithm 2 (`PrimesAHU`, `main.tex:415-438`)**: computable level-by-level colouring replacing
  child-colour multisets with products of primes `N(u) = ∏_{v ∈ C(u)} c(v)` and allocating fresh
  primes via Algorithm 3 (`nextPrime`), carrying the segmented sieve state across levels.
- **Correctness (`primesAHU_eq_true_iff`)**: `primesAHU` outputs `true` iff `T₁ ≃ T₂`, proved via
  `multiset_prod_eq_iff_of_prime` (Fundamental Theorem of Arithmetic) and `nextPrime_spec`.
- **Prime-index & sieve bounds (`primesAHURun_self_prime_bound`)**: on `T₁ = T₂ = T`, every prime
  assigned is `≤ p_{W(T) + 1}` and the final sieve bound satisfies
  `N_sieve ≤ max 16 (2 * p_{W(T) + 1})`, together with a 2-node witness
  (`primesAHU_twoNode_assigns_three`) illustrating the off-by-one prime reservation `f(1) = 2`
  when a width-maximizing level contains no leaves (`main.tex:425, 478, 545`).
- **FKS Perfect Hashing Bridge (`fks_lookup_level_products`)**: directly links Section 3.2(i)
  (`main.tex:472-474`) to `CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table`
  (`O(1)` lookup in at most 3 memory queries and linear table size `≤ 5 n + 2`).

## Main definitions

- `Papers.arxiv_2309_14441.buildPrimeDict`, `Papers.arxiv_2309_14441.childColorProd`,
  `Papers.arxiv_2309_14441.primesAHURun`, `Papers.arxiv_2309_14441.primesAHU`: Algorithm 2.

## Main results

- `Papers.arxiv_2309_14441.primesAHU_eq_true_iff`: correctness of Algorithm 2 (`main.tex:419`).
- `Papers.arxiv_2309_14441.primesAHURun_self_prime_bound`: exact sieve and prime bounds for
  `PrimesAHU` on `(T, T)`.
- `Papers.arxiv_2309_14441.primesAHU_twoNode_assigns_three`: witness that Algorithm 2 assigns
  `p_2 = 3 > 2 = p_{W(T)}` on the 2-node tree `starRootedGraph 1` because `1 ↦ 2` is pre-reserved.
- `Papers.arxiv_2309_14441.fks_lookup_level_products`: FKS `O(1)` lookup & space guarantee
  for integer prime-product dictionaries (`main.tex:472-474`).
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph

/-! ### 1. Computable Prime-Dictionary Assignment (Algorithm 2 Lines 6–13) -/

section PrimeDict

private def primeDictStep (acc : SieveState × List (ℕ × ℕ) × ℕ) (x : ℕ) :
    SieveState × List (ℕ × ℕ) × ℕ :=
  match dictLookup acc.2.1 x with
  | some _ => acc
  | none =>
    let res := nextPrime acc.1 acc.2.2
    (res.1, (x, res.2) :: acc.2.1, res.2)

/-- Process a list of prime-product keys `keys` left-to-right starting from dictionary `f : 1 ↦ 2`
and current prime `p = 2`, calling `nextPrime` (Algorithm 3) for each unseen key, matching lines
6–13 of Algorithm 2 (`main.tex:425-433`). Returns `(updatedSieve, dict, lastPrime)`. -/
def buildPrimeDict (st : SieveState) (keys : List ℕ) :
    SieveState × List (ℕ × ℕ) × ℕ :=
  keys.foldl primeDictStep (st, [(1, 2)], 2)

private structure PrimeDictInv (st : SieveState) (dict : List (ℕ × ℕ)) (p idx : ℕ) : Prop where
  valid : st.Valid
  idx_pos : 1 ≤ idx
  p_eq : p = nthPrimeOne idx
  p_mem : p ∈ st.primes
  mem_one : (1, 2) ∈ dict
  val_prime : ∀ q ∈ dict, q.2.Prime
  val_bound : ∀ q ∈ dict, ∃ j, 1 ≤ j ∧ j ≤ idx ∧ q.2 = nthPrimeOne j
  keys_nodup : (dict.map Prod.fst).Nodup
  vals_nodup : (dict.map Prod.snd).Nodup
  len_eq : dict.length = idx

private theorem primeDictInv_step {st : SieveState} {dict : List (ℕ × ℕ)} {p idx : ℕ}
    (h : PrimeDictInv st dict p idx) (x : ℕ) :
    let res := primeDictStep (st, dict, p) x
    ∃ idx', PrimeDictInv res.1 res.2.1 res.2.2 idx' ∧
      (∃ c, (x, c) ∈ res.2.1) ∧
      (∀ q ∈ dict, q ∈ res.2.1) ∧
      (∀ q ∈ res.2.1, q.1 = x ∨ q ∈ dict) ∧
      idx ≤ idx' ∧ idx' ≤ idx + 1 ∧
      res.1.nSieve ≤ max st.nSieve (2 * nthPrimeOne idx') := by
  dsimp only [primeDictStep]
  cases hlook : dictLookup dict x with
  | some c =>
    have hmem : (x, c) ∈ dict := (dictLookup_eq_some_iff h.keys_nodup).mp hlook
    exact ⟨idx, h, ⟨c, hmem⟩, fun _ hq ↦ hq, fun _ hq ↦ Or.inr hq, le_rfl, Nat.le_succ idx,
      le_max_left _ _⟩
  | none =>
    have hnot : ∀ c, (x, c) ∉ dict := dictLookup_eq_none_iff.mp hlook
    have hspec := nextPrime_spec h.valid h.idx_pos (h.p_eq ▸ h.p_mem)
    rw [← h.p_eq] at hspec
    rcases hspec with ⟨hval', hp', hmem', hns'⟩
    refine ⟨idx + 1, ?_, ⟨(nextPrime st p).2, List.mem_cons_self ..⟩,
      fun _ hq ↦ List.mem_cons_of_mem _ hq,
      fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr hq',
      Nat.le_succ idx, le_rfl, hns'⟩
    refine
      { valid := hval'
        idx_pos := by omega
        p_eq := hp'
        p_mem := hmem'
        mem_one := List.mem_cons_of_mem _ h.mem_one
        val_prime := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hp' ▸ prime_nthPrimeOne (idx + 1)
          · exact h.val_prime q hq'
        val_bound := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨idx + 1, by omega, le_rfl, hp'⟩
          · obtain ⟨j, hj1, hj2, hj3⟩ := h.val_bound q hq'
            exact ⟨j, hj1, by omega, hj3⟩
        keys_nodup := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
            exists_and_right, exists_eq_right, not_exists]
          exact ⟨hnot, h.keys_nodup⟩
        vals_nodup := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, h.vals_nodup⟩
          rintro ⟨q, hq, hqeq⟩
          obtain ⟨j, hj1, hj2, hqj⟩ := h.val_bound q hq
          have hlt := nthPrimeOne_lt_nthPrimeOne hj1 (by omega : j < idx + 1)
          rw [← hqj, ← hp'] at hlt
          exact absurd hqeq (ne_of_lt hlt)
        len_eq := by simp [h.len_eq] }

private theorem buildPrimeDict_inv {st : SieveState} (hst : st.Valid) (keys : List ℕ) :
    let res := buildPrimeDict st keys
    ∃ idx, PrimeDictInv res.1 res.2.1 res.2.2 idx ∧
      (∀ x ∈ keys, ∃ c, (x, c) ∈ res.2.1) ∧
      (∀ q ∈ res.2.1, q.1 = 1 ∨ q.1 ∈ keys) ∧
      idx ≤ keys.toFinset.card + 1 ∧
      res.1.nSieve ≤ max st.nSieve (2 * nthPrimeOne idx) := by
  have hfold : ∀ (init : SieveState × List (ℕ × ℕ) × ℕ) (idx0 : ℕ) (xs : List ℕ),
      PrimeDictInv init.1 init.2.1 init.2.2 idx0 →
      let res := xs.foldl primeDictStep init
      ∃ idx, PrimeDictInv res.1 res.2.1 res.2.2 idx ∧
        (∀ q ∈ init.2.1, q ∈ res.2.1) ∧
        (∀ x ∈ xs, ∃ c, (x, c) ∈ res.2.1) ∧
        (∀ q ∈ res.2.1, q ∈ init.2.1 ∨ q.1 ∈ xs) ∧
        idx0 ≤ idx ∧
        res.1.nSieve ≤ max init.1.nSieve (2 * nthPrimeOne idx) := by
    intro init idx0 xs
    induction xs generalizing init idx0 with
    | nil =>
      intro hinit
      exact ⟨idx0, hinit, fun _ hq ↦ hq, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ hq ↦ Or.inl hq, le_rfl, le_max_left _ _⟩
    | cons a tl ih =>
      intro hinit
      rcases init with ⟨st0, dict0, p0⟩
      obtain ⟨idx1, hinv1, ⟨ca, hmem_a⟩, hsub1, hsrc1, hge1, _, hns1⟩ := primeDictInv_step hinit a
      dsimp only at hinv1 hmem_a hsub1 hsrc1 hge1 hns1
      obtain ⟨idx2, hinv2, hsub2, hall2, hsrc2, hge2, hns2⟩ :=
        ih (primeDictStep (st0, dict0, p0) a) idx1 hinv1
      simp only [List.foldl_cons]
      refine ⟨idx2, hinv2, fun q hq ↦ hsub2 q (hsub1 q hq), ?_, ?_, le_trans hge1 hge2, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ca, hsub2 (x, ca) hmem_a⟩
        · exact hall2 x hx'
      · intro q hq
        rcases hsrc2 q hq with hq1 | hqtl
        · rcases hsrc1 q hq1 with hqa | hq0
          · exact Or.inr (hqa ▸ List.mem_cons_self ..)
          · exact Or.inl hq0
        · exact Or.inr (List.mem_cons_of_mem a hqtl)
      · have hp_mono : nthPrimeOne idx1 ≤ nthPrimeOne idx2 :=
          nthPrimeOne_le_nthPrimeOne hinv1.idx_pos hge2
        have hns1' : (primeDictStep (st0, dict0, p0) a).1.nSieve ≤
            max st0.nSieve (2 * nthPrimeOne idx2) :=
          hns1.trans (max_le_max_left _ (Nat.mul_le_mul_left 2 hp_mono))
        exact hns2.trans (max_le hns1' (le_max_right _ _))
  have hinit : PrimeDictInv st [(1, 2)] 2 1 :=
    { valid := hst
      idx_pos := le_rfl
      p_eq := by simp
      p_mem := (hst.mem_iff 2).mpr ⟨Nat.prime_two, by have := hst.sixteen_le; omega⟩
      mem_one := List.mem_cons_self ..
      val_prime := by
        intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact Nat.prime_two
      val_bound := by
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨1, le_rfl, le_rfl, by simp⟩
      keys_nodup := by simp
      vals_nodup := by simp
      len_eq := rfl }
  obtain ⟨idx, hinv, _, hall, hsrc, _, hns⟩ := hfold (st, [(1, 2)], 2) 1 keys hinit
  have hsrc' : ∀ q ∈ (buildPrimeDict st keys).2.1, q.1 = 1 ∨ q.1 ∈ keys := by
    intro q hq
    rcases hsrc q hq with hq0 | hqk
    · simp only [List.mem_singleton] at hq0; subst hq0; exact Or.inl rfl
    · exact Or.inr hqk
  have hidx_le : idx ≤ keys.toFinset.card + 1 := by
    rw [← hinv.len_eq]
    change (buildPrimeDict st keys).2.1.length ≤ keys.toFinset.card + 1
    have hmap_len : ((buildPrimeDict st keys).2.1.map Prod.fst).length =
        (buildPrimeDict st keys).2.1.length := List.length_map _
    have hnd : ((buildPrimeDict st keys).2.1.map Prod.fst).Nodup := hinv.keys_nodup
    rw [← hmap_len, ← List.toFinset_card_of_nodup hnd]
    have hsub : ((buildPrimeDict st keys).2.1.map Prod.fst).toFinset ⊆ insert 1 keys.toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [Finset.mem_insert, List.mem_toFinset]
      exact hsrc' q hq
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  exact ⟨idx, hinv, hall, hsrc', hidx_le, hns⟩

/-- On all keys visited by `buildPrimeDict`, two keys get the same prime colour iff they are equal.
-/
theorem dictColor_buildPrimeDict_eq_iff {st : SieveState} (hst : st.Valid) (keys : List ℕ)
    {x y : ℕ} (hx : x ∈ keys) (hy : y ∈ keys) :
    dictColor (buildPrimeDict st keys).2.1 x = dictColor (buildPrimeDict st keys).2.1 y ↔
      x = y := by
  obtain ⟨_, hinv, hall, _, _, _⟩ := buildPrimeDict_inv hst keys
  obtain ⟨cx, hcx⟩ := hall x hx
  obtain ⟨cy, hcy⟩ := hall y hy
  have hlx : dictColor (buildPrimeDict st keys).2.1 x = cx :=
    dictColor_eq_of_lookup_some ((dictLookup_eq_some_iff hinv.keys_nodup).mpr hcx)
  have hly : dictColor (buildPrimeDict st keys).2.1 y = cy :=
    dictColor_eq_of_lookup_some ((dictLookup_eq_some_iff hinv.keys_nodup).mpr hcy)
  rw [hlx, hly]
  constructor
  · intro heq
    subst heq
    have hnd := hinv.vals_nodup
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hcx
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hcy
    have hij : i = j := by
      rw [List.nodup_iff_injective_getElem] at hnd
      have : (⟨i, by simpa using hi⟩ :
          Fin ((buildPrimeDict st keys).2.1.map Prod.snd).length) =
          ⟨j, by simpa using hj⟩ :=
        hnd (by simp [hgi, hgj])
      exact Fin.mk.inj this
    subst hij
    exact congrArg Prod.fst (hgi.symm.trans hgj)
  · rintro rfl
    have hnd := hinv.keys_nodup
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hcx
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hcy
    have hij : i = j := by
      rw [List.nodup_iff_injective_getElem] at hnd
      have : (⟨i, by simpa using hi⟩ :
          Fin ((buildPrimeDict st keys).2.1.map Prod.fst).length) =
          ⟨j, by simpa using hj⟩ :=
        hnd (by simp [hgi, hgj])
      exact Fin.mk.inj this
    subst hij
    exact congrArg Prod.snd (hgi.symm.trans hgj)

/-- Every colour assigned by `buildPrimeDict` to a visited key is prime and at most
`p_{#distinct(keys) + 1}`. -/
theorem dictColor_buildPrimeDict_prime_and_le {st : SieveState} (hst : st.Valid) (keys : List ℕ)
    {x : ℕ} (hx : x ∈ keys) :
    (dictColor (buildPrimeDict st keys).2.1 x).Prime ∧
      dictColor (buildPrimeDict st keys).2.1 x ≤ nthPrimeOne (keys.toFinset.card + 1) := by
  obtain ⟨idx, hinv, hall, _, hidx_le, _⟩ := buildPrimeDict_inv hst keys
  obtain ⟨cx, hcx⟩ := hall x hx
  have hlx : dictColor (buildPrimeDict st keys).2.1 x = cx :=
    dictColor_eq_of_lookup_some ((dictLookup_eq_some_iff hinv.keys_nodup).mpr hcx)
  rw [hlx]
  obtain ⟨j, hj1, hj2, hjeq⟩ := hinv.val_bound (x, cx) hcx
  dsimp only at hjeq
  refine ⟨hinv.val_prime (x, cx) hcx, ?_⟩
  rw [hjeq]
  exact nthPrimeOne_le_nthPrimeOne hj1 (hj2.trans hidx_le)

end PrimeDict

/-! ### 2. Algorithm 2 (`PrimesAHU`, `main.tex:415-438`) -/

section PrimesAHU

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
variable {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Product of children's prime colours `N(u) = ∏_{v ∈ C(u)} c(v)` (Algorithm 2 line 9,
`main.tex:428`). Empty product for a leaf is `1`. -/
noncomputable def childColorProd (hT : T₁.IsTree) (o : V₁) (c : V₁ → ℕ) (u : V₁) : ℕ :=
  (childColorMultiset hT o c u).prod

private theorem childColorProd_eq_iff_childSubtreeClasses
    {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (hG₁ : G₁.IsTree) (r₁ : U₁) (hG₂ : G₂.IsTree) (r₂ : U₂)
    (f₁ : U₁ → ℕ) (f₂ : U₂ → ℕ) (u : U₁) (v : U₂)
    (hp1 : ∀ a ∈ childrenFinset hG₁ r₁ u, (f₁ a).Prime)
    (hp2 : ∀ b ∈ childrenFinset hG₂ r₂ v, (f₂ b).Prime)
    (h11 : ∀ a ∈ childrenFinset hG₁ r₁ u, ∀ b ∈ childrenFinset hG₁ r₁ u,
      f₁ a = f₁ b ↔ subtreeClass hG₁ r₁ a = subtreeClass hG₁ r₁ b)
    (h12 : ∀ a ∈ childrenFinset hG₁ r₁ u, ∀ b ∈ childrenFinset hG₂ r₂ v,
      f₁ a = f₂ b ↔ subtreeClass hG₁ r₁ a = subtreeClass hG₂ r₂ b) :
    childColorProd hG₁ r₁ f₁ u = childColorProd hG₂ r₂ f₂ v ↔
      childSubtreeClasses hG₁ r₁ u = childSubtreeClasses hG₂ r₂ v := by
  rw [childColorProd, childColorProd,
    multiset_prod_eq_iff_of_prime
      (fun p hp ↦ by
        rw [childColorMultiset_eq_map, Multiset.mem_map] at hp
        rcases hp with ⟨a, ha, rfl⟩; exact hp1 a ha)
      (fun p hp ↦ by
        rw [childColorMultiset_eq_map, Multiset.mem_map] at hp
        rcases hp with ⟨b, hb, rfl⟩; exact hp2 b hb),
    childColorMultiset_eq_map, childColorMultiset_eq_map,
    childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
  exact multiset_map_eq_iff_of_rel (childrenFinset hG₁ r₁ u) (childrenFinset hG₂ r₂ v)
    f₁ f₂ (subtreeClass hG₁ r₁) (subtreeClass hG₂ r₂) h11 h12

/-- One level-`d` colouring step of Algorithm 2 (`PrimesAHU`, `main.tex:424-434`). -/
noncomputable def primesAHULevelStep (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    (d : ℕ) (st : SieveState) (c₁ : V₁ → ℕ) (c₂ : V₂ → ℕ) :
    SieveState × (V₁ → ℕ) × (V₂ → ℕ) :=
  let L₁ : List V₁ := (levelSet hT₁ o₁ d).toList
  let L₂ : List V₂ := (levelSet hT₂ o₂ d).toList
  let keys : List ℕ :=
    L₁.map (childColorProd hT₁ o₁ c₁) ++ L₂.map (childColorProd hT₂ o₂ c₂)
  let res := buildPrimeDict st keys
  let c₁' : V₁ → ℕ := fun u ↦
    if nodeLevel hT₁ o₁ u = d then dictColor res.2.1 (childColorProd hT₁ o₁ c₁ u) else c₁ u
  let c₂' : V₂ → ℕ := fun u ↦
    if nodeLevel hT₂ o₂ u = d then dictColor res.2.1 (childColorProd hT₂ o₂ c₂ u) else c₂ u
  (res.1, c₁', c₂')

/-- Iterated level execution of Algorithm 2 (`PrimesAHU`, `main.tex:423-436`), returning
`(finalSieveState, c₁, c₂, allLevelsMatched)` after levels `0, ..., d`. -/
noncomputable def primesAHURun (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    ℕ → SieveState × (V₁ → ℕ) × (V₂ → ℕ) × Bool
  | 0 =>
    let step := primesAHULevelStep hT₁ o₁ hT₂ o₂ 0 initSieveState (fun _ ↦ 2) (fun _ ↦ 2)
    let ok := decide
      ((levelSet hT₁ o₁ 0).val.map step.2.1 = (levelSet hT₂ o₂ 0).val.map step.2.2)
    (step.1, step.2.1, step.2.2, ok)
  | d + 1 =>
    let prev := primesAHURun hT₁ o₁ hT₂ o₂ d
    let step := primesAHULevelStep hT₁ o₁ hT₂ o₂ (d + 1) prev.1 prev.2.1 prev.2.2.1
    let ok := prev.2.2.2 && decide
      ((levelSet hT₁ o₁ (d + 1)).val.map step.2.1 = (levelSet hT₂ o₂ (d + 1)).val.map step.2.2)
    (step.1, step.2.1, step.2.2, ok)

/-- **Algorithm 2 (`PrimesAHU`, `main.tex:415-438`)**: checks `D(T₁) = D(T₂)`, initializes the
segmented sieve at `P = [2,3,5,7,11,13], N_sieve = 16`, and returns `true` iff all levels
`0..D(T₁)` produce identical prime-colour multisets. -/
noncomputable def primesAHU (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : Bool :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then false
  else (primesAHURun hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁)).2.2.2

/-- Core invariant of `primesAHURun` at level `d`:
1. The sieve state remains valid.
2. Every node at level `≤ d` receives a prime colour.
3. At every level `l ≤ d`, two nodes get equal prime colours iff their subtrees are isomorphic.
4. `allLevelsMatched = true` iff the level subtree-class multisets match for all `l ≤ d`. -/
theorem primesAHURun_inv (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) (d : ℕ) :
    let res := primesAHURun hT₁ o₁ hT₂ o₂ d
    res.1.Valid ∧
    (∀ ⦃l⦄, l ≤ d →
      (∀ u ∈ levelSet hT₁ o₁ l, (res.2.1 u).Prime) ∧
      (∀ v ∈ levelSet hT₂ o₂ l, (res.2.2.1 v).Prime) ∧
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₁ o₁ l →
        (res.2.1 u = res.2.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v)) ∧
      (∀ u v, u ∈ levelSet hT₂ o₂ l → v ∈ levelSet hT₂ o₂ l →
        (res.2.2.1 u = res.2.2.1 v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v)) ∧
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₂ o₂ l →
        (res.2.1 u = res.2.2.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v))) ∧
    (res.2.2.2 = true ↔ ∀ l ≤ d,
      (levelSet hT₁ o₁ l).val.map (subtreeClass hT₁ o₁) =
        (levelSet hT₂ o₂ l).val.map (subtreeClass hT₂ o₂)) := by
  induction d with
  | zero =>
    dsimp only [primesAHURun]
    set keys := (levelSet hT₁ o₁ 0).toList.map (childColorProd hT₁ o₁ (fun _ ↦ 2)) ++
      (levelSet hT₂ o₂ 0).toList.map (childColorProd hT₂ o₂ (fun _ ↦ 2))
    obtain ⟨_, hinv, _, _, _, _⟩ := buildPrimeDict_inv initSieveState_valid keys
    have hch1 : ∀ u ∈ levelSet hT₁ o₁ 0, childrenFinset hT₁ o₁ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₁ o₁ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₁ ((mem_levelSet_iff ..).mp hu))
    have hch2 : ∀ u ∈ levelSet hT₂ o₂ 0, childrenFinset hT₂ o₂ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₂ o₂ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₂ ((mem_levelSet_iff ..).mp hu))
    let c₁0 : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = 0 then
        dictColor (buildPrimeDict initSieveState keys).2.1 (childColorProd hT₁ o₁ (fun _ ↦ 2) u)
      else 2
    let c₂0 : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = 0 then
        dictColor (buildPrimeDict initSieveState keys).2.1 (childColorProd hT₂ o₂ (fun _ ↦ 2) u)
      else 2
    have hcol1 : ∀ u ∈ levelSet hT₁ o₁ 0, c₁0 u = 2 := fun u hu ↦ by
      have h0 : nodeLevel hT₁ o₁ u = 0 := (mem_levelSet_iff ..).mp hu
      simp only [c₁0, h0, ↓reduceIte]
      have hprod : childColorProd hT₁ o₁ (fun _ ↦ 2) u = 1 := by
        simp [childColorProd, childColorMultiset_eq_map, hch1 u hu]
      rw [hprod]
      exact dictColor_eq_of_lookup_some ((dictLookup_eq_some_iff hinv.keys_nodup).mpr hinv.mem_one)
    have hcol2 : ∀ u ∈ levelSet hT₂ o₂ 0, c₂0 u = 2 := fun u hu ↦ by
      have h0 : nodeLevel hT₂ o₂ u = 0 := (mem_levelSet_iff ..).mp hu
      simp only [c₂0, h0, ↓reduceIte]
      have hprod : childColorProd hT₂ o₂ (fun _ ↦ 2) u = 1 := by
        simp [childColorProd, childColorMultiset_eq_map, hch2 u hu]
      rw [hprod]
      exact dictColor_eq_of_lookup_some ((dictLookup_eq_some_iff hinv.keys_nodup).mpr hinv.mem_one)
    have hsub11 : ∀ u v, u ∈ levelSet hT₁ o₁ 0 → v ∈ levelSet hT₁ o₁ 0 →
        subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 v hv)]
    have hsub22 : ∀ u v, u ∈ levelSet hT₂ o₂ 0 → v ∈ levelSet hT₂ o₂ 0 →
        subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
    have hsub12 : ∀ u v, u ∈ levelSet hT₁ o₁ 0 → v ∈ levelSet hT₂ o₂ 0 →
        subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
    have h11 : ∀ u ∈ levelSet hT₁ o₁ 0, ∀ v ∈ levelSet hT₁ o₁ 0,
        c₁0 u = c₁0 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u hu v hv ↦ by
      simp [hcol1 u hu, hcol1 v hv, hsub11 u v hu hv]
    have h22 : ∀ u ∈ levelSet hT₂ o₂ 0, ∀ v ∈ levelSet hT₂ o₂ 0,
        c₂0 u = c₂0 v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      simp [hcol2 u hu, hcol2 v hv, hsub22 u v hu hv]
    have h12 : ∀ u ∈ levelSet hT₁ o₁ 0, ∀ v ∈ levelSet hT₂ o₂ 0,
        c₁0 u = c₂0 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      simp [hcol1 u hu, hcol2 v hv, hsub12 u v hu hv]
    refine ⟨hinv.valid, ?_, ?_⟩
    · intro l hl
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact ⟨fun u hu ↦ by change (c₁0 u).Prime; rw [hcol1 u hu]; exact Nat.prime_two,
        fun v hv ↦ by change (c₂0 v).Prime; rw [hcol2 v hv]; exact Nat.prime_two,
        fun u v hu hv ↦ h11 u hu v hv, fun u v hu hv ↦ h22 u hu v hv,
        fun u v hu hv ↦ h12 u hu v hv⟩
    · simp only [decide_eq_true_eq]
      change (levelSet hT₁ o₁ 0).val.map c₁0 = (levelSet hT₂ o₂ 0).val.map c₂0 ↔ _
      rw [multiset_map_eq_iff_of_rel (levelSet hT₁ o₁ 0) (levelSet hT₂ o₂ 0)
        c₁0 c₂0 (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂) h11 h12]
      exact ⟨fun h l hl ↦ Nat.le_zero.mp hl ▸ h, fun h ↦ h 0 le_rfl⟩
  | succ d ih =>
    rcases ih with ⟨ih_valid, ih_col, ih_ok⟩
    set prev := primesAHURun hT₁ o₁ hT₂ o₂ d
    dsimp only [primesAHURun]
    set keys := (levelSet hT₁ o₁ (d + 1)).toList.map (childColorProd hT₁ o₁ prev.2.1) ++
      (levelSet hT₂ o₂ (d + 1)).toList.map (childColorProd hT₂ o₂ prev.2.2.1)
    obtain ⟨_, hinv, _, _, _, _⟩ := buildPrimeDict_inv ih_valid keys
    let c₁' : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = d + 1 then
        dictColor (buildPrimeDict prev.1 keys).2.1 (childColorProd hT₁ o₁ prev.2.1 u)
      else prev.2.1 u
    let c₂' : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = d + 1 then
        dictColor (buildPrimeDict prev.1 keys).2.1 (childColorProd hT₂ o₂ prev.2.2.1 u)
      else prev.2.2.1 u
    have hch_lvl1 : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ a ∈ childrenFinset hT₁ o₁ u,
        a ∈ levelSet hT₁ o₁ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₁ ((mem_childrenFinset_iff ..).mp ha)
      omega
    have hch_lvl2 : ∀ u ∈ levelSet hT₂ o₂ (d + 1), ∀ a ∈ childrenFinset hT₂ o₂ u,
        a ∈ levelSet hT₂ o₂ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₂ ((mem_childrenFinset_iff ..).mp ha)
      omega
    rcases ih_col (le_refl d) with ⟨ih_p1, ih_p2, ih11, ih22, ih12⟩
    have hp1_top : ∀ u ∈ levelSet hT₁ o₁ (d + 1), (c₁' u).Prime := fun u hu ↦ by
      have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
      simp only [c₁', hu0, ↓reduceIte]
      have hmu : childColorProd hT₁ o₁ prev.2.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      exact (dictColor_buildPrimeDict_prime_and_le ih_valid keys hmu).1
    have hp2_top : ∀ v ∈ levelSet hT₂ o₂ (d + 1), (c₂' v).Prime := fun v hv ↦ by
      have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₂', hv0, ↓reduceIte]
      have hmv : childColorProd hT₂ o₂ prev.2.2.1 v ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      exact (dictColor_buildPrimeDict_prime_and_le ih_valid keys hmv).1
    have h11_top : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ v ∈ levelSet hT₁ o₁ (d + 1),
        c₁' u = c₁' v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₁ o₁ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₁', hu0, hv0, ↓reduceIte]
      have hmu : childColorProd hT₁ o₁ prev.2.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorProd hT₁ o₁ prev.2.1 v ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildPrimeDict_eq_iff ih_valid keys hmu hmv,
        subtreeClass_eq_iff_children_multiset]
      exact childColorProd_eq_iff_childSubtreeClasses hT₁ o₁ hT₁ o₁ prev.2.1 prev.2.1 u v
        (fun a ha ↦ ih_p1 a (hch_lvl1 u hu a ha))
        (fun b hb ↦ ih_p1 b (hch_lvl1 v hv b hb))
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 v hv b hb))
    have h22_top : ∀ u ∈ levelSet hT₂ o₂ (d + 1), ∀ v ∈ levelSet hT₂ o₂ (d + 1),
        c₂' u = c₂' v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₂ o₂ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₂', hu0, hv0, ↓reduceIte]
      have hmu : childColorProd hT₂ o₂ prev.2.2.1 u ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorProd hT₂ o₂ prev.2.2.1 v ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildPrimeDict_eq_iff ih_valid keys hmu hmv,
        subtreeClass_eq_iff_children_multiset]
      exact childColorProd_eq_iff_childSubtreeClasses hT₂ o₂ hT₂ o₂ prev.2.2.1 prev.2.2.1 u v
        (fun a ha ↦ ih_p2 a (hch_lvl2 u hu a ha))
        (fun b hb ↦ ih_p2 b (hch_lvl2 v hv b hb))
        (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 u hu b hb))
        (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 v hv b hb))
    have h12_top : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ v ∈ levelSet hT₂ o₂ (d + 1),
        c₁' u = c₂' v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₁', c₂', hu0, hv0, ↓reduceIte]
      have hmu : childColorProd hT₁ o₁ prev.2.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorProd hT₂ o₂ prev.2.2.1 v ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildPrimeDict_eq_iff ih_valid keys hmu hmv,
        subtreeClass_eq_iff_children_multiset]
      exact childColorProd_eq_iff_childSubtreeClasses hT₁ o₁ hT₂ o₂ prev.2.1 prev.2.2.1 u v
        (fun a ha ↦ ih_p1 a (hch_lvl1 u hu a ha))
        (fun b hb ↦ ih_p2 b (hch_lvl2 v hv b hb))
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
        (fun a ha b hb ↦ ih12 a b (hch_lvl1 u hu a ha) (hch_lvl2 v hv b hb))
    refine ⟨hinv.valid, ?_, ?_⟩
    · intro l hl
      rcases Nat.lt_or_eq_of_le hl with hlt | rfl
      · rcases ih_col (Nat.lt_succ_iff.mp hlt) with ⟨p1, p2, h1, h2, h3⟩
        have hne : l ≠ d + 1 := by omega
        refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_,
          fun u v hu hv ↦ ?_⟩
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          change (c₁' u).Prime; simp only [c₁', hu', ↓reduceIte]; exact p1 u hu
        · have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change (c₂' v).Prime; simp only [c₂', hv', ↓reduceIte]; exact p2 v hv
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₁ o₁ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₁' v ↔ _; simp only [c₁', hu', hv', ↓reduceIte]; exact h1 u v hu hv
        · have hu' : nodeLevel hT₂ o₂ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₂' u = c₂' v ↔ _; simp only [c₂', hu', hv', ↓reduceIte]; exact h2 u v hu hv
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₂' v ↔ _; simp only [c₁', c₂', hu', hv', ↓reduceIte]; exact h3 u v hu hv
      · exact ⟨hp1_top, hp2_top, fun u v hu hv ↦ h11_top u hu v hv,
          fun u v hu hv ↦ h22_top u hu v hv, fun u v hu hv ↦ h12_top u hu v hv⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      change (prev.2.2.2 = true ∧
        (levelSet hT₁ o₁ (d + 1)).val.map c₁' = (levelSet hT₂ o₂ (d + 1)).val.map c₂') ↔ _
      rw [ih_ok]
      rw [multiset_map_eq_iff_of_rel (levelSet hT₁ o₁ (d + 1)) (levelSet hT₂ o₂ (d + 1))
        c₁' c₂' (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂) h11_top h12_top]
      constructor
      · rintro ⟨hprev, htop⟩ l hl
        rcases Nat.lt_or_eq_of_le hl with hlt | rfl
        · exact hprev l (Nat.lt_succ_iff.mp hlt)
        · exact htop
      · intro hall
        exact ⟨fun l hl ↦ hall l (Nat.le_succ_of_le hl), hall (d + 1) le_rfl⟩

/-- **Correctness of Algorithm 2 (`PrimesAHU`, `main.tex:419`)**: `primesAHU` returns `true`
if and only if `(T₁, o₁)` and `(T₂, o₂)` are isomorphic rooted trees. -/
theorem primesAHU_eq_true_iff (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    primesAHU hT₁ o₁ hT₂ o₂ = true ↔ IsRootedTreeIso hT₁ o₁ hT₂ o₂ := by
  unfold primesAHU
  split_ifs with hne
  · rw [isRootedTreeIso_iff_nonempty]
    simp only [false_iff]
    rintro ⟨e⟩
    exact hne (treeDepth_eq_of_iso e)
  · push Not at hne
    rw [(primesAHURun_inv hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁)).2.2]
    constructor
    · intro hall
      have htop := hall (treeDepth hT₁ o₁) le_rfl
      rw [levelSet_treeDepth, hne, levelSet_treeDepth] at htop
      simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj,
        subtreeClass_root, toFinTreeClass_eq_iff] at htop
      exact htop
    · rw [isRootedTreeIso_iff_nonempty]
      rintro ⟨e⟩ l _
      classical
      have himg : (levelSet hT₁ o₁ l).image (fun u ↦ e u) = levelSet hT₂ o₂ l := by
        ext v
        simp only [Finset.mem_image, mem_levelSet_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [map_nodeLevel_of_iso e u, hu]
        · intro hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          have := map_nodeLevel_of_iso e (e.symm v)
          rw [e.apply_symm_apply] at this
          omega
      rw [← himg, Finset.image_val_of_injOn (f := fun u ↦ e u) (fun _ _ _ _ h ↦ e.injective h),
        Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ ↦ (subtreeClass_map_of_iso e u).symm

/-- **Prime-index and sieve bound for `PrimesAHU` on `(T, T)` (`main.tex:470, 478`)**:
at every level `d ≤ D(T)`, every assigned prime colour is at most `p_{W(T) + 1}`, and the sieve
limit stays bounded by `max 16 (2 * p_{W(T) + 1})`. -/
theorem primesAHURun_self_prime_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∀ d ≤ treeDepth hT o,
      let res := primesAHURun hT o hT o d
      res.1.nSieve ≤ max 16 (2 * nthPrimeOne (treeWidth hT o + 1)) ∧
      ∀ l ≤ d, ∀ u ∈ levelSet hT o l, res.2.1 u ≤ nthPrimeOne (treeWidth hT o + 1) := by
  intro d
  induction d with
  | zero =>
    intro _
    dsimp only [primesAHURun, primesAHULevelStep]
    set L := (levelSet hT o 0).toList
    set keys := L.map (childColorProd hT o (fun _ ↦ 2)) ++ L.map (childColorProd hT o (fun _ ↦ 2))
    obtain ⟨idx, hinv, _, _, hidx_le, hns⟩ := buildPrimeDict_inv initSieveState_valid keys
    have hcard_keys : keys.toFinset.card ≤ 1 := by
      have hsub : keys.toFinset ⊆ {1} := by
        intro x hx
        rw [List.mem_toFinset, List.mem_append, or_self, List.mem_map] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        have hch : childrenFinset hT o u = ∅ :=
          (childrenFinset_eq_empty_iff hT o u).mpr
            (nodeDeg_eq_zero_of_nodeLevel_zero hT
              ((mem_levelSet_iff ..).mp (Finset.mem_toList.mp hu)))
        simp [childColorProd, childColorMultiset_eq_map, hch]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hidx_w : idx ≤ treeWidth hT o + 1 := by
      have := one_le_treeWidth hT o
      omega
    have hns_le : (buildPrimeDict initSieveState keys).1.nSieve ≤
        max 16 (2 * nthPrimeOne (treeWidth hT o + 1)) := by
      rw [initSieveState_nSieve] at hns
      refine hns.trans (max_le_max_left 16 ?_)
      exact Nat.mul_le_mul_left 2 (nthPrimeOne_le_nthPrimeOne hinv.idx_pos hidx_w)
    refine ⟨hns_le, fun l hl u hu ↦ ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    have hu0 : nodeLevel hT o u = 0 := (mem_levelSet_iff ..).mp hu
    simp only [hu0, ↓reduceIte]
    have hmu : childColorProd hT o (fun _ ↦ 2) u ∈ keys :=
      List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
    have hle := (dictColor_buildPrimeDict_prime_and_le initSieveState_valid keys hmu).2
    have h1 := one_le_treeWidth hT o
    exact hle.trans (nthPrimeOne_le_nthPrimeOne (by omega) (by omega))
  | succ d ih =>
    intro hd
    obtain ⟨ih_ns, ih_col_le⟩ := ih (by omega)
    rcases primesAHURun_inv hT o hT o d with ⟨ih_valid, ih_inv, _⟩
    set prev := primesAHURun hT o hT o d
    dsimp only [primesAHURun, primesAHULevelStep]
    set L := (levelSet hT o (d + 1)).toList
    set keys := L.map (childColorProd hT o prev.2.1) ++ L.map (childColorProd hT o prev.2.2.1)
    have hprev_eq : ∀ u ∈ levelSet hT o d, prev.2.1 u = prev.2.2.1 u := fun u hu ↦
      ((ih_inv le_rfl).2.2.2.2 u u hu hu).mpr rfl
    have hprod_eq : ∀ u ∈ levelSet hT o (d + 1),
        childColorProd hT o prev.2.1 u = childColorProd hT o prev.2.2.1 u := fun u hu ↦ by
      unfold childColorProd
      rw [childColorMultiset_eq_map, childColorMultiset_eq_map]
      congr 1
      refine Multiset.map_congr rfl fun a ha ↦ hprev_eq a ?_
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT ((mem_childrenFinset_iff ..).mp ha)
      omega
    have hcard_keys : keys.toFinset.card ≤ (levelClasses hT o (d + 1)).card := by
      classical
      have hkeys_eq : keys.toFinset =
          (levelSet hT o (d + 1)).image (childColorProd hT o prev.2.1) := by
        ext x
        simp only [keys, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
          Finset.mem_image]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · exact ⟨u, Finset.mem_toList.mp hu, rfl⟩
          · exact ⟨u, Finset.mem_toList.mp hu, hprod_eq u (Finset.mem_toList.mp hu)⟩
        · rintro ⟨u, hu, rfl⟩
          exact Or.inl ⟨u, Finset.mem_toList.mpr hu, rfl⟩
      rw [hkeys_eq]
      have hfactor : ∀ u ∈ levelSet hT o (d + 1), ∀ v ∈ levelSet hT o (d + 1),
          subtreeClass hT o u = subtreeClass hT o v →
          childColorProd hT o prev.2.1 u = childColorProd hT o prev.2.1 v := by
        intro u hu v hv hsub
        have hmu : childColorProd hT o prev.2.1 u ∈ keys :=
          List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
        have hmv : childColorProd hT o prev.2.1 v ∈ keys :=
          List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
        rw [← dictColor_buildPrimeDict_eq_iff ih_valid keys hmu hmv]
        have h11 := ((primesAHURun_inv hT o hT o (d + 1)).2.1 le_rfl).2.2.1 u v hu hv
        dsimp only [primesAHURun, primesAHULevelStep] at h11
        have hu0 : nodeLevel hT o u = d + 1 := (mem_levelSet_iff ..).mp hu
        have hv0 : nodeLevel hT o v = d + 1 := (mem_levelSet_iff ..).mp hv
        simp only [hu0, hv0, ↓reduceIte] at h11
        exact h11.mpr hsub
      have hsurj : Set.SurjOn
          (fun c : FinTreeClass ↦
            if hc : ∃ u ∈ levelSet hT o (d + 1), subtreeClass hT o u = c then
              childColorProd hT o prev.2.1 hc.choose
            else 0)
          (levelClasses hT o (d + 1) : Set FinTreeClass)
          ((levelSet hT o (d + 1)).image (childColorProd hT o prev.2.1) : Set ℕ) := by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        refine ⟨subtreeClass hT o u, ?_, ?_⟩
        · rw [Finset.mem_coe, mem_levelClasses_iff]
          exact ⟨u, hu, rfl⟩
        · have hex : ∃ w ∈ levelSet hT o (d + 1), subtreeClass hT o w = subtreeClass hT o u :=
            ⟨u, hu, rfl⟩
          simp only [hex, ↓reduceDIte]
          exact hfactor hex.choose hex.choose_spec.1 u hu hex.choose_spec.2
      exact Finset.card_le_card_of_surjOn _ hsurj
    have hcard_w : keys.toFinset.card ≤ treeWidth hT o :=
      hcard_keys.trans (card_levelClasses_le_treeWidth hT o hd)
    obtain ⟨idx, hinv, _, _, hidx_le, hns⟩ := buildPrimeDict_inv ih_valid keys
    have hidx_w : idx ≤ treeWidth hT o + 1 := by omega
    have hns_le : (buildPrimeDict prev.1 keys).1.nSieve ≤
        max 16 (2 * nthPrimeOne (treeWidth hT o + 1)) := by
      refine hns.trans (max_le ih_ns ?_)
      exact le_max_of_le_right
        (Nat.mul_le_mul_left 2 (nthPrimeOne_le_nthPrimeOne hinv.idx_pos hidx_w))
    refine ⟨hns_le, fun l hl u hu ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hl with hlt | rfl
    · have hne : nodeLevel hT o u ≠ d + 1 := by
        rw [(mem_levelSet_iff ..).mp hu]; omega
      simp only [hne, ↓reduceIte]
      exact ih_col_le l (Nat.lt_succ_iff.mp hlt) u hu
    · have hu0 : nodeLevel hT o u = d + 1 := (mem_levelSet_iff ..).mp hu
      simp only [hu0, ↓reduceIte]
      have hmu : childColorProd hT o prev.2.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hle := (dictColor_buildPrimeDict_prime_and_le ih_valid keys hmu).2
      exact hle.trans (nthPrimeOne_le_nthPrimeOne (by omega) (by omega))

/-- **Off-by-one prime-index witness (`main.tex:425, 478, 545`)**: on the 2-node tree
`starRootedGraph 1`, `W(T) = 1` so `p_{W(T)} = 2`, yet because Algorithm 2 pre-reserves `1 ↦ 2`
for leaves at every level, the non-leaf root at level 1 receives prime `3 = p_2 = p_{W(T) + 1}`. -/
theorem primesAHU_twoNode_assigns_three :
    treeWidth (isTree_starRootedGraph 1) none = 1 ∧
      nthPrimeOne (treeWidth (isTree_starRootedGraph 1) none) = 2 ∧
      (primesAHURun (isTree_starRootedGraph 1) none (isTree_starRootedGraph 1) none 1).2.1 none =
        3 := by
  have hw := treeWidth_starRootedGraph 1
  refine ⟨hw, by rw [hw, nthPrimeOne_one], ?_⟩
  have hd : treeDepth (isTree_starRootedGraph 1) none = 1 :=
    treeDepth_starRootedGraph le_rfl
  have hlvl_root : nodeLevel (isTree_starRootedGraph 1) none none = 1 := by
    rw [nodeLevel_root, hd]
  have hlvl1 : levelSet (isTree_starRootedGraph 1) none 1 = {none} := by
    ext u
    simp only [mem_levelSet_iff, Finset.mem_singleton]
    have h := nodeLevel_eq_treeDepth_iff (isTree_starRootedGraph 1) none u
    rw [hd] at h
    exact h
  have hlvl0 : levelSet (isTree_starRootedGraph 1) none 0 = {some 0} := by
    ext u
    simp only [mem_levelSet_iff, Finset.mem_singleton]
    cases u with
    | none => simp [hd]
    | some i =>
      fin_cases i
      have hc : (isTree_starRootedGraph 1).IsChild none none (some 0) :=
        (isChild_starRootedGraph_none 1 (some 0)).mpr (Option.some_ne_none 0)
      have : nodeLevel (isTree_starRootedGraph 1) none (some 0) = 0 := by
        have := nodeLevel_of_isChild (isTree_starRootedGraph 1) hc
        omega
      simp [this]
  have hch_root : childrenFinset (isTree_starRootedGraph 1) none none = {some 0} := by
    ext u
    simp only [mem_childrenFinset_iff, isChild_starRootedGraph_none, Finset.mem_singleton]
    cases u with
    | none => simp
    | some i => fin_cases i; simp
  have hch_leaf : childrenFinset (isTree_starRootedGraph 1) none (some 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact not_isChild_starRootedGraph_some 1 0 v ((mem_childrenFinset_iff ..).mp hv)
  have hprod_leaf : childColorProd (isTree_starRootedGraph 1) none (fun _ ↦ 2) (some 0) = 1 := by
    simp [childColorProd, childColorMultiset_eq_map, hch_leaf]
  have hlook1 : dictLookup [(1, 2)] 1 = some 2 :=
    (dictLookup_eq_some_iff (by simp)).mpr (List.mem_cons_self ..)
  have hstep1 : primeDictStep (initSieveState, [(1, 2)], 2) 1 = (initSieveState, [(1, 2)], 2) := by
    simp [primeDictStep, hlook1]
  have hbuild0 : buildPrimeDict initSieveState [1, 1] = (initSieveState, [(1, 2)], 2) := by
    simp [buildPrimeDict, hstep1]
  have hcol0 : (primesAHURun (isTree_starRootedGraph 1) none
      (isTree_starRootedGraph 1) none 0).2.1 (some 0) = 2 := by
    dsimp only [primesAHURun, primesAHULevelStep]
    have h0 : nodeLevel (isTree_starRootedGraph 1) none (some 0) = 0 :=
      (mem_levelSet_iff ..).mp (by rw [hlvl0]; exact Finset.mem_singleton_self _)
    simp only [h0, ↓reduceIte, hlvl0, Finset.toList_singleton, List.map_cons, List.map_nil,
      hprod_leaf, List.cons_append, List.nil_append, hbuild0]
    exact dictColor_eq_of_lookup_some hlook1
  have hprod_root : childColorProd (isTree_starRootedGraph 1) none
      (primesAHURun (isTree_starRootedGraph 1) none (isTree_starRootedGraph 1) none 0).2.1
      none = 2 := by
    simp [childColorProd, childColorMultiset_eq_map, hch_root, hcol0]
  have hprod_root2 : childColorProd (isTree_starRootedGraph 1) none
      (primesAHURun (isTree_starRootedGraph 1) none (isTree_starRootedGraph 1) none 0).2.2.1
      none = 2 := by
    have heq := (((primesAHURun_inv (isTree_starRootedGraph 1) none
      (isTree_starRootedGraph 1) none 0).2.1 le_rfl).2.2.2.2 (some 0) (some 0)
      (by rw [hlvl0]; simp) (by rw [hlvl0]; simp)).mpr rfl
    simp [childColorProd, childColorMultiset_eq_map, hch_root, ← heq, hcol0]
  have hst0 : (primesAHURun (isTree_starRootedGraph 1) none
      (isTree_starRootedGraph 1) none 0).1 = initSieveState := by
    dsimp only [primesAHURun, primesAHULevelStep]
    simp only [hlvl0, Finset.toList_singleton, List.map_cons, List.map_nil, hprod_leaf,
      List.cons_append, List.nil_append, hbuild0]
  have hlook2_none : dictLookup [(1, 2)] 2 = none :=
    dictLookup_eq_none_iff.mpr (by intro c; simp)
  have h2_mem : nthPrimeOne 1 ∈ initSieveState.primes := by
    rw [nthPrimeOne_one, initSieveState_valid.mem_iff, initSieveState_nSieve]
    exact ⟨Nat.prime_two, by omega⟩
  have hnext2 : (nextPrime initSieveState 2).2 = 3 := by
    have hsp := nextPrime_spec initSieveState_valid (k := 1) le_rfl h2_mem
    rw [nthPrimeOne_one, nthPrimeOne_two] at hsp
    exact hsp.2.1
  have hstep2a : primeDictStep (initSieveState, [(1, 2)], 2) 2 =
      ((nextPrime initSieveState 2).1, (2, 3) :: [(1, 2)], 3) := by
    simp [primeDictStep, hlook2_none, hnext2]
  have hlook2_some : dictLookup ((2, 3) :: [(1, 2)]) 2 = some 3 :=
    (dictLookup_eq_some_iff (by decide)).mpr (List.mem_cons_self ..)
  have hstep2b : primeDictStep ((nextPrime initSieveState 2).1, (2, 3) :: [(1, 2)], 3) 2 =
      ((nextPrime initSieveState 2).1, (2, 3) :: [(1, 2)], 3) := by
    simp [primeDictStep, hlook2_some]
  have hbuild1 : buildPrimeDict initSieveState [2, 2] =
      ((nextPrime initSieveState 2).1, (2, 3) :: [(1, 2)], 3) := by
    simp [buildPrimeDict, hstep2a, hstep2b]
  set prev0 := primesAHURun (isTree_starRootedGraph 1) none (isTree_starRootedGraph 1) none 0
  change (primesAHULevelStep (isTree_starRootedGraph 1) none (isTree_starRootedGraph 1) none 1
    prev0.1 prev0.2.1 prev0.2.2.1).2.1 none = 3
  dsimp only [primesAHULevelStep]
  simp only [hlvl_root, ↓reduceIte, hst0, hlvl1, Finset.toList_singleton, List.map_cons,
    List.map_nil, hprod_root, hprod_root2, List.cons_append, List.nil_append, hbuild1]
  exact dictColor_eq_of_lookup_some hlook2_some

end PrimesAHU

/-! ### 3. FKS Perfect Hashing Bridge (Section 3.2(i), `main.tex:472-474`) -/

section FKSBridge

open Cslib.DataStructure.Dictionary.PerfectHashing

/-- **Section 3.2(i) FKS Perfect Hashing Bridge (`main.tex:472-474`)**:
For any valid Fredman–Komlós–Szemerédi (1984) perfect hash table `D` storing the duplicate-free
list `keys` of distinct integer prime products `N(u)` encountered at level `d` (with
`keys.length ≤ #T₁^d + #T₂^d`), lookup is exact (`runLookup = decide (· ∈ keys)`), uses at most
`3` memory queries (`O(1)` worst-case time), and occupies at most `5 * (#T₁^d + #T₂^d) + 2` cells.
-/
theorem fks_lookup_level_products {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) (d : ℕ)
    (F : Family ℕ) (D : Description F) (keys : List ℕ)
    (hvalid : Valid D keys)
    (hlen : keys.length ≤ (levelSet hT₁ o₁ d).card + (levelSet hT₂ o₂ d).card) :
    (∀ x : ℕ, runLookup F (memory D keys) x = decide (x ∈ keys)) ∧
    (∀ x : ℕ, Cslib.OracleComp.IsQueryBounded (lookup F x) 3) ∧
    size D keys ≤ 5 * ((levelSet hT₁ o₁ d).card + (levelSet hT₂ o₂ d).card) + 2 := by
  refine ⟨fun x ↦ runLookup_memory hvalid.secondaryInjective x,
    fun x ↦ isQueryBounded_lookup F x, ?_⟩
  have hsz := size_le hvalid
  omega

end FKSBridge

end Papers.arxiv_2309_14441
