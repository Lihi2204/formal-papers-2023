module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.BicliqueHost
public import Papers.arxiv_2301_01696.FineGrainedClique
public import Papers.arxiv_2301_01696.HereditaryChar
public import Papers.arxiv_2301_01696.InducedEdgeCol
public import Papers.arxiv_2301_01696.ParityW1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Biclique Case (`lem:cliques_and_bicliques`)

Vertex-colour mod-2 inclusion-exclusion on `bicliqueHost k G`, isolating vertex-rainbow copies of
`K_{k, k}` (which biject 1-to-1 with `ColHom (K_{k, k}, id) (bicliqueHost k G)` and hence with
`k`-cliques in `G`), yielding BOTH `parityW1Hard_paritySub_bicliques` (`⊕W[1]`-hardness) and
`rETH_not_solvableInSubPolyExpTime_paritySub_bicliques` (fine-grained `rETH` lower bound).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

section BicliqueCase

/-- Vertex-colour masked subgraph of `(bicliqueHost k G).host`, keeping only vertices whose
colour `q < 2k` lies in `filterByMask (List.range (2 * k)) mask`. -/
@[expose]
def bicliqueHostMask (k : ℕ) (G : Graph) (mask : ℕ) : Graph :=
  let keep := filterByMask (List.range (2 * k)) mask
  let stride := G.distinctVertices.length + 1
  let verts := keep.flatMap fun q => (List.range stride).map fun u => q * stride + u
  let edges := (bicliqueHostEdges k G).filter fun e =>
    decide (e.1 ∈ verts) && decide (e.2 ∈ verts)
  ⟨verts, edges⟩

private theorem zmod2_nat_eq_one_iff_odd (n : ℕ) : ((n : ZMod 2) = 1) ↔ Odd n := by
  have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
    ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
  simp only [Int.cast_natCast, Int.cast_one] at h1
  rw [h1]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨-(k : ℤ), by omega⟩

private theorem card_completeBipartite_edgeSet (k : ℕ) :
    Nat.card (completeBipartite k).induced.edgeSet = k * k := by
  classical
  refine Nat.card_eq_of_equiv_fin ?_
  let f : (completeBipartite k).induced.edgeSet → Fin (k * k) := fun ⟨s, hs⟩ =>
    ⟨Sym2.lift ⟨fun (a b : {u // u ∈ (completeBipartite k).vertices}) =>
        min a.1 b.1 * k + (max a.1 b.1 - k),
      fun a b => by dsimp only; rw [min_comm, max_comm]⟩ s, by
      induction s using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk]
        rw [SimpleGraph.mem_edgeSet, Graph.induced_adj, completeBipartite_adj_iff] at hs
        rcases hs with ⟨ha, hkb, hb⟩ | ⟨hb, hka, ha⟩
        · rw [min_eq_left (by omega : a.1 ≤ b.1), max_eq_right (by omega : a.1 ≤ b.1)]
          exact pair_coord_lt_sq ha (by omega)
        · rw [min_eq_right (by omega : b.1 ≤ a.1), max_eq_left (by omega : b.1 ≤ a.1)]
          exact pair_coord_lt_sq hb (by omega)⟩
  let g : Fin (k * k) → (completeBipartite k).induced.edgeSet := fun t =>
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact absurd t.2 (by simp)
    have hdiv : t.1 / k < k := Nat.div_lt_of_lt_mul t.2
    have hmod : t.1 % k < k := Nat.mod_lt t.1 hk0
    ⟨s(⟨t.1 / k, by simp only [completeBipartite_def, List.mem_range]; omega⟩,
       ⟨k + t.1 % k, by simp only [completeBipartite_def, List.mem_range]; omega⟩), by
      rw [SimpleGraph.mem_edgeSet, Graph.induced_adj, completeBipartite_adj_iff]
      dsimp only; exact Or.inl ⟨hdiv, by omega, by omega⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      ext1
      dsimp only [f, g]
      simp only [Sym2.lift_mk]
      rw [SimpleGraph.mem_edgeSet, Graph.induced_adj, completeBipartite_adj_iff] at hs
      rcases hs with ⟨ha, hkb, hb⟩ | ⟨hb, hka, ha⟩
      · have hle : a.1 ≤ b.1 := by omega
        have hsub : b.1 - k < k := by omega
        have hval : min a.1 b.1 * k + (max a.1 b.1 - k) = a.1 * k + (b.1 - k) := by
          rw [min_eq_left hle, max_eq_right hle]
        have h1 : (min a.1 b.1 * k + (max a.1 b.1 - k)) / k = a.1 := by
          rw [hval, coord_div hsub]
        have h2 : (min a.1 b.1 * k + (max a.1 b.1 - k)) % k = b.1 - k := by
          rw [hval, coord_mod hsub]
        rw [Sym2.eq_iff]; left
        exact ⟨Subtype.ext h1, Subtype.ext (by dsimp only; omega)⟩
      · have hle : b.1 ≤ a.1 := by omega
        have hsub : a.1 - k < k := by omega
        have hval : min a.1 b.1 * k + (max a.1 b.1 - k) = b.1 * k + (a.1 - k) := by
          rw [min_eq_right hle, max_eq_left hle]
        have h1 : (min a.1 b.1 * k + (max a.1 b.1 - k)) / k = b.1 := by
          rw [hval, coord_div hsub]
        have h2 : (min a.1 b.1 * k + (max a.1 b.1 - k)) % k = a.1 - k := by
          rw [hval, coord_mod hsub]
        rw [Sym2.eq_iff]; right
        exact ⟨Subtype.ext h1, Subtype.ext (by dsimp only; omega)⟩
  · intro t
    ext
    dsimp only [f, g]
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact absurd t.2 (by simp)
    have hdiv : t.1 / k < k := Nat.div_lt_of_lt_mul t.2
    have hmod : t.1 % k < k := Nat.mod_lt t.1 hk0
    simp only [Sym2.lift_mk, min_eq_left (by omega : t.1 / k ≤ k + t.1 % k),
      max_eq_right (by omega : t.1 / k ≤ k + t.1 % k)]
    have hadd : k + t.1 % k - k = t.1 % k := by omega
    rw [hadd, mul_comm, Nat.div_add_mod]

private theorem sum_powerset_mod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    (∑ J : Finset ι, if I ⊆ J then (1 : ZMod 2) else 0) = if I = Finset.univ then 1 else 0 := by
  have hcard : (Finset.univ.filter fun J : Finset ι => I ⊆ J).card =
      2 ^ (Finset.univ \ I).card := by
    rw [← Finset.card_powerset]
    refine Finset.card_bij (fun J _ => J \ I)
      (fun J _ => Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ J) Finset.Subset.rfl))
      (fun J₁ h1 J₂ h2 heq => by
        have s1 := (Finset.mem_filter.mp h1).2
        have s2 := (Finset.mem_filter.mp h2).2
        rw [← Finset.union_sdiff_of_subset s1, ← Finset.union_sdiff_of_subset s2, heq])
      (fun K hK => ⟨I ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, by
        rw [Finset.mem_powerset] at hK
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxn⟩
          · exact absurd hx hxn
          · exact hx
        · intro hx
          have hxc := hK hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxc
          exact ⟨Or.inr hx, hxc⟩⟩)
  have hsum : (∑ J : Finset ι, if I ⊆ J then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter fun J : Finset ι => I ⊆ J).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rfl
  rw [hsum, hcard]
  by_cases hI : I = Finset.univ
  · subst hI; simp
  · simp only [hI, ↓reduceIte]
    have hne : (Finset.univ \ I).card ≠ 0 := by
      intro h0
      apply hI
      exact le_antisymm (Finset.subset_univ I)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    have h2 : 2 ∣ 2 ^ (Finset.univ \ I).card := dvd_pow_self 2 hne
    rcases h2 with ⟨m, hm⟩
    rw [hm]; push_cast
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul]

private theorem testBit_two_pow_add_of_false {k b : ℕ} (hb : b.testBit k = false) (j : ℕ) :
    (2 ^ k + b).testBit j = (decide (k = j) || b.testBit j) := by
  have hb0 : (b / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simp only [decide_eq_false_iff_not] at hb; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hjk)
    have hdiv : (2 ^ k + b) / 2 ^ j = 2 ^ (k - j) + b / 2 ^ j := by
      rw [Nat.add_div_of_dvd_right hdvd, Nat.pow_div (Nat.le_of_lt hjk) (by omega)]
    have hev : 2 ^ (k - j) % 2 = 0 := by
      rw [show k - j = (k - j - 1) + 1 by omega, pow_succ]; omega
    have hne : k ≠ j := by omega
    simp only [hne, decide_false, Bool.false_or, hdiv]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
  · have hdiv : (2 ^ j + b) / 2 ^ j = 1 + b / 2 ^ j := by
      rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos j)]
    simp only [decide_true, Bool.true_or, hdiv, decide_eq_true_eq]
    omega
  · have hne : k ≠ j := by omega
    simp only [hne, decide_false, Bool.false_or]
    have hlt : 2 ^ k + b % 2 ^ j < 2 ^ j := by
      have hsub : k + 1 ≤ j := by omega
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hsub
      set r := b % 2 ^ j
      have hr_lt : r < 2 ^ j := Nat.mod_lt b (Nat.two_pow_pos j)
      have hr_bit : (r / 2 ^ k) % 2 = 0 := by
        have hbmod : b = r + 2 ^ j * (b / 2 ^ j) := by
          have := Nat.div_add_mod b (2 ^ j); omega
        have hdvd2 : 2 ^ (k + 1) ∣ 2 ^ j * (b / 2 ^ j) := dvd_mul_of_dvd_left hdvd _
        rcases hdvd2 with ⟨m, hm⟩
        have hdiv : b / 2 ^ k = r / 2 ^ k + 2 * m := by
          rw [hbmod, hm, show 2 ^ (k + 1) * m = 2 ^ k * (2 * m) by rw [pow_succ]; ring,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
        omega
      have hdiv_even : r / 2 ^ k = 2 * (r / 2 ^ (k + 1)) := by
        rw [show 2 ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ], ← Nat.div_div_eq_div_mul]; omega
      have hr_decomp : r = 2 ^ (k + 1) * (r / 2 ^ (k + 1)) + r % 2 ^ k := by
        have h1 := Nat.div_add_mod r (2 ^ k)
        rw [hdiv_even] at h1
        have hpow : 2 ^ k * (2 * (r / 2 ^ (k + 1))) = 2 ^ (k + 1) * (r / 2 ^ (k + 1)) := by
          rw [pow_succ]; ring
        linarith
      have hrem_lt : r % 2 ^ k < 2 ^ k := Nat.mod_lt r (Nat.two_pow_pos k)
      rcases hdvd with ⟨q, hq⟩
      have hq_gt : r / 2 ^ (k + 1) < q := by
        by_contra hge
        have hle1 : 2 ^ (k + 1) * q ≤ 2 ^ (k + 1) * (r / 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
        rw [← hq] at hle1
        omega
      have h1 : 2 ^ (k + 1) * (r / 2 ^ (k + 1) + 1) ≤ 2 ^ j := by
        rw [hq]; exact Nat.mul_le_mul_left _ hq_gt
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ]; ring] at hr_decomp h1
      linarith
    have hdiv : (2 ^ k + b) / 2 ^ j = b / 2 ^ j := by
      conv_lhs => rw [show b = b % 2 ^ j + 2 ^ j * (b / 2 ^ j) by
        have := Nat.div_add_mod b (2 ^ j); omega]
      rw [← Nat.add_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hdiv]

/-- **Mod-2 Vertex-Colour Inclusion-Exclusion for `bicliqueHost k G`**
(`lem:cliques_and_bicliques`): for any `k ≥ 1` and `G : Graph`, XORing
`#Sub(K_{k, k} → bicliqueHostMask k G mask)` over all `2^{2k}` colour-subset masks equals
`#Sub(K_k → G)` mod 2. -/
theorem odd_sum_bicliqueHostMask_iff {k : ℕ} (hk : 1 ≤ k) (G : Graph) :
    Odd (∑ mask : Fin (2 ^ (2 * k)),
        subgraphCount (completeBipartite k).induced (bicliqueHostMask k G mask.1).induced) ↔
      Odd (subgraphCount (⊤ : SimpleGraph (Fin k)) G.induced) := by
  classical
  set H := (bicliqueHost k G).host
  have hval := bicliqueHost_validSurjective k G
  set Gc := (bicliqueHost k G).toQColoured hval
  set stride := G.distinctVertices.length + 1
  have hstride_pos : 0 < stride := Nat.succ_pos _
  -- Vertex colour map `γ : V(H) → Fin (2k)`
  let γ : {v // v ∈ H.vertices} → Fin (2 * k) := fun v =>
    ⟨(Gc.col v).1, show (Gc.col v).1 < 2 * k by simpa [bicliqueHost_def,
      completeBipartite_def] using
      (Gc.col v).2⟩
  have hγ_eq : ∀ v : {w // w ∈ H.vertices}, (γ v).1 = v.1 / stride := fun ⟨x, hx⟩ => by
    have hx' : x ∈ (bicliqueHostVertsWithCol k G).map Prod.fst := hx
    simp only [bicliqueHostVertsWithCol_def, List.mem_map, List.mem_flatMap, List.mem_range] at hx'
    rcases hx' with ⟨p, ⟨q, hq, u, hu, hp⟩, hx_eq⟩
    subst hp; dsimp only at hx_eq; subst hx_eq
    change lookupCol (bicliqueHost k G).host (bicliqueHost k G).colList (q * stride + u) =
      (q * stride + u) / stride
    rw [coord_div hu]
    -- `bicliqueHost k G` maps `q * stride + u` to colour `q`
    have hnd : ((bicliqueHostVertsWithCol k G).map Prod.fst).Nodup := by
      simp only [bicliqueHostVertsWithCol_def]
      rw [List.map_flatMap]; simp only [List.map_map, Function.comp_def]; rw [List.nodup_flatMap]
      refine ⟨fun q' _ => (List.nodup_range (n := stride)).map fun u₁ u₂ heq => by omega, ?_⟩
      exact (List.nodup_range (n := 2 * k)).imp fun {q₁ q₂} hne => by
        intro z hz₁ hz₂
        rw [List.mem_map] at hz₁ hz₂
        rcases hz₁ with ⟨u₁, hu₁, rfl⟩; rcases hz₂ with ⟨u₂, hu₂, heq⟩
        rw [List.mem_range] at hu₁ hu₂
        exact hne (pair_coord_inj hu₂ hu₁ heq).1.symm
    have hmem : (q * stride + u, q) ∈ bicliqueHostVertsWithCol k G := by
      simp only [bicliqueHostVertsWithCol_def, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨q, hq, u, hu, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [lookupCol_def, bicliqueHost_def]
    have hi : ((bicliqueHostVertsWithCol k G).map Prod.fst).idxOf (q * stride + u) = idx := by
      rw [← List.Nodup.getElem_inj_iff hnd]
      · rw [List.getElem_idxOf, List.getElem_map, hget]
      · rw [List.idxOf_lt_length_iff, List.mem_map]; exact ⟨_, hmem, rfl⟩
      · rw [List.length_map]; exact hidx
    rw [hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hidx), List.getElem_map, hget]
    rfl
  -- Bijection between `mask : Fin (2 ^ (2 * k))` and `J : Finset (Fin (2 * k))`
  let maskToSet (m : Fin (2 ^ (2 * k))) : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun q : Fin (2 * k) => q.1 ∈ filterByMask (List.range (2 * k)) m.1
  have hmask_mem : ∀ (m : Fin (2 ^ (2 * k))) (q : Fin (2 * k)),
      q ∈ maskToSet m ↔ m.1.testBit q.1 = true := fun m q => by
    simp only [maskToSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_filterByMask_iff List.nodup_range, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hget, hbit⟩
      rw [List.getElem_range] at hget; subst hget; exact hbit
    · intro hbit
      exact ⟨q.1, by rw [List.length_range]; exact q.2, List.getElem_range .., hbit⟩
  have hsum_two_pow : ∀ n, ∑ q : Fin n, 2 ^ q.1 = 2 ^ n - 1 := by
    intro n; induction n with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ']; omega
  have hbit_sum : ∀ (S : Finset (Fin (2 * k))) (i : ℕ),
      (∑ a ∈ S, 2 ^ a.1).testBit i = true ↔ ∃ a ∈ S, a.1 = i := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro i
      rw [Finset.sum_insert ha]
      have hnot : (∑ b ∈ s, 2 ^ b.1).testBit a.1 = false := by
        rw [Bool.eq_false_iff]; intro ht
        obtain ⟨b, hbs, hba⟩ := (ih a.1).mp ht
        exact ha (Fin.ext hba ▸ hbs)
      rw [testBit_two_pow_add_of_false hnot i, Bool.or_eq_true, decide_eq_true_eq, ih i]
      constructor
      · rintro (rfl | ⟨b, hbs, rfl⟩)
        · exact ⟨a, Finset.mem_insert_self a s, rfl⟩
        · exact ⟨b, Finset.mem_insert_of_mem hbs, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hbs
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hbs, rfl⟩
  let eMask : Fin (2 ^ (2 * k)) ≃ Finset (Fin (2 * k)) :=
    { toFun := maskToSet
      invFun := fun J => ⟨∑ q ∈ J, 2 ^ q.1, by
        have hle := Finset.sum_le_univ_sum_of_nonneg (f := fun q : Fin (2 * k) => 2 ^ q.1)
          (fun _ => Nat.zero_le _) (s := J)
        rw [hsum_two_pow] at hle
        have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
        omega⟩
      left_inv := fun m => Fin.ext (Nat.eq_of_testBit_eq fun i => by
        by_cases hi : i < 2 * k
        · rw [Bool.eq_iff_iff, hbit_sum]
          constructor
          · rintro ⟨a, ham, rfl⟩; exact (hmask_mem m a).mp ham
          · intro hm; exact ⟨⟨i, hi⟩, (hmask_mem m ⟨i, hi⟩).mpr hm, rfl⟩
        · have hge : 2 * k ≤ i := Nat.le_of_not_lt hi
          have h1 : m.1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le m.2
            (Nat.pow_le_pow_right (by omega) hge))
          have h2 : (∑ q ∈ maskToSet m, 2 ^ q.1).testBit i = false := by
            rw [Bool.eq_false_iff]; intro ht
            obtain ⟨a, _, ha⟩ := (hbit_sum (maskToSet m) i).mp ht
            omega
          rw [h1, h2])
      right_inv := fun J => by
        ext q
        rw [hmask_mem, hbit_sum]
        exact ⟨fun ⟨a, haJ, haq⟩ => Fin.ext haq ▸ haJ, fun hq => ⟨q, hq, rfl⟩⟩ }
  -- Step A: For each `mask`, `subgraphCount K_{k,k} (bicliqueHostMask k G mask)` counts
  -- `K_{k,k}`-subgraphs of `H` whose vertex colour set lies in `maskToSet mask`.
  let colSet (S : H.induced.Subgraph) : Finset (Fin (2 * k)) := S.verts.toFinset.image γ
  have hmask_count : ∀ m : Fin (2 ^ (2 * k)),
      subgraphCount (completeBipartite k).induced (bicliqueHostMask k G m.1).induced =
        (Finset.univ.filter fun S : {S : H.induced.Subgraph //
            Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
          colSet S.1 ⊆ maskToSet m).card := by
    intro m
    set M := bicliqueHostMask k G m.1
    have hv_iff : ∀ x, x ∈ M.vertices ↔ ∃ hv : x ∈ H.vertices, γ ⟨x, hv⟩ ∈ maskToSet m := by
      intro x
      simp only [M, bicliqueHostMask, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨q, hq, u, hu, rfl⟩
        have hq_lt : q < 2 * k := List.mem_range.mp (filterByMask_subset _ _ hq)
        have hv : q * stride + u ∈ H.vertices := by
          simp only [H, bicliqueHost_def, bicliqueHostVertsWithCol_def, List.mem_map,
            List.mem_flatMap,
            List.mem_range]
          exact ⟨(q * stride + u, q), ⟨q, hq_lt, u, hu, rfl⟩, rfl⟩
        refine ⟨hv, ?_⟩
        simp only [maskToSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hγ : (γ ⟨q * stride + u, hv⟩).1 = q := by rw [hγ_eq, coord_div hu]
        rw [hγ]; exact hq
      · rintro ⟨hv, hmem⟩
        have hx' : x ∈ (bicliqueHostVertsWithCol k G).map Prod.fst := hv
        simp only [bicliqueHostVertsWithCol_def, List.mem_map, List.mem_flatMap,
          List.mem_range] at hx'
        rcases hx' with ⟨p, ⟨q, hq, u, hu, hp⟩, hx_eq⟩
        subst hp; dsimp only at hx_eq; subst hx_eq
        have hγ : (γ ⟨q * stride + u, hv⟩).1 = q := by rw [hγ_eq, coord_div hu]
        dsimp only [stride] at hγ
        simp only [maskToSet, Finset.mem_filter, Finset.mem_univ, true_and, hγ] at hmem
        exact ⟨q, hmem, u, hu, rfl⟩
    have hadj_iff : ∀ (u v : {x // x ∈ M.vertices}),
        M.induced.Adj u v ↔
          H.induced.Adj ⟨u.1, (hv_iff u.1).mp u.2 |>.choose⟩
            ⟨v.1, (hv_iff v.1).mp v.2 |>.choose⟩ := by
      intro u v
      rw [Graph.induced_adj, Graph.induced_adj]
      simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, M, bicliqueHostMask, H,
        bicliqueHost_def]
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hne, ⟨he, _⟩ | ⟨he, _⟩⟩
        · exact ⟨hne, Or.inl he⟩
        · exact ⟨hne, Or.inr he⟩
      · rintro ⟨hne, he | he⟩
        · exact ⟨hne, Or.inl ⟨he, u.2, v.2⟩⟩
        · exact ⟨hne, Or.inr ⟨he, v.2, u.2⟩⟩
    simp only [subgraphCount_def]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨S, hS⟩ =>
          ⟨⟨{ verts := {v | ∃ hv : v.1 ∈ M.vertices, ⟨v.1, hv⟩ ∈ S.verts}
              Adj := fun u v => ∃ hu hv, S.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
              adj_sub := fun ⟨hu, hv, hadj⟩ => (hadj_iff ⟨_, hu⟩ ⟨_, hv⟩).mp (S.adj_sub hadj)
              edge_vert := fun ⟨hu, _, hadj⟩ => ⟨hu, S.edge_vert hadj⟩
              symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, S.symm.symm _ _ hadj⟩⟩ },
            ⟨{ toFun := fun v => hS.some ⟨⟨v.1.1, v.2.choose⟩, v.2.choose_spec⟩
               invFun := fun q =>
                 let w := hS.some.symm q
                 ⟨⟨w.1.1, ((hv_iff w.1.1).mp w.1.2).choose⟩, w.1.2, w.2⟩
               left_inv := fun v => Subtype.ext (Subtype.ext (by
                 dsimp only
                 exact congrArg (fun w => w.1.1) (hS.some.symm_apply_apply
                   ⟨⟨v.1.1, v.2.choose⟩, v.2.choose_spec⟩)))
               right_inv := fun q => by
                 dsimp only
                 exact hS.some.apply_symm_apply q
               map_rel_iff' := fun {a b} => by
                 change (completeBipartite k).induced.Adj (hS.some ⟨⟨a.1.1, a.2.choose⟩,
                   a.2.choose_spec⟩)
                   (hS.some ⟨⟨b.1.1, b.2.choose⟩, b.2.choose_spec⟩) ↔ _
                 rw [hS.some.map_rel_iff]
                 exact ⟨fun h => ⟨a.2.choose, b.2.choose, h⟩, fun ⟨_, _, h⟩ => h⟩ }⟩⟩,
            by
              intro c hc
              simp only [colSet, Finset.mem_image, Set.mem_toFinset] at hc
              rcases hc with ⟨v, ⟨hv, _⟩, rfl⟩
              exact ((hv_iff v.1).mp hv).choose_spec⟩
        invFun := fun ⟨⟨S, hS⟩, hsub⟩ =>
          ⟨{ verts := {v | ⟨v.1, ((hv_iff v.1).mp v.2).choose⟩ ∈ S.verts}
             Adj := fun u v => S.Adj ⟨u.1, ((hv_iff u.1).mp u.2).choose⟩
               ⟨v.1, ((hv_iff v.1).mp v.2).choose⟩
             adj_sub := fun hadj => (hadj_iff _ _).mpr (S.adj_sub hadj)
             edge_vert := fun hadj => S.edge_vert hadj
             symm := ⟨fun _ _ hadj => S.symm.symm _ _ hadj⟩ },
           ⟨{ toFun := fun ⟨v, hvs⟩ => hS.some ⟨⟨v.1, ((hv_iff v.1).mp v.2).choose⟩, hvs⟩
              invFun := fun q =>
                let w := hS.some.symm q
                have hwM : w.1.1 ∈ M.vertices := (hv_iff w.1.1).mpr ⟨w.1.2, hsub (by
                  simp only [colSet, Finset.mem_image, Set.mem_toFinset]
                  exact ⟨w.1, w.2, rfl⟩)⟩
                ⟨⟨w.1.1, hwM⟩, w.2⟩
              left_inv := fun ⟨_, _⟩ => Subtype.ext (Subtype.ext (by simp))
              right_inv := fun q => by simp
              map_rel_iff' := fun {a b} => hS.some.map_rel_iff }⟩⟩
        left_inv := by
          rintro ⟨S, _⟩
          apply Subtype.ext
          apply SimpleGraph.Subgraph.ext
          · ext x
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h; exact ⟨x.2, h⟩
          · funext x y
            apply propext
            constructor
            · rintro ⟨_, _, h⟩; exact h
            · intro h; exact ⟨x.2, y.2, h⟩
        right_inv := by
          rintro ⟨⟨S, _⟩, hsub⟩
          apply Subtype.ext; apply Subtype.ext
          apply SimpleGraph.Subgraph.ext
          · ext x
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              refine ⟨(hv_iff x.1).mpr ⟨x.2, hsub ?_⟩, h⟩
              simp only [colSet, Finset.mem_image, Set.mem_toFinset]; exact ⟨x, h, rfl⟩
          · funext x y
            apply propext
            constructor
            · rintro ⟨_, _, h⟩; exact h
            · intro h
              refine ⟨(hv_iff x.1).mpr ⟨x.2, hsub ?_⟩, (hv_iff y.1).mpr ⟨y.2, hsub ?_⟩, h⟩
              · simp only [colSet, Finset.mem_image, Set.mem_toFinset]
                exact ⟨x, S.edge_vert h, rfl⟩
              · simp only [colSet, Finset.mem_image, Set.mem_toFinset]
                exact ⟨y, S.edge_vert h.symm, rfl⟩ }
  -- Step B: Mod-2 sum over masks isolates vertex-rainbow `K_{k, k}` subgraphs!
  have hie : Odd (∑ mask : Fin (2 ^ (2 * k)),
        subgraphCount (completeBipartite k).induced (bicliqueHostMask k G mask.1).induced) ↔
      Odd (Finset.univ.filter fun S : {S : H.induced.Subgraph //
          Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
        colSet S.1 = Finset.univ).card := by
    rw [← zmod2_nat_eq_one_iff_odd, ← zmod2_nat_eq_one_iff_odd]
    refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
    push_cast
    simp_rw [hmask_count]
    have hsum_eq :
        (∑ x : Fin (2 ^ (2 * k)),
          ((Finset.univ.filter fun S : {S : H.induced.Subgraph //
              Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
            colSet S.1 ⊆ maskToSet x).card : ZMod 2)) =
        ∑ J : Finset (Fin (2 * k)),
          ((Finset.univ.filter fun S : {S : H.induced.Subgraph //
              Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
            colSet S.1 ⊆ J).card : ZMod 2) :=
      Fintype.sum_equiv eMask _ _ fun _ => rfl
    rw [hsum_eq]
    have hlhs :
        (∑ J : Finset (Fin (2 * k)),
          ((Finset.univ.filter fun S : {S : H.induced.Subgraph //
              Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
            colSet S.1 ⊆ J).card : ZMod 2)) =
        ∑ S : {S : H.induced.Subgraph // Nonempty (S.coe ≃g (completeBipartite k).induced)},
          ∑ J : Finset (Fin (2 * k)), if colSet S.1 ⊆ J then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rfl
    rw [hlhs]
    simp_rw [sum_powerset_mod_two]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rfl
  -- Step C: Exact bijection between vertex-rainbow `K_{k, k}`-subgraphs and `ColHom (id K_{k, k})
  -- Gc`!
  have hbij_card :
      (Finset.univ.filter fun S : {S : H.induced.Subgraph //
          Nonempty (S.coe ≃g (completeBipartite k).induced)} =>
        colSet S.1 = Finset.univ).card =
      colHomCount (QColouredGraph.id (completeBipartite k).induced) Gc := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change _ = Nat.card (ColHom (QColouredGraph.id (completeBipartite k).induced) Gc)
    -- Helper: if `S.coe ≃g K_{k,k}` and `colSet S = univ`, `γ` is bijective on `S.verts`
    -- AND every `K_{k,k}`-adjacent pair of colours has an edge in `S`!
    have hrainbow_bij : ∀ (S : H.induced.Subgraph),
        Nonempty (S.coe ≃g (completeBipartite k).induced) → colSet S = Finset.univ →
        Function.Bijective (fun v : S.verts => γ v.1) := fun S ⟨iso⟩ hcol => by
      have hcardV : Fintype.card S.verts = Fintype.card (Fin (2 * k)) := by
        rw [Fintype.card_congr iso.toEquiv]
        have hbi : {u // u ∈ (completeBipartite k).vertices} ≃ Fin (2 * k) :=
          { toFun := fun ⟨u, hu⟩ => ⟨u, by simpa [completeBipartite_def] using hu⟩
            invFun := fun i => ⟨i.1, by simp [completeBipartite_def]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.card_congr hbi
      rw [Fintype.bijective_iff_surjective_and_card, and_iff_left hcardV]
      intro q
      have hq : q ∈ colSet S := by rw [hcol]; exact Finset.mem_univ q
      simp only [colSet, Finset.mem_image, Set.mem_toFinset] at hq
      rcases hq with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    have hrainbow_edges : ∀ (S : H.induced.Subgraph)
        (hS : Nonempty (S.coe ≃g (completeBipartite k).induced)) (hcol : colSet S = Finset.univ),
        let eV : S.verts ≃ Fin (2 * k) := Equiv.ofBijective _ (hrainbow_bij S hS hcol)
        ∀ (u v : S.verts),
          S.Adj u.1 v.1 ↔
            (completeBipartite k).toSimpleGraph.Adj (γ u.1).1 (γ v.1).1 := by
      intro S hS hcol eV
      have hfwd : ∀ u v : S.verts, S.Adj u.1 v.1 →
          (completeBipartite k).toSimpleGraph.Adj (γ u.1).1 (γ v.1).1 := fun u v huv =>
        Gc.col.map_rel (S.adj_sub huv)
      -- Count edges of `S`: `|S.edgeSet| = k * k`
      have hScard : Nat.card S.edgeSet = k * k := by
        rw [← card_completeBipartite_edgeSet k]
        let iso := hS.some
        let e1 : S.coe.edgeSet ≃ S.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map Subtype.val e, by
              induction e using Sym2.ind with | _ a b => exact he⟩
            invFun := fun ⟨e, he⟩ =>
              ⟨Sym2.pmap (fun w hw => ⟨w, hw⟩) e (fun w hw => by
                induction e using Sym2.ind with
                | _ a b =>
                  rcases Sym2.mem_iff.mp hw with rfl | rfl
                  · exact S.edge_vert he
                  · exact S.edge_vert he.symm), by
                induction e using Sym2.ind with | _ a b => exact he⟩
            left_inv := fun ⟨e,
              _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl)
            right_inv := fun ⟨e,
              _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl) }
        let e2 : S.coe.edgeSet ≃ (completeBipartite k).induced.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map iso e, by
              induction e using Sym2.ind with | _ a b => exact iso.map_rel_iff.mpr he⟩
            invFun := fun ⟨e, he⟩ => ⟨Sym2.map iso.symm e, by
              induction e using Sym2.ind with | _ a b => exact iso.symm.map_rel_iff.mpr he⟩
            left_inv := fun ⟨e,
              _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => simp)
            right_inv := fun ⟨e,
              _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => simp) }
        exact Nat.card_congr (e1.symm.trans e2)
      -- Inject `S.edgeSet` into `Fin k × Fin k` via `(min (γ a) (γ b), max (γ a) (γ b) - k)`
      let edgeKey : S.edgeSet → Fin k × Fin k := fun ⟨s, hs⟩ =>
        let p := Sym2.lift ⟨fun a b => (min (γ a).1 (γ b).1, max (γ a).1 (γ b).1 - k),
          fun a b => by dsimp only; rw [min_comm, max_comm]⟩ s
        have hp : p.1 < k ∧ p.2 < k := by
          induction s using Sym2.ind with
          | _ a b =>
            have hadj : (completeBipartite k).toSimpleGraph.Adj (γ a).1 (γ b).1 :=
              Gc.col.map_rel (S.adj_sub hs)
            rw [completeBipartite_adj_iff] at hadj
            simp only [p, Sym2.lift_mk]
            rcases hadj with ⟨ha, hkb, hb⟩ | ⟨hb, hka, ha⟩
            · rw [min_eq_left (by omega : (γ a).1 ≤ (γ b).1),
                max_eq_right (by omega : (γ a).1 ≤ (γ b).1)]
              exact ⟨ha, by omega⟩
            · rw [min_eq_right (by omega : (γ b).1 ≤ (γ a).1),
                max_eq_left (by omega : (γ b).1 ≤ (γ a).1)]
              exact ⟨hb, by omega⟩
        (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      have hγ_adj : ∀ {a b : {w // w ∈ H.vertices}}, S.Adj a b →
          ((γ a).1 < k ∧ k ≤ (γ b).1 ∧ (γ b).1 < 2 * k) ∨
          ((γ b).1 < k ∧ k ≤ (γ a).1 ∧ (γ a).1 < 2 * k) := fun {a b} hab => by
        have hrel : (completeBipartite k).toSimpleGraph.Adj (γ a).1 (γ b).1 :=
          Gc.col.map_rel (S.adj_sub hab)
        exact (completeBipartite_adj_iff k (γ a).1 (γ b).1).mp hrel
      have hγ_inj : ∀ {x y : {w // w ∈ H.vertices}}, x ∈ S.verts → y ∈ S.verts →
          γ x = γ y → x = y := fun {x y} hx hy hg =>
        congrArg Subtype.val ((hrainbow_bij S hS hcol).1
          (show (fun v : S.verts => γ v.1) ⟨x, hx⟩ = (fun v : S.verts => γ v.1) ⟨y, hy⟩ from hg))
      have hinj : Function.Injective edgeKey := by
        rintro ⟨s₁, h1⟩ ⟨s₂, h2⟩ heq
        induction s₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction s₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hp1 : min (γ a₁).1 (γ b₁).1 = min (γ a₂).1 (γ b₂).1 :=
              congrArg (fun x : Fin k × Fin k => x.1.1) heq
            have hp2 : max (γ a₁).1 (γ b₁).1 - k = max (γ a₂).1 (γ b₂).1 - k :=
              congrArg (fun x : Fin k × Fin k => x.2.1) heq
            have ha1 := hγ_adj h1
            have ha2 := hγ_adj h2
            dsimp only at ha1 ha2
            have hmax : max (γ a₁).1 (γ b₁).1 = max (γ a₂).1 (γ b₂).1 := by
              simp only [max_def] at hp2 ⊢; split_ifs at hp2 ⊢ <;>
                rcases ha1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
                rcases ha2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
            have hcase : (γ a₁ = γ a₂ ∧ γ b₁ = γ b₂) ∨ (γ a₁ = γ b₂ ∧ γ b₁ = γ a₂) := by
              simp only [min_def, max_def] at hp1 hmax
              split_ifs at hp1 hmax
              · exact Or.inl ⟨Fin.ext hp1, Fin.ext hmax⟩
              · exact Or.inr ⟨Fin.ext hp1, Fin.ext hmax⟩
              · exact Or.inr ⟨Fin.ext hmax, Fin.ext hp1⟩
              · exact Or.inl ⟨Fin.ext hmax, Fin.ext hp1⟩
            ext1; rw [Sym2.eq_iff]
            rcases hcase with ⟨h, g⟩ | ⟨h, g⟩
            · left; exact ⟨hγ_inj (S.edge_vert h1) (S.edge_vert h2) h,
                hγ_inj (S.edge_vert h1.symm) (S.edge_vert h2.symm) g⟩
            · right; exact ⟨hγ_inj (S.edge_vert h1) (S.edge_vert h2.symm) h,
                hγ_inj (S.edge_vert h1.symm) (S.edge_vert h2) g⟩
      have hsurj : Function.Surjective edgeKey := by
        have hbij : Function.Bijective edgeKey :=
          (Fintype.bijective_iff_injective_and_card edgeKey).mpr ⟨hinj, by
            rw [← Nat.card_eq_fintype_card, hScard, Fintype.card_prod, Fintype.card_fin]⟩
        exact hbij.2
      intro u v
      refine ⟨hfwd u v, fun hadj => ?_⟩
      rw [completeBipartite_adj_iff] at hadj
      rcases hadj with ⟨hu, hkv, hv⟩ | ⟨hv, hku, hu⟩
      · obtain ⟨⟨s, hs⟩, hkey⟩ := hsurj (⟨(γ u.1).1, hu⟩, ⟨(γ v.1).1 - k, by omega⟩)
        induction s using Sym2.ind with
        | _ a b =>
          have h1 : min (γ a).1 (γ b).1 = (γ u.1).1 :=
            congrArg (fun x : Fin k × Fin k => x.1.1) hkey
          have h2 : max (γ a).1 (γ b).1 - k = (γ v.1).1 - k :=
            congrArg (fun x : Fin k × Fin k => x.2.1) hkey
          have hab := hγ_adj hs
          dsimp only at hab
          simp only [min_def, max_def] at h1 h2
          rcases hab with ⟨ha, hkb, hb⟩ | ⟨hb, hka, ha⟩ <;> split_ifs at h1 h2
          · have hga : γ a = γ u.1 := Fin.ext (by omega)
            have hgb : γ b = γ v.1 := Fin.ext (by omega)
            rw [← hγ_inj (S.edge_vert hs) u.2 hga, ← hγ_inj (S.edge_vert hs.symm) v.2 hgb]; exact hs
          · omega
          · omega
          · have hgb : γ b = γ u.1 := Fin.ext (by omega)
            have hga : γ a = γ v.1 := Fin.ext (by omega)
            rw [← hγ_inj (S.edge_vert hs.symm) u.2 hgb, ← hγ_inj (S.edge_vert hs) v.2 hga]
            exact hs.symm
      · obtain ⟨⟨s, hs⟩, hkey⟩ := hsurj (⟨(γ v.1).1, hv⟩, ⟨(γ u.1).1 - k, by omega⟩)
        induction s using Sym2.ind with
        | _ a b =>
          have h1 : min (γ a).1 (γ b).1 = (γ v.1).1 :=
            congrArg (fun x : Fin k × Fin k => x.1.1) hkey
          have h2 : max (γ a).1 (γ b).1 - k = (γ u.1).1 - k :=
            congrArg (fun x : Fin k × Fin k => x.2.1) hkey
          have hab := hγ_adj hs
          dsimp only at hab
          simp only [min_def, max_def] at h1 h2
          rcases hab with ⟨ha, hkb, hb⟩ | ⟨hb, hka, ha⟩ <;> split_ifs at h1 h2
          · have hga : γ a = γ v.1 := Fin.ext (by omega)
            have hgb : γ b = γ u.1 := Fin.ext (by omega)
            rw [← hγ_inj (S.edge_vert hs.symm) u.2 hgb, ← hγ_inj (S.edge_vert hs) v.2 hga]
            exact hs.symm
          · omega
          · omega
          · have hgb : γ b = γ v.1 := Fin.ext (by omega)
            have hga : γ a = γ u.1 := Fin.ext (by omega)
            rw [← hγ_inj (S.edge_vert hs) u.2 hga, ← hγ_inj (S.edge_vert hs.symm) v.2 hgb]; exact hs
    -- Build the bijection!
    refine Nat.card_congr
      { toFun := fun ⟨⟨S, hS⟩, hcol⟩ =>
          let eV : S.verts ≃ Fin (2 * k) := Equiv.ofBijective _ (hrainbow_bij S hS hcol)
          { toHom :=
              { toFun := fun q => (eV.symm ⟨q.1, by simpa [completeBipartite_def] using q.2⟩).1
                map_rel' := fun {q₁ q₂} hq => by
                  let u := eV.symm ⟨q₁.1, by simpa [completeBipartite_def] using q₁.2⟩
                  let v := eV.symm ⟨q₂.1, by simpa [completeBipartite_def] using q₂.2⟩
                  have hu : (γ u.1).1 = q₁.1 := congrArg Fin.val (eV.apply_symm_apply _)
                  have hv : (γ v.1).1 = q₂.1 := congrArg Fin.val (eV.apply_symm_apply _)
                  exact S.adj_sub ((hrainbow_edges S hS hcol u v).mpr (by rw [hu, hv]; exact hq)) }
            col_comp := fun q => Subtype.ext (congrArg Fin.val (eV.apply_symm_apply _)) }
        invFun := fun φ =>
          let S : H.induced.Subgraph :=
            { verts := Set.range φ.toHom
              Adj := fun u v => ∃ a b, φ.toHom a = u ∧ φ.toHom b = v ∧
                (completeBipartite k).induced.Adj a b
              adj_sub := fun ⟨a, b, ha, hb, hab⟩ => ha ▸ hb ▸ φ.toHom.map_rel hab
              edge_vert := fun ⟨a, _, ha, _, _⟩ => ⟨a, ha⟩
              symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, hab.symm⟩⟩ }
          have hφ_inj : Function.Injective φ.toHom := fun a b h => by
            have hc := congrArg Gc.col h
            exact (φ.col_comp a).symm.trans (hc.trans (φ.col_comp b))
          have hSiso : Nonempty (S.coe ≃g (completeBipartite k).induced) :=
            ⟨{ toFun := fun ⟨v, hv⟩ => hv.choose
               invFun := fun q => ⟨φ.toHom q, ⟨q, rfl⟩⟩
               left_inv := fun ⟨v, hv⟩ => Subtype.ext hv.choose_spec
               right_inv := fun q => hφ_inj (⟨q, rfl⟩ : φ.toHom q ∈ Set.range φ.toHom).choose_spec
               map_rel_iff' := fun {u v} => by
                 change (completeBipartite k).induced.Adj u.2.choose v.2.choose ↔
                   ∃ a b, φ.toHom a = u.1 ∧ φ.toHom b = v.1 ∧
                     (completeBipartite k).induced.Adj a b
                 constructor
                 · intro h; exact ⟨u.2.choose, v.2.choose, u.2.choose_spec, v.2.choose_spec, h⟩
                 · rintro ⟨a, b, ha, hb, hab⟩
                   have h1 : a = u.2.choose := hφ_inj (ha.trans u.2.choose_spec.symm)
                   have h2 : b = v.2.choose := hφ_inj (hb.trans v.2.choose_spec.symm)
                   rwa [← h1, ← h2] }⟩
          have hScol : colSet S = Finset.univ := by
            ext q
            simp only [colSet, Finset.mem_image, Set.mem_toFinset, Finset.mem_univ, iff_true]
            let q' : {u // u ∈ (completeBipartite k).vertices} :=
              ⟨q.1, by simp [completeBipartite_def]⟩
            refine ⟨φ.toHom q', ⟨q', rfl⟩, Fin.ext ?_⟩
            exact congrArg Subtype.val (φ.col_comp q')
          ⟨⟨S, hSiso⟩, hScol⟩
        left_inv := fun ⟨⟨S, hS⟩, hcol⟩ => by
          apply Subtype.ext; apply Subtype.ext
          let eV : S.verts ≃ Fin (2 * k) := Equiv.ofBijective _ (hrainbow_bij S hS hcol)
          ext v w
          · simp only [Set.mem_range]
            constructor
            · rintro ⟨q, rfl⟩; exact (eV.symm _).2
            · intro hv
              refine ⟨⟨(γ v).1, by simp [completeBipartite_def]⟩, ?_⟩
              exact congrArg Subtype.val (eV.symm_apply_apply ⟨v, hv⟩)
          · constructor
            · rintro ⟨a, b, rfl, rfl, hab⟩
              have hu : (γ (eV.symm ⟨a.1, by simpa [completeBipartite_def] using a.2⟩).1).1 = a.1 :=
                congrArg Fin.val (eV.apply_symm_apply _)
              have hv : (γ (eV.symm ⟨b.1, by simpa [completeBipartite_def] using b.2⟩).1).1 = b.1 :=
                congrArg Fin.val (eV.apply_symm_apply _)
              exact (hrainbow_edges S hS hcol _ _).mpr (by rw [hu, hv]; exact hab)
            · intro hvw
              have hv : v ∈ S.verts := S.edge_vert hvw
              have hw : w ∈ S.verts := S.edge_vert hvw.symm
              refine ⟨⟨(γ v).1, by simp [completeBipartite_def]⟩, ⟨(γ w).1,
                by simp [completeBipartite_def]⟩,
                congrArg Subtype.val (eV.symm_apply_apply ⟨v, hv⟩),
                congrArg Subtype.val (eV.symm_apply_apply ⟨w, hw⟩),
                (hrainbow_edges S hS hcol ⟨v, hv⟩ ⟨w, hw⟩).mp hvw⟩
        right_inv := fun φ => by
          apply ColHom.ext; apply RelHom.ext; intro q
          dsimp only
          have hmem : φ.toHom q ∈ Set.range φ.toHom := ⟨q, rfl⟩
          change (_ : {x // x ∈ Set.range φ.toHom}).1 = (⟨φ.toHom q, hmem⟩ : Set.range φ.toHom).1
          refine congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr ?_)
          exact (Fin.ext (congrArg Subtype.val (φ.col_comp q))).symm }
  rw [hie, hbij_card, colHomCount_bicliqueHost hk G]

/-! ### 4. Polynomial-Time `bicliqueHostMask`, `⊕W[1]`-Hardness, and `rETH` Lower Bound -/

theorem computableInPolyTime_bicliqueHostMask :
    ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ => bicliqueHostMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encGraph) encUnary) encGraph := by
  let encKG := encPair encUnary encGraph
  let encP := encPair encKG encUnary
  have hkg := ComputableInPolyTime.fst encKG encUnary
  have hm := ComputableInPolyTime.snd encKG encUnary
  have hk := (ComputableInPolyTime.fst encUnary encGraph).comp hkg
  have hG := (ComputableInPolyTime.snd encUnary encGraph).comp hkg
  have h2k : ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ => 2 * p.1.1) encP encUnary :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_add' hk hk) fun p => by
      congr 1; dsimp only [Function.comp_apply]; omega
  have hkeep : ComputableInPolyTime
      (fun p : (ℕ × Graph) × ℕ => filterByMask (List.range (2 * p.1.1)) p.2)
      encP (encList encNat) :=
    (computableInPolyTime_filterByMask encNat).comp
      ((computableInPolyTime_range_nat.comp h2k).prod hm)
  have hstride := ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.length (enc := encNat)).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG))
    (ComputableInPolyTime.const 1)
  have hverts : ComputableInPolyTime
      (fun p : (ℕ × Graph) × ℕ =>
        (filterByMask (List.range (2 * p.1.1)) p.2).flatMap fun q =>
          (List.range (p.1.2.distinctVertices.length + 1)).map fun u =>
            q * (p.1.2.distinctVertices.length + 1) + u)
      encP (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hkeep ?_
    let encA := encPair encP encNat
    have hpA := ComputableInPolyTime.fst encP encNat
    have hqA := ComputableInPolyTime.snd encP encNat
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hstride.comp hpA)) ?_
    have haB := ComputableInPolyTime.fst encA encUnary
    have huB := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encA encUnary)
    have hsB := ComputableInPolyTime.unary_to_binary.comp (hstride.comp (hpA.comp haB))
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (hqA.comp haB) hsB) huB
  have hAllEdges : ComputableInPolyTime (fun p : (ℕ × Graph) × ℕ => bicliqueHostEdges p.1.1 p.1.2)
      encP (encList (encPair encNat encNat)) :=
    (encGraph_edges_polyTime (encCpHomInstance_host_polyTime
      (computableInPolyTime_bicliqueHost.comp hkg)))
  have hedges : ComputableInPolyTime
      (fun p : (ℕ × Graph) × ℕ =>
        let verts := (filterByMask (List.range (2 * p.1.1)) p.2).flatMap fun q =>
          (List.range (p.1.2.distinctVertices.length + 1)).map fun u =>
            q * (p.1.2.distinctVertices.length + 1) + u
        (bicliqueHostEdges p.1.1 p.1.2).filter fun e =>
          decide (e.1 ∈ verts) && decide (e.2 ∈ verts))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hAllEdges ?_
    let encE := encPair encNat encNat
    have hp := ComputableInPolyTime.fst encP encE
    have he := ComputableInPolyTime.snd encP encE
    have hvs := hverts.comp hp
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_mem hvs ((ComputableInPolyTime.fst encNat encNat).comp he))
      (ComputableInPolyTime.decide_mem hvs ((ComputableInPolyTime.snd encNat encNat).comp he))
  exact ComputableInPolyTime.of_enc_eq (encGraph_mk_polyTime hverts hedges) fun _ => rfl

theorem graphSize_bicliqueHostMask_le (k : ℕ) (G : Graph) (mask : ℕ) :
    graphSize (bicliqueHostMask k G mask) ≤ (2 * k + k * k) * (graphSize G + 1) ^ 2 := by
  set n := G.distinctVertices.length
  have hn_le : n ≤ graphSize G := Nat.le_add_right _ _
  have hv_le : (bicliqueHostMask k G mask).vertices.length ≤ 2 * k * (n + 1) := by
    change ((filterByMask (List.range (2 * k)) mask).flatMap fun q =>
      (List.range (n + 1)).map fun u => q * (n + 1) + u).length ≤ _
    have hgen : ∀ (l : List ℕ),
        (l.flatMap fun q => (List.range (n + 1)).map fun u => q * (n + 1) + u).length =
        l.length * (n + 1) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
          List.length_cons]; ring
    rw [hgen]
    have hfk : (filterByMask (List.range (2 * k)) mask).length ≤ 2 * k := by
      have hnd := filterByMask_nodup (List.nodup_range (n := 2 * k)) mask
      have hsub : (filterByMask (List.range (2 * k)) mask).toFinset ⊆
          (List.range (2 * k)).toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact filterByMask_subset _ _ hx
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range] at hc
      exact hc
    exact Nat.mul_le_mul_right (n + 1) hfk
  have he_le : (bicliqueHostMask k G mask).edges.length ≤ k * k * (n * n) := by
    have h1 : (bicliqueHostMask k G mask).edges.length ≤ (bicliqueHostEdges k G).length :=
      List.length_filter_le _ _
    have h2 : (bicliqueHostEdges k G).length ≤ k * k * (n * n) := by
      simp only [bicliqueHostEdges_def]
      have hfm : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
          (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
        intro α β l f B hB
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hB a (List.mem_cons_self ..)
          have h2 := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
          nlinarith
      have hinner : ∀ i j : ℕ,
          ((List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid G G.distinctVertices i j u v).map fun v =>
              (i * (n + 1) + u, (k + j) * (n + 1) + v)).length ≤ n * n := fun i j => by
        have hstep := hfm (List.range n)
          (fun u => ((List.range n).filter fun v => gridPairValid G G.distinctVertices i j u v).map
            fun v => (i * (n + 1) + u, (k + j) * (n + 1) + v))
          n (fun u _ => by
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans (by rw [List.length_range]))
        rwa [List.length_range] at hstep
      have hmid : ∀ i : ℕ,
          ((List.range k).flatMap fun j =>
            (List.range n).flatMap fun u =>
              ((List.range n).filter fun v => gridPairValid G G.distinctVertices i j u v).map
                fun v => (i * (n + 1) + u, (k + j) * (n + 1) + v)).length ≤ k * (n * n) := by
        intro i
        have hstep := hfm (List.range k)
          (fun j => (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid G G.distinctVertices i j u v).map
              fun v => (i * (n + 1) + u, (k + j) * (n + 1) + v))
          (n * n) (fun j _ => hinner i j)
        rwa [List.length_range] at hstep
      have hout := hfm (List.range k)
        (fun i => (List.range k).flatMap fun j =>
          (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid G G.distinctVertices i j u v).map
              fun v => (i * (n + 1) + u, (k + j) * (n + 1) + v))
        (k * (n * n)) (fun i _ => hmid i)
      rw [List.length_range] at hout
      linarith [show k * (k * (n * n)) = k * k * (n * n) by ring]
    exact h1.trans h2
  have hgs_le := graphSize_le_vertices_add_edges (bicliqueHostMask k G mask)
  have h1 : n + 1 ≤ graphSize G + 1 := by omega
  have h2 : n + 1 ≤ (graphSize G + 1) ^ 2 := by nlinarith
  have h3 : n * n ≤ (graphSize G + 1) ^ 2 := by nlinarith
  nlinarith

private theorem isComputable_pow2_bic : IsComputable (fun n : ℕ => 2 ^ n) encNat encNat := by
  refine isComputable_nat_of_computable ?_
  have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => 2 * p.2.2) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to_comp
  have hr : Partrec (fun n : ℕ =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
        (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) n) :=
    Partrec.nat_rec Computable.id (Computable.const 1) hstep.partrec.to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) n) :=
    hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ m ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) m).bind
          (fun acc => Part.some (2 * acc)) = _
        rw [ih]; simp [Part.bind_some]
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      change 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) m = 2 ^ (m + 1)
      rw [ih, pow_succ']

private def bicliqueRawQueries (p : CliqueInstance × ℕ) : List SubInstance :=
  if 1 ≤ p.1.m ∧ p.1.m ≤ p.2 then
    let k := min p.1.m p.2
    (List.range (cappedPow2 (2 * k) p.2)).map fun mask =>
      ⟨completeBipartite k, bicliqueHostMask k p.1.graph mask⟩
  else []

private theorem computableInPolyTime_bicliqueRawQueries :
    ComputableInPolyTime bicliqueRawQueries
      (encPair encCliqueInstance encUnary) (encList encSubInstance) := by
  let encP := encPair encCliqueInstance encUnary
  have hcli := ComputableInPolyTime.fst encCliqueInstance encUnary
  have hpad := ComputableInPolyTime.snd encCliqueInstance encUnary
  have hm := encCliqueInstance_m_polyTime hcli
  have hG := encCliqueInstance_graph_polyTime hcli
  have hm1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => decide (1 ≤ p.1.m))
      encP encBool :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 1)))
      fun p => by
        congr 1; dsimp only [Function.comp_def]
        by_cases h : p.1.m < 1
        · have h' : ¬(1 ≤ p.1.m) := by omega
          simp [h, h']
        · have h' : 1 ≤ p.1.m := by omega
          simp [h, h']
  have hmpad : ComputableInPolyTime (fun p : CliqueInstance × ℕ => decide (p.1.m ≤ p.2))
      encP encBool :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hpad) hm))
      fun p => by
        congr 1; dsimp only [Function.comp_def]
        by_cases h : p.2 < p.1.m
        · have h' : ¬(p.1.m ≤ p.2) := by omega
          simp [h, h']
        · have h' : p.1.m ≤ p.2 := by omega
          simp [h, h']
  have hm_unary : ComputableInPolyTime
      (fun p : CliqueInstance × ℕ => min p.1.m p.2) encP encUnary := by
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => (List.range p.2).filter fun i => decide (i < p.1.m))
        encP (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hpad) ?_
      exact ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
        (hm.comp (ComputableInPolyTime.fst encP encUnary))
    have hlen := (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
    refine ComputableInPolyTime.of_enc_eq hlen fun p => congrArg encUnary ?_
    have hgen : ∀ r, ((List.range r).filter fun i => decide (i < p.1.m)) =
        List.range (min r p.1.m) := by
      intro r; induction r with
      | zero => simp
      | succ s ih =>
        rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
        by_cases h : s < p.1.m
        · have h1 : min s p.1.m = s := by omega
          have h2 : min (s + 1) p.1.m = s + 1 := by omega
          rw [h1, h2]; simp [h, List.range_succ]
        · have h1 : min s p.1.m = p.1.m := by omega
          have h2 : min (s + 1) p.1.m = p.1.m := by omega
          rw [h1, h2]; simp [h]
    change min p.1.m p.2 = ((List.range p.2).filter fun i => decide (i < p.1.m)).length
    rw [hgen p.2, List.length_range, Nat.min_comm]
  have h2k : ComputableInPolyTime (fun p : CliqueInstance × ℕ => 2 * min p.1.m p.2)
      encP encUnary :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_add' hm_unary hm_unary) fun p => by
      congr 1; omega
  have hM := computableInPolyTime_cappedPow2.comp (h2k.prod hpad)
  have hstep : ComputableInPolyTime
      (fun a : (CliqueInstance × ℕ) × ℕ =>
        SubInstance.mk (completeBipartite (min a.1.1.m a.1.2))
          (bicliqueHostMask (min a.1.1.m a.1.2) a.1.1.graph a.2))
      (encPair encP encUnary) encSubInstance := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hmask := ComputableInPolyTime.snd encP encUnary
    have hk' := hm_unary.comp hp
    have hG' := hG.comp hp
    exact ComputableInPolyTime.of_enc_eq
      (encSubInstance_mk_polyTime (computableInPolyTime_completeBipartite.comp hk')
        (computableInPolyTime_bicliqueHostMask.comp ((hk'.prod hG').prod hmask)))
      fun _ => rfl
  have hbranch : ComputableInPolyTime
      (fun p : CliqueInstance × ℕ =>
        let k := min p.1.m p.2
        (List.range (cappedPow2 (2 * k) p.2)).map fun mask =>
          SubInstance.mk (completeBipartite k) (bicliqueHostMask k p.1.graph mask))
      encP (encList encSubInstance) :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hM) hstep)
      fun _ => rfl
  exact ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hm1 hmpad)
      hbranch (ComputableInPolyTime.const []))
    fun p => by
      congr 1
      dsimp only [bicliqueRawQueries]
      by_cases h : 1 ≤ p.1.m ∧ p.1.m ≤ p.2 <;> simp [h]

/-- **Section 3 `⊕W[1]`-Hardness for Bicliques (`lem:cliques_and_bicliques`)**:
if `bicliqueClass ⊆ ℋ`, then `ParitySub ℋ` is `⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_bicliques {ℋ : Set Graph} (hBic : bicliqueClass ⊆ ℋ) :
    ParityW1Hard (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) := by
  classical
  let rawQueries := bicliqueRawQueries
  have hraw_mem : ∀ p q, q ∈ rawQueries p → q.pattern ∈ ℋ := by
    intro p q hq
    dsimp only [rawQueries, bicliqueRawQueries] at hq
    split_ifs at hq with h
    · rw [List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩
      exact hBic (completeBipartite_mem_bicliqueClass _)
    · cases hq
  let queries (p : CliqueInstance × ℕ) : List (SubInstanceOn ℋ) :=
    (rawQueries p).attach.map fun ⟨q, hq⟩ => ⟨q, hraw_mem p q hq⟩
  let post (q : (CliqueInstance × ℕ) × List Bool) : Bool :=
    if q.1.1.m = 0 then true else q.2.foldl xor false
  let f : ℕ → ℕ := fun k => 2 ^ (2 * k)
  have hf : IsComputable f encNat encNat :=
    isComputable_pow2_bic.comp
      (isComputable_nat_of_computable (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp)
  have hg : IsComputable (fun k : ℕ => 2 * k + k * k) encNat encNat :=
    isComputable_nat_of_computable
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.nat_mul.comp Primrec.id Primrec.id)).to_comp
  have hq_poly : ComputableInPolyTime queries
      (encPair encCliqueInstance encUnary) (encList (encSubInstanceOn ℋ)) := by
    refine ComputableInPolyTime.of_enc_eq computableInPolyTime_bicliqueRawQueries fun p => ?_
    change ((rawQueries p).attach.map fun q => (⟨q.1,
      hraw_mem p q.1 q.2⟩ : SubInstanceOn ℋ)).flatMap
        (frame ∘ ⇑(encSubInstanceOn ℋ)) = (rawQueries p).flatMap (frame ∘ ⇑encSubInstance)
    rw [List.flatMap_map]
    have hfa : ∀ (l : List SubInstance),
        (l.attach.flatMap fun q => frame (encSubInstance q.1)) =
        l.flatMap (frame ∘ ⇑encSubInstance) := fun l => by
      have h := List.flatMap_map (f := Subtype.val) (g := frame ∘ ⇑encSubInstance) (l := l.attach)
      rw [List.attach_map_subtype_val] at h; exact h.symm
    exact hfa _
  have hpost_poly : ComputableInPolyTime post
      (encPair (encPair encCliqueInstance encUnary) encBits) encBool := by
    let encP := encPair encCliqueInstance encUnary
    have hcli := (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst encP encBits)
    have hm := encCliqueInstance_m_polyTime hcli
    have hfold : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool => q.2.foldl xor false)
        (encPair encP encBits) encBool :=
      computableInPolyTime_boolListXor.comp (ComputableInPolyTime.snd encP encBits)
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const true) hfold)
      fun q => by congr 1; dsimp only [post]; simp
  have hred : FPTQueryListReduction encCliqueInstance (encSubInstanceOn ℋ)
      CliqueInstance.m (paramSub ℋ) ParityClique (ParitySub ℋ) := by
    refine ⟨queries, post, f, fun k => 2 * k + k * k, hf, hg, hq_poly, hpost_poly, ?_, ?_⟩
    · intro x pad hpad
      dsimp only [post]
      by_cases hm0 : x.m = 0
      · simp only [hm0, ↓reduceIte]
        have hcnt : subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced = 1 := by
          rw [hm0]; exact subgraphCount_top_zero x.graph
        have hx : x ∈ ParityClique := by
          change Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
          rw [hcnt]; exact odd_one
        simp [hx]
      · have hm1 : 1 ≤ x.m := by omega
        have hle_pad : x.m ≤ pad := le_trans (by
          have h1 : x.m ≤ 2 ^ x.m := Nat.lt_two_pow_self.le
          exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega : x.m ≤ 2 * x.m))) hpad
        simp only [hm0, ↓reduceIte]
        rw [Bool.eq_iff_iff, foldl_xor_eq_true_iff_odd_countP, List.countP_map]
        have hcp : (queries (x, pad)).countP (id ∘ fun b => decide (b ∈ ParitySub ℋ)) =
            (rawQueries (x, pad)).countP
              (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) := by
          simp only [queries, List.countP_map]
          rw [← List.countP_attach (p := fun b : SubInstance =>
              decide (Odd (subgraphCount b.pattern.induced b.host.induced)))]
          refine List.countP_congr fun q _ => ?_
          dsimp only [Function.comp_apply, id_eq]
          rw [decide_eq_true_iff, decide_eq_true_iff]; rfl
        rw [hcp]
        have hcond : 1 ≤ x.m ∧ x.m ≤ pad := ⟨hm1, hle_pad⟩
        have hmin : min x.m pad = x.m := Nat.min_eq_left hle_pad
        dsimp only [rawQueries, bicliqueRawQueries]
        simp only [hcond, and_self, ↓reduceIte, hmin, cappedPow2_eq_pow hpad]
        have hsum_cp : ((List.range (2 ^ (2 * x.m))).map fun mask =>
              SubInstance.mk (completeBipartite x.m) (bicliqueHostMask x.m x.graph mask)).countP
            (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) =
            ∑ mask : Fin (2 ^ (2 * x.m)),
              if Odd (subgraphCount (completeBipartite x.m).induced
                  (bicliqueHostMask x.m x.graph mask.1).induced)
              then 1 else 0 := by
          generalize 2 ^ (2 * x.m) = N
          induction N with
          | zero => simp
          | succ r ih =>
            rw [List.range_succ, List.map_append, List.countP_append, ih, List.map_singleton,
              List.countP_singleton, Fin.sum_univ_castSucc]
            simp
        rw [hsum_cp]
        have hsum_iff :
            Odd (∑ mask : Fin (2 ^ (2 * x.m)),
              if Odd (subgraphCount (completeBipartite x.m).induced
                  (bicliqueHostMask x.m x.graph mask.1).induced)
              then 1 else 0) ↔
            Odd (∑ mask : Fin (2 ^ (2 * x.m)),
              subgraphCount (completeBipartite x.m).induced
                (bicliqueHostMask x.m x.graph mask.1).induced) := by
          rw [← zmod2_nat_eq_one_iff_odd, ← zmod2_nat_eq_one_iff_odd]
          refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
          push_cast
          refine Finset.sum_congr rfl fun mask _ => ?_
          have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          by_cases ho : Odd (subgraphCount (completeBipartite x.m).induced
              (bicliqueHostMask x.m x.graph mask.1).induced)
          · simp [ho, (zmod2_nat_eq_one_iff_odd _).mpr ho]
          · rcases hz (subgraphCount _ _ : ZMod 2) with h0 | h1
            · simp only [ho, ↓reduceIte]; exact h0.symm
            · exact absurd ((zmod2_nat_eq_one_iff_odd _).mp h1) ho
        rw [hsum_iff, odd_sum_bicliqueHostMask_iff hm1 x.graph]
        simp only [ParityClique_def, Set.mem_ofPred_eq]
        by_cases h : Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced) <;>
          simp [h]
    · intro x pad _ b hb
      simp only [queries, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
      rcases hb with ⟨q, hq, rfl⟩
      dsimp only [rawQueries, bicliqueRawQueries] at hq
      split_ifs at hq with h
      · rw [List.mem_map] at hq
        rcases hq with ⟨_, _, rfl⟩
        have hmin : min x.m pad = x.m := Nat.min_eq_left h.2
        change graphSize (completeBipartite (min x.m pad)) ≤ 2 * x.m + x.m * x.m
        rw [hmin]
        refine (graphSize_le_vertices_add_edges _).trans ?_
        have he : (completeBipartite x.m).edges.length = x.m * x.m := by
          simp only [completeBipartite_def, List.length_flatMap, List.length_map, List.length_range,
            List.map_const', List.sum_replicate, smul_eq_mul]
        have hv : (completeBipartite x.m).vertices.length = 2 * x.m := by
          simp [completeBipartite_def]
        omega
      · cases hq
  exact hred.toFPTTuringReducible

/-- **Section 3 Fine-Grained `rETH` Lower Bound for Bicliques (`lem:cliques_and_bicliques`)**:
if `bicliqueClass ⊆ ℋ`, then assuming `rETH`, `⊕Sub(ℋ)` cannot be solved in time
`f(|H|) · |G|^{o(|V(H)|)}`. -/
theorem rETH_not_solvableInSubPolyExpTime_paritySub_bicliques
    {ℋ : Set Graph} (hBic : bicliqueClass ⊆ ℋ) (hrETH : rETH) :
    ¬SolvableInSubPolyExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
      (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) := by
  rintro ⟨f_sub, hsub⟩
  have hmk : ComputableInPolyTime
      (fun p : (ℕ × Graph) × ℕ => SubInstance.mk (completeBipartite p.1.1)
        (bicliqueHostMask p.1.1 p.1.2 p.2))
      (encPair (encPair encUnary encGraph) encUnary) encSubInstance :=
    encSubInstance_mk_polyTime
      (computableInPolyTime_completeBipartite.comp
        ((ComputableInPolyTime.fst encUnary encGraph).comp
          (ComputableInPolyTime.fst (encPair encUnary encGraph) encUnary)))
      computableInPolyTime_bicliqueHostMask
  obtain ⟨d_mk, _, hmk_deg⟩ := hmk.exists_degree
  refine rETH_not_solvableInSubPolyExpTime_parityClique_of_dec
    (fun _ => 1) (max 1 d_mk) (fun ε hε r hr => ?_) hrETH
  let ε' : ℝ := ε / 4
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨dec_sub, t_sub, c_sub, hsub_O, hsub_iff, ht_sub⟩ :=
    DecidableInTimeO.exists_computableInO (hsub ε' hε'_pos)
  have hKrr : completeBipartite r ∈ ℋ := hBic (completeBipartite_mem_bicliqueClass r)
  let mkQ (mask : ℕ) (G : Graph) : SubInstanceOn ℋ :=
    ⟨⟨completeBipartite r, bicliqueHostMask r G mask⟩, hKrr⟩
  let gOf (mask : ℕ) (G : Graph) : Bool := dec_sub (mkQ mask G)
  let encIn := encPair (encPair encUnary encGraph) encUnary
  let tOf (mask : ℕ) (G : Graph) : ℕ :=
    (((encGraph G).length + (encGraph G).length) + (encGraph G).length) +
      ((encIn ((r, G), mask)).length + 1) ^ d_mk + t_sub (mkQ mask G)
  have hO_mask : ∀ mask : ℕ, ComputableInO (gOf mask) encGraph encBool (tOf mask) (tOf mask) := by
    intro mask
    have h1 := (ComputableInO.const (encIn := encGraph) (encMid := encUnary) r).prod
      (ComputableInO.id' (encMid := encGraph))
    have h2 := h1.prod (ComputableInO.const (encIn := encGraph) (encMid := encUnary) mask)
    have h3 : ComputableInO (mkQ mask) encGraph (encSubInstanceOn ℋ)
        (fun G => (((encGraph G).length + (encGraph G).length) + (encGraph G).length) +
          ((encIn ((r, G), mask)).length + 1) ^ d_mk)
        (fun G => (((encGraph G).length + (encGraph G).length) + (encGraph G).length) +
          ((encIn ((r, G), mask)).length + 1) ^ d_mk) :=
      (hmk_deg.inO.comp h2).of_enc_eq fun _ => rfl
    exact hsub_O.comp h3
  let masks := List.range (2 ^ (2 * r))
  let gs := masks.map gOf
  let ts := masks.map tOf
  have hlen_gt : gs.length = ts.length := by simp [gs, ts]
  obtain ⟨C_xor, hdec_O⟩ := computableInO_xorList gs ts hlen_gt fun i hi => by
    have hi' : i < masks.length := by simpa [gs] using hi
    simpa [gs, ts, List.getElem_map] using hO_mask (masks[i])
  -- Uniform constant bounds for fixed `r` and `ε`
  let L_max : ℕ := 2 * (2 * r + 2 ^ (2 * r) + 4) + 4
  let B_gs : ℕ := 2 * r + r * r + 1
  let α : ℝ := ε' * ((2 * r : ℕ) : ℝ)
  have hα_eq : 2 * α = ε * (r : ℝ) := by dsimp only [α, ε']; push_cast; ring
  have hα_nonneg : 0 ≤ α := by positivity
  let C_B : ℕ := ⌈(B_gs : ℝ) ^ α⌉₊ + 1
  have hCB_ge : (B_gs : ℝ) ^ α ≤ (C_B : ℝ) := by
    have := Nat.le_ceil ((B_gs : ℝ) ^ α); push_cast [C_B]; linarith
  let c_each : ℕ := 3 + L_max ^ d_mk + c_sub * (f_sub (graphSize (completeBipartite r)) * C_B + 1)
  let C : ℕ := 1 + masks.length * c_each + C_xor
  refine ⟨fun G => (gs.map (· G)).foldl xor false,
      fun G => (encGraph G).length + (ts.map (· G)).sum + C_xor, C, hdec_O, ?_, ?_⟩
  · -- Correctness for every host `G`
    intro G
    rw [foldl_xor_eq_true_iff_odd_countP]
    have hmap : gs.map (· G) = masks.map fun mask => dec_sub (mkQ mask G) := by simp [gs, gOf]
    rw [hmap, List.countP_map]
    have hcp : masks.countP (id ∘ fun mask => dec_sub (mkQ mask G)) =
        ∑ mask : Fin (2 ^ (2 * r)),
          if Odd (subgraphCount (completeBipartite r).induced
              (bicliqueHostMask r G mask.1).induced) then 1 else 0 := by
      dsimp only [masks]
      have hgen : ∀ N, ((List.range N).countP (id ∘ fun mask => dec_sub (mkQ mask G))) =
          ∑ mask : Fin N, if dec_sub (mkQ mask.1 G) = true then 1 else 0 := by
        intro N; induction N with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.countP_append, ih, List.countP_singleton, Fin.sum_univ_castSucc]
          simp
      rw [hgen]
      refine Finset.sum_congr rfl fun mask _ => ?_
      have hiff : dec_sub (mkQ mask.1 G) = true ↔
          Odd (subgraphCount (completeBipartite r).induced
            (bicliqueHostMask r G mask.1).induced) := by
        rw [← hsub_iff (mkQ mask.1 G)]; rfl
      by_cases ho : Odd (subgraphCount (completeBipartite r).induced
          (bicliqueHostMask r G mask.1).induced)
      · simp [ho, hiff.mpr ho]
      · have hf : dec_sub (mkQ mask.1 G) ≠ true := fun ht => ho (hiff.mp ht)
        simp [ho, hf]
    rw [hcp]
    have hsum_iff :
        Odd (∑ mask : Fin (2 ^ (2 * r)),
          if Odd (subgraphCount (completeBipartite r).induced
              (bicliqueHostMask r G mask.1).induced) then 1 else 0) ↔
        Odd (∑ mask : Fin (2 ^ (2 * r)),
          subgraphCount (completeBipartite r).induced (bicliqueHostMask r G mask.1).induced) := by
      rw [← zmod2_nat_eq_one_iff_odd, ← zmod2_nat_eq_one_iff_odd]
      refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
      push_cast
      refine Finset.sum_congr rfl fun mask _ => ?_
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      by_cases ho : Odd (subgraphCount (completeBipartite r).induced
          (bicliqueHostMask r G mask.1).induced)
      · simp [ho, (zmod2_nat_eq_one_iff_odd _).mpr ho]
      · rcases hz (subgraphCount _ _ : ZMod 2) with h0 | h1
        · simp only [ho, ↓reduceIte]; exact h0.symm
        · exact absurd ((zmod2_nat_eq_one_iff_odd _).mp h1) ho
    rw [hsum_iff, odd_sum_bicliqueHostMask_iff hr G]
    rfl
  · -- Runtime bound for every host `G`
    intro G
    have hL1 : (1 : ℝ) ≤ ((encGraph G).length : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (encGraph G).length]
    have hpow_le : (((encGraph G).length : ℝ) + 1) ^ d_mk ≤
        (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) :=
      pow_le_pow_right₀ hL1 (le_max_right 1 d_mk)
    have hlin_le : ((encGraph G).length : ℝ) + 1 ≤
        (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
      simpa using pow_le_pow_right₀ hL1 (le_max_left 1 d_mk)
    have hterm_le : ∀ mask ∈ masks,
        (tOf mask G : ℝ) ≤
          ((3 + L_max ^ d_mk : ℕ) : ℝ) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) +
          ((c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) : ℕ) : ℝ) *
            ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) +
          (c_sub : ℝ) := fun mask hmask => by
      have hm_lt : mask < 2 ^ (2 * r) := List.mem_range.mp hmask
      have hpair : (encIn ((r, G), mask)).length + 1 ≤ L_max * ((encGraph G).length + 1) := by
        have h1 := length_encPair ((r, G), mask) (enc₁ := encPair encUnary encGraph) (enc₂ :=
          encUnary)
        have h2 := length_encPair (r, G) (enc₁ := encUnary) (enc₂ := encGraph)
        have hr_len : (encUnary r).length = r := by simp
        have hm_len : (encUnary mask).length = mask := by simp
        dsimp only [encIn, L_max] at h1 h2 ⊢
        rw [h1, h2, hr_len, hm_len]
        have hsum_small : 2 * r + 2 * (encGraph G).length + 4 + mask + 5 ≤
            2 * (2 * r + 2 ^ (2 * r) + 4) + 4 + 2 * (encGraph G).length := by omega
        have hmul_le : 2 * (2 * r + 2 ^ (2 * r) + 4) + 4 + 2 * (encGraph G).length ≤
            (2 * (2 * r + 2 ^ (2 * r) + 4) + 4) * ((encGraph G).length + 1) := by
          have hge2 : 2 ≤ 2 * (2 * r + 2 ^ (2 * r) + 4) + 4 := by omega
          calc 2 * (2 * r + 2 ^ (2 * r) + 4) + 4 + 2 * (encGraph G).length
              ≤ 2 * (2 * r + 2 ^ (2 * r) + 4) + 4 +
                (2 * (2 * r + 2 ^ (2 * r) + 4) + 4) * (encGraph G).length :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right _ hge2) _
            _ = (2 * (2 * r + 2 ^ (2 * r) + 4) + 4) * ((encGraph G).length + 1) := by ring
        omega
      have hpair_pow : (((encIn ((r, G), mask)).length : ℝ) + 1) ^ d_mk ≤
          ((L_max ^ d_mk : ℕ) : ℝ) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
        have h1 : (((encIn ((r, G), mask)).length : ℝ) + 1) ^ d_mk ≤
            ((L_max : ℝ) * (((encGraph G).length : ℝ) + 1)) ^ d_mk :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair) d_mk
        rw [mul_pow] at h1; push_cast
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hgs : graphSize (bicliqueHostMask r G mask) + 2 ≤ B_gs * (graphSize G + 2) ^ 2 := by
        have h1 := graphSize_bicliqueHostMask_le r G mask
        have h2 : (graphSize G + 1) ^ 2 ≤ (graphSize G + 2) ^ 2 := by
          exact Nat.pow_le_pow_left (by omega) 2
        have h3 : 2 ≤ (graphSize G + 2) ^ 2 := by
          calc 2 ≤ 2 ^ 2 := by decide
            _ ≤ (graphSize G + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc graphSize (bicliqueHostMask r G mask) + 2
            ≤ (2 * r + r * r) * (graphSize G + 1) ^ 2 + 2 := Nat.add_le_add_right h1 2
          _ ≤ (2 * r + r * r) * (graphSize G + 2) ^ 2 + (graphSize G + 2) ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3
          _ = B_gs * (graphSize G + 2) ^ 2 := by dsimp only [B_gs]; ring
      have hsub_le : (t_sub (mkQ mask G) : ℝ) ≤
          ((c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) : ℕ) : ℝ) *
            ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) + (c_sub : ℝ) := by
        have ht := ht_sub (mkQ mask G)
        simp only [paramSub_def, mkQ, completeBipartite_distinctVertices_length] at ht
        have hrpow : ((graphSize (bicliqueHostMask r G mask) + 2 : ℕ) : ℝ) ^ α ≤
            (C_B : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) := by
          have hgsR : ((graphSize (bicliqueHostMask r G mask) + 2 : ℕ) : ℝ) ≤
              (B_gs : ℝ) * (((graphSize G + 2 : ℕ) : ℝ) ^ (2 : ℕ)) := by exact_mod_cast hgs
          calc ((graphSize (bicliqueHostMask r G mask) + 2 : ℕ) : ℝ) ^ α
              ≤ ((B_gs : ℝ) * (((graphSize G + 2 : ℕ) : ℝ) ^ (2 : ℕ))) ^ α :=
                Real.rpow_le_rpow (by positivity) hgsR hα_nonneg
            _ = (B_gs : ℝ) ^ α * ((((graphSize G + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ^ α) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (B_gs : ℝ) ^ α * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) := by
                rw [← Real.rpow_natCast ((graphSize G + 2 : ℕ) : ℝ),
                  ← Real.rpow_mul (by positivity),
                  show ((2 : ℕ) : ℝ) * α = ε * (r : ℝ) by push_cast; linarith [hα_eq]]
            _ ≤ (C_B : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right hCB_ge (by positivity)
        have hmul : (c_sub : ℝ) * ((f_sub (graphSize (completeBipartite r)) : ℝ) *
            ((graphSize (bicliqueHostMask r G mask) + 2 : ℕ) : ℝ) ^ α) ≤
            (c_sub : ℝ) * ((f_sub (graphSize (completeBipartite r)) : ℝ) *
              ((C_B : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
        have hmul' : (c_sub : ℝ) * ((f_sub (graphSize (completeBipartite r)) : ℝ) *
            ((C_B : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)))) =
            ((c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) : ℕ) : ℝ) *
              ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) := by
          push_cast; ring
        have ht' : (t_sub (mkQ mask G) : ℝ) ≤
            (c_sub : ℝ) * ((f_sub (graphSize (completeBipartite r)) : ℝ) *
              ((graphSize (bicliqueHostMask r G mask) + 2 : ℕ) : ℝ) ^ α) + (c_sub : ℝ) := ht
        linarith
      dsimp only [tOf]; push_cast at hpair_pow hsub_le ⊢
      linarith
    have hsum_le :
        (((ts.map (· G)).sum : ℕ) : ℝ) ≤
          (masks.length : ℝ) * (
            ((3 + L_max ^ d_mk : ℕ) : ℝ) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) +
            ((c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) : ℕ) : ℝ) *
              ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) +
            (c_sub : ℝ)) := by
      have hmap_ts : ts.map (· G) = masks.map fun mask => tOf mask G := by simp [ts]
      rw [hmap_ts]
      have hgen : ∀ (l : List ℕ) (B : ℝ),
          (∀ m ∈ l, (tOf m G : ℝ) ≤ B) →
            (((l.map fun m => tOf m G).sum : ℕ) : ℝ) ≤ (l.length : ℝ) * B := by
        intro l B hB
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hB a (List.mem_cons_self ..), ih fun m hm => hB m (List.mem_cons_of_mem _ hm)]
      exact hgen masks _ hterm_le
    have hcoeff1 : (1 : ℝ) + (masks.length : ℝ) * ((3 + L_max ^ d_mk : ℕ) : ℝ) ≤ (C : ℝ) := by
      have hN : 1 + masks.length * (3 + L_max ^ d_mk) ≤ C := by
        have hle : 3 + L_max ^ d_mk ≤ c_each := Nat.le_add_right _ _
        have hm := Nat.mul_le_mul_left masks.length hle
        dsimp only [C]; omega
      exact_mod_cast hN
    have hcoeff2 : (masks.length : ℝ) *
        ((c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) : ℕ) : ℝ) ≤ (C : ℝ) := by
      have hN : masks.length * (c_sub * (f_sub (graphSize (completeBipartite r)) * C_B)) ≤ C := by
        have hle : c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) ≤ c_each := by
          have h1 : c_sub * (f_sub (graphSize (completeBipartite r)) * C_B) ≤
              c_sub * (f_sub (graphSize (completeBipartite r)) * C_B + 1) :=
            Nat.mul_le_mul_left c_sub (Nat.le_succ _)
          exact h1.trans (Nat.le_add_left _ _)
        have hm := Nat.mul_le_mul_left masks.length hle
        dsimp only [C]; omega
      exact_mod_cast hN
    have hcoeff3 : (masks.length : ℝ) * (c_sub : ℝ) + (C_xor : ℝ) ≤ (C : ℝ) := by
      have hN : masks.length * c_sub + C_xor ≤ C := by
        have hle : c_sub ≤ c_each := by
          have h1 : c_sub ≤ c_sub * (f_sub (graphSize (completeBipartite r)) * C_B + 1) :=
            Nat.le_mul_of_pos_right c_sub (Nat.succ_pos _)
          exact h1.trans (Nat.le_add_left _ _)
        have hm := Nat.mul_le_mul_left masks.length hle
        dsimp only [C]; omega
      exact_mod_cast hN
    have hE_nn : (0 : ℝ) ≤ (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by positivity
    have hG_nn : (0 : ℝ) ≤ ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcoeff1 hE_nn
    have h2 := mul_le_mul_of_nonneg_right hcoeff2 hG_nn
    have hcast : (((encGraph G).length + (ts.map (· G)).sum + C_xor : ℕ) : ℝ) =
        ((encGraph G).length : ℝ) + (((ts.map (· G)).sum : ℕ) : ℝ) + (C_xor : ℝ) := by
      push_cast; ring
    rw [hcast]
    simp only [Nat.cast_one, one_mul]
    nlinarith [hlin_le, hsum_le, h1, h2, hcoeff3]

end BicliqueCase

end Papers.arxiv_2301_01696
