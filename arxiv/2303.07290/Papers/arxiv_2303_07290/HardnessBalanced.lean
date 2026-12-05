module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.HardnessPart1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Section 5.1 (Part 2): NP-Hardness of `BalancedMinVCMB` (Lemma 5.2)

Self-contained polynomial-time reduction under standard Lean axioms establishing **Lemma 5.2**
(`lemma_5_2_balancedMinVCMB_npHard`): reduction from `MatchedMinCVCB` to `BalancedMinVCMB` via
`d = k + l - |A|` isolated matching pairs (handling `k + l > |A|`) followed by the `t = |l - k|`
dummy-pair gadget of Section 5.1 (`main.tex:1075-1088`), together with its canonical-matching
corollary (`canonicalMatchedBalancedMinVCMB_npHard`) used by Lemma 5.3 and Theorem 5.4.

## Main definitions

* `distinctList`, `normBipartiteEdges`, `matchedMinCVCBToBalanced`,
  `CanonicalMatchedBalancedMinVCMB`.

## Main results

* `polyTimeReducible_matchedMinCVCB_balancedMinVCMB`, `lemma_5_2_balancedMinVCMB_npHard`.
* `canonicalMatchedBalancedMinVCMB_npHard`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Fixed NO instance of `BalancedMinVCMB`: one matching edge `(0, 0)` cannot have equal left and
right cover sizes since `CA.card + CB.card = 1`. -/
private def noBalancedVCMB : BipartiteGraph := ⟨[0], [0], [(0, 0)]⟩

private theorem noBalancedVCMB_not_mem : noBalancedVCMB ∉ BalancedMinVCMB := by
  rintro ⟨hm, CA, CB, hmin, heq⟩
  obtain ⟨_, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm).mp hmin
  have h1 : noBalancedVCMB.leftVerts.toFinset.card = 1 := by decide
  omega

/-- Distinct vertices of a list of natural numbers (first occurrences). -/
def distinctList (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

theorem mem_distinctList {l : List ℕ} {x : ℕ} : x ∈ distinctList l ↔ x ∈ l :=
  mem_selectDistinct_replicate

theorem nodup_distinctList (l : List ℕ) : (distinctList l).Nodup :=
  nodup_selectDistinct _ _

theorem length_distinctList (l : List ℕ) : (distinctList l).length = l.toFinset.card :=
  length_selectDistinct_replicate l

/-- Normalize `G`'s declared edges onto unary indices `(0..mA-1) × (0..mB-1)`. -/
def normBipartiteEdges (G : BipartiteGraph) : List (ℕ × ℕ) :=
  let A := distinctList G.leftVerts
  let B := distinctList G.rightVerts
  (G.edges.filter fun e => decide (e.1 ∈ A) && decide (e.2 ∈ B)).map
    fun e => (A.idxOf e.1, B.idxOf e.2)

theorem mem_normBipartiteEdges {G : BipartiteGraph} {i j : ℕ} :
    (i, j) ∈ normBipartiteEdges G ↔
      ∃ (hi : i < (distinctList G.leftVerts).length)
        (hj : j < (distinctList G.rightVerts).length),
        ((distinctList G.leftVerts)[i]'hi, (distinctList G.rightVerts)[j]'hj) ∈ G.edges := by
  unfold normBipartiteEdges
  dsimp only
  set A := distinctList G.leftVerts
  set B := distinctList G.rightVerts
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl, rfl⟩
    have hi : A.idxOf a < A.length := List.idxOf_lt_length_of_mem ha
    have hj : B.idxOf b < B.length := List.idxOf_lt_length_of_mem hb
    refine ⟨hi, hj, ?_⟩
    simpa only [List.getElem_idxOf] using hab
  · rintro ⟨hi, hj, hab⟩
    refine ⟨(A[i]'hi, B[j]'hj), ⟨hab, List.getElem_mem hi, List.getElem_mem hj⟩, ?_, ?_⟩
    · exact List.Nodup.idxOf_getElem (nodup_distinctList G.leftVerts) i hi
    · exact List.Nodup.idxOf_getElem (nodup_distinctList G.rightVerts) j hj

/-- Canonical-index matched balanced `Min-VCMB`: bipartite graphs whose normalized `(0..m-1)`
representation has equal side lengths and explicit diagonal matching `(i, i)` for all `i < m`,
admitting a balanced minimum vertex cover (`|CA| = |CB|`). -/
@[expose]
def CanonicalMatchedBalancedMinVCMB : Set BipartiteGraph :=
  {G | (distinctList G.leftVerts).length = (distinctList G.rightVerts).length ∧
    (∀ i < (distinctList G.leftVerts).length, (i, i) ∈ normBipartiteEdges G) ∧
    G ∈ BalancedMinVCMB}

/-- Membership characterization of `CanonicalMatchedBalancedMinVCMB`. -/
theorem mem_CanonicalMatchedBalancedMinVCMB {G : BipartiteGraph} :
    G ∈ CanonicalMatchedBalancedMinVCMB ↔
      (distinctList G.leftVerts).length = (distinctList G.rightVerts).length ∧
      (∀ i < (distinctList G.leftVerts).length, (i, i) ∈ normBipartiteEdges G) ∧
      G ∈ BalancedMinVCMB := Iff.rfl

/-- Build the balanced bipartite graph of Lemma 5.2 given normalized base edges on `[0, m)`,
`d = k + l - m` isolated pairs, and `t = |l - k|` dummy pairs connected to `B₁` (if `k ≤ l`)
or `A₁` (if `l < k`). -/
private def buildBalancedGraph (m k l : ℕ) (baseEdges : List (ℕ × ℕ)) : BipartiteGraph :=
  let d := k + l - m
  let m1 := k + l
  let isoEdges := (List.range d).map fun i => (m + i, m + i)
  if decide (k ≤ l) then
    let t := l - k
    let verts := List.range (m1 + t)
    let dummyMatch := (List.range t).map fun i => (m1 + i, m1 + i)
    let dummyCross := (List.range t).flatMap fun i =>
      (List.range m1).map fun b => (m1 + i, b)
    ⟨verts, verts, baseEdges ++ isoEdges ++ dummyMatch ++ dummyCross⟩
  else
    let t := k - l
    let verts := List.range (m1 + t)
    let dummyMatch := (List.range t).map fun i => (m1 + i, m1 + i)
    let dummyCross := (List.range m1).flatMap fun a =>
      (List.range t).map fun i => (a, m1 + i)
    ⟨verts, verts, baseEdges ++ isoEdges ++ dummyMatch ++ dummyCross⟩

/-- Polynomial-time many-one reduction from `MatchedMinCVCB` to `BalancedMinVCMB` (Lemma 5.2). -/
def matchedMinCVCBToBalanced (x : MinCVCBInstance) : BipartiteGraph :=
  let A := distinctList x.graph.leftVerts
  let B := distinctList x.graph.rightVerts
  let mA := A.length
  let mB := B.length
  if mA != mB then noBalancedVCMB
  else if x.k == 0 || x.l == 0 then noBalancedVCMB
  else if mA == 0 then ⟨[], [], []⟩
  else
    let kCap := Cslib.BitString.boundedBinaryValue mA (encNat x.k).reverse
    let lCap := Cslib.BitString.boundedBinaryValue mA (encNat x.l).reverse
    if decide (kCap + lCap < mA) then noBalancedVCMB
    else buildBalancedGraph mA kCap lCap (normBipartiteEdges x.graph)

private theorem buildBalancedGraph_mem_iff {G : BipartiteGraph}
    (hmEq : (distinctList G.leftVerts).length = (distinctList G.rightVerts).length)
    {k l : ℕ} (hkPos : 0 < k) (hlPos : 0 < l)
    (hkl_ge : (distinctList G.leftVerts).length ≤ k + l) :
    buildBalancedGraph (distinctList G.leftVerts).length k l (normBipartiteEdges G) ∈
      BalancedMinVCMB ↔
      G.HasPerfectMatching ∧
      ∃ CA CB, G.IsMinVertexCover CA CB ∧ CA.card ≤ k ∧ CB.card ≤ l := by
  classical
  set A := distinctList G.leftVerts
  set B := distinctList G.rightVerts
  set m := A.length
  set d := k + l - m
  set m1 := k + l
  set E0 := normBipartiteEdges G
  set G' := buildBalancedGraph m k l E0
  have hnodA : A.Nodup := nodup_distinctList G.leftVerts
  have hnodB : B.Nodup := nodup_distinctList G.rightVerts
  let eA : Fin m ≃ {a // a ∈ G.leftVerts} :=
    (hnodA.getEquiv _).trans (Equiv.subtypeEquivRight fun _ => mem_distinctList)
  let eB : Fin m ≃ {b // b ∈ G.rightVerts} :=
    (finCongr hmEq).trans
      ((hnodB.getEquiv _).trans (Equiv.subtypeEquivRight fun _ => mem_distinctList))
  have heA_val : ∀ i : Fin m, (eA i).1 = A[i.1]'i.2 := fun _ => rfl
  have heB_val : ∀ j : Fin m, (eB j).1 = B[j.1]'(hmEq ▸ j.2) := fun _ => rfl
  have hedge_equiv : ∀ (i j : Fin m), (i.1, j.1) ∈ E0 ↔ ((eA i).1, (eB j).1) ∈ G.edges := by
    intro i j
    rw [mem_normBipartiteEdges, heA_val, heB_val]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨i.2, hmEq ▸ j.2, h⟩
  have hmatch0_iff : G.HasPerfectMatching ↔ ∃ f : Fin m ≃ Fin m, ∀ i, (i.1, (f i).1) ∈ E0 := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨eA.trans (f.trans eB.symm), fun i => (hedge_equiv i _).mpr ?_⟩
      simpa using hf (eA i)
    · rintro ⟨f, hf⟩
      refine ⟨eA.symm.trans (f.trans eB), fun a => ?_⟩
      have := (hedge_equiv (eA.symm a) (f (eA.symm a))).mp (hf (eA.symm a))
      simpa using this
  have hcov0_iff : ∀ (a b : ℕ),
      (∃ CA CB, G.IsVertexCover CA CB ∧ CA.card + CB.card = m ∧ CA.card ≤ a ∧ CB.card ≤ b) ↔
      (∃ CA0 CB0 : Finset (Fin m),
        (∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA0 ∨ j ∈ CB0) ∧
        CA0.card + CB0.card = m ∧ CA0.card ≤ a ∧ CB0.card ≤ b) := by
    intro a b
    constructor
    · rintro ⟨CA, CB, hcov, hsum, hca, hcb⟩
      let CA0 : Finset (Fin m) := Finset.univ.filter fun i => (eA i).1 ∈ CA
      let CB0 : Finset (Fin m) := Finset.univ.filter fun j => (eB j).1 ∈ CB
      have hCA0 : CA0.card = CA.card := by
        refine Finset.card_bij (fun i _ => (eA i).1)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h => eA.injective (Subtype.ext h)) fun v hv =>
            ⟨eA.symm ⟨v, List.mem_toFinset.mp (hcov.1 hv)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
      have hCB0 : CB0.card = CB.card := by
        refine Finset.card_bij (fun j _ => (eB j).1)
          (fun j hj => (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h => eB.injective (Subtype.ext h)) fun v hv =>
            ⟨eB.symm ⟨v, List.mem_toFinset.mp (hcov.2.1 hv)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
      refine ⟨CA0, CB0, fun i j hij => ?_, by omega, by omega, by omega⟩
      have hge := (hedge_equiv i j).mp hij
      rcases hcov.2.2 _ (eA i).2 _ (eB j).2 hge with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · rintro ⟨CA0, CB0, hcov0, hsum, hca, hcb⟩
      let CA : Finset ℕ := CA0.image fun i => (eA i).1
      let CB : Finset ℕ := CB0.image fun j => (eB j).1
      have hCA : CA.card = CA0.card :=
        Finset.card_image_of_injective _ fun i₁ i₂ h => eA.injective (Subtype.ext h)
      have hCB : CB.card = CB0.card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => eB.injective (Subtype.ext h)
      refine ⟨CA, CB, ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩,
        by omega, by omega, by omega⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (eA i).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (eB j).2
      · have hij := (hedge_equiv (eA.symm ⟨u, hu⟩) (eB.symm ⟨v, hv⟩)).mpr (by simpa using huv)
        rcases hcov0 _ _ hij with h1 | h2
        · exact Or.inl (Finset.mem_image.mpr ⟨eA.symm ⟨u, hu⟩, h1, by simp⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨eB.symm ⟨v, hv⟩, h2, by simp⟩)
  have hE0_lt : ∀ p ∈ E0, p.1 < m ∧ p.2 < m := fun p hp => by
    obtain ⟨hi, hj, _⟩ := mem_normBipartiteEdges.mp hp
    exact ⟨hi, hmEq ▸ hj⟩
  by_cases hkl : k ≤ l
  · set t := l - k
    set N := m1 + t
    have hN_eq : N = 2 * l := by omega
    have hG'def : G' = ⟨List.range N, List.range N,
        E0 ++ (List.range d).map (fun i => (m + i, m + i)) ++
          (List.range t).map (fun i => (m1 + i, m1 + i)) ++
          (List.range t).flatMap (fun i => (List.range m1).map fun b => (m1 + i, b))⟩ := by
      simp only [G', buildBalancedGraph, hkl, decide_true, ↓reduceIte, N, t, m1, d]
    have hG'L : G'.leftVerts = List.range N := congrArg BipartiteGraph.leftVerts hG'def
    have hG'R : G'.rightVerts = List.range N := congrArg BipartiteGraph.rightVerts hG'def
    have hmatchG'_iff : G'.HasPerfectMatching ↔ G.HasPerfectMatching := by
      rw [hmatch0_iff]
      constructor
      · rintro ⟨f, hf⟩
        -- Step 1: every dummy right vertex `b ≥ m1` has unique left neighbor `b`.
        have hdum : ∀ b (hb : b ∈ G'.rightVerts), m1 ≤ b → (f.symm ⟨b, hb⟩).1 = b := by
          intro b hb hbm1
          have he := hf (f.symm ⟨b, hb⟩)
          simp only [Equiv.apply_symm_apply, hG'def, List.mem_append, List.mem_map,
            List.mem_flatMap, List.mem_range, Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨i, hi, h1, h2⟩) | ⟨i, _, h1, h2⟩) | ⟨_, _, b', hb', _, h2⟩
          · have := (hE0_lt _ h0).2; omega
          · omega
          · omega
          · omega
        -- Step 2: every isolated left vertex `a ∈ [m, m1)` has unique right neighbor `a`!
        have hiso : ∀ a (ha : a ∈ G'.leftVerts), m ≤ a → a < m1 → (f ⟨a, ha⟩).1 = a := by
          intro a ha ham ham1
          have he := hf ⟨a, ha⟩
          simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
            Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨i, _, h1, h2⟩) | ⟨i, _, h1, h2⟩) | ⟨i, _, _, _, h1, _⟩
          · have := (hE0_lt _ h0).1; omega
          · omega
          · omega
          · omega
        have hlt_m : ∀ i : Fin m, (f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩).1 < m := by
          intro i
          by_contra hge
          push Not at hge
          let y := f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩
          have hyN : y.1 < N := List.mem_range.mp (hG'R ▸ y.2)
          by_cases hym1 : m1 ≤ y.1
          · have hback := hdum y.1 y.2 hym1
            have hsymm : (f.symm ⟨y.1, y.2⟩).1 = i.1 := by simp [y]
            have := i.2; omega
          · have hyL : y.1 ∈ G'.leftVerts := by rw [hG'L, List.mem_range]; exact hyN
            have hfy := hiso y.1 hyL hge (by omega)
            have hinj := f.injective (Subtype.ext hfy.symm : f ⟨i.1, _⟩ = f ⟨y.1, hyL⟩)
            have hiy : i.1 = y.1 := congrArg Subtype.val hinj
            dsimp only [y] at hiy hge
            have := i.2; omega
        let f0 : Fin m → Fin m := fun i =>
          ⟨(f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩).1, hlt_m i⟩
        have hf0_inj : Function.Injective f0 := fun i j h => by
          have h1 : f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩ =
              f ⟨j.1, by rw [hG'L, List.mem_range]; omega⟩ := Subtype.ext (congrArg Fin.val h)
          exact Fin.ext (congrArg Subtype.val (f.injective h1))
        refine ⟨Equiv.ofBijective f0 ((Finite.injective_iff_bijective).mp hf0_inj), fun i => ?_⟩
        have he := hf ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩
        simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
          Prod.mk.injEq] at he
        rcases he with ((h0 | ⟨_, _, h1, _⟩) | ⟨_, _, h1, _⟩) | ⟨_, _, _, _, h1, _⟩
        · exact h0
        · have := i.2; omega
        · have := i.2; omega
        · have := i.2; omega
      · rintro ⟨f0, hf0⟩
        let g : {a // a ∈ G'.leftVerts} → {b // b ∈ G'.rightVerts} := fun a =>
          if h : a.1 < m then ⟨(f0 ⟨a.1, h⟩).1, by
            rw [hG'R, List.mem_range]; have := (f0 ⟨a.1, h⟩).2; omega⟩
          else ⟨a.1, by rw [hG'R, ← hG'L]; exact a.2⟩
        have hg_inj : Function.Injective g := fun a₁ a₂ h => by
          simp only [g] at h
          split_ifs at h with h1 h2 h2
          · have hf := f0.injective (Fin.ext (congrArg Subtype.val h))
            exact Subtype.ext (congrArg Fin.val hf)
          · have hval : (f0 ⟨a₁.1, h1⟩).1 = a₂.1 := congrArg Subtype.val h
            have := (f0 ⟨a₁.1, h1⟩).2; omega
          · have hval : a₁.1 = (f0 ⟨a₂.1, h2⟩).1 := congrArg Subtype.val h
            have := (f0 ⟨a₂.1, h2⟩).2; omega
          · exact Subtype.ext (congrArg (Subtype.val : {b // b ∈ G'.rightVerts} → ℕ) h)
        have hcard_LR : Fintype.card {a // a ∈ G'.leftVerts} =
            Fintype.card {b // b ∈ G'.rightVerts} := by rw [hG'L, hG'R]
        refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, hcard_LR⟩), fun a => ?_⟩
        simp only [Equiv.ofBijective_apply, g, hG'def, List.mem_append, List.mem_map,
          List.mem_flatMap, List.mem_range, Prod.mk.injEq]
        split_ifs with ha
        · exact Or.inl (Or.inl (Or.inl (hf0 ⟨a.1, ha⟩)))
        · have haN : a.1 < N := by simpa [hG'L] using a.2
          dsimp only
          by_cases ha1 : a.1 < m1
          · exact Or.inl (Or.inl (Or.inr ⟨a.1 - m, by omega, by omega, by omega⟩))
          · exact Or.inl (Or.inr ⟨a.1 - m1, by omega, by omega, by omega⟩)
    constructor
    · rintro ⟨hm', CA, CB, hmin, hbal⟩
      have hmG : G.HasPerfectMatching := hmatchG'_iff.mp hm'
      refine ⟨hmG, ?_⟩
      obtain ⟨hcov, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm').mp hmin
      have hcardL : G'.leftVerts.toFinset.card = N := by
        rw [hG'L, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      rw [hcardL] at hcard
      have hCA_l : CA.card = l := by omega
      have hCB_l : CB.card = l := by omega
      have hX_sub : ∀ i < t, m1 + i ∈ CA := by
        intro i hi
        have hex_b : ∃ b < m1, b ∉ CB := by
          by_contra hall
          push Not at hall
          have hsub : (List.range m1).toFinset ⊆ CB := fun b hb =>
            hall b (List.mem_range.mp (List.mem_toFinset.mp hb))
          have hle := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
          omega
        obtain ⟨b, hb, hbNot⟩ := hex_b
        have hedge : (m1 + i, b) ∈ G'.edges := by
          simp only [hG'def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          exact Or.inr ⟨i, hi, b, hb, rfl⟩
        exact (hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega) hedge).resolve_right hbNot
      let CA0 : Finset (Fin m) := Finset.univ.filter fun i => i.1 ∈ CA
      let CB0 : Finset (Fin m) := Finset.univ.filter fun j => j.1 ∈ CB
      have hcov0 : ∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA0 ∨ j ∈ CB0 := fun i j hij => by
        have hedge : (i.1, j.1) ∈ G'.edges := by simp [hG'def, hij]
        rcases hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega) hedge with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hCA0_le : CA0.card ≤ k := by
        let Xset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
        let CA0' : Finset ℕ := CA0.image Fin.val
        have hsub : CA0' ∪ Xset ⊆ CA := by
          intro v hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
            exact (Finset.mem_filter.mp hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
            exact hX_sub i (List.mem_range.mp (List.mem_toFinset.mp hi))
        have hdisj : Disjoint CA0' Xset := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          have := i.2; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
        omega
      have hCB0_le : CB0.card ≤ l := by
        have hsub : CB0.image Fin.val ⊆ CB := fun v hv => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hj).2
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective] at this
        omega
      have hge_m : m ≤ CA0.card + CB0.card := by
        obtain ⟨f0, hf0⟩ := hmatch0_iff.mp hmG
        have hsub : (Finset.univ : Finset (Fin m)) ⊆ CA0 ∪ CB0.image f0.symm := by
          intro i _
          rcases hcov0 i (f0 i) (hf0 i) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f0 i, h2, by simp⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ f0.symm.injective] at hle
        exact hle
      have hiso_cov : ∀ j < d, m + j ∈ CA ∨ m + j ∈ CB := fun j hj =>
        hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega)
          (by simp only [hG'def, List.mem_append, List.mem_map, List.mem_range];
              exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
      have hsum_le : CA0.card + CB0.card ≤ m := by
        let CA_iso := (List.range d).toFinset.filter (fun j => m + j ∈ CA)
        let CB_iso := (List.range d).toFinset.filter (fun j => m + j ∈ CB)
        have hd_le : d ≤ CA_iso.card + CB_iso.card := by
          have hsub : (List.range d).toFinset ⊆ CA_iso ∪ CB_iso := fun j hj => by
            rcases hiso_cov j (List.mem_range.mp (List.mem_toFinset.mp hj)) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h2⟩)
          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rwa [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at this
        let Xset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
        have hCA_lb : CA0.card + CA_iso.card + t ≤ CA.card := by
          have hsub : (CA0.image Fin.val ∪ CA_iso.image (m + ·)) ∪ Xset ⊆ CA := by
            intro v hv
            rcases Finset.mem_union.mp hv with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hi).2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h3
              exact hX_sub i (List.mem_range.mp (List.mem_toFinset.mp hi))
          have hd1 : Disjoint (CA0.image Fin.val) (CA_iso.image (m + ·)) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
            have := i.2; omega
          have hd2 : Disjoint (CA0.image Fin.val ∪ CA_iso.image (m + ·)) Xset := by
            rw [Finset.disjoint_left]; intro v h12 h3
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
            rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h1; have := a.2; omega
            · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
              have := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1)
              omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_image_of_injective _ (fun a b h => by omega),
            Finset.card_image_of_injective _ (fun a b h => by omega),
            List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
          exact hle
        have hCB_lb : CB0.card + CB_iso.card ≤ CB.card := by
          have hsub : CB0.image Fin.val ∪ CB_iso.image (m + ·) ⊆ CB := by
            intro v hv
            rcases Finset.mem_union.mp hv with h1 | h2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
          have hd1 : Disjoint (CB0.image Fin.val) (CB_iso.image (m + ·)) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
            have := i.2; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_image_of_injective _ (fun a b h => by omega)] at hle
          exact hle
        omega
      obtain ⟨CA', CB', hcov', hsum', hca', hcb'⟩ :=
        (hcov0_iff k l).mpr ⟨CA0, CB0, hcov0, le_antisymm hsum_le hge_m, hCA0_le, hCB0_le⟩
      refine ⟨CA', CB', (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mpr
        ⟨hcov', by rw [← length_distinctList G.leftVerts]; exact hsum'⟩, hca', hcb'⟩
    · rintro ⟨hmG, CA', CB', hmin', hca', hcb'⟩
      have hm' : G'.HasPerfectMatching := hmatchG'_iff.mpr hmG
      obtain ⟨hcov', hsum'⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mp hmin'
      rw [← length_distinctList G.leftVerts] at hsum'
      obtain ⟨CA0, CB0, hcov0, hsum0, hca0, hcb0⟩ :=
        (hcov0_iff k l).mp ⟨CA', CB', hcov', hsum', hca', hcb'⟩
      let padA : Finset ℕ := (List.range (k - CA0.card)).toFinset.image (m + ·)
      let padB : Finset ℕ :=
        ((List.range d).toFinset.filter (k - CA0.card ≤ ·)).image (m + ·)
      let Xset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
      let CA : Finset ℕ := (CA0.image Fin.val ∪ padA) ∪ Xset
      let CB : Finset ℕ := CB0.image Fin.val ∪ padB
      have hpadA_card : padA.card = k - CA0.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hpadB_card : padB.card = l - CB0.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
        have hfilt : ((List.range d).toFinset.filter (k - CA0.card ≤ ·)) =
            (List.range d).toFinset \ (List.range (k - CA0.card)).toFinset := by
          ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, List.mem_range]
          omega
        have hsub : (List.range (k - CA0.card)).toFinset ⊆ (List.range d).toFinset := by
          intro j hj; rw [List.mem_toFinset, List.mem_range] at hj ⊢; omega
        rw [hfilt, Finset.card_sdiff_of_subset hsub,
          List.toFinset_card_of_nodup List.nodup_range,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range, List.length_range]
        omega
      have hCA_card : CA.card = l := by
        have hd1 : Disjoint (CA0.image Fin.val) padA := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          have := i.2; omega
        have hd2 : Disjoint (CA0.image Fin.val ∪ padA) Xset := by
          rw [Finset.disjoint_left]; intro v h12 h3
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
          rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h1; have := a.2; omega
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
            have := List.mem_range.mp (List.mem_toFinset.mp hj); omega
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_image_of_injective _ Fin.val_injective, hpadA_card,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
        omega
      have hCB_card : CB.card = l := by
        have hd1 : Disjoint (CB0.image Fin.val) padB := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          have := i.2; omega
        rw [Finset.card_union_of_disjoint hd1,
          Finset.card_image_of_injective _ Fin.val_injective, hpadB_card]
        omega
      have hcardL : G'.leftVerts.toFinset.card = N := by
        rw [hG'L, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      refine ⟨hm', CA, CB, (BipartiteGraph.isMinVertexCover_iff_of_matching hm').mpr ⟨?_, ?_⟩,
        by omega⟩
      · refine ⟨fun v hv => ?_, fun v hv => ?_, fun a _ b _ he => ?_⟩
        · rw [hG'L, List.mem_toFinset, List.mem_range]
          rcases Finset.mem_union.mp hv with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := i.2; omega
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
              have := List.mem_range.mp (List.mem_toFinset.mp hj); omega
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h3
            have := List.mem_range.mp (List.mem_toFinset.mp hi); omega
        · rw [hG'R, List.mem_toFinset, List.mem_range]
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := i.2; omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
            have := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1); omega
        · simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
            Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨j, hj, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩) | ⟨i, hi, _, _, rfl, rfl⟩
          · obtain ⟨ha, hb⟩ := hE0_lt _ h0
            rcases hcov0 ⟨a, ha⟩ ⟨b, hb⟩ h0 with h1 | h2
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨a, ha⟩, h1, rfl⟩)))
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨b, hb⟩, h2, rfl⟩))
          · by_cases hjlt : j < k - CA0.card
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr (List.mem_range.mpr hjlt), rfl⟩)))
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_range.mpr hj),
                  by omega⟩, rfl⟩))
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, List.mem_toFinset.mpr (List.mem_range.mpr hi), rfl⟩))
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, List.mem_toFinset.mpr (List.mem_range.mpr hi), rfl⟩))
      · rw [hcardL]; omega
  · set t := k - l
    set N := m1 + t
    have hG'def : G' = ⟨List.range N, List.range N,
        E0 ++ (List.range d).map (fun i => (m + i, m + i)) ++
          (List.range t).map (fun i => (m1 + i, m1 + i)) ++
          (List.range m1).flatMap (fun a => (List.range t).map fun i => (a, m1 + i))⟩ := by
      simp only [G', buildBalancedGraph, hkl, decide_false, Bool.false_eq_true, ↓reduceIte, N, t,
        m1, d]
    have hG'L : G'.leftVerts = List.range N := congrArg BipartiteGraph.leftVerts hG'def
    have hG'R : G'.rightVerts = List.range N := congrArg BipartiteGraph.rightVerts hG'def
    have hmatchG'_iff : G'.HasPerfectMatching ↔ G.HasPerfectMatching := by
      rw [hmatch0_iff]
      constructor
      · rintro ⟨f, hf⟩
        -- Step 1: every dummy left vertex `a ≥ m1` has unique right neighbor `a`.
        have hdum : ∀ a (ha : a ∈ G'.leftVerts), m1 ≤ a → (f ⟨a, ha⟩).1 = a := by
          intro a ha ham1
          have he := hf ⟨a, ha⟩
          simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
            Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨i, hi, h1, h2⟩) | ⟨i, _, h1, h2⟩) | ⟨a', ha', _, _, h1, _⟩
          · have := (hE0_lt _ h0).1; omega
          · omega
          · omega
          · omega
        -- Step 2: every isolated right vertex `b ∈ [m, m1)` has unique left neighbor `b`!
        have hiso : ∀ b (hb : b ∈ G'.rightVerts), m ≤ b → b < m1 → (f.symm ⟨b, hb⟩).1 = b := by
          intro b hb hbm hbm1
          have he := hf (f.symm ⟨b, hb⟩)
          simp only [Equiv.apply_symm_apply, hG'def, List.mem_append, List.mem_map,
            List.mem_flatMap, List.mem_range, Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨i, _, h1, h2⟩) | ⟨i, _, h1, h2⟩) | ⟨_, _, i, _, _, h2⟩
          · have := (hE0_lt _ h0).2; omega
          · omega
          · omega
          · omega
        have hlt_m : ∀ i : Fin m, (f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩).1 < m := by
          intro i
          by_contra hge
          push Not at hge
          let y := f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩
          have hyN : y.1 < N := List.mem_range.mp (hG'R ▸ y.2)
          by_cases hym1 : m1 ≤ y.1
          · have hyL : y.1 ∈ G'.leftVerts := by rw [hG'L, List.mem_range]; exact hyN
            have hfy := hdum y.1 hyL hym1
            have hinj := f.injective (Subtype.ext hfy.symm : f ⟨i.1, _⟩ = f ⟨y.1, hyL⟩)
            have hiy : i.1 = y.1 := congrArg Subtype.val hinj
            have := i.2; omega
          · have hback := hiso y.1 y.2 hge (by omega)
            have hsymm : (f.symm ⟨y.1, y.2⟩).1 = i.1 := by simp [y]
            have hy_eq : y.1 = i.1 := hback.symm.trans hsymm
            dsimp only [y] at hy_eq
            have := i.2; omega
        let f0 : Fin m → Fin m := fun i =>
          ⟨(f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩).1, hlt_m i⟩
        have hf0_inj : Function.Injective f0 := fun i j h => by
          have h1 : f ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩ =
              f ⟨j.1, by rw [hG'L, List.mem_range]; omega⟩ := Subtype.ext (congrArg Fin.val h)
          exact Fin.ext (congrArg Subtype.val (f.injective h1))
        refine ⟨Equiv.ofBijective f0 ((Finite.injective_iff_bijective).mp hf0_inj), fun i => ?_⟩
        have he := hf ⟨i.1, by rw [hG'L, List.mem_range]; omega⟩
        simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
          Prod.mk.injEq] at he
        rcases he with ((h0 | ⟨_, _, h1, _⟩) | ⟨_, _, h1, _⟩) | ⟨_, _, _, _, _, h2⟩
        · exact h0
        · have := i.2; omega
        · have := i.2; omega
        · have := hlt_m i; omega
      · rintro ⟨f0, hf0⟩
        let g : {a // a ∈ G'.leftVerts} → {b // b ∈ G'.rightVerts} := fun a =>
          if h : a.1 < m then ⟨(f0 ⟨a.1, h⟩).1, by
            rw [hG'R, List.mem_range]; have := (f0 ⟨a.1, h⟩).2; omega⟩
          else ⟨a.1, by rw [hG'R, ← hG'L]; exact a.2⟩
        have hg_inj : Function.Injective g := fun a₁ a₂ h => by
          simp only [g] at h
          split_ifs at h with h1 h2 h2
          · have hf := f0.injective (Fin.ext (congrArg Subtype.val h))
            exact Subtype.ext (congrArg Fin.val hf)
          · have hval : (f0 ⟨a₁.1, h1⟩).1 = a₂.1 := congrArg Subtype.val h
            have := (f0 ⟨a₁.1, h1⟩).2; omega
          · have hval : a₁.1 = (f0 ⟨a₂.1, h2⟩).1 := congrArg Subtype.val h
            have := (f0 ⟨a₂.1, h2⟩).2; omega
          · exact Subtype.ext (congrArg (Subtype.val : {b // b ∈ G'.rightVerts} → ℕ) h)
        have hcard_LR : Fintype.card {a // a ∈ G'.leftVerts} =
            Fintype.card {b // b ∈ G'.rightVerts} := by rw [hG'L, hG'R]
        refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, hcard_LR⟩), fun a => ?_⟩
        simp only [Equiv.ofBijective_apply, g, hG'def, List.mem_append, List.mem_map,
          List.mem_flatMap, List.mem_range, Prod.mk.injEq]
        split_ifs with ha
        · exact Or.inl (Or.inl (Or.inl (hf0 ⟨a.1, ha⟩)))
        · have haN : a.1 < N := by simpa [hG'L] using a.2
          dsimp only
          by_cases ha1 : a.1 < m1
          · exact Or.inl (Or.inl (Or.inr ⟨a.1 - m, by omega, by omega, by omega⟩))
          · exact Or.inl (Or.inr ⟨a.1 - m1, by omega, by omega, by omega⟩)
    constructor
    · rintro ⟨hm', CA, CB, hmin, hbal⟩
      have hmG : G.HasPerfectMatching := hmatchG'_iff.mp hm'
      refine ⟨hmG, ?_⟩
      obtain ⟨hcov, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm').mp hmin
      have hcardL : G'.leftVerts.toFinset.card = N := by
        rw [hG'L, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      rw [hcardL] at hcard
      have hCA_k : CA.card = k := by omega
      have hCB_k : CB.card = k := by omega
      have hY_sub : ∀ i < t, m1 + i ∈ CB := by
        intro i hi
        have hex_a : ∃ a < m1, a ∉ CA := by
          by_contra hall
          push Not at hall
          have hsub : (List.range m1).toFinset ⊆ CA := fun a ha =>
            hall a (List.mem_range.mp (List.mem_toFinset.mp ha))
          have hle := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
          omega
        obtain ⟨a, ha, haNot⟩ := hex_a
        have hedge : (a, m1 + i) ∈ G'.edges := by
          simp only [hG'def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          exact Or.inr ⟨a, ha, i, hi, rfl⟩
        exact (hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega) hedge).resolve_left haNot
      let CA0 : Finset (Fin m) := Finset.univ.filter fun i => i.1 ∈ CA
      let CB0 : Finset (Fin m) := Finset.univ.filter fun j => j.1 ∈ CB
      have hcov0 : ∀ i j : Fin m, (i.1, j.1) ∈ E0 → i ∈ CA0 ∨ j ∈ CB0 := fun i j hij => by
        have hedge : (i.1, j.1) ∈ G'.edges := by simp [hG'def, hij]
        rcases hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega) hedge with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hCA0_le : CA0.card ≤ k := by
        have hsub : CA0.image Fin.val ⊆ CA := fun v hv => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hi).2
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective] at this; omega
      have hCB0_le : CB0.card ≤ l := by
        let Yset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
        have hsub : CB0.image Fin.val ∪ Yset ⊆ CB := by
          intro v hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hj).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
            exact hY_sub i (List.mem_range.mp (List.mem_toFinset.mp hi))
        have hdisj : Disjoint (CB0.image Fin.val) Yset := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h2
          have := j.2; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
        omega
      have hge_m : m ≤ CA0.card + CB0.card := by
        obtain ⟨f0, hf0⟩ := hmatch0_iff.mp hmG
        have hsub : (Finset.univ : Finset (Fin m)) ⊆ CA0 ∪ CB0.image f0.symm := by
          intro i _
          rcases hcov0 i (f0 i) (hf0 i) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f0 i, h2, by simp⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ f0.symm.injective] at hle
        exact hle
      have hiso_cov : ∀ j < d, m + j ∈ CA ∨ m + j ∈ CB := fun j hj =>
        hcov.2.2 _ (by rw [hG'L, List.mem_range]; omega) _
          (by rw [hG'R, List.mem_range]; omega)
          (by simp only [hG'def, List.mem_append, List.mem_map, List.mem_range];
              exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
      have hsum_le : CA0.card + CB0.card ≤ m := by
        let CA_iso := (List.range d).toFinset.filter (fun j => m + j ∈ CA)
        let CB_iso := (List.range d).toFinset.filter (fun j => m + j ∈ CB)
        have hd_le : d ≤ CA_iso.card + CB_iso.card := by
          have hsub : (List.range d).toFinset ⊆ CA_iso ∪ CB_iso := fun j hj => by
            rcases hiso_cov j (List.mem_range.mp (List.mem_toFinset.mp hj)) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h2⟩)
          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rwa [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at this
        let Yset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
        have hCA_lb : CA0.card + CA_iso.card ≤ CA.card := by
          have hsub : CA0.image Fin.val ∪ CA_iso.image (m + ·) ⊆ CA := by
            intro v hv
            rcases Finset.mem_union.mp hv with h1 | h2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hi).2
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
          have hd1 : Disjoint (CA0.image Fin.val) (CA_iso.image (m + ·)) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
            have := i.2; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_image_of_injective _ (fun a b h => by omega)] at hle
          exact hle
        have hCB_lb : CB0.card + CB_iso.card + t ≤ CB.card := by
          have hsub : (CB0.image Fin.val ∪ CB_iso.image (m + ·)) ∪ Yset ⊆ CB := by
            intro v hv
            rcases Finset.mem_union.mp hv with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hj).2
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h3
              exact hY_sub i (List.mem_range.mp (List.mem_toFinset.mp hi))
          have hd1 : Disjoint (CB0.image Fin.val) (CB_iso.image (m + ·)) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
            have := i.2; omega
          have hd2 : Disjoint (CB0.image Fin.val ∪ CB_iso.image (m + ·)) Yset := by
            rw [Finset.disjoint_left]; intro v h12 h3
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
            rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h1; have := a.2; omega
            · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
              have := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1)
              omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_image_of_injective _ (fun a b h => by omega),
            Finset.card_image_of_injective _ (fun a b h => by omega),
            List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
          exact hle
        omega
      obtain ⟨CA', CB', hcov', hsum', hca', hcb'⟩ :=
        (hcov0_iff k l).mpr ⟨CA0, CB0, hcov0, le_antisymm hsum_le hge_m, hCA0_le, hCB0_le⟩
      refine ⟨CA', CB', (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mpr
        ⟨hcov', by rw [← length_distinctList G.leftVerts]; exact hsum'⟩, hca', hcb'⟩
    · rintro ⟨hmG, CA', CB', hmin', hca', hcb'⟩
      have hm' : G'.HasPerfectMatching := hmatchG'_iff.mpr hmG
      obtain ⟨hcov', hsum'⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hmG).mp hmin'
      rw [← length_distinctList G.leftVerts] at hsum'
      obtain ⟨CA0, CB0, hcov0, hsum0, hca0, hcb0⟩ :=
        (hcov0_iff k l).mp ⟨CA', CB', hcov', hsum', hca', hcb'⟩
      let padA : Finset ℕ := (List.range (k - CA0.card)).toFinset.image (m + ·)
      let padB : Finset ℕ :=
        ((List.range d).toFinset.filter (k - CA0.card ≤ ·)).image (m + ·)
      let Yset : Finset ℕ := (List.range t).toFinset.image (m1 + ·)
      let CA : Finset ℕ := CA0.image Fin.val ∪ padA
      let CB : Finset ℕ := (CB0.image Fin.val ∪ padB) ∪ Yset
      have hpadA_card : padA.card = k - CA0.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hpadB_card : padB.card = l - CB0.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
        have hfilt : ((List.range d).toFinset.filter (k - CA0.card ≤ ·)) =
            (List.range d).toFinset \ (List.range (k - CA0.card)).toFinset := by
          ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, List.mem_range]
          omega
        have hsub : (List.range (k - CA0.card)).toFinset ⊆ (List.range d).toFinset := by
          intro j hj; rw [List.mem_toFinset, List.mem_range] at hj ⊢; omega
        rw [hfilt, Finset.card_sdiff_of_subset hsub,
          List.toFinset_card_of_nodup List.nodup_range,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range, List.length_range]
        omega
      have hCA_card : CA.card = k := by
        have hd1 : Disjoint (CA0.image Fin.val) padA := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          have := i.2; omega
        rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ Fin.val_injective,
          hpadA_card]
        omega
      have hCB_card : CB.card = k := by
        have hd1 : Disjoint (CB0.image Fin.val) padB := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          have := i.2; omega
        have hd2 : Disjoint (CB0.image Fin.val ∪ padB) Yset := by
          rw [Finset.disjoint_left]; intro v h12 h3
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
          rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h1; have := a.2; omega
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
            have := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1); omega
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_image_of_injective _ Fin.val_injective, hpadB_card,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
        omega
      have hcardL : G'.leftVerts.toFinset.card = N := by
        rw [hG'L, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      refine ⟨hm', CA, CB, (BipartiteGraph.isMinVertexCover_iff_of_matching hm').mpr ⟨?_, ?_⟩,
        by omega⟩
      · refine ⟨fun v hv => ?_, fun v hv => ?_, fun a _ b _ he => ?_⟩
        · rw [hG'L, List.mem_toFinset, List.mem_range]
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := i.2; omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
            have := List.mem_range.mp (List.mem_toFinset.mp hj); omega
        · rw [hG'R, List.mem_toFinset, List.mem_range]
          rcases Finset.mem_union.mp hv with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; have := i.2; omega
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
              have := List.mem_range.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hj).1); omega
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h3
            have := List.mem_range.mp (List.mem_toFinset.mp hi); omega
        · simp only [hG'def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
            Prod.mk.injEq] at he
          rcases he with ((h0 | ⟨j, hj, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩) | ⟨_, _, i, hi, rfl, rfl⟩
          · obtain ⟨ha, hb⟩ := hE0_lt _ h0
            rcases hcov0 ⟨a, ha⟩ ⟨b, hb⟩ h0 with h1 | h2
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, h1, rfl⟩))
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨b, hb⟩, h2, rfl⟩)))
          · by_cases hjlt : j < k - CA0.card
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨j, List.mem_toFinset.mpr (List.mem_range.mpr hjlt), rfl⟩))
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_range.mpr hj),
                    by omega⟩, rfl⟩)))
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, List.mem_toFinset.mpr (List.mem_range.mpr hi), rfl⟩))
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, List.mem_toFinset.mpr (List.mem_range.mpr hi), rfl⟩))
      · rw [hcardL]; omega

theorem matchedMinCVCBToBalanced_mem_iff (x : MinCVCBInstance) :
    x ∈ MatchedMinCVCB ↔ matchedMinCVCBToBalanced x ∈ BalancedMinVCMB := by
  classical
  rcases x with ⟨G, k, l⟩
  unfold matchedMinCVCBToBalanced
  dsimp only
  set A := distinctList G.leftVerts
  set B := distinctList G.rightVerts
  set mA := A.length
  set mB := B.length
  by_cases hAB : mA ≠ mB
  · have hne : (mA != mB) = true := bne_iff_ne.mpr hAB
    simp only [hne, ↓reduceIte, noBalancedVCMB_not_mem, iff_false]
    rintro ⟨hm, _⟩
    have := BipartiteGraph.card_left_eq_card_right_of_matching hm
    rw [← length_distinctList G.leftVerts, ← length_distinctList G.rightVerts] at this
    exact hAB this
  · push Not at hAB
    simp only [hAB, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hkl0 : k = 0 ∨ l = 0
    · have hb : (k == 0 || l == 0) = true := by rcases hkl0 with rfl | rfl <;> simp
      simp only [hb, ↓reduceIte, noBalancedVCMB_not_mem, iff_false]
      rintro ⟨_, hk, hl, _⟩
      dsimp only at hk hl; omega
    · push Not at hkl0
      have hb : (k == 0 || l == 0) = false := by
        simp [beq_eq_false_iff_ne.mpr hkl0.1, beq_eq_false_iff_ne.mpr hkl0.2]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : mB = 0
      · simp only [hm0, beq_self_eq_true, ↓reduceIte]
        have hL0 : G.leftVerts = [] := by
          have h1 := length_distinctList G.leftVerts
          dsimp only [mA, A, mB, B] at hAB hm0
          have hemp : G.leftVerts.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
          exact List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
            Finset.notMem_empty x (hemp ▸ List.mem_toFinset.mpr hx)
        have hR0 : G.rightVerts = [] := by
          have h1 := length_distinctList G.rightVerts
          dsimp only [mB, B] at hm0
          have hemp : G.rightVerts.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
          exact List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
            Finset.notMem_empty x (hemp ▸ List.mem_toFinset.mpr hx)
        have hboth : (⟨[], [], []⟩ : BipartiteGraph) ∈ BalancedMinVCMB := by
          refine ⟨⟨Equiv.refl _, fun a => nomatch a.2⟩, ∅, ∅, ?_, rfl⟩
          exact ⟨⟨by simp, by simp, fun _ h => nomatch h⟩, fun _ _ _ => Nat.zero_le _⟩
        simp only [hboth, iff_true]
        refine ⟨⟨Equiv.subtypeEquivRight fun _ => by rw [hL0, hR0],
            fun ⟨_, hv⟩ => by rw [hL0] at hv; exact absurd hv List.not_mem_nil⟩,
          Nat.pos_of_ne_zero hkl0.1, Nat.pos_of_ne_zero hkl0.2,
          ∅, ∅, ⟨⟨by simp [hL0], by simp [hR0],
              fun _ h => by rw [hL0] at h; exact absurd h List.not_mem_nil⟩,
            fun _ _ _ => Nat.zero_le _⟩, Nat.zero_le _, Nat.zero_le _⟩
      · simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte]
        have hkCap : Cslib.BitString.boundedBinaryValue mB (encNat k).reverse = min mB k := by
          simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
            Cslib.BitString.binaryValue_reverse_bits]
        have hlCap : Cslib.BitString.boundedBinaryValue mB (encNat l).reverse = min mB l := by
          simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
            Cslib.BitString.binaryValue_reverse_bits]
        rw [hkCap, hlCap]
        have hmPos : 0 < mB := Nat.pos_of_ne_zero hm0
        have hkPos : 0 < min mB k := lt_min hmPos (Nat.pos_of_ne_zero hkl0.1)
        have hlPos : 0 < min mB l := lt_min hmPos (Nat.pos_of_ne_zero hkl0.2)
        by_cases hsum_lt : min mB k + min mB l < mB
        · simp only [hsum_lt, decide_true, ↓reduceIte, noBalancedVCMB_not_mem, iff_false]
          rintro ⟨hm, _, _, CA, CB, hmin, hca, hcb⟩
          obtain ⟨hcov, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm).mp hmin
          have hCA_le : CA.card ≤ mB := by
            rw [← hAB]; dsimp only [mA, A]; rw [length_distinctList]
            exact Finset.card_le_card hcov.1
          have hCB_le : CB.card ≤ mB := by
            dsimp only [mB, B]; rw [length_distinctList]; exact Finset.card_le_card hcov.2.1
          rw [← length_distinctList G.leftVerts] at hcard
          dsimp only [mA, A, mB, B] at hAB hCA_le hCB_le hsum_lt hca hcb
          omega
        · simp only [hsum_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hAB] at hmPos hkPos hlPos hsum_lt
          have hge_mA : (distinctList G.leftVerts).length ≤ min mA k + min mA l := by
            have hmA_def : mA = (distinctList G.leftVerts).length := rfl
            omega
          rw [← hAB, buildBalancedGraph_mem_iff hAB hkPos hlPos hge_mA,
            mem_MatchedMinCVCB, mem_MinCVCB]
          constructor
          · rintro ⟨hm, _, _, CA, CB, hmin, hca, hcb⟩
            obtain ⟨hcov, _⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm).mp hmin
            have hCA_le : CA.card ≤ mA := by
              dsimp only [mA, A]; rw [length_distinctList]; exact Finset.card_le_card hcov.1
            have hCB_le : CB.card ≤ mA := by
              rw [hAB]; dsimp only [mB, B]; rw [length_distinctList]
              exact Finset.card_le_card hcov.2.1
            exact ⟨hm, CA, CB, hmin, le_min (by omega) hca, le_min (by omega) hcb⟩
          · rintro ⟨hm, CA, CB, hmin, hca, hcb⟩
            exact ⟨hm, Nat.pos_of_ne_zero hkl0.1, Nat.pos_of_ne_zero hkl0.2, CA, CB, hmin,
              hca.trans (min_le_right _ _), hcb.trans (min_le_right _ _)⟩

/-- Every instance `x` whose graph has canonical diagonal matching maps under
`matchedMinCVCBToBalanced` to a graph with canonical diagonal matching. -/
theorem matchedMinCVCBToBalanced_canonical_diag {x : MinCVCBInstance} {M : ℕ}
    (hL : x.graph.leftVerts = List.range M) (hR : x.graph.rightVerts = List.range M)
    (hdiag : ∀ p < M, (p, p) ∈ x.graph.edges) :
    (distinctList (matchedMinCVCBToBalanced x).leftVerts).length =
      (distinctList (matchedMinCVCBToBalanced x).rightVerts).length ∧
    ∀ i < (distinctList (matchedMinCVCBToBalanced x).leftVerts).length,
      (i, i) ∈ normBipartiteEdges (matchedMinCVCBToBalanced x) := by
  have hcanon : ∀ (H : BipartiteGraph) (N : ℕ),
      H.leftVerts = List.range N → H.rightVerts = List.range N →
      (∀ p < N, (p, p) ∈ H.edges) →
      (distinctList H.leftVerts).length = (distinctList H.rightVerts).length ∧
      ∀ i < (distinctList H.leftVerts).length, (i, i) ∈ normBipartiteEdges H := by
    intro H N hHL hHR hHd
    have hEqLR : H.leftVerts = H.rightVerts := hHL.trans hHR.symm
    refine ⟨by rw [hEqLR], fun i hi => ?_⟩
    rw [mem_normBipartiteEdges]
    have hiR : i < (distinctList H.rightVerts).length := by rwa [← hEqLR]
    refine ⟨hi, hiR, ?_⟩
    have hv : (distinctList H.leftVerts)[i]'hi < N :=
      List.mem_range.mp (hHL ▸ mem_distinctList.mp (List.getElem_mem hi))
    have hEq : (distinctList H.rightVerts)[i]'hiR = (distinctList H.leftVerts)[i]'hi := by
      congr 1; exact congrArg distinctList hEqLR.symm
    rw [hEq]
    exact hHd _ hv
  have hE0_diag : ∀ i < (distinctList x.graph.leftVerts).length,
      (i, i) ∈ normBipartiteEdges x.graph :=
    (hcanon x.graph M hL hR hdiag).2
  unfold matchedMinCVCBToBalanced
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact hcanon noBalancedVCMB 1 (by decide) (by decide) fun p hp => by
      have : p = 0 := by omega
      subst this; simp [noBalancedVCMB]
  · exact hcanon noBalancedVCMB 1 (by decide) (by decide) fun p hp => by
      have : p = 0 := by omega
      subst this; simp [noBalancedVCMB]
  · exact hcanon ⟨[], [], []⟩ 0 rfl rfl fun _ hp => nomatch hp
  · exact hcanon noBalancedVCMB 1 (by decide) (by decide) fun p hp => by
      have : p = 0 := by omega
      subst this; simp [noBalancedVCMB]
  · unfold buildBalancedGraph
    dsimp only
    set mA := (distinctList x.graph.leftVerts).length
    set kCap := Cslib.BitString.boundedBinaryValue mA (encNat x.k).reverse
    set lCap := Cslib.BitString.boundedBinaryValue mA (encNat x.l).reverse
    have hm_le : mA ≤ kCap + lCap := by
      simp only [decide_eq_true_eq, not_lt] at h4; exact h4
    split_ifs with hkl
    · refine hcanon _ (kCap + lCap + (lCap - kCap)) rfl rfl fun p hp => ?_
      simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
      by_cases hpm : p < mA
      · exact Or.inl (Or.inl (Or.inl (hE0_diag p hpm)))
      · by_cases hpm1 : p < kCap + lCap
        · exact Or.inl (Or.inl (Or.inr ⟨p - mA, by omega, by omega, by omega⟩))
        · exact Or.inl (Or.inr ⟨p - (kCap + lCap), by omega, by omega, by omega⟩)
    · refine hcanon _ (kCap + lCap + (kCap - lCap)) rfl rfl fun p hp => ?_
      simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
      by_cases hpm : p < mA
      · exact Or.inl (Or.inl (Or.inl (hE0_diag p hpm)))
      · by_cases hpm1 : p < kCap + lCap
        · exact Or.inl (Or.inl (Or.inr ⟨p - mA, by omega, by omega, by omega⟩))
        · exact Or.inl (Or.inr ⟨p - (kCap + lCap), by omega, by omega, by omega⟩)

theorem computableInPolyTime_distinctList :
    ComputableInPolyTime distinctList (encList encNat) (encList encNat) := by
  unfold distinctList
  fun_prop

theorem computableInPolyTime_normBipartiteEdges :
    ComputableInPolyTime normBipartiteEdges encBipartiteGraph
      (encList (encPair encUnary encUnary)) := by
  have hpair : ComputableInPolyTime
      (fun G : BipartiteGraph => ((distinctList G.leftVerts, distinctList G.rightVerts), G.edges))
      encBipartiteGraph
      (encPair (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat))) :=
    ((computableInPolyTime_distinctList.comp (by fun_prop)).prod
      (computableInPolyTime_distinctList.comp (by fun_prop))).prod (by fun_prop)
  have hfilt : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × List (ℕ × ℕ) =>
        q.2.filter fun e => decide (e.1 ∈ q.1.1) && decide (e.2 ∈ q.1.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) :=
    filterWithInput (encA := encPair encNat encNat) (by fun_prop) (by fun_prop)
  have hmap : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × List (ℕ × ℕ) =>
        (q.2.filter fun e => decide (e.1 ∈ q.1.1) && decide (e.2 ∈ q.1.2)).map
          fun e => (q.1.1.idxOf e.1, q.1.2.idxOf e.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList (encPair encNat encNat)))
      (encList (encPair encUnary encUnary)) :=
    mapWithInput (encA := encPair encNat encNat) (encB := encPair encUnary encUnary) hfilt
      (by fun_prop)
  have h := hmap.comp hpair
  convert h using 1
  funext G
  simp only [normBipartiteEdges, Function.comp_def]

private theorem computableInPolyTime_shiftDiag :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).map fun i => (p.1 + i, p.1 + i))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
  mapWithInput (encA := encUnary) (encB := encPair encNat encNat) (by fun_prop)
    ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))

private theorem computableInPolyTime_dummyCrossL :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range p.2).flatMap fun i => (List.range p.1).map fun b => (p.1 + i, b))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
  flatMapWithInput (encA := encUnary) (by fun_prop)
    (mapWithInput (encA := encUnary) (encB := encPair encNat encNat) (by fun_prop)
      ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))))

private theorem computableInPolyTime_dummyCrossR :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range p.1).flatMap fun a => (List.range p.2).map fun i => (a, p.1 + i))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
  flatMapWithInput (encA := encUnary) (by fun_prop)
    (mapWithInput (encA := encUnary) (encB := encPair encNat encNat) (by fun_prop)
      ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))))

private theorem computableInPolyTime_unaryPairsToBinary :
    ComputableInPolyTime (fun E : List (ℕ × ℕ) => E)
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
  have h : ComputableInPolyTime (fun E : List (ℕ × ℕ) => E.map fun e => (e.1, e.2))
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) :=
    mapWithInput (encA := encPair encUnary encUnary) (encB := encPair encNat encNat) (by fun_prop)
      ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
  simpa only [List.map_id'] using h

private theorem computableInPolyTime_buildBalancedGraph :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => buildBalancedGraph p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList (encPair encUnary encUnary)))
      encBipartiteGraph := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1) encP encUnary :=
    by fun_prop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.2) encP encUnary :=
    by fun_prop
  have hl : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.2) encP encUnary :=
    by fun_prop
  have hm1 := unary_add' hk hl
  have hd := unary_sub' hm1 hm
  have hbase := computableInPolyTime_unaryPairsToBinary.comp
    (by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.2) encP _)
  have hiso := computableInPolyTime_shiftDiag.comp (hm.prod hd)
  have hbi := (listAppend (encPair encNat encNat)).comp (hbase.prod hiso)
  have ht1 := unary_sub' hl hk
  have hverts1 := computableInPolyTime_rangeNat.comp (unary_add' hm1 ht1)
  have hdm1 := computableInPolyTime_shiftDiag.comp (hm1.prod ht1)
  have hdc1 := computableInPolyTime_dummyCrossL.comp (hm1.prod ht1)
  have hthen := encBipartiteGraph_mk_polyTime hverts1 hverts1
    ((listAppend (encPair encNat encNat)).comp
      (((listAppend (encPair encNat encNat)).comp (hbi.prod hdm1)).prod hdc1))
  have ht2 := unary_sub' hk hl
  have hverts2 := computableInPolyTime_rangeNat.comp (unary_add' hm1 ht2)
  have hdm2 := computableInPolyTime_shiftDiag.comp (hm1.prod ht2)
  have hdc2 := computableInPolyTime_dummyCrossR.comp (hm1.prod ht2)
  have helse := encBipartiteGraph_mk_polyTime hverts2 hverts2
    ((listAppend (encPair encNat encNat)).comp
      (((listAppend (encPair encNat encNat)).comp (hbi.prod hdm2)).prod hdc2))
  have h := ite (unary_le' hk hl) hthen helse
  convert h using 1
  funext p
  simp only [buildBalancedGraph, Function.comp_def]

private def balancedPost
    (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ))) : BipartiteGraph :=
  if p.1.1.1 != p.1.1.2 then noBalancedVCMB
  else if p.2.1.1 == 0 || p.2.1.2 == 0 then noBalancedVCMB
  else if p.1.1.1 == 0 then ⟨[], [], []⟩
  else if decide (p.1.2.1 + p.1.2.2 < p.1.1.1) then noBalancedVCMB
  else buildBalancedGraph p.1.1.1 p.1.2.1 p.1.2.2 p.2.2

private theorem computableInPolyTime_balancedPost :
    ComputableInPolyTime balancedPost
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair (encPair encNat encNat) (encList (encPair encUnary encUnary))))
      encBipartiteGraph := by
  let encP := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encPair encNat encNat) (encList (encPair encUnary encUnary)))
  have hmA : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.1.1) encP encUnary := by
    fun_prop
  have hmB : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.1.2) encP encUnary := by
    fun_prop
  have hkC : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.2.1) encP encUnary := by
    fun_prop
  have hlC : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.2.2) encP encUnary := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.1.1) encP encNat := by
    fun_prop
  have hl : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.1.2) encP encNat := by
    fun_prop
  have hE0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hne : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.1.1 != p.1.1.2)
      encP encBool := by
    have h := bool_not.comp (unary_beq hmA hmB)
    convert h using 1
    funext p
    simp [_root_.bne]
  have hkl0 := bool_or.comp
    ((ComputableInPolyTime.beq (encB := encNat) hk (const 0)).prod
      (ComputableInPolyTime.beq (encB := encNat) hl (const 0)))
  have hbuild := computableInPolyTime_buildBalancedGraph.comp (((hmA.prod hkC).prod hlC).prod hE0)
  have h := ite hne (const noBalancedVCMB)
    (ite hkl0 (const noBalancedVCMB)
      (ite (unary_beq hmA (const 0)) (const ⟨[], [], []⟩)
        (ite (unary_lt' (unary_add' hkC hlC) hmA) (const noBalancedVCMB) hbuild)))
  convert h using 1
  funext p
  simp only [balancedPost, Function.comp_def]

theorem computableInPolyTime_matchedMinCVCBToBalanced :
    ComputableInPolyTime matchedMinCVCBToBalanced encMinCVCBInstance encBipartiteGraph := by
  have hmA : ComputableInPolyTime
      (fun x : MinCVCBInstance => (distinctList x.graph.leftVerts).length)
      encMinCVCBInstance encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hmB : ComputableInPolyTime
      (fun x : MinCVCBInstance => (distinctList x.graph.rightVerts).length)
      encMinCVCBInstance encUnary :=
    (length_list encNat).comp (computableInPolyTime_distinctList.comp (by fun_prop))
  have hk : ComputableInPolyTime (fun x : MinCVCBInstance => x.k) encMinCVCBInstance encNat := by
    fun_prop
  have hl : ComputableInPolyTime (fun x : MinCVCBInstance => x.l) encMinCVCBInstance encNat := by
    fun_prop
  have hkCap := bitsBoundedBinaryValueWithInput hmA (bitsReverse.comp (encoding_comp hk))
  have hlCap := bitsBoundedBinaryValueWithInput hmA (bitsReverse.comp (encoding_comp hl))
  have hG : ComputableInPolyTime (fun x : MinCVCBInstance => x.graph)
      encMinCVCBInstance encBipartiteGraph := by fun_prop
  have hE0 := computableInPolyTime_normBipartiteEdges.comp hG
  have hpre := ((hmA.prod hmB).prod (hkCap.prod hlCap)).prod ((hk.prod hl).prod hE0)
  have h := computableInPolyTime_balancedPost.comp hpre
  convert h using 1
  funext x
  simp only [matchedMinCVCBToBalanced, balancedPost, Function.comp_def]

/-- `MatchedMinCVCB` reduces in polynomial time to `BalancedMinVCMB` (Lemma 5.2). -/
theorem polyTimeReducible_matchedMinCVCB_balancedMinVCMB :
    PolyTimeReducible encMinCVCBInstance encBipartiteGraph MatchedMinCVCB BalancedMinVCMB :=
  ⟨matchedMinCVCBToBalanced, computableInPolyTime_matchedMinCVCBToBalanced,
    matchedMinCVCBToBalanced_mem_iff⟩

/-- **Lemma 5.2** (`main.tex:1069`): `Balanced Min-VCMB` is NP-hard. -/
theorem lemma_5_2_balancedMinVCMB_npHard :
    NPHard encBipartiteGraph BalancedMinVCMB :=
  corollary_5_1_matchedMinCVCB_npHard.trans polyTimeReducible_matchedMinCVCB_balancedMinVCMB

/-- `CanonicalMatchedBalancedMinVCMB` is NP-hard (combining Corollary 5.1 and Lemma 5.2 while
preserving the canonical diagonal perfect matching `(i, i)`). -/
theorem canonicalMatchedBalancedMinVCMB_npHard :
    NPHard encBipartiteGraph CanonicalMatchedBalancedMinVCMB := by
  refine Clique_npHard.trans ⟨matchedMinCVCBToBalanced ∘ cliqueToMatchedMinCVCB,
    computableInPolyTime_matchedMinCVCBToBalanced.comp computableInPolyTime_cliqueToMatchedMinCVCB,
    fun x => ?_⟩
  simp only [Function.comp_apply, CanonicalMatchedBalancedMinVCMB, Set.mem_ofPred_eq]
  obtain ⟨N, hL, hR, hdiag⟩ := cliqueToMatchedMinCVCB_diag x
  have hcan := matchedMinCVCBToBalanced_canonical_diag hL hR hdiag
  rw [cliqueToMatchedMinCVCB_mem_iff x, matchedMinCVCBToBalanced_mem_iff]
  exact ⟨fun h => ⟨hcan.1, hcan.2, h⟩, fun h => h.2.2⟩

end Papers.arxiv_2303_07290
