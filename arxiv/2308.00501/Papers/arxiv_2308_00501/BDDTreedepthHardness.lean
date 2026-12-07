module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import Papers.arxiv_2308_00501.BDDTreedepthCore

import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Papers.arxiv_2308_00501.BDDTreedepthForward
import Papers.arxiv_2308_00501.BDDTreedepthPoly
import Papers.arxiv_2308_00501.BDDTreedepthSwitch

/-!
# Section 5 Foundation: W[1]-Hardness of BDD Parameterized by Treedepth (`BDDTreedepthHardness`)

This module proves the backward direction of `cliqueToBDDGraphRaw`, full correctness
`cliqueToBDD_mem_iff`, and establishes that \textsc{Bounded-Degree Deletion} (\textsc{BDD}) is
$\mathrm{W}[1]$-hard when parameterized by treedepth (re-proved unconditionally from
`Cslib.Complexity.Clique_wHard` on standard Lean axioms, citing Ganian et al., 2021).

## Main results

* `Papers.«arxiv-2308.00501».cliqueToBDD_mem_iff`:
  `x ∈ Clique ↔ cliqueToBDD x ∈ BDD`.
* `Papers.«arxiv-2308.00501».bdd_wHard_treedepth`:
  `WHard 1 encBDD (fun x => graphTD x.graph) BDD`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph

/-- Backward correctness in the nontrivial regime (`2 ≤ m ≤ n`, `1 ≤ dirEdges.length`,
all entries of `dirEdges` in `[0, n) × [0, n)`): any BDD solution of size `cliqueToBDDBudget`
recovers a map `f : ℕ → ℕ` with `∀ a < m, f a < n` and `∀ a < b < m, (f a, f b) ∈ dirEdges`. -/
private lemma cliqueToBDDGraphRaw_backward {m n : ℕ} {dirEdges : List (ℕ × ℕ)}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hE : 1 ≤ dirEdges.length)
    (hdir_lt : ∀ e ∈ dirEdges, e.1 < n ∧ e.2 < n)
    (hsol : HasBDDSolution (cliqueToBDDGraphRaw m n dirEdges).induced
      (bddR m n dirEdges) (cliqueToBDDBudget m n dirEdges.length)) :
    ∃ f : ℕ → ℕ, (∀ a < m, f a < n) ∧ (∀ a b, a < b → b < m → (f a, f b) ∈ dirEdges) := by
  classical
  rw [hasBDDSolution_induced_iff_nat] at hsol
  obtain ⟨S, hS⟩ := hsol
  let H := cliqueToBDDGraphRaw m n dirEdges
  let r := bddR m n dirEdges
  let wV := vSwWidth m n
  let wE := eSwWidth n
  let E := dirEdges.length
  have hr3 : 3 ≤ r := by rw [show r = bddR m n dirEdges from rfl, bddR_eq]; omega
  have hwV2 : 2 ≤ wV := by
    rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
    have : 1 ≤ (m - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hwE2 : 2 ≤ wE := by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
  let domV : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range n
  let domE : Finset ((ℕ × ℕ) × ℕ) := (modPairsLt m).toFinset ×ˢ Finset.range E
  let vSet : ℕ × ℕ → Finset ℕ := fun av => (switchVerts (vSwId av.1 av.2) wV r).toFinset ∩ S
  let eSet : (ℕ × ℕ) × ℕ → Finset ℕ := fun pe =>
    (switchVerts (eSwId pe.1.1 pe.1.2 pe.2) wE r).toFinset ∩ S
  -- Step 1: Apply atomic switch dichotomy to every vertex and edge switch.
  have hvDic : ∀ av ∈ domV,
      wV + 1 ≤ (vSet av).card ∧
      ((vSet av).card = wV + 1 →
        (∀ j < wV, swPortP (vSwId av.1 av.2) j ∈ S ∧ swPortQ (vSwId av.1 av.2) j ∉ S) ∨
        (∀ j < wV, swPortQ (vSwId av.1 av.2) j ∈ S ∧ swPortP (vSwId av.1 av.2) j ∉ S)) := by
    intro av hav
    have ha := Finset.mem_range.mp (Finset.mem_product.mp hav).1
    have hv := Finset.mem_range.mp (Finset.mem_product.mp hav).2
    refine atomic_switch_dichotomy hS hwV2 hr3 (fun u hu => ?_) (fun e he => ?_)
    · rw [cliqueToBDDGraphRaw_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; right; exact ⟨av.1, ha, av.2, hv, hu⟩
    · rw [cliqueToBDDGraphRaw_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; right; exact ⟨av.1, ha, av.2, hv, he⟩
  have heDic : ∀ pe ∈ domE,
      wE + 1 ≤ (eSet pe).card ∧
      ((eSet pe).card = wE + 1 →
        (∀ j < wE, swPortP (eSwId pe.1.1 pe.1.2 pe.2) j ∈ S ∧
          swPortQ (eSwId pe.1.1 pe.1.2 pe.2) j ∉ S) ∨
        (∀ j < wE, swPortQ (eSwId pe.1.1 pe.1.2 pe.2) j ∈ S ∧
          swPortP (eSwId pe.1.1 pe.1.2 pe.2) j ∉ S)) := by
    intro pe hpe
    have hp := List.mem_toFinset.mp (Finset.mem_product.mp hpe).1
    have heIdx := Finset.mem_range.mp (Finset.mem_product.mp hpe).2
    refine atomic_switch_dichotomy hS hwE2 hr3 (fun u hu => ?_) (fun e he => ?_)
    · rw [cliqueToBDDGraphRaw_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      right; exact ⟨pe.1, hp, pe.2, heIdx, hu⟩
    · rw [cliqueToBDDGraphRaw_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      right; exact ⟨pe.1, hp, pe.2, heIdx, he⟩
  -- Step 2: Zero-slack accounting forces every switch to have exact size `W + 1` and forces
  -- `S` to contain ONLY switch vertices (`v % 10 ≥ 2`).
  let allSwS : Finset ℕ := domV.biUnion vSet ∪ domE.biUnion eSet
  have hall_sub : allSwS ⊆ S := Finset.union_subset
    (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hpdV : (domV : Set (ℕ × ℕ)).PairwiseDisjoint vSet := fun x _ y _ hne =>
    (disjoint_switchVerts_of_ne (fun h => hne (Prod.ext (vSwId_inj h).1 (vSwId_inj h).2))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hpdE : (domE : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint eSet := fun x _ y _ hne =>
    (disjoint_switchVerts_of_ne (fun h => by
      have hi := eSwId_inj h; exact hne (Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hdisjVE : Disjoint (domV.biUnion vSet) (domE.biUnion eSet) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨av, _, hav⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨pe, _, hpe⟩ := Finset.mem_biUnion.mp h2
    exact Finset.disjoint_left.mp
      (disjoint_switchVerts_of_ne (vSwId_ne_eSwId av.1 av.2 pe.1.1 pe.1.2 pe.2))
      (Finset.mem_inter.mp hav).1 (Finset.mem_inter.mp hpe).1
  have hall_card : allSwS.card =
      ∑ av ∈ domV, (vSet av).card + ∑ pe ∈ domE, (eSet pe).card := by
    rw [show allSwS = domV.biUnion vSet ∪ domE.biUnion eSet from rfl,
      Finset.card_union_of_disjoint hdisjVE, Finset.card_biUnion hpdV, Finset.card_biUnion hpdE]
  have hsumV_ge : m * n * (wV + 1) ≤ ∑ av ∈ domV, (vSet av).card := by
    have h := Finset.sum_le_sum (s := domV) (f := fun _ => wV + 1) (g := fun av => (vSet av).card)
      (fun av hav => (hvDic av hav).1)
    simpa [domV, smul_eq_mul] using h
  have hsumE_ge : (modPairsLt m).length * E * (wE + 1) ≤ ∑ pe ∈ domE, (eSet pe).card := by
    have h := Finset.sum_le_sum (s := domE) (f := fun _ => wE + 1) (g := fun pe => (eSet pe).card)
      (fun pe hpe => (heDic pe hpe).1)
    simpa [domE, List.toFinset_card_of_nodup (nodup_modPairsLt m), smul_eq_mul] using h
  have hbudget : cliqueToBDDBudget m n E =
      m * n * (wV + 1) + (modPairsLt m).length * E * (wE + 1) := cliqueToBDDBudget_eq m n E
  have hS_le : S.card ≤ cliqueToBDDBudget m n E := (isBDDSolNat_iff.mp hS).1
  have hall_le : allSwS.card ≤ S.card := Finset.card_le_card hall_sub
  have hall_eq_S : allSwS = S := Finset.eq_of_subset_of_card_le hall_sub (by omega)
  have hS_ge2 : ∀ u ∈ S, 2 ≤ u % 10 := by
    intro u hu
    rw [← hall_eq_S] at hu
    rcases Finset.mem_union.mp hu with hV | hE'
    · obtain ⟨av, _, hav⟩ := Finset.mem_biUnion.mp hV
      exact (mem_switchVerts_sw (List.mem_toFinset.mp (Finset.mem_inter.mp hav).1)).1
    · obtain ⟨pe, _, hpe⟩ := Finset.mem_biUnion.mp hE'
      exact (mem_switchVerts_sw (List.mem_toFinset.mp (Finset.mem_inter.mp hpe).1)).1
  have hsumV_eq : ∑ av ∈ domV, (vSet av).card = m * n * (wV + 1) := by omega
  have hsumE_eq : ∑ pe ∈ domE, (eSet pe).card = (modPairsLt m).length * E * (wE + 1) := by omega
  have hvEq : ∀ av ∈ domV, (vSet av).card = wV + 1 := by
    intro av hav
    by_contra hne
    have hgt : wV + 2 ≤ (vSet av).card := by have := (hvDic av hav).1; omega
    have hsplit := Finset.add_sum_erase domV (fun x => (vSet x).card) hav
    have herase : (domV.card - 1) * (wV + 1) ≤ ∑ x ∈ domV.erase av, (vSet x).card := by
      have h := Finset.sum_le_sum (s := domV.erase av) (f := fun _ => wV + 1)
        (g := fun x => (vSet x).card)
        (fun x hx => (hvDic x (Finset.mem_of_mem_erase hx)).1)
      simpa [Finset.card_erase_of_mem hav, smul_eq_mul] using h
    have hdomV : domV.card = m * n := by simp [domV]
    have hdomV_pos : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    have hmul : (m * n - 1) * (wV + 1) + (wV + 1) = m * n * (wV + 1) := by
      cases hk : m * n with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    rw [hdomV] at herase
    omega
  have heEq : ∀ pe ∈ domE, (eSet pe).card = wE + 1 := by
    intro pe hpe
    by_contra hne
    have hgt : wE + 2 ≤ (eSet pe).card := by have := (heDic pe hpe).1; omega
    have hsplit := Finset.add_sum_erase domE (fun x => (eSet x).card) hpe
    have herase : (domE.card - 1) * (wE + 1) ≤ ∑ x ∈ domE.erase pe, (eSet x).card := by
      have h := Finset.sum_le_sum (s := domE.erase pe) (f := fun _ => wE + 1)
        (g := fun x => (eSet x).card)
        (fun x hx => (heDic x (Finset.mem_of_mem_erase hx)).1)
      simpa [Finset.card_erase_of_mem hpe, smul_eq_mul] using h
    have hdomE : domE.card = (modPairsLt m).length * E := by
      simp [domE, List.toFinset_card_of_nodup (nodup_modPairsLt m)]
    have hmp_pos : 1 ≤ (modPairsLt m).length := by
      have := two_mul_length_modPairsLt m
      have h2 : 2 ≤ m * (m - 1) := by
        have h1 : 2 * 1 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
        omega
      omega
    have hdomE_pos : 1 ≤ (modPairsLt m).length * E := Nat.mul_pos hmp_pos (by omega)
    have hmul : ((modPairsLt m).length * E - 1) * (wE + 1) + (wE + 1) =
        (modPairsLt m).length * E * (wE + 1) := by
      cases hk : (modPairsLt m).length * E with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    rw [hdomE] at herase
    omega
  -- Clean LEFT/RIGHT predicates on switches.
  let vLeft (a v : ℕ) : Prop := swPortP (vSwId a v) 0 ∈ S
  let eLeft (a b eIdx : ℕ) : Prop := swPortP (eSwId a b eIdx) 0 ∈ S
  have hvState : ∀ a < m, ∀ v < n,
      (vLeft a v → ∀ j < wV, swPortP (vSwId a v) j ∈ S ∧ swPortQ (vSwId a v) j ∉ S) ∧
      (¬ vLeft a v → ∀ j < wV, swPortQ (vSwId a v) j ∈ S ∧ swPortP (vSwId a v) j ∉ S) := by
    intro a ha v hv
    have hav : (a, v) ∈ domV :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hv⟩
    rcases (hvDic (a, v) hav).2 (hvEq (a, v) hav) with hL | hR
    · exact ⟨fun _ => hL, fun h => (h (hL 0 (by omega)).1).elim⟩
    · exact ⟨fun h => ((hR 0 (by omega)).2 h).elim, fun _ => hR⟩
  have heState : ∀ a b, a < b → b < m → ∀ eIdx < E,
      (eLeft a b eIdx → ∀ j < wE, swPortP (eSwId a b eIdx) j ∈ S ∧
        swPortQ (eSwId a b eIdx) j ∉ S) ∧
      (¬ eLeft a b eIdx → ∀ j < wE, swPortQ (eSwId a b eIdx) j ∈ S ∧
        swPortP (eSwId a b eIdx) j ∉ S) := by
    intro a b hab hb eIdx heIdx
    have hpe : ((a, b), eIdx) ∈ domE := Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (mem_modPairsLt_iff.mpr ⟨hab, hb⟩), Finset.mem_range.mpr heIdx⟩
    rcases (heDic ((a, b), eIdx) hpe).2 (heEq ((a, b), eIdx) hpe) with hL | hR
    · exact ⟨fun _ => hL, fun h => (h (hL 0 (by omega)).1).elim⟩
    · exact ⟨fun h => ((hR 0 (by omega)).2 h).elim, fun _ => hR⟩
  -- Step 3: Modulator lower bound: every modulator vertex needs `modNeed n E tag` deleted switch
  -- neighbors!
  have hmod_need : ∀ {tag a b : ℕ} (hs : (tag, a, b) ∈ modVertSpecs m),
      modNeed n E tag ≤
        ((((swModEdges m n dirEdges).filter (fun e => e.1 == modVert tag a b)).map
          Prod.snd).toFinset ∩ S).card := by
    intro tag a b hs
    have hinfo := nbrSet_modVert (m := m) (n := n) (dirEdges := dirEdges) hs
    have hmcV : modVert tag a b ∈ H.vertices := by
      rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
      simp only [List.mem_append, modVerts_eq, List.mem_map]
      left; left; left; exact ⟨(tag, a, b), hs, rfl⟩
    have hmc_nS : modVert tag a b ∉ S := fun h => by
      have := hS_ge2 _ h; rw [modVert_eq, tdVid_mod_ten (by omega)] at this; omega
    have hle := card_le_r_add_inter hS hmcV hmc_nS Finset.Subset.rfl
    have hleaf_empty :
        ((Finset.range (modLeafCount m n dirEdges tag a b)).image
          (fun ℓ => tdVid 1 (modVert tag a b) ℓ)) ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hL, huS⟩ := Finset.mem_inter.mp hu
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hL
      have := hS_ge2 _ huS; rw [tdVid_mod_ten (by omega)] at this; omega
    have hinter_eq : nbrSet H (modVert tag a b) ∩ S =
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert tag a b)).map
          Prod.snd).toFinset ∩ S := by
      rw [hinfo.1, Finset.union_inter_distrib_right, hleaf_empty, Finset.union_empty]
    rw [hinfo.2.2.2.2, hinter_eq] at hle
    dsimp only [E]
    omega
  -- Helper: classify `(modVert tag a b, pt) ∈ swModEdges` by tag.
  -- Step 4a: Unique selected vertex `f a < n` for each `a < m` (from tags 0 & 1).
  have hv_unique : ∀ a < m, ∃ v < n, vLeft a v ∧ ∀ v' < n, vLeft a v' → v' = v := by
    intro a ha
    have hs0 : (0, a, 0) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; left
      exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, by simp⟩
    have hs1 : (1, a, 0) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; left
      exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, by simp⟩
    have h0 := hmod_need hs0
    simp only [modNeed_eq, beq_self_eq_true, ↓reduceIte] at h0
    obtain ⟨pt, hpt⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h0)
    obtain ⟨hpt_in, hptS⟩ := Finset.mem_inter.mp hpt
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hpt_in
    obtain ⟨⟨mc', pt'⟩, ⟨he, hmc'⟩, rfl⟩ := hpt_in
    dsimp only at hmc'
    subst hmc'
    have hex : ∃ v < n, vLeft a v := by
      rw [swModEdges_eq, List.mem_append] at he
      rcases he with hV | hE'
      · simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
        obtain ⟨a', _, v', hv', (⟨hm0, rfl⟩ | ⟨hm0, _⟩) | ⟨_, _, _, _, hm0, _⟩⟩ := hV
        · obtain ⟨_, rfl, _⟩ := modVert_eq_iff.mp hm0.symm
          exact ⟨v', hv', hptS⟩
        · have := (modVert_eq_iff.mp hm0.symm).1; omega
        · split_ifs at hm0 <;> (have := (modVert_eq_iff.mp hm0).1; omega)
      · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE'
        obtain ⟨_, _, _, _, ((⟨hm0, _⟩ | ⟨hm0, _⟩) | ⟨_, _, hm0, _⟩) | ⟨_, _, hm0, _⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm0.symm).1; omega
        · have := (modVert_eq_iff.mp hm0.symm).1; omega
        · split_ifs at hm0 <;> (have := (modVert_eq_iff.mp hm0).1; omega)
        · split_ifs at hm0 <;> (have := (modVert_eq_iff.mp hm0).1; omega)
    obtain ⟨v₀, hv₀, hv₀L⟩ := hex
    refine ⟨v₀, hv₀, hv₀L, fun v' hv' hv'L => ?_⟩
    by_contra hne
    have h1 := hmod_need hs1
    simp only [modNeed_eq, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte] at h1
    let R := ((Finset.range n).filter (fun v => ¬ vLeft a v)).image (fun v => swPortQ (vSwId a v) 0)
    have hsub1 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 1 a 0)).map
          Prod.snd).toFinset ∩ S ⊆ R := by
      intro u hu
      obtain ⟨hu1, huS⟩ := Finset.mem_inter.mp hu
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hu1
      obtain ⟨⟨mc', u'⟩, ⟨he', hmc'⟩, rfl⟩ := hu1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he'
      rcases he' with hV | hE'
      · simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
        obtain ⟨a', _, v, hv, (⟨hm1, _⟩ | ⟨hm1, rfl⟩) | ⟨_, _, _, _, hm1, _⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm1.symm).1; omega
        · obtain ⟨_, rfl, _⟩ := modVert_eq_iff.mp hm1.symm
          refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, ?_⟩, rfl⟩
          intro hL; exact ((hvState a' ha v hv).1 hL 0 (by omega)).2 huS
        · split_ifs at hm1 <;> (have := (modVert_eq_iff.mp hm1).1; omega)
      · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE'
        obtain ⟨_, _, _, _, ((⟨hm1, _⟩ | ⟨hm1, _⟩) | ⟨_, _, hm1, _⟩) | ⟨_, _, hm1, _⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm1.symm).1; omega
        · have := (modVert_eq_iff.mp hm1.symm).1; omega
        · split_ifs at hm1 <;> (have := (modVert_eq_iff.mp hm1).1; omega)
        · split_ifs at hm1 <;> (have := (modVert_eq_iff.mp hm1).1; omega)
    have hRle : R.card ≤ n - 2 := by
      have hsubF : (Finset.range n).filter (fun v => ¬ vLeft a v) ⊆
          ((Finset.range n).erase v₀).erase v' := by
        intro v hv
        obtain ⟨hvr, hvnL⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_erase.mpr ⟨fun h => hvnL (h ▸ hv'L),
          Finset.mem_erase.mpr ⟨fun h => hvnL (h ▸ hv₀L), hvr⟩⟩
      have hc1 : (((Finset.range n).erase v₀).erase v').card = n - 2 := by
        rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hv'⟩),
          Finset.card_erase_of_mem (Finset.mem_range.mpr hv₀), Finset.card_range]
        omega
      exact Finset.card_image_le.trans ((Finset.card_le_card hsubF).trans (by omega))
    have := Finset.card_le_card hsub1
    omega
  -- Step 4b: Unique selected edge `g a b < E` for each `a < b < m` (from tags 2 & 3).
  have he_unique : ∀ a b, a < b → b < m →
      ∃ eIdx < E, eLeft a b eIdx ∧ ∀ eIdx' < E, eLeft a b eIdx' → eIdx' = eIdx := by
    intro a b hab hb
    have hp : (a, b) ∈ modPairsLt m := mem_modPairsLt_iff.mpr ⟨hab, hb⟩
    have hs2 : (2, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have hs3 : (3, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have h2 := hmod_need hs2
    simp only [modNeed_eq, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨pt, hpt⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2)
    obtain ⟨hpt_in, hptS⟩ := Finset.mem_inter.mp hpt
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hpt_in
    obtain ⟨⟨mc', pt'⟩, ⟨he, hmc'⟩, rfl⟩ := hpt_in
    dsimp only at hmc'; subst hmc'
    have hex : ∃ eIdx < E, eLeft a b eIdx := by
      rw [swModEdges_eq, List.mem_append] at he
      rcases he with hV | hE'
      · simp only [List.mem_flatMap, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
        obtain ⟨_, _, _, _, (⟨hm2, _⟩ | ⟨hm2, _⟩) | ⟨_, _, _, _, hm2, _⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm2.symm).1; omega
        · have := (modVert_eq_iff.mp hm2.symm).1; omega
        · split_ifs at hm2 <;> (have := (modVert_eq_iff.mp hm2).1; omega)
      · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE'
        obtain ⟨p', _, ei, hei, ((⟨hm2, rfl⟩ | ⟨hm2, _⟩) | ⟨_, _, hm2, _⟩) | ⟨_, _, hm2, _⟩⟩ := hE'
        · obtain ⟨_, rfl, rfl⟩ := modVert_eq_iff.mp hm2.symm
          have hlt : ei.2 < E := by have := List.mem_zipIdx hei; omega
          exact ⟨ei.2, hlt, hptS⟩
        · have := (modVert_eq_iff.mp hm2.symm).1; omega
        · split_ifs at hm2 <;> (have := (modVert_eq_iff.mp hm2).1; omega)
        · split_ifs at hm2 <;> (have := (modVert_eq_iff.mp hm2).1; omega)
    obtain ⟨e₀, he₀, he₀L⟩ := hex
    refine ⟨e₀, he₀, he₀L, fun e' he' he'L => ?_⟩
    by_contra hne
    have h3 := hmod_need hs3
    simp only [modNeed_eq, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
      show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h3
    let R := ((Finset.range E).filter (fun e => ¬ eLeft a b e)).image
      (fun e => swPortQ (eSwId a b e) 0)
    have hsub3 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 3 a b)).map
          Prod.snd).toFinset ∩ S ⊆ R := by
      intro u hu
      obtain ⟨hu1, huS⟩ := Finset.mem_inter.mp hu
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hu1
      obtain ⟨⟨mc', u'⟩, ⟨he', hmc'⟩, rfl⟩ := hu1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he'
      rcases he' with hV | hE'
      · simp only [List.mem_flatMap, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
        obtain ⟨_, _, _, _, (⟨hm3, _⟩ | ⟨hm3, _⟩) | ⟨_, _, _, _, hm3, _⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm3.symm).1; omega
        · have := (modVert_eq_iff.mp hm3.symm).1; omega
        · split_ifs at hm3 <;> (have := (modVert_eq_iff.mp hm3).1; omega)
      · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE'
        obtain ⟨p', _, ei, hei, ((⟨hm3, _⟩ | ⟨hm3, rfl⟩) | ⟨_, _, hm3, _⟩) | ⟨_, _, hm3, _⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm3.symm).1; omega
        · obtain ⟨_, rfl, rfl⟩ := modVert_eq_iff.mp hm3.symm
          have hlt : ei.2 < E := by have := List.mem_zipIdx hei; omega
          refine Finset.mem_image.mpr ⟨ei.2, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt, ?_⟩, rfl⟩
          intro hL; exact ((heState p'.1 p'.2 hab hb ei.2 hlt).1 hL 0 (by omega)).2 huS
        · split_ifs at hm3 <;> (have := (modVert_eq_iff.mp hm3).1; omega)
        · split_ifs at hm3 <;> (have := (modVert_eq_iff.mp hm3).1; omega)
    have hRle : R.card ≤ E - 2 := by
      have hsubF : (Finset.range E).filter (fun e => ¬ eLeft a b e) ⊆
          ((Finset.range E).erase e₀).erase e' := by
        intro e he
        obtain ⟨her, henL⟩ := Finset.mem_filter.mp he
        refine Finset.mem_erase.mpr ⟨fun h => henL (h ▸ he'L),
          Finset.mem_erase.mpr ⟨fun h => henL (h ▸ he₀L), her⟩⟩
      have hc1 : (((Finset.range E).erase e₀).erase e').card = E - 2 := by
        rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr he'⟩),
          Finset.card_erase_of_mem (Finset.mem_range.mpr he₀), Finset.card_range]
        omega
      exact Finset.card_image_le.trans ((Finset.card_le_card hsubF).trans (by omega))
    have := Finset.card_le_card hsub3
    omega
  -- Extract `f : ℕ → ℕ` and verify `(f a, f b) ∈ dirEdges` for all `a < b < m` via tags 4..7!
  let f : ℕ → ℕ := fun a => if h : a < m then (hv_unique a h).choose else 0
  have hf_lt : ∀ a < m, f a < n := fun a ha => by
    simp only [f, ha, ↓reduceDIte]; exact (hv_unique a ha).choose_spec.1
  have hf_left : ∀ a < m, vLeft a (f a) := fun a ha => by
    simp only [f, ha, ↓reduceDIte]; exact (hv_unique a ha).choose_spec.2.1
  have hf_uniq : ∀ a < m, ∀ v < n, vLeft a v → v = f a := fun a ha v hv hL => by
    simp only [f, ha, ↓reduceDIte]; exact (hv_unique a ha).choose_spec.2.2 v hv hL
  refine ⟨f, hf_lt, fun a b hab hb => ?_⟩
  have ha : a < m := by omega
  obtain ⟨e₀, he₀, he₀L, he₀U⟩ := he_unique a b hab hb
  let u := (dirEdges[e₀]'he₀).1
  let w := (dirEdges[e₀]'he₀).2
  have huw_lt : u < n ∧ w < n := hdir_lt _ (List.getElem_mem he₀)
  have hp : (a, b) ∈ modPairsLt m := mem_modPairsLt_iff.mpr ⟨hab, hb⟩
  have hget_zip : ∀ ei ∈ dirEdges.zipIdx, ∃ hlt : ei.2 < E, dirEdges[ei.2]'hlt = ei.1 :=
    fun ei hei => by
      obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hei
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, zero_add] at hek
      subst hek
      exact ⟨hk, rfl⟩
  -- Tag 4: `f a ≤ u`.
  have hfa_le_u : f a ≤ u := by
    have hs4 : (4, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have h4 := hmod_need hs4
    simp only [modNeed_eq, show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
      show (4 == 2) = false from rfl, show (4 == 3) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at h4
    let rk := b - 1
    let U₁ := (Finset.range (n - 1 - f a)).image
      (fun t => swPortP (vSwId a (f a)) (1 + rk * (n - 1) + t))
    let U₂ := (Finset.range u).image (fun t => swPortP (eSwId a b e₀) (1 + t))
    have hsub4 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 4 a b)).map
          Prod.snd).toFinset ∩ S ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨hx1, hxS⟩ := Finset.mem_inter.mp hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hx1
      obtain ⟨⟨mc', x'⟩, ⟨he, hmc'⟩, rfl⟩ := hx1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he
      rw [Finset.mem_union]
      rcases he with hV | hE'
      · left
        simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter, decide_eq_true_eq, List.mem_map,
          Prod.mk.injEq] at hV
        obtain ⟨a', ha', v', hv', (⟨hm4, _⟩ | ⟨hm4, _⟩) | ⟨b', ⟨hb', hba'⟩, t, ht, hm4, rfl⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm4.symm).1; omega
        · have := (modVert_eq_iff.mp hm4.symm).1; omega
        · have hport_lt : 1 + (if b' < a' then b' else b' - 1) * (n - 1) + t < wV := by
            rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
            have hrk : (if b' < a' then b' else b' - 1) + 1 ≤ m - 1 := by split_ifs <;> omega
            have hmul := Nat.mul_le_mul_right (n - 1) hrk
            linarith
          have hvL : vLeft a' v' := by
            by_contra hnL
            exact ((hvState a' ha' v' hv').2 hnL _ hport_lt).2 hxS
          split_ifs at hm4 with h1 h2 h3
          · obtain ⟨_, hlo, hhi⟩ := modVert_eq_iff.mp hm4
            have ha'eq : a' = a := by
              rw [Nat.min_eq_left (Nat.le_of_lt h2)] at hlo; exact hlo
            have hb'eq : b' = b := by
              rw [Nat.max_eq_right (Nat.le_of_lt h2)] at hhi; exact hhi
            subst ha'eq; subst hb'eq
            have hv'eq : v' = f a' := hf_uniq a' ha' v' hv' hvL
            subst hv'eq
            have hnotba : ¬ (b' < a') := by omega
            simp only [hnotba, ↓reduceIte]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr h1, rfl⟩
          · have := (modVert_eq_iff.mp hm4).1; omega
          · have := (modVert_eq_iff.mp hm4).1; omega
          · have := (modVert_eq_iff.mp hm4).1; omega
      · right
        simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_range, Prod.mk.injEq] at hE'
        obtain ⟨p', hp', ei, hei,
          ((⟨hm4, _⟩ | ⟨hm4, _⟩) | ⟨t, ht, hm4, rfl⟩) | ⟨t, _, hm4, _⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm4.symm).1; omega
        · have := (modVert_eq_iff.mp hm4.symm).1; omega
        · split_ifs at hm4 with htu
          · obtain ⟨_, hp1, hp2⟩ := modVert_eq_iff.mp hm4
            have hpeq : p' = (a, b) := Prod.ext hp1 hp2
            subst hpeq
            obtain ⟨helt, heget⟩ := hget_zip ei hei
            have hjlt : 1 + t < wE := by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            have heL : eLeft a b ei.2 := by
              by_contra hnL
              exact ((heState a b hab hb ei.2 helt).2 hnL _ hjlt).2 hxS
            have hei_eq : ei.2 = e₀ := he₀U ei.2 helt heL
            have hu_eq : ei.1.1 = u := by
              have h1 := congrArg Prod.fst heget
              dsimp only [u]; rw [← h1]; simp only [hei_eq]
            rw [hei_eq]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (hu_eq ▸ htu), rfl⟩
          · have := (modVert_eq_iff.mp hm4).1; omega
        · split_ifs at hm4 <;> (have := (modVert_eq_iff.mp hm4).1; omega)
    have hcard_le : (U₁ ∪ U₂).card ≤ (n - 1 - f a) + u :=
      (Finset.card_union_le U₁ U₂).trans
        (Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp)))
    have := Finset.card_le_card hsub4
    have hfa := hf_lt a ha
    omega
  -- Tag 5: `u ≤ f a`.
  have hu_le_fa : u ≤ f a := by
    have hs5 : (5, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have h5 := hmod_need hs5
    simp only [modNeed_eq, show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
      show (5 == 2) = false from rfl, show (5 == 3) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at h5
    let rk := b - 1
    let U₁ := (Finset.Ico (n - 1 - f a) (n - 1)).image
      (fun t => swPortP (vSwId a (f a)) (1 + rk * (n - 1) + t))
    let U₂ := (Finset.Ico u (n - 1)).image (fun t => swPortP (eSwId a b e₀) (1 + t))
    have hsub5 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 5 a b)).map
          Prod.snd).toFinset ∩ S ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨hx1, hxS⟩ := Finset.mem_inter.mp hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hx1
      obtain ⟨⟨mc', x'⟩, ⟨he, hmc'⟩, rfl⟩ := hx1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he
      rw [Finset.mem_union]
      rcases he with hV | hE'
      · left
        simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter, decide_eq_true_eq, List.mem_map,
          Prod.mk.injEq] at hV
        obtain ⟨a', ha', v', hv', (⟨hm5, _⟩ | ⟨hm5, _⟩) | ⟨b', ⟨hb', hba'⟩, t, ht, hm5, rfl⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm5.symm).1; omega
        · have := (modVert_eq_iff.mp hm5.symm).1; omega
        · have hport_lt : 1 + (if b' < a' then b' else b' - 1) * (n - 1) + t < wV := by
            rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
            have hrk : (if b' < a' then b' else b' - 1) + 1 ≤ m - 1 := by split_ifs <;> omega
            have hmul := Nat.mul_le_mul_right (n - 1) hrk
            linarith
          have hvL : vLeft a' v' := by
            by_contra hnL
            exact ((hvState a' ha' v' hv').2 hnL _ hport_lt).2 hxS
          split_ifs at hm5 with h1 h2 h3
          · have := (modVert_eq_iff.mp hm5).1; omega
          · have := (modVert_eq_iff.mp hm5).1; omega
          · obtain ⟨_, hlo, hhi⟩ := modVert_eq_iff.mp hm5
            have ha'eq : a' = a := by
              rw [Nat.min_eq_left (Nat.le_of_lt h3)] at hlo; exact hlo
            have hb'eq : b' = b := by
              rw [Nat.max_eq_right (Nat.le_of_lt h3)] at hhi; exact hhi
            subst ha'eq; subst hb'eq
            have hv'eq : v' = f a' := hf_uniq a' ha' v' hv' hvL
            subst hv'eq
            have hnotba : ¬ (b' < a') := by omega
            simp only [hnotba, ↓reduceIte]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht⟩, rfl⟩
          · have := (modVert_eq_iff.mp hm5).1; omega
      · right
        simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_range, Prod.mk.injEq] at hE'
        obtain ⟨p', hp', ei, hei,
          ((⟨hm5, _⟩ | ⟨hm5, _⟩) | ⟨t, ht, hm5, rfl⟩) | ⟨t, _, hm5, _⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm5.symm).1; omega
        · have := (modVert_eq_iff.mp hm5.symm).1; omega
        · split_ifs at hm5 with htu
          · have := (modVert_eq_iff.mp hm5).1; omega
          · obtain ⟨_, hp1, hp2⟩ := modVert_eq_iff.mp hm5
            have hpeq : p' = (a, b) := Prod.ext hp1 hp2
            subst hpeq
            obtain ⟨helt, heget⟩ := hget_zip ei hei
            have hjlt : 1 + t < wE := by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            have heL : eLeft a b ei.2 := by
              by_contra hnL
              exact ((heState a b hab hb ei.2 helt).2 hnL _ hjlt).2 hxS
            have hei_eq : ei.2 = e₀ := he₀U ei.2 helt heL
            have hu_eq : ei.1.1 = u := by
              have h1 := congrArg Prod.fst heget
              dsimp only [u]; rw [← h1]; simp only [hei_eq]
            rw [hei_eq]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht⟩, rfl⟩
        · split_ifs at hm5 <;> (have := (modVert_eq_iff.mp hm5).1; omega)
    have hfa := hf_lt a ha
    have hcard_le : (U₁ ∪ U₂).card ≤ f a + (n - 1 - u) := by
      have h1 : U₁.card ≤ f a :=
        Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega)
      have h2 : U₂.card ≤ n - 1 - u :=
        Finset.card_image_le.trans (by rw [Nat.card_Ico])
      exact (Finset.card_union_le U₁ U₂).trans (Nat.add_le_add h1 h2)
    have := Finset.card_le_card hsub5
    omega
  -- Tag 6: `f b ≤ w`.
  have hfb_le_w : f b ≤ w := by
    have hs6 : (6, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have h6 := hmod_need hs6
    simp only [modNeed_eq, show (6 == 0) = false from rfl, show (6 == 1) = false from rfl,
      show (6 == 2) = false from rfl, show (6 == 3) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at h6
    let rk := a
    let U₁ := (Finset.range (n - 1 - f b)).image
      (fun t => swPortP (vSwId b (f b)) (1 + rk * (n - 1) + t))
    let U₂ := (Finset.range w).image (fun t => swPortP (eSwId a b e₀) (1 + (n - 1) + t))
    have hsub6 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 6 a b)).map
          Prod.snd).toFinset ∩ S ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨hx1, hxS⟩ := Finset.mem_inter.mp hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hx1
      obtain ⟨⟨mc', x'⟩, ⟨he, hmc'⟩, rfl⟩ := hx1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he
      rw [Finset.mem_union]
      rcases he with hV | hE'
      · left
        simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter, decide_eq_true_eq, List.mem_map,
          Prod.mk.injEq] at hV
        obtain ⟨a', ha', v', hv', (⟨hm6, _⟩ | ⟨hm6, _⟩) | ⟨b', ⟨hb', hba'⟩, t, ht, hm6, rfl⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm6.symm).1; omega
        · have := (modVert_eq_iff.mp hm6.symm).1; omega
        · have hport_lt : 1 + (if b' < a' then b' else b' - 1) * (n - 1) + t < wV := by
            rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
            have hrk : (if b' < a' then b' else b' - 1) + 1 ≤ m - 1 := by split_ifs <;> omega
            have hmul := Nat.mul_le_mul_right (n - 1) hrk
            linarith
          have hvL : vLeft a' v' := by
            by_contra hnL
            exact ((hvState a' ha' v' hv').2 hnL _ hport_lt).2 hxS
          split_ifs at hm6 with h1 h2 h3
          · have := (modVert_eq_iff.mp hm6).1; omega
          · obtain ⟨_, hlo, hhi⟩ := modVert_eq_iff.mp hm6
            have hba'' : b' < a' := by omega
            have hb'eq : b' = a := by
              rw [Nat.min_eq_right (Nat.le_of_lt hba'')] at hlo; exact hlo
            have ha'eq : a' = b := by
              rw [Nat.max_eq_left (Nat.le_of_lt hba'')] at hhi; exact hhi
            subst hb'eq; subst ha'eq
            have hv'eq : v' = f a' := hf_uniq a' ha' v' hv' hvL
            subst hv'eq
            simp only [hba'', ↓reduceIte]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr h1, rfl⟩
          · have := (modVert_eq_iff.mp hm6).1; omega
          · have := (modVert_eq_iff.mp hm6).1; omega
      · right
        simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_range, Prod.mk.injEq] at hE'
        obtain ⟨p', hp', ei, hei,
          ((⟨hm6, _⟩ | ⟨hm6, _⟩) | ⟨t, _, hm6, _⟩) | ⟨t, ht, hm6, rfl⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm6.symm).1; omega
        · have := (modVert_eq_iff.mp hm6.symm).1; omega
        · split_ifs at hm6 <;> (have := (modVert_eq_iff.mp hm6).1; omega)
        · split_ifs at hm6 with htw
          · obtain ⟨_, hp1, hp2⟩ := modVert_eq_iff.mp hm6
            have hpeq : p' = (a, b) := Prod.ext hp1 hp2
            subst hpeq
            obtain ⟨helt, heget⟩ := hget_zip ei hei
            have hjlt : 1 + (n - 1) + t < wE := by
              rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            have heL : eLeft a b ei.2 := by
              by_contra hnL
              exact ((heState a b hab hb ei.2 helt).2 hnL _ hjlt).2 hxS
            have hei_eq : ei.2 = e₀ := he₀U ei.2 helt heL
            have hw_eq : ei.1.2 = w := by
              have h1 := congrArg Prod.snd heget
              dsimp only [w]; rw [← h1]; simp only [hei_eq]
            rw [hei_eq]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (hw_eq ▸ htw), rfl⟩
          · have := (modVert_eq_iff.mp hm6).1; omega
    have hcard_le : (U₁ ∪ U₂).card ≤ (n - 1 - f b) + w :=
      (Finset.card_union_le U₁ U₂).trans
        (Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp)))
    have := Finset.card_le_card hsub6
    have hfb := hf_lt b hb
    omega
  -- Tag 7: `w ≤ f b`.
  have hw_le_fb : w ≤ f b := by
    have hs7 : (7, a, b) ∈ modVertSpecs m := by
      rw [modVertSpecs_eq, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨(a, b), hp, by simp⟩
    have h7 := hmod_need hs7
    simp only [modNeed_eq, show (7 == 0) = false from rfl, show (7 == 1) = false from rfl,
      show (7 == 2) = false from rfl, show (7 == 3) = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at h7
    let rk := a
    let U₁ := (Finset.Ico (n - 1 - f b) (n - 1)).image
      (fun t => swPortP (vSwId b (f b)) (1 + rk * (n - 1) + t))
    let U₂ := (Finset.Ico w (n - 1)).image (fun t => swPortP (eSwId a b e₀) (1 + (n - 1) + t))
    have hsub7 :
        (((swModEdges m n dirEdges).filter (fun e => e.1 == modVert 7 a b)).map
          Prod.snd).toFinset ∩ S ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨hx1, hxS⟩ := Finset.mem_inter.mp hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hx1
      obtain ⟨⟨mc', x'⟩, ⟨he, hmc'⟩, rfl⟩ := hx1
      dsimp only at hmc'; subst hmc'
      rw [swModEdges_eq, List.mem_append] at he
      rw [Finset.mem_union]
      rcases he with hV | hE'
      · left
        simp only [List.mem_flatMap, List.mem_range, vSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_filter, decide_eq_true_eq, List.mem_map,
          Prod.mk.injEq] at hV
        obtain ⟨a', ha', v', hv', (⟨hm7, _⟩ | ⟨hm7, _⟩) | ⟨b', ⟨hb', hba'⟩, t, ht, hm7, rfl⟩⟩ := hV
        · have := (modVert_eq_iff.mp hm7.symm).1; omega
        · have := (modVert_eq_iff.mp hm7.symm).1; omega
        · have hport_lt : 1 + (if b' < a' then b' else b' - 1) * (n - 1) + t < wV := by
            rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
            have hrk : (if b' < a' then b' else b' - 1) + 1 ≤ m - 1 := by split_ifs <;> omega
            have hmul := Nat.mul_le_mul_right (n - 1) hrk
            linarith
          have hvL : vLeft a' v' := by
            by_contra hnL
            exact ((hvState a' ha' v' hv').2 hnL _ hport_lt).2 hxS
          split_ifs at hm7 with h1 h2 h3
          · have := (modVert_eq_iff.mp hm7).1; omega
          · have := (modVert_eq_iff.mp hm7).1; omega
          · have := (modVert_eq_iff.mp hm7).1; omega
          · obtain ⟨_, hlo, hhi⟩ := modVert_eq_iff.mp hm7
            have hba'' : b' < a' := by omega
            have hb'eq : b' = a := by
              rw [Nat.min_eq_right (Nat.le_of_lt hba'')] at hlo; exact hlo
            have ha'eq : a' = b := by
              rw [Nat.max_eq_left (Nat.le_of_lt hba'')] at hhi; exact hhi
            subst hb'eq; subst ha'eq
            have hv'eq : v' = f a' := hf_uniq a' ha' v' hv' hvL
            subst hv'eq
            simp only [hba'', ↓reduceIte]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht⟩, rfl⟩
      · right
        simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_range, Prod.mk.injEq] at hE'
        obtain ⟨p', hp', ei, hei,
          ((⟨hm7, _⟩ | ⟨hm7, _⟩) | ⟨t, _, hm7, _⟩) | ⟨t, ht, hm7, rfl⟩⟩ := hE'
        · have := (modVert_eq_iff.mp hm7.symm).1; omega
        · have := (modVert_eq_iff.mp hm7.symm).1; omega
        · split_ifs at hm7 <;> (have := (modVert_eq_iff.mp hm7).1; omega)
        · split_ifs at hm7 with htw
          · have := (modVert_eq_iff.mp hm7).1; omega
          · obtain ⟨_, hp1, hp2⟩ := modVert_eq_iff.mp hm7
            have hpeq : p' = (a, b) := Prod.ext hp1 hp2
            subst hpeq
            obtain ⟨helt, heget⟩ := hget_zip ei hei
            have hjlt : 1 + (n - 1) + t < wE := by
              rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            have heL : eLeft a b ei.2 := by
              by_contra hnL
              exact ((heState a b hab hb ei.2 helt).2 hnL _ hjlt).2 hxS
            have hei_eq : ei.2 = e₀ := he₀U ei.2 helt heL
            have hw_eq : ei.1.2 = w := by
              have h1 := congrArg Prod.snd heget
              dsimp only [w]; rw [← h1]; simp only [hei_eq]
            rw [hei_eq]
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht⟩, rfl⟩
    have hfb := hf_lt b hb
    have hcard_le : (U₁ ∪ U₂).card ≤ f b + (n - 1 - w) := by
      have h1 : U₁.card ≤ f b :=
        Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega)
      have h2 : U₂.card ≤ n - 1 - w :=
        Finset.card_image_le.trans (by rw [Nat.card_Ico])
      exact (Finset.card_union_le U₁ U₂).trans (Nat.add_le_add h1 h2)
    have := Finset.card_le_card hsub7
    omega
  have hu_eq : u = f a := by omega
  have hw_eq : w = f b := by omega
  have hpair : (f a, f b) = dirEdges[e₀]'he₀ := Prod.ext hu_eq.symm hw_eq.symm
  rw [hpair]
  exact List.getElem_mem he₀

/-! ### Full equivalence `cliqueToBDD_mem_iff` and W[1]-hardness of `BDD` -/

private lemma trivYesBDD_mem : trivYesBDD ∈ BDD := by
  rw [mem_BDD_iff, hasBDDSolution_induced_iff_nat, trivYesBDD_eq]
  exact ⟨∅, isBDDSolNat_iff.mpr (by simp)⟩

private lemma trivNoBDD_not_mem : trivNoBDD ∉ BDD := by
  rw [mem_BDD_iff, hasBDDSolution_induced_iff_nat, trivNoBDD_eq]
  rintro ⟨S, hS⟩
  obtain ⟨hcard, _, hdeg⟩ := isBDDSolNat_iff.mp hS
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  subst hS0
  have h0V : (0 : ℕ) ∈ ({ vertices := [0, 1], edges := [(0, 1)] } : Graph).vertices := by simp
  have h1N : (1 : ℕ) ∈ nbrSet { vertices := [0, 1], edges := [(0, 1)] } 0 \ ∅ := by
    rw [Finset.sdiff_empty, mem_nbrSet_iff, Graph.toSimpleGraph_adj]
    exact ⟨by simp, by omega, Or.inl (by simp)⟩
  have hpos := Finset.card_pos.mpr ⟨1, h1N⟩
  have hle := hdeg 0 h0V (Finset.notMem_empty 0)
  dsimp only at hle
  omega

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Main correctness theorem: `x ∈ Clique ↔ cliqueToBDD x ∈ BDD`. -/
theorem cliqueToBDD_mem_iff (x : CliqueInstance) : x ∈ Clique ↔ cliqueToBDD x ∈ BDD := by
  classical
  let V := x.graph.distinctVertices
  let n := V.length
  let dirE := cliqueDirEdges x.graph
  rw [cliqueToBDD_eq]
  dsimp only
  split_ifs with hm0 hm1 hn1 hbad
  · -- `x.m = 0`: always YES.
    have hm : x.m = 0 := beq_iff_eq.mp hm0
    simp only [trivYesBDD_mem, iff_true, mem_Clique_iff, hm]
    exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, by simp [SimpleGraph.isNClique_iff]⟩
  · -- `x.m = 1` and `1 ≤ n`: always YES.
    have hm : x.m = 1 := beq_iff_eq.mp hm1
    simp only [trivYesBDD_mem, iff_true, mem_Clique_iff, hm]
    have hpos : 0 < V.length := by dsimp only [V]; omega
    refine ⟨{V[0]}, fun v hv => ?_, by simp [SimpleGraph.isNClique_iff]⟩
    rw [Finset.mem_singleton.mp hv]
    exact Graph.mem_distinctVertices.mp (List.getElem_mem hpos)
  · -- `x.m = 1` and `n = 0`: always NO.
    have hm : x.m = 1 := beq_iff_eq.mp hm1
    simp only [trivNoBDD_not_mem, iff_false, mem_Clique_iff, hm]
    rintro ⟨S, hsub, hcl⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcl.2]; omega)
    have hmem : v ∈ V := Graph.mem_distinctVertices.mpr (hsub v hv)
    have := List.length_pos_of_mem hmem
    dsimp only [V] at this; omega
  · -- `x.m ≥ 2` and (`n < x.m` or `dirE.length = 0`): always NO.
    have hm_ge2 : 2 ≤ x.m := by simp only [beq_iff_eq] at hm0 hm1; omega
    simp only [trivNoBDD_not_mem, iff_false, mem_Clique_iff]
    rintro ⟨S, hsub, hcl⟩
    have hsubV : S ⊆ V.toFinset := fun v hv =>
      List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hsub v hv))
    have hm_le_n : x.m ≤ n := by
      have h1 := Finset.card_le_card hsubV
      have h2 := List.toFinset_card_le V
      rw [hcl.2] at h1
      omega
    have hE0 : dirE.length = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
      rcases hbad with hlt | he0
      · dsimp only [V, n] at hm_le_n; omega
      · exact he0
    -- Pick two distinct vertices in the clique `S`, giving a directed edge in `dirE`.
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by rw [hcl.2]; omega)
    have h1V : v₁ ∈ V := Graph.mem_distinctVertices.mpr (hsub v₁ hv₁)
    have h2V : v₂ ∈ V := Graph.mem_distinctVertices.mpr (hsub v₂ hv₂)
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1V
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2V
    have hadj : x.graph.adjBool (V.getD i₁ 0) (V.getD i₂ 0) = true := by
      rw [list_getD_eq_getElem V _ 0 hi₁, list_getD_eq_getElem V _ 0 hi₂,
        Graph.adjBool_eq_true_iff]
      exact hcl.1 hv₁ hv₂ hne
    have hmemE : (i₁, i₂) ∈ dirE := mem_cliqueDirEdges_iff.mpr ⟨hi₁, hi₂, hadj⟩
    have := List.length_pos_of_mem hmemE
    omega
  · -- Nontrivial regime: `2 ≤ x.m ≤ n` and `1 ≤ dirE.length`.
    have hm_ge2 : 2 ≤ x.m := by simp only [beq_iff_eq] at hm0 hm1; omega
    have hgood : x.m ≤ n ∧ 1 ≤ dirE.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hbad
      dsimp only [V, n, dirE]; exact ⟨hbad.1, by omega⟩
    have hmin : min n x.m = x.m := Nat.min_eq_right hgood.1
    rw [hmin, mem_BDD_iff, mem_Clique_iff]
    dsimp only
    constructor
    · rintro ⟨S, hsub, hcl⟩
      have heq := S.equivFinOfCardEq hcl.2
      let f : ℕ → ℕ := fun a =>
        if h : a < x.m then
          V.idxOf (heq.symm ⟨a, h⟩).1
        else 0
      have hf_mem : ∀ a (ha : a < x.m), (heq.symm ⟨a, ha⟩).1 ∈ V := fun a ha =>
        Graph.mem_distinctVertices.mpr (hsub _ (heq.symm ⟨a, ha⟩).2)
      have hf_lt : ∀ a < x.m, f a < n := fun a ha => by
        simp only [f, ha, ↓reduceDIte]
        exact List.idxOf_lt_length_of_mem (hf_mem a ha)
      have hf_get : ∀ a (ha : a < x.m), V.getD (f a) 0 = (heq.symm ⟨a, ha⟩).1 := fun a ha => by
        have hlt := hf_lt a ha
        simp only [f, ha, ↓reduceDIte] at hlt ⊢
        rw [list_getD_eq_getElem V _ 0 hlt, List.getElem_idxOf]
      refine cliqueToBDDGraphRaw_forward hm_ge2 hgood.1 f hf_lt (fun a b hab hb => ?_)
      have ha : a < x.m := by omega
      rw [mem_cliqueDirEdges_iff]
      refine ⟨hf_lt a ha, hf_lt b hb, ?_⟩
      rw [hf_get a ha, hf_get b hb, Graph.adjBool_eq_true_iff]
      have hne : (heq.symm ⟨a, ha⟩).1 ≠ (heq.symm ⟨b, hb⟩).1 := fun h => by
        have := heq.symm.injective (Subtype.ext h)
        have hval : a = b := congrArg Fin.val this
        omega
      exact hcl.1 (heq.symm ⟨a, ha⟩).2 (heq.symm ⟨b, hb⟩).2 hne
    · intro hbdd
      have hdir_lt : ∀ e ∈ dirE, e.1 < n ∧ e.2 < n := fun e he => by
        have := mem_cliqueDirEdges_iff.mp he; exact ⟨this.1, this.2.1⟩
      obtain ⟨f, hf_lt, hf_edge⟩ :=
        cliqueToBDDGraphRaw_backward hm_ge2 hgood.1 hgood.2 hdir_lt hbdd
      have hadj_ab : ∀ a b, a < b → b < x.m →
          x.graph.toSimpleGraph.Adj (V.getD (f a) 0) (V.getD (f b) 0) := fun a b hab hb => by
        have h := mem_cliqueDirEdges_iff.mp (hf_edge a b hab hb)
        exact (Graph.adjBool_eq_true_iff _ _ _).mp h.2.2
      have hinj : Set.InjOn (fun a => V.getD (f a) 0) (Finset.range x.m) := by
        intro a ha b hb heq
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ((hadj_ab a b hlt hb').ne heq).elim
        · rfl
        · exact ((hadj_ab b a hgt ha').ne heq.symm).elim
      let C : Finset ℕ := (Finset.range x.m).image (fun a => V.getD (f a) 0)
      refine ⟨C, fun v hv => ?_, ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        have hlt := hf_lt a (Finset.mem_range.mp ha)
        rw [list_getD_eq_getElem V _ 0 hlt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hlt)
      · intro u hu v hv hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact hadj_ab a b hlt hb'
        · exact (hne rfl).elim
        · exact (hadj_ab b a hgt ha').symm
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- \textsc{Bounded-Degree Deletion} (\textsc{BDD}) is $\mathrm{W}[1]$-hard when parameterized by
treedepth (re-proved unconditionally from `Clique_wHard` on standard Lean axioms). -/
theorem bdd_wHard_treedepth : WHard 1 encBDD (fun x => graphTD x.graph) BDD := by
  have hred : FPTReducible encCliqueInstance encBDD (·.m) (fun x => graphTD x.graph) Clique BDD :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToBDD
      (h := fun m => 3 * m ^ 2 + 4) cliqueToBDD_treedepth_le cliqueToBDD_mem_iff
  exact Clique_wHard.trans hred

end Papers.arxiv_2308_00501
