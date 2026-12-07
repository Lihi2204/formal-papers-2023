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

public import Papers.arxiv_2308_00501.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 6: Basic WBDD Reduction Rules (Rules 2–5, Rule 7, Lemma 16, Lemma 22) & Leaf Gadget

Proves correctness of the vertex-local reduction rules and weight-removal gadget for
**Weighted Bounded-Degree Deletion** (\textsc{WBDD}) from Section 6 of `arXiv:2308.00501`:
- **Rules 2–5 & Lemma 16** (`rr:wbdd_low_weight_rule`, `rr:wbdd_high_weight_rule`,
  `rr:wbdd_deg_0`, `rr:wbdd_deg_1`, `main.tex:807–843`): low-weight raising, forced deletion of
  high-weight vertices, isolated-vertex deletion, and degree-1 deletion/weight transfer.
- **Rule 7 & Lemma 22** (`rr:weight`, `lemma:rr:weight`, `main.tex:984–999`): uniform weight/budget
  decrement.
- **Leaf attachment gadget** (`leafGadgetGraph`, `hasWBDDSolution_iff_leafGadget`, `main.tex:1012`):
  exact equivalence between \textsc{WBDD} and unweighted \textsc{BDD}.

## Main results

* `Papers.«arxiv-2308.00501».rule2_wbdd_low_weight`, `rule2_wbdd_low_weight_step`
* `Papers.«arxiv-2308.00501».rule3_wbdd_high_weight_zero`, `rule3_wbdd_high_weight`
* `Papers.«arxiv-2308.00501».rule4_wbdd_deg_0`
* `Papers.«arxiv-2308.00501».rule5_wbdd_deg_1_eq_zero`, `rule5_wbdd_deg_1_eq`,
  `rule5_wbdd_deg_1_pred`
* `Papers.«arxiv-2308.00501».lemma_rr_weight_shift`, `lemma_rr_weight`
* `Papers.«arxiv-2308.00501».leafGadgetGraph`, `hasWBDDSolution_iff_leafGadget`
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

variable {V : Type*}

/-! ### Helper for finite surviving-neighbor counts -/

theorem isWBDDSolution_iff_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {w : V → ℕ} {S : Finset V} :
    IsWBDDSolution G r k w S ↔
      S.card ≤ k ∧ ∀ v : V, v ∉ S →
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ u ∉ S)).card + w v ≤ r := by
  rw [isWBDDSolution_iff]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  let F : Finset V := Finset.univ.filter (fun u : V => G.Adj v u ∧ u ∉ S)
  have hset : (G.neighborSet v \ (S : Set V)) = (F : Set V) := by
    ext u; simp [F]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

private lemma isBDDSolution_iff_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {S : Finset V} :
    IsBDDSolution G r k S ↔
      S.card ≤ k ∧ ∀ v : V, v ∉ S →
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ u ∉ S)).card ≤ r := by
  rw [isBDDSolution_iff]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  let F : Finset V := Finset.univ.filter (fun u : V => G.Adj v u ∧ u ∉ S)
  have hset : (G.neighborSet v \ (S : Set V)) = (F : Set V) := by
    ext u; simp [F]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

/-! ### Rules 2–5 and Lemma 16 (`lm:wbdd_deg_rules`) -/

/-- **Rule 2 (`rr:wbdd_low_weight_rule`)**: if a vertex `v` satisfies `deg(v) + w v ≤ r`, replacing
its weight by any `c` with `deg(v) + c ≤ r` preserves every \textsc{WBDD} solution identically. -/
theorem rule2_wbdd_low_weight [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r k : ℕ} {w : V → ℕ} {v : V} {c : ℕ}
    (hw : G.degree v + w v ≤ r) (hc : G.degree v + c ≤ r) (S : Finset V) :
    IsWBDDSolution G r k w S ↔ IsWBDDSolution G r k (Function.update w v c) S := by
  rw [isWBDDSolution_iff_finset, isWBDDSolution_iff_finset]
  refine and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun _ => ?_
  by_cases huv : u = v
  · subst huv
    have hsub : (Finset.univ.filter (fun x : V => G.Adj u x ∧ x ∉ S)).card ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hx ⊢
      exact hx.1
    simp only [Function.update_self]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp [Function.update_of_ne huv]

/-- **Rule 2 (`rr:wbdd_low_weight_rule`), single-increment form**: if `deg(v) + w v < r`,
increasing `w v` by `1` preserves `HasWBDDSolution`. -/
theorem rule2_wbdd_low_weight_step [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {w : V → ℕ} {v : V} (hlt : G.degree v + w v < r) :
    HasWBDDSolution G r k w ↔ HasWBDDSolution G r k (Function.update w v (w v + 1)) := by
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  exact exists_congr fun S => rule2_wbdd_low_weight (G := G) (r := r) (k := k) (w := w)
    (v := v) (c := w v + 1) (by omega) (by omega) S

/-- **Rule 3 (`rr:wbdd_high_weight_rule`)**, forced membership: any vertex with `w v > r` must
belong to every \textsc{WBDD} solution. -/
theorem mem_of_isWBDDSolution_of_lt_weight {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ}
    {v : V} {S : Finset V} (hS : IsWBDDSolution G r k w S) (hw : r < w v) : v ∈ S := by
  by_contra hv
  have h := (isWBDDSolution_iff.mp hS).2 v hv
  have hle : (w v : ℕ∞) ≤ (r : ℕ∞) := le_trans le_add_self h
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- **Rule 3 (`rr:wbdd_high_weight_rule`)**, budget-0 impossibility. -/
theorem rule3_wbdd_high_weight_zero {G : SimpleGraph V} {r : ℕ} {w : V → ℕ}
    {v : V} (hw : r < w v) : ¬ HasWBDDSolution G r 0 w := by
  rw [hasWBDDSolution_iff]
  rintro ⟨S, hS⟩
  have hv := mem_of_isWBDDSolution_of_lt_weight hS hw
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hle := (isWBDDSolution_iff.mp hS).1
  omega

/-- **Rule 3 (`rr:wbdd_high_weight_rule`)**: if `w v > r` and `1 ≤ k`, deleting `v` and decreasing
`k` by `1` yields an equivalent \textsc{WBDD} instance. -/
theorem rule3_wbdd_high_weight {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ}
    {v : V} (hw : r < w v) (hk : 1 ≤ k) :
    HasWBDDSolution G r k w ↔
      HasWBDDSolution (G.induce ({v}ᶜ : Set V)) r (k - 1) (fun u => w u.1) := by
  classical
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  constructor
  · rintro ⟨S, hS⟩
    have hv : v ∈ S := mem_of_isWBDDSolution_of_lt_weight hS hw
    rw [isWBDDSolution_iff] at hS
    let S' : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
    have hcard : S'.card + 1 = S.card := by
      have h1 : S'.card = (S.erase v).card := by
        rw [Finset.card_subtype]
        congr 1; ext x; simp [Finset.mem_erase, and_comm]
      rw [h1, Finset.card_erase_add_one hv]
    refine ⟨S', isWBDDSolution_iff.mpr ⟨by omega, fun u hu => ?_⟩⟩
    have huS : u.1 ∉ S := fun h => hu (Finset.mem_subtype.mpr h)
    have hle := hS.2 u.1 huS
    have henc : ((G.induce ({v}ᶜ : Set V)).neighborSet u \ (S' : Set ({v}ᶜ : Set V))).encard ≤
        (G.neighborSet u.1 \ (S : Set V)).encard := by
      refine Set.encard_le_encard_of_injOn (f := Subtype.val) (fun x hx => ?_)
        (fun _ _ _ _ h => Subtype.ext h)
      refine ⟨hx.1, fun hxS => hx.2 (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hxS))⟩
    exact (add_le_add henc le_rfl).trans hle
  · rintro ⟨S', hS'⟩
    rw [isWBDDSolution_iff] at hS'
    let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    let S : Finset V := insert v (S'.map emb)
    have hvnot : v ∉ S'.map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro x _ hx; exact x.2 (show x.1 = v from hx)
    have hcard : S.card ≤ k := by
      rw [Finset.card_insert_of_notMem hvnot, Finset.card_map]; have := hS'.1; omega
    refine ⟨S, isWBDDSolution_iff.mpr ⟨hcard, fun u hu => ?_⟩⟩
    have huv : u ≠ v := fun h => hu (h ▸ Finset.mem_insert_self v _)
    have hu' : (⟨u, huv⟩ : ({v}ᶜ : Set V)) ∉ S' := fun h =>
      hu (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨u, huv⟩, h, rfl⟩))
    have hle := hS'.2 ⟨u, huv⟩ hu'
    have henc : (G.neighborSet u \ (S : Set V)).encard ≤
        ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨u, huv⟩ \ (S' : Set ({v}ᶜ : Set V))).encard := by
      have himg : (G.neighborSet u \ (S : Set V)) ⊆
          Subtype.val '' ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨u, huv⟩ \
            (S' : Set ({v}ᶜ : Set V))) := by
        intro x ⟨hxadj, hxS⟩
        have hxv : x ≠ v := fun h => hxS (h ▸ Finset.mem_insert_self v _)
        refine ⟨⟨x, hxv⟩, ⟨hxadj, fun hxS' =>
          hxS (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxS', rfl⟩))⟩, rfl⟩
      exact (Set.encard_le_encard himg).trans (Set.encard_image_le _ _)
    exact (add_le_add henc le_rfl).trans hle

/-- **Rule 4 (`rr:wbdd_deg_0`)**: deleting an isolated vertex `v` with `w v ≤ r` (in particular
`w v = r`) yields an equivalent \textsc{WBDD} instance. -/
theorem rule4_wbdd_deg_0 {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ} {v : V}
    (hiso : G.neighborSet v = ∅) (hw : w v ≤ r) :
    HasWBDDSolution G r k w ↔
      HasWBDDSolution (G.induce ({v}ᶜ : Set V)) r k (fun u => w u.1) := by
  classical
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [isWBDDSolution_iff] at hS
    let S' : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
    have hcard : S'.card ≤ k := by
      have h1 : S'.card ≤ S.card := by
        simpa [S', Finset.card_subtype] using Finset.card_filter_le S (· ∈ ({v}ᶜ : Set V))
      exact h1.trans hS.1
    refine ⟨S', isWBDDSolution_iff.mpr ⟨hcard, fun u hu => ?_⟩⟩
    have huS : u.1 ∉ S := fun h => hu (Finset.mem_subtype.mpr h)
    have henc : ((G.induce ({v}ᶜ : Set V)).neighborSet u \ (S' : Set ({v}ᶜ : Set V))).encard ≤
        (G.neighborSet u.1 \ (S : Set V)).encard :=
      Set.encard_le_encard_of_injOn (f := Subtype.val)
        (fun x hx => ⟨hx.1, fun hxS => hx.2 (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hxS))⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    exact (add_le_add henc le_rfl).trans (hS.2 u.1 huS)
  · rintro ⟨S', hS'⟩
    rw [isWBDDSolution_iff] at hS'
    let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    let S : Finset V := S'.map emb
    refine ⟨S, isWBDDSolution_iff.mpr ⟨by simpa [S] using hS'.1, fun u hu => ?_⟩⟩
    by_cases huv : u = v
    · subst huv
      simp only [hiso, Set.empty_sdiff, Set.encard_empty, zero_add]
      exact_mod_cast hw
    · have hu' : (⟨u, huv⟩ : ({v}ᶜ : Set V)) ∉ S' := fun h =>
        hu (Finset.mem_map.mpr ⟨⟨u, huv⟩, h, rfl⟩)
      have himg : (G.neighborSet u \ (S : Set V)) ⊆
          Subtype.val '' ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨u, huv⟩ \
            (S' : Set ({v}ᶜ : Set V))) := by
        intro x ⟨hxadj, hxS⟩
        have hxv : x ≠ v := by
          intro h; subst h
          have : u ∈ G.neighborSet x := hxadj.symm
          rw [hiso] at this; exact this
        exact ⟨⟨x, hxv⟩, ⟨hxadj, fun hxS' => hxS (Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxS', rfl⟩)⟩, rfl⟩
      exact (add_le_add ((Set.encard_le_encard himg).trans (Set.encard_image_le _ _))
        le_rfl).trans (hS'.2 ⟨u, huv⟩ hu')

/-- **Rule 5 (`rr:wbdd_deg_1`), `w v = r` branch (budget 0)**: if `N(v) = {u}` and `w v = r`, no
0-vertex solution exists. -/
theorem rule5_wbdd_deg_1_eq_zero {G : SimpleGraph V} {r : ℕ} {w : V → ℕ} {v u : V}
    (hnbr : G.neighborSet v = {u}) (hw : w v = r) : ¬ HasWBDDSolution G r 0 w := by
  rw [hasWBDDSolution_iff]
  rintro ⟨S, hS⟩
  rw [isWBDDSolution_iff] at hS
  have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS.1)
  subst hSempty
  have hv := hS.2 v (Finset.notMem_empty v)
  simp only [hnbr, Finset.coe_empty, Set.sdiff_empty, Set.encard_singleton, hw] at hv
  have hcontra : 1 + r ≤ r := by exact_mod_cast hv
  omega

/-- **Rule 5 (`rr:wbdd_deg_1`), `w v = r` branch**: if `N(v) = {u}`, `w v = r`, and `1 ≤ k`,
deleting both `v` and `u` and decreasing `k` by `1` yields an equivalent \textsc{WBDD} instance. -/
theorem rule5_wbdd_deg_1_eq {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ} {v u : V}
    (hnbr : G.neighborSet v = {u}) (hw : w v = r) (hk : 1 ≤ k) :
    HasWBDDSolution G r k w ↔
      HasWBDDSolution (G.induce ({v, u}ᶜ : Set V)) r (k - 1) (fun x => w x.1) := by
  classical
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  have huv : u ≠ v := by
    have hadj : G.Adj v u := by change u ∈ G.neighborSet v; rw [hnbr]; exact Set.mem_singleton u
    exact hadj.ne.symm
  constructor
  · rintro ⟨S, hS⟩
    rw [isWBDDSolution_iff] at hS
    -- Either `u ∈ S` or `v ∈ S` (otherwise `deg_{G-S}(v) + w v = 1 + r > r`).
    have hor : u ∈ S ∨ v ∈ S := by
      by_contra h
      push Not at h
      have hv := hS.2 v h.2
      have hmem : u ∈ G.neighborSet v \ (S : Set V) := ⟨by rw [hnbr]; rfl, h.1⟩
      have h1 : (1 : ℕ∞) ≤ (G.neighborSet v \ (S : Set V)).encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨u, hmem⟩
      have h2 : (1 : ℕ∞) + (r : ℕ∞) ≤ (r : ℕ∞) := (add_le_add h1 le_rfl).trans (hw ▸ hv)
      have h3 : 1 + r ≤ r := by exact_mod_cast h2
      omega
    let S' : Finset ({v, u}ᶜ : Set V) := S.subtype (· ∈ ({v, u}ᶜ : Set V))
    have hcard : S'.card ≤ k - 1 := by
      have hex : ∃ a ∈ S, a ∈ ({v, u} : Set V) :=
        hor.elim (fun hu => ⟨u, hu, Or.inr rfl⟩) (fun hv => ⟨v, hv, Or.inl rfl⟩)
      obtain ⟨a, haS, havu⟩ := hex
      have hsub : S.filter (· ∈ ({v, u}ᶜ : Set V)) ⊆ S.erase a := by
        intro x hx
        simp only [Finset.mem_filter, Set.mem_compl_iff] at hx
        refine Finset.mem_erase.mpr ⟨fun hxa => hx.2 (hxa ▸ havu), hx.1⟩
      have h1 : S'.card ≤ (S.erase a).card := by
        rw [Finset.card_subtype]; exact Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one haS
      have h3 := hS.1
      omega
    refine ⟨S', isWBDDSolution_iff.mpr ⟨hcard, fun x hx => ?_⟩⟩
    have hxS : x.1 ∉ S := fun h => hx (Finset.mem_subtype.mpr h)
    have henc : ((G.induce ({v, u}ᶜ : Set V)).neighborSet x \ (S' : Set ({v, u}ᶜ : Set V))).encard ≤
        (G.neighborSet x.1 \ (S : Set V)).encard :=
      Set.encard_le_encard_of_injOn (f := Subtype.val)
        (fun y hy => ⟨hy.1, fun hyS => hy.2 (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hyS))⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    exact (add_le_add henc le_rfl).trans (hS.2 x.1 hxS)
  · rintro ⟨S', hS'⟩
    rw [isWBDDSolution_iff] at hS'
    let emb : ({v, u}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    let S : Finset V := insert u (S'.map emb)
    have hunot : u ∉ S'.map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro x _ hx; exact x.2 (Or.inr (show x.1 = u from hx))
    have hcard : S.card ≤ k := by
      rw [Finset.card_insert_of_notMem hunot, Finset.card_map]; have := hS'.1; omega
    refine ⟨S, isWBDDSolution_iff.mpr ⟨hcard, fun x hx => ?_⟩⟩
    by_cases hxv : x = v
    · subst hxv
      have hemp : G.neighborSet x \ (S : Set V) = ∅ := by
        ext y; simp only [Set.mem_sdiff, hnbr, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]
        rintro rfl; exact Finset.mem_insert_self _ _
      simp [hemp, hw]
    · have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_insert_self u _)
      have hxvu : x ∈ ({v, u}ᶜ : Set V) := by simp [hxv, hxu]
      have hx' : (⟨x, hxvu⟩ : ({v, u}ᶜ : Set V)) ∉ S' := fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxvu⟩, h, rfl⟩))
      have himg : (G.neighborSet x \ (S : Set V)) ⊆
          Subtype.val '' ((G.induce ({v, u}ᶜ : Set V)).neighborSet ⟨x, hxvu⟩ \
            (S' : Set ({v, u}ᶜ : Set V))) := by
        intro y ⟨hyadj, hyS⟩
        have hyv : y ≠ v := by
          intro h; subst h
          have hxmem : x ∈ G.neighborSet y := hyadj.symm
          rw [hnbr] at hxmem; exact hxu hxmem
        have hyu : y ≠ u := fun h => hyS (h ▸ Finset.mem_insert_self u _)
        have hyvu : y ∈ ({v, u}ᶜ : Set V) := by simp [hyv, hyu]
        exact ⟨⟨y, hyvu⟩, ⟨hyadj, fun hyS' =>
          hyS (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨y, hyvu⟩, hyS', rfl⟩))⟩, rfl⟩
      exact (add_le_add ((Set.encard_le_encard himg).trans (Set.encard_image_le _ _))
        le_rfl).trans (hS'.2 ⟨x, hxvu⟩ hx')

/-- **Rule 5 (`rr:wbdd_deg_1`), `w v = r - 1` branch**: if `N(v) = {u}` and `w v + 1 = r`,
deleting `v` and increasing `w u` by `1` yields an equivalent \textsc{WBDD} instance. -/
theorem rule5_wbdd_deg_1_pred [DecidableEq V] {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ} {v u : V}
    (hnbr : G.neighborSet v = {u}) (hw : w v + 1 = r) :
    HasWBDDSolution G r k w ↔
      HasWBDDSolution (G.induce ({v}ᶜ : Set V)) r k
        (fun x => if x.1 = u then w u + 1 else w x.1) := by
  classical
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  have hadjvu : G.Adj v u := by change u ∈ G.neighborSet v; rw [hnbr]; exact Set.mem_singleton u
  have huv : u ≠ v := hadjvu.ne.symm
  constructor
  · rintro ⟨S, hS⟩
    rw [isWBDDSolution_iff] at hS
    by_cases hvS : v ∈ S
    · -- Swap `v` to `u` (strictly or equally good, and `u` is deleted in `G - v`).
      let S' : Finset ({v}ᶜ : Set V) := insert ⟨u, huv⟩ (S.subtype (· ∈ ({v}ᶜ : Set V)))
      have hcard : S'.card ≤ k := by
        have h1 : (S.subtype (· ∈ ({v}ᶜ : Set V))).card + 1 = S.card := by
          have ha : (S.subtype (· ∈ ({v}ᶜ : Set V))).card = (S.erase v).card := by
            rw [Finset.card_subtype]; congr 1; ext x; simp [Finset.mem_erase, and_comm]
          rw [ha, Finset.card_erase_add_one hvS]
        have h2 : S'.card ≤ (S.subtype (· ∈ ({v}ᶜ : Set V))).card + 1 := Finset.card_insert_le _ _
        have h3 := hS.1; omega
      refine ⟨S', isWBDDSolution_iff.mpr ⟨hcard, fun x hx => ?_⟩⟩
      have hxu : x.1 ≠ u := fun h => hx (by
        have : x = ⟨u, huv⟩ := Subtype.ext h
        rw [this]; exact Finset.mem_insert_self _ _)
      have hxS : x.1 ∉ S := fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_subtype.mpr h))
      simp only [hxu, ↓reduceIte]
      have henc : ((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V))).encard ≤
          (G.neighborSet x.1 \ (S : Set V)).encard :=
        Set.encard_le_encard_of_injOn (f := Subtype.val)
          (fun y hy => ⟨hy.1, fun hyS =>
            hy.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_subtype.mpr hyS)))⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      exact (add_le_add henc le_rfl).trans (hS.2 x.1 hxS)
    · let S' : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
      have hcard : S'.card ≤ k := by
        have h1 : S'.card ≤ S.card := by
          simpa [S', Finset.card_subtype] using Finset.card_filter_le S (· ∈ ({v}ᶜ : Set V))
        exact h1.trans hS.1
      refine ⟨S', isWBDDSolution_iff.mpr ⟨hcard, fun x hx => ?_⟩⟩
      have hxS : x.1 ∉ S := fun h => hx (Finset.mem_subtype.mpr h)
      by_cases hxu : x.1 = u
      · simp only [hxu, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hsub : Subtype.val ''
            ((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V))) ⊆
            (G.neighborSet x.1 \ (S : Set V)) \ {v} := by
          rintro _ ⟨y, ⟨hyadj, hyS'⟩, rfl⟩
          exact ⟨⟨hyadj, fun hyS => hyS' (Finset.mem_subtype.mpr hyS)⟩, y.2⟩
        have hvmem : v ∈ G.neighborSet x.1 \ (S : Set V) := ⟨hxu ▸ hadjvu.symm, hvS⟩
        have hsplit : insert v ((G.neighborSet x.1 \ (S : Set V)) \ {v}) =
            G.neighborSet x.1 \ (S : Set V) := by
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvmem]
        have henc1 : ((G.induce ({v}ᶜ : Set V)).neighborSet x \
            (S' : Set ({v}ᶜ : Set V))).encard + 1 ≤ (G.neighborSet x.1 \ (S : Set V)).encard := by
          have heq := Subtype.val_injective.encard_image
            ((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V)))
          rw [← heq]
          have hle1 := Set.encard_le_encard hsub
          have hle2 : ((G.neighborSet x.1 \ (S : Set V)) \ {v}).encard + 1 =
              (G.neighborSet x.1 \ (S : Set V)).encard := by
            rw [← Set.encard_insert_of_notMem (s := (G.neighborSet x.1 \ (S : Set V)) \ {v})
              (fun h => h.2 rfl), hsplit]
          rw [← hle2]
          exact add_le_add hle1 le_rfl
        have h2 := hS.2 x.1 hxS
        rw [hxu] at h2
        calc ((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V))).encard +
              ((w u : ℕ∞) + 1)
            = (((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V))).encard + 1) +
                (w u : ℕ∞) := by ac_rfl
          _ ≤ (G.neighborSet x.1 \ (S : Set V)).encard + (w u : ℕ∞) := add_le_add henc1 le_rfl
          _ ≤ r := by rwa [hxu]
      · simp only [hxu, ↓reduceIte]
        have henc : ((G.induce ({v}ᶜ : Set V)).neighborSet x \ (S' : Set ({v}ᶜ : Set V))).encard ≤
            (G.neighborSet x.1 \ (S : Set V)).encard :=
          Set.encard_le_encard_of_injOn (f := Subtype.val)
            (fun y hy => ⟨hy.1, fun hyS => hy.2 (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hyS))⟩)
            (fun _ _ _ _ h => Subtype.ext h)
        exact (add_le_add henc le_rfl).trans (hS.2 x.1 hxS)
  · rintro ⟨S', hS'⟩
    rw [isWBDDSolution_iff] at hS'
    let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    let S : Finset V := S'.map emb
    refine ⟨S, isWBDDSolution_iff.mpr ⟨by simpa [S] using hS'.1, fun x hx => ?_⟩⟩
    by_cases hxv : x = v
    · subst hxv
      have hle : (G.neighborSet x \ (S : Set V)).encard ≤ 1 := by
        rw [hnbr]; exact (Set.encard_le_encard Set.sdiff_subset).trans (by simp)
      have h1 : (G.neighborSet x \ (S : Set V)).encard + (w x : ℕ∞) ≤ 1 + (w x : ℕ∞) :=
        add_le_add hle le_rfl
      refine h1.trans ?_
      exact_mod_cast (by omega : 1 + w x ≤ r)
    · have hx' : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∉ S' := fun h =>
        hx (Finset.mem_map.mpr ⟨⟨x, hxv⟩, h, rfl⟩)
      have h2 := hS'.2 ⟨x, hxv⟩ hx'
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one] at h2
        have himg : (G.neighborSet x \ (S : Set V)) ⊆
            insert v (Subtype.val '' ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨x, hxv⟩ \
              (S' : Set ({v}ᶜ : Set V)))) := by
          intro y ⟨hyadj, hyS⟩
          by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr ⟨⟨y, hyv⟩, ⟨hyadj, fun hyS' =>
              hyS (Finset.mem_map.mpr ⟨⟨y, hyv⟩, hyS', rfl⟩)⟩, rfl⟩
        have henc : (G.neighborSet x \ (S : Set V)).encard ≤
            ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨x, hxv⟩ \
              (S' : Set ({v}ᶜ : Set V))).encard + 1 :=
          (Set.encard_le_encard himg).trans ((Set.encard_insert_le _ _).trans
            (add_le_add (Set.encard_image_le _ _) le_rfl))
        calc (G.neighborSet x \ (S : Set V)).encard + (w x : ℕ∞)
            ≤ (((G.induce ({v}ᶜ : Set V)).neighborSet ⟨x, hxv⟩ \
                (S' : Set ({v}ᶜ : Set V))).encard + 1) + (w x : ℕ∞) := add_le_add henc le_rfl
          _ = ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨x, hxv⟩ \
                (S' : Set ({v}ᶜ : Set V))).encard + ((w x : ℕ∞) + 1) := by ac_rfl
          _ ≤ r := h2
      · simp only [hxu, ↓reduceIte] at h2
        have himg : (G.neighborSet x \ (S : Set V)) ⊆
            Subtype.val '' ((G.induce ({v}ᶜ : Set V)).neighborSet ⟨x, hxv⟩ \
              (S' : Set ({v}ᶜ : Set V))) := by
          intro y ⟨hyadj, hyS⟩
          have hyv : y ≠ v := by
            intro h; subst h
            have hxmem : x ∈ G.neighborSet y := hyadj.symm
            rw [hnbr] at hxmem; exact hxu hxmem
          exact ⟨⟨y, hyv⟩, ⟨hyadj, fun hyS' =>
            hyS (Finset.mem_map.mpr ⟨⟨y, hyv⟩, hyS', rfl⟩)⟩, rfl⟩
        exact (add_le_add ((Set.encard_le_encard himg).trans (Set.encard_image_le _ _))
          le_rfl).trans h2


/-! ### Rule 7 (`rr:weight`), Lemma 22 (`lemma:rr:weight`), and Weight-Removal Leaf Gadget -/

/-- **Lemma 22 (`lemma:rr:weight`, `main.tex:986–999`)**, general shift form: subtracting any
`m ≤ r` with `∀ v, m ≤ w v` from `r` and every vertex weight preserves every \textsc{WBDD}
solution identically. -/
theorem lemma_rr_weight_shift {G : SimpleGraph V} {r k m : ℕ} {w : V → ℕ}
    (hmr : m ≤ r) (hmw : ∀ v : V, m ≤ w v) (S : Finset V) :
    IsWBDDSolution G r k w S ↔ IsWBDDSolution G (r - m) k (fun v => w v - m) S := by
  rw [isWBDDSolution_iff, isWBDDSolution_iff]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  have hwv := hmw v
  cases h : (G.neighborSet v \ (S : Set V)).encard with
  | top => simp
  | coe d =>
    simp only [← Nat.cast_add, Nat.cast_le]
    omega

/-- **Lemma 22 (`lemma:rr:weight`)**, single-decrement form (`m = 1`). -/
theorem lemma_rr_weight {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ}
    (hr : 1 ≤ r) (hw : ∀ v : V, 1 ≤ w v) :
    HasWBDDSolution G r k w ↔ HasWBDDSolution G (r - 1) k (fun v => w v - 1) := by
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  exact exists_congr fun S => lemma_rr_weight_shift hr hw S

/-- The unweighted graph obtained from `(G, w)` by attaching `w v` degree-1 leaves to each
vertex `v` (`thm:bdd_fen`, `main.tex:1012`). -/
def leafGadgetGraph (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (V ⊕ Σ v : V, Fin (w v)) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr ⟨v, _⟩ => u = v
    | Sum.inr ⟨v, _⟩, Sum.inl u => u = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a with
    | inl u => cases b with | inl v => exact h.symm | inr _ => exact h
    | inr _ => cases b with | inl _ => exact h | inr _ => exact h⟩
  loopless := ⟨fun a h => by
    cases a with
    | inl u => exact G.loopless.irrefl u h
    | inr _ => exact h⟩

theorem leafGadgetGraph_adj_inl_inl {G : SimpleGraph V} {w : V → ℕ} {u v : V} :
    (leafGadgetGraph G w).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

theorem leafGadgetGraph_adj_inl_inr {G : SimpleGraph V} {w : V → ℕ} {u : V}
    {lt : Σ v : V, Fin (w v)} :
    (leafGadgetGraph G w).Adj (Sum.inl u) (Sum.inr lt) ↔ u = lt.1 := Iff.rfl

theorem leafGadgetGraph_adj_inr_inl {G : SimpleGraph V} {w : V → ℕ}
    {lt : Σ v : V, Fin (w v)} {u : V} :
    (leafGadgetGraph G w).Adj (Sum.inr lt) (Sum.inl u) ↔ u = lt.1 := Iff.rfl

theorem leafGadgetGraph_adj_inr_inr {G : SimpleGraph V} {w : V → ℕ}
    {lt₁ lt₂ : Σ v : V, Fin (w v)} :
    (leafGadgetGraph G w).Adj (Sum.inr lt₁) (Sum.inr lt₂) ↔ False := Iff.rfl

/-- Exact equivalence between \textsc{WBDD} on `(G, r, k, w)` and \textsc{BDD} on
`leafGadgetGraph G w` for all `r, k : ℕ` (`main.tex:1012`). -/
theorem hasWBDDSolution_iff_leafGadget [Finite V] {G : SimpleGraph V}
    {r k : ℕ} {w : V → ℕ} :
    HasWBDDSolution G r k w ↔ HasBDDSolution (leafGadgetGraph G w) r k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasWBDDSolution_iff, hasBDDSolution_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [isWBDDSolution_iff_finset] at hS
    let S' : Finset (V ⊕ Σ v : V, Fin (w v)) := S.map Function.Embedding.inl
    refine ⟨S', ?_⟩
    rw [isBDDSolution_iff_finset]
    refine ⟨by simpa [S'] using hS.1, fun z hz => ?_⟩
    cases z with
    | inl v =>
      have hvS : v ∉ S := fun h => hz (Finset.mem_map.mpr ⟨v, h, rfl⟩)
      have hv := hS.2 v hvS
      let N1 : Finset (V ⊕ Σ v : V, Fin (w v)) :=
        (Finset.univ.filter fun u : V => G.Adj v u ∧ u ∉ S).map Function.Embedding.inl
      let N2 : Finset (V ⊕ Σ v : V, Fin (w v)) :=
        (Finset.univ : Finset (Fin (w v))).map
          ⟨fun t => Sum.inr ⟨v, t⟩, fun _ _ h => by
            cases h; rfl⟩
      have hEq : Finset.univ.filter (fun u => (leafGadgetGraph G w).Adj (Sum.inl v) u ∧ u ∉ S') =
          N1 ∪ N2 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          N1, N2, Finset.mem_map, Function.Embedding.inl_apply]
        cases u with
        | inl y =>
          simp only [leafGadgetGraph, S', Finset.mem_map, Function.Embedding.inl_apply,
            Sum.inl.injEq, exists_eq_right, reduceCtorEq, exists_false, or_false]
        | inr lt =>
          rcases lt with ⟨u, t⟩
          simp only [leafGadgetGraph, S', Finset.mem_map, Function.Embedding.inl_apply,
            reduceCtorEq, and_false, exists_false, not_false_eq_true, and_true, false_or]
          constructor
          · rintro rfl; exact ⟨t, rfl⟩
          · rintro ⟨t', ht'⟩
            have h1 : (⟨v, t'⟩ : Σ v : V, Fin (w v)) = ⟨u, t⟩ := Sum.inr.inj ht'
            exact congrArg Sigma.fst h1
      have hdj : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]; intro u h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
      rw [hEq, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
      exact hv
    | inr lt =>
      rcases lt with ⟨v, t⟩
      by_cases hvS : v ∈ S
      · have hzero : (Finset.univ.filter fun u =>
            (leafGadgetGraph G w).Adj (Sum.inr ⟨v, t⟩) u ∧ u ∉ S').card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ ⟨hadj', hunot⟩
          cases u with
          | inl y =>
            dsimp only [leafGadgetGraph] at hadj'
            exact hunot (Finset.mem_map.mpr ⟨y, hadj' ▸ hvS, rfl⟩)
          | inr _ => exact hadj'
        omega
      · have hv := hS.2 v hvS
        have hwpos : 1 ≤ w v := Nat.pos_of_ne_zero fun h0 => by have := t.2; omega
        have hle1 : (Finset.univ.filter fun u =>
            (leafGadgetGraph G w).Adj (Sum.inr ⟨v, t⟩) u ∧ u ∉ S').card ≤ 1 := by
          refine (Finset.card_le_card (t := {Sum.inl v}) fun u hu => ?_).trans (by simp)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          cases u with
          | inl y => exact Finset.mem_singleton.mpr (congrArg Sum.inl hu.1)
          | inr _ => exact hu.1.elim
        omega
  · rintro ⟨S', hS'⟩
    rw [isBDDSolution_iff_finset] at hS'
    let proj : (V ⊕ Σ v : V, Fin (w v)) → V := fun z =>
      match z with | Sum.inl v => v | Sum.inr ⟨v, _⟩ => v
    let S : Finset V := S'.image proj
    refine ⟨S, ?_⟩
    rw [isWBDDSolution_iff_finset]
    refine ⟨Finset.card_image_le.trans hS'.1, fun v hv => ?_⟩
    have hv' : Sum.inl v ∉ S' := fun h => hv (Finset.mem_image.mpr ⟨Sum.inl v, h, rfl⟩)
    have hbound := hS'.2 (Sum.inl v) hv'
    let N1 : Finset (V ⊕ Σ v : V, Fin (w v)) :=
      (Finset.univ.filter fun u : V => G.Adj v u ∧ u ∉ S).map Function.Embedding.inl
    let N2 : Finset (V ⊕ Σ v : V, Fin (w v)) :=
      (Finset.univ : Finset (Fin (w v))).map
        ⟨fun t => Sum.inr ⟨v, t⟩, fun _ _ h => by cases h; rfl⟩
    have hsub : N1 ∪ N2 ⊆
        Finset.univ.filter fun u => (leafGadgetGraph G w).Adj (Sum.inl v) u ∧ u ∉ S' := by
      intro z hz
      simp only [Finset.mem_union, N1, N2, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.inl_apply] at hz ⊢
      rcases hz with ⟨u, ⟨hadj, huS⟩, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨hadj, fun h => huS (Finset.mem_image.mpr ⟨Sum.inl u, h, rfl⟩)⟩
      · exact ⟨rfl, fun h => hv (Finset.mem_image.mpr ⟨Sum.inr ⟨v, t⟩, h, rfl⟩)⟩
    have hdj : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega


end Papers.arxiv_2308_00501
