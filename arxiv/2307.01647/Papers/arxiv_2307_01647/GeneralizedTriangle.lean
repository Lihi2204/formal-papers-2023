module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2307_01647.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Triangle Covering Degree and Codegree Thresholds (`arXiv:2307.01647`)

Formalization of the generalized triangle ($T$) covering results from Section 2 of Ran Gu and
Shuaichao Wang (2023), *The degree and codegree threshold for generalized triangle and some trees
covering* (`arXiv:2307.01647`, `CC BY 4.0`): Constructions 1–3 (`vvv`, `bbb`, exact `3 ∣ n` and
balanced `⌊n / 3⌋²` `nnn`), exact codegree threshold `c_2(n, T)` for all `n ≥ 5` (`ttt2`), and
degree threshold `c_1(n, T)` plus $T^1, T^2, T^3$ coverings (`ccc`), including explicit `C = 3`
and `Filter.atTop` `O(n)` formulations of `((√5 - 1) / 4) n² + O(n)`.

## Main declarations & source correspondence

Corresponds to Section 2 of `document.tex`:
- `\label{vvv}` (`document.tex:387-389`): `constG1_minCodegree`, `constG1_not_hasCoveringAt`,
  `one_le_coveringCodegThreshold_genTriangle`, `constG1_minDegree`,
  `sub_two_le_coveringDegThreshold_genTriangle`.
- `\label{bbb}` (`document.tex:461-463`): `constG2_minCodegree`, `constG2_not_hasCoveringAt_none`,
  `two_le_coveringCodegThreshold_genTriangle`.
- `\label{nnn}` (`document.tex:480-516`): `constG3Part_not_hasCoveringAt_zero`,
  `constG3Part_minDegree_ge`, `constG3_minDegree_ge_div_of_dvd`, `constG3Balanced_minDegree_ge`,
  `div_sq_le_coveringDegThreshold_genTriangle`,
  `sq_div_nine_le_coveringDegThreshold_genTriangle_of_dvd`.
- `\label{ttt2}` (`document.tex:223-231, 517-541`): `coveringCodegThreshold_genTriangle_eq`,
  `coveringCodegThreshold_genTriangle_le_one_of_le_ten`,
  `coveringCodegThreshold_genTriangle_eq_one_of_le_ten`,
  `coveringCodegThreshold_genTriangle_le_two`,
  `coveringCodegThreshold_genTriangle_le_one_of_mod_ne_zero`.
- `\label{ccc}` (`document.tex:233-245, 542-613`): `hasGenTrianglePos1_or_pos2_of_minDegree_gt`,
  `coveringDegThreshold_genTriangle_le`, `repaired_coveringDegThreshold_genTriangle_bounds`,
  `hasGenTrianglePos1_and_pos2_of_minDegree_gt`, `hasGenTrianglePos1_pos2_pos3_of_minDegree_gt`,
  `exists_isBigO_genTriangle_pos1_pos2_pos3`.

## Formalization Notes

See `README.md#formalization-notes` for `constG3` and `\label{ccc}`(i) at
`n = 7` (repaired via `constG3Balanced` and `repaired_coveringDegThreshold_genTriangle_bounds`).
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2307_01647

/-! ### 0. Shared Combinatorial Helpers -/

private lemma exists_mem_notMem_of_card_lt {α : Type*} {s t : Finset α}
    (h : t.card < s.card) : ∃ x ∈ s, x ∉ t := by
  by_contra! hsub; exact absurd (Finset.card_le_card hsub) (Nat.not_le_of_gt h)

private lemma nodup_five_iff {V : Type*} {a b c d e : V} :
    ([a, b, c, d, e] : List V).Nodup ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp [List.nodup_cons, and_assoc]

private lemma nodup_five {V : Type*} {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ([a, b, c, d, e] : List V).Nodup :=
  nodup_five_iff.mpr ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩

private lemma triple_rot2 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, a, b} := by ext w; simp; tauto

private lemma erase_mem_triple_eq {V : Type*} [DecidableEq V] {a b c d x : V}
    (h : ({a, b, x} : Finset V) = {x, c, d})
    (hax : a ≠ x) (hbx : b ≠ x) (hxc : x ≠ c) (hxd : x ≠ d) :
    ({a, b} : Finset V) = {c, d} := by
  ext w; have hw := Finset.ext_iff.mp h w
  simp only [mem_insert, mem_singleton] at hw ⊢
  constructor <;> rintro (rfl | rfl) <;> simp_all [Ne.symm]

private lemma k4_neighborhood_subset {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u : V} (hno : ¬ HasCoveringAt genTriangle H u)
    {Q : Finset V} (huQ : u ∈ Q) (hQcard : Q.card = 4)
    (hK4 : ∀ e ∈ Q.powersetCard 3, e ∈ H.edges)
    {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    H.neighborhood {a, b} ⊆ Q := by
  intro t ht; by_contra htQ
  rw [mem_neighborhood_iff_insert (by omega) (card_pair hab)] at ht
  rcases ht with ⟨htab, het⟩
  have hRcard : (Q \ {a, b}).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),
      hQcard, card_pair hab]
  rcases card_eq_two.mp hRcard with ⟨c, d, hcd, hR⟩
  have hcS := mem_sdiff.mp (hR ▸ mem_insert_self c {d})
  have hdS := mem_sdiff.mp (hR ▸ mem_insert_of_mem (mem_singleton_self d))
  have hc_not := hcS.2; have hd_not := hdS.2
  simp only [mem_insert, mem_singleton, not_or] at hc_not hd_not
  have hcda : ({c, d, a} : Finset V) ∈ H.edges := hK4 _ (mem_powersetCard.mpr
    ⟨insert_subset hcS.1 (insert_subset hdS.1 (singleton_subset_iff.mpr ha)),
      by rw [card_insert_of_notMem (by simp [hcd, hc_not.1]), card_pair hd_not.1]⟩)
  have hcdb : ({c, d, b} : Finset V) ∈ H.edges := hK4 _ (mem_powersetCard.mpr
    ⟨insert_subset hcS.1 (insert_subset hdS.1 (singleton_subset_iff.mpr hb)),
      by rw [card_insert_of_notMem (by simp [hcd, hc_not.2]), card_pair hd_not.2]⟩)
  have habt : ({a, b, t} : Finset V) ∈ H.edges := by rw [triple_rot2]; exact het
  have hQeq : Q = {a, b, c, d} := (eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (insert_subset hcS.1 (singleton_subset_iff.mpr hdS.1))))
    (by rw [hQcard, card_insert_of_notMem (by simp [hab, Ne.symm hc_not.1, Ne.symm hd_not.1]),
      card_insert_of_notMem (by simp [Ne.symm hc_not.2, Ne.symm hd_not.2]),
      card_pair hcd])).symm
  have htc : t ≠ c := fun h ↦ htQ (h ▸ hcS.1)
  have htd : t ≠ d := fun h ↦ htQ (h ▸ hdS.1)
  have hta : t ≠ a := fun h ↦ htab (mem_insert.mpr (Or.inl h))
  have htb : t ≠ b := fun h ↦ htab (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
  let g : Fin 5 → V := ![c, d, a, b, t]
  have hginj : Function.Injective g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hu_range : u ∈ Set.range g := by
    rcases (by simpa [hQeq] using huQ : u = a ∨ u = b ∨ u = c ∨ u = d) with
      rfl | rfl | rfl | rfl <;> [exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  refine hno (hasCoveringAt_iff.mpr ⟨g, hginj, fun e he ↦ ?_, hu_range⟩)
  rcases mem_genTriangle_edges.mp he with rfl | rfl | rfl <;>
    [convert hcda using 1; convert hcdb using 1; convert habt using 1] <;> (ext w; simp [g])

private lemma exists_k4_of_minCodegree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hmin : 2 ≤ H.minCodegree) {u v₁ : V} (hv₁u : v₁ ≠ u)
    (hno : ¬ HasCoveringAt genTriangle H u) :
    ∃ v₂ v₃ : V, v₂ ≠ v₃ ∧ v₂ ≠ u ∧ v₂ ≠ v₁ ∧ v₃ ≠ u ∧ v₃ ≠ v₁ ∧
      ({u, v₁, v₂} : Finset V) ∈ H.edges ∧ ({u, v₁, v₃} : Finset V) ∈ H.edges ∧
      (∀ e ∈ ({u, v₁, v₂, v₃} : Finset V).powersetCard 3, e ∈ H.edges) := by
  have hc1 : 1 < #(H.neighborhood {u, v₁}) := by
    rw [card_neighborhood_eq_codegree (by omega) (card_pair hv₁u.symm)]
    exact Nat.lt_of_lt_of_le (by decide)
      (hmin.trans (H.minCodegree_le_codegree (card_pair hv₁u.symm)))
  rcases Finset.one_lt_card.mp hc1 with ⟨v₂, hv₂, v₃, hv₃, hv₂₃⟩
  have hv₂m := (mem_neighborhood_iff_insert (by omega) (card_pair hv₁u.symm)).mp hv₂
  have hv₃m := (mem_neighborhood_iff_insert (by omega) (card_pair hv₁u.symm)).mp hv₃
  simp only [mem_insert, mem_singleton, not_or] at hv₂m hv₃m
  have hv₂u : v₂ ≠ u := hv₂m.1.1; have hv₂₁ : v₂ ≠ v₁ := hv₂m.1.2
  have hv₃u : v₃ ≠ u := hv₃m.1.1; have hv₃₁ : v₃ ≠ v₁ := hv₃m.1.2
  have h12 : ({u, v₁, v₂} : Finset V) ∈ H.edges := by rw [triple_rot2]; exact hv₂m.2
  have h13 : ({u, v₁, v₃} : Finset V) ∈ H.edges := by rw [triple_rot2]; exact hv₃m.2
  have hsub_nh : H.neighborhood {v₂, v₃} ⊆ {u, v₁} := by
    intro o ho; by_contra ho_not
    simp only [mem_insert, mem_singleton, not_or] at ho_not
    have hom := (mem_neighborhood_iff_insert (by omega) (card_pair hv₂₃)).mp ho
    have hnd := nodup_five hv₁u.symm hv₂u.symm hv₃u.symm (Ne.symm ho_not.1)
      hv₂₁.symm hv₃₁.symm (Ne.symm ho_not.2) hv₂₃
      (fun h ↦ hom.1 (mem_insert.mpr (Or.inl h.symm)))
      (fun h ↦ hom.1 (mem_insert.mpr (Or.inr (mem_singleton.mpr h.symm))))
    exact hno (hasCoveringAt_genTriangle_iff.mpr (Or.inr (Or.inr
      ((hasGenTrianglePos3_def H u).mpr ⟨v₁, v₂, v₃, o, hnd, h12, h13,
        by rw [triple_rot2]; exact hom.2⟩))))
  have heq_nh : H.neighborhood {v₂, v₃} = {u, v₁} :=
    eq_of_subset_of_card_le hsub_nh (by
      rw [card_pair hv₁u.symm, card_neighborhood_eq_codegree (by omega) (card_pair hv₂₃)]
      exact hmin.trans (H.minCodegree_le_codegree (card_pair hv₂₃)))
  have hu23 : ({u, v₂, v₃} : Finset V) ∈ H.edges :=
    ((mem_neighborhood_iff_insert (by omega) (card_pair hv₂₃)).mp (by rw [heq_nh]; simp)).2
  have hv23 : ({v₁, v₂, v₃} : Finset V) ∈ H.edges :=
    ((mem_neighborhood_iff_insert (by omega) (card_pair hv₂₃)).mp (by rw [heq_nh]; simp)).2
  refine ⟨v₂, v₃, hv₂₃, hv₂u, hv₂₁, hv₃u, hv₃₁, h12, h13, fun e he ↦ ?_⟩
  rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
  have hmk {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hsub : e ⊆ {x, y, z}) (ht : ({x, y, z} : Finset V) ∈ H.edges) : e ∈ H.edges := by
    rwa [eq_of_subset_of_card_le hsub
      (by rw [he_card, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz])]
  have hall {w : V} (hw : w ∈ e) : w = u ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := by simpa using he_sub hw
  by_cases hu : u ∈ e
  · by_cases h1 : v₁ ∈ e
    · by_cases h2 : v₂ ∈ e
      · by_cases h3 : v₃ ∈ e
        · have hle := card_le_card (insert_subset hu (insert_subset h1
            (insert_subset h2 (singleton_subset_iff.mpr h3))))
          rw [card_insert_of_notMem (by simp [hv₁u.symm, hv₂u.symm, hv₃u.symm]),
            card_insert_of_notMem (by simp [hv₂₁.symm, hv₃₁.symm]), card_pair hv₂₃,
            he_card] at hle; omega
        · exact hmk hv₁u.symm hv₂u.symm hv₂₁.symm (fun w hw ↦ by
            rcases hall hw with rfl | rfl | rfl | rfl <;>
              [simp; simp; simp; exact absurd hw h3]) h12
      · exact hmk hv₁u.symm hv₃u.symm hv₃₁.symm (fun w hw ↦ by
          rcases hall hw with rfl | rfl | rfl | rfl <;> [simp; simp; exact absurd hw h2; simp]) h13
    · exact hmk hv₂u.symm hv₃u.symm hv₂₃ (fun w hw ↦ by
        rcases hall hw with rfl | rfl | rfl | rfl <;> [simp; exact absurd hw h1; simp; simp]) hu23
  · exact hmk hv₂₁.symm hv₃₁.symm hv₂₃ (fun w hw ↦ by
      rcases hall hw with rfl | rfl | rfl | rfl <;> [exact absurd hw hu; simp; simp; simp]) hv23

/-! ### 1. Construction 1 and Observation `vvv` -/

section ConstG1

private lemma constG1_codegree_of_notMem {n : ℕ} {u : Fin n} {S : Finset (Fin n)}
    (hS : S.card = 2) (huS : u ∉ S) : (constG1 n u).codegree S = 1 := by
  rw [codegree_def]
  have hfilter : (constG1 n u).edges.filter (S ⊆ ·) = {insert u S} := by
    ext e; simp only [mem_filter, mem_constG1_edges, mem_singleton]
    exact ⟨fun ⟨⟨he3, hue⟩, hSe⟩ ↦ (eq_of_subset_of_card_le (insert_subset hue hSe)
        (by rw [card_insert_of_notMem huS, hS, he3])).symm,
      fun h ↦ h ▸ ⟨⟨by rw [card_insert_of_notMem huS, hS], mem_insert_self u S⟩, subset_insert u S⟩⟩
  rw [hfilter, card_singleton]

/-- For `n ≥ 3` and any `u : Fin n`, Construction 1 (`constG1 n u`) has minimum codegree `1`. -/
theorem constG1_minCodegree {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (constG1 n u).minCodegree = 1 := by
  have hle : 2 ≤ Fintype.card (Fin n) := by simpa using by omega
  refine le_antisymm ?_ ((le_minCodegree_iff hle).mpr fun S hS ↦ ?_)
  · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega :
      2 ≤ (Finset.univ.erase u).card)
    exact ((constG1 n u).minCodegree_le_codegree hScard).trans_eq
      (constG1_codegree_of_notMem hScard fun h ↦ (mem_erase.mp (hSsub h)).1 rfl)
  · by_cases huS : u ∈ S
    · obtain ⟨w, hw⟩ : (Finset.univ \ S).Nonempty := by
        rw [← Finset.card_pos, card_sdiff_of_subset (subset_univ S), card_univ,
          Fintype.card_fin, hS]; omega
      rw [codegree_def]
      exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨insert w S, mem_filter.mpr
        ⟨mem_constG1_edges.mpr ⟨by rw [card_insert_of_notMem (mem_sdiff.mp hw).2, hS],
          mem_insert_of_mem huS⟩, subset_insert w S⟩⟩)
    · rw [constG1_codegree_of_notMem hS huS]

/-- In Construction 1 (`constG1 n u`), the vertex `u` is not covered by any copy of `genTriangle`
(since every hyperedge contains `u`, while every `genTriangle`-covering requires a disjoint edge).
-/
theorem constG1_not_hasCoveringAt {n : ℕ} (u : Fin n) :
    ¬ HasCoveringAt genTriangle (constG1 n u) u := by
  have hno {a b c : Fin n} (ha : u ≠ a) (hb : u ≠ b) (hc : u ≠ c)
      (h : ({a, b, c} : Finset (Fin n)) ∈ (constG1 n u).edges) : False := by
    have hu := (mem_constG1_edges.mp h).2; simp [ha, hb, hc] at hu
  intro h
  simp only [hasCoveringAt_genTriangle_iff, hasGenTrianglePos1_def, hasGenTrianglePos2_def,
    hasGenTrianglePos3_def] at h
  rcases h with ⟨_, _, _, _, hnd, h1, _, _⟩ | ⟨_, _, _, _, hnd, h1, _, _⟩
      | ⟨_, _, _, _, hnd, _, _, h3⟩ <;> rcases nodup_five_iff.mp hnd with hnd'
  · exact hno hnd'.1 hnd'.2.1 hnd'.2.2.1 h1
  · exact hno hnd'.1 hnd'.2.1 hnd'.2.2.1 h1
  · exact hno hnd'.2.1 hnd'.2.2.1 hnd'.2.2.2.1 h3

/-- For `n ≥ 3`, `1 ≤ coveringCodegThreshold n genTriangle`. -/
theorem one_le_coveringCodegThreshold_genTriangle {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ coveringCodegThreshold n genTriangle := by
  let u : Fin n := ⟨0, by omega⟩
  have hno : ¬ HasCovering genTriangle (constG1 n u) := fun hc ↦
    constG1_not_hasCoveringAt u (hasCovering_iff.mp hc u)
  calc 1 = (constG1 n u).minCodegree := (constG1_minCodegree hn u).symm
    _ ≤ coveringCodegThreshold n genTriangle :=
        minCodegree_le_coveringCodegThreshold (Fintype.card_fin n) hno

/-- For `n ≥ 3` and `u : Fin n`, Construction 1 (`constG1 n u`) has minimum vertex degree
`n - 2`. -/
theorem constG1_minDegree {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (constG1 n u).minDegree = n - 2 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hdeg_ne : ∀ v : Fin n, v ≠ u → (constG1 n u).degree v = n - 2 := fun v hvu ↦ by
    have hneigh : (constG1 n u).neighborhood {u, v} = (univ.erase u).erase v := by
      ext w; rw [mem_neighborhood_iff_insert (by omega) (card_pair hvu.symm)]
      simp only [mem_insert, mem_singleton, not_or, mem_constG1_edges, mem_erase, mem_univ,
        and_true]
      refine ⟨fun ⟨⟨hwu, hwv⟩, _⟩ ↦ ⟨hwv, hwu⟩, fun ⟨hwv, hwu⟩ ↦ ⟨⟨hwu, hwv⟩, ?_, by simp⟩⟩
      rw [card_insert_of_notMem (by simp [hwu, hwv]), card_pair hvu.symm]
    have hfilt : (constG1 n u).edges.filter ({v} ⊆ ·) =
        (constG1 n u).edges.filter ({u, v} ⊆ ·) := by
      ext e; simp only [mem_filter, mem_constG1_edges, singleton_subset_iff, insert_subset_iff]
      exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, h.2, hv⟩, fun ⟨h, _, hv⟩ ↦ ⟨h, hv⟩⟩
    rw [← codegree_singleton, codegree_def, hfilt, ← codegree_def,
      ← (constG1 n u).card_neighborhood_eq_codegree (by omega) (card_pair hvu.symm), hneigh,
      card_erase_of_mem (mem_erase.mpr ⟨hvu, mem_univ v⟩), card_erase_of_mem (mem_univ u),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₀, hv₀⟩ : (univ.erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega
  refine le_antisymm
    (((constG1 n u).minDegree_le_degree v₀).trans_eq (hdeg_ne v₀ (mem_erase.mp hv₀).1))
    (le_minDegree_of_forall_le_degree fun v ↦ ?_)
  by_cases hvu : v = u
  · subst hvu; refine (hdeg_ne v₀ (mem_erase.mp hv₀).1).ge.trans ?_
    rw [degree_def, degree_def]
    exact card_le_card fun e he ↦ mem_incEdges_iff.mpr
      ⟨(mem_incEdges_iff.mp he).1, (mem_constG1_edges.mp (mem_incEdges_iff.mp he).1).2⟩
  · exact (hdeg_ne v hvu).ge

/-- For `n ≥ 3`, `n - 2 ≤ coveringDegThreshold n genTriangle`. -/
theorem sub_two_le_coveringDegThreshold_genTriangle {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ coveringDegThreshold n genTriangle := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let u : Fin n := ⟨0, by omega⟩
  have hno : ¬ HasCovering genTriangle (constG1 n u) := fun hc ↦
    constG1_not_hasCoveringAt u (hasCovering_iff.mp hc u)
  calc n - 2 = (constG1 n u).minDegree := (constG1_minDegree hn u).symm
    _ ≤ coveringDegThreshold n genTriangle :=
        minDegree_le_coveringDegThreshold (Fintype.card_fin n) hno

end ConstG1

/-! ### 2. Construction 2 and Observation `bbb` -/

section ConstG2

private lemma constG2_type1_of_none {k : ℕ} {x y : Option (Fin k × Fin 3)}
    (he : ({x, y, none} : Finset (Option (Fin k × Fin 3))) ∈ (constG2 k).edges) :
    ∃ i : Fin k, ∃ jx jy : Fin 3, x = some (i, jx) ∧ y = some (i, jy) := by
  have hcard3 := (constG2 k).edge_card _ he
  rcases mem_constG2_edges.mp he with
      ⟨i, _, hall⟩ | ⟨a, b, c, ja, jb, jc, _, _, _, _, heq⟩
  · have hx0 : x ≠ none := fun h ↦
      by have h2 : ({x, y, none} : Finset _) = {none, y} := by subst h; ext w; simp; tauto
         have : ({x, y, none} : Finset _).card ≤ 2 := h2 ▸ card_le_two; omega
    have hy0 : y ≠ none := fun h ↦
      by have h2 : ({x, y, none} : Finset _) = {none, x} := by subst h; ext w; simp; tauto
         have : ({x, y, none} : Finset _).card ≤ 2 := h2 ▸ card_le_two; omega
    rcases (hall x (mem_insert_self _ _)).resolve_left hx0 with ⟨jx, rfl⟩
    rcases (hall y (mem_insert_of_mem (mem_insert_self _ _))).resolve_left hy0 with ⟨jy, rfl⟩
    exact ⟨i, jx, jy, rfl, rfl⟩
  · exact absurd (heq ▸ (by simp : (none : Option (Fin k × Fin 3)) ∈ {x, y, none})) (by simp)

private lemma constG2_blocks_eq_or_sum_zero {k : ℕ} {a b c : Fin k} {ja jb jc : Fin 3}
    (h12 : (some (a, ja) : Option (Fin k × Fin 3)) ≠ some (b, jb))
    (h13 : (some (a, ja) : Option (Fin k × Fin 3)) ≠ some (c, jc))
    (h23 : (some (b, jb) : Option (Fin k × Fin 3)) ≠ some (c, jc))
    (he : ({some (a, ja), some (b, jb), some (c, jc)} : Finset _) ∈ (constG2 k).edges) :
    (a = b ∧ a = c) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ja + jb + jc = 0) := by
  rcases mem_constG2_edges.mp he with
      ⟨i, _, hall⟩ | ⟨a', b', c', ja', jb', jc', ha'b', ha'c', hb'c', hsum, heq⟩
  · have blk (x : Fin k) (jx : Fin 3) (hx : some (x, jx) ∈
        ({some (a, ja), some (b, jb), some (c, jc)} : Finset _)) : x = i :=
      ((hall _ hx).resolve_left (Option.some_ne_none _)).elim fun _ h ↦
        congrArg Prod.fst (Option.some.inj h)
    exact Or.inl ⟨(blk a ja (by simp)).trans (blk b jb (by simp)).symm,
      (blk a ja (by simp)).trans (blk c jc (by simp)).symm⟩
  · right
    have hm (x : Fin k) (jx : Fin 3)
        (hx : some (x, jx) ∈ ({some (a, ja), some (b, jb), some (c, jc)} : Finset _)) :
        (x = a' ∧ jx = ja') ∨ (x = b' ∧ jx = jb') ∨ (x = c' ∧ jx = jc') := by
      rw [heq] at hx; simpa using hx
    have hne : a' ≠ b' ∧ b' ≠ a' ∧ a' ≠ c' ∧ c' ≠ a' ∧ b' ≠ c' ∧ c' ≠ b' :=
      ⟨ha'b', ha'b'.symm, ha'c', ha'c'.symm, hb'c', hb'c'.symm⟩
    rcases hm a ja (by simp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hm b jb (by simp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hm c jc (by simp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 |
        exact ⟨by tauto, by tauto, by tauto, Eq.trans (by ac_rfl) hsum⟩

private lemma constG2_codegree_none_some {k : ℕ} (b : Fin k) (jb : Fin 3) :
    2 ≤ (constG2 k).codegree {none, some (b, jb)} := by
  have hne : (none : Option (Fin k × Fin 3)) ≠ some (b, jb) := (Option.some_ne_none _).symm
  rw [← (constG2 k).card_neighborhood_eq_codegree (by omega) (card_pair hne)]
  let S' : Finset (Option (Fin k × Fin 3)) :=
    ((Finset.univ : Finset (Fin 3)).erase jb).image fun j ↦ some (b, j)
  have hsub : S' ⊆ (constG2 k).neighborhood {none, some (b, jb)} := fun w hw ↦ by
    rcases mem_image.mp hw with ⟨j, hj, rfl⟩
    have hjb : j ≠ jb := (mem_erase.mp hj).1
    rw [mem_neighborhood_iff_insert (by omega) (card_pair hne)]
    refine ⟨by simp [hjb], mem_constG2_edges.mpr (Or.inl ⟨b,
      by rw [card_insert_of_notMem (by simp [hjb]), card_pair hne], fun v hv ↦ ?_⟩)⟩
    exact (mem_insert.mp hv).elim (fun h ↦ h ▸ Or.inr ⟨j, rfl⟩) fun h ↦
      (mem_insert.mp h).elim (fun h ↦ Or.inl h) fun h ↦ Or.inr ⟨jb, mem_singleton.mp h⟩
  calc 2 = (Finset.univ.erase jb).card := by
        rw [card_erase_of_mem (mem_univ jb), card_univ, Fintype.card_fin]
    _ = S'.card := (card_image_of_injective _ fun j₁ j₂ h ↦
          (Prod.ext_iff.mp (Option.some.inj h)).2).symm
    _ ≤ _ := card_le_card hsub

/-- For `k ≥ 4`, Construction 2 (`constG2 k`) has minimum codegree `2`. -/
theorem constG2_minCodegree {k : ℕ} (hk : 4 ≤ k) : (constG2 k).minCodegree = 2 := by
  have hcardV : 2 ≤ Fintype.card (Option (Fin k × Fin 3)) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hge : 2 ≤ (constG2 k).minCodegree := (le_minCodegree_iff hcardV).mpr fun S hS ↦ by
    rcases card_eq_two.mp hS with ⟨s, t, hst, rfl⟩
    rcases s with _ | ⟨a, ja⟩ <;> rcases t with _ | ⟨b, jb⟩
    · exact absurd rfl hst
    · exact constG2_codegree_none_some b jb
    · rw [Finset.pair_comm]; exact constG2_codegree_none_some a ja
    · rw [← (constG2 k).card_neighborhood_eq_codegree (by omega) (card_pair hst)]
      by_cases hab : a = b
      · subst hab
        have hjab : ja ≠ jb := fun h ↦ hst (by rw [h])
        obtain ⟨jc, hjc⟩ : (Finset.univ.erase ja |>.erase jb).Nonempty := by
          rw [← Finset.card_pos, card_erase_of_mem (mem_erase.mpr ⟨hjab.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ ja), card_univ, Fintype.card_fin]; norm_num
        have hcb : jc ≠ jb := (mem_erase.mp hjc).1
        have hca : jc ≠ ja := (mem_erase.mp (mem_erase.mp hjc).2).1
        have hblk {w : Option (Fin k × Fin 3)} (hw : w = none ∨ ∃ j : Fin 3, w = some (a, j))
            (h1 : w ≠ some (a, ja)) (h2 : w ≠ some (a, jb)) :
            w ∈ (constG2 k).neighborhood {some (a, ja), some (a, jb)} := by
          rw [mem_neighborhood_iff_insert (by omega) (card_pair hst)]
          refine ⟨by simp [h1, h2], mem_constG2_edges.mpr (Or.inl ⟨a,
            by rw [card_insert_of_notMem (by simp [h1, h2]), card_pair hst], fun v hv ↦ ?_⟩)⟩
          exact (mem_insert.mp hv).elim (fun h ↦ h ▸ hw) fun h ↦
            (mem_insert.mp h).elim (fun h ↦ h ▸ Or.inr ⟨ja, rfl⟩) fun h ↦
              Or.inr ⟨jb, mem_singleton.mp h⟩
        exact (card_pair (Option.some_ne_none _).symm).symm.trans_le (card_le_card fun w hw ↦ by
          rcases mem_insert.mp hw with rfl | hw
          · exact hblk (Or.inl rfl) (Option.some_ne_none _).symm (Option.some_ne_none _).symm
          · rw [mem_singleton.mp hw]
            exact hblk (Or.inr ⟨jc, rfl⟩) (by simp [hca]) (by simp [hcb]))
      · let S' : Finset (Option (Fin k × Fin 3)) :=
          ((Finset.univ : Finset (Fin k)).erase a |>.erase b).image fun c ↦ some (c, -(ja + jb))
        have hsub : S' ⊆ (constG2 k).neighborhood {some (a, ja), some (b, jb)} := fun w hw ↦ by
          rcases mem_image.mp hw with ⟨c, hc, rfl⟩
          have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
          rw [mem_neighborhood_iff_insert (by omega) (card_pair hst)]
          exact ⟨by simp [hca, hcb], mem_constG2_edges.mpr (Or.inr
            ⟨a, b, c, ja, jb, -(ja + jb), hab, hca.symm, hcb.symm,
              by simp [add_assoc], by ext z; simp; tauto⟩)⟩
        have hS'card : 2 ≤ S'.card := by
          rw [card_image_of_injective _ fun c₁ c₂ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1,
            card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩),
            card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega
        exact hS'card.trans (card_le_card hsub)
  have hle : (constG2 k).minCodegree ≤ 2 := by
    let t₀ : Option (Fin k × Fin 3) := some (⟨0, by omega⟩, 0)
    have hst₀ : (none : Option (Fin k × Fin 3)) ≠ t₀ := (Option.some_ne_none _).symm
    have hsub : (constG2 k).neighborhood {none, t₀} ⊆
        {some (⟨0, by omega⟩, 1), some (⟨0, by omega⟩, 2)} := fun w hw ↦ by
      rw [mem_neighborhood_iff_insert (by omega) (card_pair hst₀)] at hw
      have heq : insert w {none, t₀} = ({t₀, w, none} : Finset _) := by ext z; simp; tauto
      rcases constG2_type1_of_none (heq ▸ hw.2) with ⟨i, _, jw, ht, hwr⟩
      have hi : i = ⟨0, by omega⟩ := (congrArg Prod.fst (Option.some.inj ht)).symm
      have hw0 : some (i, jw) ≠ t₀ := fun h ↦ hw.1 (by rw [hwr, h]; simp)
      subst hi; rw [hwr]; fin_cases jw <;> simp_all [t₀]
    calc (constG2 k).minCodegree ≤ (constG2 k).codegree {none, t₀} :=
          (constG2 k).minCodegree_le_codegree (card_pair hst₀)
      _ = #((constG2 k).neighborhood {none, t₀}) :=
          ((constG2 k).card_neighborhood_eq_codegree (by omega) (card_pair hst₀)).symm
      _ ≤ ({some (⟨0, by omega⟩, 1), some (⟨0, by omega⟩, 2)} : Finset _).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  exact le_antisymm hle hge

private lemma fin3_four_distinct_false {k : ℕ} {i : Fin k} {j₁ j₂ j₃ j₄ : Fin 3}
    (h12 : (some (i, j₁) : Option (Fin k × Fin 3)) ≠ some (i, j₂))
    (h13 : (some (i, j₁) : Option (Fin k × Fin 3)) ≠ some (i, j₃))
    (h14 : (some (i, j₁) : Option (Fin k × Fin 3)) ≠ some (i, j₄))
    (h23 : (some (i, j₂) : Option (Fin k × Fin 3)) ≠ some (i, j₃))
    (h24 : (some (i, j₂) : Option (Fin k × Fin 3)) ≠ some (i, j₄))
    (h34 : (some (i, j₃) : Option (Fin k × Fin 3)) ≠ some (i, j₄)) : False := by
  have inj {a b : Fin 3} (h : (some (i, a) : Option (Fin k × Fin 3)) ≠ some (i, b)) : a ≠ b :=
    fun e ↦ h (by rw [e])
  have hne : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₄ ∧ j₃ ≠ j₄ :=
    ⟨inj h12, inj h13, inj h14, inj h23, inj h24, inj h34⟩
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> fin_cases j₄ <;> simp_all

/-- In Construction 2 (`constG2 k`), the central vertex `none` is not covered by any copy of
`genTriangle`. -/
theorem constG2_not_hasCoveringAt_none (k : ℕ) :
    ¬ HasCoveringAt genTriangle (constG2 k) none := by
  intro h
  simp only [hasCoveringAt_genTriangle_iff, hasGenTrianglePos1_def, hasGenTrianglePos2_def,
    hasGenTrianglePos3_def] at h
  rcases h with ⟨s, t, x, y, hnd, hsx, hsy, hxy⟩ | ⟨p, q, x, y, hnd, hpqx, hpq0, h0xy⟩
      | ⟨x, y, z, f, hnd, h0xy, h0xz, hyzf⟩
  · rcases nodup_five_iff.mp hnd with ⟨hns, hnt, _, _, hst, hsx', hsy', htx, hty, hxy'⟩
    rcases constG2_type1_of_none hxy with ⟨i, _, _, rfl, rfl⟩
    rcases s with _ | ⟨as, js⟩
    · exact hns rfl
    rcases t with _ | ⟨bt, jt⟩
    · exact hnt rfl
    rcases constG2_blocks_eq_or_sum_zero hst hsx' htx hsx with ⟨rfl, rfl⟩ | ⟨_, has_i, _, hsum1⟩
    · exact fin3_four_distinct_false hst hsx' hsy' htx hty hxy'
    · rcases constG2_blocks_eq_or_sum_zero hst hsy' hty hsy with ⟨_, rfl⟩ | ⟨_, _, _, hsum2⟩
      · exact has_i rfl
      · exact hxy' (congrArg (fun j ↦ some (i, j)) (add_left_cancel (hsum1.trans hsum2.symm)))
  · rcases nodup_five_iff.mp hnd with ⟨_, _, _, _, hpq, hpx, hpy, hqx, hqy, hxy'⟩
    rcases constG2_type1_of_none hpq0 with ⟨i₁, jp, jq, rfl, rfl⟩
    have h0xy' : ({x, y, none} : Finset _) ∈ (constG2 k).edges := by rwa [triple_rot2]
    rcases constG2_type1_of_none h0xy' with ⟨i₂, jx, jy, rfl, rfl⟩
    rcases constG2_blocks_eq_or_sum_zero hpq hpx hqx hpqx with ⟨_, rfl⟩ | ⟨hneq, _⟩
    · exact fin3_four_distinct_false hpq hpx hpy hqx hqy hxy'
    · exact hneq rfl
  · rcases nodup_five_iff.mp hnd with ⟨_, _, _, hnf, hxy', hxz', hxf, hyz, hyf, hzf⟩
    have h0xy' : ({x, y, none} : Finset _) ∈ (constG2 k).edges := by rwa [triple_rot2]
    have h0xz' : ({x, z, none} : Finset _) ∈ (constG2 k).edges := by rwa [triple_rot2]
    rcases constG2_type1_of_none h0xy' with ⟨i₁, jx, jy, rfl, rfl⟩
    rcases constG2_type1_of_none h0xz' with ⟨i₂, jx', jz, hx', rfl⟩
    have hii : i₁ = i₂ := (Prod.ext_iff.mp (Option.some.inj hx')).1; subst hii
    rcases f with _ | ⟨af, jf⟩
    · exact hnf rfl
    rcases constG2_blocks_eq_or_sum_zero hyz hyf hzf hyzf with ⟨_, rfl⟩ | ⟨hneq, _⟩
    · exact fin3_four_distinct_false hxy' hxz' hxf hyz hyf hzf
    · exact hneq rfl

/-- For `n ≥ 13` with `n - 1 ≡ 0 [MOD 3]`, `2 ≤ coveringCodegThreshold n genTriangle`. -/
theorem two_le_coveringCodegThreshold_genTriangle {n : ℕ} (hn : 13 ≤ n)
    (hmod : (n - 1) % 3 = 0) : 2 ≤ coveringCodegThreshold n genTriangle := by
  let k := (n - 1) / 3
  have hk : 4 ≤ k := by omega
  have hcard : Fintype.card (Option (Fin k × Fin 3)) = n := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hno : ¬ HasCovering genTriangle (constG2 k) := fun hc ↦
    constG2_not_hasCoveringAt_none k (hasCovering_iff.mp hc none)
  calc 2 = (constG2 k).minCodegree := (constG2_minCodegree hk).symm
    _ ≤ coveringCodegThreshold n genTriangle := minCodegree_le_coveringCodegThreshold hcard hno

end ConstG2

/-! ### 3. Construction 3 and Observation `nnn` -/

section ConstG3

private lemma constG3Part_zero_edge {n m₁ m₂ : ℕ} (hn : 0 < n) {x y : Fin n}
    (hx0 : x.1 ≠ 0) (hy0 : y.1 ≠ 0) (hxy : x ≠ y)
    (he : ({x, y, ⟨0, hn⟩} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges) :
    (1 ≤ x.1 ∧ x.1 ≤ m₁ ∧ m₁ < y.1 ∧ y.1 ≤ m₁ + m₂) ∨
      (m₁ < x.1 ∧ x.1 ≤ m₁ + m₂ ∧ 1 ≤ y.1 ∧ y.1 ≤ m₁) := by
  rcases mem_constG3Part_edges_iff.mp he with
      ⟨_, hallB⟩ | ⟨a₁, a₂, c, ha1l, ha1r, ha2l, ha2r, _, heq⟩
  · have := hallB ⟨0, hn⟩ (by simp); simp at this
  · have hc0 : (⟨0, hn⟩ : Fin n) = c := by
      have h0_in : (⟨0, hn⟩ : Fin n) ∈ ({a₁, a₂, c} : Finset (Fin n)) := by rw [← heq]; simp
      rcases (by simpa using h0_in : (⟨0, hn⟩ : Fin n) = a₁ ∨ _ = a₂ ∨ _ = c) with
        h0 | h0 | h0 <;> [exact absurd (congrArg Fin.val h0) (by dsimp; omega);
          exact absurd (congrArg Fin.val h0) (by dsimp; omega); exact h0]
    subst hc0
    have hsub := erase_mem_triple_eq (heq.trans (triple_rot2 a₁ a₂ ⟨0, hn⟩))
      (fun h ↦ hx0 (congrArg Fin.val h)) (fun h ↦ hy0 (congrArg Fin.val h))
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    have hm (w : Fin n) (hw : w ∈ ({x, y} : Finset (Fin n))) : w = a₁ ∨ w = a₂ := by
      rw [hsub] at hw; simpa using hw
    rcases hm x (by simp) with rfl | rfl <;> rcases hm y (by simp) with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨ha1l, ha1r, ha2l, ha2r⟩
    · exact Or.inr ⟨ha2l, ha2r, ha1l, ha1r⟩
    · exact absurd rfl hxy

private lemma constG3Part_A1_edge {n m₁ m₂ : ℕ} {x s t : Fin n}
    (hx1 : 1 ≤ x.1 ∧ x.1 ≤ m₁) (hs0 : s.1 ≠ 0) (ht0 : t.1 ≠ 0) (hst : s ≠ t)
    (hsx : s ≠ x) (htx : t ≠ x)
    (he : ({s, t, x} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges) :
    (m₁ < s.1 ∧ s.1 ≤ m₁ + m₂ ∧ m₁ + m₂ < t.1) ∨
      (m₁ + m₂ < s.1 ∧ m₁ < t.1 ∧ t.1 ≤ m₁ + m₂) := by
  rcases mem_constG3Part_edges_iff.mp he with
      ⟨_, hallB⟩ | ⟨a₁, a₂, c, _, _, ha2l, ha2r, hc0B, heq⟩
  · have := hallB x (by simp); omega
  · have hxa1 : x = a₁ := by
      have hx_in : x ∈ ({a₁, a₂, c} : Finset (Fin n)) := by rw [← heq]; simp
      rcases (by simpa using hx_in : x = a₁ ∨ x = a₂ ∨ x = c) with rfl | rfl | rfl <;>
        [rfl; omega; rcases hc0B with h | h <;> omega]
    subst hxa1
    have hsub := erase_mem_triple_eq heq hsx htx (fun h ↦ by subst h; omega)
      (fun h ↦ by subst h; rcases hc0B with h | h <;> omega)
    have hm (w : Fin n) (hw : w ∈ ({s, t} : Finset (Fin n))) : w = a₂ ∨ w = c := by
      rw [hsub] at hw; simpa using hw
    rcases hm s (by simp) with rfl | rfl <;> rcases hm t (by simp) with rfl | rfl
    · exact absurd rfl hst
    · exact Or.inl ⟨ha2l, ha2r, hc0B.resolve_left ht0⟩
    · exact Or.inr ⟨hc0B.resolve_left hs0, ha2l, ha2r⟩
    · exact absurd rfl hst

private lemma constG3Part_A2_edge {n m₁ m₂ : ℕ} {y s t : Fin n}
    (hy2 : m₁ < y.1 ∧ y.1 ≤ m₁ + m₂) (hs0 : s.1 ≠ 0) (ht0 : t.1 ≠ 0) (hst : s ≠ t)
    (hsy : s ≠ y) (hty : t ≠ y)
    (he : ({s, t, y} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges) :
    (1 ≤ s.1 ∧ s.1 ≤ m₁ ∧ m₁ + m₂ < t.1) ∨
      (m₁ + m₂ < s.1 ∧ 1 ≤ t.1 ∧ t.1 ≤ m₁) := by
  rcases mem_constG3Part_edges_iff.mp he with
      ⟨_, hallB⟩ | ⟨a₁, a₂, c, ha1l, ha1r, _, _, hc0B, heq⟩
  · have := hallB y (by simp); omega
  · have hya2 : y = a₂ := by
      have hy_in : y ∈ ({a₁, a₂, c} : Finset (Fin n)) := by rw [← heq]; simp
      rcases (by simpa using hy_in : y = a₁ ∨ y = a₂ ∨ y = c) with rfl | rfl | rfl <;>
        [omega; rfl; rcases hc0B with h | h <;> omega]
    subst hya2
    have hsub := erase_mem_triple_eq (heq.trans (insert_comm a₁ y {c})) hsy hty
      (fun h ↦ by subst h; omega) (fun h ↦ by subst h; rcases hc0B with h | h <;> omega)
    have hm (w : Fin n) (hw : w ∈ ({s, t} : Finset (Fin n))) : w = a₁ ∨ w = c := by
      rw [hsub] at hw; simpa using hw
    rcases hm s (by simp) with rfl | rfl <;> rcases hm t (by simp) with rfl | rfl
    · exact absurd rfl hst
    · exact Or.inl ⟨ha1l, ha1r, hc0B.resolve_left ht0⟩
    · exact Or.inr ⟨hc0B.resolve_left hs0, ha1l, ha1r⟩
    · exact absurd rfl hst

private lemma constG3Part_no_two_in_part {n m₁ m₂ : ℕ} {y z f : Fin n}
    (hy0 : y.1 ≠ 0) (hz0 : z.1 ≠ 0) (hyz : y ≠ z)
    (hdiff : ¬ (1 ≤ y.1 ∧ y.1 ≤ m₁ ∧ m₁ < z.1 ∧ z.1 ≤ m₁ + m₂))
    (hdiff' : ¬ (1 ≤ z.1 ∧ z.1 ≤ m₁ ∧ m₁ < y.1 ∧ y.1 ≤ m₁ + m₂))
    (hy_notB : ¬ m₁ + m₂ < y.1) (hz_notB : ¬ m₁ + m₂ < z.1)
    (he : ({y, z, f} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges) : False := by
  rcases mem_constG3Part_edges_iff.mp he with
      ⟨_, hallB⟩ | ⟨a₁, a₂, c, h1l, h1r, h2l, h2r, hc0B, heq⟩
  · exact hy_notB (hallB y (by simp))
  · have hnc {v : Fin n} (hv0 : v.1 ≠ 0) (hvB : ¬ m₁ + m₂ < v.1) : v ≠ c := fun h ↦ by
      subst h; rcases hc0B with hc | hc <;> [exact hv0 hc; exact hvB hc]
    have hm (w : Fin n) (hw : w ∈ ({y, z, f} : Finset (Fin n))) : w = a₁ ∨ w = a₂ ∨ w = c := by
      rw [heq] at hw; simpa using hw
    rcases hm y (by simp) with rfl | rfl | hyc' <;> rcases hm z (by simp) with rfl | rfl | hzc'
    · exact hyz rfl
    · exact hdiff ⟨h1l, h1r, h2l, h2r⟩
    · exact hnc hz0 hz_notB hzc'
    · exact hdiff' ⟨h1l, h1r, h2l, h2r⟩
    · exact hyz rfl
    · exact hnc hz0 hz_notB hzc'
    all_goals exact hnc hy0 hy_notB hyc'

/-- In Construction 3 (`constG3Part n m₁ m₂`), the distinguished vertex `0` is not covered by
any copy of `genTriangle`. -/
theorem constG3Part_not_hasCoveringAt_zero {n : ℕ} (hn : 0 < n) (m₁ m₂ : ℕ) :
    ¬ HasCoveringAt genTriangle (constG3Part n m₁ m₂) ⟨0, hn⟩ := by
  intro h
  have hne0 {a : Fin n} (ha : (⟨0, hn⟩ : Fin n) ≠ a) : a.1 ≠ 0 := fun e ↦ ha (Fin.ext e.symm)
  simp only [hasCoveringAt_genTriangle_iff, hasGenTrianglePos1_def, hasGenTrianglePos2_def,
    hasGenTrianglePos3_def] at h
  rcases h with ⟨s, t, x, y, hnd, hsx, hsy, hxy⟩ | ⟨p, q, x, y, hnd, hpqx, hpq0, h0xy⟩
      | ⟨x, y, z, f, hnd, h0xy, h0xz, hyzf⟩
  · rcases nodup_five_iff.mp hnd with ⟨h0s, h0t, h0x, h0y, hst, hsx', hsy', htx, hty, hxy'⟩
    have hT1 {u₁ u₂ : Fin n} (hu1 : 1 ≤ u₁.1 ∧ u₁.1 ≤ m₁) (hu2 : m₁ < u₂.1 ∧ u₂.1 ≤ m₁ + m₂)
        (h1 : ({s, t, u₁} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges)
        (h2 : ({s, t, u₂} : Finset (Fin n)) ∈ (constG3Part n m₁ m₂).edges)
        (hs1 : s ≠ u₁) (ht1 : t ≠ u₁) (hs2 : s ≠ u₂) (ht2 : t ≠ u₂) : False := by
      rcases constG3Part_A1_edge hu1 (hne0 h0s) (hne0 h0t) hst hs1 ht1 h1 with h | h <;>
        rcases constG3Part_A2_edge hu2 (hne0 h0s) (hne0 h0t) hst hs2 ht2 h2 with h' | h' <;> omega
    rcases constG3Part_zero_edge hn (hne0 h0x) (hne0 h0y) hxy' hxy with h | h
    · exact hT1 ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ hsx hsy hsx' htx hsy' hty
    · exact hT1 ⟨h.2.2.1, h.2.2.2⟩ ⟨h.1, h.2.1⟩ hsy hsx hsy' hty hsx' htx
  · rcases nodup_five_iff.mp hnd with ⟨h0p, h0q, h0x, h0y, hpq, hpx, _, hqx, _, hxy'⟩
    have hpq_le : p.1 ≤ m₁ + m₂ ∧ q.1 ≤ m₁ + m₂ := by
      rcases constG3Part_zero_edge hn (hne0 h0p) (hne0 h0q) hpq hpq0 with h | h <;> omega
    rcases constG3Part_zero_edge hn (hne0 h0x) (hne0 h0y) hxy'
        (by rwa [triple_rot2]) with h | h <;>
      [rcases constG3Part_A1_edge ⟨h.1, h.2.1⟩ (hne0 h0p) (hne0 h0q) hpq hpx hqx hpqx with
          h' | h';
       rcases constG3Part_A2_edge ⟨h.1, h.2.1⟩ (hne0 h0p) (hne0 h0q) hpq hpx hqx hpqx with
          h' | h'] <;> omega
  · rcases nodup_five_iff.mp hnd with ⟨h0x, h0y, h0z, _, hxy', hxz', _, hyz, _, _⟩
    have hxyB := constG3Part_zero_edge hn (hne0 h0x) (hne0 h0y) hxy' (by rwa [triple_rot2])
    have hxzB := constG3Part_zero_edge hn (hne0 h0x) (hne0 h0z) hxz' (by rwa [triple_rot2])
    exact constG3Part_no_two_in_part (hne0 h0y) (hne0 h0z) hyz
      (by rcases hxyB with h | h <;> rcases hxzB with h' | h' <;> omega)
      (by rcases hxyB with h | h <;> rcases hxzB with h' | h' <;> omega)
      (by rcases hxyB with h | h <;> omega) (by rcases hxzB with h | h <;> omega) hyzf

private lemma card_prod_le_degree_of_disjoint {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hv1 : v ∉ S₁) (hv2 : v ∉ S₂)
    (hedge : ∀ a ∈ S₁, ∀ b ∈ S₂, ({a, b, v} : Finset V) ∈ H.edges) :
    S₁.card * S₂.card ≤ H.degree v := by
  rw [degree_def, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ ({p.1, p.2, v} : Finset V)) ?_ ?_
  · rintro ⟨a, b⟩ hp; rcases mem_product.mp hp with ⟨ha, hb⟩
    exact mem_coe.mpr (mem_incEdges_iff.mpr ⟨hedge a ha b hb, by simp⟩)
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    dsimp only at hEq
    rcases mem_product.mp (mem_coe.mp hp₁) with ⟨ha₁, hb₁⟩
    rcases mem_product.mp (mem_coe.mp hp₂) with ⟨ha₂, hb₂⟩
    have ha_in : a₁ ∈ ({a₂, b₂, v} : Finset V) := by rw [← hEq]; simp
    have hb_in : b₁ ∈ ({a₂, b₂, v} : Finset V) := by rw [← hEq]; simp
    simp only [mem_insert, mem_singleton] at ha_in hb_in
    refine Prod.ext ?_ ?_
    · rcases ha_in with rfl | rfl | rfl <;>
        [rfl; exact absurd hb₂ (disjoint_left.mp hdisj ha₁); exact absurd ha₁ hv1]
    · rcases hb_in with rfl | rfl | rfl <;>
        [exact absurd ha₂ (disjoint_right.mp hdisj hb₁); rfl; exact absurd hb₁ hv2]

/-- Minimum degree lower bound for `constG3Part n m₁ m₂`:
`min (m₁ * m₂) (min (m₂ * (1 + b)) (m₁ * (1 + b))) ≤ (constG3Part n m₁ m₂).minDegree`
where `b = n - 1 - m₁ - m₂` and `1 + m₁ + m₂ ≤ n`. -/
theorem constG3Part_minDegree_ge {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℕ} (hle : 1 + m₁ + m₂ ≤ n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    min (m₁ * m₂) (min (m₂ * (1 + (n - 1 - m₁ - m₂))) (m₁ * (1 + (n - 1 - m₁ - m₂)))) ≤
      (constG3Part n m₁ m₂).minDegree := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let emb1 : Fin m₁ ↪ Fin n := ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  let emb2 : Fin m₂ ↪ Fin n := ⟨fun i ↦ ⟨m₁ + 1 + i.1, by omega⟩, fun a b h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  let A1 := (Finset.univ : Finset (Fin m₁)).map emb1
  let A2 := (Finset.univ : Finset (Fin m₂)).map emb2
  let C0B := Finset.univ \ (A1 ∪ A2)
  have hval1 (i : Fin m₁) : (emb1 i).1 = i.1 + 1 := rfl
  have hval2 (i : Fin m₂) : (emb2 i).1 = m₁ + 1 + i.1 := rfl
  have hA1 : A1.card = m₁ := by rw [card_map, card_univ, Fintype.card_fin]
  have hA2 : A2.card = m₂ := by rw [card_map, card_univ, Fintype.card_fin]
  have h1m : ∀ v ∈ A1, 1 ≤ v.1 ∧ v.1 ≤ m₁ := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨i, _, rfl⟩; rw [hval1]; exact ⟨by omega, by have := i.isLt; omega⟩
  have h2m : ∀ v ∈ A2, m₁ < v.1 ∧ v.1 ≤ m₁ + m₂ := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨i, _, rfl⟩; rw [hval2]; exact ⟨by omega, by have := i.isLt; omega⟩
  have hdisj12 : Disjoint A1 A2 := disjoint_left.mpr fun v h1 h2 ↦
    by have := h1m v h1; have := h2m v h2; omega
  have hC0B : C0B.card = 1 + (n - 1 - m₁ - m₂) := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hdisj12,
      card_univ, Fintype.card_fin, hA1, hA2]; omega
  have h0m : ∀ v ∈ C0B, v.1 = 0 ∨ m₁ + m₂ < v.1 := fun v hv ↦ by
    have hna := (mem_sdiff.mp hv).2; by_contra!
    rcases (by omega : (1 ≤ v.1 ∧ v.1 ≤ m₁) ∨ (m₁ < v.1 ∧ v.1 ≤ m₁ + m₂)) with h | h
    · exact hna (mem_union_left _ (mem_map.mpr
        ⟨⟨v.1 - 1, by omega⟩, mem_univ _, Fin.ext (by rw [hval1]; dsimp; omega)⟩))
    · exact hna (mem_union_right _ (mem_map.mpr
        ⟨⟨v.1 - (m₁ + 1), by omega⟩, mem_univ _, Fin.ext (by rw [hval2]; dsimp; omega)⟩))
  refine le_minDegree_of_forall_le_degree fun v ↦ ?_
  by_cases hv0 : v.1 = 0 ∨ m₁ + m₂ < v.1
  · have h := card_prod_le_degree_of_disjoint hdisj12 (fun h ↦ by have := h1m v h; omega)
      (fun h ↦ by have := h2m v h; omega) fun a ha b hb ↦ mem_constG3Part_edges_iff.mpr
      (Or.inr ⟨a, b, v, (h1m a ha).1, (h1m a ha).2, (h2m b hb).1, (h2m b hb).2, hv0, rfl⟩)
    rw [hA1, hA2] at h; exact (min_le_left _ _).trans h
  by_cases hv1 : 1 ≤ v.1 ∧ v.1 ≤ m₁
  · have h := card_prod_le_degree_of_disjoint
      (disjoint_sdiff_self_right.mono_left subset_union_right)
      (fun h ↦ by have := h2m v h; omega) (fun h ↦ hv0 (h0m v h)) fun b hb c hc ↦
        mem_constG3Part_edges_iff.mpr (Or.inr ⟨v, b, c, hv1.1, hv1.2, (h2m b hb).1,
          (h2m b hb).2, h0m c hc, by ext z; simp; tauto⟩)
    rw [hA2, hC0B] at h; exact (min_le_right _ _).trans ((min_le_left _ _).trans h)
  have hv2 : m₁ < v.1 ∧ v.1 ≤ m₁ + m₂ := by omega
  have h := card_prod_le_degree_of_disjoint
    (disjoint_sdiff_self_right.mono_left subset_union_left)
    (fun h ↦ by have := h1m v h; omega) (fun h ↦ hv0 (h0m v h)) fun a ha c hc ↦
      mem_constG3Part_edges_iff.mpr (Or.inr ⟨a, v, c, (h1m a ha).1, (h1m a ha).2,
        hv2.1, hv2.2, h0m c hc, by ext z; simp; tauto⟩)
  rw [hA1, hC0B] at h; exact (min_le_right _ _).trans ((min_le_right _ _).trans h)

/-- When `3 ∣ n` and `n ≥ 5`, Construction 3 (`constG3 n`) has minimum degree at least `n² / 9`.
-/
theorem constG3_minDegree_ge_div_of_dvd {n : ℕ} (hn : 5 ≤ n) (hdvd : 3 ∣ n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (n : ℝ) ^ 2 / 9 ≤ ((constG3 n).minDegree : ℝ) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rcases hdvd with ⟨q, rfl⟩
  have hq2 : q ^ 2 ≤ (constG3Part (3 * q) q q).minDegree := by
    simpa [show 1 + (3 * q - 1 - q - q) = q by omega, sq] using
      constG3Part_minDegree_ge (by omega : 0 < 3 * q) (m₁ := q) (m₂ := q) (by omega)
  have hcast : ((q ^ 2 : ℕ) : ℝ) ≤ ((constG3 (3 * q)).minDegree : ℝ) := by
    exact_mod_cast (show q ^ 2 ≤
        (constG3Part (3 * q) ((3 * q + 2) / 3) ((3 * q + 2) / 3)).minDegree from by
      rw [show (3 * q + 2) / 3 = q by omega]; exact hq2)
  linarith [show ((3 * q : ℕ) : ℝ) ^ 2 / 9 = ((q ^ 2 : ℕ) : ℝ) by push_cast; ring]

/-- For all `n ≥ 5`, the balanced repair `constG3Balanced n` has minimum degree at least
`(n / 3) ^ 2`. -/
theorem constG3Balanced_minDegree_ge {n : ℕ} (hn : 5 ≤ n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (n / 3) ^ 2 ≤ (constG3Balanced n).minDegree := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h1 : n / 3 ≤ (n + 1) / 3 := by omega
  have h2 : n / 3 ≤ 1 + (n - 1 - n / 3 - (n + 1) / 3) := by omega
  rw [sq]
  exact (le_min (Nat.mul_le_mul_left _ h1) (le_min (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul_left _ h2))).trans
      (constG3Part_minDegree_ge (by omega : 0 < n) (m₁ := n / 3) (m₂ := (n + 1) / 3) (by omega))

/-- For all `n ≥ 5`, `(n / 3) ^ 2 ≤ coveringDegThreshold n genTriangle`. -/
theorem div_sq_le_coveringDegThreshold_genTriangle {n : ℕ} (hn : 5 ≤ n) :
    (n / 3) ^ 2 ≤ coveringDegThreshold n genTriangle := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact (constG3Balanced_minDegree_ge hn).trans (minDegree_le_coveringDegThreshold
    (Fintype.card_fin n) fun hc ↦ constG3Part_not_hasCoveringAt_zero (by omega)
      (n / 3) ((n + 1) / 3) (hasCovering_iff.mp hc ⟨0, by omega⟩))

/-- When `3 ∣ n` and `n ≥ 5`, `(n : ℝ) ^ 2 / 9 ≤ (coveringDegThreshold n genTriangle : ℝ)`. -/
theorem sq_div_nine_le_coveringDegThreshold_genTriangle_of_dvd {n : ℕ} (hn : 5 ≤ n)
    (hdvd : 3 ∣ n) : (n : ℝ) ^ 2 / 9 ≤ (coveringDegThreshold n genTriangle : ℝ) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hle : ((constG3 n).minDegree : ℝ) ≤ (coveringDegThreshold n genTriangle : ℝ) := by
    exact_mod_cast minDegree_le_coveringDegThreshold (Fintype.card_fin n) fun hc ↦
      constG3Part_not_hasCoveringAt_zero (by omega) ((n + 2) / 3) ((n + 2) / 3)
        (hasCovering_iff.mp hc ⟨0, by omega⟩)
  exact (constG3_minDegree_ge_div_of_dvd hn hdvd).trans hle

end ConstG3

/-! ### 4. Restricted Link-Graph Bridge and Codegree Threshold `c_2(n, T)` (`ttt2`) -/

section RestrictedLinkAndCodegree

private def restrictedLink {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (S : Finset (Fin n))
    (w : Fin n) : SimpleGraph {z : Fin n // z ∉ S} where
  Adj a b := a ≠ b ∧ ({w, a.1, b.1} : Finset (Fin n)) ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by convert h.2 using 1; ext z; simp; tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma restrictedLink_adj_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {S : Finset (Fin n)} {w : Fin n} {a b : {z : Fin n // z ∉ S}} :
    (restrictedLink H S w).Adj a b ↔ a ≠ b ∧ ({w, a.1, b.1} : Finset (Fin n)) ∈ H.edges := Iff.rfl

private instance instDecidableRestrictedLinkAdj {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (S : Finset (Fin n)) (w : Fin n) : DecidableRel (restrictedLink H S w).Adj :=
  fun _ _ ↦ decidable_of_iff' _ restrictedLink_adj_iff

private lemma pos1_of_restrictedLink_inter {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {S : Finset (Fin n)} {u w₁ w₂ : Fin n} (huS : u ∈ S) (hw₁S : w₁ ∈ S) (hw₂S : w₂ ∈ S)
    (huw₁ : u ≠ w₁) (huw₂ : u ≠ w₂) (hw₁₂ : w₁ ≠ w₂)
    (hu12 : ({u, w₁, w₂} : Finset (Fin n)) ∈ H.edges)
    {e : Sym2 {z : Fin n // z ∉ S}}
    (he : e ∈ (restrictedLink H S w₁).edgeFinset ∩ (restrictedLink H S w₂).edgeFinset) :
    HasGenTrianglePos1 H u := by
  induction e using Sym2.ind with | _ a b =>
  rcases mem_inter.mp he with ⟨he1, he2⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, restrictedLink_adj_iff] at he1 he2
  have hne {v z : Fin n} (hv : v ∉ S) (hz : z ∈ S) : v ≠ z := fun h ↦ hv (h ▸ hz)
  refine (hasGenTrianglePos1_def H u).mpr ⟨a.1, b.1, w₁, w₂,
    nodup_five (hne a.2 huS).symm (hne b.2 huS).symm huw₁ huw₂ (fun h ↦ he1.1 (Subtype.ext h))
      (hne a.2 hw₁S) (hne a.2 hw₂S) (hne b.2 hw₁S) (hne b.2 hw₂S) hw₁₂,
    by convert he1.2 using 1; ext z; simp; tauto,
    by convert he2.2 using 1; ext z; simp; tauto,
    by convert hu12 using 1; ext z; simp; tauto⟩

private lemma pos2_of_restrictedLink_inter {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {S : Finset (Fin n)} {u x y : Fin n} (huS : u ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (huxy : ({u, x, y} : Finset (Fin n)) ∈ H.edges)
    {e : Sym2 {z : Fin n // z ∉ S}}
    (he : e ∈ (restrictedLink H S x).edgeFinset ∩ (restrictedLink H S u).edgeFinset) :
    HasGenTrianglePos2 H u := by
  induction e using Sym2.ind with | _ a b =>
  rcases mem_inter.mp he with ⟨hex, heu⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, restrictedLink_adj_iff] at hex heu
  have hne {v z : Fin n} (hv : v ∉ S) (hz : z ∈ S) : v ≠ z := fun h ↦ hv (h ▸ hz)
  refine (hasGenTrianglePos2_def H u).mpr ⟨a.1, b.1, x, y,
    nodup_five (hne a.2 huS).symm (hne b.2 huS).symm hux huy (fun h ↦ hex.1 (Subtype.ext h))
      (hne a.2 hxS) (hne a.2 hyS) (hne b.2 hxS) (hne b.2 hyS) hxy,
    by convert hex.2 using 1; ext z; simp; tauto,
    by convert heu.2 using 1; ext z; simp; tauto, huxy⟩

private lemma card_two_restrictedLink_le_top {V' : Type*} [Fintype V'] [DecidableEq V']
    {G₁ G₂ : SimpleGraph V'} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : ¬ (G₁.edgeFinset ∩ G₂.edgeFinset).Nonempty) :
    #G₁.edgeFinset + #G₂.edgeFinset ≤ #(⊤ : SimpleGraph V').edgeFinset := by
  rw [← card_union_of_disjoint
    (disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisj))]
  refine card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  rcases mem_union.mp he with h | h <;> exact (SimpleGraph.mem_edgeFinset.mp h).ne

private lemma card_three_restrictedLink_le_top {V' : Type*} [Fintype V'] [DecidableEq V']
    {G₁ G₂ G₃ : SimpleGraph V'} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₃.Adj]
    (h12 : ¬ (G₁.edgeFinset ∩ G₂.edgeFinset).Nonempty)
    (h13 : ¬ (G₁.edgeFinset ∩ G₃.edgeFinset).Nonempty)
    (h23 : ¬ (G₂.edgeFinset ∩ G₃.edgeFinset).Nonempty) :
    #G₁.edgeFinset + #G₂.edgeFinset + #G₃.edgeFinset ≤ #(⊤ : SimpleGraph V').edgeFinset := by
  have hd {A B : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel B.Adj]
      (h : ¬ (A.edgeFinset ∩ B.edgeFinset).Nonempty) : Disjoint A.edgeFinset B.edgeFinset :=
    disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
  rw [← card_union_of_disjoint (hd h12),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd h13, hd h23⟩)]
  refine card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    at he ⊢
  rcases he with (h | h) | h <;> exact h.ne

/-- For `5 ≤ n ≤ 10`, `coveringCodegThreshold n genTriangle ≤ 1`. -/
theorem coveringCodegThreshold_genTriangle_le_one_of_le_ten {n : ℕ} (hn5 : 5 ≤ n) (hn10 : n ≤ 10) :
    coveringCodegThreshold n genTriangle ≤ 1 := by
  refine coveringCodegThreshold_le_of_forall fun H hmin ↦ ?_
  have hmin2 : 2 ≤ H.minCodegree := by omega
  by_contra hnocov; rw [hasCovering_iff] at hnocov; push Not at hnocov
  rcases hnocov with ⟨u, hno⟩
  obtain ⟨y, hyu⟩ : ∃ y : Fin n, y ≠ u :=
    ⟨⟨if u.1 = 0 then 1 else 0, by split_ifs <;> omega⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩
  obtain ⟨p, q, hpq, hpu, hpy, hqu, hqy, _, _, hK4⟩ :=
    exists_k4_of_minCodegree_ge_two hmin2 hyu hno
  let Q : Finset (Fin n) := {u, y, p, q}
  have hQcard : Q.card = 4 := by
    rw [card_insert_of_notMem (by simp [hyu.symm, hpu.symm, hqu.symm]),
      card_insert_of_notMem (by simp [hpy.symm, hqy.symm]), card_pair hpq]
  let V' := {v : Fin n // v ∉ Q}
  have hcardV' : Fintype.card V' = n - 4 := by
    rw [Fintype.card_subtype, show (Finset.univ : Finset (Fin n)).filter (· ∉ Q) =
      Finset.univ \ Q from by ext v; simp, card_sdiff_of_subset (subset_univ Q),
      card_univ, Fintype.card_fin, hQcard]
  have hGw_edges : ∀ w ∈ Q, n - 4 ≤ #(restrictedLink H Q w).edgeFinset := fun w hwQ ↦ by
    have hdeg : ∀ v : V', 2 ≤ (restrictedLink H Q w).degree v := fun v ↦ by
      have hvw : v.1 ≠ w := fun h ↦ v.2 (h ▸ hwQ)
      have hsub : H.neighborhood {w, v.1} ⊆
          ((restrictedLink H Q w).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro z hz
        have hm := (mem_neighborhood_iff_insert (by omega) (card_pair hvw.symm)).mp hz
        have hzw : z ≠ w := fun e ↦ hm.1 (mem_insert.mpr (Or.inl e))
        have hzv : z ≠ v.1 := fun e ↦ hm.1 (mem_insert_of_mem (mem_singleton.mpr e))
        have hzQ : z ∉ Q := fun hzQ_mem ↦ v.2 (k4_neighborhood_subset hno (by simp [Q]) hQcard hK4
          hwQ hzQ_mem hzw.symm ((mem_neighborhood_iff_insert (by omega) (card_pair hzw.symm)).mpr
            ⟨fun h ↦ v.2 (by rcases mem_insert.mp h with rfl | h; exacts
              [hwQ, (mem_singleton.mp h) ▸ hzQ_mem]), by convert hm.2 using 1; ext t; simp; tauto⟩))
        refine mem_map.mpr ⟨⟨z, hzQ⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset, restrictedLink_adj_iff]
        exact ⟨fun h ↦ hzv (congrArg Subtype.val h).symm,
          by convert hm.2 using 1; ext t; simp; tauto⟩
      have hle := ((by
        rw [card_neighborhood_eq_codegree (by omega) (card_pair hvw.symm)]
        exact hmin2.trans (H.minCodegree_le_codegree (card_pair hvw.symm)) :
        2 ≤ #(H.neighborhood {w, v.1}))).trans (card_le_card hsub)
      rwa [card_map, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hsum := (restrictedLink H Q w).sum_degrees_eq_twice_card_edges
    have hge_sum : 2 * (n - 4) ≤ ∑ v : V', (restrictedLink H Q w).degree v := by
      calc 2 * (n - 4) = ∑ _v : V', 2 := by
            rw [sum_const, card_univ, hcardV', smul_eq_mul, mul_comm]
        _ ≤ ∑ v : V', (restrictedLink H Q w).degree v := sum_le_sum fun v _ ↦ hdeg v
    rw [hsum] at hge_sum; omega
  have hEy := hGw_edges y (by simp [Q])
  have hEp := hGw_edges p (by simp [Q])
  have hEq := hGw_edges q (by simp [Q])
  have hit {a b : Fin n} (ha : a ∈ Q) (hb : b ∈ Q) (hau : a ≠ u) (hbu : b ≠ u) (hab : a ≠ b)
      (h : ((restrictedLink H Q a).edgeFinset ∩ (restrictedLink H Q b).edgeFinset).Nonempty) :
      False := by
    rcases h with ⟨e, he⟩
    exact hno (hasCoveringAt_genTriangle_iff.mpr (Or.inl (pos1_of_restrictedLink_inter
      (by simp [Q]) ha hb hau.symm hbu.symm hab (hK4 _ (mem_powersetCard.mpr
        ⟨insert_subset (by simp) (insert_subset ha (singleton_subset_iff.mpr hb)),
          by rw [card_insert_of_notMem (by simp [hau.symm, hbu.symm]), card_pair hab]⟩)) he)))
  by_cases hyp : ((restrictedLink H Q y).edgeFinset ∩ (restrictedLink H Q p).edgeFinset).Nonempty
  · exact hit (by simp [Q]) (by simp [Q]) hyu hpu hpy.symm hyp
  by_cases hyq : ((restrictedLink H Q y).edgeFinset ∩ (restrictedLink H Q q).edgeFinset).Nonempty
  · exact hit (by simp [Q]) (by simp [Q]) hyu hqu hqy.symm hyq
  by_cases hpq' : ((restrictedLink H Q p).edgeFinset ∩ (restrictedLink H Q q).edgeFinset).Nonempty
  · exact hit (by simp [Q]) (by simp [Q]) hpu hqu hpq hpq'
  have hle := card_three_restrictedLink_le_top hyp hyq hpq'
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardV'] at hle
  have h2c : 2 * (n - 4).choose 2 = (n - 4) * (n - 5) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 4)).two_dvd,
      show n - 4 - 1 = n - 5 by omega]
  have hlt := Nat.mul_lt_mul_of_pos_left (by omega : n - 5 < 6) (by omega : 0 < n - 4)
  omega

/-- For `5 ≤ n ≤ 10`, `coveringCodegThreshold n genTriangle = 1`. -/
theorem coveringCodegThreshold_genTriangle_eq_one_of_le_ten {n : ℕ} (hn5 : 5 ≤ n) (hn10 : n ≤ 10) :
    coveringCodegThreshold n genTriangle = 1 :=
  le_antisymm (coveringCodegThreshold_genTriangle_le_one_of_le_ten hn5 hn10)
    (one_le_coveringCodegThreshold_genTriangle (by omega))

/-- For `n ≥ 11`, `coveringCodegThreshold n genTriangle ≤ 2`. -/
theorem coveringCodegThreshold_genTriangle_le_two {n : ℕ} (hn : 11 ≤ n) :
    coveringCodegThreshold n genTriangle ≤ 2 := by
  refine coveringCodegThreshold_le_of_forall fun H hmin ↦ ?_
  have hmin3 : 3 ≤ H.minCodegree := by omega
  by_contra hnocov; rw [hasCovering_iff] at hnocov; push Not at hnocov
  rcases hnocov with ⟨u, hno⟩
  obtain ⟨y, hyu⟩ : ∃ y : Fin n, y ≠ u :=
    ⟨⟨if u.1 = 0 then 1 else 0, by split_ifs <;> omega⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩
  have hc1 : 1 < #(H.neighborhood {u, y}) := by
    rw [card_neighborhood_eq_codegree (by omega) (card_pair hyu.symm)]
    exact Nat.lt_of_lt_of_le (by decide)
      (hmin3.trans (H.minCodegree_le_codegree (card_pair hyu.symm)))
  rcases Finset.one_lt_card.mp hc1 with ⟨p, hp, q, hq, hpq⟩
  have hpm := (mem_neighborhood_iff_insert (by omega) (card_pair hyu.symm)).mp hp
  have hqm := (mem_neighborhood_iff_insert (by omega) (card_pair hyu.symm)).mp hq
  simp only [mem_insert, mem_singleton, not_or] at hpm hqm
  have hc2 : ({u, y} : Finset (Fin n)).card < #(H.neighborhood {p, q}) := by
    rw [card_pair hyu.symm, card_neighborhood_eq_codegree (by omega) (card_pair hpq)]
    exact lt_of_lt_of_le (by omega) (hmin3.trans (H.minCodegree_le_codegree (card_pair hpq)))
  rcases exists_mem_notMem_of_card_lt hc2 with ⟨o, ho, houy⟩
  have hom := (mem_neighborhood_iff_insert (by omega) (card_pair hpq)).mp ho
  simp only [mem_insert, mem_singleton, not_or] at houy hom
  have hnd := nodup_five hyu.symm (Ne.symm hpm.1.1) (Ne.symm hqm.1.1) (Ne.symm houy.1)
    (Ne.symm hpm.1.2) (Ne.symm hqm.1.2) (Ne.symm houy.2) hpq (Ne.symm hom.1.1) (Ne.symm hom.1.2)
  exact hno (hasCoveringAt_genTriangle_iff.mpr (Or.inr (Or.inr ((hasGenTrianglePos3_def H u).mpr
    ⟨y, p, q, o, hnd, by rw [triple_rot2]; exact hpm.2, by rw [triple_rot2]; exact hqm.2,
      by rw [triple_rot2]; exact hom.2⟩))))

/-- For any `n` with `n - 1 ≢ 0 [MOD 3]` (in particular `n ≥ 11` with `n - 1 ≡ 1, 2 [MOD 3]`),
`coveringCodegThreshold n genTriangle ≤ 1`. -/
theorem coveringCodegThreshold_genTriangle_le_one_of_mod_ne_zero {n : ℕ}
    (hmod : (n - 1) % 3 ≠ 0) : coveringCodegThreshold n genTriangle ≤ 1 := by
  classical
  refine coveringCodegThreshold_le_of_forall fun H hmin ↦ ?_
  have hmin2 : 2 ≤ H.minCodegree := by omega
  by_contra hnocov; rw [hasCovering_iff] at hnocov; push Not at hnocov
  rcases hnocov with ⟨u, hno⟩
  let Good (S : Finset (Fin n)) : Prop :=
    S ⊆ Finset.univ.erase u ∧ 3 ∣ S.card ∧
      ∀ x ∈ S, ∃ T ⊆ S, x ∈ T ∧ T.card = 3 ∧ ∀ e ∈ (insert u T).powersetCard 3, e ∈ H.edges
  let goodSets : Finset (Finset (Fin n)) := Finset.univ.filter Good
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image goodSets Finset.card
    ⟨∅, mem_filter.mpr
      ⟨mem_univ _, empty_subset _, dvd_zero 3, fun _ hx ↦ absurd hx (notMem_empty _)⟩⟩
  rcases (mem_filter.mp hSmem).2 with ⟨hSsub, hSdvd, hScover⟩
  have hne : S ≠ Finset.univ.erase u := by
    rintro rfl; rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hSdvd
    exact hmod (Nat.mod_eq_zero_of_dvd hSdvd)
  obtain ⟨v₁, hv₁⟩ : (Finset.univ.erase u \ S).Nonempty := by
    rw [← Finset.card_pos, card_sdiff_of_subset hSsub]
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hne⟩); omega
  rcases mem_sdiff.mp hv₁ with ⟨hv₁er, hv₁S⟩
  have hv₁u : v₁ ≠ u := (mem_erase.mp hv₁er).1
  obtain ⟨v₂, v₃, hv₂₃, hv₂u, hv₂₁, hv₃u, hv₃₁, h12, h13, hK4⟩ :=
    exists_k4_of_minCodegree_ge_two hmin2 hv₁u hno
  have hnotS {w : Fin n} (hwu : w ≠ u) (he : ({u, v₁, w} : Finset (Fin n)) ∈ H.edges) : w ∉ S := by
    intro hwS; rcases hScover w hwS with ⟨T, hTS, hwT, hTcard, hTK4⟩
    have hQcard : (insert u T).card = 4 := by
      rw [card_insert_of_notMem fun h ↦ (mem_erase.mp (hSsub (hTS h))).1 rfl, hTcard]
    have hv₁Q : v₁ ∈ insert u T := k4_neighborhood_subset hno (mem_insert_self u T) hQcard hTK4
      (mem_insert_self u T) (mem_insert_of_mem hwT) hwu.symm
      ((mem_neighborhood_iff_insert (by omega) (card_pair hwu.symm)).mpr
        ⟨by simp [hv₁u, (show v₁ ≠ w from fun h ↦ hv₁S (h ▸ hwS))],
          by convert he using 1; ext z; simp; tauto⟩)
    exact (mem_insert.mp hv₁Q).elim (fun h ↦ absurd h hv₁u) (fun h ↦ hv₁S (hTS h))
  have hv₂S := hnotS hv₂u h12; have hv₃S := hnotS hv₃u h13
  let T₀ : Finset (Fin n) := {v₁, v₂, v₃}
  have hT₀_card : T₀.card = 3 := by
    rw [card_insert_of_notMem (by simp [hv₂₁.symm, hv₃₁.symm]), card_pair hv₂₃]
  have hdisj : Disjoint S T₀ := disjoint_right.mpr fun w hw _ ↦ by
    rcases (by simpa [T₀] using hw : w = v₁ ∨ w = v₂ ∨ w = v₃) with
      rfl | rfl | rfl <;> contradiction
  have hS'_good : S ∪ T₀ ∈ goodSets := by
    refine mem_filter.mpr ⟨mem_univ _, union_subset hSsub fun w hw ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · rcases (by simpa [T₀] using hw : w = v₁ ∨ w = v₂ ∨ w = v₃) with rfl | rfl | rfl <;>
        exact mem_erase.mpr ⟨‹_›, mem_univ _⟩
    · rw [card_union_of_disjoint hdisj, hT₀_card]; exact dvd_add hSdvd (dvd_refl 3)
    · rcases mem_union.mp hx with hxS | hxT₀
      · rcases hScover x hxS with ⟨T, hTS, hxT, hTc, hTK⟩
        exact ⟨T, hTS.trans subset_union_left, hxT, hTc, hTK⟩
      · exact ⟨T₀, subset_union_right, hxT₀, hT₀_card, by simpa [T₀] using hK4⟩
  have hle := hSmax (S ∪ T₀) hS'_good
  rw [card_union_of_disjoint hdisj, hT₀_card] at hle; omega

/-- Exact codegree threshold `coveringCodegThreshold n genTriangle` for all `n ≥ 5`:
`1` when `5 ≤ n ≤ 10`, `2` when `n ≥ 11` and `(n - 1) % 3 = 0`, and `1` when `n ≥ 11` and
`(n - 1) % 3 ≠ 0`. -/
theorem coveringCodegThreshold_genTriangle_eq {n : ℕ} (hn : 5 ≤ n) :
    coveringCodegThreshold n genTriangle =
      if n ≤ 10 then 1 else if (n - 1) % 3 = 0 then 2 else 1 := by
  split_ifs with h10 hmod
  · exact coveringCodegThreshold_genTriangle_eq_one_of_le_ten hn h10
  · exact le_antisymm (coveringCodegThreshold_genTriangle_le_two (by omega))
      (two_le_coveringCodegThreshold_genTriangle (by omega) hmod)
  · exact le_antisymm (coveringCodegThreshold_genTriangle_le_one_of_mod_ne_zero hmod)
      (one_le_coveringCodegThreshold_genTriangle (by omega))

end RestrictedLinkAndCodegree

/-! ### 5. Degree Threshold `c_1(n, T)` and Position-Specific Coverings (`ccc`) -/

section DegreeThreshold

private lemma card_incEdges_mem_notMem_le {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {w p q : Fin n} (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q) :
    ((H.incEdges w).filter fun e ↦ p ∈ e ∧ q ∉ e).card ≤ n - 3 := by
  have hcard3 : ({w, p, q} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hwp, hwq]), card_pair hpq]
  have hsub : ((H.incEdges w).filter fun e ↦ p ∈ e ∧ q ∉ e) ⊆
      (Finset.univ \ ({w, p, q} : Finset (Fin n))).image (fun z ↦ {w, p, z}) := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heE, hpe, hqe⟩
    rcases mem_incEdges_iff.mp heE with ⟨heH, hwe⟩
    have hce : ((e.erase w).erase p).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hwp.symm, hpe⟩), card_erase_of_mem hwe,
        H.edge_card e heH]
    rcases card_eq_one.mp hce with ⟨z, hz⟩
    have hz_mem := mem_erase.mp (hz ▸ mem_singleton_self z)
    have hzw := (mem_erase.mp hz_mem.2).1; have hze := (mem_erase.mp hz_mem.2).2
    have hzq : z ≠ q := fun h ↦ hqe (h ▸ hze)
    refine mem_image.mpr ⟨z, mem_sdiff.mpr ⟨mem_univ _, by simp [hzw, hz_mem.1, hzq]⟩,
      eq_of_subset_of_card_le (insert_subset hwe (insert_subset hpe (singleton_subset_iff.mpr hze)))
        (by rw [card_insert_of_notMem (by simp [hwp, hzw.symm]), card_pair hz_mem.1.symm,
          H.edge_card e heH])⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard3]))

private lemma card_edgeFinset_restrictedLink_ge {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {S : Finset (Fin n)} {w p q : Fin n} (hS : S = {w, p, q})
    (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q) :
    H.degree w ≤ #(restrictedLink H S w).edgeFinset + (2 * (n - 3) + 1) := by
  classical
  let E := H.incEdges w
  let E₁ := E.filter fun e ↦ p ∈ e ∧ q ∈ e; let E₂ := E.filter fun e ↦ p ∈ e ∧ q ∉ e
  let E₃ := E.filter fun e ↦ p ∉ e ∧ q ∈ e; let E₄ := E.filter fun e ↦ p ∉ e ∧ q ∉ e
  have hU : E ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := fun e he ↦ by
    by_cases hp : p ∈ e <;> by_cases hq : q ∈ e <;> simp [E₁, E₂, E₃, E₄, he, hp, hq]
  have h1 : E₁.card ≤ 1 := by
    refine (card_le_card (t := {{w, p, q}}) fun e he ↦ ?_).trans (card_singleton _).le
    rcases mem_filter.mp he with ⟨heE, hpe, hqe⟩
    rcases mem_incEdges_iff.mp heE with ⟨heH, hwe⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le (insert_subset hwe (insert_subset hpe
      (singleton_subset_iff.mpr hqe))) (by
        rw [card_insert_of_notMem (by simp [hwp, hwq]), card_pair hpq, H.edge_card e heH])).symm
  have h2 : E₂.card ≤ n - 3 := card_incEdges_mem_notMem_le hwp hwq hpq
  have h3 : E₃.card ≤ n - 3 := by
    convert card_incEdges_mem_notMem_le (H := H) hwq hwp hpq.symm using 2
    ext e; simp only [E₃, E, mem_filter]; tauto
  have h4 : E₄.card ≤ #(restrictedLink H S w).edgeFinset := by
    refine (card_le_card (t := (restrictedLink H S w).edgeFinset.image
        fun s ↦ insert w (s.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩))
      fun e he ↦ ?_).trans card_image_le
    rcases mem_filter.mp he with ⟨heE, hpe, hqe⟩
    rcases mem_incEdges_iff.mp heE with ⟨heH, hwe⟩
    rcases card_eq_two.mp (by rw [card_erase_of_mem hwe, H.edge_card e heH] :
      (e.erase w).card = 2) with ⟨a, b, hab, her⟩
    have memS {v : Fin n} (hv : v ∈ e.erase w) : v ∉ S := fun h ↦ by
      have hv' := mem_erase.mp hv
      rw [hS] at h; rcases (by simpa using h : v = w ∨ v = p ∨ v = q) with rfl | rfl | rfl
      exacts [hv'.1 rfl, hpe hv'.2, hqe hv'.2]
    have he_eq : ({w, a, b} : Finset (Fin n)) = e := by rw [← insert_erase hwe, her]
    refine mem_image.mpr ⟨s(⟨a, memS (her ▸ mem_insert_self a {b})⟩,
      ⟨b, memS (her ▸ mem_insert_of_mem (mem_singleton_self b))⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, restrictedLink_adj_iff]
      exact ⟨fun h ↦ hab (congrArg Subtype.val h), he_eq.symm ▸ heH⟩
    · refine Eq.trans ?_ he_eq; ext z; simp [Sym2.mem_toFinset]; tauto
  have hle_sum := (card_le_card hU).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [show H.degree w = E.card from degree_def H w]; omega

private lemma exists_edge_at {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {u : Fin n}
    (hpos : 1 ≤ H.degree u) :
    ∃ x y : Fin n, u ≠ x ∧ u ≠ y ∧ x ≠ y ∧ ({u, x, y} : Finset (Fin n)) ∈ H.edges := by
  rw [degree_def] at hpos
  rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos) with ⟨e, he⟩
  rcases mem_incEdges_iff.mp he with ⟨heH, hue⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hue, H.edge_card e heH] :
    (e.erase u).card = 2) with ⟨x, y, hxy, her⟩
  exact ⟨x, y, (mem_erase.mp (her ▸ mem_insert_self x {y})).1.symm,
    (mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self y))).1.symm, hxy,
    by rw [← insert_erase hue, her] at heH; exact heH⟩

private lemma restrictedLink_minDegree_bound {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (_ : Nonempty (Fin n)) {S : Finset (Fin n)}
    {w p q : Fin n} (hS : S = {w, p, q}) (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q) :
    (H.minDegree : ℝ) ≤
      (#(restrictedLink H S w).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1) := by
  have hR : (H.minDegree : ℝ) ≤
      (#(restrictedLink H S w).edgeFinset : ℝ) + (2 * ((n - 3 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (H.minDegree_le_degree w).trans
      (card_edgeFinset_restrictedLink_ge hS hwp hwq hpq)
  rwa [Nat.cast_sub (by omega : 3 ≤ n)] at hR

private lemma card_top_restrictedLink_eq {n : ℕ} (hn : 5 ≤ n) {S : Finset (Fin n)}
    (hScard : S.card = 3) :
    (#(⊤ : SimpleGraph {z : Fin n // z ∉ S}).edgeFinset : ℝ) =
      ((n : ℝ) - 3) * ((n : ℝ) - 4) / 2 := by
  have hcardV' : Fintype.card {z : Fin n // z ∉ S} = n - 3 := by
    rw [Fintype.card_subtype, show (Finset.univ : Finset (Fin n)).filter (· ∉ S) =
      Finset.univ \ S from by ext z; simp, card_sdiff_of_subset (subset_univ S),
      card_univ, Fintype.card_fin, hScard]
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardV']
  have hcast : (2 : ℝ) * ((n - 3).choose 2 : ℝ) = (((n - 3) * (n - 4) : ℕ) : ℝ) := by
    exact_mod_cast (by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 3)).two_dvd,
        show n - 3 - 1 = n - 4 by omega] : 2 * (n - 3).choose 2 = (n - 3) * (n - 4))
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)] at hcast
  norm_num at hcast; linarith only [hcast]

private lemma exists_triple_restrictedLink_setup {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hnon : Nonempty (Fin n))
    (h1 : (1 : ℝ) < (H.minDegree : ℝ)) (u : Fin n) :
    ∃ x y : Fin n, u ≠ x ∧ u ≠ y ∧ x ≠ y ∧ ({u, x, y} : Finset (Fin n)) ∈ H.edges ∧
      let S : Finset (Fin n) := {u, x, y}
      (H.minDegree : ℝ) ≤ (#(restrictedLink H S x).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1) ∧
      (H.minDegree : ℝ) ≤ (#(restrictedLink H S y).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1) ∧
      (H.minDegree : ℝ) ≤ (#(restrictedLink H S u).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1) ∧
      (#(⊤ : SimpleGraph {z : Fin n // z ∉ S}).edgeFinset : ℝ) =
        ((n : ℝ) - 3) * ((n : ℝ) - 4) / 2 := by
  obtain ⟨x, y, hux, huy, hxy, huxy⟩ := exists_edge_at
    ((by have : 1 < H.minDegree := (by exact_mod_cast h1); omega : 1 ≤ H.minDegree).trans
      (H.minDegree_le_degree u))
  let S : Finset (Fin n) := {u, x, y}
  exact ⟨x, y, hux, huy, hxy, huxy,
    restrictedLink_minDegree_bound hn hnon (show S = {x, u, y} by ext z; simp [S]; tauto)
      hux.symm hxy huy,
    restrictedLink_minDegree_bound hn hnon (show S = {y, u, x} by ext z; simp [S]; tauto)
      huy.symm hxy.symm hux,
    restrictedLink_minDegree_bound hn hnon rfl hux huy hxy,
    card_top_restrictedLink_eq hn
      (by rw [card_insert_of_notMem (by simp [hux, huy]), card_pair hxy])⟩

/-- Theorem `ccc`(ii): for `n ≥ 5`, if `(n : ℝ) ^ 2 / 6 + (5 / 6 : ℝ) * n - 3 < H.minDegree`,
then every vertex `u : Fin n` is covered by a generalized triangle in position `T^1` or `T^2`. -/
theorem hasGenTrianglePos1_or_pos2_of_minDegree_gt {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (n : ℝ) ^ 2 / 6 + (5 / 6 : ℝ) * n - 3 < (H.minDegree : ℝ) →
      ∀ u : Fin n, HasGenTrianglePos1 H u ∨ HasGenTrianglePos2 H u := by
  classical
  intro _ hmin u
  have h1_lt : (1 : ℝ) < (H.minDegree : ℝ) := by
    have hnR := (by exact_mod_cast hn : (5 : ℝ) ≤ n); nlinarith
  obtain ⟨x, y, hux, huy, hxy, huxy, hmin_x, hmin_y, hmin_u, htop⟩ :=
    exists_triple_restrictedLink_setup hn inferInstance h1_lt u
  let S : Finset (Fin n) := {u, x, y}
  by_cases hxy_int :
      ((restrictedLink H S x).edgeFinset ∩ (restrictedLink H S y).edgeFinset).Nonempty
  · exact Or.inl (pos1_of_restrictedLink_inter (by simp [S]) (by simp [S]) (by simp [S])
      hux huy hxy huxy hxy_int.choose_spec)
  by_cases hxu_int :
      ((restrictedLink H S x).edgeFinset ∩ (restrictedLink H S u).edgeFinset).Nonempty
  · exact Or.inr (pos2_of_restrictedLink_inter (by simp [S]) (by simp [S]) (by simp [S])
      hux huy hxy huxy hxu_int.choose_spec)
  by_cases hyu_int :
      ((restrictedLink H S y).edgeFinset ∩ (restrictedLink H S u).edgeFinset).Nonempty
  · exact Or.inr (pos2_of_restrictedLink_inter (by simp [S]) (by simp [S]) (by simp [S])
      huy hux hxy.symm (by convert huxy using 1; ext z; simp; tauto) hyu_int.choose_spec)
  have hle : (#(restrictedLink H S x).edgeFinset : ℝ) + (#(restrictedLink H S y).edgeFinset : ℝ) +
        (#(restrictedLink H S u).edgeFinset : ℝ) ≤
        (#(⊤ : SimpleGraph {z : Fin n // z ∉ S}).edgeFinset : ℝ) := by
    exact_mod_cast card_three_restrictedLink_le_top hxy_int hxu_int hyu_int
  linarith

/-- Theorem `ccc`(i) upper bound: for `n ≥ 5`,
`(coveringDegThreshold n genTriangle : ℝ) ≤ n² / 6 + (5 / 6) n - 3`. -/
theorem coveringDegThreshold_genTriangle_le {n : ℕ} (hn : 5 ≤ n) :
    (coveringDegThreshold n genTriangle : ℝ) ≤ (n : ℝ) ^ 2 / 6 + (5 / 6 : ℝ) * n - 3 := by
  let x : ℝ := (n : ℝ) ^ 2 / 6 + (5 / 6 : ℝ) * n - 3
  have hx_nonneg : 0 ≤ x := by
    have hnR := (by exact_mod_cast hn : (5 : ℝ) ≤ n); dsimp [x]; nlinarith
  have hle_nat : coveringDegThreshold n genTriangle ≤ Nat.floor x := by
    refine coveringDegThreshold_le_of_forall (by omega : 1 ≤ n) fun H hmin ↦ ?_
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hgt : x < (H.minDegree : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hmin)
    rw [hasCovering_iff]; intro u
    exact hasCoveringAt_genTriangle_iff.mpr
      (match hasGenTrianglePos1_or_pos2_of_minDegree_gt hn hgt u with
        | Or.inl h1 => Or.inl h1 | Or.inr h2 => Or.inr (Or.inl h2))
  exact (by exact_mod_cast hle_nat :
    (coveringDegThreshold n genTriangle : ℝ) ≤ (Nat.floor x : ℝ)).trans (Nat.floor_le hx_nonneg)

/-- Repaired Theorem `ccc`(i): for all `n ≥ 5`, `⌊n / 3⌋² ≤ c_1(n, T)` and `n - 2 ≤ c_1(n, T)`,
for `3 ∣ n` the exact lower bound `n² / 9 ≤ c_1(n, T)` holds, and for all `n ≥ 5` the upper
bound `c_1(n, T) ≤ n² / 6 + (5 / 6) n - 3` holds. -/
theorem repaired_coveringDegThreshold_genTriangle_bounds {n : ℕ} (hn : 5 ≤ n) :
    ((n / 3) ^ 2 ≤ coveringDegThreshold n genTriangle ∧
        n - 2 ≤ coveringDegThreshold n genTriangle) ∧
      (3 ∣ n → (n : ℝ) ^ 2 / 9 ≤ (coveringDegThreshold n genTriangle : ℝ)) ∧
      (coveringDegThreshold n genTriangle : ℝ) ≤ (n : ℝ) ^ 2 / 6 + (5 / 6 : ℝ) * n - 3 :=
  ⟨⟨div_sq_le_coveringDegThreshold_genTriangle hn,
      sub_two_le_coveringDegThreshold_genTriangle (by omega)⟩,
    fun hdvd ↦ sq_div_nine_le_coveringDegThreshold_genTriangle_of_dvd hn hdvd,
    coveringDegThreshold_genTriangle_le hn⟩

/-- Theorem `ccc`(iii): for `n ≥ 5`, if `(n : ℝ) ^ 2 / 4 + (1 / 4 : ℝ) * n - 2 < H.minDegree`,
then every vertex `u : Fin n` is covered by generalized triangles in BOTH positions `T^1` and
`T^2`. -/
theorem hasGenTrianglePos1_and_pos2_of_minDegree_gt {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (n : ℝ) ^ 2 / 4 + (1 / 4 : ℝ) * n - 2 < (H.minDegree : ℝ) →
      ∀ u : Fin n, HasGenTrianglePos1 H u ∧ HasGenTrianglePos2 H u := by
  classical
  intro _ hmin u
  have h1_lt : (1 : ℝ) < (H.minDegree : ℝ) := by
    have hnR := (by exact_mod_cast hn : (5 : ℝ) ≤ n); nlinarith
  obtain ⟨x, y, hux, huy, hxy, huxy, hmin_x, hmin_y, hmin_u, htop⟩ :=
    exists_triple_restrictedLink_setup hn inferInstance h1_lt u
  let S : Finset (Fin n) := {u, x, y}
  have hne {w₁ w₂ : Fin n}
      (hw1 : (H.minDegree : ℝ) ≤
        (#(restrictedLink H S w₁).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1))
      (hw2 : (H.minDegree : ℝ) ≤
        (#(restrictedLink H S w₂).edgeFinset : ℝ) + (2 * ((n : ℝ) - 3) + 1)) :
      ((restrictedLink H S w₁).edgeFinset ∩ (restrictedLink H S w₂).edgeFinset).Nonempty := by
    by_contra hemp
    have hle : (#(restrictedLink H S w₁).edgeFinset : ℝ) +
        (#(restrictedLink H S w₂).edgeFinset : ℝ) ≤
        (#(⊤ : SimpleGraph {z : Fin n // z ∉ S}).edgeFinset : ℝ) := by
      exact_mod_cast card_two_restrictedLink_le_top hemp
    linarith
  exact ⟨pos1_of_restrictedLink_inter (by simp [S]) (by simp [S]) (by simp [S])
      hux huy hxy huxy (hne hmin_x hmin_y).choose_spec,
    pos2_of_restrictedLink_inter (by simp [S]) (by simp [S]) (by simp [S])
      hux huy hxy huxy (hne hmin_x hmin_u).choose_spec⟩

private lemma pos3_real_contradiction {n d M nonE Ssq : ℝ} (hn : 5 ≤ n)
    (hd : (Real.sqrt 5 - 1) / 4 * n ^ 2 + 3 * n < d)
    (h1 : 3 * n * nonE ≤ n * (n * (n - 1) * (n - 2) / 2 - d * n))
    (h2 : M ≤ 3 * n * nonE) (h3 : (n - 4) / 2 * Ssq - n * (n - 4) / 8 ≤ M)
    (h4 : (2 * d - 3 / 2 * n) ^ 2 ≤ n * Ssq) : False := by
  have hm1 := mul_le_mul_of_nonneg_left h4 (by linarith only [hn] : 0 ≤ (n - 4) / 2)
  have hm2 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3] :
    (n - 4) / 2 * Ssq ≤ n * (n * (n - 1) * (n - 2) / 2 - d * n) + n * (n - 4) / 8)
    (by linarith only [hn] : 0 ≤ n)
  have hexp : (n - 4) / 2 * (2 * d - 3 / 2 * n) ^ 2 =
      2 * (n - 4) * d ^ 2 - 3 * n * (n - 4) * d + 9 / 8 * n ^ 2 * (n - 4) := by ring
  have hrhs : 2 * (n * (n * (n * (n - 1) * (n - 2) / 2 - d * n) + n * (n - 4) / 8)) =
      n ^ 3 * (n - 1) * (n - 2) - 2 * n ^ 3 * d + n ^ 2 * (n - 4) / 4 := by ring
  have hmul : 2 * ((n - 4) / 2 * (2 * d - 3 / 2 * n) ^ 2) ≤
      2 * (n * (n * (n * (n - 1) * (n - 2) / 2 - d * n) + n * (n - 4) / 8)) := by
    linarith only [hm1, hm2, show (n - 4) / 2 * (n * Ssq) = n * ((n - 4) / 2 * Ssq) by ring]
  rw [hexp, hrhs] at hmul
  have hweak := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg n))
    (by linarith only [hn] : 0 ≤ n - 4)
  have hpoly : 4 * (n - 4) * d ^ 2 + (2 * n ^ 3 - 6 * n ^ 2 + 24 * n) * d ≤
      2 * n ^ 2 * (n - 4) + n ^ 3 * (n - 1) * (n - 2) := by linarith only [hmul, hweak]
  let d₀ : ℝ := (Real.sqrt 5 - 1) / 4 * n ^ 2 + 3 * n
  have hd0_lt : d₀ < d := hd
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lo : (2.2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.25 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hid : 4 * (n - 4) * d₀ ^ 2 + (2 * n ^ 3 - 6 * n ^ 2 + 24 * n) * d₀ -
      (2 * n ^ 2 * (n - 4) + n ^ 3 * (n - 1) * (n - 2)) =
      n ^ 2 / 2 * ((13 * Real.sqrt 5 - 3) * n ^ 2 + (64 - 36 * Real.sqrt 5) * n - 128) := by
    dsimp [d₀]; linear_combination ((n - 4) * n ^ 4 / 4) * hs5_sq
  have ha_n := mul_le_mul (by linarith only [hs5_lo] : (25 : ℝ) ≤ 13 * Real.sqrt 5 - 3)
    hn (by norm_num) (by linarith only [hs5_lo])
  have hquad := mul_le_mul (by linarith only [ha_n, hs5_hi] :
    108 ≤ (13 * Real.sqrt 5 - 3) * n + (64 - 36 * Real.sqrt 5)) hn (by norm_num)
    (by linarith only [ha_n, hs5_hi])
  have hd0_nn : 0 ≤ d₀ :=
    add_nonneg (mul_nonneg (by linarith only [hs5_lo]) (sq_nonneg n)) (by linarith only [hn])
  have hdd0 := mul_pos (by linarith only [hd0_lt] : 0 < d - d₀)
    (by linarith only [hd0_lt, hd0_nn] : 0 < d + d₀)
  have hc1 := mul_pos (by linarith only [hn] : 0 < 4 * (n - 4))
    (by linarith only [hdd0] : 0 < d ^ 2 - d₀ ^ 2)
  have hc2 : 0 < (2 * n ^ 3 - 6 * n ^ 2 + 24 * n) * (d - d₀) := by
    rw [show 2 * n ^ 3 - 6 * n ^ 2 + 24 * n = 2 * n * ((n - 3 / 2) ^ 2 + 39 / 4) by ring]
    exact mul_pos (by positivity) (by linarith only [hd0_lt])
  have hP0 := mul_pos (by positivity : 0 < n ^ 2 / 2) (by linarith only [hquad] :
    0 < (13 * Real.sqrt 5 - 3) * n ^ 2 + (64 - 36 * Real.sqrt 5) * n - 128)
  linarith only [hpoly, hid, hP0, hc1, hc2]

/-- Theorem `ccc`(iv) (explicit `C = 3` constant valid for all `n ≥ 5`): if
`((√5 - 1) / 4) n² + 3 n < H.minDegree`, then every vertex `u : Fin n` is covered by generalized
triangles in all three positions `T^1`, `T^2`, and `T^3`. -/
theorem hasGenTrianglePos1_pos2_pos3_of_minDegree_gt {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (Real.sqrt 5 - 1) / 4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) < (H.minDegree : ℝ) →
      ∀ u : Fin n, HasGenTrianglePos1 H u ∧ HasGenTrianglePos2 H u ∧ HasGenTrianglePos3 H u := by
  classical
  intro _ hmin u
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (5 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hnR (by positivity)
  have hmin_iii : (n : ℝ) ^ 2 / 4 + (1 / 4 : ℝ) * n - 2 < (H.minDegree : ℝ) := by
    linarith only [hmin, mul_nonneg (by linarith only [hs5_gt] : 0 ≤ (Real.sqrt 5 - 2) / 4)
      (sq_nonneg (n : ℝ)), hnR, hn2]
  rcases hasGenTrianglePos1_and_pos2_of_minDegree_gt hn hmin_iii u with ⟨hpos1, hpos2⟩
  refine ⟨hpos1, hpos2, ?_⟩; by_contra hno3
  let Vu := {x : Fin n // x ≠ u}; let Gu := linkGraph H u
  have hcardVu : Fintype.card Vu = n - 1 := by
    rw [Fintype.card_subtype, show (Finset.univ : Finset (Fin n)).filter (· ≠ u) =
      Finset.univ.erase u from by ext z; simp, card_erase_of_mem (mem_univ u),
      card_univ, Fintype.card_fin]
  let S : Finset Vu := Finset.univ.filter fun x ↦ 2 ≤ Gu.degree x
  let nonEdges : Finset (Finset (Fin n)) := (Finset.univ.powersetCard 3).filter (· ∉ H.edges)
  have hnonEdges_R : 3 * (n : ℝ) * (#nonEdges : ℝ) ≤
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 - (H.minDegree : ℝ) * n) := by
    have hfilt1 : (Finset.univ.powersetCard 3).filter (· ∈ H.edges) = H.edges := by
      ext e; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.edge_card e h, h⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)).powersetCard 3) (p := fun e ↦ e ∈ H.edges)
    rw [hfilt1, card_powersetCard, card_univ, Fintype.card_fin] at hpart
    have hsum : #H.edges + #nonEdges = n.choose 3 := by simpa [nonEdges] using hpart
    have hcm : n * H.minDegree ≤ 3 * #H.edges := by simpa using H.card_mul_minDegree_le
    have h1R : 3 * (#nonEdges : ℝ) + (n : ℝ) * (H.minDegree : ℝ) ≤ 3 * (n.choose 3 : ℝ) := by
      exact_mod_cast (by omega : 3 * #nonEdges + n * H.minDegree ≤ 3 * n.choose 3)
    have hchoose3 : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [show Nat.factorial 3 = 6 by decide, show n.descFactorial 3 = n * (n - 1) * (n - 2) by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring] at hd
      have hc : (6 : ℝ) * (n.choose 3 : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
        exact_mod_cast hd.symm
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n)] at hc
      norm_num at hc; exact hc
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [h1R, hchoose3] :
      3 * (#nonEdges : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 - (H.minDegree : ℝ) * n)
      (Nat.cast_nonneg n)]
  let M := S.sigma fun x : Vu ↦ ((Gu.neighborFinset x).powersetCard 2).sigma fun P ↦
    Finset.univ \ insert x P
  have hM_card : #M = ∑ x ∈ S, (Gu.degree x).choose 2 * (n - 4) := by
    rw [card_sigma]; refine sum_congr rfl fun x _ ↦ ?_; rw [card_sigma]
    have hinner : ∀ P ∈ (Gu.neighborFinset x).powersetCard 2, #(Finset.univ \ insert x P) = n - 4 :=
      fun P hP ↦ by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardVu, card_insert_of_notMem
          (fun h ↦ Gu.notMem_neighborFinset_self x ((mem_powersetCard.mp hP).1 h)),
          (mem_powersetCard.mp hP).2]; omega
    rw [sum_congr rfl hinner, sum_const, card_powersetCard,
      SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
  let toEdge : (Σ x : Vu, Σ _ : Finset Vu, Vu) → Finset (Fin n) :=
    fun ⟨_, P, f⟩ ↦ (insert f P).image Subtype.val
  have hM_sub : ∀ m ∈ M, toEdge m ∈ nonEdges := by
    rintro ⟨x, P, f⟩ hm
    rcases mem_sigma.mp hm with ⟨_, hm2⟩; rcases mem_sigma.mp hm2 with ⟨hP, hf⟩
    rcases mem_powersetCard.mp hP with ⟨hPsub, hPcard⟩
    rcases card_eq_two.mp hPcard with ⟨y, z, hyz, rfl⟩
    have hyN := linkGraph_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (hPsub (mem_insert_self y {z})))
    have hzN := linkGraph_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (hPsub (mem_insert_of_mem (mem_singleton_self z))))
    have hf_not := (mem_sdiff.mp hf).2; simp only [mem_insert, mem_singleton, not_or] at hf_not
    have himg_eq : toEdge ⟨x, {y, z}, f⟩ = ({y.1, z.1, f.1} : Finset (Fin n)) := by
      dsimp only [toEdge]; ext w; simp; tauto
    have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Subtype.ext h)
    have hyf' : y.1 ≠ f.1 := fun h ↦ hf_not.2.1 (Subtype.ext h.symm)
    have hzf' : z.1 ≠ f.1 := fun h ↦ hf_not.2.2 (Subtype.ext h.symm)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [himg_eq, card_insert_of_notMem (by simp [hyz', hyf']), card_pair hzf']⟩,
      fun heH ↦ hno3 ((hasGenTrianglePos3_def H u).mpr ⟨x.1, y.1, z.1, f.1,
        nodup_five x.2.symm y.2.symm z.2.symm f.2.symm (fun h ↦ hyN.1 (Subtype.ext h))
          (fun h ↦ hzN.1 (Subtype.ext h)) (fun h ↦ hf_not.1 (Subtype.ext h).symm)
          hyz' hyf' hzf', hyN.2, hzN.2, himg_eq ▸ heH⟩)⟩
  have hM_le_mul : #M ≤ 3 * n * #nonEdges := by
    rw [Finset.card_eq_sum_card_fiberwise hM_sub]
    calc ∑ e ∈ nonEdges, #(M.filter fun m ↦ toEdge m = e)
        ≤ ∑ _e ∈ nonEdges, (3 * n) := sum_le_sum fun e he ↦ by
          let tag : (Σ x : Vu, Σ _ : Finset Vu, Vu) → Fin n × Vu := fun ⟨x, _, f⟩ ↦ (f.1, x)
          have hinj : Set.InjOn tag (M.filter fun m ↦ toEdge m = e) := by
            rintro ⟨x₁, P₁, f₁⟩ hm₁ ⟨x₂, P₂, f₂⟩ hm₂ htag
            have h1 := mem_filter.mp (mem_coe.mp hm₁); have h2 := mem_filter.mp (mem_coe.mp hm₂)
            rcases (by simpa [tag] using htag : f₁.1 = f₂.1 ∧ x₁ = x₂) with ⟨hf_eq, hx_eq⟩
            have hf_eq' : f₁ = f₂ := Subtype.ext hf_eq; subst hx_eq; subst hf_eq'
            have hf_not {P : Finset Vu} (hm : ⟨x₁, ⟨P, f₁⟩⟩ ∈ M) :
                f₁.1 ∉ P.image Subtype.val := fun h ↦
              (mem_sdiff.mp (mem_sigma.mp (mem_sigma.mp hm).2).2).2 (mem_insert_of_mem (by
                rcases mem_image.mp h with ⟨w, hw, hw'⟩; exact (Subtype.ext hw') ▸ hw))
            have her := congrArg (fun s : Finset (Fin n) ↦ s.erase f₁.1) (h1.2.trans h2.2.symm)
            dsimp only [toEdge] at her
            rw [image_insert, erase_insert (hf_not h1.1), image_insert,
              erase_insert (hf_not h2.1)] at her
            have hP_eq := Finset.image_injective Subtype.val_injective her; subst hP_eq; rfl
          calc #(M.filter fun m ↦ toEdge m = e) ≤ #(e ×ˢ (Finset.univ : Finset Vu)) :=
                card_le_card_of_injOn tag (fun m hm ↦ mem_coe.mpr (mem_product.mpr
                  ⟨by rw [← (mem_filter.mp (mem_coe.mp hm)).2]
                      exact mem_image_of_mem Subtype.val (mem_insert_self _ _), mem_univ _⟩)) hinj
            _ = 3 * (n - 1) := by
                rw [card_product, card_univ, (mem_powersetCard.mp (mem_filter.mp he).1).2, hcardVu]
            _ ≤ 3 * n := Nat.mul_le_mul_left 3 (Nat.sub_le n 1)
      _ = 3 * n * #nonEdges := by rw [sum_const, smul_eq_mul, mul_comm]
  have hScard : (#S : ℝ) ≤ (n : ℝ) := by
    have := card_le_univ S; rw [hcardVu] at this; exact_mod_cast this.trans (Nat.sub_le n 1)
  have hM_lower : ((n : ℝ) - 4) / 2 * (∑ x ∈ S, ((Gu.degree x : ℝ) - 1 / 2) ^ 2) -
      (n : ℝ) * ((n : ℝ) - 4) / 8 ≤ (#M : ℝ) := by
    have hterm : ∀ x ∈ S, (((Gu.degree x).choose 2 * (n - 4) : ℕ) : ℝ) =
        ((n : ℝ) - 4) / 2 * (((Gu.degree x : ℝ) - 1 / 2) ^ 2 - 1 / 4) := fun x hxS ↦ by
      have hch : 2 * (Gu.degree x).choose 2 = Gu.degree x * (Gu.degree x - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      have hx1 : 1 ≤ Gu.degree x := (by omega : 1 ≤ 2).trans (mem_filter.mp hxS).2
      have hchR : ((Gu.degree x).choose 2 : ℝ) =
          ((Gu.degree x : ℝ) ^ 2 - (Gu.degree x : ℝ)) / 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hch; push_cast [Nat.cast_sub hx1] at this
        linarith only [this]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ n), hchR]; ring
    have hM_R : (#M : ℝ) = ((n : ℝ) - 4) / 2 *
        ∑ x ∈ S, (((Gu.degree x : ℝ) - 1 / 2) ^ 2 - 1 / 4) := by
      rw [hM_card, Nat.cast_sum, sum_congr rfl hterm, ← mul_sum]
    have hS_mul :=
      mul_le_mul_of_nonneg_right hScard (by linarith only [hnR] : 0 ≤ ((n : ℝ) - 4) / 8)
    rw [hM_R, sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith only [hS_mul]
  have hcs : (2 * (H.minDegree : ℝ) - 3 / 2 * (n : ℝ)) ^ 2 ≤
      (n : ℝ) * ∑ x ∈ S, ((Gu.degree x : ℝ) - 1 / 2) ^ 2 := by
    have htotal : 2 * H.minDegree ≤ ∑ x : Vu, Gu.degree x := by
      rw [Gu.sum_degrees_eq_twice_card_edges, card_edgeFinset_linkGraph_eq_degree]
      exact Nat.mul_le_mul_left 2 (H.minDegree_le_degree u)
    have hsplit : ∑ x : Vu, Gu.degree x =
        ∑ x ∈ S, Gu.degree x + ∑ x ∈ Finset.univ \ S, Gu.degree x := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
    have hsmall : ∑ x ∈ Finset.univ \ S, Gu.degree x ≤ n := by
      calc ∑ x ∈ Finset.univ \ S, Gu.degree x ≤ ∑ _x ∈ Finset.univ \ S, 1 := sum_le_sum fun x hx ↦
            by by_contra! hgt; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, hgt⟩)
        _ = #(Finset.univ \ S) := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ n := (card_le_univ _).trans (by rw [hcardVu]; exact Nat.sub_le n 1)
    have hsum_deg : 2 * (H.minDegree : ℝ) ≤ (∑ x ∈ S, (Gu.degree x : ℝ)) + (n : ℝ) :=
      by exact_mod_cast (by omega : 2 * H.minDegree ≤ ∑ x ∈ S, Gu.degree x + n)
    have hsum_half : 2 * (H.minDegree : ℝ) - 3 / 2 * (n : ℝ) ≤
        ∑ x ∈ S, ((Gu.degree x : ℝ) - 1 / 2) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith only [hsum_deg, hScard]
    exact (pow_le_pow_left₀ (by linarith only [hmin_iii, hnR, hn2] :
        0 ≤ 2 * (H.minDegree : ℝ) - 3 / 2 * (n : ℝ)) hsum_half 2).trans
      ((sq_sum_le_card_mul_sum_sq (s := S) (f := fun x ↦ (Gu.degree x : ℝ) - 1 / 2)).trans
        (mul_le_mul_of_nonneg_right hScard (sum_nonneg fun _ _ ↦ sq_nonneg _)))
  exact pos3_real_contradiction hnR hmin hnonEdges_R (by exact_mod_cast hM_le_mul) hM_lower hcs

/-- Asymptotic `O(n)` formulation of Theorem `ccc`(iv): there exists `f : ℕ → ℝ` with
`f =O[Filter.atTop] (fun n ↦ (n : ℝ))` such that for all `n ≥ 5`, every `3`-uniform hypergraph
on `Fin n` with `((√5 - 1) / 4) n² + f n < H.minDegree` has `T^1`, `T^2`, and `T^3` coverings at
every vertex. -/
theorem exists_isBigO_genTriangle_pos1_pos2_pos3 :
    ∃ f : ℕ → ℝ,
      Asymptotics.IsBigO Filter.atTop f (fun n : ℕ ↦ (n : ℝ)) ∧
        ∀ (n : ℕ) (hn : 5 ≤ n) (H : UniformHypergraph 3 (Fin n)),
          let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
          (Real.sqrt 5 - 1) / 4 * (n : ℝ) ^ 2 + f n < (H.minDegree : ℝ) →
            ∀ u : Fin n,
              HasGenTrianglePos1 H u ∧ HasGenTrianglePos2 H u ∧ HasGenTrianglePos3 H u := by
  refine ⟨fun n : ℕ ↦ 3 * (n : ℝ), ?_, fun n hn H hmin u ↦
      hasGenTrianglePos1_pos2_pos3_of_minDegree_gt hn hmin u⟩
  refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg n)]

end DegreeThreshold

end Papers.arxiv_2307_01647
