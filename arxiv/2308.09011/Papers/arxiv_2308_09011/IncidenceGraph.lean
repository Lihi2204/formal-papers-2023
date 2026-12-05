module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Papers.arxiv_2308_09011.BipartiteParameters
public import Papers.arxiv_2308_09011.SPBIBD

/-!
# Incidence Graphs of Special Partially Balanced Incomplete Block Designs

This module formalizes Section 4 (`\label{sec:incspbibd}`, Lemmas `\ref{lemma3}`–`\ref{lemma4}`,
Corollary `\ref{tnotr}`, and Theorem `\ref{he}`) of Fernández, Maksimović, and Rukavina
(`arXiv:2308.09011`), characterizing the Levi incidence graph `Configuration.leviGraph P L` of an
SPBIBD `(P, L)`:

1. **Point eccentricity and distance-semiregularity**: For a `(v, b, r, k, lam₁, 0)` SPBIBD of
   type `(k - 1, t)` (`0 < t < k`, `r < b`), every point `Sum.inl p` has eccentricity `4`
   (**Lemma `\ref{lemma3}`**) and `Configuration.leviGraph P L` is distance-semiregular with
   respect to `Set.range Sum.inl` with intersection numbers `c_i = (0, 1, lam₁, t, r)` and
   `b_i = (r, k - 1, r - lam₁, k - t, 0)` (**Lemma `\ref{lemma11}`**).
2. **Block disjointness and `t < r`**: When `(P, L)` is also quasi-symmetric with intersection
   numbers `x = 0` and `0 < y < k` (`t ≠ k`), every block `B` meets some block in `0` points and
   some block in `y` points (**Lemma `\ref{block}`**); under `y ≤ lam₁` (in particular, `y = 1`),
   `t < r` (**Corollary `\ref{tnotr}`**), whereas for `y > lam₁` the inequality `t < r` can fail
   (`counterexample_t_lt_r_of_quasiSymmetric_spbibd`).
3. **Block eccentricity and bipartite distance-regularity**: Under quasi-symmetry (`x = 0`,
   `0 < y < k`, `t ≠ k`), every block `Sum.inr B` also has eccentricity `4`
   (**Lemma `\ref{lemma4}`**), and `Configuration.leviGraph P L` is a
   `(Set.range Sum.inl, Set.range Sum.inr)`-bipartite distance-regularized graph with explicit
   point and block intersection arrays (**Theorem `\ref{he}`**).

## Main declarations

- `Papers.arxiv_2308_09011.leviGraph_isBipartitePartition`
- `Papers.arxiv_2308_09011.eccentVal_leviGraph_inl_eq_four` (Lemma `\ref{lemma3}`)
- `Papers.arxiv_2308_09011.isDistanceSemiregular_leviGraph_inl` (Lemma `\ref{lemma11}`)
- `Papers.arxiv_2308_09011.exists_blockInterCount_zero_and_y` (Lemma `\ref{block}`)
- `Papers.arxiv_2308_09011.t_lt_r_of_quasiSymmetric_spbibd` (Corollary `\ref{tnotr}`)
- `Papers.arxiv_2308_09011.counterexample_t_lt_r_of_quasiSymmetric_spbibd`
- `Papers.arxiv_2308_09011.eccentVal_leviGraph_inr_eq_four` (Lemma `\ref{lemma4}`)
- `Papers.arxiv_2308_09011.isBipartiteDistanceRegularized_leviGraph` (Theorem `\ref{he}`)

## Source correspondence

- `1designs-2-3-3.tex`:
  - Lemma `\ref{lemma3}`: `eccentVal_leviGraph_inl_eq_four`.
  - Lemma `\ref{lemma11}`: `isDistanceSemiregular_leviGraph_inl`.
  - Lemma `\ref{block}`: `exists_blockInterCount_zero_and_y`.
  - Corollary `\ref{tnotr}`: `t_lt_r_of_quasiSymmetric_spbibd`,
    `t_lt_r_of_quasiSymmetric_spbibd_y_eq_one`,
    `counterexample_t_lt_r_of_quasiSymmetric_spbibd`.
  - Lemma `\ref{lemma4}`: `eccentVal_leviGraph_inr_eq_four`.
  - Theorem `\ref{he}`: `isBipartiteDistanceRegularized_leviGraph`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4, Corollary `\ref{tnotr}`: without `y ≤ lam₁`,
`t < r` can fail, as witnessed by `(HyperovalPoint, HyperovalBlock)` in
`counterexample_t_lt_r_of_quasiSymmetric_spbibd`).
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section IsoTransport

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Graph isomorphisms preserve `distSphere`. -/
lemma Iso.image_distSphere (e : G₁ ≃g G₂) (x : V₁) (i : ℕ) :
    e '' G₁.distSphere x i = G₂.distSphere (e x) i := by
  ext y
  simp only [Set.mem_image, distSphere_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [e.edist_eq]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have h1 := e.edist_eq (u := x) (v := e.symm y)
    rw [e.apply_symm_apply] at h1
    rw [← h1]
    exact hy

/-- Graph isomorphisms preserve `neighborSphereCount`. -/
lemma Iso.neighborSphereCount_eq (e : G₁ ≃g G₂) (x y : V₁) (i : ℕ) :
    G₂.neighborSphereCount (e x) (e y) i = G₁.neighborSphereCount x y i := by
  rw [neighborSphereCount_def, neighborSphereCount_def, ← Iso.image_distSphere e]
  have hnb : G₂.neighborSet (e y) = e '' G₁.neighborSet y := by
    ext z
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have h1 := e.map_rel_iff (a := y) (b := e.symm z)
      rw [e.apply_symm_apply] at h1
      exact h1.mp hz
    · rintro ⟨w, hw, rfl⟩
      exact e.map_rel_iff.mpr hw
  rw [hnb, ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `eccentVal`. -/
lemma Iso.eccentVal_eq (e : G₁ ≃g G₂) (x : V₁) :
    eccentVal G₂ (e x) = eccentVal G₁ x := by
  have hecc : G₂.eccent (e x) = G₁.eccent x := by
    simp only [eccent_def]
    refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun w ↦ ?_)
    · have h1 := e.edist_eq (u := x) (v := e.symm z)
      rw [e.apply_symm_apply] at h1
      rw [h1]
      exact le_iSup (fun w ↦ G₁.edist x w) (e.symm z)
    · rw [← e.edist_eq]
      exact le_iSup (fun z ↦ G₂.edist (e x) z) (e w)
  simp only [eccentVal_def, hecc]

/-- Graph isomorphisms preserve `IsDistanceRegularizedAt`. -/
lemma Iso.isDistanceRegularizedAt (e : G₁ ≃g G₂) {x : V₁}
    (hx : IsDistanceRegularizedAt G₁ x) : IsDistanceRegularizedAt G₂ (e x) := by
  refine ⟨e.connected_iff.mp hx.1, ?_, ?_⟩
  · have hecc : G₂.eccent (e x) = G₁.eccent x := by
      simp only [eccent_def]
      refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun w ↦ ?_)
      · have h1 := e.edist_eq (u := x) (v := e.symm z)
        rw [e.apply_symm_apply] at h1
        rw [h1]
        exact le_iSup (fun w ↦ G₁.edist x w) (e.symm z)
      · rw [← e.edist_eq]
        exact le_iSup (fun z ↦ G₂.edist (e x) z) (e w)
    rw [hecc]
    exact hx.2.1
  · intro i hi y₁ y₂ hy₁ hy₂
    rw [Iso.eccentVal_eq e] at hi
    rw [← Iso.image_distSphere e] at hy₁ hy₂
    obtain ⟨z₁, hz₁, rfl⟩ := hy₁
    obtain ⟨z₂, hz₂, rfl⟩ := hy₂
    simp only [Iso.neighborSphereCount_eq e]
    exact hx.2.2 i hi hz₁ hz₂

/-- Graph isomorphisms preserve `bParam` when `IsDistanceRegularizedAt` holds. -/
lemma Iso.bParam_eq (e : G₁ ≃g G₂) {x : V₁} (hx : IsDistanceRegularizedAt G₁ x)
    {i : ℕ} (hi : i ≤ eccentVal G₁ x) :
    bParam G₂ (e x) i = bParam G₁ x i := by
  obtain ⟨y, hy⟩ := hx.exists_dist_eq hi
  have hey : e y ∈ G₂.distSphere (e x) i := by
    rw [← Iso.image_distSphere e]
    exact ⟨y, hy, rfl⟩
  have h1 := (Iso.isDistanceRegularizedAt e hx).bParam_eq (by rwa [Iso.eccentVal_eq e]) hey
  rw [h1, Iso.neighborSphereCount_eq e, ← hx.bParam_eq hi hy]

/-- Graph isomorphisms preserve `cParam` when `IsDistanceRegularizedAt` holds. -/
lemma Iso.cParam_eq (e : G₁ ≃g G₂) {x : V₁} (hx : IsDistanceRegularizedAt G₁ x)
    {i : ℕ} (hi : i ≤ eccentVal G₁ x) :
    cParam G₂ (e x) i = cParam G₁ x i := by
  obtain ⟨y, hy⟩ := hx.exists_dist_eq hi
  have hey : e y ∈ G₂.distSphere (e x) i := by
    rw [← Iso.image_distSphere e]
    exact ⟨y, hy, rfl⟩
  have h1 := (Iso.isDistanceRegularizedAt e hx).cParam_eq (by rwa [Iso.eccentVal_eq e]) hey
  rw [h1, Iso.neighborSphereCount_eq e, ← hx.cParam_eq hi hy]

end IsoTransport

section LeviBasic

variable {P L : Type*} [Membership P L]

/-- `(Set.range Sum.inl, Set.range Sum.inr)` is a nontrivial bipartite partition of
`Configuration.leviGraph P L` whenever `P` and `L` are nonempty. -/
lemma leviGraph_isBipartitePartition [Nonempty P] [Nonempty L] :
    IsBipartitePartition (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) := by
  refine ⟨?_, ?_, Set.range_nonempty _, Set.range_nonempty _⟩
  · refine
      { disjoint := ?_
        mem_of_adj := ?_ }
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨l, h⟩
      cases h
    · intro u v hadj
      cases u <;> cases v <;> simp at hadj ⊢
  · ext u
    cases u <;> simp

/-- Neighbor degree of `Sum.inl p` in `Configuration.leviGraph P L` equals `lineCount L p`. -/
lemma leviGraph_ncard_neighborSet_inl [Finite P] [Finite L] (p : P) :
    ((Configuration.leviGraph P L).neighborSet (Sum.inl p)).ncard =
      Configuration.lineCount L p := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  rw [Set.ncard_eq_toFinset_card', Configuration.lineCount, Nat.card_eq_fintype_card]
  refine Finset.card_bij
    (fun u hu ↦ match u with
      | Sum.inl _ => False.elim (by simp at hu)
      | Sum.inr l => ⟨l, by simpa using hu⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      cases u₁ <;> cases u₂ <;> simp at hu₁ hu₂
      simp only at h
      exact congrArg Sum.inr (Subtype.mk.inj h))
    (fun ⟨l, hl⟩ _ ↦ ⟨Sum.inr l, by simp [hl], rfl⟩)

/-- Neighbor degree of `Sum.inr B` in `Configuration.leviGraph P L` equals `pointCount P B`. -/
lemma leviGraph_ncard_neighborSet_inr [Finite P] [Finite L] (B : L) :
    ((Configuration.leviGraph P L).neighborSet (Sum.inr B)).ncard =
      Configuration.pointCount P B := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  rw [Set.ncard_eq_toFinset_card', Configuration.pointCount, Nat.card_eq_fintype_card]
  refine Finset.card_bij
    (fun u hu ↦ match u with
      | Sum.inl p => ⟨p, by simpa using hu⟩
      | Sum.inr _ => False.elim (by simp at hu))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      cases u₁ <;> cases u₂ <;> simp at hu₁ hu₂
      simp only at h
      exact congrArg Sum.inl (Subtype.mk.inj h))
    (fun ⟨p, hp⟩ _ ↦ ⟨Sum.inl p, by simp [hp], rfl⟩)

end LeviBasic

section PointMetric

variable {P L : Type*} [Membership P L]

private lemma spbibd_pos_params_of_nonempty [Finite P] [Finite L] [Nonempty P] [Nonempty L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (ht0 : 0 < t) (htk : t < k) :
    0 < r ∧ 1 ≤ lam₁ ∧ 2 ≤ k := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hk2 : 2 ≤ k := by omega
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨B₀⟩ := ‹Nonempty L›
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr : r = 0 := by omega
    have hp₀B₀ : p₀ ∉ B₀ := by
      intro hmem
      have hlc := hD.isTactical.lineCount_eq p₀
      rw [hr, Configuration.lineCount, Nat.card_eq_fintype_card] at hlc
      exact absurd (Fintype.card_pos_iff.mpr ⟨(⟨B₀, hmem⟩ : {B : L // p₀ ∈ B})⟩) (by omega)
    have hcnt := hD.nonflag_assoc_count hp₀B₀
    have hzero_pair : ∀ q : P, Configuration.pairLineCount L p₀ q = 0 := by
      intro q
      rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨B, hpB, _⟩ ↦ ?_⟩
      have hlc := hD.isTactical.lineCount_eq p₀
      rw [hr, Configuration.lineCount, Nat.card_eq_fintype_card] at hlc
      exact absurd (Fintype.card_pos_iff.mpr ⟨(⟨B, hpB⟩ : {B : L // p₀ ∈ B})⟩) (by omega)
    by_cases hlam : lam₁ = 0
    · have hset : {q : P | q ∈ B₀ ∧ q ≠ p₀ ∧ Configuration.pairLineCount L p₀ q = lam₁} =
          {q : P | q ∈ B₀} := by
        ext q
        simp only [Set.mem_ofPred_eq, hlam, hzero_pair]
        exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, fun h ↦ hp₀B₀ (h ▸ hq), trivial⟩⟩
      rw [hset, hD.toIsOneDesign.ncard_pointsOn B₀] at hcnt
      omega
    · have hset : {q : P | q ∈ B₀ ∧ q ≠ p₀ ∧ Configuration.pairLineCount L p₀ q = lam₁} = ∅ := by
        ext q
        simp [hzero_pair, Ne.symm hlam]
      rw [hset, Set.ncard_empty] at hcnt
      omega
  have hlam1 : 1 ≤ lam₁ := by
    have hpc : 2 ≤ Fintype.card {p : P // p ∈ B₀} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
        hD.isTactical.pointCount_eq B₀]
      exact hk2
    obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hp12⟩ := Fintype.one_lt_card_iff.mp hpc
    have hp12' : p₁ ≠ p₂ := fun h ↦ hp12 (Subtype.ext h)
    have hplc : 1 ≤ Configuration.pairLineCount L p₁ p₂ := by
      rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨(⟨B₀, hp₁, hp₂⟩ : {B : L // p₁ ∈ B ∧ p₂ ∈ B})⟩
    rcases hD.pair_count_mem hp12' with h1 | h0
    · omega
    · omega
  exact ⟨hr_pos, hlam1, hk2⟩

private lemma spbibd_leviGraph_connected_and_dists [Finite P] [Finite L] [Nonempty P] [Nonempty L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (ht0 : 0 < t) (htk : t < k) :
    (Configuration.leviGraph P L).Connected ∧
      (∀ (p : P) (B : L), p ∈ B → (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) = 1) ∧
      (∀ (p : P) (B : L), p ∉ B → (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) = 3) ∧
      (∀ (p q : P), p ≠ q → Configuration.pairLineCount L p q = lam₁ →
        (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2) ∧
      (∀ (p q : P), p ≠ q → Configuration.pairLineCount L p q = 0 →
        (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 4) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hbip := leviGraph_isBipartitePartition (P := P) (L := L)
  obtain ⟨hr_pos, hlam1, _⟩ := spbibd_pos_params_of_nonempty hD ht0 htk
  have hadj_dist : ∀ (p : P) (B : L), p ∈ B →
      (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) = 1 :=
    fun p B hpB ↦ dist_eq_one_iff_adj.mpr hpB
  have hpair_dist2 : ∀ (p q : P), p ≠ q → Configuration.pairLineCount L p q = lam₁ →
      (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2 := by
    intro p q hpq hcnt
    have hpos : 0 < Fintype.card {B : L // p ∈ B ∧ q ∈ B} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pairLineCount_def, hcnt]
      exact hlam1
    obtain ⟨⟨B, hpB, hqB⟩⟩ := Fintype.card_pos_iff.mp hpos
    let w : (Configuration.leviGraph P L).Walk (Sum.inl p) (Sum.inl q) :=
      Walk.cons (v := Sum.inr B) hpB (Walk.cons (v := Sum.inl q) hqB Walk.nil)
    have hw_len : w.length = 2 := rfl
    have hle2 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≤ 2 :=
      (dist_le w).trans (by omega)
    have hne0 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 := by
      intro h0
      exact hpq (Sum.inl.inj ((w.reachable.dist_eq_zero_iff).mp h0))
    have hne1 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 1 := by
      intro h1
      have hadj := dist_eq_one_iff_adj.mp h1
      simp at hadj
    omega
  have hnonflag_walk3 : ∀ (p : P) (B : L), p ∉ B →
      ∃ w : (Configuration.leviGraph P L).Walk (Sum.inl p) (Sum.inr B), w.length = 3 := by
    intro p B hpB
    have hcnt := hD.nonflag_assoc_count hpB
    obtain ⟨q, hqB, _, hlam⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hcnt ▸ ht0)
    have hpos : 0 < Fintype.card {B' : L // p ∈ B' ∧ q ∈ B'} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pairLineCount_def, hlam]
      exact hlam1
    obtain ⟨⟨B', hpB', hqB'⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨Walk.cons (v := Sum.inr B') hpB'
      (Walk.cons (v := Sum.inl q) hqB' (Walk.cons (v := Sum.inr B) hqB Walk.nil)), rfl⟩
  have hconn : (Configuration.leviGraph P L).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h_inl_inr : ∀ (p : P) (B : L),
        (Configuration.leviGraph P L).Reachable (Sum.inl p) (Sum.inr B) := by
      intro p B
      by_cases hpB : p ∈ B
      · exact Adj.reachable hpB
      · obtain ⟨w, _⟩ := hnonflag_walk3 p B hpB
        exact w.reachable
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        obtain ⟨B⟩ := ‹Nonempty L›
        exact (h_inl_inr p B).trans (h_inl_inr q B).symm
      | inr B => exact h_inl_inr p B
    | inr B =>
      cases v with
      | inl p => exact (h_inl_inr p B).symm
      | inr B' =>
        obtain ⟨p⟩ := ‹Nonempty P›
        exact (h_inl_inr p B).symm.trans (h_inl_inr p B')
  have hnonflag_dist3 : ∀ (p : P) (B : L), p ∉ B →
      (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) = 3 := by
    intro p B hpB
    obtain ⟨w, hw⟩ := hnonflag_walk3 p B hpB
    have hle3 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) ≤ 3 :=
      (dist_le w).trans (by omega)
    have hne1 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) ≠ 1 := by
      intro h1
      exact hpB (dist_eq_one_iff_adj.mp h1)
    have hodd : ¬ Even ((Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B)) := by
      intro hev
      have hparts : (Sum.inl p ∈ Set.range (Sum.inl : P → P ⊕ L) ↔
          Sum.inr B ∈ Set.range (Sum.inl : P → P ⊕ L)) :=
        (hbip.even_dist_iff hconn (Sum.inl p) (Sum.inr B)).mp hev
      simp at hparts
    have hne0 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) ≠ 0 :=
      fun h0 ↦ hodd (h0 ▸ Even.zero)
    have hne2 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inr B) ≠ 2 :=
      fun h2 ↦ hodd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hpair_dist4 : ∀ (p q : P), p ≠ q → Configuration.pairLineCount L p q = 0 →
      (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 4 := by
    intro p q hpq hcnt
    have hpos : 0 < Fintype.card {B : L // q ∈ B} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount, hD.isTactical.lineCount_eq q]
      exact hr_pos
    obtain ⟨⟨B, hqB⟩⟩ := Fintype.card_pos_iff.mp hpos
    have hpB : p ∉ B := by
      intro hpB'
      have h1 : 1 ≤ Configuration.pairLineCount L p q := by
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨(⟨B, hpB', hqB⟩ : {B : L // p ∈ B ∧ q ∈ B})⟩
      omega
    obtain ⟨w3, hw3⟩ := hnonflag_walk3 p B hpB
    have hle4 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≤ 4 := by
      let w1 : (Configuration.leviGraph P L).Walk (Sum.inr B) (Sum.inl q) :=
        Walk.cons (v := Sum.inl q) (by simpa using hqB) Walk.nil
      have hlen4 : (w3.append w1).length = 4 := by
        simp [w1, hw3]
      exact (dist_le (w3.append w1)).trans (by omega)
    have hev : Even ((Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q)) :=
      (hbip.even_dist_iff hconn (Sum.inl p) (Sum.inl q)).mpr (by simp)
    have hne0 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 :=
      fun h0 ↦ hpq (Sum.inl.inj ((hconn.dist_eq_zero_iff).mp h0))
    have hne2 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 2 := by
      intro h2
      obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist (Sum.inl p) (Sum.inl q)
      rw [h2] at hw_len
      cases w with
      | nil => simp at hw_len
      | cons hadj1 w1 =>
        cases w1 with
        | nil => simp at hw_len
        | cons hadj2 w2 =>
          cases w2 with
          | cons _ _ => simp at hw_len
          | nil =>
            rename_i mid
            cases mid with
            | inl _ => simp at hadj1
            | inr B' =>
              have h1 : 1 ≤ Configuration.pairLineCount L p q := by
                rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
                exact Fintype.card_pos_iff.mpr ⟨(⟨B', hadj1, hadj2⟩ : {B : L // p ∈ B ∧ q ∈ B})⟩
              omega
    rcases hev with ⟨m, hm⟩
    omega
  exact ⟨hconn, hadj_dist, hnonflag_dist3, hpair_dist2, hpair_dist4⟩

/-- **Lemma `\ref{lemma3}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
$(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ where $0 < t < k$ and $r < b$. Then
every point vertex $p \in \mathcal{P}$ has eccentricity $4$ in the incidence graph
`Configuration.leviGraph P L`. -/
theorem eccentVal_leviGraph_inl_eq_four [Finite P] [Finite L] [Nonempty P] [Nonempty L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (ht0 : 0 < t) (htk : t < k) (hrb : r < b) :
    ∀ p : P, eccentVal (Configuration.leviGraph P L) (Sum.inl p) = 4 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hconn, hadj_dist, hnonflag_dist3, hpair_dist2, hpair_dist4⟩ :=
    spbibd_leviGraph_connected_and_dists hD ht0 htk
  intro p
  have hex_B₁ : ∃ B₀ : L, p ∉ B₀ := by
    by_contra hall
    push Not at hall
    have hdeg : Configuration.lineCount L p = b := by
      rw [Configuration.lineCount, Nat.card_eq_fintype_card,
        Fintype.card_congr (Equiv.subtypeUnivEquiv hall), ← Nat.card_eq_fintype_card,
        hD.card_lines]
    have hr := hD.isTactical.lineCount_eq p
    omega
  obtain ⟨B₁, hpB₁⟩ := hex_B₁
  have hB₁_cnt := hD.nonflag_assoc_count hpB₁
  have hB₁_pts := hD.toIsOneDesign.ncard_pointsOn B₁
  have hdiff₁ : ({q : P | q ∈ B₁} \
      {q : P | q ∈ B₁ ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁}).Nonempty := by
    refine (Set.ncard_pos (Set.toFinite _)).mp ?_
    have hsub₁ : {q : P | q ∈ B₁ ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} ⊆
        {q : P | q ∈ B₁} := fun _ h ↦ h.1
    have hsdiff := Set.ncard_sdiff hsub₁
    rw [hB₁_cnt, hB₁_pts] at hsdiff
    omega
  obtain ⟨q₀, hq₀B₁, hq₀_not⟩ := hdiff₁
  have hq₀p : q₀ ≠ p := fun h ↦ hpB₁ (h ▸ hq₀B₁)
  have hq₀_zero : Configuration.pairLineCount L p q₀ = 0 := by
    rcases hD.pair_count_mem hq₀p.symm with h1 | h0
    · exact absurd ⟨hq₀B₁, hq₀p, h1⟩ hq₀_not
    · exact h0
  have hd4 : (Configuration.leviGraph P L).dist (Sum.inl p) (Sum.inl q₀) = 4 :=
    hpair_dist4 p q₀ hq₀p.symm hq₀_zero
  have hecc_eq : (Configuration.leviGraph P L).eccent (Sum.inl p) = (4 : ℕ) := by
    simp only [eccent_def]
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [← (hconn (Sum.inl p) u).coe_dist_eq_edist]
      norm_cast
      cases u with
      | inl q =>
        by_cases hpq : p = q
        · subst hpq; simp
        · rcases hD.pair_count_mem hpq with h1 | h0
          · rw [hpair_dist2 p q hpq h1]; decide
          · rw [hpair_dist4 p q hpq h0]
      | inr B =>
        by_cases hpB : p ∈ B
        · rw [hadj_dist p B hpB]; decide
        · rw [hnonflag_dist3 p B hpB]; decide
    · have hle := le_iSup (fun u ↦ (Configuration.leviGraph P L).edist (Sum.inl p) u) (Sum.inl q₀)
      rw [← (hconn (Sum.inl p) (Sum.inl q₀)).coe_dist_eq_edist, hd4] at hle
      exact hle
  simp [eccentVal_def, hecc_eq]

/-- **Lemma `\ref{lemma11}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
$(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ where $0 < t < k$ and $r < b$. Then
every vertex `Sum.inl p` is distance-regularized in `Configuration.leviGraph P L`, and
`Configuration.leviGraph P L` is distance-semiregular with respect to `Set.range Sum.inl` with
intersection numbers `c_0 = 0`, `c_1 = 1`, `c_2 = lam₁`, `c_3 = t`, `c_4 = r` and `b_0 = r`,
`b_1 = k - 1`, `b_2 = r - lam₁`, `b_3 = k - t`, `b_4 = 0`. -/
theorem isDistanceSemiregular_leviGraph_inl [Finite P] [Finite L] [Nonempty P] [Nonempty L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (ht0 : 0 < t) (htk : t < k) (hrb : r < b) :
    IsDistanceSemiregular (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ∧
      (∀ p : P,
        cParam (Configuration.leviGraph P L) (Sum.inl p) 0 = 0 ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 1 = 1 ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 2 = lam₁ ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 3 = t ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 4 = r ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 0 = r ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 1 = k - 1 ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 2 = r - lam₁ ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 3 = k - t ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 4 = 0) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hbip := leviGraph_isBipartitePartition (P := P) (L := L)
  obtain ⟨hconn, hadj_dist, hnonflag_dist3, hpair_dist2, hpair_dist4⟩ :=
    spbibd_leviGraph_connected_and_dists hD ht0 htk
  have hecc4 := eccentVal_leviGraph_inl_eq_four hD ht0 htk hrb
  have hsph0 : ∀ p : P, (Configuration.leviGraph P L).distSphere (Sum.inl p) 0 = {Sum.inl p} :=
    fun p ↦ distSphere_zero (G := Configuration.leviGraph P L) (Sum.inl p)
  have hsph1 : ∀ p : P,
      (Configuration.leviGraph P L).distSphere (Sum.inl p) 1 = Sum.inr '' {B : L | p ∈ B} := by
    intro p
    ext u
    simp only [hconn.mem_distSphere_iff, Set.mem_image, Set.mem_ofPred_eq]
    cases u with
    | inl q =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false]
      by_cases hpq : p = q
      · subst hpq; simp
      · rcases hD.pair_count_mem hpq with h1 | h0
        · rw [hpair_dist2 p q hpq h1]; decide
        · rw [hpair_dist4 p q hpq h0]; decide
    | inr B =>
      simp only [Sum.inr.injEq, exists_eq_right]
      by_cases hpB : p ∈ B
      · simp [hadj_dist p B hpB, hpB]
      · simp [hnonflag_dist3 p B hpB, hpB]
  have hsph2 : ∀ p : P,
      (Configuration.leviGraph P L).distSphere (Sum.inl p) 2 =
        Sum.inl '' {q : P | q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} := by
    intro p
    ext u
    simp only [hconn.mem_distSphere_iff, Set.mem_image, Set.mem_ofPred_eq]
    cases u with
    | inl q =>
      simp only [Sum.inl.injEq, exists_eq_right]
      by_cases hpq : p = q
      · subst hpq; simp
      · rcases hD.pair_count_mem hpq with h1 | h0
        · simp [Ne.symm hpq, h1, hpair_dist2 p q hpq h1]
        · have hlam_pos : 0 < lam₁ := (spbibd_pos_params_of_nonempty hD ht0 htk).2.1
          simp [Ne.symm hpq, h0, hpair_dist4 p q hpq h0, Ne.symm hlam_pos.ne']
    | inr B =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false]
      by_cases hpB : p ∈ B
      · rw [hadj_dist p B hpB]; decide
      · rw [hnonflag_dist3 p B hpB]; decide
  have hsph3 : ∀ p : P,
      (Configuration.leviGraph P L).distSphere (Sum.inl p) 3 = Sum.inr '' {B : L | p ∉ B} := by
    intro p
    ext u
    simp only [hconn.mem_distSphere_iff, Set.mem_image, Set.mem_ofPred_eq]
    cases u with
    | inl q =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false]
      by_cases hpq : p = q
      · subst hpq; simp
      · rcases hD.pair_count_mem hpq with h1 | h0
        · rw [hpair_dist2 p q hpq h1]; decide
        · rw [hpair_dist4 p q hpq h0]; decide
    | inr B =>
      simp only [Sum.inr.injEq, exists_eq_right]
      by_cases hpB : p ∈ B
      · simp [hadj_dist p B hpB, hpB]
      · simp [hnonflag_dist3 p B hpB, hpB]
  have hsph4 : ∀ p : P,
      (Configuration.leviGraph P L).distSphere (Sum.inl p) 4 =
        Sum.inl '' {q : P | q ≠ p ∧ Configuration.pairLineCount L p q = 0} := by
    intro p
    ext u
    simp only [hconn.mem_distSphere_iff, Set.mem_image, Set.mem_ofPred_eq]
    cases u with
    | inl q =>
      simp only [Sum.inl.injEq, exists_eq_right]
      by_cases hpq : p = q
      · subst hpq; simp
      · rcases hD.pair_count_mem hpq with h1 | h0
        · have hlam_pos : 0 < lam₁ := (spbibd_pos_params_of_nonempty hD ht0 htk).2.1
          simp [Ne.symm hpq, h1, hpair_dist2 p q hpq h1, hlam_pos.ne']
        · simp [Ne.symm hpq, h0, hpair_dist4 p q hpq h0]
    | inr B =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false]
      by_cases hpB : p ∈ B
      · rw [hadj_dist p B hpB]; decide
      · rw [hnonflag_dist3 p B hpB]; decide
  have hsph5 : ∀ p : P, (Configuration.leviGraph P L).distSphere (Sum.inl p) 5 = ∅ := by
    intro p
    ext u
    simp only [hconn.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
    cases u with
    | inl q =>
      by_cases hpq : p = q
      · subst hpq; simp
      · rcases hD.pair_count_mem hpq with h1 | h0
        · rw [hpair_dist2 p q hpq h1]; decide
        · rw [hpair_dist4 p q hpq h0]; decide
    | inr B =>
      by_cases hpB : p ∈ B
      · rw [hadj_dist p B hpB]; decide
      · rw [hnonflag_dist3 p B hpB]; decide
  have hnb1_c : ∀ {p : P} {B : L}, p ∈ B →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inr B) 0 = 1 := by
    intro p B hpB
    rw [neighborSphereCount_def, hsph0]
    have hsub : {Sum.inl p} ⊆ (Configuration.leviGraph P L).neighborSet (Sum.inr B) :=
      Set.singleton_subset_iff.mpr (by simp [hpB])
    rw [Set.inter_eq_right.mpr hsub, Set.ncard_singleton]
  have hnb1_b : ∀ {p : P} {B : L}, p ∈ B →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inr B) 2 = k - 1 := by
    intro p B hpB
    rw [neighborSphereCount_def, hsph2]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inr B) ∩
        Sum.inl '' {q : P | q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} =
        Sum.inl '' ({q : P | q ∈ B} \ {p}) := by
      ext u
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq,
        Set.mem_sdiff, Set.mem_singleton_iff]
      cases u with
      | inr _ => simp
      | inl q =>
        simp only [Configuration.leviGraph_adj_inr_inl, Sum.inl.injEq, exists_eq_right]
        refine ⟨fun ⟨hqB, hqp, _⟩ ↦ ⟨hqB, hqp⟩, fun ⟨hqB, hqp⟩ ↦ ⟨hqB, hqp, ?_⟩⟩
        have hpos : 1 ≤ Configuration.pairLineCount L p q := by
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨(⟨B, hpB, hqB⟩ : {B : L // p ∈ B ∧ q ∈ B})⟩
        rcases hD.pair_count_mem (Ne.symm hqp) with h1 | h0
        · exact h1
        · omega
    rw [hinter, Set.ncard_image_of_injective _ Sum.inl_injective]
    have hsdiff := Set.ncard_sdiff
      (Set.singleton_subset_iff.mpr (show p ∈ {q : P | q ∈ B} from hpB))
    rw [Set.ncard_singleton, hD.toIsOneDesign.ncard_pointsOn B] at hsdiff
    omega
  have hnb2_c : ∀ {p q : P}, q ≠ p → Configuration.pairLineCount L p q = lam₁ →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inl q) 1 = lam₁ := by
    intro p q _ hlam
    rw [neighborSphereCount_def, hsph1]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inl q) ∩
        Sum.inr '' {B : L | p ∈ B} =
        Sum.inr '' {B : L | p ∈ B ∧ q ∈ B} := by
      ext u
      cases u with
      | inl _ => simp
      | inr B => simp [and_comm]
    rw [hinter, Set.ncard_image_of_injective _ Sum.inr_injective, ← hlam,
      Configuration.pairLineCount_def, Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
      ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun (B : ↥({B : L | p ∈ B ∧ q ∈ B}.toFinset)) ↦
        (⟨B.1, Set.mem_toFinset.mp B.2⟩ : {B : L // p ∈ B ∧ q ∈ B}))
      ⟨fun a b h ↦ Subtype.ext (Subtype.mk.inj h),
       fun x ↦ ⟨⟨x.1, Set.mem_toFinset.mpr x.2⟩, rfl⟩⟩)
  have hnb2_b : ∀ {p q : P}, q ≠ p → Configuration.pairLineCount L p q = lam₁ →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inl q) 3 = r - lam₁ := by
    intro p q _ hlam
    rw [neighborSphereCount_def, hsph3]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inl q) ∩
        Sum.inr '' {B : L | p ∉ B} =
        Sum.inr '' ({B : L | q ∈ B} \ {B : L | p ∈ B ∧ q ∈ B}) := by
      ext u
      cases u with
      | inl _ => simp
      | inr B =>
        simp only [Set.mem_inter_iff, mem_neighborSet,
          Configuration.leviGraph_adj_inl_inr, Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq,
          exists_eq_right, Set.mem_sdiff]
        tauto
    rw [hinter, Set.ncard_image_of_injective _ Sum.inr_injective]
    have hsub : {B : L | p ∈ B ∧ q ∈ B} ⊆ {B : L | q ∈ B} := fun _ h ↦ h.2
    have hsdiff := Set.ncard_sdiff hsub
    have hcard_inter : {B : L | p ∈ B ∧ q ∈ B}.ncard = lam₁ := by
      rw [← hlam, Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
        Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.ofBijective
        (fun (B : ↥({B : L | p ∈ B ∧ q ∈ B}.toFinset)) ↦
          (⟨B.1, Set.mem_toFinset.mp B.2⟩ : {B : L // p ∈ B ∧ q ∈ B}))
        ⟨fun a b h ↦ Subtype.ext (Subtype.mk.inj h),
         fun x ↦ ⟨⟨x.1, Set.mem_toFinset.mpr x.2⟩, rfl⟩⟩)
    rw [hcard_inter, hD.toIsOneDesign.ncard_linesThrough q] at hsdiff
    omega
  have hnb3_c : ∀ {p : P} {B : L}, p ∉ B →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inr B) 2 = t := by
    intro p B hpB
    rw [neighborSphereCount_def, hsph2]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inr B) ∩
        Sum.inl '' {q : P | q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} =
        Sum.inl '' {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} := by
      ext u
      cases u with
      | inr _ => simp
      | inl q => simp
    rw [hinter, Set.ncard_image_of_injective _ Sum.inl_injective, hD.nonflag_assoc_count hpB]
  have hnb3_b : ∀ {p : P} {B : L}, p ∉ B →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inr B) 4 = k - t := by
    intro p B hpB
    rw [neighborSphereCount_def, hsph4]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inr B) ∩
        Sum.inl '' {q : P | q ≠ p ∧ Configuration.pairLineCount L p q = 0} =
        Sum.inl '' ({q : P | q ∈ B} \
          {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁}) := by
      ext u
      cases u with
      | inr _ => simp
      | inl q =>
        simp only [Set.mem_inter_iff, mem_neighborSet,
          Configuration.leviGraph_adj_inr_inl, Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq,
          exists_eq_right, Set.mem_sdiff]
        constructor
        · rintro ⟨hqB, hqp, h0⟩
          refine ⟨hqB, fun ⟨_, _, h1⟩ ↦ ?_⟩
          have hlam_pos : 0 < lam₁ := (spbibd_pos_params_of_nonempty hD ht0 htk).2.1
          omega
        · rintro ⟨hqB, hnot⟩
          have hqp : q ≠ p := fun h ↦ hpB (h ▸ hqB)
          refine ⟨hqB, hqp, ?_⟩
          rcases hD.pair_count_mem (Ne.symm hqp) with h1 | h0
          · exact absurd ⟨hqB, hqp, h1⟩ hnot
          · exact h0
    rw [hinter, Set.ncard_image_of_injective _ Sum.inl_injective]
    have hsub : {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁} ⊆
        {q : P | q ∈ B} := fun _ h ↦ h.1
    have hsdiff := Set.ncard_sdiff hsub
    rw [hD.nonflag_assoc_count hpB, hD.toIsOneDesign.ncard_pointsOn B] at hsdiff
    omega
  have hnb4_c : ∀ {p q : P}, q ≠ p → Configuration.pairLineCount L p q = 0 →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inl q) 3 = r := by
    intro p q _ h0
    rw [neighborSphereCount_def, hsph3]
    have hinter : (Configuration.leviGraph P L).neighborSet (Sum.inl q) ∩
        Sum.inr '' {B : L | p ∉ B} =
        Sum.inr '' {B : L | q ∈ B} := by
      ext u
      cases u with
      | inl _ => simp
      | inr B =>
        simp only [Set.mem_inter_iff, mem_neighborSet,
          Configuration.leviGraph_adj_inl_inr, Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq,
          exists_eq_right, and_iff_left_iff_imp]
        intro hqB hpB
        have h1 : 1 ≤ Configuration.pairLineCount L p q := by
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
          exact Fintype.card_pos_iff.mpr ⟨(⟨B, hpB, hqB⟩ : {B : L // p ∈ B ∧ q ∈ B})⟩
        omega
    rw [hinter, Set.ncard_image_of_injective _ Sum.inr_injective,
      hD.toIsOneDesign.ncard_linesThrough q]
  have hnb4_b : ∀ {p q : P}, q ≠ p → Configuration.pairLineCount L p q = 0 →
      (Configuration.leviGraph P L).neighborSphereCount (Sum.inl p) (Sum.inl q) 5 = 0 := by
    intro p q _ _
    rw [neighborSphereCount_def, hsph5, Set.inter_empty, Set.ncard_empty]
  have hreg_inl : ∀ p : P, IsDistanceRegularizedAt (Configuration.leviGraph P L) (Sum.inl p) := by
    intro p
    refine ⟨hconn, ?_, ?_⟩
    · intro htop
      have h4 := hecc4 p
      rw [eccentVal_def, htop] at h4
      simp at h4
    · intro i hi y₁ y₂ hy₁ hy₂
      rw [hecc4 p] at hi
      refine ⟨?_, ?_, ?_⟩
      · rw [hbip.neighborSphereCount_self_eq_zero hconn hy₁,
          hbip.neighborSphereCount_self_eq_zero hconn hy₂]
      · interval_cases i
        · simp only [hsph0, Set.mem_singleton_iff] at hy₁ hy₂
          subst hy₁; subst hy₂; rfl
        · rw [hsph1] at hy₁ hy₂
          obtain ⟨B₁, hB₁, rfl⟩ := hy₁
          obtain ⟨B₂, hB₂, rfl⟩ := hy₂
          rw [hnb1_b hB₁, hnb1_b hB₂]
        · rw [hsph2] at hy₁ hy₂
          obtain ⟨q₁, ⟨hq₁p, hq₁l⟩, rfl⟩ := hy₁
          obtain ⟨q₂, ⟨hq₂p, hq₂l⟩, rfl⟩ := hy₂
          rw [hnb2_b hq₁p hq₁l, hnb2_b hq₂p hq₂l]
        · rw [hsph3] at hy₁ hy₂
          obtain ⟨B₁, hB₁, rfl⟩ := hy₁
          obtain ⟨B₂, hB₂, rfl⟩ := hy₂
          rw [hnb3_b hB₁, hnb3_b hB₂]
        · rw [hsph4] at hy₁ hy₂
          obtain ⟨q₁, ⟨hq₁p, hq₁0⟩, rfl⟩ := hy₁
          obtain ⟨q₂, ⟨hq₂p, hq₂0⟩, rfl⟩ := hy₂
          rw [hnb4_b hq₁p hq₁0, hnb4_b hq₂p hq₂0]
      · interval_cases i
        · simp only [hsph0, Set.mem_singleton_iff] at hy₁ hy₂
          subst hy₁; subst hy₂; rfl
        · rw [hsph1] at hy₁ hy₂
          obtain ⟨B₁, hB₁, rfl⟩ := hy₁
          obtain ⟨B₂, hB₂, rfl⟩ := hy₂
          rw [Nat.sub_self, hnb1_c hB₁, hnb1_c hB₂]
        · rw [hsph2] at hy₁ hy₂
          obtain ⟨q₁, ⟨hq₁p, hq₁l⟩, rfl⟩ := hy₁
          obtain ⟨q₂, ⟨hq₂p, hq₂l⟩, rfl⟩ := hy₂
          rw [hnb2_c hq₁p hq₁l, hnb2_c hq₂p hq₂l]
        · rw [hsph3] at hy₁ hy₂
          obtain ⟨B₁, hB₁, rfl⟩ := hy₁
          obtain ⟨B₂, hB₂, rfl⟩ := hy₂
          rw [hnb3_c hB₁, hnb3_c hB₂]
        · rw [hsph4] at hy₁ hy₂
          obtain ⟨q₁, ⟨hq₁p, hq₁0⟩, rfl⟩ := hy₁
          obtain ⟨q₂, ⟨hq₂p, hq₂0⟩, rfl⟩ := hy₂
          rw [hnb4_c hq₁p hq₁0, hnb4_c hq₂p hq₂0]
  have hparams : ∀ p : P,
      cParam (Configuration.leviGraph P L) (Sum.inl p) 0 = 0 ∧
      cParam (Configuration.leviGraph P L) (Sum.inl p) 1 = 1 ∧
      cParam (Configuration.leviGraph P L) (Sum.inl p) 2 = lam₁ ∧
      cParam (Configuration.leviGraph P L) (Sum.inl p) 3 = t ∧
      cParam (Configuration.leviGraph P L) (Sum.inl p) 4 = r ∧
      bParam (Configuration.leviGraph P L) (Sum.inl p) 0 = r ∧
      bParam (Configuration.leviGraph P L) (Sum.inl p) 1 = k - 1 ∧
      bParam (Configuration.leviGraph P L) (Sum.inl p) 2 = r - lam₁ ∧
      bParam (Configuration.leviGraph P L) (Sum.inl p) 3 = k - t ∧
      bParam (Configuration.leviGraph P L) (Sum.inl p) 4 = 0 := by
    intro p
    have hrp := hreg_inl p
    have he4 := hecc4 p
    obtain ⟨y₁, hy₁⟩ := hrp.exists_dist_eq (i := 1) (by rw [he4]; decide)
    obtain ⟨y₂, hy₂⟩ := hrp.exists_dist_eq (i := 2) (by rw [he4]; decide)
    obtain ⟨y₃, hy₃⟩ := hrp.exists_dist_eq (i := 3) (by rw [he4]; decide)
    obtain ⟨y₄, hy₄⟩ := hrp.exists_dist_eq (i := 4) (by rw [he4])
    rw [hsph1] at hy₁; obtain ⟨B₁, hB₁, rfl⟩ := hy₁
    rw [hsph2] at hy₂; obtain ⟨q₂, ⟨hq₂p, hq₂l⟩, rfl⟩ := hy₂
    rw [hsph3] at hy₃; obtain ⟨B₃, hB₃, rfl⟩ := hy₃
    rw [hsph4] at hy₄; obtain ⟨q₄, ⟨hq₄p, hq₄0⟩, rfl⟩ := hy₄
    have hy₁' : Sum.inr B₁ ∈ (Configuration.leviGraph P L).distSphere (Sum.inl p) 1 := by
      rw [hsph1]; exact ⟨B₁, hB₁, rfl⟩
    have hy₂' : Sum.inl q₂ ∈ (Configuration.leviGraph P L).distSphere (Sum.inl p) 2 := by
      rw [hsph2]; exact ⟨q₂, ⟨hq₂p, hq₂l⟩, rfl⟩
    have hy₃' : Sum.inr B₃ ∈ (Configuration.leviGraph P L).distSphere (Sum.inl p) 3 := by
      rw [hsph3]; exact ⟨B₃, hB₃, rfl⟩
    have hy₄' : Sum.inl q₄ ∈ (Configuration.leviGraph P L).distSphere (Sum.inl p) 4 := by
      rw [hsph4]; exact ⟨q₄, ⟨hq₄p, hq₄0⟩, rfl⟩
    refine ⟨IsDistanceRegularizedAt.cParam_zero (Configuration.leviGraph P L) (Sum.inl p),
      hrp.cParam_one (by rw [he4]; decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by have hself := hrp.bParam_self; rwa [he4] at hself⟩
    · rw [hrp.cParam_eq (by rw [he4]; decide) hy₂']; exact hnb2_c hq₂p hq₂l
    · rw [hrp.cParam_eq (by rw [he4]; decide) hy₃']; exact hnb3_c hB₃
    · rw [hrp.cParam_eq (by rw [he4]) hy₄']; exact hnb4_c hq₄p hq₄0
    · rw [hrp.bParam_zero, leviGraph_ncard_neighborSet_inl, hD.isTactical.lineCount_eq p]
    · rw [hrp.bParam_eq (by rw [he4]; decide) hy₁']; exact hnb1_b hB₁
    · rw [hrp.bParam_eq (by rw [he4]; decide) hy₂']; exact hnb2_b hq₂p hq₂l
    · rw [hrp.bParam_eq (by rw [he4]; decide) hy₃']; exact hnb3_b hB₃
  refine ⟨⟨hconn, hbip, ?_, ?_, ?_⟩, hparams⟩
  · rintro _ ⟨p, rfl⟩
    exact hreg_inl p
  · rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    rw [hecc4 p₁, hecc4 p₂]
  · rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ i
    have hp₁ := hparams p₁
    have hp₂ := hparams p₂
    by_cases hi : i ≤ 4
    · interval_cases i <;> simp [hp₁, hp₂]
    · rw [(hreg_inl p₁).bParam_eq_zero_of_lt (by rw [hecc4]; omega),
          (hreg_inl p₂).bParam_eq_zero_of_lt (by rw [hecc4]; omega),
          (hreg_inl p₁).cParam_eq_zero_of_lt (by rw [hecc4]; omega),
          (hreg_inl p₂).cParam_eq_zero_of_lt (by rw [hecc4]; omega)]
      exact ⟨rfl, rfl⟩

end PointMetric

section QuasiSymmetricLevi

variable {P L : Type*} [Membership P L]

/-- **Lemma `\ref{block}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $0 < y < k$ (`t ≠ k`). Then for every block $B \in \mathcal{B}$ there exist blocks
$B_1, B_2 \in \mathcal{B}$ such that $|B \cap B_1| = 0$ and $|B \cap B_2| = y$. -/
theorem exists_blockInterCount_zero_and_y [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) :
    ∀ B : L, ∃ B₁ B₂ : L,
      B ≠ B₁ ∧ Configuration.blockInterCount P B B₁ = 0 ∧
      B ≠ B₂ ∧ Configuration.blockInterCount P B B₂ = y := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS hy hyk htk
  obtain ⟨hk_pos, hv_pos, hr_pos, _, hrb, hlam1⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS hy htk
  have hkv : k < v := by
    have hmul := hD.toIsOneDesign.card_points_mul_eq
    nlinarith
  intro B
  obtain ⟨p₀, hp₀B⟩ : ∃ p₀ : P, p₀ ∉ B := by
    by_contra hall
    push Not at hall
    have hdeg : Configuration.pointCount P B = v := by
      rw [Configuration.pointCount, Nat.card_eq_fintype_card,
        Fintype.card_congr (Equiv.subtypeUnivEquiv hall), ← Nat.card_eq_fintype_card,
        hD.card_points]
    have hk := hD.isTactical.pointCount_eq B
    omega
  have hcnt_p₀ := hD.nonflag_assoc_count hp₀B
  obtain ⟨q₀, hq₀B, _, hlam_p₀q₀⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (hcnt_p₀ ▸ (show 0 < t by omega))
  have hpos_B₂ : 0 < Fintype.card {B' : L // p₀ ∈ B' ∧ q₀ ∈ B'} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pairLineCount_def, hlam_p₀q₀]
    exact hlam1
  obtain ⟨⟨B₂, hp₀B₂, hq₀B₂⟩⟩ := Fintype.card_pos_iff.mp hpos_B₂
  have hB_ne_B₂ : B ≠ B₂ := fun h ↦ hp₀B (h ▸ hp₀B₂)
  have hB_inter_B₂ : Configuration.blockInterCount P B B₂ = y := by
    have hpos : 1 ≤ Configuration.blockInterCount P B B₂ := by
      rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨(⟨q₀, hq₀B, hq₀B₂⟩ : {p : P // p ∈ B ∧ p ∈ B₂})⟩
    rcases hQS.inter_count_mem hB_ne_B₂ with h0 | hy'
    · omega
    · exact hy'
  have hDual := dual_isSPBIBD hD hQS hy htk
  have hex_B₁ : ∃ B₁ : L, B ≠ B₁ ∧ Configuration.blockInterCount P B B₁ = 0 := by
    by_contra hno
    push Not at hno
    have hall_y : ∀ B' : L, B ≠ B' → Configuration.blockInterCount P B B' = y := by
      intro B' hne
      rcases hQS.inter_count_mem hne with h0 | hy'
      · exact absurd h0 (hno B' hne)
      · exact hy'
    have hp_nonflag : Configuration.Dual.toDual B ∉ Configuration.Dual.toDual p₀ :=
      fun h ↦ hp₀B (Configuration.Dual.mem_toDual.mp h)
    have hdual_cnt := hDual.nonflag_assoc_count hp_nonflag
    have hset_eq :
        {B' : Configuration.Dual L | B' ∈ Configuration.Dual.toDual p₀ ∧
          B' ≠ Configuration.Dual.toDual B ∧
          Configuration.pairLineCount (Configuration.Dual P)
            (Configuration.Dual.toDual B) B' = y} =
          Configuration.Dual.toDual '' {B' : L | p₀ ∈ B'} := by
      ext B'
      simp only [Set.mem_ofPred_eq, Set.mem_image, Configuration.Dual.pairLineCount_eq,
        Configuration.Dual.ofDual_toDual]
      constructor
      · rintro ⟨hB'p₀, _, _⟩
        refine ⟨Configuration.Dual.ofDual B', Configuration.Dual.ofDual_mem.mp hB'p₀,
          Configuration.Dual.toDual_ofDual B'⟩
      · rintro ⟨B', hp₀B', rfl⟩
        have hne : B ≠ B' := fun h ↦ hp₀B (h ▸ hp₀B')
        exact ⟨Configuration.Dual.mem_toDual.mpr hp₀B',
          Configuration.Dual.toDual.injective.ne hne.symm, hall_y B' hne⟩
    rw [hset_eq, Set.ncard_image_of_injective _ Configuration.Dual.toDual.injective,
      hD.toIsOneDesign.ncard_linesThrough p₀] at hdual_cnt
    obtain ⟨D₁, D₂, hD12, hD12_zero⟩ := hQS.exists_inter_eq_left
    have hD₁_pos : 0 < Fintype.card {p : P // p ∈ D₁} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
        hD.isTactical.pointCount_eq D₁]
      exact hk_pos
    obtain ⟨⟨q₁, hq₁D₁⟩⟩ := Fintype.card_pos_iff.mp hD₁_pos
    have hq₁D₂ : q₁ ∉ D₂ := by
      intro hq₁D₂'
      have h1 : 1 ≤ Configuration.blockInterCount P D₁ D₂ := by
        rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨(⟨q₁, hq₁D₁, hq₁D₂'⟩ : {p : P // p ∈ D₁ ∧ p ∈ D₂})⟩
      omega
    have hD₂_nonflag : Configuration.Dual.toDual D₂ ∉ Configuration.Dual.toDual q₁ :=
      fun h ↦ hq₁D₂ (Configuration.Dual.mem_toDual.mp h)
    have hdual_cnt₂ := hDual.nonflag_assoc_count hD₂_nonflag
    rw [← hdual_cnt] at hdual_cnt₂
    have hsub₂ :
        {B' : Configuration.Dual L | B' ∈ Configuration.Dual.toDual q₁ ∧
          B' ≠ Configuration.Dual.toDual D₂ ∧
          Configuration.pairLineCount (Configuration.Dual P)
            (Configuration.Dual.toDual D₂) B' = y} ⊆
          Configuration.Dual.toDual '' {B' : L | q₁ ∈ B'} := by
      rintro B' ⟨hB'q₁, _, _⟩
      refine ⟨Configuration.Dual.ofDual B', Configuration.Dual.ofDual_mem.mp hB'q₁,
        Configuration.Dual.toDual_ofDual B'⟩
    have hcard_rhs : (Configuration.Dual.toDual '' {B' : L | q₁ ∈ B'}).ncard = r := by
      rw [Set.ncard_image_of_injective _ Configuration.Dual.toDual.injective,
        hD.toIsOneDesign.ncard_linesThrough q₁]
    have heq_sets := Set.eq_of_subset_of_ncard_le hsub₂ (by omega)
      (Set.toFinite _)
    have hmem_D₁ : Configuration.Dual.toDual D₁ ∈
        Configuration.Dual.toDual '' {B' : L | q₁ ∈ B'} := ⟨D₁, hq₁D₁, rfl⟩
    rw [← heq_sets] at hmem_D₁
    have hy_eq := hmem_D₁.2.2
    simp only [Configuration.Dual.pairLineCount_eq, Configuration.Dual.ofDual_toDual,
      Configuration.blockInterCount_comm P D₂ D₁] at hy_eq
    omega
  obtain ⟨B₁, hB_ne_B₁, hB_inter_B₁⟩ := hex_B₁
  exact ⟨B₁, B₂, hB_ne_B₁, hB_inter_B₁, hB_ne_B₂, hB_inter_B₂⟩

/-- **Corollary `\ref{tnotr}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $0 < y < k$ (`t ≠ k`) and `y ≤ lam₁` (in particular, `y = 1`, where Corollary
`\ref{tnotr}` is applied). Then $t < r$. -/
theorem t_lt_r_of_quasiSymmetric_spbibd [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) (hyl : y ≤ lam₁) : t < r := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS hy hyk htk
  obtain ⟨hk_pos, hv_pos, hr_pos, _, hrb, hlam1⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS hy htk
  by_cases hy1 : y = 1
  · subst hy1
    obtain ⟨p₀, B₀, hp₀B₀⟩ := hD.toIsOneDesign.exists_nonflag_of_r_lt_b hv_pos hrb
    have hsec := (nonflag_secant_mul_y_eq hD hQS Nat.one_pos htk hp₀B₀).1
    rw [mul_one] at hsec
    have hsec_le_r :
        {B' : L | p₀ ∈ B' ∧ Configuration.blockInterCount P B' B₀ = 1}.ncard ≤ r := by
      have hsubB : {B' : L | p₀ ∈ B' ∧ Configuration.blockInterCount P B' B₀ = 1} ⊆
          {B' : L | p₀ ∈ B'} := fun _ h ↦ h.1
      calc {B' : L | p₀ ∈ B' ∧ Configuration.blockInterCount P B' B₀ = 1}.ncard
        _ ≤ {B' : L | p₀ ∈ B'}.ncard := Set.ncard_le_ncard hsubB (Set.toFinite _)
        _ = r := hD.toIsOneDesign.ncard_linesThrough p₀
    have htr_le : t ≤ r := by nlinarith
    by_contra hge
    have htr : t = r := by omega
    obtain ⟨B₁, _, _, hdisj, _, _⟩ :=
      exists_blockInterCount_zero_and_y hD hQS Nat.one_pos hyk htk B₀
    have hB₁_pos : 0 < Fintype.card {p : P // p ∈ B₁} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hD.isTactical.pointCount_eq B₁]
      exact hk_pos
    obtain ⟨⟨p₁, hp₁B₁⟩⟩ := Fintype.card_pos_iff.mp hB₁_pos
    have hp₁B₀ : p₁ ∉ B₀ := by
      intro hp₁B₀'
      have h1 : 1 ≤ Configuration.blockInterCount P B₀ B₁ := by
        rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨(⟨p₁, hp₁B₀', hp₁B₁⟩ : {p : P // p ∈ B₀ ∧ p ∈ B₁})⟩
      omega
    have hsec₁ := (nonflag_secant_mul_y_eq hD hQS Nat.one_pos htk hp₁B₀).1
    rw [mul_one, htr] at hsec₁
    have hsubB₁ : {B' : L | p₁ ∈ B' ∧ Configuration.blockInterCount P B' B₀ = 1} ⊆
        {B' : L | p₁ ∈ B'} := fun _ h ↦ h.1
    have heqB₁ := Set.eq_of_subset_of_ncard_le hsubB₁
      (by rw [hsec₁, hD.toIsOneDesign.ncard_linesThrough p₁]; nlinarith) (Set.toFinite _)
    have hB₁_mem : B₁ ∈ {B' : L | p₁ ∈ B'} := hp₁B₁
    rw [← heqB₁] at hB₁_mem
    have hcomm := Configuration.blockInterCount_comm P B₁ B₀
    have h1 := hB₁_mem.2
    omega
  · have hy_gt1 : 1 < y := by omega
    have hcases_gt1 := hcases.2.2 hy_gt1
    have h_div_lt := hcases_gt1.2.2.2
    have h_le_div : t ≤ t * lam₁ / y := by
      rw [Nat.le_div_iff_mul_le hy]
      exact Nat.mul_le_mul_left t hyl
    omega

/-- **Corollary `\ref{tnotr}` (`y = 1` case)**: For any quasi-symmetric `(v, b, r, k, lam₁, 0)`
SPBIBD of type `(k - 1, t)` with `x = 0` and `y = 1` (`1 < k`, `t ≠ k`), we have `t < r`. -/
theorem t_lt_r_of_quasiSymmetric_spbibd_y_eq_one [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hyk : 1 < k) (htk : t ≠ k) : t < r :=
  t_lt_r_of_quasiSymmetric_spbibd hD hQS Nat.one_pos hyk htk
    (quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk).2.2.2.2.2

/-- **Counterexample to the unrestricted Corollary `\ref{tnotr}`**: without `y ≤ lam₁`, a
quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD of type `(k - 1, t)` with intersection numbers
`x = 0` and `0 < y < k` (`t ≠ k`, `r < b`) need not satisfy `t < r`; specifically,
`(HyperovalPoint, HyperovalBlock)` realizes `(v, b, r, k, lam₁, t, y) = (64, 24, 6, 16, 2, 10, 4)`
with `t = 10` and `r = 6`, so `¬ (t < r)`. -/
theorem counterexample_t_lt_r_of_quasiSymmetric_spbibd :
    ∃ v b r k lam₁ t y : ℕ,
      IsSPBIBD HyperovalPoint HyperovalBlock v b r k lam₁ 0 (k - 1) t ∧
        IsQuasiSymmetricDesign HyperovalPoint HyperovalBlock 0 y ∧
        0 < y ∧ y < k ∧ t ≠ k ∧ r < b ∧ ¬ (t < r) := by
  obtain ⟨hSP, hQS, hnot⟩ := hyperovalAffinePlanes_isQuasiSymmetricSPBIBD
  exact ⟨64, 24, 6, 16, 2, 10, 4, hSP, hQS, by decide, by decide, by decide, by decide, hnot⟩

/-- When `x = 0` and `y = 1` (`1 < k`, `t ≠ k`), any two points in a common block determine that
block uniquely, so `lam₁ = 1`. -/
lemma lam₁_eq_one_of_quasiSymmetric_y_eq_one [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hyk : 1 < k) (htk : t ≠ k) : lam₁ = 1 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨_, _, _, _, _, hlam1⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  obtain ⟨B₁, B₂, hne12, hy12⟩ := hQS.exists_inter_eq_right
  have hpos : 0 < Fintype.card {p : P // p ∈ B₁ ∧ p ∈ B₂} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.blockInterCount_def, hy12]
    exact Nat.one_pos
  obtain ⟨⟨p, hp₁, _⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hB₁_card2 : 2 ≤ ({q : P | q ∈ B₁}.toFinset).card := by
    rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B₁]
    exact hyk
  obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hB₁_card2
  rw [Set.mem_toFinset] at hq₁ hq₂
  have hex_q : ∃ q : P, q ∈ B₁ ∧ q ≠ p := by
    by_cases hq₁p : q₁ = p
    · exact ⟨q₂, hq₂, fun h ↦ hq12 (hq₁p.trans h.symm)⟩
    · exact ⟨q₁, hq₁, hq₁p⟩
  obtain ⟨q, hqB₁, hqp⟩ := hex_q
  have hplc : Configuration.pairLineCount L p q = lam₁ :=
    (hD.pairLineCount_eq_lam₁_iff hlam1 hqp.symm).mpr ⟨B₁, hp₁, hqB₁⟩
  by_contra hlam_ne1
  have hlam2 : 2 ≤ lam₁ := by omega
  have hlines2 : 2 ≤ ({B' : L | p ∈ B' ∧ q ∈ B'}.toFinset).card := by
    rw [← Set.ncard_eq_toFinset_card']
    have hcard_plc : {B' : L | p ∈ B' ∧ q ∈ B'}.ncard = lam₁ := by
      rw [← hplc, Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
        Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.ofBijective
        (fun (B : ↥({B' : L | p ∈ B' ∧ q ∈ B'}.toFinset)) ↦
          (⟨B.1, Set.mem_toFinset.mp B.2⟩ : {B' : L // p ∈ B' ∧ q ∈ B'}))
        ⟨fun a b h ↦ Subtype.ext (Subtype.mk.inj h),
         fun x ↦ ⟨⟨x.1, Set.mem_toFinset.mpr x.2⟩, rfl⟩⟩)
    omega
  obtain ⟨L₁, hL₁, L₂, hL₂, hL12⟩ := Finset.one_lt_card.mp hlines2
  rw [Set.mem_toFinset] at hL₁ hL₂
  have hex_B' : ∃ B' : L, B' ≠ B₁ ∧ p ∈ B' ∧ q ∈ B' := by
    by_cases hL₁B₁ : L₁ = B₁
    · exact ⟨L₂, fun h ↦ hL12 (hL₁B₁.trans h.symm), hL₂.1, hL₂.2⟩
    · exact ⟨L₁, hL₁B₁, hL₁.1, hL₁.2⟩
  obtain ⟨B', hB'B₁, hpB', hqB'⟩ := hex_B'
  have hinter2 : 2 ≤ Configuration.blockInterCount P B₁ B' := by
    rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
    have hsub_fin : ({⟨p, hp₁, hpB'⟩, ⟨q, hqB₁, hqB'⟩} :
        Finset {x : P // x ∈ B₁ ∧ x ∈ B'}).card ≤ Fintype.card {x : P // x ∈ B₁ ∧ x ∈ B'} :=
      Finset.card_le_univ _
    have hpair_card : ({⟨p, hp₁, hpB'⟩, ⟨q, hqB₁, hqB'⟩} :
        Finset {x : P // x ∈ B₁ ∧ x ∈ B'}).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hqp (congrArg Subtype.val h).symm
    omega
  rcases hQS.inter_count_mem hB'B₁.symm with h0 | h1
  · omega
  · omega

/-- **Lemma `\ref{lemma4}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $0 < y < k$ (`t ≠ k`). Then every block vertex $B \in \mathcal{B}$ has eccentricity $4$
in `Configuration.leviGraph P L`. -/
theorem eccentVal_leviGraph_inr_eq_four [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) :
    ∀ B : L, eccentVal (Configuration.leviGraph P L) (Sum.inr B) = 4 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS hy hyk htk
  obtain ⟨hk_pos, hv_pos, hr_pos, hb_ge2, hrb, hlam1⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS hy htk
  have hkv : k < v := by
    have hmul := hD.toIsOneDesign.card_points_mul_eq
    nlinarith
  have hDual := dual_isSPBIBD hD hQS hy htk
  have hty_pos : 0 < t * lam₁ / y := by
    rw [Nat.div_pos_iff]
    refine ⟨hy, ?_⟩
    nlinarith [hcases.1]
  have hty_lt_r : t * lam₁ / y < r := by
    by_cases hy1 : y = 1
    · subst hy1
      rw [Nat.div_one, lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk, mul_one]
      exact t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS hyk htk
    · exact (hcases.2.2 (by omega)).2.2.2
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
  have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  have hDualL_ne : Nonempty (Configuration.Dual L) :=
    ⟨Configuration.Dual.toDual (Classical.arbitrary L)⟩
  have hDualP_ne : Nonempty (Configuration.Dual P) :=
    ⟨Configuration.Dual.toDual (Classical.arbitrary P)⟩
  have hecc_dual := eccentVal_leviGraph_inl_eq_four hDual hty_pos hty_lt_r hkv
  intro B
  have he := Iso.eccentVal_eq (Configuration.leviGraphDualIso P L) (Sum.inr B)
  simpa using he.symm.trans (hecc_dual (Configuration.Dual.toDual B))

/-- **Theorem `\ref{he}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $0 < y < k$ (`t ≠ k`). Then `Configuration.leviGraph P L` is a
`(Set.range Sum.inl, Set.range Sum.inr)`-bipartite distance-regularized graph in which every point
$p \in \mathcal{P}$ has eccentricity $4$ and intersection numbers
`c_i = (0, 1, lam₁, t, r)`, `b_i = (r, k - 1, r - lam₁, k - t, 0)` and every block
$B \in \mathcal{B}$ has eccentricity $4$ and intersection numbers
`c'_i = (0, 1, y, t * lam₁ / y, k)`, `b'_i = (k, r - 1, k - y, r - t * lam₁ / y, 0)`. -/
theorem isBipartiteDistanceRegularized_leviGraph [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) :
    IsBipartiteDistanceRegularized (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ∧
      (∀ p : P,
        eccentVal (Configuration.leviGraph P L) (Sum.inl p) = 4 ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 0 = 0 ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 1 = 1 ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 2 = lam₁ ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 3 = t ∧
        cParam (Configuration.leviGraph P L) (Sum.inl p) 4 = r ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 0 = r ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 1 = k - 1 ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 2 = r - lam₁ ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 3 = k - t ∧
        bParam (Configuration.leviGraph P L) (Sum.inl p) 4 = 0) ∧
      (∀ B : L,
        eccentVal (Configuration.leviGraph P L) (Sum.inr B) = 4 ∧
        cParam (Configuration.leviGraph P L) (Sum.inr B) 0 = 0 ∧
        cParam (Configuration.leviGraph P L) (Sum.inr B) 1 = 1 ∧
        cParam (Configuration.leviGraph P L) (Sum.inr B) 2 = y ∧
        cParam (Configuration.leviGraph P L) (Sum.inr B) 3 = t * lam₁ / y ∧
        cParam (Configuration.leviGraph P L) (Sum.inr B) 4 = k ∧
        bParam (Configuration.leviGraph P L) (Sum.inr B) 0 = k ∧
        bParam (Configuration.leviGraph P L) (Sum.inr B) 1 = r - 1 ∧
        bParam (Configuration.leviGraph P L) (Sum.inr B) 2 = k - y ∧
        bParam (Configuration.leviGraph P L) (Sum.inr B) 3 = r - t * lam₁ / y ∧
        bParam (Configuration.leviGraph P L) (Sum.inr B) 4 = 0) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS hy hyk htk
  obtain ⟨hk_pos, hv_pos, hr_pos, hb_ge2, hrb, hlam1⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS hy htk
  have hkv : k < v := by
    have hmul := hD.toIsOneDesign.card_points_mul_eq
    nlinarith
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
  have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  have hDualL_ne : Nonempty (Configuration.Dual L) :=
    ⟨Configuration.Dual.toDual (Classical.arbitrary L)⟩
  have hDualP_ne : Nonempty (Configuration.Dual P) :=
    ⟨Configuration.Dual.toDual (Classical.arbitrary P)⟩
  have ht0 : 0 < t := by omega
  obtain ⟨hsemi_inl, hparams_inl⟩ :=
    isDistanceSemiregular_leviGraph_inl hD ht0 hcases.2.1 hrb
  have hecc_inl := eccentVal_leviGraph_inl_eq_four hD ht0 hcases.2.1 hrb
  have hDual := dual_isSPBIBD hD hQS hy htk
  have hty_pos : 0 < t * lam₁ / y := by
    rw [Nat.div_pos_iff]
    refine ⟨hy, ?_⟩
    nlinarith [hcases.1]
  have hty_lt_r : t * lam₁ / y < r := by
    by_cases hy1 : y = 1
    · subst hy1
      rw [Nat.div_one, lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk, mul_one]
      exact t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS hyk htk
    · exact (hcases.2.2 (by omega)).2.2.2
  obtain ⟨hsemi_dual, hparams_dual⟩ :=
    isDistanceSemiregular_leviGraph_inl hDual hty_pos hty_lt_r hkv
  have hecc_dual := eccentVal_leviGraph_inl_eq_four hDual hty_pos hty_lt_r hkv
  let e := Configuration.leviGraphDualIso P L
  have hreg_inr : ∀ B : L, IsDistanceRegularizedAt (Configuration.leviGraph P L) (Sum.inr B) := by
    intro B
    have hdual_reg := hsemi_dual.2.2.1 (Sum.inl (Configuration.Dual.toDual B)) ⟨_, rfl⟩
    exact Iso.isDistanceRegularizedAt e.symm hdual_reg
  refine ⟨⟨leviGraph_isBipartitePartition, hsemi_inl.1, ?_⟩, ?_, ?_⟩
  · intro u
    cases u with
    | inl p => exact hsemi_inl.2.2.1 (Sum.inl p) ⟨p, rfl⟩
    | inr B => exact hreg_inr B
  · intro p
    exact ⟨hecc_inl p, hparams_inl p⟩
  · intro B
    let B' := Configuration.Dual.toDual B
    have hdual_reg : IsDistanceRegularizedAt (Configuration.leviGraph (Configuration.Dual L)
        (Configuration.Dual P)) (Sum.inl B') :=
      hsemi_dual.2.2.1 (Sum.inl B') ⟨B', rfl⟩
    have he4' : eccentVal (Configuration.leviGraph (Configuration.Dual L)
        (Configuration.Dual P)) (Sum.inl B') = 4 := hecc_dual B'
    have hp' := hparams_dual B'
    have hiso_ecc : eccentVal (Configuration.leviGraph P L) (Sum.inr B) = 4 := by
      have h1 := Iso.eccentVal_eq e (Sum.inr B)
      simpa [e, B', he4'] using h1.symm
    have hiso_c : ∀ i ≤ 4, cParam (Configuration.leviGraph P L) (Sum.inr B) i =
        cParam (Configuration.leviGraph (Configuration.Dual L) (Configuration.Dual P))
          (Sum.inl B') i := by
      intro i hi
      have h1 := Iso.cParam_eq e (hreg_inr B) (i := i) (by rw [hiso_ecc]; exact hi)
      simpa [e, B'] using h1.symm
    have hiso_b : ∀ i ≤ 4, bParam (Configuration.leviGraph P L) (Sum.inr B) i =
        bParam (Configuration.leviGraph (Configuration.Dual L) (Configuration.Dual P))
          (Sum.inl B') i := by
      intro i hi
      have h1 := Iso.bParam_eq e (hreg_inr B) (i := i) (by rw [hiso_ecc]; exact hi)
      simpa [e, B'] using h1.symm
    refine ⟨hiso_ecc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hiso_c 0 (by omega)]; exact hp'.1
    · rw [hiso_c 1 (by omega)]; exact hp'.2.1
    · rw [hiso_c 2 (by omega)]; exact hp'.2.2.1
    · rw [hiso_c 3 (by omega)]; exact hp'.2.2.2.1
    · rw [hiso_c 4 (by omega)]; exact hp'.2.2.2.2.1
    · rw [hiso_b 0 (by omega)]; exact hp'.2.2.2.2.2.1
    · rw [hiso_b 1 (by omega)]; exact hp'.2.2.2.2.2.2.1
    · rw [hiso_b 2 (by omega)]; exact hp'.2.2.2.2.2.2.2.1
    · rw [hiso_b 3 (by omega)]; exact hp'.2.2.2.2.2.2.2.2.1
    · rw [hiso_b 4 (by omega)]; exact hp'.2.2.2.2.2.2.2.2.2

end QuasiSymmetricLevi

end Papers.arxiv_2308_09011
