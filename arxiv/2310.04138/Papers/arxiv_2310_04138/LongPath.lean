module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternCollection
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FinCases
import Papers.arxiv_2310_04138.DegreePartition
import Papers.arxiv_2310_04138.PathCollection

/-!
# Complementary Long Pattern Path Construction

This module formalizes the complementary `z₂, z₁`-path construction $P_L$ from Section 4 of
*Universality for transversal Hamilton cycles* under standard Lean axioms. After setting aside an
absorbing set $A$ and a degree-balanced reservoir $Z$ containing distinct endpoints $z_1, z_2$,
the construction builds a pattern path $P_L$ from $z_2$ to $z_1$ in consecutive colours
$t, t + 1, \dots, n - 1$ covering $V' = V \setminus (A \cup Z)$ together with an exact number
$r_\gamma$ of reservoir vertices in $Z \setminus \{z_1, z_2\}$, leaving an uncovered subset
$Z' \subseteq Z \setminus \{z_1, z_2\}$ of cardinality $s_\beta$ to be absorbed:

1. **Consecutive colour-slice path combinators**: concatenation, length casting, cherry steps, and
   greedy reservoir single-edge extensions along contiguous colour intervals.
2. **Induced balanced $K$-partition and almost-spanning segment paths in $V'$**: restricting the
   graph collection to $V'$, extracting $K$ equal-size parts via
   `exists_balanced_partition_crossDegree_ge`, and applying
   `exists_pathCollection_of_balancedPartition` on their union to obtain $s$ pairwise disjoint
   $K$-vertex pattern paths matching the spaced colour segments.
3. **Cherry stitching and residual $V'$ sweep**: connecting $z_2$ through the $s$ segment paths
   and sweeping the remaining $c = |V'| - s K$ vertices of $V'$ via `exists_cherry_patternPath`
   through unused vertices of $Z \setminus \{z_1, z_2\}$.
4. **Greedy reservoir walk and closing cherry**: extending greedily inside
   $Z \setminus \{z_1, z_2\}$ until $r_\gamma - 1$ reservoir vertices are covered and closing to
   $z_1$ with one final cherry (`exists_complement_patternPath`).

## Main declarations

- `Papers.arxiv_2310_04138.exists_complement_patternPath`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:

- Section 4 (`\label{sec:mainproof}`, lines 392–411): `exists_complement_patternPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

universe u

/-! ### 1. Consecutive colour-slice pattern path combinators -/

private def colorRange {N : ℕ} (b len : ℕ) (h : b + len ≤ N) : Fin len → Fin N :=
  fun j ↦ ⟨b + j.val, by omega⟩

private lemma fin_append_colorRange {N b L₁ L₂ : ℕ}
    (h₁ : b + L₁ ≤ N) (h₂ : (b + L₁) + L₂ ≤ N) (h₁₂ : b + (L₁ + L₂) ≤ N) :
    Fin.append (colorRange b L₁ h₁) (colorRange (b + L₁) L₂ h₂) =
      colorRange b (L₁ + L₂) h₁₂ := by
  funext i
  by_cases hi : i.val < L₁
  · have hi_eq : i = Fin.castAdd L₂ ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi_eq, Fin.append_left]
    rfl
  · have hi_eq : i = Fin.natAdd L₁ ⟨i.val - L₁, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_eq, Fin.append_right]
    ext
    simp only [colorRange, Fin.val_natAdd]
    omega

private lemma isPatternPath_colorRange_cast {V : Type*} [DecidableEq V] {N b L₁ L₂ : ℕ}
    (G : Fin N → SimpleGraph V) (hb₁ : b + L₁ ≤ N) (hL : L₁ = L₂)
    {p : Fin (L₁ + 1) → V}
    (hp : IsPatternPath G (colorRange b L₁ hb₁) p) :
    ∃ p' : Fin (L₂ + 1) → V,
      IsPatternPath G (colorRange b L₂ (hL ▸ hb₁)) p' ∧
      p' 0 = p 0 ∧
      p' (Fin.last L₂) = p (Fin.last L₁) ∧
      patternPathVerts p' = patternPathVerts p ∧
      patternPathInternals p' = patternPathInternals p := by
  subst hL
  exact ⟨p, hp, rfl, rfl, rfl, rfl⟩

private lemma patternPathVerts_eq_endpoints_union_internals {V : Type*} [DecidableEq V]
    {L : ℕ} (p : Fin (L + 1) → V) :
    patternPathVerts p = {p 0, p (Fin.last L)} ∪ patternPathInternals p := by
  ext v
  simp only [mem_patternPathVerts_iff, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_patternPathInternals_iff]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h0 : i.val = 0
    · exact Or.inl (Or.inl (congrArg p (Fin.ext h0)))
    · by_cases hlast : i.val = L
      · exact Or.inl (Or.inr (congrArg p (Fin.ext hlast)))
      · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
  · rintro ((rfl | rfl) | ⟨i, _, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨Fin.last L, rfl⟩
    · exact ⟨i, rfl⟩

private lemma patternPathInternals_union_start {V : Type*} [DecidableEq V] {L : ℕ}
    (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : Function.Injective p) :
    patternPathInternals p ∪ {p 0} = patternPathVerts p \ {p (Fin.last L)} := by
  have hne : p 0 ≠ p (Fin.last L) := fun h ↦ by
    have hval := congrArg Fin.val (hp h)
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  have hlast_not : p (Fin.last L) ∉ patternPathInternals p :=
    last_notMem_patternPathInternals_of_injective hp
  rw [patternPathVerts_eq_endpoints_union_internals p]
  ext v
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro (hv | rfl)
    · exact ⟨Or.inr hv, fun heq ↦ hlast_not (heq ▸ hv)⟩
    · exact ⟨Or.inl (Or.inl rfl), hne⟩
  · rintro ⟨(rfl | rfl) | hv, hnot⟩
    · exact Or.inr rfl
    · exact (hnot rfl).elim
    · exact Or.inl hv

private lemma append_colorRange_paths {V : Type*} [DecidableEq V] {N b L₁ L₂ : ℕ}
    (G : Fin N → SimpleGraph V) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hb : b + (L₁ + L₂) ≤ N)
    {p₁ : Fin (L₁ + 1) → V} {p₂ : Fin (L₂ + 1) → V}
    (hp₁ : IsPatternPath G (colorRange b L₁ (by omega)) p₁)
    (hp₂ : IsPatternPath G (colorRange (b + L₁) L₂ (by omega)) p₂)
    (hglue : p₁ (Fin.last L₁) = p₂ 0)
    (hinter : ∀ v, v ∈ patternPathVerts p₁ → v ∈ patternPathVerts p₂ → v = p₂ 0) :
    IsPatternPath G (colorRange b (L₁ + L₂) hb) (patternPathAppend p₁ p₂) ∧
      patternPathAppend p₁ p₂ 0 = p₁ 0 ∧
      patternPathAppend p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) ∧
      patternPathInternals (patternPathAppend p₁ p₂) =
        patternPathInternals p₁ ∪ patternPathInternals p₂ ∪ {p₁ (Fin.last L₁)} := by
  have hdisj : ∀ i j, p₁ i = p₂ j → i = Fin.last L₁ ∧ j = 0 := fun i j hij ↦ by
    have hv : p₁ i = p₂ 0 := hinter (p₁ i) ((mem_patternPathVerts_iff p₁ _).mpr ⟨i, rfl⟩)
      ((mem_patternPathVerts_iff p₂ _).mpr ⟨j, hij.symm⟩)
    exact ⟨hp₁.injective (hv.trans hglue.symm), hp₂.injective (hij.symm.trans hv)⟩
  have happ := hp₁.append hp₂ hglue hdisj
  rw [fin_append_colorRange _ _ hb] at happ
  exact ⟨happ, patternPathAppend_zero p₁ p₂, patternPathAppend_last p₁ p₂ hglue,
    patternPathInternals_patternPathAppend p₁ p₂ hL₁ hL₂ hglue⟩

private lemma exists_cherry_colorRange_step {V : Type*} [DecidableEq V] {N : ℕ} (b : ℕ) {α : ℝ}
    (G : Fin N → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hb : b + 2 ≤ N) (Z U : Finset V) {x y : V} (hxy : x ≠ y)
    (hZ_cross : ∀ (i : Fin N) (v : V), (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G i).crossDegree Z v)
    (hU : ((U ∩ Z).card : ℝ) < α * (Z.card : ℝ)) :
    ∃ (z : V) (p : Fin (2 + 1) → V),
      z ∈ Z \ (U ∪ {x, y}) ∧
      IsPatternPath G (colorRange b 2 hb) p ∧
      p 0 = x ∧
      p (Fin.last 2) = y ∧
      patternPathVerts p = {x, z, y} ∧
      patternPathInternals p = {z} := by
  obtain ⟨z, hz, hp⟩ := exists_cherry_patternPath G Z U ⟨b, by omega⟩ ⟨b + 1, by omega⟩ hxy
    (hZ_cross _ x) (hZ_cross _ y) hU
  have hcol : (![(⟨b, by omega⟩ : Fin N), ⟨b + 1, by omega⟩] : Fin 2 → Fin N) =
      colorRange b 2 hb := by
    funext i; fin_cases i <;> rfl
  rw [hcol] at hp
  refine ⟨z, ![x, z, y], hz, hp, rfl, rfl, ?_, ?_⟩
  · ext v
    simp only [mem_patternPathVerts_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  · ext v
    simp only [mem_patternPathInternals_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨hi0, hi2⟩, rfl⟩
      fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨1, ⟨by decide, by decide⟩, rfl⟩

private lemma exists_edge_colorRange_step {V : Type*} [DecidableEq V] {N : ℕ} (b : ℕ) {α : ℝ}
    (G : Fin N → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hb : b + 1 ≤ N) (Z U : Finset V) (x : V)
    (hx : (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G ⟨b, by omega⟩).crossDegree Z x)
    (hU : ((U ∩ Z).card : ℝ) < (1 / 2 + α / 2) * (Z.card : ℝ)) :
    ∃ (z : V) (p : Fin (1 + 1) → V),
      z ∈ Z \ U ∧
      IsPatternPath G (colorRange b 1 hb) p ∧
      p 0 = x ∧
      p (Fin.last 1) = z ∧
      patternPathVerts p = {x, z} ∧
      patternPathInternals p = ∅ := by
  let S : Finset V := (G ⟨b, by omega⟩).crossNeighbors Z x
  have hS_sub : S ⊆ Z := Finset.filter_subset _ _
  have hSU_lt : (S ∩ U).card < S.card := by
    have hsub : S ∩ U ⊆ U ∩ Z := fun w hw ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hS_sub (Finset.mem_inter.mp hw).1⟩
    have hle : ((S ∩ U).card : ℝ) ≤ (U ∩ Z).card := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hScard : (1 / 2 + α / 2) * (Z.card : ℝ) ≤ S.card := by
      simpa only [SimpleGraph.crossDegree_def] using hx
    exact_mod_cast hle.trans_lt (hU.trans_le hScard)
  have hsdiff_pos : 0 < (S \ U).card := by
    have := Finset.card_sdiff_add_card_inter S U; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, SimpleGraph.mem_crossNeighbors_iff] at hz
  rcases hz with ⟨⟨hzZ, hadj⟩, hzU⟩
  have hne : x ≠ z := hadj.ne
  have hp_edge : IsPatternPath G (colorRange b 1 hb) ![x, z] := by
    rw [isPatternPath_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne hij).elim
      · exact (hne hij.symm).elim
      · rfl
    · intro i
      fin_cases i
      exact hadj
  refine ⟨z, ![x, z], Finset.mem_sdiff.mpr ⟨hzZ, hzU⟩, hp_edge, rfl, rfl, ?_, ?_⟩
  · ext v
    simp only [mem_patternPathVerts_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · ext v
    simp only [mem_patternPathInternals_iff, Finset.notMem_empty, iff_false]
    rintro ⟨i, ⟨hi0, hi1⟩, _⟩
    omega

/-! ### 2. Induced balanced `K`-partition and disjoint segment paths in `V'` -/

private lemma crossDegree_induce_eq {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (T : Finset ↥S) (u : ↥S) :
    (H.induce (S : Set V)).crossDegree T u =
      H.crossDegree (T.map (Function.Embedding.subtype (· ∈ S))) u.1 := by
  classical
  rw [SimpleGraph.crossDegree_def, SimpleGraph.crossDegree_def,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext x
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, SimpleGraph.mem_crossNeighbors_iff]
  constructor
  · rintro ⟨w, ⟨hwT, hadj⟩, rfl⟩
    exact ⟨⟨w, hwT, rfl⟩, hadj⟩
  · rintro ⟨⟨w, hwT, rfl⟩, hadj⟩
    exact ⟨w, ⟨hwT, hadj⟩, rfl⟩

private lemma degree_induce_eq_crossDegree {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u : ↥S) :
    (H.induce (S : Set V)).degree u = H.crossDegree S u.1 := by
  classical
  have huniv : ((Finset.univ : Finset ↥S).map (Function.Embedding.subtype (· ∈ S))) = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, exists_prop, exists_eq_right]
  have hdeg : (H.induce (S : Set V)).degree u =
      (H.induce (S : Set V)).crossDegree Finset.univ u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.crossDegree_def]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_crossNeighbors_iff,
      Finset.mem_univ, true_and]
  rw [hdeg, crossDegree_induce_eq, huniv]

private lemma collectionMinDegree_induce_ge {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {Z A : Finset V} {s_β r_γ a : ℕ}
    (hAZ : Disjoint A Z) (hA_card : A.card = a) (hZ_card : Z.card = s_β + r_γ + 2)
    (hn_pos : 1 ≤ Fintype.card V) (hV'_pos : 1 ≤ (Finset.univ \ (A ∪ Z)).card)
    (hmin_deg : (1 / 2 + α) * (Fintype.card V : ℝ) ≤ collectionMinDegree G)
    (hAZ_small : ((a + (s_β + r_γ + 2) : ℕ) : ℝ) ≤ (α / 2) * (Fintype.card V : ℝ)) :
    (1 / 2 + α / 2) * (Fintype.card ↥(Finset.univ \ (A ∪ Z)) : ℝ) ≤
      collectionMinDegree
        (fun i ↦ (G i).induce ((Finset.univ \ (A ∪ Z) : Finset V) : Set V)) := by
  let V' : Finset V := Finset.univ \ (A ∪ Z)
  have : Nonempty (Fin (Fintype.card V)) := Fin.pos_iff_nonempty.mp hn_pos
  have : Nonempty ↥V' := Finset.Nonempty.coe_sort (Finset.card_pos.mp hV'_pos)
  rw [le_collectionMinDegree_real_iff]
  intro i
  obtain ⟨u, hu⟩ := ((G i).induce (V' : Set V)).exists_minimal_degree_vertex
  rw [hu, degree_induce_eq_crossDegree, Fintype.card_coe]
  have hcompl : V'ᶜ = A ∪ Z := by
    ext x
    simp only [V', Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hcompl_card : V'ᶜ.card = a + (s_β + r_γ + 2) := by
    rw [hcompl, Finset.card_union_of_disjoint hAZ, hA_card, hZ_card]
  have hle_deg := collectionMinDegree_le_crossDegree_add_card_compl G V' i u.1
  rw [hcompl_card] at hle_deg
  have hle_deg_r : (collectionMinDegree G : ℝ) ≤
      ((G i).crossDegree V' u.1 : ℝ) + ((a + (s_β + r_γ + 2) : ℕ) : ℝ) := by
    exact_mod_cast hle_deg
  have hV'_le : (V'.card : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ V')
  have hpos_coef : (0 : ℝ) ≤ 1 / 2 + α / 2 := by
    have : 0 ≤ (collectionMinDegree G : ℝ) := Nat.cast_nonneg _
    have hn_r : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr hn_pos
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hV'_le hpos_coef]

private lemma seg_color_bound {N t s K i : ℕ} (hK : 2 ≤ K) (hi : i < s)
    (ht : t + s * (K + 1) ≤ N) :
    (t + i * (K + 1) + 2) + (K - 1) ≤ N := by
  have h1 : i * (K + 1) + (K + 1) = (i + 1) * (K + 1) := by ring
  have h2 : (i + 1) * (K + 1) ≤ s * (K + 1) := Nat.mul_le_mul_right (K + 1) hi
  omega

private lemma exists_disjoint_segment_paths_in_sub
    {V : Type u} [Fintype V] [DecidableEq V]
    {α ε : ℝ} {K : ℕ} (hK : 2 ≤ K)
    {n_part n_path : ℕ}
    (h_part : ∀ {V' : Type u} [Fintype V'] [DecidableEq V'], n_part ≤ Fintype.card V' →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι], Fintype.card ι ≤ 2 * Fintype.card V' →
        ∀ (G' : ι → SimpleGraph V') [∀ i, DecidableRel (G' i).Adj],
          (1 / 2 + α / 2) * Fintype.card V' ≤ collectionMinDegree G' →
            ∃ P : Fin K → Finset V',
              (∀ j, (P j).card = Fintype.card V' / K) ∧
              (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
              ∀ (j : Fin K) (i : ι) (v : V'),
                (1 / 2 + (α / 2) / 2) * ((Fintype.card V' / K : ℕ) : ℝ) ≤
                  (G' i).crossDegree (P j) v)
    (h_path : ∀ {W : Type u} [Fintype W] [DecidableEq W],
      n_path ≤ Fintype.card W →
      ∀ {ι : Type} (G_W : ι → SimpleGraph W) [∀ i, DecidableRel (G_W i).Adj]
        (P_W : Fin K → Finset W),
        IsBalancedPartition Finset.univ K P_W →
        (∀ (j : Fin (K - 1)) (c : ι),
          (∀ x ∈ P_W (j.castSucc.cast (by omega)),
            (1 / 2 + α / 4) * (Fintype.card W : ℝ) / K ≤
              (G_W c).crossDegree (P_W (j.succ.cast (by omega))) x) ∧
          (∀ y ∈ P_W (j.succ.cast (by omega)),
            (1 / 2 + α / 4) * (Fintype.card W : ℝ) / K ≤
              (G_W c).crossDegree (P_W (j.castSucc.cast (by omega))) y)) →
        ∀ {s : ℕ}, (s : ℝ) ≤ (1 - ε) * (Fintype.card W : ℝ) / K →
        ∀ (χ : Fin s → Fin (K - 1) → ι),
          ∃ paths : Fin s → (Fin (K - 1 + 1) → W),
            (∀ i : Fin s, IsPatternPath G_W (χ i) (paths i)) ∧
            (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
              Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))))
    (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (V' : Finset V) (t : ℕ)
    (hn_pos : 1 ≤ Fintype.card V)
    (hn_le : Fintype.card V ≤ 2 * V'.card)
    (hdeg_V' : (1 / 2 + α / 2) * (Fintype.card ↥V' : ℝ) ≤
      collectionMinDegree (fun i ↦ (G i).induce (V' : Set V)))
    (hn_part : n_part ≤ V'.card)
    (hn_path : n_path ≤ K * (V'.card / K))
    (hs_pos : 1 ≤ ⌊(1 - ε) * ((V'.card / K : ℕ) : ℝ)⌋₊)
    (ht_col : t + ⌊(1 - ε) * ((V'.card / K : ℕ) : ℝ)⌋₊ * (K + 1) ≤ Fintype.card V) :
    let s : ℕ := ⌊(1 - ε) * ((V'.card / K : ℕ) : ℝ)⌋₊
    ∃ paths : Fin s → Fin (K - 1 + 1) → V,
      (∀ i : Fin s,
        IsPatternPath G
          (colorRange (t + i.val * (K + 1) + 2) (K - 1) (seg_color_bound hK i.isLt ht_col))
          (paths i)) ∧
      (∀ i : Fin s, patternPathVerts (paths i) ⊆ V') ∧
      (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
        Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) ∧
      (Finset.univ.biUnion (fun i : Fin s ↦ patternPathVerts (paths i))).card = s * K := by
  intro s
  let q : ℕ := V'.card / K
  have : Nonempty (Fin (Fintype.card V)) := Fin.pos_iff_nonempty.mp hn_pos
  obtain ⟨P', hP'_card, hP'_disj, hP'_deg⟩ := h_part
    (V' := ↥V') (by rwa [Fintype.card_coe])
    (ι := Fin (Fintype.card V)) (by rw [Fintype.card_fin, Fintype.card_coe]; exact hn_le)
    (fun i ↦ (G i).induce (V' : Set V)) hdeg_V'
  let P : Fin K → Finset V := fun j ↦ (P' j).map (Function.Embedding.subtype (· ∈ V'))
  have hP_sub : ∀ j, P j ⊆ V' := fun j x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hP_card : ∀ j, (P j).card = q := fun j ↦ by
    rw [Finset.card_map, hP'_card j, Fintype.card_coe]
  have hP_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_map (Function.Embedding.subtype (· ∈ V')) |>.mpr (hP'_disj j₁ j₂ hne)
  let W : Finset V := Finset.univ.biUnion P
  have hW_sub : W ⊆ V' := Finset.biUnion_subset.mpr fun j _ ↦ hP_sub j
  have hW_card : W.card = K * q := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hP_disj a b hab)]
    simp [hP_card]
  let P_W : Fin K → Finset ↥W := fun j ↦ (P j).subtype (· ∈ W)
  have hPW_map : ∀ j, (P_W j).map (Function.Embedding.subtype (· ∈ W)) = P j := fun j ↦ by
    rw [Finset.subtype_map, Finset.filter_eq_self]
    exact fun x hx ↦ Finset.subset_biUnion_of_mem P (Finset.mem_univ j) hx
  have hPW_card : ∀ j, (P_W j).card = q := fun j ↦ by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ W)), hPW_map j, hP_card j]
  have hPW_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P_W j₁) (P_W j₂) := fun j₁ j₂ hne ↦ by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact Finset.disjoint_left.mp (hP_disj j₁ j₂ hne)
      (Finset.mem_subtype.mp hu₁) (Finset.mem_subtype.mp hu₂)
  have hPW_union : Finset.univ.biUnion P_W = (Finset.univ : Finset ↥W) := by
    ext ⟨w, hw⟩
    simp only [P_W, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_subtype, iff_true]
    rcases Finset.mem_biUnion.mp hw with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hPW_bal : IsBalancedPartition (Finset.univ : Finset ↥W) K P_W := by
    rw [← hPW_union]
    exact isBalancedPartition_biUnion_of_card_eq hPW_card hPW_disj
  have hK_rpos : (0 : ℝ) < K := by positivity
  have hW_deg : ∀ (j : Fin K) (c : Fin (Fintype.card V)) (u : ↥W),
      (1 / 2 + α / 4) * (Fintype.card ↥W : ℝ) / K ≤
        ((G c).induce (W : Set V)).crossDegree (P_W j) u := fun j c u ↦ by
    rw [crossDegree_induce_eq, hPW_map j, Fintype.card_coe, hW_card]
    have hstep := hP'_deg j c ⟨u.1, hW_sub u.2⟩
    rw [crossDegree_induce_eq, Fintype.card_coe] at hstep
    have hlhs : (1 / 2 + α / 4) * ((K * q : ℕ) : ℝ) / K =
        (1 / 2 + (α / 2) / 2) * (q : ℝ) := by
      push_cast; field_simp [hK_rpos.ne']; ring
    rw [hlhs]
    exact hstep
  have hs_1le : 1 ≤ (1 - ε) * (q : ℝ) := (Nat.one_le_floor_iff _).mp hs_pos
  have hs_le_W : (s : ℝ) ≤ (1 - ε) * (Fintype.card ↥W : ℝ) / K := by
    rw [Fintype.card_coe, hW_card]
    have hfl : (s : ℝ) ≤ (1 - ε) * (q : ℝ) := Nat.floor_le (by linarith)
    have hrhs : (1 - ε) * ((K * q : ℕ) : ℝ) / K = (1 - ε) * (q : ℝ) := by
      push_cast; field_simp [hK_rpos.ne']
    rwa [hrhs]
  let χ_seg : Fin s → Fin (K - 1) → Fin (Fintype.card V) := fun i ↦
    colorRange (t + i.val * (K + 1) + 2) (K - 1) (seg_color_bound hK i.isLt ht_col)
  obtain ⟨paths_W, hpaths_W, hdisj_W⟩ := h_path
    (W := ↥W) (by rw [Fintype.card_coe, hW_card]; exact hn_path)
    (fun i ↦ (G i).induce (W : Set V)) P_W hPW_bal
    (fun j c ↦ ⟨fun x _ ↦ hW_deg _ c x, fun y _ ↦ hW_deg _ c y⟩) hs_le_W χ_seg
  let paths : Fin s → Fin (K - 1 + 1) → V := fun i r ↦ (paths_W i r).1
  have hpaths : ∀ i : Fin s, IsPatternPath G (χ_seg i) (paths i) := fun i ↦
    (isPatternPath_iff _ _ _).mpr
      ⟨Subtype.val_injective.comp (hpaths_W i).injective, fun r ↦ (hpaths_W i).adj r⟩
  have hpaths_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
      Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂)) :=
    fun i₁ i₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨r₁, rfl⟩ := (mem_patternPathVerts_iff _ _).mp hv₁
      obtain ⟨r₂, heq⟩ := (mem_patternPathVerts_iff _ _).mp hv₂
      exact Finset.disjoint_left.mp (hdisj_W i₁ i₂ hne)
        ((mem_patternPathVerts_iff _ _).mpr ⟨r₁, rfl⟩)
        ((mem_patternPathVerts_iff _ _).mpr ⟨r₂, Subtype.ext heq⟩)
  refine ⟨paths, hpaths, fun i v hv ↦ ?_, hpaths_disj, ?_⟩
  · obtain ⟨r, rfl⟩ := (mem_patternPathVerts_iff _ _).mp hv
    exact hW_sub (paths_W i r).2
  · rw [Finset.card_biUnion (fun a _ b _ hab ↦ hpaths_disj a b hab)]
    have hcard_each : ∀ i : Fin s, (patternPathVerts (paths i)).card = K := fun i ↦ by
      rw [card_patternPathVerts_of_injective (hpaths i).injective]; omega
    simp [hcard_each]

/-! ### 3. Cherry stitching of segment paths and residual `V'` sweep -/

private lemma finset_pair_union_sdiff_union {V : Type*} [DecidableEq V]
    (a b : V) (S T : Finset V) (hb : b ∈ S) :
    {a, b} ∪ ((S \ {b}) ∪ T) = {a} ∪ S ∪ T := by
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
  have h : v = b → v ∈ S := fun hv ↦ hv ▸ hb
  tauto

private lemma finset_pair_union_sdiff {V : Type*} [DecidableEq V]
    (a b : V) (S : Finset V) (hb : b ∈ S) :
    {a, b} ∪ (S \ {b}) = {a} ∪ S := by
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
  have h : v = b → v ∈ S := fun hv ↦ hv ▸ hb
  tauto

private lemma finset_sdiff_union_singleton_union {V : Type*} [DecidableEq V]
    (S T : Finset V) (b w : V) (hb : b ∈ S) :
    ((S \ {b}) ∪ T) ∪ {w} ∪ {b} = S ∪ insert w T := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
  have h : v = b → v ∈ S := fun hv ↦ hv ▸ hb
  tauto

private lemma finset_sdiff_union_singleton_eq_sdiff_insert {V : Type*} [DecidableEq V]
    (A B : Finset V) (b w : V) (hb : b ∈ A ∪ B) (hwA : w ∉ A) (hwB : w ∉ B) :
    ((A ∪ B) \ {b}) ∪ {b} = (A ∪ insert w B) \ {w} := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
  have h1 : v = b → v ∈ A ∨ v ∈ B := fun hv ↦ Finset.mem_union.mp (hv ▸ hb)
  have h2 : v = w → v ∉ A ∧ v ∉ B := fun hv ↦ ⟨hv ▸ hwA, hv ▸ hwB⟩
  tauto

private lemma finset_sdiff_union_singleton_cherry {V : Type*} [DecidableEq V]
    (A B : Finset V) (b w : V) (hb : b ∈ A ∪ B) :
    ((A ∪ B) \ {b}) ∪ {w} ∪ {b} = A ∪ insert w B := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
  have h1 : v = b → v ∈ A ∨ v ∈ B := fun hv ↦ Finset.mem_union.mp (hv ▸ hb)
  tauto

private def prefixPathUnion {V : Type*} [DecidableEq V] {s M : ℕ}
    (paths : Fin s → Fin (M + 1) → V) (m : ℕ) : Finset V :=
  ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < m)).biUnion
    (fun i ↦ patternPathVerts (paths i))

private lemma prefixPathUnion_one {V : Type*} [DecidableEq V] {s M : ℕ}
    (paths : Fin s → Fin (M + 1) → V) (hs : 1 ≤ s) :
    prefixPathUnion paths 1 = patternPathVerts (paths ⟨0, hs⟩) := by
  have hflt : (Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < 1) = {⟨0, hs⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ Fin.ext (by simp; omega), fun h ↦ by subst h; simp⟩
  rw [prefixPathUnion, hflt, Finset.singleton_biUnion]

private lemma prefixPathUnion_succ {V : Type*} [DecidableEq V] {s M : ℕ}
    (paths : Fin s → Fin (M + 1) → V) {m : ℕ} (hm : m < s) :
    prefixPathUnion paths (m + 1) =
      prefixPathUnion paths m ∪ patternPathVerts (paths ⟨m, hm⟩) := by
  have hflt : (Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < m + 1) =
      insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hi ↦ if h : i.val = m then Or.inl (Fin.ext h) else Or.inr (by omega),
      fun h ↦ h.elim (fun heq ↦ by subst heq; simp) (fun hlt ↦ by omega)⟩
  rw [prefixPathUnion, hflt, Finset.biUnion_insert, Finset.union_comm]
  rfl

private lemma disjoint_prefixPathUnion {V : Type*} [DecidableEq V] {s M : ℕ}
    {paths : Fin s → Fin (M + 1) → V}
    (hdisj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
      Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂)))
    {m : ℕ} (hm : m < s) :
    Disjoint (prefixPathUnion paths m) (patternPathVerts (paths ⟨m, hm⟩)) := by
  rw [prefixPathUnion, Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.mem_filter] at hi
  exact hdisj i ⟨m, hm⟩ (fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hi.2)

private lemma reservoir_forbidden_card_lt {V : Type*} [DecidableEq V]
    {Z Z_vis : Finset V} {z₁ z₂ : V} {r_γ : ℕ} {α : ℝ}
    (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz_ne : z₁ ≠ z₂)
    (hZ_vis : Z_vis ⊆ Z \ {z₁, z₂}) (hcard : Z_vis.card < r_γ)
    (hr_γ_lt : ((r_γ + 1 : ℕ) : ℝ) < α * (Z.card : ℝ)) :
    ((({z₁, z₂} ∪ Z_vis) ∩ Z).card : ℝ) < α * (Z.card : ℝ) := by
  have hpair_sub : ({z₁, z₂} : Finset V) ⊆ Z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hz₁
    · exact (Finset.mem_singleton.mp hx') ▸ hz₂
  have hsub : {z₁, z₂} ∪ Z_vis ⊆ Z :=
    Finset.union_subset hpair_sub (hZ_vis.trans Finset.sdiff_subset)
  have hdisj : Disjoint ({z₁, z₂} : Finset V) Z_vis := by
    rw [Finset.disjoint_left]
    intro x hx hxZ
    exact (Finset.mem_sdiff.mp (hZ_vis hxZ)).2 hx
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj,
    Finset.card_pair hz_ne]
  have hle : 2 + Z_vis.card ≤ r_γ + 1 := by omega
  exact (Nat.cast_le.mpr hle).trans_lt hr_γ_lt

private lemma stitch_segment_paths {V : Type*} [DecidableEq V] {N : ℕ} {α : ℝ}
    (G : Fin N → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {V' Z : Finset V} {z₁ z₂ : V} (t : ℕ) {s K r_γ : ℕ}
    (hK : 2 ≤ K) (hs_pos : 1 ≤ s) (hs_r : s ≤ r_γ)
    (hVZ : Disjoint V' Z) (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz_ne : z₁ ≠ z₂)
    (hZ_cross : ∀ (i : Fin N) (v : V), (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G i).crossDegree Z v)
    (hr_γ_lt : ((r_γ + 1 : ℕ) : ℝ) < α * (Z.card : ℝ))
    (ht_col : t + s * (K + 1) ≤ N)
    {paths : Fin s → Fin (K - 1 + 1) → V}
    (hpaths : ∀ i : Fin s,
      IsPatternPath G
        (colorRange (t + i.val * (K + 1) + 2) (K - 1) (seg_color_bound hK i.isLt ht_col))
        (paths i))
    (hpaths_sub : ∀ i : Fin s, patternPathVerts (paths i) ⊆ V')
    (hpaths_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
      Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) :
    ∀ (k : ℕ) (hk : k + 1 ≤ s),
      ∃ (p : Fin ((k + 1) * (K + 1) + 1) → V) (Z_m : Finset V),
        Z_m ⊆ Z \ {z₁, z₂} ∧
        Z_m.card = k + 1 ∧
        IsPatternPath G (colorRange t ((k + 1) * (K + 1)) (by
          have := Nat.mul_le_mul_right (K + 1) hk; omega)) p ∧
        p 0 = z₂ ∧
        p (Fin.last ((k + 1) * (K + 1))) = paths ⟨k, hk⟩ (Fin.last (K - 1)) ∧
        patternPathInternals p =
          (prefixPathUnion paths (k + 1) \ {paths ⟨k, hk⟩ (Fin.last (K - 1))}) ∪ Z_m := by
  intro k hk
  induction k with
  | zero =>
    let i₀ : Fin s := ⟨0, hs_pos⟩
    let p₀ := paths i₀
    have hp₀_sub : patternPathVerts p₀ ⊆ V' := hpaths_sub i₀
    have hx₀_mem : p₀ 0 ∈ V' := hp₀_sub ((mem_patternPathVerts_iff p₀ _).mpr ⟨0, rfl⟩)
    have hz₂_ne_x₀ : z₂ ≠ p₀ 0 := fun h ↦
      Finset.disjoint_left.mp hVZ (h ▸ hx₀_mem) hz₂
    have hU₀ := reservoir_forbidden_card_lt hz₁ hz₂ hz_ne (Finset.empty_subset _)
      (by simp; omega : (∅ : Finset V).card < r_γ) hr_γ_lt
    have hb₀ : t + (0 + 1) * (K + 1) ≤ N := by
      have := Nat.mul_le_mul_right (K + 1) hk; omega
    obtain ⟨w₀, p_ch, hw₀, hp_ch, hp_ch0, hp_chlast, hverts_ch, hint_ch⟩ :=
      exists_cherry_colorRange_step t G (by omega) Z ({z₁, z₂} ∪ ∅) hz₂_ne_x₀ hZ_cross hU₀
    rw [Finset.union_empty] at hw₀
    have hw₀_Z : w₀ ∈ Z \ {z₁, z₂} :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₀).1,
        fun h ↦ (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_union_left _ h)⟩
    have hinter : ∀ v, v ∈ patternPathVerts p_ch → v ∈ patternPathVerts p₀ → v = p₀ 0 := by
      intro v hv₁ hv₂
      have hvV' : v ∈ V' := hp₀_sub hv₂
      rw [hverts_ch, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv₁
      rcases hv₁ with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hVZ hvV' hz₂).elim
      · exact (Finset.disjoint_left.mp hVZ hvV' (Finset.mem_sdiff.mp hw₀_Z).1).elim
      · rfl
    have hp₀_col : IsPatternPath G (colorRange (t + 2) (K - 1) (by omega)) p₀ := by
      dsimp only [p₀]
      convert hpaths i₀ using 2
      simp [i₀]
    have happ := append_colorRange_paths G (by omega) (by omega)
      (hb := by omega) hp_ch hp₀_col hp_chlast hinter
    obtain ⟨p', hp', hp'0, hp'last, _, hp'int⟩ := isPatternPath_colorRange_cast G _
      (show 2 + (K - 1) = (0 + 1) * (K + 1) by omega) happ.1
    refine ⟨p', {w₀}, Finset.singleton_subset_iff.mpr hw₀_Z, Finset.card_singleton w₀,
      hp', hp'0.trans (happ.2.1.trans hp_ch0), hp'last.trans happ.2.2.1, ?_⟩
    rw [hp'int, happ.2.2.2, hint_ch, hp_chlast, prefixPathUnion_one paths hs_pos,
      Finset.union_assoc, patternPathInternals_union_start (by omega) (hpaths i₀).injective,
      Finset.union_comm {w₀}]
  | succ k ih =>
    let m : ℕ := k + 1
    obtain ⟨p_m, Z_m, hZ_m_sub, hZ_m_card, hp_m, hp_m0, hp_mlast, hp_mint⟩ :=
      ih (by omega)
    let u_m : V := paths ⟨k, by omega⟩ (Fin.last (K - 1))
    let i_next : Fin s := ⟨m, hk⟩
    let p_next := paths i_next
    have hu_m_pre : u_m ∈ prefixPathUnion paths m :=
      Finset.mem_biUnion.mpr ⟨⟨k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m]⟩,
        (mem_patternPathVerts_iff _ _).mpr ⟨Fin.last (K - 1), rfl⟩⟩
    have hpre_sub : prefixPathUnion paths m ⊆ V' :=
      Finset.biUnion_subset.mpr fun i _ ↦ hpaths_sub i
    have hdisj_pre_next : Disjoint (prefixPathUnion paths m) (patternPathVerts p_next) :=
      disjoint_prefixPathUnion hpaths_disj hk
    have hx_next_mem : p_next 0 ∈ patternPathVerts p_next :=
      (mem_patternPathVerts_iff _ _).mpr ⟨0, rfl⟩
    have hu_ne_x : u_m ≠ p_next 0 := fun h ↦
      Finset.disjoint_left.mp hdisj_pre_next hu_m_pre (h ▸ hx_next_mem)
    have hU_m := reservoir_forbidden_card_lt hz₁ hz₂ hz_ne hZ_m_sub
      (by omega : Z_m.card < r_γ) hr_γ_lt
    have hbm_col : t + (m + 1) * (K + 1) ≤ N := by
      have : (m + 1) * (K + 1) ≤ s * (K + 1) := Nat.mul_le_mul_right (K + 1) hk
      omega
    have hbm_eq : m * (K + 1) + (K + 1) = (m + 1) * (K + 1) := by ring
    obtain ⟨w_m, p_ch, hw_m, hp_ch, hp_ch0, hp_chlast, hverts_ch, hint_ch⟩ :=
      exists_cherry_colorRange_step (t + m * (K + 1)) G (by omega)
        Z ({z₁, z₂} ∪ Z_m) hu_ne_x hZ_cross hU_m
    have hw_m_Z : w_m ∈ Z \ {z₁, z₂} :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw_m).1,
        fun h ↦ (Finset.mem_sdiff.mp hw_m).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
    have hw_m_not_Zm : w_m ∉ Z_m := fun h ↦
      (Finset.mem_sdiff.mp hw_m).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hp_m_verts : patternPathVerts p_m = {z₂} ∪ prefixPathUnion paths m ∪ Z_m := by
      rw [patternPathVerts_eq_endpoints_union_internals p_m, hp_m0, hp_mlast, hp_mint]
      exact finset_pair_union_sdiff_union z₂ u_m (prefixPathUnion paths m) Z_m hu_m_pre
    have hinter₁ : ∀ v, v ∈ patternPathVerts p_m → v ∈ patternPathVerts p_ch → v = p_ch 0 := by
      intro v hv₁ hv₂
      rw [hp_m_verts] at hv₁
      rw [hverts_ch, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv₂
      rw [hp_ch0]
      rcases hv₂ with rfl | rfl | rfl
      · rfl
      · rcases Finset.mem_union.mp hv₁ with hv_left | hv_Zm
        · rcases Finset.mem_union.mp hv_left with hv_z2 | hv_pre
          · exact (Finset.mem_sdiff.mp hw_m_Z).2
              (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                (Finset.mem_singleton.mp hv_z2))) |>.elim
          · exact (Finset.disjoint_left.mp hVZ (hpre_sub hv_pre)
              (Finset.mem_sdiff.mp hw_m_Z).1).elim
        · exact (hw_m_not_Zm hv_Zm).elim
      · have hxV' : p_next 0 ∈ V' := hpaths_sub i_next hx_next_mem
        rcases Finset.mem_union.mp hv₁ with hv_left | hv_Zm
        · rcases Finset.mem_union.mp hv_left with hv_z2 | hv_pre
          · exact (Finset.disjoint_left.mp hVZ hxV'
              ((Finset.mem_singleton.mp hv_z2) ▸ hz₂)).elim
          · exact (Finset.disjoint_left.mp hdisj_pre_next hv_pre hx_next_mem).elim
        · exact (Finset.disjoint_left.mp hVZ hxV'
            (Finset.mem_sdiff.mp (hZ_m_sub hv_Zm)).1).elim
    have hmK_pos : 1 ≤ m * (K + 1) := by
      have : K + 1 ≤ m * (K + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have happ₁ := append_colorRange_paths G hmK_pos (by omega) (hb := by omega)
      hp_m hp_ch (hp_mlast.trans hp_ch0.symm) hinter₁
    let p_mid := patternPathAppend p_m p_ch
    have hp_mid_int : patternPathInternals p_mid =
        prefixPathUnion paths m ∪ insert w_m Z_m := by
      rw [happ₁.2.2.2, hp_mint, hint_ch, hp_mlast]
      exact finset_sdiff_union_singleton_union (prefixPathUnion paths m) Z_m u_m w_m hu_m_pre
    have hp_mid_verts : patternPathVerts p_mid =
        {z₂, p_next 0} ∪ prefixPathUnion paths m ∪ insert w_m Z_m := by
      rw [patternPathVerts_eq_endpoints_union_internals p_mid, hp_mid_int]
      dsimp only [p_mid]
      rw [happ₁.2.1, hp_m0, happ₁.2.2.1, hp_chlast, Finset.union_assoc]
    have hZ_next_sub : insert w_m Z_m ⊆ Z \ {z₁, z₂} :=
      Finset.insert_subset_iff.mpr ⟨hw_m_Z, hZ_m_sub⟩
    have hinter₂ : ∀ v, v ∈ patternPathVerts p_mid → v ∈ patternPathVerts p_next →
        v = p_next 0 := by
      intro v hv₁ hv₂
      have hvV' : v ∈ V' := hpaths_sub i_next hv₂
      rw [hp_mid_verts] at hv₁
      rcases Finset.mem_union.mp hv₁ with hv_left | hv_Z
      · rcases Finset.mem_union.mp hv_left with hv_end | hv_pre
        · rcases Finset.mem_insert.mp hv_end with rfl | hv_x
          · exact (Finset.disjoint_left.mp hVZ hvV' hz₂).elim
          · exact Finset.mem_singleton.mp hv_x
        · exact (Finset.disjoint_left.mp hdisj_pre_next hv_pre hv₂).elim
      · exact (Finset.disjoint_left.mp hVZ hvV'
          (Finset.mem_sdiff.mp (hZ_next_sub hv_Z)).1).elim
    have hp_next_col : IsPatternPath G
        (colorRange (t + (m * (K + 1) + 2)) (K - 1) (by omega)) p_next := by
      dsimp only [p_next]
      convert hpaths i_next using 2
    have happ₂ := append_colorRange_paths G (by omega) (by omega) (hb := by omega)
      happ₁.1 hp_next_col (happ₁.2.2.1.trans hp_chlast) hinter₂
    obtain ⟨p', hp', hp'0, hp'last, _, hp'int⟩ := isPatternPath_colorRange_cast G _
      (show (m * (K + 1) + 2) + (K - 1) = (m + 1) * (K + 1) by omega) happ₂.1
    refine ⟨p', insert w_m Z_m, hZ_next_sub,
      by rw [Finset.card_insert_of_notMem hw_m_not_Zm, hZ_m_card],
      hp', hp'0.trans (happ₂.2.1.trans (happ₁.2.1.trans hp_m0)),
      hp'last.trans happ₂.2.2.1, ?_⟩
    rw [hp'int, happ₂.2.2.2, hp_mid_int, happ₁.2.2.1, hp_chlast,
      prefixPathUnion_succ paths hk]
    have hunion_next : patternPathInternals p_next ∪ {p_next 0} =
        patternPathVerts p_next \ {p_next (Fin.last (K - 1))} :=
      patternPathInternals_union_start (by omega) (hpaths i_next).injective
    have hy_not_pre : p_next (Fin.last (K - 1)) ∉ prefixPathUnion paths m := fun h ↦
      Finset.disjoint_left.mp hdisj_pre_next h
        ((mem_patternPathVerts_iff _ _).mpr ⟨Fin.last (K - 1), rfl⟩)
    have hsplit : (prefixPathUnion paths m ∪ patternPathVerts p_next) \
        {p_next (Fin.last (K - 1))} =
        prefixPathUnion paths m ∪ (patternPathVerts p_next \ {p_next (Fin.last (K - 1))}) := by
      rw [Finset.union_sdiff_distrib,
        Finset.sdiff_singleton_eq_erase (p_next (Fin.last (K - 1))) (prefixPathUnion paths m),
        Finset.erase_eq_of_notMem hy_not_pre]
    rw [hsplit, ← hunion_next]
    ac_rfl

private def remPrefix {V : Type*} [DecidableEq V] {c : ℕ} (remVert : Fin c → V) (k : ℕ) :
    Finset V :=
  ((Finset.univ : Finset (Fin c)).filter (fun j ↦ j.val < k)).image remVert

private lemma remPrefix_zero {V : Type*} [DecidableEq V] {c : ℕ} (remVert : Fin c → V) :
    remPrefix remVert 0 = ∅ := by
  simp [remPrefix]

private lemma remPrefix_succ {V : Type*} [DecidableEq V] {c : ℕ} (remVert : Fin c → V)
    {k : ℕ} (hk : k < c) :
    remPrefix remVert (k + 1) = insert (remVert ⟨k, hk⟩) (remPrefix remVert k) := by
  have hflt : (Finset.univ : Finset (Fin c)).filter (fun j ↦ j.val < k + 1) =
      insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin c)).filter (fun j ↦ j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj ↦ if h : j.val = k then Or.inl (Fin.ext h) else Or.inr (by omega),
      fun h ↦ h.elim (fun heq ↦ by subst heq; simp) (fun hlt ↦ by omega)⟩
  rw [remPrefix, hflt, Finset.image_insert]
  rfl

private lemma sweep_sdiff_step {V : Type*} [DecidableEq V]
    (U P Z_k : Finset V) (cur v_k w_k : V)
    (hcur : cur ∈ U ∪ P) (hvU : v_k ∉ U) (hvP : v_k ∉ P) :
    (((U ∪ P) \ {cur}) ∪ Z_k) ∪ {w_k} ∪ {cur} =
      ((U ∪ insert v_k P) \ {v_k}) ∪ insert w_k Z_k := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
  have h1 : v = cur → v ∈ U ∨ v ∈ P := fun hv ↦ Finset.mem_union.mp (hv ▸ hcur)
  have h2 : v = v_k → v ∉ U ∧ v ∉ P := fun hv ↦ ⟨hv ▸ hvU, hv ▸ hvP⟩
  tauto

private lemma sweep_residual_vertices {V : Type*} [DecidableEq V] {N : ℕ} {α : ℝ}
    (G : Fin N → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {V' U_paths Z Z₁ : Finset V} {z₁ z₂ u_s : V} (t L₀ : ℕ) {s c r_γ : ℕ}
    (hL₀ : 1 ≤ L₀) (hc_pos : 1 ≤ c) (hsc_r : s + c ≤ r_γ)
    (hVZ : Disjoint V' Z) (hU_sub : U_paths ⊆ V') (hu_s : u_s ∈ U_paths)
    (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz_ne : z₁ ≠ z₂)
    (hZ₁_sub : Z₁ ⊆ Z \ {z₁, z₂}) (hZ₁_card : Z₁.card = s)
    (hrem_card : (V' \ U_paths).card = c)
    (hZ_cross : ∀ (i : Fin N) (v : V), (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G i).crossDegree Z v)
    (hr_γ_lt : ((r_γ + 1 : ℕ) : ℝ) < α * (Z.card : ℝ))
    (ht_col : t + (L₀ + 2 * c) ≤ N)
    {p₁ : Fin (L₀ + 1) → V}
    (hp₁ : IsPatternPath G (colorRange t L₀ (by omega)) p₁)
    (hp₁0 : p₁ 0 = z₂) (hp₁last : p₁ (Fin.last L₀) = u_s)
    (hp₁int : patternPathInternals p₁ = (U_paths \ {u_s}) ∪ Z₁) :
    ∃ (u_c : V) (p₂ : Fin (L₀ + 2 * c + 1) → V) (Z₂ : Finset V),
      u_c ∈ V' ∧
      Z₂ ⊆ Z \ {z₁, z₂} ∧
      Z₂.card = s + c ∧
      IsPatternPath G (colorRange t (L₀ + 2 * c) ht_col) p₂ ∧
      p₂ 0 = z₂ ∧
      p₂ (Fin.last (L₀ + 2 * c)) = u_c ∧
      patternPathInternals p₂ = (V' ∪ Z₂) \ {u_c} := by
  let e_rem : Fin c ≃ ↥(V' \ U_paths) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (V' \ U_paths)).trans hrem_card)).symm
  let remVert : Fin c → V := fun j ↦ (e_rem j).1
  have hrem_inj : Function.Injective remVert := Subtype.val_injective.comp e_rem.injective
  have hrem_mem : ∀ j : Fin c, remVert j ∈ V' \ U_paths := fun j ↦ (e_rem j).2
  have hrem_img : Finset.univ.image remVert = V' \ U_paths := by
    ext v
    simp only [remVert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hv⟩ ↦ hv ▸ (e_rem j).2,
      fun hv ↦ ⟨e_rem.symm ⟨v, hv⟩, congrArg Subtype.val (e_rem.apply_symm_apply ⟨v, hv⟩)⟩⟩
  let curAt : ∀ k : ℕ, k ≤ c → V := fun k hk ↦
    if hk0 : k = 0 then u_s else remVert ⟨k - 1, by omega⟩
  have hstep : ∀ (k : ℕ) (hk : k ≤ c),
      ∃ (p : Fin (L₀ + 2 * k + 1) → V) (Z_k : Finset V),
        Z_k ⊆ Z \ {z₁, z₂} ∧
        Z_k.card = s + k ∧
        IsPatternPath G (colorRange t (L₀ + 2 * k) (by omega)) p ∧
        p 0 = z₂ ∧
        p (Fin.last (L₀ + 2 * k)) = curAt k hk ∧
        patternPathInternals p = ((U_paths ∪ remPrefix remVert k) \ {curAt k hk}) ∪ Z_k := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨p₁, Z₁, hZ₁_sub, hZ₁_card, hp₁, hp₁0, hp₁last, by
        simpa [curAt, remPrefix_zero] using hp₁int⟩
    | succ k ih =>
      obtain ⟨p_k, Z_k, hZ_k_sub, hZ_k_card, hp_k, hp_k0, hp_klast, hp_kint⟩ := ih (by omega)
      let cur := curAt k (by omega)
      let v_k := remVert ⟨k, hk⟩
      have hcur_mem : cur ∈ U_paths ∪ remPrefix remVert k := by
        dsimp only [cur, curAt]
        split_ifs with hk0
        · exact Finset.mem_union_left _ hu_s
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩)
      have hv_k_not_U : v_k ∉ U_paths := (Finset.mem_sdiff.mp (hrem_mem ⟨k, hk⟩)).2
      have hv_k_not_pre : v_k ∉ remPrefix remVert k := by
        rw [remPrefix, Finset.mem_image]
        rintro ⟨j, hj, heq⟩
        have hjeq := hrem_inj heq
        have hjlt := (Finset.mem_filter.mp hj).2
        subst hjeq; exact Nat.lt_irrefl _ hjlt
      have hv_k_not_cov : v_k ∉ U_paths ∪ remPrefix remVert k := by
        rw [Finset.mem_union]; tauto
      have hcur_ne_v : cur ≠ v_k := fun h ↦ hv_k_not_cov (h ▸ hcur_mem)
      have hU_k := reservoir_forbidden_card_lt hz₁ hz₂ hz_ne hZ_k_sub
        (by omega : Z_k.card < r_γ) hr_γ_lt
      obtain ⟨w_k, p_ch, hw_k, hp_ch, hp_ch0, hp_chlast, hverts_ch, hint_ch⟩ :=
        exists_cherry_colorRange_step (t + (L₀ + 2 * k)) G (by omega)
          Z ({z₁, z₂} ∪ Z_k) hcur_ne_v hZ_cross hU_k
      have hw_k_Z : w_k ∈ Z \ {z₁, z₂} :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw_k).1,
          fun h ↦ (Finset.mem_sdiff.mp hw_k).2
            (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
      have hw_k_not_Zk : w_k ∉ Z_k := fun h ↦
        (Finset.mem_sdiff.mp hw_k).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hcov_sub : U_paths ∪ remPrefix remVert k ⊆ V' := by
        refine Finset.union_subset hU_sub ?_
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact (Finset.mem_sdiff.mp (hrem_mem j)).1
      have hp_k_verts : patternPathVerts p_k =
          {z₂} ∪ (U_paths ∪ remPrefix remVert k) ∪ Z_k := by
        rw [patternPathVerts_eq_endpoints_union_internals p_k, hp_k0, hp_klast, hp_kint]
        exact finset_pair_union_sdiff_union z₂ cur (U_paths ∪ remPrefix remVert k) Z_k hcur_mem
      have hinter : ∀ v, v ∈ patternPathVerts p_k → v ∈ patternPathVerts p_ch →
          v = p_ch 0 := by
        intro v hv₁ hv₂
        rw [hp_k_verts] at hv₁
        rw [hverts_ch, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv₂
        rw [hp_ch0]
        rcases hv₂ with rfl | rfl | rfl
        · rfl
        · rcases Finset.mem_union.mp hv₁ with hv_left | hv_Zk
          · rcases Finset.mem_union.mp hv_left with hv_z2 | hv_cov
            · exact (Finset.mem_sdiff.mp hw_k_Z).2
                (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                  (Finset.mem_singleton.mp hv_z2))) |>.elim
            · exact (Finset.disjoint_left.mp hVZ (hcov_sub hv_cov)
                (Finset.mem_sdiff.mp hw_k_Z).1).elim
          · exact (hw_k_not_Zk hv_Zk).elim
        · have hv_V' : v_k ∈ V' := (Finset.mem_sdiff.mp (hrem_mem ⟨k, hk⟩)).1
          rcases Finset.mem_union.mp hv₁ with hv_left | hv_Zk
          · rcases Finset.mem_union.mp hv_left with hv_z2 | hv_cov
            · exact (Finset.disjoint_left.mp hVZ hv_V'
                ((Finset.mem_singleton.mp hv_z2) ▸ hz₂)).elim
            · exact (hv_k_not_cov hv_cov).elim
          · exact (Finset.disjoint_left.mp hVZ hv_V'
              (Finset.mem_sdiff.mp (hZ_k_sub hv_Zk)).1).elim
      have happ := append_colorRange_paths G (by omega) (by omega) (hb := by omega)
        hp_k hp_ch (hp_klast.trans hp_ch0.symm) hinter
      obtain ⟨p', hp', hp'0, hp'last, _, hp'int⟩ := isPatternPath_colorRange_cast G _
        (show (L₀ + 2 * k) + 2 = L₀ + 2 * (k + 1) by omega) happ.1
      have hcur_succ : curAt (k + 1) hk = v_k := by simp [curAt, v_k]
      refine ⟨p', insert w_k Z_k, Finset.insert_subset_iff.mpr ⟨hw_k_Z, hZ_k_sub⟩,
        by rw [Finset.card_insert_of_notMem hw_k_not_Zk, hZ_k_card]; omega,
        hp', hp'0.trans (happ.2.1.trans hp_k0),
        hp'last.trans (happ.2.2.1.trans (hp_chlast.trans hcur_succ.symm)), ?_⟩
      rw [hp'int, happ.2.2.2, hp_kint, hint_ch, hp_klast, hcur_succ, remPrefix_succ remVert hk]
      exact sweep_sdiff_step U_paths (remPrefix remVert k) Z_k cur v_k w_k
        hcur_mem hv_k_not_U hv_k_not_pre
  obtain ⟨p₂, Z₂, hZ₂_sub, hZ₂_card, hp₂, hp₂0, hp₂last, hp₂int⟩ := hstep c le_rfl
  let u_c : V := curAt c le_rfl
  have hu_c_eq : u_c = remVert ⟨c - 1, by omega⟩ := by
    have hc0 : ¬ c = 0 := by omega
    simp only [u_c, curAt, hc0, ↓reduceDIte]
  have hu_c_V' : u_c ∈ V' := hu_c_eq ▸ (Finset.mem_sdiff.mp (hrem_mem ⟨c - 1, by omega⟩)).1
  have hpre_all : remPrefix remVert c = V' \ U_paths := by
    have hflt : (Finset.univ : Finset (Fin c)).filter (fun j ↦ j.val < c) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ j.isLt
    rw [remPrefix, hflt, hrem_img]
  have hunion_V' : U_paths ∪ remPrefix remVert c = V' := by
    rw [hpre_all, Finset.union_sdiff_of_subset hU_sub]
  have hu_c_not_Z₂ : u_c ∉ Z₂ := fun h ↦
    Finset.disjoint_left.mp hVZ hu_c_V' (Finset.mem_sdiff.mp (hZ₂_sub h)).1
  refine ⟨u_c, p₂, Z₂, hu_c_V', hZ₂_sub, hZ₂_card, hp₂, hp₂0, hp₂last, ?_⟩
  rw [hp₂int, hunion_V', Finset.union_sdiff_distrib,
    Finset.sdiff_singleton_eq_erase u_c Z₂, Finset.erase_eq_of_notMem hu_c_not_Z₂]

/-! ### 4. Greedy reservoir walk, closing cherry, and main complementary path theorem -/

private lemma extend_reservoir_greedy {V : Type*} [DecidableEq V] {N : ℕ} {α : ℝ}
    (G : Fin N → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {V' Z Z₂ : Finset V} {z₁ z₂ u_c : V} (t L₂ m₀ d_walk : ℕ) {r_γ : ℕ}
    (hα_lt : α < 1 / 2) (hL₂ : 1 ≤ L₂) (hd_r : m₀ + d_walk < r_γ)
    (hVZ : Disjoint V' Z) (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz_ne : z₁ ≠ z₂)
    (hu_c : u_c ∈ V' ∪ Z₂) (hZ₂_sub : Z₂ ⊆ Z \ {z₁, z₂}) (hZ₂_card : Z₂.card = m₀)
    (hZ_cross : ∀ (i : Fin N) (v : V), (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G i).crossDegree Z v)
    (hr_γ_lt : ((r_γ + 1 : ℕ) : ℝ) < α * (Z.card : ℝ))
    (ht_col : t + (L₂ + d_walk) ≤ N)
    {p₂ : Fin (L₂ + 1) → V}
    (hp₂ : IsPatternPath G (colorRange t L₂ (by omega)) p₂)
    (hp₂0 : p₂ 0 = z₂) (hp₂last : p₂ (Fin.last L₂) = u_c)
    (hp₂int : patternPathInternals p₂ = (V' ∪ Z₂) \ {u_c}) :
    ∃ (cur : V) (p₃ : Fin (L₂ + d_walk + 1) → V) (Z₃ : Finset V),
      cur ∈ V' ∪ Z₃ ∧
      Z₃ ⊆ Z \ {z₁, z₂} ∧
      Z₃.card = m₀ + d_walk ∧
      IsPatternPath G (colorRange t (L₂ + d_walk) ht_col) p₃ ∧
      p₃ 0 = z₂ ∧
      p₃ (Fin.last (L₂ + d_walk)) = cur ∧
      patternPathInternals p₃ = (V' ∪ Z₃) \ {cur} := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ d_walk),
      ∃ (cur : V) (p : Fin (L₂ + k + 1) → V) (Z_k : Finset V),
        cur ∈ V' ∪ Z_k ∧
        Z_k ⊆ Z \ {z₁, z₂} ∧
        Z_k.card = m₀ + k ∧
        IsPatternPath G (colorRange t (L₂ + k) (by omega)) p ∧
        p 0 = z₂ ∧
        p (Fin.last (L₂ + k)) = cur ∧
        patternPathInternals p = (V' ∪ Z_k) \ {cur} := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨u_c, p₂, Z₂, hu_c, hZ₂_sub, hZ₂_card, hp₂, hp₂0, hp₂last, hp₂int⟩
    | succ k ih =>
      obtain ⟨cur, p_k, Z_k, hcur, hZ_k_sub, hZ_k_card, hp_k, hp_k0, hp_klast, hp_kint⟩ :=
        ih (by omega)
      have hU_lt_α : ((({z₁, z₂} ∪ Z_k) ∩ Z).card : ℝ) < α * (Z.card : ℝ) :=
        reservoir_forbidden_card_lt hz₁ hz₂ hz_ne hZ_k_sub (by omega : Z_k.card < r_γ) hr_γ_lt
      have hU_lt_half : ((({z₁, z₂} ∪ Z_k) ∩ Z).card : ℝ) < (1 / 2 + α / 2) * (Z.card : ℝ) :=
        hU_lt_α.trans_le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      obtain ⟨w, p_e, hw, hp_e, hp_e0, hp_elast, hverts_e, hint_e⟩ :=
        exists_edge_colorRange_step (t + (L₂ + k)) G (by omega) Z ({z₁, z₂} ∪ Z_k) cur
          (hZ_cross _ cur) hU_lt_half
      have hw_Z : w ∈ Z \ {z₁, z₂} :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
          fun h ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)⟩
      have hw_not_Zk : w ∉ Z_k := fun h ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
      have hw_not_V' : w ∉ V' := fun h ↦
        Finset.disjoint_left.mp hVZ h (Finset.mem_sdiff.mp hw_Z).1
      have hp_k_verts : patternPathVerts p_k = {z₂} ∪ (V' ∪ Z_k) := by
        rw [patternPathVerts_eq_endpoints_union_internals p_k, hp_k0, hp_klast, hp_kint]
        exact finset_pair_union_sdiff z₂ cur (V' ∪ Z_k) hcur
      have hinter : ∀ v, v ∈ patternPathVerts p_k → v ∈ patternPathVerts p_e → v = p_e 0 := by
        intro v hv₁ hv₂
        rw [hp_k_verts] at hv₁
        rw [hverts_e, Finset.mem_insert, Finset.mem_singleton] at hv₂
        rw [hp_e0]
        rcases hv₂ with rfl | rfl
        · rfl
        · rcases Finset.mem_union.mp hv₁ with hv_z2 | hv_VZ
          · exact (Finset.mem_sdiff.mp hw_Z).2
              (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                (Finset.mem_singleton.mp hv_z2))) |>.elim
          · rcases Finset.mem_union.mp hv_VZ with hvV' | hvZk
            · exact (hw_not_V' hvV').elim
            · exact (hw_not_Zk hvZk).elim
      have happ := append_colorRange_paths G (by omega) (by omega) (hb := by omega)
        hp_k hp_e (hp_klast.trans hp_e0.symm) hinter
      obtain ⟨p', hp', hp'0, hp'last, _, hp'int⟩ := isPatternPath_colorRange_cast G _
        (show (L₂ + k) + 1 = L₂ + (k + 1) by omega) happ.1
      refine ⟨w, p', insert w Z_k,
        Finset.mem_union_right _ (Finset.mem_insert_self w Z_k),
        Finset.insert_subset_iff.mpr ⟨hw_Z, hZ_k_sub⟩,
        by rw [Finset.card_insert_of_notMem hw_not_Zk, hZ_k_card]; omega,
        hp', hp'0.trans (happ.2.1.trans hp_k0),
        hp'last.trans (happ.2.2.1.trans hp_elast), ?_⟩
      rw [hp'int, happ.2.2.2, hp_kint, hint_e, Finset.union_empty, hp_klast]
      exact finset_sdiff_union_singleton_eq_sdiff_insert V' Z_k cur w hcur hw_not_V' hw_not_Zk
  exact hstep d_walk le_rfl

/-- **Complementary long pattern path construction**: for every `0 < α < 1 / 2`, `ε > 0`, and
`K ≥ 2`, there exists `n₀ ≥ 1` such that on any finite vertex type `V` of size `n := Fintype.card V`
with an `n`-graph collection `G : Fin n → SimpleGraph V` of minimum degree at least
`(1 / 2 + α) n`, a reservoir `Z` of size `s_β + r_γ + 2` containing distinct `z₁, z₂`, and a
disjoint set `A` of size `a` with `a + Z.card ≤ (α / 2) n`, whenever the induced vertex set
`V' := Finset.univ \ (A ∪ Z)` and reservoir parameters satisfy `n₀ ≤ K * (V'.card / K)`,
`1 ≤ s` (`s := ⌊(1 - ε) * (V'.card / K)⌋₊`), `s + c + 1 ≤ r_γ` (`c := V'.card - s * K`), and
`r_γ + 1 < α * Z.card`, there exist an uncovered subset `Z' ⊆ Z \ {z₁, z₂}` of size `s_β` and a
pattern path `p_L` from `z₂` to `z₁` in consecutive colours `t, t + 1, …, n - 1`
(`t := a + s_β + 1`) covering `V'` and `(Z \ {z₁, z₂}) \ Z'` as its exact internal vertices. -/
theorem exists_complement_patternPath
    {α ε : ℝ} {K : ℕ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (hε_pos : 0 < ε) (hK : 2 ≤ K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
        {Z A : Finset V} {z₁ z₂ : V} {s_β r_γ a : ℕ},
        Disjoint A Z →
        z₁ ∈ Z →
        z₂ ∈ Z →
        z₁ ≠ z₂ →
        A.card = a →
        Z.card = s_β + r_γ + 2 →
        let V' : Finset V := Finset.univ \ (A ∪ Z)
        let q : ℕ := V'.card / K
        let s : ℕ := ⌊(1 - ε) * (q : ℝ)⌋₊
        let c : ℕ := V'.card - s * K
        let t : ℕ := a + s_β + 1
        (1 / 2 + α) * (Fintype.card V : ℝ) ≤ collectionMinDegree G →
        ((a + (s_β + r_γ + 2) : ℕ) : ℝ) ≤ (α / 2) * (Fintype.card V : ℝ) →
        (∀ (i : Fin (Fintype.card V)) (v : V),
          (1 / 2 + α / 2) * (Z.card : ℝ) ≤ (G i).crossDegree Z v) →
        n₀ ≤ K * q →
        1 ≤ s →
        s + c + 1 ≤ r_γ →
        ((r_γ + 1 : ℕ) : ℝ) < α * (Z.card : ℝ) →
        ∃ (Z' : Finset V) (p_L : Fin (Fintype.card V - t + 1) → V),
          Z' ⊆ Z \ {z₁, z₂} ∧
          Z'.card = s_β ∧
          IsPatternPath G
            (fun j : Fin (Fintype.card V - t) ↦ ⟨t + j.val, by omega⟩)
            p_L ∧
          p_L 0 = z₂ ∧
          p_L (Fin.last (Fintype.card V - t)) = z₁ ∧
          patternPathInternals p_L = V' ∪ ((Z \ {z₁, z₂}) \ Z') ∧
          patternPathVerts p_L = {z₁, z₂} ∪ V' ∪ ((Z \ {z₁, z₂}) \ Z') := by
  obtain ⟨n_part, h_part⟩ := exists_balanced_partition_crossDegree_ge.{u, 0}
    (α' := α / 2) (by linarith) hK
  obtain ⟨n_path, hn_path_pos, h_path⟩ := exists_pathCollection_of_balancedPartition.{u, 0}
    (α := α / 4) (by linarith) (by linarith) hε_pos hK
  refine ⟨max n_part n_path, hn_path_pos.trans (le_max_right _ _), ?_⟩
  intro V _ _ G _ Z A z₁ z₂ s_β r_γ a hAZ hz₁ hz₂ hz_ne hA_card hZ_card
    V' q s c t hmin_deg hAZ_small hZ_cross hn₀ hs_pos hr_γ_ge hr_γ_lt
  let n : ℕ := Fintype.card V
  have h4AZ : 4 * (a + (s_β + r_γ + 2)) ≤ n := by
    have h1 : (4 * (a + (s_β + r_γ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h1
  have hAZ_card : (A ∪ Z).card = a + (s_β + r_γ + 2) := by
    rw [Finset.card_union_of_disjoint hAZ, hA_card, hZ_card]
  have hV'_card : V'.card = n - (a + (s_β + r_γ + 2)) := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ Z))
    rw [Finset.card_univ, hAZ_card] at hadd
    dsimp only [V']; omega
  have hn_pos : 1 ≤ n := by omega
  have hV'_pos : 1 ≤ V'.card := by omega
  have hn_le_2V' : n ≤ 2 * V'.card := by omega
  have hVZ : Disjoint V' Z :=
    Finset.disjoint_left.mpr fun _ hv hz ↦
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hz)
  have hs_lt_q : s < q := by
    have h1 : 1 ≤ (1 - ε) * (q : ℝ) := (Nat.one_le_floor_iff _).mp hs_pos
    have hq_rpos : (0 : ℝ) < q := by
      by_contra hle; push Not at hle
      have hq0 : (q : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg q)
      rw [hq0, mul_zero] at h1; linarith
    exact (Nat.floor_lt (by linarith)).mpr (by nlinarith)
  have hsK_K_le : s * K + K ≤ V'.card := by
    have h1 : (s + 1) * K ≤ q * K := Nat.mul_le_mul_right K hs_lt_q
    have h2 : q * K ≤ V'.card := Nat.div_mul_le_self V'.card K
    linarith
  have hc_pos : 1 ≤ c := by dsimp only [c]; omega
  have hsK_c : s * K + c = V'.card := by dsimp only [c]; omega
  have hnt_eq : n - t = V'.card + r_γ + 1 := by dsimp only [t]; omega
  have ht_le_n : t + (V'.card + r_γ + 1) = n := by dsimp only [t]; omega
  have hsK1_eq : s * (K + 1) = s * K + s := by ring
  have hL₂_eq : s * (K + 1) + 2 * c = V'.card + (s + c) := by omega
  have hn_part : n_part ≤ V'.card :=
    ((le_max_left _ _).trans hn₀).trans (Nat.mul_div_le V'.card K)
  have hn_path : n_path ≤ K * q := (le_max_right _ _).trans hn₀
  have hdeg_V' := collectionMinDegree_induce_ge G hAZ hA_card hZ_card hn_pos hV'_pos
    hmin_deg hAZ_small
  obtain ⟨paths, hpaths, hpaths_sub, hpaths_disj, hU_paths_card⟩ :=
    exists_disjoint_segment_paths_in_sub hK h_part h_path G V' t
      hn_pos hn_le_2V' hdeg_V' hn_part hn_path hs_pos (by change t + s * (K + 1) ≤ n; omega)
  let U_paths : Finset V := Finset.univ.biUnion (fun i : Fin s ↦ patternPathVerts (paths i))
  have hU_eq_pre : prefixPathUnion paths s = U_paths := by
    have hflt : (Finset.univ : Finset (Fin s)).filter (fun i ↦ i.val < s) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ i.isLt
    rw [prefixPathUnion, hflt]
  have hU_sub : U_paths ⊆ V' := Finset.biUnion_subset.mpr fun i _ ↦ hpaths_sub i
  have hs_sub_add : s - 1 + 1 = s := by omega
  obtain ⟨p₁_raw, Z₁, hZ₁_sub, hZ₁_card, hp₁_raw, hp₁_raw0, hp₁_rawlast, hp₁_rawint⟩ :=
    stitch_segment_paths G t hK hs_pos (by omega) hVZ hz₁ hz₂ hz_ne hZ_cross hr_γ_lt
      (by change t + s * (K + 1) ≤ n; omega)
      hpaths hpaths_sub hpaths_disj (s - 1) (by omega)
  obtain ⟨p₁, hp₁, hp₁0, hp₁last, _, hp₁int⟩ :=
    isPatternPath_colorRange_cast G _ (show (s - 1 + 1) * (K + 1) = s * (K + 1) by
      rw [hs_sub_add]) hp₁_raw
  have hs_sub_lt : s - 1 < ⌊(1 - ε) * ((V'.card / K : ℕ) : ℝ)⌋₊ :=
    Nat.sub_lt hs_pos Nat.one_pos
  let u_s : V := paths ⟨s - 1, hs_sub_lt⟩ (Fin.last (K - 1))
  have hu_s : u_s ∈ U_paths := Finset.mem_biUnion.mpr ⟨⟨s - 1, hs_sub_lt⟩,
    Finset.mem_univ _, (mem_patternPathVerts_iff _ _).mpr ⟨Fin.last (K - 1), rfl⟩⟩
  have hpre_sub_add : prefixPathUnion paths (s - 1 + 1) = U_paths := by
    rw [hs_sub_add, hU_eq_pre]
  have hp₁int_clean : patternPathInternals p₁ = (U_paths \ {u_s}) ∪ Z₁ := by
    rw [hp₁int, hp₁_rawint, hpre_sub_add]
  have hrem_card : (V' \ U_paths).card = c := by
    have hadd := Finset.card_sdiff_add_card_eq_card hU_sub
    have hU_card : U_paths.card = s * K := hU_paths_card
    rw [hU_card] at hadd; omega
  have hL₀_pos : 1 ≤ s * (K + 1) := by omega
  obtain ⟨u_c, p₂, Z₂, hu_c_V', hZ₂_sub, hZ₂_card, hp₂, hp₂0, hp₂last, hp₂int⟩ :=
    sweep_residual_vertices (s := s) (r_γ := r_γ) G t (s * (K + 1)) hL₀_pos hc_pos (by omega)
      hVZ hU_sub hu_s hz₁ hz₂ hz_ne hZ₁_sub (by rw [hZ₁_card]; omega) hrem_card hZ_cross hr_γ_lt
      (by change t + (s * (K + 1) + 2 * c) ≤ n; omega)
      hp₁ (hp₁0.trans hp₁_raw0) (hp₁last.trans hp₁_rawlast) hp₁int_clean
  let d_walk : ℕ := r_γ - (s + c + 1)
  have hsc_d : (s + c) + d_walk = r_γ - 1 := by dsimp only [d_walk]; omega
  obtain ⟨cur, p₃, Z₃, hcur, hZ₃_sub, hZ₃_card, hp₃, hp₃0, hp₃last, hp₃int⟩ :=
    extend_reservoir_greedy G t (s * (K + 1) + 2 * c) (s + c) d_walk
      hα_lt (by omega) (by omega) hVZ hz₁ hz₂ hz_ne (Finset.mem_union_left _ hu_c_V')
      hZ₂_sub hZ₂_card hZ_cross hr_γ_lt
      (by change t + (s * (K + 1) + 2 * c + d_walk) ≤ n; omega)
      hp₂ hp₂0 hp₂last hp₂int
  have hcur_ne_z₁ : cur ≠ z₁ := by
    intro hcur_eq
    rw [hcur_eq] at hcur
    rcases Finset.mem_union.mp hcur with hzV' | hzZ₃
    · exact Finset.disjoint_left.mp hVZ hzV' hz₁
    · exact (Finset.mem_sdiff.mp (hZ₃_sub hzZ₃)).2 (Finset.mem_insert_self z₁ _)
  have hU₃ := reservoir_forbidden_card_lt hz₁ hz₂ hz_ne hZ₃_sub
    (by omega : Z₃.card < r_γ) hr_γ_lt
  obtain ⟨z_fin, p_fin, hz_fin, hp_fin, hp_fin0, hp_finlast, hverts_fin, hint_fin⟩ :=
    exists_cherry_colorRange_step (t + (s * (K + 1) + 2 * c + d_walk)) G
      (by change (t + (s * (K + 1) + 2 * c + d_walk)) + 2 ≤ n; omega)
      Z ({z₁, z₂} ∪ Z₃) hcur_ne_z₁ hZ_cross hU₃
  have hz_fin_Z : z_fin ∈ Z \ {z₁, z₂} :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_fin).1,
      fun h ↦ (Finset.mem_sdiff.mp hz_fin).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
  have hz_fin_not_Z₃ : z_fin ∉ Z₃ := fun h ↦
    (Finset.mem_sdiff.mp hz_fin).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hp₃_verts : patternPathVerts p₃ = {z₂} ∪ (V' ∪ Z₃) := by
    rw [patternPathVerts_eq_endpoints_union_internals p₃, hp₃0, hp₃last, hp₃int]
    exact finset_pair_union_sdiff z₂ cur (V' ∪ Z₃) hcur
  have hinter_fin : ∀ v, v ∈ patternPathVerts p₃ → v ∈ patternPathVerts p_fin → v = p_fin 0 := by
    intro v hv₁ hv₂
    rw [hp₃_verts] at hv₁
    rw [hverts_fin, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv₂
    rw [hp_fin0]
    rcases hv₂ with rfl | hv_zfin | hv_z₁
    · rfl
    · rw [hv_zfin] at hv₁
      rcases Finset.mem_union.mp hv₁ with hv_z2 | hv_VZ
      · exact (Finset.mem_sdiff.mp hz_fin_Z).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (Finset.mem_singleton.mp hv_z2))) |>.elim
      · rcases Finset.mem_union.mp hv_VZ with hvV' | hvZ₃
        · exact (Finset.disjoint_left.mp hVZ hvV' (Finset.mem_sdiff.mp hz_fin_Z).1).elim
        · exact (hz_fin_not_Z₃ hvZ₃).elim
    · rw [hv_z₁] at hv₁
      rcases Finset.mem_union.mp hv₁ with hv_z2 | hv_VZ
      · exact (hz_ne (Finset.mem_singleton.mp hv_z2)).elim
      · rcases Finset.mem_union.mp hv_VZ with hvV' | hvZ₃
        · exact (Finset.disjoint_left.mp hVZ hvV' hz₁).elim
        · exact ((Finset.mem_sdiff.mp (hZ₃_sub hvZ₃)).2 (Finset.mem_insert_self z₁ _)).elim
  have happ_fin := append_colorRange_paths G (by omega) (by omega)
    (hb := by change t + ((s * (K + 1) + 2 * c + d_walk) + 2) ≤ n; omega)
    hp₃ hp_fin (hp₃last.trans hp_fin0.symm) hinter_fin
  have hlen_eq : (s * (K + 1) + 2 * c + d_walk) + 2 = n - t := by omega
  obtain ⟨p_L, hp_L, hp_L0, hp_Llast, _, hp_Lint⟩ :=
    isPatternPath_colorRange_cast G _ hlen_eq happ_fin.1
  let Z_used : Finset V := insert z_fin Z₃
  have hZ_used_sub : Z_used ⊆ Z \ {z₁, z₂} :=
    Finset.insert_subset_iff.mpr ⟨hz_fin_Z, hZ₃_sub⟩
  have hZ_used_card : Z_used.card = r_γ := by
    rw [Finset.card_insert_of_notMem hz_fin_not_Z₃, hZ₃_card]
    omega
  let Z' : Finset V := (Z \ {z₁, z₂}) \ Z_used
  have hZ_inner_card : (Z \ {z₁, z₂}).card = s_β + r_γ := by
    have hpair_sub : ({z₁, z₂} : Finset V) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hz₁
      · exact (Finset.mem_singleton.mp hx') ▸ hz₂
    have hadd := Finset.card_sdiff_add_card_eq_card hpair_sub
    rw [Finset.card_pair hz_ne, hZ_card] at hadd
    omega
  have hZ'_card : Z'.card = s_β := by
    have hadd := Finset.card_sdiff_add_card_eq_card hZ_used_sub
    rw [hZ_inner_card, hZ_used_card] at hadd
    dsimp only [Z']; omega
  have hZ_sdiff_Z' : (Z \ {z₁, z₂}) \ Z' = Z_used :=
    Finset.sdiff_sdiff_eq_self hZ_used_sub
  have hp_L_int_eq : patternPathInternals p_L = V' ∪ ((Z \ {z₁, z₂}) \ Z') := by
    rw [hZ_sdiff_Z', hp_Lint, happ_fin.2.2.2, hp₃int, hint_fin, hp₃last]
    exact finset_sdiff_union_singleton_cherry V' Z₃ cur z_fin hcur
  have hp_L0_eq : p_L 0 = z₂ := hp_L0.trans (happ_fin.2.1.trans hp₃0)
  have hp_Llast_eq : p_L (Fin.last (n - t)) = z₁ :=
    hp_Llast.trans (happ_fin.2.2.1.trans hp_finlast)
  refine ⟨Z', p_L, Finset.sdiff_subset, hZ'_card, hp_L, hp_L0_eq, hp_Llast_eq, hp_L_int_eq, ?_⟩
  rw [patternPathVerts_eq_endpoints_union_internals p_L, hp_L0_eq, hp_Llast_eq,
    Finset.pair_comm z₂ z₁, hp_L_int_eq, ← Finset.union_assoc]

end Papers.arxiv_2310_04138
