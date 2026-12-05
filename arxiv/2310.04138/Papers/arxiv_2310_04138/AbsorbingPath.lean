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

public import PaperLib.Combinatorics.ExtremalGraphTheory.RobustBipartiteTemplate
public import PaperLib.Combinatorics.SimpleGraph.PatternCollection

import PaperLib.Combinatorics.ExtremalGraphTheory.RobustBipartiteMatching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Papers.arxiv_2310_04138.AbsorbingGadget
import Papers.arxiv_2310_04138.DegreePartition

/-!
# Robustly Matchable Bipartite Templates and Distributive Absorbing Paths

This module formalizes the robustly matchable bipartite template wrapper, its upper-ratio
counterexample at `β = 58`, and the distributive absorbing path lemma from *Universality for
transversal Hamilton cycles* under standard Lean axioms:

1. **Robustly matchable bipartite templates (`not_exists_robustlyMatchable_bipartite_fiftyEight`,
   `exists_robustlyMatchable_bipartite_template`)**: refutes unrestricted `β > 0` at `β = 58 > 57`
   and establishes existence across `0 < β ≤ 1`.
2. **Distributive absorbing path construction (`exists_absorbingPath_of_nat_params`,
   `exists_absorbingPath`, `exists_absorbingPath_two_floors`, `exists_absorbingPath_nonvacuous`)**:
   embeds `3s` pairwise disjoint bounded-size absorbing gadgets modelled on a robustly matchable
   bipartite template `B`, links them and `z₁, z₂ ∈ Z` via `3s + 1` disjoint cherries, and glues
   local absorbing paths along template matchings to absorb any `s`-subset `Z' ⊆ Z \ {z₁, z₂}`.

## Main declarations

- `Papers.arxiv_2310_04138.not_exists_robustlyMatchable_bipartite_fiftyEight`
- `Papers.arxiv_2310_04138.exists_robustlyMatchable_bipartite_template`
- `Papers.arxiv_2310_04138.exists_absorbingPath_of_nat_params`
- `Papers.arxiv_2310_04138.exists_absorbingPath`
- `Papers.arxiv_2310_04138.exists_absorbingPath_two_floors`
- `Papers.arxiv_2310_04138.exists_absorbingPath_nonvacuous`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:
- `\label{lemma:rmbg}` (lines 420–425): `not_exists_robustlyMatchable_bipartite_fiftyEight`,
  `exists_robustlyMatchable_bipartite_template`.
- `\label{lemma:abspath}` (lines 365–372, Figure 2 lines 503–508, Proof lines 510–545):
  `exists_absorbingPath_of_nat_params`, `exists_absorbingPath`, `exists_absorbingPath_two_floors`,
  `exists_absorbingPath_nonvacuous`.

## Formalization Notes

- `colour_patterns_arxiv.tex`, `\label{lemma:rmbg}` (lines
  420–422): states existence of a bipartite graph `B` on `(X, Y ∪ Z)` with `|X| = 3m`, `|Y| = 2m`,
  `|Z| = m + β m`, and `2 ≤ δ(B) ≤ Δ(B) ≤ 40` for unrestricted `β > 0`. Double-counting edges gives
  `2 (3m + ⌊β m⌋₊) ≤ e(B) ≤ 120 m`, impossible whenever `⌊β m⌋₊ > 57 m` (e.g. `β = 58 > 0` in
  `not_exists_robustlyMatchable_bipartite_fiftyEight`); restricting to `0 < β ≤ 1` restores the
  claim (`exists_robustlyMatchable_bipartite_template`).
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

/-! ### 1. Robustly Matchable Bipartite Templates and `β = 58` Counterexample -/

section RobustTemplate

/-- **Counterexample to unrestricted `β > 0` in Lemma 5.1**: at
`β = 58 > 57`, for every threshold `m₀ : ℕ`, there exists `m ≥ max m₀ 1` such that no finite
simple graph `B` and vertex tripartition `(X, Y, Z)` can satisfy
`IsRobustlyMatchableBipartite B X Y Z m ⌊(58 : ℝ) * m⌋₊`. -/
theorem not_exists_robustlyMatchable_bipartite_fiftyEight (m₀ : ℕ) :
    ∃ m : ℕ, max m₀ 1 ≤ m ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
        (X Y Z : Finset V),
        ¬ IsRobustlyMatchableBipartite B X Y Z m ⌊(58 : ℝ) * m⌋₊ := by
  obtain ⟨m₁, _, hm₁⟩ :=
    SimpleGraph.not_exists_robustlyMatchableBipartite_real_of_gt_57 (by norm_num : (57 : ℝ) < 58)
  exact ⟨max (max m₀ 1) m₁, le_max_left _ _, fun B _ X Y Z ↦ hm₁ (le_max_right _ _) B X Y Z⟩

/-- **Repaired Lemma 5.1 for `0 < β ≤ 1`**: for every `0 < β ≤ 1`, there
exists `m₀ ≥ 1` such that for every `m ≥ m₀`, there exists a robustly matchable bipartite graph
template `(B, X, Y, Z)` on `Fin (6 * m + ⌊β * m⌋₊)` with parameters `(m, ⌊β * m⌋₊)`. -/
theorem exists_robustlyMatchable_bipartite_template {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∃ (B : SimpleGraph (Fin (6 * m + ⌊β * m⌋₊))) (_ : DecidableRel B.Adj)
        (X Y Z : Finset (Fin (6 * m + ⌊β * m⌋₊))),
        IsRobustlyMatchableBipartite B X Y Z m ⌊β * m⌋₊ :=
  SimpleGraph.exists_robustlyMatchableBipartite hβ0 hβ1

end RobustTemplate

/-! ### 2. Distributive Absorption Construction and Lemma 3.1 -/

section AbsorbingPath

private lemma patternPathInternals_eq_sdiff_endpoints {V : Type*} [DecidableEq V] {t : ℕ}
    {p : Fin (t + 1) → V} (hp : Function.Injective p) :
    patternPathInternals p = patternPathVerts p \ {p 0, p (Fin.last t)} := by
  ext v
  simp only [mem_patternPathInternals_iff, Finset.mem_sdiff, mem_patternPathVerts_iff,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨i, ⟨hi0, hit⟩, rfl⟩
    refine ⟨⟨i, rfl⟩, fun h0 ↦ ?_, fun hlast ↦ ?_⟩
    · have h := congrArg Fin.val (hp h0); rw [Fin.val_zero] at h; omega
    · have h := congrArg Fin.val (hp hlast); rw [Fin.val_last] at h; omega
  · rintro ⟨⟨i, rfl⟩, hne0, hnelast⟩
    refine ⟨i, ⟨Nat.pos_of_ne_zero fun h ↦ hne0 (congrArg p (Fin.ext h)), ?_⟩, rfl⟩
    have hne : i.val ≠ t := fun h ↦ hnelast (congrArg p (Fin.ext h))
    omega

private lemma patternPathInternals_of_verts_eq {V : Type*} [DecidableEq V] {t : ℕ}
    {p : Fin (t + 1) → V} {z₁ z₂ : V} {S : Finset V}
    (hp : Function.Injective p) (hp0 : p 0 = z₁) (hplast : p (Fin.last t) = z₂)
    (hverts : patternPathVerts p = {z₁, z₂} ∪ S) (hz₁ : z₁ ∉ S) (hz₂ : z₂ ∉ S) :
    patternPathInternals p = S := by
  rw [patternPathInternals_eq_sdiff_endpoints hp, hp0, hplast, hverts]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ False.elim (h2 h)) id,
    fun hvS ↦ ⟨Or.inr hvS, fun h ↦ h.elim (fun e ↦ hz₁ (e ▸ hvS)) (fun e ↦ hz₂ (e ▸ hvS))⟩⟩

private lemma patternPathVerts_cherry {V : Type*} [DecidableEq V] (x z y : V) :
    patternPathVerts (![x, z, y] : Fin 3 → V) = {x, z, y} := by
  ext v
  simp only [mem_patternPathVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun h ↦ h.elim (fun e ↦ ⟨0, e.symm⟩)
      (fun h2 ↦ h2.elim (fun e ↦ ⟨1, e.symm⟩) (fun e ↦ ⟨2, e.symm⟩))⟩

private def prefixColor {t : ℕ} (M : ℕ) (h : M ≤ t) : Fin M → Fin t :=
  fun c ↦ ⟨c.val, by omega⟩

private def shiftColor {t : ℕ} (M K : ℕ) (h : M + K ≤ t) : Fin K → Fin t :=
  fun c ↦ ⟨M + c.val, by omega⟩

private lemma append_prefixColor_shiftColor {t M K : ℕ} (hM : M ≤ t) (hMK : M + K ≤ t) :
    Fin.append (prefixColor M hM) (shiftColor M K hMK) = prefixColor (M + K) hMK := by
  funext i
  by_cases hi : i.val < M
  · rw [show i = Fin.castAdd K ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left]; rfl
  · have hi' : i = Fin.natAdd M ⟨i.val - M, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hval : (Fin.append (prefixColor M hM) (shiftColor M K hMK) i).val = i.val := by
      rw [hi', Fin.append_right]
      simp only [shiftColor, Fin.val_natAdd]
    exact Fin.ext hval

private lemma append_prefix_patternPath {V : Type*} [DecidableEq V] {t M K : ℕ}
    {G : Fin t → SimpleGraph V} {hMK : M + K ≤ t}
    {p₁ : Fin (M + 1) → V} {p₂ : Fin (K + 1) → V}
    (hp₁ : IsPatternPath G (prefixColor M (by omega)) p₁)
    (hp₂ : IsPatternPath G (shiftColor M K hMK) p₂)
    (hglue : p₁ (Fin.last M) = p₂ 0)
    (hdisj : Disjoint (patternPathVerts p₁) (patternPathVerts p₂ \ {p₂ 0})) :
    IsPatternPath G (prefixColor (M + K) hMK) (patternPathAppend p₁ p₂) ∧
      patternPathAppend p₁ p₂ 0 = p₁ 0 ∧
      patternPathAppend p₁ p₂ (Fin.last (M + K)) = p₂ (Fin.last K) ∧
      patternPathVerts (patternPathAppend p₁ p₂) =
        patternPathVerts p₁ ∪ patternPathVerts p₂ := by
  have hmeet : ∀ i j, p₁ i = p₂ j → i = Fin.last M ∧ j = 0 := fun i j hij ↦ by
    have hj0 : p₂ j = p₂ 0 := by
      by_contra hne
      exact Finset.disjoint_left.mp hdisj ((mem_patternPathVerts_iff p₁ _).mpr ⟨i, rfl⟩)
        (hij ▸ Finset.mem_sdiff.mpr
          ⟨(mem_patternPathVerts_iff p₂ _).mpr ⟨j, rfl⟩, Finset.mem_singleton.not.mpr hne⟩)
    have hj_eq : j = 0 := hp₂.injective hj0
    subst hj_eq
    exact ⟨hp₁.injective (hij.trans hglue.symm), rfl⟩
  have happ := hp₁.append hp₂ hglue hmeet
  rw [append_prefixColor_shiftColor (by omega) hMK] at happ
  exact ⟨happ, patternPathAppend_zero p₁ p₂, patternPathAppend_last p₁ p₂ hglue,
    patternPathVerts_patternPathAppend p₁ p₂ hglue⟩

private lemma cast_prefix_patternPath {V : Type*} [DecidableEq V] {t M₁ M₂ : ℕ}
    {G : Fin t → SimpleGraph V} {hM₁ : M₁ ≤ t} (heq : M₁ = M₂)
    {p : Fin (M₁ + 1) → V} (hp : IsPatternPath G (prefixColor M₁ hM₁) p) :
    let e : Fin (M₂ + 1) ≃ Fin (M₁ + 1) := finCongr (by omega)
    IsPatternPath G (prefixColor M₂ (heq ▸ hM₁)) (p ∘ e) ∧
      (p ∘ e) 0 = p 0 ∧
      (p ∘ e) (Fin.last M₂) = p (Fin.last M₁) ∧
      patternPathVerts (p ∘ e) = patternPathVerts p := by
  subst heq
  exact ⟨hp, rfl, rfl, rfl⟩

private lemma isPatternPath_id_of_prefixColor {V : Type*} [DecidableEq V] {t M : ℕ}
    {G : Fin t → SimpleGraph V} {hM : M ≤ t} (heq : M = t)
    {p : Fin (M + 1) → V} (hp : IsPatternPath G (prefixColor M hM) p) :
    ∃ p' : Fin (t + 1) → V,
      IsPatternPath G id p' ∧ p' 0 = p 0 ∧
        p' (Fin.last t) = p (Fin.last M) ∧ patternPathVerts p' = patternPathVerts p := by
  subst heq
  have hid : prefixColor M hM = id := by funext c; ext; rfl
  rw [hid] at hp
  exact ⟨p, hp, rfl, rfl, rfl⟩

private def colorOffset {m : ℕ} (d : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => colorOffset d k + if h : k < m then 4 * d ⟨k, h⟩ else 0

private lemma colorOffset_succ_of_lt {m : ℕ} (d : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    colorOffset d (k + 1) = colorOffset d k + 4 * d ⟨k, hk⟩ := by
  simp only [colorOffset, hk, ↓reduceDIte]

private lemma colorOffset_val_succ {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    colorOffset d (i.val + 1) = colorOffset d i.val + 4 * d i := by
  rw [colorOffset_succ_of_lt d i.isLt, Fin.eta]

private lemma colorOffset_mono {m : ℕ} (d : Fin m → ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    colorOffset d k₁ ≤ colorOffset d k₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih => simp only [colorOffset]; omega

private lemma gadget_end_le {m t : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 2 ≤ d i)
    (ht : colorOffset d m + 2 ≤ t) (i : Fin m) :
    (colorOffset d i.val + 2) + (4 * (d i - 1) + 2) ≤ t := by
  have hmono := colorOffset_mono d (by omega : i.val + 1 ≤ m)
  rw [colorOffset_val_succ d i] at hmono
  have hd2 := hd i
  omega

private lemma colorOffset_eq_sum_filter {m : ℕ} (d : Fin m → ℕ) :
    ∀ k ≤ m, colorOffset d k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), 4 * d i := by
  intro k hk
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin m ↦ i.val < 0) = ∅ := by ext i; simp
    rw [colorOffset, hempty, Finset.sum_empty]
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rw [colorOffset_succ_of_lt d hk_lt, ih (le_of_lt hk_lt)]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val < k + 1) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin m ↦ i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hi ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim
        (fun heq ↦ Or.inl (Fin.ext heq)) Or.inr,
        fun h ↦ h.elim (fun e ↦ by subst e; exact Nat.lt_succ_self k) (by omega)⟩
    have hnotMem : (⟨k, hk_lt⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotMem, add_comm]

private lemma colorOffset_self {m : ℕ} (d : Fin m → ℕ) :
    colorOffset d m = 4 * ∑ i : Fin m, d i := by
  rw [colorOffset_eq_sum_filter d m le_rfl]
  have huniv : Finset.univ.filter (fun i : Fin m ↦ i.val < m) = Finset.univ := by ext i; simp
  rw [huniv, Finset.mul_sum]

private lemma collectionMinDegree_comp_ge {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁]
    [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (G : ι₁ → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] (f : ι₂ → ι₁) {c : ℝ}
    (hc : c ≤ collectionMinDegree G) :
    c ≤ collectionMinDegree (fun j ↦ G (f j)) := by
  rw [le_collectionMinDegree_real_iff] at hc ⊢
  exact fun j ↦ hc (f j)

private lemma crossDegree_univ_eq_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.crossDegree Finset.univ v = H.degree v := by
  classical
  have h := degree_eq_crossDegree_add_crossDegree_compl H Finset.univ v
  have h0 : H.crossDegree (Finset.univ : Finset V)ᶜ v = 0 := by
    rw [Finset.compl_univ]
    exact Nat.eq_zero_of_le_zero ((H.crossDegree_le_card ∅ v).trans (by simp))
  omega

private lemma exists_template_matching_injection {V : Type*} [DecidableEq V]
    {s r : ℕ} {B : SimpleGraph (Fin (6 * s + r))} [DecidableRel B.Adj]
    {X₀ Y₀ Z₀ : Finset (Fin (6 * s + r))}
    (hB : IsRobustlyMatchableBipartite B X₀ Y₀ Z₀ s r) (eX : Fin (3 * s) ≃ ↥X₀)
    {Y Z_rem : Finset V} (hYcard : Y.card = 2 * s) (hZcard : Z_rem.card = s + r)
    (hYZ_disj : Disjoint Y Z_rem) :
    ∃ L : Fin (3 * s) → Finset V,
      (∀ i, L i ⊆ Y ∪ Z_rem) ∧
      (∀ i, (L i).card = B.degree (eX i).1) ∧
      (∀ Z' ⊆ Z_rem, Z'.card = s →
        ∃ w : Fin (3 * s) → V,
          Function.Injective w ∧ (∀ i, w i ∈ L i) ∧ Finset.univ.image w = Y ∪ Z') := by
  let eY : ↥Y₀ ≃ ↥Y := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hB.card_y, hYcard])
  let eZ : ↥Z₀ ≃ ↥Z_rem := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hB.card_z, hZcard])
  have mem_Z₀ : ∀ u : ↥(Y₀ ∪ Z₀), u.1 ∉ Y₀ → u.1 ∈ Z₀ := fun u hu ↦
    (Finset.mem_union.mp u.2).elim (fun h ↦ False.elim (hu h)) id
  let φ_fun : ↥(Y₀ ∪ Z₀) → V := fun u ↦
    if hu : u.1 ∈ Y₀ then (eY ⟨u.1, hu⟩).1 else (eZ ⟨u.1, mem_Z₀ u hu⟩).1
  let φ : ↥(Y₀ ∪ Z₀) ↪ V :=
    { toFun := φ_fun
      inj' := fun u₁ u₂ heq ↦ by
        dsimp only [φ_fun] at heq
        by_cases h1 : u₁.1 ∈ Y₀ <;> by_cases h2 : u₂.1 ∈ Y₀
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hsub := eY.injective (Subtype.ext heq)
          injection hsub with hv; exact Subtype.ext hv
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact False.elim (Finset.disjoint_left.mp hYZ_disj (eY _).2 (heq ▸ (eZ _).2))
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact False.elim (Finset.disjoint_left.mp hYZ_disj (heq ▸ (eY _).2) (eZ _).2)
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hsub := eZ.injective (Subtype.ext heq)
          injection hsub with hv; exact Subtype.ext hv }
  let N₀ : Fin (3 * s) → Finset ↥(Y₀ ∪ Z₀) :=
    fun i ↦ Finset.univ.filter (fun u : ↥(Y₀ ∪ Z₀) ↦ B.Adj (eX i).1 u.1)
  refine ⟨fun i ↦ (N₀ i).map φ, fun i v hv ↦ ?_, fun i ↦ ?_, fun Z' hZ'sub hZ'card ↦ ?_⟩
  · rcases Finset.mem_map.mp hv with ⟨u, -, rfl⟩
    change φ_fun u ∈ Y ∪ Z_rem; dsimp only [φ_fun]
    split_ifs with hu
    · exact Finset.mem_union_left _ (eY ⟨u.1, hu⟩).2
    · exact Finset.mem_union_right _ (eZ ⟨u.1, mem_Z₀ u hu⟩).2
  · rw [Finset.card_map, hB.degree_eq_crossDegree_of_mem_x (eX i).2, SimpleGraph.crossDegree_def]
    have hmap : (N₀ i).map (Function.Embedding.subtype _) =
        B.crossNeighbors (Y₀ ∪ Z₀) (eX i).1 := by
      ext v
      simp only [N₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, SimpleGraph.mem_crossNeighbors_iff]
      exact ⟨fun ⟨u, hadj, huv⟩ ↦ ⟨huv ▸ u.2, huv ▸ hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩
    rw [← hmap, Finset.card_map]
  · let gZ' : ↥Z' ↪ Fin (6 * s + r) :=
      { toFun := fun z ↦ (eZ.symm ⟨z.1, hZ'sub z.2⟩).1
        inj' := fun z₁ z₂ h ↦ by
          have hsub := eZ.symm.injective (Subtype.ext h)
          injection hsub with hv; exact Subtype.ext hv }
    let Z'₀ : Finset (Fin (6 * s + r)) := Finset.univ.map gZ'
    have hZ'₀_sub : Z'₀ ⊆ Z₀ := fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨z, -, rfl⟩
      exact (eZ.symm ⟨z.1, hZ'sub z.2⟩).2
    have hZ'₀_card : Z'₀.card = s := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, hZ'card]
    obtain ⟨mat, hmat⟩ :=
      SimpleGraph.exists_robustlyMatchableBipartite_keep_subset hB hZ'₀_sub hZ'₀_card
    have hsub_yz : Y₀ ∪ Z'₀ ⊆ Y₀ ∪ Z₀ := Finset.union_subset_union_right hZ'₀_sub
    let u_of : Fin (3 * s) → ↥(Y₀ ∪ Z₀) := fun i ↦ ⟨(mat (eX i)).1, hsub_yz (mat (eX i)).2⟩
    let w : Fin (3 * s) → V := fun i ↦ φ (u_of i)
    have hw_inj : Function.Injective w := fun i₁ i₂ h ↦ by
      have hu := φ.injective h
      injection hu with hv
      exact eX.injective (mat.injective (Subtype.ext hv))
    refine ⟨w, hw_inj, fun i ↦ Finset.mem_map.mpr
      ⟨u_of i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmat (eX i)⟩, rfl⟩, ?_⟩
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
      change φ_fun (u_of i) ∈ Y ∪ Z'; dsimp only [φ_fun]
      split_ifs with hu
      · exact Finset.mem_union_left _ (eY ⟨(u_of i).1, hu⟩).2
      · have hz_mem : (u_of i).1 ∈ Z'₀ :=
          (Finset.mem_union.mp (mat (eX i)).2).elim (fun h ↦ False.elim (hu h)) id
        rcases Finset.mem_map.mp hz_mem with ⟨z, -, hz_eq⟩
        have heZ : eZ ⟨(u_of i).1, mem_Z₀ (u_of i) hu⟩ = ⟨z.1, hZ'sub z.2⟩ := by
          rw [show (⟨(u_of i).1, mem_Z₀ (u_of i) hu⟩ : ↥Z₀) =
            eZ.symm ⟨z.1, hZ'sub z.2⟩ from Subtype.ext hz_eq.symm, eZ.apply_symm_apply]
        exact Finset.mem_union_right _ ((Subtype.ext_iff.mp heZ).symm ▸ z.2)
    · rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (hYZ_disj.mono_right hZ'sub), hYcard, hZ'card]
      omega

private lemma exists_disjoint_gadget_family {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} {m t : ℕ} {d : Fin m → ℕ}
    (hn_gag_prop : ∀ {ℓ : ℕ}, ℓ ≤ 40 →
      ∀ (G' : Fin (4 * ℓ + 2) → SimpleGraph V) [∀ i, DecidableRel (G' i).Adj],
        (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G' →
        ∀ (U L : Finset V), (U.card : ℝ) ≤ α * Fintype.card V / 4 → L.card = ℓ + 1 →
          ∃ (R : Finset V) (x y : V), Disjoint R (U ∪ L) ∧ IsAbsorbingGadget G' L R x y)
    (hd_lo : ∀ i, 2 ≤ d i) (hd_hi : ∀ i, d i ≤ 40)
    (ht_bound : colorOffset d m + 2 ≤ t)
    (G : Fin t → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hdeg : (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G)
    (U₀ : Finset V) (hU₀_card : ((U₀.card + 160 * m : ℕ) : ℝ) ≤ α * Fintype.card V / 4)
    (L : Fin m → Finset V) (hL_card : ∀ i, (L i).card = d i) :
    ∃ (R : Fin m → Finset V) (x_in y_out : Fin m → V),
      (∀ i, Disjoint (R i) U₀) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (R i₁) (R i₂)) ∧
      (∀ i : Fin m,
        IsAbsorbingGadget
          (fun c ↦ G (shiftColor (colorOffset d i.val + 2) (4 * (d i - 1) + 2)
            (gadget_end_le hd_lo ht_bound i) c))
          (L i) (R i) (x_in i) (y_out i)) := by
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp (by omega)
  suffices hrec : ∀ k (hk : k ≤ m),
      ∃ (R : Fin k → Finset V) (x_in y_out : Fin k → V),
        (∀ j : Fin k, Disjoint (R j) U₀) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (R j₁) (R j₂)) ∧
        (∀ j : Fin k,
          let jm : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          IsAbsorbingGadget
            (fun c ↦ G (shiftColor (colorOffset d jm.val + 2) (4 * (d jm - 1) + 2)
              (gadget_end_le hd_lo ht_bound jm) c))
            (L jm) (R j) (x_in j) (y_out j)) by
    exact hrec m le_rfl
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨R', x', y', hR'_U₀, hR'_disj, hR'_gag⟩ := ih (le_of_lt hk)
    let ik : Fin m := ⟨k, hk⟩
    let U : Finset V := U₀ ∪ Finset.univ.biUnion R'
    have hU_card : (U.card : ℝ) ≤ α * Fintype.card V / 4 := by
      have hbi : (Finset.univ.biUnion R').card ≤ 160 * k := by
        calc (Finset.univ.biUnion R').card
            ≤ ∑ j : Fin k, (R' j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin k, 160 := Finset.sum_le_sum fun j _ ↦ by
              let jm : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt hk)⟩
              have hcard := (hR'_gag j).card_right
              have h40 := hd_hi jm
              dsimp only [jm] at hcard h40
              omega
          _ = 160 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hU_nat : U.card ≤ U₀.card + 160 * m := (Finset.card_union_le _ _).trans (by omega)
      exact (Nat.cast_le.mpr hU_nat).trans hU₀_card
    let G_sub : Fin (4 * (d ik - 1) + 2) → SimpleGraph V :=
      fun c ↦ G (shiftColor (colorOffset d ik.val + 2) (4 * (d ik - 1) + 2)
        (gadget_end_le hd_lo ht_bound ik) c)
    have : Nonempty (Fin (4 * (d ik - 1) + 2)) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨Rk, xk, yk, hRk_disj, hRk_gag⟩ :=
      hn_gag_prop (ℓ := d ik - 1) (by have := hd_hi ik; omega) G_sub
        (collectionMinDegree_comp_ge G _ hdeg) U (L ik) hU_card
        (by rw [hL_card ik]; have := hd_lo ik; omega)
    refine ⟨fun j ↦ if hj : j.val < k then R' ⟨j.val, hj⟩ else Rk,
      fun j ↦ if hj : j.val < k then x' ⟨j.val, hj⟩ else xk,
      fun j ↦ if hj : j.val < k then y' ⟨j.val, hj⟩ else yk,
      fun j ↦ ?_, fun j₁ j₂ hj_ne ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; split_ifs with hj
      · exact hR'_U₀ ⟨j.val, hj⟩
      · exact hRk_disj.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    · dsimp only
      by_cases h1 : j₁.val < k <;> by_cases h2 : j₂.val < k
      · simp only [h1, h2, ↓reduceDIte]
        exact hR'_disj _ _ fun h ↦ by injection h with hv; exact hj_ne (Fin.ext hv)
      · simp only [h1, h2, ↓reduceDIte]
        exact (hRk_disj.mono_right ((Finset.subset_biUnion_of_mem R'
          (Finset.mem_univ ⟨j₁.val, h1⟩)).trans
            (Finset.subset_union_right.trans Finset.subset_union_left))).symm
      · simp only [h1, h2, ↓reduceDIte]
        exact hRk_disj.mono_right ((Finset.subset_biUnion_of_mem R'
          (Finset.mem_univ ⟨j₂.val, h2⟩)).trans
            (Finset.subset_union_right.trans Finset.subset_union_left))
      · exact False.elim (hj_ne (Fin.ext (by omega)))
    · dsimp only
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte]
        exact hR'_gag ⟨j.val, hj⟩
      · rcases j with ⟨jval, hjlt⟩
        simp only [hj, ↓reduceDIte]
        have hjeq : jval = k := by dsimp only at hj; omega
        subst hjeq
        exact hRk_gag

private def cherryLeft {V : Type*} {m : ℕ} (z₁ : V) (y_out : Fin m → V) (k : Fin (m + 1)) : V :=
  if hk : k.val = 0 then z₁ else y_out ⟨k.val - 1, by omega⟩

private def cherryRight {V : Type*} {m : ℕ} (z₂ : V) (x_in : Fin m → V) (k : Fin (m + 1)) : V :=
  if hk : k.val < m then x_in ⟨k.val, hk⟩ else z₂

private lemma exists_cherry_midpoints {V : Type*} [Fintype V]
    {α : ℝ} {m t : ℕ} {d : Fin m → ℕ} (hα0 : 0 < α)
    (ht_bound : colorOffset d m + 2 ≤ t)
    (G : Fin t → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hdeg : (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G)
    (F : Finset V) (hF_card : ((F.card + m : ℕ) : ℝ) < α * Fintype.card V)
    {z₁ z₂ : V} {x_in y_out : Fin m → V}
    (hne : ∀ k : Fin (m + 1), cherryLeft z₁ y_out k ≠ cherryRight z₂ x_in k) :
    ∃ mid : Fin (m + 1) → V,
      (∀ k, mid k ∉ F) ∧
      Function.Injective mid ∧
      (∀ k : Fin (m + 1),
        IsPatternPath G (shiftColor (colorOffset d k.val) 2 (by
          have hmono := colorOffset_mono d (Nat.lt_succ_iff.mp k.isLt); omega))
          ![cherryLeft z₁ y_out k, mid k, cherryRight z₂ x_in k]) := by
  classical
  have hcross : ∀ (c : Fin t) (v : V),
      (1 / 2 + α / 2) * (Finset.univ : Finset V).card ≤ (G c).crossDegree Finset.univ v := by
    intro c v
    rw [Finset.card_univ, crossDegree_univ_eq_degree]
    exact ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hdeg).trans
      (Nat.cast_le.mpr (collectionMinDegree_le_degree G c v))
  suffices hrec : ∀ r (hr : r ≤ m + 1),
      ∃ mid : Fin r → V,
        (∀ j : Fin r, mid j ∉ F) ∧
        Function.Injective mid ∧
        (∀ j : Fin r,
          IsPatternPath G (shiftColor (colorOffset d j.val) 2 (by
            have hmono := colorOffset_mono d (by omega : j.val ≤ m); omega))
            ![cherryLeft z₁ y_out ⟨j.val, lt_of_lt_of_le j.isLt hr⟩,
              mid j,
              cherryRight z₂ x_in ⟨j.val, lt_of_lt_of_le j.isLt hr⟩]) by
    exact hrec (m + 1) le_rfl
  intro r hr
  induction r with
  | zero =>
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨mid', hmid'_F, hmid'_inj, hmid'_path⟩ := ih (le_of_lt hr)
    let kr : Fin (m + 1) := ⟨r, hr⟩
    let U : Finset V := F ∪ Finset.univ.image mid'
    have hU_lt : ((U ∩ Finset.univ).card : ℝ) < α * (Finset.univ : Finset V).card := by
      rw [Finset.inter_univ, Finset.card_univ]
      have hU_nat : U.card ≤ F.card + m := by
        calc U.card
            ≤ F.card + (Finset.univ.image mid').card := Finset.card_union_le _ _
          _ ≤ F.card + (Finset.univ : Finset (Fin r)).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = F.card + r := by rw [Finset.card_univ, Fintype.card_fin]
          _ ≤ F.card + m := by omega
      exact (Nat.cast_le.mpr hU_nat).trans_lt hF_card
    have hc_bound : colorOffset d r + 2 ≤ t := by
      have hmono := colorOffset_mono d (by omega : r ≤ m); omega
    let c₁ : Fin t := ⟨colorOffset d r, by omega⟩
    let c₂ : Fin t := ⟨colorOffset d r + 1, by omega⟩
    obtain ⟨z_mid, hz_mem, hz_path⟩ := exists_cherry_patternPath G Finset.univ U c₁ c₂ (hne kr)
      (hcross c₁ _) (hcross c₂ _) hU_lt
    have hz_notU : z_mid ∉ U := fun hU ↦
      (Finset.mem_sdiff.mp hz_mem).2 (Finset.mem_union_left _ hU)
    have hcol_eq : (![c₁, c₂] : Fin 2 → Fin t) = shiftColor (colorOffset d r) 2 hc_bound := by
      funext c; fin_cases c <;> ext <;> simp [c₁, c₂, shiftColor]
    rw [hcol_eq] at hz_path
    refine ⟨fun j ↦ if hj : j.val < r then mid' ⟨j.val, hj⟩ else z_mid,
      fun j ↦ ?_, fun j₁ j₂ hj_eq ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; split_ifs with hj
      · exact hmid'_F ⟨j.val, hj⟩
      · exact fun hF ↦ hz_notU (Finset.mem_union_left _ hF)
    · dsimp only at hj_eq
      by_cases h1 : j₁.val < r <;> by_cases h2 : j₂.val < r
      · simp only [h1, h2, ↓reduceDIte] at hj_eq
        have hm := hmid'_inj hj_eq
        injection hm with hv; exact Fin.ext hv
      · simp only [h1, h2, ↓reduceDIte] at hj_eq
        exact False.elim (hz_notU (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, hj_eq⟩)))
      · simp only [h1, h2, ↓reduceDIte] at hj_eq
        exact False.elim (hz_notU (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨j₂.val, h2⟩, Finset.mem_univ _, hj_eq.symm⟩)))
      · exact Fin.ext (by omega)
    · dsimp only
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]; exact hmid'_path ⟨j.val, hj⟩
      · rcases j with ⟨jval, hjlt⟩
        simp only [hj, ↓reduceDIte]
        have hjeq : jval = r := by dsimp only at hj; omega
        subst hjeq
        exact hz_path

private lemma exists_glued_absorbing_path {V : Type*} [DecidableEq V]
    {m t : ℕ} {d : Fin m → ℕ} (hd_lo : ∀ i, 2 ≤ d i) (ht : colorOffset d m + 2 = t)
    (G : Fin t → SimpleGraph V) {z₁ z₂ : V} (hz_ne : z₁ ≠ z₂)
    {R : Fin m → Finset V} {x_in y_out : Fin m → V}
    (hx_mem : ∀ i, x_in i ∈ R i) (hy_mem : ∀ i, y_out i ∈ R i)
    (hR_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (R i₁) (R i₂))
    (hz₁_notR : ∀ i, z₁ ∉ R i) (hz₂_notR : ∀ i, z₂ ∉ R i)
    {w : Fin m → V} (hw_inj : Function.Injective w)
    (hw_notR : ∀ i j, w i ∉ R j) (hw_ne_z : ∀ i, w i ≠ z₁ ∧ w i ≠ z₂)
    {P_gag : (i : Fin m) → Fin (4 * (d i - 1) + 2 + 1) → V}
    (hP_path : ∀ i : Fin m,
      IsPatternPath G (shiftColor (colorOffset d i.val + 2) (4 * (d i - 1) + 2)
        (gadget_end_le hd_lo ht.le i)) (P_gag i))
    (hP_start : ∀ i, P_gag i 0 = x_in i)
    (hP_end : ∀ i, P_gag i (Fin.last (4 * (d i - 1) + 2)) = y_out i)
    (hP_verts : ∀ i, patternPathVerts (P_gag i) = insert (w i) (R i))
    {mid : Fin (m + 1) → V} (hmid_inj : Function.Injective mid)
    (hmid_ne_z : ∀ k, mid k ≠ z₁ ∧ mid k ≠ z₂)
    (hmid_avoid : ∀ k i, mid k ≠ w i ∧ mid k ∉ R i)
    (hmid_path : ∀ k : Fin (m + 1),
      IsPatternPath G (shiftColor (colorOffset d k.val) 2 (by
        have hmono := colorOffset_mono d (Nat.lt_succ_iff.mp k.isLt); omega))
        ![cherryLeft z₁ y_out k, mid k, cherryRight z₂ x_in k]) :
    ∃ p : Fin (t + 1) → V,
      IsPatternPath G id p ∧ p 0 = z₁ ∧ p (Fin.last t) = z₂ ∧
      patternPathVerts p =
        {z₁, z₂} ∪ Finset.univ.image w ∪ Finset.univ.biUnion R ∪ Finset.univ.image mid := by
  have hrec : ∀ k (hk : k ≤ m),
      ∃ p : Fin (colorOffset d k + 2 + 1) → V,
        IsPatternPath G (prefixColor (colorOffset d k + 2) (by
          have hmono := colorOffset_mono d hk; omega)) p ∧
        p 0 = z₁ ∧
        p (Fin.last (colorOffset d k + 2)) = cherryRight z₂ x_in ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        patternPathVerts p =
          {z₁, cherryRight z₂ x_in ⟨k, Nat.lt_succ_of_le hk⟩} ∪
            (Finset.univ.filter (fun j : Fin m ↦ j.val < k)).biUnion
              (fun j ↦ insert (w j) (R j)) ∪
            (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k)).image mid := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [colorOffset, Nat.zero_add]
      have hp0_raw := hmid_path 0
      have hl0 : cherryLeft z₁ y_out 0 = z₁ := rfl
      have hcol0 : shiftColor (t := t) (colorOffset d (0 : Fin (m + 1)).val) 2
          (by simp [colorOffset]; omega) = prefixColor (t := t) 2 (by omega) := by
        funext c; ext; simp [shiftColor, prefixColor, colorOffset]
      rw [hl0, hcol0] at hp0_raw
      refine ⟨![z₁, mid 0, cherryRight z₂ x_in 0], hp0_raw, rfl, rfl, ?_⟩
      rw [patternPathVerts_cherry]
      have hf1 : Finset.univ.filter (fun j : Fin m ↦ j.val < 0) = ∅ := by ext j; simp
      have hf2 : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ 0) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]
        omega
      have h0eq : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0eq, hf1, hf2, Finset.biUnion_empty, Finset.image_singleton]
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      tauto
    | succ k ih =>
      obtain ⟨pk, hpk_path, hpk_0, hpk_last, hpk_verts⟩ := ih (le_of_lt hk)
      let i : Fin m := ⟨k, hk⟩
      let k1 : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hkm : k < m := hk
      have hrk : cherryRight z₂ x_in ⟨k, by omega⟩ = x_in i := by
        simp only [cherryRight, hkm, ↓reduceDIte, i]
      have hlk1 : cherryLeft z₁ y_out k1 = y_out i := by
        simp [cherryLeft, k1, i]
      have hdisj1 : Disjoint (patternPathVerts pk) (patternPathVerts (P_gag i) \ {P_gag i 0}) := by
        rw [hpk_verts, hrk, hP_verts i, hP_start i, Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_sdiff.mp hv2 with ⟨hv_ins, hv_ne_xin⟩
        rw [Finset.mem_singleton] at hv_ne_xin
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image] at hv1 hv_ins
        rcases hv1 with ((rfl | rfl) | ⟨j, hjk, rfl | hvRj⟩) | ⟨r, _, rfl⟩
        · exact hv_ins.elim (fun h ↦ (hw_ne_z i).1 h.symm) (hz₁_notR i)
        · exact hv_ne_xin rfl
        · have hji : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
          exact hv_ins.elim (fun h ↦ hji (hw_inj h)) (hw_notR j i)
        · have hji : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
          exact hv_ins.elim (fun h ↦ hw_notR i j (h ▸ hvRj))
            (Finset.disjoint_left.mp (hR_disj j i hji) hvRj)
        · exact hv_ins.elim (hmid_avoid r i).1 (hmid_avoid r i).2
      have happ1 := append_prefix_patternPath hpk_path (hP_path i)
        (hpk_last.trans (hrk.trans (hP_start i).symm)) hdisj1
      have hlen1 : (colorOffset d k + 2) + (4 * (d i - 1) + 2) = colorOffset d (k + 1) := by
        rw [colorOffset_succ_of_lt d hkm]
        have hd2 : 2 ≤ d ⟨k, hkm⟩ := hd_lo i
        dsimp only [i]
        omega
      obtain ⟨hq_path, hq_0, hq_last, hq_verts⟩ := cast_prefix_patternPath hlen1 happ1.1
      rw [happ1.2.1, hpk_0] at hq_0
      rw [happ1.2.2.1, hP_end i] at hq_last
      rw [happ1.2.2.2, hP_verts i] at hq_verts
      let p_ch : Fin 3 → V := ![y_out i, mid k1, cherryRight z₂ x_in k1]
      have hch_path : IsPatternPath G (shiftColor (colorOffset d (k + 1)) 2 (by
          have hmono := colorOffset_mono d hk; omega)) p_ch := by
        have hp := hmid_path k1; rwa [hlk1] at hp
      have happ2 := append_prefix_patternPath hq_path hch_path hq_last (by
        rw [hq_verts, hpk_verts, hrk, patternPathVerts_cherry, Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_sdiff.mp hv2 with ⟨hv_ch, hv_ne_y⟩
        simp only [p_ch, Matrix.cons_val_zero, Finset.mem_singleton] at hv_ne_y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_ch
        have hv_two : v = mid k1 ∨ v = cherryRight z₂ x_in k1 :=
          hv_ch.elim (fun h ↦ False.elim (hv_ne_y h)) id
        have hv1_cases : v = z₁ ∨ (∃ j : Fin m, j.val ≤ k ∧ (v = w j ∨ v ∈ R j)) ∨
            (∃ r : Fin (m + 1), r.val ≤ k ∧ mid r = v) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image] at hv1
          rcases hv1 with (((rfl | rfl) | ⟨j, hjk, hjv⟩) | ⟨r, hrk', hrv⟩) | (rfl | hvRi)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨i, le_rfl, Or.inr (hx_mem i)⟩)
          · exact Or.inr (Or.inl ⟨j, le_of_lt hjk, hjv⟩)
          · exact Or.inr (Or.inr ⟨r, hrk', hrv⟩)
          · exact Or.inr (Or.inl ⟨i, le_rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨i, le_rfl, Or.inr hvRi⟩)
        rcases hv_two with rfl | rfl
        · rcases hv1_cases with h | ⟨j, _, hjv⟩ | ⟨r, hrk', hrv⟩
          · exact (hmid_ne_z k1).1 h
          · exact hjv.elim (hmid_avoid k1 j).1 (hmid_avoid k1 j).2
          · have hr_eq := congrArg Fin.val (hmid_inj hrv); simp [k1] at hr_eq; omega
        · by_cases hk1_lt : k + 1 < m
          · rw [show cherryRight z₂ x_in k1 = x_in ⟨k + 1, hk1_lt⟩ by
              simp [cherryRight, k1, hk1_lt]] at hv1_cases
            let i1 : Fin m := ⟨k + 1, hk1_lt⟩
            have hxin1 : x_in i1 ∈ R i1 := hx_mem i1
            rcases hv1_cases with h | ⟨j, hjk, hjv⟩ | ⟨r, _, hrv⟩
            · exact hz₁_notR i1 (h ▸ hxin1)
            · have hji1 : j ≠ i1 := fun heq ↦ by
                have := congrArg Fin.val heq; simp [i1] at this; omega
              exact hjv.elim (fun hw ↦ hw_notR j i1 (hw ▸ hxin1))
                (fun hRj ↦ Finset.disjoint_left.mp (hR_disj j i1 hji1) hRj hxin1)
            · exact (hmid_avoid r i1).2 (hrv ▸ hxin1)
          · rw [show cherryRight z₂ x_in k1 = z₂ by simp [cherryRight, k1, hk1_lt]] at hv1_cases
            rcases hv1_cases with h | ⟨j, _, hjv⟩ | ⟨r, _, hrv⟩
            · exact hz_ne h.symm
            · exact hjv.elim (fun hw ↦ (hw_ne_z j).2 hw.symm) (hz₂_notR j)
            · exact (hmid_ne_z r).2 hrv)
      refine ⟨_, happ2.1, happ2.2.1.trans hq_0, happ2.2.2.1, ?_⟩
      rw [happ2.2.2.2, hq_verts, hpk_verts, hrk, patternPathVerts_cherry]
      have hf1 : Finset.univ.filter (fun j : Fin m ↦ j.val < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin m ↦ j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp h)).elim
          (fun heq ↦ Or.inl (Fin.ext heq)) Or.inr,
          fun h ↦ h.elim (fun e ↦ by subst e; exact Nat.lt_succ_self k) (by omega)⟩
      have hf2 : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k + 1) =
          insert k1 (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun heq ↦ Or.inl (Fin.ext heq))
          fun hlt ↦ Or.inr (Nat.lt_succ_iff.mp hlt),
          fun h ↦ h.elim (fun e ↦ by subst e; exact le_rfl) (by omega)⟩
      rw [hf1, hf2, Finset.biUnion_insert, Finset.image_insert]
      have hxin_mem : x_in i ∈ R i := hx_mem i
      have hy_mem_i : y_out i ∈ R i := hy_mem i
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (((((rfl | rfl) | hv1) | hv2) | (rfl | hvRi)) | (rfl | rfl | rfl))
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hxin_mem)))
        · exact Or.inl (Or.inr (Or.inr hv1))
        · exact Or.inr (Or.inr hv2)
        · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hvRi)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hy_mem_i)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl (Or.inr rfl))
      · rintro (((rfl | rfl) | ((rfl | hvRi) | hv1)) | (rfl | hv2))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr hvRi))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hv1)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr hv2))
  obtain ⟨pm, hpm_path, hpm_0, hpm_last, hpm_verts⟩ := hrec m le_rfl
  have hrm : cherryRight z₂ x_in ⟨m, Nat.lt_succ_self m⟩ = z₂ := by simp [cherryRight]
  rw [hrm] at hpm_last hpm_verts
  obtain ⟨p, hp_path, hp_0, hp_last, hp_verts⟩ := isPatternPath_id_of_prefixColor ht hpm_path
  refine ⟨p, hp_path, hp_0.trans hpm_0, hp_last.trans hpm_last, ?_⟩
  rw [hp_verts, hpm_verts]
  have hf1 : Finset.univ.filter (fun j : Fin m ↦ j.val < m) = Finset.univ := by ext j; simp
  have hf2 : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ m) = Finset.univ := by
    ext j; simp [Nat.lt_succ_iff.mp j.isLt]
  rw [hf1, hf2]
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and, exists_or, eq_comm]
  tauto

/-- **Discrete-parameter core absorbing path theorem**: for any `0 < α ≤ 1`, there exists a
uniform gadget threshold `n_gag ≥ 1` such that for all discrete parameters `10 ≤ s` and `r ≤ s`,
there exists `a ≤ 480 * s` such that on every finite vertex set `V` of size `n ≥ n_gag` satisfying
`500 * s + 10 ≤ α * n / 4`, in every graph collection `G : Fin (a + s + 1) → SimpleGraph V` with
`collectionMinDegree G ≥ (1 / 2 + α) * n`, for every `Z ⊆ V` of size `s + r + 2` and every pair of
distinct vertices `z₁, z₂ ∈ Z`, there exists an absorbing set `A` disjoint from `Z` of cardinality
`a` such that every `s`-subset `Z' ⊆ Z \ {z₁, z₂}` admits an `id`-coloured pattern path from `z₁`
to `z₂` whose internal vertices are `A ∪ Z'`. -/
theorem exists_absorbingPath_of_nat_params {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ n_gag : ℕ, 1 ≤ n_gag ∧
      ∀ {s r : ℕ}, 10 ≤ s → r ≤ s →
        ∃ a : ℕ, a ≤ 480 * s ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V],
            n_gag ≤ Fintype.card V →
            (500 * (s : ℝ) + 10) ≤ α * Fintype.card V / 4 →
            ∀ (G : Fin (a + s + 1) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
              (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
              ∀ (Z : Finset V), Z.card = s + r + 2 →
              ∀ {z₁ z₂ : V}, z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
                ∃ A : Finset V, Disjoint A Z ∧ A.card = a ∧
                  ∀ (Z' : Finset V), Z' ⊆ Z \ {z₁, z₂} → Z'.card = s →
                    ∃ p : Fin (a + s + 1 + 1) → V,
                      IsPatternPath G id p ∧ p 0 = z₁ ∧ p (Fin.last (a + s + 1)) = z₂ ∧
                      patternPathInternals p = A ∪ Z' ∧ patternPathVerts p = {z₁, z₂} ∪ A ∪ Z' := by
  obtain ⟨n_gag, hn_gag1, hgag_univ⟩ := exists_absorbingGadget_avoiding_le_forty hα0 hα1
  refine ⟨n_gag, hn_gag1, fun {s r} hs hr ↦ ?_⟩
  obtain ⟨B, _, X₀, Y₀, Z₀, hB⟩ := SimpleGraph.exists_robustlyMatchableBipartite_of_ten_le hs hr
  have : Nonempty (Fin (6 * s + r)) := Fin.pos_iff_nonempty.mp (by omega)
  let eX : Fin (3 * s) ≃ ↥X₀ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB.card_x])).symm
  let d : Fin (3 * s) → ℕ := fun i ↦ B.degree (eX i).1
  have hd_lo : ∀ i, 2 ≤ d i := fun i ↦ hB.two_le_minDegree.trans (B.minDegree_le_degree (eX i).1)
  have hd_hi : ∀ i, d i ≤ 40 := fun i ↦ (B.degree_le_maxDegree (eX i).1).trans hB.maxDegree_le
  let e : ℕ := ∑ i : Fin (3 * s), d i
  have he_lo : 6 * s ≤ e := by
    calc 6 * s = ∑ _i : Fin (3 * s), 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      _ ≤ ∑ i : Fin (3 * s), d i := Finset.sum_le_sum fun i _ ↦ hd_lo i
  have he_hi : e ≤ 120 * s := by
    calc ∑ i : Fin (3 * s), d i ≤ ∑ _i : Fin (3 * s), 40 := Finset.sum_le_sum fun i _ ↦ hd_hi i
      _ = 120 * s := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  let a : ℕ := 4 * e - s + 1
  refine ⟨a, by omega, fun {V} _ _ hnV hsn G _ hdeg Z hZcard {z₁ z₂} hz₁ hz₂ hz_ne ↦ ?_⟩
  let t : ℕ := a + s + 1
  have ht_eq : colorOffset d (3 * s) + 2 = t := by
    rw [colorOffset_self d]; change 4 * e + 2 = (4 * e - s + 1) + s + 1; omega
  have hn_bound : 2000 * s + 40 ≤ Fintype.card V := by
    have hαn : α * (Fintype.card V : ℝ) ≤ Fintype.card V :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) hα1
    exact_mod_cast (by linarith : (2000 * s + 40 : ℝ) ≤ Fintype.card V)
  let Z_rem : Finset V := Z \ {z₁, z₂}
  have hsub2 : ({z₁, z₂} : Finset V) ⊆ Z := fun v hv ↦
    (Finset.mem_insert.mp hv).elim (fun e ↦ e ▸ hz₁) (fun h ↦ Finset.mem_singleton.mp h ▸ hz₂)
  have hZ_rem_card : Z_rem.card = s + r := by
    rw [Finset.card_sdiff_of_subset hsub2, hZcard, Finset.card_pair hz_ne]; omega
  have hcompl_ge : 2 * s ≤ (Finset.univ \ Z).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, hZcard]; omega
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  have hYZ_disj : Disjoint Y Z :=
    Finset.disjoint_left.mpr fun _ hvY hvZ ↦ (Finset.mem_sdiff.mp (hY_sub hvY)).2 hvZ
  obtain ⟨L, _, hL_card, hL_match⟩ := exists_template_matching_injection hB eX hY_card hZ_rem_card
    (hYZ_disj.mono_right Finset.sdiff_subset)
  have hYZ_card_bound : ((Y ∪ Z).card + 160 * (3 * s) : ℕ) ≤ α * Fintype.card V / 4 := by
    have hnat : (Y ∪ Z).card + 160 * (3 * s) ≤ 500 * s + 10 := by
      rw [Finset.card_union_of_disjoint hYZ_disj, hY_card, hZcard]; omega
    exact ((Nat.cast_le.mpr hnat).trans (by push_cast; linarith)).trans hsn
  obtain ⟨R, x_in, y_out, hR_YZ, hR_disj, hR_gag⟩ :=
    exists_disjoint_gadget_family (fun hℓ ↦ hgag_univ hℓ hnV) hd_lo hd_hi ht_eq.le G hdeg
      (Y ∪ Z) hYZ_card_bound L hL_card
  have hbiR_card : (Finset.univ.biUnion R).card = 4 * e - 6 * s := by
    have hsum : (Finset.univ.biUnion R).card + 6 * s = 4 * e := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hR_disj i j hij)]
      have h2 : (6 * s : ℕ) = ∑ _i : Fin (3 * s), 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      rw [h2, ← Finset.sum_add_distrib]
      have hcongr : ∑ i : Fin (3 * s), ((R i).card + 2) = ∑ i : Fin (3 * s), 4 * d i :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hc := (hR_gag i).card_right
          have hd2 := hd_lo i
          dsimp only [d] at hc hd2 ⊢
          omega
      rw [hcongr, ← Finset.mul_sum]
    omega
  have hF_lt : (((Y ∪ Z ∪ Finset.univ.biUnion R).card + 3 * s : ℕ) : ℝ) < α * Fintype.card V := by
    have hnat : (Y ∪ Z ∪ Finset.univ.biUnion R).card + 3 * s ≤ 500 * s + 9 := by
      have h1 := Finset.card_union_le (Y ∪ Z) (Finset.univ.biUnion R)
      rw [Finset.card_union_of_disjoint hYZ_disj, hY_card, hZcard, hbiR_card] at h1; omega
    have hle1 : (((Y ∪ Z ∪ Finset.univ.biUnion R).card + 3 * s : ℕ) : ℝ) < 500 * (s : ℝ) + 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this ⊢; linarith
    have hαn_pos : 0 < α * Fintype.card V := mul_pos hα0 (Nat.cast_pos.mpr (by omega))
    linarith
  have hch_ne : ∀ k : Fin (3 * s + 1), cherryLeft z₁ y_out k ≠ cherryRight z₂ x_in k := by
    intro k heq
    by_cases hk0 : k.val = 0
    · have h0lt : 0 < 3 * s := by omega
      have hl : cherryLeft z₁ y_out k = z₁ := by simp [cherryLeft, hk0]
      have hr' : cherryRight z₂ x_in k = x_in ⟨0, h0lt⟩ := by
        simp only [cherryRight, hk0, h0lt, ↓reduceDIte]
      rw [hl, hr'] at heq
      exact Finset.disjoint_right.mp (hR_YZ ⟨0, h0lt⟩) (Finset.mem_union_right _ hz₁)
        (heq ▸ (hR_gag _).start_mem)
    · by_cases hk_lt : k.val < 3 * s
      · have hl : cherryLeft z₁ y_out k = y_out ⟨k.val - 1, by omega⟩ := by simp [cherryLeft, hk0]
        have hr' : cherryRight z₂ x_in k = x_in ⟨k.val, hk_lt⟩ := by simp [cherryRight, hk_lt]
        rw [hl, hr'] at heq
        have hne_idx : (⟨k.val - 1, by omega⟩ : Fin (3 * s)) ≠ ⟨k.val, hk_lt⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        exact Finset.disjoint_left.mp (hR_disj _ _ hne_idx)
          (hR_gag _).end_mem (heq ▸ (hR_gag _).start_mem)
      · have hl : cherryLeft z₁ y_out k = y_out ⟨k.val - 1, by omega⟩ := by simp [cherryLeft, hk0]
        have hr' : cherryRight z₂ x_in k = z₂ := by simp [cherryRight, hk_lt]
        rw [hl, hr'] at heq
        exact Finset.disjoint_right.mp (hR_YZ ⟨k.val - 1, by omega⟩)
          (Finset.mem_union_right _ hz₂) (heq.symm ▸ (hR_gag _).end_mem)
  obtain ⟨mid, hmid_avoidF, hmid_inj, hmid_path⟩ :=
    exists_cherry_midpoints hα0 ht_eq.le G hdeg (Y ∪ Z ∪ Finset.univ.biUnion R) hF_lt hch_ne
  let A : Finset V := Y ∪ Finset.univ.biUnion R ∪ Finset.univ.image mid
  have hR_disjY : Disjoint Y (Finset.univ.biUnion R) := Finset.disjoint_left.mpr fun _ hvY hvR ↦ by
    rcases Finset.mem_biUnion.mp hvR with ⟨i, -, hvi⟩
    exact Finset.disjoint_left.mp (hR_YZ i) hvi (Finset.mem_union_left _ hvY)
  have hR_disjZ : Disjoint (Finset.univ.biUnion R) Z := Finset.disjoint_left.mpr fun _ hvR hvZ ↦ by
    rcases Finset.mem_biUnion.mp hvR with ⟨i, -, hvi⟩
    exact Finset.disjoint_left.mp (hR_YZ i) hvi (Finset.mem_union_right _ hvZ)
  have hmid_disj : Disjoint (Y ∪ Finset.univ.biUnion R) (Finset.univ.image mid) :=
    Finset.disjoint_right.mpr fun _ hv hvYR ↦ by
      rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩
      exact hmid_avoidF k ((Finset.mem_union.mp hvYR).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)) (Finset.mem_union_right _))
  have hmid_disjZ : Disjoint (Finset.univ.image mid) Z := Finset.disjoint_left.mpr fun _ hv hvZ ↦ by
    rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩
    exact hmid_avoidF k (Finset.mem_union_left _ (Finset.mem_union_right _ hvZ))
  have hA_disjZ : Disjoint A Z :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hYZ_disj, hR_disjZ⟩,
      hmid_disjZ⟩
  have hA_card : A.card = a := by
    dsimp only [A, a]
    rw [Finset.card_union_of_disjoint hmid_disj, Finset.card_union_of_disjoint hR_disjY,
      hY_card, hbiR_card, Finset.card_image_of_injective _ hmid_inj, Finset.card_univ,
      Fintype.card_fin]
    omega
  refine ⟨A, hA_disjZ, hA_card, fun Z' hZ'sub hZ'card ↦ ?_⟩
  obtain ⟨w, hw_inj, hw_L, hw_img⟩ := hL_match Z' hZ'sub hZ'card
  have hw_YZ' : ∀ i, w i ∈ Y ∪ Z' := fun i ↦ hw_img ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)
  have hw_YZ : ∀ i, w i ∈ Y ∪ Z := fun i ↦
    (Finset.union_subset_union_right (hZ'sub.trans Finset.sdiff_subset)) (hw_YZ' i)
  have hw_notR : ∀ i j, w i ∉ R j := fun i j hmem ↦ Finset.disjoint_left.mp (hR_YZ j) hmem (hw_YZ i)
  have hw_ne_z : ∀ i, w i ≠ z₁ ∧ w i ≠ z₂ := fun i ↦
    (Finset.mem_union.mp (hw_YZ' i)).elim
      (fun hwY ↦ ⟨fun h ↦ Finset.disjoint_left.mp hYZ_disj hwY (h ▸ hz₁),
        fun h ↦ Finset.disjoint_left.mp hYZ_disj hwY (h ▸ hz₂)⟩)
      (fun hwZ' ↦ by
        have hsdiff := Finset.mem_sdiff.mp (hZ'sub hwZ')
        exact ⟨fun h ↦ hsdiff.2 (Finset.mem_insert.mpr (Or.inl h)),
          fun h ↦ hsdiff.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩)
  choose P_gag hP_path hP_start hP_end hP_verts using fun i ↦ (hR_gag i).exists_path (hw_L i)
  obtain ⟨p, hp_path, hp_0, hp_last, hp_verts⟩ :=
    exists_glued_absorbing_path hd_lo ht_eq G hz_ne
      (fun i ↦ (hR_gag i).start_mem) (fun i ↦ (hR_gag i).end_mem) hR_disj
      (fun i h ↦ Finset.disjoint_left.mp (hR_YZ i) h (Finset.mem_union_right _ hz₁))
      (fun i h ↦ Finset.disjoint_left.mp (hR_YZ i) h (Finset.mem_union_right _ hz₂))
      hw_inj hw_notR hw_ne_z
      (fun i ↦ (isPatternPath_iff G _ (P_gag i)).mpr
        ((isPatternPath_iff _ id (P_gag i)).mp (hP_path i)))
      hP_start hP_end hP_verts hmid_inj
      (fun k ↦
        ⟨fun h ↦ hmid_avoidF k (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hz₁))),
          fun h ↦ hmid_avoidF k (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hz₂)))⟩)
      (fun k i ↦ ⟨fun h ↦ hmid_avoidF k (Finset.mem_union_left _ (h ▸ hw_YZ i)),
        fun h ↦ hmid_avoidF k (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))⟩)
      hmid_path
  have hverts_eq : patternPathVerts p = {z₁, z₂} ∪ A ∪ Z' := by
    rw [hp_verts, hw_img]; dsimp only [A]; ext v; simp only [Finset.mem_union]; tauto
  have hz₁_notAZ' : z₁ ∉ A ∪ Z' := Finset.mem_union.not.mpr (not_or.mpr
    ⟨Finset.disjoint_right.mp hA_disjZ hz₁,
      fun h ↦ (Finset.mem_sdiff.mp (hZ'sub h)).2 (Finset.mem_insert_self z₁ {z₂})⟩)
  have hz₂_notAZ' : z₂ ∉ A ∪ Z' := Finset.mem_union.not.mpr (not_or.mpr
    ⟨Finset.disjoint_right.mp hA_disjZ hz₂,
      fun h ↦ (Finset.mem_sdiff.mp (hZ'sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))⟩)
  exact ⟨p, hp_path, hp_0, hp_last, patternPathInternals_of_verts_eq hp_path.injective hp_0
    hp_last (by rw [hverts_eq, Finset.union_assoc]) hz₁_notAZ' hz₂_notAZ', hverts_eq⟩

private lemma real_hierarchy_bounds {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ_le : β ≤ α / 2500)
    {n₁ n : ℕ} (hn₁ : max (20 / β) (200 / α) < (n₁ : ℝ)) (hn : n₁ ≤ n) :
    10 ≤ ⌊β * (n : ℝ)⌋₊ ∧
      (500 * (⌊β * (n : ℝ)⌋₊ : ℝ) + 10) ≤ α * (n : ℝ) / 4 ∧
      20 < β * (n : ℝ) := by
  have hn_lt : max (20 / β) (200 / α) < (n : ℝ) := hn₁.trans_le (Nat.cast_le.mpr hn)
  have h20β : 20 < β * (n : ℝ) := by
    have := (div_lt_iff₀ hβ0).mp ((le_max_left _ _).trans_lt hn_lt); linarith
  have h200α : 200 < α * (n : ℝ) := by
    have := (div_lt_iff₀ hα0).mp ((le_max_right _ _).trans_lt hn_lt); linarith
  have hs_le : (⌊β * (n : ℝ)⌋₊ : ℝ) ≤ β * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg n))
  have hβn : 500 * (β * (n : ℝ)) ≤ α * (n : ℝ) / 5 := by
    have := mul_le_mul_of_nonneg_right hβ_le (Nat.cast_nonneg n); linarith
  exact ⟨Nat.le_floor (by norm_num; linarith), by linarith, h20β⟩

/-- **Absorbing Path Lemma**: for every `0 < α ≤ 1`, there exists
`β₀ > 0` such that for every `0 < β ≤ β₀`, there exists `γ₀ > 0` such that for every `0 < γ ≤ γ₀`,
there exists `n₀ ≥ 1` such that for every finite vertex set `V` of size `n ≥ n₀`, there exists
`a : ℕ` with `(a : ℝ) ≤ 500 * β * n` such that in every graph collection
`G : Fin (a + ⌊β * n⌋₊ + 1) → SimpleGraph V` with `collectionMinDegree G ≥ (1 / 2 + α) * n`, for
every `Z ⊆ V` of size `⌊(β + γ) * n⌋₊ + 2` and every pair of distinct vertices `z₁, z₂ ∈ Z`, there
exists an absorbing set `A` disjoint from `Z` of size `a` such that every subset
`Z' ⊆ Z \ {z₁, z₂}` of size `⌊β * n⌋₊` admits an `id`-coloured pattern path from `z₁` to `z₂` with
internal vertices `A ∪ Z'`. -/
theorem exists_absorbingPath {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
            ∃ a : ℕ, (a : ℝ) ≤ 500 * β * Fintype.card V ∧
              ∀ (G : Fin (a + ⌊β * Fintype.card V⌋₊ + 1) → SimpleGraph V)
                [∀ i, DecidableRel (G i).Adj],
                (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
                ∀ (Z : Finset V), Z.card = ⌊(β + γ) * Fintype.card V⌋₊ + 2 →
                  ∀ {z₁ z₂ : V}, z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
                    ∃ A : Finset V, Disjoint A Z ∧ A.card = a ∧
                      ∀ (Z' : Finset V), Z' ⊆ Z \ {z₁, z₂} →
                        Z'.card = ⌊β * Fintype.card V⌋₊ →
                          ∃ p : Fin (a + ⌊β * Fintype.card V⌋₊ + 1 + 1) → V,
                            IsPatternPath G id p ∧ p 0 = z₁ ∧
                              p (Fin.last (a + ⌊β * Fintype.card V⌋₊ + 1)) = z₂ ∧
                              patternPathInternals p = A ∪ Z' ∧
                              patternPathVerts p = {z₁, z₂} ∪ A ∪ Z' := by
  obtain ⟨n_gag, hn_gag1, hcore⟩ := exists_absorbingPath_of_nat_params hα0 hα1
  refine ⟨α / 2500, by positivity, fun {β} hβ0 hβ_le ↦
    ⟨β / 2, by positivity, fun {γ} hγ0 hγ_le ↦ ?_⟩⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max (20 / β) (200 / α))
  refine ⟨max n_gag n₁, le_trans hn_gag1 (le_max_left _ _), fun {V} _ _ hnV ↦ ?_⟩
  obtain ⟨hs_ge10, h500, h20β⟩ :=
    real_hierarchy_bounds hα0 hβ0 hβ_le hn₁ ((le_max_right _ _).trans hnV)
  have hs_le_mtot : ⌊β * (Fintype.card V : ℝ)⌋₊ ≤ ⌊(β + γ) * (Fintype.card V : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hr_le_s : ⌊(β + γ) * (Fintype.card V : ℝ)⌋₊ - ⌊β * (Fintype.card V : ℝ)⌋₊ ≤
      ⌊β * (Fintype.card V : ℝ)⌋₊ := by
    have h1 :=
      Nat.floor_le (mul_nonneg (by linarith : 0 ≤ β + γ) (Nat.cast_nonneg (Fintype.card V)))
    have h2 := mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg (Fintype.card V))
    have h3 := Nat.sub_one_lt_floor (β * (Fintype.card V : ℝ))
    have hlt : (⌊(β + γ) * (Fintype.card V : ℝ)⌋₊ : ℝ) <
        ((2 * ⌊β * (Fintype.card V : ℝ)⌋₊ : ℕ) : ℝ) := by push_cast; linarith
    have hnat : ⌊(β + γ) * (Fintype.card V : ℝ)⌋₊ < 2 * ⌊β * (Fintype.card V : ℝ)⌋₊ :=
      Nat.cast_lt.mp hlt
    omega
  obtain ⟨a, ha_le, habs⟩ := hcore hs_ge10 hr_le_s
  have ha_real : (a : ℝ) ≤ 500 * β * (Fintype.card V : ℝ) := by
    have ha_s : (a : ℝ) ≤ 480 * (⌊β * (Fintype.card V : ℝ)⌋₊ : ℝ) := by exact_mod_cast ha_le
    have hs_r := Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg (Fintype.card V)))
    nlinarith [mul_nonneg hβ0.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  refine ⟨a, ha_real, fun G _ hdeg Z hZcard {z₁ z₂} hz₁ hz₂ hz_ne ↦ ?_⟩
  exact habs ((le_max_left _ _).trans hnV) h500 G hdeg Z (by omega) hz₁ hz₂ hz_ne

/-- **Two-floor Absorbing Path Lemma (`Z.card = ⌊β * n⌋₊ + ⌊γ * n⌋₊ + 2`)**: convenient variant of
`exists_absorbingPath` parameterized directly by `Z.card = ⌊β * Fintype.card V⌋₊ +
⌊γ * Fintype.card V⌋₊ + 2`. -/
theorem exists_absorbingPath_two_floors {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
            ∃ a : ℕ, (a : ℝ) ≤ 500 * β * Fintype.card V ∧
              ∀ (G : Fin (a + ⌊β * Fintype.card V⌋₊ + 1) → SimpleGraph V)
                [∀ i, DecidableRel (G i).Adj],
                (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
                ∀ (Z : Finset V),
                  Z.card = ⌊β * Fintype.card V⌋₊ + ⌊γ * Fintype.card V⌋₊ + 2 →
                  ∀ {z₁ z₂ : V}, z₁ ∈ Z → z₂ ∈ Z → z₁ ≠ z₂ →
                    ∃ A : Finset V, Disjoint A Z ∧ A.card = a ∧
                      ∀ (Z' : Finset V), Z' ⊆ Z \ {z₁, z₂} →
                        Z'.card = ⌊β * Fintype.card V⌋₊ →
                          ∃ p : Fin (a + ⌊β * Fintype.card V⌋₊ + 1 + 1) → V,
                            IsPatternPath G id p ∧ p 0 = z₁ ∧
                              p (Fin.last (a + ⌊β * Fintype.card V⌋₊ + 1)) = z₂ ∧
                              patternPathInternals p = A ∪ Z' ∧
                              patternPathVerts p = {z₁, z₂} ∪ A ∪ Z' := by
  obtain ⟨n_gag, hn_gag1, hcore⟩ := exists_absorbingPath_of_nat_params hα0 hα1
  refine ⟨α / 2500, by positivity, fun {β} hβ0 hβ_le ↦ ⟨β, hβ0, fun {γ} _ hγ_le ↦ ?_⟩⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max (20 / β) (200 / α))
  refine ⟨max n_gag n₁, le_trans hn_gag1 (le_max_left _ _), fun {V} _ _ hnV ↦ ?_⟩
  obtain ⟨hs_ge10, h500, _⟩ :=
    real_hierarchy_bounds hα0 hβ0 hβ_le hn₁ ((le_max_right _ _).trans hnV)
  have hr_le_s : ⌊γ * (Fintype.card V : ℝ)⌋₊ ≤ ⌊β * (Fintype.card V : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _))
  obtain ⟨a, ha_le, habs⟩ := hcore hs_ge10 hr_le_s
  have ha_real : (a : ℝ) ≤ 500 * β * (Fintype.card V : ℝ) := by
    have ha_s : (a : ℝ) ≤ 480 * (⌊β * (Fintype.card V : ℝ)⌋₊ : ℝ) := by exact_mod_cast ha_le
    have hs_r := Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg (Fintype.card V)))
    nlinarith [mul_nonneg hβ0.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact ⟨a, ha_real, fun G _ hdeg Z hZcard {z₁ z₂} hz₁ hz₂ hz_ne ↦
    habs ((le_max_left _ _).trans hnV) h500 G hdeg Z hZcard hz₁ hz₂ hz_ne⟩

/-- **Joint non-vacuity witness for `exists_absorbingPath` at `α = 1 / 4`**: exhibits explicit
positive parameters `β, γ > 0`, a finite order `n ≥ 4`, a graph collection `G` on `Fin n` meeting
the minimum-degree bound `(1 / 2 + 1 / 4) * n ≤ collectionMinDegree G`, a reservoir `Z` of size
`⌊(β + γ) * n⌋₊ + 2` with distinct endpoints `z₁, z₂ ∈ Z`, an absorbing set `A` disjoint from `Z`,
and a nontrivial `s`-subset `Z' ⊆ Z \ {z₁, z₂}` (`1 ≤ Z'.card`) absorbed into an `id`-coloured
pattern path from `z₁` to `z₂`. -/
theorem exists_absorbingPath_nonvacuous :
    ∃ (β γ : ℝ) (n a : ℕ)
      (G : Fin (a + ⌊β * (n : ℝ)⌋₊ + 1) → SimpleGraph (Fin n))
      (_ : ∀ i, DecidableRel (G i).Adj)
      (Z A Z' : Finset (Fin n)) (z₁ z₂ : Fin n)
      (p : Fin (a + ⌊β * (n : ℝ)⌋₊ + 1 + 1) → Fin n),
      0 < β ∧ 0 < γ ∧ 4 ≤ n ∧ 1 ≤ Z'.card ∧
      (1 / 2 + (1 / 4 : ℝ)) * (n : ℝ) ≤ collectionMinDegree G ∧
      Z.card = ⌊(β + γ) * (n : ℝ)⌋₊ + 2 ∧
      z₁ ∈ Z ∧ z₂ ∈ Z ∧ z₁ ≠ z₂ ∧
      Disjoint A Z ∧ A.card = a ∧
      Z' ⊆ Z \ {z₁, z₂} ∧ Z'.card = ⌊β * (n : ℝ)⌋₊ ∧
      IsPatternPath G id p ∧ p 0 = z₁ ∧
      p (Fin.last (a + ⌊β * (n : ℝ)⌋₊ + 1)) = z₂ ∧
      patternPathInternals p = A ∪ Z' := by
  obtain ⟨β₀, hβ₀_pos, hβ⟩ := exists_absorbingPath (α := 1 / 4) (by norm_num) (by norm_num)
  let β : ℝ := min β₀ (1 / 10)
  have hβ_pos : 0 < β := lt_min hβ₀_pos (by norm_num)
  obtain ⟨γ₀, hγ₀_pos, hγ⟩ := hβ hβ_pos (min_le_left _ _)
  let γ : ℝ := min γ₀ (1 / 10)
  have hγ_pos : 0 < γ := lt_min hγ₀_pos (by norm_num)
  obtain ⟨n₀, _, hn₀⟩ := hγ hγ_pos (min_le_left _ _)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / β)
  let n : ℕ := max (max n₀ n₁) 10
  have hn_spec := hn₀ (V := Fin n) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hn_spec
  obtain ⟨a, _, habs⟩ := hn_spec
  let G : Fin (a + ⌊β * (n : ℝ)⌋₊ + 1) → SimpleGraph (Fin n) := fun _ ↦ ⊤
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin (a + ⌊β * (n : ℝ)⌋₊ + 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast (le_max_right (max n₀ n₁) 10)
  have hdeg : (1 / 2 + (1 / 4 : ℝ)) * (n : ℝ) ≤ collectionMinDegree G := by
    rw [le_collectionMinDegree_real_iff]; intro _
    rw [SimpleGraph.minDegree_top, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hZ_le : ⌊(β + γ) * (n : ℝ)⌋₊ + 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hβ_hi : β ≤ 1 / 10 := min_le_right _ _
    have hγ_hi : γ ≤ 1 / 10 := min_le_right _ _
    have hfl : (⌊(β + γ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 / 5) * (n : ℝ) :=
      (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    exact Nat.cast_le.mp (by push_cast; linarith : ((⌊(β + γ) * (n : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤ n)
  obtain ⟨Z, _, hZcard⟩ := Finset.exists_subset_card_eq hZ_le
  obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
  obtain ⟨A, hAZ, hAcard, hpath⟩ := habs G hdeg Z hZcard hz₁ hz₂ hz_ne
  have hsub2 : ({z₁, z₂} : Finset (Fin n)) ⊆ Z := fun v hv ↦
    (Finset.mem_insert.mp hv).elim (fun e ↦ e ▸ hz₁) (fun h ↦ Finset.mem_singleton.mp h ▸ hz₂)
  have hs_le : ⌊β * (n : ℝ)⌋₊ ≤ (Z \ {z₁, z₂}).card := by
    rw [Finset.card_sdiff_of_subset hsub2, hZcard, Finset.card_pair hz_ne, Nat.add_sub_cancel]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨Z', hZ'sub, hZ'card⟩ := Finset.exists_subset_card_eq hs_le
  obtain ⟨p, hp, hp0, hplast, hpint, _⟩ := hpath Z' hZ'sub hZ'card
  have h1s : 1 ≤ Z'.card := by
    rw [hZ'card]
    have h1β : 1 / β < (n : ℝ) :=
      hn₁.trans_le (Nat.cast_le.mpr ((le_max_right n₀ n₁).trans (le_max_left _ _)))
    have := (div_lt_iff₀ hβ_pos).mp h1β
    exact Nat.le_floor (by norm_num; linarith)
  exact ⟨β, γ, n, a, G, inferInstance, Z, A, Z', z₁, z₂, p,
    hβ_pos, hγ_pos, by omega, h1s, hdeg, hZcard, hz₁, hz₂, hz_ne,
    hAZ, hAcard, hZ'sub, hZ'card, hp, hp0, hplast, hpint⟩

end AbsorbingPath

end Papers.arxiv_2310_04138
