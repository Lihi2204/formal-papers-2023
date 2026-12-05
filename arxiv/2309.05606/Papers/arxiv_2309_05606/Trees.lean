module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05606.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic

/-!
# Rainbow Tree Embedding and Infinite Thresholds for Forests

This module formalizes Section 2 (and the corresponding main result for forests) of Zhuo Wu and
Jun Yan, *"Distribution of colours in rainbow $H$-free colourings"* (`arXiv:2309.05606v1`), under
standard Lean axioms:

1. **Incident colour sets (`incidentColors`)**: the finset of colours appearing on edges incident
   to a given vertex in an edge colouring of $K_n$.
2. **Few low-degree-colour vertices (`smallcolour`)**: if every colour in an edge colouring of
   $K_n$ ($n \ge 2$) appears on at most $\binom{n}{2} / (6m)^{6m}$ edges ($m \ge 2$), then at
   most $n / 2$ vertices have at most $2m$ distinct incident colours.
3. **Rainbow tree embedding (`exists_rainbowCopy_of_isTree`, `tree2`,
   `not_isRainbowFree_of_isTree`)**: any tree $H$ on $m \ge 2$ vertices has a rainbow copy in
   every edge colouring of $K_n$ ($n \ge 2$) where each colour appears on at most
   $\binom{n}{2} / (6m)^{6m}$ edges.
4. **Infinite threshold for forests (`tree1`, `tree1_of_posDegeneracy_eq_one`)**: every finite
   acyclic graph (equivalently, graph of positive degeneracy $1$) satisfies $g(H, k) = \infty$ for
   all sufficiently large $k$.

## Main declarations

- `Papers.arxiv_2309_05606.incidentColors`,
  `Papers.arxiv_2309_05606.incidentColors_def`,
  `Papers.arxiv_2309_05606.mem_incidentColors`
- `Papers.arxiv_2309_05606.smallcolour`
- `Papers.arxiv_2309_05606.exists_rainbowCopy_of_isTree`,
  `Papers.arxiv_2309_05606.tree2`,
  `Papers.arxiv_2309_05606.not_isRainbowFree_of_isTree`
- `Papers.arxiv_2309_05606.tree1`,
  `Papers.arxiv_2309_05606.tree1_of_posDegeneracy_eq_one`

## Source correspondence

- `main.tex` (Section 1 & Section 2):
  - `\label{smallcolour}`: `Papers.arxiv_2309_05606.smallcolour`
  - `\label{tree2}`: `Papers.arxiv_2309_05606.exists_rainbowCopy_of_isTree`,
    `Papers.arxiv_2309_05606.tree2`, `Papers.arxiv_2309_05606.not_isRainbowFree_of_isTree`
  - `\label{tree1}`: `Papers.arxiv_2309_05606.tree1`,
    `Papers.arxiv_2309_05606.tree1_of_posDegeneracy_eq_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05606

open Finset Function

/-! ### 1. Incident Colour Sets -/

section IncidentColors

/-- The finset of colours appearing on edges incident to vertex `v` in an edge colouring
`c : SimpleGraph.TopEdgeLabeling (Fin n) α`. -/
def incidentColors {n : ℕ} {α : Type*} [DecidableEq α]
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α) (v : Fin n) : Finset α :=
  (Finset.univ.erase v).attach.image fun u ↦
    c.get v u.1 (Finset.ne_of_mem_erase u.2).symm

/-- Definitional expansion of `incidentColors`. -/
theorem incidentColors_def {n : ℕ} {α : Type*} [DecidableEq α]
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α) (v : Fin n) :
    incidentColors c v =
      (Finset.univ.erase v).attach.image fun u ↦
        c.get v u.1 (Finset.ne_of_mem_erase u.2).symm := by
  rfl

/-- Characterization of membership in `incidentColors c v`. -/
@[simp, grind =]
theorem mem_incidentColors {n : ℕ} {α : Type*} [DecidableEq α]
    {c : SimpleGraph.TopEdgeLabeling (Fin n) α} {v : Fin n} {a : α} :
    a ∈ incidentColors c v ↔ ∃ u : Fin n, ∃ huv : v ≠ u, c.get v u huv = a := by
  rw [incidentColors_def, Finset.mem_image]
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ⟨u.1, (Finset.ne_of_mem_erase u.2).symm, rfl⟩
  · rintro ⟨u, huv, rfl⟩
    exact ⟨⟨u, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩⟩,
      Finset.mem_attach _ _, rfl⟩

private lemma mem_incidentColors_of_ne {n : ℕ} {α : Type*} [DecidableEq α]
    {c : SimpleGraph.TopEdgeLabeling (Fin n) α} {v u : Fin n} (hvu : v ≠ u) :
    c.get v u hvu ∈ incidentColors c v :=
  mem_incidentColors.mpr ⟨u, hvu, rfl⟩

end IncidentColors

/-! ### 2. Low-Degree-Colour Vertex Bound -/

section SmallColour

private lemma card_filter_mem_le {n : ℕ} {α : Type*} [DecidableEq α]
    {c : SimpleGraph.TopEdgeLabeling (Fin n) α} {M : ℝ}
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤ M)
    (C : Finset α) :
    ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) ∈ C).card : ℝ) ≤
      (C.card : ℝ) * M := by
  have hpart :
      (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id α (c e) ∈ C) =
        C.biUnion fun i ↦
          Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id α (c e) = i := by
    ext e
    simp [Finset.mem_biUnion]
  have hdisj :
      (C : Set α).PairwiseDisjoint fun i ↦
        Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id α (c e) = i := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at he₁ he₂
    exact hij (he₁.symm.trans he₂)
  rw [hpart, Finset.card_biUnion hdisj]
  push_cast
  calc
    ∑ i ∈ C,
        ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id α (c e) = i).card : ℝ)
      ≤ ∑ _ ∈ C, M := Finset.sum_le_sum fun i _ ↦ hc i
    _ = (C.card : ℝ) * M := by simp

private lemma le_choose_two_of_color_bound {n D : ℕ} (hn : 2 ≤ n) (hD : 0 < D) {α : Type*}
    [DecidableEq α] {c : SimpleGraph.TopEdgeLabeling (Fin n) α}
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (D : ℝ)) :
    D ≤ n.choose 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  let e₀ : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), hne⟩
  have hmem : e₀ ∈ Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      @id α (c e) = c e₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      @id α (c e) = c e₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨e₀, hmem⟩
  have hle := h1.trans (hc (c e₀))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hD), one_mul] at hle
  exact_mod_cast hle

private lemma sum_badNeighbors_le {n : ℕ} {α : Type*} [DecidableEq α]
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α) (V : Finset (Fin n)) (C : Finset α) :
    ∑ u ∈ V, (V.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h ∈ C).card ≤
      2 * (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) ∈ C).card := by
  let bad : Fin n → Finset (Fin n) := fun u ↦
    V.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h ∈ C
  let P := V.sigma bad
  let E := Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id α (c e) ∈ C
  have hcardP : P.card = ∑ u ∈ V, (bad u).card := Finset.card_sigma (s := V) (t := bad)
  have hcardProd : (E ×ˢ (Finset.univ : Finset Bool)).card = 2 * E.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [← hcardP, ← Fintype.card_coe P, ← hcardProd, ← Fintype.card_coe]
  let g : P → (E ×ˢ (Finset.univ : Finset Bool)) := fun p ↦
    let hp := Finset.mem_sigma.mp p.2
    let hf := Finset.mem_filter.mp hp.2
    have he : ⟨s(p.1.1, p.1.2), hf.2.1⟩ ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [id_eq, SimpleGraph.EdgeLabeling.get_eq] using hf.2.2
    ⟨(⟨s(p.1.1, p.1.2), hf.2.1⟩, decide (p.1.1 < p.1.2)),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩⟩
  refine Fintype.card_le_of_injective g fun p₁ p₂ heq ↦ ?_
  have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp p₁.2).2).2.1
  have hsym : s(p₁.1.1, p₁.1.2) = s(p₂.1.1, p₂.1.2) := congrArg (fun x ↦ x.1.1.1) heq
  have hord : (p₁.1.1 < p₁.1.2) ↔ (p₂.1.1 < p₂.1.2) := by
    have hb : decide (p₁.1.1 < p₁.1.2) = decide (p₂.1.1 < p₂.1.2) :=
      congrArg (fun x ↦ x.1.2) heq
    simpa [decide_eq_decide] using hb
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
  · exact Subtype.ext (Sigma.ext hu (heq_of_eq hu'))
  · exfalso
    have hlt1 : p₁.1.1 < p₁.1.2 ↔ p₁.1.2 < p₁.1.1 := by simpa [hu, hu'] using hord
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact lt_asymm hlt (hlt1.mp hlt)
    · exact lt_asymm hgt (hlt1.mpr hgt)

private lemma two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n * n := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  exact Nat.mul_le_mul_left n (Nat.sub_le n 1)

private lemma smallcolour_step {n m j : ℕ} {α : Type*} [DecidableEq α]
    (hm : 2 ≤ m) (hn_pow : (6 * m) ^ (3 * m) < n)
    {c : SimpleGraph.TopEdgeLabeling (Fin n) α}
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (((6 * m) ^ (6 * m) : ℕ) : ℝ))
    {V₀ : Finset (Fin n)} (hV₀ : ∀ v ∈ V₀, (incidentColors c v).card ≤ 2 * m)
    (hj : j < 2 * m) {V : Finset (Fin n)} {C : Finset α}
    (hVV₀ : V ⊆ V₀) (hCcard : C.card = j) (hCsub : ∀ v ∈ V, C ⊆ incidentColors c v)
    (hVsize : n ≤ 2 * (6 * m) ^ j * V.card) :
    ∃ (V' : Finset (Fin n)) (C' : Finset α),
      V' ⊆ V₀ ∧ C'.card = j + 1 ∧ (∀ v ∈ V', C' ⊆ incidentColors c v) ∧
        n ≤ 2 * (6 * m) ^ (j + 1) * V'.card := by
  let D : ℕ := (6 * m) ^ (6 * m)
  have h6m_ge : 12 ≤ 6 * m := by omega
  have h6m_pos : 0 < 6 * m := by omega
  have hDpos : 0 < D := Nat.pow_pos h6m_pos
  have hpow_le : (6 * m) ^ j * (6 * m) ^ (m + 1) ≤ (6 * m) ^ (3 * m) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right h6m_pos (by omega)
  have hpow_m1 : 1728 ≤ (6 * m) ^ (m + 1) :=
    (by decide : 1728 ≤ 12 ^ 3).trans
      ((Nat.pow_le_pow_left h6m_ge 3).trans (Nat.pow_le_pow_right h6m_pos (by omega)))
  have hV_ge_6 : 6 ≤ V.card := by
    have hmul : 1728 * (6 * m) ^ j < n := by
      calc 1728 * (6 * m) ^ j ≤ (6 * m) ^ (m + 1) * (6 * m) ^ j := Nat.mul_le_mul_right _ hpow_m1
        _ = (6 * m) ^ j * (6 * m) ^ (m + 1) := Nat.mul_comm _ _
        _ ≤ (6 * m) ^ (3 * m) := hpow_le
        _ < n := hn_pow
    have hlt : 1728 * (6 * m) ^ j < 2 * (6 * m) ^ j * V.card := hmul.trans_le hVsize
    have hpow_pos : 0 < (6 * m) ^ j := Nat.pow_pos h6m_pos
    nlinarith
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let bad : Fin n → Finset (Fin n) := fun v ↦
    V.filter fun u' ↦ ∃ h : v ≠ u', c.get v u' h ∈ C
  obtain ⟨u, huV, hu_min⟩ := V.exists_min_image (fun v ↦ (bad v).card) hVne
  have hmin_sum : V.card * (bad u).card ≤ ∑ v ∈ V, (bad v).card := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun v hv ↦ hu_min v hv
  have hE_bound := card_filter_mem_le hc C
  rw [hCcard] at hE_bound
  have hbad_real : (V.card : ℝ) * ((bad u).card : ℝ) ≤
      2 * (j : ℝ) * ((n.choose 2 : ℝ) / (D : ℝ)) := by
    have h1 : (V.card : ℝ) * ((bad u).card : ℝ) ≤
        2 * ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id α (c e) ∈ C).card : ℝ) := by
      exact_mod_cast hmin_sum.trans (sum_badNeighbors_le c V C)
    nlinarith
  have hbad_nat : 6 * (bad u).card ≤ V.card := by
    have hD_cast : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have hmul_real : (V.card : ℝ) * ((bad u).card : ℝ) * (D : ℝ) ≤
        2 * (j : ℝ) * (n.choose 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hbad_real hD_cast.le
      rwa [mul_assoc (2 * (j : ℝ)), div_mul_cancel₀ _ hD_cast.ne'] at this
    have hmul_nat : V.card * (bad u).card * D ≤ j * (n * n) := by
      have h0 : V.card * (bad u).card * D ≤ 2 * j * n.choose 2 := by exact_mod_cast hmul_real
      have := two_mul_choose_two_le_sq n
      nlinarith
    have h2 : j ≤ (6 * m) ^ (2 * m) := (by omega : j ≤ 6 * m).trans
      (by simpa using Nat.pow_le_pow_right h6m_pos (by omega : 1 ≤ 2 * m))
    have h4m_pow : (6 * m) ^ (4 * m) * (6 * m) ^ (2 * m) = D := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 : V.card * (bad u).card * (6 * m) ^ (4 * m) ≤ n * n := by
      have h' : V.card * (bad u).card * (6 * m) ^ (4 * m) * (6 * m) ^ (2 * m) ≤
          n * n * (6 * m) ^ (2 * m) := by
        calc V.card * (bad u).card * (6 * m) ^ (4 * m) * (6 * m) ^ (2 * m)
            = V.card * (bad u).card * D := by rw [mul_assoc, h4m_pow]
          _ ≤ j * (n * n) := hmul_nat
          _ ≤ (6 * m) ^ (2 * m) * (n * n) := Nat.mul_le_mul_right _ h2
          _ = n * n * (6 * m) ^ (2 * m) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h' (Nat.pow_pos h6m_pos)
    have h24 : 24 ≤ (6 * m) ^ (4 * m - 2 * j) :=
      (by decide : 24 ≤ 12 ^ 2).trans
        ((Nat.pow_le_pow_left h6m_ge 2).trans (Nat.pow_le_pow_right h6m_pos (by omega)))
    have h4 : 24 * (6 * m) ^ j * (6 * m) ^ j ≤ (6 * m) ^ (4 * m) := by
      calc 24 * (6 * m) ^ j * (6 * m) ^ j
          = 24 * (6 * m) ^ (2 * j) := by rw [mul_assoc, ← Nat.pow_add, two_mul]
        _ ≤ (6 * m) ^ (4 * m - 2 * j) * (6 * m) ^ (2 * j) := Nat.mul_le_mul_right _ h24
        _ = (6 * m) ^ (4 * m) := by rw [← Nat.pow_add]; congr 1; omega
    have h5 : (6 * (bad u).card) * (V.card * (2 * (6 * m) ^ j) ^ 2) ≤
        V.card * (V.card * (2 * (6 * m) ^ j) ^ 2) := by
      calc (6 * (bad u).card) * (V.card * (2 * (6 * m) ^ j) ^ 2)
          = V.card * (bad u).card * (24 * (6 * m) ^ j * (6 * m) ^ j) := by ring
        _ ≤ V.card * (bad u).card * (6 * m) ^ (4 * m) := Nat.mul_le_mul_left _ h4
        _ ≤ n * n := h3
        _ ≤ (2 * (6 * m) ^ j * V.card) * (2 * (6 * m) ^ j * V.card) :=
          Nat.mul_le_mul hVsize hVsize
        _ = V.card * (V.card * (2 * (6 * m) ^ j) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right h5 (by positivity)
  let G : Finset (Fin n) := V.erase u \ bad u
  have hbad_sub : bad u ⊆ V.erase u := fun u' hu' ↦ by
    simp only [bad, Finset.mem_filter] at hu'
    exact Finset.mem_erase.mpr ⟨hu'.2.1.symm, hu'.1⟩
  have hGcard : G.card = V.card - 1 - (bad u).card := by
    rw [Finset.card_sdiff_of_subset hbad_sub, Finset.card_erase_of_mem huV]
  have hG_ge : 2 * V.card ≤ 3 * G.card := by omega
  let R : Finset α := incidentColors c u \ C
  have hRcard : R.card ≤ 2 * m - j := by
    rw [Finset.card_sdiff_of_subset (hCsub u huV), hCcard]
    exact Nat.sub_le_sub_right (hV₀ u (hVV₀ huV)) j
  have hG_part : G = R.biUnion fun q ↦ G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q := by
    ext u'
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hu'
      have hu'_er := (Finset.mem_sdiff.mp hu').1
      have huu' : u ≠ u' := (Finset.mem_erase.mp hu'_er).1.symm
      refine ⟨c.get u u' huu', Finset.mem_sdiff.mpr ⟨mem_incidentColors_of_ne huu', ?_⟩,
        hu', huu', rfl⟩
      intro hmem
      exact (Finset.mem_sdiff.mp hu').2
        (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu'_er).2, huu', hmem⟩)
    · rintro ⟨_, _, hu', _⟩
      exact hu'
  have hG_disj :
      (R : Set α).PairwiseDisjoint fun q ↦ G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q := by
    intro q₁ _ q₂ _ hq
    refine Finset.disjoint_left.mpr fun u' hu'₁ hu'₂ ↦ ?_
    simp only [Finset.mem_filter] at hu'₁ hu'₂
    exact hq (hu'₁.2.choose_spec.symm.trans hu'₂.2.choose_spec)
  have hG_sum :
      G.card = ∑ q ∈ R, (G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q).card := by
    conv_lhs => rw [hG_part, Finset.card_biUnion hG_disj]
  have hRne : R.Nonempty := by
    by_contra hRe
    rw [Finset.not_nonempty_iff_eq_empty] at hRe
    rw [hRe, Finset.sum_empty] at hG_sum
    omega
  obtain ⟨q, hqR, hq_max⟩ :=
    R.exists_max_image (fun q ↦ (G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q).card) hRne
  let V' : Finset (Fin n) := G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q
  let C' : Finset α := insert q C
  have hG_le_RV' : G.card ≤ R.card * V'.card := by
    calc G.card = ∑ q' ∈ R, (G.filter fun u' ↦ ∃ h : u ≠ u', c.get u u' h = q').card := hG_sum
      _ ≤ ∑ _ ∈ R, V'.card := Finset.sum_le_sum fun q' hq' ↦ hq_max q' hq'
      _ = R.card * V'.card := by simp
  have hV_le_V' : V.card ≤ 6 * m * V'.card := by
    have hR_le_2m : R.card ≤ 2 * m := hRcard.trans (Nat.sub_le _ _)
    have h1 : 2 * V.card ≤ 3 * (R.card * V'.card) := hG_ge.trans (Nat.mul_le_mul_left 3 hG_le_RV')
    have h2 : 3 * (R.card * V'.card) ≤ 3 * (2 * m * V'.card) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right V'.card hR_le_2m)
    linarith
  refine ⟨V', C', ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hVV₀ (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)
  · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hqR).2, hCcard]
  · intro v hv a ha
    have hvV := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    rcases Finset.mem_insert.mp ha with rfl | haC
    · obtain ⟨huv, hcol⟩ := (Finset.mem_filter.mp hv).2
      rw [← hcol, c.get_comm v u huv]
      exact mem_incidentColors_of_ne huv.symm
    · exact hCsub v hvV haC
  · calc n ≤ 2 * (6 * m) ^ j * V.card := hVsize
      _ ≤ 2 * (6 * m) ^ j * (6 * m * V'.card) := Nat.mul_le_mul_left _ hV_le_V'
      _ = 2 * (6 * m) ^ (j + 1) * V'.card := by rw [pow_succ]; ring

/-- For `m ≥ 2`, `D = (6 * m) ^ (6 * m)`, and `n ≥ 2`, if every colour in an edge colouring `c`
of `K_n` is used on at most `n.choose 2 / D` edges, then at most `n / 2` vertices `v` have
`(incidentColors c v).card ≤ 2 * m`. -/
theorem smallcolour {n m : ℕ} {α : Type*} [DecidableEq α]
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : SimpleGraph.TopEdgeLabeling (Fin n) α}
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (((6 * m) ^ (6 * m) : ℕ) : ℝ)) :
    ((Finset.univ.filter fun v : Fin n ↦
      (incidentColors c v).card ≤ 2 * m).card : ℝ) ≤ (n : ℝ) / 2 := by
  by_contra hlt
  push Not at hlt
  let V₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ (incidentColors c v).card ≤ 2 * m
  have hV₀_prop : ∀ v ∈ V₀, (incidentColors c v).card ≤ 2 * m := fun v hv ↦
    (Finset.mem_filter.mp hv).2
  have hV₀_size : n ≤ 2 * (6 * m) ^ 0 * V₀.card := by
    have hnat : n < 2 * V₀.card := by exact_mod_cast (by linarith : (n : ℝ) < 2 * (V₀.card : ℝ))
    simp [Nat.le_of_lt hnat]
  let D : ℕ := (6 * m) ^ (6 * m)
  have h6m_pos : 0 < 6 * m := by omega
  have hDpos : 0 < D := Nat.pow_pos h6m_pos
  have hD_le : D ≤ n.choose 2 := le_choose_two_of_color_bound hn hDpos hc
  have hn_sq : D < n * n := by have := two_mul_choose_two_le_sq n; omega
  have hn_pow : (6 * m) ^ (3 * m) < n := by
    have hsq : ((6 * m) ^ (3 * m)) * ((6 * m) ^ (3 * m)) < n * n := by
      calc ((6 * m) ^ (3 * m)) * ((6 * m) ^ (3 * m))
          = D := by dsimp only [D]; rw [← Nat.pow_add]; congr 1; omega
        _ < n * n := hn_sq
    nlinarith
  have hind :
      ∀ j ≤ 2 * m, ∃ (V : Finset (Fin n)) (C : Finset α),
        V ⊆ V₀ ∧ C.card = j ∧ (∀ v ∈ V, C ⊆ incidentColors c v) ∧
          n ≤ 2 * (6 * m) ^ j * V.card := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨V₀, ∅, Subset.rfl, rfl, fun _ _ ↦ Finset.empty_subset _, hV₀_size⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨V, C, hVV₀, hCcard, hCsub, hVsize⟩ := ih (by omega)
      exact smallcolour_step hm hn_pow hc hV₀_prop (by omega) hVV₀ hCcard hCsub hVsize
  obtain ⟨V, C, hVV₀, hCcard, hCsub, hVsize⟩ := hind (2 * m) le_rfl
  have hinc_eq : ∀ v ∈ V, incidentColors c v = C := fun v hv ↦
    (Finset.eq_of_subset_of_card_le (hCsub v hv) ((hV₀_prop v (hVV₀ hv)).trans (by omega))).symm
  have hV_ge_2 : 2 ≤ V.card := by
    have h4m : 4 ≤ (6 * m) ^ m :=
      (by decide : 4 ≤ 12 ^ 2).trans
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right h6m_pos hm))
    have hpow_ge : 4 * (6 * m) ^ (2 * m) ≤ (6 * m) ^ (3 * m) :=
      (Nat.mul_le_mul_right _ h4m).trans_eq (by rw [← Nat.pow_add]; congr 1; omega)
    have hlt' : 4 * (6 * m) ^ (2 * m) < 2 * (6 * m) ^ (2 * m) * V.card :=
      (hpow_ge.trans_lt hn_pow).trans_le hVsize
    have hpow_pos : 0 < (6 * m) ^ (2 * m) := Nat.pow_pos h6m_pos
    nlinarith
  have hV_sq : V.card * V.card ≤ 4 * V.card.choose 2 := by
    rw [Nat.choose_two_right,
      show 4 * (V.card * (V.card - 1) / 2) = 2 * (V.card * (V.card - 1)) by
        have := (Nat.even_mul_pred_self V.card).two_dvd; omega]
    have h2 : V.card ≤ 2 * (V.card - 1) := by omega
    nlinarith
  let E := Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id α (c e) ∈ C
  have hchoose_le_E : V.card.choose 2 ≤ E.card := by
    let emb : V ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    let hom : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph (Fin n)) := ⟨emb, by simp⟩
    have hcard_top : Fintype.card (⊤ : SimpleGraph V).edgeSet = V.card.choose 2 := by
      rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_coe]
    rw [← hcard_top, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn hom.mapEdgeSet ?_ ?_
    · rintro ⟨e, he⟩ _
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
        have hab : a.1 ≠ b.1 := Subtype.val_injective.ne he
        have hcol : c (hom.mapEdgeSet ⟨s(a, b), he⟩) = c.get a.1 b.1 hab := rfl
        rw [hcol, ← hinc_eq a.1 a.2]
        exact mem_incidentColors_of_ne hab
    · rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ heq
      exact Subtype.ext (Sym2.map.injective emb.injective (congrArg Subtype.val heq))
  have hE_real := card_filter_mem_le hc C
  rw [hCcard] at hE_real
  have hE_nat : E.card * D ≤ 2 * m * n.choose 2 := by
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have hmul : (E.card : ℝ) * (D : ℝ) ≤ (2 * m : ℝ) * (n.choose 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hE_real hD_pos_r.le
      dsimp only [D] at h1 ⊢
      push_cast at h1 ⊢
      rwa [mul_assoc (2 * (m : ℝ)), div_mul_cancel₀ _ (by positivity)] at h1
    exact_mod_cast hmul
  have hpow4m : (6 * m) ^ (2 * m) * (6 * m) ^ (2 * m) = (6 * m) ^ (4 * m) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hfinal : n * n * D ≤ 16 * (6 * m) ^ (4 * m) * m * (n * n) := by
    calc n * n * D
        ≤ (2 * (6 * m) ^ (2 * m) * V.card) * (2 * (6 * m) ^ (2 * m) * V.card) * D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hVsize hVsize)
      _ = 4 * (6 * m) ^ (4 * m) * (V.card * V.card) * D := by rw [← hpow4m]; ring
      _ ≤ 4 * (6 * m) ^ (4 * m) * (4 * V.card.choose 2) * D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV_sq)
      _ = 16 * (6 * m) ^ (4 * m) * (V.card.choose 2 * D) := by ring
      _ ≤ 16 * (6 * m) ^ (4 * m) * (E.card * D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose_le_E)
      _ ≤ 16 * (6 * m) ^ (4 * m) * (2 * m * n.choose 2) := Nat.mul_le_mul_left _ hE_nat
      _ = 16 * (6 * m) ^ (4 * m) * m * (2 * n.choose 2) := by ring
      _ ≤ 16 * (6 * m) ^ (4 * m) * m * (n * n) :=
          Nat.mul_le_mul_left _ (two_mul_choose_two_le_sq n)
  have hcancel1 : D ≤ 16 * (6 * m) ^ (4 * m) * m := by
    have hnn_pos : 0 < n * n := by nlinarith
    exact Nat.le_of_mul_le_mul_left (by linarith : n * n * D ≤ n * n * _) hnn_pos
  have hD_split : D = (6 * m) ^ (4 * m) * (6 * m) ^ (2 * m) := by
    dsimp only [D]; rw [← Nat.pow_add]; congr 1; omega
  rw [hD_split] at hcancel1
  have hcancel2 : (6 * m) ^ (2 * m) ≤ 16 * m :=
    Nat.le_of_mul_le_mul_left (by linarith : (6 * m) ^ (4 * m) * _ ≤ _ * (16 * m))
      (Nat.pow_pos h6m_pos)
  have hge : 16 * m < (6 * m) ^ (2 * m) := by
    calc 16 * m < (6 * m) ^ 2 := by nlinarith
      _ ≤ (6 * m) ^ (2 * m) := Nat.pow_le_pow_right h6m_pos (by omega)
  omega

end SmallColour

/-! ### 3. Rainbow Tree Embeddings -/

section TreeEmbedding

private lemma exists_rainbowCopy_of_isTree_two {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : Fintype.card W = 2) {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α) :
    SimpleGraph.HasRainbowCopy H c.labelGraph := by
  classical
  rw [SimpleGraph.hasRainbowCopy_labelGraph_iff]
  let eW : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let fFun : W → Fin n := fun w ↦ ⟨(eW w).val, by omega⟩
  have hf_inj : Function.Injective fFun := fun x y hxy ↦
    eW.injective (Fin.ext (by simpa [fFun] using congrArg Fin.val hxy))
  let f : H.Copy (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨fFun, fun hadj ↦ hf_inj.ne (H.ne_of_adj hadj)⟩, hf_inj⟩
  have hE_card : Fintype.card H.edgeSet = 1 := by
    have hc := hH.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card, hcard] at hc
    omega
  have hE_sub : Subsingleton H.edgeSet := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact ⟨f, Function.injective_of_subsingleton _⟩

private lemma choose_two_le_eight_mul {n s : ℕ} (hs : 2 ≤ s) (hns : n ≤ 2 * s) :
    n.choose 2 ≤ 8 * s.choose 2 := by
  have h1 : n.choose 2 ≤ (2 * s).choose 2 := Nat.choose_le_choose 2 hns
  have hdvd2 : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
  have h2 : (2 * s).choose 2 = s * (2 * s - 1) := by
    rw [Nat.choose_two_right, show 2 * s * (2 * s - 1) = 2 * (s * (2 * s - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have h3 : 8 * s.choose 2 = 4 * s * (s - 1) := by
    rw [Nat.choose_two_right, show 8 * (s * (s - 1) / 2) = 4 * (2 * (s * (s - 1) / 2)) by ring,
      Nat.mul_div_cancel' hdvd2]
    ring
  have h4 : s * (2 * s - 1) ≤ 4 * s * (s - 1) := by
    have : 2 * s - 1 ≤ 4 * (s - 1) := by omega
    nlinarith
  omega

private lemma exists_rainbowCopy_of_isTree_succ.{u, v} {W : Type u} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree) {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card W = m + 1)
    {n : ℕ} (hn : 2 ≤ n) {α : Type v} [DecidableEq α]
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α)
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (((6 * (m + 1)) ^ (6 * (m + 1)) : ℕ) : ℝ))
    (ih : ∀ {W' : Type u} [Fintype W'] {H' : SimpleGraph W'},
      H'.IsTree → Fintype.card W' = m →
      ∀ {n' : ℕ}, 2 ≤ n' → ∀ {α' : Type v} [DecidableEq α']
        (c' : SimpleGraph.TopEdgeLabeling (Fin n') α'),
        (∀ i : α',
          ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n')).edgeSet ↦
            @id α' (c' e) = i).card : ℝ) ≤
            (n'.choose 2 : ℝ) / (((6 * m) ^ (6 * m) : ℕ) : ℝ)) →
        SimpleGraph.HasRainbowCopy H' c'.labelGraph) :
    SimpleGraph.HasRainbowCopy H c.labelGraph := by
  classical
  let D₁ : ℕ := (6 * (m + 1)) ^ (6 * (m + 1))
  let D₀ : ℕ := (6 * m) ^ (6 * m)
  have hD₁_pos : 0 < D₁ := Nat.pow_pos (by omega)
  have hD₀_pos : 0 < D₀ := Nat.pow_pos (by omega)
  let S : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ 2 * (m + 1) + 1 ≤ (incidentColors c v).card
  have hsmall := smallcolour (n := n) (m := m + 1) (by omega) hn hc
  have hcompl_eq :
      Finset.univ \ S =
        Finset.univ.filter fun v : Fin n ↦ (incidentColors c v).card ≤ 2 * (m + 1) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter]
    omega
  have hn_le_2S : n ≤ 2 * S.card := by
    rw [← hcompl_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hsmall
    have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
    rw [Nat.cast_sub hS_le] at hsmall
    exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (S.card : ℝ))
  have hD₁_le : D₁ ≤ n.choose 2 := le_choose_two_of_color_bound hn hD₁_pos hc
  have hn_ge_4 : 4 ≤ n := by
    have hD₁_gt : 3 < D₁ :=
      (by decide : 3 < 18 ^ 18).trans_le
        ((Nat.pow_le_pow_left (by omega) 18).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    by_contra hlt
    have : n.choose 2 ≤ 3 := (Nat.choose_le_choose 2 (by omega : n ≤ 3)).trans (by decide)
    omega
  have hS_ge_2 : 2 ≤ S.card := by omega
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let ιS : Fin S.card ↪ Fin n :=
    ⟨fun i ↦ (eS.symm i).1, Subtype.val_injective.comp eS.symm.injective⟩
  let c' : SimpleGraph.TopEdgeLabeling (Fin S.card) α := c.pullback ιS
  have hc' : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin S.card)).edgeSet ↦
        @id α (c' e) = i).card : ℝ) ≤
        (S.card.choose 2 : ℝ) / (D₀ : ℝ) := by
    intro i
    let homS : (⊤ : SimpleGraph (Fin S.card)) →g (⊤ : SimpleGraph (Fin n)) := ⟨ιS, by simp⟩
    have hcard_le :
        (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin S.card)).edgeSet ↦
          @id α (c' e) = i).card ≤
          (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
            @id α (c e) = i).card := by
      refine Finset.card_le_card_of_injOn homS.mapEdgeSet ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, id_eq, c']
          at he ⊢
        exact he
      · rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ heq
        exact Subtype.ext (Sym2.map.injective ιS.injective (congrArg Subtype.val heq))
    have hratio : (n.choose 2 : ℝ) / (D₁ : ℝ) ≤ (S.card.choose 2 : ℝ) / (D₀ : ℝ) := by
      have h8 := choose_two_le_eight_mul hS_ge_2 hn_le_2S
      have h1 : 8 ≤ (6 * m) ^ 6 :=
        (by decide : 8 ≤ 12 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
      have hpow : 8 * D₀ ≤ D₁ := by
        calc 8 * D₀ ≤ (6 * m) ^ 6 * (6 * m) ^ (6 * m) := Nat.mul_le_mul_right _ h1
          _ = (6 * m) ^ (6 * m + 6) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ (6 * (m + 1)) ^ (6 * (m + 1)) := by
            simpa [show 6 * (m + 1) = 6 * m + 6 by ring] using
              Nat.pow_le_pow_left (by omega : 6 * m ≤ 6 * (m + 1)) _
      have hnat_mul : n.choose 2 * D₀ ≤ S.card.choose 2 * D₁ := by
        calc n.choose 2 * D₀ ≤ 8 * S.card.choose 2 * D₀ := Nat.mul_le_mul_right _ h8
          _ = S.card.choose 2 * (8 * D₀) := by ring
          _ ≤ S.card.choose 2 * D₁ := Nat.mul_le_mul_left _ hpow
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hD₁_pos) (Nat.cast_pos.mpr hD₀_pos)]
      exact_mod_cast hnat_mul
    exact (le_trans (by exact_mod_cast hcard_le) (hc i)).trans hratio
  have hW_nontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hdeg0⟩ := hH.exists_vert_degree_one_of_nontrivial
  obtain ⟨v₁, hadj01, hv₁_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg0
  have hv₁_ne : v₁ ≠ v₀ := (H.ne_of_adj hadj01).symm
  let W' := {w : W // w ∈ ({v₀}ᶜ : Set W)}
  let H' : SimpleGraph W' := H.induce ({v₀}ᶜ : Set W)
  have hH'_tree : H'.IsTree :=
    ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hdeg0, hH.isAcyclic.induce _⟩
  have hW'_card : Fintype.card W' = m := by
    change Fintype.card {w : W // w ≠ v₀} = m
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, hcard]
    rfl
  have hcopy' := ih hH'_tree hW'_card hS_ge_2 c' (by simpa only [D₀] using hc')
  rw [SimpleGraph.hasRainbowCopy_labelGraph_iff] at hcopy'
  obtain ⟨f', hf'_inj⟩ := hcopy'
  let u' : W' ↪ Fin n := f'.toEmbedding.trans ιS
  let v₁' : W' := ⟨v₁, hv₁_ne⟩
  let u₁ : Fin n := u' v₁'
  have hu₁_deg : 2 * (m + 1) + 1 ≤ (incidentColors c u₁).card :=
    (Finset.mem_filter.mp (eS.symm (f' v₁')).2).2
  let U_excl : Finset (Fin n) := (Finset.univ.erase v₁').image u'
  have hu₁_notMem_U : u₁ ∉ U_excl := by
    rintro hmem
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp hw).1 (u'.injective hw_eq)
  let C_excl : Finset α := U_excl.attach.image fun z ↦
    c.get u₁ z.1 (fun h ↦ hu₁_notMem_U (h ▸ z.2))
  let C_H' : Finset α := Finset.univ.image (SimpleGraph.EdgeLabeling.pullback c' f'.toHom)
  have hC_excl_le : C_excl.card ≤ m - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW'_card]
  have hC_H'_le : C_H'.card ≤ m - 1 := by
    have hE' : Fintype.card H'.edgeSet = m - 1 := by
      have hc := hH'_tree.card_edgeFinset
      rw [SimpleGraph.edgeFinset_card, hW'_card] at hc
      omega
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, hE'])
  have hrem_pos : 0 < (incidentColors c u₁ \ (C_excl ∪ C_H')).card := by
    have h1 := Finset.card_sdiff_add_card_inter (incidentColors c u₁) (C_excl ∪ C_H')
    have h2 : (incidentColors c u₁ ∩ (C_excl ∪ C_H')).card ≤ C_excl.card + C_H'.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp hrem_pos
  have hq_inc : q ∈ incidentColors c u₁ := (Finset.mem_sdiff.mp hq_mem).1
  have hq_not_excl : q ∉ C_excl := fun h ↦
    (Finset.mem_sdiff.mp hq_mem).2 (Finset.mem_union_left _ h)
  have hq_not_H' : q ∉ C_H' := fun h ↦
    (Finset.mem_sdiff.mp hq_mem).2 (Finset.mem_union_right _ h)
  obtain ⟨u₀, hu₁_u₀, hcol_q⟩ := mem_incidentColors.mp hq_inc
  have hu₀_not_u' : ∀ w : W', u₀ ≠ u' w := by
    intro w heq
    by_cases hw : w = v₁'
    · subst hw; exact hu₁_u₀ heq.symm
    · have hu₀_in : u₀ ∈ U_excl :=
        Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩, heq.symm⟩
      refine hq_not_excl ?_
      rw [← hcol_q]
      exact Finset.mem_image.mpr ⟨⟨u₀, hu₀_in⟩, Finset.mem_attach _ _, rfl⟩
  let fFun : W → Fin n := fun w ↦ if hw : w = v₀ then u₀ else u' ⟨w, hw⟩
  have hfFun_inj : Function.Injective fFun := by
    intro x y hxy
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀ <;>
      simp only [fFun, hx, hy, ↓reduceDIte] at hxy
    · exact hx.trans hy.symm
    · exact (hu₀_not_u' ⟨y, hy⟩ hxy).elim
    · exact (hu₀_not_u' ⟨x, hx⟩ hxy.symm).elim
    · exact congrArg Subtype.val (u'.injective hxy)
  let f : H.Copy (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨fFun, fun hadj ↦ hfFun_inj.ne (H.ne_of_adj hadj)⟩, hfFun_inj⟩
  rw [SimpleGraph.hasRainbowCopy_labelGraph_iff]
  refine ⟨f, fun e₁ e₂ heq ↦ ?_⟩
  let e₀ : H.edgeSet := ⟨s(v₀, v₁), hadj01⟩
  have he_dichotomy : ∀ e : H.edgeSet, e = e₀ ∨
      ∃ e' : H'.edgeSet,
        e = ⟨Sym2.map Subtype.val e'.1, by
          rcases e' with ⟨s', hs'⟩
          induction s' using Sym2.ind with | _ a b => exact hs'⟩ ∧
        SimpleGraph.EdgeLabeling.pullback c f.toHom e =
          SimpleGraph.EdgeLabeling.pullback c' f'.toHom e' := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha : a = v₀
      · subst ha; obtain rfl : b = v₁ := hv₁_uniq b he; exact Or.inl rfl
      · by_cases hb : b = v₀
        · subst hb; obtain rfl : a = v₁ := hv₁_uniq a he.symm
          exact Or.inl (Subtype.ext Sym2.eq_swap)
        · right
          refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩, rfl, ?_⟩
          have hfa : fFun a = ιS (f' ⟨a, ha⟩) := by simp only [fFun, ha, ↓reduceDIte]; rfl
          have hfb : fFun b = ιS (f' ⟨b, hb⟩) := by simp only [fFun, hb, ↓reduceDIte]; rfl
          change c ⟨s(fFun a, fFun b), _⟩ = c ⟨s(ιS (f' ⟨a, ha⟩), ιS (f' ⟨b, hb⟩)), _⟩
          refine congrArg c (Subtype.ext ?_)
          change s(fFun a, fFun b) = s(ιS (f' ⟨a, ha⟩), ιS (f' ⟨b, hb⟩))
          rw [hfa, hfb]
  have he₀_col : SimpleGraph.EdgeLabeling.pullback c f.toHom e₀ = q := by
    have hf₀ : fFun v₀ = u₀ := by simp only [fFun, ↓reduceDIte]
    have hf₁ : fFun v₁ = u₁ := by simp only [fFun, hv₁_ne, ↓reduceDIte]; rfl
    have hsub :
        (⟨s(fFun v₀, fFun v₁), f.toHom.map_rel hadj01⟩ :
          (⊤ : SimpleGraph (Fin n)).edgeSet) = ⟨s(u₁, u₀), hu₁_u₀⟩ := by
      refine Subtype.ext ?_
      change s(fFun v₀, fFun v₁) = s(u₁, u₀)
      rw [hf₀, hf₁, Sym2.eq_swap]
    change c ⟨s(fFun v₀, fFun v₁), f.toHom.map_rel hadj01⟩ = q
    rw [hsub, ← SimpleGraph.EdgeLabeling.get_eq c u₁ u₀ hu₁_u₀]
    exact hcol_q
  rcases he_dichotomy e₁ with rfl | ⟨e₁', rfl, h1⟩ <;>
    rcases he_dichotomy e₂ with rfl | ⟨e₂', rfl, h2⟩
  · rfl
  · rw [he₀_col, h2] at heq
    exact False.elim (hq_not_H' (Finset.mem_image.mpr ⟨e₂', Finset.mem_univ _, heq.symm⟩))
  · rw [he₀_col, h1] at heq
    exact False.elim (hq_not_H' (Finset.mem_image.mpr ⟨e₁', Finset.mem_univ _, heq⟩))
  · rw [h1, h2] at heq
    obtain rfl := hf'_inj heq
    rfl

/-- For `m ≥ 2`, `n ≥ 2`, and any tree `H` on `m` vertices, every edge colouring of `K_n` in
which each colour appears on at most `n.choose 2 / (6 * m) ^ (6 * m)` edges contains a rainbow
copy of `H`. -/
theorem exists_rainbowCopy_of_isTree {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card W = m)
    {n : ℕ} (hn : 2 ≤ n) {α : Type*} [DecidableEq α]
    (c : SimpleGraph.TopEdgeLabeling (Fin n) α)
    (hc : ∀ i : α,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id α (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (((6 * m) ^ (6 * m) : ℕ) : ℝ)) :
    SimpleGraph.HasRainbowCopy H c.labelGraph := by
  induction m, hm using Nat.le_induction generalizing W H n α with
  | base => exact exists_rainbowCopy_of_isTree_two hH hcard hn c
  | succ m' hm' ih => exact exists_rainbowCopy_of_isTree_succ hH hm' hcard hn c hc ih

/-- For every `m ≥ 2`, there exists a positive constant `D` such that for any tree `H` on `m`
vertices and any `n ≥ 2`, every edge colouring of `K_n` using each colour on at most
`n.choose 2 / D` edges contains a rainbow copy of `H`. -/
theorem tree2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ D : ℕ, 0 < D ∧
      ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
        H.IsTree → Fintype.card W = m →
        ∀ {n : ℕ}, 2 ≤ n → ∀ {α : Type*} [DecidableEq α]
          (c : SimpleGraph.TopEdgeLabeling (Fin n) α),
          (∀ i : α,
            ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
              @id α (c e) = i).card : ℝ) ≤ (n.choose 2 : ℝ) / (D : ℝ)) →
          SimpleGraph.HasRainbowCopy H c.labelGraph :=
  ⟨(6 * m) ^ (6 * m), Nat.pow_pos (by omega),
    fun _ hH hcard _ hn _ _ c hc ↦ exists_rainbowCopy_of_isTree hH hm hcard hn c hc⟩

/-- For `m ≥ 2`, `n ≥ 2`, and a tree `H` on `m` vertices, any `k`-edge-colouring of `K_n` in
which each colour appears on at most `n.choose 2 / (6 * m) ^ (6 * m)` edges is not rainbow
`H`-free. -/
theorem not_isRainbowFree_of_isTree {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card W = m)
    {n k : ℕ} (hn : 2 ≤ n) (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (hc : ∀ i : Fin k,
      ((Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin k) (c e) = i).card : ℝ) ≤
        (n.choose 2 : ℝ) / (((6 * m) ^ (6 * m) : ℕ) : ℝ)) :
    ¬ IsRainbowFree H c := by
  rw [isRainbowFree_def, SimpleGraph.rainbowFree_iff_not_hasRainbowCopy, not_not]
  exact exists_rainbowCopy_of_isTree hH hm hcard hn c hc

end TreeEmbedding

/-! ### 4. Infinite Threshold for Forests -/

section ForestThreshold

private lemma tree1_of_card_le_one {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 1) :
    ∀ᶠ k in Filter.atTop, rainbowColorThreshold H k = ⊤ := by
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk ↦ rainbowColorThreshold_eq_top_iff.mpr fun N hreal ↦ ?_⟩
  let n : ℕ := max N 2
  let e : Fin k → ℕ := fun i ↦ if i.val = 0 then n.choose 2 else 0
  let i₀ : Fin k := ⟨0, hk⟩
  have he : IsNGoodSequence n k e := by
    rw [isNGoodSequence_iff, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [e, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    simp only [e, i₀, ↓reduceIte]
  obtain ⟨c, _, hc_rf⟩ := hreal n (le_max_left N 2) e he
  have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW
  have hE_empty : IsEmpty H.edgeSet := ⟨fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ u v => exact H.ne_of_adj hs (Subsingleton.elim u v)⟩
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let fFun : W → Fin n := fun w ↦ ⟨(eW w).val, by omega⟩
  have hf_inj : Function.Injective fFun := fun x y hxy ↦
    eW.injective (Fin.ext (by simpa [fFun] using congrArg Fin.val hxy))
  rw [isRainbowFree_iff] at hc_rf
  exact hc_rf ⟨⟨fFun, fun hadj ↦ hf_inj.ne (H.ne_of_adj hadj)⟩, hf_inj⟩
    (Function.injective_of_subsingleton _)

private lemma card_filter_fin_lt {k r : ℕ} (hr : r < k) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < r).card = r := by
  conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
  refine Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun j _ ↦ ⟨⟨j.val, Nat.lt_trans j.isLt hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)

/-- For every finite acyclic graph (forest) `H`, the rainbow colour distribution threshold
`rainbowColorThreshold H k` equals `⊤` for all sufficiently large `k`. -/
theorem tree1 {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∀ᶠ k in Filter.atTop, rainbowColorThreshold H k = ⊤ := by
  have : Fintype W := Fintype.ofFinite W
  by_cases hW : Fintype.card W ≤ 1
  · exact tree1_of_card_le_one H hW
  · have hm : 2 ≤ Fintype.card W := by omega
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨F, hHF, -, hFtree⟩ :=
      SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hH
    obtain ⟨D, hDpos, hD⟩ := tree2 hm
    rw [Filter.eventually_atTop]
    refine ⟨2 * D, fun k hk ↦ rainbowColorThreshold_eq_top_iff.mpr fun N hreal ↦ ?_⟩
    have hk_pos : 0 < k := by omega
    let n : ℕ := max N (2 * k + 2)
    have hn_ge_2 : 2 ≤ n := by omega
    have h2k_le_choose : 2 * k ≤ n.choose 2 := by
      have h1 : (2 * k + 2).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (le_max_right _ _)
      have h2 : (2 * k + 2).choose 2 = (k + 1) * (2 * k + 1) := by
        rw [Nat.choose_two_right, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
          show (2 * k + 2) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      nlinarith
    let q : ℕ := n.choose 2 / k
    let r : ℕ := n.choose 2 % k
    let e : Fin k → ℕ := fun i ↦ q + if i.val < r then 1 else 0
    have he_good : IsNGoodSequence n k e := by
      rw [isNGoodSequence_iff]
      have hsum :
          ∑ i : Fin k, e i = k * q + (Finset.univ.filter fun i : Fin k ↦ i.val < r).card := by
        simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Finset.sum_ite, mul_one, mul_zero, add_zero]
      rw [hsum, card_filter_fin_lt (Nat.mod_lt _ hk_pos), Nat.div_add_mod]
    obtain ⟨c, hc_dist, hc_rf⟩ := hreal n (le_max_left _ _) e he_good
    have hc_bound : ∀ i : Fin k,
        ((Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (c edge) = i).card : ℝ) ≤ (n.choose 2 : ℝ) / (D : ℝ) := by
      intro i
      rw [(hasColorDistribution_iff.mp hc_dist) i]
      have hei_le : e i ≤ q + 1 := by dsimp only [e]; split_ifs <;> omega
      have hq_mul : k * q ≤ n.choose 2 := Nat.mul_div_le _ _
      have h2Dq : 2 * D * q ≤ n.choose 2 := (Nat.mul_le_mul_right q hk).trans hq_mul
      have h2D_le : 2 * D ≤ n.choose 2 := by omega
      have hmul_D : e i * D ≤ n.choose 2 :=
        (Nat.mul_le_mul_right D hei_le).trans (by nlinarith)
      rw [le_div_iff₀ (Nat.cast_pos.mpr hDpos)]
      exact_mod_cast hmul_D
    have hcopy := hD F hFtree rfl hn_ge_2 c hc_bound
    have hnot_rf : ¬ IsRainbowFree F c := by
      rw [isRainbowFree_def, SimpleGraph.rainbowFree_iff_not_hasRainbowCopy, not_not]
      exact hcopy
    exact hnot_rf (hc_rf.of_le_left hHF)

/-- Every finite graph `H` with `posDegeneracy H = 1` satisfies `rainbowColorThreshold H k = ⊤`
for all sufficiently large `k`. -/
theorem tree1_of_posDegeneracy_eq_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : posDegeneracy H = 1) :
    ∀ᶠ k in Filter.atTop, rainbowColorThreshold H k = ⊤ :=
  tree1 (posDegeneracy_eq_one_iff_isAcyclic.mp hH)

end ForestThreshold

end Papers.arxiv_2309_05606
