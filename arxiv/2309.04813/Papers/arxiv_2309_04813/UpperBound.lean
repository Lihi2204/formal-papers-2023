module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Monotone.SignMonotone
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith

/-!
# Partite Matchings and the Interval-Wise Upper Bound

Formalization of the $\lambda$-partite and interval-wise $\lambda$-partite matching
infrastructure and Lemma 3.2 of Lisa Sauermann and Dmitrii Zakharov,
*A Sharp Ramsey Theorem for Ordered Hypergraph Matchings* (`arXiv:2309.04813`,
`journal_version.tex`):

1. **Partite and interval-wise partite matchings (`IsCompPartite`, `IsIntervalWiseCompPartite`)**:
   integer matchings partitioned by non-integer thresholds $x_0 < \dots < x_s \in \mathbb{R}
   \setminus \mathbb{Z}$ with $|e \cap (x_{i-1}, x_i)| = \lambda_i$, plus submatching closure,
   singleton membership (`isCompPartite_single`), backward monotonicity along refinement
   (`IsCompPartite.of_compRefines`), and equivalence with interval-wise partiteness at
   $(1, \dots, 1)$ (`isIntervalWiseCompPartite_ones_iff`).
2. **Relative patterns and interval-wise upper bound (`edgePairPattern_eq_of_signLT`,
   `edgePairPattern_mem_patternClass_of_isIntervalWiseCompPartite`,
   `card_le_prod_of_isIntervalWiseCompPartite`)**:
   characterizing edge-pair patterns in interval-wise $\lambda$-partite matchings and bounding
   $|\mathcal{H}| \le \prod_{P \in \mathcal{P}(\lambda)} m_P$ via the multi-dimensional
   Erdős–Szekeres theorem (`Order.card_le_prod_of_hasDistinctCoords`).

## Main declarations

- `edgeSlice`, `HasPartiteThresholds`, `IsCompPartite`, `DisjointConvexHull`,
  `HasIntervalWiseThresholds`, `IsIntervalWiseCompPartite`.
- `IsCompPartite.submatching`, `IsIntervalWiseCompPartite.submatching`,
  `pairwiseDisjoint_edgeSlice`, `mem_edgeSlice_bounds_of_hasPartiteThresholds`,
  `existsUnique_slice_of_hasPartiteThresholds`, `edge_lt_of_slice_lt`,
  `isCompPartite_single`, `IsCompPartite.of_compRefines`, `isIntervalWiseCompPartite_ones_iff`.
- `edgePairPattern_eq_of_signLT`,
  `edgePairPattern_mem_patternClass_of_hasIntervalWiseThresholds`,
  `edgePairPattern_mem_patternClass_of_isIntervalWiseCompPartite`,
  `card_le_prod_of_isIntervalWiseCompPartite`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 3 (Definition `\label{def-s-partite}`, lines 288–354): `IsCompPartite`,
  `IsIntervalWiseCompPartite`, `isCompPartite_single`, `IsCompPartite.of_compRefines`,
  `isIntervalWiseCompPartite_ones_iff`,
  `edgePairPattern_mem_patternClass_of_isIntervalWiseCompPartite`.
- Section 3 (Lemma `\label{obs-interval-wise}`, lines 358–376):
  `edgePairPattern_eq_of_signLT`, `card_le_prod_of_isIntervalWiseCompPartite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset PaperLib

/-! ### $\lambda$-partite and interval-wise $\lambda$-partite matchings -/

section Partite

/-- Cut `c`-th piece of an edge `e : Finset ℤ` inside the open real interval `(a, b)`. -/
noncomputable def edgeSlice (e : Finset ℤ) (a b : ℝ) : Finset ℤ :=
  e.filter fun z : ℤ ↦ a < (z : ℝ) ∧ (z : ℝ) < b

/-- Definitional characterization of `edgeSlice`. -/
theorem edgeSlice_def (e : Finset ℤ) (a b : ℝ) :
    edgeSlice e a b = e.filter fun z : ℤ ↦ a < (z : ℝ) ∧ (z : ℝ) < b := rfl

@[simp, grind =] lemma mem_edgeSlice {e : Finset ℤ} {a b : ℝ} {z : ℤ} :
    z ∈ edgeSlice e a b ↔ z ∈ e ∧ a < (z : ℝ) ∧ (z : ℝ) < b := by
  simp [edgeSlice]

/-- Witness structure for thresholds $x_0 < x_1 < \dots < x_s$ in $\mathbb{R} \setminus \mathbb{Z}$
certifying that every edge of `H` meets $(x_{i-1}, x_i)$ in `c.blocksFun i` elements. -/
def HasPartiteThresholds {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r)
    (x : Fin (c.length + 1) → ℝ) : Prop :=
  StrictMono x ∧
    (∀ i : Fin (c.length + 1), ∀ z : ℤ, x i ≠ (z : ℝ)) ∧
    ∀ e ∈ H.edges, ∀ i : Fin c.length,
      (edgeSlice e (x i.castSucc) (x i.succ)).card = c.blocksFun i

/-- Definitional characterization of `HasPartiteThresholds`. -/
theorem hasPartiteThresholds_def {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r)
    (x : Fin (c.length + 1) → ℝ) :
    HasPartiteThresholds H c x ↔
      StrictMono x ∧
        (∀ i : Fin (c.length + 1), ∀ z : ℤ, x i ≠ (z : ℝ)) ∧
        ∀ e ∈ H.edges, ∀ i : Fin c.length,
          (edgeSlice e (x i.castSucc) (x i.succ)).card = c.blocksFun i := Iff.rfl

/-- An ordered integer matching `H` is **$\lambda$-partite** for `c : Composition r` if there
exist thresholds $x_0 < \dots < x_s$ in $\mathbb{R} \setminus \mathbb{Z}$ with
$|e \cap (x_{i-1}, x_i)| = \lambda_i$ for every $e \in \HH$ and every $i$. -/
def IsCompPartite {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r) : Prop :=
  ∃ x : Fin (c.length + 1) → ℝ, HasPartiteThresholds H c x

/-- Definitional characterization of `IsCompPartite`. -/
theorem isCompPartite_def {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r) :
    IsCompPartite H c ↔ ∃ x : Fin (c.length + 1) → ℝ, HasPartiteThresholds H c x := Iff.rfl

/-- Two nonempty integer finsets have disjoint convex hulls in `ℝ` iff the minimum of one exceeds
the maximum of the other, or vice versa. -/
def DisjointConvexHull (s t : Finset ℤ) : Prop :=
  (∃ hs : s.Nonempty, ∃ ht : t.Nonempty, s.max' hs < t.min' ht ∨ t.max' ht < s.min' hs)

/-- Definitional characterization of `DisjointConvexHull`. -/
theorem disjointConvexHull_def (s t : Finset ℤ) :
    DisjointConvexHull s t ↔
      ∃ hs : s.Nonempty, ∃ ht : t.Nonempty, s.max' hs < t.min' ht ∨ t.max' ht < s.min' hs :=
  Iff.rfl

/-- Witness condition that `x` makes `H` **interval-wise $\lambda$-partite**. -/
def HasIntervalWiseThresholds {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r)
    (x : Fin (c.length + 1) → ℝ) : Prop :=
  HasPartiteThresholds H c x ∧
    ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → ∀ i : Fin c.length,
      DisjointConvexHull
        (edgeSlice e (x i.castSucc) (x i.succ))
        (edgeSlice f (x i.castSucc) (x i.succ))

/-- Definitional characterization of `HasIntervalWiseThresholds`. -/
theorem hasIntervalWiseThresholds_def {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r)
    (x : Fin (c.length + 1) → ℝ) :
    HasIntervalWiseThresholds H c x ↔
      HasPartiteThresholds H c x ∧
        ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → ∀ i : Fin c.length,
          DisjointConvexHull
            (edgeSlice e (x i.castSucc) (x i.succ))
            (edgeSlice f (x i.castSucc) (x i.succ)) := Iff.rfl

/-- An ordered integer matching `H` is **interval-wise $\lambda$-partite** for `c : Composition r`
if there exist thresholds $x_0 < \dots < x_s$ making `H` $\lambda$-partite such that for each
part $i$, the intervals $\mathrm{conv}(e \cap (x_{i-1}, x_i))$ are pairwise disjoint across
$e \in \HH$. -/
def IsIntervalWiseCompPartite {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r) : Prop :=
  ∃ x : Fin (c.length + 1) → ℝ, HasIntervalWiseThresholds H c x

/-- Definitional characterization of `IsIntervalWiseCompPartite`. -/
theorem isIntervalWiseCompPartite_def {r : ℕ} (H : OrderedMatching r ℤ) (c : Composition r) :
    IsIntervalWiseCompPartite H c ↔
      ∃ x : Fin (c.length + 1) → ℝ, HasIntervalWiseThresholds H c x := Iff.rfl

/-- Passing to a submatching preserves `IsCompPartite`. -/
theorem IsCompPartite.submatching {r : ℕ} {H : OrderedMatching r ℤ} {c : Composition r}
    (hH : IsCompPartite H c) {S : Finset (Finset ℤ)} (hS : S ⊆ H.edges) :
    IsCompPartite (H.submatching S hS) c := by
  rcases hH with ⟨x, hxmono, hxnot, hxcards⟩
  exact ⟨x, hxmono, hxnot, fun e he i ↦ hxcards e (hS he) i⟩

/-- Passing to a submatching preserves `IsIntervalWiseCompPartite`. -/
theorem IsIntervalWiseCompPartite.submatching {r : ℕ} {H : OrderedMatching r ℤ}
    {c : Composition r} (hH : IsIntervalWiseCompPartite H c) {S : Finset (Finset ℤ)}
    (hS : S ⊆ H.edges) :
    IsIntervalWiseCompPartite (H.submatching S hS) c := by
  rcases hH with ⟨x, ⟨hxmono, hxnot, hxcards⟩, hxdisj⟩
  exact ⟨x, ⟨hxmono, hxnot, fun e he i ↦ hxcards e (hS he) i⟩,
    fun e he f hf hne i ↦ hxdisj e (hS he) f (hS hf) hne i⟩

/-- Strictly monotone thresholds slice any integer finset into pairwise disjoint parts. -/
theorem pairwiseDisjoint_edgeSlice {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (e : Finset ℤ) (S : Finset (Fin n)) :
    (S : Set (Fin n)).PairwiseDisjoint
      fun i : Fin n ↦ edgeSlice e (x i.castSucc) (x i.succ) := by
  intro i _ j _ hne
  refine Finset.disjoint_left.mpr fun z hzi hzj ↦ ?_
  have hi := (mem_edgeSlice.mp hzi).2
  have hj := (mem_edgeSlice.mp hzj).2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := hx.monotone (show i.succ ≤ j.castSucc from Fin.le_def.mpr hlt)
    linarith
  · have := hx.monotone (show j.succ ≤ i.castSucc from Fin.le_def.mpr hlt)
    linarith

/-- Every element `z ∈ e` for `e ∈ H.edges` lies strictly between `x 0` and `x (Fin.last _)`
when `HasPartiteThresholds H c x` holds. -/
theorem mem_edgeSlice_bounds_of_hasPartiteThresholds {r : ℕ} {H : OrderedMatching r ℤ}
    {c : Composition r} {x : Fin (c.length + 1) → ℝ} (hx : HasPartiteThresholds H c x)
    {e : Finset ℤ} (he : e ∈ H.edges) :
    (Finset.univ.biUnion fun i : Fin c.length ↦ edgeSlice e (x i.castSucc) (x i.succ)) = e := by
  have hsub :
      (Finset.univ.biUnion fun i : Fin c.length ↦ edgeSlice e (x i.castSucc) (x i.succ)) ⊆ e := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hi⟩
    exact (Finset.mem_filter.mp hi).1
  have hpw := pairwiseDisjoint_edgeSlice hx.1 e Finset.univ
  have hcard :
      (Finset.univ.biUnion fun i : Fin c.length ↦ edgeSlice e (x i.castSucc) (x i.succ)).card =
        e.card := by
    rw [Finset.card_biUnion (fun i _ j _ hne ↦ hpw (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hne)]
    simp_rw [hx.2.2 e he]
    rw [c.sum_blocksFun, H.card_eq e he]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard])

/-- In fact, every vertex `z ∈ e` satisfies `x 0 < z ∧ z < x (Fin.last _)` under
`HasPartiteThresholds H c x`, and belongs to a unique `edgeSlice`. -/
theorem existsUnique_slice_of_hasPartiteThresholds {r : ℕ} {H : OrderedMatching r ℤ}
    {c : Composition r} {x : Fin (c.length + 1) → ℝ} (hx : HasPartiteThresholds H c x)
    {e : Finset ℤ} (he : e ∈ H.edges) {z : ℤ} (hz : z ∈ e) :
    ∃! i : Fin c.length, z ∈ edgeSlice e (x i.castSucc) (x i.succ) := by
  have hunion := mem_edgeSlice_bounds_of_hasPartiteThresholds hx he
  rw [← hunion] at hz
  rcases Finset.mem_biUnion.mp hz with ⟨i, _, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  have hi2 := (mem_edgeSlice.mp hi).2
  have hj2 := (mem_edgeSlice.mp hj).2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := hx.1.monotone (show j.succ ≤ i.castSucc from Fin.le_def.mpr hlt)
    linarith
  · have := hx.1.monotone (show i.succ ≤ j.castSucc from Fin.le_def.mpr hlt)
    linarith

/-- For any `x : Fin (c.length + 1) → ℝ` with `HasPartiteThresholds H c x`, the elements of
`e ∩ (x i, x (i+1))` come in strict order across `i = 0, ..., c.length - 1`. -/
theorem edge_lt_of_slice_lt {r : ℕ} {H : OrderedMatching r ℤ} {c : Composition r}
    {x : Fin (c.length + 1) → ℝ} (hx : HasPartiteThresholds H c x)
    {i j : Fin c.length} (hij : i < j) {u v : ℤ} {e f : Finset ℤ}
    (hu : u ∈ edgeSlice e (x i.castSucc) (x i.succ))
    (hv : v ∈ edgeSlice f (x j.castSucc) (x j.succ)) : u < v := by
  have hu2 := (mem_edgeSlice.mp hu).2
  have hv2 := (mem_edgeSlice.mp hv).2
  have hle : i.succ ≤ j.castSucc := Fin.le_def.mpr hij
  have hxle := hx.1.monotone hle
  have : (u : ℝ) < (v : ℝ) := by linarith
  exact Int.cast_lt.mp this

/-- Every integer ordered matching is `(r)`-partite (`Composition.single r hr`). -/
theorem isCompPartite_single {r : ℕ} (hr : 0 < r) (H : OrderedMatching r ℤ) :
    IsCompPartite H (Composition.single r hr) := by
  classical
  have hlen : (Composition.single r hr).length = 1 := Composition.single_length hr
  let Bnat : ℕ := H.vertexSet.sup Int.natAbs + 1
  let B : ℤ := (Bnat : ℤ)
  have hB : ∀ e ∈ H.edges, ∀ z ∈ e, -(B : ℝ) < (z : ℝ) ∧ (z : ℝ) < (B : ℝ) := by
    intro e he z hz
    have hmem : z ∈ H.vertexSet := H.mem_vertexSet.mpr ⟨e, he, hz⟩
    have hle : z.natAbs ≤ H.vertexSet.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    have hlt_abs : |z| < B := by
      rw [← Int.natCast_natAbs z]
      exact Int.ofNat_lt.mpr (Nat.lt_succ_of_le hle)
    have h1 : -B < z ∧ z < B := abs_lt.mp hlt_abs
    have hlo : ((-B : ℤ) : ℝ) < (z : ℝ) := Int.cast_lt.mpr h1.1
    rw [Int.cast_neg] at hlo
    exact ⟨hlo, Int.cast_lt.mpr h1.2⟩
  let x : Fin ((Composition.single r hr).length + 1) → ℝ := fun i ↦
    if i.1 = 0 then (-(B : ℝ) - (1 : ℝ) / 2) else ((B : ℝ) + (1 : ℝ) / 2)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro a b hab
    have ha0 : a.1 = 0 := by omega
    have hb0 : b.1 ≠ 0 := by omega
    dsimp only [x]
    rw [ite_eq_left ha0, ite_eq_right hb0]
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := by
      have : (0 : ℤ) ≤ B := by dsimp only [B, Bnat]; omega
      exact_mod_cast this
    linarith
  · intro i z heq
    dsimp only [x] at heq
    by_cases hi : i.1 = 0
    · rw [ite_eq_left hi] at heq
      have hlo : ((-B - 1 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; push_cast; linarith
      have hhi : (z : ℝ) < ((-B : ℤ) : ℝ) := by rw [← heq]; push_cast; linarith
      have h1 := Int.cast_lt.mp hlo
      have h2 := Int.cast_lt.mp hhi
      omega
    · rw [ite_eq_right hi] at heq
      have hlo : ((B : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; linarith
      have hhi : (z : ℝ) < ((B + 1 : ℤ) : ℝ) := by rw [← heq]; push_cast; linarith
      have h1 := Int.cast_lt.mp hlo
      have h2 := Int.cast_lt.mp hhi
      omega
  · intro e he i
    have hi_lt : i.1 < 1 := hlen ▸ i.isLt
    have hi0 : (i.castSucc : ℕ) = 0 := by rw [Fin.val_castSucc]; omega
    have hi1 : (i.succ : ℕ) ≠ 0 := by rw [Fin.val_succ]; omega
    have hx0 : x i.castSucc = -(B : ℝ) - 1 / 2 := by dsimp only [x]; rw [ite_eq_left hi0]
    have hx1 : x i.succ = (B : ℝ) + 1 / 2 := by dsimp only [x]; rw [ite_eq_right hi1]
    have hsub : edgeSlice e (x i.castSucc) (x i.succ) = e := by
      ext z
      simp only [mem_edgeSlice, and_iff_left_iff_imp]
      intro hz
      have hb := hB e he z hz
      rw [hx0, hx1]
      constructor <;> linarith
    rw [hsub, H.card_eq e he]
    have hi' : (i : ℕ) = 0 := by omega
    have : i = ⟨0, (Composition.single r hr).length_pos_iff.mpr hr⟩ := Fin.ext hi'
    rw [this, Composition.single_blocksFun]

/-- If `H` is $\lambda$-partite and $\lambda' \succ \lambda$, then `H` is $\lambda'$-partite
(monotone backward along `CompRefines`). -/
theorem IsCompPartite.of_compRefines {r : ℕ} {H : OrderedMatching r ℤ}
    {c₁ c₂ : Composition r} (href : CompRefines c₁ c₂) (h2 : IsCompPartite H c₂) :
    IsCompPartite H c₁ := by
  rcases h2 with ⟨y, hymono, hynot, hycards⟩
  have hbd_ex : ∀ j : ℕ, j ≤ c₁.length →
      ∃ k : ℕ, k ≤ c₂.length ∧ c₂.sizeUpTo k = c₁.sizeUpTo j := by
    intro j hj
    have hj_mem : c₁.boundary ⟨j, Nat.lt_succ_of_le hj⟩ ∈ c₁.boundaries :=
      Finset.mem_map.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, rfl⟩
    have hj_mem2 := href.subset hj_mem
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding] at hj_mem2
    rcases hj_mem2 with ⟨k, hk_eq⟩
    have hk_val : c₂.sizeUpTo k.1 = c₁.sizeUpTo j := by
      simpa [Composition.boundary] using Fin.ext_iff.mp hk_eq
    exact ⟨k.1, Nat.lt_succ_iff.mp k.isLt, hk_val⟩
  let idx (j : Fin (c₁.length + 1)) : Fin (c₂.length + 1) :=
    ⟨(hbd_ex j.1 (Nat.lt_succ_iff.mp j.isLt)).choose,
      Nat.lt_succ_of_le (hbd_ex j.1 (Nat.lt_succ_iff.mp j.isLt)).choose_spec.1⟩
  have hidx_eq : ∀ j : Fin (c₁.length + 1), c₂.sizeUpTo (idx j) = c₁.sizeUpTo j := fun j ↦
    (hbd_ex j.1 (Nat.lt_succ_iff.mp j.isLt)).choose_spec.2
  have hidx_mono : StrictMono idx := by
    intro a b hab
    change (idx a : ℕ) < (idx b : ℕ)
    by_contra hge
    push Not at hge
    have h1 : c₂.sizeUpTo (idx b) ≤ c₂.sizeUpTo (idx a) := c₂.monotone_sizeUpTo hge
    rw [hidx_eq a, hidx_eq b] at h1
    have h2 : c₁.sizeUpTo a < c₁.sizeUpTo b := Fin.lt_def.mp (c₁.boundary.strictMono hab)
    omega
  let x : Fin (c₁.length + 1) → ℝ := fun j ↦ y (idx j)
  refine ⟨x, hymono.comp hidx_mono, fun j z ↦ hynot (idx j) z, ?_⟩
  intro e he j
  let T : Finset (Fin c₂.length) := Finset.univ.filter fun t : Fin c₂.length ↦
    (idx j.castSucc : ℕ) ≤ t.1 ∧ t.1 < (idx j.succ : ℕ)
  have hpart : edgeSlice e (x j.castSucc) (x j.succ) =
      T.biUnion fun t ↦ edgeSlice e (y t.castSucc) (y t.succ) := by
    ext z
    simp only [mem_edgeSlice, Finset.mem_biUnion, T, Finset.mem_filter, Finset.mem_univ,
      true_and, x]
    constructor
    · rintro ⟨hze, hlo, hhi⟩
      obtain ⟨t, ht, _⟩ :=
        existsUnique_slice_of_hasPartiteThresholds ⟨hymono, hynot, hycards⟩ he hze
      have htz := (mem_edgeSlice.mp ht).2
      refine ⟨t, ⟨?_, ?_⟩, hze, htz⟩
      · by_contra hlt
        push Not at hlt
        have : t.succ ≤ idx j.castSucc := Fin.le_def.mpr hlt
        have := hymono.monotone this
        linarith
      · by_contra hge
        push Not at hge
        have : idx j.succ ≤ t.castSucc := Fin.le_def.mpr hge
        have := hymono.monotone this
        linarith
    · rintro ⟨t, ⟨ht1, ht2⟩, hze, htz1, htz2⟩
      have hlo : y (idx j.castSucc) ≤ y t.castSucc := hymono.monotone (Fin.le_def.mpr ht1)
      have hhi : y t.succ ≤ y (idx j.succ) := hymono.monotone (Fin.le_def.mpr ht2)
      exact ⟨hze, lt_of_le_of_lt hlo htz1, lt_of_lt_of_le htz2 hhi⟩
  have hdisj_T := pairwiseDisjoint_edgeSlice hymono e T
  rw [hpart, Finset.card_biUnion hdisj_T]
  simp_rw [hycards e he]
  have hsum_blocks : ∑ t ∈ T, c₂.blocksFun t =
      c₂.sizeUpTo (idx j.succ) - c₂.sizeUpTo (idx j.castSucc) := by
    have htele : ∀ a b : ℕ, a ≤ b → b ≤ c₂.length →
        (∑ t ∈ Finset.univ.filter (fun t : Fin c₂.length ↦ a ≤ t.1 ∧ t.1 < b), c₂.blocksFun t) +
          c₂.sizeUpTo a = c₂.sizeUpTo b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        have hem : Finset.univ.filter (fun t : Fin c₂.length ↦ 0 ≤ t.1 ∧ t.1 < 0) = ∅ := by
          ext t; simp
        rw [hem, Finset.sum_empty, c₂.sizeUpTo_zero]
      | succ b ih =>
        by_cases hlt : a ≤ b
        · have hins : Finset.univ.filter (fun t : Fin c₂.length ↦ a ≤ t.1 ∧ t.1 < b + 1) =
              insert ⟨b, hb⟩
                (Finset.univ.filter (fun t : Fin c₂.length ↦ a ≤ t.1 ∧ t.1 < b)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnm : (⟨b, hb⟩ : Fin c₂.length) ∉
              Finset.univ.filter (fun t : Fin c₂.length ↦ a ≤ t.1 ∧ t.1 < b) := by simp
          rw [hins, Finset.sum_insert hnm]
          have ih' := ih hlt (Nat.le_of_succ_le hb)
          have hsu : c₂.sizeUpTo (b + 1) = c₂.sizeUpTo b + c₂.blocksFun ⟨b, hb⟩ :=
            c₂.sizeUpTo_succ hb
          omega
        · have hab_eq : a = b + 1 := by omega
          subst hab_eq
          have hem : Finset.univ.filter (fun t : Fin c₂.length ↦ b + 1 ≤ t.1 ∧ t.1 < b + 1) =
              ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hem, Finset.sum_empty, zero_add]
    have hle_idx : (idx j.castSucc : ℕ) ≤ (idx j.succ : ℕ) :=
      (hidx_mono (Fin.castSucc_lt_succ (i := j))).le
    have htele' :=
      htele (idx j.castSucc) (idx j.succ) hle_idx (Nat.lt_succ_iff.mp (idx j.succ).isLt)
    change (∑ t ∈ T, c₂.blocksFun t) + c₂.sizeUpTo (idx j.castSucc) =
      c₂.sizeUpTo (idx j.succ) at htele'
    omega
  rw [hsum_blocks, hidx_eq j.succ, hidx_eq j.castSucc]
  have hsucc : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
  have hcast : (j.castSucc : ℕ) = (j : ℕ) := rfl
  rw [hsucc, hcast, c₁.sizeUpTo_succ' j]
  omega

/-- For $\lambda = (1, 1, \dots, 1)$ (`Composition.ones r`), being $\lambda$-partite is equivalent
to being interval-wise $\lambda$-partite. -/
theorem isIntervalWiseCompPartite_ones_iff {r : ℕ} (H : OrderedMatching r ℤ) :
    IsIntervalWiseCompPartite H (Composition.ones r) ↔ IsCompPartite H (Composition.ones r) := by
  constructor
  · rintro ⟨x, hx, _⟩; exact ⟨x, hx⟩
  · rintro ⟨x, hxmono, hxnot, hxcards⟩
    refine ⟨x, ⟨hxmono, hxnot, hxcards⟩, fun e he f hf hne i ↦ ?_⟩
    have hcard_e := hxcards e he i
    have hcard_f := hxcards f hf i
    have hblk1 : (Composition.ones r).blocksFun i = 1 := by simp
    rw [hblk1] at hcard_e hcard_f
    obtain ⟨ze, hze⟩ := Finset.card_eq_one.mp hcard_e
    obtain ⟨zf, hzf⟩ := Finset.card_eq_one.mp hcard_f
    have hne_z : ze ≠ zf := by
      rintro rfl
      have hm1 : ze ∈ e := (mem_edgeSlice.mp (hze ▸ Finset.mem_singleton_self ze)).1
      have hm2 : ze ∈ f := (mem_edgeSlice.mp (hzf ▸ Finset.mem_singleton_self ze)).1
      exact Finset.disjoint_left.mp (H.disjoint_of_ne he hf hne) hm1 hm2
    have hne_e : (edgeSlice e (x i.castSucc) (x i.succ)).Nonempty :=
      Finset.card_pos.mp (hcard_e ▸ Nat.one_pos)
    have hne_f : (edgeSlice f (x i.castSucc) (x i.succ)).Nonempty :=
      Finset.card_pos.mp (hcard_f ▸ Nat.one_pos)
    refine ⟨hne_e, hne_f, ?_⟩
    have hemax : (edgeSlice e (x i.castSucc) (x i.succ)).max' hne_e = ze := by
      simp [hze]
    have hemin : (edgeSlice e (x i.castSucc) (x i.succ)).min' hne_e = ze := by
      simp [hze]
    have hfmax : (edgeSlice f (x i.castSucc) (x i.succ)).max' hne_f = zf := by
      simp [hzf]
    have hfmin : (edgeSlice f (x i.castSucc) (x i.succ)).min' hne_f = zf := by
      simp [hzf]
    rw [hemax, hemin, hfmax, hfmin]
    exact lt_or_gt_of_ne hne_z

end Partite

/-! ### Lemma 3.2: Interval-wise $\lambda$-partite upper bound -/

section IntervalWiseUpper

/-- Given two edges `e` and `f` in an interval-wise `c`-partite matching whose minimum
coordinate vectors `z e` and `z f` satisfy `Order.SignLT τ.1 (z e) (z f)` for a normalized sign
vector `τ`, `e` and `f` form the collectable pattern `patternOfCompSign hr c τ`. -/
theorem edgePairPattern_eq_of_signLT {r : ℕ} (hr : 0 < r) {H : OrderedMatching r ℤ}
    {c : Composition r} {x : Fin (c.length + 1) → ℝ} (hx : HasIntervalWiseThresholds H c x)
    {e f : Finset ℤ} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f)
    {τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true}}
    (zFn : Finset ℤ → Fin c.length → ℤ)
    (hzFn : ∀ g ∈ H.edges, ∀ i : Fin c.length,
      ∃ hne_g : (edgeSlice g (x i.castSucc) (x i.succ)).Nonempty,
        zFn g i = (edgeSlice g (x i.castSucc) (x i.succ)).min' hne_g)
    (hlt : Order.SignLT τ.1 (zFn e) (zFn f)) :
    edgePairPattern e f (H.card_eq e he) (H.card_eq f hf) (H.disjoint_of_ne he hf hne) =
      patternOfCompSign hr c τ := by
  classical
  have hs : 0 < c.length := c.length_pos_iff.mpr hr
  have hpart_e := hx.1
  have hdisj := H.disjoint_of_ne he hf hne
  -- Within each slice `i`, all elements of `e_i` precede (if `τ i`) or follow all of `f_i`.
  have hslice_cmp : ∀ i : Fin c.length,
      (τ.1 i = true → ∀ u ∈ edgeSlice e (x i.castSucc) (x i.succ),
        ∀ v ∈ edgeSlice f (x i.castSucc) (x i.succ), u < v) ∧
      (τ.1 i = false → ∀ u ∈ edgeSlice e (x i.castSucc) (x i.succ),
        ∀ v ∈ edgeSlice f (x i.castSucc) (x i.succ), v < u) := by
    intro i
    obtain ⟨hne_e, hze⟩ := hzFn e he i
    obtain ⟨hne_f, hzf⟩ := hzFn f hf i
    obtain ⟨hs_e, hs_f, hch⟩ := hx.2 e he f hf hne i
    have hi_lt := hlt i
    constructor
    · intro hti u hu v hv
      simp only [hti, ↓reduceIte] at hi_lt
      rw [hze, hzf] at hi_lt
      rcases hch with hlt_ef | hlt_fe
      · exact lt_of_le_of_lt (Finset.le_max' _ _ hu) (lt_of_lt_of_le hlt_ef (Finset.min'_le _ _ hv))
      · exfalso
        have h1 : (edgeSlice e (x i.castSucc) (x i.succ)).min' hs_e <
            (edgeSlice f (x i.castSucc) (x i.succ)).min' hs_f := by
          simpa using hi_lt
        have h2 : (edgeSlice f (x i.castSucc) (x i.succ)).min' hs_f ≤
            (edgeSlice f (x i.castSucc) (x i.succ)).max' hs_f :=
          Finset.min'_le _ _ (Finset.max'_mem _ _)
        omega
    · intro hti u hu v hv
      simp only [hti, Bool.false_eq_true, ↓reduceIte] at hi_lt
      rw [hze, hzf] at hi_lt
      rcases hch with hlt_ef | hlt_fe
      · exfalso
        have h1 : (edgeSlice f (x i.castSucc) (x i.succ)).min' hs_f <
            (edgeSlice e (x i.castSucc) (x i.succ)).min' hs_e := by
          simpa using hi_lt
        have h2 : (edgeSlice e (x i.castSucc) (x i.succ)).min' hs_e ≤
            (edgeSlice e (x i.castSucc) (x i.succ)).max' hs_e :=
          Finset.min'_le _ _ (Finset.max'_mem _ _)
        omega
      · exact lt_of_le_of_lt (Finset.le_max' _ _ hv) (lt_of_lt_of_le hlt_fe (Finset.min'_le _ _ hu))
  -- Determine `firstEdge e f = e`, since `τ 0 = true` places slice 0 of `e` before `f`.
  have hne_e : e.Nonempty := Finset.card_pos.mp (H.card_eq e he ▸ hr)
  have hne_f : f.Nonempty := Finset.card_pos.mp (H.card_eq f hf ▸ hr)
  have hmin_le_min : e.min' hne_e ≤ f.min' hne_f := by
    have hb0 : 0 < c.blocksFun ⟨0, hs⟩ := c.one_le_blocksFun ⟨0, hs⟩
    have hce0 : (edgeSlice e (x (⟨0, hs⟩ : Fin c.length).castSucc)
        (x (⟨0, hs⟩ : Fin c.length).succ)).Nonempty :=
      Finset.card_pos.mp (by rw [hpart_e.2.2 e he (⟨0, hs⟩ : Fin c.length)]; exact hb0)
    obtain ⟨u0, hu0⟩ := hce0
    have hmin_le : e.min' hne_e ≤ u0 := Finset.min'_le _ _ (mem_edgeSlice.mp hu0).1
    have hvf : f.min' hne_f ∈ f := Finset.min'_mem f hne_f
    obtain ⟨j, hj, _⟩ := existsUnique_slice_of_hasPartiteThresholds hpart_e hf hvf
    have hu0_lt_vf : u0 < f.min' hne_f := by
      by_cases hj0 : j = ⟨0, hs⟩
      · subst hj0
        exact (hslice_cmp ⟨0, hs⟩).1 τ.2 u0 hu0 _ hj
      · have h0j : (⟨0, hs⟩ : Fin c.length) < j := by
          change 0 < (j : ℕ); exact Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
        exact edge_lt_of_slice_lt hpart_e h0j hu0 hj
    exact le_of_lt (lt_of_le_of_lt hmin_le hu0_lt_vf)
  have hfirst_eq : firstEdge e f (H.card_eq e he) (H.card_eq f hf) = e :=
    firstEdge_eq_left (H.card_eq e he) (H.card_eq f hf) hr hmin_le_min
  -- Now compare letters at every `k : Fin (2 * r)` by showing `emb k` matches block counts.
  have hcard : (e ∪ f).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, H.card_eq e he, H.card_eq f hf]; omega
  let emb : Fin (2 * r) ↪o ℤ := (e ∪ f).orderEmbOfFin hcard
  have hcount_before : ∀ i : Fin c.length,
      (Finset.univ.filter (fun k : Fin (2 * r) ↦
        (emb k : ℝ) < x i.castSucc)).card = 2 * c.sizeUpTo i := by
    intro i
    let lhs := Finset.univ.filter (fun k : Fin (2 * r) ↦ (emb k : ℝ) < x i.castSucc)
    let rhs := (e ∪ f).filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc)
    have himg : lhs.image emb = rhs := by
      ext z
      simp only [lhs, rhs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem (e ∪ f) hcard k, hk⟩
      · rintro ⟨hz, hzlt⟩
        have hmem : z ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hz
        rcases hmem with ⟨k, hk⟩
        exact ⟨k, hk.symm ▸ hzlt, hk⟩
    rw [← Finset.card_image_of_injective lhs emb.injective, himg]
    have hsplit : rhs =
        (e.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc)) ∪
          (f.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc)) := by
      ext z; simp only [rhs, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj_f : Disjoint (e.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc))
        (f.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc)) :=
      Finset.disjoint_filter_filter hdisj
    rw [hsplit, Finset.card_union_of_disjoint hdisj_f]
    have hfilt_card : ∀ g ∈ H.edges,
        (g.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc)).card = c.sizeUpTo i := by
      intro g hg
      let J := Finset.univ.filter (fun j : Fin c.length ↦ j.1 < i.1)
      have hun : g.filter (fun z : ℤ ↦ (z : ℝ) < x i.castSucc) =
          J.biUnion fun j ↦ edgeSlice g (x j.castSucc) (x j.succ) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_biUnion, J, Finset.mem_univ, true_and,
          mem_edgeSlice]
        constructor
        · rintro ⟨hzg, hzlt⟩
          obtain ⟨j, hj, _⟩ := existsUnique_slice_of_hasPartiteThresholds hpart_e hg hzg
          have hj2 := (mem_edgeSlice.mp hj).2
          have hji : j.1 < i.1 := by
            by_contra hge
            push Not at hge
            have : x i.castSucc ≤ x j.castSucc := hpart_e.1.monotone (Fin.le_def.mpr hge)
            linarith
          exact ⟨j, hji, hzg, hj2⟩
        · rintro ⟨j, hji, hzg, h1, h2⟩
          have hle : x j.succ ≤ x i.castSucc := hpart_e.1.monotone (Fin.le_def.mpr hji)
          exact ⟨hzg, lt_of_lt_of_le h2 hle⟩
      have hpw := pairwiseDisjoint_edgeSlice hpart_e.1 g J
      rw [hun, Finset.card_biUnion hpw]
      simp_rw [hpart_e.2.2 g hg]
      have hsum : ∀ n : ℕ, n ≤ c.length →
          ∑ j ∈ Finset.univ.filter (fun j : Fin c.length ↦ j.1 < n), c.blocksFun j =
            c.sizeUpTo n := by
        intro n hn
        induction n with
        | zero =>
          have hem : Finset.univ.filter (fun j : Fin c.length ↦ j.1 < 0) = ∅ := by
            ext j; simp
          rw [hem, Finset.sum_empty, c.sizeUpTo_zero]
        | succ n ih =>
          have hins : Finset.univ.filter (fun j : Fin c.length ↦ j.1 < n + 1) =
              insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin c.length ↦ j.1 < n)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnm : (⟨n, hn⟩ : Fin c.length) ∉
              Finset.univ.filter (fun j : Fin c.length ↦ j.1 < n) := by simp
          rw [hins, Finset.sum_insert hnm, ih (Nat.le_of_succ_le hn),
            c.sizeUpTo_succ' ⟨n, hn⟩, add_comm]
      exact hsum i.1 (Nat.le_of_lt i.isLt)
    rw [hfilt_card e he, hfilt_card f hf]; omega
  -- Identify elements in each half-block for `k : Fin (2 * r)`.
  ext k
  have hk_mem : emb k ∈ e ∪ f := Finset.orderEmbOfFin_mem (e ∪ f) hcard k
  have hk_ef : emb k ∈ e ∨ emb k ∈ f := Finset.mem_union.mp hk_mem
  obtain ⟨i, hi_slice⟩ : ∃ i : Fin c.length,
      (x i.castSucc < (emb k : ℝ) ∧ (emb k : ℝ) < x i.succ) := by
    rcases hk_ef with hke | hkf
    · obtain ⟨i, hi, _⟩ := existsUnique_slice_of_hasPartiteThresholds hpart_e he hke
      exact ⟨i, (mem_edgeSlice.mp hi).2⟩
    · obtain ⟨i, hi, _⟩ := existsUnique_slice_of_hasPartiteThresholds hpart_e hf hkf
      exact ⟨i, (mem_edgeSlice.mp hi).2⟩
  have hlt_x_iff : ∀ l : Fin (2 * r), (emb l : ℝ) < x i.castSucc → l < k := by
    intro l hl
    by_contra hge
    have hkl : k ≤ l := not_lt.mp hge
    have : (emb k : ℝ) ≤ (emb l : ℝ) := Int.cast_le.mpr (emb.monotone hkl)
    linarith
  have hcount_lt_i :
      (Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc)).card =
        2 * c.sizeUpTo i := hcount_before i
  have hslice_total_card :
      (Finset.univ.filter (fun l : Fin (2 * r) ↦
        x i.castSucc < (emb l : ℝ) ∧ (emb l : ℝ) < x i.succ)).card = 2 * c.blocksFun i := by
    let lhs := Finset.univ.filter (fun l : Fin (2 * r) ↦
      x i.castSucc < (emb l : ℝ) ∧ (emb l : ℝ) < x i.succ)
    let rhs := edgeSlice e (x i.castSucc) (x i.succ) ∪ edgeSlice f (x i.castSucc) (x i.succ)
    have himg : lhs.image emb = rhs := by
      ext z
      simp only [lhs, rhs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, mem_edgeSlice]
      constructor
      · rintro ⟨l, hl, rfl⟩
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem (e ∪ f) hcard l) with hle | hlf
        · exact Or.inl ⟨hle, hl⟩
        · exact Or.inr ⟨hlf, hl⟩
      · rintro (⟨hze, hz⟩ | ⟨hzf, hz⟩)
        · have hmem : z ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_union_left f hze)
          rcases hmem with ⟨l, hl⟩; exact ⟨l, hl.symm ▸ hz, hl⟩
        · have hmem : z ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_union_right e hzf)
          rcases hmem with ⟨l, hl⟩; exact ⟨l, hl.symm ▸ hz, hl⟩
    have hdisj_ef : Disjoint (edgeSlice e (x i.castSucc) (x i.succ))
        (edgeSlice f (x i.castSucc) (x i.succ)) :=
      Finset.disjoint_filter_filter hdisj
    rw [← Finset.card_image_of_injective lhs emb.injective, himg,
      Finset.card_union_of_disjoint hdisj_ef, hpart_e.2.2 e he i, hpart_e.2.2 f hf i]
    omega
  have hcard_lt_of : ∀ m₀ : Fin (2 * r),
      (Finset.univ.filter (fun l : Fin (2 * r) ↦ l < m₀)).card = m₀.1 := by
    intro m₀
    have himg : (Finset.univ.filter (fun l : Fin (2 * r) ↦ l < m₀)).image Fin.val =
        Finset.range m₀.1 := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨l, hl, h⟩ ↦ h ▸ hl, fun hn ↦ ⟨⟨n, lt_trans hn m₀.isLt⟩, hn, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hl_lt_of : ∀ m₀ : Fin (2 * r), (emb m₀ : ℝ) < x i.succ →
      m₀.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i := by
    intro m₀ hm₀
    have hsub2 : Finset.univ.filter (fun l : Fin (2 * r) ↦ l ≤ m₀) ⊆
        Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc) ∪
          Finset.univ.filter (fun l : Fin (2 * r) ↦
            x i.castSucc < (emb l : ℝ) ∧ (emb l : ℝ) < x i.succ) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hl ⊢
      have hle_real : (emb l : ℝ) ≤ (emb m₀ : ℝ) := Int.cast_le.mpr (emb.monotone hl)
      have hne_xi : (emb l : ℝ) ≠ x i.castSucc := (hpart_e.2.1 i.castSucc (emb l)).symm
      rcases lt_or_gt_of_ne hne_xi with hlt_xi | hgt_xi
      · exact Or.inl hlt_xi
      · exact Or.inr ⟨hgt_xi, lt_of_le_of_lt hle_real hm₀⟩
    have hcard_le_m : (Finset.univ.filter (fun l : Fin (2 * r) ↦ l ≤ m₀)).card = m₀.1 + 1 := by
      have himg : (Finset.univ.filter (fun l : Fin (2 * r) ↦ l ≤ m₀)).image Fin.val =
          Finset.range (m₀.1 + 1) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨l, hl, h⟩ ↦ h ▸ Nat.lt_succ_of_le hl,
          fun hn ↦ ⟨⟨n, by omega⟩, Nat.lt_succ_iff.mp hn, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    rw [hcard_le_m, hcount_lt_i, hslice_total_card] at hle
    omega
  have hk_range :
      2 * c.sizeUpTo i ≤ k.1 ∧ k.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i := by
    have hsub1 : Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc) ⊆
        Finset.univ.filter (fun l : Fin (2 * r) ↦ l < k) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hlt_x_iff l hl
    have hge : 2 * c.sizeUpTo i ≤ k.1 := by
      rw [← hcount_lt_i, ← hcard_lt_of k]; exact Finset.card_le_card hsub1
    exact ⟨hge, hl_lt_of k hi_slice.2⟩
  have hcard_slice_emb : ∀ g ∈ H.edges, g ⊆ e ∪ f →
      (Finset.univ.filter (fun l : Fin (2 * r) ↦
        emb l ∈ edgeSlice g (x i.castSucc) (x i.succ))).card = c.blocksFun i := by
    intro g hg hg_sub
    have himg : (Finset.univ.filter (fun l : Fin (2 * r) ↦
        emb l ∈ edgeSlice g (x i.castSucc) (x i.succ))).image emb =
        edgeSlice g (x i.castSucc) (x i.succ) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, hl, rfl⟩; exact hl
      · intro hz
        have hmem : z ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (hg_sub (mem_edgeSlice.mp hz).1)
        rcases hmem with ⟨l, hl⟩; exact ⟨l, hl.symm ▸ hz, hl⟩
    rw [← Finset.card_image_of_injective _ emb.injective, himg, hpart_e.2.2 g hg i]
  have hdisj_lt_slice : ∀ g : Finset ℤ,
      Disjoint (Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc))
        (Finset.univ.filter (fun l : Fin (2 * r) ↦
          emb l ∈ edgeSlice g (x i.castSucc) (x i.succ))) := fun g ↦ by
    refine Finset.disjoint_left.mpr fun l h1 h2 ↦ ?_
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (mem_edgeSlice.mp (Finset.mem_filter.mp h2).2).2.1
    linarith
  have hcard_Ico :
      (Finset.univ.filter (fun l : Fin (2 * r) ↦
        k.1 < l.1 ∧ l.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i)).card ≤
        (2 * c.sizeUpTo i + 2 * c.blocksFun i) - (k.1 + 1) := by
    have himg : (Finset.univ.filter (fun l : Fin (2 * r) ↦
        k.1 < l.1 ∧ l.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i)).image Fin.val ⊆
        Finset.Ico (k.1 + 1) (2 * c.sizeUpTo i + 2 * c.blocksFun i) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨l, hl, rfl⟩
      have hl2 := (Finset.mem_filter.mp hl).2
      exact Finset.mem_Ico.mpr ⟨hl2.1, hl2.2⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact (Finset.card_le_card himg).trans (by rw [Nat.card_Ico])
  -- Deduce `t := k.1 - 2 * c.sizeUpTo i` puts `k` in first half iff `emb k` belongs to first side.
  have hsi_le : c.sizeUpTo i + c.blocksFun i ≤ r := by
    rw [← c.sizeUpTo_succ' i]; exact c.sizeUpTo_le _
  have hletter_lhs :
      (edgePairPattern e f (H.card_eq e he) (H.card_eq f hf) hdisj).letter k =
        decide (emb k ∈ e) := by
    rw [edgePairPattern_letter e f (H.card_eq e he) (H.card_eq f hf) hdisj hcard k, hfirst_eq]
  rw [hletter_lhs]
  by_cases hhalf : k.1 < 2 * c.sizeUpTo i + c.blocksFun i
  · -- First half: `t := k.1 - 2 * c.sizeUpTo i < c.blocksFun i`.
    have ht_eq : k = ⟨2 * c.sizeUpTo i + (k.1 - 2 * c.sizeUpTo i), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hpat_rhs := patternOfCompSign_firstHalf hr c τ i (k.1 - 2 * c.sizeUpTo i)
      (by omega) (by omega)
    rw [← ht_eq] at hpat_rhs
    rw [hpat_rhs]
    cases hτi : τ.1 i
    · -- `τ i = false`: `f`-elements in slice `i` precede `e`-elements in slice `i`.
      have hnot_e : emb k ∉ e := by
        intro hke
        have hke_slice : emb k ∈ edgeSlice e (x i.castSucc) (x i.succ) :=
          mem_edgeSlice.mpr ⟨hke, hi_slice⟩
        have hsub : Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc) ∪
            (Finset.univ.filter (fun l : Fin (2 * r) ↦
              emb l ∈ edgeSlice f (x i.castSucc) (x i.succ))) ⊆
            Finset.univ.filter (fun l : Fin (2 * r) ↦ l < k) := by
          intro l hl
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          rcases hl with hl | hl
          · exact hlt_x_iff l hl
          · exact emb.lt_iff_lt.mp ((hslice_cmp i).2 hτi (emb k) hke_slice (emb l) hl)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (hdisj_lt_slice f), hcount_lt_i,
          hcard_slice_emb f hf Finset.subset_union_right, hcard_lt_of k] at hle
        omega
      simp [hnot_e]
    · -- `τ i = true`: `e`-elements in slice `i` precede `f`-elements in slice `i`.
      have hin_e : emb k ∈ e := by
        by_contra hnot
        have hkf : emb k ∈ f := hk_ef.elim (fun h ↦ (hnot h).elim) id
        have hkf_slice : emb k ∈ edgeSlice f (x i.castSucc) (x i.succ) :=
          mem_edgeSlice.mpr ⟨hkf, hi_slice⟩
        have hsub : Finset.univ.filter (fun l : Fin (2 * r) ↦ (emb l : ℝ) < x i.castSucc) ∪
            (Finset.univ.filter (fun l : Fin (2 * r) ↦
              emb l ∈ edgeSlice e (x i.castSucc) (x i.succ))) ⊆
            Finset.univ.filter (fun l : Fin (2 * r) ↦ l < k) := by
          intro l hl
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          rcases hl with hl | hl
          · exact hlt_x_iff l hl
          · exact emb.lt_iff_lt.mp ((hslice_cmp i).1 hτi (emb l) hl (emb k) hkf_slice)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (hdisj_lt_slice e), hcount_lt_i,
          hcard_slice_emb e he Finset.subset_union_left, hcard_lt_of k] at hle
        omega
      simp [hin_e]
  · -- Second half: `2 * c.sizeUpTo i + c.blocksFun i ≤ k.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i`.
    have ht_eq : k = ⟨2 * c.sizeUpTo i + c.blocksFun i +
        (k.1 - (2 * c.sizeUpTo i + c.blocksFun i)), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hpat_rhs := patternOfCompSign_secondHalf hr c τ i
      (k.1 - (2 * c.sizeUpTo i + c.blocksFun i)) (by omega) (by omega)
    rw [← ht_eq] at hpat_rhs
    rw [hpat_rhs]
    cases hτi : τ.1 i
    · -- `τ i = false`: `f`-elements precede `e`-elements, so `emb l ∈ e` in second half.
      have hin_e : emb k ∈ e := by
        by_contra hnot
        have hkf : emb k ∈ f := hk_ef.elim (fun h ↦ (hnot h).elim) id
        have hkf_slice : emb k ∈ edgeSlice f (x i.castSucc) (x i.succ) :=
          mem_edgeSlice.mpr ⟨hkf, hi_slice⟩
        have hsub_e : Finset.univ.filter (fun l : Fin (2 * r) ↦
            emb l ∈ edgeSlice e (x i.castSucc) (x i.succ)) ⊆
            Finset.univ.filter (fun l : Fin (2 * r) ↦
              k.1 < l.1 ∧ l.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i) := by
          intro l hl
          have hle := (Finset.mem_filter.mp hl).2
          have hlt_k : k < l :=
            emb.lt_iff_lt.mp ((hslice_cmp i).2 hτi (emb l) hle (emb k) hkf_slice)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ l, hlt_k, hl_lt_of l (mem_edgeSlice.mp hle).2.2⟩
        have hle := Finset.card_le_card hsub_e
        rw [hcard_slice_emb e he Finset.subset_union_left] at hle
        omega
      simp [hin_e]
    · -- `τ i = true`: `e`-elements precede `f`-elements, so `emb l ∉ e` in second half.
      have hnot_e : emb k ∉ e := by
        intro hke
        have hke_slice : emb k ∈ edgeSlice e (x i.castSucc) (x i.succ) :=
          mem_edgeSlice.mpr ⟨hke, hi_slice⟩
        have hsub_f : Finset.univ.filter (fun l : Fin (2 * r) ↦
            emb l ∈ edgeSlice f (x i.castSucc) (x i.succ)) ⊆
            Finset.univ.filter (fun l : Fin (2 * r) ↦
              k.1 < l.1 ∧ l.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i) := by
          intro l hl
          have hlf := (Finset.mem_filter.mp hl).2
          have hlt_k : k < l :=
            emb.lt_iff_lt.mp ((hslice_cmp i).1 hτi (emb k) hke_slice (emb l) hlf)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ l, hlt_k, hl_lt_of l (mem_edgeSlice.mp hlf).2.2⟩
        have hle := Finset.card_le_card hsub_f
        rw [hcard_slice_emb f hf Finset.subset_union_right] at hle
        omega
      simp [hnot_e]

/-- In an interval-wise `c`-partite matching (`0 < r`) with thresholds `x`, any two distinct
edges form a collectable $r$-pattern in `patternClass hr c`. -/
theorem edgePairPattern_mem_patternClass_of_hasIntervalWiseThresholds {r : ℕ} (hr : 0 < r)
    {H : OrderedMatching r ℤ} {c : Composition r} {x : Fin (c.length + 1) → ℝ}
    (hx : HasIntervalWiseThresholds H c x) {e f : Finset ℤ}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) :
    edgePairPattern e f (H.card_eq e he) (H.card_eq f hf) (H.disjoint_of_ne he hf hne) ∈
      patternClass hr c := by
  classical
  have hs : 0 < c.length := c.length_pos_iff.mpr hr
  have hxne : ∀ g ∈ H.edges, ∀ i : Fin c.length,
      (edgeSlice g (x i.castSucc) (x i.succ)).Nonempty := fun g hg i ↦
    Finset.card_pos.mp (by rw [hx.1.2.2 g hg i]; exact c.one_le_blocksFun i)
  let zFn : Finset ℤ → Fin c.length → ℤ := fun g i ↦
    if hg : g ∈ H.edges then (edgeSlice g (x i.castSucc) (x i.succ)).min' (hxne g hg i) else 0
  have hzFn_spec : ∀ g ∈ H.edges, ∀ i : Fin c.length,
      ∃ hne_g : (edgeSlice g (x i.castSucc) (x i.succ)).Nonempty,
        zFn g i = (edgeSlice g (x i.castSucc) (x i.succ)).min' hne_g := fun g hg i ↦
    ⟨hxne g hg i, by dsimp only [zFn]; rw [dite_eq_left hg]⟩
  have hdiff : ∀ i : Fin c.length, zFn e i ≠ zFn f i := fun i heq ↦ by
    obtain ⟨hne1, h1⟩ := hzFn_spec e he i
    obtain ⟨hne2, h2⟩ := hzFn_spec f hf i
    have hm1 : zFn e i ∈ e := (mem_edgeSlice.mp (h1 ▸ Finset.min'_mem _ hne1)).1
    have hm2 : zFn f i ∈ f := (mem_edgeSlice.mp (h2 ▸ Finset.min'_mem _ hne2)).1
    exact Finset.disjoint_left.mp (H.disjoint_of_ne he hf hne) hm1 (heq ▸ hm2)
  obtain ⟨τ, hτ, _⟩ := Order.existsUnique_signLT_or_gt hs hdiff
  refine (mem_patternClass hr c _).mpr ⟨τ, ?_⟩
  rcases hτ with hlt | hgt
  · exact (edgePairPattern_eq_of_signLT hr hx he hf hne zFn hzFn_spec hlt).symm
  · rw [← edgePairPattern_symm e f (H.card_eq e he) (H.card_eq f hf)
      (H.disjoint_of_ne he hf hne)]
    exact (edgePairPattern_eq_of_signLT hr hx hf he hne.symm zFn hzFn_spec hgt).symm

/-- In an interval-wise `c`-partite matching (`0 < r`), any two distinct edges form a collectable
$r$-pattern in `patternClass hr c`. -/
theorem edgePairPattern_mem_patternClass_of_isIntervalWiseCompPartite {r : ℕ} (hr : 0 < r)
    {H : OrderedMatching r ℤ} {c : Composition r} (hH : IsIntervalWiseCompPartite H c)
    {e f : Finset ℤ} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) :
    edgePairPattern e f (H.card_eq e he) (H.card_eq f hf) (H.disjoint_of_ne he hf hne) ∈
      patternClass hr c := by
  rcases hH with ⟨x, hx⟩
  exact edgePairPattern_mem_patternClass_of_hasIntervalWiseThresholds hr hx he hf hne

/-- **Interval-wise upper bound**: if `H : OrderedMatching r ℤ` (`0 < r`) is interval-wise
`c`-partite and for every pattern `P ∈ patternClass hr c`, every `P`-clique in `H` has size at
most `m P`, then `H.size ≤ ∏ P ∈ patternClass hr c, m P`. -/
theorem card_le_prod_of_isIntervalWiseCompPartite {r : ℕ} (hr : 0 < r)
    (H : OrderedMatching r ℤ) (c : Composition r) (hH : IsIntervalWiseCompPartite H c)
    (m : Pattern r → ℕ)
    (hm : ∀ P ∈ patternClass hr c, ∀ S : Finset (Finset ℤ), IsPatternClique H P S → S.card ≤ m P) :
    H.size ≤ ∏ P ∈ patternClass hr c, m P := by
  classical
  rcases hH with ⟨x, hx⟩
  have hs : 0 < c.length := c.length_pos_iff.mpr hr
  have hxne : ∀ e ∈ H.edges, ∀ i : Fin c.length,
      (edgeSlice e (x i.castSucc) (x i.succ)).Nonempty := fun e he i ↦
    Finset.card_pos.mp (by rw [hx.1.2.2 e he i]; exact c.one_le_blocksFun i)
  let zFn : Finset ℤ → Fin c.length → ℤ := fun e i ↦
    if he : e ∈ H.edges then (edgeSlice e (x i.castSucc) (x i.succ)).min' (hxne e he i) else 0
  have hzFn_spec : ∀ g ∈ H.edges, ∀ i : Fin c.length,
      ∃ hne_g : (edgeSlice g (x i.castSucc) (x i.succ)).Nonempty,
        zFn g i = (edgeSlice g (x i.castSucc) (x i.succ)).min' hne_g := fun g hg i ↦
    ⟨hxne g hg i, by dsimp only [zFn]; rw [dite_eq_left hg]⟩
  have hz_inj : Set.InjOn zFn (H.edges : Set (Finset ℤ)) := by
    intro e he f hf heq
    have he' : e ∈ H.edges := Finset.mem_coe.mp he
    have hf' : f ∈ H.edges := Finset.mem_coe.mp hf
    by_contra hne
    have h0 := congr_fun heq ⟨0, hs⟩
    obtain ⟨hne1, h1⟩ := hzFn_spec e he' ⟨0, hs⟩
    obtain ⟨hne2, h2⟩ := hzFn_spec f hf' ⟨0, hs⟩
    have hm1 : zFn e ⟨0, hs⟩ ∈ e := (mem_edgeSlice.mp (h1 ▸ Finset.min'_mem _ hne1)).1
    have hm2 : zFn f ⟨0, hs⟩ ∈ f := (mem_edgeSlice.mp (h2 ▸ Finset.min'_mem _ hne2)).1
    rw [h0] at hm1
    exact Finset.disjoint_left.mp (H.disjoint_of_ne he' hf' hne) hm1 hm2
  let Z : Finset (Fin c.length → ℤ) := H.edges.image zFn
  have hZ_card : Z.card = H.size := Finset.card_image_of_injOn hz_inj
  have hZ_dist : Order.HasDistinctCoords Z := by
    intro u hu v hv i j hij
    rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
    obtain ⟨hne1, h1⟩ := hzFn_spec e he i
    obtain ⟨hne2, h2⟩ := hzFn_spec f hf j
    have hme : zFn e i ∈ edgeSlice e (x i.castSucc) (x i.succ) := h1 ▸ Finset.min'_mem _ hne1
    have hmf : zFn f j ∈ edgeSlice f (x j.castSucc) (x j.succ) := h2 ▸ Finset.min'_mem _ hne2
    have hef : e = f := by
      by_contra hne
      have hm1 := (mem_edgeSlice.mp hme).1
      have hm2 := (mem_edgeSlice.mp hmf).1
      rw [hij] at hm1
      exact Finset.disjoint_left.mp (H.disjoint_of_ne he hf hne) hm1 hm2
    subst hef
    have hij_eq : i = j := by
      by_contra hne_ij
      have h1' := (mem_edgeSlice.mp hme).2
      have h2' := (mem_edgeSlice.mp hmf).2
      rw [hij] at h1'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
      · have := hx.1.1.monotone (show i.succ ≤ j.castSucc from Fin.le_def.mpr hlt)
        linarith
      · have := hx.1.1.monotone (show j.succ ≤ i.castSucc from Fin.le_def.mpr hlt)
        linarith
    exact ⟨rfl, hij_eq⟩
  let mτ : {τ : Fin c.length → Bool // τ ⟨0, hs⟩ = true} → ℕ :=
    fun τ ↦ m (patternOfCompSign hr c τ)
  have hmτ : ∀ τ : {τ : Fin c.length → Bool // τ ⟨0, hs⟩ = true}, ∀ k : ℕ,
      ∀ z : Fin k → Fin c.length → ℤ,
      (∀ j, z j ∈ Z) → Order.IsSignMonotone τ.1 z → k ≤ mτ τ := by
    intro τ k z hz hmono
    have hpre : ∀ j : Fin k, ∃ e ∈ H.edges, zFn e = z j := fun j ↦ Finset.mem_image.mp (hz j)
    let eSeq : Fin k → Finset ℤ := fun j ↦ (hpre j).choose
    have heMem : ∀ j, eSeq j ∈ H.edges := fun j ↦ (hpre j).choose_spec.1
    have heEq : ∀ j, zFn (eSeq j) = z j := fun j ↦ (hpre j).choose_spec.2
    have heInj : Function.Injective eSeq := by
      intro a b hab
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hlt_pt := hmono hlt
      rw [← heEq a, ← heEq b, hab] at hlt_pt
      exact Order.signLT_irrefl hs τ.1 (zFn (eSeq b)) hlt_pt
    let S : Finset (Finset ℤ) := Finset.univ.image eSeq
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ heInj, Finset.card_univ, Fintype.card_fin]
    have hS_clique : IsPatternClique H (patternOfCompSign hr c τ) S := by
      refine isPatternClique_of_forall ?_ ?_
      · intro e heS
        rcases Finset.mem_image.mp heS with ⟨j, _, rfl⟩
        exact heMem j
      · intro e1 he1 e2 he2 hne12
        rcases Finset.mem_image.mp he1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨j2, _, rfl⟩
        have hne_j : j1 ≠ j2 := fun h ↦ hne12 (congrArg eSeq h)
        rcases lt_or_gt_of_ne hne_j with hlt | hlt
        · have hsign := hmono hlt
          rw [← heEq j1, ← heEq j2] at hsign
          exact edgePairPattern_eq_of_signLT hr hx (heMem j1) (heMem j2) hne12 zFn hzFn_spec hsign
        · have hsign := hmono hlt
          rw [← heEq j2, ← heEq j1] at hsign
          rw [← edgePairPattern_symm (eSeq j1) (eSeq j2) (H.card_eq _ (heMem j1))
            (H.card_eq _ (heMem j2)) (H.disjoint_of_ne (heMem j1) (heMem j2) hne12)]
          exact edgePairPattern_eq_of_signLT hr hx (heMem j2) (heMem j1) hne12.symm zFn
            hzFn_spec hsign
    have hmem_cls : patternOfCompSign hr c τ ∈ patternClass hr c :=
      (mem_patternClass hr c _).mpr ⟨τ, rfl⟩
    have hle := hm _ hmem_cls S hS_clique
    rwa [hS_card] at hle
  have hbound := Order.card_le_prod_of_hasDistinctCoords hs Z hZ_dist mτ hmτ
  rw [hZ_card] at hbound
  exact hbound.trans_eq (prod_patternClass hr c m).symm

end IntervalWiseUpper

end Papers.arxiv_2309_04813
