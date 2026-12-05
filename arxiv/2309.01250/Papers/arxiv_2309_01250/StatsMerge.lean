module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.RotCircuit
import Mathlib.Tactic.NormNum

/-!
# Run-Length Monoid Register Layout and Merge Circuit

This module builds the contiguous register layout and low-depth reversible leaf/merge primitives
for the `RunStats` monoid used inside the `SFC` balanced binary reduction tree
(`Papers.arxiv_2309_01250.SfcCircuit`):

- `embSnoc`: append a single MSB wire to an embedding (used to zero-extend `(p+1)`-bit registers).
- `statsSize`, `statsAll1`, `statsPref`, `statsSuff`, `statsBest`, `encodesStats`: contiguous
  `(1 + 3 * q)`-qubit representation of `RunStats`.
- `leafStatsCircuit` (`depth = 4`) and `mergeStatsCircuit` (`depth ≤ 28 * q + 8 ⌈log₂(q+1)⌉ + 19`).
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Appending One MSB Wire (`embSnoc`) -/

/-- Append a fresh most-significant wire `w` to an embedding `a : Fin k ↪ Fin m`. -/
def embSnoc {m k : ℕ} (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) : Fin (k + 1) ↪ Fin m where
  toFun i := if h : i.val < k then a ⟨i.val, h⟩ else w
  inj' i j hij := by
    dsimp only at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (a.injective hij))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (hij ▸ Finset.mem_image_of_mem a (Finset.mem_univ _)) hw
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd (hij.symm ▸ Finset.mem_image_of_mem a (Finset.mem_univ _)) hw
    · exact Fin.ext (by omega)

theorem embSnoc_apply {m k : ℕ} (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) (i : Fin (k + 1)) :
    embSnoc a w hw i = if h : i.val < k then a ⟨i.val, h⟩ else w := by
  rw [embSnoc]; rfl

theorem embSnoc_castSucc {m k : ℕ} (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) (i : Fin k) :
    embSnoc a w hw i.castSucc = a i := by
  rw [embSnoc_apply]
  simp [i.isLt]

theorem embSnoc_last {m k : ℕ} (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) :
    embSnoc a w hw (Fin.last k) = w := by
  rw [embSnoc_apply]
  simp

theorem image_embSnoc {m k : ℕ} (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) :
    Finset.univ.image (embSnoc a w hw) = insert w (Finset.univ.image a) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < k
    · right; exact ⟨⟨i.val, hi⟩, by rw [embSnoc_apply]; simp [hi]⟩
    · left; rw [embSnoc_apply]; simp [hi]
  · rintro (hz | ⟨i, rfl⟩)
    · rw [hz]; exact ⟨Fin.last k, embSnoc_last a w hw⟩
    · exact ⟨i.castSucc, embSnoc_castSucc a w hw i⟩

theorem decodeBits_embSnoc_false {m k : ℕ} (x : Fin m → Bool) (a : Fin k ↪ Fin m) (w : Fin m)
    (hw : w ∉ Finset.univ.image a) (hxw : x w = false) :
    decodeBits (x ∘ embSnoc a w hw) = decodeBits (x ∘ a) := by
  rw [decodeBits_succ]
  simp only [Function.comp_apply, embSnoc_castSucc, embSnoc_last, hxw, Bool.false_eq_true,
    ↓reduceIte, add_zero]
  rfl

/-! ### Contiguous `RunStats` Register Layout -/

/-- Number of qubits needed to encode a `RunStats` quadruple with `q`-bit counters. -/
def statsSize (q : ℕ) : ℕ := 1 + 3 * q

/-- Wire holding the `all1` flag inside a `statsSize q` register. -/
def statsAll1 {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) : Fin m :=
  r ⟨0, by dsimp only [statsSize]; omega⟩

/-- Subregister holding the `q`-bit `pref` counter inside `r`. -/
def statsPref {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) : Fin q ↪ Fin m :=
  embSlice (B := q) r 1 (by dsimp only [statsSize]; omega)

/-- Subregister holding the `q`-bit `suff` counter inside `r`. -/
def statsSuff {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) : Fin q ↪ Fin m :=
  embSlice (B := q) r (1 + q) (by dsimp only [statsSize]; omega)

/-- Subregister holding the `q`-bit `best` counter inside `r`. -/
def statsBest {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) : Fin q ↪ Fin m :=
  embSlice (B := q) r (1 + 2 * q) (by dsimp only [statsSize]; omega)

/-- Basis state `x` encodes `s : RunStats` in the contiguous `statsSize q` register `r`. -/
def encodesStats {m q : ℕ} (x : Fin m → Bool) (r : Fin (statsSize q) ↪ Fin m)
    (s : RunStats) : Prop :=
  x (statsAll1 r) = s.all1 ∧
  decodeBits (x ∘ statsPref r) = s.pref ∧
  decodeBits (x ∘ statsSuff r) = s.suff ∧
  decodeBits (x ∘ statsBest r) = s.best

theorem encodesStats_best {m q : ℕ} {x : Fin m → Bool} {r : Fin (statsSize q) ↪ Fin m}
    {s : RunStats} (h : encodesStats x r s) :
    decodeBits (x ∘ statsBest r) = s.best := h.2.2.2

theorem statsAll1_mem_image {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    statsAll1 r ∈ Finset.univ.image r :=
  Finset.mem_image_of_mem r (Finset.mem_univ _)

theorem image_statsPref_subset {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Finset.univ.image (statsPref r) ⊆ Finset.univ.image r :=
  image_embSlice_subset r _ _

theorem image_statsSuff_subset {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Finset.univ.image (statsSuff r) ⊆ Finset.univ.image r :=
  image_embSlice_subset r _ _

theorem image_statsBest_subset {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Finset.univ.image (statsBest r) ⊆ Finset.univ.image r :=
  image_embSlice_subset r _ _

private theorem statsAll1_ne_of_disjoint {m q : ℕ} {r₁ r₂ : Fin (statsSize q) ↪ Fin m}
    (h : Disjoint (Finset.univ.image r₁) (Finset.univ.image r₂)) :
    statsAll1 r₁ ≠ statsAll1 r₂ :=
  ne_of_disjoint_image h _ _

private theorem statsAll1_notMem_slice {m q off B : ℕ} (r : Fin (statsSize q) ↪ Fin m)
    (h : off + B ≤ statsSize q) (hoff : 1 ≤ off) :
    statsAll1 r ∉ Finset.univ.image (embSlice r off h) := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
  rw [embSlice_apply] at hi
  have h0 := Fin.mk.inj (r.injective hi)
  omega

private theorem statsAll1_notMem_statsPref {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    statsAll1 r ∉ Finset.univ.image (statsPref r) :=
  statsAll1_notMem_slice r _ (by omega)

private theorem statsAll1_notMem_statsSuff {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    statsAll1 r ∉ Finset.univ.image (statsSuff r) :=
  statsAll1_notMem_slice r _ (by omega)

private theorem statsAll1_notMem_statsBest {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    statsAll1 r ∉ Finset.univ.image (statsBest r) :=
  statsAll1_notMem_slice r _ (by omega)

private theorem disjoint_statsPref_statsSuff {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Disjoint (Finset.univ.image (statsPref r)) (Finset.univ.image (statsSuff r)) :=
  disjoint_embSlice r (off₁ := 1) (B₁ := q) (off₂ := 1 + q) (B₂ := q) _ _ (by omega)

private theorem disjoint_statsPref_statsBest {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Disjoint (Finset.univ.image (statsPref r)) (Finset.univ.image (statsBest r)) :=
  disjoint_embSlice r (off₁ := 1) (B₁ := q) (off₂ := 1 + 2 * q) (B₂ := q) _ _ (by omega)

private theorem disjoint_statsSuff_statsBest {m q : ℕ} (r : Fin (statsSize q) ↪ Fin m) :
    Disjoint (Finset.univ.image (statsSuff r)) (Finset.univ.image (statsBest r)) :=
  disjoint_embSlice r (off₁ := 1 + q) (B₁ := q) (off₂ := 1 + 2 * q) (B₂ := q) _ _ (by omega)

theorem encodesStats_of_eq_on {m q : ℕ} {x y : Fin m → Bool}
    {r : Fin (statsSize q) ↪ Fin m} {s : RunStats}
    (hxy : ∀ i : Fin (statsSize q), y (r i) = x (r i)) (hx : encodesStats x r s) :
    encodesStats y r s := by
  have heq_sub : ∀ (off : ℕ) (h : off + q ≤ statsSize q),
      y ∘ embSlice (B := q) r off h = x ∘ embSlice (B := q) r off h := fun off h ↦
    funext fun i ↦ by
      simp only [Function.comp_apply, embSlice_apply]
      exact hxy _
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [statsAll1] using (hxy ⟨0, by dsimp only [statsSize]; omega⟩).trans h1
  · rw [statsPref, heq_sub 1 _]; exact h2
  · rw [statsSuff, heq_sub (1 + q) _]; exact h3
  · rw [statsBest, heq_sub (1 + 2 * q) _]; exact h4

/-! ### Leaf Initialization Circuit (`depth = 4`) -/

/-- Initialize a clean `RunStats` register `r` to `RunStats.leaf (x b)` (`depth = 4`), leaving
`b` and all external wires untouched. -/
noncomputable def leafStatsCircuit {m q : ℕ} (hq : 1 ≤ q) (b : Fin m)
    (r : Fin (statsSize q) ↪ Fin m) (hb : b ∉ Finset.univ.image r) : LayeredCircuit m :=
  have h0 : b ≠ statsAll1 r := fun h ↦ hb (h ▸ statsAll1_mem_image r)
  have h1 : b ≠ statsPref r ⟨0, hq⟩ := fun h ↦
    hb (h ▸ image_statsPref_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have h2 : b ≠ statsSuff r ⟨0, hq⟩ := fun h ↦
    hb (h ▸ image_statsSuff_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have h3 : b ≠ statsBest r ⟨0, hq⟩ := fun h ↦
    hb (h ▸ image_statsBest_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  LayeredCircuit.seq (cnotGate b (statsAll1 r) h0)
    (LayeredCircuit.seq (cnotGate b (statsPref r ⟨0, hq⟩) h1)
      (LayeredCircuit.seq (cnotGate b (statsSuff r ⟨0, hq⟩) h2)
        (cnotGate b (statsBest r ⟨0, hq⟩) h3)))

theorem depth_leafStatsCircuit {m q : ℕ} (hq : 1 ≤ q) (b : Fin m)
    (r : Fin (statsSize q) ↪ Fin m) (hb : b ∉ Finset.univ.image r) :
    (leafStatsCircuit hq b r hb).depth = 4 := by
  simp [leafStatsCircuit]

theorem wireSet_leafStatsCircuit_subset {m q : ℕ} (hq : 1 ≤ q) (b : Fin m)
    (r : Fin (statsSize q) ↪ Fin m) (hb : b ∉ Finset.univ.image r) :
    (leafStatsCircuit hq b r hb).wireSet ⊆ insert b (Finset.univ.image r) := by
  intro j hj
  simp only [leafStatsCircuit, LayeredCircuit.wireSet_seq, wireSet_cnotGate, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with (rfl | rfl) | ((rfl | rfl) | ((rfl | rfl) | (rfl | rfl)))
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (statsAll1_mem_image r)
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (image_statsPref_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (image_statsSuff_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (image_statsBest_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem eval_leafStatsCircuit_ket {m q : ℕ} (hq : 1 ≤ q) (b : Fin m)
    (r : Fin (statsSize q) ↪ Fin m) (hb : b ∉ Finset.univ.image r)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (statsSize q), x (r i) = false) :
    ∃ y : Fin m → Bool,
      (leafStatsCircuit hq b r hb).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image r → y j = x j) ∧
      encodesStats y r (RunStats.leaf (x b)) := by
  let w0 := statsAll1 r
  let w1 := statsPref r ⟨0, hq⟩
  let w2 := statsSuff r ⟨0, hq⟩
  let w3 := statsBest r ⟨0, hq⟩
  have hne01 : w0 ≠ w1 := fun h ↦ statsAll1_notMem_statsPref r
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
  have hne02 : w0 ≠ w2 := fun h ↦ statsAll1_notMem_statsSuff r
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
  have hne03 : w0 ≠ w3 := fun h ↦ statsAll1_notMem_statsBest r
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
  have hne12 : w1 ≠ w2 := ne_of_disjoint_image (disjoint_statsPref_statsSuff r) _ _
  have hne13 : w1 ≠ w3 := ne_of_disjoint_image (disjoint_statsPref_statsBest r) _ _
  have hne23 : w2 ≠ w3 := ne_of_disjoint_image (disjoint_statsSuff_statsBest r) _ _
  have hb0 : b ≠ w0 := fun h ↦ hb (h ▸ statsAll1_mem_image r)
  have hb1 : b ≠ w1 := fun h ↦
    hb (h ▸ image_statsPref_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hb2 : b ≠ w2 := fun h ↦
    hb (h ▸ image_statsSuff_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hb3 : b ≠ w3 := fun h ↦
    hb (h ▸ image_statsBest_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  let y : Fin m → Bool := fun j ↦
    if j = w0 ∨ j = w1 ∨ j = w2 ∨ j = w3 then x b else x j
  refine ⟨y, ?_, ?_, ?_⟩
  · simp only [leafStatsCircuit, LayeredCircuit.eval_seq, eval_cnotGate_ket]
    congr 1
    funext j
    have hx0 : x w0 = false := hclean _
    have hx1 : x w1 = false := hclean _
    have hx2 : x w2 = false := hclean _
    have hx3 : x w3 = false := hclean _
    by_cases hj3 : j = w3
    · subst hj3
      simp [y, w0, w1, w2, w3, hx3, hne03.symm, hne13.symm, hne23.symm, hb0, hb1, hb2]
    · by_cases hj2 : j = w2
      · subst hj2
        simp [y, w0, w1, w2, w3, hx2, hne02.symm, hne12.symm, hne23, hb0, hb1]
      · by_cases hj1 : j = w1
        · subst hj1
          simp [y, w0, w1, w2, w3, hx1, hne01.symm, hne12, hne13, hb0]
        · by_cases hj0 : j = w0
          · subst hj0
            simp [y, w0, w1, w2, w3, hx0, hne01, hne02, hne03]
          · simp [y, w0, w1, w2, w3, hj0, hj1, hj2, hj3]
  · intro j hj
    have hn0 : j ≠ w0 := fun h ↦ hj (h ▸ statsAll1_mem_image r)
    have hn1 : j ≠ w1 := fun h ↦
      hj (h ▸ image_statsPref_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hn2 : j ≠ w2 := fun h ↦
      hj (h ▸ image_statsSuff_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hn3 : j ≠ w3 := fun h ↦
      hj (h ▸ image_statsBest_subset r (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp [y, hn0, hn1, hn2, hn3]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [y, w0]
    · rw [decodeBits_single_zero hq]
      · simp [y, w1]
      · intro i hi
        have hn0 : statsPref r i ≠ w0 := fun h ↦
          statsAll1_notMem_statsPref r (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        have hn1 : statsPref r i ≠ w1 := fun h ↦
          hi (Fin.mk.inj ((statsPref r).injective h))
        have hn2 : statsPref r i ≠ w2 := ne_of_disjoint_image (disjoint_statsPref_statsSuff r) i _
        have hn3 : statsPref r i ≠ w3 := ne_of_disjoint_image (disjoint_statsPref_statsBest r) i _
        simp only [Function.comp_apply, y, hn0, hn1, hn2, hn3, or_self, ↓reduceIte]
        exact hclean _
    · rw [decodeBits_single_zero hq]
      · simp [y, w2]
      · intro i hi
        have hn0 : statsSuff r i ≠ w0 := fun h ↦
          statsAll1_notMem_statsSuff r (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        have hn1 : statsSuff r i ≠ w1 :=
          (ne_of_disjoint_image (disjoint_statsPref_statsSuff r) _ i).symm
        have hn2 : statsSuff r i ≠ w2 := fun h ↦
          hi (Fin.mk.inj ((statsSuff r).injective h))
        have hn3 : statsSuff r i ≠ w3 := ne_of_disjoint_image (disjoint_statsSuff_statsBest r) i _
        simp only [Function.comp_apply, y, hn0, hn1, hn2, hn3, or_self, ↓reduceIte]
        exact hclean _
    · rw [decodeBits_single_zero hq]
      · simp [y, w3]
      · intro i hi
        have hn0 : statsBest r i ≠ w0 := fun h ↦
          statsAll1_notMem_statsBest r (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        have hn1 : statsBest r i ≠ w1 :=
          (ne_of_disjoint_image (disjoint_statsPref_statsBest r) _ i).symm
        have hn2 : statsBest r i ≠ w2 :=
          (ne_of_disjoint_image (disjoint_statsSuff_statsBest r) _ i).symm
        have hn3 : statsBest r i ≠ w3 := fun h ↦
          hi (Fin.mk.inj ((statsBest r).injective h))
        simp only [Function.comp_apply, y, hn0, hn1, hn2, hn3, or_self, ↓reduceIte]
        exact hclean _

/-! ### Monoid Merge Circuit (`mergeStatsCircuit`) -/

/-- Number of scratch ancillas used by one `RunStats.merge` node on `q`-bit counters. -/
def mergeAncSize (q : ℕ) : ℕ := 13 * q + 5

/-- Depth bound of one `mergeStatsCircuit` node on `q`-bit counters. -/
def mergeDepth (q : ℕ) : ℕ := 28 * q + 8 * Nat.clog 2 (q + 1) + 19

private theorem clog_add_three_le (p : ℕ) : Nat.clog 2 (p + 3) ≤ p + 2 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  induction p with
  | zero => norm_num
  | succ p ih =>
    have : 2 ^ (p + 1 + 2) = 2 ^ (p + 2) + 2 ^ (p + 2) := by rw [pow_succ]; omega
    omega

theorem mergeDepth_add_two_le (p : ℕ) : mergeDepth (p + 2) ≤ 36 * p + 91 := by
  rw [mergeDepth, show p + 2 + 1 = p + 3 by omega]
  have hcl := clog_add_three_le p
  omega

/-- Read-only monoid merge circuit (`depth ≤ mergeDepth q`): given `rL` encoding `L` and `rR`
encoding `R`, writes `RunStats.merge L R` into clean `rOut` using clean `anc`, preserving `rL`,
`rR`, and all external wires. -/
noncomputable def mergeStatsCircuit {m q : ℕ}
    (rL rR rOut : Fin (statsSize q) ↪ Fin m) (anc : Fin (mergeAncSize q) ↪ Fin m)
    (hLR : Disjoint (Finset.univ.image rL) (Finset.univ.image rR))
    (hLO : Disjoint (Finset.univ.image rL) (Finset.univ.image rOut))
    (hLA : Disjoint (Finset.univ.image rL) (Finset.univ.image anc))
    (hRO : Disjoint (Finset.univ.image rR) (Finset.univ.image rOut))
    (hRA : Disjoint (Finset.univ.image rR) (Finset.univ.image anc))
    (hOA : Disjoint (Finset.univ.image rOut) (Finset.univ.image anc)) : LayeredCircuit m :=
  let sumPref : Fin q ↪ Fin m := embSlice anc 0 (by dsimp only [mergeAncSize]; omega)
  let cPref : Fin (q + 1) ↪ Fin m := embSlice anc q (by dsimp only [mergeAncSize]; omega)
  let muxP : Fin q ↪ Fin m := embSlice anc (2 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let sumSuff : Fin q ↪ Fin m := embSlice anc (3 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let cSuff : Fin (q + 1) ↪ Fin m := embSlice anc (4 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let muxS : Fin q ↪ Fin m := embSlice anc (5 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let sumCross : Fin q ↪ Fin m := embSlice anc (6 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let cCross : Fin (q + 1) ↪ Fin m := embSlice anc (7 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let maxLR : Fin q ↪ Fin m := embSlice anc (8 * q + 3) (by dsimp only [mergeAncSize]; omega)
  let cMax1 : Fin (q + 1) ↪ Fin m := embSlice anc (9 * q + 3) (by dsimp only [mergeAncSize]; omega)
  let muxM1 : Fin q ↪ Fin m := embSlice anc (10 * q + 4) (by dsimp only [mergeAncSize]; omega)
  let cMax2 : Fin (q + 1) ↪ Fin m := embSlice anc (11 * q + 4) (by dsimp only [mergeAncSize]; omega)
  let muxM2 : Fin q ↪ Fin m := embSlice anc (12 * q + 5) (by dsimp only [mergeAncSize]; omega)
  let c1 := toffoliGate (statsAll1 rL) (statsAll1 rR) (statsAll1 rOut)
    (statsAll1_ne_of_disjoint hLR) (statsAll1_ne_of_disjoint hLO) (statsAll1_ne_of_disjoint hRO)
  let c2 := addCircuit (statsPref rL) (statsPref rR) sumPref cPref
    (Disjoint.mono (image_statsPref_subset rL) (image_statsPref_subset rR) hLR)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := q) (B₂ := q + 1) _ _ (by omega))
  let c3 := muxCircuit (statsAll1 rL) sumPref (statsPref rL) (statsPref rOut) muxP
    (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
      (image_embSlice_subset anc _ _ hm))
    (statsAll1_notMem_statsPref rL)
    (fun hm ↦ Finset.disjoint_left.mp hLO (statsAll1_mem_image rL)
      (image_statsPref_subset rOut hm))
    (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
      (image_embSlice_subset anc _ _ hm))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rL) hLA.symm)
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := 2 * q + 1) (B₂ := q) _ _ (by omega))
    (Disjoint.mono (image_statsPref_subset rL) (image_statsPref_subset rOut) hLO)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rOut) (image_embSlice_subset anc _ _) hOA)
  let c4 := addCircuit (statsSuff rR) (statsSuff rL) sumSuff cSuff
    (Disjoint.mono (image_statsSuff_subset rR) (image_statsSuff_subset rL) hLR.symm)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := 4 * q + 1) (B₂ := q + 1)
      _ _ (by omega))
  let c5 := muxCircuit (statsAll1 rR) sumSuff (statsSuff rR) (statsSuff rOut) muxS
    (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
      (image_embSlice_subset anc _ _ hm))
    (statsAll1_notMem_statsSuff rR)
    (fun hm ↦ Finset.disjoint_left.mp hRO (statsAll1_mem_image rR)
      (image_statsSuff_subset rOut hm))
    (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
      (image_embSlice_subset anc _ _ hm))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rR) hRA.symm)
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := 5 * q + 2) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_statsSuff_subset rR) (image_statsSuff_subset rOut) hRO)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rOut) (image_embSlice_subset anc _ _) hOA)
  let c6 := addCircuit (statsSuff rL) (statsPref rR) sumCross cCross
    (Disjoint.mono (image_statsSuff_subset rL) (image_statsPref_subset rR) hLR)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 7 * q + 2) (B₂ := q + 1)
      _ _ (by omega))
  let c7 := maxCircuit (statsBest rL) (statsBest rR) maxLR cMax1 muxM1
    (Disjoint.mono (image_statsBest_subset rL) (image_statsBest_subset rR) hLR)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 9 * q + 3) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 9 * q + 3) (B₁ := q + 1) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
  let c8 := maxCircuit maxLR sumCross (statsBest rOut) cMax2 muxM2
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 8 * q + 3) (B₂ := q)
      _ _ (by omega)).symm
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (disjoint_embSlice anc (off₁ := 11 * q + 4) (B₁ := q + 1) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
  LayeredCircuit.seq c1 (LayeredCircuit.seq c2 (LayeredCircuit.seq c3
    (LayeredCircuit.seq c4 (LayeredCircuit.seq c5 (LayeredCircuit.seq c6
      (LayeredCircuit.seq c7 c8))))))

theorem depth_mergeStatsCircuit_le {m q : ℕ}
    (rL rR rOut : Fin (statsSize q) ↪ Fin m) (anc : Fin (mergeAncSize q) ↪ Fin m)
    (hLR : Disjoint (Finset.univ.image rL) (Finset.univ.image rR))
    (hLO : Disjoint (Finset.univ.image rL) (Finset.univ.image rOut))
    (hLA : Disjoint (Finset.univ.image rL) (Finset.univ.image anc))
    (hRO : Disjoint (Finset.univ.image rR) (Finset.univ.image rOut))
    (hRA : Disjoint (Finset.univ.image rR) (Finset.univ.image anc))
    (hOA : Disjoint (Finset.univ.image rOut) (Finset.univ.image anc)) :
    (mergeStatsCircuit rL rR rOut anc hLR hLO hLA hRO hRA hOA).depth ≤ mergeDepth q := by
  simp only [mergeStatsCircuit, mergeDepth, LayeredCircuit.depth_seq, depth_toffoliGate,
    depth_addCircuit]
  have h3 := depth_muxCircuit_le (statsAll1 rL)
    (embSlice anc 0 (by dsimp only [mergeAncSize]; omega))
    (statsPref rL) (statsPref rOut) (embSlice anc (2 * q + 1) (by dsimp only [mergeAncSize]; omega))
    (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
      (image_embSlice_subset anc _ _ hm))
    (statsAll1_notMem_statsPref rL)
    (fun hm ↦ Finset.disjoint_left.mp hLO (statsAll1_mem_image rL)
      (image_statsPref_subset rOut hm))
    (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
      (image_embSlice_subset anc _ _ hm))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rL) hLA.symm)
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := 2 * q + 1) (B₂ := q) _ _ (by omega))
    (Disjoint.mono (image_statsPref_subset rL) (image_statsPref_subset rOut) hLO)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rOut) (image_embSlice_subset anc _ _) hOA)
  have h5 := depth_muxCircuit_le (statsAll1 rR)
    (embSlice anc (3 * q + 1) (by dsimp only [mergeAncSize]; omega))
    (statsSuff rR) (statsSuff rOut) (embSlice anc (5 * q + 2) (by dsimp only [mergeAncSize]; omega))
    (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
      (image_embSlice_subset anc _ _ hm))
    (statsAll1_notMem_statsSuff rR)
    (fun hm ↦ Finset.disjoint_left.mp hRO (statsAll1_mem_image rR)
      (image_statsSuff_subset rOut hm))
    (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
      (image_embSlice_subset anc _ _ hm))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rR) hRA.symm)
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := 5 * q + 2) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_statsSuff_subset rR) (image_statsSuff_subset rOut) hRO)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rOut) (image_embSlice_subset anc _ _) hOA)
  have h7 := depth_maxCircuit_le (statsBest rL) (statsBest rR)
    (embSlice anc (8 * q + 3) (by dsimp only [mergeAncSize]; omega))
    (embSlice anc (9 * q + 3) (by dsimp only [mergeAncSize]; omega))
    (embSlice anc (10 * q + 4) (by dsimp only [mergeAncSize]; omega))
    (Disjoint.mono (image_statsBest_subset rL) (image_statsBest_subset rR) hLR)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 9 * q + 3) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 9 * q + 3) (B₁ := q + 1) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
  have h8 := depth_maxCircuit_le
    (embSlice anc (8 * q + 3) (by dsimp only [mergeAncSize]; omega))
    (embSlice anc (6 * q + 2) (by dsimp only [mergeAncSize]; omega))
    (statsBest rOut)
    (embSlice anc (11 * q + 4) (by dsimp only [mergeAncSize]; omega))
    (embSlice anc (12 * q + 5) (by dsimp only [mergeAncSize]; omega))
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 8 * q + 3) (B₂ := q)
      _ _ (by omega)).symm
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (disjoint_embSlice anc (off₁ := 11 * q + 4) (B₁ := q + 1) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
  omega

theorem wireSet_mergeStatsCircuit_subset {m q : ℕ}
    (rL rR rOut : Fin (statsSize q) ↪ Fin m) (anc : Fin (mergeAncSize q) ↪ Fin m)
    (hLR : Disjoint (Finset.univ.image rL) (Finset.univ.image rR))
    (hLO : Disjoint (Finset.univ.image rL) (Finset.univ.image rOut))
    (hLA : Disjoint (Finset.univ.image rL) (Finset.univ.image anc))
    (hRO : Disjoint (Finset.univ.image rR) (Finset.univ.image rOut))
    (hRA : Disjoint (Finset.univ.image rR) (Finset.univ.image anc))
    (hOA : Disjoint (Finset.univ.image rOut) (Finset.univ.image anc)) :
    (mergeStatsCircuit rL rR rOut anc hLR hLO hLA hRO hRA hOA).wireSet ⊆
      Finset.univ.image rL ∪ Finset.univ.image rR ∪
        Finset.univ.image rOut ∪ Finset.univ.image anc := by
  intro j hj
  simp only [mergeStatsCircuit, LayeredCircuit.wireSet_seq, Finset.mem_union] at hj ⊢
  rcases hj with h1 | (h2 | (h3 | (h4 | (h5 | (h6 | (h7 | h8))))))
  · rw [wireSet_toffoliGate] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (statsAll1_mem_image rL)))
    · exact Or.inl (Or.inl (Or.inr (statsAll1_mem_image rR)))
    · exact Or.inl (Or.inr (statsAll1_mem_image rOut))
  · have hm := wireSet_addCircuit_subset _ _ _ _ _ _ _ _ _ _ h2
    simp only [Finset.mem_union] at hm
    rcases hm with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (image_statsPref_subset rL h)))
    · exact Or.inl (Or.inl (Or.inr (image_statsPref_subset rR h)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_muxCircuit_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3
    simp only [Finset.mem_insert, Finset.mem_union] at hm
    rcases hm with rfl | (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (statsAll1_mem_image rL)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inl (Or.inl (Or.inl (image_statsPref_subset rL h)))
    · exact Or.inl (Or.inr (image_statsPref_subset rOut h))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_addCircuit_subset _ _ _ _ _ _ _ _ _ _ h4
    simp only [Finset.mem_union] at hm
    rcases hm with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inr (image_statsSuff_subset rR h)))
    · exact Or.inl (Or.inl (Or.inl (image_statsSuff_subset rL h)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_muxCircuit_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5
    simp only [Finset.mem_insert, Finset.mem_union] at hm
    rcases hm with rfl | (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inr (statsAll1_mem_image rR)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inl (Or.inl (Or.inr (image_statsSuff_subset rR h)))
    · exact Or.inl (Or.inr (image_statsSuff_subset rOut h))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_addCircuit_subset _ _ _ _ _ _ _ _ _ _ h6
    simp only [Finset.mem_union] at hm
    rcases hm with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (image_statsSuff_subset rL h)))
    · exact Or.inl (Or.inl (Or.inr (image_statsPref_subset rR h)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_maxCircuit_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h7
    simp only [Finset.mem_union] at hm
    rcases hm with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (image_statsBest_subset rL h)))
    · exact Or.inl (Or.inl (Or.inr (image_statsBest_subset rR h)))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_maxCircuit_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8
    simp only [Finset.mem_union] at hm
    rcases hm with (((h | h) | h) | h) | h
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inl (Or.inr (image_statsBest_subset rOut h))
    · exact Or.inr (image_embSlice_subset anc _ _ h)
    · exact Or.inr (image_embSlice_subset anc _ _ h)

/-- Exact basis action of `mergeStatsCircuit`: writes `RunStats.merge L R` into `rOut` whenever
none of the three internal sums overflows `2^q`. -/
theorem eval_mergeStatsCircuit_ket {m q : ℕ}
    (rL rR rOut : Fin (statsSize q) ↪ Fin m) (anc : Fin (mergeAncSize q) ↪ Fin m)
    (hLR : Disjoint (Finset.univ.image rL) (Finset.univ.image rR))
    (hLO : Disjoint (Finset.univ.image rL) (Finset.univ.image rOut))
    (hLA : Disjoint (Finset.univ.image rL) (Finset.univ.image anc))
    (hRO : Disjoint (Finset.univ.image rR) (Finset.univ.image rOut))
    (hRA : Disjoint (Finset.univ.image rR) (Finset.univ.image anc))
    (hOA : Disjoint (Finset.univ.image rOut) (Finset.univ.image anc))
    (x : Fin m → Bool) (L R : RunStats)
    (hL : encodesStats x rL L) (hR : encodesStats x rR R)
    (hcleanO : ∀ i : Fin (statsSize q), x (rOut i) = false)
    (hcleanA : ∀ i : Fin (mergeAncSize q), x (anc i) = false)
    (hP : L.pref + R.pref < 2 ^ q) (hS : R.suff + L.suff < 2 ^ q)
    (hC : L.suff + R.pref < 2 ^ q) :
    ∃ y : Fin m → Bool,
      (mergeStatsCircuit rL rR rOut anc hLR hLO hLA hRO hRA hOA).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image rOut → j ∉ Finset.univ.image anc → y j = x j) ∧
      encodesStats y rOut (RunStats.merge L R) := by
  let sumPref : Fin q ↪ Fin m := embSlice anc 0 (by dsimp only [mergeAncSize]; omega)
  let cPref : Fin (q + 1) ↪ Fin m := embSlice anc q (by dsimp only [mergeAncSize]; omega)
  let muxP : Fin q ↪ Fin m := embSlice anc (2 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let sumSuff : Fin q ↪ Fin m := embSlice anc (3 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let cSuff : Fin (q + 1) ↪ Fin m := embSlice anc (4 * q + 1) (by dsimp only [mergeAncSize]; omega)
  let muxS : Fin q ↪ Fin m := embSlice anc (5 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let sumCross : Fin q ↪ Fin m := embSlice anc (6 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let cCross : Fin (q + 1) ↪ Fin m := embSlice anc (7 * q + 2) (by dsimp only [mergeAncSize]; omega)
  let maxLR : Fin q ↪ Fin m := embSlice anc (8 * q + 3) (by dsimp only [mergeAncSize]; omega)
  let cMax1 : Fin (q + 1) ↪ Fin m := embSlice anc (9 * q + 3) (by dsimp only [mergeAncSize]; omega)
  let muxM1 : Fin q ↪ Fin m := embSlice anc (10 * q + 4) (by dsimp only [mergeAncSize]; omega)
  let cMax2 : Fin (q + 1) ↪ Fin m := embSlice anc (11 * q + 4) (by dsimp only [mergeAncSize]; omega)
  let muxM2 : Fin q ↪ Fin m := embSlice anc (12 * q + 5) (by dsimp only [mergeAncSize]; omega)
  -- Step 1: all1 := L.all1 && R.all1
  let y1 := Function.update x (statsAll1 rOut)
    (x (statsAll1 rOut) ^^ (x (statsAll1 rL) && x (statsAll1 rR)))
  have hy1_eval : (toffoliGate (statsAll1 rL) (statsAll1 rR) (statsAll1 rOut)
      (statsAll1_ne_of_disjoint hLR) (statsAll1_ne_of_disjoint hLO)
      (statsAll1_ne_of_disjoint hRO)).eval (ket x) = ket y1 :=
    eval_toffoliGate_ket _ _ _ _ _ _ x
  have hy1_ne : ∀ j, j ≠ statsAll1 rOut → y1 j = x j := fun j hj ↦ Function.update_of_ne hj _ x
  have hy1_all1 : y1 (statsAll1 rOut) = (L.all1 && R.all1) := by
    have h0 : x (statsAll1 rOut) = false := hcleanO _
    simp [y1, h0, hL.1, hR.1]
  have hy1_anc : ∀ i : Fin (mergeAncSize q), y1 (anc i) = false := fun i ↦ by
    rw [hy1_ne _ (ne_of_disjoint_image hOA _ _).symm, hcleanA i]
  have hy1_L : encodesStats y1 rL L :=
    encodesStats_of_eq_on (fun i ↦ hy1_ne _ (ne_of_disjoint_image hLO _ _)) hL
  have hy1_R : encodesStats y1 rR R :=
    encodesStats_of_eq_on (fun i ↦ hy1_ne _ (ne_of_disjoint_image hRO _ _)) hR
  -- Step 2: sumPref := L.pref + R.pref
  obtain ⟨y2, hy2_eval, hy2_off, hy2_sum⟩ := eval_addCircuit_ket_of_lt
    (statsPref rL) (statsPref rR) sumPref cPref
    (Disjoint.mono (image_statsPref_subset rL) (image_statsPref_subset rR) hLR)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := q) (B₂ := q + 1) _ _ (by omega))
    y1 (fun i ↦ by rw [embSlice_apply]; exact hy1_anc _)
    (fun i ↦ by rw [embSlice_apply]; exact hy1_anc _) (by rw [hy1_L.2.1, hy1_R.2.1]; exact hP)
  rw [hy1_L.2.1, hy1_R.2.1] at hy2_sum
  have hy2_notA : ∀ j, j ∉ Finset.univ.image anc → y2 j = y1 j := fun j hj ↦
    hy2_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
      (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
  have hy2_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 2 * q + 1 ≤ off →
      ∀ i : Fin B, y2 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy2_off _ (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := off) (B₂ := B) _ h (by omega))
          hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := q) (B₁ := q + 1) (off₂ := off) (B₂ := B) _ h (by omega))
          hm (Finset.mem_image_of_mem _ (Finset.mem_univ i))), embSlice_apply, hy1_anc _]
  -- Step 3: statsPref rOut := if L.all1 then sumPref else L.pref
  let y3 : Fin m → Bool := fun j ↦
    if h : ∃ i : Fin q, statsPref rOut i = j then
      y2 j ^^ (if y2 (statsAll1 rL) then y2 (sumPref h.choose) else y2 (statsPref rL h.choose))
    else y2 j
  have hy3_eval : (muxCircuit (statsAll1 rL) sumPref (statsPref rL) (statsPref rOut) muxP
      (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
        (image_embSlice_subset anc _ _ hm))
      (statsAll1_notMem_statsPref rL)
      (fun hm ↦ Finset.disjoint_left.mp hLO (statsAll1_mem_image rL)
        (image_statsPref_subset rOut hm))
      (fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL)
        (image_embSlice_subset anc _ _ hm))
      (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rL) hLA.symm)
      (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsPref_subset rOut) hOA.symm)
      (disjoint_embSlice anc (off₁ := 0) (B₁ := q) (off₂ := 2 * q + 1) (B₂ := q) _ _ (by omega))
      (Disjoint.mono (image_statsPref_subset rL) (image_statsPref_subset rOut) hLO)
      (Disjoint.mono (image_statsPref_subset rL) (image_embSlice_subset anc _ _) hLA)
      (Disjoint.mono (image_statsPref_subset rOut) (image_embSlice_subset anc _ _) hOA)).eval
      (ket y2) = ket y3 :=
    eval_muxCircuit_ket _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y2 (hy2_ge (2 * q + 1) q _ le_rfl)
  have hy3_off : ∀ j, j ∉ Finset.univ.image (statsPref rOut) → y3 j = y2 j := fun j hj ↦ by
    have hnot : ¬∃ i : Fin q, statsPref rOut i = j := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [y3, hnot]
  have hy3_pref :
      decodeBits (y3 ∘ statsPref rOut) = if L.all1 then L.pref + R.pref else L.pref := by
    have hL1 : y2 (statsAll1 rL) = L.all1 := by
      rw [hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hLA (statsAll1_mem_image rL) hm]
      exact hy1_L.1
    have hEq : y3 ∘ statsPref rOut = if L.all1 then y2 ∘ sumPref else y2 ∘ statsPref rL := by
      funext i
      have hex : ∃ a : Fin q, statsPref rOut a = statsPref rOut i := ⟨i, rfl⟩
      have hch : hex.choose = i := (statsPref rOut).injective hex.choose_spec
      have h0 : y2 (statsPref rOut i) = false := by
        rw [hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hOA
              (image_statsPref_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm,
          hy1_ne _ fun h ↦ statsAll1_notMem_statsPref rOut
            (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
        exact hcleanO _
      simp only [Function.comp_apply, y3, hex, ↓reduceDIte, h0, Bool.false_xor, hL1, hch]
      cases L.all1 <;> rfl
    rw [hEq]
    cases L.all1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlp : y2 ∘ statsPref rL = y1 ∘ statsPref rL := funext fun i ↦
        hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hLA
          (image_statsPref_subset rL (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm
      rw [hlp, hy1_L.2.1]
    · simp only [↓reduceIte, hy2_sum]
  have hy3_notOA : ∀ j, j ∉ Finset.univ.image rOut → j ∉ Finset.univ.image anc → y3 j = x j :=
    fun j hO hA ↦ by
      rw [hy3_off j fun hm ↦ hO (image_statsPref_subset rOut hm), hy2_notA j hA,
        hy1_ne j fun h ↦ hO (h ▸ statsAll1_mem_image rOut)]
  have hy3_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 3 * q + 1 ≤ off →
      ∀ i : Fin B, y3 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy3_off _ fun hm ↦ Finset.disjoint_left.mp hOA (image_statsPref_subset rOut hm)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy2_ge off B h (by omega) i
  have hy3_L : encodesStats y3 rL L := encodesStats_of_eq_on (fun i ↦ hy3_notOA _
    (fun hm ↦ Finset.disjoint_left.mp hLO (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
    (fun hm ↦ Finset.disjoint_left.mp hLA (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)) hL
  have hy3_R : encodesStats y3 rR R := encodesStats_of_eq_on (fun i ↦ hy3_notOA _
    (fun hm ↦ Finset.disjoint_left.mp hRO (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
    (fun hm ↦ Finset.disjoint_left.mp hRA (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)) hR
  -- Step 4: sumSuff := R.suff + L.suff
  obtain ⟨y4, hy4_eval, hy4_off, hy4_sum⟩ := eval_addCircuit_ket_of_lt
    (statsSuff rR) (statsSuff rL) sumSuff cSuff
    (Disjoint.mono (image_statsSuff_subset rR) (image_statsSuff_subset rL) hLR.symm)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := 4 * q + 1) (B₂ := q + 1)
      _ _ (by omega))
    y3 (hy3_ge (3 * q + 1) q _ le_rfl) (hy3_ge (4 * q + 1) (q + 1) _ (by omega))
    (by rw [hy3_R.2.2.1, hy3_L.2.2.1]; exact hS)
  rw [hy3_R.2.2.1, hy3_L.2.2.1] at hy4_sum
  have hy4_notA : ∀ j, j ∉ Finset.univ.image anc → y4 j = y3 j := fun j hj ↦
    hy4_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
      (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
  have hy4_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 5 * q + 2 ≤ off →
      ∀ i : Fin B, y4 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy4_off _ (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 4 * q + 1) (B₁ := q + 1) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy3_ge off B h (by omega) i
  -- Step 5: statsSuff rOut := if R.all1 then sumSuff else R.suff
  let y5 : Fin m → Bool := fun j ↦
    if h : ∃ i : Fin q, statsSuff rOut i = j then
      y4 j ^^ (if y4 (statsAll1 rR) then y4 (sumSuff h.choose) else y4 (statsSuff rR h.choose))
    else y4 j
  have hy5_eval : (muxCircuit (statsAll1 rR) sumSuff (statsSuff rR) (statsSuff rOut) muxS
      (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
        (image_embSlice_subset anc _ _ hm))
      (statsAll1_notMem_statsSuff rR)
      (fun hm ↦ Finset.disjoint_left.mp hRO (statsAll1_mem_image rR)
        (image_statsSuff_subset rOut hm))
      (fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR)
        (image_embSlice_subset anc _ _ hm))
      (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rR) hRA.symm)
      (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsSuff_subset rOut) hOA.symm)
      (disjoint_embSlice anc (off₁ := 3 * q + 1) (B₁ := q) (off₂ := 5 * q + 2) (B₂ := q)
        _ _ (by omega))
      (Disjoint.mono (image_statsSuff_subset rR) (image_statsSuff_subset rOut) hRO)
      (Disjoint.mono (image_statsSuff_subset rR) (image_embSlice_subset anc _ _) hRA)
      (Disjoint.mono (image_statsSuff_subset rOut) (image_embSlice_subset anc _ _) hOA)).eval
      (ket y4) = ket y5 :=
    eval_muxCircuit_ket _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y4 (hy4_ge (5 * q + 2) q _ le_rfl)
  have hy5_off : ∀ j, j ∉ Finset.univ.image (statsSuff rOut) → y5 j = y4 j := fun j hj ↦ by
    have hnot : ¬∃ i : Fin q, statsSuff rOut i = j := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [y5, hnot]
  have hy5_suff :
      decodeBits (y5 ∘ statsSuff rOut) = if R.all1 then R.suff + L.suff else R.suff := by
    have hR1 : y4 (statsAll1 rR) = R.all1 := by
      rw [hy4_notA _ fun hm ↦ Finset.disjoint_left.mp hRA (statsAll1_mem_image rR) hm]
      exact hy3_R.1
    have hEq : y5 ∘ statsSuff rOut = if R.all1 then y4 ∘ sumSuff else y4 ∘ statsSuff rR := by
      funext i
      have hex : ∃ a : Fin q, statsSuff rOut a = statsSuff rOut i := ⟨i, rfl⟩
      have hch : hex.choose = i := (statsSuff rOut).injective hex.choose_spec
      have h0 : y4 (statsSuff rOut i) = false := by
        rw [hy4_notA _ fun hm ↦ Finset.disjoint_left.mp hOA
              (image_statsSuff_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm,
          hy3_off _ fun hm ↦ Finset.disjoint_left.mp (disjoint_statsPref_statsSuff rOut)
            hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hOA
            (image_statsSuff_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm,
          hy1_ne _ fun h ↦ statsAll1_notMem_statsSuff rOut
            (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
        exact hcleanO _
      simp only [Function.comp_apply, y5, hex, ↓reduceDIte, h0, Bool.false_xor, hR1, hch]
      cases R.all1 <;> rfl
    rw [hEq]
    cases R.all1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrs : y4 ∘ statsSuff rR = y3 ∘ statsSuff rR := funext fun i ↦
        hy4_notA _ fun hm ↦ Finset.disjoint_left.mp hRA
          (image_statsSuff_subset rR (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm
      rw [hrs, hy3_R.2.2.1]
    · simp only [↓reduceIte, hy4_sum]
  have hy5_notOA : ∀ j, j ∉ Finset.univ.image rOut → j ∉ Finset.univ.image anc → y5 j = x j :=
    fun j hO hA ↦ by
      rw [hy5_off j fun hm ↦ hO (image_statsSuff_subset rOut hm), hy4_notA j hA,
        hy3_notOA j hO hA]
  have hy5_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 6 * q + 2 ≤ off →
      ∀ i : Fin B, y5 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy5_off _ fun hm ↦ Finset.disjoint_left.mp hOA (image_statsSuff_subset rOut hm)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy4_ge off B h (by omega) i
  have hy5_L : encodesStats y5 rL L := encodesStats_of_eq_on (fun i ↦ hy5_notOA _
    (fun hm ↦ Finset.disjoint_left.mp hLO (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
    (fun hm ↦ Finset.disjoint_left.mp hLA (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)) hL
  have hy5_R : encodesStats y5 rR R := encodesStats_of_eq_on (fun i ↦ hy5_notOA _
    (fun hm ↦ Finset.disjoint_left.mp hRO (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
    (fun hm ↦ Finset.disjoint_left.mp hRA (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)) hR
  -- Step 6: sumCross := L.suff + R.pref
  obtain ⟨y6, hy6_eval, hy6_off, hy6_sum⟩ := eval_addCircuit_ket_of_lt
    (statsSuff rL) (statsPref rR) sumCross cCross
    (Disjoint.mono (image_statsSuff_subset rL) (image_statsPref_subset rR) hLR)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsSuff_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsPref_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 7 * q + 2) (B₂ := q + 1)
      _ _ (by omega))
    y5 (hy5_ge (6 * q + 2) q _ le_rfl) (hy5_ge (7 * q + 2) (q + 1) _ (by omega))
    (by rw [hy5_L.2.2.1, hy5_R.2.1]; exact hC)
  rw [hy5_L.2.2.1, hy5_R.2.1] at hy6_sum
  have hy6_notA : ∀ j, j ∉ Finset.univ.image anc → y6 j = y5 j := fun j hj ↦
    hy6_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
      (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
  have hy6_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 8 * q + 3 ≤ off →
      ∀ i : Fin B, y6 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy6_off _ (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 7 * q + 2) (B₁ := q + 1) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy5_ge off B h (by omega) i
  -- Step 7: maxLR := max L.best R.best
  obtain ⟨y7, hy7_eval, hy7_off, hy7_max⟩ := eval_maxCircuit_ket
    (statsBest rL) (statsBest rR) maxLR cMax1 muxM1
    (Disjoint.mono (image_statsBest_subset rL) (image_statsBest_subset rR) hLR)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rL) (image_embSlice_subset anc _ _) hLA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (Disjoint.mono (image_statsBest_subset rR) (image_embSlice_subset anc _ _) hRA)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 9 * q + 3) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 9 * q + 3) (B₁ := q + 1) (off₂ := 10 * q + 4) (B₂ := q)
      _ _ (by omega))
    y6 (hy6_ge (8 * q + 3) q _ le_rfl) (hy6_ge (9 * q + 3) (q + 1) _ (by omega))
    (hy6_ge (10 * q + 4) q _ (by omega))
  have hy7_notA : ∀ j, j ∉ Finset.univ.image anc → y7 j = y6 j := fun j hj ↦
    hy7_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
      (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
  have hy7_ge : ∀ (off B : ℕ) (h : off + B ≤ mergeAncSize q), 11 * q + 4 ≤ off →
      ∀ i : Fin B, y7 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    rw [hy7_off _ (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice anc (off₁ := 9 * q + 3) (B₁ := q + 1) (off₂ := off) (B₂ := B) _ h
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy6_ge off B h (by omega) i
  have hy7_bestO : ∀ i : Fin q, y7 (statsBest rOut i) = false := fun i ↦ by
    have hmO : statsBest rOut i ∈ Finset.univ.image rOut :=
      image_statsBest_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hnotA : statsBest rOut i ∉ Finset.univ.image anc := fun hm ↦
      Finset.disjoint_left.mp hOA hmO hm
    rw [hy7_notA _ hnotA, hy6_notA _ hnotA,
      hy5_off _ fun hm ↦ Finset.disjoint_left.mp (disjoint_statsSuff_statsBest rOut)
        hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy4_notA _ hnotA,
      hy3_off _ fun hm ↦ Finset.disjoint_left.mp (disjoint_statsPref_statsBest rOut)
        hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      hy2_notA _ hnotA,
      hy1_ne _ fun h ↦ statsAll1_notMem_statsBest rOut
        (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    exact hcleanO _
  -- Step 8: statsBest rOut := max maxLR sumCross
  obtain ⟨y8, hy8_eval, hy8_off, hy8_max⟩ := eval_maxCircuit_ket
    maxLR sumCross (statsBest rOut) cMax2 muxM2
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 8 * q + 3) (B₂ := q)
      _ _ (by omega)).symm
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 8 * q + 3) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_embSlice_subset anc _ _) (image_statsBest_subset rOut) hOA.symm)
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 11 * q + 4) (B₂ := q + 1)
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (Disjoint.mono (image_statsBest_subset rOut) (image_embSlice_subset anc _ _) hOA)
    (disjoint_embSlice anc (off₁ := 11 * q + 4) (B₁ := q + 1) (off₂ := 12 * q + 5) (B₂ := q)
      _ _ (by omega))
    y7 hy7_bestO (hy7_ge (11 * q + 4) (q + 1) _ le_rfl) (hy7_ge (12 * q + 5) q _ (by omega))
  refine ⟨y8, ?_, ?_, ?_⟩
  · dsimp only [mergeStatsCircuit]
    simp only [LayeredCircuit.eval_seq]
    rw [hy1_eval, hy2_eval, hy3_eval, hy4_eval, hy5_eval, hy6_eval, hy7_eval, hy8_eval]
  · intro j hO hA
    rw [hy8_off j (fun hm ↦ hO (image_statsBest_subset rOut hm))
          (fun hm ↦ hA (image_embSlice_subset anc _ _ hm)),
      hy7_notA j hA, hy6_notA j hA, hy5_notOA j hO hA]
  · have hy8_out_notB : ∀ j ∈ Finset.univ.image rOut, j ∉ Finset.univ.image (statsBest rOut) →
        y8 j = y5 j := fun j hjO hjB ↦ by
      have hnotA : j ∉ Finset.univ.image anc := fun hm ↦ Finset.disjoint_left.mp hOA hjO hm
      rw [hy8_off j hjB (fun hm ↦ hnotA (image_embSlice_subset anc _ _ hm)),
        hy7_notA j hnotA, hy6_notA j hnotA]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy8_out_notB _ (statsAll1_mem_image rOut) (statsAll1_notMem_statsBest rOut),
        hy5_off _ (statsAll1_notMem_statsSuff rOut),
        hy4_notA _ (fun hm ↦ Finset.disjoint_left.mp hOA (statsAll1_mem_image rOut) hm),
        hy3_off _ (statsAll1_notMem_statsPref rOut),
        hy2_notA _ (fun hm ↦ Finset.disjoint_left.mp hOA (statsAll1_mem_image rOut) hm),
        hy1_all1]
      rfl
    · have hEq : y8 ∘ statsPref rOut = y3 ∘ statsPref rOut := funext fun i ↦ by
        have hmO : statsPref rOut i ∈ Finset.univ.image rOut :=
          image_statsPref_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hnotB : statsPref rOut i ∉ Finset.univ.image (statsBest rOut) := fun hm ↦
          Finset.disjoint_left.mp (disjoint_statsPref_statsBest rOut)
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
        have hnotS : statsPref rOut i ∉ Finset.univ.image (statsSuff rOut) := fun hm ↦
          Finset.disjoint_left.mp (disjoint_statsPref_statsSuff rOut)
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
        rw [Function.comp_apply, hy8_out_notB _ hmO hnotB, hy5_off _ hnotS,
          hy4_notA _ (fun hm ↦ Finset.disjoint_left.mp hOA hmO hm)]
        rfl
      rw [hEq, hy3_pref]; rfl
    · have hEq : y8 ∘ statsSuff rOut = y5 ∘ statsSuff rOut := funext fun i ↦ by
        have hmO : statsSuff rOut i ∈ Finset.univ.image rOut :=
          image_statsSuff_subset rOut (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hnotB : statsSuff rOut i ∉ Finset.univ.image (statsBest rOut) := fun hm ↦
          Finset.disjoint_left.mp (disjoint_statsSuff_statsBest rOut)
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
        rw [Function.comp_apply, hy8_out_notB _ hmO hnotB]
        rfl
      rw [hEq, hy5_suff]; simp [Nat.add_comm]
    · have hLbest : y6 ∘ statsBest rL = y5 ∘ statsBest rL := funext fun i ↦
        hy6_notA _ fun hm ↦ Finset.disjoint_left.mp hLA
          (image_statsBest_subset rL (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm
      have hRbest : y6 ∘ statsBest rR = y5 ∘ statsBest rR := funext fun i ↦
        hy6_notA _ fun hm ↦ Finset.disjoint_left.mp hRA
          (image_statsBest_subset rR (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hm
      have hCross : y7 ∘ sumCross = y6 ∘ sumCross := funext fun i ↦
        hy7_off _ (fun hm ↦ Finset.disjoint_left.mp
            (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 8 * q + 3) (B₂ := q)
              _ _ (by omega)) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
          (fun hm ↦ Finset.disjoint_left.mp
            (disjoint_embSlice anc (off₁ := 6 * q + 2) (B₁ := q) (off₂ := 9 * q + 3) (B₂ := q + 1)
              _ _ (by omega)) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
      rw [hy8_max, hy7_max, hLbest, hRbest, hy5_L.2.2.2, hy5_R.2.2.2, hCross, hy6_sum]
      simp

end

end Papers.arxiv_2309_01250
