module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.ConvexOrder

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insertion-Choice Untangling Bounds (Section 2)

Formalization of Section 2 of *Short Flip Sequences to Untangle Segments in the Plane*
(`arXiv:2307.00853`): untangling planar multigraphs using **only insertion choice** (`UntangleI`):

* **Theorem 2.1 (`thm:convexI`)**: Every multigraph `(C, S)` with `C` in convex position admits
  an insertion-choice untangle sequence of length `O(n log |C|) = O(n log n)`, explicitly
  `≤ 3 * n * (Nat.log 2 |C| + 1)` and `≤ 3 * n * (Nat.log 2 (2 * n) + 1)`.
* **Theorem 2.2 (`thm:separatedI`)**: Every multigraph `(P, S)` with `P = C ∪ T₁ ∪ T₂`, `C` in
  convex position, and two horizontal lines separating `T₁` above `C` above `T₂`, admits an
  insertion-choice untangle sequence of length `O(t |P| log |C| + n log |C|) = O(t n log n)`.

## Main results

* `Papers.arxiv_2307_00853.thm_convexI` (Theorem 2.1 / `thm:convexI`, `O(n log |C|)`)
* `Papers.arxiv_2307_00853.thm_convexI_nlogn` (Theorem 2.1 / `thm:convexI`, `O(n log n)`)
* `Papers.arxiv_2307_00853.thm_separatedI` (Theorem 2.2 / `thm:separatedI`,
  `O(t |P| log |C| + n log |C|)`)
* `Papers.arxiv_2307_00853.thm_separatedI_tnlogn` (Theorem 2.2 / `thm:separatedI`, `O(t n log n)`)
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Multiplicative `3/4`-Decay Induction for Insertion Choice -/

/-- Pure natural-number decay engine: if a positive potential `φ` drops by at least a factor of
`3 / 4` at every step (i.e. `4 * φ S' ≤ 3 * φ S`) for some insertion outcome of every crossing
pair in `S`, and `φ S ≤ 2 ^ m`, then `S` can be untangled in at most `3 * m` insertion-choice
flips. -/
private theorem untangleI_of_three_fourths_decay
    (Inv : Multiset (Sym2 Point) → Prop) (φ : Multiset (Sym2 Point) → ℕ)
    (hpos : ∀ S, Inv S → 1 ≤ φ S)
    (hstep : ∀ S R s₁ s₂, Inv S → S = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
        Inv (t₁ ::ₘ t₂ ::ₘ R) ∧ 4 * φ (t₁ ::ₘ t₂ ::ₘ R) ≤ 3 * φ S) :
    ∀ (k : ℕ) (S : Multiset (Sym2 Point)), Inv S → 3 ^ k * φ S < 4 ^ k → UntangleI S k := by
  intro k
  induction k with
  | zero =>
    intro S hInv hlt
    have h1 := hpos S hInv
    simp at hlt
    omega
  | succ k ih =>
    intro S hInv hlt
    refine ReachableI.step (fun R s₁ s₂ hS hcr ↦ ?_)
    obtain ⟨t₁, t₂, hf, hInv', hdec⟩ := hstep S R s₁ s₂ hInv hS hcr
    refine ⟨t₁, t₂, hf, ih _ hInv' ?_⟩
    have hmul : 4 * (3 ^ k * φ (t₁ ::ₘ t₂ ::ₘ R)) ≤ 3 ^ (k + 1) * φ S := by
      calc 4 * (3 ^ k * φ (t₁ ::ₘ t₂ ::ₘ R))
          = 3 ^ k * (4 * φ (t₁ ::ₘ t₂ ::ₘ R)) := by ring
        _ ≤ 3 ^ k * (3 * φ S) := Nat.mul_le_mul_left _ hdec
        _ = 3 ^ (k + 1) * φ S := by ring
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega

/-- Convenient wrapper converting `φ S < 2 ^ m` into `UntangleI S (3 * m)`. -/
private theorem untangleI_of_three_fourths_pow_two
    (Inv : Multiset (Sym2 Point) → Prop) (φ : Multiset (Sym2 Point) → ℕ)
    (hpos : ∀ S, Inv S → 1 ≤ φ S)
    (hstep : ∀ S R s₁ s₂, Inv S → S = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
        Inv (t₁ ::ₘ t₂ ::ₘ R) ∧ 4 * φ (t₁ ::ₘ t₂ ::ₘ R) ≤ 3 * φ S)
    {S : Multiset (Sym2 Point)} (hInv : Inv S) {m : ℕ} (hφ : φ S < 2 ^ m) :
    UntangleI S (3 * m) := by
  apply untangleI_of_three_fourths_decay Inv φ hpos hstep (3 * m) S hInv
  have h54 : (3 ^ 3 * 2) ^ m ≤ (4 ^ 3) ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h1 : 3 ^ (3 * m) * 2 ^ m = (3 ^ 3 * 2) ^ m := by
    rw [mul_pow, ← pow_mul]
  have h2 : 4 ^ (3 * m) = (4 ^ 3) ^ m := by rw [← pow_mul]
  calc 3 ^ (3 * m) * φ S
      < 3 ^ (3 * m) * 2 ^ m := Nat.mul_lt_mul_of_pos_left hφ (by positivity)
    _ = (3 ^ 3 * 2) ^ m := h1
    _ ≤ (4 ^ 3) ^ m := h54
    _ = 4 ^ (3 * m) := h2.symm

/-- Core `3 / 4` depth-product inequality for a crossing convex quadruple `a < c < b < d`:
either `{a c, b d}` or `{a d, c b}` reduces the product of chord index-gaps by at least `3 / 4`.
-/
private theorem convex_depth_three_fourths {a c b d : ℕ} (hac : a < c) (hcb : c < b) (hbd : b < d) :
    4 * ((c - a) * (d - b)) ≤ 3 * ((b - a) * (d - c)) ∨
    4 * ((d - a) * (b - c)) ≤ 3 * ((b - a) * (d - c)) := by
  set u := c - a
  set v := b - c
  set w := d - b
  have hba : b - a = u + v := by omega
  have hdc : d - c = v + w := by omega
  have hda : d - a = u + v + w := by omega
  rw [hba, hdc, hda]
  by_cases huv : u ≤ v
  · left
    have h1 : 2 * u ≤ u + v := by omega
    have h2 : w ≤ v + w := by omega
    nlinarith
  · by_cases hwv : w ≤ v
    · left
      have h1 : u ≤ u + v := by omega
      have h2 : 2 * w ≤ v + w := by omega
      nlinarith
    · right
      push Not at huv hwv
      -- `u > v` and `w > v`: `3(u+v)(v+w) - 4(u+v+w)v = (u - v)(w - v) + 2(uw - v^2) ≥ 0`!
      have h1 : 1 ≤ u - v := by omega
      have h2 : 1 ≤ w - v := by omega
      nlinarith

/-- Active endpoints of a multiset of segments `S`: all points occurring as endpoints of segments
in `S`. -/
noncomputable def activeVertices (S : Multiset (Sym2 Point)) : Finset Point := by
  classical
  exact S.toFinset.biUnion (fun s ↦ s.toFinset)

/-- Every endpoint of a segment in `S` belongs to `activeVertices S`. -/
theorem mem_activeVertices_of_mem {S : Multiset (Sym2 Point)} {s : Sym2 Point} {p : Point}
    (hs : s ∈ S) (hp : p ∈ s) : p ∈ activeVertices S := by
  classical
  simp only [activeVertices, Finset.mem_biUnion, Multiset.mem_toFinset, Sym2.mem_toFinset]
  exact ⟨s, hs, hp⟩

/-- `activeVertices S ⊆ P` for any valid multigraph `(P, S)`. -/
theorem activeVertices_subset {P : Finset Point} {S : Multiset (Sym2 Point)}
    (hv : IsValidMultigraph P S) : activeVertices S ⊆ P := by
  classical
  intro p hp
  simp only [activeVertices, Finset.mem_biUnion, Multiset.mem_toFinset, Sym2.mem_toFinset] at hp
  obtain ⟨s, hs, hps⟩ := hp
  exact hv.mem_endpoints hs hps

/-- Every valid multigraph `(P, S)` is also valid on `activeVertices S`. -/
theorem IsValidMultigraph.on_activeVertices {P : Finset Point} {S : Multiset (Sym2 Point)}
    (hv : IsValidMultigraph P S) : IsValidMultigraph (activeVertices S) S := by
  rw [isValidMultigraph_iff]
  exact ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (activeVertices_subset hv)),
    fun s hs ↦ ⟨hv.not_isDiag hs, fun p hp ↦ mem_activeVertices_of_mem hs hp⟩⟩

/-- `activeVertices S` has cardinality at most `2 * S.card`. -/
theorem card_activeVertices_le (S : Multiset (Sym2 Point)) :
    (activeVertices S).card ≤ 2 * S.card := by
  classical
  have hle2 : ∀ s : Sym2 Point, s.toFinset.card ≤ 2 := fun s ↦ by
    induction s using Sym2.ind with | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    exact Finset.card_le_two
  calc (activeVertices S).card
      ≤ ∑ s ∈ S.toFinset, s.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S.toFinset, 2 := Finset.sum_le_sum (fun s _ ↦ hle2 s)
    _ = S.toFinset.card * 2 := by simp
    _ ≤ S.card * 2 := Nat.mul_le_mul_right 2 (Multiset.toFinset_card_le S)
    _ = 2 * S.card := by ring

/-! ### Convex Depth Potential and Theorem 2.1 (`thm:convexI`) -/

/-- Absolute difference `|a - b|` on natural numbers. -/
private def natGap (a b : ℕ) : ℕ := (a - b) + (b - a)

private theorem natGap_comm (a b : ℕ) : natGap a b = natGap b a := by
  dsimp [natGap]; omega

private theorem natGap_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natGap a b = b - a := by
  dsimp [natGap]; omega

private theorem natGap_eq_sub_of_ge {a b : ℕ} (h : b ≤ a) : natGap a b = a - b := by
  dsimp [natGap]; omega

/-- Index-gap depth `δ(s)` of a segment `s` relative to an enumeration `e : Fin m → Point` of `C`,
returning `1` if either endpoint is outside the range of `e`. -/
noncomputable def chordDepth {m : ℕ} (e : Fin m → Point) (s : Sym2 Point) : ℕ := by
  classical
  exact Sym2.lift ⟨fun a b ↦
    if h : (∃ i : Fin m, e i = a) ∧ (∃ j : Fin m, e j = b) then
      let i := h.1.choose
      let j := h.2.choose
      if i.val = j.val then 1 else natGap i.val j.val
    else 1,
    fun a b ↦ by
      by_cases ha : ∃ i : Fin m, e i = a <;> by_cases hb : ∃ j : Fin m, e j = b
      · simp only [ha, hb, and_self, ↓reduceDIte]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · exact natGap_comm _ _
      · simp only [ha, hb, and_false, false_and, ↓reduceDIte]
      · simp only [ha, hb, and_false, false_and, ↓reduceDIte]
      · simp only [ha, hb, and_self, ↓reduceDIte]⟩ s

private theorem chordDepth_mk_of_inj {m : ℕ} {e : Fin m → Point} (hinj : Function.Injective e)
    {i j : Fin m} (hij : i ≠ j) :
    chordDepth e s(e i, e j) = natGap i.val j.val := by
  classical
  have hi : ∃ k : Fin m, e k = e i := ⟨i, rfl⟩
  have hj : ∃ k : Fin m, e k = e j := ⟨j, rfl⟩
  have h1 : hi.choose = i := hinj hi.choose_spec
  have h2 : hj.choose = j := hinj hj.choose_spec
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  simp only [chordDepth, Sym2.lift_mk, hi, hj, and_self, ↓reduceDIte, h1, h2, hne, ↓reduceIte]

private theorem one_le_chordDepth {m : ℕ} (e : Fin m → Point) (s : Sym2 Point) :
    1 ≤ chordDepth e s := by
  classical
  induction s using Sym2.ind with | _ a b =>
  simp only [chordDepth, Sym2.lift_mk]
  split_ifs with h1 h2
  · exact le_rfl
  · dsimp [natGap]; omega
  · exact le_rfl

private theorem chordDepth_le {m : ℕ} (e : Fin m → Point) (s : Sym2 Point) :
    chordDepth e s ≤ max 1 m := by
  classical
  induction s using Sym2.ind with | _ a b =>
  simp only [chordDepth, Sym2.lift_mk]
  split_ifs with h1 h2
  · exact le_max_left _ _
  · have hi := h1.1.choose.isLt
    have hj := h1.2.choose.isLt
    have : natGap h1.1.choose.val h1.2.choose.val ≤ m := by dsimp [natGap]; omega
    exact this.trans (le_max_right _ _)
  · exact le_max_left _ _

/-- Multiplicative depth potential `φ(S) = ∏_{s ∈ S} δ(s)` from Section 2.1. -/
private noncomputable def depthProd {m : ℕ} (e : Fin m → Point) (S : Multiset (Sym2 Point)) : ℕ :=
  (S.map (chordDepth e)).prod

private theorem one_le_depthProd {m : ℕ} (e : Fin m → Point) (S : Multiset (Sym2 Point)) :
    1 ≤ depthProd e S := by
  induction S using Multiset.induction_on with
  | empty => simp [depthProd]
  | cons s R ih =>
    simp only [depthProd, Multiset.map_cons, Multiset.prod_cons]
    exact Nat.mul_pos (one_le_chordDepth e s) ih

private theorem depthProd_le_pow {m : ℕ} (e : Fin m → Point) (S : Multiset (Sym2 Point)) :
    depthProd e S ≤ (max 1 m) ^ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [depthProd]
  | cons s R ih =>
    simp only [depthProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Nat.mul_le_mul (chordDepth_le e s) ih

/-- Core step lemma for `depthProd`: for any crossing pair of chords on `C`, one of the two flip
outcomes reduces `depthProd` by at least a factor of `3 / 4`. -/
private theorem exists_flip_depthProd_three_fourths {C : Finset Point} {e : Fin C.card → Point}
    (hinj : Function.Injective e) (himg : Finset.univ.image e = C)
    (hccw : ∀ i j k : Fin C.card, i < j → j < k → 0 < orient (e i) (e j) (e k))
    {s₁ s₂ : Sym2 Point} (hcr : SegCross s₁ s₂)
    (hs₁C : ∀ p ∈ s₁, p ∈ C) (hs₂C : ∀ p ∈ s₂, p ∈ C) (R : Multiset (Sym2 Point)) :
    ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
      4 * depthProd e (t₁ ::ₘ t₂ ::ₘ R) ≤ 3 * depthProd e (s₁ ::ₘ s₂ ::ₘ R) := by
  induction s₁ using Sym2.ind with | _ p₁ p₂ =>
  induction s₂ using Sym2.ind with | _ q₁ q₂ =>
  have mem_idx : ∀ p ∈ C, ∃ i : Fin C.card, e i = p := fun p hp ↦ by
    rw [← himg, Finset.mem_image] at hp
    obtain ⟨i, _, hi⟩ := hp
    exact ⟨i, hi⟩
  obtain ⟨i₁, rfl⟩ := mem_idx p₁ (hs₁C p₁ (by simp))
  obtain ⟨i₂, rfl⟩ := mem_idx p₂ (hs₁C p₂ (by simp))
  obtain ⟨j₁, rfl⟩ := mem_idx q₁ (hs₂C q₁ (by simp))
  obtain ⟨j₂, rfl⟩ := mem_idx q₂ (hs₂C q₂ (by simp))
  -- WLOG `i₁ < i₂` and `j₁ < j₂`.
  have hi_ne : i₁ ≠ i₂ := fun h ↦ by
    subst h; exact hcr.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
  have hj_ne : j₁ ≠ j₂ := fun h ↦ by
    subst h; exact hcr.not_isDiag_right (Sym2.mk_isDiag_iff.mpr rfl)
  suffices hord : ∀ {a b c d : Fin C.card}, a < b → c < d →
      SegCross s(e a, e b) s(e c, e d) →
      ∃ t₁ t₂, IsFlipOutcome s(e a, e b) s(e c, e d) t₁ t₂ ∧
        4 * depthProd e (t₁ ::ₘ t₂ ::ₘ R) ≤
          3 * depthProd e (s(e a, e b) ::ₘ s(e c, e d) ::ₘ R) by
    rcases lt_or_gt_of_ne hi_ne with hi | hi <;> rcases lt_or_gt_of_ne hj_ne with hj | hj
    · exact hord hi hj hcr
    · rw [Sym2.eq_swap (a := e j₁) (b := e j₂)] at hcr ⊢
      exact hord hi hj hcr
    · rw [Sym2.eq_swap (a := e i₁) (b := e i₂)] at hcr ⊢
      exact hord hi hj hcr
    · rw [Sym2.eq_swap (a := e i₁) (b := e i₂), Sym2.eq_swap (a := e j₁) (b := e j₂)] at hcr ⊢
      exact hord hi hj hcr
  intro a b c d hab hcd hcr'
  have hcross_ord := (segCross_convex_iff hccw hab hcd).mp hcr'
  -- Helper when `x < z < y < w` for crossing `s(e x, e y)` and `s(e z, e w)`.
  have hcanon : ∀ {x y z w : Fin C.card}, x < z → z < y → y < w →
      SegCross s(e x, e y) s(e z, e w) →
      ∃ t₁ t₂, IsFlipOutcome s(e x, e y) s(e z, e w) t₁ t₂ ∧
        4 * depthProd e (t₁ ::ₘ t₂ ::ₘ R) ≤
          3 * depthProd e (s(e x, e y) ::ₘ s(e z, e w) ::ₘ R) := by
    intro x y z w hxz hzy hyw hcr''
    have hxy : x < y := hxz.trans hzy
    have hzw : z < w := hzy.trans hyw
    have hxw : x < w := hxy.trans hyw
    have hdist_xy : chordDepth e s(e x, e y) = y.val - x.val := by
      rw [chordDepth_mk_of_inj hinj hxy.ne, natGap_eq_sub_of_le hxy.le]
    have hdist_zw : chordDepth e s(e z, e w) = w.val - z.val := by
      rw [chordDepth_mk_of_inj hinj hzw.ne, natGap_eq_sub_of_le hzw.le]
    have hdist_xz : chordDepth e s(e x, e z) = z.val - x.val := by
      rw [chordDepth_mk_of_inj hinj hxz.ne, natGap_eq_sub_of_le hxz.le]
    have hdist_yw : chordDepth e s(e y, e w) = w.val - y.val := by
      rw [chordDepth_mk_of_inj hinj hyw.ne, natGap_eq_sub_of_le hyw.le]
    have hdist_xw : chordDepth e s(e x, e w) = w.val - x.val := by
      rw [chordDepth_mk_of_inj hinj hxw.ne, natGap_eq_sub_of_le hxw.le]
    have hdist_yz : chordDepth e s(e y, e z) = y.val - z.val := by
      rw [chordDepth_mk_of_inj hinj hzy.ne', natGap_eq_sub_of_ge hzy.le]
    rcases convex_depth_three_fourths hxz hzy hyw with h1 | h2
    · refine ⟨s(e x, e z), s(e y, e w), isFlipOutcome_left hcr'', ?_⟩
      simp only [depthProd, Multiset.map_cons, Multiset.prod_cons,
        hdist_xz, hdist_yw, hdist_xy, hdist_zw]
      calc 4 * ((z.val - x.val) * ((w.val - y.val) * (R.map (chordDepth e)).prod))
          = (4 * ((z.val - x.val) * (w.val - y.val))) * (R.map (chordDepth e)).prod := by ring
        _ ≤ (3 * ((y.val - x.val) * (w.val - z.val))) * (R.map (chordDepth e)).prod :=
            Nat.mul_le_mul_right _ h1
        _ = 3 * ((y.val - x.val) * ((w.val - z.val) * (R.map (chordDepth e)).prod)) := by ring
    · refine ⟨s(e x, e w), s(e y, e z), isFlipOutcome_right hcr'', ?_⟩
      simp only [depthProd, Multiset.map_cons, Multiset.prod_cons,
        hdist_xw, hdist_yz, hdist_xy, hdist_zw]
      calc 4 * ((w.val - x.val) * ((y.val - z.val) * (R.map (chordDepth e)).prod))
          = (4 * ((w.val - x.val) * (y.val - z.val))) * (R.map (chordDepth e)).prod := by ring
        _ ≤ (3 * ((y.val - x.val) * (w.val - z.val))) * (R.map (chordDepth e)).prod :=
            Nat.mul_le_mul_right _ h2
        _ = 3 * ((y.val - x.val) * ((w.val - z.val) * (R.map (chordDepth e)).prod)) := by ring
  rcases hcross_ord with ⟨hac, hcb, hbd⟩ | ⟨hca, had, hdb⟩
  · exact hcanon hac hcb hbd hcr'
  · obtain ⟨t₁, t₂, hf, hle⟩ := hcanon hca had hdb hcr'.symm
    refine ⟨t₁, t₂, hf.symm_in, ?_⟩
    simpa [depthProd, Multiset.map_cons, Multiset.prod_cons, mul_left_comm] using hle

/-- **Theorem 2.1 (`thm:convexI`)**: Every multigraph `(C, S)` with `C` in convex position has an
untangle sequence of length `O(n log |C|)` using only insertion choice, explicitly at most
`3 * S.card * (Nat.log 2 (max 1 C.card) + 1)` flips. -/
theorem thm_convexI {C : Finset Point} {S : Multiset (Sym2 Point)}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hv : IsValidMultigraph C S) :
    UntangleI S (3 * (S.card * (Nat.log 2 (max 1 C.card) + 1))) := by
  by_cases h0 : S.card = 0
  · have hS0 : S = 0 := Multiset.card_eq_zero.mp h0
    subst hS0
    exact ReachableI.done crossingFree_zero
  obtain ⟨e, hinj, himg, hccw⟩ := exists_convex_ccw_order hconv hv.generalPosition
  have hlt_pow : max 1 C.card < 2 ^ (Nat.log 2 (max 1 C.card) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (max 1 C.card)
  have hφ_lt : depthProd e S < 2 ^ (S.card * (Nat.log 2 (max 1 C.card) + 1)) := by
    calc depthProd e S
        ≤ (max 1 C.card) ^ S.card := depthProd_le_pow e S
      _ < (2 ^ (Nat.log 2 (max 1 C.card) + 1)) ^ S.card :=
          Nat.pow_lt_pow_left hlt_pow h0
      _ = 2 ^ (S.card * (Nat.log 2 (max 1 C.card) + 1)) := by rw [← pow_mul, mul_comm]
  exact untangleI_of_three_fourths_pow_two
    (fun W ↦ IsValidMultigraph C W) (depthProd e)
    (fun W _ ↦ one_le_depthProd e W)
    (fun W R s₁ s₂ hW hEq hcr ↦ by
      rw [hEq] at hW
      obtain ⟨t₁, t₂, hf, hdec⟩ := exists_flip_depthProd_three_fourths hinj himg hccw hcr
        (fun p hp ↦ hW.mem_endpoints (by simp) hp)
        (fun p hp ↦ hW.mem_endpoints (by simp) hp) R
      exact ⟨t₁, t₂, hf, hf.validMultigraph hW, by rwa [hEq]⟩)
    hv hφ_lt

/-- **Theorem 2.1 (`thm:convexI`, `O(n log n)` form)**: Restricting to the active endpoints of `S`
gives an insertion-choice untangle sequence of length at most
`3 * S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)`. -/
theorem thm_convexI_nlogn {C : Finset Point} {S : Multiset (Sym2 Point)}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hv : IsValidMultigraph C S) :
    UntangleI S (3 * (S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1))) := by
  have hconv_act : EuclideanGeometry.IsInConvexPosition (activeVertices S) :=
    hconv.subset (activeVertices_subset hv)
  have hv_act : IsValidMultigraph (activeVertices S) S := hv.on_activeVertices
  have h1 := thm_convexI hconv_act hv_act
  have hcard : max 1 (activeVertices S).card ≤ max 1 (2 * S.card) :=
    max_le_max_left 1 (card_activeVertices_le S)
  exact h1.mono_budget (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left S.card
    (Nat.add_le_add_right (Nat.log_mono_right hcard) 1)))

/-! ### Parallel-Line Vertical Ordering and Theorem 2.2 (`thm:separatedI`) -/

/-- A point set `P = C ∪ T₁ ∪ T₂` is separated by two horizontal lines `y = y₁` and `y = y₂`
(`y₂ < y₁`) if every point of `T₁` has `p 1 > y₁`, every point of `C` has `y₂ < p 1 < y₁`, and
every point of `T₂` has `p 1 < y₂`. -/
def HorizontallySeparated (T₁ C T₂ : Finset Point) : Prop :=
  ∃ y₁ y₂ : ℝ, y₂ < y₁ ∧
    (∀ p ∈ T₁, y₁ < p 1) ∧
    (∀ p ∈ C, y₂ < p 1 ∧ p 1 < y₁) ∧
    (∀ p ∈ T₂, p 1 < y₂)

/-- Characterization of `HorizontallySeparated`. -/
theorem horizontallySeparated_iff {T₁ C T₂ : Finset Point} :
    HorizontallySeparated T₁ C T₂ ↔
      ∃ y₁ y₂ : ℝ, y₂ < y₁ ∧
        (∀ p ∈ T₁, y₁ < p 1) ∧
        (∀ p ∈ C, y₂ < p 1 ∧ p 1 < y₁) ∧
        (∀ p ∈ T₂, p 1 < y₂) :=
  Iff.rfl

/-- Strict top-to-bottom lexicographic ordering on `ℝ²`: larger `y`-coordinate comes first,
breaking ties by smaller `x`-coordinate. -/
def vertLT (p q : Point) : Prop :=
  q 1 < p 1 ∨ (p 1 = q 1 ∧ p 0 < q 0)

theorem vertLT_trans {p q r : Point} (h1 : vertLT p q) (h2 : vertLT q r) :
    vertLT p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, h1b.trans h2b⟩

theorem vertLT_trich {p q : Point} (hne : p ≠ q) : vertLT p q ∨ vertLT q p := by
  rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
    · exact Or.inl (Or.inr ⟨h1, h0⟩)
    · exfalso; apply hne; ext i; fin_cases i <;> [exact h0; exact h1]
    · exact Or.inr (Or.inr ⟨h1.symm, h0⟩)
  · exact Or.inl (Or.inl h1)

theorem vertLT_irrefl (p : Point) : ¬ vertLT p p := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- Key geometric lemma for vertical ordering: in affine general position, if
`p_a < p_b < p_c < p_d` in top-to-bottom order `vertLT`, then `s(p_a, p_b)` and `s(p_c, p_d)`
never cross. -/
theorem not_segCross_of_vertLT {P : Set Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition P)
    {a b c d : Point} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : vertLT a b) (hbc : vertLT b c) (hcd : vertLT c d) :
    ¬ SegCross s(a, b) s(c, d) := by
  have hle_ab : b 1 ≤ a 1 := by rcases hab with h | ⟨h, _⟩ <;> linarith
  have hle_bc : c 1 ≤ b 1 := by rcases hbc with h | ⟨h, _⟩ <;> linarith
  have hle_cd : d 1 ≤ c 1 := by rcases hcd with h | ⟨h, _⟩ <;> linarith
  have hnot3y : ∀ p q r : Point, p ∈ P → q ∈ P → r ∈ P → p ≠ q → p ≠ r → q ≠ r →
      ¬ (p 1 = q 1 ∧ q 1 = r 1) := by
    intro p q r hp hq hr hpq hpr hqr ⟨h1, h2⟩
    have hor : orient p q r = 0 := by rw [orient_eq, h1, h2]; ring
    exact orient_ne_zero_of_inAffineGeneralPosition hgen hp hq hr hpq hpr hqr hor
  have hne_ab : a ≠ b := fun h ↦ vertLT_irrefl a (h ▸ hab)
  have hne_bc : b ≠ c := fun h ↦ vertLT_irrefl b (h ▸ hbc)
  have hne_cd : c ≠ d := fun h ↦ vertLT_irrefl c (h ▸ hcd)
  have hne_ac : a ≠ c := fun h ↦ by
    have hac : vertLT a c := vertLT_trans hab hbc
    rw [h] at hac; exact vertLT_irrefl c hac
  have hne_bd : b ≠ d := fun h ↦ by
    have hbd : vertLT b d := vertLT_trans hbc hcd
    rw [h] at hbd; exact vertLT_irrefl d hbd
  have hv_cd : IsValidMultigraph ({c, d} : Finset Point) {s(c, d)} := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen.subset (fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption), fun s hs ↦ ?_⟩
    rw [Multiset.mem_singleton] at hs; subst hs
    exact ⟨Sym2.mk_isDiag_iff.not.mpr hne_cd, fun x hx ↦ by
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp⟩
  have hv_ab : IsValidMultigraph ({a, b} : Finset Point) {s(a, b)} := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen.subset (fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption), fun s hs ↦ ?_⟩
    rw [Multiset.mem_singleton] at hs; subst hs
    exact ⟨Sym2.mk_isDiag_iff.not.mpr hne_ab, fun x hx ↦ by
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp⟩
  rcases hbc with hbc_gt | ⟨hbc_eq, hbc_x⟩
  · -- Strict horizontal line `y = (b 1 + c 1) / 2` separates `{a, b}` from `{c, d}`!
    let v : Point := WithLp.toLp 2 ![0, 1]
    have hv : v ≠ 0 := fun h0 ↦ by
      have h1 : v 1 = 0 := by rw [h0]; rfl
      simp [v] at h1
    have hind := indepSubsets_of_line hv ((b 1 + c 1) / 2) (P₁ := {c, d}) (P₂ := {a, b})
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        have hval : inner ℝ v p = p 1 := by
          simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        rw [hval]; rcases hp with rfl | rfl <;> linarith)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        have hval : inner ℝ v p = p 1 := by
          simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        rw [hval]; rcases hp with rfl | rfl <;> linarith)
    exact fun hcr ↦ hind.not_segCross hv_cd hv_ab (by simp) (by simp) hcr.symm
  · -- `b 1 = c 1` and `b 0 < c 0`: by general position, `a 1 > b 1` AND `c 1 > d 1`!
    have ha_gt : b 1 < a 1 := by
      rcases hab with h | ⟨heq, _⟩
      · exact h
      · exact absurd ⟨heq, hbc_eq⟩ (hnot3y a b c ha hb hc hne_ab hne_ac hne_bc)
    have hd_lt : d 1 < c 1 := by
      rcases hcd with h | ⟨heq, _⟩
      · exact h
      · exact absurd ⟨hbc_eq, heq⟩ (hnot3y b c d hb hc hd hne_bc hne_bd hne_cd)
    -- Slightly tilted line through `mid = ((b 0 + c 0)/2, b 1)` with normal `v = (-ε, 1)`.
    set xmid := (b 0 + c 0) / 2
    set M := max (|a 0 - xmid|) (|d 0 - xmid|) + 1
    have hM : 0 < M := by positivity
    set ε := min ((a 1 - b 1) / (2 * M)) ((c 1 - d 1) / (2 * M))
    have hε : 0 < ε := lt_min (div_pos (by linarith) (by linarith))
      (div_pos (by linarith) (by linarith))
    have hεa : ε * |a 0 - xmid| < a 1 - b 1 := by
      have h1 : ε ≤ (a 1 - b 1) / (2 * M) := min_le_left _ _
      have h2 : |a 0 - xmid| < M := by
        have := le_max_left (|a 0 - xmid|) (|d 0 - xmid|); linarith
      have h3 : ε * M ≤ (a 1 - b 1) / 2 := by
        calc ε * M ≤ ((a 1 - b 1) / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM.le
          _ = (a 1 - b 1) / 2 := by field_simp [hM.ne']
      nlinarith
    have hεd : ε * |d 0 - xmid| < c 1 - d 1 := by
      have h1 : ε ≤ (c 1 - d 1) / (2 * M) := min_le_right _ _
      have h2 : |d 0 - xmid| < M := by
        have := le_max_right (|a 0 - xmid|) (|d 0 - xmid|); linarith
      have h3 : ε * M ≤ (c 1 - d 1) / 2 := by
        calc ε * M ≤ ((c 1 - d 1) / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM.le
          _ = (c 1 - d 1) / 2 := by field_simp [hM.ne']
      nlinarith
    let v : Point := WithLp.toLp 2 ![-ε, 1]
    have hv : v ≠ 0 := fun h0 ↦ by
      have h1 : v 1 = 0 := by rw [h0]; rfl
      simp [v] at h1
    set θ := -ε * xmid + b 1
    have hval : ∀ p : Point, inner ℝ v p = -ε * p 0 + p 1 := fun p ↦ by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    have hind := indepSubsets_of_line hv θ (P₁ := {c, d}) (P₂ := {a, b})
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [hval]
        rcases hp with rfl | rfl
        · dsimp [xmid, θ]; nlinarith
        · have hdx : -ε * (p 0 - xmid) ≤ ε * |p 0 - xmid| := by
            have := neg_le_abs (p 0 - xmid); nlinarith
          dsimp [θ]; linarith)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [hval]
        rcases hp with rfl | rfl
        · have hax : -ε * (p 0 - xmid) ≥ -(ε * |p 0 - xmid|) := by
            have := le_abs_self (p 0 - xmid); nlinarith
          dsimp [θ]; linarith
        · dsimp [xmid, θ]; nlinarith)
    exact fun hcr ↦ hind.not_segCross hv_cd hv_ab (by simp) (by simp) hcr.symm

/-- Segment index span `η(s) = |i - j|` relative to an enumeration `p : Fin m → Point` of `P`. -/
noncomputable def vertSpan {m : ℕ} (p : Fin m → Point) (s : Sym2 Point) : ℕ := by
  classical
  exact Sym2.lift ⟨fun a b ↦
    if h : (∃ i : Fin m, p i = a) ∧ (∃ j : Fin m, p j = b) then
      natGap h.1.choose.val h.2.choose.val
    else 0,
    fun a b ↦ by
      by_cases ha : ∃ i : Fin m, p i = a <;> by_cases hb : ∃ j : Fin m, p j = b
      · simp only [ha, hb, and_self, ↓reduceDIte, natGap_comm]
      · simp only [ha, hb, and_false, false_and, ↓reduceDIte]
      · simp only [ha, hb, and_false, false_and, ↓reduceDIte]
      · simp only [ha, hb, and_self, ↓reduceDIte]⟩ s

private theorem vertSpan_mk_of_inj {m : ℕ} {p : Fin m → Point} (hinj : Function.Injective p)
    (i j : Fin m) : vertSpan p s(p i, p j) = natGap i.val j.val := by
  classical
  have hi : ∃ k : Fin m, p k = p i := ⟨i, rfl⟩
  have hj : ∃ k : Fin m, p k = p j := ⟨j, rfl⟩
  have h1 : hi.choose = i := hinj hi.choose_spec
  have h2 : hj.choose = j := hinj hj.choose_spec
  simp only [vertSpan, Sym2.lift_mk, hi, hj, and_self, ↓reduceDIte, h1, h2]

private theorem vertSpan_le {m : ℕ} (p : Fin m → Point) (s : Sym2 Point) :
    vertSpan p s ≤ m := by
  classical
  induction s using Sym2.ind with | _ a b =>
  simp only [vertSpan, Sym2.lift_mk]
  split_ifs with h
  · have hi := h.1.choose.isLt; have hj := h.2.choose.isLt; dsimp [natGap]; omega
  · omega

/-- Sum `η_T(S)` of `vertSpan` over all `T`-segments in `S`. -/
noncomputable def etaT {m : ℕ} (p : Fin m → Point) (T : Finset Point)
    (S : Multiset (Sym2 Point)) : ℕ := by
  classical
  exact ((S.filter (fun s ↦ ∃ q ∈ T, q ∈ s)).map (vertSpan p)).sum

theorem etaT_cons {m : ℕ} (p : Fin m → Point) (T : Finset Point)
    (s : Sym2 Point) (R : Multiset (Sym2 Point)) [Decidable (∃ q ∈ T, q ∈ s)] :
    etaT p T (s ::ₘ R) = (if ∃ q ∈ T, q ∈ s then vertSpan p s else 0) + etaT p T R := by
  classical
  simp only [etaT, Multiset.filter_cons]
  split_ifs with h
  · simp [Multiset.map_cons, Multiset.sum_cons]
  · simp

theorem etaT_le {m : ℕ} (p : Fin m → Point) (T : Finset Point)
    (S : Multiset (Sym2 Point)) :
    etaT p T S ≤ tSegCount T S * m := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp [etaT]
  | cons s R ih =>
    rw [etaT_cons, tSegCount_cons, add_mul]
    have hs := vertSpan_le p s
    split_ifs <;> omega

/-- Pure index inequality for `T`-flips in horizontally separated point sets (`T₁ < C < T₂`).
If `K ⊆ {a, b, c, d}` (`a < b < c < d`) is a nonempty union of a prefix and a suffix of
`{a, b, c, d}`, then replacing `{a c, b d}` or `{a d, b c}` by `{a b, c d}` strictly decreases
the sum of `|x - y|` over segments touching `K`. -/
private theorem etaT_step_lt {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {pa pb pc pd : Bool}
    (hpref_suf : (pb → pa ∨ (pc ∧ pd)) ∧ (pc → pd ∨ (pa ∧ pb)))
    (hnonempty : pa ∨ pb ∨ pc ∨ pd) :
    ((if pa || pb then b - a else 0) + (if pc || pd then d - c else 0)) + 1 ≤
      (if pa || pc then c - a else 0) + (if pb || pd then d - b else 0) ∧
    ((if pa || pb then b - a else 0) + (if pc || pd then d - c else 0)) + 1 ≤
      (if pa || pd then d - a else 0) + (if pb || pc then c - b else 0) := by
  cases pa <;> cases pb <;> cases pc <;> cases pd <;> simp_all <;> omega

/-- Product of `chordDepth` restricted to `CC`-segments in `S`. -/
noncomputable def depthProdCC {m : ℕ} (e : Fin m → Point) (C : Finset Point)
    (S : Multiset (Sym2 Point)) : ℕ := by
  classical
  exact ((S.filter (fun s ↦ ∀ p ∈ s, p ∈ C)).map (chordDepth e)).prod

private theorem depthProdCC_cons {m : ℕ} (e : Fin m → Point) (C : Finset Point)
    (s : Sym2 Point) (R : Multiset (Sym2 Point)) [Decidable (∀ p ∈ s, p ∈ C)] :
    depthProdCC e C (s ::ₘ R) =
      (if ∀ p ∈ s, p ∈ C then chordDepth e s else 1) * depthProdCC e C R := by
  classical
  simp only [depthProdCC, Multiset.filter_cons]
  split_ifs <;> simp

private theorem one_le_depthProdCC {m : ℕ} (e : Fin m → Point) (C : Finset Point)
    (S : Multiset (Sym2 Point)) : 1 ≤ depthProdCC e C S := by
  classical
  unfold depthProdCC
  set F := S.filter (fun s ↦ ∀ p ∈ s, p ∈ C)
  clear_value F
  induction F using Multiset.induction_on with
  | empty => simp
  | cons s R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact Nat.mul_pos (one_le_chordDepth e s) ih

private theorem depthProdCC_le_pow {m : ℕ} (e : Fin m → Point) (C : Finset Point)
    (S : Multiset (Sym2 Point)) : depthProdCC e C S ≤ (max 1 m) ^ S.card := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp [depthProdCC]
  | cons s R ih =>
    rw [depthProdCC_cons, Multiset.card_cons, pow_succ']
    split_ifs
    · exact Nat.mul_le_mul (chordDepth_le e s) ih
    · exact Nat.mul_le_mul (le_max_left 1 m) ih

/-- Existence of a top-to-bottom enumeration of `P` under `vertLT`. -/
theorem exists_vert_order (P : Finset Point) :
    ∃ p : Fin P.card → Point,
      Function.Injective p ∧ Finset.univ.image p = P ∧
      ∀ i j : Fin P.card, i < j → vertLT (p i) (p j) := by
  classical
  -- Induct on `n = P.card` by peeling off the `vertLT`-minimum (topmost point).
  suffices ∀ n (Q : Finset Point), Q.card = n →
      ∃ p : Fin n → Point, Function.Injective p ∧ Finset.univ.image p = Q ∧
        ∀ i j : Fin n, i < j → vertLT (p i) (p j) from
    this P.card P rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [Finset.card_eq_zero.mp hQ]
    exact ⟨Fin.elim0, fun i _ _ ↦ i.elim0, by simp [Finset.univ_eq_empty],
      fun i _ _ ↦ i.elim0⟩
  | succ n ih =>
    intro Q hQ
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    have hex_min : ∃ m ∈ Q, ∀ x ∈ Q, x ≠ m → vertLT m x := by
      clear hQ
      induction Q using Finset.induction_on with
      | empty => exact absurd hne Finset.not_nonempty_empty
      | insert a Q' ha ihQ =>
        rcases Q'.eq_empty_or_nonempty with rfl | hQ'
        · exact ⟨a, by simp, fun x hx hxa ↦ absurd (Finset.mem_singleton.mp hx) hxa⟩
        · obtain ⟨m, hm, hmin⟩ := ihQ hQ'
          have ham_ne : a ≠ m := fun h ↦ ha (h ▸ hm)
          rcases vertLT_trich ham_ne with ham | hma
          · refine ⟨a, by simp, fun x hx hxa ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact absurd rfl hxa
            · by_cases hxm : x = m
              · exact hxm ▸ ham
              · exact vertLT_trans ham (hmin x hx' hxm)
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hma
            · exact hmin x hx' hxm
    obtain ⟨m, hmQ, hmin⟩ := hex_min
    let Q' := Q.erase m
    have hQ'card : Q'.card = n := by rw [Finset.card_erase_of_mem hmQ, hQ]; omega
    obtain ⟨p', hp'inj, hp'img, hp'ord⟩ := ih Q' hQ'card
    have hp'_mem : ∀ j : Fin n, p' j ∈ Q' := fun j ↦ by
      rw [← hp'img]; exact Finset.mem_image_of_mem p' (Finset.mem_univ j)
    let p : Fin (n + 1) → Point := Fin.cons (α := fun _ ↦ Point) m p'
    refine ⟨p, ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [p, Fin.cons_zero, Fin.cons_succ] at hij
          have hm : m ∈ Q.erase m := by have := hp'_mem j; rwa [← hij] at this
          exact absurd hm (Finset.notMem_erase m Q)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [p, Fin.cons_zero, Fin.cons_succ] at hij
          have hm : m ∈ Q.erase m := by have := hp'_mem i; rwa [hij] at this
          exact absurd hm (Finset.notMem_erase m Q)
        | succ j =>
          simp only [p, Fin.cons_succ] at hij
          exact congrArg Fin.succ (hp'inj hij)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact hmQ
        | succ j => exact Finset.mem_of_mem_erase (hp'_mem j)
      · intro hx
        by_cases hxm : x = m
        · exact ⟨0, hxm.symm⟩
        · have hx' : x ∈ Q' := Finset.mem_erase.mpr ⟨hxm, hx⟩
          rw [← hp'img, Finset.mem_image] at hx'
          obtain ⟨j, _, rfl⟩ := hx'
          exact ⟨j.succ, rfl⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j =>
          simp only [p, Fin.cons_zero, Fin.cons_succ]
          exact hmin (p' j) (Finset.mem_of_mem_erase (hp'_mem j))
            (Finset.ne_of_mem_erase (hp'_mem j))
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simp only [p, Fin.cons_succ]
          exact hp'ord i j (Fin.succ_lt_succ_iff.mp hij)

/-- Single `T`-flip step lemma for Theorem 2.2 (`thm:separatedI`) and Theorem 4.1
(`thm:separatedRI`): whenever two crossing segments in a horizontally separated multigraph involve
at least one endpoint in `T = T₁ ∪ T₂`, the top-to-bottom insertion choice `{p_a p_b, p_c p_d}`
(`a < b < c < d`) strictly decreases `etaT` by at least `1` and increases `depthProdCC` by at most
a factor of `max 1 C.card`. -/
theorem exists_flip_etaT_lt {T₁ C T₂ : Finset Point} {P : Finset Point}
    (hP : P = C ∪ T₁ ∪ T₂) (hsep : HorizontallySeparated T₁ C T₂)
    {p : Fin P.card → Point} (hpinj : Function.Injective p) (hpimg : Finset.univ.image p = P)
    (hpord : ∀ i j : Fin P.card, i < j → vertLT (p i) (p j))
    {S R : Multiset (Sym2 Point)} {s₁ s₂ : Sym2 Point}
    (hv : IsValidMultigraph P S) (hEq : S = s₁ ::ₘ s₂ ::ₘ R) (hcr : SegCross s₁ s₂)
    (hTtouch : (∃ q ∈ T₁ ∪ T₂, q ∈ s₁) ∨ (∃ q ∈ T₁ ∪ T₂, q ∈ s₂)) :
    ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
      etaT p (T₁ ∪ T₂) (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤ etaT p (T₁ ∪ T₂) S ∧
      (∀ (e : Fin C.card → Point),
        depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R) ≤ max 1 C.card * depthProdCC e C S) := by
  classical
  obtain ⟨yHi, yLo, _, hT₁y, hCy, hT₂y⟩ := hsep
  -- `C`, `T₁`, `T₂` are pairwise disjoint by strict y-separation.
  have hdisj_CT : Disjoint C (T₁ ∪ T₂) := by
    rw [Finset.disjoint_left]
    intro x hxC hxT
    have hcx := hCy x hxC
    rcases Finset.mem_union.mp hxT with h1 | h2
    · linarith [hT₁y x h1]
    · linarith [hT₂y x h2]
  have hmem_idx : ∀ x ∈ P, ∃ i : Fin P.card, p i = x := fun x hx ↦ by
    rw [← hpimg, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨i, hi⟩
  -- Unpack the 4 distinct endpoints of `s₁` and `s₂`.
  induction s₁ using Sym2.ind with | _ u₁ u₂ =>
  induction s₂ using Sym2.ind with | _ v₁ v₂ =>
  rw [hEq] at hv
  obtain ⟨iu₁, hu₁⟩ := hmem_idx u₁ (hv.mem_endpoints (s := s(u₁, u₂)) (by simp) (by simp))
  obtain ⟨iu₂, hu₂⟩ := hmem_idx u₂ (hv.mem_endpoints (s := s(u₁, u₂)) (by simp) (by simp))
  obtain ⟨iv₁, hv₁⟩ := hmem_idx v₁ (hv.mem_endpoints (s := s(v₁, v₂)) (by simp) (by simp))
  obtain ⟨iv₂, hv₂⟩ := hmem_idx v₂ (hv.mem_endpoints (s := s(v₁, v₂)) (by simp) (by simp))
  subst hu₁; subst hu₂; subst hv₁; subst hv₂
  -- Helper assuming `iu₁ < iu₂`, `iv₁ < iv₂`, and `iu₁ < iv₁` (only 3 orderings!).
  suffices hcanon : ∀ {x₁ x₂ y₁ y₂ : Fin P.card}, x₁ < x₂ → y₁ < y₂ → x₁ < y₁ →
      SegCross s(p x₁, p x₂) s(p y₁, p y₂) →
      ((∃ q ∈ T₁ ∪ T₂, q ∈ s(p x₁, p x₂)) ∨ (∃ q ∈ T₁ ∪ T₂, q ∈ s(p y₁, p y₂))) →
      ∃ t₁ t₂, IsFlipOutcome s(p x₁, p x₂) s(p y₁, p y₂) t₁ t₂ ∧
        etaT p (T₁ ∪ T₂) (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤
          etaT p (T₁ ∪ T₂) (s(p x₁, p x₂) ::ₘ s(p y₁, p y₂) ::ₘ R) ∧
        (∀ (e : Fin C.card → Point),
          depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R) ≤
            max 1 C.card * depthProdCC e C (s(p x₁, p x₂) ::ₘ s(p y₁, p y₂) ::ₘ R)) by
    have h12 : iu₁ ≠ iu₂ := fun h ↦
      hcr.not_isDiag_left (Sym2.mk_isDiag_iff.mpr (congrArg p h))
    have h34 : iv₁ ≠ iv₂ := fun h ↦
      hcr.not_isDiag_right (Sym2.mk_isDiag_iff.mpr (congrArg p h))
    have hnorm_pair : ∀ {x₁ x₂ y₁ y₂ : Fin P.card}, x₁ < x₂ → y₁ < y₂ →
        SegCross s(p x₁, p x₂) s(p y₁, p y₂) →
        ((∃ q ∈ T₁ ∪ T₂, q ∈ s(p x₁, p x₂)) ∨ (∃ q ∈ T₁ ∪ T₂, q ∈ s(p y₁, p y₂))) →
        ∃ t₁ t₂, IsFlipOutcome s(p x₁, p x₂) s(p y₁, p y₂) t₁ t₂ ∧
          etaT p (T₁ ∪ T₂) (t₁ ::ₘ t₂ ::ₘ R) + 1 ≤
            etaT p (T₁ ∪ T₂) (s(p x₁, p x₂) ::ₘ s(p y₁, p y₂) ::ₘ R) ∧
          (∀ (e : Fin C.card → Point),
            depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R) ≤
              max 1 C.card * depthProdCC e C (s(p x₁, p x₂) ::ₘ s(p y₁, p y₂) ::ₘ R)) := by
      intro x₁ x₂ y₁ y₂ hx hy hcr' hT'
      have hne : x₁ ≠ y₁ := fun h ↦
        not_segCross_of_shared_endpoint (p := p x₁) (by simp) (by simp [h]) hcr'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcanon hx hy hlt hcr' hT'
      · obtain ⟨t₁, t₂, hf, heta, hdp⟩ := hcanon hy hx hgt hcr'.symm hT'.symm
        refine ⟨t₁, t₂, hf.symm_in, ?_, ?_⟩
        · rwa [Multiset.cons_swap (a := s(p y₁, p y₂)) (b := s(p x₁, p x₂))] at heta
        · intro e
          have h := hdp e
          rwa [Multiset.cons_swap (a := s(p y₁, p y₂)) (b := s(p x₁, p x₂))] at h
    rw [hEq]
    rcases lt_or_gt_of_ne h12 with h1 | h1 <;> rcases lt_or_gt_of_ne h34 with h2 | h2
    · exact hnorm_pair h1 h2 hcr hTtouch
    · rw [Sym2.eq_swap (a := p iv₁) (b := p iv₂)] at hcr hTtouch ⊢
      exact hnorm_pair h1 h2 hcr hTtouch
    · rw [Sym2.eq_swap (a := p iu₁) (b := p iu₂)] at hcr hTtouch ⊢
      exact hnorm_pair h1 h2 hcr hTtouch
    · rw [Sym2.eq_swap (a := p iu₁) (b := p iu₂),
        Sym2.eq_swap (a := p iv₁) (b := p iv₂)] at hcr hTtouch ⊢
      exact hnorm_pair h1 h2 hcr hTtouch
  intro x₁ x₂ y₁ y₂ hx hy hxy hcr' hT'
  have hmemP : ∀ i : Fin P.card, p i ∈ (P : Set Point) := fun i ↦ by
    rw [Finset.mem_coe, ← hpimg]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hne_x2y1 : x₂ ≠ y₁ := fun h ↦
    not_segCross_of_shared_endpoint (p := p x₂) (by simp) (by simp [h]) hcr'
  have hne_x2y2 : x₂ ≠ y₂ := fun h ↦
    not_segCross_of_shared_endpoint (p := p x₂) (by simp) (by simp [h]) hcr'
  -- Ruling out `x₂ < y₁` using `not_segCross_of_vertLT`!
  have hy1_lt_x2 : y₁ < x₂ := by
    rcases lt_or_gt_of_ne hne_x2y1 with hlt | hgt
    · exact absurd hcr' (not_segCross_of_vertLT hv.generalPosition
        (hmemP x₁) (hmemP x₂) (hmemP y₁) (hmemP y₂)
        (hpord x₁ x₂ hx) (hpord x₂ y₁ hlt) (hpord y₁ y₂ hy))
    · exact hgt
  -- Only 2 possible total orderings remain:
  -- (A) `x₁ < y₁ < x₂ < y₂` (output `s(p x₁, p y₁), s(p x₂, p y₂)`),
  -- (B) `x₁ < y₁ < y₂ < x₂` (output `s(p x₁, p y₁), s(p y₂, p x₂)`).
  -- In BOTH cases, `isFlipOutcome_left hcr'` produces `s(p x₁, p y₁)` and `s(p x₂, p y₂)`!
  set T := T₁ ∪ T₂
  have hy_ord : ∀ i j : Fin P.card, i < j → (p j) 1 ≤ (p i) 1 := fun i j hij ↦ by
    rcases hpord i j hij with h | ⟨h, _⟩ <;> linarith
  have hinT₁ : ∀ i j : Fin P.card, i < j → p j ∈ T₁ → p i ∈ T₁ := fun i j hij hj ↦ by
    have hiP : p i ∈ C ∪ T₁ ∪ T₂ := hP ▸ Finset.mem_coe.mp (hmemP i)
    have h1 : yHi < (p i) 1 := lt_of_lt_of_le (hT₁y _ hj) (hy_ord i j hij)
    rcases Finset.mem_union.mp hiP with hCT₁ | h2
    · rcases Finset.mem_union.mp hCT₁ with hC | h1'
      · linarith [(hCy _ hC).2]
      · exact h1'
    · linarith [hT₂y _ h2]
  have hinT₂ : ∀ i j : Fin P.card, i < j → p i ∈ T₂ → p j ∈ T₂ := fun i j hij hi ↦ by
    have hjP : p j ∈ C ∪ T₁ ∪ T₂ := hP ▸ Finset.mem_coe.mp (hmemP j)
    have h2 : (p j) 1 < yLo := lt_of_le_of_lt (hy_ord i j hij) (hT₂y _ hi)
    rcases Finset.mem_union.mp hjP with hCT₁ | h2'
    · rcases Finset.mem_union.mp hCT₁ with hC | h1
      · linarith [(hCy _ hC).1]
      · linarith [hT₁y _ h1]
    · exact h2'
  have htouch_mk : ∀ i j : Fin P.card,
      (∃ q ∈ T, q ∈ s(p i, p j)) ↔ (decide (p i ∈ T) || decide (p j ∈ T)) = true := by
    intro i j
    simp only [Bool.or_eq_true, decide_eq_true_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨q, hqT, rfl | rfl⟩ <;> [exact Or.inl hqT; exact Or.inr hqT]
    · rintro (hi | hj)
      · exact ⟨p i, hi, Or.inl rfl⟩
      · exact ⟨p j, hj, Or.inr rfl⟩
  have hη_lt : ∀ u v : Fin P.card, u < v →
      (if ∃ q ∈ T, q ∈ s(p u, p v) then vertSpan p s(p u, p v) else 0) =
        if decide (p u ∈ T) || decide (p v ∈ T) then v.val - u.val else 0 := by
    intro u v huv
    rw [vertSpan_mk_of_inj hpinj u v, natGap_eq_sub_of_le huv.le]
    simp only [htouch_mk]
  have hη_gt : ∀ u v : Fin P.card, v < u →
      (if ∃ q ∈ T, q ∈ s(p u, p v) then vertSpan p s(p u, p v) else 0) =
        if decide (p v ∈ T) || decide (p u ∈ T) then u.val - v.val else 0 := by
    intro u v hvu
    rw [vertSpan_mk_of_inj hpinj u v, natGap_eq_sub_of_ge hvu.le, Sym2.eq_swap]
    simp only [htouch_mk]
  refine ⟨s(p x₁, p y₁), s(p x₂, p y₂), isFlipOutcome_left hcr', ?_, ?_⟩
  · -- Part 1: `etaT` strictly decreases!
    rw [etaT_cons, etaT_cons, etaT_cons, etaT_cons,
      hη_lt x₁ y₁ hxy, hη_lt x₁ x₂ hx, hη_lt y₁ y₂ hy]
    have hnonempty : decide (p x₁ ∈ T) ∨ decide (p y₁ ∈ T) ∨
        decide (p x₂ ∈ T) ∨ decide (p y₂ ∈ T) := by
      simp only [decide_eq_true_eq]
      rcases hT' with ⟨q, hqT, hqs⟩ | ⟨q, hqT, hqs⟩ <;>
        simp only [Sym2.mem_iff] at hqs <;> rcases hqs with rfl | rfl <;> tauto
    rcases lt_or_gt_of_ne hne_x2y2 with hx2y2 | hy2x2
    · -- Case A: `x₁ < y₁ < x₂ < y₂`
      rw [hη_lt x₂ y₂ hx2y2]
      have hps :
          (decide (p y₁ ∈ T) → decide (p x₁ ∈ T) ∨ (decide (p x₂ ∈ T) ∧ decide (p y₂ ∈ T))) ∧
          (decide (p x₂ ∈ T) → decide (p y₂ ∈ T) ∨ (decide (p x₁ ∈ T) ∧ decide (p y₁ ∈ T))) := by
        simp only [decide_eq_true_eq]
        refine ⟨fun hbT ↦ ?_, fun hcT ↦ ?_⟩
        · rcases Finset.mem_union.mp hbT with hb1 | hb2
          · exact Or.inl (Finset.mem_union_left T₂ (hinT₁ x₁ y₁ hxy hb1))
          · exact Or.inr ⟨Finset.mem_union_right T₁ (hinT₂ y₁ x₂ hy1_lt_x2 hb2),
              Finset.mem_union_right T₁ (hinT₂ y₁ y₂ hy hb2)⟩
        · rcases Finset.mem_union.mp hcT with hc1 | hc2
          · exact Or.inr ⟨Finset.mem_union_left T₂ (hinT₁ x₁ x₂ hx hc1),
              Finset.mem_union_left T₂ (hinT₁ y₁ x₂ hy1_lt_x2 hc1)⟩
          · exact Or.inl (Finset.mem_union_right T₁ (hinT₂ x₂ y₂ hx2y2 hc2))
      have hineq := (etaT_step_lt hxy hy1_lt_x2 hx2y2 hps hnonempty).1
      omega
    · -- Case B: `x₁ < y₁ < y₂ < x₂`
      rw [hη_gt x₂ y₂ hy2x2]
      have hps :
          (decide (p y₁ ∈ T) → decide (p x₁ ∈ T) ∨ (decide (p y₂ ∈ T) ∧ decide (p x₂ ∈ T))) ∧
          (decide (p y₂ ∈ T) → decide (p x₂ ∈ T) ∨ (decide (p x₁ ∈ T) ∧ decide (p y₁ ∈ T))) := by
        simp only [decide_eq_true_eq]
        refine ⟨fun hbT ↦ ?_, fun hcT ↦ ?_⟩
        · rcases Finset.mem_union.mp hbT with hb1 | hb2
          · exact Or.inl (Finset.mem_union_left T₂ (hinT₁ x₁ y₁ hxy hb1))
          · exact Or.inr ⟨Finset.mem_union_right T₁ (hinT₂ y₁ y₂ hy hb2),
              Finset.mem_union_right T₁ (hinT₂ y₁ x₂ hy1_lt_x2 hb2)⟩
        · rcases Finset.mem_union.mp hcT with hc1 | hc2
          · exact Or.inr ⟨Finset.mem_union_left T₂ (hinT₁ x₁ y₂ (hxy.trans hy) hc1),
              Finset.mem_union_left T₂ (hinT₁ y₁ y₂ hy hc1)⟩
          · exact Or.inl (Finset.mem_union_right T₁ (hinT₂ y₂ x₂ hy2x2 hc2))
      have hne' : decide (p x₁ ∈ T) ∨ decide (p y₁ ∈ T) ∨
          decide (p y₂ ∈ T) ∨ decide (p x₂ ∈ T) := by tauto
      have hineq := (etaT_step_lt hxy hy hy2x2 hps hne').2
      have hcomm : (decide (p y₁ ∈ T) || decide (p y₂ ∈ T)) =
          (decide (p y₁ ∈ T) || decide (p y₂ ∈ T)) := rfl
      omega
  · -- Part 2: at most one of `{s(p x₁, p y₁), s(p x₂, p y₂)}` is a `CC`-segment!
    intro e
    have hnot_both_CC : ¬ ((∀ x ∈ s(p x₁, p y₁), x ∈ C) ∧ (∀ x ∈ s(p x₂, p y₂), x ∈ C)) := by
      rintro ⟨h1C, h2C⟩
      have hx1C : p x₁ ∈ C := h1C (p x₁) (by simp)
      have hy1C : p y₁ ∈ C := h1C (p y₁) (by simp)
      have hx2C : p x₂ ∈ C := h2C (p x₂) (by simp)
      have hy2C : p y₂ ∈ C := h2C (p y₂) (by simp)
      rcases hT' with ⟨q, hqT, hqs⟩ | ⟨q, hqT, hqs⟩ <;> simp only [Sym2.mem_iff] at hqs
      · rcases hqs with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_CT hx1C hqT
        · exact Finset.disjoint_left.mp hdisj_CT hx2C hqT
      · rcases hqs with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_CT hy1C hqT
        · exact Finset.disjoint_left.mp hdisj_CT hy2C hqT
    rw [depthProdCC_cons, depthProdCC_cons, depthProdCC_cons, depthProdCC_cons]
    have hge1 : 1 ≤ (if ∀ x ∈ s(p x₁, p x₂), x ∈ C then chordDepth e s(p x₁, p x₂) else 1) *
        (if ∀ x ∈ s(p y₁, p y₂), x ∈ C then chordDepth e s(p y₁, p y₂) else 1) := by
      apply Nat.mul_pos <;> split_ifs
      · exact one_le_chordDepth e _
      · exact Nat.one_pos
      · exact one_le_chordDepth e _
      · exact Nat.one_pos
    have hle_out :
        (if ∀ x ∈ s(p x₁, p y₁), x ∈ C then chordDepth e s(p x₁, p y₁) else 1) *
          (if ∀ x ∈ s(p x₂, p y₂), x ∈ C then chordDepth e s(p x₂, p y₂) else 1) ≤
          max 1 C.card := by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnot_both_CC
      · rw [mul_one]; exact chordDepth_le e _
      · rw [one_mul]; exact chordDepth_le e _
      · rw [one_mul]; exact le_max_left 1 C.card
    calc (if ∀ x ∈ s(p x₁, p y₁), x ∈ C then chordDepth e s(p x₁, p y₁) else 1) *
          ((if ∀ x ∈ s(p x₂, p y₂), x ∈ C then chordDepth e s(p x₂, p y₂) else 1) *
            depthProdCC e C R)
        = ((if ∀ x ∈ s(p x₁, p y₁), x ∈ C then chordDepth e s(p x₁, p y₁) else 1) *
            (if ∀ x ∈ s(p x₂, p y₂), x ∈ C then chordDepth e s(p x₂, p y₂) else 1)) *
            depthProdCC e C R := by ring
      _ ≤ max 1 C.card * depthProdCC e C R := Nat.mul_le_mul_right _ hle_out
      _ ≤ max 1 C.card *
            (((if ∀ x ∈ s(p x₁, p x₂), x ∈ C then chordDepth e s(p x₁, p x₂) else 1) *
              (if ∀ x ∈ s(p y₁, p y₂), x ∈ C then chordDepth e s(p y₁, p y₂) else 1)) *
              depthProdCC e C R) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hge1)
      _ = max 1 C.card *
            ((if ∀ x ∈ s(p x₁, p x₂), x ∈ C then chordDepth e s(p x₁, p x₂) else 1) *
              ((if ∀ x ∈ s(p y₁, p y₂), x ∈ C then chordDepth e s(p y₁, p y₂) else 1) *
                depthProdCC e C R)) := by ring

/-- **Theorem 2.2 (`thm:separatedI`)**: Consider a multigraph `(P, S)` with `P = C ∪ T₁ ∪ T₂`
where `C` is in convex position and `T₁` is above horizontal line `ℓ₁` above `C` above horizontal
line `ℓ₂` above `T₂`. With `T = T₁ ∪ T₂`, `n = S.card`, and `t = tSegCount T S`, there exists an
untangle sequence of length `O(t |P| log |C| + n log |C|)` using only insertion choice. -/
theorem thm_separatedI {T₁ C T₂ P : Finset Point} {S : Multiset (Sym2 Point)}
    (hP : P = C ∪ T₁ ∪ T₂)
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hsep : HorizontallySeparated T₁ C T₂)
    (hv : IsValidMultigraph P S) :
    UntangleI S
      (3 * ((tSegCount (T₁ ∪ T₂) S * P.card + S.card) *
        (Nat.log 2 (2 * max 1 C.card) + 1))) := by
  classical
  by_cases hS0 : S.card = 0
  · have h0 : S = 0 := Multiset.card_eq_zero.mp hS0
    subst h0
    exact ReachableI.done crossingFree_zero
  have hCP : C ⊆ P := by
    rw [hP]; exact Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨e, heinj, heimg, heccw⟩ :=
    exists_convex_ccw_order hconv (hv.generalPosition.subset (Finset.coe_subset.mpr hCP))
  obtain ⟨p, hpinj, hpimg, hpord⟩ := exists_vert_order P
  set T := T₁ ∪ T₂
  set B := 2 * max 1 C.card
  let Φ : Multiset (Sym2 Point) → ℕ := fun W ↦ B ^ (etaT p T W) * depthProdCC e C W
  have hBpos : 1 ≤ B := by dsimp [B]; omega
  have hΦ_pos : ∀ W, IsValidMultigraph P W → 1 ≤ Φ W := fun W _ ↦
    Nat.mul_pos (Nat.pow_pos hBpos) (one_le_depthProdCC e C W)
  have hΦ_step : ∀ W R s₁ s₂, IsValidMultigraph P W → W = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧
        IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) ∧ 4 * Φ (t₁ ::ₘ t₂ ::ₘ R) ≤ 3 * Φ W := by
    intro W R s₁ s₂ hW hEq hcr
    by_cases hT : (∃ q ∈ T, q ∈ s₁) ∨ (∃ q ∈ T, q ∈ s₂)
    · obtain ⟨t₁, t₂, hf, heta, hdp⟩ :=
        exists_flip_etaT_lt hP hsep hpinj hpimg hpord hW hEq hcr hT
      have hW' : IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) := by
        rw [hEq] at hW; exact hf.validMultigraph hW
      refine ⟨t₁, t₂, hf, hW', ?_⟩
      have hpow : B ^ (etaT p T (t₁ ::ₘ t₂ ::ₘ R)) * B ≤ B ^ (etaT p T W) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right hBpos heta
      have hdp' := hdp e
      have h2Φ : 2 * Φ (t₁ ::ₘ t₂ ::ₘ R) ≤ Φ W := by
        calc 2 * (B ^ (etaT p T (t₁ ::ₘ t₂ ::ₘ R)) * depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R))
            ≤ 2 * (B ^ (etaT p T (t₁ ::ₘ t₂ ::ₘ R)) * (max 1 C.card * depthProdCC e C W)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hdp')
          _ = (B ^ (etaT p T (t₁ ::ₘ t₂ ::ₘ R)) * B) * depthProdCC e C W := by dsimp [B]; ring
          _ ≤ B ^ (etaT p T W) * depthProdCC e C W := Nat.mul_le_mul_right _ hpow
      omega
    · -- Pure `CC`-flip: all 4 endpoints lie in `C`!
      push Not at hT
      have hs₁C : ∀ x ∈ s₁, x ∈ C := fun x hx ↦ by
        have hxP : x ∈ C ∪ T₁ ∪ T₂ := hP ▸ (hEq ▸ hW).mem_endpoints (by simp) hx
        rcases Finset.mem_union.mp hxP with h1 | h2
        · rcases Finset.mem_union.mp h1 with hC | h1'
          · exact hC
          · exact absurd hx (hT.1 x (Finset.mem_union_left T₂ h1'))
        · exact absurd hx (hT.1 x (Finset.mem_union_right T₁ h2))
      have hs₂C : ∀ x ∈ s₂, x ∈ C := fun x hx ↦ by
        have hxP : x ∈ C ∪ T₁ ∪ T₂ := hP ▸ (hEq ▸ hW).mem_endpoints (by simp) hx
        rcases Finset.mem_union.mp hxP with h1 | h2
        · rcases Finset.mem_union.mp h1 with hC | h1'
          · exact hC
          · exact absurd hx (hT.2 x (Finset.mem_union_left T₂ h1'))
        · exact absurd hx (hT.2 x (Finset.mem_union_right T₁ h2))
      obtain ⟨t₁, t₂, hf, hdec⟩ :=
        exists_flip_depthProd_three_fourths heinj heimg heccw hcr hs₁C hs₂C
          (R.filter (fun s ↦ ∀ x ∈ s, x ∈ C))
      have hW' : IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) := by
        rw [hEq] at hW; exact hf.validMultigraph hW
      have ht₁C : ∀ x ∈ t₁, x ∈ C := fun x hx ↦
        ((hf.out_nondeg_and_mem (Or.inl rfl)).2 x hx).elim (hs₁C x) (hs₂C x)
      have ht₂C : ∀ x ∈ t₂, x ∈ C := fun x hx ↦
        ((hf.out_nondeg_and_mem (Or.inr rfl)).2 x hx).elim (hs₁C x) (hs₂C x)
      -- Neither `t₁` nor `t₂` touches `T`, so `etaT` is completely unchanged!
      obtain ⟨yHi, yLo, _, hT₁y, hCy, hT₂y⟩ := hsep
      have hdisj_CT : Disjoint C T := by
        rw [Finset.disjoint_left]
        intro x hxC hxT
        rcases Finset.mem_union.mp hxT with h1 | h2
        · linarith [(hCy x hxC).2, hT₁y x h1]
        · linarith [(hCy x hxC).1, hT₂y x h2]
      have hnoT_of_C : ∀ s : Sym2 Point, (∀ x ∈ s, x ∈ C) → ¬ ∃ q ∈ T, q ∈ s := by
        intro s hsC ⟨q, hqT, hqs⟩
        exact Finset.disjoint_left.mp hdisj_CT (hsC q hqs) hqT
      have heta_eq : etaT p T (t₁ ::ₘ t₂ ::ₘ R) = etaT p T W := by
        rw [hEq, etaT_cons, etaT_cons, etaT_cons, etaT_cons]
        simp [hnoT_of_C s₁ hs₁C, hnoT_of_C s₂ hs₂C, hnoT_of_C t₁ ht₁C, hnoT_of_C t₂ ht₂C]
      have hdp_dec : 4 * depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R) ≤ 3 * depthProdCC e C W := by
        rw [hEq, depthProdCC_cons, depthProdCC_cons, depthProdCC_cons, depthProdCC_cons]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht₁C h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ht₂C h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hs₁C h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hs₂C h)]
        simpa [depthProd, depthProdCC, Multiset.map_cons, Multiset.prod_cons] using hdec
      refine ⟨t₁, t₂, hf, hW', ?_⟩
      dsimp only [Φ]
      rw [heta_eq]
      calc 4 * (B ^ etaT p T W * depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R))
          = B ^ etaT p T W * (4 * depthProdCC e C (t₁ ::ₘ t₂ ::ₘ R)) := by ring
        _ ≤ B ^ etaT p T W * (3 * depthProdCC e C W) := Nat.mul_le_mul_left _ hdp_dec
        _ = 3 * (B ^ etaT p T W * depthProdCC e C W) := by ring
  have hlt_pow : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have hΦ_lt : Φ S < 2 ^ ((tSegCount T S * P.card + S.card) * (Nat.log 2 B + 1)) := by
    have hη_le : etaT p T S ≤ tSegCount T S * P.card := etaT_le p T S
    have hdp_le : depthProdCC e C S ≤ B ^ S.card :=
      (depthProdCC_le_pow e C S).trans (Nat.pow_le_pow_left (by dsimp [B]; omega) S.card)
    have hΦ_le : Φ S ≤ B ^ (tSegCount T S * P.card + S.card) := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hBpos hη_le) hdp_le
    have hexp_pos : tSegCount T S * P.card + S.card ≠ 0 := by omega
    calc Φ S
        ≤ B ^ (tSegCount T S * P.card + S.card) := hΦ_le
      _ < (2 ^ (Nat.log 2 B + 1)) ^ (tSegCount T S * P.card + S.card) :=
          Nat.pow_lt_pow_left hlt_pow hexp_pos
      _ = 2 ^ ((tSegCount T S * P.card + S.card) * (Nat.log 2 B + 1)) := by
          rw [← pow_mul, mul_comm]
  exact untangleI_of_three_fourths_pow_two (fun W ↦ IsValidMultigraph P W) Φ hΦ_pos hΦ_step hv hΦ_lt

/-- **Theorem 2.2 (`thm:separatedI`, `O(t n log n)` form)**: Restricting `P` to `activeVertices S`
gives an insertion-choice untangle sequence of length
`≤ 3 * ((t * (2 * n) + n) * (Nat.log 2 (2 * max 1 (2 * n)) + 1)) = O(t n log n)`. -/
theorem thm_separatedI_tnlogn {T₁ C T₂ P : Finset Point} {S : Multiset (Sym2 Point)}
    (hP : P = C ∪ T₁ ∪ T₂)
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hsep : HorizontallySeparated T₁ C T₂)
    (hv : IsValidMultigraph P S) :
    UntangleI S
      (3 * ((tSegCount (T₁ ∪ T₂) S * (2 * S.card) + S.card) *
        (Nat.log 2 (2 * max 1 (2 * S.card)) + 1))) := by
  classical
  let P' := activeVertices S
  let C' := C ∩ P'
  let T₁' := T₁ ∩ P'
  let T₂' := T₂ ∩ P'
  have hP'_eq : P' = C' ∪ T₁' ∪ T₂' := by
    ext x
    simp only [C', T₁', T₂', Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxP : x ∈ C ∪ T₁ ∪ T₂ := hP ▸ activeVertices_subset hv hx
      simp only [Finset.mem_union] at hxP
      tauto
    · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
  have hconv' : EuclideanGeometry.IsInConvexPosition C' := hconv.subset Finset.inter_subset_left
  have hsep' : HorizontallySeparated T₁' C' T₂' := by
    obtain ⟨y₁, y₂, hy, h1, h2, h3⟩ := hsep
    exact ⟨y₁, y₂, hy,
      fun p hp ↦ h1 p (Finset.mem_inter.mp hp).1,
      fun p hp ↦ h2 p (Finset.mem_inter.mp hp).1,
      fun p hp ↦ h3 p (Finset.mem_inter.mp hp).1⟩
  have hv' : IsValidMultigraph P' S := hv.on_activeVertices
  have hmain := thm_separatedI hP'_eq hconv' hsep' hv'
  have hP'_le : P'.card ≤ 2 * S.card := card_activeVertices_le S
  have hC'_le : C'.card ≤ 2 * S.card :=
    (Finset.card_le_card Finset.inter_subset_right).trans hP'_le
  have ht_le : tSegCount (T₁' ∪ T₂') S ≤ tSegCount (T₁ ∪ T₂) S :=
    tSegCount_mono_left
      (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left) S
  refine hmain.mono_budget ?_
  have hlog_le : Nat.log 2 (2 * max 1 C'.card) ≤ Nat.log 2 (2 * max 1 (2 * S.card)) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 (max_le_max_left 1 hC'_le))
  have hterm_le : tSegCount (T₁' ∪ T₂') S * P'.card + S.card ≤
      tSegCount (T₁ ∪ T₂) S * (2 * S.card) + S.card :=
    Nat.add_le_add_right (Nat.mul_le_mul ht_le hP'_le) S.card
  exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul hterm_le (Nat.add_le_add_right hlog_le 1))

end Papers.arxiv_2307_00853
