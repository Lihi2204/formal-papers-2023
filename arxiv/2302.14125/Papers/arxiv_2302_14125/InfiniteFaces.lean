module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14125.FaceCharacterization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Sets and Edge Counts of the Left- and Right-Unbounded Faces of $K^*_s$

This module formalizes the recursive boundary edge structure and exact edge-count distribution of
the $2^s$ left-unbounded faces `leftUnboundedSign s k` and the $2^s$ right-unbounded faces
`rightUnboundedSign s k` of the dual Koch arrangement $K^*_s$ (Bullets 3 and 4 of Lemma 1,
`lem:faces`, and the projective pairing property at infinity for Theorem 2) from Bernd Gärtner and
Manuel Wettstein, *A Note on the Faces of the Dual Koch Arrangement* (`arXiv:2302.14125v1`).

## Main declarations

- `Papers.arxiv_2302_14125.edgeCount_leftUnboundedSign_mem`
- `Papers.arxiv_2302_14125.edgeCount_rightUnboundedSign_mem`
- `Papers.arxiv_2302_14125.card_leftUnbounded_four_edges`
- `Papers.arxiv_2302_14125.card_rightUnbounded_four_edges`
- `Papers.arxiv_2302_14125.card_edgeFinset_leftUnboundedSign_union_rightUnboundedSign`
- `Papers.arxiv_2302_14125.edgeCount_leftUnboundedSign_or_rightUnboundedSign_eq_three`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", , , lines 142–143 and 271–273).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2302_14125
open EuclideanSpace Finset HyperplaneArrangement
/-! ### 1. Cut embeddings, negation symmetry, and boundary cuts -/
/-- The leftmost cut index $-2^{s-1} \in \mathrm{KochCut} s$. -/
def leftmostCut (s : ℕ) : KochCut s := ⟨-halfPow s, le_rfl, by linarith [halfPow_pos s]⟩
/-- The rightmost cut index $2^{s-1} - 1 \in \mathrm{KochCut} s$. -/
def rightmostCut (s : ℕ) : KochCut s := ⟨halfPow s - 1, by linarith [halfPow_pos s], by omega⟩
/-- Order-reversing cut reflection $k \mapsto -k - 1$ on `KochCut s`. -/
def negCut {s : ℕ} (k : KochCut s) : KochCut s :=
  ⟨-k.1 - 1, by have := k.2.2; omega, by have := k.2.1; omega⟩
/-- Embedding $k_0 \mapsto k_0 - 2^{s-1}$ of `KochCut s` into $\{-2^s, \dots, -1\}$. -/
def leftEmbedCut {s : ℕ} (hs : 1 ≤ s) (k₀ : KochCut s) : KochCut (s + 1) :=
  ⟨k₀.1 - halfPow s, by linarith [k₀.2.1, halfPow_succ hs],
    by linarith [k₀.2.2, halfPow_pos s, halfPow_succ hs]⟩
/-- Embedding $k_0 \mapsto k_0 + 2^{s-1}$ of `KochCut s` into $\{0, \dots, 2^s - 1\}$. -/
def rightEmbedCut {s : ℕ} (hs : 1 ≤ s) (k₀ : KochCut s) : KochCut (s + 1) :=
  ⟨k₀.1 + halfPow s, by linarith [k₀.2.1, halfPow_pos s, halfPow_succ hs],
    by linarith [k₀.2.2, halfPow_succ hs]⟩
@[simp] lemma coe_leftmostCut (s : ℕ) : (leftmostCut s : ℤ) = -halfPow s := rfl
@[simp] lemma coe_rightmostCut (s : ℕ) : (rightmostCut s : ℤ) = halfPow s - 1 := rfl
@[simp] lemma coe_negCut {s : ℕ} (k : KochCut s) : (negCut k : ℤ) = -k.1 - 1 := rfl
@[simp] lemma coe_leftEmbedCut {s} (hs : 1 ≤ s) (k₀ : KochCut s) :
    (leftEmbedCut hs k₀ : ℤ) = k₀.1 - halfPow s := rfl
@[simp] lemma coe_rightEmbedCut {s} (hs : 1 ≤ s) (k₀ : KochCut s) :
    (rightEmbedCut hs k₀ : ℤ) = k₀.1 + halfPow s := rfl
@[simp] lemma negCut_negCut {s : ℕ} (k : KochCut s) : negCut (negCut k) = k := by ext; simp
lemma negCut_involutive (s : ℕ) : Function.Involutive (@negCut s) := negCut_negCut
lemma negCut_injective (s : ℕ) : Function.Injective (@negCut s) := (negCut_involutive s).injective
lemma negIndex_involutive (s : ℕ) : Function.Involutive (@negIndex s) := negIndex_negIndex
lemma negIndex_injective (s : ℕ) : Function.Injective (@negIndex s) :=
  (negIndex_involutive s).injective
@[simp] lemma negCut_leftmostCut (s : ℕ) : negCut (leftmostCut s) = rightmostCut s := by ext; simp
@[simp] lemma negCut_rightmostCut (s : ℕ) : negCut (rightmostCut s) = leftmostCut s := by ext; simp
lemma leftEmbedCut_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (leftEmbedCut hs) :=
  fun _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; simp at this; omega)
lemma rightEmbedCut_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (rightEmbedCut hs) :=
  fun _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; simp at this; omega)
private lemma ne_of_val_ne {p : ℤ → Prop} {a b : Subtype p} (h : a.1 ≠ b.1) : a ≠ b :=
  fun heq ↦ h (congrArg Subtype.val heq)
private lemma ne_of_isLeftBoundIndex_of_isRightBoundIndex {s : ℕ} {σ : KochIndex s → SignType}
    {i m m' : KochIndex s} (hm : IsLeftBoundIndex σ i m) (hm' : IsRightBoundIndex σ i m') :
    m ≠ m' := by
  rintro rfl; rcases hm with ⟨hlt, h1⟩ | ⟨hgt, h2⟩ <;> rcases hm' with ⟨hlt', h1'⟩ | ⟨hgt', h2'⟩
  exacts [(by rw [h1] at h1'; nomatch h1'), lt_asymm hlt hgt', lt_asymm hgt hlt',
    (by rw [h2] at h2'; nomatch h2')]
private lemma isLeftBoundIndex_comp_negIndex_iff {s : ℕ} (σ : KochIndex s → SignType)
    (i m : KochIndex s) : IsLeftBoundIndex (fun l ↦ σ (negIndex l)) i m ↔
      IsRightBoundIndex σ (negIndex i) (negIndex m) := by
  rw [isLeftBoundIndex_iff, isRightBoundIndex_iff,
    show (m < i ↔ negIndex i < negIndex m) by change m.1 < i.1 ↔ -i.1 < -m.1; omega,
    show (i < m ↔ negIndex m < negIndex i) by change i.1 < m.1 ↔ -m.1 < -i.1; omega, or_comm]
private lemma isRightBoundIndex_comp_negIndex_iff {s : ℕ} (σ : KochIndex s → SignType)
    (i m' : KochIndex s) : IsRightBoundIndex (fun l ↦ σ (negIndex l)) i m' ↔
      IsLeftBoundIndex σ (negIndex i) (negIndex m') := by
  rw [isRightBoundIndex_iff, isLeftBoundIndex_iff,
    show (m' < i ↔ negIndex i < negIndex m') by change m'.1 < i.1 ↔ -i.1 < -m'.1; omega,
    show (i < m' ↔ negIndex m' < negIndex i) by change i.1 < m'.1 ↔ -m'.1 < -i.1; omega, or_comm]
private lemma hasEdgeAlong_comp_negIndex_of {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s)
    (h : HasEdgeAlong σ (negIndex i)) : HasEdgeAlong (fun m ↦ σ (negIndex m)) i := by
  intro m m' hm hm'
  have h1 := h (negIndex m') (negIndex m) ((isRightBoundIndex_comp_negIndex_iff σ i m').mp hm')
    ((isLeftBoundIndex_comp_negIndex_iff σ i m).mp hm)
  have him : i.1 ≠ m.1 := fun heq ↦ hm.ne (Subtype.ext heq.symm)
  have him' : i.1 ≠ m'.1 := fun heq ↦ hm'.ne (Subtype.ext heq.symm)
  have hmm' : m.1 ≠ m'.1 := fun heq ↦
    ne_of_isLeftBoundIndex_of_isRightBoundIndex hm hm' (Subtype.ext heq)
  simp only [coe_negIndex] at h1
  rw [sortedOrderType_swap_last s (-i.1) (-m.1) (-m'.1), sortedOrderType_neg s him him' hmm'] at h1
  rwa [show -m.1 - -m'.1 = m'.1 - m.1 by ring] at h1
/-- Reflection symmetry of `HasEdgeAlong` under precomposition with `negIndex`. -/
theorem hasEdgeAlong_comp_negIndex_iff (s : ℕ) (σ : KochIndex s → SignType) (i : KochIndex s) :
    HasEdgeAlong (fun m ↦ σ (negIndex m)) i ↔ HasEdgeAlong σ (negIndex i) := by
  refine ⟨fun h ↦ ?_, hasEdgeAlong_comp_negIndex_of σ i⟩; simpa only [negIndex_negIndex] using
    hasEdgeAlong_comp_negIndex_of (fun m ↦ σ (negIndex m)) (negIndex i) (by rwa [negIndex_negIndex])
theorem edgeFinset_comp_negIndex (s : ℕ) (σ : KochIndex s → SignType) :
    edgeFinset (fun m ↦ σ (negIndex m)) = (edgeFinset σ).image negIndex := by
  ext i; simp only [mem_edgeFinset_iff, Finset.mem_image, hasEdgeAlong_comp_negIndex_iff]
  refine ⟨fun h ↦ ⟨negIndex i, h, negIndex_negIndex i⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩; rwa [negIndex_negIndex]
theorem edgeCount_comp_negIndex (s : ℕ) (σ : KochIndex s → SignType) :
    edgeCount (fun m ↦ σ (negIndex m)) = edgeCount σ := by
  rw [edgeCount_def, edgeFinset_comp_negIndex,
    Finset.card_image_of_injective _ (negIndex_injective s), ← edgeCount_def]
theorem rightUnboundedSign_eq_leftUnboundedSign_negCut (s : ℕ) (k : KochCut s) :
    rightUnboundedSign s k = fun m ↦ leftUnboundedSign s (negCut k) (negIndex m) := by
  funext m; simp only [rightUnboundedSign_apply, leftUnboundedSign_apply, coe_negCut, coe_negIndex]
  by_cases h : m.1 ≤ k.1
  · have h2 : ¬ (-m.1 ≤ -k.1 - 1) := (by omega); simp [h, h2]
  · have h2 : -m.1 ≤ -k.1 - 1 := (by omega); simp [h, h2]
/-- Line $i$ is a boundary edge of `rightUnboundedSign s k` iff `negIndex i` is a boundary edge of
`leftUnboundedSign s (negCut k)`. -/
theorem hasEdgeAlong_rightUnboundedSign_iff (s : ℕ) (k : KochCut s) (i : KochIndex s) :
    HasEdgeAlong (rightUnboundedSign s k) i ↔
      HasEdgeAlong (leftUnboundedSign s (negCut k)) (negIndex i) := by
  rw [rightUnboundedSign_eq_leftUnboundedSign_negCut, hasEdgeAlong_comp_negIndex_iff]
theorem edgeFinset_rightUnboundedSign (s : ℕ) (k : KochCut s) :
    edgeFinset (rightUnboundedSign s k) =
      (edgeFinset (leftUnboundedSign s (negCut k))).image negIndex := by
  rw [rightUnboundedSign_eq_leftUnboundedSign_negCut, edgeFinset_comp_negIndex]
/-- The edge count of `rightUnboundedSign s k` equals that of `leftUnboundedSign s (negCut k)`. -/
theorem edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut (s : ℕ) (k : KochCut s) :
    edgeCount (rightUnboundedSign s k) = edgeCount (leftUnboundedSign s (negCut k)) := by
  rw [rightUnboundedSign_eq_leftUnboundedSign_negCut, edgeCount_comp_negIndex]
/-! ### 2. Base case $s = 1$ and recursive edge sets of `leftUnboundedSign` -/
lemma eq_leftmostCut_or_rightmostCut_one (k : KochCut 1) :
    k = leftmostCut 1 ∨ k = rightmostCut 1 := by
  have hlo : -1 ≤ k.1 := k.2.1; have hhi : k.1 < 1 := k.2.2
  rcases (show k.1 = -1 ∨ k.1 = 0 by omega) with h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]
lemma eq_leftEndpoint_or_midPoint_or_rightEndpoint_one (i : KochIndex 1) :
    i = leftEndpoint 1 ∨ i = midPoint 1 ∨ i = rightEndpoint 1 := by
  have hlo : -1 ≤ i.1 := i.2.1; have hhi : i.1 ≤ 1 := i.2.2
  rcases (show i.1 = -1 ∨ i.1 = 0 ∨ i.1 = 1 by omega) with h | h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr (Subtype.ext h))]
theorem edgeFinset_leftUnboundedSign_one_neg_one :
    edgeFinset (leftUnboundedSign 1 (leftmostCut 1)) = {leftEndpoint 1, midPoint 1} := by
  ext i; rw [mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_leftEndpoint_or_midPoint_or_rightEndpoint_one i with rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ hasEdgeAlong_leftUnboundedSign_cutLeftIndex 1 (leftmostCut 1)⟩
  · exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ hasEdgeAlong_leftUnboundedSign_cutRightIndex 1 (leftmostCut 1)⟩
  · refine ⟨fun h ↦ ?_, by decide⟩; have h1 := h (midPoint 1) (leftEndpoint 1)
      (Or.inl ⟨by decide, by decide⟩) (Or.inl ⟨by decide, by decide⟩); revert h1; decide
theorem edgeCount_leftUnboundedSign_one_neg_one :
    edgeCount (leftUnboundedSign 1 (leftmostCut 1)) = 2 := by
  rw [edgeCount_def, edgeFinset_leftUnboundedSign_one_neg_one]; decide
theorem edgeFinset_leftUnboundedSign_one_zero : edgeFinset (leftUnboundedSign 1 (rightmostCut 1)) =
      {leftEndpoint 1, midPoint 1, rightEndpoint 1} := by
  ext i; rw [mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_leftEndpoint_or_midPoint_or_rightEndpoint_one i with rfl | rfl | rfl
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ m m' hm hm' ↦ ?_⟩
    rcases eq_leftEndpoint_or_midPoint_or_rightEndpoint_one m with rfl | rfl | rfl <;>
      rcases eq_leftEndpoint_or_midPoint_or_rightEndpoint_one m' with rfl | rfl | rfl <;>
      revert hm hm' <;> decide
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun _ ↦ hasEdgeAlong_leftUnboundedSign_cutLeftIndex 1 (rightmostCut 1)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl),
      fun _ ↦ hasEdgeAlong_leftUnboundedSign_cutRightIndex 1 (rightmostCut 1)⟩
theorem edgeCount_leftUnboundedSign_one_zero :
    edgeCount (leftUnboundedSign 1 (rightmostCut 1)) = 3 := by
  rw [edgeCount_def, edgeFinset_leftUnboundedSign_one_zero]; decide
lemma exists_leftEmbedCut_or_rightEmbedCut {s : ℕ} (hs : 1 ≤ s) (k : KochCut (s + 1)) :
    (∃ k₀ : KochCut s, k = leftEmbedCut hs k₀) ∨ (∃ k₀ : KochCut s, k = rightEmbedCut hs k₀) := by
  by_cases hk : k.1 < 0
  · exact Or.inl ⟨⟨k.1 + halfPow s, by linarith [k.2.1, halfPow_succ hs], by omega⟩, by ext; simp⟩
  · exact Or.inr ⟨⟨k.1 - halfPow s, by omega, by linarith [k.2.2, halfPow_succ hs]⟩, by ext; simp⟩
lemma exists_leftEmbed_of_nonpos {s : ℕ} (hs : 1 ≤ s) {i : KochIndex (s + 1)} (hi : i.1 ≤ 0) :
    ∃ i₀ : KochIndex s, i = leftEmbed hs i₀ :=
  ⟨⟨i.1 + halfPow s, by linarith [i.2.1, halfPow_succ hs], by omega⟩, by ext; simp⟩
private lemma not_hasEdgeAlong_of_cross {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex (s + 1) → SignType}
    {i m m' : KochIndex (s + 1)} (hm : IsLeftBoundIndex σ i m) (hm' : IsRightBoundIndex σ i m')
    (hm'_neg : m'.1 < 0) (hpos : 0 < i.1 ∨ 0 < m.1) (hlt : m'.1 < m.1) : ¬ HasEdgeAlong σ i := by
  intro hedge; have h1 := hedge m m' hm hm'
  rw [sortedOrderType_succ_of_cross hs (Or.inr (Or.inr hm'_neg))
      (hpos.elim Or.inl (Or.inr ∘ Or.inl)), sign_neg (sub_neg.mpr hlt)] at h1; nomatch h1
theorem not_hasEdgeAlong_leftUnboundedSign_of_cut_neg_of_pos {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : k.1 < 0) {i : KochIndex (s + 1)} (hi : 0 < i.1) :
    ¬ HasEdgeAlong (leftUnboundedSign (s + 1) k) i :=
  not_hasEdgeAlong_of_cross hs (m := midPoint (s + 1)) (m' := cutLeftIndex k)
    (Or.inl ⟨hi, by simp [not_le.mpr hk]⟩)
    (Or.inl ⟨by change k.1 < i.1; omega, by simp⟩)
    hk (Or.inl hi) hk
private lemma sign_neg_int' (x : ℤ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  exacts [(by rw [sign_pos (neg_pos.mpr hlt), sign_neg hlt]; rfl),
    (by simp), (by rw [sign_neg (neg_lt_zero.mpr hgt), sign_pos hgt])]
private lemma hasEdgeAlong_leftUnboundedSign_leftEmbed_iff_of_cut_nonpos {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : k.1 ≤ 0) (i₀ : KochIndex s) :
    HasEdgeAlong (leftUnboundedSign (s + 1) k) (leftEmbed hs i₀) ↔
      HasEdgeAlong (fun m₀ ↦ -leftUnboundedSign (s + 1) k (leftEmbed hs m₀)) i₀ := by
  let σ := leftUnboundedSign (s + 1) k
  let τ : KochIndex s → SignType := fun m₀ ↦ -σ (leftEmbed hs m₀)
  have hi_le : (leftEmbed hs i₀).1 ≤ 0 := (by simp; linarith [i₀.2.2])
  have hlt : ∀ a b : KochIndex s, leftEmbed hs a < leftEmbed hs b ↔ a < b := fun a b ↦ by
    change a.1 - halfPow s < b.1 - halfPow s ↔ a.1 < b.1; omega
  have hL : ∀ m₀ : KochIndex s,
      IsLeftBoundIndex σ (leftEmbed hs i₀) (leftEmbed hs m₀) ↔ IsRightBoundIndex τ i₀ m₀ := by
    intro m₀; dsimp only [τ, σ]; rw [isLeftBoundIndex_iff, isRightBoundIndex_iff, hlt, hlt]
    by_cases hmk : m₀.1 - halfPow s ≤ k.1 <;> simp [hmk, or_comm]
  have hR : ∀ m₀' : KochIndex s,
      IsRightBoundIndex σ (leftEmbed hs i₀) (leftEmbed hs m₀') ↔ IsLeftBoundIndex τ i₀ m₀' := by
    intro m₀'; dsimp only [τ, σ]; rw [isRightBoundIndex_iff, isLeftBoundIndex_iff, hlt, hlt]
    by_cases hmk : m₀'.1 - halfPow s ≤ k.1 <;> simp [hmk, or_comm]
  refine ⟨fun h m₀ m₀' hm₀ hm₀' ↦ ?_, fun h m m' hm hm' ↦ ?_⟩
  · have h1 := h (leftEmbed hs m₀') (leftEmbed hs m₀) ((hL m₀').mpr hm₀') ((hR m₀).mpr hm₀)
    rw [sortedOrderType_succ_of_le_zero hs hi_le (by simp; linarith [m₀'.2.2])
      (by simp; linarith [m₀.2.2])] at h1
    simp only [coe_leftEmbed, sub_add_cancel] at h1
    rwa [show m₀.1 - halfPow s - (m₀'.1 - halfPow s) = -(m₀'.1 - m₀.1) by ring,
      sign_neg_int', neg_inj, sortedOrderType_swap_last] at h1
  · have hm_le : m.1 ≤ 0 := by
      rcases hm with ⟨hlt', _⟩ | ⟨_, hneg⟩
      · change m.1 < (leftEmbed hs i₀).1 at hlt'; omega
      · by_contra hnot; simp [show ¬ m.1 ≤ k.1 by omega] at hneg
    have hneg_im : (leftEmbed hs i₀).1 < 0 ∨ m.1 < 0 := by
      have hne : m.1 ≠ (leftEmbed hs i₀).1 := fun heq ↦ hm.ne (Subtype.ext heq); omega
    obtain ⟨m₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hm_le; by_cases hm'_le : m'.1 ≤ 0
    · obtain ⟨m₀', rfl⟩ := exists_leftEmbed_of_nonpos hs hm'_le
      have h1 := h m₀' m₀ ((hR m₀').mp hm') ((hL m₀).mp hm)
      rw [sortedOrderType_succ_of_le_zero hs hi_le hm_le hm'_le]
      simp only [coe_leftEmbed, sub_add_cancel]
      rw [show m₀'.1 - halfPow s - (m₀.1 - halfPow s) = -(m₀.1 - m₀'.1) by ring,
        sign_neg_int', sortedOrderType_swap_last, h1]
    · push Not at hm'_le; rw [sortedOrderType_succ_of_cross hs
        (hneg_im.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr (Or.inr hm'_le)), sign_pos (by omega)]
theorem hasEdgeAlong_leftUnboundedSign_leftEmbedCut_leftEmbed_iff {s : ℕ} (hs : 1 ≤ s)
    (k₀ : KochCut s) (i₀ : KochIndex s) :
    HasEdgeAlong (leftUnboundedSign (s + 1) (leftEmbedCut hs k₀)) (leftEmbed hs i₀) ↔
      HasEdgeAlong (rightUnboundedSign s k₀) i₀ := by
  have heq : (fun m₀ ↦ -leftUnboundedSign (s + 1) (leftEmbedCut hs k₀) (leftEmbed hs m₀)) =
      rightUnboundedSign s k₀ := by
    funext m₀; by_cases h : m₀.1 ≤ k₀.1 <;> simp [h]
  rw [hasEdgeAlong_leftUnboundedSign_leftEmbed_iff_of_cut_nonpos hs
    (by simp; linarith [k₀.2.2]), heq]
/-- **Case 1 edge set**: for any $k_0 \in \mathrm{KochCut} s$, the edges of
`leftUnboundedSign (s + 1) (leftEmbedCut hs k₀)` are the `leftEmbed hs`-image of the edges of
`rightUnboundedSign s k₀`. -/
theorem edgeFinset_leftUnboundedSign_leftEmbedCut {s : ℕ} (hs : 1 ≤ s) (k₀ : KochCut s) :
    edgeFinset (leftUnboundedSign (s + 1) (leftEmbedCut hs k₀)) =
      (edgeFinset (rightUnboundedSign s k₀)).image (leftEmbed hs) := by
  ext i; simp only [mem_edgeFinset_iff, Finset.mem_image]; refine ⟨fun hi ↦ ?_, ?_⟩
  · have hi_le : i.1 ≤ 0 := by
      by_contra! hgt
      exact not_hasEdgeAlong_leftUnboundedSign_of_cut_neg_of_pos hs
        (by simp; linarith [k₀.2.2]) hgt hi
    obtain ⟨i₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hi_le
    exact ⟨i₀, (hasEdgeAlong_leftUnboundedSign_leftEmbedCut_leftEmbed_iff hs k₀ i₀).mp hi, rfl⟩
  · rintro ⟨i₀, hi₀, rfl⟩
    exact (hasEdgeAlong_leftUnboundedSign_leftEmbedCut_leftEmbed_iff hs k₀ i₀).mpr hi₀
theorem edgeCount_leftUnboundedSign_leftEmbedCut {s : ℕ} (hs : 1 ≤ s) (k₀ : KochCut s) :
    edgeCount (leftUnboundedSign (s + 1) (leftEmbedCut hs k₀)) =
      edgeCount (rightUnboundedSign s k₀) := by
  rw [edgeCount_def, edgeFinset_leftUnboundedSign_leftEmbedCut hs k₀,
    Finset.card_image_of_injective _ (leftEmbed_injective hs), ← edgeCount_def]
theorem not_hasEdgeAlong_leftUnboundedSign_of_cut_nonneg_of_gt {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : 0 ≤ k.1) {i : KochIndex (s + 1)} (hi : k.1 + 1 < i.1) :
    ¬ HasEdgeAlong (leftUnboundedSign (s + 1) k) i :=
  not_hasEdgeAlong_of_cross hs (m := cutRightIndex k) (m' := leftEndpoint (s + 1))
    (Or.inl ⟨hi, by simp⟩)
    (Or.inl ⟨by change -halfPow (s + 1) < i.1; linarith [halfPow_pos (s + 1)],
      by simp [k.2.1]⟩)
    (by simp [halfPow_pos (s + 1)]) (Or.inr (by simp; omega))
    (by simp; linarith [halfPow_pos (s + 1)])
theorem hasEdgeAlong_leftUnboundedSign_leftEndpoint_of_cut_nonneg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : 0 ≤ k.1) :
    HasEdgeAlong (leftUnboundedSign (s + 1) k) (leftEndpoint (s + 1)) := by
  intro m m' hm hm'; have hm_le : m.1 ≤ k.1 := by
    rcases hm with ⟨hlt, _⟩ | ⟨_, hneg⟩
    · exact (not_lt_of_ge m.2.1 hlt).elim
    · by_contra hnot; simp [hnot] at hneg
  have hm'_gt : k.1 < m'.1 := by
    rcases hm' with ⟨hlt, _⟩ | ⟨_, hpos⟩
    · exact (not_lt_of_ge m'.2.1 hlt).elim
    · by_contra hnot; simp [not_lt.mp hnot] at hpos
  have hL_neg : (leftEndpoint (s + 1)).1 < 0 := (by simp [halfPow_pos (s + 1)])
  rw [sortedOrderType_succ_of_cross hs (Or.inl hL_neg) (Or.inr (Or.inr (by omega))),
    sign_pos (by omega)]
theorem hasEdgeAlong_leftUnboundedSign_cut_zero_leftEmbed_iff {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : k.1 = 0) (i₀ : KochIndex s) :
    HasEdgeAlong (leftUnboundedSign (s + 1) k) (leftEmbed hs i₀) ↔ HasEdgeAlong (topSign s) i₀ := by
  have heq : (fun m₀ ↦ -leftUnboundedSign (s + 1) k (leftEmbed hs m₀)) = topSign s := by
    funext m₀; simp [show m₀.1 - halfPow s ≤ k.1 by linarith [m₀.2.2]]
  rw [hasEdgeAlong_leftUnboundedSign_leftEmbed_iff_of_cut_nonpos hs (by omega), heq]
/-- **Case 2 edge set**: when $k = 0$ (`k = rightEmbedCut hs (leftmostCut s)`),
`leftUnboundedSign (s + 1) k` has the $4$ boundary edges
`{leftEndpoint (s + 1), leftEmbed hs (midPoint s), midPoint (s + 1), cutRightIndex k}`. -/
theorem edgeFinset_leftUnboundedSign_of_cut_zero {s : ℕ} (hs : 1 ≤ s) {k : KochCut (s + 1)}
    (hk : k.1 = 0) :
    edgeFinset (leftUnboundedSign (s + 1) k) =
      {leftEndpoint (s + 1), leftEmbed hs (midPoint s), midPoint (s + 1), cutRightIndex k} := by
  have hL_eq : leftEmbed hs (leftEndpoint s) = leftEndpoint (s + 1) := by
    ext; simp [halfPow_succ hs]; ring
  have hR_eq : leftEmbed hs (rightEndpoint s) = midPoint (s + 1) := (by ext; simp)
  ext i; simp only [mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hi_le : i.1 ≤ 0
  · obtain ⟨i₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hi_le
    rw [hasEdgeAlong_leftUnboundedSign_cut_zero_leftEmbed_iff hs hk i₀, hasEdgeAlong_topSign_iff hs]
    have hnot_cutR : leftEmbed hs i₀ ≠ cutRightIndex k := ne_of_val_ne (by simp [hk]; omega)
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      exacts [Or.inl hL_eq, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl hR_eq))]
    · rintro (h | h | h | h)
      exacts [Or.inl (leftEmbed_injective hs (hL_eq.symm ▸ h)),
        Or.inr (Or.inl (leftEmbed_injective hs h)),
        Or.inr (Or.inr (leftEmbed_injective hs (hR_eq.symm ▸ h))), (hnot_cutR h).elim]
  · push Not at hi_le; by_cases hi1 : i.1 = 1
    · rw [show i = cutRightIndex k from Subtype.ext (by simp [hk, hi1])]
      simp [hasEdgeAlong_leftUnboundedSign_cutRightIndex]
    · have hi_gt : k.1 + 1 < i.1 := (by omega)
      refine ⟨fun h ↦ (not_hasEdgeAlong_leftUnboundedSign_of_cut_nonneg_of_gt hs (by omega)
        hi_gt h).elim, ?_⟩; rintro (rfl | rfl | rfl | rfl) <;>
        (simp only [coe_leftEndpoint, coe_leftEmbed, coe_midPoint, coe_cutRightIndex, hk] at hi_gt;
         linarith [halfPow_pos (s + 1), halfPow_pos s])
theorem edgeCount_leftUnboundedSign_of_cut_zero {s : ℕ} (hs : 1 ≤ s) {k : KochCut (s + 1)}
    (hk : k.1 = 0) : edgeCount (leftUnboundedSign (s + 1) k) = 4 := by
  have hpos := halfPow_pos s; have hsucc := halfPow_succ hs
  have h12 : leftEndpoint (s + 1) ≠ leftEmbed hs (midPoint s) := ne_of_val_ne (by simp; linarith)
  have h13 : leftEndpoint (s + 1) ≠ midPoint (s + 1) := ne_of_val_ne (by simp; linarith)
  have h14 : leftEndpoint (s + 1) ≠ cutRightIndex k := ne_of_val_ne (by simp [hk]; linarith)
  have h23 : leftEmbed hs (midPoint s) ≠ midPoint (s + 1) := ne_of_val_ne (by simp; linarith)
  have h24 : leftEmbed hs (midPoint s) ≠ cutRightIndex k := ne_of_val_ne (by simp [hk]; linarith)
  have h34 : midPoint (s + 1) ≠ cutRightIndex k := ne_of_val_ne (by simp [hk])
  rw [edgeCount_def, edgeFinset_leftUnboundedSign_of_cut_zero hs hk,
    Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
theorem not_hasEdgeAlong_leftUnboundedSign_of_cut_pos_of_between {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut (s + 1)} (hk : 0 < k.1) {i : KochIndex (s + 1)}
    (hi_lo : -halfPow (s + 1) < i.1) (hi_hi : i.1 < k.1) :
    ¬ HasEdgeAlong (leftUnboundedSign (s + 1) k) i :=
  not_hasEdgeAlong_of_cross hs (m := cutLeftIndex k) (m' := leftEndpoint (s + 1))
    (Or.inr ⟨hi_hi, by simp⟩)
    (Or.inl ⟨hi_lo, by simp [k.2.1]⟩)
    (by simp [halfPow_pos (s + 1)]) (Or.inr hk) (by simp; linarith [halfPow_pos (s + 1)])
/-- **Case 3 edge set**: when $k > 0$, `leftUnboundedSign (s + 1) k` has the $3$ boundary edges
`{leftEndpoint (s + 1), cutLeftIndex k, cutRightIndex k}`. -/
theorem edgeFinset_leftUnboundedSign_of_cut_pos {s : ℕ} (hs : 1 ≤ s) {k : KochCut (s + 1)}
    (hk : 0 < k.1) : edgeFinset (leftUnboundedSign (s + 1) k) =
      {leftEndpoint (s + 1), cutLeftIndex k, cutRightIndex k} := by
  ext i; simp only [mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hi ↦ ?_, by rintro (rfl | rfl | rfl); exacts [
    hasEdgeAlong_leftUnboundedSign_leftEndpoint_of_cut_nonneg hs hk.le,
    hasEdgeAlong_leftUnboundedSign_cutLeftIndex (s + 1) k,
    hasEdgeAlong_leftUnboundedSign_cutRightIndex (s + 1) k]⟩
  by_contra! hne; rcases hne with ⟨hL, hCL, hCR⟩
  have hi_lo : -halfPow (s + 1) < i.1 := lt_of_le_of_ne i.2.1 (fun h ↦ hL (Subtype.ext h.symm))
  have hi_ne_k : i.1 ≠ k.1 := fun h ↦ hCL (Subtype.ext h)
  have hi_ne_k1 : i.1 ≠ k.1 + 1 := fun h ↦ hCR (Subtype.ext h)
  rcases (show i.1 < k.1 ∨ k.1 + 1 < i.1 by omega) with hlt | hgt
  exacts [not_hasEdgeAlong_leftUnboundedSign_of_cut_pos_of_between hs hk hi_lo hlt hi,
    not_hasEdgeAlong_leftUnboundedSign_of_cut_nonneg_of_gt hs hk.le hgt hi]
theorem edgeCount_leftUnboundedSign_of_cut_pos {s : ℕ} (hs : 1 ≤ s) {k : KochCut (s + 1)}
    (hk : 0 < k.1) : edgeCount (leftUnboundedSign (s + 1) k) = 3 := by
  have hpos := halfPow_pos (s + 1)
  have h12 : leftEndpoint (s + 1) ≠ cutLeftIndex k := ne_of_val_ne (by simp; linarith)
  have h13 : leftEndpoint (s + 1) ≠ cutRightIndex k := ne_of_val_ne (by simp; linarith)
  have h23 : cutLeftIndex k ≠ cutRightIndex k := ne_of_val_ne (by simp)
  rw [edgeCount_def, edgeFinset_leftUnboundedSign_of_cut_pos hs hk,
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
/-! ### 3. Consequences: Bullets 3 and 4 of Lemma 1, boundary cuts, and projective pairing -/
private lemma eq_cut_or_neg_of_hasEdgeAlong_leftUnboundedSign_of_nonneg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut s} (hk : 0 ≤ k.1) {i : KochIndex s}
    (hi : HasEdgeAlong (leftUnboundedSign s k) i) :
    i = cutLeftIndex k ∨ i = cutRightIndex k ∨ i.1 < 0 := by
  rcases s with _ | _ | s₁
  · omega
  · have hhi : i.1 ≤ 1 := i.2.2; have hk0 : k.1 = 0 := (by have : k.1 < 1 := k.2.2; omega)
    rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 < 0 by omega) with h0 | h1 | hlt
    exacts [Or.inl (Subtype.ext (by simp [hk0, h0])),
      Or.inr (Or.inl (Subtype.ext (by simp [hk0, h1]))), Or.inr (Or.inr hlt)]
  · have hs₁ : 1 ≤ s₁ + 1 := Nat.succ_pos s₁
    have hmem : i ∈ edgeFinset (leftUnboundedSign (s₁ + 2) k) := (mem_edgeFinset_iff _ _).mpr hi
    rcases eq_or_lt_of_le hk with hk0 | hk_pos
    · rw [edgeFinset_leftUnboundedSign_of_cut_zero hs₁ hk0.symm] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inr (by simp [halfPow_pos (s₁ + 2)])),
        Or.inr (Or.inr (by simp [halfPow_pos (s₁ + 1)])),
        Or.inl (Subtype.ext hk0), Or.inr (Or.inl rfl)]
    · rw [edgeFinset_leftUnboundedSign_of_cut_pos hs₁ hk_pos] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl
      exacts [Or.inr (Or.inr (by simp [halfPow_pos (s₁ + 2)])), Or.inl rfl, Or.inr (Or.inl rfl)]
theorem le_cutRightIndex_of_hasEdgeAlong_leftUnboundedSign_of_nonneg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut s} (hk : 0 ≤ k.1) {i : KochIndex s}
    (hi : HasEdgeAlong (leftUnboundedSign s k) i) : i.1 ≤ k.1 + 1 := by
  rcases eq_cut_or_neg_of_hasEdgeAlong_leftUnboundedSign_of_nonneg hs hk hi with rfl | rfl | hlt
  exacts [by simp, by simp, by omega]
theorem nonpos_of_hasEdgeAlong_leftUnboundedSign_of_neg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut s} (hk : k.1 < 0) {i : KochIndex s}
    (hi : HasEdgeAlong (leftUnboundedSign s k) i) : i.1 ≤ 0 := by
  rcases s with _ | _ | s₁
  · omega
  · have hk1 : k = leftmostCut 1 := (eq_leftmostCut_or_rightmostCut_one k).resolve_right
      (fun h ↦ by rw [h] at hk; nomatch hk)
    subst hk1; have hmem := (mem_edgeFinset_iff _ _).mpr hi
    rw [edgeFinset_leftUnboundedSign_one_neg_one] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | h2
    exacts [by decide, by rcases Finset.mem_singleton.mp h2 with rfl; decide]
  · by_contra! hgt
    exact not_hasEdgeAlong_leftUnboundedSign_of_cut_neg_of_pos (Nat.succ_pos s₁) hk hgt hi
theorem cutLeftIndex_le_of_hasEdgeAlong_rightUnboundedSign_of_neg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut s} (hk : k.1 < 0) {i : KochIndex s}
    (hi : HasEdgeAlong (rightUnboundedSign s k) i) : k.1 ≤ i.1 := by
  have hle := le_cutRightIndex_of_hasEdgeAlong_leftUnboundedSign_of_nonneg hs
    (k := negCut k) (by simp; omega) ((hasEdgeAlong_rightUnboundedSign_iff s k i).mp hi)
  simp only [coe_negIndex, coe_negCut] at hle; omega
theorem nonneg_of_hasEdgeAlong_rightUnboundedSign_of_nonneg {s : ℕ} (hs : 1 ≤ s)
    {k : KochCut s} (hk : 0 ≤ k.1) {i : KochIndex s}
    (hi : HasEdgeAlong (rightUnboundedSign s k) i) : 0 ≤ i.1 := by
  have hle := nonpos_of_hasEdgeAlong_leftUnboundedSign_of_neg hs (k := negCut k) (by simp; omega)
    ((hasEdgeAlong_rightUnboundedSign_iff s k i).mp hi)
  simp only [coe_negIndex] at hle; omega
/-- The regions `leftUnboundedSign s k` and `rightUnboundedSign s k` share exactly the two cut lines
`cutLeftIndex k` ($k$) and `cutRightIndex k` ($k + 1$) as boundary edges. -/
theorem edgeFinset_leftUnboundedSign_inter_rightUnboundedSign {s : ℕ} (hs : 1 ≤ s)
    (k : KochCut s) : edgeFinset (leftUnboundedSign s k) ∩ edgeFinset (rightUnboundedSign s k) =
      {cutLeftIndex k, cutRightIndex k} := by
  ext i; simp only [Finset.mem_inter, mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, by rintro (rfl | rfl); exacts [
    ⟨hasEdgeAlong_leftUnboundedSign_cutLeftIndex s k,
      hasEdgeAlong_rightUnboundedSign_cutLeftIndex s k⟩,
    ⟨hasEdgeAlong_leftUnboundedSign_cutRightIndex s k,
      hasEdgeAlong_rightUnboundedSign_cutRightIndex s k⟩]⟩
  by_cases hk : 0 ≤ k.1
  · have hi_ge := nonneg_of_hasEdgeAlong_rightUnboundedSign_of_nonneg hs hk hR
    rcases eq_cut_or_neg_of_hasEdgeAlong_leftUnboundedSign_of_nonneg hs hk hL with h | h | hlt
    exacts [Or.inl h, Or.inr h, by omega]
  · push Not at hk; have hi_le := nonpos_of_hasEdgeAlong_leftUnboundedSign_of_neg hs hk hL
    have hR' := (hasEdgeAlong_rightUnboundedSign_iff s k i).mp hR
    rcases eq_cut_or_neg_of_hasEdgeAlong_leftUnboundedSign_of_nonneg hs
        (k := negCut k) (by simp; omega) hR' with h | h | hlt
    exacts [Or.inr (Subtype.ext (by have hv := congrArg Subtype.val h; simp at hv ⊢; omega)),
      Or.inl (Subtype.ext (by have hv := congrArg Subtype.val h; simp at hv ⊢; omega)),
      by simp at hlt; omega]
/-- The union of the boundary edge sets of `leftUnboundedSign s k` and `rightUnboundedSign s k`
has cardinality $\mathrm{edgeCount}(\mathrm{leftUnboundedSign} s\ k) +
\mathrm{edgeCount}(\mathrm{rightUnboundedSign} s\ k) - 2$. -/
theorem card_edgeFinset_leftUnboundedSign_union_rightUnboundedSign {s : ℕ} (hs : 1 ≤ s)
    (k : KochCut s) :
    (edgeFinset (leftUnboundedSign s k) ∪ edgeFinset (rightUnboundedSign s k)).card =
      edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 := by
  have hinter :
      (edgeFinset (leftUnboundedSign s k) ∩ edgeFinset (rightUnboundedSign s k)).card = 2 := by
    rw [edgeFinset_leftUnboundedSign_inter_rightUnboundedSign hs k,
      Finset.card_pair (ne_of_val_ne (by simp))]
  have hsum := Finset.card_union_add_card_inter
    (edgeFinset (leftUnboundedSign s k)) (edgeFinset (rightUnboundedSign s k))
  rw [hinter, ← edgeCount_def, ← edgeCount_def] at hsum; omega
/-- Every left-unbounded face `leftUnboundedSign s k` ($s \ge 1$) has $2$, $3$, or $4$ edges. -/
theorem edgeCount_leftUnboundedSign_mem : ∀ {s : ℕ}, 1 ≤ s → ∀ k : KochCut s,
      edgeCount (leftUnboundedSign s k) = 2 ∨ edgeCount (leftUnboundedSign s k) = 3 ∨
        edgeCount (leftUnboundedSign s k) = 4
  | 0, hs, _ => by omega
  | 1, _, k => by
    rcases eq_leftmostCut_or_rightmostCut_one k with rfl | rfl
    exacts [Or.inl edgeCount_leftUnboundedSign_one_neg_one,
      Or.inr (Or.inl edgeCount_leftUnboundedSign_one_zero)]
  | s + 2, _, k => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    rcases exists_leftEmbedCut_or_rightEmbedCut hs k with ⟨k₀, rfl⟩ | ⟨k₀, rfl⟩
    · rw [edgeCount_leftUnboundedSign_leftEmbedCut hs k₀,
        edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut]
      exact edgeCount_leftUnboundedSign_mem hs (negCut k₀)
    · have hk_nonneg : 0 ≤ (rightEmbedCut hs k₀).1 := (by simp; linarith [k₀.2.1])
      rcases eq_or_lt_of_le hk_nonneg with hk0 | hk_pos
      exacts [Or.inr (Or.inr (edgeCount_leftUnboundedSign_of_cut_zero hs hk0.symm)),
        Or.inr (Or.inl (edgeCount_leftUnboundedSign_of_cut_pos hs hk_pos))]
theorem edgeCount_rightUnboundedSign_mem {s : ℕ} (hs : 1 ≤ s) (k : KochCut s) :
    edgeCount (rightUnboundedSign s k) = 2 ∨ edgeCount (rightUnboundedSign s k) = 3 ∨
      edgeCount (rightUnboundedSign s k) = 4 := by
  rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut]
  exact edgeCount_leftUnboundedSign_mem hs (negCut k)
private lemma card_filter_rightUnboundedSign_eq (s n : ℕ) :
    (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = n)).card =
      (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = n)).card := by
  have heq : Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = n) =
        (Finset.univ.filter
          (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = n)).image negCut := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut]
    refine ⟨fun h ↦ ⟨negCut k, h, negCut_negCut k⟩, ?_⟩; rintro ⟨k', hk', rfl⟩; rwa [negCut_negCut]
  rw [heq, Finset.card_image_of_injective _ (negCut_injective s)]
private lemma notMem_image_leftEmbedCut_of_nonneg {s : ℕ} (hs : 1 ≤ s) {S : Finset (KochCut s)}
    {k : KochCut (s + 1)} (hk : 0 ≤ k.1) : k ∉ S.image (leftEmbedCut hs) := by
  simp only [Finset.mem_image]; rintro ⟨k₀, -, rfl⟩; simp at hk; linarith [k₀.2.2]
/-- Exactly $s - 1$ cuts $k \in \mathrm{KochCut} s$ give a $4$-edge left-unbounded face. -/
theorem card_leftUnbounded_four_edges : ∀ {s : ℕ}, 1 ≤ s →
      (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 4)).card = s - 1
  | 0, hs => by omega
  | 1, _ => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _; rcases eq_leftmostCut_or_rightmostCut_one k with rfl | rfl
    exacts [by rw [edgeCount_leftUnboundedSign_one_neg_one]; decide,
      by rw [edgeCount_leftUnboundedSign_one_zero]; decide]
  | s + 2, _ => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    let k_zero : KochCut (s + 2) := rightEmbedCut hs (leftmostCut (s + 1))
    have hk_zero : k_zero.1 = 0 := (by simp [k_zero]); have hset : Finset.univ.filter
          (fun k : KochCut (s + 2) ↦ edgeCount (leftUnboundedSign (s + 2) k) = 4) =
        insert k_zero ((Finset.univ.filter (fun k₀ : KochCut (s + 1) ↦
              edgeCount (rightUnboundedSign (s + 1) k₀) = 4)).image (leftEmbedCut hs)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rcases exists_leftEmbedCut_or_rightEmbedCut hs k with ⟨k₀, rfl⟩ | ⟨k₀, rfl⟩
      · simp only [ne_of_val_ne (show (leftEmbedCut hs k₀).1 ≠ k_zero.1 by
          simp [hk_zero]; linarith [k₀.2.2]), false_or, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, (leftEmbedCut_injective hs).eq_iff, exists_eq_right,
          edgeCount_leftUnboundedSign_leftEmbedCut hs k₀]
      · have hk_ge : 0 ≤ (rightEmbedCut hs k₀).1 := (by simp; linarith [k₀.2.1])
        rcases eq_or_lt_of_le hk_ge with hk0 | hk_pos
        · rw [show rightEmbedCut hs k₀ = k_zero from Subtype.ext (by rw [← hk0, hk_zero])]
          simp [edgeCount_leftUnboundedSign_of_cut_zero hs hk_zero]
        · simp [ne_of_val_ne (show (rightEmbedCut hs k₀).1 ≠ k_zero.1 by omega),
            notMem_image_leftEmbedCut_of_nonneg hs hk_ge,
            edgeCount_leftUnboundedSign_of_cut_pos hs hk_pos]
    rw [hset, Finset.card_insert_of_notMem (notMem_image_leftEmbedCut_of_nonneg hs (by omega)),
      Finset.card_image_of_injective _ (leftEmbedCut_injective hs),
      card_filter_rightUnboundedSign_eq (s + 1) 4, card_leftUnbounded_four_edges hs]; omega
theorem card_rightUnbounded_four_edges {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = 4)).card =
      s - 1 := by rw [card_filter_rightUnboundedSign_eq s 4, card_leftUnbounded_four_edges hs]
/-- Exactly $1$ cut $k \in \mathrm{KochCut} s$ gives a $2$-edge left-unbounded face. -/
theorem card_leftUnbounded_two_edges : ∀ {s : ℕ}, 1 ≤ s →
      (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 2)).card = 1
  | 0, hs => by omega
  | 1, _ => by
    have hset : Finset.univ.filter (fun k : KochCut 1 ↦ edgeCount (leftUnboundedSign 1 k) = 2) =
          {leftmostCut 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases eq_leftmostCut_or_rightmostCut_one k with rfl | rfl
      · simp [edgeCount_leftUnboundedSign_one_neg_one]
      · rw [edgeCount_leftUnboundedSign_one_zero]
        exact ⟨by decide, fun h ↦ by have := congrArg Subtype.val h; revert this; decide⟩
    rw [hset, Finset.card_singleton]
  | s + 2, _ => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s; have hset : Finset.univ.filter
          (fun k : KochCut (s + 2) ↦ edgeCount (leftUnboundedSign (s + 2) k) = 2) =
        (Finset.univ.filter (fun k₀ : KochCut (s + 1) ↦
            edgeCount (rightUnboundedSign (s + 1) k₀) = 2)).image (leftEmbedCut hs) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases exists_leftEmbedCut_or_rightEmbedCut hs k with ⟨k₀, rfl⟩ | ⟨k₀, rfl⟩
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          (leftEmbedCut_injective hs).eq_iff, exists_eq_right,
          edgeCount_leftUnboundedSign_leftEmbedCut hs k₀]
      · have hk_ge : 0 ≤ (rightEmbedCut hs k₀).1 := (by simp; linarith [k₀.2.1])
        rcases eq_or_lt_of_le hk_ge with hk0 | hk_pos
        · simp [notMem_image_leftEmbedCut_of_nonneg hs hk_ge,
            edgeCount_leftUnboundedSign_of_cut_zero hs hk0.symm]
        · simp [notMem_image_leftEmbedCut_of_nonneg hs hk_ge,
            edgeCount_leftUnboundedSign_of_cut_pos hs hk_pos]
    rw [hset, Finset.card_image_of_injective _ (leftEmbedCut_injective hs),
      card_filter_rightUnboundedSign_eq (s + 1) 2, card_leftUnbounded_two_edges hs]
theorem card_rightUnbounded_two_edges {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = 2)).card = 1 := by
  rw [card_filter_rightUnboundedSign_eq s 2, card_leftUnbounded_two_edges hs]
/-- Exactly $2^s - s$ cuts $k \in \mathrm{KochCut} s$ give a $3$-edge left-unbounded face. -/
theorem card_leftUnbounded_three_edges {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 3)).card =
      2 ^ s - s := by
  have hdisj23 :
      Disjoint (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 2))
        (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 3)) :=
    Finset.disjoint_filter.mpr (by intros; omega)
  have hdisj23_4 : Disjoint
        (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 2) ∪
          Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 3))
        (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 4)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr (by intros; omega),
      Finset.disjoint_filter.mpr (by intros; omega)⟩
  have hunion : (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 2) ∪
        Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 3)) ∪
        Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 4) =
        Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases edgeCount_leftUnboundedSign_mem hs k with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj23_4, Finset.card_union_of_disjoint hdisj23,
    Finset.card_univ, card_kochCut hs, card_leftUnbounded_two_edges hs,
    card_leftUnbounded_four_edges hs] at hcard; omega
theorem card_rightUnbounded_three_edges {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = 3)).card =
      2 ^ s - s := by rw [card_filter_rightUnboundedSign_eq s 3, card_leftUnbounded_three_edges hs]
theorem edgeCount_leftUnboundedSign_rightmost {s : ℕ} (hs : 1 ≤ s) :
    edgeCount (leftUnboundedSign s (rightmostCut s)) = 3 := by
  rcases s with _ | _ | s₁
  · omega
  · exact edgeCount_leftUnboundedSign_one_zero
  · have hs₁ : 1 ≤ s₁ + 1 := Nat.succ_pos s₁; refine edgeCount_leftUnboundedSign_of_cut_pos hs₁ ?_
    simp only [coe_rightmostCut, halfPow_succ hs₁]; linarith [halfPow_pos (s₁ + 1)]
theorem edgeCount_rightUnboundedSign_leftmost {s : ℕ} (hs : 1 ≤ s) :
    edgeCount (rightUnboundedSign s (leftmostCut s)) = 3 := by
  rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, negCut_leftmostCut,
    edgeCount_leftUnboundedSign_rightmost hs]
theorem edgeCount_leftUnboundedSign_leftmost {s : ℕ} (hs : 2 ≤ s) :
    edgeCount (leftUnboundedSign s (leftmostCut s)) = 3 := by
  rcases s with _ | s₀
  · omega
  · have hs₀ : 1 ≤ s₀ := (by omega)
    rw [show leftmostCut (s₀ + 1) = leftEmbedCut hs₀ (leftmostCut s₀) by
        ext; simp [halfPow_succ hs₀]; ring,
      edgeCount_leftUnboundedSign_leftEmbedCut hs₀, edgeCount_rightUnboundedSign_leftmost hs₀]
theorem edgeCount_rightUnboundedSign_rightmost {s : ℕ} (hs : 2 ≤ s) :
    edgeCount (rightUnboundedSign s (rightmostCut s)) = 3 := by
  rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, negCut_rightmostCut,
    edgeCount_leftUnboundedSign_leftmost hs]
/-- **Projective Pairing Property at Infinity ($s \ge 3$)**: for every cut
$k \in \mathrm{KochCut} s$ with $s \ge 3$, at least one of the two opposite unbounded faces
`leftUnboundedSign s k` and `rightUnboundedSign s k` has $3$ edges. -/
theorem edgeCount_leftUnboundedSign_or_rightUnboundedSign_eq_three {s : ℕ} (hs : 3 ≤ s)
    (k : KochCut s) :
    edgeCount (leftUnboundedSign s k) = 3 ∨ edgeCount (rightUnboundedSign s k) = 3 := by
  rcases s with _ | s₀
  · omega
  · have hs₀ : 2 ≤ s₀ := (by omega); have hs₀' : 1 ≤ s₀ := (by omega); by_cases hk_pos : 0 < k.1
    · exact Or.inl (edgeCount_leftUnboundedSign_of_cut_pos hs₀' hk_pos)
    · by_cases hk0 : k.1 = 0
      · right; rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut,
          show negCut k = leftEmbedCut hs₀' (rightmostCut s₀) by ext; simp [hk0],
          edgeCount_leftUnboundedSign_leftEmbedCut hs₀', edgeCount_rightUnboundedSign_rightmost hs₀]
      · by_cases hk_neg1 : k.1 = -1
        · left; rw [show k = leftEmbedCut hs₀' (rightmostCut s₀) by ext; simp [hk_neg1],
            edgeCount_leftUnboundedSign_leftEmbedCut hs₀',
            edgeCount_rightUnboundedSign_rightmost hs₀]
        · right; rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut]
          exact edgeCount_leftUnboundedSign_of_cut_pos hs₀' (by simp; omega)
end Papers.arxiv_2302_14125
