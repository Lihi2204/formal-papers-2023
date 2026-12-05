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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2302_14125.InfiniteFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Finite Faces, Four-Quadrant Classification, Pentagon Recurrence, and Sign-Vector Categorization

Formalizes the recursive structure and edge counts of all finite 2D faces of $K^*_s$, the pentagon
recurrence $N_s = 2 N_{s-1} + 1 + 2(s - 2) = 3 \cdot 2^{s-1} - 2s - 1$, emptiness of $-\sigma$ for
finite faces, and the sign-vector bridge for Lemma 1 (`lem:faces`) in `arXiv:2302.14125v1`.

## Main declarations

- `Papers.arxiv_2302_14125.IsFiniteFaceSign`
- `Papers.arxiv_2302_14125.edgeCount_mem_of_isFiniteFaceSign`
- `Papers.arxiv_2302_14125.numFinitePentagons`
- `Papers.arxiv_2302_14125.numFinitePentagons_succ`
- `Papers.arxiv_2302_14125.card_finitePentagonFinset`
- `Papers.arxiv_2302_14125.edgeFinset_neg_eq_empty_of_isFiniteFaceSign`
- `Papers.arxiv_2302_14125.lemma_1_faces_sign`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", , lines 136–146 and 258–264).

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2302_14125
open Bornology EuclideanSpace Finset HyperplaneArrangement
/-! ### 1. Finite face sign vectors `IsFiniteFaceSign` and cross-copy forbidden triples -/
private lemma neg_signType_ne_zero {x : SignType} (hx : x ≠ 0) : -x ≠ 0 :=
    by cases x <;> first | (exact (hx rfl).elim) | decide
lemma IsStrictSignVector.neg {s : ℕ} {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) :
    IsStrictSignVector (-σ) := fun i ↦ neg_signType_ne_zero (hσ i)
/-- Combinatorial characterization of the sign vector $\sigma$ of a finite 2D face of $K^*_s$. -/
def IsFiniteFaceSign (s : ℕ) (σ : KochIndex s → SignType) : Prop := IsStrictSignVector σ ∧
    (edgeFinset σ).Nonempty ∧ σ ≠ topSign s ∧ σ ≠ botSign s ∧ (∀ k : KochCut s, σ ≠
    leftUnboundedSign s k) ∧ (∀ k : KochCut s, σ ≠ rightUnboundedSign s k)
instance instDecidableIsFiniteFaceSign (s : ℕ) (σ : KochIndex s → SignType) : Decidable
    (IsFiniteFaceSign s σ) := by unfold IsFiniteFaceSign; infer_instance
theorem isFiniteFaceSign_iff_nonempty_and_isBounded {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat :
    IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) :
    IsFiniteFaceSign s σ ↔ (faceOfSign (dualKochArrangement ε s) σ).Nonempty ∧ Bornology.IsBounded
    (faceOfSign (dualKochArrangement ε s) σ) := ⟨fun ⟨_, hne, hntop, hnbot, hnL, hnR⟩ ↦
  (by have hne' := (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ).mpr hne; exact ⟨hne',
        (isBounded_faceOfSign_iff hs hflat hσ hne').mpr ⟨hntop, hnbot, hnL, hnR⟩⟩), fun ⟨hne, hbd⟩ ↦
  (by obtain ⟨hntop, hnbot, hnL, hnR⟩ := (isBounded_faceOfSign_iff hs hflat hσ hne).mp hbd; exact
        ⟨hσ, (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ).mp hne, hntop, hnbot, hnL,
        hnR⟩)⟩
private lemma isFiniteFaceSign_comp_negIndex_of {s : ℕ} {σ : KochIndex s → SignType} (h :
    IsFiniteFaceSign s σ) : IsFiniteFaceSign s (fun m ↦ σ (negIndex m)) := by
  rcases h with ⟨hσ, hne, hntop, hnbot, hnL, hnR⟩; refine ⟨fun i ↦ hσ (negIndex i),
    by rw [edgeFinset_comp_negIndex]; exact hne.image negIndex,
    fun heq ↦ hntop (funext fun i ↦ by simpa using congrFun heq (negIndex i)),
    fun heq ↦ hnbot (funext fun i ↦ by simpa using congrFun heq (negIndex i)),
    fun k heq ↦ hnR (negCut k) (funext fun i ↦ ?_), fun k heq ↦ hnL (negCut k) (funext fun i ↦ ?_)⟩
  exacts [by have h1 := congrFun heq (negIndex i); have h2 := congrFun
               (rightUnboundedSign_eq_leftUnboundedSign_negCut s (negCut k)) i
             rw [negIndex_negIndex] at h1; rw [negCut_negCut] at h2; exact h1.trans h2.symm,
    by have h1 := congrFun heq (negIndex i); have h2 := congrFun
         (rightUnboundedSign_eq_leftUnboundedSign_negCut s k) (negIndex i)
       rw [negIndex_negIndex] at h1 h2; exact h1.trans h2]
theorem isFiniteFaceSign_comp_negIndex_iff (s : ℕ) (σ : KochIndex s → SignType) : IsFiniteFaceSign s
    (fun m ↦ σ (negIndex m)) ↔ IsFiniteFaceSign s σ := ⟨fun h ↦
    by simpa using isFiniteFaceSign_comp_negIndex_of h, isFiniteFaceSign_comp_negIndex_of⟩
private lemma isFiniteFaceSign_of_rightEndpoint_pos {s : ℕ} {σ : KochIndex s → SignType} (hσ :
    IsStrictSignVector σ) (hne : (edgeFinset σ).Nonempty) (hR : σ (rightEndpoint s) = 1) {a b :
    KochIndex s} (hab : a < b) (ha : σ a = 1) (hb : σ b = -1) : IsFiniteFaceSign s σ := by
  refine ⟨hσ, hne, fun h ↦ by simpa using (congrFun h b).symm.trans hb,
    fun h ↦ by simpa using (congrFun h (rightEndpoint s)).symm.trans hR, fun k h ↦ ?_,
    fun k h ↦ (by have h1 := (congrFun h (rightEndpoint s)).symm.trans hR
                  simp [not_le.mpr k.2.2] at h1)⟩
  have ha' := (congrFun h a).symm.trans ha; have hb' := (congrFun h b).symm.trans hb; change a.1 <
    b.1 at hab; by_cases hka : a.1 ≤ k.1 <;> [simp [hka] at ha';
      simp [show ¬ b.1 ≤ k.1 by omega] at hb']
theorem not_neg_pos_neg_of_kochOrderType_pos {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex s → SignType} (hσ :
    IsStrictSignVector σ) (hne : (edgeFinset σ).Nonempty) {i j k : KochIndex s} (hij : i < j) (hjk :
    j < k) (hko : kochOrderType s i.1 j.1 k.1 = 1) (hi : σ i = -1) (hj : σ j = 1) (hk : σ k = -1) :
    False := by
  have hflat := isSufficientlyFlat_defaultKochSchedule s; obtain ⟨q, hq⟩ :=
    (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ).mpr hne; exact
    not_nonpos_nonneg_nonpos_of_kochOrderType_pos hs hflat hij hjk hko q (sign_eq_neg_one_iff.mp
    ((congrFun hq i).trans hi)).le (sign_eq_one_iff.mp ((congrFun hq j).trans hj)).le
    (sign_eq_neg_one_iff.mp ((congrFun hq k).trans hk)).le
theorem not_pos_neg_pos_of_kochOrderType_neg {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex s → SignType} (hσ :
    IsStrictSignVector σ) (hne : (edgeFinset σ).Nonempty) {i j k : KochIndex s} (hij : i < j) (hjk :
    j < k) (hko : kochOrderType s i.1 j.1 k.1 = -1) (hi : σ i = 1) (hj : σ j = -1) (hk : σ k = 1) :
    False := by
  have hflat := isSufficientlyFlat_defaultKochSchedule s; obtain ⟨q, hq⟩ :=
    (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ).mpr hne; exact
    not_nonneg_nonpos_nonneg_of_kochOrderType_neg hs hflat hij hjk hko q (sign_eq_one_iff.mp
    ((congrFun hq i).trans hi)).le (sign_eq_neg_one_iff.mp ((congrFun hq j).trans hj)).le
    (sign_eq_one_iff.mp ((congrFun hq k).trans hk)).le
theorem not_cross_neg_pos_neg {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex (s + 1) → SignType} (hσ :
    IsStrictSignVector σ) (hne : (edgeFinset σ).Nonempty) {i j k : KochIndex (s + 1)} (hij : i < j)
    (hjk : j < k) (hi0 : i.1 < 0) (hk0 : 0 < k.1) (hi : σ i = -1) (hj : σ j = 1) (hk : σ k = -1) :
    False := not_neg_pos_neg_of_kochOrderType_pos (by omega) hσ hne hij hjk
    (kochOrderType_succ_of_cross hs hi0 hk0) hi hj hk
/-! ### 2. Base case $s = 1$ -/
/-- Sign vector of the unique bounded triangular face of $K^*_1$: $-1$ at $0$, $+1$ at $\pm 1$. -/
def finiteTriangleSignOne : KochIndex 1 → SignType := fun i ↦ if i.1 = 0 then -1 else 1
theorem isFiniteFaceSign_one_iff (σ : KochIndex 1 → SignType) : IsFiniteFaceSign 1 σ ↔ σ =
    finiteTriangleSignOne := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; decide⟩; have heq : σ = fun i ↦ if i = leftEndpoint 1
    then σ (leftEndpoint 1) else if i = midPoint 1 then σ (midPoint 1) else σ (rightEndpoint 1) :=
    funext fun i ↦ (by rcases eq_leftEndpoint_or_midPoint_or_rightEndpoint_one i with
      rfl | rfl | rfl <;> simp [Subtype.ext_iff])
  rcases h.1.eq_one_or_neg_one (leftEndpoint 1) with hL | hL <;>
    rcases h.1.eq_one_or_neg_one (midPoint 1) with hM | hM <;>
    rcases h.1.eq_one_or_neg_one (rightEndpoint 1) with hR | hR <;>
    (rw [heq, hL, hM, hR] at h ⊢; revert h; decide)
theorem edgeFinset_finiteTriangleSignOne : edgeFinset finiteTriangleSignOne = {leftEndpoint 1,
    midPoint 1, rightEndpoint 1} := by decide
theorem edgeCount_finiteTriangleSignOne : edgeCount finiteTriangleSignOne = 3 := by decide
/-! ### 3. Inductive constructors at level $s + 1$ ($s \ge 1$) and their edge counts -/
/-- The Koch index $-1 \in \mathrm{KochIndex}(s + 1)$ for $s \ge 1$. -/
def negOneIndex {s : ℕ} (hs : 1 ≤ s) : KochIndex (s + 1) := ⟨-1,
    by linarith [halfPow_pos s, halfPow_succ hs], by linarith [halfPow_pos (s + 1)]⟩
/-- The Koch index $+1 \in \mathrm{KochIndex}(s + 1)$ for $s \ge 1$. -/
def posOneIndex {s : ℕ} (hs : 1 ≤ s) : KochIndex (s + 1) := ⟨1, by linarith [halfPow_pos (s + 1)],
    by linarith [halfPow_pos s, halfPow_succ hs]⟩
@[simp] lemma coe_negOneIndex {s : ℕ} (hs : 1 ≤ s) : (negOneIndex hs : ℤ) = -1 := rfl
@[simp] lemma coe_posOneIndex {s : ℕ} (hs : 1 ≤ s) : (posOneIndex hs : ℤ) = 1 := rfl
@[simp] lemma negIndex_negOneIndex {s : ℕ} (hs : 1 ≤ s) :
    negIndex (negOneIndex hs) = posOneIndex hs := rfl
@[simp] lemma negIndex_posOneIndex {s : ℕ} (hs : 1 ≤ s) :
    negIndex (posOneIndex hs) = negOneIndex hs := rfl
private lemma ne_of_val_ne {p : ℤ → Prop} {a b : Subtype p} (h : a.1 ≠ b.1) : a ≠ b :=
    fun heq ↦ h (congrArg Subtype.val heq)
private lemma kochOrderType_of_cross {s : ℕ} {a b c : ℤ} (ha : a < 0) (hc : 0 < c) :
    kochOrderType s a b c = 1 :=
  by rcases s with _ | _ | s; exacts [rfl, rfl, kochOrderType_succ_of_cross (Nat.succ_pos s) ha hc]
private lemma not_hasEdgeAlong_of_cross {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex (s + 1) → SignType} {i m
    m' : KochIndex (s + 1)} (hm : IsLeftBoundIndex σ i m) (hm' : IsRightBoundIndex σ i m') (hm'_neg
    : m'.1 < 0) (hpos : 0 < i.1 ∨ 0 < m.1) (hlt : m'.1 < m.1) : ¬ HasEdgeAlong σ i := by
  intro hedge; have h1 := hedge m m' hm hm'; rw [sortedOrderType_succ_of_cross hs (Or.inr (Or.inr
    hm'_neg)) (hpos.elim Or.inl (Or.inr ∘ Or.inl)), sign_neg (sub_neg.mpr hlt)] at h1; nomatch h1
/-- Sign vector of the central bounded pentagon of $K^*_s$ ($s \ge 2$): $-1$ at $0$ and $+1$
elsewhere. -/
def centralPentagonSign (s : ℕ) : KochIndex s → SignType := fun i ↦ if i.1 = 0 then -1 else 1
lemma isStrictSignVector_centralPentagonSign (s : ℕ) : IsStrictSignVector (centralPentagonSign s) :=
    fun _ ↦ by unfold centralPentagonSign; split_ifs <;> decide
private lemma centralPentagonSign_eq_neg_one_iff {s : ℕ} (i : KochIndex s) : centralPentagonSign s i
    = -1 ↔ i.1 = 0 := by unfold centralPentagonSign; split_ifs <;> simp [*]
private lemma centralPentagonSign_eq_one_iff {s : ℕ} (i : KochIndex s) : centralPentagonSign s i = 1
    ↔ i.1 ≠ 0 := by unfold centralPentagonSign; split_ifs <;> simp [*]
lemma centralPentagonSign_comp_negIndex (s : ℕ) : (fun m ↦ centralPentagonSign s (negIndex m)) =
    centralPentagonSign s := by funext m; simp [centralPentagonSign]
/-- Sign vector of the $(a, b)$-grid quadrangle in the central region of $K^*_s$: $-1$ on
$(-a, b)$ and $+1$ elsewhere. -/
def centralGridSign (s : ℕ) (a b : ℤ) : KochIndex s → SignType := fun m ↦ if -a < m.1 ∧ m.1 < b then
    -1 else 1
lemma isStrictSignVector_centralGridSign (s : ℕ) (a b : ℤ) : IsStrictSignVector (centralGridSign s a
    b) := fun _ ↦ by unfold centralGridSign; split_ifs <;> decide
private lemma centralGridSign_eq_neg_one_iff {s : ℕ} (a b : ℤ) (m : KochIndex s) : centralGridSign s
    a b m = -1 ↔ -a < m.1 ∧ m.1 < b := by unfold centralGridSign; split_ifs with h <;> simp [h]
private lemma centralGridSign_eq_one_iff {s : ℕ} (a b : ℤ) (m : KochIndex s) : centralGridSign s a b
    m = 1 ↔ ¬ (-a < m.1 ∧ m.1 < b) := by unfold centralGridSign; split_ifs with h <;> simp [h]
lemma centralGridSign_comp_negIndex (s : ℕ) (a b : ℤ) : (fun m ↦ centralGridSign s a b (negIndex m))
    = centralGridSign s b a :=
    by funext m; unfold centralGridSign; split_ifs <;> first | rfl | (exfalso; simp at *; omega)
private lemma hasEdgeAlong_centralGridSign_of_eq {s : ℕ} (hs : 1 ≤ s) {a b : ℤ} (ha : 1 ≤ a) (hb : 1
    ≤ b) (hab : b = 1 ∨ 2 ≤ a) {i : KochIndex (s + 1)} (hi : i.1 = -a ∨ i.1 = -a + 1) : HasEdgeAlong
    (centralGridSign (s + 1) a b) i := by
  intro m m' hm hm'; have hm_lt : m.1 < b := hm.elim (fun ⟨hlt, _⟩ ↦
    by change m.1 < i.1 at hlt; omega) fun ⟨_, hneg⟩ ↦ ((centralGridSign_eq_neg_one_iff a b m).mp
    hneg).2; have hm'_ge : b ≤ m'.1 := hm'.elim (fun ⟨hlt, hneg⟩ ↦ by
      have := ((centralGridSign_eq_neg_one_iff a b m').mp hneg).1; change m'.1 < i.1 at hlt; omega)
    fun ⟨hgt, hpos⟩ ↦ (by have := (centralGridSign_eq_one_iff a b m').mp hpos
                          change i.1 < m'.1 at hgt; omega); have hne : m.1 ≠ i.1 := fun h ↦ hm.ne
    (Subtype.ext h); have hcross : i.1 < 0 ∨ m.1 < 0 := (by omega); rw
    [sortedOrderType_succ_of_cross hs (hcross.elim Or.inl (Or.inr ∘ Or.inl))
    (Or.inr (Or.inr (by omega))), sign_pos (by omega)]
private lemma hasEdgeAlong_centralPentagonSign_of_nonpos {s : ℕ} (hs : 1 ≤ s) {i : KochIndex (s +
    1)} (hi : i.1 ≤ 0) : HasEdgeAlong (centralPentagonSign (s + 1)) i ↔ i.1 = -halfPow (s + 1) ∨ i.1
    = -1 ∨ i.1 = 0 := by
  refine ⟨fun hedge ↦ ?_, ?_⟩
  · by_contra! hne; rcases hne with ⟨hL, hN1, hM⟩; have hi_lo : -halfPow (s + 1) < i.1 :=
      lt_of_le_of_ne i.2.1 (Ne.symm hL); have hi_hi : i.1 < -1 := by omega
    have hpow2 : 2 ≤ halfPow s := (by linarith [halfPow_succ hs]); have h1 := hedge (leftEndpoint (s
      + 1)) (negOneIndex hs) (Or.inl ⟨hi_lo, (centralPentagonSign_eq_one_iff _).mpr
      (by simp; omega)⟩) (Or.inr ⟨hi_hi, (centralPentagonSign_eq_one_iff _).mpr (by simp)⟩); change
      sortedOrderType (s + 1) i.1 (-halfPow (s + 1)) (-1) = SignType.sign (-1 - -halfPow (s + 1))
      at h1; rw [sortedOrderType_swap_first, sortedOrderType_of_lt _ hi_lo hi_hi,
      kochOrderType_succ_of_le_zero hs (by omega), kochOrderType_of_cross
      (by linarith [halfPow_pos s, halfPow_succ hs]) (by omega), sign_pos (by omega)] at h1; nomatch
      h1
  · rintro (hL | h10)
    · rw [show i = leftEndpoint (s + 1) from Subtype.ext hL]; intro m m' hm hm'; have hm0 : m.1 = 0
        := hm.elim (fun ⟨hlt, _⟩ ↦ (not_lt_of_ge m.2.1 hlt).elim) fun ⟨_, hneg⟩ ↦
        (centralPentagonSign_eq_neg_one_iff m).mp hneg; have hm'_gt : -halfPow (s + 1) < m'.1 ∧ m'.1
        ≠ 0 := hm'.elim (fun ⟨hlt, _⟩ ↦ (not_lt_of_ge m'.2.1 hlt).elim) fun ⟨hgt, hpos⟩ ↦ ⟨hgt,
        (centralPentagonSign_eq_one_iff m').mp hpos⟩; rcases lt_or_gt_of_ne hm'_gt.2 with hm'_neg |
        hm'_pos
      exacts [by rw [coe_leftEndpoint, hm0, sortedOrderType_swap_last, sortedOrderType_of_lt _
          hm'_gt.1 hm'_neg, kochOrderType_succ_of_le_zero hs le_rfl, kochOrderType_of_cross
          (by linarith [halfPow_pos s, halfPow_succ hs]) (by linarith [halfPow_pos s]), sign_neg
          (by omega)],
        by rw [sortedOrderType_succ_of_cross hs (Or.inl (by simp [halfPow_pos (s + 1)])) (Or.inr
          (Or.inr hm'_pos)), hm0, sign_pos (by omega)]]
    · rw [show centralPentagonSign (s + 1) = centralGridSign (s + 1) 1 1
        by funext m; unfold centralPentagonSign centralGridSign; split_ifs <;> first | rfl | omega];
        exact hasEdgeAlong_centralGridSign_of_eq hs le_rfl le_rfl (Or.inl rfl) (by omega)
theorem hasEdgeAlong_centralPentagonSign_iff {s : ℕ} (hs : 1 ≤ s) (i : KochIndex (s + 1)) :
    HasEdgeAlong (centralPentagonSign (s + 1)) i ↔ i = leftEndpoint (s + 1) ∨ i = negOneIndex hs ∨
      i = midPoint (s + 1) ∨ i = posOneIndex hs ∨ i = rightEndpoint (s + 1) := by
  simp only [Subtype.ext_iff, coe_leftEndpoint, coe_negOneIndex, coe_midPoint, coe_posOneIndex,
    coe_rightEndpoint]; by_cases hi : i.1 ≤ 0
  · rw [hasEdgeAlong_centralPentagonSign_of_nonpos hs hi]; have := halfPow_pos (s + 1); omega
  · have hsymm := hasEdgeAlong_comp_negIndex_iff (s + 1) (centralPentagonSign (s + 1)) i; rw
      [centralPentagonSign_comp_negIndex] at hsymm; rw [hsymm,
      hasEdgeAlong_centralPentagonSign_of_nonpos hs (by simp; omega)]; simp only [coe_negIndex];
      have := halfPow_pos (s + 1); omega
theorem edgeFinset_centralPentagonSign {s : ℕ} (hs : 1 ≤ s) : edgeFinset (centralPentagonSign (s +
    1)) = {leftEndpoint (s + 1), negOneIndex hs, midPoint (s + 1), posOneIndex hs, rightEndpoint (s
    + 1)} := by ext i; simp [hasEdgeAlong_centralPentagonSign_iff hs]
theorem edgeCount_centralPentagonSign {s : ℕ} (hs : 1 ≤ s) : edgeCount (centralPentagonSign (s + 1))
    = 5 := by
  have h2 : 2 ≤ halfPow (s + 1) := by linarith [halfPow_pos s, halfPow_succ hs]
  rw [edgeCount_def, edgeFinset_centralPentagonSign hs,
    card_insert_of_notMem (by simp [Subtype.ext_iff]; omega),
    card_insert_of_notMem (by simp [Subtype.ext_iff]; omega), card_insert_of_notMem
    (by simp [Subtype.ext_iff]; omega), card_insert_of_notMem (by simp [Subtype.ext_iff]; omega),
    card_singleton]
theorem isFiniteFaceSign_centralPentagonSign {s : ℕ} (hs : 1 ≤ s) : IsFiniteFaceSign (s + 1)
    (centralPentagonSign (s + 1)) := isFiniteFaceSign_of_rightEndpoint_pos
    (isStrictSignVector_centralPentagonSign (s + 1)) ⟨midPoint (s + 1),
    by simp [edgeFinset_centralPentagonSign hs]⟩ ((centralPentagonSign_eq_one_iff _).mpr
    (by simp; linarith [halfPow_pos (s + 1)])) (show leftEndpoint (s + 1) < midPoint (s + 1) by
      change -halfPow (s + 1) < 0; linarith [halfPow_pos (s + 1)])
    ((centralPentagonSign_eq_one_iff _).mpr (by simp; linarith [halfPow_pos (s + 1)]))
    ((centralPentagonSign_eq_neg_one_iff _).mpr rfl)
private lemma hasEdgeAlong_centralGridSign_of_nonpos {s : ℕ} (hs : 1 ≤ s) {a b : ℤ}
    (ha : 2 ≤ a ∧ a ≤ halfPow (s + 1)) (hb : 2 ≤ b ∧ b ≤ halfPow (s + 1)) {i : KochIndex (s + 1)}
    (hi : i.1 ≤ 0) : HasEdgeAlong (centralGridSign (s + 1) a b) i ↔ i.1 = -a ∨ i.1 = -a + 1 := by
  let σ := centralGridSign (s + 1) a b; refine ⟨fun hedge ↦ ?_, hasEdgeAlong_centralGridSign_of_eq
    hs (by omega) (by omega) (Or.inr ha.1)⟩; by_contra! hne; rcases hne with ⟨hna, hna1⟩; have hmL :
    IsLeftBoundIndex σ i (posOneIndex hs) := Or.inr ⟨by change i.1 < 1; omega,
    (centralGridSign_eq_neg_one_iff a b _).mpr (by simp; omega)⟩; by_cases hlt : i.1 < -a
  · let m' : KochIndex (s + 1) := ⟨-a, by omega, by omega⟩; exact not_hasEdgeAlong_of_cross hs hmL
      (Or.inr ⟨hlt, (centralGridSign_eq_one_iff a b m').mpr (by dsimp [m']; omega)⟩)
      (by dsimp [m']; omega) (Or.inr (by simp)) (by dsimp [m']; omega) hedge
  · let m' : KochIndex (s + 1) := ⟨-a + 1, by omega, by omega⟩; exact not_hasEdgeAlong_of_cross hs
      hmL (Or.inl ⟨by change -a + 1 < i.1; omega, (centralGridSign_eq_neg_one_iff a b m').mpr
      (by dsimp [m']; omega)⟩) (by dsimp [m']; omega) (Or.inr (by simp)) (by dsimp [m']; omega)
      hedge
theorem hasEdgeAlong_centralGridSign_iff {s : ℕ} (hs : 1 ≤ s) {a b : ℤ}
    (ha : 2 ≤ a ∧ a ≤ halfPow (s + 1)) (hb : 2 ≤ b ∧ b ≤ halfPow (s + 1)) (i : KochIndex (s + 1)) :
    HasEdgeAlong (centralGridSign (s + 1) a b) i ↔
      i.1 = -a ∨ i.1 = -a + 1 ∨ i.1 = b - 1 ∨ i.1 = b := by
  by_cases hi : i.1 ≤ 0
  · rw [hasEdgeAlong_centralGridSign_of_nonpos hs ha hb hi]; omega
  · have hsymm := hasEdgeAlong_comp_negIndex_iff (s + 1) (centralGridSign (s + 1) b a) i; rw
      [centralGridSign_comp_negIndex] at hsymm; rw [hsymm, hasEdgeAlong_centralGridSign_of_nonpos hs
      hb ha (by simp; omega)]; simp only [coe_negIndex]; omega
theorem edgeFinset_centralGridSign {s : ℕ} (hs : 1 ≤ s) {a b : ℤ} (ha : 2 ≤ a ∧ a ≤ halfPow (s + 1))
    (hb : 2 ≤ b ∧ b ≤ halfPow (s + 1)) : edgeFinset (centralGridSign (s + 1) a b) = {⟨-a, by omega,
    by omega⟩, ⟨-a + 1, by omega, by omega⟩, ⟨b - 1, by omega, by omega⟩, ⟨b, by omega, by omega⟩}
    := by ext i; simp [hasEdgeAlong_centralGridSign_iff hs ha hb, Subtype.ext_iff]
theorem edgeCount_centralGridSign {s : ℕ} (hs : 1 ≤ s) {a b : ℤ} (ha : 2 ≤ a ∧ a ≤ halfPow (s + 1))
    (hb : 2 ≤ b ∧ b ≤ halfPow (s + 1)) : edgeCount (centralGridSign (s + 1) a b) = 4 := by
  rw [edgeCount_def, edgeFinset_centralGridSign hs ha hb, card_insert_of_notMem
    (by simp [Subtype.ext_iff]; omega), card_insert_of_notMem (by simp [Subtype.ext_iff]; omega),
    card_insert_of_notMem (by simp [Subtype.ext_iff]), card_singleton]
theorem isFiniteFaceSign_centralGridSign {s : ℕ} (hs : 1 ≤ s) {a b : ℤ} (ha : 2 ≤ a ∧ a ≤ halfPow (s
    + 1)) (hb : 2 ≤ b ∧ b ≤ halfPow (s + 1)) : IsFiniteFaceSign (s + 1) (centralGridSign (s + 1) a
    b) := isFiniteFaceSign_of_rightEndpoint_pos (isStrictSignVector_centralGridSign (s + 1) a b)
    ⟨⟨-a, by omega, by omega⟩, by simp [edgeFinset_centralGridSign hs ha hb]⟩
    ((centralGridSign_eq_one_iff a b _).mpr (by simp; omega)) (show leftEndpoint (s + 1) < midPoint
    (s + 1) by change -halfPow (s + 1) < 0; omega) ((centralGridSign_eq_one_iff a b _).mpr
    (by simp; omega)) ((centralGridSign_eq_neg_one_iff a b _).mpr (by simp; omega))
/-- Sign vector in $K^*_{s+1}$ lifting a flipped copy of $\sigma_L$ in the left sub-arrangement
$\overline{K^*_s}$ and setting all lines $i > 0$ to $+1$. -/
def leftLiftSign {s : ℕ} (hs : 1 ≤ s) (σ_L : KochIndex s → SignType) : KochIndex (s + 1) → SignType
    := fun i ↦ if hi : i.1 ≤ 0 then -σ_L ⟨i.1 + halfPow s, by linarith [i.2.1, halfPow_succ hs],
    by linarith⟩ else 1
/-- Reflection of `leftLiftSign` into the right sub-arrangement $\overline{K^*_s}$ via
`negIndex`. -/
def rightLiftSign {s : ℕ} (hs : 1 ≤ s) (σ_L : KochIndex s → SignType) : KochIndex (s + 1) → SignType
    := fun i ↦ leftLiftSign hs σ_L (negIndex i)
@[simp] lemma leftLiftSign_leftEmbed {s : ℕ} (hs : 1 ≤ s) (σ_L : KochIndex s → SignType)
    (i₀ : KochIndex s) : leftLiftSign hs σ_L (leftEmbed hs i₀) = -σ_L i₀ := by
  unfold leftLiftSign; split_ifs with hi
  exacts [by congr 2; ext; simp, (hi (by simp; linarith [i₀.2.2])).elim]
lemma leftLiftSign_of_pos {s : ℕ} (hs : 1 ≤ s) (σ_L : KochIndex s → SignType)
    {i : KochIndex (s + 1)} (hi : 0 < i.1) : leftLiftSign hs σ_L i = 1 :=
  by unfold leftLiftSign; split_ifs with h; exacts [by omega, rfl]
lemma isStrictSignVector_leftLiftSign {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ_L) : IsStrictSignVector (leftLiftSign hs σ_L) :=
  fun _ ↦ by unfold leftLiftSign; split_ifs with hi; exacts [neg_signType_ne_zero (hσ _), by decide]
lemma leftLiftSign_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (leftLiftSign hs) :=
  fun _ _ h ↦ funext fun i₀ ↦ by simpa using congrFun h (leftEmbed hs i₀)
private lemma sign_neg_int' (x : ℤ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt <;> [
    (rw [sign_pos (neg_pos.mpr hlt), sign_neg hlt]; rfl); simp;
    rw [sign_neg (neg_lt_zero.mpr hgt), sign_pos hgt]]
theorem hasEdgeAlong_leftLiftSign_leftEmbed_iff {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ_L) (i₀ : KochIndex s) : HasEdgeAlong (leftLiftSign hs σ_L) (leftEmbed
    hs i₀) ↔ HasEdgeAlong σ_L i₀ := by
  let σ := leftLiftSign hs σ_L; have hi_le : (leftEmbed hs i₀).1 ≤ 0 := (by simp; linarith [i₀.2.2])
  have hlt (a b : KochIndex s) : leftEmbed hs a < leftEmbed hs b ↔ a < b :=
    (by change a.1 - halfPow s < b.1 - halfPow s ↔ a.1 < b.1; omega); have hL (m₀ : KochIndex s) :
    IsLeftBoundIndex σ (leftEmbed hs i₀) (leftEmbed hs m₀) ↔ IsRightBoundIndex σ_L i₀ m₀ :=
    (by dsimp only [σ]; rw [isLeftBoundIndex_iff, isRightBoundIndex_iff, hlt, hlt,
          leftLiftSign_leftEmbed]
        rcases hσ.eq_one_or_neg_one m₀ with h1 | h1 <;> rw [h1] <;> simp [or_comm])
  have hR (m₀' : KochIndex s) :
    IsRightBoundIndex σ (leftEmbed hs i₀) (leftEmbed hs m₀') ↔ IsLeftBoundIndex σ_L i₀ m₀' :=
    (by dsimp only [σ]; rw [isRightBoundIndex_iff, isLeftBoundIndex_iff, hlt, hlt,
          leftLiftSign_leftEmbed]
        rcases hσ.eq_one_or_neg_one m₀' with h1 | h1 <;> rw [h1] <;> simp [or_comm])
  have hord (a b :
    KochIndex s) : (sortedOrderType (s + 1) (leftEmbed hs i₀).1 (leftEmbed hs a).1 (leftEmbed hs
    b).1 = SignType.sign ((leftEmbed hs b).1 - (leftEmbed hs a).1)) ↔ sortedOrderType s i₀.1 b.1 a.1
    = SignType.sign (a.1 - b.1) := by
      rw [sortedOrderType_succ_of_le_zero hs hi_le (by simp; linarith [a.2.2])
        (by simp; linarith [b.2.2]), sortedOrderType_swap_last]; simp only [coe_leftEmbed,
        sub_add_cancel, show b.1 - halfPow s - (a.1 - halfPow s) = -(a.1 - b.1) by ring,
        sign_neg_int', neg_inj]
  refine ⟨fun h m₀ m₀' hm₀ hm₀' ↦ (hord m₀' m₀).mp (h _ _ ((hL m₀').mpr hm₀') ((hR m₀).mpr hm₀)),
    fun h m m' hm hm' ↦ ?_⟩; have hm_le : m.1 ≤ 0 := hm.elim (fun ⟨hlt', _⟩ ↦
    by change m.1 < (leftEmbed hs i₀).1 at hlt'; omega) fun ⟨_, hneg⟩ ↦ le_of_not_gt fun hgt ↦
    (by rw [leftLiftSign_of_pos hs σ_L hgt] at hneg; nomatch hneg); have hneg_im : (leftEmbed hs
    i₀).1 < 0 ∨ m.1 < 0 :=
    (by have hne : m.1 ≠ (leftEmbed hs i₀).1 := fun heq ↦ hm.ne (Subtype.ext heq); omega); obtain
    ⟨m₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hm_le; by_cases hm'_le : m'.1 ≤ 0
  · obtain ⟨m₀', rfl⟩ := exists_leftEmbed_of_nonpos hs hm'_le; exact (hord m₀ m₀').mpr (h m₀' m₀
      ((hR m₀').mp hm') ((hL m₀).mp hm))
  · rw [sortedOrderType_succ_of_cross hs (hneg_im.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr (Or.inr
      (by omega))), sign_pos (by omega)]
private lemma exists_pos_neg_of_not_leftUnboundedSign {s : ℕ} {σ : KochIndex s → SignType} (hσ :
    IsStrictSignVector σ) (hntop : σ ≠ topSign s) (hnbot : σ ≠ botSign s) (hnL : ∀ k : KochCut s, σ
    ≠ leftUnboundedSign s k) : ∃ i j : KochIndex s, i < j ∧ σ i = 1 ∧ σ j = -1 := by
  by_contra! hno; have hex_neg : ∃ i : KochIndex s, σ i = -1 :=
    (by by_contra! h; exact hntop (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_right (h i)));
    have hex_pos : ∃ i : KochIndex s, σ i = 1 :=
    (by by_contra! h; exact hnbot (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_left (h i))); let
    Ineg := univ.filter (fun i : KochIndex s ↦ σ i = -1); have hIneg : Ineg.Nonempty := hex_neg.elim
    fun i₀ hi₀ ↦ ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩; let k_idx := Ineg.max' hIneg; have hk_neg
    : σ k_idx = -1 := (mem_filter.mp (Ineg.max'_mem hIneg)).2; obtain ⟨i_pos, hi_pos⟩ := hex_pos;
    have hk_lt : k_idx.1 < halfPow s := lt_of_lt_of_le (by
      rcases lt_trichotomy k_idx i_pos with hlt | rfl | hgt
      exacts [hlt, (by rw [hi_pos] at hk_neg; nomatch hk_neg), (hno _ _ hgt hi_pos hk_neg).elim])
    i_pos.2.2; refine hnL ⟨k_idx.1, k_idx.2.1, hk_lt⟩ (funext fun i ↦ ?_)
  rw [leftUnboundedSign_apply]; split_ifs with hle
  exacts [(eq_or_lt_of_le (show i ≤ k_idx from hle)).elim (fun h ↦ h ▸ hk_neg) fun hlt ↦
      (hσ.eq_one_or_neg_one i).resolve_left fun hi ↦ hno _ _ hlt hi hk_neg,
    (hσ.eq_one_or_neg_one i).resolve_right fun hi ↦ hle (Ineg.le_max' i (mem_filter.mpr ⟨mem_univ i,
      hi⟩))]
private lemma exists_neg_pos_of_not_rightUnboundedSign {s : ℕ} {σ : KochIndex s → SignType} (hσ :
    IsStrictSignVector σ) (hntop : σ ≠ topSign s) (hnbot : σ ≠ botSign s) (hnR : ∀ k : KochCut s, σ
    ≠ rightUnboundedSign s k) : ∃ i j : KochIndex s, i < j ∧ σ i = -1 ∧ σ j = 1 := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pos_neg_of_not_leftUnboundedSign hσ.neg (fun h ↦ hnbot
    (by rw [← neg_topSign, ← h, neg_neg])) (fun h ↦ hntop (by rw [← neg_inj, neg_topSign, h])) fun k
    h ↦ hnR k (by rw [← neg_leftUnboundedSign, ← h, neg_neg]); exact ⟨i, j, hij,
    neg_eq_iff_eq_neg.mp hi, neg_eq_iff_eq_neg.mp hj⟩
theorem not_hasEdgeAlong_leftLiftSign_of_pos {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s → SignType} (hσ
    : IsStrictSignVector σ_L) (hntop : σ_L ≠ topSign s) (hnbot : σ_L ≠ botSign s) (hnL : ∀ k :
    KochCut s, σ_L ≠ leftUnboundedSign s k) {i : KochIndex (s + 1)} (hi : 0 < i.1) : ¬ HasEdgeAlong
    (leftLiftSign hs σ_L) i := by
  obtain ⟨m'₀, m₀, hlt, hm'₀, hm₀⟩ := exists_pos_neg_of_not_leftUnboundedSign hσ hntop hnbot hnL;
    have hlt' : (leftEmbed hs m'₀).1 < (leftEmbed hs m₀).1 :=
    (by change m'₀.1 < m₀.1 at hlt; simp; omega); have hm_le : (leftEmbed hs m₀).1 ≤ 0 :=
    (by simp; linarith [m₀.2.2]); exact not_hasEdgeAlong_of_cross hs (m := leftEmbed hs m₀) (m' :=
    leftEmbed hs m'₀) (Or.inl ⟨by change (leftEmbed hs m₀).1 < i.1; omega, by simp [hm₀]⟩) (Or.inl
    ⟨by change (leftEmbed hs m'₀).1 < i.1; omega, by simp [hm'₀]⟩) (by omega) (Or.inl hi) hlt'
theorem edgeFinset_leftLiftSign_of_isFiniteFaceSign {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s →
    SignType} (hfin : IsFiniteFaceSign s σ_L) : edgeFinset (leftLiftSign hs σ_L) = (edgeFinset
    σ_L).image (leftEmbed hs) := by
  ext i; simp only [mem_edgeFinset_iff, mem_image]; refine ⟨fun hi ↦ ?_, fun ⟨i₀, hi₀, h⟩ ↦ h ▸
    (hasEdgeAlong_leftLiftSign_leftEmbed_iff hs hfin.1 i₀).mpr hi₀⟩; have hi_le : i.1 ≤ 0 :=
    le_of_not_gt fun hgt ↦ not_hasEdgeAlong_leftLiftSign_of_pos hs hfin.1 hfin.2.2.1 hfin.2.2.2.1
    hfin.2.2.2.2.1 hgt hi; obtain ⟨i₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hi_le; exact ⟨i₀,
    (hasEdgeAlong_leftLiftSign_leftEmbed_iff hs hfin.1 i₀).mp hi, rfl⟩
theorem edgeCount_leftLiftSign_of_isFiniteFaceSign {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s →
    SignType} (hfin : IsFiniteFaceSign s σ_L) : edgeCount (leftLiftSign hs σ_L) = edgeCount σ_L :=
    by rw [edgeCount_def, edgeFinset_leftLiftSign_of_isFiniteFaceSign hs hfin,
      card_image_of_injective _ (leftEmbed_injective hs), ← edgeCount_def]
theorem isFiniteFaceSign_leftLiftSign {s : ℕ} (hs : 1 ≤ s) {σ_L : KochIndex s → SignType} (hfin :
    IsFiniteFaceSign s σ_L) : IsFiniteFaceSign (s + 1) (leftLiftSign hs σ_L) := by
  obtain ⟨a₀, b₀, hab, ha₀, hb₀⟩ := exists_neg_pos_of_not_rightUnboundedSign hfin.1 hfin.2.2.1
    hfin.2.2.2.1 hfin.2.2.2.2.2; exact isFiniteFaceSign_of_rightEndpoint_pos
    (isStrictSignVector_leftLiftSign hs hfin.1) ((edgeFinset_leftLiftSign_of_isFiniteFaceSign hs
    hfin).symm ▸ hfin.2.1.image (leftEmbed hs)) (leftLiftSign_of_pos hs σ_L (halfPow_pos (s + 1)))
    (show leftEmbed hs a₀ < leftEmbed hs b₀ by
      change a₀.1 - halfPow s < b₀.1 - halfPow s; change a₀.1 < b₀.1 at hab; omega)
    (by simp [ha₀]) (by simp [hb₀])
private lemma hasEdgeAlong_leftLiftSign_leftUnboundedSign_pos_iff {s : ℕ} (hs : 1 ≤ s) {k₀ : KochCut
    s} (hk₀ : k₀ ≠ rightmostCut s) {i : KochIndex (s + 1)} (hi : 0 < i.1) : HasEdgeAlong
    (leftLiftSign hs (leftUnboundedSign s k₀)) i ↔ i = posOneIndex hs := by
  let σ := leftLiftSign hs (leftUnboundedSign s k₀); have hk_lt : k₀.1 < halfPow s - 1 :=
    lt_of_le_of_ne (by have := k₀.2.2; omega) fun h ↦ hk₀ (Subtype.ext h); refine ⟨fun hedge ↦ ?_,
    fun h m m' hm hm' ↦ ?_⟩
  · by_contra hne; have hi_gt1 : 1 < i.1 := lt_of_le_of_ne hi fun h ↦ hne (Subtype.ext h.symm); have
      hmL : IsLeftBoundIndex σ i (posOneIndex hs) := Or.inl ⟨hi_gt1, leftLiftSign_of_pos hs _
      (by simp)⟩; let m' := leftEmbed hs (cutRightIndex k₀); have hm'_neg : m'.1 < 0 :=
      (by simp [m']; omega); have hm'R : IsRightBoundIndex σ i m' := Or.inl
      ⟨by change m'.1 < i.1; omega,
        by change leftLiftSign hs (leftUnboundedSign s k₀) _ = -1
           rw [leftLiftSign_leftEmbed]; simp⟩; exact not_hasEdgeAlong_of_cross
      hs hmL hm'R hm'_neg (Or.inl hi) (by change m'.1 < 1; omega) hedge
  · subst h; have hm_le : m.1 ≤ k₀.1 - halfPow s := hm.elim (fun ⟨hlt, hpos⟩ ↦
      by change m.1 < 1 at hlt; unfold leftLiftSign at hpos
         simp only [leftUnboundedSign_apply] at hpos; split_ifs at hpos <;> omega)
      fun ⟨hgt, hneg⟩ ↦
      (by rw [leftLiftSign_of_pos hs _ (by change 1 < m.1 at hgt; omega)] at hneg; nomatch hneg);
      have hm'_gt : k₀.1 - halfPow s < m'.1 := hm'.elim (fun ⟨hlt, hneg⟩ ↦
        by change m'.1 < 1 at hlt; unfold leftLiftSign at hneg
           simp only [leftUnboundedSign_apply] at hneg; split_ifs at hneg; omega)
        fun ⟨hgt, _⟩ ↦ (by change 1 < m'.1 at hgt; omega); rw
      [sortedOrderType_succ_of_cross hs (Or.inr (Or.inl (by omega))) (Or.inl (by simp)),
      sign_pos (by omega)]
theorem edgeFinset_leftLiftSign_leftUnboundedSign {s : ℕ} (hs : 1 ≤ s) {k₀ : KochCut s} (hk₀ : k₀ ≠
    rightmostCut s) : edgeFinset (leftLiftSign hs (leftUnboundedSign s k₀)) = insert (posOneIndex
    hs) ((edgeFinset (leftUnboundedSign s k₀)).image (leftEmbed hs)) := by
  ext i; simp only [mem_edgeFinset_iff, mem_insert, mem_image]; by_cases hi : i.1 ≤ 0
  · obtain ⟨i₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hi; rw
      [hasEdgeAlong_leftLiftSign_leftEmbed_iff hs (isStrictSignVector_leftUnboundedSign s k₀) i₀];
      have hne : leftEmbed hs i₀ ≠ posOneIndex hs := ne_of_val_ne (by simp at hi ⊢; omega); simp
      [hne, (leftEmbed_injective hs).eq_iff]
  · push Not at hi; rw [hasEdgeAlong_leftLiftSign_leftUnboundedSign_pos_iff hs hk₀ hi]; simp
      [show ∀ x : KochIndex s, leftEmbed hs x ≠ i from fun x ↦
        ne_of_val_ne (by simp; linarith [x.2.2])]
theorem edgeCount_leftLiftSign_leftUnboundedSign {s : ℕ} (hs : 1 ≤ s) {k₀ : KochCut s} (hk₀ : k₀ ≠
    rightmostCut s) : edgeCount (leftLiftSign hs (leftUnboundedSign s k₀)) = edgeCount
    (leftUnboundedSign s k₀) + 1 := by
  have hnotMem : posOneIndex hs ∉ (edgeFinset (leftUnboundedSign s k₀)).image (leftEmbed hs) :=
    (by simp only [mem_image]; rintro ⟨i₀, -, h⟩; have hv := congrArg Subtype.val h; simp at hv
        linarith [i₀.2.2]); rw [edgeCount_def, edgeFinset_leftLiftSign_leftUnboundedSign hs hk₀,
    card_insert_of_notMem hnotMem, card_image_of_injective _ (leftEmbed_injective hs),
    ← edgeCount_def, add_comm]
theorem isFiniteFaceSign_leftLiftSign_leftUnboundedSign {s : ℕ} (hs : 1 ≤ s) {k₀ : KochCut s} (hk₀ :
    k₀ ≠ rightmostCut s) : IsFiniteFaceSign (s + 1) (leftLiftSign hs (leftUnboundedSign s k₀)) :=
  isFiniteFaceSign_of_rightEndpoint_pos (isStrictSignVector_leftLiftSign hs
    (isStrictSignVector_leftUnboundedSign s k₀)) ⟨posOneIndex hs,
    by simp [edgeFinset_leftLiftSign_leftUnboundedSign hs hk₀]⟩ (leftLiftSign_of_pos hs _
    (halfPow_pos (s + 1))) (show leftEmbed hs (leftEndpoint s) < leftEmbed hs (rightEndpoint s)
      by change -halfPow s - halfPow s < halfPow s - halfPow s; linarith [halfPow_pos s])
    (by rw [leftLiftSign_leftEmbed]; simp [k₀.2.1])
    (by rw [leftLiftSign_leftEmbed]; simp [not_le.mpr k₀.2.2])
/-! ### 4. Four-quadrant classification, pentagon recurrence, and Lemma 1 -/
/-- Predicate stating that $\sigma$ takes the value $-1$ on at least one index $i < 0$. -/
def HasNegLeft {s : ℕ} (σ : KochIndex s → SignType) : Prop := ∃ i : KochIndex s, i.1 < 0 ∧ σ i = -1
/-- Predicate stating that $\sigma$ takes the value $-1$ on at least one index $k > 0$. -/
def HasNegRight {s : ℕ} (σ : KochIndex s → SignType) : Prop := ∃ k : KochIndex s, 0 < k.1 ∧ σ k = -1
instance instDecidableHasNegLeft {s : ℕ} (σ : KochIndex s → SignType) : Decidable (HasNegLeft σ) :=
    by unfold HasNegLeft; infer_instance
instance instDecidableHasNegRight {s : ℕ} (σ : KochIndex s → SignType) : Decidable (HasNegRight σ)
    := by unfold HasNegRight; infer_instance
lemma hasNegLeft_comp_negIndex_iff {s : ℕ} (σ : KochIndex s → SignType) : HasNegLeft (fun m ↦ σ
    (negIndex m)) ↔ HasNegRight σ := ⟨fun ⟨i, hi, hσ⟩ ↦ ⟨negIndex i, by simp; omega, hσ⟩, fun ⟨k,
    hk, hσ⟩ ↦ ⟨negIndex k, by simp; omega, by simpa using hσ⟩⟩
lemma hasNegRight_comp_negIndex_iff {s : ℕ} (σ : KochIndex s → SignType) : HasNegRight (fun m ↦ σ
    (negIndex m)) ↔ HasNegLeft σ := by rw [← hasNegLeft_comp_negIndex_iff]; simp
theorem eq_centralPentagonSign_of_not_hasNegLeft_of_not_hasNegRight {s : ℕ} {σ : KochIndex (s + 1) →
    SignType} (hfin : IsFiniteFaceSign (s + 1) σ) (hL : ¬ HasNegLeft σ) (hR : ¬ HasNegRight σ) : σ =
    centralPentagonSign (s + 1) := by
  have hpos (m : KochIndex (s + 1)) (hm : m.1 ≠ 0) : σ m = 1 := (lt_or_gt_of_ne hm).elim
    (fun hlt ↦ (hfin.1.eq_one_or_neg_one m).resolve_right fun h ↦ hL ⟨m, hlt, h⟩) fun hgt ↦
    (hfin.1.eq_one_or_neg_one m).resolve_right fun h ↦ hR ⟨m, hgt, h⟩; have h0 : σ (midPoint (s +
    1)) = -1 := (hfin.1.eq_one_or_neg_one _).resolve_left fun h1 ↦ hfin.2.2.1 (funext fun m ↦ if hm
    : m.1 = 0 then by rw [show m = midPoint (s + 1) from Subtype.ext hm, h1]; rfl else hpos m hm);
    funext m; unfold centralPentagonSign; split_ifs with hm
  exacts [by rw [show m = midPoint (s + 1) from Subtype.ext hm, h0], hpos m hm]
theorem exists_centralGridSign_of_hasNegLeft_of_hasNegRight {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex (s +
    1) → SignType} (hfin : IsFiniteFaceSign (s + 1) σ) (hL : HasNegLeft σ) (hR : HasNegRight σ) : ∃
    a b : ℤ, (2 ≤ a ∧ a ≤ halfPow (s + 1)) ∧ (2 ≤ b ∧ b ≤ halfPow (s + 1)) ∧ σ = centralGridSign (s
    + 1) a b := by
  rcases hL with ⟨i₀, hi₀_neg, hi₀⟩; rcases hR with ⟨k₀, hk₀_pos, hk₀⟩; let Ineg := univ.filter (fun
    m : KochIndex (s + 1) ↦ σ m = -1); have hi₀_mem : i₀ ∈ Ineg := mem_filter.mpr ⟨mem_univ i₀,
    hi₀⟩; have hk₀_mem : k₀ ∈ Ineg := mem_filter.mpr ⟨mem_univ k₀, hk₀⟩; let m_min := Ineg.min'
    ⟨i₀, hi₀_mem⟩; let m_max := Ineg.max' ⟨k₀, hk₀_mem⟩; have hmin_neg : σ m_min = -1 :=
    (mem_filter.mp (Ineg.min'_mem _)).2; have hmax_neg : σ m_max = -1 := (mem_filter.mp
    (Ineg.max'_mem _)).2; have hmin_le : m_min.1 ≤ i₀.1 := Ineg.min'_le i₀ hi₀_mem; have hmax_ge :
    k₀.1 ≤ m_max.1 := Ineg.le_max' k₀ hk₀_mem; have hinterval (m : KochIndex (s + 1)) : σ m = -1 ↔
    m_min ≤ m ∧ m ≤ m_max := ⟨fun hm ↦ ⟨Ineg.min'_le m (mem_filter.mpr ⟨mem_univ m, hm⟩),
    Ineg.le_max' m (mem_filter.mpr ⟨mem_univ m, hm⟩)⟩, fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun
    h ↦ h ▸ hmin_neg) fun hlt1 ↦ (eq_or_lt_of_le h2).elim (fun h ↦ h.symm ▸ hmax_neg) fun hlt2 ↦
    (hfin.1.eq_one_or_neg_one m).resolve_left fun hm_pos ↦ not_cross_neg_pos_neg hs hfin.1 hfin.2.1
    hlt1 hlt2 (by omega) (by omega) hmin_neg hm_pos hmax_neg⟩; obtain ⟨i₁, j₁, hij₁, hi₁, hj₁⟩ :=
    exists_pos_neg_of_not_leftUnboundedSign hfin.1 hfin.2.2.1 hfin.2.2.2.1 hfin.2.2.2.2.1; have hlt1
    : i₁.1 < m_min.1 := lt_of_not_ge fun hge ↦
    (by have h := (hinterval i₁).mpr ⟨hge, le_trans hij₁.le ((hinterval j₁).mp hj₁).2⟩; simp_all);
    obtain ⟨j₂, k₂, hjk₂, hj₂, hk₂⟩ := exists_neg_pos_of_not_rightUnboundedSign hfin.1 hfin.2.2.1
    hfin.2.2.2.1 hfin.2.2.2.2.2; have hlt2 : m_max.1 < k₂.1 := lt_of_not_ge fun hle ↦
    (by have h := (hinterval k₂).mpr ⟨le_trans ((hinterval j₂).mp hj₂).1 hjk₂.le, hle⟩; simp_all);
    have := i₁.2.1; have := k₂.2.2; refine ⟨-m_min.1 + 1, m_max.1 + 1, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, funext fun m ↦ ?_⟩; unfold centralGridSign; split_ifs with h
  exacts [(hinterval m).mpr ⟨show m_min.1 ≤ m.1 by omega, show m.1 ≤ m_max.1 by omega⟩,
    (hfin.1.eq_one_or_neg_one m).resolve_right fun hneg ↦ by
      have ⟨h1, h2⟩ := (hinterval m).mp hneg; change m_min.1 ≤ m.1 at h1; change m.1 ≤ m_max.1
        at h2; omega]
theorem exists_leftLiftSign_of_hasNegLeft_of_not_hasNegRight {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex (s
    + 1) → SignType} (hfin : IsFiniteFaceSign (s + 1) σ) (hL : HasNegLeft σ) (hR : ¬ HasNegRight σ)
    : ∃ σ_L : KochIndex s → SignType, σ = leftLiftSign hs σ_L ∧ (IsFiniteFaceSign s σ_L ∨ ∃ k₀ :
    KochCut s, k₀ ≠ rightmostCut s ∧ σ_L = leftUnboundedSign s k₀) := by
  let σ_L : KochIndex s → SignType := fun i₀ ↦ -σ (leftEmbed hs i₀); have hσ_eq : σ = leftLiftSign
    hs σ_L := funext fun i ↦
    (by unfold leftLiftSign; dsimp [σ_L]; split_ifs with hi
        exacts [by rw [neg_neg]; congr 1; ext; simp, (hfin.1.eq_one_or_neg_one i).resolve_right
          fun hneg ↦ hR ⟨i, not_le.mp hi, hneg⟩]); have hσL_strict : IsStrictSignVector σ_L :=
    fun i₀ ↦ neg_signType_ne_zero (hfin.1 (leftEmbed hs i₀)); have hntop : σ_L ≠ topSign s :=
    fun htop ↦ hfin.2.2.2.2.1 (rightEmbedCut hs (leftmostCut s)) (funext fun i ↦
    by rw [hσ_eq, htop]; simp [leftLiftSign]); have hnbot : σ_L ≠
    botSign s := fun hbot ↦ hfin.2.2.1 (funext fun i ↦
    by rw [hσ_eq, hbot]; unfold leftLiftSign; rw [topSign_apply]; split_ifs <;> simp)
  have hnR (k₀ : KochCut s) : σ_L ≠ rightUnboundedSign s k₀ :=
    fun hk₀ ↦ hfin.2.2.2.2.1 (leftEmbedCut hs k₀) (funext fun i ↦ by
      rw [hσ_eq, hk₀]; unfold leftLiftSign
      simp only [rightUnboundedSign_apply, leftUnboundedSign_apply]
      split_ifs <;> first | rfl | (exfalso; simp_all [coe_leftEmbedCut]; linarith [k₀.2.2]))
  refine ⟨σ_L, hσ_eq, ?_⟩; by_cases hexL : ∃ k₀ : KochCut s, σ_L = leftUnboundedSign s k₀
  · obtain ⟨k₀, hk₀⟩ := hexL; refine Or.inr ⟨k₀, fun hrm ↦ ?_, hk₀⟩; subst hrm; obtain ⟨i, hi_neg,
      hi⟩ := hL; simp [hσ_eq, hk₀, leftLiftSign, hi_neg.le, show i.1 + halfPow s
      ≤ halfPow s - 1 by omega] at hi
  · push Not at hexL; refine Or.inl ⟨hσL_strict, ?_, hntop, hnbot, hexL, hnR⟩; obtain ⟨i, hi_mem⟩ :=
      hfin.2.1; rw [hσ_eq, mem_edgeFinset_iff] at hi_mem; have hi_le : i.1 ≤ 0 := le_of_not_gt fun
      hgt ↦ not_hasEdgeAlong_leftLiftSign_of_pos hs hσL_strict hntop hnbot hexL hgt hi_mem; obtain
      ⟨i₀, rfl⟩ := exists_leftEmbed_of_nonpos hs hi_le; exact ⟨i₀, (mem_edgeFinset_iff _ _).mpr
      ((hasEdgeAlong_leftLiftSign_leftEmbed_iff hs hσL_strict i₀).mp hi_mem)⟩
theorem edgeCount_mem_of_isFiniteFaceSign : ∀ {s : ℕ}, 1 ≤ s → ∀ {σ : KochIndex s → SignType},
    IsFiniteFaceSign s σ → edgeCount σ = 3 ∨ edgeCount σ = 4 ∨ edgeCount σ = 5
  | 0, hs, _, _ => by omega
  | 1, _, σ, hfin => by
    rw [(isFiniteFaceSign_one_iff σ).mp hfin, edgeCount_finiteTriangleSignOne]; exact Or.inl rfl
  | s + 2, _, σ, hfin => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s; have hcase (τ : KochIndex (s + 2) → SignType)
        (hτ : IsFiniteFaceSign (s + 2) τ) (hL : HasNegLeft τ) (hR : ¬ HasNegRight τ) :
        edgeCount τ = 3 ∨ edgeCount τ = 4 ∨ edgeCount τ = 5 :=
      (by obtain ⟨σ_L, rfl, hfinL | ⟨k₀, hk₀, rfl⟩⟩ :=
            exists_leftLiftSign_of_hasNegLeft_of_not_hasNegRight hs hτ hL hR
          exacts [
            by rw [edgeCount_leftLiftSign_of_isFiniteFaceSign hs hfinL]; exact
                 edgeCount_mem_of_isFiniteFaceSign hs hfinL,
            by rw [edgeCount_leftLiftSign_leftUnboundedSign hs hk₀]; rcases
                 edgeCount_leftUnboundedSign_mem hs k₀ with h | h | h <;> omega]); by_cases hL :
      HasNegLeft σ <;> by_cases hR : HasNegRight σ
    exacts [
      by obtain ⟨a, b, ha, hb, rfl⟩ := exists_centralGridSign_of_hasNegLeft_of_hasNegRight hs hfin
           hL hR; exact Or.inr (Or.inl (edgeCount_centralGridSign hs ha hb)), hcase σ hfin hL hR,
      by rw [← edgeCount_comp_negIndex]; exact hcase (fun m ↦ σ (negIndex m))
           ((isFiniteFaceSign_comp_negIndex_iff (s + 2) σ).mpr hfin) ((hasNegLeft_comp_negIndex_iff
           σ).mpr hR) (fun h ↦ hL ((hasNegRight_comp_negIndex_iff σ).mp h)),
      by rw [eq_centralPentagonSign_of_not_hasNegLeft_of_not_hasNegRight hfin hL hR]; exact Or.inr
           (Or.inr (edgeCount_centralPentagonSign hs))]
/-- Finite set of sign vectors corresponding to bounded pentagonal faces of $K^*_s$. -/
def finitePentagonFinset (s : ℕ) : Finset (KochIndex s → SignType) := Finset.univ.filter (fun σ ↦
    IsFiniteFaceSign s σ ∧ edgeCount σ = 5)
/-- Number $N_s$ of bounded pentagonal faces of the dual Koch arrangement $K^*_s$. -/
def numFinitePentagons (s : ℕ) : ℕ := (finitePentagonFinset s).card
theorem numFinitePentagons_one : numFinitePentagons 1 = 0 := by
  rw [numFinitePentagons, card_eq_zero, eq_empty_iff_forall_notMem]; intro σ hσ; obtain ⟨hfin, h5⟩
    := (mem_filter.mp hσ).2; rw [(isFiniteFaceSign_one_iff σ).mp hfin,
    edgeCount_finiteTriangleSignOne] at h5; omega
theorem numFinitePentagons_succ {s : ℕ} (hs : 1 ≤ s) : numFinitePentagons (s + 1) = 2 *
    numFinitePentagons s + 1 + 2 * (s - 1) := by
  let P := finitePentagonFinset (s + 1); let Q2 := P.filter (fun σ ↦ HasNegLeft σ ∧ ¬ HasNegRight
    σ); let Q3 := P.filter (fun σ ↦ ¬ HasNegLeft σ ∧ HasNegRight σ); let A := (finitePentagonFinset
    s).image (leftLiftSign hs); let C := univ.filter (fun k₀ : KochCut s ↦ edgeCount
    (leftUnboundedSign s k₀) = 4); let B := C.image (leftLiftSign hs ∘ leftUnboundedSign s); let
    negMap : (KochIndex (s + 1) → SignType) → (KochIndex (s + 1) → SignType) := fun σ m ↦ σ
    (negIndex m); have hnegMap_inj : Function.Injective negMap := fun σ₁ σ₂ h ↦ funext fun m ↦
    (by simpa [negMap] using congrFun h (negIndex m)); have hnotR (σ_L) : ¬ HasNegRight
    (leftLiftSign hs σ_L) := fun ⟨k, hk, hneg⟩ ↦
    (by rw [leftLiftSign_of_pos hs σ_L hk] at hneg; nomatch hneg); have hQ2_eq : Q2 = A ∪ B :=
    (by ext σ; simp only [Q2, P, A, B, C, mem_filter, mem_union, mem_image, finitePentagonFinset,
          mem_univ, true_and, Function.comp_apply]; refine ⟨fun ⟨⟨hfin, h5⟩, hL, hR⟩ ↦ ?_, ?_⟩
        · obtain ⟨σ_L, rfl, hfinL | ⟨k₀, hk₀, rfl⟩⟩ :=
            exists_leftLiftSign_of_hasNegLeft_of_not_hasNegRight hs hfin hL hR
          exacts [
            by rw [edgeCount_leftLiftSign_of_isFiniteFaceSign hs hfinL] at h5; exact Or.inl ⟨σ_L,
                 ⟨hfinL, h5⟩, rfl⟩,
            by rw [edgeCount_leftLiftSign_leftUnboundedSign hs hk₀] at h5; exact Or.inr ⟨k₀,
                 by omega, rfl⟩]
        · rintro (⟨σ_L, ⟨hfinL, h5L⟩, rfl⟩ | ⟨k₀, h4, rfl⟩)
          exacts [
            by obtain ⟨i₀, j₀, hij, hi₀, -⟩ := exists_pos_neg_of_not_leftUnboundedSign hfinL.1
                 hfinL.2.2.1 hfinL.2.2.2.1 hfinL.2.2.2.2.1; exact ⟨⟨isFiniteFaceSign_leftLiftSign hs
                 hfinL, by rw [edgeCount_leftLiftSign_of_isFiniteFaceSign hs hfinL, h5L]⟩,
                 ⟨leftEmbed hs i₀, by change i₀.1 < j₀.1 at hij; simp; linarith [j₀.2.2],
                 by simp [hi₀]⟩, hnotR _⟩,
            by have hk₀ : k₀ ≠ rightmostCut s := fun hrm ↦
                 (by rw [hrm, edgeCount_leftUnboundedSign_rightmost hs] at h4; omega); have hk_lt :
                 k₀.1 < halfPow s - 1 := lt_of_le_of_ne (by have := k₀.2.2; omega) fun h ↦ hk₀
                 (Subtype.ext h); exact ⟨⟨isFiniteFaceSign_leftLiftSign_leftUnboundedSign hs hk₀,
                 by rw [edgeCount_leftLiftSign_leftUnboundedSign hs hk₀, h4]⟩, ⟨leftEmbed hs
                 (cutRightIndex k₀), by simp; omega,
                 by rw [leftLiftSign_leftEmbed]; simp⟩, hnotR _⟩]); have
    hmemP_neg (τ) : negMap τ ∈ P ↔ τ ∈ P :=
    (by simp [P, finitePentagonFinset, negMap, isFiniteFaceSign_comp_negIndex_iff,
      edgeCount_comp_negIndex]); have hQ3_eq : Q3 = Q2.image negMap :=
    (by ext σ; simp only [Q3, Q2, mem_filter, mem_image]; refine ⟨fun ⟨hP, hL, hR⟩ ↦ ⟨negMap σ,
          ⟨(hmemP_neg σ).mpr hP, (hasNegLeft_comp_negIndex_iff σ).mpr hR, fun h ↦ hL
          ((hasNegRight_comp_negIndex_iff σ).mp h)⟩, by funext m; simp [negMap]⟩, fun ⟨τ, ⟨hP, hL,
          hR⟩, hEq⟩ ↦ ?_⟩; subst hEq; exact ⟨(hmemP_neg τ).mpr hP, fun h ↦ hR
          ((hasNegLeft_comp_negIndex_iff τ).mp h), (hasNegRight_comp_negIndex_iff τ).mpr hL⟩); have
    hdecomp : P = insert (centralPentagonSign (s + 1)) (Q2 ∪ Q3) :=
    (by ext σ; simp only [Q2, Q3, mem_insert, mem_union, mem_filter]; refine ⟨fun hP ↦ ?_,
          fun h ↦ h.elim (fun h1 ↦ h1 ▸ mem_filter.mpr ⟨mem_univ _,
            isFiniteFaceSign_centralPentagonSign hs, edgeCount_centralPentagonSign hs⟩)
            fun h2 ↦ h2.elim And.left And.left⟩; obtain ⟨hfin, h5⟩ := (mem_filter.mp hP).2; by_cases
        hL : HasNegLeft σ <;> by_cases hR : HasNegRight σ
        exacts [
          by obtain ⟨a, b, ha, hb, rfl⟩ := exists_centralGridSign_of_hasNegLeft_of_hasNegRight hs
               hfin hL hR; rw [edgeCount_centralGridSign hs ha hb] at h5; omega,
          Or.inr (Or.inl ⟨hP, hL, hR⟩), Or.inr (Or.inr ⟨hP, hL, hR⟩),
          Or.inl (eq_centralPentagonSign_of_not_hasNegLeft_of_not_hasNegRight hfin hL hR)]); have
    hnotL_P : ¬ HasNegLeft (centralPentagonSign (s + 1)) := fun ⟨i, hi, hneg⟩ ↦ ne_of_lt hi
    ((centralPentagonSign_eq_neg_one_iff i).mp hneg); have hnotR_P : ¬ HasNegRight
    (centralPentagonSign (s + 1)) := fun ⟨k, hk, hneg⟩ ↦ ne_of_gt hk
    ((centralPentagonSign_eq_neg_one_iff k).mp hneg); have hP_notMem : centralPentagonSign (s + 1) ∉
    Q2 ∪ Q3 := (by simp only [Q2, Q3, mem_union, mem_filter]; tauto); have hdisj_Q2_Q3 : Disjoint Q2
    Q3 := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1; have hdisj_A_B : Disjoint A B :=
    disjoint_left.mpr fun σ hA hB ↦
    (by obtain ⟨σ_L, hσ_L, rfl⟩ := mem_image.mp hA; obtain ⟨k₀, -, heq⟩ := mem_image.mp hB; exact
        (mem_filter.mp hσ_L).2.1.2.2.2.2.1 k₀ (leftLiftSign_injective hs heq.symm)); have hcardQ2 :
    Q2.card = numFinitePentagons s + (s - 1) :=
    (by rw [hQ2_eq, card_union_of_disjoint hdisj_A_B]; dsimp only [A, B]; rw
        [card_image_of_injective _ (leftLiftSign_injective hs), card_image_of_injective C
        ((leftLiftSign_injective hs).comp (leftUnboundedSign_injective s)),
        card_leftUnbounded_four_edges hs]; rfl); rw [numFinitePentagons, show finitePentagonFinset
    (s + 1) = P from rfl, hdecomp, card_insert_of_notMem hP_notMem, card_union_of_disjoint
    hdisj_Q2_Q3, hQ3_eq, card_image_of_injective _ hnegMap_inj, hcardQ2]; omega
theorem numFinitePentagons_eq :
    ∀ {s : ℕ}, 1 ≤ s → numFinitePentagons s + 2 * s + 1 = 3 * 2 ^ (s - 1)
  | 0, hs => by omega
  | 1, _ => by rw [numFinitePentagons_one]; rfl
  | s + 2, _ => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s; have ih := numFinitePentagons_eq hs; rw
      [numFinitePentagons_succ hs]; change (2 * numFinitePentagons (s + 1) + 1 + 2 * s) + 2 * (s +
      2) + 1 = 3 * 2 ^ (s + 1); change numFinitePentagons (s + 1) + 2 * (s + 1) + 1 = 3 * 2 ^ s
      at ih; rw [pow_succ']; omega
theorem card_finitePentagonFinset {s : ℕ} (hs : 1 ≤ s) : (finitePentagonFinset s).card = 3 * 2 ^ (s
    - 1) - 2 * s - 1 := by have h := numFinitePentagons_eq hs; unfold numFinitePentagons at h; omega
theorem edgeFinset_neg_eq_empty_of_isFiniteFaceSign {s : ℕ} (hs : 1 ≤ s) {σ : KochIndex s →
    SignType} (hfin : IsFiniteFaceSign s σ) : edgeFinset (-σ) = ∅ := by
  by_contra! hne; have hno {τ : KochIndex s → SignType} (hτ : IsStrictSignVector τ)
    (hne' : (edgeFinset τ).Nonempty) {i j k : KochIndex s} (hij : i < j) (hjk : j < k)
    (hi0 : i.1 < 0) (hk0 : 0 < k.1) := not_neg_pos_neg_of_kochOrderType_pos hs hτ hne' hij hjk
    (kochOrderType_of_cross hi0 hk0); have hno_pos {i j k : KochIndex s} (hij : i < j) (hjk : j < k)
    (hi0 : i.1 < 0) (hk0 : 0 < k.1) (hi : σ i = 1) (hj : σ j = -1) (hk : σ k = 1) : False := hno
    hfin.1.neg hne hij hjk hi0 hk0 (by change -(σ i) = -1; rw [hi])
    (by change -(σ j) = 1; rw [hj]; rfl) (by change -(σ k) = -1; rw [hk]); have hL_lt
    {m : KochIndex s} (hm : σ m ≠ σ (leftEndpoint s)) : leftEndpoint s < m := lt_of_le_of_ne
    (show leftEndpoint s ≤ m from m.2.1) fun h ↦ hm (congrArg σ h.symm); have h_ltR
    {m : KochIndex s} (hm : σ m ≠ σ (rightEndpoint s)) : m < rightEndpoint s := lt_of_le_of_ne
    (show m ≤ rightEndpoint s from m.2.2) fun h ↦ hm (congrArg σ h); have hL0 : (leftEndpoint s).1 <
    0 := (by simp [halfPow_pos s]); have hR0 : 0 < (rightEndpoint s).1 := halfPow_pos s; obtain ⟨i,
    j, hij, hi, hj⟩ := exists_pos_neg_of_not_leftUnboundedSign hfin.1 hfin.2.2.1 hfin.2.2.2.1
    hfin.2.2.2.2.1; rcases hfin.1.eq_one_or_neg_one (leftEndpoint s) with hL | hL
  · rcases hfin.1.eq_one_or_neg_one (rightEndpoint s) with hR | hR
    exacts [hno_pos (hL_lt (by rw [hj, hL]; decide)) (h_ltR (by rw [hj, hR]; decide)) hL0 hR0 hL hj
        hR,
      by obtain ⟨j', k', hj'k', hj', hk'⟩ := exists_neg_pos_of_not_rightUnboundedSign hfin.1
           hfin.2.2.1 hfin.2.2.2.1 hfin.2.2.2.2.2; have hj'0 : 0 ≤ j'.1 := le_of_not_gt fun hlt ↦
           hno hfin.1 hfin.2.1 hj'k' (h_ltR (by rw [hk', hR]; decide)) hlt hR0 hj' hk' hR; exact
           hno_pos (show (leftEndpoint s).1 < j'.1 by linarith) hj'k' hL0
           (by change j'.1 < k'.1 at hj'k'; omega) hL hj' hk']
  · have hLi : leftEndpoint s < i := hL_lt (by rw [hi, hL]; decide); have hj0 : j.1 ≤ 0 :=
      le_of_not_gt fun hgt ↦ hno hfin.1 hfin.2.1 hLi hij hL0 hgt hL hi hj; have hR : σ
      (rightEndpoint s) = 1 := (hfin.1.eq_one_or_neg_one _).resolve_right fun hR ↦ hno hfin.1
      hfin.2.1 hLi (show i.1 < (rightEndpoint s).1 by change i.1 < j.1 at hij; linarith) hL0 hR0 hL
      hi hR; exact hno_pos hij (show j.1 < (rightEndpoint s).1 by linarith)
      (by change i.1 < j.1 at hij; omega) hR0 hi hj hR
theorem faceOfSign_neg_eq_empty_of_isFiniteFaceSign {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat :
    IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hfin : IsFiniteFaceSign s σ) : faceOfSign
    (dualKochArrangement ε s) (-σ) = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦ by
  have ⟨x, hx⟩ := (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hfin.1.neg).mp hne; rw
    [edgeFinset_neg_eq_empty_of_isFiniteFaceSign hs hfin] at hx; exact notMem_empty x hx
private lemma exists_faceOfDim_two_of_edgeFinset_nonempty {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat :
    IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) (hne :
    (edgeFinset σ).Nonempty) : ∃ F : FaceOfDim (dualKochArrangement ε s) 2, F.1.1 = faceOfSign
    (dualKochArrangement ε s) σ ∧ signOfFace (dualKochArrangement ε s) F.1 = σ := by
  obtain ⟨x, hx⟩ := (nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ).mpr hne; have hF_eq :
    (faceAt (dualKochArrangement ε s) x).1 = faceOfSign (dualKochArrangement ε s) σ :=
    (eq_faceOfPoint_of_mem hx).symm; exact ⟨⟨faceAt (dualKochArrangement ε s) x,
    by rw [hF_eq, faceDim_faceOfSign_eq_two_iff ⟨x, hx⟩]; exact hσ⟩, hF_eq,
    by rw [signOfFace_faceAt]; exact hx⟩
private lemma signOfFace_coe_injective (ε : ℕ → ℝ) (s : ℕ) : Function.Injective (fun F : FaceOfDim
    (dualKochArrangement ε s) 2 ↦ signOfFace (dualKochArrangement ε s) F.1) := fun _ _ h ↦
    FaceOfDim.ext (signOfFace_injective _ h)
private lemma signOfFace_props {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) (F
    : FaceOfDim (dualKochArrangement ε s) 2) : F.1.1 = faceOfSign (dualKochArrangement ε s)
    (signOfFace (dualKochArrangement ε s) F.1) ∧ IsStrictSignVector (signOfFace (dualKochArrangement
    ε s) F.1) ∧ (faceOfSign (dualKochArrangement ε s) (signOfFace (dualKochArrangement ε s)
    F.1)).Nonempty ∧ (edgeFinset (signOfFace (dualKochArrangement ε s) F.1)).Nonempty := by
  have h1 := (faceOfSign_signOfFace (dualKochArrangement ε s) F.1).symm; have h2 :=
    (faceDim_eq_two_iff_isStrictSignVector F.1).mp F.2; have h3 : (faceOfSign (dualKochArrangement ε
    s) _).Nonempty := h1 ▸ F.1.2.1; exact ⟨h1, h2, h3, (nonempty_faceOfSign_iff_edgeFinset_nonempty
    hs hflat h2).mp h3⟩
private lemma ncard_faceOfDim_two_eq {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat :
    IsSufficientlyFlat ε s) (P : FaceOfDim (dualKochArrangement ε s) 2 → Prop) (S
    : Finset (KochIndex s → SignType)) (hS1 : ∀ σ ∈ S, IsStrictSignVector σ ∧ (edgeFinset
    σ).Nonempty) (hS2 : ∀ F : FaceOfDim (dualKochArrangement ε s) 2, P F ↔ signOfFace
    (dualKochArrangement ε s) F.1 ∈ S) : {F : FaceOfDim (dualKochArrangement ε s) 2 | P F}.ncard =
    S.card := by
  classical
  have hcoe : (↑(univ.filter P) : Set (FaceOfDim (dualKochArrangement ε s) 2)) = {F | P F} := by
    ext F; simp
  rw [← hcoe, Set.ncard_coe_finset, ← card_image_of_injective _ (signOfFace_coe_injective ε s)]
  congr 1; ext σ; simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨F, hP, hσ⟩ ↦ hσ ▸ (hS2 F).mp hP, fun hσ ↦ ?_⟩
  obtain ⟨F, _, hFσ⟩ := exists_faceOfDim_two_of_edgeFinset_nonempty hs hflat (hS1 σ hσ).1
    (hS1 σ hσ).2
  exact ⟨F, (hS2 F).mpr (hFσ.symm ▸ hσ), hFσ⟩
/-- Categorizes all 2D faces of `dualKochArrangement ε s` ($s \ge 1$) under any sufficiently flat
schedule $\varepsilon$ into the five geometric face classes together with their combinatorial
`edgeCount` distributions. -/
theorem lemma_1_faces_sign {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) :
    (∃! F : FaceOfDim (dualKochArrangement ε s) 2, HasNoUpperBoundary F.1.1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, HasNoUpperBoundary F.1.1 →
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 3) ∧
    (∃! F : FaceOfDim (dualKochArrangement ε s) 2, HasNoLowerBoundary F.1.1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, HasNoLowerBoundary F.1.1 →
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 2) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 ∧
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 →
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 2 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 3 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 4) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 ∧
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 →
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 2 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 3 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 4) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      Bornology.IsBounded F.1.1 ∧
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 5}.ncard =
      3 * 2 ^ (s - 1) - 2 * s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, Bornology.IsBounded F.1.1 →
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 3 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 4 ∨
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) = 5) := by
  let A := dualKochArrangement ε s; have h_unb_y (P : Set (EuclideanSpace ℝ (Fin 2)) → Prop) (σ₀ :
      KochIndex s → SignType) (hσ₀ : IsStrictSignVector σ₀) (hne₀ : (edgeFinset σ₀).Nonempty) (hiff
      : ∀ {σ}, IsStrictSignVector σ → (faceOfSign A σ).Nonempty → (P (faceOfSign A σ) ↔ σ = σ₀)) :
      (∃! F : FaceOfDim A 2, P F.1.1) ∧ (∀ F : FaceOfDim A 2, P F.1.1 → edgeCount (signOfFace A F.1)
      = edgeCount σ₀) :=
    (by obtain ⟨F₀, hF_eq, hσ_eq⟩ := exists_faceOfDim_two_of_edgeFinset_nonempty hs hflat hσ₀ hne₀;
        refine ⟨⟨F₀, by dsimp only; rw [hF_eq, hiff hσ₀ (hF_eq ▸ F₀.1.2.1)], fun F hF ↦ ?_⟩, fun F
          hF ↦ by obtain ⟨h1, h2, h3, -⟩ := signOfFace_props hs hflat F; rw [h1, hiff h2 h3] at hF;
                  rw [hF]⟩; dsimp only at hF; obtain ⟨h1, h2, h3, -⟩ := signOfFace_props hs hflat F;
        rw [h1, hiff h2 h3] at hF; exact signOfFace_coe_injective ε s (hF.trans hσ_eq.symm)); have
    htop := h_unb_y HasNoUpperBoundary (topSign s) (isStrictSignVector_topSign s) ⟨leftEndpoint s,
    by simp [edgeFinset_topSign hs]⟩ hasNoUpperBoundary_faceOfSign_iff; have hbot := h_unb_y
    HasNoLowerBoundary (botSign s) (isStrictSignVector_botSign s) ⟨leftEndpoint s,
    by simp [edgeFinset_botSign hs]⟩ hasNoLowerBoundary_faceOfSign_iff; have h_unb_x
    (Q : Set (EuclideanSpace ℝ (Fin 2)) → Prop) (f : KochCut s → KochIndex s → SignType)
    (hf_inj : Function.Injective f) (hf_str : ∀ k, IsStrictSignVector (f k))
    (hf_ed : ∀ k, HasEdgeAlong (f k) (cutLeftIndex k)) (hiff : ∀ {σ}, IsStrictSignVector σ →
    (faceOfSign A σ).Nonempty → (¬ HasNoUpperBoundary (faceOfSign A σ) ∧ ¬ HasNoLowerBoundary
    (faceOfSign A σ) ∧ Q (faceOfSign A σ) ↔ ∃ k, σ = f k)) := (ncard_faceOfDim_two_eq hs hflat
    (fun F : FaceOfDim A 2 ↦ ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ Q F.1.1 ∧
    edgeCount (signOfFace A F.1) = 4) ((univ.filter (fun k : KochCut s ↦ edgeCount (f k) = 4)).image
    f) (fun σ hσ ↦
      by obtain ⟨k, -, rfl⟩ := mem_image.mp hσ; exact ⟨hf_str k, ⟨cutLeftIndex k,
           (mem_edgeFinset_iff _ _).mpr (hf_ed k)⟩⟩) fun F ↦
    (by obtain ⟨h1, h2, h3, -⟩ := signOfFace_props hs hflat F; have hQ := hiff h2 h3; rw [← h1]
          at hQ; simp only [mem_image, mem_filter, mem_univ, true_and]; exact
          ⟨fun ⟨hA, hB, hC, h4⟩ ↦ by obtain ⟨k, hk⟩ := hQ.mp ⟨hA, hB, hC⟩; exact ⟨k, hk ▸ h4,
            hk.symm⟩, fun ⟨k, h4, hk⟩ ↦ by obtain ⟨hA, hB, hC⟩ := hQ.mpr ⟨k, hk.symm⟩; exact ⟨hA,
            hB, hC, hk ▸ h4⟩⟩)).trans (card_image_of_injective _ hf_inj); exact ⟨htop.1, fun F hF ↦
    (htop.2 F hF).trans (edgeCount_topSign hs), hbot.1, fun F hF ↦ (hbot.2 F hF).trans
    (edgeCount_botSign hs), (h_unb_x UnboundedLeft (leftUnboundedSign s)
    (leftUnboundedSign_injective s) (isStrictSignVector_leftUnboundedSign s)
    (hasEdgeAlong_leftUnboundedSign_cutLeftIndex s) (unboundedLeft_faceOfSign_iff hs hflat)).trans
    (card_leftUnbounded_four_edges hs), fun F hF ↦
    (by obtain ⟨heq, hstrict, hne, -⟩ := signOfFace_props hs hflat F; rw [heq] at hF; obtain ⟨k, hk⟩
          := (unboundedLeft_faceOfSign_iff hs hflat hstrict hne).mp hF; rw [hk]; exact
          edgeCount_leftUnboundedSign_mem hs k), (h_unb_x UnboundedRight (rightUnboundedSign s)
    (rightUnboundedSign_injective s) (isStrictSignVector_rightUnboundedSign s)
    (hasEdgeAlong_rightUnboundedSign_cutLeftIndex s) (unboundedRight_faceOfSign_iff hs hflat)).trans
    (card_rightUnbounded_four_edges hs), fun F hF ↦
    (by obtain ⟨heq, hstrict, hne, -⟩ := signOfFace_props hs hflat F; rw [heq] at hF; obtain ⟨k, hk⟩
          := (unboundedRight_faceOfSign_iff hs hflat hstrict hne).mp hF; rw [hk]; exact
          edgeCount_rightUnboundedSign_mem hs k), (ncard_faceOfDim_two_eq hs hflat _
    (finitePentagonFinset s) (fun σ hσ ↦ ⟨(mem_filter.mp hσ).2.1.1, (mem_filter.mp hσ).2.1.2.1⟩)
    fun F ↦
    (by obtain ⟨h1, h2, h3, -⟩ := signOfFace_props hs hflat F; simp [finitePentagonFinset,
          isFiniteFaceSign_iff_nonempty_and_isBounded hs hflat h2, h1, h3])).trans
    (card_finitePentagonFinset hs), fun F hbd ↦
    (by obtain ⟨heq, hstrict, hne, -⟩ := signOfFace_props hs hflat F; rw [heq] at hbd; exact
          edgeCount_mem_of_isFiniteFaceSign hs ((isFiniteFaceSign_iff_nonempty_and_isBounded hs
          hflat hstrict).mpr ⟨hne, hbd⟩))⟩
end Papers.arxiv_2302_14125
