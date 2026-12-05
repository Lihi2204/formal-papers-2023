module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06641.CanonicalCompletion
public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Applications: Prefix Orders and Coordinatewise Ordering

Formalizes Sections 5.4 and 5.5 of Nishimura and Ok, "Best Complete Approximations of Preference
Relations" (`arXiv:2311.06641v1`), using standard Lean axioms.

- **§5.4 (`main.tex:1982–2097`)**: `IsPrefixOrder`, `IsPrefixOrder.satisfiesConditionStar`
  (Lemma 9), `bcaSet_of_isPrefixOrder` (Prop 10), `WordUpTo`, `wordOrder`, `wordLengthOrder`,
  `wordOrder_isPrefixOrder`, `canonicalCompletion_wordOrder`, `bcaSet_wordOrder` (Example 9),
  `flipWordOrder_two_two_bcaSet`, `flipWordOrder_two_two_not_conditionStar`,
  `flipWordOrder_not_bca_seven_two`, `flipWordOrder_conditionStar_one_two`, `wordOrder_not_lattice`.
- **§5.5 (`main.tex:2098–2135`)**: `coordRel`, `utilitarianRel`, `coordRel_isPartialOrder`,
  `utilitarianRel_isPreferenceRel`, `layerSet_coordRel_eq`, `numLayers_coordRel`,
  `canonicalCompletion_coordRel`, `coordRel_satisfiesConditionStar`, `bcaSet_coordRel` (Prop 11).
- **Errata (`main.tex:2080–2085`)**: the remark after Example 9 fails for general $|\mathbb{A}|, k$:
  disproved for `(Fin 7, 2)` (`flipWordOrder_not_bca_seven_two`) and `(Fin 1, 2)`
  (`flipWordOrder_conditionStar_one_two`), verified for `(Fin 2, 2)`.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

section PrefixOrders

/-- A partial order $R$ on $X$ is a prefix order (downward total) if whenever $R\,x\,y$ and
$R\,x\,z$, $y$ and $z$ are $R$-comparable. -/
def IsPrefixOrder {X : Type*} (R : X → X → Prop) : Prop :=
  IsPartialOrder X R ∧ ∀ x y z : X, R x y → R x z → Comparable R y z
/-- Definitional equality expanding `IsPrefixOrder`. -/
lemma isPrefixOrder_def {X : Type*} (R : X → X → Prop) : IsPrefixOrder R =
    (IsPartialOrder X R ∧ ∀ x y z : X, R x y → R x z → Comparable R y z) := (rfl)
/-- Characterization of `IsPrefixOrder`. -/
@[simp, grind =] lemma isPrefixOrder_iff {X : Type*} {R : X → X → Prop} : IsPrefixOrder R ↔
    IsPartialOrder X R ∧ ∀ x y z : X, R x y → R x z → Comparable R y z := Iff.rfl
/-- Extraction of `IsPartialOrder` from `IsPrefixOrder`. -/
lemma IsPrefixOrder.isPartialOrder {X : Type*} {R : X → X → Prop} (h : IsPrefixOrder R) :
    IsPartialOrder X R := h.1
/-- Downward totality of a prefix order. -/
lemma IsPrefixOrder.comparable_of_le {X : Type*} {R : X → X → Prop} (h : IsPrefixOrder R)
    {x y z : X} (hxy : R x y) (hxz : R x z) : Comparable R y z := h.2 x y z hxy hxz

/-- **Lemma 9**: Every prefix order on a finite set satisfies Condition $(*)$. -/
theorem IsPrefixOrder.satisfiesConditionStar {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPrefixOrder R) : SatisfiesConditionStar R := by
  classical
  rw [satisfiesConditionStar_iff]; intro i _ S _ hSne
  let Y := conditionStarTarget R i S; let R_Y := InvImage R (Subtype.val : {y // y ∈ Y} → X)
  have hR_Y : IsPartialOrder {y : X // y ∈ Y} R_Y :=
    { refl := fun y ↦ @Std.Refl.refl X R hR.1.toRefl y.1
      trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans X R hR.1.toIsTrans _ _ _ h1 h2
      antisymm := fun a b h1 h2 ↦ Subtype.ext (hR.1.antisymm a.1 b.1 h1 h2) }
  let e := S.equivFin
  let C (j : Fin S.card) :=
    Finset.univ.filter fun y : {y // y ∈ Y} ↦ Order.StrictPart R (e.symm j).1 y.1
  have hcov (y : {y // y ∈ Y}) : ∃ j, y ∈ C j := by
    obtain ⟨⟨x, hx, hxy⟩, _⟩ := mem_conditionStarTarget_iff.mp y.2
    exact ⟨e ⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simpa [C] using hxy⟩⟩
  have hchain j a (ha : a ∈ C j) b (hb : b ∈ C j) : Comparable R_Y a b :=
    comparable_iff.mpr ((comparable_iff (R := R)).mp
      (hR.comparable_of_le (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1))
  simpa [Fintype.card_coe] using
    preorderIndex_lt_two_pow_of_chainCover hR_Y (Finset.card_pos.mpr hSne) C hcov hchain

/-- **Proposition 10**: The unique best complete approximation of a finite prefix order is its
canonical completion. -/
theorem bcaSet_of_isPrefixOrder {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPrefixOrder R) : bcaSet R = {canonicalCompletion R} :=
  bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    hR.isPartialOrder.toIsPreorder hR.satisfiesConditionStar

/-- A relation $R$ on $X$ is a prefix order if and only if $R$ is a partial order and its dual
relation `flip R` is a forest poset (`Order.IsForestPoset`). -/
theorem isPrefixOrder_iff_isForestPoset_flip {X : Type*} (R : X → X → Prop) :
    IsPrefixOrder R ↔ IsPartialOrder X R ∧ @Order.IsForestPoset X ⟨flip R⟩ :=
  ⟨fun h ↦ ⟨h.1, fun _ _ _ hxy hx'y ↦ (comparable_iff.mp (h.2 _ _ _ hxy hx'y)).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hxy hxz ↦ comparable_iff.mpr (h2 hxy hxz).symm⟩⟩

end PrefixOrders

section Example9

/-- Words of length $1 \le \ell \le k$ over an alphabet $A$, representing
$\Sigma^k = A \cup A^2 \cup \cdots \cup A^k$ in **Example 9**. -/
@[expose] def WordUpTo (A : Type*) (k : ℕ) : Type _ :=
  {w : List A // 1 ≤ w.length ∧ w.length ≤ k}

private lemma fin_val_eq_of_heq {a b : ℕ} {i : Fin a} {j : Fin b} (h : a = b)
    (hij : HEq i j) : i.1 = j.1 := by subst h; cases hij; rfl

/-- Finite type instance for `WordUpTo A k` when `A` is finite. -/
instance wordUpTo_fintype {A : Type*} [Fintype A] {k : ℕ} : Fintype (WordUpTo A k) :=
  Fintype.ofEquiv (Σ l : Fin k, (Fin (l.1 + 1) → A))
    { toFun := fun p ↦ ⟨List.ofFn p.2, by simp; omega⟩
      invFun := fun w ↦ ⟨⟨w.1.length - 1, by have := w.2; omega⟩,
        fun j ↦ w.1[j.1]'(by have := w.2; have hj := j.isLt; dsimp only at hj; omega)⟩
      left_inv := fun ⟨⟨l, hl⟩, f⟩ ↦ by
        refine Sigma.ext (Fin.ext (by simp)) (Function.hfunext (by simp) fun i j hij ↦ ?_)
        dsimp only; rw [List.getElem_ofFn]; congr 1
        have hv := fin_val_eq_of_heq (by simp) hij; exact Fin.ext hv
      right_inv := fun w ↦ Subtype.ext (List.ext_getElem (by have := w.2; simp; omega)
        fun i _ _ ↦ by dsimp only; rw [List.getElem_ofFn]) }

/-- Decidable equality instance for `WordUpTo A k` when `A` has decidable equality. -/
instance wordUpTo_decidableEq {A : Type*} [DecidableEq A] {k : ℕ} :
    DecidableEq (WordUpTo A k) :=
  inferInstanceAs (DecidableEq {w : List A // 1 ≤ w.length ∧ w.length ≤ k})

/-- The word-order on $\Sigma^k$ (**Example 9**): `wordOrder A k x y` holds iff $y$ is a prefix
of $x$. -/
def wordOrder (A : Type*) (k : ℕ) (x y : WordUpTo A k) : Prop := y.1 <+: x.1
/-- Definitional equality expanding `wordOrder`. -/
lemma wordOrder_def (A : Type*) (k : ℕ) (x y : WordUpTo A k) :
    wordOrder A k x y = (y.1 <+: x.1) := (rfl)
/-- Characterization of `wordOrder`. -/
@[simp, grind =] lemma wordOrder_iff {A : Type*} {k : ℕ} {x y : WordUpTo A k} :
    wordOrder A k x y ↔ y.1 <+: x.1 := Iff.rfl

/-- The length preference order on $\Sigma^k$: `wordLengthOrder A k x y` holds iff $|y| \le |x|$. -/
def wordLengthOrder (A : Type*) (k : ℕ) (x y : WordUpTo A k) : Prop := y.1.length ≤ x.1.length
/-- Definitional equality expanding `wordLengthOrder`. -/
lemma wordLengthOrder_def (A : Type*) (k : ℕ) (x y : WordUpTo A k) :
    wordLengthOrder A k x y = (y.1.length ≤ x.1.length) := (rfl)
/-- Characterization of `wordLengthOrder`. -/
@[simp, grind =] lemma wordLengthOrder_iff {A : Type*} {k : ℕ} {x y : WordUpTo A k} :
    wordLengthOrder A k x y ↔ y.1.length ≤ x.1.length := Iff.rfl

private lemma wordOrder_strictPart_iff {A : Type*} {k : ℕ} {x y : WordUpTo A k} :
    Order.StrictPart (wordOrder A k) x y ↔ y.1 <+: x.1 ∧ y.1.length < x.1.length := by
  rw [Order.strictPart_iff, wordOrder_iff, wordOrder_iff]
  refine ⟨fun ⟨⟨t, ht⟩, hn⟩ ↦ ⟨⟨t, ht⟩, by_contra fun hle ↦ ?_⟩, fun ⟨hp, hlt⟩ ↦ ⟨hp,
    fun ⟨s, hs⟩ ↦ by have := congrArg List.length hs; simp at this; omega⟩⟩
  have ht0 : t = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length ht; simp only [List.length_append] at this; omega)
  subst ht0; exact hn ⟨[], by simpa using ht.symm⟩

/-- **Example 9**: `wordOrder A k` is a prefix order on `WordUpTo A k`. -/
theorem wordOrder_isPrefixOrder (A : Type*) (k : ℕ) : IsPrefixOrder (wordOrder A k) := by
  refine isPrefixOrder_iff.mpr ⟨?_, fun x y z hxy hxz ↦ ?_⟩
  · refine
      { refl := fun x ↦ wordOrder_iff.mpr ⟨[], List.append_nil x.1⟩
        trans := fun _ _ _ h1 h2 ↦ by
          rw [wordOrder_iff] at h1 h2 ⊢; obtain ⟨t₁, ht₁⟩ := h1; obtain ⟨t₂, ht₂⟩ := h2
          exact ⟨t₂ ++ t₁, by rw [← List.append_assoc, ht₂, ht₁]⟩
        antisymm := fun x y h1 h2 ↦ by
          rw [wordOrder_iff] at h1 h2; obtain ⟨t₁, ht₁⟩ := h1; obtain ⟨t₂, ht₂⟩ := h2
          have hl1 := congrArg List.length ht₁; have hl2 := congrArg List.length ht₂
          simp only [List.length_append] at hl1 hl2; exact Subtype.ext (by
            simpa [List.length_eq_zero_iff.mp (by omega : t₁.length = 0)] using ht₁.symm) }
  · rw [comparable_iff, wordOrder_iff, wordOrder_iff]; rw [wordOrder_iff] at hxy hxz
    obtain ⟨t₁, ht₁⟩ := hxy; obtain ⟨t₂, ht₂⟩ := hxz
    rcases List.append_eq_append_iff.mp (ht₁.trans ht₂.symm) with ⟨a, hz, _⟩ | ⟨a, hy, _⟩
    exacts [Or.inr ⟨a, hz.symm⟩, Or.inl ⟨a, hy.symm⟩]

private lemma layerRemaining_wordOrder_iff_and_layerSet {A : Type*} [Fintype A] (k i : ℕ) :
    (∀ w : WordUpTo A k, w ∈ layerRemaining (wordOrder A k) i ↔ w.1.length + i ≤ k) ∧
      (∀ w : WordUpTo A k, w ∈ layerSet (wordOrder A k) i ↔ w.1.length + i = k) := by
  have step j (hr : ∀ w : WordUpTo A k, w ∈ layerRemaining (wordOrder A k) j ↔ w.1.length + j ≤ k)
      (w : WordUpTo A k) : w ∈ layerSet (wordOrder A k) j ↔ w.1.length + j = k := by
    rw [mem_layerSet_iff, hr]
    refine ⟨fun ⟨_, hm⟩ ↦ by_contra fun hn ↦ ?_, fun heq ↦ ⟨heq.le, fun y hy hst ↦ ?_⟩⟩
    · let y : WordUpTo A k := ⟨w.1 ++ [w.1[0]'w.2.1], by simp; omega⟩
      exact hm y ((hr y).mpr (by simp [y]; omega))
        (wordOrder_strictPart_iff.mpr ⟨⟨[w.1[0]'w.2.1], rfl⟩, by simp [y]⟩)
    · rw [hr] at hy; rw [wordOrder_strictPart_iff] at hst; omega
  induction i with
  | zero =>
    have h0 (w : WordUpTo A k) :
        w ∈ layerRemaining (wordOrder A k) 0 ↔ w.1.length + 0 ≤ k := by simp [w.2.2]
    exact ⟨h0, step 0 h0⟩
  | succ n ih =>
    have hs (w : WordUpTo A k) : w ∈ layerRemaining (wordOrder A k) (n + 1) ↔
        w.1.length + (n + 1) ≤ k := by
      rw [mem_layerRemaining_succ_iff, ← layerSet_def, ih.1 w, ih.2 w]; omega
    exact ⟨hs, step (n + 1) hs⟩

/-- Membership characterization for `layerSet (wordOrder A k) i`. -/
theorem mem_layerSet_wordOrder_iff {A : Type*} [Fintype A] (k i : ℕ) (w : WordUpTo A k) :
    w ∈ layerSet (wordOrder A k) i ↔ w.1.length + i = k :=
  (layerRemaining_wordOrder_iff_and_layerSet k i).2 w

/-- Layer characterization for `wordOrder A k`. -/
theorem layerSet_wordOrder_eq {A : Type*} [Fintype A] (k i : ℕ) :
    layerSet (wordOrder A k) i = Finset.univ.filter fun w : WordUpTo A k ↦ w.1.length + i = k := by
  classical
  ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_layerSet_wordOrder_iff]

/-- The canonical completion of `wordOrder A k` is `wordLengthOrder A k`. -/
theorem canonicalCompletion_wordOrder (A : Type*) [Fintype A] (k : ℕ) :
    canonicalCompletion (wordOrder A k) = wordLengthOrder A k := by
  have hidx (w : WordUpTo A k) : layerIdx (wordOrder A k) w = k - w.1.length :=
    layerIdx_eq_of_mem
      ((mem_layerSet_wordOrder_iff k (k - w.1.length) w).mpr (by have := w.2.2; omega))
  funext x y; apply propext; rw [canonicalCompletion_iff, wordLengthOrder_iff, hidx x, hidx y]
  have := x.2.2; have := y.2.2; omega

/-- **Example 9**: The unique best complete approximation of `wordOrder A k` is
`wordLengthOrder A k`. -/
theorem bcaSet_wordOrder (A : Type*) [Fintype A] (k : ℕ) :
    bcaSet (wordOrder A k) = {wordLengthOrder A k} := by
  rw [bcaSet_of_isPrefixOrder (wordOrder_isPrefixOrder A k), canonicalCompletion_wordOrder]

end Example9

section FlipWordOrderAndNonLattice

private def mk1 {n : ℕ} (a : Fin n) : WordUpTo (Fin n) 2 := ⟨[a], by simp⟩
private def mk2 {n : ℕ} (a b : Fin n) : WordUpTo (Fin n) 2 := ⟨[a, b], by simp⟩
private lemma mk1_eq_iff {n : ℕ} {a b : Fin n} : mk1 a = mk1 b ↔ a = b :=
  ⟨fun h ↦ ((List.cons.inj (congrArg Subtype.val h)).1), fun h ↦ h ▸ rfl⟩
private lemma mk2_eq_iff {n : ℕ} {a b c d : Fin n} :
    mk2 a b = mk2 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ let hc := List.cons.inj (congrArg Subtype.val h)
    ⟨hc.1, (List.cons.inj hc.2).1⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
private lemma mk1_ne_mk2 {n : ℕ} (a b c : Fin n) : mk1 a ≠ mk2 b c := fun h ↦ by
  have := congrArg (fun w : WordUpTo (Fin n) 2 ↦ w.1.length) h; simp [mk1, mk2] at this

private lemma word2_cases {n : ℕ} (w : WordUpTo (Fin n) 2) :
    (w.1.length = 1 → ∃ a, w = mk1 a) ∧ (w.1.length = 2 → ∃ a b, w = mk2 a b) ∧
      (w.1.length = 1 ∨ w.1.length = 2) := by
  rcases w with ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, hl1, hl2⟩
  · simp at hl1
  · exact ⟨fun _ ↦ ⟨a, rfl⟩, fun h ↦ by simp at h, Or.inl rfl⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨a, b, rfl⟩, Or.inr rfl⟩
  · simp at hl2

private lemma completeIndex_threeTier_rank {X : Type*} [Fintype X] (r : X → ℕ)
    (hr : ∀ x : X, r x < 3) {c₀ c₁ c₂ : ℕ}
    (hc₀ : (Finset.univ.filter fun x : X ↦ r x = 0).card = c₀)
    (hc₁ : (Finset.univ.filter fun x : X ↦ r x = 1).card = c₁)
    (hc₂ : (Finset.univ.filter fun x : X ↦ r x = 2).card = c₂) :
    completeIndex (fun x y ↦ r x ≤ r y) =
      c₀ * 2 ^ (c₀ + c₁ + c₂) + c₁ * 2 ^ (c₁ + c₂) + c₂ * 2 ^ c₂ := by
  classical
  let R : X → X → Prop := fun x y ↦ r x ≤ r y
  let S (k : ℕ) : Finset X := Finset.univ.filter fun x : X ↦ r x = k
  have hmaps : ∀ x ∈ (Finset.univ : Finset X), r x ∈ ({0, 1, 2} : Finset ℕ) :=
    fun x _ ↦ by have := hr x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hcard : Fintype.card X = c₀ + c₁ + c₂ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    change (S 0).card + ((S 1).card + (S 2).card) = _; rw [hc₀, hc₁, hc₂]; ring
  have hs0 x (hx : x ∈ S 0) : score R x = 2 ^ (c₀ + c₁ + c₂) := by
    rw [score_def, show downSet R x = Finset.univ from Finset.eq_univ_iff_forall.mpr fun _ ↦
      mem_downSet_iff.mpr (by dsimp only [R]; have := (Finset.mem_filter.mp hx).2; omega),
      Finset.card_univ, hcard]
  have hs1 x (hx : x ∈ S 1) : score R x = 2 ^ (c₁ + c₂) := by
    rw [score_def, show downSet R x = S 1 ∪ S 2 from by
      ext y; simp only [R, S, mem_downSet_iff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; rw [(Finset.mem_filter.mp hx).2]; have := hr y; omega,
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
    simp only [hc₁, hc₂]
  have hs2 x (hx : x ∈ S 2) : score R x = 2 ^ c₂ := by
    rw [score_def, show downSet R x = S 2 from by
      ext y; simp only [R, S, mem_downSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(Finset.mem_filter.mp hx).2]; have := hr y; omega]
    simp only [S, hc₂]
  rw [completeIndex_def, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  change (∑ x ∈ S 0, score R x) + ((∑ x ∈ S 1, score R x) + ∑ x ∈ S 2, score R x) = _
  rw [Finset.sum_congr rfl hs0, Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2]
  simp only [Finset.sum_const, smul_eq_mul, S, hc₀, hc₁, hc₂]; ring

private lemma flip_strictPart_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    Order.StrictPart (flip R) x y ↔ Order.StrictPart R y x := by
  rw [Order.strictPart_iff, Order.strictPart_iff]; rfl

private lemma flipWordOrder_isPartialOrder (A : Type*) (k : ℕ) :
    IsPartialOrder (WordUpTo A k) (flip (wordOrder A k)) :=
  let h := (wordOrder_isPrefixOrder A k).isPartialOrder
  { refl := fun x ↦ @Std.Refl.refl _ _ h.toRefl x
    trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans _ _ h.toIsTrans _ _ _ h2 h1
    antisymm := fun x y h1 h2 ↦ h.antisymm x y h2 h1 }

private lemma flipWordOrder_len2_layer {n : ℕ} :
    (∀ w : WordUpTo (Fin n) 2, w ∈ layerSet (flip (wordOrder (Fin n) 2)) 0 ↔ w.1.length = 1) ∧
      (∀ w : WordUpTo (Fin n) 2, w ∈ layerSet (flip (wordOrder (Fin n) 2)) 1 ↔ w.1.length = 2) ∧
      (∀ w : WordUpTo (Fin n) 2, layerIdx (flip (wordOrder (Fin n) 2)) w = w.1.length - 1) := by
  let R := flip (wordOrder (Fin n) 2)
  have hst (x y : WordUpTo (Fin n) 2) :
      Order.StrictPart R x y ↔ x.1 <+: y.1 ∧ x.1.length < y.1.length :=
    flip_strictPart_iff.trans wordOrder_strictPart_iff
  have hL0 (w : WordUpTo (Fin n) 2) : w ∈ layerSet R 0 ↔ w.1.length = 1 := by
    rw [mem_layerSet_iff, layerRemaining_zero]
    refine ⟨fun ⟨_, hm⟩ ↦ by_contra fun hn ↦ ?_, fun h1 ↦ ⟨Finset.mem_univ w, fun y _ hy ↦ ?_⟩⟩
    · obtain ⟨a, b, rfl⟩ := (word2_cases w).2.1 (Or.resolve_left (word2_cases w).2.2 hn)
      exact hm (mk1 a) (Finset.mem_univ _) ((hst _ _).mpr ⟨⟨[b], rfl⟩, by simp [mk1, mk2]⟩)
    · rw [hst] at hy; have := y.2.1; omega
  have hrem1 (w : WordUpTo (Fin n) 2) : w ∈ layerRemaining R 1 ↔ w.1.length = 2 := by
    rw [mem_layerRemaining_succ_iff, ← layerSet_def, layerRemaining_zero, hL0]
    have := w.2; simp only [Finset.mem_univ, true_and]; omega
  have hL1 (w : WordUpTo (Fin n) 2) : w ∈ layerSet R 1 ↔ w.1.length = 2 := by
    rw [mem_layerSet_iff, hrem1]; refine ⟨And.left, fun h2 ↦ ⟨h2, fun y hy hyw ↦ ?_⟩⟩
    rw [hrem1] at hy; rw [hst] at hyw; omega
  refine ⟨hL0, hL1, fun w ↦ (word2_cases w).2.2.elim
    (fun h ↦ by rw [layerIdx_eq_of_mem ((hL0 w).mpr h), h])
    (fun h ↦ by rw [layerIdx_eq_of_mem ((hL1 w).mpr h), h])⟩

private def word2EquivSum (n : ℕ) : WordUpTo (Fin n) 2 ≃ Fin n ⊕ (Fin n × Fin n) where
  toFun w := if h : w.1.length = 1 then Sum.inl (w.1[0]'(by omega))
    else Sum.inr (w.1[0]'(by have := w.2; omega), w.1[1]'(by have := (word2_cases w).2.2; omega))
  invFun | Sum.inl a => mk1 a | Sum.inr p => mk2 p.1 p.2
  left_inv w := by
    rcases (word2_cases w).2.2 with h1 | h2
    · obtain ⟨a, rfl⟩ := (word2_cases w).1 h1; apply Subtype.ext; simp [mk1]
    · obtain ⟨a, b, rfl⟩ := (word2_cases w).2.1 h2; apply Subtype.ext; simp [mk2]
  right_inv s := by rcases s with a | ⟨a, b⟩ <;> simp [mk1, mk2]

private lemma card_word2_filter {n : ℕ} (P : WordUpTo (Fin n) 2 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (∑ a : Fin n, if P (mk1 a) then 1 else 0) +
      ∑ a : Fin n, ∑ b : Fin n, if P (mk2 a b) then 1 else 0 := by
  rw [Finset.card_filter, Fintype.sum_equiv (word2EquivSum n) _
    (fun s ↦ if P ((word2EquivSum n).symm s) then 1 else 0) (fun w ↦ by simp),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private lemma flipWordOrder_len2_canonical_idx {n : ℕ} :
    completeIndex (canonicalCompletion (flip (wordOrder (Fin n) 2))) =
      n * 2 ^ (n + n * n) + n * n * 2 ^ (n * n) := by
  classical
  let R := flip (wordOrder (Fin n) 2); have hL := flipWordOrder_len2_layer (n := n)
  have h1 (a : Fin n) : layerIdx R (mk1 a) = 0 := by rw [hL.2.2]; simp [mk1]
  have h2 (a b : Fin n) : layerIdx R (mk2 a b) = 1 := by rw [hL.2.2]; simp [mk2]
  have hc (v c : ℕ) (h : ((∑ _ : Fin n, if (0 : ℕ) = v then 1 else 0) +
      ∑ _ : Fin n, ∑ _ : Fin n, if (1 : ℕ) = v then 1 else 0) = c) :
      (Finset.univ.filter fun w : WordUpTo (Fin n) 2 ↦ layerIdx R w = v).card = c := by
    rw [card_word2_filter]; simpa [h1, h2] using h
  have hceq : canonicalCompletion R = fun x y ↦ layerIdx R x ≤ layerIdx R y :=
    funext fun _ ↦ funext fun _ ↦ propext canonicalCompletion_iff
  rw [hceq, completeIndex_threeTier_rank (layerIdx R) (fun w ↦ by rw [hL.2.2]; have := w.2; omega)
    (hc 0 n (by simp)) (hc 1 (n * n) (by simp)) (hc 2 0 (by simp))]
  simp

/-- Positive remark after **Example 9**: for $|\mathbb{A}| = 2, k = 2$, the unique best complete
approximation of $\precsim$ (`flip (wordOrder (Fin 2) 2)`) is its canonical completion. -/
theorem flipWordOrder_two_two_bcaSet :
    bcaSet (flip (wordOrder (Fin 2) 2)) =
      {canonicalCompletion (flip (wordOrder (Fin 2) 2))} := by
  classical
  let R := flip (wordOrder (Fin 2) 2); have hR := flipWordOrder_isPartialOrder (Fin 2) 2
  have hL := flipWordOrder_len2_layer (n := 2)
  have hcanon_idx : completeIndex (canonicalCompletion R) = 192 := by
    simpa using (flipWordOrder_len2_canonical_idx (n := 2)).trans (by norm_num)
  have hcard6 : Fintype.card (WordUpTo (Fin 2) 2) = 6 := by
    rw [Fintype.card_congr (word2EquivSum 2)]; decide
  have hlt_other R' (hcomp : IsCompletion R R') (hne : R' ≠ canonicalCompletion R) :
      completeIndex R' < completeIndex (canonicalCompletion R) := by
    have hR' := hcomp.isPreferenceRel
    have hmk_lt (c d : Fin 2) : layerIdx R' (mk1 c) < layerIdx R' (mk2 c d) :=
      (strictPart_iff_layerIdx_lt hR').mp <| hcomp.strictPart_le (mk1 c) (mk2 c d) <|
        flip_strictPart_iff.mpr (wordOrder_strictPart_iff.mpr ⟨⟨[d], rfl⟩, by simp [mk1, mk2]⟩)
    by_cases htop : ∀ a : Fin 2, layerIdx R' (mk1 a) = 0
    · have hle : R' ≤ canonicalCompletion R := fun x y hxy ↦ by
        rw [canonicalCompletion_iff, hL.2.2, hL.2.2]; by_contra hlt
        obtain ⟨a, rfl⟩ := (word2_cases y).1 (by have := x.2; have := y.2; omega)
        obtain ⟨b, d, rfl⟩ := (word2_cases x).2.1 (by have := x.2; simp [mk1] at hlt; omega)
        have hle' := (rel_iff_layerIdx_le hR').mp hxy; have := hmk_lt b d
        rw [htop a] at hle'; rw [htop b] at this; omega
      exact completeIndex_lt_of_lt hR' (lt_of_le_of_ne hle hne)
    · push Not at htop; obtain ⟨b, hb⟩ := htop; let a : Fin 2 := 1 - b
      have hab : a ≠ b := by fin_cases b <;> decide
      have ha0 : layerIdx R' (mk1 a) = 0 := by
        obtain ⟨z, hz⟩ := (layerSet_nonempty_iff hR'.isPreorder).mpr
          (@numLayers_pos _ _ ⟨mk1 0⟩ _ hR'.isPreorder)
        have hz0 : layerIdx R' z = 0 := layerIdx_eq_of_mem hz
        rcases (word2_cases z).2.2 with h1 | h2
        · obtain ⟨c, rfl⟩ := (word2_cases z).1 h1; fin_cases b <;> fin_cases c <;> simp_all [a]
        · obtain ⟨c, d, rfl⟩ := (word2_cases z).2.1 h2
          exact absurd (hz0 ▸ hmk_lt c d) (Nat.not_lt_zero _)
      have hb_pos : 0 < layerIdx R' (mk1 b) := Nat.pos_of_ne_zero hb
      have hcard_le w (T : Finset (WordUpTo (Fin 2) 2))
          (hT : ∀ u ∈ T, layerIdx R' u < layerIdx R' w) : score R' w ≤ 2 ^ (6 - T.card) := by
        have hdisj : Disjoint (downSet R' w) T := Finset.disjoint_left.mpr fun u hu hm ↦ by
          rw [mem_downSet_iff, rel_iff_layerIdx_le hR'] at hu; have := hT u hm; omega
        have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
          ((Finset.card_le_univ _).trans_eq hcard6)
        rw [score_def]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_eq : completeIndex R' = score R' (mk1 a) + score R' (mk1 b) + score R' (mk2 a 0) +
          score R' (mk2 a 1) + score R' (mk2 b 0) + score R' (mk2 b 1) := by
        rw [completeIndex_def, Fintype.sum_equiv (word2EquivSum 2) (fun w ↦ score R' w)
          (fun s ↦ score R' ((word2EquivSum 2).symm s)) (fun _ ↦ by simp),
          Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [word2EquivSum, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
        fin_cases b <;> dsimp [a] <;> ring
      have hs_a : score R' (mk1 a) ≤ 64 := by simpa using hcard_le (mk1 a) ∅ (by simp)
      have hs_b : score R' (mk1 b) ≤ 32 :=
        (hcard_le (mk1 b) {mk1 a} (by simp [ha0, hb_pos])).trans (by norm_num)
      have hs_pair w (h1 : layerIdx R' (mk1 a) < layerIdx R' w)
          (h2 : layerIdx R' (mk1 b) < layerIdx R' w) : score R' w ≤ 16 :=
        ((Finset.card_pair (mk1_eq_iff.ne.mpr hab)) ▸ hcard_le w {mk1 a, mk1 b} fun _ hu ↦
          (Finset.mem_insert.mp hu).elim (· ▸ h1) (Finset.mem_singleton.mp · ▸ h2)).trans
          (by norm_num)
      have hs_b0 (d : Fin 2) := hs_pair (mk2 b d) (ha0 ▸ hb_pos.trans (hmk_lt b d)) (hmk_lt b d)
      have hs_ac (d : Fin 2) : score R' (mk2 a d) ≤ 32 :=
        (hcard_le (mk2 a d) {mk1 a} (by simp [hmk_lt a d])).trans (by norm_num)
      rw [hcanon_idx, hsum_eq]
      by_cases hboth : layerIdx R' (mk2 a 0) ≤ layerIdx R' (mk1 b) ∧
          layerIdx R' (mk2 a 1) ≤ layerIdx R' (mk1 b)
      · have hc4 : ({mk1 a, mk1 b, mk2 a 0, mk2 a 1} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [mk1_eq_iff, hab, mk1_ne_mk2]),
            Finset.card_insert_of_notMem (by simp [mk1_ne_mk2]),
            Finset.card_pair (by simp [mk2_eq_iff])]
        have hs_bd4 (d : Fin 2) : score R' (mk2 b d) ≤ 4 :=
          (hc4 ▸ hcard_le (mk2 b d) {mk1 a, mk1 b, mk2 a 0, mk2 a 1} fun u hu ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            exacts [ha0 ▸ hb_pos.trans (hmk_lt b d), hmk_lt b d,
              lt_of_le_of_lt hboth.1 (hmk_lt b d),
              lt_of_le_of_lt hboth.2 (hmk_lt b d)]).trans (by norm_num)
        have := hs_bd4 0; have := hs_bd4 1; have := hs_ac 0; have := hs_ac 1; omega
      · obtain ⟨d₀, hd₀⟩ : ∃ d : Fin 2, layerIdx R' (mk1 b) < layerIdx R' (mk2 a d) := by
          by_contra hn; push Not at hn; exact hboth ⟨hn 0, hn 1⟩
        have hs_ad0 := hs_pair (mk2 a d₀) (ha0 ▸ hb_pos.trans hd₀) hd₀
        have := hs_b0 0; have := hs_b0 1; have := hs_ac 0; have := hs_ac 1
        rcases (by fin_cases d₀ <;> simp : d₀ = 0 ∨ d₀ = 1) with rfl | rfl <;> omega
  ext Q; rw [mem_bcaSet_iff, Set.mem_singleton_iff,
    isBestCompleteApprox_iff_forall_isCompletion_completeIndex_le hR.toIsPreorder]
  refine ⟨fun ⟨hc, hm⟩ ↦ by_contra fun hn ↦ ?_, fun h ↦ h ▸
    ⟨canonicalCompletion_isCompletion hR.toIsPreorder, fun R'' hR'' ↦
      if he : R'' = canonicalCompletion R then he ▸ le_rfl else (hlt_other R'' hR'' he).le⟩⟩
  have := hlt_other Q hc hn
  have := hm (canonicalCompletion R) (canonicalCompletion_isCompletion hR.toIsPreorder); omega

/-- Positive remark after **Example 9**: `flip (wordOrder (Fin 2) 2)` fails Condition $(*)$. -/
theorem flipWordOrder_two_two_not_conditionStar :
    ¬ SatisfiesConditionStar (flip (wordOrder (Fin 2) 2)) := by
  classical
  let R := flip (wordOrder (Fin 2) 2); have hR := flipWordOrder_isPartialOrder (Fin 2) 2
  have hlayer0 : layerSet R 0 = {mk1 0, mk1 1} := by
    ext w; rw [(flipWordOrder_len2_layer (n := 2)).1 w, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h1 ↦ by obtain ⟨a, rfl⟩ := (word2_cases w).1 h1; fin_cases a <;> simp,
      fun h ↦ by rcases h with rfl | rfl <;> simp [mk1]⟩
  have h0_lt : 0 < numLayers R :=
    (layerSet_nonempty_iff hR.toIsPreorder).mp ⟨mk1 0, by rw [hlayer0]; simp⟩
  have hS_ss : ({mk1 0} : Finset (WordUpTo (Fin 2) 2)) ⊂ layerSet R 0 := by
    rw [hlayer0, Finset.ssubset_iff_of_subset (by simp)]
    exact ⟨mk1 1, by simp, by simp [mk1_eq_iff]⟩
  have htarget : conditionStarTarget R 0 {mk1 0} = {mk2 0 0, mk2 0 1} := by
    ext y; rw [mem_conditionStarTarget_iff, hlayer0]
    simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert, forall_eq_or_imp,
      not_true_eq_false, IsEmpty.forall_iff, true_and, forall_eq, R, flip_strictPart_iff,
      wordOrder_strictPart_iff]
    refine ⟨fun ⟨⟨⟨t, ht⟩, hlt⟩, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := (word2_cases y).2.1 (by have := y.2.2; simp [mk1] at hlt; omega)
      have ha : a = 0 := by simpa [mk1, mk2] using (congrArg List.head? ht).symm
      subst ha; fin_cases b <;> simp
    · rcases h with rfl | rfl
      · exact ⟨⟨⟨[0], rfl⟩, by simp [mk1, mk2]⟩, fun _ ⟨h, _⟩ ↦ by simp [mk1, mk2] at h⟩
      · exact ⟨⟨⟨[1], rfl⟩, by simp [mk1, mk2]⟩, fun _ ⟨h, _⟩ ↦ by simp [mk1, mk2] at h⟩
  have hrel_eq : InvImage R (Subtype.val : {y // y ∈ conditionStarTarget R 0 {mk1 0}} →
      WordUpTo (Fin 2) 2) = (· = ·) := by
    funext y₁ y₂; apply propext
    have hy1 : y₁.1 ∈ ({mk2 0 0, mk2 0 1} : Finset _) := by rw [← htarget]; exact y₁.2
    have hy2 : y₂.1 ∈ ({mk2 0 0, mk2 0 1} : Finset _) := by rw [← htarget]; exact y₂.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
    refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ @Std.Refl.refl _ R hR.toRefl y₁.1⟩
    change y₁.1.1 <+: y₂.1.1 at h
    rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
    exacts [h1.trans h2.symm, by rw [h1, h2] at h; simp [mk2] at h,
      by rw [h1, h2] at h; simp [mk2] at h, h1.trans h2.symm]
  intro hstar; rw [satisfiesConditionStar_iff] at hstar
  have hlt := hstar 0 h0_lt {mk1 0} hS_ss (Finset.singleton_nonempty _)
  rw [hrel_eq, preorderIndex_eq_rel, Fintype.card_coe, htarget,
    Finset.card_pair (by simp [mk2_eq_iff]), Finset.card_singleton] at hlt; omega

/-- **Erratum disproof (1/2)**: for $|\mathbb{A}| = 7, k = 2$, the canonical completion of
`flip (wordOrder (Fin 7) 2)` is NOT a best complete approximation. -/
theorem flipWordOrder_not_bca_seven_two :
    canonicalCompletion (flip (wordOrder (Fin 7) 2)) ∉ bcaSet (flip (wordOrder (Fin 7) 2)) := by
  classical
  let R := flip (wordOrder (Fin 7) 2); have hR := flipWordOrder_isPartialOrder (Fin 7) 2
  have hcanon_idx : completeIndex (canonicalCompletion R) = 531987705983139840 := by
    simpa using (flipWordOrder_len2_canonical_idx (n := 7)).trans (by norm_num)
  let rank₇ (w : WordUpTo (Fin 7) 2) : ℕ :=
    if w.1.length = 1 then (if w.1.head? = some 0 then 0 else 1)
    else (if w.1.head? = some 0 then 1 else 2)
  let R₇ (x y : WordUpTo (Fin 7) 2) : Prop := rank₇ x ≤ rank₇ y
  have hstrict_len (x y : WordUpTo (Fin 7) 2) (hpre : x.1 <+: y.1) (hne : x ≠ y) :
      x.1.length = 1 ∧ y.1.length = 2 ∧ x.1.head? = y.1.head? := by
    obtain ⟨t, ht⟩ := hpre
    have ht0 : t ≠ [] := fun h ↦ by subst h; exact hne (Subtype.ext (by simpa using ht))
    have := congrArg List.length ht; have := List.length_pos_of_ne_nil ht0
    simp only [List.length_append] at *; have := x.2; have := y.2; exact ⟨by omega, by omega,
      by rw [← ht, List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos x.2.1)]⟩
  have hcomp7 : IsCompletion R R₇ := by
    refine isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
    · intro x y hxy; by_cases heq : x = y; · subst heq; exact le_rfl
      obtain ⟨hx1, hy2, hhead⟩ := hstrict_len x y hxy heq
      simp only [R₇, rank₇, hx1, hy2, ↓reduceIte, hhead]; split_ifs <;> omega
    · intro x y hst; rw [flip_strictPart_iff, wordOrder_strictPart_iff] at hst
      obtain ⟨hx1, hy2, hhead⟩ := hstrict_len x y hst.1 (fun h ↦ by subst h; omega)
      rw [Order.strictPart_iff]; simp only [R₇, rank₇, hx1, hy2, ↓reduceIte, hhead]
      split_ifs <;> omega
  have hc (v c : ℕ) (h : ((∑ a : Fin 7, if (if a = 0 then 0 else 1) = v then 1 else 0) +
      ∑ a : Fin 7, ∑ _ : Fin 7, if (if a = 0 then 1 else 2) = v then 1 else 0) = c) :
      (Finset.univ.filter fun w : WordUpTo (Fin 7) 2 ↦ rank₇ w = v).card = c := by
    rw [card_word2_filter]; simpa [rank₇, mk1, mk2] using h
  have hR7_idx : completeIndex R₇ = 540616673237925888 :=
    (completeIndex_threeTier_rank rank₇ (fun w ↦ by dsimp only [rank₇]; split_ifs <;> omega)
      (hc 0 1 (by decide)) (hc 1 13 (by decide)) (hc 2 42 (by decide))).trans (by norm_num)
  intro hbca
  have heq := ((isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq hR.toIsPreorder).mp
    (mem_bcaSet_iff.mp hbca)).2
  have := completeIndex_le_preorderIndex hcomp7; dsimp only [R] at *; omega

/-- **Erratum disproof (2/2)**: for $|\mathbb{A}| = 1, k = 2$, `flip (wordOrder (Fin 1) 2)`
is a linear order and hence satisfies Condition $(*)$. -/
theorem flipWordOrder_conditionStar_one_two :
    SatisfiesConditionStar (flip (wordOrder (Fin 1) 2)) :=
  satisfiesConditionStar_of_isLinearOrder
    { toIsPartialOrder := flipWordOrder_isPartialOrder (Fin 1) 2
      total := fun x y ↦ by
        have hmem (w : WordUpTo (Fin 1) 2) : w = mk1 0 ∨ w = mk2 0 0 := by
          rcases (word2_cases w).2.2 with h1 | h2
          · obtain ⟨a, rfl⟩ := (word2_cases w).1 h1; left; rw [Fin.eq_zero a]
          · obtain ⟨a, b, rfl⟩ := (word2_cases w).2.1 h2; right; rw [Fin.eq_zero a, Fin.eq_zero b]
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
        exacts [Or.inl ⟨[], rfl⟩, Or.inl ⟨[0], rfl⟩, Or.inr ⟨[0], rfl⟩, Or.inl ⟨[], rfl⟩] }

private lemma flipWordOrder_one_not_strictPart {A : Type*} (x y : WordUpTo A 1) :
    ¬ Order.StrictPart (flip (wordOrder A 1)) x y := by
  rw [flip_strictPart_iff, wordOrder_strictPart_iff]
  have hx := x.2; have hy := y.2; omega

/-- Remark after **Example 9**: for $k = 1$, `flip (wordOrder A 1)` satisfies Condition $(*)$. -/
theorem flipWordOrder_one_satisfiesConditionStar (A : Type*) [Fintype A] :
    SatisfiesConditionStar (flip (wordOrder A 1)) := by
  rw [satisfiesConditionStar_iff]
  intro i _ S _ _
  have hY : conditionStarTarget (flip (wordOrder A 1)) i S = ∅ := by
    ext y
    simp only [mem_conditionStarTarget_iff, Finset.notMem_empty, iff_false, not_and]
    exact fun ⟨x, _, hlt⟩ _ ↦ flipWordOrder_one_not_strictPart x y hlt
  have hpre := isPreorder_invImage (Subtype.val :
    {y : WordUpTo A 1 // y ∈ conditionStarTarget (flip (wordOrder A 1)) i S} → WordUpTo A 1)
    (flipWordOrder_isPartialOrder A 1).toIsPreorder
  have hle := (preorderIndex_bounds hpre).2
  have hcard : Fintype.card
      {y : WordUpTo A 1 // y ∈ conditionStarTarget (flip (wordOrder A 1)) i S} = 0 := by
    simp [hY]
  rw [hcard] at hle
  simp only [zero_mul] at hle
  exact lt_of_le_of_lt hle (Nat.two_pow_pos _)

/-- Remark after **Example 9**: for $k = 1$, the unique best complete approximation of
`flip (wordOrder A 1)` is its canonical completion. -/
theorem flipWordOrder_one_bcaSet (A : Type*) [Fintype A] :
    bcaSet (flip (wordOrder A 1)) = {canonicalCompletion (flip (wordOrder A 1))} :=
  bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    (flipWordOrder_isPartialOrder A 1).toIsPreorder (flipWordOrder_one_satisfiesConditionStar A)

/-- Non-lattice witness: on `WordUpTo (Fin 2) 2`, `[0]` and `[1]` have no common lower bound under
`wordOrder (Fin 2) 2`. -/
theorem wordOrder_not_lattice :
    ∃ x y : WordUpTo (Fin 2) 2,
      ¬ ∃ z : WordUpTo (Fin 2) 2, wordOrder (Fin 2) 2 x z ∧ wordOrder (Fin 2) 2 y z := by
  refine ⟨mk1 0, mk1 1, fun ⟨z, hxz, hyz⟩ ↦ ?_⟩
  rw [wordOrder_iff] at hxz hyz; obtain ⟨t, ht⟩ := hxz
  obtain ⟨a, rfl⟩ := (word2_cases z).1
    (by have := z.2; have hl := congrArg List.length ht; simp [mk1] at hl; omega)
  obtain ⟨s, hs⟩ := hyz
  exact absurd ((by simpa [mk1] using congrArg List.head? ht : a = 0).symm.trans
    (by simpa [mk1] using congrArg List.head? hs)) (by decide)

end FlipWordOrderAndNonLattice

section CoordinatewiseOrder

/-- The coordinatewise (Pareto) order on $\{0, \dots, m - 1\}^2$: $y_1 \le x_1 \wedge y_2 \le x_2$.
-/
def coordRel (m : ℕ) (x y : Fin m × Fin m) : Prop := y.1 ≤ x.1 ∧ y.2 ≤ x.2
/-- Definitional equality expanding `coordRel`. -/
lemma coordRel_def (m : ℕ) (x y : Fin m × Fin m) :
    coordRel m x y = (y.1 ≤ x.1 ∧ y.2 ≤ x.2) := (rfl)
/-- Characterization of `coordRel`. -/
@[simp, grind =] lemma coordRel_iff {m : ℕ} {x y : Fin m × Fin m} :
    coordRel m x y ↔ y.1 ≤ x.1 ∧ y.2 ≤ x.2 := Iff.rfl

/-- The utilitarian completion on $\{0, \dots, m - 1\}^2$: $y_1 + y_2 \le x_1 + x_2$. -/
def utilitarianRel (m : ℕ) (x y : Fin m × Fin m) : Prop := y.1.1 + y.2.1 ≤ x.1.1 + x.2.1
/-- Definitional equality expanding `utilitarianRel`. -/
lemma utilitarianRel_def (m : ℕ) (x y : Fin m × Fin m) :
    utilitarianRel m x y = (y.1.1 + y.2.1 ≤ x.1.1 + x.2.1) := (rfl)
/-- Characterization of `utilitarianRel`. -/
@[simp, grind =] lemma utilitarianRel_iff {m : ℕ} {x y : Fin m × Fin m} :
    utilitarianRel m x y ↔ y.1.1 + y.2.1 ≤ x.1.1 + x.2.1 := Iff.rfl

/-- `coordRel m` is a partial order on `Fin m × Fin m`. -/
theorem coordRel_isPartialOrder (m : ℕ) : IsPartialOrder (Fin m × Fin m) (coordRel m) where
  refl _ := ⟨le_rfl, le_rfl⟩
  trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  antisymm _ _ h1 h2 := Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h2.2 h1.2)

/-- `utilitarianRel m` is a complete preference relation on `Fin m × Fin m`. -/
theorem utilitarianRel_isPreferenceRel (m : ℕ) : Order.IsPreferenceRel (utilitarianRel m) :=
  ⟨fun x y ↦ le_total (y.1.1 + y.2.1) (x.1.1 + x.2.1), fun _ _ _ h1 h2 ↦ h2.trans h1⟩

private lemma coordRel_strictPart_iff {m : ℕ} {x y : Fin m × Fin m} :
    Order.StrictPart (coordRel m) x y ↔
      y.1.1 ≤ x.1.1 ∧ y.2.1 ≤ x.2.1 ∧ y.1.1 + y.2.1 < x.1.1 + x.2.1 := by
  rw [Order.strictPart_iff, coordRel_iff, coordRel_iff]; simp only [Fin.le_def]; omega

private lemma layerRemaining_coordRel_iff_and_layerSet {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (∀ p : Fin m × Fin m, p ∈ layerRemaining (coordRel m) i ↔ p.1.1 + p.2.1 + i ≤ 2 * (m - 1)) ∧
      (∀ p : Fin m × Fin m, p ∈ layerSet (coordRel m) i ↔ p.1.1 + p.2.1 + i = 2 * (m - 1)) := by
  have step j (hr : ∀ p : Fin m × Fin m, p ∈ layerRemaining (coordRel m) j ↔
      p.1.1 + p.2.1 + j ≤ 2 * (m - 1)) (p : Fin m × Fin m) :
      p ∈ layerSet (coordRel m) j ↔ p.1.1 + p.2.1 + j = 2 * (m - 1) := by
    rw [mem_layerSet_iff, hr]
    refine ⟨fun ⟨_, hm⟩ ↦ by_contra fun hn ↦ ?_, fun heq ↦ ⟨heq.le, fun q hq hst ↦ ?_⟩⟩
    · by_cases h1 : p.1.1 < m - 1
      · let q : Fin m × Fin m := (⟨p.1.1 + 1, by omega⟩, p.2)
        exact hm q ((hr q).mpr (by simp [q]; omega))
          (coordRel_strictPart_iff.mpr ⟨by simp [q], le_rfl, by simp [q]⟩)
      · let q : Fin m × Fin m := (p.1, ⟨p.2.1 + 1, by have := p.1.2; have := p.2.2; omega⟩)
        exact hm q ((hr q).mpr (by simp [q]; omega))
          (coordRel_strictPart_iff.mpr ⟨le_rfl, by simp [q], by simp [q]⟩)
    · rw [hr] at hq; rw [coordRel_strictPart_iff] at hst; omega
  induction i with
  | zero =>
    have h0 p : p ∈ layerRemaining (coordRel m) 0 ↔ p.1.1 + p.2.1 + 0 ≤ 2 * (m - 1) := by
      have := p.1.2; have := p.2.2
      simp only [layerRemaining_zero, Finset.mem_univ, true_iff]; omega
    exact ⟨h0, step 0 h0⟩
  | succ n ih =>
    have hs p : p ∈ layerRemaining (coordRel m) (n + 1) ↔ p.1.1 + p.2.1 + (n + 1) ≤ 2 * (m - 1) :=
      by rw [mem_layerRemaining_succ_iff, ← layerSet_def, ih.1 p, ih.2 p]; omega
    exact ⟨hs, step (n + 1) hs⟩

/-- Membership characterization for `layerSet (coordRel m) i` when `1 ≤ m`. -/
theorem mem_layerSet_coordRel_iff {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (p : Fin m × Fin m) :
    p ∈ layerSet (coordRel m) i ↔ p.1.1 + p.2.1 + i = 2 * (m - 1) :=
  (layerRemaining_coordRel_iff_and_layerSet hm i).2 p

/-- Characterization of the `i`-th maximal layer of `coordRel m` when `1 ≤ m`. -/
theorem layerSet_coordRel_eq {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    layerSet (coordRel m) i =
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1.1 + p.2.1 + i = 2 * (m - 1) := by
  classical
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_layerSet_coordRel_iff hm]

/-- `numLayers (coordRel m) = 2 * m - 1` when `1 ≤ m`. -/
theorem numLayers_coordRel {m : ℕ} (hm : 1 ≤ m) : numLayers (coordRel m) = 2 * m - 1 := by
  have hpre := (coordRel_isPartialOrder m).toIsPreorder
  have hlt := (layerSet_nonempty_iff hpre).mp
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), (mem_layerSet_coordRel_iff hm (2 * m - 1 - 1) _).mpr (by simp; omega)⟩
  have hge : ¬ 2 * m - 1 < numLayers (coordRel m) := fun h ↦ Finset.not_nonempty_empty
    ((show layerSet (coordRel m) (2 * m - 1) = ∅ from by
      ext p; simp [mem_layerSet_coordRel_iff hm]; omega) ▸ (layerSet_nonempty_iff hpre).mpr h)
  omega

private lemma canonicalCompletion_coordRel_of_pos {m : ℕ} (hm : 1 ≤ m) :
    canonicalCompletion (coordRel m) = utilitarianRel m := by
  have hidx (p : Fin m × Fin m) : layerIdx (coordRel m) p = 2 * (m - 1) - (p.1.1 + p.2.1) :=
    layerIdx_eq_of_mem
      ((mem_layerSet_coordRel_iff hm _ p).mpr (by have := p.1.2; have := p.2.2; omega))
  funext x y; apply propext; rw [canonicalCompletion_iff, utilitarianRel_iff, hidx x, hidx y]
  have := x.1.2; have := x.2.2; have := y.1.2; have := y.2.2; omega

/-- The canonical completion of `coordRel m` is `utilitarianRel m`. -/
theorem canonicalCompletion_coordRel (m : ℕ) :
    canonicalCompletion (coordRel m) = utilitarianRel m := by
  by_cases hm : 1 ≤ m
  · exact canonicalCompletion_coordRel_of_pos hm
  · obtain rfl : m = 0 := by omega
    funext ⟨x, _⟩; exact Fin.elim0 x

private lemma coordRel_satisfiesConditionStar_of_pos {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesConditionStar (coordRel m) := by
  classical
  rw [satisfiesConditionStar_iff]; intro i hi S hS hSne; rw [numLayers_coordRel hm] at hi
  let c : ℕ := 2 * (m - 1) - i; have hci : i ≤ 2 * (m - 1) := by omega
  have hM_iff (p : Fin m × Fin m) : p ∈ layerSet (coordRel m) i ↔ p.1.1 + p.2.1 = c := by
    rw [mem_layerSet_coordRel_iff hm]; omega
  let L : ℕ := c - (m - 1); let R : ℕ := min c (m - 1)
  let Y := conditionStarTarget (coordRel m) i S
  let R_Y := InvImage (coordRel m) (Subtype.val : {y : Fin m × Fin m // y ∈ Y} → Fin m × Fin m)
  have hR_Y : IsPartialOrder {y : Fin m × Fin m // y ∈ Y} R_Y :=
    { refl := fun _ ↦ ⟨le_rfl, le_rfl⟩
      trans := fun _ _ _ h1 h2 ↦ ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      antisymm := fun _ _ h1 h2 ↦
        Subtype.ext (Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h2.2 h1.2)) }
  let S_a : Finset ℕ := S.image (fun p ↦ p.1.1)
  have hM_range (p : Fin m × Fin m) (hp : p ∈ layerSet (coordRel m) i) : L ≤ p.1.1 ∧ p.1.1 ≤ R := by
    have := (hM_iff p).mp hp; have := p.1.2; have := p.2.2; omega
  obtain ⟨g_pt, hgM, hgS⟩ := Finset.exists_of_ssubset hS; let g := g_pt.1.1
  have hg_range := hM_range g_pt hgM
  have hgSa : g ∉ S_a := fun hg ↦ by
    obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hg
    have := (hM_iff s).mp (hS.1 hs); have := (hM_iff g_pt).mp hgM
    exact hgS (Prod.ext (Fin.ext hseq) (Fin.ext (by omega)) ▸ hs)
  have hY_nonSa {u v : Fin m} (hy : (u, v) ∈ Y) (a : ℕ)
      (hLa : L ≤ a) (haR : a ≤ R) (hua : u.1 ≤ a) (hav : a + v.1 ≤ c) : a ∈ S_a := by
    dsimp only [L, R] at hLa haR; let p : Fin m × Fin m := (⟨a, by omega⟩, ⟨c - a, by omega⟩)
    obtain ⟨⟨s, hs, hsy⟩, hnot⟩ := mem_conditionStarTarget_iff.mp hy
    rw [coordRel_strictPart_iff] at hsy; dsimp only at hsy; have := (hM_iff s).mp (hS.1 hs)
    exact Finset.mem_image.mpr ⟨p, by_contra fun hp ↦ hnot p
      ((hM_iff p).mpr (by dsimp only [p]; omega)) hp
      (coordRel_strictPart_iff.mpr ⟨hua, by dsimp only [p]; omega, by dsimp only [p]; omega⟩), rfl⟩
  have hTy_spec (y : Fin m × Fin m) (hy : y ∈ Y) :
      ∃ a₀ a₁ : ℕ, a₀ ∈ S_a ∧ a₁ ∈ S_a ∧ y.1.1 ≤ a₀ ∧ a₁ + y.2.1 ≤ c ∧
        (L < a₀ → y.1.1 = a₀) ∧ (a₁ < R → a₁ + y.2.1 = c) := by
    let T := S_a.filter fun a ↦ y.1.1 ≤ a ∧ a + y.2.1 ≤ c
    have hT_ne : T.Nonempty := by
      obtain ⟨⟨s, hs, hsy⟩, _⟩ := mem_conditionStarTarget_iff.mp hy
      rw [coordRel_strictPart_iff] at hsy; have := (hM_iff s).mp (hS.1 hs)
      exact ⟨s.1.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, hsy.1, by omega⟩⟩
    let a₀ := T.min' hT_ne; let a₁ := T.max' hT_ne
    have ha0 := Finset.mem_filter.mp (T.min'_mem hT_ne)
    have ha1 := Finset.mem_filter.mp (T.max'_mem hT_ne)
    obtain ⟨s₀, hs₀, hsa₀⟩ := Finset.mem_image.mp ha0.1
    obtain ⟨s₁, hs₁, hsa₁⟩ := Finset.mem_image.mp ha1.1
    have := hsa₀ ▸ hM_range s₀ (hS.1 hs₀); have := hsa₁ ▸ hM_range s₁ (hS.1 hs₁)
    refine ⟨a₀, a₁, ha0.1, ha1.1, ha0.2.1, ha1.2.2,
      fun hLa ↦ by_contra fun _ ↦ ?_, fun haR ↦ by_contra fun _ ↦ ?_⟩
    · have := T.min'_le (a₀ - 1) (Finset.mem_filter.mpr
        ⟨hY_nonSa hy _ (by omega) (by omega) (by omega) (by omega), by omega, by omega⟩); omega
    · have := T.le_max' (a₁ + 1) (Finset.mem_filter.mpr
        ⟨hY_nonSa hy _ (by omega) (by omega) (by omega) (by omega), by omega, by omega⟩); omega
  let e := S.equivFin
  let C (j : Fin S.card) := Finset.univ.filter fun y : {y : Fin m × Fin m // y ∈ Y} ↦
    if g < (e.symm j).1.1.1 then y.1.1 = (e.symm j).1.1 else y.1.2 = (e.symm j).1.2
  refine (Fintype.card_coe Y) ▸ preorderIndex_lt_two_pow_of_chainCover hR_Y
    (Finset.card_pos.mpr hSne) C (fun y ↦ ?_) fun j a ha b hb ↦ ?_
  · obtain ⟨a₀, a₁, ha₀S, ha₁S, hy1a0, ha1y2, hL_eq, hR_eq⟩ := hTy_spec y.1 y.2
    have hnb : ¬ (y.1.1.1 ≤ g ∧ g + y.1.2.1 ≤ c) :=
      fun ⟨h1, h2⟩ ↦ hgSa (hY_nonSa y.2 g hg_range.1 hg_range.2 h1 h2)
    by_cases hgu : g < y.1.1.1
    · obtain ⟨s, hsS, hsa⟩ := Finset.mem_image.mp ha₀S
      exact ⟨e ⟨s, hsS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        simp only [Equiv.symm_apply_apply, show g < s.1.1 by omega, ↓reduceIte]
        exact Fin.ext (hsa.symm ▸ hL_eq (by omega))⟩⟩
    · obtain ⟨s, hsS, hsa⟩ := Finset.mem_image.mp ha₁S
      have := (hM_iff s).mp (hS.1 hsS)
      exact ⟨e ⟨s, hsS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        simp only [Equiv.symm_apply_apply, show ¬ g < s.1.1 by omega, ↓reduceIte]
        have := hR_eq (by omega); exact Fin.ext (by omega)⟩⟩
  · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    rw [comparable_iff]; split_ifs at ha' hb'
    · rcases le_total a.1.2 b.1.2 with h | h
      exacts [Or.inr ⟨(ha'.trans hb'.symm).le, h⟩, Or.inl ⟨(hb'.trans ha'.symm).le, h⟩]
    · rcases le_total a.1.1 b.1.1 with h | h
      exacts [Or.inr ⟨h, (ha'.trans hb'.symm).le⟩, Or.inl ⟨h, (hb'.trans ha'.symm).le⟩]

/-- `coordRel m` satisfies Condition $(*)$ for every $m \in \mathbb{N}$. -/
theorem coordRel_satisfiesConditionStar (m : ℕ) : SatisfiesConditionStar (coordRel m) := by
  by_cases hm : 1 ≤ m
  · exact coordRel_satisfiesConditionStar_of_pos hm
  · obtain rfl : m = 0 := by omega
    rw [satisfiesConditionStar_iff]; intro i hi
    have := Nat.eq_zero_of_le_zero ((numLayers_le_card (coordRel 0)).trans (by simp)); omega

/-- **Proposition 11**: For every positive integer $m$, the unique best complete approximation of
`coordRel m` is `utilitarianRel m`. -/
theorem bcaSet_coordRel {m : ℕ} (hm : 1 ≤ m) : bcaSet (coordRel m) = {utilitarianRel m} := by
  rw [bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    (coordRel_isPartialOrder m).toIsPreorder (coordRel_satisfiesConditionStar_of_pos hm),
    canonicalCompletion_coordRel_of_pos hm]

end CoordinatewiseOrder

end Papers.arxiv_2311_06641
