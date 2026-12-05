module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.AlmostFactorBase

/-!
# Almost $5$-Star Factors for Even $t \in \{0, 2, 4\}$

This module formalizes Lemmas 3.4, 3.5, and 3.6 of Jehyun Lee and Melissa Keranen, *Uniformly
resolvable decompositions of $K_v-I$ into $5$-stars* (`arXiv:2312.09371v1`), constructing almost
$5$-star factors with $t \in \{0, 2, 4\}$ isolated vertices and no mixed stars on
$\{0, 1, \ldots, g - 1\}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_09371.blueprint_t0`, `Papers.arxiv_2312_09371.almost_factor_t0`:
  almost $5$-star factor with $t = 0$ on $30m + 12$ vertices for $m \ge 0$ (Lemma 3.4).
- `Papers.arxiv_2312_09371.blueprint_t2`, `Papers.arxiv_2312_09371.almost_factor_t2`:
  almost $5$-star factor with $t = 2$ on $30m + 2$ vertices for $m \ge 1$ (Lemma 3.5).
- `Papers.arxiv_2312_09371.blueprint_t4`, `Papers.arxiv_2312_09371.almost_factor_t4`:
  almost $5$-star factor with $t = 4$ on $30m + 22$ vertices for $m \ge 0$ (Lemma 3.6).

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 3.2, lines 496–715:
  Lemma 3.4 (`\label{t0}`, lines 496–562), Lemma 3.5 (`\label{t2}`, lines 568–641), and
  Lemma 3.6 (`\label{t4}`, lines 647–715).

## Formalization Notes

In the proof of Lemma 3.6 for odd $m \ge 3$ (`main.tex`, line 669), the center of the $i$-th pure
star in $P_2$ is printed as $(15m + 12) + i$ with first leaf $j = (30m + 26) - 29i$, which would
produce differences congruent to $5 \pmod{6}$; shifting the $P_2$ center to $(15m + 11) + i$
recovers the intended multiples of $6$ in $D_1^*$ while preserving Lemma 3.6 verbatim. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Private `P₀`/`P₂`/`iso` builders and pure-star assembly combinators -/

section Helpers

private def p2PureStars {g : ℕ} (C₀ J₀ B : ℕ) (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) (b : Fin B) : RawStar (Fin g) 5 where
  center := ⟨C₀ + (b.val + 1), by have := b.isLt; omega⟩
  leaves k := ⟨J₀ - 29 * (b.val + 1) - 6 * k.val, by have := b.isLt; have := k.isLt; omega⟩

@[simp] private theorem val_center_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) (b : Fin B) :
    ((p2PureStars C₀ J₀ B hJ hg b).center).val = C₀ + (b.val + 1) := rfl

@[simp] private theorem val_leaves_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) (b : Fin B) (k : Fin 5) :
    ((p2PureStars C₀ J₀ B hJ hg b).leaves k).val = J₀ - 29 * (b.val + 1) - 6 * k.val := rfl

private theorem center_lt_leaves_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) (b : Fin B) (k : Fin 5) :
    (p2PureStars C₀ J₀ B hJ hg b).center < (p2PureStars C₀ J₀ B hJ hg b).leaves k := by
  have := b.isLt; have := k.isLt
  change C₀ + (b.val + 1) < J₀ - 29 * (b.val + 1) - 6 * k.val; omega

private theorem vertex_bounds_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) (b : Fin B) (x : Unit ⊕ Fin 5) :
    C₀ + 1 ≤ ((p2PureStars C₀ J₀ B hJ hg b).vertex x).val ∧
      ((p2PureStars C₀ J₀ B hJ hg b).vertex x).val ≤ C₀ + 30 * B + 1 := by
  have := b.isLt; rcases x with ⟨⟩ | k
  · simp only [RawStar.vertex_inl, val_center_p2PureStars]; omega
  · have := k.isLt; simp only [RawStar.vertex_inr, val_leaves_p2PureStars]; omega

private theorem injective_vertex_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) : Function.Injective
      (fun p : Fin B × (Unit ⊕ Fin 5) ↦ (p2PureStars C₀ J₀ B hJ hg p.1).vertex p.2) := by
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
  have hv := congrArg Fin.val h; have := b₁.isLt; have := b₂.isLt
  rcases x₁ with ⟨⟩ | k₁ <;> rcases x₂ with ⟨⟩ | k₂
  · simp only [RawStar.vertex_inl, val_center_p2PureStars] at hv
    have hb : b₁.val = b₂.val := by omega
    exact Prod.ext (Fin.ext hb) rfl
  · have := k₂.isLt
    simp only [RawStar.vertex_inl, RawStar.vertex_inr, val_center_p2PureStars,
      val_leaves_p2PureStars] at hv; omega
  · have := k₁.isLt
    simp only [RawStar.vertex_inr, RawStar.vertex_inl, val_leaves_p2PureStars,
      val_center_p2PureStars] at hv; omega
  · have := k₁.isLt; have := k₂.isLt
    simp only [RawStar.vertex_inr, val_leaves_p2PureStars] at hv
    have hb : b₁.val = b₂.val := by omega
    have hk : k₁.val = k₂.val := by omega
    exact Prod.ext (Fin.ext hb) (congrArg Sum.inr (Fin.ext hk))

private theorem injective_diff_p2PureStars {g C₀ J₀ B : ℕ} (hJ : J₀ = C₀ + 30 * B + 30)
    (hg : C₀ + 30 * B + 1 < g) : Function.Injective (fun p : Fin B × Fin 5 ↦
      ((p2PureStars C₀ J₀ B hJ hg p.1).leaves p.2).val -
        ((p2PureStars C₀ J₀ B hJ hg p.1).center).val) := by
  rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
  have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
  simp only [val_leaves_p2PureStars, val_center_p2PureStars] at h
  have hb : b₁.val = b₂.val := by omega
  have hk : k₁.val = k₂.val := by omega
  exact Prod.ext (Fin.ext hb) (Fin.ext hk)

private def mkStar5 {g : ℕ} (c l0 l1 l2 l3 l4 : ℕ) (hc : c < g) (hl0 : l0 < g)
    (hl1 : l1 < g) (hl2 : l2 < g) (hl3 : l3 < g) (hl4 : l4 < g) : RawStar (Fin g) 5 where
  center := ⟨c, hc⟩
  leaves
    | ⟨0, _⟩ => ⟨l0, hl0⟩
    | ⟨1, _⟩ => ⟨l1, hl1⟩
    | ⟨2, _⟩ => ⟨l2, hl2⟩
    | ⟨3, _⟩ => ⟨l3, hl3⟩
    | ⟨_ + 4, _⟩ => ⟨l4, hl4⟩

@[simp] private theorem val_center_mkStar5 {g : ℕ} (c l0 l1 l2 l3 l4 : ℕ) (hc : c < g)
    (hl0 : l0 < g) (hl1 : l1 < g) (hl2 : l2 < g) (hl3 : l3 < g) (hl4 : l4 < g) :
    ((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).center).val = c := rfl

private theorem val_leaves_mkStar5_cases {g : ℕ} (c l0 l1 l2 l3 l4 : ℕ) (hc : c < g)
    (hl0 : l0 < g) (hl1 : l1 < g) (hl2 : l2 < g) (hl3 : l3 < g) (hl4 : l4 < g) (k : Fin 5) :
    (((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = l0 ∧ k.val = 0) ∨
      (((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = l1 ∧ k.val = 1) ∨
      (((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = l2 ∧ k.val = 2) ∨
      (((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = l3 ∧ k.val = 3) ∨
      (((mkStar5 c l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = l4 ∧ k.val = 4) := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)))

private abbrev extraDiffFn {g t : ℕ} (mixedStars : Fin (t % 2) → RawStar (Fin g) 5)
    (isoVerts : Fin t → Fin g) : (Fin (t % 2) × Fin 2) ⊕ Fin (t - 1) → ℕ :=
  Sum.elim
    (fun p ↦ ((mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
      ((mixedStars p.1).center).val)
    (fun r ↦ (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
      (isoVerts ⟨0, by have := r.isLt; omega⟩).val)

private abbrev pureDiffFn {g t nPure : ℕ} (pureStars : Fin nPure → RawStar (Fin g) 5)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) :
    (Fin nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3) → ℕ :=
  Sum.elim (fun p ↦ ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)
    (fun p ↦ ((mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
      ((mixedStars p.1).center).val)

private def IsoExtraSpec {g t : ℕ} (lo hi : ℕ)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g) : Prop :=
  StrictMono isoVerts ∧
    (∀ y, hi - lo < extraDiffFn mixedStars isoVerts y ∧
      extraDiffFn mixedStars isoVerts y ≤ (g - 1) / 2) ∧
    Function.Injective (extraDiffFn mixedStars isoVerts) ∧
    (∀ r : Fin (t - 1),
      6 * ((isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
        (isoVerts ⟨0, by have := r.isLt; omega⟩).val) + (5 - r.val) < 3 * g)

private theorem isoExtraSpec_t0 {g : ℕ} (lo hi : ℕ) :
    IsoExtraSpec (g := g) (t := 0) lo hi Fin.elim0 Fin.elim0 :=
  ⟨fun r ↦ Fin.elim0 r, fun y ↦ y.elim (fun p ↦ Fin.elim0 p.1) Fin.elim0,
    fun y _ _ ↦ y.elim (fun p ↦ Fin.elim0 p.1) Fin.elim0, fun r ↦ Fin.elim0 r⟩

private def mkIso2 {g : ℕ} (x0 x1 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g) : Fin 2 → Fin g
  | ⟨0, _⟩ => ⟨x0, hx0⟩
  | ⟨_ + 1, _⟩ => ⟨x1, hx1⟩

private theorem val_mkIso2_cases {g : ℕ} (x0 x1 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g) (r : Fin 2) :
    ((mkIso2 x0 x1 hx0 hx1 r).val = x0 ∧ r.val = 0) ∨
      ((mkIso2 x0 x1 hx0 hx1 r).val = x1 ∧ r.val = 1) := by
  rcases r with ⟨_ | r, hr⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, by dsimp only; omega⟩

private theorem isoExtraSpec_mkIso2 {g : ℕ} (lo hi x0 x1 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g)
    (hb : x0 < x1 ∧ hi - lo < x1 - x0 ∧ x1 - x0 ≤ (g - 1) / 2 ∧ 6 * (x1 - x0) + 5 < 3 * g) :
    IsoExtraSpec lo hi Fin.elim0 (mkIso2 x0 x1 hx0 hx1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab; have hab' : a.val < b.val := hab
    change (mkIso2 x0 x1 hx0 hx1 a).val < (mkIso2 x0 x1 hx0 hx1 b).val
    have := val_mkIso2_cases x0 x1 hx0 hx1 a; have := val_mkIso2_cases x0 x1 hx0 hx1 b; omega
  · rintro (⟨m0, _⟩ | ⟨_ | r, hr⟩); · exact Fin.elim0 m0
    · change hi - lo < x1 - x0 ∧ x1 - x0 ≤ (g - 1) / 2; omega
    · omega
  · rintro (⟨m₁, _⟩ | r₁) (⟨m₂, _⟩ | r₂) _ <;> try exact Fin.elim0 m₁
    · exact Fin.elim0 m₂
    · have hr : r₁.val = r₂.val := by have := r₁.isLt; have := r₂.isLt; omega
      exact congrArg Sum.inr (Fin.ext hr)
  · rintro ⟨_ | r, hr⟩; · change 6 * (x1 - x0) + (5 - 0) < 3 * g; omega
    · omega

private def mkIso4 {g : ℕ} (x0 x1 x2 x3 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g)
    (hx2 : x2 < g) (hx3 : x3 < g) : Fin 4 → Fin g
  | ⟨0, _⟩ => ⟨x0, hx0⟩
  | ⟨1, _⟩ => ⟨x1, hx1⟩
  | ⟨2, _⟩ => ⟨x2, hx2⟩
  | ⟨_ + 3, _⟩ => ⟨x3, hx3⟩

private theorem val_mkIso4_cases {g : ℕ} (x0 x1 x2 x3 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g)
    (hx2 : x2 < g) (hx3 : x3 < g) (r : Fin 4) :
    ((mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 r).val = x0 ∧ r.val = 0) ∨
      ((mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 r).val = x1 ∧ r.val = 1) ∨
      ((mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 r).val = x2 ∧ r.val = 2) ∨
      ((mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 r).val = x3 ∧ r.val = 3) := by
  rcases r with ⟨_ | _ | _ | r, hr⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩))

private theorem isoExtraSpec_mkIso4 {g : ℕ} (lo hi x0 x1 x2 x3 : ℕ) (hx0 : x0 < g) (hx1 : x1 < g)
    (hx2 : x2 < g) (hx3 : x3 < g)
    (hb : x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ hi - lo < x1 - x0 ∧ x3 - x0 ≤ (g - 1) / 2 ∧
      6 * (x1 - x0) + 5 < 3 * g ∧ 6 * (x2 - x0) + 4 < 3 * g ∧ 6 * (x3 - x0) + 3 < 3 * g) :
    IsoExtraSpec lo hi Fin.elim0 (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab; have hab' : a.val < b.val := hab
    change (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 a).val < (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 b).val
    have := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 a
    have := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 b; omega
  · rintro (⟨m0, _⟩ | r); · exact Fin.elim0 m0
    · have hc := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨r.val + 1, by have := r.isLt; omega⟩
      have hc0 : (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨0, by omega⟩).val = x0 := rfl
      dsimp only [extraDiffFn, Sum.elim_inr] at hc ⊢; rw [hc0]; have := r.isLt; omega
  · rintro (⟨m₁, _⟩ | r₁) (⟨m₂, _⟩ | r₂) h <;> try exact Fin.elim0 m₁
    · exact Fin.elim0 m₂
    · dsimp only [extraDiffFn, Sum.elim_inr] at h
      have hc₁ := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨r₁.val + 1, by omega⟩
      have hc₂ := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨r₂.val + 1, by omega⟩
      have hc₀ : (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨0, by omega⟩).val = x0 := rfl
      rw [hc₀] at h; dsimp only at hc₁ hc₂
      have hr : r₁.val = r₂.val := by omega
      exact congrArg Sum.inr (Fin.ext hr)
  · intro r
    have hc := val_mkIso4_cases x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨r.val + 1, by have := r.isLt; omega⟩
    have hc0 : (mkIso4 x0 x1 x2 x3 hx0 hx1 hx2 hx3 ⟨0, by omega⟩).val = x0 := rfl
    dsimp only at hc; rw [hc0]; have := r.isLt; omega

private def PureBlockSpec {g t nPure : ℕ} (pureStars : Fin nPure → RawStar (Fin g) 5)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g) : Prop :=
  Function.Injective
    (Sum.elim (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2)
      (Sum.elim (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (mixedStars p.1).vertex p.2) isoVerts)) ∧
    (∀ idx k, (pureStars idx).center < (pureStars idx).leaves k) ∧
    (∀ e, 1 ≤ pureDiffFn pureStars mixedStars e ∧
      pureDiffFn pureStars mixedStars e ≤ (g - 1) / 2) ∧
    Function.Injective (pureDiffFn pureStars mixedStars)

private theorem mkPureBlockSpec_even {g t nPure : ℕ} (ht : t % 2 = 0)
    (pureStars : Fin nPure → RawStar (Fin g) 5)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hiso_mono : StrictMono isoVerts)
    (hpure_v_inj : Function.Injective
      (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2))
    (hdisj : ∀ (p : Fin nPure × (Unit ⊕ Fin 5)) (r : Fin t),
      (pureStars p.1).vertex p.2 ≠ isoVerts r)
    (hpure_lt : ∀ idx k, (pureStars idx).center < (pureStars idx).leaves k)
    (hpure_rng : ∀ (idx : Fin nPure) (k : Fin 5),
      1 ≤ ((pureStars idx).leaves k).val - ((pureStars idx).center).val ∧
        ((pureStars idx).leaves k).val - ((pureStars idx).center).val ≤ (g - 1) / 2)
    (hpure_d_inj : Function.Injective (fun p : Fin nPure × Fin 5 ↦
      ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)) :
    PureBlockSpec pureStars mixedStars isoVerts := by
  refine ⟨?_, hpure_lt, ?_, ?_⟩
  · rintro (p₁ | (⟨m₁, _⟩ | r₁))
    · rintro (p₂ | (⟨m₂, _⟩ | r₂)) h
      · exact congrArg Sum.inl (hpure_v_inj h)
      · exact absurd m₂.isLt (by omega)
      · exact absurd h (hdisj p₁ r₂)
    · exact absurd m₁.isLt (by omega)
    · rintro (p₂ | (⟨m₂, _⟩ | r₂)) h
      · exact absurd h.symm (hdisj p₂ r₁)
      · exact absurd m₂.isLt (by omega)
      · exact congrArg (Sum.inr ∘ Sum.inr) (hiso_mono.injective h)
  · rintro (⟨idx, k⟩ | ⟨m0, _⟩); · exact hpure_rng idx k
    · exact absurd m0.isLt (by omega)
  · rintro (⟨i₁, k₁⟩ | ⟨m₁, _⟩)
    · rintro (⟨i₂, k₂⟩ | ⟨m₂, _⟩) h
      · exact congrArg Sum.inl (hpure_d_inj (a₁ := (i₁, k₁)) (a₂ := (i₂, k₂)) h)
      · exact absurd m₂.isLt (by omega)
    · exact absurd m₁.isLt (by omega)

private def combineP1P2 {g : ℕ} (A C₀ J₀ B nPure : ℕ) (hA : 6 * A ≤ g)
    (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g) (hAB : A + B = nPure)
    (idx : Fin nPure) : RawStar (Fin g) 5 :=
  if h : idx.val < A then p1PureStars A hA ⟨idx.val, h⟩
  else p2PureStars C₀ J₀ B hJ hg ⟨idx.val - A, by have := idx.isLt; omega⟩

private theorem combineP1P2_core {g : ℕ} (A C₀ J₀ B nPure : ℕ)
    (hA : 6 * A ≤ g) (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g)
    (hAB : A + B = nPure) (hsep : 6 * A ≤ C₀ + 1) :
    Function.Injective (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦
      (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB p.1).vertex p.2) ∧
    (∀ idx k, (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).center <
      (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).leaves k) ∧
    (∀ (idx : Fin nPure) (x : Unit ⊕ Fin 5),
      ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).vertex x).val < 6 * A ∨
        (C₀ + 1 ≤ ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).vertex x).val ∧
          ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).vertex x).val ≤ C₀ + 30 * B + 1)) ∧
    (∀ (idx : Fin nPure) (k : Fin 5),
      let d := ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).leaves k).val -
        ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB idx).center).val
      (1 ≤ d ∧ d < 6 * A ∧ d % 6 ≠ 0) ∨ (6 ≤ d ∧ d ≤ 30 * B ∧ d % 6 = 0)) ∧
    Function.Injective (fun p : Fin nPure × Fin 5 ↦
      ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB p.1).leaves p.2).val -
        ((combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB p.1).center).val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have := i₁.isLt; have := i₂.isLt
    by_cases h₁ : i₁.val < A <;> by_cases h₂ : i₂.val < A <;>
      simp only [combineP1P2, h₁, h₂, ↓reduceDIte] at h
    · have hinj := injective_vertex_p1PureStars hA (a₁ := (⟨i₁.val, h₁⟩, x₁))
        (a₂ := (⟨i₂.val, h₂⟩, x₂)) h
      have hi : i₁.val = i₂.val := congrArg (fun q ↦ q.1.val) hinj
      have hx : x₁ = x₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hx
    · have := vertex_lt_p1PureStars hA ⟨i₁.val, h₁⟩ x₁
      have := (vertex_bounds_p2PureStars hJ hg ⟨i₂.val - A, by omega⟩ x₂).1
      have := congrArg Fin.val h; omega
    · have := (vertex_bounds_p2PureStars hJ hg ⟨i₁.val - A, by omega⟩ x₁).1
      have := vertex_lt_p1PureStars hA ⟨i₂.val, h₂⟩ x₂
      have := congrArg Fin.val h; omega
    · have hinj := injective_vertex_p2PureStars hJ hg
        (a₁ := (⟨i₁.val - A, by omega⟩, x₁)) (a₂ := (⟨i₂.val - A, by omega⟩, x₂)) h
      have hi' : i₁.val - A = i₂.val - A := congrArg (fun q ↦ q.1.val) hinj
      have hi : i₁.val = i₂.val := by omega
      have hx : x₁ = x₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hx
  · intro idx k; by_cases h : idx.val < A <;> simp only [combineP1P2, h, ↓reduceDIte]
    · exact center_lt_leaves_p1PureStars hA ⟨idx.val, h⟩ k
    · exact center_lt_leaves_p2PureStars hJ hg _ k
  · intro idx x; by_cases h : idx.val < A <;> simp only [combineP1P2, h, ↓reduceDIte]
    · exact Or.inl (vertex_lt_p1PureStars hA ⟨idx.val, h⟩ x)
    · exact Or.inr (vertex_bounds_p2PureStars hJ hg ⟨idx.val - A, by have := idx.isLt; omega⟩ x)
  · intro idx k; have := idx.isLt; have := k.isLt
    by_cases h : idx.val < A
    · refine Or.inl ?_; simp only [combineP1P2, h, ↓reduceDIte, val_leaves_p1PureStars,
        val_center_p1PureStars]; omega
    · refine Or.inr ?_; simp only [combineP1P2, h, ↓reduceDIte, val_leaves_p2PureStars,
        val_center_p2PureStars]; omega
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have := i₁.isLt; have := i₂.isLt; have := k₁.isLt; have := k₂.isLt
    by_cases h₁ : i₁.val < A <;> by_cases h₂ : i₂.val < A <;>
      simp only [combineP1P2, h₁, h₂, ↓reduceDIte] at h
    · have hinj := injective_diff_p1PureStars hA (a₁ := (⟨i₁.val, h₁⟩, k₁))
        (a₂ := (⟨i₂.val, h₂⟩, k₂)) h
      have hi : i₁.val = i₂.val := congrArg (fun q ↦ q.1.val) hinj
      have hk : k₁ = k₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hk
    · simp only [val_leaves_p1PureStars, val_center_p1PureStars, val_leaves_p2PureStars,
        val_center_p2PureStars] at h; omega
    · simp only [val_leaves_p1PureStars, val_center_p1PureStars, val_leaves_p2PureStars,
        val_center_p2PureStars] at h; omega
    · have hinj := injective_diff_p2PureStars hJ hg
        (a₁ := (⟨i₁.val - A, by omega⟩, k₁)) (a₂ := (⟨i₂.val - A, by omega⟩, k₂)) h
      have hi' : i₁.val - A = i₂.val - A := congrArg (fun q ↦ q.1.val) hinj
      have hi : i₁.val = i₂.val := by omega
      have hk : k₁ = k₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hk

private def mkBlueprintP1P2 {g t : ℕ} (ht : t % 2 = 0) (A C₀ J₀ B nPure nPrime lo hi : ℕ)
    (hA : 6 * A ≤ g) (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g)
    (hAB : A + B = nPure)
    (hbounds : 12 ≤ g ∧ t < 6 ∧ g % 6 = t ∧ 6 * A ≤ C₀ + 1 ∧ 6 * A - 1 ≤ (g - 1) / 2 ∧
      30 * B ≤ (g - 1) / 2 ∧ 6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g ∧
      5 * nPure + 3 * (t % 2) = (g - 1) / 2 ∧ 6 * (hi - lo) + 5 < 3 * g)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hiso : IsoExtraSpec lo hi mixedStars isoVerts)
    (hdisj : ∀ (p : Fin nPure × (Unit ⊕ Fin 5)) (r : Fin t),
      (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB p.1).vertex p.2 ≠ isoVerts r)
    (hunused_nat : ∀ v : ℕ, v < g → ¬ (v < 6 * A) →
      (0 < B → v ≠ C₀ + 1 ∧ v ≠ J₀ - 29) → (∀ r : Fin t, v ≠ (isoVerts r).val) →
      lo ≤ v ∧ v ≤ hi) : AlmostFactorBlueprint g t :=
  have hc := combineP1P2_core A C₀ J₀ B nPure hA hJ hg hAB hbounds.2.2.2.1
  have hp := mkPureBlockSpec_even ht (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB) mixedStars
    isoVerts hiso.1 hc.1 hdisj hc.2.1
    (fun idx k ↦ by have hd := hc.2.2.2.1 idx k; dsimp only at hd; omega) hc.2.2.2.2
  AlmostFactorBlueprint.ofGreedy hbounds.1 hbounds.2.1 hbounds.2.2.1 nPure nPrime
    (combineP1P2 A C₀ J₀ B nPure hA hJ hg hAB) mixedStars isoVerts hiso.1
    hbounds.2.2.2.2.2.2.1 hbounds.2.2.2.2.2.2.2.1
    hp.1 hp.2.1 (fun m0 ↦ absurd m0.isLt (by omega)) hp.2.2.1 hp.2.2.2 lo hi
    hbounds.2.2.2.2.2.2.2.2
    (by
      intro v hnot; have hnotA : ¬ A < A := Nat.lt_irrefl A
      refine hunused_nat v.val v.isLt (fun hvA ↦ ?_) (fun hB ↦ ⟨fun hvC ↦ ?_, fun hvJ ↦ ?_⟩)
        (fun r hvr ↦ hnot (.inr (.inr r)) (Fin.ext hvr.symm))
      · obtain ⟨⟨a, x⟩, hx⟩ := mem_p1PureStars_of_lt hA hvA; have ha : a.val < A := a.isLt
        exact hnot (.inl (⟨a.val, by omega⟩, x)) (by simp [combineP1P2, ha, hx])
      · refine hnot (.inl (⟨A, by omega⟩, .inl ())) (Fin.ext ?_)
        simp only [Sum.elim_inl, combineP1P2, hnotA, ↓reduceDIte, RawStar.vertex_inl,
          val_center_p2PureStars]; omega
      · refine hnot (.inl (⟨A, by omega⟩, .inr ⟨0, by omega⟩)) (Fin.ext ?_)
        simp only [Sum.elim_inl, combineP1P2, hnotA, ↓reduceDIte, RawStar.vertex_inr,
          val_leaves_p2PureStars]; omega)
    hiso.2.1 hiso.2.2.1 hiso.2.2.2

private def combineP0P1P2 {g : ℕ} (p0 : RawStar (Fin g) 5) (A C₀ J₀ B nPure : ℕ)
    (hA : 6 * A ≤ g) (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g)
    (hAB : 1 + A + B = nPure) (idx : Fin nPure) : RawStar (Fin g) 5 :=
  if _ : idx.val = 0 then p0
  else combineP1P2 A C₀ J₀ B (A + B) hA hJ hg rfl ⟨idx.val - 1, by have := idx.isLt; omega⟩

private theorem combineP0P1P2_props {g t : ℕ} (ht : t % 2 = 0)
    (A C₀ J₀ B nPure l0 l1 l2 l3 l4 : ℕ)
    (hc : C₀ < g) (hl0 : l0 < g) (hl1 : l1 < g) (hl2 : l2 < g) (hl3 : l3 < g) (hl4 : l4 < g)
    (hA : 6 * A ≤ g) (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g)
    (hAB : 1 + A + B = nPure)
    (hb : C₀ + 30 * B + 1 < l4 ∧ l4 < l3 ∧ l3 < l2 ∧ l2 < l1 ∧ l1 < l0 ∧
      6 * A ≤ C₀ ∧ 6 * A - 1 ≤ (g - 1) / 2 ∧ l0 - C₀ ≤ (g - 1) / 2)
    (hp0_mod : ((l0 - C₀) % 6 = 0 ∨ 6 * A ≤ l0 - C₀) ∧
      ((l1 - C₀) % 6 = 0 ∨ 6 * A ≤ l1 - C₀) ∧ ((l2 - C₀) % 6 = 0 ∨ 6 * A ≤ l2 - C₀) ∧
      ((l3 - C₀) % 6 = 0 ∨ 6 * A ≤ l3 - C₀) ∧ ((l4 - C₀) % 6 = 0 ∨ 6 * A ≤ l4 - C₀))
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hiso_mono : StrictMono isoVerts)
    (hiso_disj : ∀ r : Fin t,
      let v := (isoVerts r).val
      ¬ (v < 6 * A) ∧ v ≠ C₀ ∧ ¬ (C₀ + 1 ≤ v ∧ v ≤ C₀ + 30 * B + 1) ∧
        v ≠ l0 ∧ v ≠ l1 ∧ v ≠ l2 ∧ v ≠ l3 ∧ v ≠ l4) :
    PureBlockSpec
      (combineP0P1P2 (mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4) A C₀ J₀ B nPure hA hJ hg
        hAB)
      mixedStars isoVerts := by
  have hp0_d : ∀ k : Fin 5,
      let d := ((mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val - C₀
      30 * B < d ∧ d ≤ (g - 1) / 2 ∧ (d % 6 = 0 ∨ 6 * A ≤ d) := by
    have hlin : (30 * B < l0 - C₀ ∧ l0 - C₀ ≤ (g - 1) / 2) ∧
        (30 * B < l1 - C₀ ∧ l1 - C₀ ≤ (g - 1) / 2) ∧ (30 * B < l2 - C₀ ∧ l2 - C₀ ≤ (g - 1) / 2) ∧
        (30 * B < l3 - C₀ ∧ l3 - C₀ ≤ (g - 1) / 2) ∧ (30 * B < l4 - C₀ ∧ l4 - C₀ ≤ (g - 1) / 2) :=
      by clear hp0_mod hiso_disj hiso_mono mixedStars isoVerts; omega
    intro k; dsimp only
    rcases val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k with
      ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ <;> rw [hl]
    · exact ⟨hlin.1.1, hlin.1.2, hp0_mod.1⟩
    · exact ⟨hlin.2.1.1, hlin.2.1.2, hp0_mod.2.1⟩
    · exact ⟨hlin.2.2.1.1, hlin.2.2.1.2, hp0_mod.2.2.1⟩
    · exact ⟨hlin.2.2.2.1.1, hlin.2.2.2.1.2, hp0_mod.2.2.2.1⟩
    · exact ⟨hlin.2.2.2.2.1, hlin.2.2.2.2.2, hp0_mod.2.2.2.2⟩
  clear hp0_mod
  have hp0_v : ∀ x : Unit ⊕ Fin 5,
      ((mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).vertex x).val = C₀ ∨
        C₀ + 30 * B + 1 < ((mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).vertex x).val := by
    rintro (⟨⟩ | k)
    · rw [RawStar.vertex_inl]; exact Or.inl rfl
    · rw [RawStar.vertex_inr]
      have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k
      exact Or.inr (by omega)
  have hcore := combineP1P2_core A C₀ J₀ B (A + B) hA hJ hg rfl (by omega)
  refine mkPureBlockSpec_even ht _ mixedStars isoVerts hiso_mono ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have := i₁.isLt; have := i₂.isLt; have hv := congrArg Fin.val h
    by_cases h0₁ : i₁.val = 0 <;> by_cases h0₂ : i₂.val = 0 <;>
      simp only [combineP0P1P2, h0₁, h0₂, ↓reduceDIte] at h hv
    · refine Prod.ext (Fin.ext (h0₁.trans h0₂.symm)) ?_
      rcases x₁ with ⟨⟩ | k₁ <;> rcases x₂ with ⟨⟩ | k₂
      · rfl
      · simp only [RawStar.vertex_inl, RawStar.vertex_inr, val_center_mkStar5] at hv
        have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₂; omega
      · simp only [RawStar.vertex_inr, RawStar.vertex_inl, val_center_mkStar5] at hv
        have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₁; omega
      · simp only [RawStar.vertex_inr] at hv
        have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₁
        have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₂
        have hk : k₁.val = k₂.val := by omega
        exact congrArg Sum.inr (Fin.ext hk)
    · have hb₁ := hp0_v x₁; have hb₂ := hcore.2.2.1 ⟨i₂.val - 1, by omega⟩ x₂; omega
    · have hb₁ := hcore.2.2.1 ⟨i₁.val - 1, by omega⟩ x₁; have hb₂ := hp0_v x₂; omega
    · have hinj := hcore.1 (a₁ := (⟨i₁.val - 1, by omega⟩, x₁))
        (a₂ := (⟨i₂.val - 1, by omega⟩, x₂)) h
      have hi' : i₁.val - 1 = i₂.val - 1 := congrArg (fun q ↦ q.1.val) hinj
      have hi : i₁.val = i₂.val := by omega
      have hx : x₁ = x₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hx
  · rintro ⟨i, x⟩ r heq
    have hv := congrArg Fin.val heq; have hrd := hiso_disj r; dsimp only at hrd
    by_cases h0 : i.val = 0 <;> simp only [combineP0P1P2, h0, ↓reduceDIte] at hv
    · rcases x with ⟨⟩ | k
      · simp only [RawStar.vertex_inl, val_center_mkStar5] at hv; omega
      · simp only [RawStar.vertex_inr] at hv
        have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k; omega
    · have := hcore.2.2.1 ⟨i.val - 1, by have := i.isLt; omega⟩ x; omega
  · intro idx k; by_cases h0 : idx.val = 0 <;> simp only [combineP0P1P2, h0, ↓reduceDIte]
    · change C₀ < ((mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val
      have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k; omega
    · exact hcore.2.1 ⟨idx.val - 1, by have := idx.isLt; omega⟩ k
  · intro idx k; by_cases h0 : idx.val = 0 <;> simp only [combineP0P1P2, h0, ↓reduceDIte]
    · simp only [val_center_mkStar5]; have hd := hp0_d k; dsimp only at hd; omega
    · have hd := hcore.2.2.2.1 ⟨idx.val - 1, by have := idx.isLt; omega⟩ k; dsimp only at hd; omega
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h; have := i₁.isLt; have := i₂.isLt
    by_cases h0₁ : i₁.val = 0 <;> by_cases h0₂ : i₂.val = 0 <;>
      simp only [combineP0P1P2, h0₁, h0₂, ↓reduceDIte] at h
    · simp only [val_center_mkStar5] at h
      have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₁
      have := val_leaves_mkStar5_cases C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4 k₂
      have hk : k₁.val = k₂.val := by omega
      exact Prod.ext (Fin.ext (h0₁.trans h0₂.symm)) (Fin.ext hk)
    · simp only [val_center_mkStar5] at h
      have hd₁ := hp0_d k₁; have hd₂ := hcore.2.2.2.1 ⟨i₂.val - 1, by omega⟩ k₂
      dsimp only at hd₁ hd₂; omega
    · simp only [val_center_mkStar5] at h
      have hd₁ := hcore.2.2.2.1 ⟨i₁.val - 1, by omega⟩ k₁; have hd₂ := hp0_d k₂
      dsimp only at hd₁ hd₂; omega
    · have hinj := hcore.2.2.2.2 (a₁ := (⟨i₁.val - 1, by omega⟩, k₁))
        (a₂ := (⟨i₂.val - 1, by omega⟩, k₂)) h
      have hi' : i₁.val - 1 = i₂.val - 1 := congrArg (fun q ↦ q.1.val) hinj
      have hi : i₁.val = i₂.val := by omega
      have hk : k₁ = k₂ := congrArg Prod.snd hinj
      exact Prod.ext (Fin.ext hi) hk

private def mkBlueprintP0P1P2 {g t : ℕ} (ht : t % 2 = 0)
    (A C₀ J₀ B nPure nPrime l0 l1 l2 l3 l4 lo hi : ℕ)
    (hc : C₀ < g) (hl0 : l0 < g) (hl1 : l1 < g) (hl2 : l2 < g) (hl3 : l3 < g) (hl4 : l4 < g)
    (hA : 6 * A ≤ g) (hJ : J₀ = C₀ + 30 * B + 30) (hg : C₀ + 30 * B + 1 < g)
    (hAB : 1 + A + B = nPure)
    (hbounds : 12 ≤ g ∧ t < 6 ∧ g % 6 = t ∧
      (C₀ + 30 * B + 1 < l4 ∧ l4 < l3 ∧ l3 < l2 ∧ l2 < l1 ∧ l1 < l0 ∧
        6 * A ≤ C₀ ∧ 6 * A - 1 ≤ (g - 1) / 2 ∧ l0 - C₀ ≤ (g - 1) / 2) ∧
      6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g ∧
      5 * nPure + 3 * (t % 2) = (g - 1) / 2 ∧ 6 * (hi - lo) + 5 < 3 * g)
    (hp0_mod : ((l0 - C₀) % 6 = 0 ∨ 6 * A ≤ l0 - C₀) ∧
      ((l1 - C₀) % 6 = 0 ∨ 6 * A ≤ l1 - C₀) ∧ ((l2 - C₀) % 6 = 0 ∨ 6 * A ≤ l2 - C₀) ∧
      ((l3 - C₀) % 6 = 0 ∨ 6 * A ≤ l3 - C₀) ∧ ((l4 - C₀) % 6 = 0 ∨ 6 * A ≤ l4 - C₀))
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hiso : IsoExtraSpec lo hi mixedStars isoVerts)
    (hiso_disj : ∀ r : Fin t,
      let v := (isoVerts r).val
      ¬ (v < 6 * A) ∧ v ≠ C₀ ∧ ¬ (C₀ + 1 ≤ v ∧ v ≤ C₀ + 30 * B + 1) ∧
        v ≠ l0 ∧ v ≠ l1 ∧ v ≠ l2 ∧ v ≠ l3 ∧ v ≠ l4)
    (hunused_nat : ∀ v : ℕ, v < g → ¬ (v < 6 * A) →
      v ≠ C₀ → v ≠ l0 → v ≠ l1 → v ≠ l2 → v ≠ l3 → v ≠ l4 →
      (∀ r : Fin t, v ≠ (isoVerts r).val) → lo ≤ v ∧ v ≤ hi) : AlmostFactorBlueprint g t :=
  have hp := combineP0P1P2_props ht A C₀ J₀ B nPure l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4
    hA hJ hg hAB hbounds.2.2.2.1 hp0_mod mixedStars isoVerts hiso.1 hiso_disj
  AlmostFactorBlueprint.ofGreedy hbounds.1 hbounds.2.1 hbounds.2.2.1 nPure nPrime
    (combineP0P1P2 (mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4) A C₀ J₀ B nPure hA hJ hg
      hAB)
    mixedStars isoVerts hiso.1 hbounds.2.2.2.2.1 hbounds.2.2.2.2.2.1
    hp.1 hp.2.1 (fun m0 ↦ absurd m0.isLt (by omega)) hp.2.2.1 hp.2.2.2 lo hi
    hbounds.2.2.2.2.2.2
    (by
      intro v hnot; have h0p : (0 : ℕ) < nPure := by omega
      have hleaf : ∀ k : Fin 5,
          ((mkStar5 C₀ l0 l1 l2 l3 l4 hc hl0 hl1 hl2 hl3 hl4).leaves k).val = v.val → False :=
        fun k hkv ↦ hnot (.inl (⟨0, h0p⟩, .inr k)) (Fin.ext (by
          simp only [Sum.elim_inl, combineP0P1P2, ↓reduceDIte, RawStar.vertex_inr, hkv]))
      refine hunused_nat v.val v.isLt (fun hvA ↦ ?_) (fun hvC ↦ ?_)
        (fun h0 ↦ hleaf ⟨0, by omega⟩ h0.symm) (fun h1 ↦ hleaf ⟨1, by omega⟩ h1.symm)
        (fun h2 ↦ hleaf ⟨2, by omega⟩ h2.symm) (fun h3 ↦ hleaf ⟨3, by omega⟩ h3.symm)
        (fun h4 ↦ hleaf ⟨4, by omega⟩ h4.symm)
        (fun r hvr ↦ hnot (.inr (.inr r)) (Fin.ext hvr.symm))
      · obtain ⟨⟨a, x⟩, hx⟩ := mem_p1PureStars_of_lt hA hvA
        have ha0 : a.val + 1 ≠ 0 := by omega
        have ha1 : a.val + 1 - 1 < A := by have := a.isLt; omega
        exact hnot (.inl (⟨a.val + 1, by have := a.isLt; omega⟩, x))
          (by simp only [Sum.elim_inl, combineP0P1P2, combineP1P2, ha0, ha1, ↓reduceDIte]; exact hx)
      · exact hnot (.inl (⟨0, h0p⟩, .inl ())) (Fin.ext (by
          simp only [Sum.elim_inl, combineP0P1P2, ↓reduceDIte, RawStar.vertex_inl,
            val_center_mkStar5, hvC])))
    hiso.2.1 hiso.2.2.1 hiso.2.2.2

end Helpers

/-! ### Case `t = 0` (`g = 30 * m + 12`, `m ≥ 0`) -/

section CaseT0

private def blueprint_t0_odd (m : ℕ) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 12) 0 :=
  mkBlueprintP0P1P2 rfl
    ((5 * m + 1) / 2) (15 * m + 6) (30 * m + 21) ((m - 1) / 2) (3 * m + 1) (2 * m + 1)
    (30 * m + 11) (30 * m + 10) (30 * m + 9) (30 * m + 3) (30 * m - 3) (15 * m + 3) (30 * m + 8)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    Fin.elim0 Fin.elim0 (isoExtraSpec_t0 _ _) (fun r ↦ Fin.elim0 r)
    (by intro v _ _ _ _ _ _ _ _ _; omega)

private def blueprint_t0_even (m : ℕ) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 12) 0 :=
  mkBlueprintP1P2 rfl
    ((5 * m + 2) / 2) (15 * m + 5) (30 * m + 35) (m / 2) (3 * m + 1) (2 * m + 1)
    (15 * m + 6) (30 * m + 11) (by omega) (by omega) (by omega) (by omega) (by omega)
    Fin.elim0 Fin.elim0 (isoExtraSpec_t0 _ _) (fun _ r ↦ Fin.elim0 r)
    (by intro v _ _ _ _; omega)

/-- Structured `AlmostFactorBlueprint` for `t = 0` on `Fin (30 * m + 12)` (`m ≥ 0`), with
`3 * m + 1` pure `5`-stars, `0` mixed stars, `2 * m + 1` prime `5`-stars, and `0` isolated
vertices. -/
def blueprint_t0 (m : ℕ) : AlmostFactorBlueprint (30 * m + 12) 0 :=
  if hodd : m % 2 = 1 then blueprint_t0_odd m hodd else blueprint_t0_even m (by omega)

@[simp] theorem nPure_blueprint_t0 (m : ℕ) : (blueprint_t0 m).nPure = 3 * m + 1 := by
  have h := (blueprint_t0 m).pure_edges_eq; omega

@[simp] theorem nPrime_blueprint_t0 (m : ℕ) : (blueprint_t0 m).nPrime = 2 * m + 1 := by
  have h1 := (blueprint_t0 m).pure_edges_eq; have h2 := (blueprint_t0 m).card_eq; omega

/-- For every `m ≥ 0`, `completeGraph (Fin (30 * m + 12))` admits an almost `5`-star factor with
`t = 0` isolated vertices, no wrap-around edges, no mixed stars, and every forward difference in
`{1, ..., 15 * m + 5}` appearing at least once and at most twice. -/
theorem almost_factor_t0 (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 12))).Subgraph)
      (iso : Set (Fin (30 * m + 12)))
      (littleStar : (completeGraph (Fin (30 * m + 12))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 12)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 0 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m + 5 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 0) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 12 - 1) / 2 = 15 * m + 5 := by omega
  have h := (blueprint_t0 m).exists_almostStarFactor; rwa [hdiv] at h

end CaseT0

/-! ### Case `t = 2` (`g = 30 * m + 2`, `m ≥ 1`) -/

section CaseT2

private def blueprint_t2_odd (m : ℕ) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 2) 2 :=
  have hx0 : 15 * m - 3 < 30 * m + 2 := by omega
  have hx1 : 30 * m - 3 < 30 * m + 2 := by omega
  mkBlueprintP0P1P2 rfl
    ((5 * m - 1) / 2) (15 * m + 1) (30 * m + 16) ((m - 1) / 2) (3 * m) (2 * m)
    (30 * m + 1) (30 * m) (30 * m - 1) (30 * m - 2) (30 * m - 8) (15 * m - 2) (30 * m - 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    Fin.elim0 (mkIso2 (15 * m - 3) (30 * m - 3) hx0 hx1)
    (isoExtraSpec_mkIso2 _ _ _ _ hx0 hx1 (by omega))
    (by intro r; have := val_mkIso2_cases (15 * m - 3) (30 * m - 3) hx0 hx1 r; dsimp only; omega)
    (by
      intro v _ _ _ _ _ _ _ _ hiso; have h0 := hiso ⟨0, by omega⟩; have h1 := hiso ⟨1, by omega⟩
      dsimp only [mkIso2] at h0 h1; omega)

private def blueprint_t2_even (m : ℕ) (hm : 1 ≤ m) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 2) 2 :=
  let A := 5 * m / 2; let C₀ := 15 * m; let J₀ := 30 * m + 30; let B := m / 2; let nPure := 3 * m
  have hA : 6 * A ≤ 30 * m + 2 := by omega
  have hJ : J₀ = C₀ + 30 * B + 30 := by omega
  have hg : C₀ + 30 * B + 1 < 30 * m + 2 := by omega
  have hAB : A + B = nPure := by omega
  have hx0 : 15 * m < 30 * m + 2 := by omega
  have hx1 : 30 * m < 30 * m + 2 := by omega
  mkBlueprintP1P2 rfl A C₀ J₀ B nPure (2 * m) (15 * m + 2) (30 * m - 1)
    hA hJ hg hAB (by omega) Fin.elim0 (mkIso2 (15 * m) (30 * m) hx0 hx1)
    (isoExtraSpec_mkIso2 _ _ _ _ hx0 hx1 (by omega))
    (by
      rintro ⟨idx, x⟩ r heq
      have hv := congrArg Fin.val heq; have hr := val_mkIso2_cases (15 * m) (30 * m) hx0 hx1 r
      by_cases h1 : idx.val < A <;> simp only [combineP1P2, h1, ↓reduceDIte] at hv
      · have := vertex_lt_p1PureStars hA ⟨idx.val, h1⟩ x; omega
      · have hb : idx.val - A < B := by have := idx.isLt; omega
        rcases x with ⟨⟩ | k
        · simp only [RawStar.vertex_inl, val_center_p2PureStars] at hv; omega
        · have := k.isLt; simp only [RawStar.vertex_inr, val_leaves_p2PureStars] at hv; omega)
    (by
      intro v _ _ hp2 hiso; have hB := hp2 (by omega)
      have h0 := hiso ⟨0, by omega⟩; have h1 := hiso ⟨1, by omega⟩
      dsimp only [mkIso2, C₀, J₀] at hB h0 h1; omega)

/-- Structured `AlmostFactorBlueprint` for `t = 2` on `Fin (30 * m + 2)` (`1 ≤ m`), with `3 * m`
pure `5`-stars, `0` mixed stars, `2 * m` prime `5`-stars, and `2` isolated vertices forming a
prime edge. -/
def blueprint_t2 (m : ℕ) (hm : 1 ≤ m) : AlmostFactorBlueprint (30 * m + 2) 2 :=
  if hodd : m % 2 = 1 then blueprint_t2_odd m hm hodd else blueprint_t2_even m hm (by omega)

@[simp] theorem nPure_blueprint_t2 (m : ℕ) (hm : 1 ≤ m) : (blueprint_t2 m hm).nPure = 3 * m := by
  have h := (blueprint_t2 m hm).pure_edges_eq; omega

@[simp] theorem nPrime_blueprint_t2 (m : ℕ) (hm : 1 ≤ m) : (blueprint_t2 m hm).nPrime = 2 * m := by
  have h1 := (blueprint_t2 m hm).pure_edges_eq; have h2 := (blueprint_t2 m hm).card_eq; omega

/-- For every `m ≥ 1`, `completeGraph (Fin (30 * m + 2))` admits an almost `5`-star factor with
`t = 2` isolated vertices joined by a prime edge, no wrap-around edges, no mixed stars, and every
forward difference in `{1, ..., 15 * m}` appearing at least once among the `5`-stars and at most
twice overall. -/
theorem almost_factor_t2 (m : ℕ) (hm : 1 ≤ m) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 2))).Subgraph)
      (iso : Set (Fin (30 * m + 2)))
      (littleStar : (completeGraph (Fin (30 * m + 2))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 2)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 2 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 0) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 2 - 1) / 2 = 15 * m := by omega
  have h := (blueprint_t2 m hm).exists_almostStarFactor; rwa [hdiv] at h

end CaseT2

/-! ### Case `t = 4` (`g = 30 * m + 22`, `m ≥ 0`) -/

section CaseT4

private def blueprint_t4_odd (m : ℕ) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 22) 4 :=
  have hx0 : 15 * m + 9 < 30 * m + 22 := by omega
  have hx1 : 30 * m + 17 < 30 * m + 22 := by omega
  have hx2 : 30 * m + 18 < 30 * m + 22 := by omega
  have hx3 : 30 * m + 19 < 30 * m + 22 := by omega
  mkBlueprintP0P1P2 rfl
    ((5 * m + 3) / 2) (15 * m + 11) (30 * m + 26) ((m - 1) / 2) (3 * m + 2) (2 * m + 1)
    (30 * m + 21) (30 * m + 20) (30 * m + 14) (30 * m + 8) (30 * m + 2)
    (15 * m + 10) (30 * m + 16) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    Fin.elim0 (mkIso4 (15 * m + 9) (30 * m + 17) (30 * m + 18) (30 * m + 19) hx0 hx1 hx2 hx3)
    (isoExtraSpec_mkIso4 _ _ _ _ _ _ hx0 hx1 hx2 hx3 (by omega))
    (by
      intro r; have := val_mkIso4_cases (15 * m + 9) (30 * m + 17) (30 * m + 18) (30 * m + 19)
        hx0 hx1 hx2 hx3 r; dsimp only; omega)
    (by
      intro v _ _ _ _ _ _ _ _ hiso; have h0 := hiso ⟨0, by omega⟩; have h1 := hiso ⟨1, by omega⟩
      have h2 := hiso ⟨2, by omega⟩; have h3 := hiso ⟨3, by omega⟩
      dsimp only [mkIso4] at h0 h1 h2 h3; omega)

private def blueprint_t4_even (m : ℕ) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 22) 4 :=
  have hx0 : 15 * m + 6 < 30 * m + 22 := by omega
  have hx1 : 30 * m + 14 < 30 * m + 22 := by omega
  have hx2 : 30 * m + 15 < 30 * m + 22 := by omega
  have hx3 : 30 * m + 16 < 30 * m + 22 := by omega
  mkBlueprintP0P1P2 rfl
    ((5 * m + 2) / 2) (15 * m + 11) (30 * m + 41) (m / 2) (3 * m + 2) (2 * m + 1)
    (30 * m + 21) (30 * m + 20) (30 * m + 19) (30 * m + 18) (30 * m + 17)
    (15 * m + 7) (30 * m + 13) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    Fin.elim0 (mkIso4 (15 * m + 6) (30 * m + 14) (30 * m + 15) (30 * m + 16) hx0 hx1 hx2 hx3)
    (isoExtraSpec_mkIso4 _ _ _ _ _ _ hx0 hx1 hx2 hx3 (by omega))
    (by
      intro r; have := val_mkIso4_cases (15 * m + 6) (30 * m + 14) (30 * m + 15) (30 * m + 16)
        hx0 hx1 hx2 hx3 r; dsimp only; omega)
    (by
      intro v _ _ _ _ _ _ _ _ hiso; have h0 := hiso ⟨0, by omega⟩; have h1 := hiso ⟨1, by omega⟩
      have h2 := hiso ⟨2, by omega⟩; have h3 := hiso ⟨3, by omega⟩
      dsimp only [mkIso4] at h0 h1 h2 h3; omega)

/-- Structured `AlmostFactorBlueprint` for `t = 4` on `Fin (30 * m + 22)` (`m ≥ 0`), with
`3 * m + 2` pure `5`-stars, `0` mixed stars, `2 * m + 1` prime `5`-stars, and `4` isolated
vertices forming a prime `3`-star. -/
def blueprint_t4 (m : ℕ) : AlmostFactorBlueprint (30 * m + 22) 4 :=
  if hodd : m % 2 = 1 then blueprint_t4_odd m hodd else blueprint_t4_even m (by omega)

@[simp] theorem nPure_blueprint_t4 (m : ℕ) : (blueprint_t4 m).nPure = 3 * m + 2 := by
  have h := (blueprint_t4 m).pure_edges_eq; omega

@[simp] theorem nPrime_blueprint_t4 (m : ℕ) : (blueprint_t4 m).nPrime = 2 * m + 1 := by
  have h1 := (blueprint_t4 m).pure_edges_eq; have h2 := (blueprint_t4 m).card_eq; omega

/-- For every `m ≥ 0`, `completeGraph (Fin (30 * m + 22))` admits an almost `5`-star factor with
`t = 4` isolated vertices forming a prime `3`-star, no wrap-around edges, no mixed stars, and
every forward difference in `{1, ..., 15 * m + 10}` appearing at least once among the `5`-stars
and at most twice overall. -/
theorem almost_factor_t4 (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 22))).Subgraph)
      (iso : Set (Fin (30 * m + 22)))
      (littleStar : (completeGraph (Fin (30 * m + 22))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 22)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 4 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m + 10 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 0) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 22 - 1) / 2 = 15 * m + 10 := by omega
  have h := (blueprint_t4 m).exists_almostStarFactor; rwa [hdiv] at h

end CaseT4

end Papers.arxiv_2312_09371
