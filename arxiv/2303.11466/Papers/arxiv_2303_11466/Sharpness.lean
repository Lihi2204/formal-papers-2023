module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Hambardzumyan, Levon Muradyan, "On
   interval edge-colorings of planar graphs", arXiv:2303.11466 (v1),
   https://arxiv.org/abs/2303.11466v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11466.CaterpillarSharpness
public import Papers.arxiv_2303_11466.OuterplanarBound

import PaperLib.Topology.Path.Arc

/-!
# Sharpness Families for Interval Edge-Colorings of Planar and Outerplanar Graphs

This module formalizes the planar and 2-connected outerplanar sharpness families of
Arsen Hambardzumyan and Levon Muradyan, *On interval edge-colorings of planar graphs*
(`arXiv:2303.11466v1`):

- **Axenovich planar graph family $G_{2m}$ and Figure 1 ($G_8$)**:
  `Papers.arxiv_2303_11466.axenovichPlanarGraph`, `card_axenovichPlanarGraph_vert`,
  `axenovichPlanarColoring`, `isNormalizedIntervalEdgeColoring_axenovichPlanarColoring`,
  `isIntervalColorable_axenovichPlanarGraph`,
  `three_mul_sub_two_le_maxIntervalColors_axenovichPlanarGraph`,
  `isTopologicallyPlanar_axenovichPlanarGraph`, `maxIntervalColors_axenovichPlanarGraph`,
  `fig1PlanarGraph`, `fig1PlanarColoring`, `card_fig1PlanarGraph_vert`,
  `isTopologicallyPlanar_fig1PlanarGraph`, `isNormalizedIntervalEdgeColoring_fig1PlanarColoring`,
  `isIntervalColorable_fig1PlanarGraph`, `ten_le_maxIntervalColors_fig1PlanarGraph`,
  `maxIntervalColors_fig1PlanarGraph`.
- **2-connected outerplanar fan graphs $F_{m+1}$ ($m \ge 3$) and $F_n$ ($n > 3$)**:
  `Papers.arxiv_2303_11466.fanGraph`, `card_fanGraph_vert`, `isOuterplanar_fanGraph`,
  `fanColoring`, `isNormalizedIntervalEdgeColoring_fanColoring`,
  `exists_isNormalizedIntervalEdgeColoring_fanGraph`, `isIntervalColorable_fanGraph`,
  `le_maxIntervalColors_fanGraph`, `maxIntervalColors_fanGraph`,
  `card_fanGraph_sub_one`, `isOuterplanar_fanGraph_sub_one`,
  `exists_isNormalizedIntervalEdgeColoring_fanGraph_of_three_lt`,
  `maxIntervalColors_fanGraph_of_three_lt`.
- **Unified sharpness witnesses (Theorems 2.4 and 2.5)**:
  `exists_isTopologicallyPlanar_maxIntervalColors_eq_of_even`,
  `exists_isOuterplanar_maxIntervalColors_eq`.

## Source correspondence

Corresponds to `main_new.tex`, Section 2, lines 173--180
(Figure 1, , `planar_graph.png`) and lines 233--236 (fan graph sharpness
$W(F_n) = |V(F_n)| - 1$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11466

open Complex Function Set SimpleGraph

/-! ### 1. Axenovich Planar Graph Family $G_{2m}$ and Figure 1 ($G_8$) -/

section AxenovichPlanar

/-- The Axenovich planar graph $G_{2m}$ on `Bool × Fin m` (`false` = top row $u_i$,
`true` = bottom row $v_i$), having a vertical edge between `(false, i)` and `(true, i)` in each
column `i : Fin m` together with all four biclique edges between consecutive columns
`(pathGraph m).Adj i j`. -/
def axenovichPlanarGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj x y := (x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (pathGraph m).Adj x.2 y.2
  symm.symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun h2 ↦ Or.inr h2.symm)
  loopless.irrefl x h := h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) ((pathGraph m).loopless.irrefl x.2)

/-- Definitional expansion of `axenovichPlanarGraph`. -/
lemma axenovichPlanarGraph_def (m : ℕ) :
    (axenovichPlanarGraph m).Adj =
      fun x y : Bool × Fin m ↦ (x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (pathGraph m).Adj x.2 y.2 := rfl

/-- Adjacency characterization for `axenovichPlanarGraph m`. -/
@[simp, grind =]
theorem axenovichPlanarGraph_adj {m : ℕ} {x y : Bool × Fin m} :
    (axenovichPlanarGraph m).Adj x y ↔ (x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (pathGraph m).Adj x.2 y.2 :=
  Iff.rfl

/-- Adjacency in `axenovichPlanarGraph m` is decidable. -/
instance instDecidableRelAxenovichPlanarGraphAdj (m : ℕ) :
    DecidableRel (axenovichPlanarGraph m).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable ((x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (pathGraph m).Adj x.2 y.2)

/-- The vertex type `Bool × Fin m` of `axenovichPlanarGraph m` ($G_{2m}$) has cardinality $2m$. -/
theorem card_axenovichPlanarGraph_vert (m : ℕ) : Nat.card (Bool × Fin m) = 2 * m := by
  simp [Nat.card_eq_fintype_card]

/-- Edge color function for `axenovichPlanarGraph m`. -/
def axenovichColorFun {m : ℕ} (x y : Bool × Fin m) : ℕ :=
  if x.2 = y.2 then 3 * x.2.val + 1
  else if x.1 = y.1 then 3 * min x.2.val y.2.val + 2 else 3 * min x.2.val y.2.val + 3

lemma axenovichColorFun_symm {m : ℕ} (x y : Bool × Fin m) :
    axenovichColorFun x y = axenovichColorFun y x := by
  rcases x with ⟨b₁, i₁⟩; rcases y with ⟨b₂, i₂⟩
  dsimp [axenovichColorFun]; rw [min_comm i₁.val i₂.val]
  by_cases hcol : i₁ = i₂
  · subst hcol; simp
  · have hcol' : i₂ ≠ i₁ := Ne.symm hcol; cases b₁ <;> cases b₂ <;> simp [hcol, hcol']

/-- The explicit $(3m - 2)$-color edge labeling of `axenovichPlanarGraph m` ($G_{2m}$) assigning
color $3i + 1$ to the vertical edge in column `i`, color $3i + 2$ to the two horizontal edges
between columns `i` and `i + 1`, and color $3i + 3$ to the two diagonal cross edges between columns
`i` and `i + 1`. -/
def axenovichPlanarColoring (m : ℕ) : (axenovichPlanarGraph m).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ axenovichColorFun x y) (fun x y _ ↦ axenovichColorFun_symm y x)

/-- Definitional expansion of `axenovichPlanarColoring`. -/
lemma axenovichPlanarColoring_def (m : ℕ) :
    axenovichPlanarColoring m =
      EdgeLabeling.mk (fun x y _ ↦ axenovichColorFun x y)
        (fun x y _ ↦ axenovichColorFun_symm y x) := rfl

/-- Evaluation of `axenovichPlanarColoring m` on an adjacent pair `x, y`. -/
@[simp, grind =]
theorem axenovichPlanarColoring_get {m : ℕ} (x y : Bool × Fin m)
    (h : (axenovichPlanarGraph m).Adj x y) :
    (axenovichPlanarColoring m).get x y h =
      if x.2 = y.2 then 3 * x.2.val + 1
      else if x.1 = y.1 then 3 * min x.2.val y.2.val + 2 else 3 * min x.2.val y.2.val + 3 := rfl

private lemma isProperEdgeColoring_axenovichPlanarColoring (m : ℕ) :
    (axenovichPlanarGraph m).IsProperEdgeColoring (axenovichPlanarColoring m) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro ⟨b, i⟩ ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h₁ h₂ hcol
  change (axenovichPlanarColoring m).get (b, i) (b₁, j₁) h₁ =
    (axenovichPlanarColoring m).get (b, i) (b₂, j₂) h₂ at hcol
  simp only [axenovichPlanarColoring_get, Fin.ext_iff] at hcol
  simp only [axenovichPlanarGraph_adj, pathGraph_adj, Fin.ext_iff] at h₁ h₂
  have hj : j₁.val = j₂.val := by split_ifs at hcol <;> omega
  rw [hj] at h₁ hcol
  have hb : b₁ = b₂ := by
    cases b <;> cases b₁ <;> cases b₂ <;> simp at h₁ h₂ hcol ⊢ <;> split_ifs at hcol <;> omega
  exact Prod.ext hb (Fin.ext hj)

private lemma mem_incidentColorSet_axenovichPlanarColoring_iff {m : ℕ} (b : Bool) (i : Fin m)
    (c : ℕ) :
    c ∈ (axenovichPlanarColoring m).incidentColorSet (b, i) ↔
      c = 3 * i.val + 1 ∨
        (0 < i.val ∧ (c = 3 * i.val - 1 ∨ c = 3 * i.val)) ∨
        (i.val + 1 < m ∧ (c = 3 * i.val + 2 ∨ c = 3 * i.val + 3)) := by
  rw [EdgeLabeling.mem_incidentColorSet_iff]; have hne : b ≠ !b := by cases b <;> decide
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨b', j⟩, hadj, rfl⟩
    simp only [axenovichPlanarGraph_adj, pathGraph_adj, Fin.ext_iff] at hadj
    simp only [axenovichPlanarColoring_get, Fin.ext_iff]; have := j.isLt; split_ifs <;> omega
  · rintro (rfl | ⟨hi0, rfl | rfl⟩ | ⟨him, rfl | rfl⟩)
    · have hadj : (axenovichPlanarGraph m).Adj (b, i) (!b, i) := Or.inl ⟨rfl, hne⟩
      exact ⟨(!b, i), hadj, by simp⟩
    · have hadj : (axenovichPlanarGraph m).Adj (b, i) (b, ⟨i.val - 1, by omega⟩) :=
        Or.inr (by simp [pathGraph_adj]; omega)
      refine ⟨(b, ⟨i.val - 1, by omega⟩), hadj, ?_⟩
      simp only [axenovichPlanarColoring_get, Fin.ext_iff]; split_ifs <;> omega
    · have hadj : (axenovichPlanarGraph m).Adj (b, i) (!b, ⟨i.val - 1, by omega⟩) :=
        Or.inr (by simp [pathGraph_adj]; omega)
      refine ⟨(!b, ⟨i.val - 1, by omega⟩), hadj, ?_⟩
      simp only [axenovichPlanarColoring_get, Fin.ext_iff, hne, ↓reduceIte]; split_ifs <;> omega
    · have hadj : (axenovichPlanarGraph m).Adj (b, i) (b, ⟨i.val + 1, by omega⟩) :=
        Or.inr (by simp [pathGraph_adj])
      refine ⟨(b, ⟨i.val + 1, by omega⟩), hadj, ?_⟩
      simp only [axenovichPlanarColoring_get, Fin.ext_iff]; split_ifs <;> omega
    · have hadj : (axenovichPlanarGraph m).Adj (b, i) (!b, ⟨i.val + 1, by omega⟩) :=
        Or.inr (by simp [pathGraph_adj])
      refine ⟨(!b, ⟨i.val + 1, by omega⟩), hadj, ?_⟩
      simp only [axenovichPlanarColoring_get, Fin.ext_iff, hne, ↓reduceIte]; split_ifs <;> omega

/-- At any vertex `(b, i)` of `axenovichPlanarGraph m`, the incident color set under
`axenovichPlanarColoring m` is the closed integer interval
`Set.Icc (if i.val = 0 then 1 else 3 * i.val - 1)
  (if i.val + 1 < m then 3 * i.val + 3 else 3 * i.val + 1)`. -/
theorem incidentColorSet_axenovichPlanarColoring {m : ℕ} (b : Bool) (i : Fin m) :
    (axenovichPlanarColoring m).incidentColorSet (b, i) =
      Set.Icc (if i.val = 0 then 1 else 3 * i.val - 1)
        (if i.val + 1 < m then 3 * i.val + 3 else 3 * i.val + 1) := by
  ext c; rw [mem_incidentColorSet_axenovichPlanarColoring_iff, Set.mem_Icc]; split_ifs <;> omega

private lemma range_axenovichPlanarColoring {m : ℕ} (hm : 1 ≤ m) :
    Set.range (axenovichPlanarColoring m) = Set.Ico 1 (1 + (3 * m - 2)) := by
  ext c; refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ x y =>
    rcases x with ⟨b₁, i⟩; rcases y with ⟨b₂, j⟩; have := i.isLt; have := j.isLt
    change (axenovichPlanarGraph m).Adj (b₁, i) (b₂, j) at he
    change (axenovichPlanarColoring m).get (b₁, i) (b₂, j) he ∈ Set.Ico 1 (1 + (3 * m - 2))
    rw [Set.mem_Ico, axenovichPlanarColoring_get]
    simp only [axenovichPlanarGraph_adj, pathGraph_adj, Fin.ext_iff] at he ⊢; split_ifs <;> omega
  · rintro ⟨hc1, hc2⟩
    let k := (c - 1) / 3; let r := (c - 1) % 3
    have hk_lt : k < m := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · have hadj : (axenovichPlanarGraph m).Adj (false, ⟨k, hk_lt⟩) (true, ⟨k, hk_lt⟩) :=
        Or.inl ⟨rfl, Bool.false_ne_true⟩
      refine ⟨⟨s((false, ⟨k, hk_lt⟩), (true, ⟨k, hk_lt⟩)), hadj⟩, ?_⟩
      change (axenovichPlanarColoring m).get (false, ⟨k, hk_lt⟩) (true, ⟨k, hk_lt⟩) hadj = c
      rw [axenovichPlanarColoring_get]; simp; omega
    · have hk1 : k + 1 < m := by omega
      have hadj : (axenovichPlanarGraph m).Adj (false, ⟨k, hk_lt⟩) (false, ⟨k + 1, hk1⟩) :=
        Or.inr (by simp [pathGraph_adj])
      refine ⟨⟨s((false, ⟨k, hk_lt⟩), (false, ⟨k + 1, hk1⟩)), hadj⟩, ?_⟩
      change (axenovichPlanarColoring m).get (false, ⟨k, hk_lt⟩) (false, ⟨k + 1, hk1⟩) hadj = c
      rw [axenovichPlanarColoring_get]; simp only [Fin.ext_iff]; dsimp; split_ifs <;> omega
    · have hk1 : k + 1 < m := by omega
      have hadj : (axenovichPlanarGraph m).Adj (false, ⟨k, hk_lt⟩) (true, ⟨k + 1, hk1⟩) :=
        Or.inr (by simp [pathGraph_adj])
      refine ⟨⟨s((false, ⟨k, hk_lt⟩), (true, ⟨k + 1, hk1⟩)), hadj⟩, ?_⟩
      change (axenovichPlanarColoring m).get (false, ⟨k, hk_lt⟩) (true, ⟨k + 1, hk1⟩) hadj = c
      rw [axenovichPlanarColoring_get]
      simp only [Fin.ext_iff, Bool.false_eq_true]; dsimp; split_ifs <;> omega

/-- For `1 ≤ m`, `axenovichPlanarColoring m` is a normalized interval $(3m - 2)$-coloring of
`axenovichPlanarGraph m`. -/
theorem isNormalizedIntervalEdgeColoring_axenovichPlanarColoring {m : ℕ} (hm : 1 ≤ m) :
    (axenovichPlanarGraph m).IsNormalizedIntervalEdgeColoring (3 * m - 2)
      (axenovichPlanarColoring m) := by
  refine ⟨isProperEdgeColoring_axenovichPlanarColoring m, range_axenovichPlanarColoring hm, ?_⟩
  rintro ⟨b, i⟩; rw [incidentColorSet_axenovichPlanarColoring]; exact Set.ordConnected_Icc

/-- For `1 ≤ m`, `axenovichPlanarGraph m` is interval colorable. -/
theorem isIntervalColorable_axenovichPlanarGraph {m : ℕ} (hm : 1 ≤ m) :
    (axenovichPlanarGraph m).IsIntervalColorable :=
  ⟨3 * m - 2, by omega, axenovichPlanarColoring m,
    (isNormalizedIntervalEdgeColoring_axenovichPlanarColoring hm).isIntervalEdgeColoring⟩

/-- For `1 ≤ m`, the maximum interval edge-coloring span $W(G_{2m})$ of `axenovichPlanarGraph m`
is at least $3m - 2 = \frac{3|V(G_{2m})| - 4}{2}$. -/
theorem three_mul_sub_two_le_maxIntervalColors_axenovichPlanarGraph {m : ℕ} (hm : 1 ≤ m) :
    3 * m - 2 ≤ (axenovichPlanarGraph m).maxIntervalColors :=
  IsIntervalColorable.le_maxIntervalColors (by omega)
    (isNormalizedIntervalEdgeColoring_axenovichPlanarColoring hm).isIntervalEdgeColoring

private def axenovichVertex (m : ℕ) (x : Bool × Fin m) : ℂ :=
  if x.1 = false then ⟨0, (x.2.val : ℝ) + 1⟩ else ⟨0, -((x.2.val : ℝ) + 1)⟩

private lemma injective_axenovichVertex (m : ℕ) : Injective (axenovichVertex m) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  have him := congrArg Complex.im h
  have : (0 : ℝ) ≤ (i₁.val : ℝ) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ (i₂.val : ℝ) := Nat.cast_nonneg _
  cases b₁ <;> cases b₂ <;> simp only [axenovichVertex, ↓reduceIte, Bool.true_eq_false] at him
  · exact Prod.ext rfl (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
  · exfalso; linarith
  · exfalso; linarith
  · exact Prod.ext rfl (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))

private def vertParabolicArc (a b s : ℝ) : _root_.Path (⟨0, a⟩ : ℂ) ⟨0, -b⟩ where
  toFun t :=
    let y : ℝ := (1 - (t : ℝ)) * a - (t : ℝ) * b
    ⟨s * (a - y) * (y + b), y⟩
  continuous_toFun :=
    Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  source' := by apply Complex.ext <;> simp
  target' := by apply Complex.ext <;> simp

private lemma vertParabolicArc_re (a b s : ℝ) (t : unitInterval) :
    (vertParabolicArc a b s t).re =
      s * (a - ((1 - (t : ℝ)) * a - (t : ℝ) * b)) * (((1 - (t : ℝ)) * a - (t : ℝ) * b) + b) := rfl

private lemma vertParabolicArc_im (a b s : ℝ) (t : unitInterval) :
    (vertParabolicArc a b s t).im = (1 - (t : ℝ)) * a - (t : ℝ) * b := rfl

private lemma injective_vertParabolicArc {a b : ℝ} (hab : 0 < a + b) (s : ℝ) :
    Injective (vertParabolicArc a b s) := by
  intro t₁ t₂ h
  have him := congrArg Complex.im h; simp only [vertParabolicArc_im] at him
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) * (a + b) = 0 := by linarith
  exact Subtype.ext (by rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith)

private lemma mem_vertParabolicArc_image_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ)
    {z : ℂ} (hz : z ∈ vertParabolicArc a b s '' Ioo (0 : unitInterval) 1) :
    -b < z.im ∧ z.im < a ∧ z.re = s * (a - z.im) * (z.im + b) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  simp only [vertParabolicArc_re, vertParabolicArc_im]
  have h1 : 0 < (1 - (t : ℝ)) * (a + b) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (t : ℝ) * (a + b) := mul_pos ht0 (by linarith)
  exact ⟨by linarith, by linarith, trivial⟩

private lemma mem_sameRow_segment_image_Ioo {m : ℕ} (b : Bool) {i j : Fin m}
    (hij : (pathGraph m).Adj i j) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (axenovichVertex m (b, i)) (axenovichVertex m (b, j)) ''
      Ioo (0 : unitInterval) 1) :
    z.re = 0 ∧
      (if b = false then
        ((min i.val j.val : ℕ) : ℝ) + 1 < z.im ∧ z.im < ((min i.val j.val : ℕ) : ℝ) + 2
      else
        -(((min i.val j.val : ℕ) : ℝ) + 2) < z.im ∧ z.im < -(((min i.val j.val : ℕ) : ℝ) + 1)) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; rw [pathGraph_adj] at hij
  rcases hij with hij | hji
  · have hmin : min i.val j.val = i.val := by omega
    have hj_cast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij.symm
    cases b <;> simp only [axenovichVertex, ↓reduceIte, Bool.true_eq_false, hmin,
      Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul, hj_cast] <;>
      exact ⟨by ring, by nlinarith, by nlinarith⟩
  · have hmin : min i.val j.val = j.val := by omega
    have hi_cast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hji.symm
    cases b <;> simp only [axenovichVertex, ↓reduceIte, Bool.true_eq_false, hmin,
      Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul, hi_cast] <;>
      exact ⟨by ring, by nlinarith, by nlinarith⟩

private noncomputable def axenovichArc (m : ℕ) :
    ∀ ⦃x y : Bool × Fin m⦄, (axenovichPlanarGraph m).Adj x y →
      _root_.Path (axenovichVertex m x) (axenovichVertex m y)
  | (false, i), (false, j), _ =>
    _root_.Path.segment (axenovichVertex m (false, i)) (axenovichVertex m (false, j))
  | (true, i), (true, j), _ =>
    _root_.Path.segment (axenovichVertex m (true, i)) (axenovichVertex m (true, j))
  | (false, i), (true, j), _ =>
    vertParabolicArc ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) (if i.val ≤ j.val then 1 else -1)
  | (true, j), (false, i), _ =>
    (vertParabolicArc ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) (if i.val ≤ j.val then 1 else -1)).symm

private lemma axenovichArc_class {m : ℕ} {x y : Bool × Fin m}
    (h : (axenovichPlanarGraph m).Adj x y) :
    Injective (axenovichArc m h) ∧
      ((∃ (b : Bool) (i j : Fin m),
          (pathGraph m).Adj i j ∧ s(x, y) = s((b, i), (b, j)) ∧
          axenovichArc m h '' Ioo (0 : unitInterval) 1 =
            _root_.Path.segment (axenovichVertex m (b, i)) (axenovichVertex m (b, j)) ''
              Ioo (0 : unitInterval) 1) ∨
        (∃ (i j : Fin m),
          (i = j ∨ (pathGraph m).Adj i j) ∧ s(x, y) = s((false, i), (true, j)) ∧
          axenovichArc m h '' Ioo (0 : unitInterval) 1 =
            vertParabolicArc ((i.val : ℝ) + 1) ((j.val : ℝ) + 1)
              (if i.val ≤ j.val then 1 else -1) '' Ioo (0 : unitInterval) 1)) := by
  rcases x with ⟨b₁, i⟩; rcases y with ⟨b₂, j⟩; cases b₁ <;> cases b₂
  · have hij : (pathGraph m).Adj i j :=
      (axenovichPlanarGraph_adj.mp h).resolve_left (fun ⟨_, hne⟩ ↦ hne rfl)
    have hne : axenovichVertex m (false, i) ≠ axenovichVertex m (false, j) :=
      (injective_axenovichVertex m).ne (fun heq ↦ (pathGraph m).ne_of_adj hij (Prod.mk.inj heq).2)
    exact ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨false, i, j, hij, rfl, rfl⟩⟩
  · have hpos : (0 : ℝ) < ((i.val : ℝ) + 1) + ((j.val : ℝ) + 1) := by positivity
    have hinj := injective_vertParabolicArc hpos (if i.val ≤ j.val then 1 else -1)
    exact ⟨hinj, Or.inr ⟨i, j, (axenovichPlanarGraph_adj.mp h).imp And.left id, rfl, rfl⟩⟩
  · have hpos : (0 : ℝ) < ((j.val : ℝ) + 1) + ((i.val : ℝ) + 1) := by positivity
    have hinj := injective_vertParabolicArc hpos (if j.val ≤ i.val then 1 else -1)
    have hioo : (vertParabolicArc ((j.val : ℝ) + 1) ((i.val : ℝ) + 1)
        (if j.val ≤ i.val then 1 else -1)).symm '' Ioo (0 : unitInterval) 1 =
      vertParabolicArc ((j.val : ℝ) + 1) ((i.val : ℝ) + 1)
        (if j.val ≤ i.val then 1 else -1) '' Ioo (0 : unitInterval) 1 := by
      rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
          ((_root_.Path.injective_symm_iff _).mpr hinj),
        ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj, _root_.Path.symm_range, pair_comm]
    exact ⟨(_root_.Path.injective_symm_iff _).mpr hinj,
      Or.inr ⟨j, i, (axenovichPlanarGraph_adj.mp h.symm).imp And.left id, Sym2.eq_swap, hioo⟩⟩
  · have hij : (pathGraph m).Adj i j :=
      (axenovichPlanarGraph_adj.mp h).resolve_left (fun ⟨_, hne⟩ ↦ hne rfl)
    have hne : axenovichVertex m (true, i) ≠ axenovichVertex m (true, j) :=
      (injective_axenovichVertex m).ne (fun heq ↦ (pathGraph m).ne_of_adj hij (Prod.mk.inj heq).2)
    exact ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨true, i, j, hij, rfl, rfl⟩⟩

/-- For every `m : ℕ`, `axenovichPlanarGraph m` is topologically planar. -/
theorem isTopologicallyPlanar_axenovichPlanarGraph (m : ℕ) :
    (axenovichPlanarGraph m).IsTopologicallyPlanar := by
  refine IsPlanarDrawing.of_unsymmetrized (injective_axenovichVertex m) (axenovichArc m)
    (fun _ _ h ↦ (axenovichArc_class h).1) ?_ ?_
  · intro x y h ⟨bw, kw⟩ hz
    rcases (axenovichArc_class h).2 with ⟨b, i, j, hij, _, hioo⟩ | ⟨i, j, _, _, hioo⟩
    · rw [hioo] at hz; obtain ⟨_, hbounds⟩ := mem_sameRow_segment_image_Ioo b hij hz
      set k := min i.val j.val
      have : (0 : ℝ) ≤ (kw.val : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      cases b <;> cases bw <;>
        simp only [axenovichVertex, ↓reduceIte, Bool.true_eq_false] at hbounds
      · by_cases hle : kw.val ≤ k
        · have : (kw.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          linarith
        · have : (k : ℝ) + 1 ≤ (kw.val : ℝ) := by exact_mod_cast (show k + 1 ≤ kw.val by omega)
          linarith
      · linarith
      · linarith
      · by_cases hle : kw.val ≤ k
        · have : (kw.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          linarith
        · have : (k : ℝ) + 1 ≤ (kw.val : ℝ) := by exact_mod_cast (show k + 1 ≤ kw.val by omega)
          linarith
    · rw [hioo] at hz
      obtain ⟨hb, ha, hre⟩ := mem_vertParabolicArc_image_Ioo (by positivity) (by positivity) _ hz
      have hre0 : (axenovichVertex m (bw, kw)).re = 0 := by cases bw <;> rfl
      rw [hre0] at hre; split_ifs at hre <;> nlinarith
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases (axenovichArc_class h₁).2 with
        ⟨b₁, i₁, j₁, hij₁, he₁, hioo₁⟩ | ⟨i₁, j₁, hadj₁, he₁, hioo₁⟩ <;>
      rcases (axenovichArc_class h₂).2 with
        ⟨b₂, i₂, j₂, hij₂, he₂, hioo₂⟩ | ⟨i₂, j₂, hadj₂, he₂, hioo₂⟩
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨_, hb₁⟩ := mem_sameRow_segment_image_Ioo b₁ hij₁ hz₁
      obtain ⟨_, hb₂⟩ := mem_sameRow_segment_image_Ioo b₂ hij₂ hz₂
      set k₁ := min i₁.val j₁.val; set k₂ := min i₂.val j₂.val
      have : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg _
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.true_eq_false] at hb₁ hb₂ <;>
          first | rfl | (exfalso; linarith)
      subst hb_eq
      have hk_eq : k₁ = k₂ := by
        by_contra hkne; rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          cases b₁ <;> simp only [↓reduceIte, Bool.true_eq_false] at hb₁ hb₂ <;> linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          cases b₁ <;> simp only [↓reduceIte, Bool.true_eq_false] at hb₁ hb₂ <;> linarith
      rw [pathGraph_adj] at hij₁ hij₂
      have hpair : s((b₁, i₁), (b₁, j₁)) = s((b₁, i₂), (b₁, j₂)) := by
        simp only [Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, true_and]
        dsimp [k₁, k₂] at hk_eq; omega
      exact hne (he₁.trans (hpair.trans he₂.symm))
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨hre0, _⟩ := mem_sameRow_segment_image_Ioo b₁ hij₁ hz₁
      obtain ⟨hb, ha, hre⟩ := mem_vertParabolicArc_image_Ioo (by positivity) (by positivity) _ hz₂
      rw [hre0] at hre; split_ifs at hre <;> nlinarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨hb, ha, hre⟩ := mem_vertParabolicArc_image_Ioo (by positivity) (by positivity) _ hz₁
      obtain ⟨hre0, _⟩ := mem_sameRow_segment_image_Ioo b₂ hij₂ hz₂
      rw [hre0] at hre; split_ifs at hre <;> nlinarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨hb₁, ha₁, hre₁⟩ :=
        mem_vertParabolicArc_image_Ioo (by positivity) (by positivity) _ hz₁
      obtain ⟨hb₂, ha₂, hre₂⟩ :=
        mem_vertParabolicArc_image_Ioo (by positivity) (by positivity) _ hz₂
      simp only [Fin.ext_iff, pathGraph_adj] at hadj₁ hadj₂
      have hij_eq : i₁.val = i₂.val ∧ j₁.val = j₂.val := by
        by_contra hnot; split_ifs at hre₁ hre₂ with hle₁ hle₂ hle₂
        · have hord :
              (i₁.val ≤ i₂.val ∧ j₁.val ≤ j₂.val ∧ (i₁.val < i₂.val ∨ j₁.val < j₂.val)) ∨
              (i₂.val ≤ i₁.val ∧ j₂.val ≤ j₁.val ∧ (i₂.val < i₁.val ∨ j₂.val < j₁.val)) := by omega
          rcases hord with ⟨hi, hj, hlt | hlt⟩ | ⟨hi, hj, hlt | hlt⟩
          · have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
            have : (j₁.val : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hj
            nlinarith
          · have : (i₁.val : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast hi
            have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast hlt
            have : (j₂.val : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hj
            nlinarith
          · have : (i₂.val : ℝ) ≤ (i₁.val : ℝ) := by exact_mod_cast hi
            have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hlt
            nlinarith
        · nlinarith
        · nlinarith
        · have hord : (i₁.val < i₂.val ∧ j₁.val < j₂.val) ∨
              (i₂.val < i₁.val ∧ j₂.val < j₁.val) := by omega
          rcases hord with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast hi
            have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hj
            nlinarith
          · have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast hi
            have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hj
            nlinarith
      have hpair : s((false, i₁), (true, j₁)) = s((false, i₂), (true, j₂)) := by
        rw [Fin.ext hij_eq.1, Fin.ext hij_eq.2]
      exact hne (he₁.trans (hpair.trans he₂.symm))

/-- **Sharpness of Theorem 2.4 on the Axenovich planar family $G_{2m}$**: for every `1 ≤ m`,
$$W(G_{2m}) = 3m - 2 = \frac{3|V(G_{2m})| - 4}{2}.$$ -/
theorem maxIntervalColors_axenovichPlanarGraph {m : ℕ} (hm : 1 ≤ m) :
    (axenovichPlanarGraph m).maxIntervalColors = 3 * m - 2 := by
  refine le_antisymm ?_ (three_mul_sub_two_le_maxIntervalColors_axenovichPlanarGraph hm)
  have hV : 2 ≤ Nat.card (Bool × Fin m) := by rw [card_axenovichPlanarGraph_vert]; omega
  have hle := maxIntervalColors_le_of_isTopologicallyPlanar
    (isTopologicallyPlanar_axenovichPlanarGraph m) hV (isIntervalColorable_axenovichPlanarGraph hm)
  rw [card_axenovichPlanarGraph_vert] at hle; omega

/-- The $8$-vertex planar graph $G_8$ depicted in Figure 1 (`axenovichPlanarGraph 4`). -/
abbrev fig1PlanarGraph : SimpleGraph (Bool × Fin 4) := axenovichPlanarGraph 4
/-- The interval $10$-coloring of $G_8$ depicted in Figure 1 (`axenovichPlanarColoring 4`). -/
abbrev fig1PlanarColoring : fig1PlanarGraph.EdgeLabeling ℕ := axenovichPlanarColoring 4
/-- The vertex type `Bool × Fin 4` of `fig1PlanarGraph` ($G_8$) has cardinality $8$. -/
theorem card_fig1PlanarGraph_vert : Nat.card (Bool × Fin 4) = 8 := by
  simp [Nat.card_eq_fintype_card]
/-- The graph `fig1PlanarGraph` ($G_8$) of Figure 1 is topologically planar. -/
theorem isTopologicallyPlanar_fig1PlanarGraph : fig1PlanarGraph.IsTopologicallyPlanar :=
  isTopologicallyPlanar_axenovichPlanarGraph 4
/-- The edge coloring `fig1PlanarColoring` of Figure 1 is a normalized interval $10$-coloring of
`fig1PlanarGraph` ($G_8$). -/
theorem isNormalizedIntervalEdgeColoring_fig1PlanarColoring :
    fig1PlanarGraph.IsNormalizedIntervalEdgeColoring 10 fig1PlanarColoring :=
  isNormalizedIntervalEdgeColoring_axenovichPlanarColoring (m := 4) (by decide)
/-- The graph `fig1PlanarGraph` ($G_8$) of Figure 1 is interval colorable. -/
theorem isIntervalColorable_fig1PlanarGraph : fig1PlanarGraph.IsIntervalColorable :=
  isIntervalColorable_axenovichPlanarGraph (m := 4) (by decide)
/-- The maximum interval edge-coloring span $W(G_8)$ of `fig1PlanarGraph` is at least $10$. -/
theorem ten_le_maxIntervalColors_fig1PlanarGraph : 10 ≤ fig1PlanarGraph.maxIntervalColors :=
  three_mul_sub_two_le_maxIntervalColors_axenovichPlanarGraph (m := 4) (by decide)
/-- **Figure 1 sharpness ($G_8$)**: the $8$-vertex planar graph $G_8$ of Figure 1 has
$W(G_8) = 10 = (3 \cdot 8 - 4)/2$. -/
theorem maxIntervalColors_fig1PlanarGraph : fig1PlanarGraph.maxIntervalColors = 10 :=
  maxIntervalColors_axenovichPlanarGraph (m := 4) (by decide)
end AxenovichPlanar

/-! ### 2. Outerplanarity and Interval $m$-Colorings of Fan Graphs $F_{m+1}$ ($m \ge 3$) -/

section FanGraphSharpness

/-- The fan graph $F_{m+1}$ on `Unit ⊕ Fin m`, defined as the apex join
`(⊤ : SimpleGraph Unit).join (pathGraph m)`. -/
abbrev fanGraph (m : ℕ) : SimpleGraph (Unit ⊕ Fin m) := (⊤ : SimpleGraph Unit).join (pathGraph m)
/-- Definitional expansion of `fanGraph`. -/
lemma fanGraph_def (m : ℕ) : fanGraph m = (⊤ : SimpleGraph Unit).join (pathGraph m) := rfl
theorem fanGraph_adj_inl_inl {m : ℕ} (u v : Unit) :
    (fanGraph m).Adj (.inl u) (.inl v) ↔ False := by simp [fanGraph, Subsingleton.elim u v]
theorem fanGraph_adj_inl_inr {m : ℕ} (u : Unit) (i : Fin m) :
    (fanGraph m).Adj (.inl u) (.inr i) ↔ True := by simp [fanGraph]
theorem fanGraph_adj_inr_inl {m : ℕ} (i : Fin m) (u : Unit) :
    (fanGraph m).Adj (.inr i) (.inl u) ↔ True := by simp [fanGraph]
theorem fanGraph_adj_inr_inr {m : ℕ} (i j : Fin m) :
    (fanGraph m).Adj (.inr i) (.inr j) ↔ (pathGraph m).Adj i j := by simp [fanGraph]
/-- The vertex type `Unit ⊕ Fin m` of `fanGraph m` has cardinality `m + 1`. -/
theorem card_fanGraph_vert (m : ℕ) : Nat.card (Unit ⊕ Fin m) = m + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, add_comm]

private def fanOuterVertex (m : ℕ) : Unit ⊕ (Unit ⊕ Fin m) → ℂ
  | .inl _ => ⟨0, 1⟩
  | .inr (.inl _) => ⟨0, -1⟩
  | .inr (.inr i) => ⟨(i.val : ℝ) + 1, 0⟩

private lemma injective_fanOuterVertex (m : ℕ) : Injective (fanOuterVertex m) := by
  rintro (a | (a | i)) (b | (b | j)) h
  · exact congrArg Sum.inl (Subsingleton.elim a b)
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him; norm_num at him
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him; norm_num at him
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a b)
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him
  · exfalso; have him := congrArg Complex.im h; simp [fanOuterVertex] at him
  · have hre := congrArg Complex.re h; simp only [fanOuterVertex] at hre
    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))

private lemma fanOuter_segment_props {m : ℕ} {x y : Unit ⊕ (Unit ⊕ Fin m)}
    (h : ((⊤ : SimpleGraph Unit).join (fanGraph m)).Adj x y) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (fanOuterVertex m x) (fanOuterVertex m y) ''
      Ioo (0 : unitInterval) 1) :
    (s(x, y) = s(.inl (), .inr (.inl ())) ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 1) ∨
      (∃ i : Fin m, s(x, y) = s(.inl (), .inr (.inr i)) ∧
        0 < z.im ∧ z.im < 1 ∧ 0 < z.re ∧ z.re = (1 - z.im) * ((i.val : ℝ) + 1)) ∨
      (∃ i : Fin m, s(x, y) = s(.inr (.inl ()), .inr (.inr i)) ∧
        -1 < z.im ∧ z.im < 0 ∧ 0 < z.re ∧ z.re = (1 + z.im) * ((i.val : ℝ) + 1)) ∨
      (∃ i j : Fin m, (pathGraph m).Adj i j ∧ s(x, y) = s(.inr (.inr i), .inr (.inr j)) ∧
        z.im = 0 ∧ 0 < z.re ∧
        ((min i.val j.val : ℕ) : ℝ) + 1 < z.re ∧ z.re < ((min i.val j.val : ℕ) : ℝ) + 2) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  rcases x with a | (a | i) <;> rcases y with b | (b | j)
  · exact ((join_adj_inl.mp h).ne (Subsingleton.elim a b)).elim
  · cases a; cases b; left; refine ⟨rfl, ?_⟩
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by ring, by linarith, by linarith⟩
  · cases a; right; left; refine ⟨j, rfl, ?_⟩
    have hj : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by linarith, by linarith, by nlinarith, by ring⟩
  · cases a; cases b; left; refine ⟨Sym2.eq_swap, ?_⟩
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by ring, by linarith, by linarith⟩
  · exact (fanGraph_adj_inl_inl a b |>.mp (join_adj_inr.mp h)).elim
  · cases a; right; right; left; refine ⟨j, rfl, ?_⟩
    have hj : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by linarith, by linarith, by nlinarith, by ring⟩
  · cases b; right; left; refine ⟨i, Sym2.eq_swap, ?_⟩
    have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by linarith, by linarith, by nlinarith, by ring⟩
  · cases b; right; right; left; refine ⟨i, Sym2.eq_swap, ?_⟩
    have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]; exact ⟨by linarith, by linarith, by nlinarith, by ring⟩
  · have hij : (pathGraph m).Adj i j := fanGraph_adj_inr_inr i j |>.mp (join_adj_inr.mp h)
    right; right; right; refine ⟨i, j, hij, rfl, ?_⟩
    have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    rw [pathGraph_adj] at hij
    simp only [fanOuterVertex, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
      smul_eq_mul]
    rcases hij with hij | hji
    · have hmin : min i.val j.val = i.val := by omega
      have hj_cast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij.symm
      rw [hmin, hj_cast]; exact ⟨by ring, by nlinarith, by nlinarith, by nlinarith⟩
    · have hmin : min i.val j.val = j.val := by omega
      have hi_cast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hji.symm
      rw [hmin, hi_cast]; exact ⟨by ring, by nlinarith, by nlinarith, by nlinarith⟩

/-- For every `m : ℕ`, the fan graph `fanGraph m` is outerplanar. -/
theorem isOuterplanar_fanGraph (m : ℕ) : (fanGraph m).IsOuterplanar := by
  rw [isOuterplanar_iff]
  let ν := fanOuterVertex m; have hν : Injective ν := injective_fanOuterVertex m
  let γ : ∀ ⦃x y : Unit ⊕ (Unit ⊕ Fin m)⦄,
      ((⊤ : SimpleGraph Unit).join (fanGraph m)).Adj x y → _root_.Path (ν x) (ν y) :=
    fun x y _ ↦ _root_.Path.segment (ν x) (ν y)
  refine IsPlanarDrawing.of_unsymmetrized hν γ
    (fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne)) ?_ ?_
  · intro x y h w hz
    rcases fanOuter_segment_props h hz with
      ⟨_, hre, him1, him2⟩ | ⟨i, _, him1, him2, hre_pos, _⟩ |
      ⟨i, _, him1, him2, hre_pos, _⟩ | ⟨i, j, _, _, him0, _, hre1, hre2⟩
    · rcases w with _ | (_ | k) <;> simp only [ν, fanOuterVertex] at hre him1 him2
      · linarith
      · linarith
      · have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _; linarith
    · rcases w with _ | (_ | k) <;> simp only [ν, fanOuterVertex] at him1 him2 <;> linarith
    · rcases w with _ | (_ | k) <;> simp only [ν, fanOuterVertex] at him1 him2 <;> linarith
    · rcases w with _ | (_ | k) <;> simp only [ν, fanOuterVertex] at him0 hre1 hre2
      · linarith
      · linarith
      · set r := min i.val j.val
        by_cases hle : k.val ≤ r
        · have : (k.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
          linarith
        · have : (r : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (show r + 1 ≤ k.val by omega)
          linarith
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases fanOuter_segment_props h₁ hz₁ with
        ⟨he₁, hre₁, _, _⟩ | ⟨i₁, he₁, him1₁, him2₁, hre_pos₁, hre₁⟩ |
        ⟨i₁, he₁, him1₁, him2₁, hre_pos₁, hre₁⟩ |
        ⟨i₁, j₁, hij₁, he₁, him0₁, hre_pos₁, hre1₁, hre2₁⟩ <;>
      rcases fanOuter_segment_props h₂ hz₂ with
        ⟨he₂, hre₂, _, _⟩ | ⟨i₂, he₂, him1₂, him2₂, hre_pos₂, hre₂⟩ |
        ⟨i₂, he₂, him1₂, him2₂, hre_pos₂, hre₂⟩ |
        ⟨i₂, j₂, hij₂, he₂, him0₂, hre_pos₂, hre1₂, hre2₂⟩ <;>
      first
      | exact hne (he₁.trans he₂.symm)
      | linarith
      | · have hpos : 0 < 1 - z.im := by linarith
          have hi : (i₁.val : ℝ) + 1 = (i₂.val : ℝ) + 1 :=
            mul_left_cancel₀ hpos.ne' (hre₁.symm.trans hre₂)
          have hi_eq : i₁ = i₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
          exact hne (he₁.trans (hi_eq ▸ he₂.symm))
      | · have hpos : 0 < 1 + z.im := by linarith
          have hi : (i₁.val : ℝ) + 1 = (i₂.val : ℝ) + 1 :=
            mul_left_cancel₀ hpos.ne' (hre₁.symm.trans hre₂)
          have hi_eq : i₁ = i₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
          exact hne (he₁.trans (hi_eq ▸ he₂.symm))
      | · set k₁ := min i₁.val j₁.val; set k₂ := min i₂.val j₂.val
          have hk_eq : k₁ = k₂ := by
            by_contra hkne; rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
              linarith
          rw [pathGraph_adj] at hij₁ hij₂
          have hpair : s((.inr (.inr i₁) : Unit ⊕ (Unit ⊕ Fin m)), .inr (.inr j₁)) =
              s(.inr (.inr i₂), .inr (.inr j₂)) := by
            simp only [Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff]; dsimp [k₁, k₂] at hk_eq; omega
          exact hne (he₁.trans (hpair.trans he₂.symm))

/-- Spoke color assigned to `.inl () ~ .inr i` in `fanGraph m`. -/
def fanSpokeColor (m : ℕ) (i : Fin m) : ℕ :=
  if m % 3 ≠ 2 then
    if m % 3 = 1 ∧ i.val + 1 = m then m else if i.val % 3 = 2 then i.val - 1 else i.val + 2
  else
    if i.val = 0 then 2 else if i.val = 1 then 1
    else if (i.val - 2) % 3 = 2 then i.val - 1 else i.val + 2

private def fanSpokeInv (m c : ℕ) : ℕ :=
  if m % 3 ≠ 2 then
    if m % 3 = 1 ∧ c = m then m - 1 else if (c - 1) % 3 = 0 then c + 1 else c - 2
  else
    if c = 1 then 1 else if c = 2 then 0 else if (c - 3) % 3 = 0 then c + 1 else c - 2

/-- Path edge color assigned to `.inr i ~ .inr j` in `fanGraph m`. -/
def fanPathColor (m : ℕ) (i j : Fin m) : ℕ :=
  if m % 3 = 2 ∧ min i.val j.val = 0 then 3 else min i.val j.val + 1

private lemma fanSpokeColor_mem_Ico {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    fanSpokeColor m i ∈ Set.Ico 1 (1 + m) := by
  have := i.isLt; rw [Set.mem_Ico]; dsimp [fanSpokeColor]; split_ifs <;> omega

private lemma fanSpokeInv_fanSpokeColor {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    fanSpokeInv m (fanSpokeColor m i) = i.val := by
  have := i.isLt; unfold fanSpokeColor; split_ifs <;> (dsimp [fanSpokeInv]; split_ifs <;> omega)

private lemma injective_fanSpokeColor {m : ℕ} (hm : 3 ≤ m) :
    Injective (fanSpokeColor m) := fun i j hij ↦ Fin.ext <| by
  rw [← fanSpokeInv_fanSpokeColor hm i, ← fanSpokeInv_fanSpokeColor hm j, hij]

private lemma fanSpokeInv_lt {m c : ℕ} (hm : 3 ≤ m) (hc : c ∈ Set.Ico 1 (1 + m)) :
    fanSpokeInv m c < m := by
  rw [Set.mem_Ico] at hc; dsimp [fanSpokeInv]; split_ifs <;> omega

private lemma fanSpokeColor_mk {m k : ℕ} (hk : k < m) :
    fanSpokeColor m ⟨k, hk⟩ =
      if m % 3 ≠ 2 then
        if m % 3 = 1 ∧ k + 1 = m then m else if k % 3 = 2 then k - 1 else k + 2
      else
        if k = 0 then 2 else if k = 1 then 1 else if (k - 2) % 3 = 2 then k - 1 else k + 2 := rfl

private lemma fanSpokeColor_fanSpokeInv {m c : ℕ} (hm : 3 ≤ m) (hc : c ∈ Set.Ico 1 (1 + m)) :
    fanSpokeColor m ⟨fanSpokeInv m c, fanSpokeInv_lt hm hc⟩ = c := by
  rw [Set.mem_Ico] at hc; rw [fanSpokeColor_mk]
  generalize hk : fanSpokeInv m c = k; dsimp [fanSpokeInv] at hk
  split_ifs at hk <;> subst hk <;> split_ifs <;>
    (try simp only [not_and_or, not_true_eq_false] at *) <;> omega

/-- Edge color function for `fanGraph m`. -/
def fanColorFun (m : ℕ) (x y : Unit ⊕ Fin m) : ℕ :=
  match x, y with
  | .inl _, .inr i => fanSpokeColor m i
  | .inr i, .inl _ => fanSpokeColor m i
  | .inr i, .inr j => fanPathColor m i j
  | .inl _, .inl _ => 0

lemma fanColorFun_symm (m : ℕ) (x y : Unit ⊕ Fin m) :
    fanColorFun m x y = fanColorFun m y x := by
  rcases x with _ | i <;> rcases y with _ | j <;> simp [fanColorFun, fanPathColor, min_comm]

/-- Explicit $m$-color edge labeling of `fanGraph m` ($F_{m+1}$) assigning `fanSpokeColor m i` to
each apex spoke `.inl () ~ .inr i` and `fanPathColor m i j` to each path edge `.inr i ~ .inr j`. -/
def fanColoring (m : ℕ) : (fanGraph m).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ fanColorFun m x y) (fun x y _ ↦ fanColorFun_symm m y x)
/-- Definitional expansion of `fanColoring`. -/
lemma fanColoring_def (m : ℕ) :
    fanColoring m =
      EdgeLabeling.mk (fun x y _ ↦ fanColorFun m x y) (fun x y _ ↦ fanColorFun_symm m y x) := rfl

@[simp, grind =]
theorem fanColoring_get_inl_inr {m : ℕ} (u : Unit) (i : Fin m)
    (h : (fanGraph m).Adj (.inl u) (.inr i)) :
    (fanColoring m).get (.inl u) (.inr i) h = fanSpokeColor m i := rfl
@[simp, grind =]
theorem fanColoring_get_inr_inl {m : ℕ} (i : Fin m) (u : Unit)
    (h : (fanGraph m).Adj (.inr i) (.inl u)) :
    (fanColoring m).get (.inr i) (.inl u) h = fanSpokeColor m i := rfl
@[simp, grind =]
theorem fanColoring_get_inr_inr {m : ℕ} (i j : Fin m)
    (h : (fanGraph m).Adj (.inr i) (.inr j)) :
    (fanColoring m).get (.inr i) (.inr j) h = fanPathColor m i j := rfl

private lemma isProperEdgeColoring_fanColoring {m : ℕ} (hm : 3 ≤ m) :
    (fanGraph m).IsProperEdgeColoring (fanColoring m) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro (u | i) (u₁ | j₁) (u₂ | j₂) h₁ h₂ hcol <;> simp only [← EdgeLabeling.get_eq] at hcol
  · exact (fanGraph_adj_inl_inl u u₁ |>.mp h₁).elim
  · exact (fanGraph_adj_inl_inl u u₁ |>.mp h₁).elim
  · exact (fanGraph_adj_inl_inl u u₂ |>.mp h₂).elim
  · exact congrArg Sum.inr (injective_fanSpokeColor hm hcol)
  · exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
  · exfalso; have hj₂ : (pathGraph m).Adj i j₂ := fanGraph_adj_inr_inr i j₂ |>.mp h₂
    rw [pathGraph_adj] at hj₂
    simp only [fanColoring_get_inr_inl, fanColoring_get_inr_inr, fanSpokeColor, fanPathColor]
      at hcol
    have := i.isLt; have := j₂.isLt; split_ifs at hcol <;> omega
  · exfalso; have hj₁ : (pathGraph m).Adj i j₁ := fanGraph_adj_inr_inr i j₁ |>.mp h₁
    rw [pathGraph_adj] at hj₁
    simp only [fanColoring_get_inr_inl, fanColoring_get_inr_inr, fanSpokeColor, fanPathColor]
      at hcol
    have := i.isLt; have := j₁.isLt; split_ifs at hcol <;> omega
  · have hj₁ : (pathGraph m).Adj i j₁ := fanGraph_adj_inr_inr i j₁ |>.mp h₁
    have hj₂ : (pathGraph m).Adj i j₂ := fanGraph_adj_inr_inr i j₂ |>.mp h₂
    rw [pathGraph_adj] at hj₁ hj₂; simp only [fanColoring_get_inr_inr, fanPathColor] at hcol
    have := i.isLt; have := j₁.isLt; have := j₂.isLt
    exact congrArg Sum.inr (Fin.ext (by split_ifs at hcol <;> omega))

private lemma mem_incidentColorSet_fanColoring_inr_iff {m : ℕ} (i : Fin m) (c : ℕ) :
    c ∈ (fanColoring m).incidentColorSet (.inr i) ↔
      c = fanSpokeColor m i ∨
        (0 < i.val ∧ c = (if m % 3 = 2 ∧ i.val = 1 then 3 else i.val)) ∨
        (i.val + 1 < m ∧ c = (if m % 3 = 2 ∧ i.val = 0 then 3 else i.val + 1)) := by
  rw [EdgeLabeling.mem_incidentColorSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨(_ | j), hadj, rfl⟩
    · exact Or.inl rfl
    · have hij : (pathGraph m).Adj i j := fanGraph_adj_inr_inr i j |>.mp hadj
      rw [pathGraph_adj] at hij; simp only [fanColoring_get_inr_inr, fanPathColor]
      have := j.isLt; rcases hij with hij | hji
      · right; right; refine ⟨by omega, ?_⟩; split_ifs <;> omega
      · right; left; refine ⟨by omega, ?_⟩; split_ifs <;> omega
  · rintro (rfl | ⟨hi0, rfl⟩ | ⟨him, rfl⟩)
    · exact ⟨.inl (), join_adj_inr_inl i (), rfl⟩
    · refine ⟨.inr ⟨i.val - 1, by omega⟩, join_adj_inr.mpr (by simp [pathGraph_adj]; omega), ?_⟩
      simp only [fanColoring_get_inr_inr, fanPathColor]; split_ifs <;> omega
    · refine ⟨.inr ⟨i.val + 1, by omega⟩, join_adj_inr.mpr (by simp [pathGraph_adj]), ?_⟩
      simp only [fanColoring_get_inr_inr, fanPathColor]; split_ifs <;> omega

/-- For `3 ≤ m`, `fanColoring m` is a normalized interval $m$-coloring of `fanGraph m`. -/
theorem isNormalizedIntervalEdgeColoring_fanColoring {m : ℕ} (hm : 3 ≤ m) :
    (fanGraph m).IsNormalizedIntervalEdgeColoring m (fanColoring m) := by
  refine ⟨isProperEdgeColoring_fanColoring hm, ?_, ?_⟩
  · ext c; refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ x y =>
      change (fanGraph m).Adj x y at he; change (fanColoring m).get x y he ∈ Set.Ico 1 (1 + m)
      rcases x with u | i <;> rcases y with v | j
      · exact (fanGraph_adj_inl_inl u v |>.mp he).elim
      · exact fanSpokeColor_mem_Ico hm j
      · exact fanSpokeColor_mem_Ico hm i
      · have hij : (pathGraph m).Adj i j := fanGraph_adj_inr_inr i j |>.mp he
        rw [pathGraph_adj] at hij; have := i.isLt; have := j.isLt
        rw [Set.mem_Ico, fanColoring_get_inr_inr]; dsimp [fanPathColor]; split_ifs <;> omega
    · intro hc
      let i : Fin m := ⟨fanSpokeInv m c, fanSpokeInv_lt hm hc⟩
      have hadj : (fanGraph m).Adj (.inl ()) (.inr i) := join_adj_inl_inr () i
      exact ⟨⟨s(.inl (), .inr i), hadj⟩, fanSpokeColor_fanSpokeInv hm hc⟩
  · rintro (u | i)
    · have hinc : (fanColoring m).incidentColorSet (.inl u) = Set.Ico 1 (1 + m) := by
        ext c; rw [EdgeLabeling.mem_incidentColorSet_iff]; refine ⟨?_, ?_⟩
        · rintro ⟨(v | j), hadj, rfl⟩
          · exact (fanGraph_adj_inl_inl u v |>.mp hadj).elim
          · exact fanSpokeColor_mem_Ico hm j
        · intro hc
          exact ⟨.inr ⟨fanSpokeInv m c, fanSpokeInv_lt hm hc⟩, join_adj_inl_inr u _,
            fanSpokeColor_fanSpokeInv hm hc⟩
      rw [hinc]; exact Set.ordConnected_Ico
    · rw [Set.ordConnected_def]; intro a ha b hb c hc; rw [Set.mem_Icc] at hc
      rw [mem_incidentColorSet_fanColoring_inr_iff] at ha hb ⊢
      have := i.isLt; dsimp [fanSpokeColor] at ha hb ⊢; split_ifs at ha hb ⊢ <;> omega

/-- For `3 ≤ m`, `fanGraph m` admits a normalized interval $m$-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_fanGraph {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : (fanGraph m).EdgeLabeling ℕ, (fanGraph m).IsNormalizedIntervalEdgeColoring m C :=
  ⟨fanColoring m, isNormalizedIntervalEdgeColoring_fanColoring hm⟩

/-- For `3 ≤ m`, the fan graph `fanGraph m` is interval colorable. -/
theorem isIntervalColorable_fanGraph {m : ℕ} (hm : 3 ≤ m) : (fanGraph m).IsIntervalColorable :=
  ⟨m, by omega, fanColoring m,
    (isNormalizedIntervalEdgeColoring_fanColoring hm).isIntervalEdgeColoring⟩

/-- For `3 ≤ m`, the maximum interval edge-coloring span $W(F_{m+1})$ of `fanGraph m` is at least
$m = |V(F_{m+1})| - 1$. -/
theorem le_maxIntervalColors_fanGraph {m : ℕ} (hm : 3 ≤ m) : m ≤ (fanGraph m).maxIntervalColors :=
  IsIntervalColorable.le_maxIntervalColors (by omega)
    (isNormalizedIntervalEdgeColoring_fanColoring hm).isIntervalEdgeColoring

/-- **Sharpness of Theorem 2.5 on the 2-connected outerplanar fan family $F_{m+1}$**: for every
`3 ≤ m`,
$$W(F_{m+1}) = m = |V(F_{m+1})| - 1.$$ -/
theorem maxIntervalColors_fanGraph {m : ℕ} (hm : 3 ≤ m) :
    (fanGraph m).maxIntervalColors = m := by
  refine le_antisymm ?_ (le_maxIntervalColors_fanGraph hm)
  have hV : 2 ≤ Nat.card (Unit ⊕ Fin m) := by rw [card_fanGraph_vert]; omega
  have hle := maxIntervalColors_le_of_isOuterplanar
    (isOuterplanar_fanGraph m) hV (isIntervalColorable_fanGraph hm)
  rw [card_fanGraph_vert] at hle; omega

/-- For `3 < n`, the fan graph `fanGraph (n - 1)` ($F_n$) has `n` vertices. -/
theorem card_fanGraph_sub_one {n : ℕ} (hn : 3 < n) :
    Nat.card (Unit ⊕ Fin (n - 1)) = n := by
  rw [card_fanGraph_vert]; omega

/-- For every `n : ℕ`, `fanGraph (n - 1)` ($F_n$) is outerplanar. -/
theorem isOuterplanar_fanGraph_sub_one (n : ℕ) : (fanGraph (n - 1)).IsOuterplanar :=
  isOuterplanar_fanGraph (n - 1)

/-- For `3 < n`, `fanGraph (n - 1)` ($F_n$) admits a normalized interval `(n - 1)`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_fanGraph_of_three_lt {n : ℕ} (hn : 3 < n) :
    ∃ C : (fanGraph (n - 1)).EdgeLabeling ℕ,
      (fanGraph (n - 1)).IsNormalizedIntervalEdgeColoring (n - 1) C :=
  exists_isNormalizedIntervalEdgeColoring_fanGraph (by omega)

/-- For `3 < n`, the `n`-vertex outerplanar fan graph `fanGraph (n - 1)` ($F_n$) has
`W(F_n) = n - 1`. -/
theorem maxIntervalColors_fanGraph_of_three_lt {n : ℕ} (hn : 3 < n) :
    (fanGraph (n - 1)).maxIntervalColors = n - 1 :=
  maxIntervalColors_fanGraph (by omega)

end FanGraphSharpness

/-! ### 3. Unified Sharpness Witnesses for Theorems 2.4 and 2.5 -/

section UnifiedSharpness

/-- For every even `n ≥ 2`, there exists a topologically planar interval-colorable graph on
`Fin n` attaining equality in Theorem 2.4 (`W(G) = (3n - 4) / 2`). -/
theorem exists_isTopologicallyPlanar_maxIntervalColors_eq_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsTopologicallyPlanar ∧ G.IsIntervalColorable ∧
        G.maxIntervalColors = (3 * n - 4) / 2 ∧
        (G.maxIntervalColors : ℝ) = (3 * (n : ℝ) - 4) / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have heqCard : Fintype.card (Bool × Fin m) = m + m := by simp; omega
  let e : Fin (m + m) ≃ Bool × Fin m := (Fintype.equivFinOfCardEq heqCard).symm
  let G : SimpleGraph (Fin (m + m)) := (axenovichPlanarGraph m).comap e
  have hiso : G ≃g axenovichPlanarGraph m := ⟨e, Iff.rfl⟩
  have hmax : G.maxIntervalColors = 3 * m - 2 := by
    rw [hiso.maxIntervalColors_eq, maxIntervalColors_axenovichPlanarGraph hm]
  refine ⟨G, hiso.isTopologicallyPlanar_iff.mpr (isTopologicallyPlanar_axenovichPlanarGraph m),
    hiso.isIntervalColorable_iff.mpr (isIntervalColorable_axenovichPlanarGraph hm),
    by rw [hmax]; omega, ?_⟩
  rw [hmax, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- For every `n ≥ 2`, there exists an outerplanar interval-colorable graph on `Fin n` attaining
equality in Theorem 2.5 (`W(G) = n - 1`). -/
theorem exists_isOuterplanar_maxIntervalColors_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsOuterplanar ∧ G.IsIntervalColorable ∧ G.maxIntervalColors = n - 1 :=
  ⟨pathGraph n, isOuterplanar_of_isCaterpillar (isCaterpillar_pathGraph (by omega)),
    isIntervalColorable_pathGraph hn, maxIntervalColors_pathGraph hn⟩

end UnifiedSharpness

end Papers.arxiv_2303_11466
