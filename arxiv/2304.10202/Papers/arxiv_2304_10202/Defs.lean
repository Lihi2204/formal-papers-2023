module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Maximum Weight Directed Cuts (`arXiv:2304.10202`)

This module formalizes the foundational definitions, parameters, and extremal functions studied in
Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou, *Bounds on Maximum
Weight Directed Cut* (`arXiv:2304.10202`), stated on canonical `Digraph`, `SimpleGraph`, and
`Quiver` carriers:

1. **Weighted digraphs, dicuts, imbalances, and undirected underlying cuts** (Section 1 and
   Section 2.1): nonnegative and unit-lower-bounded arc weights (`IsNonnegArcWeight`,
   `IsGeOneArcWeight`, `InWeightClassOmega`), total arc weight `totalWeight` ($w(D)$), vertex
   outgoing/incoming weights `outWeight` ($w^+(v)$) and `inWeight` ($w^-(v)$), vertex imbalance
   `imbalance` ($r(v) = w^+(v) - w^-(v)$) and positive imbalance `rPlus` ($r^+(D)$), directed cut
   weight `dicutWeight` ($w_D(X, Y)$), maximum directed cut weight `mac` ($\mathrm{mac}(D)$),
   minimum nontrivial directed cut weight `minDicutWeight`, underlying edge weight
   `underlyingWeight` ($w_{UG(D)}$), undirected cut weight `graphCutWeight`, and maximum undirected
   cut weight `macGraph` ($\mathrm{mac}(G)$).
2. **Relative imbalance parameter $\theta(D)$ and extremal ratio $f(\theta)$** (Section 1 and
   Section 2.2): `theta` ($\theta(D) = r^+(D)/w(D)$), the piecewise rational/linear bound function
   `lFun` ($l(\theta)$), and the extremal supremum function `fTheta` ($f(\theta)$).
3. **Directed multigraphs and acyclic extremal functions $h_\mu(m)$ and $h_\omega(w)$**
   (Section 1 and Section 3): finite quiver dicuts and maximum dicut size (`quiverArcCount`,
   `quiverDicutSize`, `quiverMac`), canonical multiplicity quivers (`MultiplicityQuiver`),
   `hMu` ($h_\mu(m)$), and `hOmega` ($h_\omega(w)$).
4. **Longest directed path order $\nu$, bounded-path-order constant $c_\nu$, and $n_k^\ast$**
   (Section 1 and Section 4): `maxPathOrder`, `cNu` ($c_\nu$), `fStep`, `blockSize`, `nStar`
   ($n_k^\ast$), and constant `kTwo` ($k_2 = 1 / (8 \cdot 3^{2/3})$).

## Main declarations

- `Papers.arxiv_2304_10202.IsNonnegArcWeight`,
  `Papers.arxiv_2304_10202.IsGeOneArcWeight`,
  `Papers.arxiv_2304_10202.InWeightClassOmega`
- `Papers.arxiv_2304_10202.totalWeight`, `Papers.arxiv_2304_10202.outWeight`,
  `Papers.arxiv_2304_10202.inWeight`, `Papers.arxiv_2304_10202.imbalance`,
  `Papers.arxiv_2304_10202.rPlus`
- `Papers.arxiv_2304_10202.dicutWeight`, `Papers.arxiv_2304_10202.mac`,
  `Papers.arxiv_2304_10202.minDicutWeight`
- `Papers.arxiv_2304_10202.underlyingWeight`, `Papers.arxiv_2304_10202.graphCutWeight`,
  `Papers.arxiv_2304_10202.macGraph`
- `Papers.arxiv_2304_10202.theta`, `Papers.arxiv_2304_10202.lFun`,
  `Papers.arxiv_2304_10202.fTheta`
- `Papers.arxiv_2304_10202.quiverArcCount`, `Papers.arxiv_2304_10202.quiverDicutSize`,
  `Papers.arxiv_2304_10202.quiverMac`, `Papers.arxiv_2304_10202.hMu`,
  `Papers.arxiv_2304_10202.hOmega`
- `Papers.arxiv_2304_10202.maxPathOrder`, `Papers.arxiv_2304_10202.cNu`,
  `Papers.arxiv_2304_10202.nStar`, `Papers.arxiv_2304_10202.kTwo`

## Source correspondence

- `main.tex` (`arXiv:2304.10202`):
  - Section 1 (, lines 58–95, 203–224): `IsNonnegArcWeight`, `IsGeOneArcWeight`,
    `InWeightClassOmega`, `totalWeight`, `outWeight`, `inWeight`, `imbalance`, `rPlus`,
    `dicutWeight`, `mac`, `underlyingWeight`, `graphCutWeight`, `macGraph`, `theta`, `lFun`,
    `hMu`, `hOmega`, `maxPathOrder`.
  - Definition 2.10 (, lines 499–502): `fTheta`.
  - Section 4 (, lines 693–696, 732–736, 952–953): `cNu`, `fStep`,
    `blockSize`, `nStar`, `kTwo`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes on downstream
theorems.
-/

public section

open Finset

namespace Papers.arxiv_2304_10202

/-! ### Section 1: Weighted Digraphs, Cuts, and Vertex Imbalances -/

section WeightedDigraph
variable {V W : Type*}

/-- Nonnegativity of arc weights $w_D : A(D) \to \mathbb{R}_+$ along the arcs of a digraph `D`. -/
def IsNonnegArcWeight (D : Digraph V) (w : V → V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → 0 ≤ w u v

lemma isNonnegArcWeight_def (D : Digraph V) (w : V → V → ℝ) :
    IsNonnegArcWeight D w = ∀ ⦃u v : V⦄, D.Adj u v → 0 ≤ w u v := by rfl

@[simp, grind =]
theorem isNonnegArcWeight_iff {D : Digraph V} {w : V → V → ℝ} :
    IsNonnegArcWeight D w ↔ ∀ ⦃u v : V⦄, D.Adj u v → 0 ≤ w u v := by rfl

/-- Arc-weight nonnegativity is downward closed under spanning subdigraph inclusion. -/
theorem IsNonnegArcWeight.mono {D₁ D₂ : Digraph V} {w : V → V → ℝ}
    (hle : D₁ ≤ D₂) (hw : IsNonnegArcWeight D₂ w) : IsNonnegArcWeight D₁ w :=
  fun _ _ hadj ↦ hw (hle hadj)

/-- Unit lower bound $w_D(a) \ge 1$ on every arc of `D`, defining the class $\mathcal{D}_\omega$. -/
def IsGeOneArcWeight (D : Digraph V) (w : V → V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → 1 ≤ w u v

lemma isGeOneArcWeight_def (D : Digraph V) (w : V → V → ℝ) :
    IsGeOneArcWeight D w = ∀ ⦃u v : V⦄, D.Adj u v → 1 ≤ w u v := by rfl

@[simp, grind =]
theorem isGeOneArcWeight_iff {D : Digraph V} {w : V → V → ℝ} :
    IsGeOneArcWeight D w ↔ ∀ ⦃u v : V⦄, D.Adj u v → 1 ≤ w u v := by rfl

/-- Every weight function bounded below by `1` on arcs is nonnegative on arcs. -/
theorem IsGeOneArcWeight.isNonnegArcWeight {D : Digraph V} {w : V → V → ℝ}
    (hw : IsGeOneArcWeight D w) : IsNonnegArcWeight D w :=
  fun _ _ hadj ↦ zero_le_one.trans (hw hadj)

/-- Unit lower bounds on arc weights are downward closed under spanning subdigraph inclusion. -/
theorem IsGeOneArcWeight.mono {D₁ D₂ : Digraph V} {w : V → V → ℝ}
    (hle : D₁ ≤ D₂) (hw : IsGeOneArcWeight D₂ w) : IsGeOneArcWeight D₁ w :=
  fun _ _ hadj ↦ hw (hle hadj)

/-- Total arc weight $w(D) = \sum_{uv \in A(D)} w(uv)$ of a finite weighted digraph. -/
noncomputable def totalWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0

theorem totalWeight_eq_sum [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) :
    totalWeight D w = ∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0 := by
  unfold totalWeight
  congr 1; ext u; congr 1; ext v
  split_ifs <;> rfl

@[simp]
theorem totalWeight_bot [Fintype V] (w : V → V → ℝ) :
    totalWeight (⊥ : Digraph V) w = 0 := by
  rw [totalWeight_eq_sum]
  simp

theorem totalWeight_nonneg [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : 0 ≤ totalWeight D w := by
  classical
  rw [totalWeight_eq_sum]
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split_ifs with hadj
  · exact hw hadj
  · exact le_rfl

theorem totalWeight_mono_digraph [Fintype V] {D₁ D₂ : Digraph V} {w : V → V → ℝ}
    (hle : D₁ ≤ D₂) (hw : IsNonnegArcWeight D₂ w) :
    totalWeight D₁ w ≤ totalWeight D₂ w := by
  classical
  rw [totalWeight_eq_sum, totalWeight_eq_sum]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases h1 : D₁.Adj u v
  · have h2 : D₂.Adj u v := hle h1
    simp [h1, h2]
  · by_cases h2 : D₂.Adj u v
    · simp [h1, h2, hw h2]
    · simp [h1, h2]

/-- Membership of `(D, w)` in $\mathcal{D}_\omega(W)$: loopless digraph with all arc weights at
least `1` and total weight `W`. -/
def InWeightClassOmega [Fintype V] (D : Digraph V) (w : V → V → ℝ) (W : ℝ) : Prop :=
  D.IsLoopless ∧ IsGeOneArcWeight D w ∧ totalWeight D w = W

lemma inWeightClassOmega_def [Fintype V] (D : Digraph V) (w : V → V → ℝ) (W : ℝ) :
    InWeightClassOmega D w W =
      (D.IsLoopless ∧ IsGeOneArcWeight D w ∧ totalWeight D w = W) := by rfl

@[simp, grind =]
theorem inWeightClassOmega_iff [Fintype V] {D : Digraph V} {w : V → V → ℝ} {W : ℝ} :
    InWeightClassOmega D w W ↔
      D.IsLoopless ∧ IsGeOneArcWeight D w ∧ totalWeight D w = W := by rfl

/-- Outgoing arc weight $w^+(u) = \sum_{uv \in A(D)} w(uv)$ at vertex `u`. -/
noncomputable def outWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) (u : V) : ℝ := by
  classical
  exact ∑ v : V, if D.Adj u v then w u v else 0

theorem outWeight_eq_sum [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (w : V → V → ℝ) (u : V) :
    outWeight D w u = ∑ v : V, if D.Adj u v then w u v else 0 := by
  unfold outWeight
  congr 1; ext v
  split_ifs <;> rfl

/-- Incoming arc weight $w^-(v) = \sum_{uv \in A(D)} w(uv)$ at vertex `v`. -/
noncomputable def inWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u : V, if D.Adj u v then w u v else 0

theorem inWeight_eq_sum [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (w : V → V → ℝ) (v : V) :
    inWeight D w v = ∑ u : V, if D.Adj u v then w u v else 0 := by
  unfold inWeight
  congr 1; ext u
  split_ifs <;> rfl

theorem sum_outWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    ∑ u : V, outWeight D w u = totalWeight D w := by
  classical
  simp only [outWeight_eq_sum, totalWeight_eq_sum]

theorem sum_inWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    ∑ v : V, inWeight D w v = totalWeight D w := by
  classical
  simp only [inWeight_eq_sum, totalWeight_eq_sum]
  exact sum_comm

/-- Net outgoing minus incoming weight $r(v) = w^+(v) - w^-(v)$ at vertex `v`. -/
noncomputable def imbalance [Fintype V] (D : Digraph V) (w : V → V → ℝ) (v : V) : ℝ :=
  outWeight D w v - inWeight D w v

lemma imbalance_def [Fintype V] (D : Digraph V) (w : V → V → ℝ) (v : V) :
    imbalance D w v = outWeight D w v - inWeight D w v := by rfl

@[simp]
theorem sum_imbalance_eq_zero [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    ∑ v : V, imbalance D w v = 0 := by
  simp [imbalance_def, sum_sub_distrib, sum_outWeight, sum_inWeight]

/-- Total positive vertex imbalance $r^+(D) = \sum_{r(x) > 0} r(x) = \sum_{x \in V} \max(r(x), 0)$.
-/
noncomputable def rPlus [Fintype V] (D : Digraph V) (w : V → V → ℝ) : ℝ :=
  ∑ x : V, max (imbalance D w x) 0

lemma rPlus_def [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    rPlus D w = ∑ x : V, max (imbalance D w x) 0 := by rfl

theorem rPlus_nonneg [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    0 ≤ rPlus D w :=
  sum_nonneg fun _ _ ↦ le_max_right _ _

@[simp]
theorem rPlus_bot [Fintype V] (w : V → V → ℝ) :
    rPlus (⊥ : Digraph V) w = 0 := by
  rw [rPlus_def]
  refine sum_eq_zero fun x _ ↦ ?_
  have ho : outWeight (⊥ : Digraph V) w x = 0 := by
    rw [outWeight_eq_sum]; simp
  have hi : inWeight (⊥ : Digraph V) w x = 0 := by
    rw [inWeight_eq_sum]; simp
  simp [imbalance_def, ho, hi]

theorem rPlus_eq_sum_filter_pos [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    rPlus D w = ∑ x ∈ univ.filter (fun x ↦ 0 < imbalance D w x), imbalance D w x := by
  rw [rPlus_def, ← sum_filter_add_sum_filter_not univ (fun x : V ↦ 0 < imbalance D w x)]
  have h1 : ∑ x ∈ univ.filter (fun x : V ↦ 0 < imbalance D w x), max (imbalance D w x) 0 =
      ∑ x ∈ univ.filter (fun x : V ↦ 0 < imbalance D w x), imbalance D w x :=
    sum_congr rfl fun x hx ↦ max_eq_left (le_of_lt (mem_filter.mp hx).2)
  have h2 : ∑ x ∈ univ.filter (fun x : V ↦ ¬ 0 < imbalance D w x), max (imbalance D w x) 0 = 0 :=
    sum_eq_zero fun x hx ↦ max_eq_right (not_lt.mp (mem_filter.mp hx).2)
  linarith

theorem rPlus_eq_sum_filter_nonneg [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    rPlus D w = ∑ x ∈ univ.filter (fun x ↦ 0 ≤ imbalance D w x), imbalance D w x := by
  rw [rPlus_def, ← sum_filter_add_sum_filter_not univ (fun x : V ↦ 0 ≤ imbalance D w x)]
  have h1 : ∑ x ∈ univ.filter (fun x : V ↦ 0 ≤ imbalance D w x), max (imbalance D w x) 0 =
      ∑ x ∈ univ.filter (fun x : V ↦ 0 ≤ imbalance D w x), imbalance D w x :=
    sum_congr rfl fun x hx ↦ max_eq_left (mem_filter.mp hx).2
  have h2 : ∑ x ∈ univ.filter (fun x : V ↦ ¬ 0 ≤ imbalance D w x), max (imbalance D w x) 0 = 0 :=
    sum_eq_zero fun x hx ↦ max_eq_right (le_of_lt (not_le.mp (mem_filter.mp hx).2))
  linarith

/-- Identity $r^+(D) = \frac{1}{2} \sum_{x \in V(D)} |r(x)|$ from Section 1 (`main.tex:75`). -/
theorem rPlus_eq_half_sum_abs [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    rPlus D w = (∑ x : V, |imbalance D w x|) / 2 := by
  have hpt : ∀ x : V, 2 * max (imbalance D w x) 0 = |imbalance D w x| + imbalance D w x := by
    intro x
    rcases le_total 0 (imbalance D w x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  have hsum : 2 * rPlus D w = ∑ x : V, |imbalance D w x| + ∑ x : V, imbalance D w x := by
    rw [rPlus_def, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ hpt x
  rw [sum_imbalance_eq_zero, add_zero] at hsum
  linarith

theorem sum_imbalance_le_rPlus [Fintype V] (D : Digraph V) (w : V → V → ℝ) (X : Finset V) :
    ∑ x ∈ X, imbalance D w x ≤ rPlus D w := by
  calc
    ∑ x ∈ X, imbalance D w x ≤ ∑ x ∈ X, max (imbalance D w x) 0 :=
      sum_le_sum fun x _ ↦ le_max_left _ _
    _ ≤ ∑ x ∈ univ, max (imbalance D w x) 0 :=
      sum_le_univ_sum_of_nonneg fun x ↦ le_max_right _ _
    _ = rPlus D w := (rPlus_def D w).symm

theorem rPlus_le_totalWeight [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : rPlus D w ≤ totalWeight D w := by
  classical
  rw [rPlus_eq_sum_filter_nonneg, ← sum_outWeight D w]
  calc
    ∑ x ∈ univ.filter (fun x ↦ 0 ≤ imbalance D w x), imbalance D w x
        ≤ ∑ x ∈ univ.filter (fun x ↦ 0 ≤ imbalance D w x), outWeight D w x := by
          refine sum_le_sum fun x _ ↦ ?_
          have hin : 0 ≤ inWeight D w x := by
            rw [inWeight_eq_sum]
            refine sum_nonneg fun u _ ↦ ?_
            split_ifs with hadj
            · exact hw hadj
            · exact le_rfl
          rw [imbalance_def]
          linarith
    _ ≤ ∑ x : V, outWeight D w x := by
          refine sum_le_univ_sum_of_nonneg fun x ↦ ?_
          rw [outWeight_eq_sum]
          refine sum_nonneg fun v _ ↦ ?_
          split_ifs with hadj
          · exact hw hadj
          · exact le_rfl

/-- Directed cut weight $w_D(X, Y) = \sum_{u \in X,\, v \in Y,\, uv \in A(D)} w(uv)$ from `X` to
`Y`. -/
noncomputable def dicutWeight (D : Digraph V) (w : V → V → ℝ) (X Y : Finset V) : ℝ := by
  classical
  exact ∑ u ∈ X, ∑ v ∈ Y, if D.Adj u v then w u v else 0

theorem dicutWeight_eq_sum (D : Digraph V) [DecidableRel D.Adj]
    (w : V → V → ℝ) (X Y : Finset V) :
    dicutWeight D w X Y = ∑ u ∈ X, ∑ v ∈ Y, if D.Adj u v then w u v else 0 := by
  unfold dicutWeight
  congr 1; ext u; congr 1; ext v
  split_ifs <;> rfl

@[simp]
theorem dicutWeight_empty_left (D : Digraph V) (w : V → V → ℝ) (Y : Finset V) :
    dicutWeight D w ∅ Y = 0 := by
  classical
  simp [dicutWeight_eq_sum]

@[simp]
theorem dicutWeight_empty_right (D : Digraph V) (w : V → V → ℝ) (X : Finset V) :
    dicutWeight D w X ∅ = 0 := by
  classical
  simp [dicutWeight_eq_sum]

@[simp]
theorem dicutWeight_bot (w : V → V → ℝ) (X Y : Finset V) :
    dicutWeight (⊥ : Digraph V) w X Y = 0 := by
  rw [dicutWeight_eq_sum]
  simp

theorem dicutWeight_nonneg {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) (X Y : Finset V) :
    0 ≤ dicutWeight D w X Y := by
  classical
  rw [dicutWeight_eq_sum]
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split_ifs with hadj
  · exact hw hadj
  · exact le_rfl

theorem dicutWeight_le_totalWeight [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) (X Y : Finset V) :
    dicutWeight D w X Y ≤ totalWeight D w := by
  classical
  rw [dicutWeight_eq_sum, totalWeight_eq_sum]
  calc
    ∑ u ∈ X, ∑ v ∈ Y, (if D.Adj u v then w u v else 0)
        ≤ ∑ u ∈ X, ∑ v : V, (if D.Adj u v then w u v else 0) := by
          refine sum_le_sum fun u _ ↦ sum_le_univ_sum_of_nonneg fun v ↦ ?_
          split_ifs with hadj
          · exact hw hadj
          · exact le_rfl
    _ ≤ ∑ u : V, ∑ v : V, (if D.Adj u v then w u v else 0) := by
          refine sum_le_univ_sum_of_nonneg fun u ↦ sum_nonneg fun v _ ↦ ?_
          split_ifs with hadj
          · exact hw hadj
          · exact le_rfl

theorem dicutWeight_mono_digraph {D₁ D₂ : Digraph V} {w : V → V → ℝ}
    (hle : D₁ ≤ D₂) (hw : IsNonnegArcWeight D₂ w) (X Y : Finset V) :
    dicutWeight D₁ w X Y ≤ dicutWeight D₂ w X Y := by
  classical
  rw [dicutWeight_eq_sum, dicutWeight_eq_sum]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases h1 : D₁.Adj u v
  · have h2 : D₂.Adj u v := hle h1
    simp [h1, h2]
  · by_cases h2 : D₂.Adj u v
    · simp [h1, h2, hw h2]
    · simp [h1, h2]

theorem dicutWeight_union_left [DecidableEq V] (D : Digraph V) (w : V → V → ℝ)
    {X₁ X₂ : Finset V} (hdisj : Disjoint X₁ X₂) (Y : Finset V) :
    dicutWeight D w (X₁ ∪ X₂) Y = dicutWeight D w X₁ Y + dicutWeight D w X₂ Y := by
  classical
  simp only [dicutWeight_eq_sum, sum_union hdisj]

theorem dicutWeight_union_right [DecidableEq V] (D : Digraph V) (w : V → V → ℝ)
    (X : Finset V) {Y₁ Y₂ : Finset V} (hdisj : Disjoint Y₁ Y₂) :
    dicutWeight D w X (Y₁ ∪ Y₂) = dicutWeight D w X Y₁ + dicutWeight D w X Y₂ := by
  classical
  simp only [dicutWeight_eq_sum, sum_union hdisj, sum_add_distrib]

theorem dicutWeight_univ_univ [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    dicutWeight D w univ univ = totalWeight D w := by
  classical
  simp only [dicutWeight_eq_sum, totalWeight_eq_sum]

/-- Maximum weight $\mathrm{mac}(D)$ of a directed cut $(X, V \setminus X)$ in `D`. -/
noncomputable def mac [Fintype V] (D : Digraph V) (w : V → V → ℝ) : ℝ := by
  classical
  exact sSup (Set.range fun X : Finset V ↦ dicutWeight D w X Xᶜ)

theorem mac_eq_sSup [Fintype V] [DecidableEq V] (D : Digraph V) (w : V → V → ℝ) :
    mac D w = sSup (Set.range fun X : Finset V ↦ dicutWeight D w X Xᶜ) := by
  unfold mac
  congr 1; ext val
  constructor <;> rintro ⟨X, rfl⟩ <;> refine ⟨X, congrArg (dicutWeight D w X) ?_⟩
  · ext v; simp
  · ext v; simp

private lemma bddAbove_dicutWeight_range [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) :
    BddAbove (Set.range fun X : Finset V ↦ dicutWeight D w X Xᶜ) :=
  (Set.finite_range _).bddAbove

theorem dicutWeight_compl_le_mac [Fintype V] [DecidableEq V] (D : Digraph V) (w : V → V → ℝ)
    (X : Finset V) : dicutWeight D w X Xᶜ ≤ mac D w := by
  rw [mac_eq_sSup]
  exact le_csSup (bddAbove_dicutWeight_range D w) ⟨X, rfl⟩

theorem dicutWeight_le_mac_of_isBipartition [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : V → V → ℝ} {X Y : Finset V} (h : SimpleGraph.IsBipartition X Y) :
    dicutWeight D w X Y ≤ mac D w := by
  rw [← h.compl_eq]
  exact dicutWeight_compl_le_mac D w X

theorem exists_finset_dicutWeight_eq_mac [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) :
    ∃ X : Finset V, dicutWeight D w X Xᶜ = mac D w := by
  rw [mac_eq_sSup]
  have hne : (Set.range fun X : Finset V ↦ dicutWeight D w X Xᶜ).Nonempty := ⟨_, ⟨∅, rfl⟩⟩
  obtain ⟨val, ⟨X, rfl⟩, hmax⟩ := (Set.finite_range _).exists_maximal hne
  refine ⟨X, le_antisymm (le_csSup (bddAbove_dicutWeight_range D w) ⟨X, rfl⟩) ?_⟩
  refine csSup_le hne ?_
  rintro _ ⟨X', rfl⟩
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hlt (hmax ⟨X', rfl⟩ hlt.le)

theorem mac_le_iff [Fintype V] [DecidableEq V] {D : Digraph V} {w : V → V → ℝ} {B : ℝ} :
    mac D w ≤ B ↔ ∀ X : Finset V, dicutWeight D w X Xᶜ ≤ B := by
  refine ⟨fun h X ↦ (dicutWeight_compl_le_mac D w X).trans h, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_finset_dicutWeight_eq_mac D w
  exact hX ▸ h X

theorem mac_nonneg [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    0 ≤ mac D w := by
  classical
  have h0 : dicutWeight D w ∅ (∅ᶜ : Finset V) = 0 := dicutWeight_empty_left D w _
  exact h0 ▸ dicutWeight_compl_le_mac D w ∅

@[simp]
theorem mac_bot [Fintype V] (w : V → V → ℝ) :
    mac (⊥ : Digraph V) w = 0 := by
  classical
  refine le_antisymm ?_ (mac_nonneg (⊥ : Digraph V) w)
  rw [mac_le_iff]
  intro X
  simp

theorem mac_le_totalWeight [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : mac D w ≤ totalWeight D w := by
  classical
  rw [mac_le_iff]
  intro X
  exact dicutWeight_le_totalWeight hw X Xᶜ

theorem mac_mono_digraph [Fintype V] {D₁ D₂ : Digraph V} {w : V → V → ℝ}
    (hle : D₁ ≤ D₂) (hw : IsNonnegArcWeight D₂ w) :
    mac D₁ w ≤ mac D₂ w := by
  classical
  rw [mac_le_iff]
  intro X
  exact (dicutWeight_mono_digraph hle hw X Xᶜ).trans (dicutWeight_compl_le_mac D₂ w X)

theorem mac_scale [Fintype V] (D : Digraph V) (w : V → V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mac D (fun u v ↦ c * w u v) = c * mac D w := by
  classical
  have hdicut : ∀ X Y : Finset V,
      dicutWeight D (fun u v ↦ c * w u v) X Y = c * dicutWeight D w X Y := by
    intro X Y
    rw [dicutWeight_eq_sum, dicutWeight_eq_sum, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  obtain ⟨X₀, hX₀⟩ := exists_finset_dicutWeight_eq_mac D w
  refine le_antisymm ?_ ?_
  · rw [mac_le_iff]
    intro X
    rw [hdicut]
    exact mul_le_mul_of_nonneg_left (dicutWeight_compl_le_mac D w X) hc
  · rw [← hX₀, ← hdicut]
    exact dicutWeight_compl_le_mac D (fun u v ↦ c * w u v) X₀

/-- Minimum weight of a nontrivial directed cut $(X, V \setminus X)$ ($\emptyset \subsetneq X
\subsetneq V$) in `D`. -/
noncomputable def minDicutWeight [Fintype V] (D : Digraph V) (w : V → V → ℝ) : ℝ := by
  classical
  exact sInf {val : ℝ | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ val = dicutWeight D w X Xᶜ}

theorem minDicutWeight_eq_sInf [Fintype V] [DecidableEq V] (D : Digraph V) (w : V → V → ℝ) :
    minDicutWeight D w =
      sInf {val : ℝ | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ val = dicutWeight D w X Xᶜ} := by
  unfold minDicutWeight
  congr 1; ext val
  constructor <;> rintro ⟨X, hX, hXc, rfl⟩ <;> refine ⟨X, hX, ?_, congrArg (dicutWeight D w X) ?_⟩
  · obtain ⟨y, hy⟩ := hXc; exact ⟨y, by simpa using hy⟩
  · ext v; simp
  · obtain ⟨y, hy⟩ := hXc; exact ⟨y, by simpa using hy⟩
  · ext v; simp

theorem minDicutWeight_le_dicutWeight [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) {X : Finset V}
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    minDicutWeight D w ≤ dicutWeight D w X Xᶜ := by
  rw [minDicutWeight_eq_sInf]
  have hfin : {val : ℝ | ∃ X : Finset V,
      X.Nonempty ∧ Xᶜ.Nonempty ∧ val = dicutWeight D w X Xᶜ}.Finite := by
    refine ((Set.finite_range fun X : Finset V ↦ dicutWeight D w X Xᶜ)).subset ?_
    rintro _ ⟨Y, -, -, rfl⟩
    exact ⟨Y, rfl⟩
  exact csInf_le hfin.bddBelow ⟨X, hX, hXc, rfl⟩

theorem exists_nontrivial_dicutWeight_eq_minDicutWeight [Fintype V] [Nontrivial V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ dicutWeight D w X Xᶜ = minDicutWeight D w := by
  rw [minDicutWeight_eq_sInf]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  let S := {val : ℝ | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ val = dicutWeight D w X Xᶜ}
  have hne : S.Nonempty :=
    ⟨dicutWeight D w {x} {x}ᶜ, {x}, singleton_nonempty x, ⟨y, by simp [hxy.symm]⟩, rfl⟩
  have hfin : S.Finite := by
    refine ((Set.finite_range fun X : Finset V ↦ dicutWeight D w X Xᶜ)).subset ?_
    rintro _ ⟨Y, -, -, rfl⟩
    exact ⟨Y, rfl⟩
  obtain ⟨val, ⟨X, hX, hXc, rfl⟩, hmin⟩ := hfin.exists_minimal hne
  refine ⟨X, hX, hXc, le_antisymm ?_ (csInf_le hfin.bddBelow ⟨X, hX, hXc, rfl⟩)⟩
  refine le_csInf hne ?_
  rintro _ ⟨Y, hY, hYc, rfl⟩
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hlt (hmin ⟨Y, hY, hYc, rfl⟩ hlt.le)

/-- Transporting a digraph and arc weights across a bijection `e : V ≃ W` preserves `totalWeight`,
`rPlus`, and `mac`. -/
def pushWeight (e : V ≃ W) (w : V → V → ℝ) : W → W → ℝ :=
  fun x y ↦ w (e.symm x) (e.symm y)

@[simp]
theorem pushWeight_apply (e : V ≃ W) (w : V → V → ℝ) (x y : W) :
    pushWeight e w x y = w (e.symm x) (e.symm y) := by rfl

theorem isNonnegArcWeight_mapEquiv {D : Digraph V} {w : V → V → ℝ} (e : V ≃ W)
    (hw : IsNonnegArcWeight D w) :
    IsNonnegArcWeight (D.mapEquiv e) (pushWeight e w) := by
  intro u v hadj
  rw [pushWeight_apply]
  exact hw ((Digraph.mapEquiv_adj D e u v).mp hadj)

theorem isGeOneArcWeight_mapEquiv {D : Digraph V} {w : V → V → ℝ} (e : V ≃ W)
    (hw : IsGeOneArcWeight D w) :
    IsGeOneArcWeight (D.mapEquiv e) (pushWeight e w) := by
  intro u v hadj
  rw [pushWeight_apply]
  exact hw ((Digraph.mapEquiv_adj D e u v).mp hadj)

theorem totalWeight_mapEquiv [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ)
    (e : V ≃ W) :
    totalWeight (D.mapEquiv e) (pushWeight e w) = totalWeight D w := by
  classical
  rw [totalWeight_eq_sum, totalWeight_eq_sum, ← e.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← e.sum_comp]
  refine sum_congr rfl fun v _ ↦ ?_
  simp [Digraph.mapEquiv_adj]

theorem outWeight_mapEquiv [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ)
    (e : V ≃ W) (u : V) :
    outWeight (D.mapEquiv e) (pushWeight e w) (e u) = outWeight D w u := by
  classical
  rw [outWeight_eq_sum, outWeight_eq_sum, ← e.sum_comp]
  refine sum_congr rfl fun v _ ↦ ?_
  simp [Digraph.mapEquiv_adj]

theorem inWeight_mapEquiv [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ)
    (e : V ≃ W) (v : V) :
    inWeight (D.mapEquiv e) (pushWeight e w) (e v) = inWeight D w v := by
  classical
  rw [inWeight_eq_sum, inWeight_eq_sum, ← e.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  simp [Digraph.mapEquiv_adj]

theorem rPlus_mapEquiv [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ) (e : V ≃ W) :
    rPlus (D.mapEquiv e) (pushWeight e w) = rPlus D w := by
  rw [rPlus_def, rPlus_def, ← e.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [imbalance_def, imbalance_def, outWeight_mapEquiv, inWeight_mapEquiv]

theorem dicutWeight_mapEquiv (D : Digraph V) (w : V → V → ℝ)
    (e : V ≃ W) (X Y : Finset V) :
    dicutWeight (D.mapEquiv e) (pushWeight e w) (X.map e.toEmbedding) (Y.map e.toEmbedding) =
      dicutWeight D w X Y := by
  classical
  rw [dicutWeight_eq_sum, dicutWeight_eq_sum, sum_map]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_map]
  refine sum_congr rfl fun v _ ↦ ?_
  simp [Digraph.mapEquiv_adj]

theorem mac_mapEquiv [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ) (e : V ≃ W) :
    mac (D.mapEquiv e) (pushWeight e w) = mac D w := by
  classical
  have hcompl : ∀ X : Finset V, (X.map e.toEmbedding)ᶜ = Xᶜ.map e.toEmbedding := by
    intro X; ext x; simp [mem_map_equiv]
  refine le_antisymm ?_ ?_
  · rw [mac_le_iff]
    intro Y
    let X : Finset V := Y.map e.symm.toEmbedding
    have hYX : Y = X.map e.toEmbedding := by ext y; simp [X]
    rw [hYX, hcompl, dicutWeight_mapEquiv]
    exact dicutWeight_compl_le_mac D w X
  · rw [mac_le_iff]
    intro X
    rw [← dicutWeight_mapEquiv D w e X Xᶜ, ← hcompl]
    exact dicutWeight_compl_le_mac (D.mapEquiv e) (pushWeight e w) (X.map e.toEmbedding)

end WeightedDigraph

/-! ### Section 2: Underlying Weighted Undirected Graph `UG(D)` and `macGraph` -/

section UnderlyingGraph
variable {V : Type*}

/-- Edge weight $w_G(uv)$ on the underlying graph $UG(D) = D.\mathrm{toSimpleGraphInclusive}$
(`main.tex:222–223`). -/
noncomputable def underlyingWeight (D : Digraph V) (w : V → V → ℝ) (u v : V) : ℝ := by
  classical
  exact (if D.Adj u v then w u v else 0) + (if D.Adj v u then w v u else 0)

theorem underlyingWeight_eq (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) (u v : V) :
    underlyingWeight D w u v =
      (if D.Adj u v then w u v else 0) + (if D.Adj v u then w v u else 0) := by
  unfold underlyingWeight
  split_ifs <;> rfl

theorem underlyingWeight_symm (D : Digraph V) (w : V → V → ℝ) (u v : V) :
    underlyingWeight D w u v = underlyingWeight D w v u := by
  classical
  rw [underlyingWeight_eq, underlyingWeight_eq, add_comm]

/-- Cut weight $w_G(X, Y)$ in an undirected simple graph `G` with symmetric edge weights `wG`. -/
noncomputable def graphCutWeight (G : SimpleGraph V) (wG : V → V → ℝ)
    (X Y : Finset V) : ℝ := by
  classical
  exact ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then wG u v else 0

theorem graphCutWeight_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (wG : V → V → ℝ) (X Y : Finset V) :
    graphCutWeight G wG X Y = ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then wG u v else 0 := by
  unfold graphCutWeight
  congr 1; ext u; congr 1; ext v
  split_ifs <;> rfl

/-- Fundamental relation $w_{UG(D)}(X, Y) = w_D(X, Y) + w_D(Y, X)$ for disjoint vertex sets `X`
and `Y` (`main.tex:252`). -/
theorem graphCutWeight_toSimpleGraphInclusive (D : Digraph V) (w : V → V → ℝ)
    {X Y : Finset V} (hdisj : Disjoint X Y) :
    graphCutWeight D.toSimpleGraphInclusive (underlyingWeight D w) X Y =
      dicutWeight D w X Y + dicutWeight D w Y X := by
  classical
  rw [graphCutWeight_eq_sum, dicutWeight_eq_sum, dicutWeight_eq_sum]
  have hswap : ∑ u ∈ Y, ∑ v ∈ X, (if D.Adj u v then w u v else 0) =
      ∑ u ∈ X, ∑ v ∈ Y, (if D.Adj v u then w v u else 0) := sum_comm
  rw [hswap, ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  have huv_ne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
  have hadj_iff : D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨huv_ne, h⟩⟩
  rw [underlyingWeight_eq]
  by_cases h1 : D.Adj u v <;> by_cases h2 : D.Adj v u <;>
    simp [hadj_iff, h1, h2]

/-- Maximum weight $\mathrm{mac}(G)$ of an undirected cut $(X, V \setminus X)$ in `G`. -/
noncomputable def macGraph [Fintype V] (G : SimpleGraph V) (wG : V → V → ℝ) : ℝ := by
  classical
  exact sSup (Set.range fun X : Finset V ↦ graphCutWeight G wG X Xᶜ)

theorem macGraph_eq_sSup [Fintype V] [DecidableEq V] (G : SimpleGraph V) (wG : V → V → ℝ) :
    macGraph G wG = sSup (Set.range fun X : Finset V ↦ graphCutWeight G wG X Xᶜ) := by
  unfold macGraph
  congr 1; ext val
  constructor <;> rintro ⟨X, rfl⟩ <;> refine ⟨X, congrArg (graphCutWeight G wG X) ?_⟩
  · ext v; simp
  · ext v; simp

theorem graphCutWeight_compl_le_macGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (wG : V → V → ℝ) (X : Finset V) :
    graphCutWeight G wG X Xᶜ ≤ macGraph G wG := by
  rw [macGraph_eq_sSup]
  exact le_csSup (Set.finite_range _).bddAbove ⟨X, rfl⟩

theorem exists_finset_graphCutWeight_eq_macGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (wG : V → V → ℝ) :
    ∃ X : Finset V, graphCutWeight G wG X Xᶜ = macGraph G wG := by
  rw [macGraph_eq_sSup]
  have hne : (Set.range fun X : Finset V ↦ graphCutWeight G wG X Xᶜ).Nonempty := ⟨_, ⟨∅, rfl⟩⟩
  obtain ⟨val, ⟨X, rfl⟩, hmax⟩ := (Set.finite_range _).exists_maximal hne
  refine ⟨X, le_antisymm (le_csSup (Set.finite_range _).bddAbove ⟨X, rfl⟩) ?_⟩
  refine csSup_le hne ?_
  rintro _ ⟨X', rfl⟩
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hlt (hmax ⟨X', rfl⟩ hlt.le)

theorem macGraph_le_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {wG : V → V → ℝ} {B : ℝ} :
    macGraph G wG ≤ B ↔ ∀ X : Finset V, graphCutWeight G wG X Xᶜ ≤ B := by
  refine ⟨fun h X ↦ (graphCutWeight_compl_le_macGraph G wG X).trans h, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_finset_graphCutWeight_eq_macGraph G wG
  exact hX ▸ h X

end UnderlyingGraph

/-! ### Section 3: Relative Imbalance Parameter $\theta(D)$, $l(\theta)$, and $f(\theta)$ -/

section ThetaFunctions
variable {V : Type*}

/-- Relative imbalance parameter $\theta(D) = r^+(D) / w(D)$ (`main.tex:88, 331`). -/
noncomputable def theta [Fintype V] (D : Digraph V) (w : V → V → ℝ) : ℝ :=
  rPlus D w / totalWeight D w

lemma theta_def [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    theta D w = rPlus D w / totalWeight D w := by rfl

theorem theta_nonneg [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : 0 ≤ theta D w :=
  div_nonneg (rPlus_nonneg D w) (totalWeight_nonneg hw)

theorem theta_le_one [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : theta D w ≤ 1 := by
  rw [theta_def]
  rcases (totalWeight_nonneg hw).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (rPlus_le_totalWeight hw)

theorem theta_mapEquiv {W : Type*} [Fintype V] [Fintype W] (D : Digraph V) (w : V → V → ℝ)
    (e : V ≃ W) :
    theta (D.mapEquiv e) (pushWeight e w) = theta D w := by
  rw [theta_def, theta_def, rPlus_mapEquiv, totalWeight_mapEquiv]

/-- The piecewise function $l(\theta)$ (`main.tex:88–95, 331–337`):
$l(\theta) = \frac{1}{4} + \frac{\theta^2}{4(1 - 2\theta)}$ for $\theta < 1/3$, and
$l(\theta) = \theta$ for $\theta \ge 1/3$. -/
noncomputable def lFun (θ : ℝ) : ℝ :=
  if θ < 1 / 3 then 1 / 4 + θ ^ 2 / (4 * (1 - 2 * θ)) else θ

lemma lFun_def (θ : ℝ) :
    lFun θ = if θ < 1 / 3 then 1 / 4 + θ ^ 2 / (4 * (1 - 2 * θ)) else θ := by rfl

theorem lFun_of_lt {θ : ℝ} (h : θ < 1 / 3) :
    lFun θ = 1 / 4 + θ ^ 2 / (4 * (1 - 2 * θ)) := by
  rw [lFun_def]
  split_ifs
  rfl

theorem lFun_of_ge {θ : ℝ} (h : 1 / 3 ≤ θ) :
    lFun θ = θ := by
  rw [lFun_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr h)
  · rfl

@[simp]
theorem lFun_zero : lFun 0 = 1 / 4 := by
  rw [lFun_of_lt (by norm_num)]
  norm_num

@[simp]
theorem lFun_inv_three : lFun 3⁻¹ = 3⁻¹ :=
  lFun_of_ge (by norm_num)

theorem lFun_one_third : lFun (1 / 3) = 1 / 3 :=
  lFun_of_ge le_rfl

/-- Extremal function $f(\theta)$ (`main.tex:499–502`): for $\theta \in [0, 1]$, the supremum of all
reals $g$ such that $\mathrm{mac}(D) \ge g \cdot w(D)$ holds for all finite loopless weighted
digraphs $D$ of positive total weight with $\theta(D) = \theta$. -/
noncomputable def fTheta (θ : ℝ) : ℝ :=
  sSup {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
    D.IsLoopless → IsNonnegArcWeight D w → 0 < totalWeight D w → theta D w = θ →
      g * totalWeight D w ≤ mac D w}

lemma fTheta_def (θ : ℝ) :
    fTheta θ = sSup {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsLoopless → IsNonnegArcWeight D w → 0 < totalWeight D w → theta D w = θ →
        g * totalWeight D w ≤ mac D w} := by rfl

end ThetaFunctions

/-! ### Section 4: Directed Multigraphs, $h_\mu(m)$, and $h_\omega(w)$ -/

section MultigraphAndAcyclicExtremal

/-- Total number of directed arcs $|A(M)|$ in a finite quiver `M` on `V`. -/
def quiverArcCount (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v)

lemma quiverArcCount_def (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    quiverArcCount V = ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v) := by rfl

/-- Number of arcs crossing a directed cut $(X, Y)$ in a finite quiver on `V`. -/
def quiverDicutSize {V : Type*} [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    (X Y : Finset V) : ℕ :=
  ∑ u ∈ X, ∑ v ∈ Y, Fintype.card (u ⟶ v)

lemma quiverDicutSize_def {V : Type*} [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    (X Y : Finset V) :
    quiverDicutSize X Y = ∑ u ∈ X, ∑ v ∈ Y, Fintype.card (u ⟶ v) := by rfl

/-- Maximum directed cut size $\mathrm{mac}(M)$ of a finite quiver on `V`. -/
noncomputable def quiverMac (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    ℕ := by
  classical
  exact univ.sup fun X : Finset V ↦ quiverDicutSize X Xᶜ

theorem quiverMac_eq_sup (V : Type*) [Fintype V] [DecidableEq V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    quiverMac V = univ.sup fun X : Finset V ↦ quiverDicutSize X Xᶜ := by
  unfold quiverMac
  apply le_antisymm
  · refine Finset.sup_le fun X _ ↦ ?_
    have heq : quiverDicutSize X (@compl (Finset V)
        (@BooleanAlgebra.toCompl (Finset V)
          (@Finset.booleanAlgebra V _ (Classical.decEq V))) X) =
        quiverDicutSize X Xᶜ := by
      congr 1; ext v; simp
    rw [heq]
    exact Finset.le_sup (f := fun Y : Finset V ↦ quiverDicutSize Y Yᶜ) (mem_univ X)
  · refine Finset.sup_le fun X _ ↦ ?_
    have heq : quiverDicutSize X Xᶜ =
        quiverDicutSize X (@compl (Finset V)
          (@BooleanAlgebra.toCompl (Finset V)
            (@Finset.booleanAlgebra V _ (Classical.decEq V))) X) := by
      congr 1; ext v; simp
    rw [heq]
    exact Finset.le_sup
      (f := fun Y : Finset V ↦ quiverDicutSize Y
        (@compl (Finset V)
          (@BooleanAlgebra.toCompl (Finset V)
            (@Finset.booleanAlgebra V _ (Classical.decEq V))) Y))
      (mem_univ X)

theorem quiverDicutSize_compl_le_quiverMac {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] (X : Finset V) :
    quiverDicutSize X Xᶜ ≤ quiverMac V := by
  rw [quiverMac_eq_sup]
  exact Finset.le_sup (f := fun Y : Finset V ↦ quiverDicutSize Y Yᶜ) (mem_univ X)

theorem quiverMac_le_iff {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {B : ℕ} :
    quiverMac V ≤ B ↔ ∀ X : Finset V, quiverDicutSize X Xᶜ ≤ B := by
  rw [quiverMac_eq_sup]
  exact Finset.sup_le_iff.trans ⟨fun h X ↦ h X (mem_univ X), fun h X _ ↦ h X⟩

/-- Canonical type wrapper equipping `V` with a `Quiver` of prescribed arc multiplicities
`μ : V → V → ℕ`. -/
@[expose] def MultiplicityQuiver {V : Type*} (_μ : V → V → ℕ) : Type _ := V

/-- Inherited `Fintype` instance on `MultiplicityQuiver μ`. -/
instance instFintypeMultiplicityQuiver {V : Type*} [Fintype V] (μ : V → V → ℕ) :
    Fintype (MultiplicityQuiver μ) :=
  ‹Fintype V›

/-- Inherited `DecidableEq` instance on `MultiplicityQuiver μ`. -/
instance instDecidableEqMultiplicityQuiver {V : Type*} [DecidableEq V] (μ : V → V → ℕ) :
    DecidableEq (MultiplicityQuiver μ) :=
  ‹DecidableEq V›

/-- Canonical `Quiver` instance on `MultiplicityQuiver μ` with `Fin (μ u v)` arrows from `u` to
`v`. -/
instance instQuiverMultiplicityQuiver {V : Type*} (μ : V → V → ℕ) :
    Quiver (MultiplicityQuiver μ) where
  Hom u v := Fin (μ u v)

/-- Finite hom-types on `MultiplicityQuiver μ`. -/
instance instFintypeHomMultiplicityQuiver {V : Type*} (μ : V → V → ℕ)
    (u v : MultiplicityQuiver μ) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (Fin (μ u v)))

/-- Extremal integer $h_\mu(m)$ (`main.tex:205, 514`): the maximum integer $k$ such that every
finite acyclic directed multigraph with $m$ arcs has a directed cut of size at least $k$. -/
noncomputable def hMu (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ (n : ℕ) (μ : Fin n → Fin n → ℕ),
    @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ →
      quiverArcCount (MultiplicityQuiver μ) = m → k ≤ quiverMac (MultiplicityQuiver μ)}

lemma hMu_def (m : ℕ) :
    hMu m = sSup {k : ℕ | ∀ (n : ℕ) (μ : Fin n → Fin n → ℕ),
      @TauCeti.Quiver.IsAcyclic (MultiplicityQuiver μ) _ →
        quiverArcCount (MultiplicityQuiver μ) = m → k ≤ quiverMac (MultiplicityQuiver μ)} := by
  rfl

/-- Extremal real $h_\omega(w)$ (`main.tex:205–208, 514`): for $w \ge 1$, the supremum of all reals
$g$ such that every finite acyclic weighted digraph $D \in \mathcal{D}_\omega(w)$ has a directed cut
of weight at least $g$. -/
noncomputable def hOmega (w : ℝ) : ℝ :=
  sSup {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (wt : Fin n → Fin n → ℝ),
    D.IsAcyclic → InWeightClassOmega D wt w → g ≤ mac D wt}

lemma hOmega_def (w : ℝ) :
    hOmega w = sSup {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (wt : Fin n → Fin n → ℝ),
      D.IsAcyclic → InWeightClassOmega D wt w → g ≤ mac D wt} := by rfl

end MultigraphAndAcyclicExtremal

/-! ### Section 5: Maximum Path Order $\nu$, $c_\nu$, and $n_k^\ast$ -/

section BoundedPathOrder
variable {V W : Type*}

/-- Number of vertices $\nu$ in a longest directed path of a digraph `D`
(`main.tex:215, 300, 694, 1171`). -/
noncomputable def maxPathOrder (D : Digraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = k}

lemma maxPathOrder_def (D : Digraph V) :
    maxPathOrder D = sSup {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = k} := by rfl

private lemma bddAbove_pathOrder_set [Finite V] (D : Digraph V) :
    BddAbove {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = k} := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact hP.nodup.length_le_card

theorem length_le_maxPathOrder [Finite V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) : P.length ≤ maxPathOrder D := by
  rw [maxPathOrder_def]
  exact le_csSup (bddAbove_pathOrder_set D) ⟨P, hP, rfl⟩

theorem maxPathOrder_le_card [Fintype V] (D : Digraph V) :
    maxPathOrder D ≤ Fintype.card V := by
  rw [maxPathOrder_def]
  refine csSup_le' ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hP.nodup.length_le_card

theorem maxPathOrder_pos [Finite V] [Nonempty V] (D : Digraph V) :
    1 ≤ maxPathOrder D := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using length_le_maxPathOrder (Digraph.isDirectedPath_singleton D v)

theorem exists_isDirectedPath_length_eq_maxPathOrder [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.length = maxPathOrder D := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let S := {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = k}
  have hne : S.Nonempty := ⟨1, [v], Digraph.isDirectedPath_singleton D v, rfl⟩
  have hmem := Nat.sSup_mem hne (bddAbove_pathOrder_set D)
  simpa [S, maxPathOrder_def] using hmem

private lemma isDirectedPath_map_mapEquiv {X Y : Type*} (H : Digraph X) (f : X ≃ Y)
    {P : List X} (hP : H.IsDirectedPath P) :
    (H.mapEquiv f).IsDirectedPath (P.map f) := by
  refine ⟨fun h ↦ hP.ne_nil (List.map_eq_nil_iff.mp h), hP.nodup.map f.injective, ?_⟩
  rw [List.isChain_map]
  exact hP.isChain.imp fun a b hab ↦ (Digraph.mapEquiv_adj H f (f a) (f b)).mpr (by simpa using hab)

theorem maxPathOrder_mapEquiv (D : Digraph V) (e : V ≃ W) :
    maxPathOrder (D.mapEquiv e) = maxPathOrder D := by
  rw [maxPathOrder_def, maxPathOrder_def]
  congr 1; ext k
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q.map e.symm, ?_, by simp⟩
    have h := isDirectedPath_map_mapEquiv (D.mapEquiv e) e.symm hQ
    have heq : (D.mapEquiv e).mapEquiv e.symm = D := by
      ext a b; simp [Digraph.mapEquiv_adj]
    rwa [heq] at h
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.map e, isDirectedPath_map_mapEquiv D e hP, by simp⟩

/-- Extremal coefficient $c_\nu$ (`main.tex:693–696`): the supremum of $c \ge 0$ such that every
finite weighted acyclic digraph with maximum path order $\nu$ satisfies
$\mathrm{mac}(D) \ge c \cdot w(D)$. -/
noncomputable def cNu (ν : ℕ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
    D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = ν → c * totalWeight D w ≤ mac D w}

lemma cNu_def (ν : ℕ) :
    cNu ν = sSup {c : ℝ | 0 ≤ c ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = ν →
        c * totalWeight D w ≤ mac D w} := by rfl

/-- Step-size function $f_k(q) = \lfloor (2k - 2q^2 - q)/2 \rfloor$ (`main.tex:744`). -/
def fStep (k q : ℕ) : ℕ :=
  (2 * k - (2 * q ^ 2 + q)) / 2

lemma fStep_def (k q : ℕ) : fStep k q = (2 * k - (2 * q ^ 2 + q)) / 2 := by rfl

/-- Block size $n_{k,q} = 2 f_k(q) + q$ (`main.tex:815`). -/
def blockSize (k q : ℕ) : ℕ :=
  2 * fStep k q + q

lemma blockSize_def (k q : ℕ) : blockSize k q = 2 * fStep k q + q := by rfl

/-- Threshold sequence $n_k^\ast = 2k + 2 \sum_{i=1}^{\lfloor \sqrt{k/2} \rfloor} (2 f_k(i) + i)$
(`main.tex:733, 819`). -/
def nStar (k : ℕ) : ℕ :=
  2 * k + 2 * ∑ i ∈ Icc 1 (Nat.sqrt (k / 2)), blockSize k i

lemma nStar_def (k : ℕ) :
    nStar k = 2 * k + 2 * ∑ i ∈ Icc 1 (Nat.sqrt (k / 2)), blockSize k i := by rfl

/-- Constant $k_2 = \frac{1}{8 \cdot 3^{2/3}}$ (`main.tex:953`). -/
noncomputable def kTwo : ℝ :=
  1 / (8 * (3 : ℝ) ^ (2 / 3 : ℝ))

lemma kTwo_def : kTwo = 1 / (8 * (3 : ℝ) ^ (2 / 3 : ℝ)) := by rfl

theorem kTwo_pos : 0 < kTwo := by
  rw [kTwo_def]
  positivity

end BoundedPathOrder

end Papers.arxiv_2304_10202
