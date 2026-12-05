module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.Defs
public import Papers.arxiv_2304_02558.AllCritical

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Shared Edge-Duplication Order for General Critical Edges (`arXiv:2304.02558`, §§3.2 & 4.3)

This module defines the general edge-duplication scheme shared by Section 3.2 (one-to-one matching
with arbitrary critical edges $E_c \subseteq E$) and Section 4.3 (matroid kernel generalization) of
Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*
(`arXiv:2304.02558`).

To avoid duplicating symmetric $U$/$W$ proofs, we define the exact side-swap involution
`MaxCGSMTIInstance.swap` and `GenCopy.swap`, setting
`genKeyW I s t e' := genKeyU I.swap t s e'.swap` so the $W$-side order matches `main.tex:311`.

## Main definitions

- `BipartiteMultigraph.swap`, `MaxCGSMTIInstance.swap`: $U \leftrightarrow W$ duality.
- `GenCopy s t`: the $s + t + 20$ copy labels $a, b_0, b_1, c, x_1, \dots, x_{t+7}, z_1, \dots,
  z_{s+7}, y_0, y_1$.
- `ExtEdgeGen I s t`: valid parallel edge copies in the extended instance $I'$.
- `genTierU`, `genScoreU`, `genTieCopyU`, `genKeyU`, `genKeyW`, `genBetterU`, `genBetterW`:
  strict preference keys and orders on $I'$.
- `bestCopyU`, `bestCopyW`, `bestExtEdgeU`, `bestExtEdgeW`: best valid copy of an edge for its
  $U$- or $W$-endpoint.

## Main results

- `ExtEdgeGen.card_le`: $|E'| \le (s + t + 20) |E|$.
- `genBetterU_z_of_nonCrit`, `genBetterU_z_of_lt`, `genBetterW_z_elim` (and `x`-duals):
  criticality-chain lemmas powering Claims 4 and 7.
- `genBetterU_bestExtEdgeU_of_eq_crit`, `genBetterW_bestExtEdgeW_of_eq_crit`: single-side
  best-copy dominance lemmas powering Claims 5 and 8.
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. Exact $U \leftrightarrow W$ Duality -/

/-- Explicit conditional formula for `MaxCGSMTIInstance.critWeight`. -/
theorem MaxCGSMTIInstance.critWeight_eq_ite {U W E : Type*} (I : MaxCGSMTIInstance U W E) (e : E)
    [Decidable (e ∈ I.critEdge)] [Decidable (I.graph.left e ∈ I.critU)]
    [Decidable (I.graph.right e ∈ I.critW)] :
    I.critWeight e =
      if e ∈ I.critEdge then
        (if I.graph.left e ∈ I.critU then 1 else 0) +
          (if I.graph.right e ∈ I.critW then 1 else 0)
      else 0 := by
  by_cases he : e ∈ I.critEdge
  · simp only [he, ↓reduceIte]
    exact I.critWeight_of_mem_critEdge he
  · simp only [he, ↓reduceIte]
    exact I.critWeight_of_notMem_critEdge he

/-- Swapping the two vertex classes of a bipartite multigraph. -/
@[expose]
def BipartiteMultigraph.swap {U W E : Type*} (G : BipartiteMultigraph U W E) :
    BipartiteMultigraph W U E where
  left := G.right
  right := G.left

/-- Left endpoint in `G.swap` equals right endpoint in `G`. -/
@[simp]
theorem BipartiteMultigraph.swap_left {U W E : Type*} (G : BipartiteMultigraph U W E) (e : E) :
    G.swap.left e = G.right e := by rfl

/-- Right endpoint in `G.swap` equals left endpoint in `G`. -/
@[simp]
theorem BipartiteMultigraph.swap_right {U W E : Type*} (G : BipartiteMultigraph U W E) (e : E) :
    G.swap.right e = G.left e := by rfl

/-- Swapping `U` and `W` in a `MaxCGSMTIInstance` yields a dual instance on `(W, U, E)`. -/
@[expose]
def MaxCGSMTIInstance.swap {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    MaxCGSMTIInstance W U E where
  graph := I.graph.swap
  prefU := I.prefW
  prefW := I.prefU
  prefU_nonneg := I.prefW_nonneg
  prefW_nonneg := I.prefU_nonneg
  unmatchedU := I.unmatchedW
  unmatchedW := I.unmatchedU
  unmatchedU_nonpos := I.unmatchedW_nonpos
  unmatchedW_nonpos := I.unmatchedU_nonpos
  critU := I.critW
  critW := I.critU
  critEdge := I.critEdge
  gammaU := I.gammaW
  deltaU := I.deltaW
  gammaW := I.gammaU
  deltaW := I.deltaU
  gammaU_pos := I.gammaW_pos
  gammaU_lt_deltaU := I.gammaW_lt_deltaW
  gammaW_pos := I.gammaU_pos
  gammaW_lt_deltaW := I.gammaU_lt_deltaU

/-- `BipartiteMultigraph.swap` is an involution. -/
theorem BipartiteMultigraph.swap_swap {U W E : Type*} (G : BipartiteMultigraph U W E) :
    G.swap.swap = G := by rfl

/-- `MaxCGSMTIInstance.swap` is an involution. -/
@[simp]
theorem MaxCGSMTIInstance.swap_swap {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.swap = I := by rfl

/-- Left endpoint in `I.swap` equals right endpoint in `I`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_left {U W E : Type*} (I : MaxCGSMTIInstance U W E) (e : E) :
    I.swap.graph.left e = I.graph.right e := by rfl

/-- Right endpoint in `I.swap` equals left endpoint in `I`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_right {U W E : Type*} (I : MaxCGSMTIInstance U W E) (e : E) :
    I.swap.graph.right e = I.graph.left e := by rfl

/-- `prefU` of `I.swap` is `I.prefW`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_prefU {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.prefU = I.prefW := by rfl

/-- `prefW` of `I.swap` is `I.prefU`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_prefW {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.prefW = I.prefU := by rfl

/-- `gammaU` of `I.swap` is `I.gammaW`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_gammaU {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.gammaU = I.gammaW := by rfl

/-- `deltaU` of `I.swap` is `I.deltaW`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_deltaU {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.deltaU = I.deltaW := by rfl

/-- `gammaW` of `I.swap` is `I.gammaU`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_gammaW {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.gammaW = I.gammaU := by rfl

/-- `deltaW` of `I.swap` is `I.deltaU`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_deltaW {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.deltaW = I.deltaU := by rfl

/-- `critU` of `I.swap` is `I.critW`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_critU {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.critU = I.critW := by rfl

/-- `critW` of `I.swap` is `I.critU`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_critW {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.critW = I.critU := by rfl

/-- `critEdge` of `I.swap` is `I.critEdge`. -/
@[simp]
theorem MaxCGSMTIInstance.swap_critEdge {U W E : Type*} (I : MaxCGSMTIInstance U W E) :
    I.swap.critEdge = I.critEdge := by rfl

/-- `IsEffCritEdge` is preserved by `swap`. -/
theorem MaxCGSMTIInstance.swap_isEffCritEdge_iff {U W E : Type*}
    (I : MaxCGSMTIInstance U W E) (e : E) :
    I.swap.IsEffCritEdge e ↔ I.IsEffCritEdge e := by
  simp only [MaxCGSMTIInstance.isEffCritEdge_iff, swap_critEdge, swap_left, swap_right,
    swap_critU, swap_critW, or_comm]

/-- `critWeight` is invariant under `swap`. -/
theorem MaxCGSMTIInstance.swap_critWeight {U W E : Type*}
    (I : MaxCGSMTIInstance U W E) (e : E) :
    I.swap.critWeight e = I.critWeight e := by
  classical
  simp only [MaxCGSMTIInstance.critWeight_eq_ite, swap_critEdge, swap_left, swap_right,
    swap_critU, swap_critW]
  split_ifs <;> omega

/-! ### 2. General Copy Labels and Extended Edge Type -/

/-- Parallel copy labels in the general extended instance $I'$ (`arXiv:2304.02558`, §§3.2 & 4.3).
0-indexed: `x i` corresponds to $x_{i+1}$ and `z j` to $z_{j+1}$. -/
inductive GenCopy (s t : ℕ) where
  | a
  | b0
  | b1
  | c
  | x (i : Fin (t + 7))
  | z (j : Fin (s + 7))
  | y0
  | y1
  deriving DecidableEq

namespace GenCopy

/-- Exact $U \leftrightarrow W$ duality involution on copy labels (`main.tex:308,311`). -/
@[expose]
def swap {s t : ℕ} : GenCopy s t → GenCopy t s
  | .a => .c
  | .b0 => .b1
  | .b1 => .b0
  | .c => .a
  | .x i => .z i
  | .z j => .x j
  | .y0 => .y1
  | .y1 => .y0

/-- `GenCopy.swap` is an involution. -/
@[simp]
theorem swap_swap {s t : ℕ} (cp : GenCopy s t) : cp.swap.swap = cp := by
  cases cp <;> rfl

/-- `swap` maps `.a` to `.c`. -/
@[simp] theorem swap_a {s t : ℕ} : (GenCopy.a : GenCopy s t).swap = .c := by rfl
/-- `swap` maps `.b0` to `.b1`. -/
@[simp] theorem swap_b0 {s t : ℕ} : (GenCopy.b0 : GenCopy s t).swap = .b1 := by rfl
/-- `swap` maps `.b1` to `.b0`. -/
@[simp] theorem swap_b1 {s t : ℕ} : (GenCopy.b1 : GenCopy s t).swap = .b0 := by rfl
/-- `swap` maps `.c` to `.a`. -/
@[simp] theorem swap_c {s t : ℕ} : (GenCopy.c : GenCopy s t).swap = .a := by rfl
/-- `swap` maps `.x i` to `.z i`. -/
@[simp] theorem swap_x {s t : ℕ} (i : Fin (t + 7)) :
    (GenCopy.x i : GenCopy s t).swap = .z i := by rfl
/-- `swap` maps `.z j` to `.x j`. -/
@[simp] theorem swap_z {s t : ℕ} (j : Fin (s + 7)) :
    (GenCopy.z j : GenCopy s t).swap = .x j := by rfl
/-- `swap` maps `.y0` to `.y1`. -/
@[simp] theorem swap_y0 {s t : ℕ} : (GenCopy.y0 : GenCopy s t).swap = .y1 := by rfl
/-- `swap` maps `.y1` to `.y0`. -/
@[simp] theorem swap_y1 {s t : ℕ} : (GenCopy.y1 : GenCopy s t).swap = .y0 := by rfl

/-- Injectivity of `GenCopy.swap`. -/
theorem swap_injective {s t : ℕ} : Function.Injective (GenCopy.swap (s := s) (t := t)) :=
  Function.LeftInverse.injective swap_swap

/-- Equivalence identifying `GenCopy s t` with a finite sum of `Fin` types. -/
def equivSum (s t : ℕ) :
    GenCopy s t ≃ (Fin 6 ⊕ Fin (t + 7)) ⊕ Fin (s + 7) where
  toFun
    | .a => Sum.inl (Sum.inl 0)
    | .b0 => Sum.inl (Sum.inl 1)
    | .b1 => Sum.inl (Sum.inl 2)
    | .c => Sum.inl (Sum.inl 3)
    | .y0 => Sum.inl (Sum.inl 4)
    | .y1 => Sum.inl (Sum.inl 5)
    | .x i => Sum.inl (Sum.inr i)
    | .z j => Sum.inr j
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .a
    | Sum.inl (Sum.inl ⟨1, _⟩) => .b0
    | Sum.inl (Sum.inl ⟨2, _⟩) => .b1
    | Sum.inl (Sum.inl ⟨3, _⟩) => .c
    | Sum.inl (Sum.inl ⟨4, _⟩) => .y0
    | Sum.inl (Sum.inl ⟨5, _⟩) => .y1
    | Sum.inl (Sum.inr i) => .x i
    | Sum.inr j => .z j
  left_inv cp := by cases cp <;> rfl
  right_inv x := by
    rcases x with (⟨k, hk⟩ | i) | j
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
    · rfl
    · rfl

instance instFintype (s t : ℕ) : Fintype (GenCopy s t) :=
  Fintype.ofEquiv _ (equivSum s t).symm

/-- Number of general copy types is $s + t + 20$. -/
theorem card_eq (s t : ℕ) : Fintype.card (GenCopy s t) = s + t + 20 := by
  rw [Fintype.card_congr (equivSum s t)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Validity predicate determining which copies of edge `e` exist in $I'$ (`main.tex:298-303`). -/
@[expose]
def valid {U W E : Type*} (I : MaxCGSMTIInstance U W E) (e : E) {s t : ℕ} :
    GenCopy s t → Prop
  | .a | .b0 | .b1 | .c => True
  | .x _ => e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW
  | .z _ => e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU
  | .y0 | .y1 => e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU ∧ I.graph.right e ∈ I.critW

/-- Validity is invariant under `(I, cp) ↦ (I.swap, cp.swap)`. -/
theorem valid_swap_iff {U W E : Type*} (I : MaxCGSMTIInstance U W E) (e : E)
    {s t : ℕ} (cp : GenCopy s t) :
    cp.swap.valid I.swap e ↔ cp.valid I e := by
  cases cp with
  | a | b0 | b1 | c | x _ | z _ => simp [swap, valid]
  | y0 | y1 =>
    simp only [swap, valid, MaxCGSMTIInstance.swap_critEdge, MaxCGSMTIInstance.swap_left,
      MaxCGSMTIInstance.swap_right, MaxCGSMTIInstance.swap_critU, MaxCGSMTIInstance.swap_critW]
    tauto

/-- If `e` is not effectively critical, its valid copies are restricted to `{a, b0, b1, c}`. -/
theorem not_effCrit_copy_cases {U W E : Type*} {I : MaxCGSMTIInstance U W E} {e : E}
    {s t : ℕ} {cp : GenCopy s t} (hval : cp.valid I e) (hne : ¬ I.IsEffCritEdge e) :
    cp = .a ∨ cp = .b0 ∨ cp = .b1 ∨ cp = .c := by
  rw [MaxCGSMTIInstance.isEffCritEdge_iff] at hne
  cases cp with
  | a => exact Or.inl rfl
  | b0 => exact Or.inr (Or.inl rfl)
  | b1 => exact Or.inr (Or.inr (Or.inl rfl))
  | c => exact Or.inr (Or.inr (Or.inr rfl))
  | x _ => exact absurd ⟨hval.1, Or.inr hval.2⟩ hne
  | z _ => exact absurd ⟨hval.1, Or.inl hval.2⟩ hne
  | y0 | y1 => exact absurd ⟨hval.1, Or.inl hval.2.1⟩ hne

/-- Parallel edges with equal `critWeight` have identical valid `GenCopy` labels. -/
theorem valid_of_parallel_eq_crit {U W E : Type*} {I : MaxCGSMTIInstance U W E}
    {e f : E} {s t : ℕ} (cp : GenCopy s t)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right f = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f) (hval : cp.valid I f) :
    cp.valid I e := by
  classical
  simp only [MaxCGSMTIInstance.critWeight_eq_ite, hfl, hgr] at hcrit
  cases cp with
  | a | b0 | b1 | c => trivial
  | x _ =>
    simp only [GenCopy.valid, hgr] at hval ⊢
    refine ⟨?_, hval.2⟩
    by_contra he
    simp only [he, hval.1, hval.2, ↓reduceIte] at hcrit
    split_ifs at hcrit
  | z _ =>
    simp only [GenCopy.valid, hfl] at hval ⊢
    refine ⟨?_, hval.2⟩
    by_contra he
    simp only [he, hval.1, hval.2, ↓reduceIte] at hcrit
    split_ifs at hcrit; omega
  | y0 | y1 =>
    simp only [GenCopy.valid, hfl, hgr] at hval ⊢
    refine ⟨?_, hval.2.1, hval.2.2⟩
    by_contra he
    simp only [he, hval.1, hval.2.1, hval.2.2, ↓reduceIte] at hcrit
    omega

end GenCopy

/-- An edge of the general extended instance $I'$ with parameters `(s, t)`: a valid pair
`(edge, copy)`. -/
@[ext]
structure ExtEdgeGen {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) where
  /-- Original edge in `E`. -/
  edge : E
  /-- Copy label in `GenCopy s t`. -/
  copy : GenCopy s t
  /-- Validity proof for this copy on `edge`. -/
  valid : copy.valid I edge

namespace ExtEdgeGen

variable {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ}

instance instDecidableEq [DecidableEq E] : DecidableEq (ExtEdgeGen I s t) :=
  fun e₁ e₂ ↦
    if h₁ : e₁.edge = e₂.edge then
      if h₂ : e₁.copy = e₂.copy then isTrue (ExtEdgeGen.ext h₁ h₂)
      else isFalse (fun h ↦ h₂ (congrArg ExtEdgeGen.copy h))
    else isFalse (fun h ↦ h₁ (congrArg ExtEdgeGen.edge h))

/-- Equivalence of `ExtEdgeGen I s t` with a subtype of `E × GenCopy s t`. -/
def equivSubtype (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    ExtEdgeGen I s t ≃ { p : E × GenCopy s t // p.2.valid I p.1 } where
  toFun x := ⟨(x.edge, x.copy), x.valid⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype [Fintype E] : Fintype (ExtEdgeGen I s t) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype I s t).symm

/-- Size bound $|E'| \le (s + t + 20) |E|$ (`arXiv:2304.02558`, §§3.2 & 4.3). -/
theorem card_le [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    Fintype.card (ExtEdgeGen I s t) ≤ (s + t + 20) * Fintype.card E := by
  classical
  rw [Fintype.card_congr (equivSubtype I s t)]
  calc
    Fintype.card { p : E × GenCopy s t // p.2.valid I p.1 }
        ≤ Fintype.card (E × GenCopy s t) := Fintype.card_subtype_le _
    _ = Fintype.card E * Fintype.card (GenCopy s t) := Fintype.card_prod _ _
    _ = (s + t + 20) * Fintype.card E := by rw [GenCopy.card_eq, mul_comm]

/-- $U \leftrightarrow W$ duality map on extended edges. -/
@[expose]
def swap (e' : ExtEdgeGen I s t) : ExtEdgeGen I.swap t s where
  edge := e'.edge
  copy := e'.copy.swap
  valid := (GenCopy.valid_swap_iff I e'.edge e'.copy).mpr e'.valid

/-- `ExtEdgeGen.swap` is an involution. -/
@[simp]
theorem swap_swap (e' : ExtEdgeGen I s t) : e'.swap.swap = e' := by
  ext <;> simp [swap]

/-- `swap` preserves the underlying edge. -/
@[simp]
theorem swap_edge (e' : ExtEdgeGen I s t) : e'.swap.edge = e'.edge := by rfl

/-- `swap` applies `GenCopy.swap` to the copy label. -/
@[simp]
theorem swap_copy (e' : ExtEdgeGen I s t) : e'.swap.copy = e'.copy.swap := by rfl

/-- The underlying bipartite multigraph of the general extended instance $I'$. -/
def graph (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    BipartiteMultigraph U W (ExtEdgeGen I s t) where
  left e' := I.graph.left e'.edge
  right e' := I.graph.right e'.edge

/-- Left endpoint in `ExtEdgeGen.graph`. -/
@[simp]
theorem graph_left (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e' : ExtEdgeGen I s t) :
    (graph I s t).left e' = I.graph.left e'.edge := by rfl

/-- Right endpoint in `ExtEdgeGen.graph`. -/
@[simp]
theorem graph_right (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e' : ExtEdgeGen I s t) :
    (graph I s t).right e' = I.graph.right e'.edge := by rfl

end ExtEdgeGen

/-! ### 3. General Strict Preference Keys (`main.tex:308,311,318`) -/

/-- Major $U$-side tier for each copy in `GenCopy s t` (smaller is strictly preferred). -/
@[expose]
def genTierU (s t : ℕ) : GenCopy s t → ℕ
  | .x i =>
    if i.1 ≤ 2 then 0
    else if i.1 ≤ t + 3 then i.1 - 2
    else if i.1 ≤ t + 5 then t + s + 4
    else t + s + 6
  | .z j =>
    if j.1 = 0 then t + s + 5
    else if j.1 ≤ 2 then t + s + 4
    else if j.1 ≤ s + 3 then t + 3 + (s + 3 - j.1)
    else t + 2
  | .y0 | .y1 => t + 2
  | .a | .b0 | .b1 => t + s + 4
  | .c => t + s + 7

/-- `genTierU` on `.a`. -/
@[simp] theorem genTierU_a (s t : ℕ) : genTierU s t .a = t + s + 4 := by rfl
/-- `genTierU` on `.b0`. -/
@[simp] theorem genTierU_b0 (s t : ℕ) : genTierU s t .b0 = t + s + 4 := by rfl
/-- `genTierU` on `.b1`. -/
@[simp] theorem genTierU_b1 (s t : ℕ) : genTierU s t .b1 = t + s + 4 := by rfl
/-- `genTierU` on `.c`. -/
@[simp] theorem genTierU_c (s t : ℕ) : genTierU s t .c = t + s + 7 := by rfl
/-- `genTierU` on `.y0`. -/
@[simp] theorem genTierU_y0 (s t : ℕ) : genTierU s t .y0 = t + 2 := by rfl
/-- `genTierU` on `.y1`. -/
@[simp] theorem genTierU_y1 (s t : ℕ) : genTierU s t .y1 = t + 2 := by rfl

/-- Piecewise formula for `genTierU` on `.x i`. -/
theorem genTierU_x (s t : ℕ) (i : Fin (t + 7)) :
    genTierU s t (.x i) =
      if i.1 ≤ 2 then 0 else if i.1 ≤ t + 3 then i.1 - 2
      else if i.1 ≤ t + 5 then t + s + 4 else t + s + 6 := by rfl

/-- Piecewise formula for `genTierU` on `.z j`. -/
theorem genTierU_z (s t : ℕ) (j : Fin (s + 7)) :
    genTierU s t (.z j) =
      if j.1 = 0 then t + s + 5 else if j.1 ≤ 2 then t + s + 4
      else if j.1 ≤ s + 3 then t + 3 + (s + 3 - j.1) else t + 2 := by rfl

/-- Real $U$-side score for edge `e` and copy `cp` (larger is strictly preferred within tier). -/
@[expose]
def genScoreU {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    GenCopy s t → ℝ
  | .x i =>
    if i.1 = 0 then I.prefU e
    else if i.1 = 1 then I.prefU e - I.gammaU e
    else if i.1 = 2 then I.prefU e - I.deltaU e
    else if i.1 ≤ t + 3 then I.prefU e
    else if i.1 = t + 4 then I.prefU e - I.gammaU e
    else if i.1 = t + 5 then I.prefU e - I.deltaU e
    else I.prefU e
  | .z j =>
    if j.1 = 0 then I.prefU e
    else if j.1 = 1 then I.prefU e - I.deltaU e
    else if j.1 = 2 then I.prefU e - I.gammaU e
    else if j.1 ≤ s + 3 then I.prefU e
    else if j.1 = s + 4 then I.prefU e - I.deltaU e
    else if j.1 = s + 5 then I.prefU e - I.gammaU e
    else I.prefU e
  | .y0 => I.prefU e - I.gammaU e
  | .y1 => I.prefU e - I.deltaU e
  | .a => I.prefU e
  | .b0 => I.prefU e - I.gammaU e
  | .b1 => I.prefU e - I.deltaU e
  | .c => I.prefU e

/-- `genScoreU` on `.a`. -/
@[simp] theorem genScoreU_a {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .a = I.prefU e := by rfl
/-- `genScoreU` on `.b0`. -/
@[simp] theorem genScoreU_b0 {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .b0 = I.prefU e - I.gammaU e := by rfl
/-- `genScoreU` on `.b1`. -/
@[simp] theorem genScoreU_b1 {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .b1 = I.prefU e - I.deltaU e := by rfl
/-- `genScoreU` on `.c`. -/
@[simp] theorem genScoreU_c {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .c = I.prefU e := by rfl
/-- `genScoreU` on `.y0`. -/
@[simp] theorem genScoreU_y0 {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .y0 = I.prefU e - I.gammaU e := by rfl
/-- `genScoreU` on `.y1`. -/
@[simp] theorem genScoreU_y1 {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e .y1 = I.prefU e - I.deltaU e := by rfl

/-- Within-tier copy tie-break rank on the $U$-side (smaller is strictly preferred at equal
`(tier, score)`), matching `main.tex:316,318`. -/
@[expose]
def genTieCopyU (s t : ℕ) : GenCopy s t → ℕ
  | .x i =>
    if i.1 = 0 then 2
    else if i.1 = 1 then 1
    else if i.1 = 2 then 0
    else if i.1 ≤ t + 3 then 0
    else if i.1 = t + 4 then 5
    else if i.1 = t + 5 then 2
    else 0
  | .z j =>
    if j.1 = 0 then 0
    else if j.1 = 1 then 1
    else if j.1 = 2 then 4
    else if j.1 ≤ s + 3 then 0
    else if j.1 = s + 4 then 1
    else if j.1 = s + 5 then 3
    else 4
  | .y0 => 2
  | .y1 => 0
  | .a => 6
  | .b0 => 3
  | .b1 => 0
  | .c => 0

/-- `genTieCopyU` on `.a`. -/
@[simp] theorem genTieCopyU_a (s t : ℕ) : genTieCopyU s t .a = 6 := by rfl
/-- `genTieCopyU` on `.b0`. -/
@[simp] theorem genTieCopyU_b0 (s t : ℕ) : genTieCopyU s t .b0 = 3 := by rfl
/-- `genTieCopyU` on `.b1`. -/
@[simp] theorem genTieCopyU_b1 (s t : ℕ) : genTieCopyU s t .b1 = 0 := by rfl
/-- `genTieCopyU` on `.c`. -/
@[simp] theorem genTieCopyU_c (s t : ℕ) : genTieCopyU s t .c = 0 := by rfl
/-- `genTieCopyU` on `.y0`. -/
@[simp] theorem genTieCopyU_y0 (s t : ℕ) : genTieCopyU s t .y0 = 2 := by rfl
/-- `genTieCopyU` on `.y1`. -/
@[simp] theorem genTieCopyU_y1 (s t : ℕ) : genTieCopyU s t .y1 = 0 := by rfl

/-- Explicit left inverse of `cp ↦ (genTierU s t cp, genTieCopyU s t cp)` for fast injectivity. -/
private def genCopyInv (s t : ℕ) (tier tie : ℕ) : Option (GenCopy s t) :=
  if tier = 0 then
    if tie = 2 then some (.x ⟨0, by omega⟩)
    else if tie = 1 then some (.x ⟨1, by omega⟩)
    else if tie = 0 then some (.x ⟨2, by omega⟩)
    else none
  else if h1 : tier ≤ t + 1 then
    some (.x ⟨tier + 2, by omega⟩)
  else if tier = t + 2 then
    if tie = 0 then some .y1
    else if tie = 1 then some (.z ⟨s + 4, by omega⟩)
    else if tie = 2 then some .y0
    else if tie = 3 then some (.z ⟨s + 5, by omega⟩)
    else if tie = 4 then some (.z ⟨s + 6, by omega⟩)
    else none
  else if h2 : tier ≤ t + s + 3 then
    some (.z ⟨t + s + 6 - tier, by omega⟩)
  else if tier = t + s + 4 then
    if tie = 0 then some .b1
    else if tie = 1 then some (.z ⟨1, by omega⟩)
    else if tie = 2 then some (.x ⟨t + 5, by omega⟩)
    else if tie = 3 then some .b0
    else if tie = 4 then some (.z ⟨2, by omega⟩)
    else if tie = 5 then some (.x ⟨t + 4, by omega⟩)
    else if tie = 6 then some .a
    else none
  else if tier = t + s + 5 then some (.z ⟨0, by omega⟩)
  else if tier = t + s + 6 then some (.x ⟨t + 6, by omega⟩)
  else if tier = t + s + 7 then some .c
  else none

private theorem genCopyInv_tier_x (s t r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ t + 1) :
    genCopyInv s t r 0 = some (.x ⟨r + 2, by omega⟩) := by
  unfold genCopyInv
  simp only [show ¬ (r = 0) by omega, h2, ↓reduceIte, ↓reduceDIte]

private theorem genCopyInv_tier_t2 (s t tie : ℕ) :
    genCopyInv s t (t + 2) tie =
      if tie = 0 then some .y1
      else if tie = 1 then some (.z ⟨s + 4, by omega⟩)
      else if tie = 2 then some .y0
      else if tie = 3 then some (.z ⟨s + 5, by omega⟩)
      else if tie = 4 then some (.z ⟨s + 6, by omega⟩)
      else none := by
  unfold genCopyInv
  simp only [show ¬ (t + 2 = 0) by omega, show ¬ (t + 2 ≤ t + 1) by omega, ↓reduceIte, ↓reduceDIte]

private theorem genCopyInv_tier_z (s t r : ℕ) (h1 : t + 3 ≤ r) (h2 : r ≤ t + s + 3) :
    genCopyInv s t r 0 = some (.z ⟨t + s + 6 - r, by omega⟩) := by
  unfold genCopyInv
  simp only [show ¬ (r = 0) by omega, show ¬ (r ≤ t + 1) by omega, show ¬ (r = t + 2) by omega,
    h2, ↓reduceIte, ↓reduceDIte]

private theorem genCopyInv_tier_ts4 (s t tie : ℕ) :
    genCopyInv s t (t + s + 4) tie =
      if tie = 0 then some .b1
      else if tie = 1 then some (.z ⟨1, by omega⟩)
      else if tie = 2 then some (.x ⟨t + 5, by omega⟩)
      else if tie = 3 then some .b0
      else if tie = 4 then some (.z ⟨2, by omega⟩)
      else if tie = 5 then some (.x ⟨t + 4, by omega⟩)
      else if tie = 6 then some .a
      else none := by
  unfold genCopyInv
  simp only [show ¬ (t + s + 4 = 0) by omega, show ¬ (t + s + 4 ≤ t + 1) by omega,
    show ¬ (t + s + 4 = t + 2) by omega, show ¬ (t + s + 4 ≤ t + s + 3) by omega,
    ↓reduceIte, ↓reduceDIte]

private theorem genCopyInv_left_inv (s t : ℕ) (cp : GenCopy s t) :
    genCopyInv s t (genTierU s t cp) (genTieCopyU s t cp) = some cp := by
  cases cp with
  | a => simp [genTierU, genTieCopyU, genCopyInv_tier_ts4]
  | b0 => simp [genTierU, genTieCopyU, genCopyInv_tier_ts4]
  | b1 => simp [genTierU, genTieCopyU, genCopyInv_tier_ts4]
  | y0 => simp [genTierU, genTieCopyU, genCopyInv_tier_t2]
  | y1 => simp [genTierU, genTieCopyU, genCopyInv_tier_t2]
  | c =>
    simp only [genTierU, genCopyInv,
      show ¬ (t + s + 7 = 0) by omega, show ¬ (t + s + 7 ≤ t + 1) by omega,
      show ¬ (t + s + 7 = t + 2) by omega, show ¬ (t + s + 7 ≤ t + s + 3) by omega,
      show ¬ (t + s + 7 = t + s + 4) by omega, show ¬ (t + s + 7 = t + s + 5) by omega,
      show ¬ (t + s + 7 = t + s + 6) by omega, ↓reduceIte, ↓reduceDIte]
  | x i =>
    rcases i with ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; simp [genTierU, genTieCopyU, genCopyInv]
    · by_cases h1 : k = 1
      · subst h1; simp [genTierU, genTieCopyU, genCopyInv]
      · by_cases h2 : k = 2
        · subst h2; simp [genTierU, genTieCopyU, genCopyInv]
        · by_cases h3 : k ≤ t + 3
          · have ht : genTierU s t (.x ⟨k, hk⟩) = k - 2 := by
              simp only [genTierU, show ¬ (k ≤ 2) by omega, h3, ↓reduceIte]
            have hc : genTieCopyU s t (.x ⟨k, hk⟩) = 0 := by
              simp only [genTieCopyU, h0, h1, h2, h3, ↓reduceIte]
            rw [ht, hc, genCopyInv_tier_x s t (k - 2) (by omega) (by omega)]
            congr 2; ext; dsimp only; omega
          · by_cases h4 : k = t + 4
            · subst h4
              have ht : genTierU s t (.x ⟨t + 4, hk⟩) = t + s + 4 := by
                simp only [genTierU, show ¬ (t + 4 ≤ 2) by omega, show ¬ (t + 4 ≤ t + 3) by omega,
                  show t + 4 ≤ t + 5 by omega, ↓reduceIte]
              have hc : genTieCopyU s t (.x ⟨t + 4, hk⟩) = 5 := by
                simp only [genTieCopyU, show ¬ (t + 4 = 0) by omega, show ¬ (t + 4 = 1) by omega,
                  show ¬ (t + 4 = 2) by omega, show ¬ (t + 4 ≤ t + 3) by omega, ↓reduceIte]
              rw [ht, hc, genCopyInv_tier_ts4]; rfl
            · by_cases h5 : k = t + 5
              · subst h5
                have ht : genTierU s t (.x ⟨t + 5, hk⟩) = t + s + 4 := by
                  simp only [genTierU, show ¬ (t + 5 ≤ 2) by omega,
                    show ¬ (t + 5 ≤ t + 3) by omega, show t + 5 ≤ t + 5 by omega, ↓reduceIte]
                have hc : genTieCopyU s t (.x ⟨t + 5, hk⟩) = 2 := by
                  simp only [genTieCopyU, show ¬ (t + 5 = 0) by omega, show ¬ (t + 5 = 1) by omega,
                    show ¬ (t + 5 = 2) by omega, show ¬ (t + 5 ≤ t + 3) by omega,
                    show ¬ (t + 5 = t + 4) by omega, ↓reduceIte]
                rw [ht, hc, genCopyInv_tier_ts4]; rfl
              · have h6 : k = t + 6 := by omega
                subst h6
                have ht : genTierU s t (.x ⟨t + 6, hk⟩) = t + s + 6 := by
                  simp only [genTierU, show ¬ (t + 6 ≤ 2) by omega,
                    show ¬ (t + 6 ≤ t + 3) by omega, show ¬ (t + 6 ≤ t + 5) by omega, ↓reduceIte]
                rw [ht]
                simp only [genCopyInv, show ¬ (t + s + 6 = 0) by omega,
                  show ¬ (t + s + 6 ≤ t + 1) by omega, show ¬ (t + s + 6 = t + 2) by omega,
                  show ¬ (t + s + 6 ≤ t + s + 3) by omega, show ¬ (t + s + 6 = t + s + 4) by omega,
                  show ¬ (t + s + 6 = t + s + 5) by omega, ↓reduceIte, ↓reduceDIte]
  | z j =>
    rcases j with ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0
      have ht : genTierU s t (.z ⟨0, hk⟩) = t + s + 5 := by simp [genTierU]
      rw [ht]
      simp only [genCopyInv, show ¬ (t + s + 5 = 0) by omega,
        show ¬ (t + s + 5 ≤ t + 1) by omega, show ¬ (t + s + 5 = t + 2) by omega,
        show ¬ (t + s + 5 ≤ t + s + 3) by omega, show ¬ (t + s + 5 = t + s + 4) by omega,
        ↓reduceIte, ↓reduceDIte]
    · by_cases h1 : k = 1
      · subst h1
        have ht : genTierU s t (.z ⟨1, hk⟩) = t + s + 4 := by simp [genTierU]
        have hc : genTieCopyU s t (.z ⟨1, hk⟩) = 1 := by simp [genTieCopyU]
        rw [ht, hc, genCopyInv_tier_ts4]; rfl
      · by_cases h2 : k = 2
        · subst h2
          have ht : genTierU s t (.z ⟨2, hk⟩) = t + s + 4 := by simp [genTierU]
          have hc : genTieCopyU s t (.z ⟨2, hk⟩) = 4 := by simp [genTieCopyU]
          rw [ht, hc, genCopyInv_tier_ts4]; rfl
        · by_cases h3 : k ≤ s + 3
          · have ht : genTierU s t (.z ⟨k, hk⟩) = t + 3 + (s + 3 - k) := by
              simp only [genTierU, h0, show ¬ (k ≤ 2) by omega, h3, ↓reduceIte]
            have hc : genTieCopyU s t (.z ⟨k, hk⟩) = 0 := by
              simp only [genTieCopyU, h0, h1, h2, h3, ↓reduceIte]
            rw [ht, hc, genCopyInv_tier_z s t (t + 3 + (s + 3 - k)) (by omega) (by omega)]
            congr 2; ext; dsimp only; omega
          · by_cases h4 : k = s + 4
            · subst h4
              have ht : genTierU s t (.z ⟨s + 4, hk⟩) = t + 2 := by
                simp only [genTierU, show ¬ (s + 4 = 0) by omega, show ¬ (s + 4 ≤ 2) by omega,
                  show ¬ (s + 4 ≤ s + 3) by omega, ↓reduceIte]
              have hc : genTieCopyU s t (.z ⟨s + 4, hk⟩) = 1 := by
                simp only [genTieCopyU, show ¬ (s + 4 = 0) by omega, show ¬ (s + 4 = 1) by omega,
                  show ¬ (s + 4 = 2) by omega, show ¬ (s + 4 ≤ s + 3) by omega, ↓reduceIte]
              rw [ht, hc, genCopyInv_tier_t2]; rfl
            · by_cases h5 : k = s + 5
              · subst h5
                have ht : genTierU s t (.z ⟨s + 5, hk⟩) = t + 2 := by
                  simp only [genTierU, show ¬ (s + 5 = 0) by omega, show ¬ (s + 5 ≤ 2) by omega,
                    show ¬ (s + 5 ≤ s + 3) by omega, ↓reduceIte]
                have hc : genTieCopyU s t (.z ⟨s + 5, hk⟩) = 3 := by
                  simp only [genTieCopyU, show ¬ (s + 5 = 0) by omega, show ¬ (s + 5 = 1) by omega,
                    show ¬ (s + 5 = 2) by omega, show ¬ (s + 5 ≤ s + 3) by omega,
                    show ¬ (s + 5 = s + 4) by omega, ↓reduceIte]
                rw [ht, hc, genCopyInv_tier_t2]; rfl
              · have h6 : k = s + 6 := by omega
                subst h6
                have ht : genTierU s t (.z ⟨s + 6, hk⟩) = t + 2 := by
                  simp only [genTierU, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 ≤ 2) by omega,
                    show ¬ (s + 6 ≤ s + 3) by omega, ↓reduceIte]
                have hc : genTieCopyU s t (.z ⟨s + 6, hk⟩) = 4 := by
                  simp only [genTieCopyU, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 = 1) by omega,
                    show ¬ (s + 6 = 2) by omega, show ¬ (s + 6 ≤ s + 3) by omega,
                    show ¬ (s + 6 = s + 4) by omega, show ¬ (s + 6 = s + 5) by omega, ↓reduceIte]
                rw [ht, hc, genCopyInv_tier_t2]; rfl

/-- Exact $U$-side lexicographic preference key implementing `main.tex:308,318`. -/
noncomputable def genKeyU {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : LexKey :=
  ⟨genTierU s t e'.copy, genScoreU I s t e'.edge e'.copy, genTieCopyU s t e'.copy,
    (Fintype.equivFin E e'.edge).1⟩

/-- Exact $W$-side lexicographic preference key, defined as the `swap` dual of `genKeyU`, matching
`main.tex:311` identically. -/
@[expose]
noncomputable def genKeyW {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : LexKey :=
  genKeyU I.swap t s e'.swap

/-- Characterization of `genKeyW` via `genKeyU` on `I.swap`. -/
theorem genKeyW_eq {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : genKeyW I s t e' = genKeyU I.swap t s e'.swap := by rfl

/-- Projection of `genKeyU` to `tier`. -/
@[simp]
theorem genKeyU_tier {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyU I s t e').tier = genTierU s t e'.copy := by rfl

/-- Projection of `genKeyU` to `score`. -/
@[simp]
theorem genKeyU_score {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyU I s t e').score = genScoreU I s t e'.edge e'.copy := by rfl

/-- Projection of `genKeyU` to `tieCopy`. -/
@[simp]
theorem genKeyU_tieCopy {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyU I s t e').tieCopy = genTieCopyU s t e'.copy := by rfl

/-- Projection of `genKeyU` to `tieEdge`. -/
@[simp]
theorem genKeyU_tieEdge {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyU I s t e').tieEdge = (Fintype.equivFin E e'.edge).1 := by rfl

/-- Strict preference relation on `ExtEdgeGen I s t` for $U$-vertices. -/
@[expose]
def genBetterU {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e₁ e₂ : ExtEdgeGen I s t) : Prop :=
  (genKeyU I s t e₁).better (genKeyU I s t e₂)

/-- Strict preference relation on `ExtEdgeGen I s t` for $W$-vertices. -/
@[expose]
def genBetterW {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e₁ e₂ : ExtEdgeGen I s t) : Prop :=
  (genKeyW I s t e₁).better (genKeyW I s t e₂)

/-- Duality between `genBetterW` and `genBetterU` under `swap`. -/
theorem genBetterW_iff_swap {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e₁ e₂ : ExtEdgeGen I s t) :
    genBetterW I s t e₁ e₂ ↔ genBetterU I.swap t s e₁.swap e₂.swap := by rfl

/-- Dual direction: `genBetterU` equals `genBetterW` on `swap`. -/
theorem genBetterU_iff_swap {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e₁ e₂ : ExtEdgeGen I s t) :
    genBetterU I s t e₁ e₂ ↔ genBetterW I.swap t s e₁.swap e₂.swap := by
  simp only [genBetterU, genBetterW, genKeyW, ExtEdgeGen.swap_swap]
  rfl

/-- `genKeyU` is injective on `ExtEdgeGen I s t`. -/
theorem genKeyU_injective {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    Function.Injective (genKeyU I s t) := by
  intro e₁ e₂ h
  have ht : genTierU s t e₁.copy = genTierU s t e₂.copy := congrArg LexKey.tier h
  have hc : genTieCopyU s t e₁.copy = genTieCopyU s t e₂.copy := congrArg LexKey.tieCopy h
  have he : (Fintype.equivFin E e₁.edge).1 = (Fintype.equivFin E e₂.edge).1 :=
    congrArg LexKey.tieEdge h
  have hcopy : e₁.copy = e₂.copy := Option.some.inj (by
    rw [← genCopyInv_left_inv s t e₁.copy, ← genCopyInv_left_inv s t e₂.copy, ht, hc])
  exact ExtEdgeGen.ext ((Fintype.equivFin E).injective (Fin.ext he)) hcopy

/-- `genKeyW` is injective on `ExtEdgeGen I s t`. -/
theorem genKeyW_injective {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    Function.Injective (genKeyW I s t) := by
  intro e₁ e₂ h
  have hs := genKeyU_injective I.swap t s h
  exact ExtEdgeGen.ext
    (congrArg (fun x : ExtEdgeGen I.swap t s ↦ x.edge) hs)
    (GenCopy.swap_injective (congrArg (fun x : ExtEdgeGen I.swap t s ↦ x.copy) hs))

/-- Irreflexivity of `genBetterU`. -/
theorem genBetterU_irrefl {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : ¬ genBetterU I s t e' e' :=
  LexKey.better_irrefl _

/-- Transitivity of `genBetterU`. -/
theorem genBetterU_trans {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ e₃ : ExtEdgeGen I s t}
    (h₁₂ : genBetterU I s t e₁ e₂) (h₂₃ : genBetterU I s t e₂ e₃) :
    genBetterU I s t e₁ e₃ :=
  LexKey.better_trans h₁₂ h₂₃

/-- Totality of `genBetterU` on distinct extended edges. -/
theorem genBetterU_total {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ : ExtEdgeGen I s t} (hne : e₁ ≠ e₂) :
    genBetterU I s t e₁ e₂ ∨ genBetterU I s t e₂ e₁ :=
  LexKey.better_total (fun h ↦ hne (genKeyU_injective I s t h))

/-- Asymmetry of `genBetterU`. -/
theorem genBetterU_asymm {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ : ExtEdgeGen I s t} (h : genBetterU I s t e₁ e₂) : ¬ genBetterU I s t e₂ e₁ :=
  fun h' ↦ genBetterU_irrefl I s t e₁ (genBetterU_trans h h')

/-- Irreflexivity of `genBetterW`. -/
theorem genBetterW_irrefl {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : ¬ genBetterW I s t e' e' :=
  genBetterU_irrefl I.swap t s e'.swap

/-- Transitivity of `genBetterW`. -/
theorem genBetterW_trans {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ e₃ : ExtEdgeGen I s t}
    (h₁₂ : genBetterW I s t e₁ e₂) (h₂₃ : genBetterW I s t e₂ e₃) :
    genBetterW I s t e₁ e₃ :=
  genBetterU_trans h₁₂ h₂₃

/-- Totality of `genBetterW` on distinct extended edges. -/
theorem genBetterW_total {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ : ExtEdgeGen I s t} (hne : e₁ ≠ e₂) :
    genBetterW I s t e₁ e₂ ∨ genBetterW I s t e₂ e₁ :=
  LexKey.better_total (fun h ↦ hne (genKeyW_injective I s t h))

/-- Asymmetry of `genBetterW`. -/
theorem genBetterW_asymm {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {e₁ e₂ : ExtEdgeGen I s t} (h : genBetterW I s t e₁ e₂) : ¬ genBetterW I s t e₂ e₁ :=
  genBetterU_asymm h

/-! ### 4. Criticality-Chain Order Lemmas (Claims 4 and 7) -/

/-- Any `z j` copy with `3 ≤ j ≤ s + 3` ($z_4, \dots, z_{s+4}$) strictly beats every `{a, b0, b1,
c}` copy on the $U$-side. -/
theorem genBetterU_z_of_nonCrit {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} (e' f' : ExtEdgeGen I s t) {j : Fin (s + 7)}
    (he' : e'.copy = .z j) (hj1 : 3 ≤ j.1) (hj2 : j.1 ≤ s + 3)
    (hf' : f'.copy = .a ∨ f'.copy = .b0 ∨ f'.copy = .b1 ∨ f'.copy = .c) :
    genBetterU I s t e' f' := by
  apply LexKey.better_of_tier_lt
  rw [genKeyU_tier, genKeyU_tier, he']
  rcases hf' with h | h | h | h <;> rw [h] <;> simp only [genTierU] <;> split_ifs <;> omega

/-- Any `z k` copy with `3 ≤ k ≤ s + 3` strictly beats every `z j` copy with `j < k` on $U$. -/
theorem genBetterU_z_of_lt {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} (e' f' : ExtEdgeGen I s t) {j k : Fin (s + 7)}
    (he' : e'.copy = .z k) (hf' : f'.copy = .z j)
    (hk1 : 3 ≤ k.1) (hk2 : k.1 ≤ s + 3) (hjk : j.1 < k.1) :
    genBetterU I s t e' f' := by
  apply LexKey.better_of_tier_lt
  rw [genKeyU_tier, genKeyU_tier, he', hf']
  simp only [genTierU]
  split_ifs <;> omega

/-- On the $W$-side, if `f'` beats `e'` where `e'.copy = z k` (`3 ≤ k ≤ s + 3`), then `f'.copy`
must be `z j` for some `j ≤ k`. -/
theorem genBetterW_z_elim {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} {e' f' : ExtEdgeGen I s t} {k : Fin (s + 7)}
    (he' : e'.copy = .z k) (hk1 : 3 ≤ k.1) (hk2 : k.1 ≤ s + 3)
    (hbet : genBetterW I s t f' e') :
    ∃ j : Fin (s + 7), f'.copy = .z j ∧ j.1 ≤ k.1 := by
  have htier := LexKey.tier_le_of_better hbet
  simp only [genKeyW, genKeyU_tier, ExtEdgeGen.swap_copy, he', GenCopy.swap] at htier
  cases hf' : f'.copy with
  | a | b0 | b1 | c | y0 | y1 =>
    simp only [hf', genTierU] at htier
    split_ifs at htier <;> omega
  | x i =>
    have hi := i.2
    simp only [hf', genTierU] at htier
    split_ifs at htier <;> omega
  | z j =>
    refine ⟨j, rfl, ?_⟩
    have hj := j.2
    simp only [hf', genTierU] at htier
    split_ifs at htier <;> omega

/-- Dual of `genBetterU_z_of_nonCrit` on the $W$-side for `x i` (`3 ≤ i ≤ t + 3`). -/
theorem genBetterW_x_of_nonCrit {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} (e' f' : ExtEdgeGen I s t) {i : Fin (t + 7)}
    (he' : e'.copy = .x i) (hi1 : 3 ≤ i.1) (hi2 : i.1 ≤ t + 3)
    (hf' : f'.copy = .a ∨ f'.copy = .b0 ∨ f'.copy = .b1 ∨ f'.copy = .c) :
    genBetterW I s t e' f' := by
  apply genBetterU_z_of_nonCrit e'.swap f'.swap (j := i) (by simp [he', GenCopy.swap]) hi1 hi2
  rcases hf' with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (by simp [h, GenCopy.swap])))
  · exact Or.inr (Or.inr (Or.inl (by simp [h, GenCopy.swap])))
  · exact Or.inr (Or.inl (by simp [h, GenCopy.swap]))
  · exact Or.inl (by simp [h, GenCopy.swap])

/-- Dual of `genBetterU_z_of_lt` on the $W$-side for `x k` vs `x i` (`i < k`). -/
theorem genBetterW_x_of_lt {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} (e' f' : ExtEdgeGen I s t) {i k : Fin (t + 7)}
    (he' : e'.copy = .x k) (hf' : f'.copy = .x i)
    (hk1 : 3 ≤ k.1) (hk2 : k.1 ≤ t + 3) (hik : i.1 < k.1) :
    genBetterW I s t e' f' :=
  genBetterU_z_of_lt e'.swap f'.swap (j := i) (k := k)
    (by simp [he', GenCopy.swap]) (by simp [hf', GenCopy.swap]) hk1 hk2 hik

/-- Dual of `genBetterW_z_elim` on the $U$-side for `x k` (`3 ≤ k ≤ t + 3`). -/
theorem genBetterU_x_elim {U W E : Type*} [Fintype E] {I : MaxCGSMTIInstance U W E}
    {s t : ℕ} {e' f' : ExtEdgeGen I s t} {k : Fin (t + 7)}
    (he' : e'.copy = .x k) (hk1 : 3 ≤ k.1) (hk2 : k.1 ≤ t + 3)
    (hbet : genBetterU I s t f' e') :
    ∃ i : Fin (t + 7), f'.copy = .x i ∧ i.1 ≤ k.1 := by
  have hbet' : genBetterW I.swap t s f'.swap e'.swap := (genBetterU_iff_swap I s t f' e').mp hbet
  rcases genBetterW_z_elim (k := k) (by simp [he', GenCopy.swap]) hk1 hk2 hbet' with ⟨i, hi, hik⟩
  refine ⟨i, ?_, hik⟩
  rw [← GenCopy.swap_swap f'.copy, ← ExtEdgeGen.swap_copy, hi]
  rfl

/-! ### 5. Best Valid Copy for $U$ and $W$ -/

/-- Best valid copy of `e` for its $U$-endpoint: `x 0` ($x_1$), `z (s + 6)` ($z_{s+7}$), or `a`. -/
@[expose]
noncomputable def bestCopyU {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    GenCopy s t := by
  classical
  exact if e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW then .x ⟨0, by omega⟩
    else if e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU then .z ⟨s + 6, by omega⟩
    else .a

/-- Best valid copy of `e` for its $W$-endpoint (`z 0`, `x (t + 6)`, or `c`). -/
noncomputable def bestCopyW {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    GenCopy s t :=
  (bestCopyU I.swap t s e).swap

/-- `bestCopyU` is always valid for `e`. -/
theorem bestCopyU_valid {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestCopyU I s t e).valid I e := by
  classical
  unfold bestCopyU
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · trivial

/-- `bestCopyW` is always valid for `e`. -/
theorem bestCopyW_valid {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestCopyW I s t e).valid I e :=
  (GenCopy.valid_swap_iff I e (bestCopyW I s t e)).mp (by
    simpa [bestCopyW] using bestCopyU_valid I.swap t s e)

/-- Best valid extended copy of `e` for its $U$-endpoint. -/
noncomputable def bestExtEdgeU {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    ExtEdgeGen I s t :=
  ⟨e, bestCopyU I s t e, bestCopyU_valid I s t e⟩

/-- Best valid extended copy of `e` for its $W$-endpoint. -/
@[expose]
noncomputable def bestExtEdgeW {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    ExtEdgeGen I s t :=
  (bestExtEdgeU I.swap t s e).swap

/-- Underlying edge of `bestExtEdgeU` is `e`. -/
@[simp]
theorem bestExtEdgeU_edge {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestExtEdgeU I s t e).edge = e := by rfl

/-- Underlying edge of `bestExtEdgeW` is `e`. -/
@[simp]
theorem bestExtEdgeW_edge {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestExtEdgeW I s t e).edge = e := by rfl

/-- Copy label of `bestExtEdgeU` is `bestCopyU`. -/
@[simp]
theorem bestExtEdgeU_copy {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestExtEdgeU I s t e).copy = bestCopyU I s t e := by rfl

/-- `swap` maps `bestExtEdgeW` to `bestExtEdgeU` of `I.swap`. -/
@[simp]
theorem bestExtEdgeW_swap {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestExtEdgeW I s t e).swap = bestExtEdgeU I.swap t s e :=
  ExtEdgeGen.swap_swap (bestExtEdgeU I.swap t s e)

/-- `swap` maps `bestExtEdgeU` to `bestExtEdgeW` of `I.swap`. -/
@[simp]
theorem bestExtEdgeU_swap {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (bestExtEdgeU I s t e).swap = bestExtEdgeW I.swap t s e := by
  ext
  · rfl
  · simp [bestExtEdgeU, bestExtEdgeW]

/-- Two edges sharing their $U$-endpoint and having equal `critWeight` have equal `bestCopyU`. -/
theorem bestCopyU_eq_of_eq_critWeight {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    {e f : E} (hfl : I.graph.left f = I.graph.left e)
    (hcrit : I.critWeight e = I.critWeight f) :
    bestCopyU I s t e = bestCopyU I s t f := by
  classical
  simp only [MaxCGSMTIInstance.critWeight_eq_ite, hfl] at hcrit
  unfold bestCopyU
  by_cases hu : I.graph.left e ∈ I.critU <;>
    by_cases he : e ∈ I.critEdge <;> by_cases hf : f ∈ I.critEdge <;>
    by_cases hwe : I.graph.right e ∈ I.critW <;> by_cases hwf : I.graph.right f ∈ I.critW <;>
    simp only [hu, he, hf, hwe, hwf, ↓reduceIte, and_true, and_false,
      hfl] at hcrit ⊢ <;> omega

/-- Every valid copy `f'` of `f` has `genTierU` at least that of `bestCopyU f`, and `genScoreU`
at most `I.prefU f`. -/
theorem tier_bestExtEdgeU_le_and_score_le {U W E : Type*}
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) (f' : ExtEdgeGen I s t) :
    genTierU s t (bestCopyU I s t f'.edge) ≤ genTierU s t f'.copy ∧
      genScoreU I s t f'.edge f'.copy ≤ I.prefU f'.edge := by
  classical
  have hscore : genScoreU I s t f'.edge f'.copy ≤ I.prefU f'.edge := by
    have hγ := I.gammaU_pos f'.edge
    have hδ := I.deltaU_pos f'.edge
    cases f'.copy with
    | a | c => simp [genScoreU]
    | b0 | b1 | y0 | y1 => simp only [genScoreU]; linarith
    | x i => simp only [genScoreU]; split_ifs <;> linarith
    | z j => simp only [genScoreU]; split_ifs <;> linarith
  refine ⟨?_, hscore⟩
  have hval := f'.valid
  unfold bestCopyU
  split_ifs with h₁ h₂
  · simp [genTierU]
  · have hzt : genTierU s t (.z ⟨s + 6, by omega⟩) = t + 2 := by
      simp only [genTierU, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 ≤ 2) by omega,
        show ¬ (s + 6 ≤ s + 3) by omega, ↓reduceIte]
    rw [hzt]
    cases hc : f'.copy with
    | a | b0 | b1 | c | y0 | y1 => simp only [genTierU]; omega
    | x i => rw [hc] at hval; exact absurd hval h₁
    | z j => simp only [genTierU]; split_ifs <;> omega
  · have hne : ¬ I.IsEffCritEdge f'.edge := by
      rw [MaxCGSMTIInstance.isEffCritEdge_iff]
      rintro ⟨hec, hl | hr⟩
      · exact h₂ ⟨hec, hl⟩
      · exact h₁ ⟨hec, hr⟩
    rcases GenCopy.not_effCrit_copy_cases hval hne with hc | hc | hc | hc <;>
      simp [hc, genTierU]

/-- `bestExtEdgeU I s t e` has `genScoreU` equal to `I.prefU e`. -/
theorem score_bestExtEdgeU {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    genScoreU I s t e (bestCopyU I s t e) = I.prefU e := by
  classical
  unfold bestCopyU
  split_ifs with h₁ h₂
  · simp [genScoreU]
  · simp only [genScoreU, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 = 1) by omega,
      show ¬ (s + 6 = 2) by omega, show ¬ (s + 6 ≤ s + 3) by omega,
      show ¬ (s + 6 = s + 4) by omega, show ¬ (s + 6 = s + 5) by omega, ↓reduceIte]
  · rfl

/-- If `e` and `f` share their $U$-endpoint, have equal `critWeight`, and `I.prefU f < I.prefU e`,
then `bestExtEdgeU I s t e` strictly beats EVERY valid copy `f'` of `f` on $U$. -/
theorem genBetterU_bestExtEdgeU_of_eq_crit {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f : E} (f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f) (hfl : I.graph.left f = I.graph.left e)
    (hcrit : I.critWeight e = I.critWeight f) (hpref : I.prefU f < I.prefU e) :
    genBetterU I s t (bestExtEdgeU I s t e) f' := by
  have hbc : bestCopyU I s t e = bestCopyU I s t f :=
    bestCopyU_eq_of_eq_critWeight I s t hfl hcrit
  have ⟨htier_le, hscore_le⟩ := tier_bestExtEdgeU_le_and_score_le I s t f'
  rw [hf'e, ← hbc] at htier_le
  rw [hf'e] at hscore_le
  rcases lt_or_eq_of_le htier_le with hlt | heq
  · exact LexKey.better_of_tier_lt hlt
  · apply LexKey.better_of_score_gt heq
    rw [genKeyU_score, genKeyU_score, bestExtEdgeU_edge, bestExtEdgeU_copy, score_bestExtEdgeU,
      hf'e]
    linarith

/-- Dual of `genBetterU_bestExtEdgeU_of_eq_crit` on the $W$-side. -/
theorem genBetterW_bestExtEdgeW_of_eq_crit {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e g : E} (g' : ExtEdgeGen I s t)
    (hg'e : g'.edge = g) (hgr : I.graph.right g = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight g) (hpref : I.prefW g < I.prefW e) :
    genBetterW I s t (bestExtEdgeW I s t e) g' := by
  rw [genBetterW_iff_swap, bestExtEdgeW_swap]
  exact genBetterU_bestExtEdgeU_of_eq_crit I.swap t s g'.swap hg'e hgr
    (by simpa [MaxCGSMTIInstance.swap_critWeight] using hcrit) hpref

/-! ### 6. Semantic Evaluation API for `bestCopyU`, `genTierU`, `genScoreU`, `genTieCopyU` -/

/-- `bestCopyU` equals `x 0` when `e ∈ critEdge ∧ right e ∈ critW`. -/
theorem bestCopyU_eq_x0 {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e : E}
    (h : e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW) :
    bestCopyU I s t e = .x ⟨0, by omega⟩ := by
  classical
  unfold bestCopyU; simp [h]

/-- `bestCopyU` equals `z (s + 6)` when `e` has no `x` copy but `e ∈ critEdge ∧ left e ∈ critU`. -/
theorem bestCopyU_eq_zs6 {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e : E}
    (h1 : ¬ (e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW))
    (h2 : e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU) :
    bestCopyU I s t e = .z ⟨s + 6, by omega⟩ := by
  classical
  have hnr : I.graph.right e ∉ I.critW := fun hr ↦ h1 ⟨h2.1, hr⟩
  unfold bestCopyU; simp [h2, hnr]

/-- `bestCopyU` equals `a` when `¬ I.IsEffCritEdge e`. -/
theorem bestCopyU_eq_a {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e : E}
    (h : ¬ I.IsEffCritEdge e) : bestCopyU I s t e = .a := by
  classical
  unfold bestCopyU
  rw [MaxCGSMTIInstance.isEffCritEdge_iff] at h
  have h1 : ¬ (e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW) := fun hx ↦ h ⟨hx.1, Or.inr hx.2⟩
  have h2 : ¬ (e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU) := fun hx ↦ h ⟨hx.1, Or.inl hx.2⟩
  simp [h1, h2]

/-- `genKeyU` score of `bestExtEdgeU` equals `I.prefU e`. -/
theorem genKeyU_bestExtEdgeU_score {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (genKeyU I s t (bestExtEdgeU I s t e)).score = I.prefU e :=
  score_bestExtEdgeU I s t e

/-- `genKeyW` score of `bestExtEdgeW` equals `I.prefW e`. -/
theorem genKeyW_bestExtEdgeW_score {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E) :
    (genKeyW I s t (bestExtEdgeW I s t e)).score = I.prefW e := by
  simpa only [genKeyW, bestExtEdgeW_swap, genKeyU_score, bestExtEdgeU_edge, bestExtEdgeU_copy,
    MaxCGSMTIInstance.swap_prefU] using score_bestExtEdgeU I.swap t s e

/-- `genKeyW` tier equals `genTierU t s e'.copy.swap`. -/
@[simp]
theorem genKeyW_tier {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyW I s t e').tier = genTierU t s e'.copy.swap := by rfl

/-- `genKeyW` score equals `genScoreU I.swap t s e'.edge e'.copy.swap`. -/
@[simp]
theorem genKeyW_score {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) :
    (genKeyW I s t e').score = genScoreU I.swap t s e'.edge e'.copy.swap := by rfl

/-- `genKeyW` tieCopy equals `genTieCopyU t s e'.copy.swap`. -/
@[simp]
theorem genKeyW_tieCopy {U W E : Type*} [Fintype E] (I : MaxCGSMTIInstance U W E) (s t : ℕ)
    (e' : ExtEdgeGen I s t) : (genKeyW I s t e').tieCopy = genTieCopyU t s e'.copy.swap := by rfl

/-- `genTierU` on `x i` with `i ≤ 2` is `0`. -/
theorem genTierU_x_le_two {s t : ℕ} {i : Fin (t + 7)} (h : i.1 ≤ 2) :
    genTierU s t (.x i) = 0 := by simp [genTierU, h]

/-- `genTierU` on `x i` with `3 ≤ i ≤ t + 3` is `i - 2`. -/
theorem genTierU_x_mid {s t : ℕ} {i : Fin (t + 7)} (h1 : 3 ≤ i.1) (h2 : i.1 ≤ t + 3) :
    genTierU s t (.x i) = i.1 - 2 := by
  simp only [genTierU, show ¬ (i.1 ≤ 2) by omega, h2, ↓reduceIte]

/-- `genTierU` on `x i` with `t + 4 ≤ i ≤ t + 5` is `t + s + 4`. -/
theorem genTierU_x_t4_t5 {s t : ℕ} {i : Fin (t + 7)} (h1 : t + 4 ≤ i.1) (h2 : i.1 ≤ t + 5) :
    genTierU s t (.x i) = t + s + 4 := by
  simp only [genTierU, show ¬ (i.1 ≤ 2) by omega, show ¬ (i.1 ≤ t + 3) by omega, h2, ↓reduceIte]

/-- `genTierU` on `x (t + 6)` is `t + s + 6`. -/
theorem genTierU_x_t6 {s t : ℕ} {i : Fin (t + 7)} (h : i.1 = t + 6) :
    genTierU s t (.x i) = t + s + 6 := by
  simp only [genTierU, show ¬ (i.1 ≤ 2) by omega, show ¬ (i.1 ≤ t + 3) by omega,
    show ¬ (i.1 ≤ t + 5) by omega, ↓reduceIte]

/-- `genTierU` on `z 0` is `t + s + 5`. -/
theorem genTierU_z_zero {s t : ℕ} {j : Fin (s + 7)} (h : j.1 = 0) :
    genTierU s t (.z j) = t + s + 5 := by simp [genTierU, h]

/-- `genTierU` on `z j` with `1 ≤ j ≤ 2` is `t + s + 4`. -/
theorem genTierU_z_one_two {s t : ℕ} {j : Fin (s + 7)} (h1 : 1 ≤ j.1) (h2 : j.1 ≤ 2) :
    genTierU s t (.z j) = t + s + 4 := by
  simp only [genTierU, show ¬ (j.1 = 0) by omega, h2, ↓reduceIte]

/-- `genTierU` on `z j` with `j ≥ s + 4` is `t + 2`. -/
theorem genTierU_z_ge_s4 {s t : ℕ} {j : Fin (s + 7)} (h : s + 4 ≤ j.1) :
    genTierU s t (.z j) = t + 2 := by
  simp only [genTierU, show ¬ (j.1 = 0) by omega, show ¬ (j.1 ≤ 2) by omega,
    show ¬ (j.1 ≤ s + 3) by omega, ↓reduceIte]

/-- Case-wise evaluation of `genScoreU` on `x i`. -/
theorem genScoreU_x_eq {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E)
    {i : Fin (t + 7)} :
    (i.1 = 0 → genScoreU I s t e (.x i) = I.prefU e) ∧
    (i.1 = 1 → genScoreU I s t e (.x i) = I.prefU e - I.gammaU e) ∧
    (i.1 = 2 → genScoreU I s t e (.x i) = I.prefU e - I.deltaU e) ∧
    (3 ≤ i.1 → i.1 ≤ t + 3 → genScoreU I s t e (.x i) = I.prefU e) ∧
    (i.1 = t + 4 → genScoreU I s t e (.x i) = I.prefU e - I.gammaU e) ∧
    (i.1 = t + 5 → genScoreU I s t e (.x i) = I.prefU e - I.deltaU e) ∧
    (i.1 = t + 6 → genScoreU I s t e (.x i) = I.prefU e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [genScoreU, h]
  · simp only [genScoreU, h, show ¬ (1 = 0) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  · simp only [genScoreU, show ¬ (i.1 = 0) by omega, show ¬ (i.1 = 1) by omega,
      show ¬ (i.1 = 2) by omega, h2, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (t + 4 = 0) by omega, show ¬ (t + 4 = 1) by omega,
      show ¬ (t + 4 = 2) by omega, show ¬ (t + 4 ≤ t + 3) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (t + 5 = 0) by omega, show ¬ (t + 5 = 1) by omega,
      show ¬ (t + 5 = 2) by omega, show ¬ (t + 5 ≤ t + 3) by omega,
      show ¬ (t + 5 = t + 4) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (t + 6 = 0) by omega, show ¬ (t + 6 = 1) by omega,
      show ¬ (t + 6 = 2) by omega, show ¬ (t + 6 ≤ t + 3) by omega,
      show ¬ (t + 6 = t + 4) by omega, show ¬ (t + 6 = t + 5) by omega, ↓reduceIte]

/-- Case-wise evaluation of `genScoreU` on `z j`. -/
theorem genScoreU_z_eq {U W E : Type*} (I : MaxCGSMTIInstance U W E) (s t : ℕ) (e : E)
    {j : Fin (s + 7)} :
    (j.1 = 0 → genScoreU I s t e (.z j) = I.prefU e) ∧
    (j.1 = 1 → genScoreU I s t e (.z j) = I.prefU e - I.deltaU e) ∧
    (j.1 = 2 → genScoreU I s t e (.z j) = I.prefU e - I.gammaU e) ∧
    (3 ≤ j.1 → j.1 ≤ s + 3 → genScoreU I s t e (.z j) = I.prefU e) ∧
    (j.1 = s + 4 → genScoreU I s t e (.z j) = I.prefU e - I.deltaU e) ∧
    (j.1 = s + 5 → genScoreU I s t e (.z j) = I.prefU e - I.gammaU e) ∧
    (j.1 = s + 6 → genScoreU I s t e (.z j) = I.prefU e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [genScoreU, h]
  · simp only [genScoreU, h, show ¬ (1 = 0) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  · simp only [genScoreU, show ¬ (j.1 = 0) by omega, show ¬ (j.1 = 1) by omega,
      show ¬ (j.1 = 2) by omega, h2, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (s + 4 = 0) by omega, show ¬ (s + 4 = 1) by omega,
      show ¬ (s + 4 = 2) by omega, show ¬ (s + 4 ≤ s + 3) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (s + 5 = 0) by omega, show ¬ (s + 5 = 1) by omega,
      show ¬ (s + 5 = 2) by omega, show ¬ (s + 5 ≤ s + 3) by omega,
      show ¬ (s + 5 = s + 4) by omega, ↓reduceIte]
  · simp only [genScoreU, h, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 = 1) by omega,
      show ¬ (s + 6 = 2) by omega, show ¬ (s + 6 ≤ s + 3) by omega,
      show ¬ (s + 6 = s + 4) by omega, show ¬ (s + 6 = s + 5) by omega, ↓reduceIte]

/-- Case-wise evaluation of `genTieCopyU` on `x i`. -/
theorem genTieCopyU_x_eq (s t : ℕ) {i : Fin (t + 7)} :
    (i.1 = 0 → genTieCopyU s t (.x i) = 2) ∧
    (i.1 = 1 → genTieCopyU s t (.x i) = 1) ∧
    (i.1 = 2 → genTieCopyU s t (.x i) = 0) ∧
    (i.1 = t + 4 → genTieCopyU s t (.x i) = 5) ∧
    (i.1 = t + 5 → genTieCopyU s t (.x i) = 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [genTieCopyU, h]
  · simp only [genTieCopyU, h, show ¬ (1 = 0) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (t + 4 = 0) by omega, show ¬ (t + 4 = 1) by omega,
      show ¬ (t + 4 = 2) by omega, show ¬ (t + 4 ≤ t + 3) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (t + 5 = 0) by omega, show ¬ (t + 5 = 1) by omega,
      show ¬ (t + 5 = 2) by omega, show ¬ (t + 5 ≤ t + 3) by omega,
      show ¬ (t + 5 = t + 4) by omega, ↓reduceIte]

/-- Case-wise evaluation of `genTieCopyU` on `z j`. -/
theorem genTieCopyU_z_eq (s t : ℕ) {j : Fin (s + 7)} :
    (j.1 = 1 → genTieCopyU s t (.z j) = 1) ∧
    (j.1 = 2 → genTieCopyU s t (.z j) = 4) ∧
    (j.1 = s + 4 → genTieCopyU s t (.z j) = 1) ∧
    (j.1 = s + 5 → genTieCopyU s t (.z j) = 3) ∧
    (j.1 = s + 6 → genTieCopyU s t (.z j) = 4) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [genTieCopyU, h, show ¬ (1 = 0) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (s + 4 = 0) by omega, show ¬ (s + 4 = 1) by omega,
      show ¬ (s + 4 = 2) by omega, show ¬ (s + 4 ≤ s + 3) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (s + 5 = 0) by omega, show ¬ (s + 5 = 1) by omega,
      show ¬ (s + 5 = 2) by omega, show ¬ (s + 5 ≤ s + 3) by omega,
      show ¬ (s + 5 = s + 4) by omega, ↓reduceIte]
  · simp only [genTieCopyU, h, show ¬ (s + 6 = 0) by omega, show ¬ (s + 6 = 1) by omega,
      show ¬ (s + 6 = 2) by omega, show ¬ (s + 6 ≤ s + 3) by omega,
      show ¬ (s + 6 = s + 4) by omega, show ¬ (s + 6 = s + 5) by omega, ↓reduceIte]

end Papers.arxiv_2304_02558
