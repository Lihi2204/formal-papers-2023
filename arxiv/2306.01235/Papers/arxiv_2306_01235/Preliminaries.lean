module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Pseudocovering and digital
   covering spaces", arXiv:2306.01235, https://arxiv.org/abs/2306.01235v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Category
public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.CycleWinding
public import PaperLib.Topology.Digital.LocalIsomorphism
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Digital Images, $k(t, n)$-Adjacency, Neighborhoods, and Isomorphisms (`arXiv:2306.01235`, §§1–2)

Formalization of Sections 1–2 of Sang-Eon Han, *"Pseudocovering and digital covering spaces"*
(`arXiv:2306.01235`):

- **Digital $k(t, n)$-adjacency relations (Eq. `(2.1)`)**: factorial-binomial formula
  $k(t, n) = \sum_{i=1}^t 2^i \frac{n!}{(n - i)! i!}$ (`digitalAdjacencyNum_eq_sum_factorial`),
  coordinate adjacency characterization (`digitalImage_adj_iff_coords`), low-dimensional
  values $k(t, n)$ for $1 \le n \le 4$ (`lowDim_digitalAdjacencyNum_values`), and the distinction
  between $(\mathbb{Z}^2, 8)$ with $k(2, 2) = 8$ and $(\mathbb{Z}^4, 8)$ with $k(1, 4) = 8$
  (`fullLatticeImage_two_two_vs_one_four`).
- **Simple closed $k$-curves $SC_k^{n, l}$**: `scCurveImage`, modular-arithmetic adjacency
  characterization (`cycleGraph_adj_iff_int_mod`), and concrete lattice cycle realizations
  (`scFourCycleImage`, `scFiveCycle3DImage`, `scSixCycle2DImage`).
- **Digital $k$-neighborhoods $N_k(x, 1)$ (Eq. `(2.2)`)**: `digitalNbhd`, `digitalNbhd_def`,
  `mem_digitalNbhd_iff`, `digitalNbhd_eq_insert`, `self_mem_digitalNbhd`, `digitalNbhd_symm`.
- **Digital continuity (Section 2 Proposition)**: `IsDigitalContinuous`,
  `isDigitalContinuous_iff_image_digitalNbhd`, `isDigitalContinuous_iff_image_isDigitalConnected`.
- **Digital $(k_0, k_1)$-isomorphisms and $k_0$-isomorphisms (Definition 1)**: `IsDigitalIso`,
  `isDigitalIso_iff`, `isDigitalIso_iff_bijective_and_inv_continuous`, `IsSelfDigitalIso`,
  `isSelfDigitalIso_iff`.

## Source correspondence

- `main.tex`:
  - Eq. `(2.1)` & low-dimensional examples (§2): `digitalAdjacencyNum_eq_sum_factorial`,
    `digitalImage_adj_iff_coords`, `lowDim_digitalAdjacencyNum_values`,
    `fullLatticeImage`, `fullLatticeImage_two_two_vs_one_four`.
  - Simple closed $k$-curve $SC_k^{n, l}$ (§2): `scCurveImage`, `cycleGraph_adj_iff_int_mod`,
    `scCurveImage_connected`, `scFourCycleImage`, `scFiveCycle3DImage`, `scSixCycle2DImage`.
  - Eq. `(2.2)` (§2): `digitalNbhd`, `digitalNbhd_def`, `mem_digitalNbhd_iff`,
    `digitalNbhd_eq_insert`, `self_mem_digitalNbhd`, `digitalNbhd_symm`.
  - Proposition (§2): `IsDigitalContinuous`, `isDigitalContinuous_iff_image_digitalNbhd`,
    `isDigitalContinuous_iff_image_isDigitalConnected`.
  - Definition 1 (§2): `IsDigitalIso`, `isDigitalIso_def`, `isDigitalIso_iff`,
    `isDigitalIso_iff_bijective_and_inv_continuous`, `Digital.isDigitalIso_id`, `IsDigitalIso.comp`,
    `IsDigitalIso.symm`, `IsSelfDigitalIso`, `isSelfDigitalIso_def`, `isSelfDigitalIso_iff`.

## Formalization Notes

None.
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.SimpleGraph.Digital.IsDigitalIso`. -/
abbrev _root_.SimpleGraph.Digital.IsDigitalIso := @PaperLib.SimpleGraph.Digital.IsDigitalIso

namespace Papers.arxiv_2306_01235

/-! ### 1. Digital $k(t, n)$-Adjacency Numbers and Lattice Images -/

/-- Closed-form factorial expression for the $n$-dimensional $k(t, n)$-adjacency number
$k(t, n) = \sum_{i=1}^t 2^i \frac{n!}{(n - i)! i!}$ for $t \le n$ (Eq. `(2.1)`). -/
theorem digitalAdjacencyNum_eq_sum_factorial {t n : ℕ} (htn : t ≤ n) :
    SimpleGraph.digitalAdjacencyNum t n =
      ∑ i ∈ Finset.Icc 1 t,
        2 ^ i * (Nat.factorial n / (Nat.factorial (n - i) * Nat.factorial i)) := by
  rw [SimpleGraph.digitalAdjacencyNum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2.trans htn
  rw [Nat.choose_eq_factorial_div_factorial hin, mul_comm (Nat.factorial i)]

/-- Coordinate characterization of $k(t, n)$-adjacency on a digital image `X`: distinct points
`u, v ∈ X` are adjacent iff they differ in at most `X.adjParam` coordinates and by `±1` in each
differing coordinate. -/
theorem digitalImage_adj_iff_coords (X : DigitalTopology.DigitalImage) (u v : X.carrier) :
    X.graph.Adj u v ↔
      u.1 ≠ v.1 ∧
        (Finset.univ.filter fun i : Fin X.dim ↦ u.1 i ≠ v.1 i).card ≤ X.adjParam ∧
        ∀ i : Fin X.dim, u.1 i = v.1 i ∨ |u.1 i - v.1 i| = 1 := by
  rw [DigitalTopology.DigitalImage.graph_adj_iff,
    SimpleGraph.digitalGridGraph_adj_iff_coords, Subtype.coe_ne_coe]

/-- Explicit low-dimensional digital $k(t, n)$-adjacency numbers for $1 \le n \le 4$:
$k(1,1)=2$, $k(1,2)=4$, $k(2,2)=8$, $k(1,3)=6$, $k(2,3)=18$, $k(3,3)=26$,
$k(1,4)=8$, $k(2,4)=32$, $k(3,4)=64$, $k(4,4)=80$. -/
theorem lowDim_digitalAdjacencyNum_values :
    SimpleGraph.digitalAdjacencyNum 1 1 = 2 ∧
      SimpleGraph.digitalAdjacencyNum 1 2 = 4 ∧
      SimpleGraph.digitalAdjacencyNum 2 2 = 8 ∧
      SimpleGraph.digitalAdjacencyNum 1 3 = 6 ∧
      SimpleGraph.digitalAdjacencyNum 2 3 = 18 ∧
      SimpleGraph.digitalAdjacencyNum 3 3 = 26 ∧
      SimpleGraph.digitalAdjacencyNum 1 4 = 8 ∧
      SimpleGraph.digitalAdjacencyNum 2 4 = 32 ∧
      SimpleGraph.digitalAdjacencyNum 3 4 = 64 ∧
      SimpleGraph.digitalAdjacencyNum 4 4 = 80 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- The full integer lattice digital image $(\mathbb{Z}^n, k(t, n))$ for $n \ge 1$ and
$1 \le t \le n$. -/
def fullLatticeImage (n t : ℕ) (hn : 0 < n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    DigitalTopology.DigitalImage where
  dim := n
  dim_pos := hn
  adjParam := t
  adjParam_pos := ht1
  adjParam_le := htn
  carrier := Set.univ

/-- Definitional unfolding of `fullLatticeImage`. -/
lemma fullLatticeImage_def (n t : ℕ) (hn : 0 < n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    fullLatticeImage n t hn ht1 htn = ⟨n, hn, t, ht1, htn, Set.univ⟩ :=
  rfl

/-- The adjacency number of `fullLatticeImage n t` equals `SimpleGraph.digitalAdjacencyNum t n`. -/
@[simp, grind =]
lemma fullLatticeImage_adjNum (n t : ℕ) (hn : 0 < n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (fullLatticeImage n t hn ht1 htn).adjNum = SimpleGraph.digitalAdjacencyNum t n :=
  rfl

private def univGridIso {n t : ℕ} (hn : 0 < n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (fullLatticeImage n t hn ht1 htn).graph ≃g SimpleGraph.digitalGridGraph n t where
  toFun x := x.1
  invFun p := ⟨p, Set.mem_univ p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Both $(\mathbb{Z}^2, k(2, 2))$ and $(\mathbb{Z}^4, k(1, 4))$ have adjacency number $8$, yet
their induced digital graphs are not isomorphic. -/
theorem fullLatticeImage_two_two_vs_one_four :
    (fullLatticeImage 2 2 (by decide) (by decide) le_rfl).adjNum = 8 ∧
      (fullLatticeImage 4 1 (by decide) le_rfl (by decide)).adjNum = 8 ∧
      IsEmpty ((fullLatticeImage 2 2 (by decide) (by decide) le_rfl).graph ≃g
        (fullLatticeImage 4 1 (by decide) le_rfl (by decide)).graph) := by
  refine ⟨by decide, by decide, ⟨fun e ↦ ?_⟩⟩
  have hgrid : SimpleGraph.digitalGridGraph 2 2 ≃g SimpleGraph.digitalGridGraph 4 1 :=
    (univGridIso (by decide) (by decide) le_rfl).symm.trans
      (e.trans (univGridIso (by decide) le_rfl (by decide)))
  exact SimpleGraph.digitalAdjacencyNum_pair_not_injective.2.2.2.2.false hgrid

/-! ### 2. Digital $k$-Neighborhoods $N_k(x, 1)$ -/

/-- The unit digital $k$-neighborhood $N_k(x, 1)$ of a point `x` in a digital image `X`
(Eq. `(2.2)`). -/
noncomputable def digitalNbhd (X : DigitalTopology.DigitalImage) (x : X.carrier) : Set X.carrier :=
  X.graph.digitalNeighborhood x 1

/-- Definitional unfolding of `digitalNbhd`. -/
lemma digitalNbhd_def (X : DigitalTopology.DigitalImage) (x : X.carrier) :
    digitalNbhd X x = X.graph.digitalNeighborhood x 1 :=
  rfl

/-- Membership characterization of `digitalNbhd`: `y ∈ digitalNbhd X x` iff `y = x` or
`X.graph.Adj x y`. -/
@[simp, grind =]
lemma mem_digitalNbhd_iff {X : DigitalTopology.DigitalImage} {x y : X.carrier} :
    y ∈ digitalNbhd X x ↔ y = x ∨ X.graph.Adj x y := by
  rw [digitalNbhd_def, SimpleGraph.digitalNeighborhood_one, Set.mem_insert_iff,
    SimpleGraph.mem_neighborSet]

/-- Set-builder representation of Eq. `(2.2)`:
$N_k(x, 1) = \{x' \in X \mid x \sim_k x'\} \cup \{x\}$. -/
theorem digitalNbhd_eq_insert (X : DigitalTopology.DigitalImage) (x : X.carrier) :
    digitalNbhd X x = insert x {y : X.carrier | X.graph.Adj x y} := by
  ext y
  simp

/-- Every point `x` belongs to its own unit digital neighborhood `digitalNbhd X x`. -/
lemma self_mem_digitalNbhd (X : DigitalTopology.DigitalImage) (x : X.carrier) :
    x ∈ digitalNbhd X x :=
  mem_digitalNbhd_iff.mpr (Or.inl rfl)

/-- Symmetry of unit digital neighborhoods: `y ∈ digitalNbhd X x` iff `x ∈ digitalNbhd X y`. -/
lemma digitalNbhd_symm {X : DigitalTopology.DigitalImage} {x y : X.carrier} :
    y ∈ digitalNbhd X x ↔ x ∈ digitalNbhd X y := by
  simp only [mem_digitalNbhd_iff, eq_comm, X.graph.adj_comm]

/-! ### 3. Simple Closed $k$-Curves $SC_k^{n, l}$ -/

private lemma int_sub_mod_eq_one_iff {l : ℕ} [NeZero l] (hl : 4 ≤ l) (a b : Fin l) :
    ((a.val : ℤ) - b.val) % l = 1 ↔ a = b + 1 := by
  have h1val : (1 : Fin l).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro hmod
    have hdiv := Int.mul_ediv_add_emod ((a.val : ℤ) - b.val) l
    rw [hmod] at hdiv
    set q : ℤ := ((a.val : ℤ) - b.val) / l
    have hq_ge : -1 ≤ q := by nlinarith
    have hq_le : q ≤ 0 := by nlinarith
    have hq_cases : q = 0 ∨ q = -1 := by omega
    ext
    rw [Fin.val_add, h1val]
    rcases hq_cases with hq0 | hq1
    · rw [hq0, mul_zero, zero_add] at hdiv
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hq1] at hdiv
      have hbl : b.val = l - 1 := by omega
      have ha0 : a.val = 0 := by omega
      rw [hbl, ha0, show l - 1 + 1 = l by omega, Nat.mod_self]
  · intro hab
    subst hab
    rw [Fin.val_add, h1val]
    by_cases hbl : b.val + 1 < l
    · rw [Nat.mod_eq_of_lt hbl]
      have hsub : ((b.val + 1 : ℕ) : ℤ) - (b.val : ℤ) = 1 := by omega
      rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hbe : b.val = l - 1 := by omega
      rw [hbe, show l - 1 + 1 = l by omega, Nat.mod_self]
      have hsub : ((0 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) = 1 - (l : ℤ) := by omega
      rw [hsub]
      simp [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < l)]

/-- Modular-arithmetic adjacency characterization of a cycle graph of length `l ≥ 4`:
two vertices `i, j : Fin l` are adjacent iff `(i - j) % l = 1` or `(j - i) % l = 1`. -/
theorem cycleGraph_adj_iff_int_mod {l : ℕ} (hl : 4 ≤ l) (i j : Fin l) :
    (SimpleGraph.cycleGraph l).Adj i j ↔
      ((i.val : ℤ) - j.val) % l = 1 ∨ ((j.val : ℤ) - i.val) % l = 1 := by
  have : NeZero l := ⟨by omega⟩
  rw [int_sub_mod_eq_one_iff hl i j, int_sub_mod_eq_one_iff hl j i]
  constructor
  · intro hadj
    exact (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).symm
  · rintro (rfl | rfl)
    · exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
    · exact TauCeti.cycleGraph_adj_add_one (by omega) i

/-- The digital image $SC_k^{n, l}$ ($n \ge 2$, $1 \le t \le n$, $l \ge 4$) associated with a
simple closed $k(t, n)$-curve $c : \mathrm{Fin}\ l \to \mathbb{Z}^n$. -/
def scCurveImage {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (c : Fin l → (Fin n → ℤ)) : DigitalTopology.DigitalImage :=
  DigitalTopology.DigitalImage.ofSimpleClosedCurve (by omega) ht1 htn c

/-- Definitional unfolding of `scCurveImage`. -/
lemma scCurveImage_def {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (c : Fin l → (Fin n → ℤ)) :
    scCurveImage hn ht1 htn c =
      DigitalTopology.DigitalImage.ofSimpleClosedCurve (by omega) ht1 htn c :=
  rfl

/-- Carrier set of `scCurveImage`. -/
@[simp, grind =]
lemma scCurveImage_carrier {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (c : Fin l → (Fin n → ℤ)) :
    (scCurveImage hn ht1 htn c).carrier = Set.range c :=
  rfl

/-- Adjacency number of `scCurveImage`. -/
@[simp, grind =]
lemma scCurveImage_adjNum {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (c : Fin l → (Fin n → ℤ)) :
    (scCurveImage hn ht1 htn c).adjNum = SimpleGraph.digitalAdjacencyNum t n :=
  rfl

/-- A simple closed $k$-curve `scCurveImage hn ht1 htn c` is connected when `c` satisfies
`SimpleGraph.IsSimpleClosedCurve`. -/
theorem scCurveImage_connected {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    (scCurveImage hn ht1 htn c).graph.Connected := by
  rw [scCurveImage_def, DigitalTopology.DigitalImage.ofSimpleClosedCurve_graph]
  exact hc.connected

/-- Canonical $4$-cycle digital image $SC_4^{2, 4}$ in $\mathbb{Z}^2$. -/
def scFourCycleImage : DigitalTopology.DigitalImage :=
  scCurveImage (by decide) le_rfl (by decide)
    (DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide))

/-- `scFourCycleImage` has adjacency number $4$ and is connected. -/
theorem scFourCycleImage_connected :
    scFourCycleImage.adjNum = 4 ∧ scFourCycleImage.graph.Connected := by
  refine ⟨by decide, scCurveImage_connected (by decide) le_rfl (by decide)
    (DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide))⟩

/-- Canonical $5$-cycle digital image $SC_{26}^{3, 5}$ in $\mathbb{Z}^3$. -/
def scFiveCycle3DImage : DigitalTopology.DigitalImage :=
  scCurveImage (by decide) (by decide) le_rfl DigitalTopology.scFiveCycle3D

/-- `scFiveCycle3DImage` has adjacency number $26$ and is connected. -/
theorem scFiveCycle3DImage_connected :
    scFiveCycle3DImage.adjNum = 26 ∧ scFiveCycle3DImage.graph.Connected := by
  refine ⟨by decide, scCurveImage_connected (by decide) (by decide) le_rfl
    DigitalTopology.isSimpleClosedCurve_scFiveCycle3D⟩

/-- Canonical $6$-cycle digital image $SC_8^{2, 6}$ in $\mathbb{Z}^2$. -/
def scSixCycle2DImage : DigitalTopology.DigitalImage :=
  scCurveImage (by decide) (by decide) le_rfl DigitalTopology.scSixCycle2D

/-- `scSixCycle2DImage` has adjacency number $8$ and is connected. -/
theorem scSixCycle2DImage_connected :
    scSixCycle2DImage.adjNum = 8 ∧ scSixCycle2DImage.graph.Connected := by
  refine ⟨by decide, scCurveImage_connected (by decide) (by decide) le_rfl
    DigitalTopology.isSimpleClosedCurve_scSixCycle2D⟩

/-! ### 4. Digital Continuity and Digital Isomorphisms (Section 2 Proposition & Definition 1) -/

/-- Digital $(k_0, k_1)$-continuity of a map `f : X.carrier → Y.carrier` between digital
images `X` and `Y`. -/
def IsDigitalContinuous (X Y : DigitalTopology.DigitalImage)
    (f : X.carrier → Y.carrier) : Prop :=
  X.graph.DigitalContinuous Y.graph f

/-- Definitional unfolding of `IsDigitalContinuous`. -/
lemma isDigitalContinuous_def (X Y : DigitalTopology.DigitalImage)
    (f : X.carrier → Y.carrier) :
    IsDigitalContinuous X Y f = X.graph.DigitalContinuous Y.graph f :=
  rfl

/-- Logical characterization of `IsDigitalContinuous`. -/
@[simp, grind =]
lemma isDigitalContinuous_iff {X Y : DigitalTopology.DigitalImage}
    {f : X.carrier → Y.carrier} :
    IsDigitalContinuous X Y f ↔
      ∀ ⦃x y : X.carrier⦄, X.graph.Adj x y → f x = f y ∨ Y.graph.Adj (f x) (f y) := by
  rw [isDigitalContinuous_def, SimpleGraph.digitalContinuous_iff]

/-- The identity map on a digital image is digitally continuous. -/
lemma isDigitalContinuous_id (X : DigitalTopology.DigitalImage) :
    IsDigitalContinuous X X id :=
  SimpleGraph.digitalContinuous_id X.graph

/-- Composition of digitally continuous maps between digital images is digitally continuous. -/
lemma IsDigitalContinuous.comp {X Y Z : DigitalTopology.DigitalImage}
    {g : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier}
    (hg : IsDigitalContinuous Y Z g) (hf : IsDigitalContinuous X Y f) :
    IsDigitalContinuous X Z (g ∘ f) :=
  SimpleGraph.DigitalContinuous.comp hg hf

/-- **Section 2 Proposition**: A function `f : X.carrier → Y.carrier` between digital images is
$(k_0, k_1)$-continuous iff for every `x ∈ X`, `f(N_{k_0}(x, 1)) ⊆ N_{k_1}(f(x), 1)`. -/
theorem isDigitalContinuous_iff_image_digitalNbhd (X Y : DigitalTopology.DigitalImage)
    (f : X.carrier → Y.carrier) :
    IsDigitalContinuous X Y f ↔
      ∀ x : X.carrier, f '' digitalNbhd X x ⊆ digitalNbhd Y (f x) := by
  rw [isDigitalContinuous_def, SimpleGraph.digitalContinuous_iff_image_digitalNeighborhood_one]
  rfl

/-- Connected-subset characterization of digital continuity on digital images: `f` is
$(k_0, k_1)$-continuous iff it preserves digital connectedness of induced subsets. -/
theorem isDigitalContinuous_iff_image_isDigitalConnected (X Y : DigitalTopology.DigitalImage)
    (f : X.carrier → Y.carrier) :
    IsDigitalContinuous X Y f ↔
      ∀ A : Set X.carrier,
        (X.graph.induce A).IsDigitalConnected → (Y.graph.induce (f '' A)).IsDigitalConnected :=
  SimpleGraph.digitalContinuous_iff_image_isDigitalConnected

/-- **Definition 1**: A map `h : X.carrier → Y.carrier` is a $(k_0, k_1)$-isomorphism if `h` is a
$(k_0, k_1)$-continuous bijection whose inverse is $(k_1, k_0)$-continuous. -/
def IsDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  _root_.SimpleGraph.Digital.IsDigitalIso X.graph Y.graph h

/-- Definitional unfolding of `IsDigitalIso`. -/
lemma isDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsDigitalIso X Y h = _root_.SimpleGraph.Digital.IsDigitalIso X.graph Y.graph h :=
  rfl

/-- Logical characterization of `IsDigitalIso`: `h` is bijective and both preserves and reflects
digital adjacency. -/
@[simp, grind =]
lemma isDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsDigitalIso X Y h ↔
      Function.Bijective h ∧
        ∀ x y : X.carrier, Y.graph.Adj (h x) (h y) ↔ X.graph.Adj x y := by
  rw [isDigitalIso_def, SimpleGraph.Digital.IsDigitalIso,
    PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ Iff.comm

/-- Equivalence of `IsDigitalIso` with the literal Definition 1 condition: `h` is a
$(k_0, k_1)$-continuous bijection admitting a $(k_1, k_0)$-continuous two-sided inverse. -/
theorem isDigitalIso_iff_bijective_and_inv_continuous (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsDigitalIso X Y h ↔
      Function.Bijective h ∧ IsDigitalContinuous X Y h ∧
        ∃ hInv : Y.carrier → X.carrier,
          Function.LeftInverse hInv h ∧ Function.RightInverse hInv h ∧
            IsDigitalContinuous Y X hInv := by
  rw [isDigitalIso_def];
    refine ⟨fun ⟨hb, hc, hi⟩ ↦ ?_, fun ⟨hb, hc, g, hl, hr, hg⟩ ↦ ⟨hb, hc, fun g' hl' _ ↦ ?_⟩⟩
  · obtain ⟨g, hl, hr⟩ :=
    Function.bijective_iff_has_inverse.mp hb; exact ⟨hb, hc, g, hl, hr, hi g hl hr⟩
  · exact (show g' = g from funext fun y ↦ by simpa only [hr y] using hl' (g y)) ▸ hg

/-- Every digital isomorphism is digitally continuous. -/
lemma IsDigitalIso.isDigitalContinuous {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsDigitalIso X Y h) :
    IsDigitalContinuous X Y h :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso.digitalContinuous hh

/-- The identity map on any digital image is a digital isomorphism. -/
lemma isDigitalIso_id (X : DigitalTopology.DigitalImage) : IsDigitalIso X X id :=
  PaperLib.SimpleGraph.Digital.isDigitalIso_id X.graph

/-- Composition of digital isomorphisms is a digital isomorphism. -/
theorem IsDigitalIso.comp {X Y Z : DigitalTopology.DigitalImage}
    {g : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier}
    (hg : IsDigitalIso Y Z g) (hf : IsDigitalIso X Y f) :
    IsDigitalIso X Z (g ∘ f) :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso.comp hg hf

/-- A digital isomorphism admits a two-sided inverse that is itself a digital isomorphism. -/
theorem IsDigitalIso.symm {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsDigitalIso X Y h) :
    ∃ hInv : Y.carrier → X.carrier,
      Function.LeftInverse hInv h ∧ Function.RightInverse hInv h ∧ IsDigitalIso Y X hInv := by
  obtain ⟨e, rfl⟩ := PaperLib.SimpleGraph.Digital.isDigitalIso_iff_exists_iso.mp hh
  exact ⟨e.symm, e.left_inv, e.right_inv, PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso e.symm⟩

/-- **Definition 1 ($k_0$-isomorphism)**: When `X` and `Y` share ambient dimension `n₀ = n₁` and
adjacency number `k₀ = k₁`, a $(k_0, k_1)$-isomorphism is called a $k_0$-isomorphism. -/
def IsSelfDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsDigitalIso X Y h

/-- Definitional unfolding of `IsSelfDigitalIso`. -/
lemma isSelfDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsSelfDigitalIso X Y h = (X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsDigitalIso X Y h) :=
  rfl

/-- Logical characterization of `IsSelfDigitalIso`. -/
@[simp, grind =]
lemma isSelfDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsSelfDigitalIso X Y h ↔ X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsDigitalIso X Y h :=
  Iff.rfl

end Papers.arxiv_2306_01235
