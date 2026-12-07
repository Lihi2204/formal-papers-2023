module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Limiting Sets in Digital
   Topology", arXiv:2302.01383 (v3), https://arxiv.org/abs/2302.01383v3. Original paper copyright
   (c) 2023 Laurence Boxer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.CycleRotation
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Limiting Sets, Diameter Bounds, Hyperspace Metrics, and Rigid Digital Images

This module formalizes Section 3 of Laurence Boxer, *"Limiting Sets in Digital Topology"*,
`arXiv:2302.01383v3`, under standard Lean axioms on canonical `SimpleGraph` and integer-lattice
`Combinatorics.Grid` carriers.

## Main declarations

- **Cold sets, $n$-maps, and limiting sets**: `IsSColdSet`, `IsColdSet`, `IsNMapOn`, `IsNMap`,
  `isNMap_iff_isNMapOn_univ`, `IsLimitingSet`, `IsMinimalLimitingSet`, `isNMap_zero_iff_eq_id`,
  `isLimitingSet_zero_zero_iff`, `isLimitingSet_zero_iff_isSColdSet`,
  `isNMap_one_iff_forall_adjOrEq`, `isLimitingSet_one_one_iff`, `isLimitingSet_diam`,
  `IsNMapOn.mono_set`, `IsLimitingSet.mono_params`, `IsNMap.comp`, `IsLimitingSet.isSColdSet`.
- **Intervals, planar rectangles, invariance, and covers**:
  `unitIntervalZero_isLimitingSet_zero_one`, `unitIntervalZero_not_isLimitingSet_zero_zero`,
  `unitIntervalEmpty_isLimitingSet_zero_one`, `unitIntervalZero_not_isMinimalLimitingSet_zero_one`,
  `unitIntervalEmpty_isMinimalLimitingSet_zero_one`,
  `unitIntervalZero_minimal_nonempty_limitingSet`, `intIntervalEndpoints_isLimitingSet`,
  `intIntervalEndpoints_isMinimalLimitingSet_iff`, `rect2DSet`, `rectBoundary_isColdSet_cuAdj_two`,
  `squareTwoSet`, `squareTwoCorners`, `squareTwoCorners_isColdSet`,
  `squareTwoCorners_isLimitingSet_zero_one`, `squareTwoExampleMap`,
  `squareTwoExampleMap_isDigitalContinuous`, `squareTwoExampleMap_isNMapOn_one`,
  `squareTwoExampleMap_isNMap_two`, `squareTwoExampleMap_dist_one_zero`,
  `squareTwoCorners_not_isLimitingSet_one_one`, `IsDigitalIso.isLimitingSet_image`,
  `IsDigitalIso.isLimitingSet_image_iff`, `IsDigitalIso.isMinimalLimitingSet_image`,
  `IsDigitalIso.isMinimalLimitingSet_image_iff`, `isNMap_add_two_mul_of_dist_cover`,
  `isLimitingSet_add_two_mul_of_dist_cover`, `isNMap_add_two_of_isDominatingSet`,
  `isLimitingSet_add_two_of_isDominatingSet`, `symmUnitIntervalAbsMap_witness`.
- **Diameter bounds and hyperspace metrics**: `dist_le_induce_dist`, `puncturedCycle_dist_witness`,
  `extrinsicDiam`, `extrinsicDiam_univ_eq_diam`, `diam_sub_two_mul_le_extrinsicDiam_range`,
  `extrinsicDiam_le_induce_diam`, `diam_sub_two_mul_le_induce_diam_range`,
  `diam_sub_two_mul_le_induce_diam_range_of_isDigitalContinuous`, `isLeast_hausdorffDist_of_finite`,
  `digitalContinuityAdmissible`, `bddBelow_digitalContinuityAdmissible`,
  `digitalContinuityAdmissible_nonempty`, `digitalContinuityDist`,
  `hausdorffDist_le_digitalContinuityDist`, `hausdorffDist_le_digitalContinuityDist_intGrid`,
  `graphHausdorffDist`, `graphHausdorffDist_univ_range_le_digitalContinuityDist`,
  `digitalContinuityDist_univ_range_le_of_isNMap`,
  `graphHausdorffDist_le_digitalContinuityDist_le_of_isNMap`.
- **Rigid digital images**: `IsRigidDigital`, `isRigidDigital_iff_forall_fun`,
  `IsRigidDigital.eq_id_of_isNMap_one`, `isRigidDigital_iff_forall_isNMap_one_eq_id`,
  `Iso.isRigidDigital_iff`, `rigidFigureTwoVert`, `rigidFigureTwoSet`, `rigidFigureTwoSet_ncard`,
  `rigidFigureTwo_connected`, `rigidFigureTwo_isRigidDigital`.

## Source correspondence

- §3.1: Def. 3.1, Def. 3.2,
  Rem. 3.3, Ex. 3.4, Prop. 3.5,
  Prop. 3.6, Prop. 3.7, Ex. 3.8
  (, Fig. 1 ), Thm. 3.9,
  Thm. 3.10, Cor. 3.11, Cor. 3.12, Ex. 3.13.
- §3.2: Lem. 3.14, Ex. 3.15, Thm. 3.16.
- §3.3: Prop. 3.17, Thm. 3.18.
- §3.4: Def. 3.19, Fig. 2, Prop. 3.20.

## Formalization Notes

- **Example 3.4** (`arXiv:2302.01383v3`, p. 4, lines 465–474): Definition 3.2 defines an
  $(m, n)$-limiting set for any subset $A \subseteq X$ (consistent with Proposition 3.5 at $a = b$,
  where $\{a\}$ fails minimality because $\emptyset \subset \{a\}$ is limiting). On
  $([0, 1]_{\mathbb{Z}}, c_1)$, the diameter is $1$, so every self-map is a $1$-map and $\emptyset$
  is a $(0, 1)$-limiting proper subset of $\{0\}$ (`unitIntervalEmpty_isLimitingSet_zero_one`,
  `unitIntervalZero_not_isMinimalLimitingSet_zero_one`). Thus $\emptyset$ is the minimal
  $(0, 1)$-limiting set (`unitIntervalEmpty_isMinimalLimitingSet_zero_one`), while $\{0\}$ is
  minimal among nonempty $(0, 1)$-limiting sets (`unitIntervalZero_minimal_nonempty_limitingSet`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01383

/-! ### 1. Definitions and Elementary Properties -/

section DefinitionsAndElementaryProps

variable {V W : Type*}

/-- A subset $A \subseteq V$ is an *$s$-cold set* for $G$ if every digitally continuous self-map
$g : V \to V$ fixing $A$ pointwise moves every vertex $x \in V$ by graph distance at most $s$. -/
def IsSColdSet (G : SimpleGraph V) (s : ℕ) (A : Set V) : Prop :=
  ∀ g : V → V, G.IsDigitalContinuous G g → (∀ a ∈ A, g a = a) → ∀ x : V, G.dist x (g x) ≤ s
/-- Definitional unfolding of `IsSColdSet`. -/
theorem isSColdSet_def (G : SimpleGraph V) (s : ℕ) (A : Set V) :
    IsSColdSet G s A = (∀ g : V → V, G.IsDigitalContinuous G g → (∀ a ∈ A, g a = a) →
      ∀ x : V, G.dist x (g x) ≤ s) := rfl
/-- Characterization of `IsSColdSet`. -/
@[simp, grind =] theorem isSColdSet_iff {G : SimpleGraph V} {s : ℕ} {A : Set V} :
    IsSColdSet G s A ↔ ∀ g : V → V, G.IsDigitalContinuous G g → (∀ a ∈ A, g a = a) →
      ∀ x : V, G.dist x (g x) ≤ s := Iff.rfl

/-- A subset $A \subseteq V$ is a *cold set* for $G$ if it is a $1$-cold set. -/
def IsColdSet (G : SimpleGraph V) (A : Set V) : Prop := IsSColdSet G 1 A
/-- Definitional unfolding of `IsColdSet`. -/
theorem isColdSet_def (G : SimpleGraph V) (A : Set V) : IsColdSet G A = IsSColdSet G 1 A := rfl
/-- Characterization of `IsColdSet` as `IsSColdSet G 1 A`. -/
@[simp, grind =] theorem isColdSet_iff {G : SimpleGraph V} {A : Set V} :
    IsColdSet G A ↔ IsSColdSet G 1 A := Iff.rfl

/-- The restriction $f|_A$ of $f : V \to V$ to $A \subseteq V$ is an *$n$-map* on $G$ if
`G.dist x (f x) ≤ n` for every `x ∈ A`. -/
def IsNMapOn (G : SimpleGraph V) (n : ℕ) (A : Set V) (f : V → V) : Prop :=
  ∀ x ∈ A, G.dist x (f x) ≤ n
/-- Definitional unfolding of `IsNMapOn`. -/
theorem isNMapOn_def (G : SimpleGraph V) (n : ℕ) (A : Set V) (f : V → V) :
    IsNMapOn G n A f = (∀ x ∈ A, G.dist x (f x) ≤ n) := rfl
/-- Characterization of `IsNMapOn`. -/
@[simp, grind =] theorem isNMapOn_iff {G : SimpleGraph V} {n : ℕ} {A : Set V} {f : V → V} :
    IsNMapOn G n A f ↔ ∀ x ∈ A, G.dist x (f x) ≤ n := Iff.rfl

/-- A self-map $f : V \to V$ is an *$n$-map* on $G$ if `G.dist x (f x) ≤ n` for every `x : V`. -/
def IsNMap (G : SimpleGraph V) (n : ℕ) (f : V → V) : Prop := ∀ x : V, G.dist x (f x) ≤ n
/-- Definitional unfolding of `IsNMap`. -/
theorem isNMap_def (G : SimpleGraph V) (n : ℕ) (f : V → V) :
    IsNMap G n f = (∀ x : V, G.dist x (f x) ≤ n) := rfl
/-- Characterization of `IsNMap`. -/
@[simp, grind =] theorem isNMap_iff {G : SimpleGraph V} {n : ℕ} {f : V → V} :
    IsNMap G n f ↔ ∀ x : V, G.dist x (f x) ≤ n := Iff.rfl
/-- Being an $n$-map on all of $V$ is equivalent to being an $n$-map on `Set.univ`. -/
theorem isNMap_iff_isNMapOn_univ {G : SimpleGraph V} {n : ℕ} {f : V → V} :
    IsNMap G n f ↔ IsNMapOn G n Set.univ f := by simp [IsNMap, IsNMapOn]

/-- A subset $A \subseteq V$ is an *$(m, n)$-limiting set* for $G$ (and $G$ is
*$(A, m, n)$-limited*) if every digitally continuous self-map $f : V \to V$ whose restriction to
$A$ is an $m$-map is globally an $n$-map. -/
def IsLimitingSet (G : SimpleGraph V) (A : Set V) (m n : ℕ) : Prop :=
  ∀ f : V → V, G.IsDigitalContinuous G f → IsNMapOn G m A f → IsNMap G n f
/-- Definitional unfolding of `IsLimitingSet`. -/
theorem isLimitingSet_def (G : SimpleGraph V) (A : Set V) (m n : ℕ) :
    IsLimitingSet G A m n =
      (∀ f : V → V, G.IsDigitalContinuous G f → IsNMapOn G m A f → IsNMap G n f) := rfl
/-- Characterization of `IsLimitingSet`. -/
@[simp, grind =] theorem isLimitingSet_iff {G : SimpleGraph V} {A : Set V} {m n : ℕ} :
    IsLimitingSet G A m n ↔
      ∀ f : V → V, G.IsDigitalContinuous G f → IsNMapOn G m A f → IsNMap G n f := Iff.rfl

/-- A subset $A \subseteq V$ is a *minimal $(m, n)$-limiting set* for $G$ if it is an
$(m, n)$-limiting set and no proper subset $A' \subset A$ is an $(m, n)$-limiting set for $G$. -/
def IsMinimalLimitingSet (G : SimpleGraph V) (A : Set V) (m n : ℕ) : Prop :=
  IsLimitingSet G A m n ∧ ∀ A' : Set V, A' ⊂ A → ¬ IsLimitingSet G A' m n
/-- Definitional unfolding of `IsMinimalLimitingSet`. -/
theorem isMinimalLimitingSet_def (G : SimpleGraph V) (A : Set V) (m n : ℕ) :
    IsMinimalLimitingSet G A m n =
      (IsLimitingSet G A m n ∧ ∀ A' : Set V, A' ⊂ A → ¬ IsLimitingSet G A' m n) := rfl
/-- Characterization of `IsMinimalLimitingSet`. -/
@[simp, grind =] theorem isMinimalLimitingSet_iff {G : SimpleGraph V} {A : Set V} {m n : ℕ} :
    IsMinimalLimitingSet G A m n ↔
      IsLimitingSet G A m n ∧ ∀ A' : Set V, A' ⊂ A → ¬ IsLimitingSet G A' m n := Iff.rfl

private lemma dist_map_le_of_reachable {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (hf : G.IsDigitalContinuous H f) {x y : V} (hr : G.Reachable x y) :
    H.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  let dmap : SimpleGraph.DigitalMap G H := ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩
  exact (SimpleGraph.dist_le (w.toDigitalPath.map dmap).toWalk).trans
    ((SimpleGraph.DigitalPath.length_toWalk_le _).trans_eq hw)

/-- On a connected graph $G$, a self-map $f : V \to V$ is a $0$-map if and only if $f = \mathrm{id}$
(valid even without assuming $f$ is digitally continuous). -/
theorem isNMap_zero_iff_eq_id {G : SimpleGraph V} (hG : G.Connected) {f : V → V} :
    IsNMap G 0 f ↔ f = id := by
  refine ⟨fun hf ↦ funext fun x ↦ ?_, ?_⟩
  · exact (hG.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hf x))).symm
  · rintro rfl x; simp

/-- On a connected graph $G$, $G$ is $(A, 0, 0)$-limited if and only if $A$ is a freezing set for
$G$ (every digitally continuous self-map fixing $A$ pointwise equals $\mathrm{id}$). -/
theorem isLimitingSet_zero_zero_iff {G : SimpleGraph V} (hG : G.Connected) {A : Set V} :
    IsLimitingSet G A 0 0 ↔
      ∀ f : V → V, G.IsDigitalContinuous G f → (∀ a ∈ A, f a = a) → f = id := by
  refine ⟨fun hlim f hf hfix ↦ ?_, fun hfreeze f hf hf0 ↦ ?_⟩
  · refine (isNMap_zero_iff_eq_id hG).mp (hlim f hf fun a ha ↦ ?_)
    rw [hfix a ha, SimpleGraph.dist_self]
  · refine (isNMap_zero_iff_eq_id hG).mpr (hfreeze f hf fun a ha ↦ ?_)
    exact (hG.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hf0 a ha))).symm

/-- On a connected graph $G$, $G$ is $(A, 0, s)$-limited if and only if $A$ is an $s$-cold set for
$G$. -/
theorem isLimitingSet_zero_iff_isSColdSet {G : SimpleGraph V} (hG : G.Connected) {A : Set V}
    {s : ℕ} : IsLimitingSet G A 0 s ↔ IsSColdSet G s A := by
  refine ⟨fun hlim g hg hfix x ↦ hlim g hg (fun a ha ↦ ?_) x,
    fun hcold f hf hf0 x ↦ hcold f hf (fun a ha ↦ ?_) x⟩
  · rw [hfix a ha, SimpleGraph.dist_self]
  · exact (hG.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hf0 a ha))).symm

private lemma dist_le_one_of_adjOrEq {G : SimpleGraph V} {u v : V} (h : G.AdjOrEq u v) :
    G.dist u v ≤ 1 := by
  rcases SimpleGraph.adjOrEq_iff.mp h with hadj | rfl
  · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
  · simp

/-- On a connected graph $G$, a self-map $f : V \to V$ is a $1$-map if and only if every vertex
$x \in V$ is an approximate fixed point of $f$ (`G.AdjOrEq (f x) x`), valid even without assuming
digital continuity of $f$. -/
theorem isNMap_one_iff_forall_adjOrEq {G : SimpleGraph V} (hG : G.Connected) {f : V → V} :
    IsNMap G 1 f ↔ ∀ x : V, G.AdjOrEq (f x) x := by
  refine ⟨fun hf x ↦ ?_, fun hf x ↦ dist_le_one_of_adjOrEq (SimpleGraph.adjOrEq_symm (hf x))⟩
  have hed : G.edist x (f x) ≤ 1 := by
    rw [← (hG x (f x)).coe_dist_eq_edist]
    exact_mod_cast hf x
  rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hed with hadj | hEq
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj.symm)
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr hEq.symm)

/-- On a connected graph $G$, $G$ is $(A, 1, 1)$-limited if and only if every digitally continuous
self-map whose restriction to $A$ is a $1$-map has every vertex as an approximate fixed point. -/
theorem isLimitingSet_one_one_iff {G : SimpleGraph V} (hG : G.Connected) {A : Set V} :
    IsLimitingSet G A 1 1 ↔
      ∀ f : V → V, G.IsDigitalContinuous G f → IsNMapOn G 1 A f →
        ∀ x : V, G.AdjOrEq (f x) x := by
  simp only [IsLimitingSet, isNMap_one_iff_forall_adjOrEq hG]

/-- Every finite connected graph $G$ is $(A, m, \mathrm{diam}(G))$-limited for every subset
$A \subseteq V$ and every $m \in \mathbb{N}$ (holding without requiring $A \neq \emptyset$ or
$m \le \mathrm{diam}(G)$). -/
theorem isLimitingSet_diam [Finite V] {G : SimpleGraph V} (hG : G.Connected) (A : Set V) (m : ℕ) :
    IsLimitingSet G A m G.diam :=
  fun _ _ _ _ ↦ G.dist_le_diam hG.ediam_ne_top

/-- Subset monotonicity of `IsNMapOn` (holding for arbitrary functions $f : V \to V$). -/
theorem IsNMapOn.mono_set {G : SimpleGraph V} {m : ℕ} {A' A : Set V} {f : V → V}
    (hsub : A' ⊆ A) (hf : IsNMapOn G m A f) : IsNMapOn G m A' f :=
  fun x hx ↦ hf x (hsub hx)

/-- Parameter monotonicity of `IsLimitingSet`: if $G$ is $(A, m_0, n_0)$-limited with
$m_1 \le m_0$ and $n_0 \le n_1$, then $G$ is $(A, m_1, n_1)$-limited. -/
theorem IsLimitingSet.mono_params {G : SimpleGraph V} {A : Set V} {m₀ n₀ m₁ n₁ : ℕ}
    (hm : m₁ ≤ m₀) (hn : n₀ ≤ n₁) (hlim : IsLimitingSet G A m₀ n₀) :
    IsLimitingSet G A m₁ n₁ :=
  fun f hcont hf x ↦ (hlim f hcont (fun a ha ↦ (hf a ha).trans hm) x).trans hn

/-- Composition of an $n_1$-map and an $n_2$-map on a connected graph $G$ is an $(n_1 + n_2)$-map
(holding even without assuming digital continuity of the two maps). -/
theorem IsNMap.comp {G : SimpleGraph V} (hG : G.Connected) {n₁ n₂ : ℕ} {f₁ f₂ : V → V}
    (hf₁ : IsNMap G n₁ f₁) (hf₂ : IsNMap G n₂ f₂) : IsNMap G (n₁ + n₂) (f₂ ∘ f₁) :=
  fun x ↦ (hG.dist_triangle (u := x) (v := f₁ x) (w := f₂ (f₁ x))).trans
    (Nat.add_le_add (hf₁ x) (hf₂ (f₁ x)))

/-- Every $(m, n)$-limiting set for $G$ is an $n$-cold set for $G$ (holding without requiring
connectedness of $G$, $A \neq \emptyset$, or $m \le n$). -/
theorem IsLimitingSet.isSColdSet {G : SimpleGraph V} {A : Set V} {m n : ℕ}
    (hlim : IsLimitingSet G A m n) : IsSColdSet G n A := by
  refine fun g hg hfix x ↦ hlim g hg (fun a ha ↦ ?_) x
  rw [hfix a ha, SimpleGraph.dist_self]; exact Nat.zero_le m

end DefinitionsAndElementaryProps

/-! ### 2. Digital Intervals and the Unit-Interval Minimality Analysis -/

section Intervals

private lemma dist_induce_intInterval (a b : ℤ) (x y : Combinatorics.Grid.intInterval a b) :
    ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval a b)).dist x y =
      (x.1 0 - y.1 0).natAbs := by
  let e := Combinatorics.Grid.intIntervalIsoPathGraph a b
  rw [← e.dist_eq x y, SimpleGraph.dist_pathGraph_eq_natDist]
  obtain ⟨hxa, _⟩ := x.2; obtain ⟨hya, _⟩ := y.2
  simp only [e, Combinatorics.Grid.intIntervalIsoPathGraph_apply, Nat.dist]; omega

/-- The point $0 \in [0, 1]_{\mathbb{Z}}$. -/
def unitIntervalZeroPt : Combinatorics.Grid.intInterval 0 1 :=
  ⟨fun _ ↦ 0, by simp⟩

/-- The point $1 \in [0, 1]_{\mathbb{Z}}$. -/
def unitIntervalOnePt : Combinatorics.Grid.intInterval 0 1 :=
  ⟨fun _ ↦ 1, by simp⟩

/-- On $([0, 1]_{\mathbb{Z}}, c_1)$, the singleton $\{0\}$ is a $(0, 1)$-limiting set. -/
theorem unitIntervalZero_isLimitingSet_zero_one :
    IsLimitingSet
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1))
      {unitIntervalZeroPt} 0 1 := by
  intro f _ _ x; rw [dist_induce_intInterval]
  obtain ⟨hx0, hx1⟩ := x.2; obtain ⟨hf0, hf1⟩ := (f x).2; omega

/-- On $([0, 1]_{\mathbb{Z}}, c_1)$, the singleton $\{0\}$ is not a $(0, 0)$-limiting set,
witnessed by the constant $c_1$-continuous map sending every point to $0$. -/
theorem unitIntervalZero_not_isLimitingSet_zero_zero :
    ¬ IsLimitingSet
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1))
      {unitIntervalZeroPt} 0 0 := by
  intro hlim
  let G01 := (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1)
  have h0 : IsNMapOn G01 0 {unitIntervalZeroPt} (fun _ ↦ unitIntervalZeroPt) := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, SimpleGraph.dist_self]
  have h1 := hlim (fun _ ↦ unitIntervalZeroPt)
    (SimpleGraph.isDigitalContinuous_const G01 G01 unitIntervalZeroPt) h0 unitIntervalOnePt
  rw [dist_induce_intInterval] at h1
  simp [unitIntervalOnePt, unitIntervalZeroPt] at h1

/-- On $([0, 1]_{\mathbb{Z}}, c_1)$, the empty set $\emptyset$ is already a $(0, 1)$-limiting
set because the interval has diameter $1$. -/
theorem unitIntervalEmpty_isLimitingSet_zero_one :
    IsLimitingSet
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1))
      ∅ 0 1 := by
  intro f _ _ x; rw [dist_induce_intInterval]
  obtain ⟨hx0, hx1⟩ := x.2; obtain ⟨hf0, hf1⟩ := (f x).2; omega

/-- Because $\emptyset \subset \{0\}$ is $(0, 1)$-limiting on $([0, 1]_{\mathbb{Z}}, c_1)$,
$\{0\}$ is not a minimal $(0, 1)$-limiting set under the unrestricted subset definition. -/
theorem unitIntervalZero_not_isMinimalLimitingSet_zero_one :
    ¬ IsMinimalLimitingSet
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1))
      {unitIntervalZeroPt} 0 1 :=
  fun hmin ↦ hmin.2 ∅ (Set.empty_ssubset.mpr ⟨unitIntervalZeroPt, rfl⟩)
    unitIntervalEmpty_isLimitingSet_zero_one

/-- Sharp repair (unrestricted subsets): $\emptyset$ is the minimal $(0, 1)$-limiting set for
$([0, 1]_{\mathbb{Z}}, c_1)$. -/
theorem unitIntervalEmpty_isMinimalLimitingSet_zero_one :
    IsMinimalLimitingSet
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1))
      ∅ 0 1 :=
  ⟨unitIntervalEmpty_isLimitingSet_zero_one, fun A' hss _ ↦ hss.2 (Set.empty_subset A')⟩

/-- Sharp repair (nonempty subsets): $\{0\}$ is minimal among nonempty $(0, 1)$-limiting sets for
$([0, 1]_{\mathbb{Z}}, c_1)$. -/
theorem unitIntervalZero_minimal_nonempty_limitingSet :
    let G01 := (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval 0 1)
    IsLimitingSet G01 {unitIntervalZeroPt} 0 1 ∧
      ∀ A' : Set (Combinatorics.Grid.intInterval 0 1), A'.Nonempty →
        A' ⊂ {unitIntervalZeroPt} → ¬ IsLimitingSet G01 A' 0 1 := by
  refine ⟨unitIntervalZero_isLimitingSet_zero_one, fun A' ⟨x, hx⟩ hss _ ↦ ?_⟩
  have hxEq : x = unitIntervalZeroPt := hss.1 hx
  exact hss.2 fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, ← hxEq]; exact hx

/-- For any integer interval $X = [a, b]_{\mathbb{Z}}$ under $c_1$-adjacency and its endpoint set
$A = \{x \in X \mid x_0 = a \vee x_0 = b\}$, $(X, c_1)$ is $(A, m, m)$-limited for every
$m \in \mathbb{N}$ (holding without requiring $a \le b$). -/
theorem intIntervalEndpoints_isLimitingSet (a b : ℤ) (m : ℕ) :
    let G := (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval a b)
    let A : Set (Combinatorics.Grid.intInterval a b) := {x | x.1 0 = a ∨ x.1 0 = b}
    IsLimitingSet G A m m := by
  intro G A f hf hfA x
  obtain ⟨hxa, hxb⟩ := x.2
  have hab : a ≤ b := hxa.trans hxb
  let pa : Combinatorics.Grid.intInterval a b := ⟨fun _ ↦ a, ⟨le_rfl, hab⟩⟩
  let pb : Combinatorics.Grid.intInterval a b := ⟨fun _ ↦ b, ⟨hab, le_rfl⟩⟩
  have hpa0 : pa.1 0 = a := rfl
  have hpb0 : pb.1 0 = b := rfl
  have hconn : G.Connected := SimpleGraph.intIntervalDigitalImage_connected a b hab
  have hfa : (a - (f pa).1 0).natAbs ≤ m := by
    have h := hfA pa (Or.inl rfl); change G.dist pa (f pa) ≤ m at h; dsimp only [G] at h
    rwa [dist_induce_intInterval, hpa0] at h
  have hfb : (b - (f pb).1 0).natAbs ≤ m := by
    have h := hfA pb (Or.inr rfl); change G.dist pb (f pb) ≤ m at h; dsimp only [G] at h
    rwa [dist_induce_intInterval, hpb0] at h
  have hlip_a : ((f x).1 0 - (f pa).1 0).natAbs ≤ (x.1 0 - a).natAbs := by
    have h := dist_map_le_of_reachable hf (hconn.preconnected x pa); dsimp only [G] at h
    rwa [dist_induce_intInterval, dist_induce_intInterval, hpa0] at h
  have hlip_b : ((f x).1 0 - (f pb).1 0).natAbs ≤ (x.1 0 - b).natAbs := by
    have h := dist_map_le_of_reachable hf (hconn.preconnected x pb); dsimp only [G] at h
    rwa [dist_induce_intInterval, dist_induce_intInterval, hpb0] at h
  dsimp only [G]; rw [dist_induce_intInterval]; omega

/-- For $a \le b$, the endpoint set $A = \{x \in [a, b]_{\mathbb{Z}} \mid x_0 = a \vee x_0 = b\}$
is a minimal $(m, m)$-limiting set for $([a, b]_{\mathbb{Z}}, c_1)$ if and only if $m < b - a$. -/
theorem intIntervalEndpoints_isMinimalLimitingSet_iff {a b : ℤ} (hab : a ≤ b) (m : ℕ) :
    let G := (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval a b)
    let A : Set (Combinatorics.Grid.intInterval a b) := {x | x.1 0 = a ∨ x.1 0 = b}
    IsMinimalLimitingSet G A m m ↔ (m : ℤ) < b - a := by
  intro G A
  let pa : Combinatorics.Grid.intInterval a b := ⟨fun _ ↦ a, ⟨le_rfl, hab⟩⟩
  let pb : Combinatorics.Grid.intInterval a b := ⟨fun _ ↦ b, ⟨hab, le_rfl⟩⟩
  have hpa : pa ∈ A := Or.inl rfl
  constructor
  · intro hmin; by_contra hle; push Not at hle
    have hempty_lim : IsLimitingSet G ∅ m m := fun f _ _ x ↦ by
      dsimp only [G]; rw [dist_induce_intInterval]
      obtain ⟨_, _⟩ := x.2; obtain ⟨_, _⟩ := (f x).2; omega
    exact hmin.2 ∅ (Set.empty_ssubset.mpr ⟨pa, hpa⟩) hempty_lim
  · intro hlt
    refine ⟨intIntervalEndpoints_isLimitingSet a b m, fun A' hss hlim' ↦ ?_⟩
    have hnot_both : ¬ (pa ∈ A' ∧ pb ∈ A') := by
      rintro ⟨ha', hb'⟩; refine hss.2 fun x hx ↦ ?_
      rcases hx with hx0 | hx0
      · exact (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0) : x = pa) ▸ ha'
      · exact (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0) : x = pb) ▸ hb'
    have test_const : ∀ (p q : Combinatorics.Grid.intInterval a b),
        (∀ x ∈ A', x = p) → ((p.1 0 - q.1 0).natAbs ≤ m) := by
      intro p q hall
      have hA' : IsNMapOn G m A' (fun _ ↦ p) := fun x hx ↦ by
        rw [hall x hx, SimpleGraph.dist_self]; exact Nat.zero_le m
      have hd := hlim' (fun _ ↦ p) (SimpleGraph.isDigitalContinuous_const G G p) hA' q
      dsimp only [G] at hd; rw [dist_induce_intInterval] at hd; omega
    by_cases ha' : pa ∈ A'
    · have hb' : pb ∉ A' := fun hb' ↦ hnot_both ⟨ha', hb'⟩
      have hd := test_const pa pb fun x hx ↦ by
        rcases hss.1 hx with hx0 | hx0
        · exact Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0)
        · exact (hb' ((Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0) :
            x = pb) ▸ hx)).elim
      dsimp only [pa, pb] at hd; omega
    · have hd := test_const pb pa fun x hx ↦ by
        rcases hss.1 hx with hx0 | hx0
        · exact (ha' ((Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0) :
            x = pa) ▸ hx)).elim
        · exact Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0)
      dsimp only [pa, pb] at hd; omega

end Intervals

/-! ### 3. Planar Rectangles under $c_2$-Adjacency and Corner Separation -/

section PlanarRectangles

private def vec2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b
@[simp] private lemma vec2_zero (a b : ℤ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℤ) : vec2 a b 1 = b := rfl

/-- Point set of the planar rectangle $[0, m]_{\mathbb{Z}} \times [0, n]_{\mathbb{Z}}$. -/
def rect2DSet (m n : ℕ) : Set (Fin 2 → ℤ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ m ∧ 0 ≤ x 1 ∧ x 1 ≤ n}

private def intStepToward (u v : ℤ) : ℤ :=
  if u < v then u + 1 else if v < u then u - 1 else u

private lemma intStepToward_bounds {u v hi : ℤ} (hu : 0 ≤ u ∧ u ≤ hi) (hv : 0 ≤ v ∧ v ≤ hi) :
    0 ≤ intStepToward u v ∧ intStepToward u v ≤ hi := by
  dsimp only [intStepToward]; split_ifs <;> omega

private lemma intStepToward_diff_le (u v : ℤ) : (u - intStepToward u v).natAbs ≤ 1 := by
  dsimp only [intStepToward]; split_ifs <;> omega

private lemma intStepToward_natAbs (u v : ℤ) :
    (intStepToward u v - v).natAbs = (u - v).natAbs - 1 := by
  dsimp only [intStepToward]; split_ifs <;> omega

private lemma exists_walk_rect2D_length_le (m n : ℕ) :
    ∀ (k : ℕ) (u v : rect2DSet m n), Combinatorics.Grid.intLInfDist u.1 v.1 ≤ k →
      ∃ w : ((Combinatorics.Grid.cuAdjGraph 2 2).induce (rect2DSet m n)).Walk u v, w.length ≤ k
  | 0, u, v, hk => by
      have hEq : u = v := Subtype.ext
        (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk))
      subst hEq; exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | k + 1, u, v, hk => by
      by_cases h0 : u = v
      · subst h0; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
      · let nextVec : Fin 2 → ℤ := fun i ↦ intStepToward (u.1 i) (v.1 i)
        have hmem : nextVec ∈ rect2DSet m n := by
          obtain ⟨hu0a, hu0b, hu1a, hu1b⟩ := u.2; obtain ⟨hv0a, hv0b, hv1a, hv1b⟩ := v.2
          exact ⟨(intStepToward_bounds ⟨hu0a, hu0b⟩ ⟨hv0a, hv0b⟩).1,
            (intStepToward_bounds ⟨hu0a, hu0b⟩ ⟨hv0a, hv0b⟩).2,
            (intStepToward_bounds ⟨hu1a, hu1b⟩ ⟨hv1a, hv1b⟩).1,
            (intStepToward_bounds ⟨hu1a, hu1b⟩ ⟨hv1a, hv1b⟩).2⟩
        let u' : rect2DSet m n := ⟨nextVec, hmem⟩
        have hne_uv : u.1 ≠ v.1 := fun h ↦ h0 (Subtype.ext h)
        have hpos : 0 < Combinatorics.Grid.intLInfDist u.1 v.1 :=
          Nat.pos_of_ne_zero fun hz ↦ hne_uv (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp hz)
        have hstep_adj :
            ((Combinatorics.Grid.cuAdjGraph 2 2).induce (rect2DSet m n)).Adj u u' := by
          rw [SimpleGraph.induce_adj,
            Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl,
            Combinatorics.Grid.intStarGraph_adj_iff]
          refine le_antisymm
            (Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ intStepToward_diff_le _ _) ?_
          obtain ⟨i, hi⟩ :=
            Combinatorics.Grid.exists_natAbs_eq_intLInfNorm (by decide) (u.1 - v.1)
          rw [← Combinatorics.Grid.intLInfDist_def] at hi
          have hne_i : u.1 i ≠ v.1 i := fun hEq_i ↦ by
            rw [Pi.sub_apply, hEq_i, sub_self, Int.natAbs_zero] at hi; omega
          have hdiff1 : (u.1 i - nextVec i).natAbs = 1 := by
            dsimp only [nextVec, intStepToward]; split_ifs <;> omega
          exact hdiff1 ▸ Combinatorics.Grid.natAbs_le_intLInfNorm (u.1 - u'.1) i
        have hrem : Combinatorics.Grid.intLInfDist u'.1 v.1 ≤ k := by
          rw [Combinatorics.Grid.intLInfDist_le_iff]; intro i
          have hle_i := (Combinatorics.Grid.natAbs_le_intLInfNorm (u.1 - v.1) i).trans hk
          rw [Pi.sub_apply] at hle_i
          have hdec := intStepToward_natAbs (u.1 i) (v.1 i)
          dsimp only [u', nextVec]; omega
        obtain ⟨w', hw'⟩ := exists_walk_rect2D_length_le m n k u' v hrem
        exact ⟨SimpleGraph.Walk.cons hstep_adj w', Nat.succ_le_succ hw'⟩

private lemma connected_rect2D (m n : ℕ) :
    ((Combinatorics.Grid.cuAdjGraph 2 2).induce (rect2DSet m n)).Connected where
  preconnected u v := by
    obtain ⟨w, _⟩ :=
      exists_walk_rect2D_length_le m n (Combinatorics.Grid.intLInfDist u.1 v.1) u v le_rfl
    exact ⟨w⟩
  nonempty := ⟨⟨vec2 0 0, by simp [rect2DSet]⟩⟩

private lemma dist_rect2D (m n : ℕ) (u v : rect2DSet m n) :
    ((Combinatorics.Grid.cuAdjGraph 2 2).induce (rect2DSet m n)).dist u v =
      Combinatorics.Grid.intLInfDist u.1 v.1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_rect2D_length_le m n
      (Combinatorics.Grid.intLInfDist u.1 v.1) u v le_rfl
    exact (SimpleGraph.dist_le w).trans hw
  · obtain ⟨w, hw⟩ := (connected_rect2D m n).exists_walk_length_eq_dist u v
    rw [← hw]; clear hw
    induction w with
    | nil => simp
    | @cons a b c hadj w' ih =>
        have hadj_star : Combinatorics.Grid.intLInfDist a.1 b.1 = 1 := by
          have h := hadj
          rwa [SimpleGraph.induce_adj,
            Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl,
            Combinatorics.Grid.intStarGraph_adj_iff] at h
        calc
          Combinatorics.Grid.intLInfDist a.1 c.1
            ≤ Combinatorics.Grid.intLInfDist a.1 b.1 + Combinatorics.Grid.intLInfDist b.1 c.1 :=
              Combinatorics.Grid.intLInfDist_triangle a.1 b.1 c.1
          _ ≤ 1 + w'.length := by rw [hadj_star]; omega
          _ = (SimpleGraph.Walk.cons hadj w').length := by simp [Nat.add_comm]

private lemma rect2D_edge_coord_le {m n : ℕ} {A : Set (rect2DSet m n)}
    {g : rect2DSet m n → rect2DSet m n} (hfix : ∀ a ∈ A, g a = a)
    (hlip : ∀ u v : rect2DSet m n,
      Combinatorics.Grid.intLInfDist (g u).1 (g v).1 ≤ Combinatorics.Grid.intLInfDist u.1 v.1)
    (b b' : rect2DSet m n) (hor_mem : b ∈ A ∨ b' ∈ A)
    (hdist1 : Combinatorics.Grid.intLInfDist b.1 b'.1 ≤ 1) (i : Fin 2)
    (heq_i : b'.1 i = b.1 i) : ((g b).1 i - b.1 i).natAbs ≤ 1 := by
  rcases hor_mem with hbA | hb'A
  · rw [hfix b hbA]; simp
  · have hd : Combinatorics.Grid.intLInfDist (g b).1 b'.1 ≤ 1 := by
      rw [← hfix b' hb'A]; exact (hlip b b').trans hdist1
    have hci := Combinatorics.Grid.intLInfDist_le_iff.mp hd i
    rwa [heq_i] at hci

/-- On $X = [0, m]_{\mathbb{Z}} \times [0, n]_{\mathbb{Z}}$ with $1 \le m$ and $1 \le n$, if no
pair of $c_1$-adjacent boundary vertices of $X$ both lie outside $A$, then $A$ is a $1$-cold set
for $(X, c_2)$ (holding without requiring $A \subseteq \mathrm{Bd}(X)$, since `IsSColdSet` is
upward-monotone in $A$). -/
theorem rectBoundary_isColdSet_cuAdj_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Set (rect2DSet m n))
    (hno_adj : ∀ x y : rect2DSet m n,
      (x.1 0 = 0 ∨ x.1 0 = m ∨ x.1 1 = 0 ∨ x.1 1 = n) →
      (y.1 0 = 0 ∨ y.1 0 = m ∨ y.1 1 = 0 ∨ y.1 1 = n) →
      (Combinatorics.Grid.cuAdjGraph 2 1).Adj x.1 y.1 → x ∈ A ∨ y ∈ A) :
    IsColdSet ((Combinatorics.Grid.cuAdjGraph 2 2).induce (rect2DSet m n)) A := by
  have hconn := connected_rect2D m n
  intro g hg hfix x
  obtain ⟨hx0a, hx0b, hx1a, hx1b⟩ := x.2
  have hlip : ∀ u v : rect2DSet m n,
      Combinatorics.Grid.intLInfDist (g u).1 (g v).1 ≤
        Combinatorics.Grid.intLInfDist u.1 v.1 := fun u v ↦ by
    simpa only [dist_rect2D] using dist_map_le_of_reachable hg (hconn.preconnected u v)
  let u' : ℤ := if x.1 0 = 0 then 1 else x.1 0 - 1
  let v' : ℤ := if x.1 1 = 0 then 1 else x.1 1 - 1
  have hu'_bds : 0 ≤ u' ∧ u' ≤ m := by dsimp [u']; split_ifs <;> omega
  have hv'_bds : 0 ≤ v' ∧ v' ≤ n := by dsimp [v']; split_ifs <;> omega
  have hu'_diff : (x.1 0 - u').natAbs = 1 := by dsimp [u']; split_ifs <;> omega
  have hv'_diff : (x.1 1 - v').natAbs = 1 := by dsimp [v']; split_ifs <;> omega
  let p_bot : rect2DSet m n := ⟨vec2 (x.1 0) 0, ⟨hx0a, hx0b, le_rfl, by simp⟩⟩
  let q_bot : rect2DSet m n := ⟨vec2 u' 0, ⟨hu'_bds.1, hu'_bds.2, le_rfl, by simp⟩⟩
  let p_top : rect2DSet m n := ⟨vec2 (x.1 0) n, ⟨hx0a, hx0b, by simp, le_rfl⟩⟩
  let q_top : rect2DSet m n := ⟨vec2 u' n, ⟨hu'_bds.1, hu'_bds.2, by simp, le_rfl⟩⟩
  let p_left : rect2DSet m n := ⟨vec2 0 (x.1 1), ⟨le_rfl, by simp, hx1a, hx1b⟩⟩
  let q_left : rect2DSet m n := ⟨vec2 0 v', ⟨le_rfl, by simp, hv'_bds.1, hv'_bds.2⟩⟩
  let p_right : rect2DSet m n := ⟨vec2 m (x.1 1), ⟨by simp, le_rfl, hx1a, hx1b⟩⟩
  let q_right : rect2DSet m n := ⟨vec2 m v', ⟨by simp, le_rfl, hv'_bds.1, hv'_bds.2⟩⟩
  have hadj_horiz : ∀ y0 : ℤ,
      (Combinatorics.Grid.cuAdjGraph 2 1).Adj (vec2 (x.1 0) y0) (vec2 u' y0) := fun y0 ↦ by
    rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
    simp [hu'_diff]
  have hadj_vert : ∀ x0 : ℤ,
      (Combinatorics.Grid.cuAdjGraph 2 1).Adj (vec2 x0 (x.1 1)) (vec2 x0 v') := fun x0 ↦ by
    rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
    simp [hv'_diff]
  have hlinf_horiz : ∀ y0 : ℤ,
      Combinatorics.Grid.intLInfDist (vec2 (x.1 0) y0) (vec2 u' y0) ≤ 1 := fun y0 ↦ by
    rw [Combinatorics.Grid.intLInfDist_le_iff]; intro i; fin_cases i <;> simp [hu'_diff]
  have hlinf_vert : ∀ x0 : ℤ,
      Combinatorics.Grid.intLInfDist (vec2 x0 (x.1 1)) (vec2 x0 v') ≤ 1 := fun x0 ↦ by
    rw [Combinatorics.Grid.intLInfDist_le_iff]; intro i; fin_cases i <;> simp [hv'_diff]
  have hbot := rect2D_edge_coord_le hfix hlip p_bot q_bot
    (hno_adj p_bot q_bot (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
      (hadj_horiz 0)) (hlinf_horiz 0) 1 rfl
  have htop := rect2D_edge_coord_le hfix hlip p_top q_top
    (hno_adj p_top q_top (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      (hadj_horiz n)) (hlinf_horiz n) 1 rfl
  have hleft := rect2D_edge_coord_le hfix hlip p_left q_left
    (hno_adj p_left q_left (Or.inl rfl) (Or.inl rfl) (hadj_vert 0)) (hlinf_vert 0) 0 rfl
  have hright := rect2D_edge_coord_le hfix hlip p_right q_right
    (hno_adj p_right q_right (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (hadj_vert m))
    (hlinf_vert m) 0 rfl
  have hproj : ∀ (p : rect2DSet m n) (i : Fin 2) (k : ℕ),
      Combinatorics.Grid.intLInfDist x.1 p.1 ≤ k → ((g x).1 i - (g p).1 i).natAbs ≤ k :=
    fun p i k hd ↦ (Combinatorics.Grid.natAbs_le_intLInfNorm ((g x).1 - (g p).1) i).trans
      ((hlip x p).trans hd)
  have hy_up := hproj p_bot 1 (x.1 1).natAbs
    (Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> simp [p_bot])
  have hy_dn := hproj p_top 1 (x.1 1 - n).natAbs
    (Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> simp [p_top])
  have hx_lt := hproj p_left 0 (x.1 0).natAbs
    (Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> simp [p_left])
  have hx_rt := hproj p_right 0 (x.1 0 - m).natAbs
    (Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> simp [p_right])
  have hp_bot1 : p_bot.1 1 = 0 := rfl
  have hp_top1 : p_top.1 1 = n := rfl
  have hp_left0 : p_left.1 0 = 0 := rfl
  have hp_right0 : p_right.1 0 = m := rfl
  rw [hp_bot1] at hbot; rw [hp_top1] at htop; rw [hp_left0] at hleft; rw [hp_right0] at hright
  rw [dist_rect2D, Combinatorics.Grid.intLInfDist_le_iff]
  intro i; fin_cases i
  · change (x.1 0 - (g x).1 0).natAbs ≤ 1; omega
  · change (x.1 1 - (g x).1 1).natAbs ≤ 1; omega

/-- The $3 \times 3$ planar digital square $X = [0, 2]_{\mathbb{Z}}^2$. -/
abbrev squareTwoSet : Set (Fin 2 → ℤ) := rect2DSet 2 2

/-- The four-corner set $A = \{(0,0), (0,2), (2,0), (2,2)\} \subseteq [0, 2]_{\mathbb{Z}}^2$. -/
def squareTwoCorners : Set squareTwoSet :=
  {x | (x.1 0 = 0 ∨ x.1 0 = 2) ∧ (x.1 1 = 0 ∨ x.1 1 = 2)}

/-- On $([0, 2]_{\mathbb{Z}}^2, c_2)$, the four-corner set is a $1$-cold set. -/
theorem squareTwoCorners_isColdSet :
    IsColdSet ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet) squareTwoCorners := by
  refine rectBoundary_isColdSet_cuAdj_two (by decide) (by decide) squareTwoCorners ?_
  intro x y hx hy hadj
  rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two] at hadj
  obtain ⟨hx0a, hx0b, hx1a, hx1b⟩ := x.2
  obtain ⟨hy0a, hy0b, hy1a, hy1b⟩ := y.2
  simp only [squareTwoCorners, Set.mem_ofPred_eq, Nat.cast_ofNat] at *
  dsimp only [Pi.sub_apply] at hadj
  by_contra hnone; push Not at hnone; omega

/-- On $([0, 2]_{\mathbb{Z}}^2, c_2)$, the four-corner set is a $(0, 1)$-limiting set. -/
theorem squareTwoCorners_isLimitingSet_zero_one :
    IsLimitingSet ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet)
      squareTwoCorners 0 1 :=
  (isLimitingSet_zero_iff_isSColdSet (connected_rect2D 2 2)).mpr squareTwoCorners_isColdSet

/-- Explicit $c_2$-continuous $2$-map on $[0, 2]_{\mathbb{Z}}^2$ moving $(0, 0) \mapsto (0, 1)$,
$(2, 0) \mapsto (2, 1)$, $(1, 0) \mapsto (1, 2)$, and fixing all points with $y > 0$. -/
def squareTwoExampleMap (x : squareTwoSet) : squareTwoSet :=
  if 0 < x.1 1 then x
  else if x.1 0 = 1 then ⟨fun i ↦ if i = 0 then 1 else 2, by simp [squareTwoSet, rect2DSet]⟩
  else ⟨fun i ↦ if i = 0 then x.1 0 else 1, ⟨x.2.1, x.2.2.1, by simp, by simp⟩⟩

/-- `squareTwoExampleMap` is digitally continuous on $([0, 2]_{\mathbb{Z}}^2, c_2)$. -/
theorem squareTwoExampleMap_isDigitalContinuous :
    let G2 := (Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet
    G2.IsDigitalContinuous G2 squareTwoExampleMap := by
  intro G2; rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]; intro x y hadj
  have hxy : Combinatorics.Grid.intLInfDist x.1 y.1 = 1 := by
    have h := hadj
    rwa [SimpleGraph.induce_adj,
      Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl,
      Combinatorics.Grid.intStarGraph_adj_iff] at h
  have hc0 := Combinatorics.Grid.intLInfDist_le_iff.mp hxy.le 0
  have hc1 := Combinatorics.Grid.intLInfDist_le_iff.mp hxy.le 1
  obtain ⟨hx0a, hx0b, hx1a, hx1b⟩ := x.2
  obtain ⟨hy0a, hy0b, hy1a, hy1b⟩ := y.2
  simp only [Nat.cast_ofNat] at hx0b hx1b hy0b hy1b
  by_cases hEq : squareTwoExampleMap x = squareTwoExampleMap y
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr hEq)
  · refine SimpleGraph.adjOrEq_iff.mpr (Or.inl ?_)
    rw [SimpleGraph.induce_adj,
      Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl,
      Combinatorics.Grid.intStarGraph_adj_iff]
    have hne_val : (squareTwoExampleMap x).1 ≠ (squareTwoExampleMap y).1 :=
      fun h ↦ hEq (Subtype.ext h)
    have hpos : 0 < Combinatorics.Grid.intLInfDist
        (squareTwoExampleMap x).1 (squareTwoExampleMap y).1 :=
      Nat.pos_of_ne_zero fun hz ↦ hne_val (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp hz)
    refine le_antisymm ?_ hpos
    rw [Combinatorics.Grid.intLInfDist_le_iff]; intro i
    dsimp only [squareTwoExampleMap]
    split_ifs <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] <;> omega

/-- Restricted to `squareTwoCorners`, `squareTwoExampleMap` is a $1$-map. -/
theorem squareTwoExampleMap_isNMapOn_one :
    IsNMapOn ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet) 1
      squareTwoCorners squareTwoExampleMap := by
  intro x ⟨hx0, hx1⟩
  rw [dist_rect2D, Combinatorics.Grid.intLInfDist_le_iff]; intro i
  dsimp only [squareTwoExampleMap]
  split_ifs <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] <;> omega

/-- Globally on $([0, 2]_{\mathbb{Z}}^2, c_2)$, `squareTwoExampleMap` is a $2$-map. -/
theorem squareTwoExampleMap_isNMap_two :
    IsNMap ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet) 2 squareTwoExampleMap := by
  intro x
  obtain ⟨hx0a, hx0b, hx1a, hx1b⟩ := x.2
  simp only [Nat.cast_ofNat] at hx0b hx1b
  rw [dist_rect2D, Combinatorics.Grid.intLInfDist_le_iff]; intro i
  dsimp only [squareTwoExampleMap]
  split_ifs <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] <;> omega

/-- `squareTwoExampleMap` moves $(1, 0)$ to $(1, 2)$, at $c_2$-distance $2$. -/
theorem squareTwoExampleMap_dist_one_zero :
    let p : squareTwoSet := ⟨fun i ↦ if i = 0 then 1 else 0, by simp [squareTwoSet, rect2DSet]⟩
    ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet).dist p (squareTwoExampleMap p) =
      2 := by
  intro p; rw [dist_rect2D]
  refine le_antisymm ?_ ?_
  · rw [Combinatorics.Grid.intLInfDist_le_iff]; intro i
    fin_cases i <;> simp [p, squareTwoExampleMap]
  · calc
      2 = (p.1 1 - (squareTwoExampleMap p).1 1).natAbs := by simp [p, squareTwoExampleMap]
      _ ≤ Combinatorics.Grid.intLInfDist p.1 (squareTwoExampleMap p).1 :=
        Combinatorics.Grid.natAbs_le_intLInfNorm (p.1 - (squareTwoExampleMap p).1) 1

/-- Although `squareTwoCorners` is $1$-cold (hence $(0, 1)$-limiting), $([0, 2]_{\mathbb{Z}}^2,
c_2)$ is not $(A, 1, 1)$-limited. -/
theorem squareTwoCorners_not_isLimitingSet_one_one :
    ¬ IsLimitingSet ((Combinatorics.Grid.cuAdjGraph 2 2).induce squareTwoSet)
      squareTwoCorners 1 1 := by
  intro hlim
  have h1 := hlim squareTwoExampleMap squareTwoExampleMap_isDigitalContinuous
    squareTwoExampleMap_isNMapOn_one
    ⟨fun i ↦ if i = 0 then 1 else 0, by simp [squareTwoSet, rect2DSet]⟩
  rw [squareTwoExampleMap_dist_one_zero] at h1; omega

end PlanarRectangles

/-! ### 4. Isomorphism Invariance, Metric Covers, and Dominating Sets -/

section InvarianceAndCovers

variable {V W : Type*}

/-- Digital isomorphisms preserve $(m, n)$-limiting sets (holding without requiring connectedness
or $A \neq \emptyset$). -/
theorem IsDigitalIso.isLimitingSet_image {G : SimpleGraph V} {H : SimpleGraph W} {F : V → W}
    (hF : G.IsDigitalIso H F) {A : Set V} {m n : ℕ} (hlim : IsLimitingSet G A m n) :
    IsLimitingSet H (F '' A) m n := by
  obtain ⟨e, rfl⟩ := SimpleGraph.isDigitalIso_iff_exists_iso.mp hF
  intro f hf hfA y
  let g : V → V := e.symm ∘ f ∘ e
  have hg_cont : G.IsDigitalContinuous G g :=
    (e.symm.toDigitalMap.isDigitalContinuous.comp hf).comp e.toDigitalMap.isDigitalContinuous
  have hgA : IsNMapOn G m A g := fun a ha ↦ by
    have hd : H.dist (e a) (f (e a)) ≤ m := hfA (e a) ⟨a, ha, rfl⟩
    dsimp only [g, Function.comp_apply]
    rwa [← e.dist_eq a (e.symm (f (e a))), e.apply_symm_apply]
  have hy := hlim g hg_cont hgA (e.symm y)
  dsimp only [g, Function.comp_apply] at hy
  rwa [← e.dist_eq (e.symm y) (e.symm (f (e (e.symm y)))), e.apply_symm_apply,
    e.apply_symm_apply] at hy

/-- Equivalence form of digital isomorphism invariance for `IsLimitingSet`. -/
theorem IsDigitalIso.isLimitingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} {F : V → W}
    (hF : G.IsDigitalIso H F) {A : Set V} {m n : ℕ} :
    IsLimitingSet H (F '' A) m n ↔ IsLimitingSet G A m n := by
  obtain ⟨e, rfl⟩ := SimpleGraph.isDigitalIso_iff_exists_iso.mp hF
  refine ⟨fun hlim ↦ ?_, IsDigitalIso.isLimitingSet_image e.isDigitalIso⟩
  have himg : (e.symm : W → V) '' ((e : V → W) '' A) = A := by rw [Set.image_image]; ext x; simp
  exact himg ▸ IsDigitalIso.isLimitingSet_image e.symm.isDigitalIso hlim

/-- Digital isomorphisms preserve minimal $(m, n)$-limiting sets (holding without requiring
connectedness or $A \neq \emptyset$). -/
theorem IsDigitalIso.isMinimalLimitingSet_image {G : SimpleGraph V} {H : SimpleGraph W} {F : V → W}
    (hF : G.IsDigitalIso H F) {A : Set V} {m n : ℕ} (hmin : IsMinimalLimitingSet G A m n) :
    IsMinimalLimitingSet H (F '' A) m n := by
  obtain ⟨e, rfl⟩ := SimpleGraph.isDigitalIso_iff_exists_iso.mp hF
  refine ⟨IsDigitalIso.isLimitingSet_image e.isDigitalIso hmin.1, fun B hB hlimB ↦ ?_⟩
  have hsub : (e.symm : W → V) '' B ⊂ A := by
    refine ⟨?_, fun hA_sub ↦ hB.2 ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; obtain ⟨a, ha, rfl⟩ := hB.1 hw; simpa using ha
    · rintro _ ⟨a, ha, rfl⟩; obtain ⟨w, hw, hwa⟩ := hA_sub ha
      exact (by rw [← hwa, e.apply_symm_apply] : e a = w) ▸ hw
  exact hmin.2 ((e.symm : W → V) '' B) hsub
    (IsDigitalIso.isLimitingSet_image e.symm.isDigitalIso hlimB)

/-- Equivalence form of digital isomorphism invariance for `IsMinimalLimitingSet`. -/
theorem IsDigitalIso.isMinimalLimitingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {F : V → W} (hF : G.IsDigitalIso H F) {A : Set V} {m n : ℕ} :
    IsMinimalLimitingSet H (F '' A) m n ↔ IsMinimalLimitingSet G A m n := by
  obtain ⟨e, rfl⟩ := SimpleGraph.isDigitalIso_iff_exists_iso.mp hF
  refine ⟨fun hmin ↦ ?_, IsDigitalIso.isMinimalLimitingSet_image e.isDigitalIso⟩
  have himg : (e.symm : W → V) '' ((e : V → W) '' A) = A := by rw [Set.image_image]; ext x; simp
  exact himg ▸ IsDigitalIso.isMinimalLimitingSet_image e.symm.isDigitalIso hmin

/-- On a connected graph $G$, if every vertex lies within distance $k$ of some element of $A$, then
every digitally continuous self-map whose restriction to $A$ is an $m$-map is globally an
$(m + 2k)$-map (note that $A \neq \emptyset$ follows automatically from `hG.nonempty` and
`hcov`). -/
theorem isNMap_add_two_mul_of_dist_cover {G : SimpleGraph V} (hG : G.Connected) {A : Set V}
    {k m : ℕ} (hcov : ∀ x : V, ∃ a ∈ A, G.dist x a ≤ k) {f : V → V}
    (hf : G.IsDigitalContinuous G f) (hfA : IsNMapOn G m A f) :
    IsNMap G (m + 2 * k) f := by
  intro x; obtain ⟨a, haA, hxa⟩ := hcov x
  have hfax : G.dist (f a) (f x) ≤ k :=
    (dist_map_le_of_reachable hf (hG.preconnected a x)).trans
      (SimpleGraph.dist_comm (u := a) (v := x) ▸ hxa)
  calc
    G.dist x (f x) ≤ G.dist x a + G.dist a (f x) := hG.dist_triangle
    _ ≤ G.dist x a + (G.dist a (f a) + G.dist (f a) (f x)) :=
      Nat.add_le_add_left hG.dist_triangle _
    _ ≤ k + (m + k) := Nat.add_le_add hxa (Nat.add_le_add (hfA a haA) hfax)
    _ = m + 2 * k := by omega

/-- On a connected graph $G$, if every vertex lies within distance $k$ of some element of $A$, then
$G$ is $(A, m, m + 2k)$-limited. -/
theorem isLimitingSet_add_two_mul_of_dist_cover {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} {k m : ℕ} (hcov : ∀ x : V, ∃ a ∈ A, G.dist x a ≤ k) :
    IsLimitingSet G A m (m + 2 * k) :=
  fun _ hf hfA ↦ isNMap_add_two_mul_of_dist_cover hG hcov hf hfA

private lemma dist_cover_one_of_isDominatingSet {G : SimpleGraph V} {A : Set V}
    (hdom : G.IsDominatingSet A) (x : V) : ∃ a ∈ A, G.dist x a ≤ 1 := by
  by_cases hx : x ∈ A
  · exact ⟨x, hx, by simp⟩
  · obtain ⟨a, ha, hadj⟩ := hdom x hx
    exact ⟨a, ha, le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)⟩

/-- If $A$ is a dominating set for a connected graph $G$, then every digitally continuous self-map
whose restriction to $A$ is an $m$-map is globally an $(m + 2)$-map. -/
theorem isNMap_add_two_of_isDominatingSet {G : SimpleGraph V} (hG : G.Connected) {A : Set V}
    (hdom : G.IsDominatingSet A) {m : ℕ} {f : V → V} (hf : G.IsDigitalContinuous G f)
    (hfA : IsNMapOn G m A f) : IsNMap G (m + 2) f := by
  simpa using isNMap_add_two_mul_of_dist_cover hG (dist_cover_one_of_isDominatingSet hdom) hf hfA

/-- If $A$ is a dominating set for a connected graph $G$, then $G$ is $(A, m, m + 2)$-limited for
every $m \in \mathbb{N}$ (holding unconditionally without assuming every $f \in C(G)$ restricts to
an $m$-map on $A$). -/
theorem isLimitingSet_add_two_of_isDominatingSet {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} (hdom : G.IsDominatingSet A) (m : ℕ) : IsLimitingSet G A m (m + 2) :=
  fun _ hf hfA ↦ isNMap_add_two_of_isDominatingSet hG hdom hf hfA

/-- Sharpness witness on $X = [-1, 1]_{\mathbb{Z}}$ under $c_1$-adjacency: $A = \{0\}$ dominates
$X$, and $f(x) = |x|$ is $c_1$-continuous with $f|_A$ a $0$-map and $f$ a $2$-map, yet $f$ is not a
$1$-map (so $(X, c_1)$ is not $(A, 0, 1)$-limited). -/
theorem symmUnitIntervalAbsMap_witness :
    let X := Combinatorics.Grid.intInterval (-1) 1
    let G := (Combinatorics.Grid.cuAdjGraph 1 1).induce X
    let p0 : X := ⟨fun _ ↦ 0, by simp [X]⟩
    let A : Set X := {p0}
    let f : X → X := fun x ↦ ⟨fun _ ↦ |x.1 0|, by
      obtain ⟨ha, hb⟩ := x.2; change -1 ≤ |x.1 0| ∧ |x.1 0| ≤ 1
      rcases abs_cases (x.1 0) with ⟨hEq, h0⟩ | ⟨hEq, h0⟩ <;> rw [hEq] <;> omega⟩
    G.IsDominatingSet A ∧ G.IsDigitalContinuous G f ∧ IsNMapOn G 0 A f ∧
      IsNMap G 2 f ∧ ¬ IsNMap G 1 f ∧ ¬ IsLimitingSet G A 0 1 := by
  intro X G p0 A f
  have hdom : G.IsDominatingSet A := fun u hu ↦ by
    refine ⟨p0, rfl, ?_⟩; obtain ⟨hua, hub⟩ := u.2
    have hne : u.1 0 ≠ 0 := fun h0 ↦
      hu (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0))
    rw [SimpleGraph.induce_adj, Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply]
    dsimp only [p0]; omega
  have hcont : G.IsDigitalContinuous G f := by
    rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]; intro x y hadj
    rw [SimpleGraph.induce_adj, Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply] at hadj
    by_cases hEq : f x = f y
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr hEq)
    · refine SimpleGraph.adjOrEq_iff.mpr (Or.inl ?_)
      rw [SimpleGraph.induce_adj, Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
        SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply]
      have hne0 : |x.1 0| ≠ |y.1 0| := fun h ↦ hEq (Subtype.ext (funext fun j ↦ by
        rw [Fin.eq_zero j]; exact h))
      dsimp only [f]
      rcases abs_cases (x.1 0) with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩ <;>
        rcases abs_cases (y.1 0) with ⟨hy_eq, _⟩ | ⟨hy_eq, _⟩ <;>
        rw [hx_eq, hy_eq] at hne0 ⊢ <;> omega
  have hfA : IsNMapOn G 0 A f := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; dsimp only [G]; rw [dist_induce_intInterval]; simp [f, p0]
  have hf2 : IsNMap G 2 f := fun x ↦ by
    dsimp only [G]; rw [dist_induce_intInterval]; obtain ⟨ha, hb⟩ := x.2; dsimp only [f]
    rcases abs_cases (x.1 0) with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩ <;> rw [hx_eq] <;> omega
  have hnot1 : ¬ IsNMap G 1 f := fun h1 ↦ by
    have hd := h1 ⟨fun _ ↦ -1, by simp [X]⟩
    dsimp only [G] at hd; rw [dist_induce_intInterval] at hd; simp [f] at hd
  exact ⟨hdom, hcont, hfA, hf2, hnot1, fun hlim ↦ hnot1 (hlim f hcont hfA)⟩

end InvarianceAndCovers

/-! ### 5. Induced Distance and Diameter Bounds -/

section DiameterBounds

variable {V : Type*}

/-- For any induced-connected subset $Y \subseteq V$ of a graph $G$, the ambient distance in $G$
between vertices of $Y$ is bounded above by their intrinsic distance in `G.induce Y` (valid without
requiring ambient connectedness of $G$). -/
theorem dist_le_induce_dist {G : SimpleGraph V} {Y : Set V} (hY : (G.induce Y).Connected)
    (y₀ y₁ : Y) : G.dist y₀.1 y₁.1 ≤ (G.induce Y).dist y₀ y₁ :=
  (SimpleGraph.Embedding.induce Y).toHom.dist_le (hY.preconnected y₀ y₁)

private def puncturedCycleIsoPathGraph {m : ℕ} (hm : 2 ≤ m) :
    ((SimpleGraph.cycleGraph (m + 1)).induce {i : Fin (m + 1) | i ≠ 0}) ≃g
      SimpleGraph.pathGraph m where
  toEquiv :=
    { toFun := fun y ↦ ⟨y.1.1 - 1, by
        have hy0 : y.1.1 ≠ 0 := fun h0 ↦ y.2 (Fin.ext h0)
        omega⟩
      invFun := fun j ↦ ⟨⟨j.1 + 1, by omega⟩, fun h0 ↦ by
        have := congrArg Fin.val h0; simp at this⟩
      left_inv := fun y ↦ Subtype.ext (Fin.ext (by
        have hy0 : y.1.1 ≠ 0 := fun h0 ↦ y.2 (Fin.ext h0)
        dsimp only; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp only; omega) }
  map_rel_iff' {a b} := by
    have ha0 : a.1.1 ≠ 0 := fun h0 ↦ a.2 (Fin.ext h0)
    have hb0 : b.1.1 ≠ 0 := fun h0 ↦ b.2 (Fin.ext h0)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    change (SimpleGraph.pathGraph (k + 2)).Adj ⟨a.1.1 - 1, _⟩ ⟨b.1.1 - 1, _⟩ ↔
      (SimpleGraph.cycleGraph (k + 3)).Adj a.1 b.1
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.cycleGraph_adj']
    dsimp only; refine ⟨?_, fun h ↦ ?_⟩
    · rintro (h1 | h2)
      · right; rw [Fin.coe_sub_iff_le.mpr (show a.1 ≤ b.1 by rw [Fin.le_def]; omega)]; omega
      · left; rw [Fin.coe_sub_iff_le.mpr (show b.1 ≤ a.1 by rw [Fin.le_def]; omega)]; omega
    · have ha_lt := a.1.isLt; have hb_lt := b.1.isLt
      rcases h with h1 | h2
      · right
        by_cases hle : b.1 ≤ a.1
        · rw [Fin.coe_sub_iff_le.mpr hle] at h1; omega
        · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h1; omega
      · left
        by_cases hle : a.1 ≤ b.1
        · rw [Fin.coe_sub_iff_le.mpr hle] at h2; omega
        · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h2; omega

/-- Strict inequality witness on the $(m + 1)$-cycle $C_{m+1}$ (`4 ≤ m`) punctured at $p_0 = 0$:
$Y = C_{m+1} \setminus \{0\}$ is connected, $d_{C_{m+1}}(p_1, p_m) = 2$, and
$d_Y(p_1, p_m) = m - 1 > 2$. -/
theorem puncturedCycle_dist_witness {m : ℕ} (hm : 4 ≤ m) :
    let G := SimpleGraph.cycleGraph (m + 1)
    let Y : Set (Fin (m + 1)) := {i | i ≠ 0}
    let p1 : Y := ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this⟩
    let pm : Y := ⟨⟨m, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    (G.induce Y).Connected ∧ G.dist p1.1 pm.1 = 2 ∧
      (G.induce Y).dist p1 pm = m - 1 ∧ 2 < (G.induce Y).dist p1 pm := by
  intro G Y p1 pm
  let e := puncturedCycleIsoPathGraph (by omega : 2 ≤ m)
  have hconnY : (G.induce Y).Connected :=
    e.connected_iff.mpr (SimpleGraph.connected_pathGraph.mpr (by omega))
  have hdG : G.dist p1.1 pm.1 = 2 := by
    rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]
    have hsub1 : (pm.1 - p1.1).val = m - 1 := by
      rw [Fin.coe_sub_iff_le.mpr (show p1.1 ≤ pm.1 by rw [Fin.le_def]; dsimp [p1, pm]; omega)]
    have hsub2 : (p1.1 - pm.1).val = 2 := by
      rw [Fin.coe_sub_iff_lt.mpr (show p1.1 < pm.1 by rw [Fin.lt_def]; dsimp [p1, pm]; omega)]
      dsimp [p1, pm]; omega
    rw [hsub1, hsub2]; omega
  have hdY : (G.induce Y).dist p1 pm = m - 1 := by
    rw [← e.dist_eq p1 pm, SimpleGraph.dist_pathGraph_eq_natDist]
    dsimp [e, puncturedCycleIsoPathGraph, p1, pm, Nat.dist]; omega
  exact ⟨hconnY, hdG, hdY, by omega⟩

/-- Extrinsic diameter of a subset $S \subseteq V$ in $G$, measured using the ambient graph
distance `G.dist`: $\sup \{ d_G(u, v) \mid u, v \in S \}$. -/
noncomputable def extrinsicDiam (G : SimpleGraph V) (S : Set V) : ℕ :=
  sSup {d : ℕ | ∃ u ∈ S, ∃ v ∈ S, d = G.dist u v}

/-- Definitional unfolding of `extrinsicDiam`. -/
theorem extrinsicDiam_def (G : SimpleGraph V) (S : Set V) :
    extrinsicDiam G S = sSup {d : ℕ | ∃ u ∈ S, ∃ v ∈ S, d = G.dist u v} := rfl

private lemma bddAbove_extrinsicDiam_set [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (S : Set V) : BddAbove {d : ℕ | ∃ u ∈ S, ∃ v ∈ S, d = G.dist u v} :=
  ⟨G.diam, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ G.dist_le_diam hG.ediam_ne_top⟩

/-- On a finite connected graph $G$, the extrinsic diameter of `Set.univ` equals `G.diam`. -/
theorem extrinsicDiam_univ_eq_diam [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    extrinsicDiam G Set.univ = G.diam := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  refine le_antisymm (csSup_le ⟨G.dist u v, u, trivial, v, trivial, rfl⟩ ?_) ?_
  · rintro d ⟨x, _, y, _, rfl⟩; exact G.dist_le_diam hG.ediam_ne_top
  · rw [← huv]
    exact le_csSup (bddAbove_extrinsicDiam_set hG Set.univ) ⟨u, trivial, v, trivial, rfl⟩

/-- Extrinsic diameter lower bound for an $m$-map $f : V \to V$ on a finite connected graph $G$:
`G.diam - 2 * m ≤ extrinsicDiam G (Set.range f)` (valid without assuming digital continuity of
$f$). -/
theorem diam_sub_two_mul_le_extrinsicDiam_range [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {f : V → V} {m : ℕ} (hf : IsNMap G m f) :
    G.diam - 2 * m ≤ extrinsicDiam G (Set.range f) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  have htri : G.diam ≤ m + G.dist (f x) (f y) + m := by
    calc
      G.diam = G.dist x y := hxy.symm
      _ ≤ G.dist x (f x) + G.dist (f x) y := hG.dist_triangle
      _ ≤ G.dist x (f x) + (G.dist (f x) (f y) + G.dist (f y) y) :=
        Nat.add_le_add_left hG.dist_triangle _
      _ = G.dist x (f x) + G.dist (f x) (f y) + G.dist y (f y) := by
        rw [SimpleGraph.dist_comm (u := f y) (v := y), Nat.add_assoc]
      _ ≤ m + G.dist (f x) (f y) + m :=
        Nat.add_le_add (Nat.add_le_add_right (hf x) _) (hf y)
  have hmem : G.dist (f x) (f y) ≤ extrinsicDiam G (Set.range f) :=
    le_csSup (bddAbove_extrinsicDiam_set hG (Set.range f)) ⟨f x, ⟨x, rfl⟩, f y, ⟨y, rfl⟩, rfl⟩
  omega

/-- For any finite induced-connected subset $S \subseteq V$, its extrinsic diameter in $G$ is at
most its intrinsic diameter `(G.induce S).diam`. -/
theorem extrinsicDiam_le_induce_diam [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) :
    extrinsicDiam G S ≤ (G.induce S).diam := by
  obtain ⟨u₀⟩ := hS.nonempty
  refine csSup_le ⟨G.dist u₀.1 u₀.1, u₀.1, u₀.2, u₀.1, u₀.2, rfl⟩ ?_
  rintro d ⟨u, hu, v, hv, rfl⟩
  exact (dist_le_induce_dist hS ⟨u, hu⟩ ⟨v, hv⟩).trans
    ((G.induce S).dist_le_diam hS.ediam_ne_top)

/-- Intrinsic diameter lower bound for an $m$-map $f : V \to V$ on a finite connected graph $G$
whenever `Set.range f` is induced-connected:
`G.diam - 2 * m ≤ (G.induce (Set.range f)).diam`. -/
theorem diam_sub_two_mul_le_induce_diam_range [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {f : V → V} {m : ℕ} (hf : IsNMap G m f) (hrange : (G.induce (Set.range f)).Connected) :
    G.diam - 2 * m ≤ (G.induce (Set.range f)).diam :=
  (diam_sub_two_mul_le_extrinsicDiam_range hG hf).trans (extrinsicDiam_le_induce_diam hrange)

private def liftWalkUniv {G : SimpleGraph V} :
    ∀ {a b : V}, G.Walk a b → (G.induce (Set.univ : Set V)).Walk ⟨a, trivial⟩ ⟨b, trivial⟩
  | _, _, .nil => .nil
  | _, _, .cons hadj p => .cons (SimpleGraph.induce_adj.mpr hadj) (liftWalkUniv p)

private lemma connected_induce_univ {G : SimpleGraph V} (hG : G.Connected) :
    (G.induce Set.univ).Connected where
  preconnected u v := let ⟨w⟩ := hG.preconnected u.1 v.1; ⟨liftWalkUniv w⟩
  nonempty := Nonempty.map (fun x ↦ ⟨x, trivial⟩) hG.nonempty

/-- Specialization of the intrinsic diameter bound to digitally continuous $m$-maps (for which
`Set.range f` is automatically induced-connected). -/
theorem diam_sub_two_mul_le_induce_diam_range_of_isDigitalContinuous [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → V} {m : ℕ} (hcont : G.IsDigitalContinuous G f)
    (hf : IsNMap G m f) :
    G.diam - 2 * m ≤ (G.induce (Set.range f)).diam := by
  have hrange : (G.induce (Set.range f)).Connected := by
    rw [← Set.image_univ]; exact hcont.connected_image (connected_induce_univ hG)
  exact diam_sub_two_mul_le_induce_diam_range hG hf hrange

end DiameterBounds

/-! ### 6. Hyperspace Metrics: Hausdorff Distance and Borsuk's Digital Metric of Continuity -/

section HyperspaceMetrics

/-- For finite nonempty subsets $A, B$ of a pseudometric space, `Metric.hausdorffDist A B` is the
least $\varepsilon \ge 0$ such that every $a \in A$ has some $b' \in B$ with $d(a, b') \le
\varepsilon$ and every $b \in B$ has some $a' \in A$ with $d(a', b) \le \varepsilon$. -/
theorem isLeast_hausdorffDist_of_finite {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hA_fin : A.Finite) (hA_ne : A.Nonempty) (hB_fin : B.Finite) (hB_ne : B.Nonempty) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ (∀ a ∈ A, ∃ b' ∈ B, dist a b' ≤ ε) ∧
        (∀ b ∈ B, ∃ a' ∈ A, dist a' b ≤ ε)}
      (Metric.hausdorffDist A B) := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne
      hA_fin.isCompact.isBounded hB_fin.isCompact.isBounded
  have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  refine ⟨⟨Metric.hausdorffDist_nonneg, fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
  · obtain ⟨b', hb', hdist⟩ := hB_fin.isCompact.exists_infDist_eq_dist hB_ne a
    exact ⟨b', hb', hdist.symm.le.trans (Metric.infDist_le_hausdorffDist_of_mem ha hfin)⟩
  · obtain ⟨a', ha', hdist⟩ := hA_fin.isCompact.exists_infDist_eq_dist hA_ne b
    refine ⟨a', ha', ?_⟩
    rw [dist_comm, ← hdist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hb hfinBA
  · rintro ε ⟨hε0, hAB, hBA⟩
    exact Metric.hausdorffDist_le_of_mem_dist hε0 hAB fun b hb ↦ by
      obtain ⟨a', ha', h⟩ := hBA b hb; exact ⟨a', ha', dist_comm b a' ▸ h⟩

/-- The set of positive thresholds $t > 0$ admitting digitally continuous maps $f : Y_0 \to Y_1$
and $g : Y_1 \to Y_0$ of displacement at most $t$ with respect to $d : Z \to Z \to \mathbb{R}$. -/
def digitalContinuityAdmissible {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ (f : Y₀ → Y₁) (g : Y₁ → Y₀),
    (K.induce Y₀).IsDigitalContinuous (K.induce Y₁) f ∧
    (K.induce Y₁).IsDigitalContinuous (K.induce Y₀) g ∧
    (∀ x : Y₀, d x.1 (f x).1 ≤ t) ∧ (∀ y : Y₁, d y.1 (g y).1 ≤ t)}
/-- Definitional unfolding of `digitalContinuityAdmissible`. -/
theorem digitalContinuityAdmissible_def {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) :
    digitalContinuityAdmissible K d Y₀ Y₁ =
      {t : ℝ | 0 < t ∧ ∃ (f : Y₀ → Y₁) (g : Y₁ → Y₀),
        (K.induce Y₀).IsDigitalContinuous (K.induce Y₁) f ∧
        (K.induce Y₁).IsDigitalContinuous (K.induce Y₀) g ∧
        (∀ x : Y₀, d x.1 (f x).1 ≤ t) ∧ (∀ y : Y₁, d y.1 (g y).1 ≤ t)} := rfl
/-- Membership characterization for `digitalContinuityAdmissible`. -/
@[simp, grind =] theorem mem_digitalContinuityAdmissible_iff {Z : Type*} {K : SimpleGraph Z}
    {d : Z → Z → ℝ} {Y₀ Y₁ : Set Z} {t : ℝ} :
    t ∈ digitalContinuityAdmissible K d Y₀ Y₁ ↔
      0 < t ∧ ∃ (f : Y₀ → Y₁) (g : Y₁ → Y₀),
        (K.induce Y₀).IsDigitalContinuous (K.induce Y₁) f ∧
        (K.induce Y₁).IsDigitalContinuous (K.induce Y₀) g ∧
        (∀ x : Y₀, d x.1 (f x).1 ≤ t) ∧ (∀ y : Y₁, d y.1 (g y).1 ≤ t) := Iff.rfl
/-- `digitalContinuityAdmissible` is bounded below by $0$. -/
theorem bddBelow_digitalContinuityAdmissible {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) : BddBelow (digitalContinuityAdmissible K d Y₀ Y₁) :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- For finite nonempty subsets $Y_0, Y_1 \subseteq Z$, `digitalContinuityAdmissible K d Y₀ Y₁` is
nonempty (witnessed by constant maps, guarding `sInf` against the empty-set default). -/
theorem digitalContinuityAdmissible_nonempty {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    {Y₀ Y₁ : Set Z} (h₀_fin : Y₀.Finite) (h₀_ne : Y₀.Nonempty) (h₁_fin : Y₁.Finite)
    (h₁_ne : Y₁.Nonempty) :
    (digitalContinuityAdmissible K d Y₀ Y₁).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := h₀_ne; obtain ⟨y₁, hy₁⟩ := h₁_ne
  obtain ⟨B₀, hB₀⟩ := (h₀_fin.image fun x ↦ d x y₁).bddAbove
  obtain ⟨B₁, hB₁⟩ := (h₁_fin.image fun y ↦ d y y₀).bddAbove
  let t : ℝ := max 0 (max B₀ B₁) + 1
  have ht_pos : 0 < t := by have : 0 ≤ max 0 (max B₀ B₁) := le_max_left _ _; linarith
  refine ⟨t, ht_pos, fun _ ↦ ⟨y₁, hy₁⟩, fun _ ↦ ⟨y₀, hy₀⟩,
    SimpleGraph.isDigitalContinuous_const _ _ _,
    SimpleGraph.isDigitalContinuous_const _ _ _, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx : d x.1 y₁ ≤ B₀ := hB₀ ⟨x.1, x.2, rfl⟩
    have hle : B₀ ≤ max 0 (max B₀ B₁) := (le_max_left B₀ B₁).trans (le_max_right _ _)
    linarith
  · have hy : d y.1 y₀ ≤ B₁ := hB₁ ⟨y.1, y.2, rfl⟩
    have hle : B₁ ≤ max 0 (max B₀ B₁) := (le_max_right B₀ B₁).trans (le_max_right _ _)
    linarith

/-- Borsuk's digital metric of continuity $\delta_d(Y_0, Y_1)$ between subsets $Y_0, Y_1 \subseteq
Z$ with respect to graph adjacency $K$ and ambient distance $d : Z \to Z \to \mathbb{R}$. -/
noncomputable def digitalContinuityDist {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) : ℝ := sInf (digitalContinuityAdmissible K d Y₀ Y₁)
/-- Definitional unfolding of `digitalContinuityDist`. -/
theorem digitalContinuityDist_def {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) :
    digitalContinuityDist K d Y₀ Y₁ = sInf (digitalContinuityAdmissible K d Y₀ Y₁) := rfl
/-- `digitalContinuityDist` is always nonnegative. -/
theorem digitalContinuityDist_nonneg {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) : 0 ≤ digitalContinuityDist K d Y₀ Y₁ :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le
/-- Symmetry of `digitalContinuityDist` in $(Y_0, Y_1)$. -/
theorem digitalContinuityDist_comm {Z : Type*} (K : SimpleGraph Z) (d : Z → Z → ℝ)
    (Y₀ Y₁ : Set Z) :
    digitalContinuityDist K d Y₀ Y₁ = digitalContinuityDist K d Y₁ Y₀ := by
  rw [digitalContinuityDist_def, digitalContinuityDist_def]; congr 1; ext t
  exact ⟨fun ⟨ht, f, g, hf, hg, hdf, hdg⟩ ↦ ⟨ht, g, f, hg, hf, hdg, hdf⟩,
    fun ⟨ht, g, f, hg, hf, hdg, hdf⟩ ↦ ⟨ht, f, g, hf, hg, hdf, hdg⟩⟩

/-- For finite nonempty subsets $X, Y$ of a pseudometric space $Z$ with graph adjacency $K$, the
Hausdorff distance $H_d(X, Y)$ is at most Borsuk's digital metric of continuity $\delta_d(X, Y)$. -/
theorem hausdorffDist_le_digitalContinuityDist {Z : Type*} [PseudoMetricSpace Z]
    (K : SimpleGraph Z) {X Y : Set Z} (hX_fin : X.Finite) (hX_ne : X.Nonempty)
    (hY_fin : Y.Finite) (hY_ne : Y.Nonempty) :
    Metric.hausdorffDist X Y ≤ digitalContinuityDist K dist X Y := by
  refine le_csInf (digitalContinuityAdmissible_nonempty K dist hX_fin hX_ne hY_fin hY_ne) ?_
  rintro t ⟨ht_pos, f, g, _, _, hdf, hdg⟩
  exact Metric.hausdorffDist_le_of_mem_dist ht_pos.le
    (fun x hx ↦ ⟨(f ⟨x, hx⟩).1, (f ⟨x, hx⟩).2, hdf ⟨x, hx⟩⟩)
    (fun y hy ↦ ⟨(g ⟨y, hy⟩).1, (g ⟨y, hy⟩).2, hdg ⟨y, hy⟩⟩)
/-- Specialization of `hausdorffDist_le_digitalContinuityDist` to finite nonempty digital images in
$\mathbb{Z}^n$ (`Fin n → ℤ`) equipped with any pseudometric space structure. -/
theorem hausdorffDist_le_digitalContinuityDist_intGrid {n : ℕ} [PseudoMetricSpace (Fin n → ℤ)]
    (K : SimpleGraph (Fin n → ℤ)) {X Y : Set (Fin n → ℤ)} (hX_fin : X.Finite)
    (hX_ne : X.Nonempty) (hY_fin : Y.Finite) (hY_ne : Y.Nonempty) :
    Metric.hausdorffDist X Y ≤ digitalContinuityDist K dist X Y :=
  hausdorffDist_le_digitalContinuityDist K hX_fin hX_ne hY_fin hY_ne

/-- Hausdorff distance $H_{d_G}(A, B)$ between subsets $A, B \subseteq V$ of a connected simple
graph $G$, computed in the shortest-walk vertex metric space `hG.metricSpace`. -/
noncomputable def graphHausdorffDist {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (A B : Set V) : ℝ := @Metric.hausdorffDist V hG.metricSpace.toPseudoMetricSpace A B
/-- Definitional unfolding of `graphHausdorffDist`. -/
theorem graphHausdorffDist_def {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (A B : Set V) :
    graphHausdorffDist hG A B =
      @Metric.hausdorffDist V hG.metricSpace.toPseudoMetricSpace A B := rfl
/-- On a finite connected graph $G$, for any self-map $f : V \to V$,
$H_{d_G}(V, f(V)) \le \delta_{d_G}(V, f(V))$. -/
theorem graphHausdorffDist_univ_range_le_digitalContinuityDist {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (f : V → V) :
    graphHausdorffDist hG Set.univ (Set.range f) ≤
      digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f) := by
  let _ := hG.metricSpace; have : Nonempty V := hG.nonempty
  exact hausdorffDist_le_digitalContinuityDist G Set.finite_univ Set.univ_nonempty
    (Set.toFinite (Set.range f)) (Set.range_nonempty f)

/-- For any digitally continuous $m$-map $f : V \to V$ on a simple graph $G$, Borsuk's digital
metric of continuity between `Set.univ` and `Set.range f` is at most $m$ (holding without requiring
finiteness or connectedness of $G$). -/
theorem digitalContinuityDist_univ_range_le_of_isNMap {V : Type*} {G : SimpleGraph V}
    {f : V → V} {m : ℕ} (hf : G.IsDigitalContinuous G f) (hm : IsNMap G m f) :
    digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f) ≤ (m : ℝ) := by
  let f' : ↑(Set.univ : Set V) → ↑(Set.range f) := fun x ↦ ⟨f x.1, ⟨x.1, rfl⟩⟩
  let g' : ↑(Set.range f) → ↑(Set.univ : Set V) := fun y ↦ ⟨y.1, trivial⟩
  have hf'_cont : (G.induce Set.univ).IsDigitalContinuous (G.induce (Set.range f)) f' := by
    rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]; intro x y hadj
    rcases SimpleGraph.adjOrEq_iff.mp (hf.adjOrEq hadj) with hadj' | hEq
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj')
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))
  have hg'_cont : (G.induce (Set.range f)).IsDigitalContinuous (G.induce Set.univ) g' :=
    SimpleGraph.isDigitalContinuous_iff_adjOrEq.mpr fun _ _ hadj ↦
      SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj)
  have hall_eps : ∀ ε : ℝ, 0 < ε →
      digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f) ≤
        (m : ℝ) + ε := fun ε hε ↦ by
    refine csInf_le (bddBelow_digitalContinuityAdmissible G _ _ _) ⟨by positivity,
      f', g', hf'_cont, hg'_cont, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx : (G.dist x.1 (f x.1) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hm x.1)
      change (G.dist x.1 (f x.1) : ℝ) ≤ (m : ℝ) + ε; linarith
    · change (G.dist y.1 y.1 : ℝ) ≤ (m : ℝ) + ε; rw [SimpleGraph.dist_self, Nat.cast_zero]
      positivity
  by_contra hlt; push Not at hlt
  set δ := digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f)
  have hmid := hall_eps ((δ - (m : ℝ)) / 2) (by linarith); linarith
/-- On a finite connected graph $G$, if $f : V \to V$ is a digitally continuous $m$-map, then
$H_{d_G}(V, f(V)) \le \delta_{d_G}(V, f(V)) \le m$. -/
theorem graphHausdorffDist_le_digitalContinuityDist_le_of_isNMap {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {f : V → V} {m : ℕ}
    (hf : G.IsDigitalContinuous G f) (hm : IsNMap G m f) :
    graphHausdorffDist hG Set.univ (Set.range f) ≤
        digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f) ∧
      digitalContinuityDist G (fun x y ↦ (G.dist x y : ℝ)) Set.univ (Set.range f) ≤ (m : ℝ) :=
  ⟨graphHausdorffDist_univ_range_le_digitalContinuityDist hG f,
    digitalContinuityDist_univ_range_le_of_isNMap hf hm⟩

end HyperspaceMetrics

/-! ### 7. Rigid Digital Images and the Double-Hexagon Witness -/

section RigidImages

variable {V W : Type*}

/-- A simple graph $G$ is *rigid* in the digital-homotopy sense if the only bundled digitally
continuous self-map digitally homotopic to `DigitalMap.id G` is `DigitalMap.id G`. -/
def IsRigidDigital (G : SimpleGraph V) : Prop :=
  ∀ f : SimpleGraph.DigitalMap G G,
    SimpleGraph.DigitalHomotopic f (SimpleGraph.DigitalMap.id G) → f = SimpleGraph.DigitalMap.id G
/-- Definitional unfolding of `IsRigidDigital`. -/
theorem isRigidDigital_def (G : SimpleGraph V) :
    IsRigidDigital G = (∀ f : SimpleGraph.DigitalMap G G,
      SimpleGraph.DigitalHomotopic f (SimpleGraph.DigitalMap.id G) →
        f = SimpleGraph.DigitalMap.id G) := rfl
/-- Characterization of `IsRigidDigital`. -/
@[simp, grind =] theorem isRigidDigital_iff {G : SimpleGraph V} :
    IsRigidDigital G ↔ ∀ f : SimpleGraph.DigitalMap G G,
      SimpleGraph.DigitalHomotopic f (SimpleGraph.DigitalMap.id G) →
        f = SimpleGraph.DigitalMap.id G := Iff.rfl
/-- Unbundled function characterization of `IsRigidDigital`. -/
theorem isRigidDigital_iff_forall_fun {G : SimpleGraph V} :
    IsRigidDigital G ↔
      ∀ (f : V → V) (hf : G.IsDigitalContinuous G f),
        SimpleGraph.DigitalHomotopic ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩
          (SimpleGraph.DigitalMap.id G) → f = id := by
  refine ⟨fun hrig f hf hhtpy ↦ funext fun x ↦ ?_, fun hfun f hhtpy ↦ ?_⟩
  · exact DFunLike.congr_fun (hrig ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩ hhtpy) x
  · ext x; exact congrFun (hfun f f.isDigitalContinuous hhtpy) x

/-- On a connected rigid digital image $G$, every digitally continuous $1$-map $f : V \to V$ equals
the identity `id`. -/
theorem IsRigidDigital.eq_id_of_isNMap_one {G : SimpleGraph V} (hG : G.Connected)
    (hrig : IsRigidDigital G) {f : V → V} (hf : G.IsDigitalContinuous G f) (h1 : IsNMap G 1 f) :
    f = id := by
  let df : SimpleGraph.DigitalMap G G := ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩
  have hstep : ∀ x : V, G.AdjOrEq (df x) (SimpleGraph.DigitalMap.id G x) :=
    (isNMap_one_iff_forall_adjOrEq hG).mp h1
  exact funext fun x ↦
    DFunLike.congr_fun (hrig df (SimpleGraph.DigitalHomotopic.of_adjOrEq hstep)) x

private lemma isRigidDigital_of_forall_adjOrEq_eq_id {G : SimpleGraph V}
    (hstep_id : ∀ g : SimpleGraph.DigitalMap G G, (∀ x : V, G.AdjOrEq x (g x)) →
      g = SimpleGraph.DigitalMap.id G) :
    IsRigidDigital G := by
  intro f hhtpy; obtain ⟨m, ⟨F⟩⟩ := hhtpy.symm
  have hslice : ∀ r : ℕ, (hr : r ≤ m) →
      F.atTime ⟨r, Nat.lt_succ_of_le hr⟩ = SimpleGraph.DigitalMap.id G := by
    intro r; induction r with
    | zero => exact fun _ ↦ F.atTime_zero
    | succ r ih =>
        intro hr1; have hprev := ih (by omega)
        refine hstep_id (F.atTime ⟨r + 1, Nat.lt_succ_of_le hr1⟩) fun x ↦ ?_
        have hpath : (SimpleGraph.pathGraph (m + 1)).Adj
            ⟨r, by omega⟩ ⟨r + 1, Nat.lt_succ_of_le hr1⟩ :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        simpa only [← F.atTime_apply, hprev, SimpleGraph.DigitalMap.id_apply] using
          F.adj_time x hpath
  exact F.atTime_last.symm.trans (hslice m le_rfl)

/-- On a connected graph $G$, digital rigidity is equivalent to having no digitally continuous
$1$-map other than `id`. -/
theorem isRigidDigital_iff_forall_isNMap_one_eq_id {G : SimpleGraph V} (hG : G.Connected) :
    IsRigidDigital G ↔ ∀ f : V → V, G.IsDigitalContinuous G f → IsNMap G 1 f → f = id := by
  refine ⟨fun hrig _ hf h1 ↦ hrig.eq_id_of_isNMap_one hG hf h1, fun hall ↦ ?_⟩
  refine isRigidDigital_of_forall_adjOrEq_eq_id fun g hg ↦ ?_
  ext x; exact congrFun (hall g g.isDigitalContinuous fun y ↦ dist_le_one_of_adjOrEq (hg y)) x

private lemma Iso.isRigidDigital {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hrig : IsRigidDigital G) : IsRigidDigital H := by
  intro f hhtpy
  let g : SimpleGraph.DigitalMap G G := (e.symm.toDigitalMap.comp f).comp e.toDigitalMap
  have hg_htpy : SimpleGraph.DigitalHomotopic g (SimpleGraph.DigitalMap.id G) := by
    have h1 := (hhtpy.compLeft e.symm.toDigitalMap).compRight e.toDigitalMap
    have hid : (e.symm.toDigitalMap.comp (SimpleGraph.DigitalMap.id H)).comp e.toDigitalMap =
        SimpleGraph.DigitalMap.id G := by ext x; simp
    rwa [hid] at h1
  have hg_eq := hrig g hg_htpy
  ext y
  have hval : e.symm (f (e (e.symm y))) = e.symm y := DFunLike.congr_fun hg_eq (e.symm y)
  rw [e.apply_symm_apply] at hval; change f y = y
  exact (e.apply_symm_apply (f y)).symm.trans ((congrArg e hval).trans (e.apply_symm_apply y))

/-- Graph isomorphisms preserve digital rigidity. -/
theorem Iso.isRigidDigital_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsRigidDigital G ↔ IsRigidDigital H :=
  ⟨Iso.isRigidDigital e, Iso.isRigidDigital e.symm⟩

/-- Explicit enumeration of the $10$ lattice points of the Boxer–Staecker double-hexagon digital
image in $\mathbb{Z}^2$. -/
def rigidFigureTwoVert : Fin 10 → (Fin 2 → ℤ) :=
  ![![0, 1], ![0, 2], ![1, 3], ![2, 2], ![2, 1], ![1, 0], ![3, 0], ![4, 1], ![4, 2], ![3, 3]]

private lemma rigidFigureTwoVert_injective : Function.Injective rigidFigureTwoVert := by
  intro i j h; have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp_all [rigidFigureTwoVert]

/-- The $10$-vertex Boxer–Staecker double-hexagon subset in $\mathbb{Z}^2$:
$\{(0,1),(0,2),(1,3),(2,2),(2,1),(1,0),(3,0),(4,1),(4,2),(3,3)\}$. -/
def rigidFigureTwoSet : Set (Fin 2 → ℤ) := Set.range rigidFigureTwoVert
/-- `rigidFigureTwoSet` contains exactly $10$ distinct lattice points. -/
theorem rigidFigureTwoSet_ncard : rigidFigureTwoSet.ncard = 10 := by
  rw [rigidFigureTwoSet, Set.ncard_range_of_injective rigidFigureTwoVert_injective, Nat.card_fin]

private def fig2Graph : SimpleGraph (Fin 10) :=
  (Combinatorics.Grid.cuAdjGraph 2 2).comap rigidFigureTwoVert
private instance : DecidableRel fig2Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((Combinatorics.Grid.cuAdjGraph 2 2).Adj
    (rigidFigureTwoVert i) (rigidFigureTwoVert j)))
private instance : DecidableRel fig2Graph.AdjOrEq :=
  fun i j ↦ decidable_of_iff (fig2Graph.Adj i j ∨ i = j) SimpleGraph.adjOrEq_iff.symm

private noncomputable def fig2Iso :
    fig2Graph ≃g (Combinatorics.Grid.cuAdjGraph 2 2).induce rigidFigureTwoSet where
  toEquiv := Equiv.ofInjective rigidFigureTwoVert rigidFigureTwoVert_injective
  map_rel_iff' := Iff.rfl

private lemma fig2Graph_connected : fig2Graph.Connected where
  preconnected := by
    have r1 := (by decide : fig2Graph.Adj 0 1).reachable
    have r2 := r1.trans (by decide : fig2Graph.Adj 1 2).reachable
    have r3 := r2.trans (by decide : fig2Graph.Adj 2 3).reachable
    have r4 := r3.trans (by decide : fig2Graph.Adj 3 4).reachable
    have r5 := r4.trans (by decide : fig2Graph.Adj 4 5).reachable
    have r6 := r4.trans (by decide : fig2Graph.Adj 4 6).reachable
    have r7 := r6.trans (by decide : fig2Graph.Adj 6 7).reachable
    have r8 := r7.trans (by decide : fig2Graph.Adj 7 8).reachable
    have r9 := r8.trans (by decide : fig2Graph.Adj 8 9).reachable
    have hr0 : ∀ i : Fin 10, fig2Graph.Reachable 0 i := fun i ↦ by
      fin_cases i; exacts [.refl 0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    exact fun i j ↦ (hr0 i).symm.trans (hr0 j)
  nonempty := ⟨0⟩

/-- The $10$-vertex double-hexagon digital image `(rigidFigureTwoSet, c_2)` is connected. -/
theorem rigidFigureTwo_connected :
    ((Combinatorics.Grid.cuAdjGraph 2 2).induce rigidFigureTwoSet).Connected :=
  fig2Iso.connected_iff.mp fig2Graph_connected

private def leftHex : Fin 6 → Fin 10 := ![0, 1, 2, 3, 4, 5]
private def rightHex : Fin 6 → Fin 10 := ![4, 3, 9, 8, 7, 6]

private lemma fig2_hex_rotate (hex : Fin 6 → Fin 10) (toIdx : Fin 10 → Fin 6)
    (hadj : ∀ a b : Fin 6, (SimpleGraph.cycleGraph 6).Adj a b ↔ fig2Graph.Adj (hex a) (hex b))
    (hinj : ∀ a b : Fin 6, hex a = hex b → a = b)
    (g : SimpleGraph.DigitalMap fig2Graph fig2Graph)
    (hg : ∀ i : Fin 10, fig2Graph.AdjOrEq i (g i))
    (hinv : ∀ a : Fin 6, hex (toIdx (g (hex a))) = g (hex a)) :
    ∃ k : Fin 6, ∀ a : Fin 6, g (hex a) = hex (SimpleGraph.cycleRotate 6 k a) := by
  have haoe : ∀ a b : Fin 6,
      (SimpleGraph.cycleGraph 6).AdjOrEq a b ↔ fig2Graph.AdjOrEq (hex a) (hex b) := fun a b ↦ by
    rw [SimpleGraph.adjOrEq_iff, SimpleGraph.adjOrEq_iff, hadj]
    exact or_congr_right ⟨fun h ↦ h ▸ rfl, hinj a b⟩
  let gH : SimpleGraph.DigitalMap (SimpleGraph.cycleGraph 6) (SimpleGraph.cycleGraph 6) :=
    { toFun := fun a ↦ toIdx (g (hex a))
      map_adjOrEq' := fun {a b} hab ↦ by
        rw [haoe, hinv a, hinv b]; exact g.map_adjOrEq ((hadj a b).mp hab) }
  have hstep : ∀ a : Fin 6, (SimpleGraph.cycleGraph 6).AdjOrEq (a + 0) (gH a) := fun a ↦ by
    rw [add_zero, haoe]; change fig2Graph.AdjOrEq (hex a) (hex (toIdx (g (hex a))))
    rw [hinv a]; exact hg (hex a)
  obtain ⟨k, hk⟩ := gH.exists_rotate_of_adjOrEq_rotate (by decide : 4 < 6) hstep
  refine ⟨k, fun a ↦ ?_⟩; rw [← hinv a]; change hex (gH a) = _; rw [hk]

private lemma fig2_step (g : SimpleGraph.DigitalMap fig2Graph fig2Graph)
    (hg : ∀ i : Fin 10, fig2Graph.AdjOrEq i (g i)) (i j target out : Fin 10)
    (hadj : fig2Graph.Adj i j) (hgj : g j = target)
    (huniq : ∀ u : Fin 10, fig2Graph.AdjOrEq i u → fig2Graph.AdjOrEq u target → u = out) :
    g i = out :=
  huniq (g i) (hg i) (hgj ▸ g.map_adjOrEq hadj)

private lemma fig2Graph_isRigidDigital : IsRigidDigital fig2Graph := by
  refine isRigidDigital_of_forall_adjOrEq_eq_id fun g hg ↦ ?_
  have hnot_3_9 : g 3 ≠ 9 := fun h3 ↦ by
    have h2 := fig2_step g hg 2 3 9 3 (by decide) h3 (by decide)
    have h1 := fig2_step g hg 1 2 3 2 (by decide) h2 (by decide)
    have h0 := fig2_step g hg 0 1 2 1 (by decide) h1 (by decide)
    have h5 := fig2_step g hg 5 0 1 0 (by decide) h0 (by decide)
    have h4 := fig2_step g hg 4 5 0 5 (by decide) h5 (by decide)
    exact absurd (h3 ▸ h4 ▸ g.map_adjOrEq (by decide : fig2Graph.Adj 3 4)) (by decide)
  have hnot_4_6 : g 4 ≠ 6 := fun h4 ↦ by
    have h5 := fig2_step g hg 5 4 6 4 (by decide) h4 (by decide)
    have h0 := fig2_step g hg 0 5 4 5 (by decide) h5 (by decide)
    have h1 := fig2_step g hg 1 0 5 0 (by decide) h0 (by decide)
    have h2 := fig2_step g hg 2 1 0 1 (by decide) h1 (by decide)
    have h3 := fig2_step g hg 3 2 1 2 (by decide) h2 (by decide)
    exact absurd (h3 ▸ h4 ▸ g.map_adjOrEq (by decide : fig2Graph.Adj 3 4)) (by decide)
  have hnot_3_2 : g 3 ≠ 2 := fun h3 ↦ by
    have h9 := fig2_step g hg 9 3 2 3 (by decide) h3 (by decide)
    have h8 := fig2_step g hg 8 9 3 9 (by decide) h9 (by decide)
    have h7 := fig2_step g hg 7 8 9 8 (by decide) h8 (by decide)
    have h6 := fig2_step g hg 6 7 8 7 (by decide) h7 (by decide)
    exact hnot_4_6 (fig2_step g hg 4 6 7 6 (by decide) h6 (by decide))
  have hnot_4_5 : g 4 ≠ 5 := fun h4 ↦ by
    have h6 := fig2_step g hg 6 4 5 4 (by decide) h4 (by decide)
    have h7 := fig2_step g hg 7 6 4 6 (by decide) h6 (by decide)
    have h8 := fig2_step g hg 8 7 6 7 (by decide) h7 (by decide)
    have h9 := fig2_step g hg 9 8 7 8 (by decide) h8 (by decide)
    exact hnot_3_9 (fig2_step g hg 3 9 8 9 (by decide) h9 (by decide))
  have hg3_mem : g 3 = 3 ∨ g 3 = 4 :=
    (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 3 u → u ≠ 2 → u ≠ 9 → u = 3 ∨ u = 4)
      (g 3) (hg 3) hnot_3_2 hnot_3_9
  have hg4_mem : g 4 = 3 ∨ g 4 = 4 :=
    (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 4 u → u ≠ 5 → u ≠ 6 → u = 3 ∨ u = 4)
      (g 4) (hg 4) hnot_4_5 hnot_4_6
  let toL : Fin 10 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 0, 0, 0]
  obtain ⟨kL, hkL⟩ := fig2_hex_rotate leftHex toL (by decide) (by decide) g hg fun a ↦ by
    fin_cases a
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 0 u → leftHex (toL u) = u) (g 0) (hg 0)
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 1 u → leftHex (toL u) = u) (g 1) (hg 1)
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 2 u → leftHex (toL u) = u) (g 2) (hg 2)
    · change leftHex (toL (g 3)) = g 3; rcases hg3_mem with h | h <;> rw [h] <;> decide
    · change leftHex (toL (g 4)) = g 4; rcases hg4_mem with h | h <;> rw [h] <;> decide
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 5 u → leftHex (toL u) = u) (g 5) (hg 5)
  have hkL0 : kL = 0 := by
    have hL3 : leftHex (SimpleGraph.cycleRotate 6 kL 3) = 3 ∨
        leftHex (SimpleGraph.cycleRotate 6 kL 3) = 4 := by rw [← hkL 3]; exact hg3_mem
    have hL4 : leftHex (SimpleGraph.cycleRotate 6 kL 4) = 3 ∨
        leftHex (SimpleGraph.cycleRotate 6 kL 4) = 4 := by rw [← hkL 4]; exact hg4_mem
    exact (by decide : ∀ k : Fin 6,
      (leftHex (SimpleGraph.cycleRotate 6 k 3) = 3 ∨
        leftHex (SimpleGraph.cycleRotate 6 k 3) = 4) →
      (leftHex (SimpleGraph.cycleRotate 6 k 4) = 3 ∨
        leftHex (SimpleGraph.cycleRotate 6 k 4) = 4) → k = 0) kL hL3 hL4
  have hfixL : ∀ a : Fin 6, g (leftHex a) = leftHex a := fun a ↦ by
    rw [hkL a, hkL0, SimpleGraph.cycleRotate_apply, add_zero]
  let toR : Fin 10 → Fin 6 := ![0, 0, 0, 1, 0, 0, 5, 4, 3, 2]
  obtain ⟨kR, hkR⟩ := fig2_hex_rotate rightHex toR (by decide) (by decide) g hg fun a ↦ by
    fin_cases a
    · change rightHex (toR (g (leftHex 4))) = g (leftHex 4); rw [hfixL 4]; decide
    · change rightHex (toR (g (leftHex 3))) = g (leftHex 3); rw [hfixL 3]; decide
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 9 u → rightHex (toR u) = u) (g 9) (hg 9)
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 8 u → rightHex (toR u) = u) (g 8) (hg 8)
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 7 u → rightHex (toR u) = u) (g 7) (hg 7)
    · exact (by decide : ∀ u : Fin 10, fig2Graph.AdjOrEq 6 u → rightHex (toR u) = u) (g 6) (hg 6)
  have hkR0 : kR = 0 := by
    have hR0 : rightHex (SimpleGraph.cycleRotate 6 kR 0) = 4 := by rw [← hkR 0]; exact hfixL 4
    exact (by decide : ∀ k : Fin 6, rightHex (SimpleGraph.cycleRotate 6 k 0) = 4 → k = 0) kR hR0
  have hfixR : ∀ a : Fin 6, g (rightHex a) = rightHex a := fun a ↦ by
    rw [hkR a, hkR0, SimpleGraph.cycleRotate_apply, add_zero]
  refine SimpleGraph.DigitalMap.ext fun i ↦ ?_
  simp only [SimpleGraph.DigitalMap.id_apply]
  fin_cases i
  exacts [hfixL 0, hfixL 1, hfixL 2, hfixL 3, hfixL 4, hfixL 5, hfixR 5, hfixR 4, hfixR 3, hfixR 2]

/-- The $10$-vertex Boxer–Staecker double-hexagon digital image `(rigidFigureTwoSet, c_2)` in
$\mathbb{Z}^2$ is digitally rigid. -/
theorem rigidFigureTwo_isRigidDigital :
    IsRigidDigital ((Combinatorics.Grid.cuAdjGraph 2 2).induce rigidFigureTwoSet) :=
  (Iso.isRigidDigital_iff fig2Iso).mp fig2Graph_isRigidDigital

end RigidImages

end Papers.arxiv_2302_01383
