module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace

import PaperLib.Combinatorics.ElectricalNetwork.Basic

/-!
# Electrical Networks, Flows, and Harmonic Potentials on Graphs

Formalization under standard Lean axioms of the electrical network and discrete harmonic potential
foundations from Section 3.1 of Agelos Georgakopoulos and Alex Wendland, *"A study of 2-ended
graphs via harmonic functions"* (`arXiv:2304.13317v1`, <https://arxiv.org/abs/2304.13317v1>).

## Main declarations

* **Flows and Kirchhoff's Node Law**: `SimpleGraph.IsAntisymmFlow`, `SimpleGraph.netFlow`,
  `SimpleGraph.sum_netFlow_finset_eq_sum_boundary`, `SimpleGraph.IsKirchhoffNodeAt`,
  `SimpleGraph.IsSourcelessFlow`, `SimpleGraph.IsPQFlow`, `SimpleGraph.flowIntensity`,
  `SimpleGraph.netFlow_sink_eq_neg_flowIntensity`.
* **Walk sums, Kirchhoff's Cycle Law, and electrical currents**: `SimpleGraph.walkFlowSum`,
  `SimpleGraph.IsKirchhoffCycle`, `SimpleGraph.isKirchhoffCycle_iff_forall_isCycle`,
  `SimpleGraph.IsElectricalCurrent`.
* **Ohm's Law and discrete harmonicity**: `SimpleGraph.ohmDual`, `SimpleGraph.IsOhmPair`,
  `SimpleGraph.IsOhmPair.add_const`, `SimpleGraph.IsHarmonicAtVertex`,
  `(isHarmonic_iff_forall_isHarmonicAtVertex (G := SimpleGraph))`,
  `SimpleGraph.isHarmonicAtVertex_iff_eq_sum_div`,
  `SimpleGraph.isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair`,
  `SimpleGraph.isHarmonic_iff_isSourcelessFlow_ohmDual`.
* **Maximum and minimum principles**: `SimpleGraph.exists_counterexample_max_prin`,
  `SimpleGraph.eq_const_of_isHarmonicAtVertex_of_isMaxOn`,
  `SimpleGraph.eq_const_of_isHarmonicAtVertex_of_isMinOn`,
  `SimpleGraph.eq_const_of_finite_connected_isHarmonic`,
  `SimpleGraph.exists_mem_compl_le_and_ge_of_isHarmonicAtVertex`.
* **Ohm dual integration and branch-current bounds**:
  `SimpleGraph.exists_isOhmPair_iff_isKirchhoffCycle`, `SimpleGraph.exists_isOhmPair_grounded`,
  `SimpleGraph.sub_eq_const_of_isOhmPair`, `SimpleGraph.abs_le_one_of_isElectricalCurrent_one`,
  `SimpleGraph.abs_le_of_isElectricalCurrent`, `SimpleGraph.eq_of_isElectricalCurrent`,
  `SimpleGraph.exists_isElectricalCurrent_one_of_connected`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`), Section 3.1:
* Antisymmetric dart functions, net flow `f^*(x)`, `def KNL`, `p`-`q` flows, and flow intensity
  (`2-ended.tex:165-180`): `IsAntisymmFlow`, `netFlow`, `IsKirchhoffNodeAt`, `IsSourcelessFlow`,
  `IsPQFlow`, `flowIntensity`, `netFlow_sink_eq_neg_flowIntensity`.
* Kirchhoff's Cycle Law and cycle reduction (`2-ended.tex:181-183`): `walkFlowSum`,
  `IsKirchhoffCycle`, `isKirchhoffCycle_iff_forall_isCycle`.
* Electrical currents, Ohm's Law, and `def harm` (`2-ended.tex:185-196`): `IsElectricalCurrent`,
  `ohmDual`, `IsOhmPair`, `IsHarmonicAtVertex`.
* `prop knl` (`2-ended.tex:198-207`): `isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair`,
  `isHarmonic_iff_isSourcelessFlow_ohmDual`.
* `max prin` (`2-ended.tex:209-211`): `exists_counterexample_max_prin`,
  `eq_const_of_isHarmonicAtVertex_of_isMaxOn`, `eq_const_of_isHarmonicAtVertex_of_isMinOn`,
  `eq_const_of_finite_connected_isHarmonic`, `exists_mem_compl_le_and_ge_of_isHarmonicAtVertex`.
* `OD` (`2-ended.tex:213-215`): `exists_isOhmPair_iff_isKirchhoffCycle`,
  `exists_isOhmPair_grounded`, `sub_eq_const_of_isOhmPair`.
* `prop leq1` and finite unit current existence (`2-ended.tex:218-230`, used at `2-ended.tex:242`):
  `abs_le_one_of_isElectricalCurrent_one`, `abs_le_of_isElectricalCurrent`,
  `exists_isElectricalCurrent_one_of_connected`.

## Formalization Notes

* `max prin` (`2-ended.tex:209-211`, `arXiv:2304.13317v1`) states that if `G` is finite and
  connected and `u : V → ℝ` is harmonic at every vertex of a proper subset `V' ⊂ V` and attains its
  global maximum or minimum at a vertex of `V'`, then `u` is constant on `V`. Without connectivity
  of `G.induce V'` and adjacency of every vertex outside `V'` to `V'`, harmonicity on `V'` only
  forces constancy on the neighbourhood of the component of `V'` containing the extremum: on
  `cycleGraph 6` (`2`-regular, connected, vertex-transitive), `V' = {1}` induces a connected
  subgraph and `u = ![1, 1, 1, 0, 0, 0]` is harmonic on `V'` and attains its global maximum at
  `1 ∈ V'`, while `u 1 ≠ u 4` (`exists_counterexample_max_prin`). We formalize both the sharp
  interior-closure constancy theorems (`eq_const_of_isHarmonicAtVertex_of_isMaxOn`,
  `eq_const_of_isHarmonicAtVertex_of_isMinOn`) and the boundary extremum principle used later in
  Section 3.3 (`exists_mem_compl_le_and_ge_of_isHarmonicAtVertex`).
-/

@[expose] public section

open Set Finset BigOperators

namespace Papers.arxiv_2304_13317
open SimpleGraph

variable {V : Type*}

/-! ### 1. Antisymmetric Flows, Net Flow, and Kirchhoff's Node Law -/

/-- An oriented edge function `f : G.Dart → ℝ` is antisymmetric if reversing a dart negates its
value. -/
def IsAntisymmFlow (G : SimpleGraph V) (f : G.Dart → ℝ) : Prop :=
  ∀ d : G.Dart, f d.symm = -f d

theorem isAntisymmFlow_def (G : SimpleGraph V) (f : G.Dart → ℝ) :
    (IsAntisymmFlow G) f = ∀ d : G.Dart, f d.symm = -f d := rfl

@[simp, grind =]
theorem isAntisymmFlow_iff (G : SimpleGraph V) (f : G.Dart → ℝ) :
    (IsAntisymmFlow G) f ↔ ∀ d : G.Dart, f d.symm = -f d := Iff.rfl

/-- Net flow `f^*(x) = ∑_{y ~ x} f(x, y)` of an oriented edge function `f` out of vertex `x`. -/
noncomputable def netFlow (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) : ℝ :=
  ∑ y ∈ (G.neighborFinset x).attach, f ⟨(x, y.1), (G.mem_neighborFinset x y.1).mp y.2⟩

theorem netFlow_def (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) :
    (netFlow G) f x =
      ∑ y ∈ (G.neighborFinset x).attach, f ⟨(x, y.1), (G.mem_neighborFinset x y.1).mp y.2⟩ := rfl

/-- Dependent-`if` expansion of `SimpleGraph.netFlow` over `G.neighborFinset x`. -/
theorem netFlow_eq_sum_dite (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]
    (f : G.Dart → ℝ) (x : V) :
    (netFlow G) f x = ∑ y ∈ G.neighborFinset x, if h : G.Adj x y then f ⟨(x, y), h⟩ else 0 := by
  rw [netFlow_def, ← Finset.sum_attach (G.neighborFinset x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [(G.mem_neighborFinset x y.1).mp y.2]

@[simp, grind =]
theorem netFlow_zero (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    (netFlow G) 0 x = 0 := by
  simp [netFlow_def]

/-- Linearity of `SimpleGraph.netFlow` under addition. -/
theorem netFlow_add (G : SimpleGraph V) [G.LocallyFinite] (f g : G.Dart → ℝ) (x : V) :
    (netFlow G) (f + g) x = (netFlow G) f x + (netFlow G) g x := by
  simp [netFlow_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem netFlow_neg (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) :
    (netFlow G) (-f) x = -(netFlow G) f x := by
  simp [netFlow_def, Finset.sum_neg_distrib]

/-- Linearity of `SimpleGraph.netFlow` under real scalar multiplication. -/
theorem netFlow_smul (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (f : G.Dart → ℝ) (x : V) :
    (netFlow G) (c • f) x = c * (netFlow G) f x := by
  simp [netFlow_def, Finset.mul_sum]

/-- Cut double-counting identity on a finite graph: for any antisymmetric flow `f` and any vertex
subset `A`, the total net flow out of `A` equals the sum of `f` across darts from `A` to `Aᶜ`. -/
theorem sum_netFlow_finset_eq_sum_boundary [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableRel G.Adj] {f : G.Dart → ℝ} (hf : (IsAntisymmFlow G) f)
    (A : Finset V) :
    ∑ x ∈ A, (netFlow G) f x =
      ∑ x ∈ A, ∑ z ∈ Aᶜ, if h : G.Adj x z then f ⟨(x, z), h⟩ else 0 := by
  let g : V → V → ℝ := fun x y ↦ if h : G.Adj x y then f ⟨(x, y), h⟩ else 0
  have hnet : ∀ x : V, (netFlow G) f x = ∑ y : V, g x y := fun x ↦ by
    rw [netFlow_eq_sum_dite]
    have hnb : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by ext y; simp
    rw [hnb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : G.Adj x y <;> simp [g, h]
  have hskew : ∀ x y : V, g x y = -g y x := fun x y ↦ by
    by_cases h : G.Adj x y
    · have h' : G.Adj y x := h.symm
      have hd := hf ⟨(y, x), h'⟩
      simp only [Dart.symm_mk, Prod.swap_prod_mk] at hd
      simp [g, h, h', hd]
    · have h' : ¬ G.Adj y x := fun hyx ↦ h hyx.symm
      simp [g, h, h']
  have hint : ∑ x ∈ A, ∑ y ∈ A, g x y = 0 := by
    have hswap : ∑ x ∈ A, ∑ y ∈ A, g x y = -(∑ x ∈ A, ∑ y ∈ A, g x y) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ hskew y x
    linarith
  have hsplit : ∀ x : V, ∑ y : V, g x y = (∑ y ∈ A, g x y) + ∑ z ∈ Aᶜ, g x z := fun x ↦
    (Finset.sum_add_sum_compl A (g x)).symm
  simp_rw [hnet, hsplit, Finset.sum_add_distrib]
  rw [hint, zero_add]

/-- An oriented edge function `f` satisfies Kirchhoff's Node Law at `x` if its net flow out of `x`
is zero. -/
def IsKirchhoffNodeAt (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) : Prop :=
  (netFlow G) f x = 0

theorem isKirchhoffNodeAt_def (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) :
    (IsKirchhoffNodeAt G) f x = ((netFlow G) f x = 0) := rfl

@[simp, grind =]
theorem isKirchhoffNodeAt_iff (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) (x : V) :
    (IsKirchhoffNodeAt G) f x ↔ (netFlow G) f x = 0 := Iff.rfl

/-- A sourceless flow on `G` is an antisymmetric dart function satisfying Kirchhoff's Node Law at
every vertex. -/
def IsSourcelessFlow (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) : Prop :=
  (IsAntisymmFlow G) f ∧ ∀ x : V, (IsKirchhoffNodeAt G) f x

theorem isSourcelessFlow_def (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) :
    (IsSourcelessFlow G) f = ((IsAntisymmFlow G) f ∧ ∀ x : V, (IsKirchhoffNodeAt G) f x) := rfl

@[simp, grind =]
theorem isSourcelessFlow_iff (G : SimpleGraph V) [G.LocallyFinite] (f : G.Dart → ℝ) :
    (IsSourcelessFlow G) f ↔ (IsAntisymmFlow G) f ∧ ∀ x : V, (IsKirchhoffNodeAt G) f x := Iff.rfl

/-- A `p`-`q` flow on `G` (for distinct vertices `p ≠ q`) is an antisymmetric dart function
satisfying Kirchhoff's Node Law at every vertex outside `{p, q}`. -/
def IsPQFlow (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (f : G.Dart → ℝ) : Prop :=
  p ≠ q ∧ (IsAntisymmFlow G) f ∧ ∀ x : V, x ≠ p → x ≠ q → (IsKirchhoffNodeAt G) f x

theorem isPQFlow_def (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (f : G.Dart → ℝ) :
    (IsPQFlow G) p q f =
      (p ≠ q ∧ (IsAntisymmFlow G) f ∧ ∀ x : V, x ≠ p → x ≠ q → (IsKirchhoffNodeAt G) f x) := rfl

@[simp, grind =]
theorem isPQFlow_iff (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (f : G.Dart → ℝ) :
    (IsPQFlow G) p q f ↔
      p ≠ q ∧ (IsAntisymmFlow G) f ∧ ∀ x : V, x ≠ p → x ≠ q → (IsKirchhoffNodeAt G) f x := Iff.rfl

/-- Intensity `f^*(p)` of a flow `f` with source vertex `p`. -/
noncomputable def flowIntensity (G : SimpleGraph V) [G.LocallyFinite] (p : V)
    (f : G.Dart → ℝ) : ℝ :=
  (netFlow G) f p

theorem flowIntensity_def (G : SimpleGraph V) [G.LocallyFinite] (p : V) (f : G.Dart → ℝ) :
    (flowIntensity G) p f = (netFlow G) f p := rfl

@[simp, grind =]
theorem flowIntensity_apply (G : SimpleGraph V) [G.LocallyFinite] (p : V) (f : G.Dart → ℝ) :
    (flowIntensity G) p f = (netFlow G) f p := rfl

/-- On a finite graph, the net flow of any `p`-`q` flow out of the sink `q` equals minus its
intensity out of `p`. -/
theorem netFlow_sink_eq_neg_flowIntensity [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {p q : V} {f : G.Dart → ℝ} (hf : (IsPQFlow G) p q f) :
    (netFlow G) f q = -(flowIntensity G) p f := by
  classical
  cases nonempty_fintype V
  rcases hf with ⟨hpq, hanti, hknl⟩
  have htot : ∑ x : V, (netFlow G) f x = 0 := by
    have hb := sum_netFlow_finset_eq_sum_boundary hanti (Finset.univ : Finset V)
    simpa using hb
  have hpt : ∀ x : V, (netFlow G) f x =
      (if x = p then (netFlow G) f p else 0) + (if x = q then (netFlow G) f q else 0) := fun x ↦ by
    by_cases hxp : x = p
    · subst hxp; simp [hpq]
    · by_cases hxq : x = q
      · subst hxq; simp [hxp]
      · simp [hxp, hxq, ((isKirchhoffNodeAt_iff (G := G)) f x).mp (hknl x hxp hxq)]
  have htot' : ∑ x : V,
      ((if x = p then (netFlow G) f p else 0) + (if x = q then (netFlow G) f q else 0)) =
      ∑ x : V, (netFlow G) f x :=
    Finset.sum_congr rfl fun x _ ↦ (hpt x).symm
  rw [htot] at htot'
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot'
  rw [flowIntensity_apply]
  linarith

/-! ### 2. Walk Sums, Kirchhoff's Cycle Law, and Electrical Currents -/

/-- Sum of an oriented edge function `f` along the darts traversed by a walk `w`. -/
def walkFlowSum (G : SimpleGraph V) (f : G.Dart → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons h p => f ⟨(_, _), h⟩ + (walkFlowSum G) f p

@[simp, grind =]
theorem walkFlowSum_nil (G : SimpleGraph V) (f : G.Dart → ℝ) (u : V) :
    (walkFlowSum G) f (.nil : G.Walk u u) = 0 := rfl

@[simp, grind =]
theorem walkFlowSum_cons (G : SimpleGraph V) (f : G.Dart → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    (walkFlowSum G) f (.cons h p) = f ⟨(u, v), h⟩ + (walkFlowSum G) f p := rfl

@[simp, grind =]
theorem walkFlowSum_append (G : SimpleGraph V) (f : G.Dart → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (walkFlowSum G) f (p.append q) = (walkFlowSum G) f p + (walkFlowSum G) f q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Reversing a walk negates `SimpleGraph.walkFlowSum` for any antisymmetric dart function. -/
theorem walkFlowSum_reverse {G : SimpleGraph V} {f : G.Dart → ℝ} (hf : (IsAntisymmFlow G) f)
    {u v : V} (p : G.Walk u v) :
    (walkFlowSum G) f p.reverse = -(walkFlowSum G) f p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkFlowSum_append, ih, walkFlowSum_cons, walkFlowSum_cons,
      walkFlowSum_nil, add_zero]
    have hd := hf ⟨(_, _), h⟩
    simp only [Dart.symm_mk, Prod.swap_prod_mk] at hd
    rw [hd]
    ring

/-- An oriented edge function `f` satisfies Kirchhoff's Cycle Law if its sum along every closed
walk vanishes. -/
def IsKirchhoffCycle (G : SimpleGraph V) (f : G.Dart → ℝ) : Prop :=
  ∀ (x : V) (w : G.Walk x x), (walkFlowSum G) f w = 0

theorem isKirchhoffCycle_def (G : SimpleGraph V) (f : G.Dart → ℝ) :
    (IsKirchhoffCycle G) f = ∀ (x : V) (w : G.Walk x x), (walkFlowSum G) f w = 0 := rfl

@[simp, grind =]
theorem isKirchhoffCycle_iff (G : SimpleGraph V) (f : G.Dart → ℝ) :
    (IsKirchhoffCycle G) f ↔ ∀ (x : V) (w : G.Walk x x), (walkFlowSum G) f w = 0 := Iff.rfl

private lemma exists_closed_subwalk_of_not_nodup {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hnd : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = (q₁.append q₂).append q₃ := by
  induction q with
  | nil => simp at hnd
  | @cons u v w h q' ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases humem : u ∈ q'.support
    · obtain ⟨r₁, r₂, rfl⟩ := q'.mem_support_iff_exists_append.mp humem
      exact ⟨u, .nil, .cons h r₁, r₂, Nat.succ_pos _, rfl⟩
    · obtain ⟨z, q₁, q₂, q₃, hpos, rfl⟩ := ih (hnd humem)
      exact ⟨z, .cons h q₁, q₂, q₃, hpos, rfl⟩

private lemma snd_mem_support_of_mem_edges {G : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (q : G.Walk a b), s(x, y) ∈ q.edges → y ∈ q.support
  | _, _, .nil, h => by simp at h
  | a, _, .cons hadj q', h => by
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.support_cons, List.mem_cons]
    rcases h with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr q'.start_mem_support
      · exact Or.inl rfl
    · exact Or.inr (snd_mem_support_of_mem_edges q' hmem)

/-- For an antisymmetric flow `f`, Kirchhoff's Cycle Law over all closed walks is equivalent to
vanishing along every simple cycle. -/
theorem isKirchhoffCycle_iff_forall_isCycle {G : SimpleGraph V} {f : G.Dart → ℝ}
    (hf : (IsAntisymmFlow G) f) :
    (IsKirchhoffCycle G) f ↔ ∀ (x : V) (c : G.Walk x x), c.IsCycle → (walkFlowSum G) f c = 0 := by
  refine ⟨fun h x c _ ↦ h x c, fun hcyc x w ↦ ?_⟩
  suffices ∀ (n : ℕ) (x : V) (w : G.Walk x x), w.length = n → (walkFlowSum G) f w = 0 from
    this w.length x w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x w hlen
    match w with
    | .nil => simp
    | .cons (v := y) h₁ p =>
      by_cases hp : p.IsPath
      · by_cases he : s(x, y) ∈ p.edges
        · cases p with
          | nil => exact (h₁.ne rfl).elim
          | @cons _ z _ h₂ p' =>
            have hp_cons := (Walk.cons_isPath_iff h₂ p').mp hp
            rw [Walk.edges_cons, List.mem_cons] at he
            rcases he with heq | hmem
            · have hzx : z = x := by
                rcases Sym2.eq_iff.mp heq with ⟨hxy, _⟩ | ⟨rfl, _⟩
                · exact (h₁.ne hxy).elim
                · rfl
              subst hzx
              have hlen' : p'.length < n := by
                simp only [Walk.length_cons] at hlen; omega
              have hp'0 := ih p'.length hlen' _ p' rfl
              have hd := hf ⟨(_, _), h₁⟩
              simp only [Dart.symm_mk, Prod.swap_prod_mk] at hd
              simp [hp'0, hd]
            · exact (hp_cons.2 (snd_mem_support_of_mem_edges p' hmem)).elim
        · exact hcyc x (.cons h₁ p) ((Walk.cons_isCycle_iff p h₁).mpr ⟨hp, he⟩)
      · have hnd : ¬ p.support.Nodup := fun h ↦ hp (Walk.IsPath.mk' h)
        obtain ⟨z, q₁, q₂, q₃, hpos, rfl⟩ := exists_closed_subwalk_of_not_nodup p hnd
        have hlen_tot : q₁.length + q₂.length + q₃.length + 1 = n := by
          simpa [Walk.length_append] using hlen
        have hq₂0 : (walkFlowSum G) f q₂ = 0 :=
          ih q₂.length (by omega) z q₂ rfl
        have hw'0 : (walkFlowSum G) f (.cons h₁ (q₁.append q₃)) = 0 :=
          ih (q₁.length + q₃.length + 1) (by omega) x (.cons h₁ (q₁.append q₃))
            (by simp [Walk.length_append])
        simp only [walkFlowSum_cons, walkFlowSum_append] at hw'0 ⊢
        linarith

/-- An electrical current of intensity `I` from `p` to `q` in `G` is a `p`-`q` flow satisfying
Kirchhoff's Cycle Law with net flow `I` out of `p` and `-I` out of `q`. -/
def IsElectricalCurrent (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (I : ℝ)
    (f : G.Dart → ℝ) : Prop :=
  (IsPQFlow G) p q f ∧ (IsKirchhoffCycle G) f ∧ (netFlow G) f p = I ∧ (netFlow G) f q = -I

theorem isElectricalCurrent_def (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (I : ℝ)
    (f : G.Dart → ℝ) :
    (IsElectricalCurrent G) p q I f =
      (IsPQFlow G p q f ∧ IsKirchhoffCycle G f ∧ netFlow G f p = I ∧ netFlow G f q = -I) := rfl

@[simp, grind =]
theorem isElectricalCurrent_iff (G : SimpleGraph V) [G.LocallyFinite] (p q : V) (I : ℝ)
    (f : G.Dart → ℝ) :
    (IsElectricalCurrent G) p q I f ↔
      IsPQFlow G p q f ∧ IsKirchhoffCycle G f ∧ netFlow G f p = I ∧ netFlow G f q = -I := Iff.rfl

/-! ### 3. Ohm's Law, Ohm Duals, and Discrete Harmonicity -/

/-- The Ohm dual `∂u` of a vertex function `u : V → ℝ`, sending a dart `(x, y)` to `u x - u y`. -/
def ohmDual (G : SimpleGraph V) (u : V → ℝ) (d : G.Dart) : ℝ :=
  u d.fst - u d.snd

theorem ohmDual_def (G : SimpleGraph V) (u : V → ℝ) :
    (ohmDual G) u = fun d : G.Dart ↦ u d.fst - u d.snd := rfl

@[simp, grind =]
theorem ohmDual_apply (G : SimpleGraph V) (u : V → ℝ) (d : G.Dart) :
    (ohmDual G) u d = u d.fst - u d.snd := rfl

/-- Every Ohm dual `G.ohmDual u` is an antisymmetric flow. -/
theorem isAntisymmFlow_ohmDual (G : SimpleGraph V) (u : V → ℝ) :
    (IsAntisymmFlow G) ((ohmDual G) u) := by
  rintro ⟨⟨x, y⟩, h⟩
  simp only [Dart.symm_mk, Prod.swap_prod_mk, ohmDual_apply]
  ring

@[simp, grind =]
theorem walkFlowSum_ohmDual (G : SimpleGraph V) (u : V → ℝ) {x y : V} (w : G.Walk x y) :
    (walkFlowSum G) ((ohmDual G) u) w = u x - u y := by
  induction w with
  | nil => simp
  | cons h p ih =>
    simp only [walkFlowSum_cons, ohmDual_apply, ih]
    ring

/-- Every Ohm dual `G.ohmDual u` satisfies Kirchhoff's Cycle Law. -/
theorem isKirchhoffCycle_ohmDual (G : SimpleGraph V) (u : V → ℝ) :
    (IsKirchhoffCycle G) ((ohmDual G) u) := by
  intro x w
  simp

/-- A dart function `i : G.Dart → ℝ` and a vertex potential `u : V → ℝ` satisfy Ohm's Law if
`i d = u d.fst - u d.snd` for every dart `d`. -/
def IsOhmPair (G : SimpleGraph V) (i : G.Dart → ℝ) (u : V → ℝ) : Prop :=
  ∀ d : G.Dart, i d = (ohmDual G) u d

theorem isOhmPair_def (G : SimpleGraph V) (i : G.Dart → ℝ) (u : V → ℝ) :
    (IsOhmPair G) i u = ∀ d : G.Dart, i d = (ohmDual G) u d := rfl

@[simp, grind =]
theorem isOhmPair_iff (G : SimpleGraph V) (i : G.Dart → ℝ) (u : V → ℝ) :
    (IsOhmPair G) i u ↔ ∀ d : G.Dart, i d = (ohmDual G) u d := Iff.rfl

/-- Adding an additive constant `a` to the potential `u` preserves Ohm's Law. -/
theorem IsOhmPair.add_const {G : SimpleGraph V} {i : G.Dart → ℝ} {u : V → ℝ}
    (h : (IsOhmPair G) i u) (a : ℝ) :
    (IsOhmPair G) i (fun x ↦ u x + a) := by
  intro d
  rw [h d, ohmDual_apply, ohmDual_apply]
  ring

/-- A function `u : V → ℝ` is harmonic at a vertex `x` of a locally finite graph `G` if
`(G.degree x : ℝ) * u x = ∑ y ∈ G.neighborFinset x, u y`. -/
def IsHarmonicAtVertex (G : SimpleGraph V) [G.LocallyFinite] (u : V → ℝ) (x : V) : Prop :=
  (G.degree x : ℝ) * u x = ∑ y ∈ G.neighborFinset x, u y

theorem isHarmonicAtVertex_def (G : SimpleGraph V) [G.LocallyFinite] (u : V → ℝ) (x : V) :
    (IsHarmonicAtVertex G) u x = ((G.degree x : ℝ) * u x = ∑ y ∈ G.neighborFinset x, u y) := rfl

@[simp, grind =]
theorem isHarmonicAtVertex_iff (G : SimpleGraph V) [G.LocallyFinite] (u : V → ℝ) (x : V) :
    (IsHarmonicAtVertex G) u x ↔ (G.degree x : ℝ) * u x = ∑ y ∈ G.neighborFinset x, u y := Iff.rfl

/-- Global harmonicity `SimpleGraph.IsHarmonic` holds if and only if `u` is harmonic at every
vertex. -/
theorem isHarmonic_iff_forall_isHarmonicAtVertex (G : SimpleGraph V) [G.LocallyFinite]
    (u : V → ℝ) :
    G.IsHarmonic u ↔ ∀ x : V, (IsHarmonicAtVertex G) u x := Iff.rfl

/-- At a non-isolated vertex (`0 < G.degree x`), harmonicity is equivalent to the neighbour-average
identity `u x = (∑_{y ~ x} u y) / deg(x)`. -/
theorem isHarmonicAtVertex_iff_eq_sum_div {G : SimpleGraph V} [G.LocallyFinite]
    {u : V → ℝ} {x : V} (hdeg : 0 < G.degree x) :
    (IsHarmonicAtVertex G) u x ↔ u x = (∑ y ∈ G.neighborFinset x, u y) / (G.degree x : ℝ) := by
  have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  rw [isHarmonicAtVertex_iff, eq_div_iff hne, mul_comm]

/-- Net flow of `G.ohmDual u` out of `x` equals `deg(x) * u(x) - ∑_{y ~ x} u(y)`. -/
theorem netFlow_ohmDual (G : SimpleGraph V) [G.LocallyFinite] (u : V → ℝ) (x : V) :
    (netFlow G) ((ohmDual G) u) x = (G.degree x : ℝ) * u x - ∑ y ∈ G.neighborFinset x, u y := by
  rw [netFlow_def]
  simp only [ohmDual_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, card_neighborFinset_eq_degree,
    nsmul_eq_mul, Finset.sum_attach (G.neighborFinset x) u]

/-- If `i` and `u` satisfy Ohm's Law on a locally finite graph `G`, then `u` is harmonic at `x` if
and only if `i` satisfies Kirchhoff's Node Law at `x`. -/
theorem isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair {G : SimpleGraph V}
    [G.LocallyFinite] {i : G.Dart → ℝ} {u : V → ℝ} (hiu : (IsOhmPair G) i u) (x : V) :
    (IsHarmonicAtVertex G) u x ↔ (IsKirchhoffNodeAt G) i x := by
  have hi : i = (ohmDual G) u := funext hiu
  rw [hi, isKirchhoffNodeAt_iff, netFlow_ohmDual, isHarmonicAtVertex_iff, sub_eq_zero]

/-- A function `u : V → ℝ` on a locally finite graph `G` is harmonic everywhere if and only if its
Ohm dual `G.ohmDual u` is a sourceless flow. -/
theorem isHarmonic_iff_isSourcelessFlow_ohmDual (G : SimpleGraph V) [G.LocallyFinite]
    (u : V → ℝ) :
    G.IsHarmonic u ↔ (IsSourcelessFlow G) ((ohmDual G) u) := by
  rw [isHarmonic_iff_forall_isHarmonicAtVertex, isSourcelessFlow_iff]
  refine ⟨fun h ↦ ⟨(isAntisymmFlow_ohmDual (G := G)) u, fun x ↦
      (isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair (fun _ ↦ rfl) x).mp (h x)⟩,
    fun ⟨_, h⟩ x ↦
      (isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair (fun _ ↦ rfl) x).mpr (h x)⟩

/-! ### 4. Maximum and Minimum Principles and Subset Counterexample -/

/-- Counterexample showing that harmonicity on a proper subset `V' ⊂ V` of a finite connected
`2`-regular graph `G`, even when `G.induce V'` is connected and `u` attains its global maximum on
`V` inside `V'`, does not force `u` to be constant on `V` when vertices outside `V'` lack
neighbours in `V'`: on `cycleGraph 6` with `V' = {1}` and `u = ![1, 1, 1, 0, 0, 0]`, `u` is
harmonic on `V'` and attains its global maximum at `1 ∈ V'`, yet `u 1 ≠ u 4`. -/
theorem exists_counterexample_max_prin :
    ∃ (V' : Set (Fin 6)) (u : Fin 6 → ℝ),
      (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      V' ⊂ Set.univ ∧
      ((cycleGraph 6).induce V').Connected ∧
      (∀ x ∈ V', (IsHarmonicAtVertex (cycleGraph 6)) u x) ∧
      (∃ x₀ ∈ V', ∀ y : Fin 6, u y ≤ u x₀) ∧
      u 1 ≠ u 4 := by
  let V' : Set (Fin 6) := {(1 : Fin 6)}
  let u : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]
  refine ⟨V', u, connected_cycleGraph_add_one, fun v ↦ cycleGraph_degree_three_le, ?_, ?_, ?_, ?_,
    by simp [u]⟩
  · refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
    have h0 : (0 : Fin 6) ∈ V' := h trivial
    simp [V'] at h0
  · have : Nonempty V' := ⟨⟨1, rfl⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    have hab : (⟨a, ha⟩ : V') = ⟨b, hb⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    rw [hab]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, isHarmonicAtVertex_iff]
    have hdeg : (cycleGraph 6).degree (1 : Fin 6) = 2 := cycleGraph_degree_three_le
    have hnb : (cycleGraph 6).neighborFinset (1 : Fin 6) = {(0 : Fin 6), (2 : Fin 6)} := by
      simpa using (cycleGraph_neighborFinset (n := 4) (v := (1 : Fin 6)))
    rw [hdeg, hnb, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 2)]
    simp [u]
    norm_num
  · refine ⟨1, rfl, fun y ↦ ?_⟩
    fin_cases y <;> simp [u]

private lemma eq_of_isHarmonicAtVertex_of_forall_le {G : SimpleGraph V} [G.LocallyFinite]
    {u : V → ℝ} {x : V} (hu : (IsHarmonicAtVertex G) u x)
    (hle : ∀ y ∈ G.neighborFinset x, u y ≤ u x) {y : V} (hadj : G.Adj x y) :
    u y = u x := by
  have hsum : ∑ z ∈ G.neighborFinset x, (u x - u z) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
      ((isHarmonicAtVertex_iff (G := G)) u x).mp hu, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ sub_nonneg.mpr (hle z hz)).mp hsum y
    ((G.mem_neighborFinset x y).mpr hadj)
  linarith

private lemma isHarmonicAtVertex_neg {G : SimpleGraph V} [G.LocallyFinite] {u : V → ℝ} {x : V}
    (hu : (IsHarmonicAtVertex G) u x) :
    (IsHarmonicAtVertex G) (-u) x := by
  rw [isHarmonicAtVertex_iff] at hu ⊢
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, hu]

/-- Maximum principle on a dominating connected subset of a locally finite graph `G`: if
`G.induce V'` is preconnected, every vertex outside `V'` is adjacent to some vertex of `V'`, and
`u` is harmonic at every vertex of `V'` and attains its global maximum on `V` at some `x₀ ∈ V'`,
then `u` is constant on `V`. -/
theorem eq_const_of_isHarmonicAtVertex_of_isMaxOn {G : SimpleGraph V}
    [G.LocallyFinite] {V' : Set V} {u : V → ℝ}
    (hpre : (G.induce V').Preconnected)
    (hdom : ∀ z ∉ V', ∃ x ∈ V', G.Adj x z)
    (hharm : ∀ x ∈ V', (IsHarmonicAtVertex G) u x)
    {x₀ : V} (hx₀ : x₀ ∈ V') (hmax : ∀ y : V, u y ≤ u x₀) (x y : V) :
    u x = u y := by
  have hwalk : ∀ {a b : V'} (p : (G.induce V').Walk a b), u a.1 = u x₀ → u b.1 = u x₀ := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons v w t hadj q ih =>
      intro hv
      have hw : u w.1 = u v.1 :=
        eq_of_isHarmonicAtVertex_of_forall_le (hharm v.1 v.2)
          (fun z _ ↦ (hmax z).trans hv.symm.le) hadj
      exact ih (hw.trans hv)
  have hV' : ∀ z ∈ V', u z = u x₀ := fun z hz ↦
    hwalk (hpre ⟨x₀, hx₀⟩ ⟨z, hz⟩).some rfl
  have hall : ∀ z : V, u z = u x₀ := fun z ↦ by
    by_cases hz : z ∈ V'
    · exact hV' z hz
    · obtain ⟨w, hw, hadj⟩ := hdom z hz
      have hwu : u w = u x₀ := hV' w hw
      exact (eq_of_isHarmonicAtVertex_of_forall_le (hharm w hw)
        (fun t _ ↦ (hmax t).trans hwu.symm.le) hadj).trans hwu
  rw [hall x, hall y]

/-- Minimum principle on a dominating connected subset of a locally finite graph `G`: if
`G.induce V'` is preconnected, every vertex outside `V'` is adjacent to some vertex of `V'`, and
`u` is harmonic at every vertex of `V'` and attains its global minimum on `V` at some `x₀ ∈ V'`,
then `u` is constant on `V`. -/
theorem eq_const_of_isHarmonicAtVertex_of_isMinOn {G : SimpleGraph V}
    [G.LocallyFinite] {V' : Set V} {u : V → ℝ}
    (hpre : (G.induce V').Preconnected)
    (hdom : ∀ z ∉ V', ∃ x ∈ V', G.Adj x z)
    (hharm : ∀ x ∈ V', (IsHarmonicAtVertex G) u x)
    {x₀ : V} (hx₀ : x₀ ∈ V') (hmin : ∀ y : V, u x₀ ≤ u y) (x y : V) :
    u x = u y := by
  have hneg := eq_const_of_isHarmonicAtVertex_of_isMaxOn (u := -u) hpre hdom
    (fun z hz ↦ isHarmonicAtVertex_neg (hharm z hz)) hx₀ (fun z ↦ neg_le_neg (hmin z)) x y
  simpa using hneg

/-- On a finite connected graph `G`, every globally harmonic function `u : V → ℝ` is constant. -/
theorem eq_const_of_finite_connected_isHarmonic [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {u : V → ℝ} (hu : G.IsHarmonic u) (x y : V) :
    u x = u y := by
  classical
  have : Nonempty V := hconn.nonempty
  cases nonempty_fintype V
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hpre : (G.induce (Set.univ : Set V)).Preconnected := by
    rintro ⟨a, _⟩ ⟨b, _⟩
    obtain ⟨p⟩ := hconn.preconnected a b
    induction p with
    | nil => exact Reachable.rfl
    | @cons s t _ hadj _ ih =>
      exact (Adj.reachable (G := G.induce (Set.univ : Set V)) (u := ⟨s, trivial⟩)
        (v := ⟨t, trivial⟩) hadj).trans (ih trivial trivial)
  exact eq_const_of_isHarmonicAtVertex_of_isMaxOn hpre (fun _ hz ↦ (hz trivial).elim)
    (fun z _ ↦ ((isHarmonic_iff_forall_isHarmonicAtVertex (G := G)) u).mp hu z) trivial
    (fun z ↦ hx₀ z (Finset.mem_univ z)) x y

private lemma exists_mem_compl_ge_of_isHarmonicAtVertex [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {V' : Set V} {u : V → ℝ}
    (hreach : ∀ x : V, ∃ b ∉ V', G.Reachable x b)
    (hharm : ∀ x ∈ V', (IsHarmonicAtVertex G) u x) (x : V) :
    ∃ b ∉ V', u x ≤ u b := by
  classical
  cases nonempty_fintype V
  let C : Finset V := Finset.univ.filter (G.Reachable x)
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.rfl⟩
  obtain ⟨x₀, hx₀C, hmaxC⟩ := Finset.exists_max_image C u ⟨x, hxC⟩
  have hxx₀ : G.Reachable x x₀ := (Finset.mem_filter.mp hx₀C).2
  have hux_le : u x ≤ u x₀ := hmaxC x hxC
  obtain ⟨b, hb, ⟨p⟩⟩ := hreach x₀
  have hwalk : ∀ {y t : V} (q : G.Walk y t), t ∉ V' → G.Reachable x y → u y = u x₀ →
      ∃ b' ∉ V', u x₀ ≤ u b' := by
    intro y t q
    induction q with
    | nil =>
      intro ht _ huy
      exact ⟨_, ht, huy.ge⟩
    | @cons y z _ hadj q' ih =>
      intro ht hxy huy
      by_cases hy : y ∈ V'
      · have hle : ∀ w ∈ G.neighborFinset y, u w ≤ u y := fun w hw ↦ by
          have hwC : w ∈ C := Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, hxy.trans ((G.mem_neighborFinset y w).mp hw).reachable⟩
          exact (hmaxC w hwC).trans huy.symm.le
        have huz : u z = u x₀ :=
          (eq_of_isHarmonicAtVertex_of_forall_le (hharm y hy) hle hadj).trans huy
        exact ih ht (hxy.trans hadj.reachable) huz
      · exact ⟨y, hy, huy.ge⟩
  obtain ⟨b', hb', hxb'⟩ := hwalk p hb hxx₀ rfl
  exact ⟨b', hb', hux_le.trans hxb'⟩

/-- Boundary minimum and maximum principle on finite graphs: if every vertex of `G` can reach some
vertex outside `V'` and `u : V → ℝ` is harmonic at every vertex of `V'`, then for every vertex
`x : V`, `u x` is bounded below and above by values of `u` outside `V'`. -/
theorem exists_mem_compl_le_and_ge_of_isHarmonicAtVertex [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {V' : Set V} {u : V → ℝ}
    (hreach : ∀ x : V, ∃ b ∉ V', G.Reachable x b)
    (hharm : ∀ x ∈ V', (IsHarmonicAtVertex G) u x) (x : V) :
    (∃ b ∉ V', u b ≤ u x) ∧ (∃ b ∉ V', u x ≤ u b) := by
  refine ⟨?_, exists_mem_compl_ge_of_isHarmonicAtVertex hreach hharm x⟩
  obtain ⟨b, hb, hle⟩ := exists_mem_compl_ge_of_isHarmonicAtVertex (u := -u) hreach
    (fun z hz ↦ isHarmonicAtVertex_neg (hharm z hz)) x
  exact ⟨b, hb, neg_le_neg_iff.mp hle⟩

/-! ### 5. Integration of Kirchhoff's Cycle Law (Ohm Dual Potentials) -/

private lemma walkFlowSum_eq_of_isKirchhoffCycle {G : SimpleGraph V} {i : G.Dart → ℝ}
    (hi : (IsAntisymmFlow G) i) (hkcl : (IsKirchhoffCycle G) i) {x y : V}
    (p₁ p₂ : G.Walk x y) :
    (walkFlowSum G) i p₁ = (walkFlowSum G) i p₂ := by
  have h0 := hkcl x (p₁.append p₂.reverse)
  rw [walkFlowSum_append, walkFlowSum_reverse hi] at h0
  linarith

private noncomputable def potentialFrom (G : SimpleGraph V) (i : G.Dart → ℝ) (o x : V) : ℝ :=
  by classical exact if h : G.Reachable o x then -(walkFlowSum G) i h.some else 0

private lemma potentialFrom_self {G : SimpleGraph V} {i : G.Dart → ℝ}
    (hkcl : (IsKirchhoffCycle G) i) (o : V) :
    (potentialFrom (G := G)) i o o = 0 := by
  classical
  have hr : G.Reachable o o := Reachable.rfl
  simp [potentialFrom, hkcl o hr.some]

private lemma potentialFrom_sub_of_reachable {G : SimpleGraph V} {i : G.Dart → ℝ}
    (hi : (IsAntisymmFlow G) i) (hkcl : (IsKirchhoffCycle G) i) {o x y : V}
    (hx : G.Reachable o x) (hadj : G.Adj x y) :
    (potentialFrom (G := G)) i o x - (potentialFrom (G := G)) i o y = i ⟨(x, y), hadj⟩ := by
  classical
  have hy : G.Reachable o y := hx.trans hadj.reachable
  simp only [potentialFrom, hx, hy, ↓reduceDIte]
  have heq := walkFlowSum_eq_of_isKirchhoffCycle hi hkcl hy.some (hx.some.append (.cons hadj .nil))
  rw [walkFlowSum_append, walkFlowSum_cons, walkFlowSum_nil, add_zero] at heq
  linarith

private lemma exists_isOhmPair_of_isKirchhoffCycle {G : SimpleGraph V} {i : G.Dart → ℝ}
    (hi : (IsAntisymmFlow G) i) (hkcl : (IsKirchhoffCycle G) i) :
    ∃ u : V → ℝ, (IsOhmPair G) i u := by
  let rep : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c ↦ c.exists_rep.choose_spec
  refine ⟨fun x ↦ (potentialFrom (G := G)) i (rep (G.connectedComponentMk x)) x, fun d ↦ ?_⟩
  have hcomp : G.connectedComponentMk d.fst = G.connectedComponentMk d.snd :=
    ConnectedComponent.sound d.adj.reachable
  have hreach : G.Reachable (rep (G.connectedComponentMk d.fst)) d.fst :=
    ConnectedComponent.exact (hrep (G.connectedComponentMk d.fst))
  rw [ohmDual_apply, ← hcomp]
  exact (potentialFrom_sub_of_reachable hi hkcl hreach d.adj).symm

/-- On a connected graph `G`, any antisymmetric flow `i` satisfying Kirchhoff's Cycle Law admits an
Ohm dual potential `u : V → ℝ` grounded at `u o = 0`. -/
theorem exists_isOhmPair_grounded {G : SimpleGraph V} (hconn : G.Connected)
    {i : G.Dart → ℝ} (hi : (IsAntisymmFlow G) i) (hkcl : (IsKirchhoffCycle G) i) (o : V) :
    ∃ u : V → ℝ, (IsOhmPair G) i u ∧ u o = 0 := by
  refine ⟨(potentialFrom (G := G)) i o, fun d ↦ ?_, potentialFrom_self hkcl o⟩
  rw [ohmDual_apply]
  exact (potentialFrom_sub_of_reachable hi hkcl (hconn.preconnected o d.fst) d.adj).symm

/-- On a connected graph `G`, an antisymmetric dart function `i` admits an Ohm dual potential `u`
if and only if `i` satisfies Kirchhoff's Cycle Law. -/
theorem exists_isOhmPair_iff_isKirchhoffCycle {G : SimpleGraph V} (hconn : G.Connected)
    {i : G.Dart → ℝ} (hi : (IsAntisymmFlow G) i) :
    (∃ u : V → ℝ, (IsOhmPair G) i u) ↔ (IsKirchhoffCycle G) i := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hkcl ↦ ?_⟩
  · have heq : i = (ohmDual G) u := funext hu
    rw [heq]
    exact (isKirchhoffCycle_ohmDual (G := G)) u
  · obtain ⟨u, hu, -⟩ := exists_isOhmPair_grounded hconn hi hkcl hconn.nonempty.some
    exact ⟨u, hu⟩

/-- On a connected graph `G`, any two Ohm dual potentials `u₁, u₂` of the same dart function `i`
differ by a constant. -/
theorem sub_eq_const_of_isOhmPair {G : SimpleGraph V} (hconn : G.Connected)
    {i : G.Dart → ℝ} {u₁ u₂ : V → ℝ} (hu₁ : (IsOhmPair G) i u₁) (hu₂ : (IsOhmPair G) i u₂)
    (x y : V) :
    u₁ x - u₂ x = u₁ y - u₂ y := by
  obtain ⟨p⟩ := hconn.preconnected x y
  induction p with
  | nil => rfl
  | @cons a b _ hadj q ih =>
    have h1 := hu₁ ⟨(a, b), hadj⟩
    have h2 := hu₂ ⟨(a, b), hadj⟩
    simp only [ohmDual_apply] at h1 h2
    linarith

/-! ### 6. Branch-Current Bound and Existence of Unit Electrical Currents -/

/-- In any finite graph `G`, an electrical current `f` of intensity `I` from `p` to `q` satisfies
`|f d| ≤ |I|` on every dart `d`. -/
theorem abs_le_of_isElectricalCurrent [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {p q : V} {I : ℝ} {f : G.Dart → ℝ} (hf : (IsElectricalCurrent G) p q I f) (d : G.Dart) :
    |f d| ≤ |I| := by
  classical
  cases nonempty_fintype V
  rcases hf with ⟨⟨hpq, hanti, hknl⟩, hkcl, hfp, hfq⟩
  obtain ⟨h, hh⟩ := exists_isOhmPair_of_isKirchhoffCycle hanti hkcl
  have hle : ∀ e : G.Dart, f e ≤ |I| := fun e ↦ by
    rcases e with ⟨⟨w, v⟩, hadj_wv⟩
    by_cases hpos : 0 < f ⟨(w, v), hadj_wv⟩
    · have he_eq : f ⟨(w, v), hadj_wv⟩ = h w - h v := by
        simpa [ohmDual_apply] using hh ⟨(w, v), hadj_wv⟩
      have hvw : h v < h w := by linarith
      let A : Finset V := Finset.univ.filter fun x ↦ (h w + h v) / 2 ≤ h x
      have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by linarith⟩
      have hvAc : v ∈ Aᶜ := by
        rw [Finset.mem_compl, Finset.mem_filter]
        intro ⟨_, hle'⟩
        linarith
      let g : V → V → ℝ := fun x z ↦ if hadj : G.Adj x z then f ⟨(x, z), hadj⟩ else 0
      have hg_nonneg : ∀ x ∈ A, ∀ z ∈ Aᶜ, 0 ≤ g x z := fun x hx z hz ↦ by
        have hx_ge : (h w + h v) / 2 ≤ h x := (Finset.mem_filter.mp hx).2
        have hz_lt : h z < (h w + h v) / 2 := by
          by_contra hge
          exact Finset.mem_compl.mp hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_not_gt hge⟩)
        by_cases hadj : G.Adj x z
        · have hfe : f ⟨(x, z), hadj⟩ = h x - h z := by
            simpa [ohmDual_apply] using hh ⟨(x, z), hadj⟩
          simp only [g, hadj, ↓reduceDIte, hfe]
          linarith
        · simp [g, hadj]
      have hsingle : f ⟨(w, v), hadj_wv⟩ ≤ ∑ x ∈ A, ∑ z ∈ Aᶜ, g x z := by
        have hgwv : g w v = f ⟨(w, v), hadj_wv⟩ := dite_eq_left hadj_wv
        rw [← hgwv]
        refine (Finset.single_le_sum (fun z hz ↦ hg_nonneg w hwA z hz) hvAc).trans ?_
        exact Finset.single_le_sum
          (fun x hx ↦ Finset.sum_nonneg fun z hz ↦ hg_nonneg x hx z hz) hwA
      have hcut : ∑ x ∈ A, (netFlow G) f x = ∑ x ∈ A, ∑ z ∈ Aᶜ, g x z :=
        sum_netFlow_finset_eq_sum_boundary hanti A
      have hsum_le : ∑ x ∈ A, (netFlow G) f x ≤ |I| := by
        have hpt : ∀ x : V, (netFlow G) f x =
            (if x = p then I else 0) + (if x = q then -I else 0) := fun x ↦ by
          by_cases hxp : x = p
          · subst hxp; simp [hpq, hfp]
          · by_cases hxq : x = q
            · subst hxq; simp [hxp, hfq]
            · simp [hxp, hxq, ((isKirchhoffNodeAt_iff (G := G)) f x).mp (hknl x hxp hxq)]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        by_cases hpA : p ∈ A <;> by_cases hqA : q ∈ A <;>
          simp [hpA, hqA, le_abs_self, neg_le_abs, abs_nonneg]
      linarith
    · exact (le_of_not_gt hpos).trans (abs_nonneg I)
  exact abs_le.mpr ⟨by linarith [hle d.symm, hanti d], hle d⟩

/-- In any finite graph `G`, a unit electrical current `f` from `p` to `q` has magnitude at most
`1` on every dart. -/
theorem abs_le_one_of_isElectricalCurrent_one [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {p q : V} {f : G.Dart → ℝ} (hf : (IsElectricalCurrent G) p q 1 f) (d : G.Dart) :
    |f d| ≤ 1 := by
  simpa using abs_le_of_isElectricalCurrent hf d

/-- Uniqueness of electrical currents on finite graphs: at most one dart function `f` can be an
electrical current of intensity `I` from `p` to `q`. -/
theorem eq_of_isElectricalCurrent [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {p q : V} {I : ℝ} {f₁ f₂ : G.Dart → ℝ}
    (hf₁ : (IsElectricalCurrent G) p q I f₁) (hf₂ : (IsElectricalCurrent G) p q I f₂) :
    f₁ = f₂ := by
  have hdiff : (IsElectricalCurrent G) p q 0 (f₁ + -f₂) := by
    rcases hf₁ with ⟨⟨hpq, ha₁, hk₁⟩, hc₁, hp₁, hq₁⟩
    rcases hf₂ with ⟨⟨_, ha₂, hk₂⟩, hc₂, hp₂, hq₂⟩
    refine ⟨⟨hpq, fun d ↦ ?_, fun x hxp hxq ↦ ?_⟩, fun x w ↦ ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.neg_apply, ha₁ d, ha₂ d]; ring
    · rw [isKirchhoffNodeAt_iff, netFlow_add, netFlow_neg,
        ((isKirchhoffNodeAt_iff (G := G)) f₁ x).mp (hk₁ x hxp hxq),
        ((isKirchhoffNodeAt_iff (G := G)) f₂ x).mp (hk₂ x hxp hxq)]
      ring
    · have hsum : ∀ {u v : V} (p : G.Walk u v),
          (walkFlowSum G) (f₁ + -f₂) p = (walkFlowSum G) f₁ p - (walkFlowSum G) f₂ p := by
        intro u v p
        induction p with
        | nil => simp
        | cons h q ih =>
          simp only [walkFlowSum_cons, Pi.add_apply, Pi.neg_apply, ih]
          ring
      rw [hsum, hc₁ x w, hc₂ x w, sub_self]
    · rw [netFlow_add, netFlow_neg, hp₁, hp₂]; ring
    · rw [netFlow_add, netFlow_neg, hq₁, hq₂]; ring
  ext d
  have h0 := abs_le_of_isElectricalCurrent hdiff d
  simp only [abs_zero, Pi.add_apply, Pi.neg_apply] at h0
  have heq0 : f₁ d + -f₂ d = 0 := abs_nonpos_iff.mp h0
  linarith

/-- On any finite connected graph `G`, for any distinct vertices `p ≠ q`, there exists a unit
electrical current from `p` to `q`. -/
theorem exists_isElectricalCurrent_one_of_connected [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {p q : V} (hpq : p ≠ q) :
    ∃ f : G.Dart → ℝ, (IsElectricalCurrent G) p q 1 f := by
  classical
  cases nonempty_fintype V
  let N := G.resistorNetwork 1
  have hNconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  obtain ⟨φ, ⟨hφ, -⟩, -⟩ :=
    ElectricalNetwork.ResistorNetwork.existsUnique_isUnitPotential_grounded hNconn p q
  obtain ⟨hs, ht, ho⟩ := (N.isUnitPotential_iff_of_ne hpq φ).mp hφ
  have hnet : ∀ x : V, (netFlow G) ((ohmDual G) φ) x = N.netCurrent φ x := fun x ↦ by
    rw [netFlow_ohmDual, ElectricalNetwork.ResistorNetwork.netCurrent_apply]
    have hterm : ∀ y : V, N.conductance x y * (φ x - φ y) =
        if G.Adj x y then φ x - φ y else 0 := fun y ↦ by
      by_cases hadj : G.Adj x y
      · rw [ite_eq_left hadj]
        change (G.resistorNetwork 1).conductance x y * (φ x - φ y) = φ x - φ y
        rw [G.resistorNetwork_conductance_of_adj one_pos hadj, inv_one, one_mul]
      · rw [ite_eq_right hadj]
        change (G.resistorNetwork 1).conductance x y * (φ x - φ y) = 0
        rw [G.resistorNetwork_conductance_of_not_adj 1 hadj, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter]
    have hnb : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
    rw [hnb, Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  refine ⟨(ohmDual G) φ, ⟨hpq, (isAntisymmFlow_ohmDual (G := G)) φ, fun x hxp hxq ↦ ?_⟩,
    (isKirchhoffCycle_ohmDual (G := G)) φ, ?_, ?_⟩
  · rw [isKirchhoffNodeAt_iff, hnet x, ho x hxp hxq]
  · rw [hnet p, hs]
  · rw [hnet q, ht]

end Papers.arxiv_2304_13317

end
