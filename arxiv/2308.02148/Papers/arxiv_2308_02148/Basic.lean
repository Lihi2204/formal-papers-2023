module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.FixedPoint

import Mathlib.Analysis.Real.Cardinality

/-!
# Abstract Dynamic Programs: Operators, Stability, and Optimality

This module formalizes the foundational definitions, Bellman operator theory, policy valuation,
and optimality principles for John Stachurski and Thomas J. Sargent, *Dynamic Programs on Partially
Ordered Sets* (`arXiv:2308.02148`, `adps_3.tex`, Sections 2, 3,
4.1, and 4.2), proved under standard Lean axioms.

An abstract dynamic program (ADP) on a partially ordered value space `V` with policy index type `σ`
is represented directly on canonical carriers as a family `T : σ → V →o V` of bundled
order-preserving policy operators.

## Main declarations

- `Papers.arxiv_2308_02148.IsGreedy`, `Papers.arxiv_2308_02148.IsRegular`,
  `Papers.arxiv_2308_02148.greedyDom`, `Papers.arxiv_2308_02148.lifetimeValues`,
  `Papers.arxiv_2308_02148.SatisfiesBellman`, `Papers.arxiv_2308_02148.HasBellmanSup`,
  `Papers.arxiv_2308_02148.bellmanSubsol`: greedy policies, regularity, the sets $V_G$,
  $V_\Sigma$, and $V_U$, and the relational Bellman equation.
- `Papers.arxiv_2308_02148.bellmanOn`,
  `Papers.arxiv_2308_02148.apply_eq_bellmanOn_iff_isGreedy`,
  `Papers.arxiv_2308_02148.bellmanOp`,
  `Papers.arxiv_2308_02148.apply_eq_bellmanOp_iff_isGreedy`,
  `Papers.arxiv_2308_02148.lifetimeValues_subset_bellmanSubsol`: order-preserving Bellman
  operators on $V_G$ and on $V$, characterization of greedy policies as Bellman maximizers, and
  $V_\Sigma \subseteq V_U$.
- `Papers.arxiv_2308_02148.IsFiniteADP`, `Papers.arxiv_2308_02148.IsWellPosed`,
  `Papers.arxiv_2308_02148.policyValue`, `Papers.arxiv_2308_02148.IsADPUpwardStable`,
  `Papers.arxiv_2308_02148.IsADPDownwardStable`, `Papers.arxiv_2308_02148.IsADPOrderStable`,
  `Papers.arxiv_2308_02148.IsADPOmegaContinuous`, `Papers.arxiv_2308_02148.IsADPBoundedAbove`:
  structural properties of policy operator families and induced lifetime policy values $v_\sigma$.
- `Papers.arxiv_2308_02148.isOmegaContinuous_bellmanOp`,
  `Papers.arxiv_2308_02148.isOmegaContinuous_bellmanOp_of_isRegular`,
  `Papers.arxiv_2308_02148.exists_omegaContinuous_countablyChainComplete_not_hasBellmanSup`:
  transfer of $\omega$-order continuity to the Bellman operator under `HasBellmanSup` (or
  `IsRegular`), together with a bounded $\omega$-chain-complete counterexample refuting totality of
  the Bellman supremum when regularity is omitted.
- `Papers.arxiv_2308_02148.IsOptimalPolicy`,
  `Papers.arxiv_2308_02148.BellmanOptimalityPrinciple`,
  `Papers.arxiv_2308_02148.FundamentalOptimalityHolds`,
  `Papers.arxiv_2308_02148.valueFunction`,
  `Papers.arxiv_2308_02148.satisfiesBellman_iff_bellmanOptimalityPrinciple`: policy optimality,
  Bellman's principle of optimality, the fundamental ADP optimality properties (B1)–(B3), and the
  Bellman equation / Bellman optimality principle equivalence at a greatest lifetime value $v^*$.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Section 2:
  - Monotone sequential convergence $v_n \uparrow v$, chain completeness, countable chain
    completeness, countable Dedekind completeness, $\omega$-order continuity, and upward/downward/
    order stability are formalized at full generality in `PaperLib.Order.Domain.FixedPoint`
    (`Order.MonotoneTendsto`, `Order.IsChainComplete`, `Order.IsOmegaChainComplete`,
    `Order.IsCountablyDedekindComplete`, `Order.IsOmegaContinuous`, `Order.IsUpwardStable`,
    `Order.IsDownwardStable`, `Order.IsOrderStable`).
  - Theorem 2.1: `Order.nonempty_fixedPoints_of_isChainComplete`,
    `Order.nonempty_fixedPoints_of_isOmegaContinuous`,
    `Order.exists_fixedPoint_of_le_of_isOmegaContinuous`.
  - Example 2.1: `Order.isOrderStable_of_tendsto_iterate`.
  - Lemma 2.2:
    `Order.isOrderStable_of_subsingleton_fixedPoints_of_isChainComplete`,
    `Order.isOrderStable_of_subsingleton_fixedPoints_of_isOmegaContinuous`.
- Section 3 (`\label{s:adps}`, Eq. `\label{eq:adp_bellop}`):
  - Greedy policies, regularity, Bellman equation, and sets $V_G, V_\Sigma, V_U$:
    `IsGreedy`, `IsRegular`, `greedyDom`, `lifetimeValues`, `SatisfiesBellman`, `HasBellmanSup`,
    `bellmanSubsol`.
  - Lemma 3.1: `IsGreedy.isLUB`, `IsRegular.hasBellmanSup`, `bellmanOn`,
    `isLUB_bellmanOn`, `apply_eq_bellmanOn_iff_isGreedy`, `bellmanOp`,
    `apply_eq_bellmanOp_iff_isGreedy`.
  - Lemma 3.2: `lifetimeValues_subset_bellmanSubsol_of_hasBellmanSup`,
    `lifetimeValues_subset_bellmanSubsol`.
- Section 4.1:
  - Finite, well-posed, upward/downward/order stable, order continuous, and bounded-above ADPs:
    `IsFiniteADP`, `IsWellPosed`, `policyValue`, `IsADPUpwardStable`, `IsADPDownwardStable`,
    `IsADPOrderStable`, `IsADPOmegaContinuous`, `IsADPBoundedAbove`.
  - Lemma 4.1: `isOmegaContinuous_bellmanOp`,
    `isOmegaContinuous_bellmanOp_of_isRegular`, and counterexample
    `exists_omegaContinuous_countablyChainComplete_not_hasBellmanSup`.
- Section 4.2 (`\label{ss:defop}`, Eq. `\label{eq:bpo}`):
  - Optimal policies, Bellman's principle of optimality, and fundamental properties (B1)–(B3):
    `IsOptimalPolicy`, `exists_isOptimalPolicy_iff_exists_isGreatest`,
    `BellmanOptimalityPrinciple`, `FundamentalOptimalityHolds`, `valueFunction`.
  - Lemma 4.2: `satisfiesBellman_iff_bellmanOptimalityPrinciple`,
    `bellmanOp_eq_iff_bellmanOptimalityPrinciple`.

## Formalization Notes

Lemma 4.1 (`\label{l:ostst}`, lines 954–970) states that if $(V, \mathcal{T})$ is $\omega$-order
continuous and $V$ is countably chain complete, then the Bellman operator $T$ is $\omega$-order
continuous on $V$, implicitly treating $Tv = \bigvee_\sigma T_\sigma v$ as defined at every
$v \in V$ (as holds under the standing regularity assumption of Section 5). Without `HasBellmanSup`
(or `IsRegular`), countable chain completeness and boundedness of $V$ do not guarantee the
existence of arbitrary policy suprema $\bigvee_{\sigma \in \Sigma} T_\sigma v$, even when every
policy operator $T_\sigma$ is constant and hence $\omega$-order continuous; this is demonstrated by
`exists_omegaContinuous_countablyChainComplete_not_hasBellmanSup` (documented in
`README.md#formalization-notes`). Once `HasBellmanSup T` holds, `isOmegaContinuous_bellmanOp`
establishes $\omega$-order continuity of the Bellman operator on any partial order without even
requiring countable chain completeness.
-/

@[expose] public section

namespace Papers.arxiv_2308_02148

/-! ### 1. Greedy Policies, Regularity, Value Subsets, and the Bellman Operator -/

section BasicDefs
variable {σ V : Type*} [PartialOrder V]

/-- Policy `s` is `$v$-greedy` for `T` if `T t v ≤ T s v` for all policies `t`. -/
def IsGreedy (T : σ → V →o V) (v : V) (s : σ) : Prop := ∀ t : σ, T t v ≤ T s v
theorem isGreedy_def (T : σ → V →o V) (v : V) (s : σ) :
    IsGreedy T v s = (∀ t : σ, T t v ≤ T s v) := rfl
@[simp, grind =] theorem isGreedy_iff {T : σ → V →o V} {v : V} {s : σ} :
    IsGreedy T v s ↔ ∀ t : σ, T t v ≤ T s v := Iff.rfl

/-- Applying any policy `t` at `v` is bounded above by a `$v$-greedy` policy `s`. -/
theorem IsGreedy.le {T : σ → V →o V} {v : V} {s : σ} (h : IsGreedy T v s) (t : σ) :
    T t v ≤ T s v := h t

/-- Any two `$v$-greedy` policies attain the same one-step value at `v`. -/
theorem IsGreedy.eq_of_isGreedy {T : σ → V →o V} {v : V} {s t : σ}
    (hs : IsGreedy T v s) (ht : IsGreedy T v t) : T s v = T t v :=
  le_antisymm (ht s) (hs t)

/-- An abstract dynamic program `T` is *regular* if every `v : V` admits a `$v$-greedy` policy. -/
def IsRegular (T : σ → V →o V) : Prop := ∀ v : V, ∃ s : σ, IsGreedy T v s
theorem isRegular_def (T : σ → V →o V) : IsRegular T = (∀ v : V, ∃ s : σ, IsGreedy T v s) := rfl
@[simp, grind =] theorem isRegular_iff {T : σ → V →o V} :
    IsRegular T ↔ ∀ v : V, ∃ s : σ, IsGreedy T v s := Iff.rfl

/-- The greedy domain $V_G$ consisting of all `v : V` admitting at least one `$v$-greedy` policy. -/
def greedyDom (T : σ → V →o V) : Set V := {v : V | ∃ s : σ, IsGreedy T v s}
theorem greedyDom_def (T : σ → V →o V) : greedyDom T = {v : V | ∃ s : σ, IsGreedy T v s} := rfl
@[simp, grind =] theorem mem_greedyDom_iff {T : σ → V →o V} {v : V} :
    v ∈ greedyDom T ↔ ∃ s : σ, IsGreedy T v s := Iff.rfl

/-- The greedy domain $V_G$ equals all of `V` if and only if `T` is regular. -/
theorem greedyDom_eq_univ_iff_isRegular {T : σ → V →o V} :
    greedyDom T = Set.univ ↔ IsRegular T := Set.eq_univ_iff_forall

/-- Under regularity, every `v : V` belongs to `greedyDom T`. -/
theorem IsRegular.mem_greedyDom {T : σ → V →o V} (hReg : IsRegular T) (v : V) :
    v ∈ greedyDom T := hReg v

/-- The set $V_\Sigma$ of policy fixed points (lifetime values) `{v | ∃ s, T s v = v}`. -/
def lifetimeValues (T : σ → V →o V) : Set V := {v : V | ∃ s : σ, T s v = v}
theorem lifetimeValues_def (T : σ → V →o V) : lifetimeValues T = {v : V | ∃ s : σ, T s v = v} := rfl
@[simp, grind =] theorem mem_lifetimeValues_iff {T : σ → V →o V} {v : V} :
    v ∈ lifetimeValues T ↔ ∃ s : σ, T s v = v := Iff.rfl

/-- Value `v` *satisfies the Bellman equation* for `T` if `v` is the least upper bound of
`{T s v | s : σ}`. -/
def SatisfiesBellman (T : σ → V →o V) (v : V) : Prop := IsLUB (Set.range fun s ↦ T s v) v
theorem satisfiesBellman_def (T : σ → V →o V) (v : V) :
    SatisfiesBellman T v = IsLUB (Set.range fun s ↦ T s v) v := rfl
@[simp, grind =] theorem satisfiesBellman_iff {T : σ → V →o V} {v : V} :
    SatisfiesBellman T v ↔ IsLUB (Set.range fun s ↦ T s v) v := Iff.rfl

/-- Every `v : V` admits a Bellman supremum $\bigvee_s T_s v$ in `V`. -/
def HasBellmanSup (T : σ → V →o V) : Prop := ∀ v : V, ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w
theorem hasBellmanSup_def (T : σ → V →o V) :
    HasBellmanSup T = (∀ v : V, ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w) := rfl
@[simp, grind =] theorem hasBellmanSup_iff {T : σ → V →o V} :
    HasBellmanSup T ↔ ∀ v : V, ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w := Iff.rfl

/-- The set $V_U$ of Bellman post-fixed points `{v | ∃ w, IsLUB (range (T · v)) w ∧ v ≤ w}`. -/
def bellmanSubsol (T : σ → V →o V) : Set V :=
  {v : V | ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w ∧ v ≤ w}
theorem bellmanSubsol_def (T : σ → V →o V) :
    bellmanSubsol T = {v : V | ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w ∧ v ≤ w} := rfl
@[simp, grind =] theorem mem_bellmanSubsol_iff {T : σ → V →o V} {v : V} :
    v ∈ bellmanSubsol T ↔ ∃ w : V, IsLUB (Set.range fun s ↦ T s v) w ∧ v ≤ w := Iff.rfl

/-- When `w` is the least upper bound of `{T s v | s : σ}`, `v ∈ bellmanSubsol T` iff `v ≤ w`. -/
theorem mem_bellmanSubsol_iff_of_isLUB {T : σ → V →o V} {v w : V}
    (hw : IsLUB (Set.range fun s ↦ T s v) w) : v ∈ bellmanSubsol T ↔ v ≤ w :=
  ⟨fun ⟨_, hw', hvw'⟩ ↦ hw'.unique hw ▸ hvw', fun hvw ↦ ⟨w, hw, hvw⟩⟩

/-- If `s` is `$v$-greedy`, then `T s v` is the least upper bound of `{T t v | t : σ}`. -/
theorem IsGreedy.isLUB {T : σ → V →o V} {v : V} {s : σ} (h : IsGreedy T v s) :
    IsLUB (Set.range fun t ↦ T t v) (T s v) :=
  IsGreatest.isLUB ⟨⟨s, rfl⟩, Set.forall_mem_range.mpr h⟩

/-- Every regular abstract dynamic program has Bellman suprema at all points of `V`. -/
theorem IsRegular.hasBellmanSup {T : σ → V →o V} (hReg : IsRegular T) : HasBellmanSup T :=
  fun v ↦ let ⟨s, hs⟩ := hReg v; ⟨T s v, hs.isLUB⟩

/-- The Bellman operator $T : V_G \to V$ restricted to `greedyDom T`, bundled as an order-preserving
map. -/
noncomputable def bellmanOn (T : σ → V →o V) : greedyDom T →o V where
  toFun v := T v.2.choose v.1
  monotone' v w hvw := ((T v.2.choose).monotone hvw).trans (w.2.choose_spec v.2.choose)
theorem bellmanOn_def (T : σ → V →o V) (v : greedyDom T) : bellmanOn T v = T v.2.choose v.1 := rfl

/-- On `greedyDom T`, `bellmanOn T v` is the least upper bound of `{T s v | s : σ}`. -/
theorem isLUB_bellmanOn (T : σ → V →o V) (v : greedyDom T) :
    IsLUB (Set.range fun s ↦ T s v.1) (bellmanOn T v) := v.2.choose_spec.isLUB

/-- Every policy evaluation `T s v.1` is bounded above by `bellmanOn T v`. -/
theorem le_bellmanOn (T : σ → V →o V) (v : greedyDom T) (s : σ) : T s v.1 ≤ bellmanOn T v :=
  v.2.choose_spec s

@[simp, grind =] theorem bellmanOn_le_iff {T : σ → V →o V} {v : greedyDom T} {w : V} :
    bellmanOn T v ≤ w ↔ ∀ s : σ, T s v.1 ≤ w :=
  ⟨fun h s ↦ (le_bellmanOn T v s).trans h, fun h ↦ h v.2.choose⟩

/-- For `v : greedyDom T`, policy `s` attains `bellmanOn T v` iff `s` is `$v$-greedy`. -/
theorem apply_eq_bellmanOn_iff_isGreedy (T : σ → V →o V) (v : greedyDom T) (s : σ) :
    T s v.1 = bellmanOn T v ↔ IsGreedy T v.1 s :=
  ⟨fun h t ↦ h.symm ▸ le_bellmanOn T v t, fun hs ↦ hs.isLUB.unique (isLUB_bellmanOn T v)⟩

/-- The total order-preserving Bellman operator $T : V \to V$ under `hSup : HasBellmanSup T`. -/
noncomputable def bellmanOp (T : σ → V →o V) (hSup : HasBellmanSup T) : V →o V where
  toFun v := (hSup v).choose
  monotone' _ w hvw := (hSup _).choose_spec.2 <|
    Set.forall_mem_range.mpr fun s ↦ ((T s).monotone hvw).trans ((hSup w).choose_spec.1 ⟨s, rfl⟩)
theorem bellmanOp_def (T : σ → V →o V) (hSup : HasBellmanSup T) (v : V) :
    bellmanOp T hSup v = (hSup v).choose := rfl

/-- At every `v : V`, `bellmanOp T hSup v` is the least upper bound of `{T s v | s : σ}`. -/
theorem isLUB_bellmanOp (T : σ → V →o V) (hSup : HasBellmanSup T) (v : V) :
    IsLUB (Set.range fun s ↦ T s v) (bellmanOp T hSup v) := (hSup v).choose_spec

/-- Every policy evaluation `T s v` lies below `bellmanOp T hSup v`. -/
theorem le_bellmanOp (T : σ → V →o V) (hSup : HasBellmanSup T) (v : V) (s : σ) :
    T s v ≤ bellmanOp T hSup v := (isLUB_bellmanOp T hSup v).1 ⟨s, rfl⟩

@[simp, grind =] theorem bellmanOp_le_iff {T : σ → V →o V} {hSup : HasBellmanSup T} {v w : V} :
    bellmanOp T hSup v ≤ w ↔ ∀ s : σ, T s v ≤ w :=
  ⟨fun h s ↦ (le_bellmanOp T hSup v s).trans h,
    fun h ↦ (isLUB_bellmanOp T hSup v).2 (Set.forall_mem_range.mpr h)⟩

/-- On `greedyDom T`, the total `bellmanOp` agrees with `bellmanOn`. -/
theorem bellmanOp_coe_eq_bellmanOn (T : σ → V →o V) (hSup : HasBellmanSup T) (v : greedyDom T) :
    bellmanOp T hSup v.1 = bellmanOn T v :=
  (isLUB_bellmanOp T hSup v.1).unique (isLUB_bellmanOn T v)

/-- Under `HasBellmanSup T`, `SatisfiesBellman T v` iff `bellmanOp T hSup v = v`. -/
theorem satisfiesBellman_iff_bellmanOp_eq {T : σ → V →o V} (hSup : HasBellmanSup T) {v : V} :
    SatisfiesBellman T v ↔ bellmanOp T hSup v = v :=
  ⟨fun hv ↦ (isLUB_bellmanOp T hSup v).unique hv,
    fun h ↦ satisfiesBellman_iff.mpr (by nth_rw 2 [← h]; exact isLUB_bellmanOp T hSup v)⟩

/-- Under `HasBellmanSup T`, `v ∈ bellmanSubsol T` iff `v ≤ bellmanOp T hSup v`. -/
theorem mem_bellmanSubsol_iff_le_bellmanOp {T : σ → V →o V} (hSup : HasBellmanSup T) {v : V} :
    v ∈ bellmanSubsol T ↔ v ≤ bellmanOp T hSup v :=
  mem_bellmanSubsol_iff_of_isLUB (isLUB_bellmanOp T hSup v)

/-- Under `HasBellmanSup T`, policy `s` attains `bellmanOp T hSup v` iff `s` is `$v$-greedy`. -/
theorem apply_eq_bellmanOp_iff_isGreedy {T : σ → V →o V} (hSup : HasBellmanSup T)
    (v : V) (s : σ) : T s v = bellmanOp T hSup v ↔ IsGreedy T v s :=
  ⟨fun h t ↦ h.symm ▸ le_bellmanOp T hSup v t,
    fun hs ↦ hs.isLUB.unique (isLUB_bellmanOp T hSup v)⟩

/-- Whenever `HasBellmanSup T` holds, every policy fixed point lies in `bellmanSubsol T`
($V_\Sigma \subseteq V_U$). -/
theorem lifetimeValues_subset_bellmanSubsol_of_hasBellmanSup {T : σ → V →o V}
    (hSup : HasBellmanSup T) : lifetimeValues T ⊆ bellmanSubsol T := by
  rintro v ⟨s, hsv⟩
  exact (mem_bellmanSubsol_iff_le_bellmanOp hSup).mpr (hsv.symm.trans_le (le_bellmanOp T hSup v s))

/-- For any regular abstract dynamic program, $V_\Sigma \subseteq V_U$. -/
theorem lifetimeValues_subset_bellmanSubsol {T : σ → V →o V} (hReg : IsRegular T) :
    lifetimeValues T ⊆ bellmanSubsol T :=
  lifetimeValues_subset_bellmanSubsol_of_hasBellmanSup hReg.hasBellmanSup

end BasicDefs

/-! ### 2. Structural Properties of Policy Families and Continuity of the Bellman Operator -/

section BasicProperties
variable {σ V : Type*} [PartialOrder V]

/-- An abstract dynamic program `T` is *finite* if `Set.range T` is finite. -/
def IsFiniteADP (T : σ → V →o V) : Prop := (Set.range T).Finite
theorem isFiniteADP_def (T : σ → V →o V) : IsFiniteADP T = (Set.range T).Finite := rfl
@[simp, grind =] theorem isFiniteADP_iff {T : σ → V →o V} :
    IsFiniteADP T ↔ (Set.range T).Finite := Iff.rfl

/-- Any policy family indexed by a `Finite` policy type `σ` is finite. -/
theorem IsFiniteADP.of_finite [Finite σ] (T : σ → V →o V) : IsFiniteADP T := Set.finite_range T

/-- An abstract dynamic program `T` is *well-posed* if each `T s` admits a unique fixed point. -/
def IsWellPosed (T : σ → V →o V) : Prop := ∀ s : σ, ∃! v : V, T s v = v
theorem isWellPosed_def (T : σ → V →o V) : IsWellPosed T = (∀ s : σ, ∃! v : V, T s v = v) := rfl
@[simp, grind =] theorem isWellPosed_iff {T : σ → V →o V} :
    IsWellPosed T ↔ ∀ s : σ, ∃! v : V, T s v = v := Iff.rfl

/-- Range characterization of `IsWellPosed`. -/
theorem isWellPosed_iff_forall_mem_range {T : σ → V →o V} :
    IsWellPosed T ↔ ∀ op ∈ Set.range T, ∃! v : V, op v = v := by
  simp only [isWellPosed_iff, Set.forall_mem_range]

/-- The unique fixed point (lifetime value) $v_s \in V$ of policy `s` under `IsWellPosed T`. -/
noncomputable def policyValue (T : σ → V →o V) (hWP : IsWellPosed T) (s : σ) : V := (hWP s).choose
theorem policyValue_def (T : σ → V →o V) (hWP : IsWellPosed T) (s : σ) :
    policyValue T hWP s = (hWP s).choose := rfl
@[simp, grind =] theorem apply_policyValue {T : σ → V →o V} (hWP : IsWellPosed T) (s : σ) :
    T s (policyValue T hWP s) = policyValue T hWP s := (hWP s).choose_spec.1

/-- Uniqueness of `policyValue`: any fixed point of `T s` equals `policyValue T hWP s`. -/
theorem eq_policyValue_of_fixed {T : σ → V →o V} (hWP : IsWellPosed T) {s : σ} {v : V}
    (hv : T s v = v) : v = policyValue T hWP s := (hWP s).choose_spec.2 v hv

/-- Fixed-point characterization of `policyValue T hWP s`. -/
theorem fixed_iff_eq_policyValue {T : σ → V →o V} (hWP : IsWellPosed T) {s : σ} {v : V} :
    T s v = v ↔ v = policyValue T hWP s :=
  ⟨eq_policyValue_of_fixed hWP, fun h ↦ h ▸ apply_policyValue hWP s⟩

/-- Every policy lifetime value belongs to `lifetimeValues T`. -/
theorem policyValue_mem_lifetimeValues {T : σ → V →o V} (hWP : IsWellPosed T) (s : σ) :
    policyValue T hWP s ∈ lifetimeValues T := ⟨s, apply_policyValue hWP s⟩

/-- For a well-posed ADP, `lifetimeValues T = Set.range (policyValue T hWP)`. -/
theorem lifetimeValues_eq_range_policyValue {T : σ → V →o V} (hWP : IsWellPosed T) :
    lifetimeValues T = Set.range (policyValue T hWP) := by
  ext v; simp only [mem_lifetimeValues_iff, Set.mem_range, fixed_iff_eq_policyValue hWP, eq_comm]

/-- A finite well-posed abstract dynamic program has finitely many lifetime values. -/
theorem IsFiniteADP.finite_lifetimeValues {T : σ → V →o V} (hFin : IsFiniteADP T)
    (hWP : IsWellPosed T) : (lifetimeValues T).Finite := by
  have : Finite (Set.range T) := hFin.to_subtype
  refine (Set.finite_range (fun op : Set.range T ↦ policyValue T hWP op.2.choose)).subset ?_
  rintro v ⟨s, hsv⟩
  let op : Set.range T := ⟨T s, s, rfl⟩
  exact ⟨op, (eq_policyValue_of_fixed hWP (op.2.choose_spec.symm ▸ hsv)).symm⟩

/-- An abstract dynamic program `T` is *upward stable* if every `T s` is upward stable on `V`. -/
def IsADPUpwardStable (T : σ → V →o V) : Prop := ∀ s : σ, Order.IsUpwardStable (T s)
theorem isADPUpwardStable_def (T : σ → V →o V) :
    IsADPUpwardStable T = (∀ s : σ, Order.IsUpwardStable (T s)) := rfl
@[simp, grind =] theorem isADPUpwardStable_iff {T : σ → V →o V} :
    IsADPUpwardStable T ↔ ∀ s : σ, Order.IsUpwardStable (T s) := Iff.rfl
theorem isADPUpwardStable_iff_forall_mem_range {T : σ → V →o V} :
    IsADPUpwardStable T ↔ ∀ op ∈ Set.range T, Order.IsUpwardStable op := by
  simp only [isADPUpwardStable_iff, Set.forall_mem_range]

/-- Every upward-stable abstract dynamic program is well-posed. -/
theorem IsADPUpwardStable.isWellPosed {T : σ → V →o V} (h : IsADPUpwardStable T) : IsWellPosed T :=
  fun s ↦ (h s).existsUnique_fixedPoint

/-- Under upward stability, any post-fixed point of `T s` lies below `policyValue T hWP s`. -/
theorem IsADPUpwardStable.le_policyValue {T : σ → V →o V} (hUp : IsADPUpwardStable T)
    (hWP : IsWellPosed T) {s : σ} {v : V} (hv : v ≤ T s v) : v ≤ policyValue T hWP s :=
  (hUp s).le_of_le_apply (apply_policyValue hWP s) hv

/-- An abstract dynamic program `T` is *downward stable* if every `T s` is downward stable. -/
def IsADPDownwardStable (T : σ → V →o V) : Prop := ∀ s : σ, Order.IsDownwardStable (T s)
theorem isADPDownwardStable_def (T : σ → V →o V) :
    IsADPDownwardStable T = (∀ s : σ, Order.IsDownwardStable (T s)) := rfl
@[simp, grind =] theorem isADPDownwardStable_iff {T : σ → V →o V} :
    IsADPDownwardStable T ↔ ∀ s : σ, Order.IsDownwardStable (T s) := Iff.rfl
theorem isADPDownwardStable_iff_forall_mem_range {T : σ → V →o V} :
    IsADPDownwardStable T ↔ ∀ op ∈ Set.range T, Order.IsDownwardStable op := by
  simp only [isADPDownwardStable_iff, Set.forall_mem_range]

/-- Every downward-stable abstract dynamic program is well-posed. -/
theorem IsADPDownwardStable.isWellPosed {T : σ → V →o V} (h : IsADPDownwardStable T) :
    IsWellPosed T := fun s ↦ (h s).existsUnique_fixedPoint

/-- Under downward stability, any pre-fixed point of `T s` lies above `policyValue T hWP s`. -/
theorem IsADPDownwardStable.policyValue_le {T : σ → V →o V} (hDown : IsADPDownwardStable T)
    (hWP : IsWellPosed T) {s : σ} {v : V} (hv : T s v ≤ v) : policyValue T hWP s ≤ v :=
  (hDown s).le_of_apply_le (apply_policyValue hWP s) hv

/-- An abstract dynamic program `T` is *order stable* if every `T s` is order stable on `V`. -/
def IsADPOrderStable (T : σ → V →o V) : Prop := ∀ s : σ, Order.IsOrderStable (T s)
theorem isADPOrderStable_def (T : σ → V →o V) :
    IsADPOrderStable T = (∀ s : σ, Order.IsOrderStable (T s)) := rfl
@[simp, grind =] theorem isADPOrderStable_iff {T : σ → V →o V} :
    IsADPOrderStable T ↔ ∀ s : σ, Order.IsOrderStable (T s) := Iff.rfl
theorem isADPOrderStable_iff_forall_mem_range {T : σ → V →o V} :
    IsADPOrderStable T ↔ ∀ op ∈ Set.range T, Order.IsOrderStable op := by
  simp only [isADPOrderStable_iff, Set.forall_mem_range]

/-- Every order-stable abstract dynamic program is upward stable. -/
theorem IsADPOrderStable.isUpwardStable {T : σ → V →o V} (h : IsADPOrderStable T) :
    IsADPUpwardStable T := fun s ↦ (h s).isUpwardStable
/-- Every order-stable abstract dynamic program is downward stable. -/
theorem IsADPOrderStable.isDownwardStable {T : σ → V →o V} (h : IsADPOrderStable T) :
    IsADPDownwardStable T := fun s ↦ (h s).isDownwardStable
/-- Every order-stable abstract dynamic program is well-posed. -/
theorem IsADPOrderStable.isWellPosed {T : σ → V →o V} (h : IsADPOrderStable T) : IsWellPosed T :=
  fun s ↦ (h s).existsUnique_fixedPoint

/-- Order stability of an ADP is equivalent to simultaneous upward and downward stability. -/
theorem isADPOrderStable_iff_upward_and_downward {T : σ → V →o V} :
    IsADPOrderStable T ↔ IsADPUpwardStable T ∧ IsADPDownwardStable T := by
  simp only [isADPOrderStable_iff, isADPUpwardStable_iff, isADPDownwardStable_iff,
    Order.isOrderStable_iff, forall_and]

/-- An abstract dynamic program `T` is *$\omega$-order continuous* if every `T s` is
$\omega$-order continuous on `V`. -/
def IsADPOmegaContinuous (T : σ → V →o V) : Prop := ∀ s : σ, Order.IsOmegaContinuous (T s)
theorem isADPOmegaContinuous_def (T : σ → V →o V) :
    IsADPOmegaContinuous T = (∀ s : σ, Order.IsOmegaContinuous (T s)) := rfl
@[simp, grind =] theorem isADPOmegaContinuous_iff {T : σ → V →o V} :
    IsADPOmegaContinuous T ↔ ∀ s : σ, Order.IsOmegaContinuous (T s) := Iff.rfl
theorem isADPOmegaContinuous_iff_forall_mem_range {T : σ → V →o V} :
    IsADPOmegaContinuous T ↔ ∀ op ∈ Set.range T, Order.IsOmegaContinuous op := by
  simp only [isADPOmegaContinuous_iff, Set.forall_mem_range]

/-- An abstract dynamic program `T` is *bounded above* if there exists `u : V` with `T s u ≤ u` for
all policies `s`. -/
def IsADPBoundedAbove (T : σ → V →o V) : Prop := ∃ u : V, ∀ s : σ, T s u ≤ u
theorem isADPBoundedAbove_def (T : σ → V →o V) :
    IsADPBoundedAbove T = (∃ u : V, ∀ s : σ, T s u ≤ u) := rfl
@[simp, grind =] theorem isADPBoundedAbove_iff {T : σ → V →o V} :
    IsADPBoundedAbove T ↔ ∃ u : V, ∀ s : σ, T s u ≤ u := Iff.rfl
theorem isADPBoundedAbove_iff_forall_mem_range {T : σ → V →o V} :
    IsADPBoundedAbove T ↔ ∃ u : V, ∀ op ∈ Set.range T, op u ≤ u := by
  simp only [isADPBoundedAbove_iff, Set.forall_mem_range]

/-- If every policy operator of `T` is $\omega$-order continuous and `HasBellmanSup T` holds, then
the Bellman operator `bellmanOp T hSup` is $\omega$-order continuous on `V`. -/
theorem isOmegaContinuous_bellmanOp {T : σ → V →o V} (hOC : IsADPOmegaContinuous T)
    (hSup : HasBellmanSup T) : Order.IsOmegaContinuous (bellmanOp T hSup) := by
  refine Order.isOmegaContinuous_iff_isLUB.mpr fun u x hu hx ↦ ?_
  have hux : Order.MonotoneTendsto u x := Order.monotoneTendsto_iff.mpr ⟨hu, hx⟩
  refine ⟨Set.forall_mem_range.mpr fun n ↦ (bellmanOp T hSup).monotone (hx.1 ⟨n, rfl⟩),
    fun w hw ↦ bellmanOp_le_iff.mpr fun s ↦ ?_⟩
  exact ((Order.isOmegaContinuous_iff.mp (hOC s)) hux).isLUB.2 <|
    Set.forall_mem_range.mpr fun n ↦ (le_bellmanOp T hSup (u n) s).trans (hw ⟨n, rfl⟩)

/-- If every policy operator of a regular ADP `T` is $\omega$-order continuous, then
`bellmanOp T hReg.hasBellmanSup` is $\omega$-order continuous on `V`. -/
theorem isOmegaContinuous_bellmanOp_of_isRegular {T : σ → V →o V} (hOC : IsADPOmegaContinuous T)
    (hReg : IsRegular T) : Order.IsOmegaContinuous (bellmanOp T hReg.hasBellmanSup) :=
  isOmegaContinuous_bellmanOp hOC hReg.hasBellmanSup

end BasicProperties

section BellmanSupCounterexample

/-- Explicit counterexample showing that boundedness and countable ($\omega$-) chain completeness of
the value space `V`, together with $\omega$-order continuity of every policy operator, do not imply
`HasBellmanSup T` when regularity is omitted. -/
theorem exists_omegaContinuous_countablyChainComplete_not_hasBellmanSup :
    ∃ (σ V : Type) (_ : PartialOrder V) (_ : BoundedOrder V),
      Order.IsOmegaChainComplete V ∧ Nontrivial V ∧
      ∃ T : σ → V →o V, IsADPOmegaContinuous T ∧ ¬ HasBellmanSup T := by
  let V := {S : Set ℝ // S.Countable ∨ S = Set.univ \ {2} ∨ S = Set.univ \ {3} ∨ S = Set.univ}
  let botV : V := ⟨∅, Or.inl Set.countable_empty⟩
  let topV : V := ⟨Set.univ, Or.inr (Or.inr (Or.inr rfl))⟩
  let bddV : BoundedOrder V :=
    { bot := botV, bot_le := fun _ ↦ Set.empty_subset _,
      top := topV, le_top := fun _ ↦ Set.subset_univ _ }
  have hocc : Order.IsOmegaChainComplete V := by
    refine Order.isOmegaChainComplete_iff.mpr fun u hu ↦ ?_
    by_cases hcnt : ∀ n : ℕ, (u n).1.Countable
    · exact ⟨⟨⋃ n, (u n).1, Or.inl (Set.countable_iUnion hcnt)⟩,
        Set.forall_mem_range.mpr fun n ↦ Set.subset_iUnion (fun k ↦ (u k).1) n,
        fun w hw ↦ Set.iUnion_subset fun n ↦ hw ⟨n, rfl⟩⟩
    · push Not at hcnt
      obtain ⟨N, hN_uncnt⟩ := hcnt
      by_cases hex : ∃ m : ℕ, (u m).1 = Set.univ
      · obtain ⟨m, hm⟩ := hex
        refine ⟨u m, IsGreatest.isLUB ⟨⟨m, rfl⟩, Set.forall_mem_range.mpr fun k ↦ ?_⟩⟩
        change (u k).1 ⊆ (u m).1; rw [hm]; exact Set.subset_univ _
      · push Not at hex
        have h_cases : ∀ k : ℕ, ¬ (u k).1.Countable →
            (u k).1 = Set.univ \ {2} ∨ (u k).1 = Set.univ \ {3} := fun k hk ↦
          (u k).2.elim (fun hc ↦ (hk hc).elim)
            (Or.imp id fun h ↦ h.elim id fun hu_univ ↦ (hex k hu_univ).elim)
        refine ⟨u N, IsGreatest.isLUB ⟨⟨N, rfl⟩, Set.forall_mem_range.mpr fun n ↦ ?_⟩⟩
        rcases le_total n N with hnN | hNn
        · exact hu hnN
        · have hsub : (u N).1 ⊆ (u n).1 := hu hNn
          change (u n).1 ⊆ (u N).1
          rcases h_cases N hN_uncnt with hN2 | hN3 <;>
            rcases h_cases n (fun hc ↦ hN_uncnt (hc.mono hsub)) with hn2 | hn3
          · rw [hN2, hn2]
          · exfalso
            have h3_mem : (3 : ℝ) ∈ (u n).1 := hsub (by rw [hN2]; simp)
            rw [hn3] at h3_mem; simp at h3_mem
          · exfalso
            have h2_mem : (2 : ℝ) ∈ (u n).1 := hsub (by rw [hN3]; simp)
            rw [hn2] at h2_mem; simp at h2_mem
          · rw [hN3, hn3]
  have hnt : Nontrivial V := ⟨botV, topV, fun h ↦ by
    have h0 := congrArg (fun x : V ↦ (0 : ℝ) ∈ x.1) h; simp [botV, topV] at h0⟩
  let σ := Set.Ioo (0 : ℝ) 1
  let T : σ → V →o V := fun s ↦ OrderHom.const V ⟨{s.1}, Or.inl (Set.countable_singleton s.1)⟩
  have hOC : IsADPOmegaContinuous T := fun _ ↦ Order.isOmegaContinuous_const _
  have hnotSup : ¬ HasBellmanSup T := by
    intro hSup
    obtain ⟨w, hw⟩ := hSup botV
    have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ w.1 := fun x hx ↦
      hw.1 ⟨⟨x, hx⟩, rfl⟩ (Set.mem_singleton x)
    have hw_uncnt : ¬ w.1.Countable := fun hc ↦ by
      have hIoo_cnt : (Set.Ioo (0 : ℝ) 1).Countable := hc.mono hIoo_sub
      rw [Cardinal.Real.Ioo_countable_iff] at hIoo_cnt; linarith
    have hw_not_mem : ∀ c : ℝ, 1 ≤ c →
        Set.univ \ {c} = Set.univ \ {2} ∨ Set.univ \ {c} = Set.univ \ {3} → c ∉ w.1 := by
      intro c hc hcase hc_mem
      have hub : w ≤ ⟨Set.univ \ {c}, Or.inr (hcase.elim Or.inl (Or.inr ∘ Or.inl))⟩ :=
        hw.2 <| Set.forall_mem_range.mpr fun s ↦ by
          change {s.1} ⊆ Set.univ \ {c}
          rw [Set.singleton_subset_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨trivial, by linarith [s.2.2]⟩
      exact (hub hc_mem).2 rfl
    have h2_not_mem : (2 : ℝ) ∉ w.1 := hw_not_mem 2 (by norm_num) (Or.inl rfl)
    have h3_not_mem : (3 : ℝ) ∉ w.1 := hw_not_mem 3 (by norm_num) (Or.inr rfl)
    rcases w.2 with hc | hw2 | hw3 | hwuniv
    · exact hw_uncnt hc
    · exact h3_not_mem (by rw [hw2]; norm_num)
    · exact h2_not_mem (by rw [hw3]; norm_num)
    · exact h2_not_mem (by rw [hwuniv]; trivial)
  exact ⟨σ, V, inferInstance, bddV, hocc, hnt, T, hOC, hnotSup⟩

end BellmanSupCounterexample

/-! ### 3. Optimality, Bellman's Principle, and Fundamental Optimality Properties -/

section OptimalityDefs
variable {σ V : Type*} [PartialOrder V]

/-- Policy `s` is *optimal* for a well-posed ADP `T` if `policyValue T hWP s` is the greatest
element of `lifetimeValues T`. -/
def IsOptimalPolicy (T : σ → V →o V) (hWP : IsWellPosed T) (s : σ) : Prop :=
  IsGreatest (lifetimeValues T) (policyValue T hWP s)
theorem isOptimalPolicy_def (T : σ → V →o V) (hWP : IsWellPosed T) (s : σ) :
    IsOptimalPolicy T hWP s = IsGreatest (lifetimeValues T) (policyValue T hWP s) := rfl
@[simp, grind =] theorem isOptimalPolicy_iff {T : σ → V →o V} {hWP : IsWellPosed T} {s : σ} :
    IsOptimalPolicy T hWP s ↔ IsGreatest (lifetimeValues T) (policyValue T hWP s) := Iff.rfl

/-- Policy `s` is optimal if and only if its policy value dominates every policy's value. -/
theorem isOptimalPolicy_iff_forall_le {T : σ → V →o V} {hWP : IsWellPosed T} {s : σ} :
    IsOptimalPolicy T hWP s ↔ ∀ t : σ, policyValue T hWP t ≤ policyValue T hWP s := by
  rw [isOptimalPolicy_iff, IsGreatest, lifetimeValues_eq_range_policyValue hWP, mem_upperBounds,
    Set.forall_mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨s, rfl⟩, h⟩⟩

/-- When `vStar` is the greatest element of `lifetimeValues T`, policy `s` is optimal iff
`policyValue T hWP s = vStar`. -/
theorem isOptimalPolicy_iff_policyValue_eq {T : σ → V →o V} {hWP : IsWellPosed T} {vStar : V}
    (hvStar : IsGreatest (lifetimeValues T) vStar) {s : σ} :
    IsOptimalPolicy T hWP s ↔ policyValue T hWP s = vStar :=
  ⟨fun hs ↦ hs.unique hvStar, fun h ↦ isOptimalPolicy_iff.mpr (h.symm ▸ hvStar)⟩

/-- Existence of an optimal policy is equivalent to existence of a greatest element of
`lifetimeValues T`. -/
theorem exists_isOptimalPolicy_iff_exists_isGreatest {T : σ → V →o V} (hWP : IsWellPosed T) :
    (∃ s : σ, IsOptimalPolicy T hWP s) ↔ ∃ vStar : V, IsGreatest (lifetimeValues T) vStar := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨policyValue T hWP s, hs⟩, fun ⟨vStar, hvStar⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hvStar.1
  exact ⟨s, isOptimalPolicy_iff.mpr (eq_policyValue_of_fixed hWP hs ▸ hvStar)⟩

/-- *Bellman's principle of optimality* holds for `T` if `lifetimeValues T` has a greatest element
`vStar` such that a policy `s` is optimal iff `s` is `$v^*$-greedy`. -/
def BellmanOptimalityPrinciple (T : σ → V →o V) (hWP : IsWellPosed T) : Prop :=
  ∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
    ∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s
theorem bellmanOptimalityPrinciple_def (T : σ → V →o V) (hWP : IsWellPosed T) :
    BellmanOptimalityPrinciple T hWP =
      (∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
        ∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s) := rfl
@[simp, grind =] theorem bellmanOptimalityPrinciple_iff {T : σ → V →o V} {hWP : IsWellPosed T} :
    BellmanOptimalityPrinciple T hWP ↔
      ∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
        ∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s := Iff.rfl

/-- The *fundamental ADP optimality properties* hold for `T` if `lifetimeValues T` has a greatest
element `vStar` which is the unique solution to the Bellman equation in `V` and satisfies Bellman's
principle of optimality. -/
def FundamentalOptimalityHolds (T : σ → V →o V) (hWP : IsWellPosed T) : Prop :=
  ∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
    (∀ v : V, SatisfiesBellman T v ↔ v = vStar) ∧
    (∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s)
theorem fundamentalOptimalityHolds_def (T : σ → V →o V) (hWP : IsWellPosed T) :
    FundamentalOptimalityHolds T hWP =
      (∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
        (∀ v : V, SatisfiesBellman T v ↔ v = vStar) ∧
        (∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s)) := rfl
@[simp, grind =] theorem fundamentalOptimalityHolds_iff {T : σ → V →o V} {hWP : IsWellPosed T} :
    FundamentalOptimalityHolds T hWP ↔
      ∃ vStar : V, IsGreatest (lifetimeValues T) vStar ∧
        (∀ v : V, SatisfiesBellman T v ↔ v = vStar) ∧
        (∀ s : σ, IsOptimalPolicy T hWP s ↔ IsGreedy T vStar s) := Iff.rfl

/-- The optimal *value function* $v^* \in V$ extracted from `FundamentalOptimalityHolds T hWP`. -/
noncomputable def valueFunction (T : σ → V →o V) {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) : V := hFO.choose
theorem valueFunction_def (T : σ → V →o V) {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) : valueFunction T hFO = hFO.choose := rfl

/-- `valueFunction T hFO` is the greatest element of `lifetimeValues T`. -/
theorem isGreatest_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) :
    IsGreatest (lifetimeValues T) (valueFunction T hFO) := hFO.choose_spec.1

/-- Any greatest element of `lifetimeValues T` coincides with `valueFunction T hFO`. -/
theorem eq_valueFunction_of_isGreatest {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) {v : V} (hv : IsGreatest (lifetimeValues T) v) :
    v = valueFunction T hFO := hv.unique (isGreatest_valueFunction hFO)

/-- `valueFunction T hFO` is the unique solution to the Bellman equation in `V`. -/
theorem satisfiesBellman_iff_eq_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) {v : V} :
    SatisfiesBellman T v ↔ v = valueFunction T hFO := hFO.choose_spec.2.1 v

/-- `valueFunction T hFO` satisfies the Bellman equation. -/
theorem satisfiesBellman_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) : SatisfiesBellman T (valueFunction T hFO) :=
  (satisfiesBellman_iff_eq_valueFunction hFO).mpr rfl

/-- Under `HasBellmanSup T`, `valueFunction T hFO` is the unique fixed point of
`bellmanOp T hSup`. -/
theorem bellmanOp_eq_iff_eq_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) (hSup : HasBellmanSup T) {v : V} :
    bellmanOp T hSup v = v ↔ v = valueFunction T hFO :=
  (satisfiesBellman_iff_bellmanOp_eq hSup).symm.trans (satisfiesBellman_iff_eq_valueFunction hFO)

@[simp, grind =] theorem bellmanOp_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) (hSup : HasBellmanSup T) :
    bellmanOp T hSup (valueFunction T hFO) = valueFunction T hFO :=
  (bellmanOp_eq_iff_eq_valueFunction hFO hSup).mpr rfl

/-- Optimality-greediness equivalence at `valueFunction T hFO`. -/
theorem isOptimalPolicy_iff_isGreedy_valueFunction {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) (s : σ) :
    IsOptimalPolicy T hWP s ↔ IsGreedy T (valueFunction T hFO) s := hFO.choose_spec.2.2 s

/-- `FundamentalOptimalityHolds` implies `BellmanOptimalityPrinciple`. -/
theorem FundamentalOptimalityHolds.bellmanOptimalityPrinciple {T : σ → V →o V}
    {hWP : IsWellPosed T} (hFO : FundamentalOptimalityHolds T hWP) :
    BellmanOptimalityPrinciple T hWP :=
  ⟨valueFunction T hFO, isGreatest_valueFunction hFO,
    isOptimalPolicy_iff_isGreedy_valueFunction hFO⟩

/-- Whenever `FundamentalOptimalityHolds T hWP`, at least one optimal policy exists. -/
theorem FundamentalOptimalityHolds.exists_isOptimalPolicy {T : σ → V →o V} {hWP : IsWellPosed T}
    (hFO : FundamentalOptimalityHolds T hWP) : ∃ s : σ, IsOptimalPolicy T hWP s :=
  (exists_isOptimalPolicy_iff_exists_isGreatest hWP).mpr
    ⟨valueFunction T hFO, isGreatest_valueFunction hFO⟩

/-- Given a greatest element `vStar` of `lifetimeValues T` in a well-posed abstract dynamic program,
`vStar` satisfies the Bellman equation if and only if Bellman's principle of optimality holds. -/
theorem satisfiesBellman_iff_bellmanOptimalityPrinciple {T : σ → V →o V} (hWP : IsWellPosed T)
    {vStar : V} (hvStar : IsGreatest (lifetimeValues T) vStar) :
    SatisfiesBellman T vStar ↔ BellmanOptimalityPrinciple T hWP := by
  refine ⟨fun hBell ↦ ⟨vStar, hvStar, fun s ↦ ?_⟩, fun ⟨wStar, hwStar, hiff⟩ ↦ ?_⟩
  · rw [isOptimalPolicy_iff_policyValue_eq hvStar]
    refine ⟨fun hs t ↦ ?_, fun hs ↦ ?_⟩
    · have hfix : T s vStar = vStar := hs ▸ apply_policyValue hWP s
      exact hfix.symm ▸ hBell.1 ⟨t, rfl⟩
    · exact (eq_policyValue_of_fixed hWP (hs.isLUB.unique hBell)).symm
  · obtain rfl : vStar = wStar := hvStar.unique hwStar
    obtain ⟨s, hs_fix⟩ := hvStar.1
    have hs_opt : IsOptimalPolicy T hWP s :=
      (isOptimalPolicy_iff_policyValue_eq hvStar).mpr (eq_policyValue_of_fixed hWP hs_fix).symm
    have hlub := ((hiff s).mp hs_opt).isLUB
    rw [hs_fix] at hlub
    exact satisfiesBellman_iff.mpr hlub

/-- Operator form of the Bellman equation / Bellman optimality principle equivalence under
`HasBellmanSup T`. -/
theorem bellmanOp_eq_iff_bellmanOptimalityPrinciple {T : σ → V →o V} (hWP : IsWellPosed T)
    (hSup : HasBellmanSup T) {vStar : V} (hvStar : IsGreatest (lifetimeValues T) vStar) :
    bellmanOp T hSup vStar = vStar ↔ BellmanOptimalityPrinciple T hWP :=
  (satisfiesBellman_iff_bellmanOp_eq hSup).symm.trans
    (satisfiesBellman_iff_bellmanOptimalityPrinciple hWP hvStar)

/-- Existence of a greatest lifetime value `vStar` that uniquely solves the Bellman equation
implies Bellman's principle of optimality, hence `FundamentalOptimalityHolds`. -/
theorem fundamentalOptimalityHolds_of_isGreatest_of_satisfiesBellman_iff {T : σ → V →o V}
    (hWP : IsWellPosed T) {vStar : V} (hvStar : IsGreatest (lifetimeValues T) vStar)
    (hBell : ∀ v : V, SatisfiesBellman T v ↔ v = vStar) :
    FundamentalOptimalityHolds T hWP := by
  obtain ⟨wStar, hwStar, hiff⟩ :=
    (satisfiesBellman_iff_bellmanOptimalityPrinciple hWP hvStar).mp ((hBell vStar).mpr rfl)
  obtain rfl : vStar = wStar := hvStar.unique hwStar
  exact ⟨vStar, hvStar, hBell, hiff⟩

end OptimalityDefs

end Papers.arxiv_2308_02148
