module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ImplicativeAlgebra
public import PaperLib.SetTheory.CumulativeHierarchy.InaccessibleAxiom

/-!
# Ordinal-Indexed Hierarchy $W_\alpha^{\mathbb{A}}$ and Recursive Relations

This module formalizes the ordinal-indexed hierarchy $W_\alpha^{\mathbb{A}}$, the model universe
$\mathbf{W} = W_\kappa^{\mathbb{A}}$ for a strongly inaccessible cardinal $\kappa > \#\mathbb{A}$,
the domain $\partial_0(w)$ and value function $w(u)$ on elements of $\mathbf{W}$, and the
simultaneous recursive truth-value functions $\in_{\mathbf{W}}$, $\subseteq_{\mathbf{W}}$, and
$=_{\mathbf{W}} : \mathbf{W} \times \mathbf{W} \to \mathbb{A}$ from Section 4 of Samuele Maschio,
*Implicative models of intuitionistic set theory* (`arXiv:2301.11740v1`).

## Main declarations

- `Papers.«arxiv-2301.11740».codeA`, `Papers.«arxiv-2301.11740».codeA_injective`,
  `Papers.«arxiv-2301.11740».range_codeA_mem_vonNeumann`: canonical injective embedding of an
  implicative algebra carrier `A.carrier` into `ZFSet.{u}` via `Ordinal.typein WellOrderingRel`
  and membership of its range in `ZFSet.vonNeumann κ.ord` when `#A < κ`.
- `Papers.«arxiv-2301.11740».IsSingleValued`, `Papers.«arxiv-2301.11740».wStageSucc`,
  `Papers.«arxiv-2301.11740».wStage`, `Papers.«arxiv-2301.11740».wStage_mono`,
  `Papers.«arxiv-2301.11740».wStage_mem_vonNeumann`, `Papers.«arxiv-2301.11740».card_wStage_lt`:
  the cumulative hierarchy $W_\alpha^{\mathbb{A}}$ of partial functions into $\mathbb{A}$,
  monotonicity across ordinals, containment in $V_\kappa$, and cardinality bounds below $\kappa$.
- `Papers.«arxiv-2301.11740».WSet`, `Papers.«arxiv-2301.11740».instSmallWSet`,
  `Papers.«arxiv-2301.11740».dom`, `Papers.«arxiv-2301.11740».val`,
  `Papers.«arxiv-2301.11740».rank_lt_of_mem_dom`, `Papers.«arxiv-2301.11740».mk_dom_lt`,
  `Papers.«arxiv-2301.11740».mkW`, `Papers.«arxiv-2301.11740».dom_mkW`,
  `Papers.«arxiv-2301.11740».val_mkW`: the `u`-small model universe
  $\mathbf{W} = W_\kappa^{\mathbb{A}}$, element domains and values, strict rank descent,
  domain cardinality bounds, and regular-cardinal set formation `mkW`.
- `Papers.«arxiv-2301.11740».memVal`, `Papers.«arxiv-2301.11740».subsetVal`,
  `Papers.«arxiv-2301.11740».eqVal`, `Papers.«arxiv-2301.11740».memVal_eq`,
  `Papers.«arxiv-2301.11740».subsetVal_eq`, `Papers.«arxiv-2301.11740».eqVal_eq`: simultaneous
  well-founded recursion defining $\in_{\mathbf{W}}$, $\subseteq_{\mathbf{W}}$, and $=_{\mathbf{W}}$
  together with their exact unfolding equations.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 4, lines 137–154):

- Hierarchy $W_\alpha^{\mathbb{A}}$ and $\mathbf{W} = W_\kappa^{\mathbb{A}}$ (lines 140–147):
  `wStage`, `wStage_zero`, `wStage_succ`, `wStage_limit`, `wStage_mono`, `WSet`, `dom`, `val`,
  `mkW`.
- Simultaneous rank-recursive relations $\in_{\mathbf{W}}$, $\subseteq_{\mathbf{W}}$, and
  $=_{\mathbf{W}}$ (lines 148–154): `rank_lt_of_mem_dom`, `memVal`, `subsetVal`, `eqVal`,
  `memVal_eq`, `subsetVal_eq`, `eqVal_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2301_11740

open CategoryTheory Cardinal Ordinal Order

universe u

section Coding

/-- Canonical injective embedding of the carrier of an implicative algebra
`A : ImplicativeAlgebra.{u}` into `ZFSet.{u}` obtained by composing
`Ordinal.typein WellOrderingRel` with `Ordinal.toZFSet`. -/
noncomputable def codeA (A : ImplicativeAlgebra.{u}) : A.carrier ↪ ZFSet.{u} where
  toFun a := (Ordinal.typein (WellOrderingRel : A.carrier → A.carrier → Prop) a).toZFSet
  inj' _ _ h :=
    (Ordinal.typein (WellOrderingRel : A.carrier → A.carrier → Prop)).injective
      (Ordinal.toZFSet_injective h)

/-- Definitional expansion of `codeA`. -/
theorem codeA_def (A : ImplicativeAlgebra.{u}) (a : A.carrier) :
    codeA A a = (Ordinal.typein (WellOrderingRel : A.carrier → A.carrier → Prop) a).toZFSet :=
  rfl

/-- `codeA A` is injective. -/
theorem codeA_injective (A : ImplicativeAlgebra.{u}) : Function.Injective (codeA A) :=
  (codeA A).injective

/-- Equality characterization for `codeA A`. -/
@[grind =]
theorem codeA_inj (A : ImplicativeAlgebra.{u}) (a b : A.carrier) :
    codeA A a = codeA A b ↔ a = b :=
  (codeA A).injective.eq_iff

/-- Every coded element `codeA A a` has rank strictly below the well-order type of `A.carrier`. -/
theorem rank_codeA_lt_type (A : ImplicativeAlgebra.{u}) (a : A.carrier) :
    (codeA A a).rank < Ordinal.type (WellOrderingRel : A.carrier → A.carrier → Prop) := by
  rw [codeA_def, Ordinal.rank_toZFSet]
  exact Ordinal.typein_lt_type _ a

/-- The rank of `ZFSet.range (codeA A)` is bounded above by the well-order type of `A.carrier`. -/
theorem rank_range_codeA_le (A : ImplicativeAlgebra.{u}) :
    (ZFSet.range (codeA A)).rank ≤
      Ordinal.type (WellOrderingRel : A.carrier → A.carrier → Prop) := by
  rw [ZFSet.rank_range]
  exact Ordinal.iSup_le fun a ↦ Order.succ_le_iff.mpr (rank_codeA_lt_type A a)

/-- When `#A < κ`, the coded carrier `ZFSet.range (codeA A)` belongs to `ZFSet.vonNeumann κ.ord`. -/
theorem range_codeA_mem_vonNeumann {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (hA : #A < κ) :
    ZFSet.range (codeA A) ∈ ZFSet.vonNeumann κ.ord := by
  rw [ZFSet.mem_vonNeumann]
  refine (rank_range_codeA_le A).trans_lt ?_
  rw [Cardinal.lt_ord, Ordinal.card_type]
  exact hA

/-- The ZFC cardinality of `ZFSet.range (codeA A)` equals `#A`. -/
@[simp]
theorem card_range_codeA (A : ImplicativeAlgebra.{u}) :
    (ZFSet.range (codeA A)).card = #A := by
  apply Cardinal.lift_injective.{u + 1, u}
  rw [← ZFSet.cardinalMk_coe_sort]
  change #((ZFSet.range (codeA A) : Set ZFSet.{u})) = Cardinal.lift.{u + 1, u} #A.carrier
  rw [ZFSet.coe_range, ← (Equiv.ulift.{u + 1} (α := A.carrier)).surjective.range_comp (codeA A)]
  exact (Cardinal.mk_range_eq _ ((codeA_injective A).comp Equiv.ulift.injective)).trans
    (Cardinal.mk_uLift A.carrier)

end Coding

section Hierarchy

/-- Predicate asserting that a ZFC set `f` of ordered pairs is single-valued (a partial function
graph): whenever `(x, y₁) ∈ f` and `(x, y₂) ∈ f`, we have `y₁ = y₂`. -/
def IsSingleValued (f : ZFSet.{u}) : Prop :=
  ∀ ⦃x y₁ y₂ : ZFSet.{u}⦄, ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂

/-- Unfolding characterization of `IsSingleValued`. -/
theorem isSingleValued_iff (f : ZFSet.{u}) :
    IsSingleValued f ↔
      ∀ {x y₁ y₂ : ZFSet.{u}}, ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂ :=
  ⟨fun h _ _ _ h₁ h₂ ↦ h h₁ h₂, fun h _ _ _ h₁ h₂ ↦ h h₁ h₂⟩

/-- The empty ZFC set is single-valued. -/
@[simp]
theorem isSingleValued_empty : IsSingleValued (∅ : ZFSet.{u}) :=
  fun _ _ _ h _ ↦ (ZFSet.notMem_empty _ h).elim

/-- Any subset of a single-valued ZFC set is single-valued. -/
theorem IsSingleValued.mono {f g : ZFSet.{u}} (hgf : g ⊆ f) (hf : IsSingleValued f) :
    IsSingleValued g :=
  fun _ _ _ h₁ h₂ ↦ hf (hgf h₁) (hgf h₂)

/-- One-step partial-function construction $\mathsf{Part}(X, \mathbb{A})$ realized inside
`ZFSet.{u}` as the set of single-valued subsets of `X × range(codeA A)`. -/
noncomputable def wStageSucc (A : ImplicativeAlgebra.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  (X.prod (ZFSet.range (codeA A))).powerset.sep IsSingleValued

/-- Definitional expansion of `wStageSucc`. -/
theorem wStageSucc_def (A : ImplicativeAlgebra.{u}) (X : ZFSet.{u}) :
    wStageSucc A X = (X.prod (ZFSet.range (codeA A))).powerset.sep IsSingleValued :=
  rfl

/-- Membership characterization of `wStageSucc A X`. -/
@[simp, grind =]
theorem mem_wStageSucc {A : ImplicativeAlgebra.{u}} {X f : ZFSet.{u}} :
    f ∈ wStageSucc A X ↔ f ⊆ X.prod (ZFSet.range (codeA A)) ∧ IsSingleValued f := by
  rw [wStageSucc_def, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- `wStageSucc A` is monotone under ZFC set inclusion. -/
theorem wStageSucc_mono (A : ImplicativeAlgebra.{u}) {X Y : ZFSet.{u}} (hXY : X ⊆ Y) :
    wStageSucc A X ⊆ wStageSucc A Y := by
  intro f hf
  rw [mem_wStageSucc] at hf ⊢
  refine ⟨hf.1.trans fun z hz ↦ ?_, hf.2⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨hXY ha, hb⟩

/-- The empty partial function belongs to `wStageSucc A X` for every `X`. -/
theorem empty_mem_wStageSucc (A : ImplicativeAlgebra.{u}) (X : ZFSet.{u}) :
    (∅ : ZFSet.{u}) ∈ wStageSucc A X :=
  mem_wStageSucc.mpr ⟨ZFSet.empty_subset _, isSingleValued_empty⟩

/-- The ordinal-indexed hierarchy $W_\alpha^{\mathbb{A}}$ of partial functions into `A`, defined
by transfinite recursion (`Ordinal.limitRecOn`) with $W_0^{\mathbb{A}} = \emptyset$,
$W_{\beta + 1}^{\mathbb{A}} = \mathsf{Part}(W_\beta^{\mathbb{A}}, \mathbb{A})$, and
$W_\alpha^{\mathbb{A}} = \bigcup_{\beta < \alpha} W_\beta^{\mathbb{A}}$ at limit ordinals. -/
noncomputable def wStage (A : ImplicativeAlgebra.{u}) : Ordinal.{u} → ZFSet.{u} :=
  fun α ↦ Ordinal.limitRecOn α ∅ (fun _ X ↦ wStageSucc A X)
    (fun o _ f ↦ ZFSet.iUnion fun β : {β : Ordinal.{u} // β < o} ↦ f β.1 β.2)

/-- Zero stage $W_0^{\mathbb{A}} = \emptyset$. -/
@[simp]
theorem wStage_zero (A : ImplicativeAlgebra.{u}) : wStage A 0 = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor stage $W_{\beta + 1}^{\mathbb{A}} =
\mathsf{Part}(W_\beta^{\mathbb{A}}, \mathbb{A})$. -/
@[simp]
theorem wStage_add_one (A : ImplicativeAlgebra.{u}) (β : Ordinal.{u}) :
    wStage A (β + 1) = wStageSucc A (wStage A β) :=
  Ordinal.limitRecOn_add_one _ _ _ _

/-- Successor stage $W_{\mathrm{succ}(\beta)}^{\mathbb{A}} =
\mathsf{Part}(W_\beta^{\mathbb{A}}, \mathbb{A})$. -/
theorem wStage_succ (A : ImplicativeAlgebra.{u}) (β : Ordinal.{u}) :
    wStage A (Order.succ β) = wStageSucc A (wStage A β) := by
  rw [Order.succ_eq_add_one, wStage_add_one]

/-- Limit stage $W_\alpha^{\mathbb{A}} = \bigcup_{\beta < \alpha} W_\beta^{\mathbb{A}}$ for every
limit ordinal `α`. -/
theorem wStage_limit (A : ImplicativeAlgebra.{u}) {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    wStage A α = ZFSet.iUnion fun β : {β : Ordinal.{u} // β < α} ↦ wStage A β.1 :=
  Ordinal.limitRecOn_limit _ _ _ _ hα

private theorem wStage_subset_add_one (A : ImplicativeAlgebra.{u}) (α : Ordinal.{u}) :
    wStage A α ⊆ wStage A (α + 1) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [wStage_zero]
    exact ZFSet.empty_subset _
  | add_one β ih =>
    rw [wStage_add_one, wStage_add_one]
    exact wStageSucc_mono A ih
  | limit α hα ih =>
    rw [wStage_limit A hα, wStage_add_one]
    intro z hz
    obtain ⟨⟨β, hβ⟩, hzβ⟩ := ZFSet.mem_iUnion.mp hz
    have hβ_sub : wStage A β ⊆ wStage A α := by
      rw [wStage_limit A hα]
      exact ZFSet.subset_iUnion (fun δ : {δ : Ordinal.{u} // δ < α} ↦ wStage A δ.1) ⟨β, hβ⟩
    have hz_succ : z ∈ wStageSucc A (wStage A β) := by
      simpa [wStage_add_one] using ih β hβ hzβ
    exact wStageSucc_mono A hβ_sub hz_succ

/-- Monotonicity of the hierarchy $W_\alpha^{\mathbb{A}}$: if `α ≤ β`, then
`wStage A α ⊆ wStage A β`. -/
theorem wStage_mono (A : ImplicativeAlgebra.{u}) : Monotone (wStage A) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
    obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hαβ
    exact Set.Subset.rfl
  | add_one γ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · exact (ih (Order.lt_add_one_iff.mp hlt)).trans (wStage_subset_add_one A γ)
    · exact Set.Subset.rfl
  | limit β hβ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [wStage_limit A hβ]
      exact ZFSet.subset_iUnion
        (fun δ : {δ : Ordinal.{u} // δ < β} ↦ wStage A δ.1) ⟨α, hlt⟩
    · exact Set.Subset.rfl

/-- Every positive stage $W_\alpha^{\mathbb{A}}$ (`0 < α`) contains the empty partial
function `∅`. -/
theorem empty_mem_wStage (A : ImplicativeAlgebra.{u}) {α : Ordinal.{u}} (hα : 0 < α) :
    (∅ : ZFSet.{u}) ∈ wStage A α := by
  have h1 : (1 : Ordinal.{u}) ≤ α := Order.one_le_iff_pos.mpr hα
  refine wStage_mono A h1 ?_
  rw [← zero_add (1 : Ordinal.{u}), wStage_add_one]
  exact empty_mem_wStageSucc A _

/-- Every stage $W_\alpha^{\mathbb{A}}$ for `α < κ.ord` belongs to the Grothendieck universe
`ZFSet.vonNeumann κ.ord` whenever `κ` is strongly inaccessible and `#A < κ`. -/
theorem wStage_mem_vonNeumann {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {α : Ordinal.{u}} (hα : α < κ.ord) :
    wStage A α ∈ ZFSet.vonNeumann κ.ord := by
  have : ZFSet.IsGrothendieckUniverse (ZFSet.vonNeumann κ.ord) :=
    hκ.isGrothendieckUniverse_vonNeumann_ord
  have hne : (ZFSet.vonNeumann κ.ord).Nonempty := ⟨ZFSet.omega, hκ.omega_mem_vonNeumann_ord⟩
  have hR : ZFSet.range (codeA A) ∈ ZFSet.vonNeumann κ.ord := range_codeA_mem_vonNeumann hA
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [wStage_zero]
    exact ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty hne
  | add_one β ih =>
    have hβ : β < κ.ord := (Order.lt_add_one_iff.mpr le_rfl).trans hα
    rw [wStage_add_one, wStageSucc_def]
    exact ZFSet.IsGrothendieckUniverse.sep_mem _
      (ZFSet.IsGrothendieckUniverse.powerset_mem
        (ZFSet.IsGrothendieckUniverse.prod_mem (ih hβ) hR))
  | limit α hα_lim ih =>
    rw [wStage_limit A hα_lim]
    have hα_mem : α.toZFSet ∈ ZFSet.vonNeumann κ.ord :=
      ZFSet.mem_vonNeumann.mpr (by simpa using hα)
    have h_eq : (ZFSet.iUnion fun β : {β : Ordinal.{u} // β < α} ↦ wStage A β.1) =
        ZFSet.iUnion fun x : α.toZFSet ↦ wStage A x.1.rank := by
      ext z
      simp only [ZFSet.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨β, hβ, hz⟩
        refine ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, ?_⟩
        rwa [Ordinal.rank_toZFSet]
      · rintro ⟨x, hx, hz⟩
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        rw [Ordinal.rank_toZFSet] at hz
        exact ⟨β, hβ, hz⟩
    rw [h_eq]
    refine ZFSet.IsGrothendieckUniverse.iUnion_subtype_mem hα_mem _ fun x ↦ ?_
    obtain ⟨β, hβ, hxeq⟩ := Ordinal.mem_toZFSet_iff.mp x.2
    have hrank_lt : x.1.rank < α := by
      rw [← hxeq, Ordinal.rank_toZFSet]
      exact hβ
    exact ih x.1.rank hrank_lt (hrank_lt.trans hα)

/-- For every `α < κ.ord`, the ZFC cardinality `(wStage A α).card` is strictly less than `κ`. -/
theorem card_wStage_lt {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {α : Ordinal.{u}} (hα : α < κ.ord) :
    (wStage A α).card < κ := by
  have : ZFSet.IsGrothendieckUniverse (ZFSet.vonNeumann κ.ord) :=
    hκ.isGrothendieckUniverse_vonNeumann_ord
  have hpow : (wStage A α).powerset ∈ ZFSet.vonNeumann κ.ord :=
    ZFSet.IsGrothendieckUniverse.powerset_mem (wStage_mem_vonNeumann hκ hA hα)
  let toPow : (↥(wStage A α) → Bool) → ↥(ZFSet.vonNeumann κ.ord) :=
    fun p ↦
      ⟨(wStage A α).sep (fun z ↦ ∃ hz : z ∈ wStage A α, p ⟨z, hz⟩ = true),
        this.isTransitive.mem_trans
          (ZFSet.mem_powerset.mpr fun _ hz ↦ (ZFSet.mem_sep.mp hz).1) hpow⟩
  have htoPow_inj : Function.Injective toPow := by
    intro p₁ p₂ hp
    funext u
    have hmem : u.1 ∈ (toPow p₁).1 ↔ u.1 ∈ (toPow p₂).1 := by
      rw [congrArg Subtype.val hp]
    simp only [toPow, ZFSet.mem_sep] at hmem
    have h1 : p₁ u = true ↔ p₂ u = true := by
      simpa [u.2] using hmem
    cases hp₁ : p₁ u <;> cases hp₂ : p₂ u <;> simp_all
  have hle : (2 : Cardinal.{u}) ^ (wStage A α).card ≤ κ := by
    have hinj_le := Cardinal.mk_le_of_injective htoPow_inj
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype Bool, Fintype.card_bool,
      ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort,
      ZFSet.card_vonNeumann, hκ.preBeth_ord] at hinj_le
    rw [← Cardinal.lift_le.{u + 1, u}, Cardinal.lift_power]
    simpa using hinj_le
  exact (Cardinal.cantor (wStage A α).card).trans_le hle

/-- For every `α < κ.ord`, the type-theoretic cardinality `#(wStage A α)` is strictly less than
`Cardinal.lift.{u + 1, u} κ`. -/
theorem mk_wStage_lt {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {α : Ordinal.{u}} (hα : α < κ.ord) :
    #(wStage A α) < Cardinal.lift.{u + 1, u} κ := by
  rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_lt]
  exact card_wStage_lt hκ hA hα

/-- Any element `x ∈ wStage A β` already belongs to the successor stage `wStage A (x.rank + 1)`
indexed by its ZFC ordinal rank. -/
theorem mem_wStage_succ_rank_of_mem_wStage {A : ImplicativeAlgebra.{u}} {β : Ordinal.{u}}
    {x : ZFSet.{u}} (hx : x ∈ wStage A β) : x ∈ wStage A (x.rank + 1) := by
  induction β using Ordinal.limitRecOn generalizing x with
  | zero =>
    rw [wStage_zero] at hx
    exact (ZFSet.notMem_empty _ hx).elim
  | add_one δ ih =>
    rw [wStage_add_one, mem_wStageSucc] at hx ⊢
    refine ⟨fun z hz ↦ ?_, hx.2⟩
    obtain ⟨u, hu, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hx.1 hz)
    refine ZFSet.pair_mem_prod.mpr ⟨?_, hy⟩
    have hu_stage : u ∈ wStage A (u.rank + 1) := ih hu
    have hu_lt : u.rank < (ZFSet.pair u y).rank := by
      have h1 : u.rank < ({u} : ZFSet.{u}).rank :=
        ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)
      have h2 : ({u} : ZFSet.{u}).rank < (ZFSet.pair u y).rank :=
        ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl))
      exact h1.trans h2
    have hle : u.rank + 1 ≤ x.rank :=
      Order.add_one_le_iff.mpr (hu_lt.trans (ZFSet.rank_lt_of_mem hz))
    exact wStage_mono A hle hu_stage
  | limit β hβ ih =>
    rw [wStage_limit A hβ] at hx
    obtain ⟨⟨δ, hδ⟩, hxδ⟩ := ZFSet.mem_iUnion.mp hx
    exact ih δ hδ hxδ

end Hierarchy

section ModelUniverse

/-- The universe $\mathbf{W} = W_\kappa^{\mathbb{A}}$ of $\mathbb{A}$-valued sets at a cardinal
`κ`. -/
def WSet (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ wStage A κ.ord}

/-- Extensionality for elements of `WSet A κ`. -/
@[ext]
theorem WSet.ext {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} {w₁ w₂ : WSet A κ}
    (h : w₁.1 = w₂.1) : w₁ = w₂ :=
  Subtype.ext h

/-- Membership in `wStage A κ.ord` for strongly inaccessible `κ` reduces to membership in some
earlier stage `wStage A α` with `α < κ.ord`. -/
theorem mem_wStage_ord_iff_exists {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {x : ZFSet.{u}} :
    x ∈ wStage A κ.ord ↔ ∃ α < κ.ord, x ∈ wStage A α := by
  rw [wStage_limit A (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le), ZFSet.mem_iUnion]
  simp only [Subtype.exists, exists_prop]

/-- The limit stage `wStage A κ.ord` is contained in `ZFSet.vonNeumann κ.ord` when `κ` is strongly
inaccessible and `#A < κ`. -/
theorem wStage_ord_subset_vonNeumann {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    wStage A κ.ord ⊆ ZFSet.vonNeumann κ.ord := by
  intro x hx
  obtain ⟨α, hα, hxα⟩ := (mem_wStage_ord_iff_exists hκ).mp hx
  exact hκ.isGrothendieckUniverse_vonNeumann_ord.isTransitive.mem_trans hxα
    (wStage_mem_vonNeumann hκ hA hα)

/-- Every element `w : WSet A κ` belongs to `wStage A α` for some `α < κ.ord`. -/
theorem WSet.exists_stage {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (w : WSet A κ) : ∃ α < κ.ord, w.1 ∈ wStage A α :=
  (mem_wStage_ord_iff_exists hκ).mp w.2

/-- Every element `w : WSet A κ` has ZFC ordinal rank strictly below `κ.ord`. -/
theorem WSet.rank_lt_ord {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (w : WSet A κ) : w.1.rank < κ.ord :=
  ZFSet.mem_vonNeumann.mp (wStage_ord_subset_vonNeumann hκ hA w.2)

/-- Every element `w : WSet A κ` is a single-valued ZFC set of ordered pairs. -/
theorem WSet.isSingleValued {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (w : WSet A κ) : IsSingleValued w.1 := by
  obtain ⟨α, _, hw⟩ := w.exists_stage hκ
  have hw' : w.1 ∈ wStage A (α + 1) := wStage_subset_add_one A α hw
  rw [wStage_add_one, mem_wStageSucc] at hw'
  exact hw'.2

/-- Every element `w : WSet A κ` belongs to `wStage A (w.1.rank + 1)`. -/
theorem WSet.mem_wStage_succ_rank {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (w : WSet A κ) : w.1 ∈ wStage A (w.1.rank + 1) := by
  obtain ⟨α, _, hw⟩ := w.exists_stage hκ
  exact mem_wStage_succ_rank_of_mem_wStage hw

/-- The empty $\mathbb{A}$-valued set $\emptyset \in \mathbf{W}$. -/
noncomputable def WSet.empty {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : WSet A κ :=
  ⟨∅, empty_mem_wStage A hκ.isRegular.ord_pos⟩

/-- The underlying ZFC set of `WSet.empty hκ` is `∅`. -/
@[simp]
theorem WSet.coe_empty {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : (WSet.empty hκ : WSet A κ).1 = ∅ :=
  rfl

/-- The domain $\partial_0(w) \subseteq \mathbf{W}$ of an element `w : WSet A κ`, consisting of
those `u : WSet A κ` for which `(u, codeA A a) ∈ w` for some `a : A.carrier`. -/
def dom {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (w : WSet A κ) : Set (WSet A κ) :=
  {u : WSet A κ | ∃ a : A.carrier, ZFSet.pair u.1 (codeA A a) ∈ w.1}

/-- Membership characterization for `dom w`. -/
@[simp, grind =]
theorem mem_dom_iff {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} {w u : WSet A κ} :
    u ∈ dom w ↔ ∃ a : A.carrier, ZFSet.pair u.1 (codeA A a) ∈ w.1 :=
  Iff.rfl

/-- The domain of `WSet.empty hκ` is empty. -/
@[simp]
theorem dom_empty {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    dom (WSet.empty hκ : WSet A κ) = ∅ := by
  ext u
  simp [WSet.empty, dom]

/-- The value $w(u) \in A$ of `w : WSet A κ` at an element `u : dom w`, extracting the unique
`a : A.carrier` with `(u, codeA A a) ∈ w`. -/
noncomputable def val {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (w : WSet A κ) (u : dom w) : A.carrier :=
  u.2.choose

/-- The pair `(u, codeA A (val w u))` belongs to `w.1` for every `u : dom w`. -/
theorem pair_val_mem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (w : WSet A κ) (u : dom w) : ZFSet.pair u.1.1 (codeA A (val w u)) ∈ w.1 :=
  u.2.choose_spec

/-- Uniqueness of `val`: whenever `ZFSet.pair u.1 (codeA A a) ∈ w.1`, we have
`val w ⟨u, hu⟩ = a`. -/
theorem val_eq_of_pair_mem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {w u : WSet A κ} (hu : u ∈ dom w) {a : A.carrier}
    (ha : ZFSet.pair u.1 (codeA A a) ∈ w.1) : val w ⟨u, hu⟩ = a :=
  codeA_injective A (w.isSingleValued hκ (pair_val_mem w ⟨u, hu⟩) ha)

/-- Every member `z ∈ w.1` has the form `ZFSet.pair u.1.1 (codeA A (val w u))` for some
`u : dom w`. -/
theorem exists_pair_mem_of_mem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {w : WSet A κ} {z : ZFSet.{u}} (hz : z ∈ w.1) :
    ∃ (u : WSet A κ) (hu : u ∈ dom w), z = ZFSet.pair u.1 (codeA A (val w ⟨u, hu⟩)) := by
  obtain ⟨α, hα, hw⟩ := w.exists_stage hκ
  have hw' : w.1 ∈ wStage A (α + 1) := wStage_subset_add_one A α hw
  rw [wStage_add_one, mem_wStageSucc] at hw'
  obtain ⟨u₁, hu₁, y₁, hy₁, rfl⟩ := ZFSet.mem_prod.mp (hw'.1 hz)
  obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hy₁
  have hu₁_w : u₁ ∈ wStage A κ.ord := wStage_mono A hα.le hu₁
  let u : WSet A κ := ⟨u₁, hu₁_w⟩
  have hu_dom : u ∈ dom w := ⟨a, hz⟩
  exact ⟨u, hu_dom, by rw [val_eq_of_pair_mem hκ hu_dom hz]⟩

/-- Extensionality of `WSet A κ` via domain and value functions: two elements with the same domain
and agreeing values are equal. -/
theorem WSet.ext_dom_val {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {w₁ w₂ : WSet A κ} (hdom : dom w₁ = dom w₂)
    (hval : ∀ (u : WSet A κ) (h₁ : u ∈ dom w₁) (h₂ : u ∈ dom w₂),
      val w₁ ⟨u, h₁⟩ = val w₂ ⟨u, h₂⟩) : w₁ = w₂ := by
  refine WSet.ext (ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
  · obtain ⟨u, hu₁, rfl⟩ := exists_pair_mem_of_mem hκ hz
    have hu₂ : u ∈ dom w₂ := hdom ▸ hu₁
    rw [hval u hu₁ hu₂]
    exact pair_val_mem w₂ ⟨u, hu₂⟩
  · obtain ⟨u, hu₂, rfl⟩ := exists_pair_mem_of_mem hκ hz
    have hu₁ : u ∈ dom w₁ := hdom.symm ▸ hu₂
    rw [← hval u hu₁ hu₂]
    exact pair_val_mem w₁ ⟨u, hu₁⟩

/-- Strict rank descent: every element `u ∈ dom w` satisfies `u.1.rank < w.1.rank`. -/
theorem rank_lt_of_mem_dom {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {w u : WSet A κ} (hu : u ∈ dom w) : u.1.rank < w.1.rank := by
  obtain ⟨a, ha⟩ := hu
  have h1 : u.1.rank < ({u.1} : ZFSet.{u}).rank :=
    ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)
  have h2 : ({u.1} : ZFSet.{u}).rank < (ZFSet.pair u.1 (codeA A a)).rank :=
    ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl))
  exact (h1.trans h2).trans (ZFSet.rank_lt_of_mem ha)

/-- For every `w : WSet A κ`, the cardinality `#(dom w)` is strictly less than
`Cardinal.lift.{u + 1, u} κ`. -/
theorem mk_dom_lt {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (w : WSet A κ) :
    #(dom w) < Cardinal.lift.{u + 1, u} κ := by
  obtain ⟨α, hα, hw⟩ := w.exists_stage hκ
  have hw' : w.1 ∈ wStage A (α + 1) := wStage_subset_add_one A α hw
  rw [wStage_add_one, mem_wStageSucc] at hw'
  let f : dom w → (wStage A α : Set ZFSet.{u}) := fun u ↦
    ⟨u.1.1, (ZFSet.pair_mem_prod.mp (hw'.1 (pair_val_mem w u))).1⟩
  have hf : Function.Injective f := fun u₁ u₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : (wStage A α : Set ZFSet.{u}) ↦ x.1) h))
  exact (Cardinal.mk_le_of_injective hf).trans_lt (mk_wStage_lt hκ hA hα)

/-- Any subtype `S : Set (WSet A κ)` with `#S < Cardinal.lift.{u + 1, u} κ` is `Small.{u}`. -/
theorem small_of_mk_lt_lift {α : Type (u + 1)} {κ : Cardinal.{u}}
    (h : #α < Cardinal.lift.{u + 1, u} κ) : Small.{u} α := by
  obtain ⟨μ, _, hμ⟩ := Cardinal.lt_lift_iff.mp h
  have hmk : #α = Cardinal.lift.{u + 1, u} #(μ.out) := by
    rw [Cardinal.mk_out, hμ]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  exact small_of_injective e.injective

/-- The model universe `WSet A κ` of `A`-valued sets at `κ` is `u`-small (`Small.{u}`). -/
instance instSmallWSet (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    Small.{u} (WSet A κ) := by
  refine small_of_mk_lt_lift (κ := Order.succ (wStage A κ.ord).card) ?_
  change #((wStage A κ.ord : ZFSet.{u})) < _
  rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_lt]
  exact Order.lt_succ _

/-- Constructs an element `mkW hκ hA S hS g : WSet A κ` with domain `S` and value function `g` from
any subset `S : Set (WSet A κ)` of cardinality `< κ` and any `g : S → A.carrier`. -/
noncomputable def mkW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (S : Set (WSet A κ))
    (hS : #S < Cardinal.lift.{u + 1, u} κ) (g : S → A.carrier) : WSet A κ :=
  have : Small.{u} S := small_of_mk_lt_lift hS
  let f : ZFSet.{u} := ZFSet.range fun u : S ↦ ZFSet.pair u.1.1 (codeA A (g u))
  have hf_mem : f ∈ wStage A κ.ord := by
    let α : Ordinal.{u} :=
      ⨆ s : Shrink.{u} S, Order.succ ((equivShrink.{u} S).symm s).1.1.rank
    have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
    have hcard_lt : #(Shrink.{u} S) < κ := by
      have hlift : Cardinal.lift.{u + 1, u} #(Shrink.{u} S) < Cardinal.lift.{u + 1, u} κ :=
        (Cardinal.lift_mk_eq'.mpr ⟨(equivShrink.{u} S).symm⟩).trans_lt
          (by rw [Cardinal.lift_id'.{u, u + 1}]; exact hS)
      exact (Cardinal.lift_lt (a := #(Shrink.{u} S)) (b := κ)).mp hlift
    have hα_lt : α < κ.ord := by
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦ ?_
      · rwa [hκ.isRegular.cof_ord]
      · exact hlim.succ_lt (((equivShrink.{u} S).symm s).1.rank_lt_ord hκ hA)
    have hf_stage : f ∈ wStage A (α + 1) := by
      rw [wStage_add_one, mem_wStageSucc]
      refine ⟨fun z hz ↦ ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := ZFSet.mem_range.mp hz
        refine ZFSet.pair_mem_prod.mpr ⟨?_, ZFSet.mem_range_self _⟩
        have hs : u.1.1.rank < α := by
          have hs' := Ordinal.le_iSup
            (fun s : Shrink.{u} S ↦ Order.succ ((equivShrink.{u} S).symm s).1.1.rank)
            (equivShrink.{u} S u)
          rw [Equiv.symm_apply_apply] at hs'
          exact Order.succ_le_iff.mp hs'
        exact wStage_mono A (Order.add_one_le_iff.mpr hs) (u.1.mem_wStage_succ_rank hκ)
      · intro x y₁ y₂ h₁ h₂
        obtain ⟨u₁, hu₁⟩ := ZFSet.mem_range.mp h₁
        obtain ⟨u₂, hu₂⟩ := ZFSet.mem_range.mp h₂
        obtain ⟨hx₁, hy₁⟩ := ZFSet.pair_inj.mp hu₁
        obtain ⟨hx₂, hy₂⟩ := ZFSet.pair_inj.mp hu₂
        have hu_eq : u₁ = u₂ := Subtype.ext (Subtype.ext (hx₁.trans hx₂.symm))
        rw [← hy₁, ← hy₂, hu_eq]
    exact wStage_mono A (hlim.add_one_lt hα_lt).le hf_stage
  ⟨f, hf_mem⟩

/-- The domain of `mkW hκ hA S hS g` is `S`. -/
@[simp]
theorem dom_mkW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (S : Set (WSet A κ))
    (hS : #S < Cardinal.lift.{u + 1, u} κ) (g : S → A.carrier) :
    dom (mkW hκ hA S hS g) = S := by
  have : Small.{u} S := small_of_mk_lt_lift hS
  ext u
  rw [mem_dom_iff]
  dsimp only [mkW]
  simp only [ZFSet.mem_range, ZFSet.pair_inj, Subtype.exists]
  constructor
  · rintro ⟨a, v, hv, hvu, _⟩
    obtain rfl : v = u := Subtype.ext hvu
    exact hv
  · intro hu
    exact ⟨g ⟨u, hu⟩, u, hu, rfl, rfl⟩

/-- Evaluating `val` on `mkW hκ hA S hS g` at any `u ∈ S` recovers `g ⟨u, hu⟩`. -/
@[simp]
theorem val_mkW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (S : Set (WSet A κ))
    (hS : #S < Cardinal.lift.{u + 1, u} κ) (g : S → A.carrier)
    (u : WSet A κ) (hu : u ∈ S)
    (hu' : u ∈ dom (mkW hκ hA S hS g) := by simp [hu]) :
    val (mkW hκ hA S hS g) ⟨u, hu'⟩ = g ⟨u, hu⟩ := by
  have : Small.{u} S := small_of_mk_lt_lift hS
  refine val_eq_of_pair_mem hκ hu' ?_
  dsimp only [mkW]
  rw [ZFSet.mem_range]
  exact ⟨⟨u, hu⟩, rfl⟩

end ModelUniverse

section RecursiveRelations

/-- Lexicographic ordinal-tag termination measure `(max(rk α, rk β), min(rk α, rk β), tag)` for
simultaneous rank recursion defining `memVal` (`0`), `subsetVal` (`1`), and `eqVal` (`2`). -/
noncomputable def relValMeasure {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (p : WSet A κ × WSet A κ × Fin 3) : Ordinal.{u} × Ordinal.{u} × Fin 3 :=
  (max p.1.1.rank p.2.1.1.rank, min p.1.1.rank p.2.1.1.rank, p.2.2)

/-- Well-founded termination relation induced by `relValMeasure`. -/
def RelValRel {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (p q : WSet A κ × WSet A κ × Fin 3) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (relValMeasure p) (relValMeasure q)

/-- Well-foundedness of `RelValRel`. -/
theorem relValRel_wf {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} :
    WellFounded (@RelValRel A κ) :=
  InvImage.wf relValMeasure
    (WellFounded.prod_lex (inferInstance : WellFoundedRelation Ordinal.{u}).wf
      (WellFounded.prod_lex (inferInstance : WellFoundedRelation Ordinal.{u}).wf
        (inferInstance : WellFoundedRelation (Fin 3)).wf))

/-- Strict decrease in `RelValRel` from `(α, β, 0)` (`memVal`) to `(u, α, 2)` (`eqVal`) for
`u : dom β`. -/
theorem relValRel_mem_to_eq {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {α β : WSet A κ} (u : dom β) :
    RelValRel (u.1, α, (2 : Fin 3)) (α, β, (0 : Fin 3)) := by
  have hu : u.1.1.rank < β.1.rank := rank_lt_of_mem_dom u.2
  dsimp [RelValRel, relValMeasure]
  rcases lt_or_ge α.1.rank β.1.rank with hlt | hle
  · refine Prod.Lex.left _ _ ?_
    rw [max_eq_right hlt.le, max_lt_iff]
    exact ⟨hu, hlt⟩
  · have hmax : max u.1.1.rank α.1.rank = max α.1.rank β.1.rank := by
      rw [max_eq_right (hu.le.trans hle), max_eq_left hle]
    rw [hmax]
    refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
    rw [min_eq_right hle]
    exact (min_le_left _ _).trans_lt hu

/-- Strict decrease in `RelValRel` from `(α, β, 1)` (`subsetVal`) to `(u, β, 0)` (`memVal`) for
`u : dom α`. -/
theorem relValRel_subset_to_mem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {α β : WSet A κ} (u : dom α) :
    RelValRel (u.1, β, (0 : Fin 3)) (α, β, (1 : Fin 3)) := by
  have hu : u.1.1.rank < α.1.rank := rank_lt_of_mem_dom u.2
  dsimp [RelValRel, relValMeasure]
  rcases lt_or_ge β.1.rank α.1.rank with hlt | hle
  · refine Prod.Lex.left _ _ ?_
    rw [max_eq_left hlt.le, max_lt_iff]
    exact ⟨hu, hlt⟩
  · have hmax : max u.1.1.rank β.1.rank = max α.1.rank β.1.rank := by
      rw [max_eq_right (hu.le.trans hle), max_eq_right hle]
    rw [hmax]
    refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
    rw [min_eq_left hle]
    exact (min_le_left _ _).trans_lt hu

/-- Strict decrease in `RelValRel` from `(α, β, 2)` (`eqVal`) to `(α, β, 1)` (`subsetVal`). -/
theorem relValRel_eq_to_subset_left {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (α β : WSet A κ) :
    RelValRel (α, β, (1 : Fin 3)) (α, β, (2 : Fin 3)) :=
  Prod.Lex.right _ (Prod.Lex.right _ (show (1 : Fin 3) < 2 by decide))

/-- Strict decrease in `RelValRel` from `(α, β, 2)` (`eqVal`) to `(β, α, 1)` (`subsetVal`). -/
theorem relValRel_eq_to_subset_right {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (α β : WSet A κ) :
    RelValRel (β, α, (1 : Fin 3)) (α, β, (2 : Fin 3)) := by
  dsimp [RelValRel, relValMeasure]
  rw [max_comm β.1.rank α.1.rank, min_comm β.1.rank α.1.rank]
  exact Prod.Lex.right _ (Prod.Lex.right _ (show (1 : Fin 3) < 2 by decide))

/-- Combined well-founded recursion implementing `memVal` (`tag = 0`), `subsetVal` (`tag = 1`),
and `eqVal` (`tag = 2`) simultaneously via `WellFounded.fix`. -/
noncomputable def relValAux (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    WSet A κ × WSet A κ × Fin 3 → A.carrier :=
  WellFounded.fix relValRel_wf fun p rec ↦
    match p with
    | (α, β, ⟨0, _⟩) =>
      A.iExists fun u : dom β ↦
        A.prod (val β u) (rec (u.1, α, ⟨2, by decide⟩) (relValRel_mem_to_eq u))
    | (α, β, ⟨1, _⟩) =>
      A.iForall fun u : dom α ↦
        A.imp (val α u) (rec (u.1, β, ⟨0, by decide⟩) (relValRel_subset_to_mem u))
    | (α, β, ⟨2, _⟩) =>
      A.prod (rec (α, β, ⟨1, by decide⟩) (relValRel_eq_to_subset_left α β))
        (rec (β, α, ⟨1, by decide⟩) (relValRel_eq_to_subset_right α β))

/-- Simultaneous rank-recursive implicative membership truth value
`α ∈_W β := ∃_{u ∈ ∂₀(β)} (β(u) × u =_W α)`. -/
noncomputable def memVal {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (α β : WSet A κ) : A.carrier :=
  relValAux A (α, β, ⟨0, by decide⟩)

/-- Simultaneous rank-recursive implicative inclusion truth value
`α ⊆_W β := ∀_{u ∈ ∂₀(α)} (α(u) → u ∈_W β)`. -/
noncomputable def subsetVal {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (α β : WSet A κ) : A.carrier :=
  relValAux A (α, β, ⟨1, by decide⟩)

/-- Simultaneous rank-recursive implicative equality truth value
`α =_W β := α ⊆_W β × β ⊆_W α`. -/
noncomputable def eqVal {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (α β : WSet A κ) : A.carrier :=
  relValAux A (α, β, ⟨2, by decide⟩)

/-- Exact unfolding equation for `memVal`. -/
theorem memVal_eq {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (α β : WSet A κ) :
    memVal α β = A.iExists (fun u : dom β ↦ A.prod (val β u) (eqVal u.1 α)) := by
  simp only [memVal, eqVal, relValAux]
  rw [WellFounded.fix_eq]

/-- Exact unfolding equation for `subsetVal`. -/
theorem subsetVal_eq {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (α β : WSet A κ) :
    subsetVal α β = A.iForall (fun u : dom α ↦ A.imp (val α u) (memVal u.1 β)) := by
  simp only [subsetVal, memVal, relValAux]
  rw [WellFounded.fix_eq]

/-- Exact unfolding equation for `eqVal`. -/
theorem eqVal_eq {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (α β : WSet A κ) :
    eqVal α β = A.prod (subsetVal α β) (subsetVal β α) := by
  simp only [eqVal, subsetVal, relValAux]
  rw [WellFounded.fix_eq]

/-- Membership into the empty $\mathbb{A}$-valued set reduces to `⨅ x : A, A.imp ⊤ x`. -/
@[simp]
theorem memVal_empty_right {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (α : WSet A κ) :
    memVal α (WSet.empty hκ) = ⨅ x : A, A.imp ⊤ x := by
  rw [memVal_eq, ImplicativeAlgebra.iExists_def]
  have hempty : IsEmpty (dom (WSet.empty hκ : WSet A κ)) := by
    rw [dom_empty]
    infer_instance
  refine iInf_congr fun x ↦ ?_
  rw [iInf_of_empty]

/-- Subset from the empty $\mathbb{A}$-valued set evaluates to `⊤`. -/
@[simp]
theorem subsetVal_empty_left {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (β : WSet A κ) :
    subsetVal (WSet.empty hκ) β = ⊤ := by
  rw [subsetVal_eq, ImplicativeAlgebra.iForall_def]
  have hempty : IsEmpty (dom (WSet.empty hκ : WSet A κ)) := by
    rw [dom_empty]
    infer_instance
  exact iInf_of_empty _

end RecursiveRelations

end Papers.arxiv_2301_11740
