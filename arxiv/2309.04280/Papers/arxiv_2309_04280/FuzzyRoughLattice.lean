module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Gégény, Sándor Radeleczki, "On the
   lattice of fuzzy rough sets", arXiv:2309.04280 (v1), https://arxiv.org/abs/2309.04280.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04280.MaximalClasses
public import Papers.arxiv_2309_04280.Characterization
public import Mathlib.Order.CompleteSublattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Lattice of Fuzzy Rough Sets (`arXiv:2309.04280v1`, §7, up to Remark 7.5)

Formalization of Section 7 (`\label{sec:latticefrs}`, lines 1365–1769) of Gégény and Radeleczki
(`arXiv:2309.04280v1`): poset ordering and self-duality on $\mathcal{FR}(U, \theta)$,
$L$-valued fuzzy rough sets $\mathcal{FR}(U, L)$ and $\mathcal{H}$, Remark 7.1, Proposition 7.2,
Corollary 7.3, Theorem 7.4(i)–(iii), and Remark 7.5.

## Main declarations

- `Papers.arxiv_2309_04280.boundedOrderFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.fuzzyRoughDualMap`,
  `Papers.arxiv_2309_04280.fuzzyRoughDualOrderIso`, `Papers.arxiv_2309_04280.coeLFuzzy`,
  `Papers.arxiv_2309_04280.finiteRangeLFuzzySets`, `Papers.arxiv_2309_04280.lFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.finiteRangeLFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.lFuzzyUpperApprox`, `Papers.arxiv_2309_04280.lFuzzyLowerApprox`,
  `Papers.arxiv_2309_04280.lFuzzyRoughSetOf`,
  `Papers.arxiv_2309_04280.lFuzzyRoughSetsTopOrderIso`,
  `Papers.arxiv_2309_04280.finiteRangeLFuzzyRoughSetsTopOrderIso`.
- `Papers.arxiv_2309_04280.fuzzyLowerApprox_iInf_of_conditionC_or_resid`,
  `Papers.arxiv_2309_04280.fuzzyUpperApprox_iSup_of_conditionC_or_resid`,
  `Papers.arxiv_2309_04280.lFuzzyLowerApprox_iInf`,
  `Papers.arxiv_2309_04280.lFuzzyUpperApprox_iSup`,
  `Papers.arxiv_2309_04280.lFuzzyUpperClosureOperator`,
  `Papers.arxiv_2309_04280.lFuzzyLowerDualClosureOperator`,
  `Papers.arxiv_2309_04280.upperFixCompleteSublattice`,
  `Papers.arxiv_2309_04280.lowerFixCompleteSublattice`,
  `Papers.arxiv_2309_04280.iInf_fuzzyUpperApprox_apply_of_isMaxUpperClass_singleton`,
  `Papers.arxiv_2309_04280.iInf_lFuzzyUpperApprox_apply_of_isMaxUpperClass_singleton`.
- `Papers.arxiv_2309_04280.exists_isGLB_lFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.exists_isGLB_finiteRangeLFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.lFuzzyRoughDualOrderIso`,
  `Papers.arxiv_2309_04280.finiteRangeLFuzzyRoughDualOrderIso`,
  `Papers.arxiv_2309_04280.latticeFiniteRangeLFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.completeLatticeLFuzzyRoughSets`,
  `Papers.arxiv_2309_04280.isGLB_lFuzzyRoughSets_of_componentwise_iInf`,
  `Papers.arxiv_2309_04280.isLUB_lFuzzyRoughSets_of_componentwise_iSup`,
  `Papers.arxiv_2309_04280.inf_eq_componentwise_of_mem`,
  `Papers.arxiv_2309_04280.sup_eq_componentwise_of_mem`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`): lines 1365–1769.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section PosetAndSelfDuality

variable {U : Type*}

/-- Componentwise partial order on $\mathcal{FR}(U, \theta)$ (eq. `(4)`, `rough.tex:1370–1376`). -/
lemma le_fuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I} {p q : fuzzyRoughSets T J θ} :
    p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2 := Prod.le_def

/-- Least element $(\mathbf{0}, \mathbf{0}) \in \mathcal{FR}(U, \theta)$ (`rough.tex:1379`). -/
theorem bot_mem_fuzzyRoughSets (T : TNorm) {J : I → I → I} (hb : HasLeftNeutrality J)
    {θ : U → U → I} (hθ : IsFuzzyReflexive θ) : (⊥, ⊥) ∈ fuzzyRoughSets T J θ :=
  mem_fuzzyRoughSets_iff.mpr ⟨⊥, by
    rw [fuzzyRoughSetOf_def, fuzzyLowerApprox_bot hb hθ, fuzzyUpperApprox_bot T θ]⟩

/-- Greatest element $(\mathbf{1}, \mathbf{1}) \in \mathcal{FR}(U, \theta)$ (`rough.tex:1379`). -/
theorem top_mem_fuzzyRoughSets (T : TNorm) {J : I → I → I} (hJ : IsFuzzyImplication J)
    {θ : U → U → I} (hθ : IsFuzzyReflexive θ) : (⊤, ⊤) ∈ fuzzyRoughSets T J θ :=
  mem_fuzzyRoughSets_iff.mpr ⟨⊤, by
    rw [fuzzyRoughSetOf_def, fuzzyLowerApprox_top_of_isFuzzyImplication hJ θ,
      fuzzyUpperApprox_top T hθ]⟩

/-- Bounded-poset structure on $\mathcal{FR}(U, \theta)$ (`rough.tex:1378–1379`). -/
@[instance_reducible]
noncomputable def boundedOrderFuzzyRoughSets (T : TNorm) {J : I → I → I}
    (hJ : IsFuzzyImplication J) (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) : BoundedOrder (fuzzyRoughSets T J θ) where
  top := ⟨(⊤, ⊤), top_mem_fuzzyRoughSets T hJ hθ⟩
  le_top _ := le_fuzzyRoughSets_iff.mpr ⟨le_top, le_top⟩
  bot := ⟨(⊥, ⊥), bot_mem_fuzzyRoughSets T hb hθ⟩
  bot_le _ := le_fuzzyRoughSets_iff.mpr ⟨bot_le, bot_le⟩

/-- Under `(D)`, $(n(F), n(G)) \in \mathcal{FR}(U, \theta)$ (`rough.tex:1380–1383`). -/
theorem neg_swap_mem_fuzzyRoughSets {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    {θ : U → U → I} {G F : U → I} (hp : (G, F) ∈ fuzzyRoughSets T J θ) :
    (fun x ↦ naturalNegation J (F x), fun x ↦ naturalNegation J (G x)) ∈
      fuzzyRoughSets T J θ := by
  rcases mem_fuzzyRoughSets_iff.mp hp with ⟨f, hf⟩; rw [fuzzyRoughSetOf_def] at hf
  rcases Prod.mk.inj hf with ⟨rfl, rfl⟩
  exact mem_fuzzyRoughSets_iff.mpr ⟨fun y ↦ naturalNegation J (f y), by
    rw [fuzzyRoughSetOf_def, ← hD.neg_fuzzyUpperApprox, ← hD.neg_fuzzyLowerApprox]⟩

/-- Involution $\Phi(G, F) = (n(F), n(G))$ on $\mathcal{FR}(U, \theta)$ (`rough.tex:1384–1389`). -/
noncomputable def fuzzyRoughDualMap {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    (θ : U → U → I) (p : fuzzyRoughSets T J θ) : fuzzyRoughSets T J θ :=
  ⟨(fun x ↦ naturalNegation J (p.1.2 x), fun x ↦ naturalNegation J (p.1.1 x)),
    neg_swap_mem_fuzzyRoughSets hD p.2⟩
@[simp, grind =] lemma coe_fuzzyRoughDualMap {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    (θ : U → U → I) (p : fuzzyRoughSets T J θ) :
    (fuzzyRoughDualMap hD θ p : (U → I) × (U → I)) =
      (fun x ↦ naturalNegation J (p.1.2 x), fun x ↦ naturalNegation J (p.1.1 x)) := by rfl

/-- $\Phi$ is an involution on $\mathcal{FR}(U, \theta)$ (`rough.tex:1387–1389`). -/
theorem involutive_fuzzyRoughDualMap {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    (θ : U → U → I) : Function.Involutive (fuzzyRoughDualMap hD θ) := fun p ↦
  Subtype.ext (Prod.ext (funext fun x ↦ hD.involutive_naturalNegation (p.1.1 x))
    (funext fun x ↦ hD.involutive_naturalNegation (p.1.2 x)))

/-- Dual order-isomorphism $\Phi : \mathcal{FR}(U, \theta) \simeq_o
\mathcal{FR}(U, \theta)^{\mathrm{op}}$ (`rough.tex:1389–1400`). -/
noncomputable def fuzzyRoughDualOrderIso {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    (θ : U → U → I) : fuzzyRoughSets T J θ ≃o (fuzzyRoughSets T J θ)ᵒᵈ where
  toFun p := OrderDual.toDual (fuzzyRoughDualMap hD θ p)
  invFun p := fuzzyRoughDualMap hD θ (OrderDual.ofDual p)
  left_inv := involutive_fuzzyRoughDualMap hD θ
  right_inv p := OrderDual.toDual_inj.mpr (involutive_fuzzyRoughDualMap hD θ (OrderDual.ofDual p))
  map_rel_iff' {p q} := by
    change fuzzyRoughDualMap hD θ q ≤ fuzzyRoughDualMap hD θ p ↔ p ≤ q
    have hanti : ∀ a b : I, naturalNegation J b ≤ naturalNegation J a ↔ a ≤ b := fun a b ↦
      ⟨fun h ↦ by simpa only [← naturalNegation_apply, hD.involutive_naturalNegation a,
        hD.involutive_naturalNegation b] using hD.isFuzzyImplication.anti_left 0 h,
       fun h ↦ by simpa only [naturalNegation_apply] using hD.isFuzzyImplication.anti_left 0 h⟩
    rw [le_fuzzyRoughSets_iff, le_fuzzyRoughSets_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ (hanti _ _).mp (h2 x), fun x ↦ (hanti _ _).mp (h1 x)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ (hanti _ _).mpr (h2 x), fun x ↦ (hanti _ _).mpr (h1 x)⟩⟩

@[simp] lemma ofDual_fuzzyRoughDualOrderIso_apply {T : TNorm} {J : I → I → I}
    (hD : IsConditionD T J) (θ : U → U → I) (p : fuzzyRoughSets T J θ) :
    OrderDual.ofDual (fuzzyRoughDualOrderIso hD θ p) = fuzzyRoughDualMap hD θ p := by rfl
@[simp] lemma fuzzyRoughDualOrderIso_symm_apply {T : TNorm} {J : I → I → I}
    (hD : IsConditionD T J) (θ : U → U → I) (p : (fuzzyRoughSets T J θ)ᵒᵈ) :
    (fuzzyRoughDualOrderIso hD θ).symm p = fuzzyRoughDualMap hD θ (OrderDual.ofDual p) := by rfl

end PosetAndSelfDuality

section LValuedFuzzySets

variable {U : Type*}

/-- Canonical inclusion $\mathcal{F}(U, L) \hookrightarrow \mathcal{F}(U)$
(`rough.tex:1405–1406`). -/
def coeLFuzzy {L : CompleteSublattice I} (f : U → L) : U → I := fun x ↦ (f x : I)
lemma coeLFuzzy_def {L : CompleteSublattice I} (f : U → L) :
    coeLFuzzy f = fun x ↦ (f x : I) := by rfl
@[simp, grind =] lemma coeLFuzzy_apply {L : CompleteSublattice I} (f : U → L) (x : U) :
    coeLFuzzy f x = (f x : I) := by rfl
/-- `coeLFuzzy` is injective. -/
theorem coeLFuzzy_injective {L : CompleteSublattice I} :
    Function.Injective (coeLFuzzy (U := U) (L := L)) :=
  fun _ _ h ↦ funext fun x ↦ Subtype.ext (congrFun h x)
@[simp] theorem coeLFuzzy_le_coeLFuzzy {L : CompleteSublattice I} {f g : U → L} :
    coeLFuzzy f ≤ coeLFuzzy g ↔ f ≤ g := ⟨fun h x ↦ h x, fun h x ↦ h x⟩
@[simp] lemma coeLFuzzy_bot {L : CompleteSublattice I} : coeLFuzzy (⊥ : U → L) = ⊥ := by rfl
@[simp] lemma coeLFuzzy_top {L : CompleteSublattice I} : coeLFuzzy (⊤ : U → L) = ⊤ := by rfl
/-- `coeLFuzzy` commutes with arbitrary indexed infima (`rough.tex:1463–1465`). -/
theorem coeLFuzzy_iInf {ι : Sort*} {L : CompleteSublattice I} (f : ι → U → L) :
    coeLFuzzy (⨅ i, f i) = ⨅ i, coeLFuzzy (f i) :=
  funext fun x ↦ by simp only [coeLFuzzy_apply, iInf_apply, CompleteSublattice.coe_iInf]
/-- `coeLFuzzy` commutes with arbitrary indexed suprema (`rough.tex:1463–1465`). -/
theorem coeLFuzzy_iSup {ι : Sort*} {L : CompleteSublattice I} (f : ι → U → L) :
    coeLFuzzy (⨆ i, f i) = ⨆ i, coeLFuzzy (f i) :=
  funext fun x ↦ by simp only [coeLFuzzy_apply, iSup_apply, CompleteSublattice.coe_iSup]
/-- `coeLFuzzy f` has finite range iff `f` has finite range. -/
@[simp] theorem finite_range_coeLFuzzy_iff {L : CompleteSublattice I} {f : U → L} :
    (Set.range (coeLFuzzy f)).Finite ↔ (Set.range f).Finite := by
  have hr : Set.range (coeLFuzzy f) = Subtype.val '' Set.range f := by
    ext v; exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hv⟩ ↦ ⟨x, hv⟩⟩
  rw [hr, Set.finite_image_iff Subtype.coe_injective.injOn]

/-- Sublattice $\mathcal{F}_{fr}(U, L)$ of finite-range $L$-valued fuzzy sets
(`rough.tex:1407–1413`). -/
def finiteRangeLFuzzySets (U : Type*) (L : CompleteSublattice I) : Sublattice (U → L) where
  carrier := {f : U → L | (Set.range f).Finite}
  supClosed' f₁ hf₁ f₂ hf₂ := ((hf₁.prod hf₂).image fun p : L × L ↦ p.1 ⊔ p.2).subset
    fun _ ⟨x, hx⟩ ↦ ⟨(f₁ x, f₂ x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, hx⟩
  infClosed' f₁ hf₁ f₂ hf₂ := ((hf₁.prod hf₂).image fun p : L × L ↦ p.1 ⊓ p.2).subset
    fun _ ⟨x, hx⟩ ↦ ⟨(f₁ x, f₂ x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, hx⟩
@[simp, grind =] lemma mem_finiteRangeLFuzzySets_iff {L : CompleteSublattice I} {f : U → L} :
    f ∈ finiteRangeLFuzzySets U L ↔ (Set.range f).Finite := by rfl
/-- Constant zero belongs to $\mathcal{F}_{fr}(U, L)$ (`rough.tex:1409`). -/
theorem bot_mem_finiteRangeLFuzzySets (U : Type*) (L : CompleteSublattice I) :
    (⊥ : U → L) ∈ finiteRangeLFuzzySets U L :=
  (Set.finite_singleton (⊥ : L)).subset fun _ ⟨_, hx⟩ ↦ hx.symm
/-- Constant one belongs to $\mathcal{F}_{fr}(U, L)$ (`rough.tex:1409`). -/
theorem top_mem_finiteRangeLFuzzySets (U : Type*) (L : CompleteSublattice I) :
    (⊤ : U → L) ∈ finiteRangeLFuzzySets U L :=
  (Set.finite_singleton (⊤ : L)).subset fun _ ⟨_, hx⟩ ↦ hx.symm
/-- Bounded-order structure on $\mathcal{F}_{fr}(U, L)$ (`rough.tex:1409–1413`). -/
@[instance_reducible]
noncomputable def boundedOrderFiniteRangeLFuzzySets (U : Type*) (L : CompleteSublattice I) :
    BoundedOrder (finiteRangeLFuzzySets U L) where
  top := ⟨⊤, top_mem_finiteRangeLFuzzySets U L⟩; le_top f := le_top (a := f.1)
  bot := ⟨⊥, bot_mem_finiteRangeLFuzzySets U L⟩; bot_le f := bot_le (a := f.1)
/-- Distributive-lattice structure on $\mathcal{F}_{fr}(U, L)$ (`rough.tex:1410–1413`). -/
@[instance_reducible]
noncomputable def distribLatticeFiniteRangeLFuzzySets (U : Type*) (L : CompleteSublattice I) :
    DistribLattice (finiteRangeLFuzzySets U L) where
  le_sup_inf f g h x := le_sup_inf (α := I) (x := (f.1 x : I)) (y := (g.1 x : I)) (z := (h.1 x : I))
/-- Closure of $\mathcal{F}_{fr}(U, L)$ under pointwise $N$ (`rough.tex:1414–1415`). -/
theorem mapsTo_neg_finiteRangeLFuzzySets {N : I → I} {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {f : U → L} (hf : f ∈ finiteRangeLFuzzySets U L) :
    (fun x ↦ (⟨N (f x), hNL (f x).2⟩ : L)) ∈ finiteRangeLFuzzySets U L :=
  (hf.image fun a : L ↦ (⟨N a, hNL a.2⟩ : L)).subset fun _ ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩

/-- Family $\mathcal{FR}(U, L)$ of all $L$-valued fuzzy rough sets (`rough.tex:1444, 1538`). -/
def lFuzzyRoughSets (T J : I → I → I) (θ : U → U → I) (L : CompleteSublattice I) :
    Set ((U → L) × (U → L)) :=
  {p | ∃ f : U → L, coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f) ∧
    coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f)}
@[simp, grind =] lemma mem_lFuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I}
    {L : CompleteSublattice I} {p : (U → L) × (U → L)} :
    p ∈ lFuzzyRoughSets T J θ L ↔ ∃ f : U → L, coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f) ∧
      coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f) := by rfl
lemma le_lFuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I} {L : CompleteSublattice I}
    {p q : lFuzzyRoughSets T J θ L} : p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2 := Prod.le_def

/-- Family $\mathcal{H} := \{(\underline{\theta}_J(f), \overline{\theta}_T(f)) \mid
f \in \mathcal{F}_{fr}(U, L)\}$ (`rough.tex:1429–1431`). -/
def finiteRangeLFuzzyRoughSets (T J : I → I → I) (θ : U → U → I) (L : CompleteSublattice I) :
    Set ((U → L) × (U → L)) :=
  {p | ∃ f : U → L, (Set.range f).Finite ∧ coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f) ∧
    coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f)}
@[simp, grind =] lemma mem_finiteRangeLFuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I}
    {L : CompleteSublattice I} {p : (U → L) × (U → L)} :
    p ∈ finiteRangeLFuzzyRoughSets T J θ L ↔ ∃ f : U → L, (Set.range f).Finite ∧
      coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f) ∧
        coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f) := by rfl
lemma le_finiteRangeLFuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I}
    {L : CompleteSublattice I} {p q : finiteRangeLFuzzyRoughSets T J θ L} :
    p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2 := Prod.le_def
/-- Every element of $\mathcal{H}$ belongs to $\mathcal{FR}(U, L)$. -/
theorem finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets (T J : I → I → I) (θ : U → U → I)
    (L : CompleteSublattice I) : finiteRangeLFuzzyRoughSets T J θ L ⊆ lFuzzyRoughSets T J θ L :=
  fun _ ⟨f, _, h1, h2⟩ ↦ ⟨f, h1, h2⟩
/-- Over finite-range $\theta$, both components of $(g, f) \in \mathcal{H}$ have finite ranges. -/
theorem finite_range_fst_snd_of_mem_finiteRangeLFuzzyRoughSets {T J : I → I → I}
    {θ : U → U → I} (hθfin : (Set.range (Function.uncurry θ)).Finite) {L : CompleteSublattice I}
    {p : (U → L) × (U → L)} (hp : p ∈ finiteRangeLFuzzyRoughSets T J θ L) :
    (Set.range p.1).Finite ∧ (Set.range p.2).Finite := by
  rcases mem_finiteRangeLFuzzyRoughSets_iff.mp hp with ⟨f, hf, h1, h2⟩
  have hfc := finite_range_coeLFuzzy_iff.mpr hf
  exact ⟨finite_range_coeLFuzzy_iff.mp (h1.symm ▸ finite_range_fuzzyLowerApprox J hθfin hfc),
    finite_range_coeLFuzzy_iff.mp (h2.symm ▸ finite_range_fuzzyUpperApprox T hθfin hfc)⟩

/-- $L$-valued upper approximation $\overline{\theta}_T(f) \in \mathcal{F}(U, L)$
(`rough.tex:1421–1427`). -/
noncomputable def lFuzzyUpperApprox {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (f : U → L) : U → L :=
  fun x ↦ ⟨fuzzyUpperApprox T θ (coeLFuzzy f) x, by
    rcases isConditionC_iff.mp hC with ⟨rfl, _, _⟩
    rw [fuzzyUpperApprox_eq_sSup]; refine L.sSupClosed ?_; rintro _ ⟨y, rfl⟩
    change TNorm.godel (θ x y) (coeLFuzzy f y) ∈ L; rw [TNorm.godel_apply]
    exact L.toSublattice.infClosed (hθL x y) (f y).2⟩
@[simp, grind =] theorem coeLFuzzy_lFuzzyUpperApprox {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    coeLFuzzy (lFuzzyUpperApprox hC hθL f) = fuzzyUpperApprox T θ (coeLFuzzy f) := by rfl
/-- Finite-range preservation for `lFuzzyUpperApprox` (`rough.tex:1426–1427`). -/
theorem lFuzzyUpperApprox_mem_finiteRangeLFuzzySets {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθfin : (Set.range (Function.uncurry θ)).Finite)
    {L : CompleteSublattice I} (hθL : ∀ x y, θ x y ∈ L) {f : U → L}
    (hf : f ∈ finiteRangeLFuzzySets U L) :
    lFuzzyUpperApprox hC hθL f ∈ finiteRangeLFuzzySets U L := by
  rw [mem_finiteRangeLFuzzySets_iff, ← finite_range_coeLFuzzy_iff, coeLFuzzy_lFuzzyUpperApprox]
  exact finite_range_fuzzyUpperApprox T hθfin (finite_range_coeLFuzzy_iff.mpr hf)

/-- $L$-valued lower approximation assuming pointwise $N(\theta(x, y)) \in L$
(`rough.tex:1422–1427`). -/
noncomputable def lFuzzyLowerApproxOfNegMem {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) : U → L :=
  fun x ↦ ⟨fuzzyLowerApprox J θ (coeLFuzzy f) x, by
    rcases isConditionC_iff.mp hC with ⟨_, _, rfl⟩
    rw [fuzzyLowerApprox_eq_sInf]; refine L.sInfClosed ?_; rintro _ ⟨y, rfl⟩
    change anImplication SNorm.godel N (θ x y) (coeLFuzzy f y) ∈ L
    rw [anImplication_apply, SNorm.godel_apply]; exact L.toSublattice.supClosed (hNθL x y) (f y).2⟩
@[simp, grind =] theorem coeLFuzzy_lFuzzyLowerApproxOfNegMem {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) :
    coeLFuzzy (lFuzzyLowerApproxOfNegMem hC hNθL f) = fuzzyLowerApprox J θ (coeLFuzzy f) := by rfl

/-- $L$-valued lower approximation $\underline{\theta}_J(f) \in \mathcal{F}(U, L)$
(`rough.tex:1417–1427`). -/
noncomputable def lFuzzyLowerApprox {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) : U → L :=
  lFuzzyLowerApproxOfNegMem hC (fun x y ↦ hNL (hθL x y)) f
@[simp, grind =] theorem coeLFuzzy_lFuzzyLowerApprox {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    coeLFuzzy (lFuzzyLowerApprox hC hNL hθL f) = fuzzyLowerApprox J θ (coeLFuzzy f) := by rfl
/-- Finite-range preservation for `lFuzzyLowerApprox` (`rough.tex:1426–1427`). -/
theorem lFuzzyLowerApprox_mem_finiteRangeLFuzzySets {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθfin : (Set.range (Function.uncurry θ)).Finite) (hθL : ∀ x y, θ x y ∈ L)
    {f : U → L} (hf : f ∈ finiteRangeLFuzzySets U L) :
    lFuzzyLowerApprox hC hNL hθL f ∈ finiteRangeLFuzzySets U L := by
  rw [mem_finiteRangeLFuzzySets_iff, ← finite_range_coeLFuzzy_iff, coeLFuzzy_lFuzzyLowerApprox]
  exact finite_range_fuzzyLowerApprox J hθfin (finite_range_coeLFuzzy_iff.mpr hf)

/-- $L$-valued fuzzy rough set under pointwise $\theta(x, y) \in L$ and $N(\theta(x, y)) \in L$. -/
noncomputable def lFuzzyRoughSetOfNegMem {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) : (U → L) × (U → L) :=
  (lFuzzyLowerApproxOfNegMem hC hNθL f, lFuzzyUpperApprox hC hθL f)
@[simp, grind =] theorem coeLFuzzy_lFuzzyRoughSetOfNegMem_fst {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) :
    coeLFuzzy (lFuzzyRoughSetOfNegMem hC hθL hNθL f).1 =
      fuzzyLowerApprox J θ (coeLFuzzy f) := by rfl
@[simp, grind =] theorem coeLFuzzy_lFuzzyRoughSetOfNegMem_snd {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) :
    coeLFuzzy (lFuzzyRoughSetOfNegMem hC hθL hNθL f).2 =
      fuzzyUpperApprox T θ (coeLFuzzy f) := by rfl
/-- `lFuzzyRoughSetOfNegMem` belongs to `lFuzzyRoughSets`. -/
theorem lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (hNθL : ∀ x y, N (θ x y) ∈ L) (f : U → L) :
    lFuzzyRoughSetOfNegMem hC hθL hNθL f ∈ lFuzzyRoughSets T J θ L := ⟨f, rfl, rfl⟩

/-- $L$-valued fuzzy rough set $(\underline{\theta}_J(f), \overline{\theta}_T(f))$
(`rough.tex:1426–1431`). -/
noncomputable def lFuzzyRoughSetOf {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) : (U → L) × (U → L) :=
  (lFuzzyLowerApprox hC hNL hθL f, lFuzzyUpperApprox hC hθL f)
@[simp, grind =] lemma lFuzzyRoughSetOf_fst {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    (lFuzzyRoughSetOf hC hNL hθL f).1 = lFuzzyLowerApprox hC hNL hθL f := by rfl
@[simp, grind =] lemma lFuzzyRoughSetOf_snd {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    (lFuzzyRoughSetOf hC hNL hθL f).2 = lFuzzyUpperApprox hC hθL f := by rfl
/-- `lFuzzyRoughSetOf` belongs to `lFuzzyRoughSets`. -/
theorem lFuzzyRoughSetOf_mem_lFuzzyRoughSets {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    lFuzzyRoughSetOf hC hNL hθL f ∈ lFuzzyRoughSets T J θ L := ⟨f, rfl, rfl⟩
/-- When `f` has finite range, `lFuzzyRoughSetOf` belongs to $\mathcal{H}$. -/
theorem lFuzzyRoughSetOf_mem_finiteRangeLFuzzyRoughSets {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) {f : U → L}
    (hf : (Set.range f).Finite) :
    lFuzzyRoughSetOf hC hNL hθL f ∈ finiteRangeLFuzzyRoughSets T J θ L := ⟨f, hf, rfl, rfl⟩

private lemma lFuzzyRoughSetOf_eq_of_approx {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) {f : U → L} {p : (U → L) × (U → L)}
    (h1 : coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f))
    (h2 : coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f)) : lFuzzyRoughSetOf hC hNL hθL f = p :=
  Prod.ext (coeLFuzzy_injective (by rw [lFuzzyRoughSetOf_fst, coeLFuzzy_lFuzzyLowerApprox, ← h1]))
    (coeLFuzzy_injective (by rw [lFuzzyRoughSetOf_snd, coeLFuzzy_lFuzzyUpperApprox, ← h2]))

/-- Membership characterization for `lFuzzyRoughSets` using `lFuzzyRoughSetOf`. -/
theorem mem_lFuzzyRoughSets_iff_exists_eq {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) {p : (U → L) × (U → L)} :
    p ∈ lFuzzyRoughSets T J θ L ↔ ∃ f : U → L, lFuzzyRoughSetOf hC hNL hθL f = p :=
  ⟨fun ⟨f, h1, h2⟩ ↦ ⟨f, lFuzzyRoughSetOf_eq_of_approx hC hNL hθL h1 h2⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ ⟨f, rfl, rfl⟩⟩

/-- Membership characterization for $\mathcal{H}$ using `lFuzzyRoughSetOf`
(`rough.tex:1429–1431`). -/
theorem mem_finiteRangeLFuzzyRoughSets_iff_exists_eq {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) {p : (U → L) × (U → L)} :
    p ∈ finiteRangeLFuzzyRoughSets T J θ L ↔
      ∃ f : U → L, (Set.range f).Finite ∧ lFuzzyRoughSetOf hC hNL hθL f = p :=
  ⟨fun ⟨f, hf, h1, h2⟩ ↦ ⟨f, hf, lFuzzyRoughSetOf_eq_of_approx hC hNL hθL h1 h2⟩,
    fun ⟨f, hf, hfp⟩ ↦ hfp ▸ ⟨f, hf, rfl, rfl⟩⟩

/-- Motivation `1)` (`rough.tex:1437–1440`): for finite $U$,
$\mathcal{F}_{fr}(U, L) = \mathcal{F}(U, L)$. -/
theorem finiteRangeLFuzzySets_eq_top_of_finite_left [Finite U] (L : CompleteSublattice I) :
    finiteRangeLFuzzySets U L = ⊤ :=
  SetLike.coe_injective (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.finite_range _)
/-- Motivation `1)` (`rough.tex:1437–1440`): for finite $U$, $\mathcal{H} = \mathcal{FR}(U, L)$. -/
theorem finiteRangeLFuzzyRoughSets_eq_lFuzzyRoughSets_of_finite_left [Finite U]
    (T J : I → I → I) (θ : U → U → I) (L : CompleteSublattice I) :
    finiteRangeLFuzzyRoughSets T J θ L = lFuzzyRoughSets T J θ L :=
  Set.ext fun _ ↦ ⟨fun hp ↦ finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets T J θ L hp,
    fun ⟨f, h1, h2⟩ ↦ ⟨f, Set.finite_range f, h1, h2⟩⟩

/-- Canonical order-isomorphism $\mathcal{FR}(U, [0, 1]) \simeq_o \mathcal{FR}(U, \theta)$
(`rough.tex:1408, 1438–1440`). -/
noncomputable def lFuzzyRoughSetsTopOrderIso (T J : I → I → I) (θ : U → U → I) :
    lFuzzyRoughSets T J θ (⊤ : CompleteSublattice I) ≃o fuzzyRoughSets T J θ where
  toFun p := ⟨(coeLFuzzy p.1.1, coeLFuzzy p.1.2), by
    rcases mem_lFuzzyRoughSets_iff.mp p.2 with ⟨f, h1, h2⟩
    exact mem_fuzzyRoughSets_iff.mpr ⟨coeLFuzzy f, by rw [fuzzyRoughSetOf_def, ← h1, ← h2]⟩⟩
  invFun q := ⟨(fun x ↦ ⟨q.1.1 x, trivial⟩, fun x ↦ ⟨q.1.2 x, trivial⟩), by
    rcases mem_fuzzyRoughSets_iff.mp q.2 with ⟨f, hf⟩; rw [fuzzyRoughSetOf_def] at hf
    rcases Prod.mk.inj hf with ⟨h1, h2⟩; exact ⟨fun x ↦ ⟨f x, trivial⟩, h1.symm, h2.symm⟩⟩
  left_inv p := by ext x <;> rfl
  right_inv q := by ext x <;> rfl
  map_rel_iff' := Iff.rfl

/-- Motivation `1)` (`rough.tex:1437–1440`): for finite $U$ and $L = \top$,
$(\mathcal{H}, \le) \simeq_o (\mathcal{FR}(U, \theta), \le)$. -/
noncomputable def finiteRangeLFuzzyRoughSetsTopOrderIso [Finite U] (T J : I → I → I)
    (θ : U → U → I) :
    finiteRangeLFuzzyRoughSets T J θ (⊤ : CompleteSublattice I) ≃o fuzzyRoughSets T J θ :=
  (Set.orderIsoOfEq _ _
    (finiteRangeLFuzzyRoughSets_eq_lFuzzyRoughSets_of_finite_left T J θ ⊤)).trans
    (lFuzzyRoughSetsTopOrderIso T J θ)

/-- Motivation `2)` (`rough.tex:1442–1444`): for finite $L$,
$\mathcal{F}_{fr}(U, L) = \mathcal{F}(U, L)$. -/
theorem finiteRangeLFuzzySets_eq_top_of_finite_right (U : Type*) (L : CompleteSublattice I)
    [Finite L] : finiteRangeLFuzzySets U L = ⊤ :=
  SetLike.coe_injective (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.toFinite _)
/-- Motivation `2)` (`rough.tex:1442–1444`): for finite $L$, $\mathcal{H} = \mathcal{FR}(U, L)$. -/
theorem finiteRangeLFuzzyRoughSets_eq_lFuzzyRoughSets_of_finite_right (T J : I → I → I)
    (θ : U → U → I) (L : CompleteSublattice I) [Finite L] :
    finiteRangeLFuzzyRoughSets T J θ L = lFuzzyRoughSets T J θ L :=
  Set.ext fun _ ↦ ⟨fun hp ↦ finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets T J θ L hp,
    fun ⟨f, h1, h2⟩ ↦ ⟨f, Set.toFinite (Set.range f), h1, h2⟩⟩

end LValuedFuzzySets

section Remark71AndProp72AndCor73

variable {U : Type*}

/-- Remark 7.1(a), lower approximation (`\label{rem:complete}`, `rough.tex:1452–1460`). -/
theorem fuzzyLowerApprox_iInf_of_conditionC_or_resid {ι : Sort*} {T : TNorm} {J : I → I → I}
    (h : (∃ N : FuzzyNegation, IsConditionC T J N) ∨ (T.IsLeftContinuous ∧ J = T.resid))
    (θ : U → U → I) (f : ι → U → I) :
    fuzzyLowerApprox J θ (⨅ i, f i) = ⨅ i, fuzzyLowerApprox J θ (f i) :=
  (h.elim (fun ⟨_, hC⟩ ↦ hC.isConditionID) fun ⟨hT, hJ⟩ ↦
    isConditionID_iff.mpr ⟨hT, Or.inl hJ⟩).fuzzyLowerApprox_iInf θ f
/-- Remark 7.1(a), upper approximation (`\label{rem:complete}`, `rough.tex:1452–1460`). -/
theorem fuzzyUpperApprox_iSup_of_conditionC_or_resid {ι : Sort*} {T : TNorm} {J : I → I → I}
    (h : (∃ N : FuzzyNegation, IsConditionC T J N) ∨ (T.IsLeftContinuous ∧ J = T.resid))
    (θ : U → U → I) (f : ι → U → I) :
    fuzzyUpperApprox T θ (⨆ i, f i) = ⨆ i, fuzzyUpperApprox T θ (f i) :=
  fuzzyUpperApprox_iSup
    (h.elim (fun ⟨_, hC⟩ ↦ hC.isConditionID.isLeftContinuous) fun ⟨hT, _⟩ ↦ hT) θ f
/-- Remark 7.1(b) for `lFuzzyLowerApproxOfNegMem`. -/
theorem lFuzzyLowerApproxOfNegMem_iInf {ι : Sort*} {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hNθL : ∀ x y, N (θ x y) ∈ L) (f : ι → U → L) :
    lFuzzyLowerApproxOfNegMem hC hNθL (⨅ i, f i) =
      ⨅ i, lFuzzyLowerApproxOfNegMem hC hNθL (f i) := coeLFuzzy_injective <| by
  rw [coeLFuzzy_lFuzzyLowerApproxOfNegMem, coeLFuzzy_iInf, coeLFuzzy_iInf,
    hC.isConditionID.fuzzyLowerApprox_iInf]; rfl
/-- Remark 7.1(b), lower approximation (`\label{rem:complete}`, `rough.tex:1462–1467`). -/
theorem lFuzzyLowerApprox_iInf {ι : Sort*} {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθL : ∀ x y, θ x y ∈ L) (f : ι → U → L) :
    lFuzzyLowerApprox hC hNL hθL (⨅ i, f i) = ⨅ i, lFuzzyLowerApprox hC hNL hθL (f i) :=
  lFuzzyLowerApproxOfNegMem_iInf hC (fun x y ↦ hNL (hθL x y)) f
/-- Remark 7.1(b), upper approximation (`\label{rem:complete}`, `rough.tex:1462–1467`). -/
theorem lFuzzyUpperApprox_iSup {ι : Sort*} {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (f : ι → U → L) :
    lFuzzyUpperApprox hC hθL (⨆ i, f i) =
      ⨆ i, lFuzzyUpperApprox hC hθL (f i) := coeLFuzzy_injective <| by
  rw [coeLFuzzy_lFuzzyUpperApprox, coeLFuzzy_iSup, coeLFuzzy_iSup,
    hC.isConditionID.fuzzyUpperApprox_iSup]; rfl

/-- Remark 7.1(c), closure operator (`\label{rem:complete}`, `rough.tex:1468–1472`). -/
noncomputable def lFuzzyUpperClosureOperator {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) : ClosureOperator (U → L) :=
  ClosureOperator.mk' (lFuzzyUpperApprox hC hθL)
    (fun _ _ hfg ↦ coeLFuzzy_le_coeLFuzzy.mp
      (fuzzyUpperApprox_mono T.mono_right θ (coeLFuzzy_le_coeLFuzzy.mpr hfg)))
    (fun f ↦ coeLFuzzy_le_coeLFuzzy.mp
      (self_le_fuzzyUpperApprox T (isTSimilarity_iff.mp (hθ.isTSimilarity T)).1 (coeLFuzzy f)))
    (fun f ↦ coeLFuzzy_le_coeLFuzzy.mp
      (hC.isConditionID.fuzzyUpperApprox_idem (hθ.isTQuasiorder T) (coeLFuzzy f)).le)
@[simp] lemma lFuzzyUpperClosureOperator_apply {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {L : CompleteSublattice I}
    (hθL : ∀ x y, θ x y ∈ L) (f : U → L) :
    lFuzzyUpperClosureOperator hC hθ hθL f = lFuzzyUpperApprox hC hθL f := by rfl

/-- Remark 7.1(c), interior operator (`\label{rem:complete}`, `rough.tex:1468–1472`). -/
noncomputable def lFuzzyLowerDualClosureOperator {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L) :
    ClosureOperator (U → L)ᵒᵈ :=
  ClosureOperator.mk' (fun f ↦ OrderDual.toDual (lFuzzyLowerApprox hC hNL hθL (OrderDual.ofDual f)))
    (fun _ _ hfg ↦ coeLFuzzy_le_coeLFuzzy.mp (fuzzyLowerApprox_mono
      hC.isConditionID.isFuzzyImplication.monotone_right θ (coeLFuzzy_le_coeLFuzzy.mpr hfg)))
    (fun f ↦ coeLFuzzy_le_coeLFuzzy.mp (fuzzyLowerApprox_le_self hC.isConditionID.hasLeftNeutrality
      (isTSimilarity_iff.mp (hθ.isTSimilarity T)).1 (coeLFuzzy (OrderDual.ofDual f))))
    (fun f ↦ coeLFuzzy_le_coeLFuzzy.mp (hC.isConditionID.fuzzyLowerApprox_idem (hθ.isTQuasiorder T)
      (coeLFuzzy (OrderDual.ofDual f))).ge)
@[simp] lemma ofDual_lFuzzyLowerDualClosureOperator_apply {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (f : U → L) : OrderDual.ofDual
      (lFuzzyLowerDualClosureOperator hC hNL hθ hθL (OrderDual.toDual f)) =
        lFuzzyLowerApprox hC hNL hθL f := by rfl

/-- Proposition 7.2, upper fixed points (`\label{prop:completesubl}`, `rough.tex:1480–1501`). -/
noncomputable def upperFixCompleteSublattice {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (L : CompleteSublattice I) {θ : U → U → I} (hθ : IsTSimilarity T θ) :
    CompleteSublattice (U → L) :=
  CompleteSublattice.mk' {f : U → L | coeLFuzzy f ∈ upperFix T θ}
    (fun _ hS ↦ by
      rw [Set.mem_ofPred, mem_upperFix_iff, sSup_eq_iSup', coeLFuzzy_iSup,
        hID.fuzzyUpperApprox_iSup]
      exact iSup_congr fun f ↦ mem_upperFix_iff.mp (hS f.2))
    (fun S hS ↦ by
      rw [Set.mem_ofPred, mem_upperFix_iff]
      refine le_antisymm ?_
        (self_le_fuzzyUpperApprox T (isTSimilarity_iff.mp hθ).1 (coeLFuzzy (sInf S)))
      rw [sInf_eq_iInf', coeLFuzzy_iInf]
      exact le_iInf fun f ↦ (fuzzyUpperApprox_mono T.mono_right θ (iInf_le _ f)).trans_eq
        (mem_upperFix_iff.mp (hS f.2)))
@[simp, grind =] lemma mem_upperFixCompleteSublattice_iff {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {L : CompleteSublattice I} {θ : U → U → I}
    {hθ : IsTSimilarity T θ} {f : U → L} :
    f ∈ upperFixCompleteSublattice hID L hθ ↔ coeLFuzzy f ∈ upperFix T θ := by rfl

/-- Proposition 7.2, lower fixed points (`\label{prop:completesubl}`, `rough.tex:1480–1503`). -/
noncomputable def lowerFixCompleteSublattice {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (L : CompleteSublattice I) {θ : U → U → I} (hθ : IsTSimilarity T θ) :
    CompleteSublattice (U → L) :=
  CompleteSublattice.mk' {f : U → L | coeLFuzzy f ∈ lowerFix J θ}
    (fun S hS ↦ by
      rw [Set.mem_ofPred, mem_lowerFix_iff]
      refine le_antisymm (fuzzyLowerApprox_le_self hID.hasLeftNeutrality
        (isTSimilarity_iff.mp hθ).1 (coeLFuzzy (sSup S))) ?_
      rw [sSup_eq_iSup', coeLFuzzy_iSup]
      exact iSup_le fun f ↦ (mem_lowerFix_iff.mp (hS f.2)).symm.trans_le
        (fuzzyLowerApprox_mono hID.isFuzzyImplication.monotone_right θ
          (le_iSup (fun g : S ↦ coeLFuzzy g.1) f)))
    (fun _ hS ↦ by
      rw [Set.mem_ofPred, mem_lowerFix_iff, sInf_eq_iInf', coeLFuzzy_iInf,
        hID.fuzzyLowerApprox_iInf]
      exact iInf_congr fun f ↦ mem_lowerFix_iff.mp (hS f.2))
@[simp, grind =] lemma mem_lowerFixCompleteSublattice_iff {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {L : CompleteSublattice I} {θ : U → U → I}
    {hθ : IsTSimilarity T θ} {f : U → L} :
    f ∈ lowerFixCompleteSublattice hID L hθ ↔ coeLFuzzy f ∈ lowerFix J θ := by rfl

/-- Indexed infima of upper fixed points in $\mathcal{F}(U, L)$ remain upper fixed points. -/
theorem iInf_mem_upperFixCompleteSublattice {ι : Sort*} {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (L : CompleteSublattice I) {θ : U → U → I}
    (hθ : IsTSimilarity T θ) {g : ι → U → L}
    (hg : ∀ i, g i ∈ upperFixCompleteSublattice hID L hθ) :
    (⨅ i, g i) ∈ upperFixCompleteSublattice hID L hθ := by
  rw [iInf]
  exact (upperFixCompleteSublattice hID L hθ).sInfClosed (by rintro _ ⟨i, rfl⟩; exact hg i)

/-- Corollary 7.3 on $\mathcal{F}(U)$ (`\label{cor:fafia}`, `rough.tex:1505–1527`). -/
theorem iInf_fuzzyUpperApprox_apply_of_isMaxUpperClass_singleton {ι : Sort*} {T : TNorm}
    {J : I → I → I} {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I}
    (hθ : IsSimilarity θ) (hθfin : (Set.range (Function.uncurry θ)).Finite) {f : ι → U → I}
    {F : U → I} (hF : F = ⨅ i, fuzzyUpperApprox T θ (f i)) {a : U}
    (hmax : IsMaxUpperClass T θ F {a}) : F a = ⨅ i, f i a := by
  have hID := hC.isConditionID; have hθT := hθ.isTSimilarity T
  let gTop : ι → U → (⊤ : CompleteSublattice I) := fun i x ↦ ⟨fuzzyUpperApprox T θ (f i) x, trivial⟩
  have hFixTop := mem_upperFix_iff.mp ((mem_upperFixCompleteSublattice_iff hID).mp
    (iInf_mem_upperFixCompleteSublattice hID ⊤ hθT (g := gTop) fun i ↦
      (mem_upperFixCompleteSublattice_iff hID).mpr
        (mem_upperFix_iff.mpr (hID.fuzzyUpperApprox_idem hθT.isTQuasiorder (f i)))))
  have hcoe : coeLFuzzy (⨅ i, gTop i) = F := by rw [coeLFuzzy_iInf, hF]; rfl
  rw [hF, iInf_apply]
  exact iInf_congr fun i ↦ fuzzyUpperApprox_apply_eq_of_isMaxUpperClass_singleton_of_fix hC hθ
    hθfin (hcoe ▸ hFixTop) hmax (hF.trans_le (iInf_le (fun j ↦ fuzzyUpperApprox T θ (f j)) i) a)

/-- Corollary 7.3 on $\mathcal{F}(U, L)$ (`\label{cor:fafia}`, `rough.tex:1505–1527`). -/
theorem iInf_lFuzzyUpperApprox_apply_of_isMaxUpperClass_singleton {ι : Sort*} {T : TNorm}
    {J : I → I → I} {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I}
    (hθ : IsSimilarity θ) {L : CompleteSublattice I} (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f : ι → U → L} {F : U → L}
    (hF : F = ⨅ i, lFuzzyUpperApprox hC hθL (f i)) {a : U}
    (hmax : IsMaxUpperClass T θ (coeLFuzzy F) {a}) : F a = ⨅ i, f i a := by
  apply Subtype.ext; rw [CompleteSublattice.coe_iInf]
  exact iInf_fuzzyUpperApprox_apply_of_isMaxUpperClass_singleton hC hθ hθfin
    (by rw [hF, coeLFuzzy_iInf]; rfl) hmax

end Remark71AndProp72AndCor73

section Theorem74AndRemark75

variable {U : Type*}

private def IsLatType1 (F G : U → I) (ℰ : Set U) (q : U) : Prop := q ∈ ℰ ∧ G q = F q
private def IsLatType2 (T : I → I → I) (θ : U → U → I) (F : U → I) (ℰ : Set U) (s : U) : Prop :=
  s ∈ ℰ ∧ {s} ∉ upperClasses T θ F
private def IsLatType3 (T : I → I → I) (θ : U → U → I) (F : U → I) (ℰ : Set U) (r : U) : Prop :=
  r ∈ ℰ ∧ ¬ IsMaxUpperClass T θ F {r}

private lemma exists_latType3 {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v)
    {ℰ : Set U} (hℰ : IsMaxLowerClass J θ G ℰ) (hno1 : ¬ ∃ q, IsLatType1 F G ℰ q) :
    ∃ r, IsLatType3 T θ F ℰ r := by
  by_contra hno3
  rcases hcond1 ℰ hℰ (fun x hx ↦ by by_contra hnot; exact hno3 ⟨x, hx, hnot⟩) with ⟨v, hv, hGF⟩
  exact hno1 ⟨v, hv, hGF⟩

private noncomputable def latSelect {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v) (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) : U := by
  classical
  exact if h1 : ∃ q, IsLatType1 F G ℰ.1 q then h1.choose
    else if h2 : ∃ s, IsLatType2 T θ F ℰ.1 s then h2.choose
    else (exists_latType3 hcond1 ℰ.2 h1).choose

private lemma latSelect_mem {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v) (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) :
    latSelect hcond1 ℰ ∈ ℰ.1 := by
  classical
  dsimp only [latSelect]; split_ifs with h1 h2
  · exact h1.choose_spec.1
  · exact h2.choose_spec.1
  · exact (exists_latType3 hcond1 ℰ.2 h1).choose_spec.1

private lemma not_isMaxUpperClass_singleton_latSelect {T J : I → I → I} {θ : U → U → I}
    {F G : U → I} (hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v) (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ})
    (hne : G (latSelect hcond1 ℰ) ≠ F (latSelect hcond1 ℰ)) :
    ¬ IsMaxUpperClass T θ F {latSelect hcond1 ℰ} := by
  classical
  dsimp only [latSelect] at hne ⊢; split_ifs at hne ⊢ with h1 h2
  · exact absurd h1.choose_spec.2 hne
  · exact fun hmax ↦ h2.choose_spec.2 (isMaxUpperClass_iff.mp hmax).1
  · exact (exists_latType3 hcond1 ℰ.2 h1).choose_spec.2

private lemma mem_range_latSelect_iff_of_mem {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {F G : U → I}
    (hG : fuzzyLowerApprox J θ G = G)
    (hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v)
    (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) {x : U} (hx : x ∈ ℰ.1) :
    x ∈ Set.range (latSelect hcond1) ↔ x = latSelect hcond1 ℰ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨ℰ, rfl⟩⟩; rintro ⟨ℰ', rfl⟩
  have hpG := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  exact congrArg (latSelect hcond1) (Subtype.ext (lowerClasses_eq_of_inter_nonempty hpG
    (isMaxLowerClass_iff.mp ℰ'.2).1 (isMaxLowerClass_iff.mp ℰ.2).1
    ⟨latSelect hcond1 ℰ', latSelect_mem hcond1 ℰ', hx⟩))

private lemma exists_ne_of_ne_singleton {S : Set U} {b : U} (hb : b ∈ S) (hne : S ≠ {b}) :
    ∃ c ∈ S, c ≠ b := by
  by_contra hno; apply hne; ext z
  exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (Classical.not_not.mp fun hzb ↦ hno ⟨z, hz, hzb⟩),
    fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hb⟩

/-- Core form of Theorem 7.4(i) (`\label{thm:lattice}`, `rough.tex:1534–1700`) under pointwise
$\theta(x, y) \in L$ and $N(\theta(x, y)) \in L$. -/
theorem exists_isGLB_lFuzzyRoughSets_of_neg_rel_mem {ι : Sort*} {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {L : CompleteSublattice I} (hθL : ∀ x y, θ x y ∈ L) (hNθL : ∀ x y, N (θ x y) ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f : ι → U → L}
    (hf_inf : (Set.range (⨅ i, f i)).Finite)
    (hF_inf : (Set.range (⨅ i, lFuzzyUpperApprox hC hθL (f i))).Finite) :
    ∃ f₀ : U → L, (Set.range f₀).Finite ∧
      (Set.range (lFuzzyLowerApproxOfNegMem hC hNθL f₀)).Finite ∧
      (Set.range (lFuzzyUpperApprox hC hθL f₀)).Finite ∧
      IsGLB (Set.range fun i ↦ (⟨lFuzzyRoughSetOfNegMem hC hθL hNθL (f i),
          lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets hC hθL hNθL (f i)⟩ : lFuzzyRoughSets T J θ L))
        ⟨lFuzzyRoughSetOfNegMem hC hθL hNθL f₀,
          lFuzzyRoughSetOfNegMem_mem_lFuzzyRoughSets hC hθL hNθL f₀⟩ := by
  classical
  have hID := hC.isConditionID; have hθT := hθ.isTSimilarity T
  have hrefl : IsFuzzyReflexive θ := (isTSimilarity_iff.mp hθT).1
  let G_L := lFuzzyLowerApproxOfNegMem hC hNθL (⨅ i, f i)
  let F_L := ⨅ i, lFuzzyUpperApprox hC hθL (f i)
  let G := coeLFuzzy G_L; let F := coeLFuzzy F_L
  let fI : ι → U → I := fun i ↦ coeLFuzzy (f i)
  have hfI_inf_fin : (Set.range (⨅ i, fI i)).Finite :=
    coeLFuzzy_iInf f ▸ finite_range_coeLFuzzy_iff.mpr hf_inf
  have hG_eq : G = fuzzyLowerApprox J θ (⨅ i, fI i) := by rw [← coeLFuzzy_iInf f]; rfl
  have hG_iInf : G = ⨅ i, fuzzyLowerApprox J θ (fI i) :=
    hG_eq.trans (hID.fuzzyLowerApprox_iInf θ fI)
  have hF_eq : F = ⨅ i, fuzzyUpperApprox T θ (fI i) := coeLFuzzy_iInf _
  have hG_fix : fuzzyLowerApprox J θ G = G := hG_eq ▸ hID.fuzzyLowerApprox_idem hθT.isTQuasiorder _
  have hF_fix : fuzzyUpperApprox T θ F = F := mem_upperFix_iff.mp
    ((mem_upperFixCompleteSublattice_iff hID).mp (iInf_mem_upperFixCompleteSublattice hID L hθT
      fun i ↦ (mem_upperFixCompleteSublattice_iff hID).mpr
        (mem_upperFix_iff.mpr (hID.fuzzyUpperApprox_idem hθT.isTQuasiorder (fI i)))))
  have hG_fin : (Set.range G).Finite := hG_eq ▸ finite_range_fuzzyLowerApprox J hθfin hfI_inf_fin
  have hGF : G ≤ F := by
    rw [hG_iInf, hF_eq]
    exact iInf_mono fun i ↦ fuzzyLowerApprox_le_fuzzyUpperApprox T hID.hasLeftNeutrality hrefl _
  have hcond1 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ x ∈ ℰ, IsMaxUpperClass T θ F {x}) →
      ∃ v ∈ ℰ, G v = F v := fun ℰ hℰ hall ↦ by
    have hpG := isPreorder_lowerQuasiorder hID hθT.isTQuasiorder hG_eq
    have hℰmem := (isMaxLowerClass_iff.mp hℰ).1
    rcases lowerClass_nonempty_of_mem hpG hℰmem with ⟨y₀, hy₀⟩
    rcases (isLeast_image_of_isMaxLowerClass hID hθT hθfin hfI_inf_fin hG_eq hℰ hy₀).1 with
      ⟨v, hv, hfv⟩
    have hFv : F v = (⨅ i, fI i) v := by
      rw [iInf_apply]
      exact iInf_fuzzyUpperApprox_apply_of_isMaxUpperClass_singleton hC hθ hθfin hF_eq (hall v hv)
    exact ⟨v, hv, (lowerClass_eq_and_neg_rel_le hID hθT hG_eq hℰmem hy₀ hv).1.symm.trans
      (hfv.symm.trans hFv.symm)⟩
  let sel := latSelect hcond1; let B : Set U := Set.range sel
  let f₀ : U → L := fun x ↦ if x ∈ B then G_L x else F_L x
  have hf₀_fin : (Set.range f₀).Finite :=
    ((finite_range_coeLFuzzy_iff.mp hG_fin).union hF_inf).subset (by
      rintro _ ⟨x, rfl⟩; dsimp only [f₀]; split_ifs; exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩])
  have hG_le_f₀ : G ≤ coeLFuzzy f₀ := fun x ↦ by
    dsimp only [coeLFuzzy, f₀]; split_ifs; exacts [le_rfl, hGF x]
  have hf₀_le_F : coeLFuzzy f₀ ≤ F := fun x ↦ by
    dsimp only [coeLFuzzy, f₀]; split_ifs; exacts [hGF x, le_rfl]
  have hf₀_low : fuzzyLowerApprox J θ (coeLFuzzy f₀) = G := by
    refine fuzzyLowerApprox_eq_of_forall_maxLowerClass_of_fix hID hθT hG_fix hG_fin hG_le_f₀
      fun ℰ hℰ ↦ ⟨sel ⟨ℰ, hℰ⟩, latSelect_mem hcond1 ⟨ℰ, hℰ⟩, ?_⟩
    have hmemB : sel ⟨ℰ, hℰ⟩ ∈ B := ⟨⟨ℰ, hℰ⟩, rfl⟩
    dsimp only [coeLFuzzy, f₀]; split_ifs; rfl
  have hf₀_c_fin := finite_range_coeLFuzzy_iff.mpr hf₀_fin
  refine ⟨f₀, hf₀_fin,
    finite_range_coeLFuzzy_iff.mp (finite_range_fuzzyLowerApprox J hθfin hf₀_c_fin),
    finite_range_coeLFuzzy_iff.mp (finite_range_fuzzyUpperApprox T hθfin hf₀_c_fin), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine le_lFuzzyRoughSets_iff.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_, coeLFuzzy_le_coeLFuzzy.mp ?_⟩
    · rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, coeLFuzzy_lFuzzyRoughSetOfNegMem_fst,
        hf₀_low, hG_iInf]; exact iInf_le (fun j ↦ fuzzyLowerApprox J θ (fI j)) i
    · rw [coeLFuzzy_lFuzzyRoughSetOfNegMem_snd, coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
      exact ((fuzzyUpperApprox_mono T.mono_right θ hf₀_le_F).trans_eq hF_fix).trans
        (hF_eq.trans_le (iInf_le (fun j ↦ fuzzyUpperApprox T θ (fI j)) i))
  · intro q hq_lb
    rcases mem_lFuzzyRoughSets_iff.mp q.2 with ⟨h_L, hh1, hh2⟩; let h := coeLFuzzy h_L
    have hh_low_le : fuzzyLowerApprox J θ h ≤ G := by
      rw [hG_iInf]; exact le_iInf fun i ↦ hh1 ▸ (coeLFuzzy_le_coeLFuzzy.mpr
        (le_lFuzzyRoughSets_iff.mp (hq_lb ⟨i, rfl⟩)).1).trans_eq
        (coeLFuzzy_lFuzzyRoughSetOfNegMem_fst hC hθL hNθL (f i))
    have hh_up_le : fuzzyUpperApprox T θ h ≤ F := by
      rw [hF_eq]; exact le_iInf fun i ↦ hh2 ▸ (coeLFuzzy_le_coeLFuzzy.mpr
        (le_lFuzzyRoughSets_iff.mp (hq_lb ⟨i, rfl⟩)).2).trans_eq
        (coeLFuzzy_lFuzzyRoughSetOfNegMem_snd hC hθL hNθL (f i))
    refine le_lFuzzyRoughSets_iff.mpr ⟨coeLFuzzy_le_coeLFuzzy.mp ?_, coeLFuzzy_le_coeLFuzzy.mp ?_⟩
    · rw [hh1, coeLFuzzy_lFuzzyRoughSetOfNegMem_fst, hf₀_low]; exact hh_low_le
    · rw [hh2, coeLFuzzy_lFuzzyRoughSetOfNegMem_snd]
      suffices h_pt : h ≤ fuzzyUpperApprox T θ (coeLFuzzy f₀) from
        (fuzzyUpperApprox_mono T.mono_right θ h_pt).trans_eq
          (hID.fuzzyUpperApprox_idem hθT.isTQuasiorder (coeLFuzzy f₀))
      intro x; have hhx := self_le_fuzzyUpperApprox T hrefl h x
      have hf₀x := self_le_fuzzyUpperApprox T hrefl (coeLFuzzy f₀) x
      by_cases hxB : x ∈ B
      · by_cases hGFx : G x = F x
        · have hf₀_eq_F : coeLFuzzy f₀ x = F x := by
            dsimp only [coeLFuzzy, f₀]; split_ifs; exact hGFx
          exact (hhx.trans (hh_up_le x)).trans (hf₀_eq_F.symm.trans_le hf₀x)
        · rcases hxB with ⟨ℰ, rfl⟩; set b := sel ℰ; have hbℰ := latSelect_mem hcond1 ℰ
          have hnot_max_b := not_isMaxUpperClass_singleton_latSelect hcond1 ℰ hGFx
          by_cases hℰ_sing : ℰ.1 = {b}
          · have hhb_eq := fuzzyLowerApprox_apply_eq_of_isMaxLowerClass_singleton_of_fix hC hθ
              hθfin hG_fix (hℰ_sing ▸ ℰ.2) (hh_low_le b)
            have hf₀b : G b = coeLFuzzy f₀ b := by
              have hbB : b ∈ B := ⟨ℰ, rfl⟩; dsimp only [coeLFuzzy, f₀]; split_ifs; rfl
            exact (hhb_eq.symm.trans_le (hh_low_le b)).trans (hf₀b.trans_le hf₀x)
          · rcases exists_ne_of_ne_singleton hbℰ hℰ_sing with ⟨c₀, hc₀ℰ, hc₀_ne⟩
            have hpF := isPreorder_upperQuasiorder_of_fix T hθT.isTQuasiorder hF_fix
            have hpG := isPreorder_lowerQuasiorder_of_fix hID hθT.isTQuasiorder hG_fix
            let E₀ := upperClass T θ F b
            have hE₀ : E₀ ∈ upperClasses T θ F := mem_upperClasses_iff.mpr ⟨b, rfl⟩
            have hbE₀ : b ∈ E₀ := mem_upperClass_self ⟨hpF.refl⟩ b
            have hex_e : ∃ e ∈ ℰ.1, e ≠ b ∧ upperQuasiorder T θ F b e := by
              by_cases hsub : E₀ ⊆ ℰ.1
              · by_cases hE₀_sing : E₀ = {b}
                · have hss : ({b} : Set U) ⊂ ℰ.1 :=
                    lt_of_le_of_ne (Set.singleton_subset_iff.mpr hbℰ) (Ne.symm hℰ_sing)
                  by_contra hno_e
                  refine hnot_max_b (isMaxUpperClass_of_ssubset_maxLowerClass_of_fix hC hθ
                    hF_fix hG_fix (hE₀_sing ▸ hE₀) ℰ.2 hss fun u hu y hy huy ↦ by
                      rcases Set.mem_singleton_iff.mp hu with rfl
                      exact hno_e ⟨y, hy.1, Set.mem_singleton_iff.not.mp hy.2, huy⟩)
                · rcases exists_ne_of_ne_singleton hbE₀ hE₀_sing with ⟨e, heE₀, he_ne⟩
                  exact ⟨e, hsub heE₀, he_ne, (upperEquiv_iff.mp (mem_upperClass_iff.mp heE₀)).1⟩
              · rcases Set.not_subset.mp hsub with ⟨z₀, hz₀E₀, hz₀_notℰ⟩
                have hℰmem := (isMaxLowerClass_iff.mp ℰ.2).1
                have hn_c₀z₀ :=
                  (isMaxLowerClass_iff_forall_notMem hpG hℰmem).mp ℰ.2 c₀ hc₀ℰ z₀ hz₀_notℰ
                have hz₀c₀ := (upperQuasiorder_or_lowerQuasiorder_of_inter_nonempty_of_fix hID hθ
                  hF_fix hG_fix hE₀ hℰmem ⟨b, hbE₀, hbℰ⟩ hz₀E₀ hc₀ℰ).resolve_right hn_c₀z₀
                exact ⟨c₀, hc₀ℰ, hc₀_ne,
                  hpF.trans b z₀ c₀ (upperEquiv_iff.mp (mem_upperClass_iff.mp hz₀E₀)).1 hz₀c₀⟩
            rcases hex_e with ⟨e, heℰ, he_ne, hbe⟩
            have he_notB : e ∉ B := fun heB ↦ he_ne
              ((mem_range_latSelect_iff_of_mem hID hθT hG_fix hcond1 ℰ heℰ).mp heB)
            have hf₀e : coeLFuzzy f₀ e = F e := by dsimp only [coeLFuzzy, f₀]; split_ifs; rfl
            exact (hhx.trans (hh_up_le b)).trans_eq
              (fuzzyUpperApprox_eq_at_of_upperQuasiorder T hF_fix hbe hf₀_le_F hf₀e).symm
      · have hf₀_eq_F : coeLFuzzy f₀ x = F x := by dsimp only [coeLFuzzy, f₀]; split_ifs; rfl
        exact (hhx.trans (hh_up_le x)).trans (hf₀_eq_F.symm.trans_le hf₀x)

/-- Theorem 7.4(i) (`\label{thm:lattice}`, `rough.tex:1534–1538`): infima in
$(\mathcal{FR}(U, L), \le)$. -/
theorem exists_isGLB_lFuzzyRoughSets {ι : Sort*} {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f : ι → U → L}
    (hf_inf : (Set.range (⨅ i, f i)).Finite)
    (hF_inf : (Set.range (⨅ i, lFuzzyUpperApprox hC hθL (f i))).Finite) :
    ∃ p : lFuzzyRoughSets T J θ L, p.1 ∈ finiteRangeLFuzzyRoughSets T J θ L ∧
      (Set.range p.1.1).Finite ∧ (Set.range p.1.2).Finite ∧
      IsGLB (Set.range fun i ↦ (⟨lFuzzyRoughSetOf hC hNL hθL (f i),
        lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL (f i)⟩ : lFuzzyRoughSets T J θ L)) p := by
  rcases exists_isGLB_lFuzzyRoughSets_of_neg_rel_mem hC hθ hθL (fun x y ↦ hNL (hθL x y)) hθfin
      hf_inf hF_inf with ⟨f₀, hf₀, h1, h2, hglb⟩
  exact ⟨⟨lFuzzyRoughSetOf hC hNL hθL f₀, lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL f₀⟩,
    lFuzzyRoughSetOf_mem_finiteRangeLFuzzyRoughSets hC hNL hθL hf₀, h1, h2, hglb⟩

/-- Specialization of Theorem 7.4(i) in $(\mathcal{H}, \le)$ for finite-range `f i`. -/
theorem exists_isGLB_finiteRangeLFuzzyRoughSets {ι : Sort*} {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {f : ι → U → L}
    (hf : ∀ i, (Set.range (f i)).Finite) (hf_inf : (Set.range (⨅ i, f i)).Finite)
    (hF_inf : (Set.range (⨅ i, lFuzzyUpperApprox hC hθL (f i))).Finite) :
    ∃ p : finiteRangeLFuzzyRoughSets T J θ L,
      IsGLB (Set.range fun i ↦ (⟨lFuzzyRoughSetOf hC hNL hθL (f i),
        lFuzzyRoughSetOf_mem_finiteRangeLFuzzyRoughSets hC hNL hθL (hf i)⟩ :
        finiteRangeLFuzzyRoughSets T J θ L)) p := by
  rcases exists_isGLB_lFuzzyRoughSets hC hNL hθ hθL hθfin hf_inf hF_inf with
    ⟨⟨p, _⟩, hp_fin, _, _, hglb⟩
  refine ⟨⟨p, hp_fin⟩, ?_, fun q hq ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_finiteRangeLFuzzyRoughSets_iff.mpr (le_lFuzzyRoughSets_iff.mp (hglb.1 ⟨i, rfl⟩))
  · have hq_lb : (⟨q.1, finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets T J θ L q.2⟩ :
        lFuzzyRoughSets T J θ L) ∈ lowerBounds (Set.range fun i ↦
        (⟨lFuzzyRoughSetOf hC hNL hθL (f i),
          lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL (f i)⟩ : lFuzzyRoughSets T J θ L)) := by
      rintro _ ⟨i, rfl⟩
      exact le_lFuzzyRoughSets_iff.mpr (le_finiteRangeLFuzzyRoughSets_iff.mp (hq ⟨i, rfl⟩))
    exact le_finiteRangeLFuzzyRoughSets_iff.mpr (le_lFuzzyRoughSets_iff.mp (hglb.2 hq_lb))

private def lNeg {N : I → I} {L : CompleteSublattice I} (hNL : Set.MapsTo N L L) (f : U → L) :
    U → L := fun x ↦ ⟨N (f x), hNL (f x).2⟩
private lemma involutive_lNeg {N : I → I} (hinv : Function.Involutive N)
    {L : CompleteSublattice I} (hNL : Set.MapsTo N L L) :
    Function.Involutive (lNeg (U := U) hNL) := fun f ↦ funext fun x ↦ Subtype.ext (hinv (f x))
private lemma lNeg_le_lNeg_iff {N : FuzzyNegation} (hinv : Function.Involutive N)
    {L : CompleteSublattice I} (hNL : Set.MapsTo N L L) (f g : U → L) :
    lNeg hNL g ≤ lNeg hNL f ↔ f ≤ g :=
  ⟨fun h x ↦ by
    have h' : (N (N (f x)) : I) ≤ N (N (g x)) := N.antitone (h x : (N (g x) : I) ≤ N (f x))
    rwa [hinv (f x), hinv (g x)] at h',
   fun h x ↦ N.antitone (h x)⟩
private lemma lNeg_approx_pair {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} {f : U → L} {p : (U → L) × (U → L)}
    (h1 : coeLFuzzy p.1 = fuzzyLowerApprox J θ (coeLFuzzy f))
    (h2 : coeLFuzzy p.2 = fuzzyUpperApprox T θ (coeLFuzzy f)) :
    coeLFuzzy (lNeg hNL p.2) = fuzzyLowerApprox J θ (coeLFuzzy (lNeg hNL f)) ∧
      coeLFuzzy (lNeg hNL p.1) = fuzzyUpperApprox T θ (coeLFuzzy (lNeg hNL f)) := by
  have hu := hC.isConditionD.neg_fuzzyUpperApprox θ (coeLFuzzy f)
  have hl := hC.isConditionD.neg_fuzzyLowerApprox θ (coeLFuzzy f)
  rw [hC.naturalNegation_eq] at hu hl
  exact ⟨hu ▸ congrArg (fun g x ↦ N (g x)) h2, hl ▸ congrArg (fun g x ↦ N (g x)) h1⟩

private noncomputable def dualOrderIsoOfNeg {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    (S : Set ((U → L) × (U → L)))
    (hclosed : ∀ ⦃p⦄, p ∈ S → (lNeg hNL p.2, lNeg hNL p.1) ∈ S) : S ≃o Sᵒᵈ where
  toFun p := OrderDual.toDual ⟨(lNeg hNL p.1.2, lNeg hNL p.1.1), hclosed p.2⟩
  invFun p := ⟨(lNeg hNL (OrderDual.ofDual p).1.2, lNeg hNL (OrderDual.ofDual p).1.1),
    hclosed (OrderDual.ofDual p).2⟩
  left_inv p := Subtype.ext (Prod.ext (involutive_lNeg (isConditionC_iff.mp hC).2.1 hNL p.1.1)
    (involutive_lNeg (isConditionC_iff.mp hC).2.1 hNL p.1.2))
  right_inv p := OrderDual.toDual_inj.mpr (Subtype.ext (Prod.ext
    (involutive_lNeg (isConditionC_iff.mp hC).2.1 hNL (OrderDual.ofDual p).1.1)
    (involutive_lNeg (isConditionC_iff.mp hC).2.1 hNL (OrderDual.ofDual p).1.2)))
  map_rel_iff' {p q} := by
    change (lNeg hNL q.1.2 ≤ lNeg hNL p.1.2 ∧ lNeg hNL q.1.1 ≤ lNeg hNL p.1.1) ↔
      (p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2)
    have hinv := (isConditionC_iff.mp hC).2.1
    rw [lNeg_le_lNeg_iff hinv hNL, lNeg_le_lNeg_iff hinv hNL, and_comm]

/-- Dual order-isomorphism $\Phi : \mathcal{FR}(U, L) \simeq_o \mathcal{FR}(U, L)^{\mathrm{op}}$
(`rough.tex:1384–1400, 1706, 1725`). -/
noncomputable def lFuzzyRoughDualOrderIso {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    (θ : U → U → I) : lFuzzyRoughSets T J θ L ≃o (lFuzzyRoughSets T J θ L)ᵒᵈ :=
  dualOrderIsoOfNeg hC hNL (lFuzzyRoughSets T J θ L) fun _ ⟨f, h1, h2⟩ ↦
    ⟨lNeg hNL f, lNeg_approx_pair hC hNL h1 h2⟩

/-- Dual order-isomorphism $\Phi : \mathcal{H} \simeq_o \mathcal{H}^{\mathrm{op}}$
(`rough.tex:1706`). -/
noncomputable def finiteRangeLFuzzyRoughDualOrderIso {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) (θ : U → U → I) :
    finiteRangeLFuzzyRoughSets T J θ L ≃o (finiteRangeLFuzzyRoughSets T J θ L)ᵒᵈ :=
  dualOrderIsoOfNeg hC hNL (finiteRangeLFuzzyRoughSets T J θ L) fun _ ⟨f, hf, h1, h2⟩ ↦
    ⟨lNeg hNL f, mapsTo_neg_finiteRangeLFuzzySets hNL hf, lNeg_approx_pair hC hNL h1 h2⟩

/-- Least element $(\mathbf{0}, \mathbf{0}) \in \mathcal{H}$. -/
theorem bot_mem_finiteRangeLFuzzyRoughSets (T : TNorm) {J : I → I → I} (hb : HasLeftNeutrality J)
    {θ : U → U → I} (hθ : IsFuzzyReflexive θ) (L : CompleteSublattice I) :
    (⊥, ⊥) ∈ finiteRangeLFuzzyRoughSets T J θ L :=
  ⟨⊥, bot_mem_finiteRangeLFuzzySets U L,
    (fuzzyLowerApprox_bot hb hθ).symm, (fuzzyUpperApprox_bot T θ).symm⟩
/-- Greatest element $(\mathbf{1}, \mathbf{1}) \in \mathcal{H}$. -/
theorem top_mem_finiteRangeLFuzzyRoughSets (T : TNorm) {J : I → I → I} (hJ : IsFuzzyImplication J)
    {θ : U → U → I} (hθ : IsFuzzyReflexive θ) (L : CompleteSublattice I) :
    (⊤, ⊤) ∈ finiteRangeLFuzzyRoughSets T J θ L :=
  ⟨⊤, top_mem_finiteRangeLFuzzySets U L,
    (fuzzyLowerApprox_top_of_isFuzzyImplication hJ θ).symm, (fuzzyUpperApprox_top T hθ).symm⟩
/-- Bounded-order structure on $\mathcal{H}$. -/
@[instance_reducible]
noncomputable def boundedOrderFiniteRangeLFuzzyRoughSets (T : TNorm) {J : I → I → I}
    (hJ : IsFuzzyImplication J) (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) (L : CompleteSublattice I) :
    BoundedOrder (finiteRangeLFuzzyRoughSets T J θ L) where
  top := ⟨(⊤, ⊤), top_mem_finiteRangeLFuzzyRoughSets T hJ hθ L⟩
  le_top _ := le_finiteRangeLFuzzyRoughSets_iff.mpr ⟨le_top, le_top⟩
  bot := ⟨(⊥, ⊥), bot_mem_finiteRangeLFuzzyRoughSets T hb hθ L⟩
  bot_le _ := le_finiteRangeLFuzzyRoughSets_iff.mpr ⟨bot_le, bot_le⟩
/-- Bounded-order structure on $\mathcal{FR}(U, L)$. -/
@[instance_reducible]
noncomputable def boundedOrderLFuzzyRoughSets (T : TNorm) {J : I → I → I}
    (hJ : IsFuzzyImplication J) (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) (L : CompleteSublattice I) :
    BoundedOrder (lFuzzyRoughSets T J θ L) where
  top := ⟨(⊤, ⊤), finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets T J θ L
    (top_mem_finiteRangeLFuzzyRoughSets T hJ hθ L)⟩
  le_top _ := le_lFuzzyRoughSets_iff.mpr ⟨le_top, le_top⟩
  bot := ⟨(⊥, ⊥), finiteRangeLFuzzyRoughSets_subset_lFuzzyRoughSets T J θ L
    (bot_mem_finiteRangeLFuzzyRoughSets T hb hθ L)⟩
  bot_le _ := le_lFuzzyRoughSets_iff.mpr ⟨bot_le, bot_le⟩

private lemma exists_pair_isGLB_finiteRangeLFuzzyRoughSets {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite)
    (p₁ p₂ : finiteRangeLFuzzyRoughSets T J θ L) :
    ∃ m : finiteRangeLFuzzyRoughSets T J θ L, IsGLB {p₁, p₂} m := by
  rcases (mem_finiteRangeLFuzzyRoughSets_iff_exists_eq hC hNL hθL).mp p₁.2 with ⟨f₁, hf₁, hfp₁⟩
  rcases (mem_finiteRangeLFuzzyRoughSets_iff_exists_eq hC hNL hθL).mp p₂.2 with ⟨f₂, hf₂, hfp₂⟩
  let f : Bool → U → L := fun b ↦ cond b f₁ f₂
  have hf_fin : ∀ b, (Set.range (f b)).Finite := fun b ↦ by cases b <;> assumption
  rcases exists_isGLB_finiteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin hf_fin
      (iInf_bool_eq (f := f) ▸ (finiteRangeLFuzzySets U L).infClosed hf₁ hf₂)
      (iInf_bool_eq (f := fun b ↦ lFuzzyUpperApprox hC hθL (f b)) ▸
        (finiteRangeLFuzzySets U L).infClosed
          (lFuzzyUpperApprox_mem_finiteRangeLFuzzySets hC hθfin hθL hf₁)
          (lFuzzyUpperApprox_mem_finiteRangeLFuzzySets hC hθfin hθL hf₂)) with ⟨m, hm⟩
  have hrange : (Set.range fun b : Bool ↦ (⟨lFuzzyRoughSetOf hC hNL hθL (f b),
      lFuzzyRoughSetOf_mem_finiteRangeLFuzzyRoughSets hC hNL hθL (hf_fin b)⟩ :
      finiteRangeLFuzzyRoughSets T J θ L)) = {p₁, p₂} := by
    ext q; constructor
    · rintro ⟨b, rfl⟩
      cases b <;> [exact Or.inr (Subtype.ext hfp₂); exact Or.inl (Subtype.ext hfp₁)]
    · rintro (rfl | rfl) <;> [exact ⟨true, Subtype.ext hfp₁⟩; exact ⟨false, Subtype.ext hfp₂⟩]
  exact ⟨m, hrange ▸ hm⟩

private lemma isLUB_of_dual_isGLB {α : Type*} [PartialOrder α] (Φ : α ≃o αᵒᵈ)
    {sInfOp : Set α → α} (hsInf : ∀ S, IsGLB S (sInfOp S)) (S : Set α) :
    IsLUB S (Φ.symm (OrderDual.toDual (sInfOp (OrderDual.ofDual ∘ Φ '' S)))) := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← Φ.le_iff_le, Φ.apply_symm_apply]; exact (hsInf _).1 ⟨a, ha, rfl⟩
  · rw [← Φ.le_iff_le, Φ.apply_symm_apply]
    exact (hsInf _).2 (by rintro _ ⟨a, ha, rfl⟩; exact Φ.le_iff_le.mpr (hb ha))

private lemma isLUB_pair_of_dual {α : Type*} [PartialOrder α] (Φ : α ≃o αᵒᵈ) {a b m : α}
    (hm : IsGLB {OrderDual.ofDual (Φ a), OrderDual.ofDual (Φ b)} m) :
    IsLUB {a, b} (Φ.symm (OrderDual.toDual m)) := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← Φ.le_iff_le, Φ.apply_symm_apply]
    rcases hx with rfl | rfl <;> [exact hm.1 (Or.inl rfl); exact hm.1 (Or.inr rfl)]
  · rw [← Φ.le_iff_le, Φ.apply_symm_apply]
    exact hm.2 (by rintro _ (rfl | rfl) <;> exact Φ.le_iff_le.mpr (hc (by simp_all)))

@[instance_reducible]
private noncomputable def latticeOfPairIsGLB {α : Type*} [PartialOrder α] (Φ : α ≃o αᵒᵈ)
    (hglb : ∀ a b : α, ∃ m : α, IsGLB {a, b} m) : Lattice α :=
  let infOp (a b : α) := (hglb a b).choose
  have hinf (a b : α) : IsGLB {a, b} (infOp a b) := (hglb a b).choose_spec
  let supOp (a b : α) := Φ.symm (OrderDual.toDual (infOp (OrderDual.ofDual (Φ a))
    (OrderDual.ofDual (Φ b))))
  have hsup (a b : α) : IsLUB {a, b} (supOp a b) := isLUB_pair_of_dual Φ (hinf _ _)
  { toPartialOrder := inferInstance, inf := infOp
    inf_le_left := fun a b ↦ (hinf a b).1 (Or.inl rfl)
    inf_le_right := fun a b ↦ (hinf a b).1 (Or.inr rfl)
    le_inf := fun a b c hab hac ↦ (hinf b c).2 (by rintro _ (rfl | rfl) <;> assumption)
    sup := supOp
    le_sup_left := fun a b ↦ (hsup a b).1 (Or.inl rfl)
    le_sup_right := fun a b ↦ (hsup a b).1 (Or.inr rfl)
    sup_le := fun a b c hac hbc ↦ (hsup a b).2 (by rintro _ (rfl | rfl) <;> assumption) }

@[instance_reducible]
private noncomputable def completeLatticeOfSInf {α : Type*} [PartialOrder α] (Φ : α ≃o αᵒᵈ)
    (hsInfEx : ∀ S : Set α, ∃ m : α, IsGLB S m) : CompleteLattice α :=
  let sInfOp (S : Set α) := (hsInfEx S).choose
  have hsInf (S : Set α) : IsGLB S (sInfOp S) := (hsInfEx S).choose_spec
  let sSupOp (S : Set α) := Φ.symm (OrderDual.toDual (sInfOp (OrderDual.ofDual ∘ Φ '' S)))
  have hsSup (S : Set α) : IsLUB S (sSupOp S) := isLUB_of_dual_isGLB Φ hsInf S
  { toPartialOrder := inferInstance, inf := fun a b ↦ sInfOp {a, b}
    inf_le_left := fun a b ↦ (hsInf {a, b}).1 (Or.inl rfl)
    inf_le_right := fun a b ↦ (hsInf {a, b}).1 (Or.inr rfl)
    le_inf := fun a b c hab hac ↦ (hsInf {b, c}).2 (by rintro _ (rfl | rfl) <;> assumption)
    sup := fun a b ↦ sSupOp {a, b}
    le_sup_left := fun a b ↦ (hsSup {a, b}).1 (Or.inl rfl)
    le_sup_right := fun a b ↦ (hsSup {a, b}).1 (Or.inr rfl)
    sup_le := fun a b c hac hbc ↦ (hsSup {a, b}).2 (by rintro _ (rfl | rfl) <;> assumption)
    top := sInfOp ∅, le_top := fun _ ↦ (hsInf ∅).2 fun _ hx ↦ hx.elim
    bot := sSupOp ∅, bot_le := fun _ ↦ (hsSup ∅).2 fun _ hx ↦ hx.elim
    sInf := sInfOp, sSup := sSupOp, isGLB_sInf := hsInf, isLUB_sSup := hsSup }

/-- Theorem 7.4(ii) (`\label{thm:lattice}`, `rough.tex:1540–1541, 1701–1706`): $(\mathcal{H}, \le)$
is a lattice. -/
@[instance_reducible]
noncomputable def latticeFiniteRangeLFuzzyRoughSets {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) :
    Lattice (finiteRangeLFuzzyRoughSets T J θ L) :=
  latticeOfPairIsGLB (finiteRangeLFuzzyRoughDualOrderIso hC hNL θ)
    (exists_pair_isGLB_finiteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin)

private lemma exists_sInf_lFuzzyRoughSets {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L) (hfin : Finite U ∨ Finite L)
    (S : Set (lFuzzyRoughSets T J θ L)) : ∃ m : lFuzzyRoughSets T J θ L, IsGLB S m := by
  have hθfin : (Set.range (Function.uncurry θ)).Finite := hfin.elim (fun _ ↦ Set.finite_range _)
    (fun _ ↦ (Set.toFinite (L : Set I)).subset (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hθL x y))
  have hall_fin : ∀ g : U → L, (Set.range g).Finite := fun g ↦
    hfin.elim (fun _ ↦ Set.finite_range g) (fun _ ↦ Set.toFinite _)
  let f : S → U → L := fun s ↦ ((mem_lFuzzyRoughSets_iff_exists_eq hC hNL hθL).mp s.1.2).choose
  have hf_spec : ∀ s : S, lFuzzyRoughSetOf hC hNL hθL (f s) = s.1.1 := fun s ↦
    ((mem_lFuzzyRoughSets_iff_exists_eq hC hNL hθL).mp s.1.2).choose_spec
  rcases exists_isGLB_lFuzzyRoughSets hC hNL hθ hθL hθfin (hall_fin _) (hall_fin _) with
    ⟨m, _, _, _, hm⟩
  have hrange : (Set.range fun s : S ↦ (⟨lFuzzyRoughSetOf hC hNL hθL (f s),
      lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL (f s)⟩ : lFuzzyRoughSets T J θ L)) = S := by
    ext q; refine ⟨?_, fun hq ↦ ⟨⟨q, hq⟩, Subtype.ext (hf_spec ⟨q, hq⟩)⟩⟩
    rintro ⟨s, rfl⟩
    have hs : (⟨lFuzzyRoughSetOf hC hNL hθL (f s),
        lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL (f s)⟩ :
        lFuzzyRoughSets T J θ L) = s.1 := Subtype.ext (hf_spec s)
    change (⟨lFuzzyRoughSetOf hC hNL hθL (f s),
        lFuzzyRoughSetOf_mem_lFuzzyRoughSets hC hNL hθL (f s)⟩ :
        lFuzzyRoughSets T J θ L) ∈ S
    rw [hs]; exact s.2
  exact ⟨m, hrange ▸ hm⟩

/-- Theorem 7.4(iii) (`\label{thm:lattice}`, `rough.tex:1543–1544, 1708–1726`): if $U$ or $L$ is
finite, then $(\mathcal{FR}(U, L), \le)$ is a complete lattice. -/
@[instance_reducible]
noncomputable def completeLatticeLFuzzyRoughSets {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {L : CompleteSublattice I}
    (hNL : Set.MapsTo N L L) {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hfin : Finite U ∨ Finite L) : CompleteLattice (lFuzzyRoughSets T J θ L) :=
  completeLatticeOfSInf (lFuzzyRoughDualOrderIso hC hNL θ)
    (exists_sInf_lFuzzyRoughSets hC hNL hθ hθL hfin)

/-- Remark 7.5, indexed infimum (`\label{rem:infsup}`, `rough.tex:1728–1745`). -/
theorem isGLB_lFuzzyRoughSets_of_componentwise_iInf {ι : Sort*} {T J : I → I → I}
    {θ : U → U → I} {L : CompleteSublattice I} {f : ι → U → L} {p : ι → lFuzzyRoughSets T J θ L}
    (hp : ∀ i, coeLFuzzy (p i).1.1 = fuzzyLowerApprox J θ (coeLFuzzy (f i)) ∧
      coeLFuzzy (p i).1.2 = fuzzyUpperApprox T θ (coeLFuzzy (f i)))
    {q : (U → L) × (U → L)} (hq_mem : q ∈ lFuzzyRoughSets T J θ L)
    (hq1 : coeLFuzzy q.1 = ⨅ i, fuzzyLowerApprox J θ (coeLFuzzy (f i)))
    (hq2 : coeLFuzzy q.2 = ⨅ i, fuzzyUpperApprox T θ (coeLFuzzy (f i))) :
    IsGLB (Set.range p) ⟨q, hq_mem⟩ :=
  ⟨by rintro _ ⟨i, rfl⟩
      exact le_lFuzzyRoughSets_iff.mpr
        ⟨coeLFuzzy_le_coeLFuzzy.mp (by
            rw [hq1, (hp i).1]; exact iInf_le (fun j ↦ fuzzyLowerApprox J θ (coeLFuzzy (f j))) i),
         coeLFuzzy_le_coeLFuzzy.mp (by
            rw [hq2, (hp i).2]; exact iInf_le (fun j ↦ fuzzyUpperApprox T θ (coeLFuzzy (f j))) i)⟩,
   fun _ hr ↦ le_lFuzzyRoughSets_iff.mpr
    ⟨coeLFuzzy_le_coeLFuzzy.mp (by rw [hq1]; exact le_iInf fun i ↦
        (hp i).1 ▸ coeLFuzzy_le_coeLFuzzy.mpr (le_lFuzzyRoughSets_iff.mp (hr ⟨i, rfl⟩)).1),
     coeLFuzzy_le_coeLFuzzy.mp (by rw [hq2]; exact le_iInf fun i ↦
        (hp i).2 ▸ coeLFuzzy_le_coeLFuzzy.mpr (le_lFuzzyRoughSets_iff.mp (hr ⟨i, rfl⟩)).2)⟩⟩

/-- Remark 7.5, indexed supremum (`\label{rem:infsup}`, `rough.tex:1745–1769`). -/
theorem isLUB_lFuzzyRoughSets_of_componentwise_iSup {ι : Sort*} {T J : I → I → I}
    {θ : U → U → I} {L : CompleteSublattice I} {f : ι → U → L} {p : ι → lFuzzyRoughSets T J θ L}
    (hp : ∀ i, coeLFuzzy (p i).1.1 = fuzzyLowerApprox J θ (coeLFuzzy (f i)) ∧
      coeLFuzzy (p i).1.2 = fuzzyUpperApprox T θ (coeLFuzzy (f i)))
    {q : (U → L) × (U → L)} (hq_mem : q ∈ lFuzzyRoughSets T J θ L)
    (hq1 : coeLFuzzy q.1 = ⨆ i, fuzzyLowerApprox J θ (coeLFuzzy (f i)))
    (hq2 : coeLFuzzy q.2 = ⨆ i, fuzzyUpperApprox T θ (coeLFuzzy (f i))) :
    IsLUB (Set.range p) ⟨q, hq_mem⟩ :=
  ⟨by rintro _ ⟨i, rfl⟩
      exact le_lFuzzyRoughSets_iff.mpr
        ⟨coeLFuzzy_le_coeLFuzzy.mp (by
            rw [hq1, (hp i).1]; exact le_iSup (fun j ↦ fuzzyLowerApprox J θ (coeLFuzzy (f j))) i),
         coeLFuzzy_le_coeLFuzzy.mp (by
            rw [hq2, (hp i).2]; exact le_iSup (fun j ↦ fuzzyUpperApprox T θ (coeLFuzzy (f j))) i)⟩,
   fun _ hr ↦ le_lFuzzyRoughSets_iff.mpr
    ⟨coeLFuzzy_le_coeLFuzzy.mp (by rw [hq1]; exact iSup_le fun i ↦
        (hp i).1 ▸ coeLFuzzy_le_coeLFuzzy.mpr (le_lFuzzyRoughSets_iff.mp (hr ⟨i, rfl⟩)).1),
     coeLFuzzy_le_coeLFuzzy.mp (by rw [hq2]; exact iSup_le fun i ↦
        (hp i).2 ▸ coeLFuzzy_le_coeLFuzzy.mpr (le_lFuzzyRoughSets_iff.mp (hr ⟨i, rfl⟩)).2)⟩⟩

private lemma val_eq_inf_of_isGLB_pair {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} {p q m : S}
    (hm : IsGLB {p, q} m) (hmem : (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) ∈ S) :
    m.1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) := by
  let r : S := ⟨(p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2), hmem⟩
  have hp : m.1 ≤ p.1 := hm.1 (Or.inl rfl); have hq : m.1 ≤ q.1 := hm.1 (Or.inr rfl)
  have h1 : m ≤ r := Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨le_inf hp.1 hq.1, le_inf hp.2 hq.2⟩)
  have h2 : r ≤ m := hm.2 (by
    rintro _ (rfl | rfl) <;> [exact Prod.mk_le_mk.mpr ⟨inf_le_left, inf_le_left⟩;
      exact Prod.mk_le_mk.mpr ⟨inf_le_right, inf_le_right⟩])
  exact congrArg Subtype.val (le_antisymm h1 h2)

private lemma val_eq_sup_of_isLUB_pair {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} {p q j : S}
    (hj : IsLUB {p, q} j) (hmem : (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) ∈ S) :
    j.1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) := by
  let r : S := ⟨(p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2), hmem⟩
  have hp : p.1 ≤ j.1 := hj.1 (Or.inl rfl); have hq : q.1 ≤ j.1 := hj.1 (Or.inr rfl)
  have h1 : r ≤ j := Subtype.coe_le_coe.mp (Prod.mk_le_mk.mpr ⟨sup_le hp.1 hq.1, sup_le hp.2 hq.2⟩)
  have h2 : j ≤ r := hj.2 (by
    rintro _ (rfl | rfl) <;> [exact Prod.mk_le_mk.mpr ⟨le_sup_left, le_sup_left⟩;
      exact Prod.mk_le_mk.mpr ⟨le_sup_right, le_sup_right⟩])
  exact congrArg Subtype.val (le_antisymm h2 h1)

private lemma inf_eq_componentwise_of_lattice {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} (inst : Lattice S)
    (hle : inst.toLE = inferInstanceAs (LE S)) {p q : S}
    (hmem : (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) ∈ S) :
    (inst.inf p q).1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) := by
  have hL : ∀ a b : S, @LE.le S inst.toLE a b ↔ a ≤ b := fun a b ↦ by rw [hle]
  refine val_eq_inf_of_isGLB_pair ⟨fun x hx ↦ ?_, fun c hc ↦ (hL _ _).mp (inst.le_inf c p q
    ((hL _ _).mpr (hc (Or.inl rfl))) ((hL _ _).mpr (hc (Or.inr rfl))))⟩ hmem
  rcases hx with rfl | rfl
  · exact (hL _ _).mp (inst.inf_le_left x q)
  · exact (hL _ _).mp (inst.inf_le_right p x)

private lemma sup_eq_componentwise_of_lattice {L : CompleteSublattice I}
    {S : Set ((U → L) × (U → L))} (inst : Lattice S)
    (hle : inst.toLE = inferInstanceAs (LE S)) {p q : S}
    (hmem : (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) ∈ S) :
    (inst.sup p q).1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) := by
  have hL : ∀ a b : S, @LE.le S inst.toLE a b ↔ a ≤ b := fun a b ↦ by rw [hle]
  refine val_eq_sup_of_isLUB_pair ⟨fun x hx ↦ ?_, fun c hc ↦ (hL _ _).mp (inst.sup_le p q c
    ((hL _ _).mpr (hc (Or.inl rfl))) ((hL _ _).mpr (hc (Or.inr rfl))))⟩ hmem
  rcases hx with rfl | rfl
  · exact (hL _ _).mp (inst.le_sup_left x q)
  · exact (hL _ _).mp (inst.le_sup_right p x)

/-- Binary meet characterization. -/
theorem isGLB_pair_lFuzzyRoughSets_of_componentwise_inf {T J : I → I → I} {θ : U → U → I}
    {L : CompleteSublattice I} {p q m : lFuzzyRoughSets T J θ L}
    (hm : IsGLB {p, q} m) (hmem : (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) ∈ lFuzzyRoughSets T J θ L) :
    m.1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) := val_eq_inf_of_isGLB_pair hm hmem
/-- Binary join characterization. -/
theorem isLUB_pair_lFuzzyRoughSets_of_componentwise_sup {T J : I → I → I} {θ : U → U → I}
    {L : CompleteSublattice I} {p q j : lFuzzyRoughSets T J θ L}
    (hj : IsLUB {p, q} j) (hmem : (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) ∈ lFuzzyRoughSets T J θ L) :
    j.1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) := val_eq_sup_of_isLUB_pair hj hmem

/-- Binary meet in `completeLatticeLFuzzyRoughSets` equals componentwise meet. -/
theorem inf_eq_componentwise_of_mem {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L) (hfin : Finite U ∨ Finite L)
    {p q : lFuzzyRoughSets T J θ L}
    (hmem : (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) ∈ lFuzzyRoughSets T J θ L) :
    let _ := completeLatticeLFuzzyRoughSets hC hNL hθ hθL hfin
    (p ⊓ q).1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) :=
  inf_eq_componentwise_of_lattice (completeLatticeLFuzzyRoughSets hC hNL hθ hθL hfin).toLattice
    rfl hmem
/-- Binary join in `completeLatticeLFuzzyRoughSets` equals componentwise join. -/
theorem sup_eq_componentwise_of_mem {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L) (hfin : Finite U ∨ Finite L)
    {p q : lFuzzyRoughSets T J θ L}
    (hmem : (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) ∈ lFuzzyRoughSets T J θ L) :
    let _ := completeLatticeLFuzzyRoughSets hC hNL hθ hθL hfin
    (p ⊔ q).1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) :=
  sup_eq_componentwise_of_lattice (completeLatticeLFuzzyRoughSets hC hNL hθ hθL hfin).toLattice
    rfl hmem
/-- Binary meet in `latticeFiniteRangeLFuzzyRoughSets` equals componentwise meet. -/
theorem inf_eq_componentwise_of_mem_finiteRange {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {p q : finiteRangeLFuzzyRoughSets T J θ L}
    (hmem : (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) ∈ finiteRangeLFuzzyRoughSets T J θ L) :
    let _ := latticeFiniteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin
    (p ⊓ q).1 = (p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2) :=
  inf_eq_componentwise_of_lattice (latticeFiniteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin) rfl hmem
/-- Binary join in `latticeFiniteRangeLFuzzyRoughSets` equals componentwise join. -/
theorem sup_eq_componentwise_of_mem_finiteRange {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {L : CompleteSublattice I} (hNL : Set.MapsTo N L L)
    {θ : U → U → I} (hθ : IsSimilarity θ) (hθL : ∀ x y, θ x y ∈ L)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {p q : finiteRangeLFuzzyRoughSets T J θ L}
    (hmem : (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) ∈ finiteRangeLFuzzyRoughSets T J θ L) :
    let _ := latticeFiniteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin
    (p ⊔ q).1 = (p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2) :=
  sup_eq_componentwise_of_lattice (latticeFiniteRangeLFuzzyRoughSets hC hNL hθ hθL hθfin) rfl hmem

end Theorem74AndRemark75

end Papers.arxiv_2309_04280
