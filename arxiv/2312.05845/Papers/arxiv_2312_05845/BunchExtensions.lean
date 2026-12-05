module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.Data.Bool.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2312_05845.BridgeAndEmbeddings
public import Papers.arxiv_2312_05845.BunchEmbeddings

import Mathlib.Algebra.Order.Group.Defs

/-!
# Extensions of Bunches, $\mathcal{X}_{v^\star}$ / $\mathcal{X}_{v_\star}$, and Lemma 4.3

This module formalizes extensions of bunches of layer groups (`IULfp_SSC.tex`, lines 1384–1396),
the one-element skeleton insertion constructions $\mathcal{X}_{v^\star}$ (`(V1)–(V5)`, lines
1399–1426) and $\mathcal{X}_{v_\star}$ (`(v1)–(v5)`, lines 1427–1449), and Lemma 4.3
(`kjh986`, lines 1453–1468) together with its counterexample and sharp repairs.

## Main declarations

- `BunchExtension`, `orderMonoidIso_map_upperNeighbor_one`, `BunchExtension.toBunchEmbedding`,
  `BunchExtension.toFLeEmbedding`: bunch extensions automatically yield `BunchEmbedding` and
  `FLeEmbedding`.
- `InsertAbove`, `InsertBelow`, `projAbove`, `projBelow`: skeletons augmented immediately above or
  below a chosen element `v`.
- `insertAboveBunch`, `insertAboveExtension`, `lem4_2_insertAbove_covBy`: $\mathcal{X}_{v^\star}$
  for `v ∉ κ_J`.
- `belowStarSubgroup`, `insertBelowBunch`, `insertBelowExtension`, `lem4_2_insertBelow_covBy`:
  unconditionally sound repaired $\mathcal{X}_{v_\star}$ for all `v > ⊥` taking $G_{v_\star} = H_v$
  when $v \in \kappa_I$.
- `literalInsertBelowDirectSystem`, `literalInsertBelow_isBunch_iff`, `literalInsertBelowBunch`,
  `lem4_2_counterBunch`, `lem4_2_counterexample`: exact domain condition (`v ∈ κ_I → H_v = ⊤`),
  non-degenerate counterexample showing `(v1)–(v5)` violates `(G3)` and associativity under
  literal `(szorzatJOL)` when $v \in \kappa_I$ and $H_v \subsetneq G_v$, and repaired literal Lemma
  4.2.

## Source correspondence

- `IULfp_SSC.tex` (Section 4, lines 1384–1490):
  - Bunch extension (`lines 1384–1396`).
  - Definitions `(V1)–(V5)` and `(v1)–(v5)` (`lines 1399–1449`).
  - Lemma 4.3 (`kjh986`, `lines 1453–1490`).

## Formalization notes

- Lemma 4.3 (`kjh986`, `lines 1453–1468`) combined with Definition 4.2 `(v1)–(v5)` (`lines
  1431–1449`)
  asserts that setting $G_{v_\star} \cong G_v$ yields a bunch of layer groups for every
  $v \in \kappa \setminus \{t\}$. This fails whenever $v \in \kappa_I$ and $H_v \subsetneq G_v$,
  since `(G3)` requires $\varsigma_{v_\star \to v} = \varphi^{-1}$ to map into $H_v$
  (`lem4_2_counterexample`), and naive `(szorzatJOL)` fails associativity. Either requiring
  $H_v = G_v$ when $v \in \kappa_I$ (`literalInsertBelow_isBunch_iff`) or modifying `(v2)` to take
  $G_{v_\star} \cong H_v$ (`insertBelowBunch`) repairs Lemma 4.3 cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u v u' v'

section BunchExtensionSection

/-- General reflexivity simplification for `ℬ.tr` with an arbitrary reflexivity proof. -/
theorem bunch_tr_refl {ℬ : BunchOfLayerGroups.{u, v}} {u : ℬ.κ} (h : u ≤ u)
    (x : ℬ.G u) : ℬ.tr h x = x :=
  ℬ.tr_self_apply x

/-- An `OrderMonoidIso` preserves `upperNeighbor 1`. -/
theorem orderMonoidIso_map_upperNeighbor_one {G₁ G₂ : Type*}
    [CommGroup G₁] [LinearOrder G₁] [CommGroup G₂] [LinearOrder G₂]
    (e : G₁ ≃*o G₂) :
    e (upperNeighbor (1 : G₁)) = upperNeighbor (1 : G₂) := by
  classical
  have hcov : ∀ z : G₁, ((1 : G₁) ⋖ z) ↔ ((1 : G₂) ⋖ e z) := fun z ↦ by
    refine ⟨fun h ↦ ⟨by rw [← map_one e]; exact e.strictMono h.1, fun {w} hw1 hw2 ↦ ?_⟩,
      fun h ↦ ⟨by rw [← e.symm_apply_apply 1, ← e.symm_apply_apply z]
                  simpa only [map_one] using e.strictMono_symm h.1, fun {w} hw1 hw2 ↦ ?_⟩⟩
    · have h1 : (1 : G₁) < e.symm w := by
        simpa only [map_one, e.symm_apply_apply] using e.strictMono_symm hw1
      have h2 : e.symm w < z := by
        simpa only [e.symm_apply_apply] using e.strictMono_symm hw2
      exact h.2 h1 h2
    · have h1 : (1 : G₂) < e w := by simpa only [map_one] using e.strictMono hw1
      have h2 : e w < e z := e.strictMono hw2
      exact h.2 h1 h2
  by_cases h : ∃! z : G₁, (1 : G₁) ⋖ z
  · obtain ⟨z, hz, _⟩ := h
    rw [upperNeighbor_eq_of_covBy hz, upperNeighbor_eq_of_covBy ((hcov z).mp hz)]
  · have h2 : ¬ ∃! w : G₂, (1 : G₂) ⋖ w := by
      rintro ⟨w, hw, hu⟩
      have hew : e (e.symm w) = w := e.toEquiv.apply_symm_apply w
      have hw' : (1 : G₁) ⋖ e.symm w := (hcov (e.symm w)).mpr (hew.symm ▸ hw)
      refine h ⟨e.symm w, hw', fun z hz ↦ e.toEquiv.injective ?_⟩
      exact hew.symm ▸ hu (e z) ((hcov z).mp hz)
    have h1 : upperNeighbor (1 : G₁) = 1 := by
      refine le_antisymm ?_ (le_upperNeighbor 1)
      by_contra hlt
      have hcov1 : (1 : G₁) ⋖ upperNeighbor 1 := covBy_upperNeighbor_of_lt (lt_of_not_ge hlt)
      exact h ⟨upperNeighbor 1, hcov1, fun z hz ↦ (upperNeighbor_eq_of_covBy hz).symm.trans
        (upperNeighbor_eq_of_covBy hcov1)⟩
    have h2' : upperNeighbor (1 : G₂) = 1 := by
      refine le_antisymm ?_ (le_upperNeighbor 1)
      by_contra hlt
      have hcov2 : (1 : G₂) ⋖ upperNeighbor 1 := covBy_upperNeighbor_of_lt (lt_of_not_ge hlt)
      exact h2 ⟨upperNeighbor 1, hcov2, fun z hz ↦ (upperNeighbor_eq_of_covBy hz).symm.trans
        (upperNeighbor_eq_of_covBy hcov2)⟩
    rw [h1, h2', map_one]

/-- A bunch `ℬ₂` extends `ℬ₁` (`IULfp_SSC.tex`, lines 1384–1392) via an order-embedding on
skeletons fixing `⊥` and partition labels together with layer $o$-group isomorphisms preserving
$H_u$ and commuting with transitions. -/
structure BunchExtension (ℬ₁ : BunchOfLayerGroups.{u, v})
    (ℬ₂ : BunchOfLayerGroups.{u', v'}) where
  /-- Order-embedding of skeletons. -/
  skEmbed : ℬ₁.κ ↪o ℬ₂.κ
  /-- Preservation of the bottom element $t = \bot$. -/
  map_bot : skEmbed ⊥ = ⊥
  /-- Preservation of skeleton partition labels $\kappa_o, \kappa_J, \kappa_I$. -/
  map_part : ∀ u : ℬ₁.κ, ℬ₂.part (skEmbed u) = ℬ₁.part u
  /-- Layer $o$-group isomorphisms $\bm{G}_{\mathcal{X},u} \cong \bm{G}_{\mathcal{Y},u}$. -/
  layerIso : ∀ u : ℬ₁.κ, ℬ₁.G u ≃*o ℬ₂.G (skEmbed u)
  /-- Commutation with transitions $\varsigma_{u \to v}$. -/
  comm : ∀ {u v : ℬ₁.κ} (huv : u ≤ v) (x : ℬ₁.G u),
    layerIso v (ℬ₁.tr huv x) = ℬ₂.tr (skEmbed.monotone huv) (layerIso u x)
  /-- Layer subgroup correspondence $\bm{H}_{\mathcal{X},u} = \bm{H}_{\mathcal{Y},u}$. -/
  mem_H_iff : ∀ {u : ℬ₁.κ} (hu : ℬ₁.part u = .I) (x : ℬ₁.G u),
    layerIso u x ∈ ℬ₂.H (skEmbed u) (by rw [map_part u, hu]) ↔ x ∈ ℬ₁.H u hu

namespace BunchExtension

/-- Every `BunchExtension` induces a `BunchEmbedding`, automatically preserving `upperNeighbor 1`
because each layer map is an $o$-group isomorphism. -/
def toBunchEmbedding {ℬ₁ : BunchOfLayerGroups.{u, v}} {ℬ₂ : BunchOfLayerGroups.{u', v'}}
    (ext : BunchExtension ℬ₁ ℬ₂) : BunchEmbedding ℬ₁ ℬ₂ where
  skEmbed := ext.skEmbed
  map_bot := ext.map_bot
  map_part := ext.map_part
  layerHom u :=
    { toMonoidHom := (ext.layerIso u).toMulEquiv.toMonoidHom
      monotone' := (ext.layerIso u).toOrderIso.monotone }
  layerHom_inj u := (ext.layerIso u).toEquiv.injective
  comm huv x := ext.comm huv x
  mem_H_iff hu x := ext.mem_H_iff hu x
  map_upperNeighbor_one {_} _ := orderMonoidIso_map_upperNeighbor_one (ext.layerIso _)

/-- Every `BunchExtension` induces an `FLeEmbedding` on the corresponding `ChainCarrier`s. -/
def toFLeEmbedding {ℬ₁ : BunchOfLayerGroups.{u, v}} {ℬ₂ : BunchOfLayerGroups.{u', v'}}
    (ext : BunchExtension ℬ₁ ℬ₂) : FLeEmbedding (ChainCarrier ℬ₁) (ChainCarrier ℬ₂) :=
  fleEmbeddingOfBunchEmbedding ext.toBunchEmbedding

@[simp] theorem toFLeEmbedding_apply_grp {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (ext : BunchExtension ℬ₁ ℬ₂)
    (u : ℬ₁.κ) (g : ℬ₁.G u) :
    ext.toFLeEmbedding ⟨u, .grp g⟩ = ⟨ext.skEmbed u, .grp (ext.layerIso u g)⟩ := rfl

@[simp] theorem toFLeEmbedding_apply_dot {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (ext : BunchExtension ℬ₁ ℬ₂)
    {u : ℬ₁.κ} (hu : ℬ₁.part u = .I) (a : ℬ₁.H u hu) :
    ext.toFLeEmbedding ⟨u, .dot hu a⟩ =
      ⟨ext.skEmbed u, .dot (ext.map_part u ▸ hu)
        ⟨ext.layerIso u a.1, (ext.mem_H_iff hu a.1).mpr a.2⟩⟩ := rfl

end BunchExtension

end BunchExtensionSection

section SkeletonInsertions

/-- Skeleton obtained by inserting a new element `.star` immediately above `v`. -/
inductive InsertAbove (κ : Type u) (v : κ) : Type u
  | old : κ → InsertAbove κ v
  | star : InsertAbove κ v
  deriving DecidableEq

/-- Skeleton obtained by inserting a new element `.star` immediately below `v`. -/
inductive InsertBelow (κ : Type u) (v : κ) : Type u
  | old : κ → InsertBelow κ v
  | star : InsertBelow κ v
  deriving DecidableEq

section InsertAboveAPI

/-- Lexicographic embedding of `InsertAbove κ v` into `κ ×ₗ Fin 2`. -/
def toLexAbove {κ : Type u} (v : κ) : InsertAbove κ v → κ ×ₗ Fin 2
  | .old a => toLex (a, 0)
  | .star => toLex (v, 1)

theorem toLexAbove_injective {κ : Type u} (v : κ) : Function.Injective (toLexAbove v) := by
  rintro (a | _) (b | _) h
  · exact congrArg InsertAbove.old (congrArg Prod.fst (Equiv.injective toLex h))
  · exact False.elim (Fin.zero_ne_one (congrArg Prod.snd (Equiv.injective toLex h)))
  · exact False.elim (Fin.zero_ne_one (congrArg Prod.snd (Equiv.injective toLex h)).symm)
  · rfl

instance instLinearOrderInsertAbove {κ : Type u} [LinearOrder κ] {v : κ} :
    LinearOrder (InsertAbove κ v) :=
  LinearOrder.lift' (toLexAbove v) (toLexAbove_injective v)

instance instOrderBotInsertAbove {κ : Type u} [LinearOrder κ] [OrderBot κ] {v : κ} :
    OrderBot (InsertAbove κ v) where
  bot := .old ⊥
  bot_le x := by
    change toLexAbove v (.old ⊥) ≤ toLexAbove v x
    cases x with
    | old a => exact Prod.Lex.toLex_le_toLex'.mpr ⟨bot_le, fun _ ↦ le_rfl⟩
    | star => exact Prod.Lex.toLex_le_toLex'.mpr ⟨bot_le, fun _ ↦ Fin.zero_le _⟩

variable {κ : Type u} [LinearOrder κ] {v : κ}

@[simp] theorem insertAbove_bot_eq [OrderBot κ] :
    (⊥ : InsertAbove κ v) = .old ⊥ := rfl

@[simp] theorem insertAbove_old_le_old {a b : κ} :
    (InsertAbove.old a : InsertAbove κ v) ≤ .old b ↔ a ≤ b := by
  change toLex (a, (0 : Fin 2)) ≤ toLex (b, (0 : Fin 2)) ↔ a ≤ b
  rw [Prod.Lex.toLex_le_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, le_rfl⟩⟩

@[simp] theorem insertAbove_old_lt_old {a b : κ} :
    (InsertAbove.old a : InsertAbove κ v) < .old b ↔ a < b := by
  simp only [lt_iff_le_not_ge, insertAbove_old_le_old]

@[simp] theorem insertAbove_old_le_star {a : κ} :
    (InsertAbove.old a : InsertAbove κ v) ≤ .star ↔ a ≤ v := by
  change toLex (a, (0 : Fin 2)) ≤ toLex (v, (1 : Fin 2)) ↔ a ≤ v
  rw [Prod.Lex.toLex_le_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, Fin.zero_le _⟩⟩

@[simp] theorem insertAbove_old_lt_star {a : κ} :
    (InsertAbove.old a : InsertAbove κ v) < .star ↔ a ≤ v := by
  change toLex (a, (0 : Fin 2)) < toLex (v, (1 : Fin 2)) ↔ a ≤ v
  rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, Fin.zero_lt_one⟩⟩

@[simp] theorem insertAbove_star_le_old {b : κ} :
    (.star : InsertAbove κ v) ≤ .old b ↔ v < b := by
  change toLex (v, (1 : Fin 2)) ≤ toLex (b, (0 : Fin 2)) ↔ v < b
  rw [Prod.Lex.toLex_le_toLex]
  simp

@[simp] theorem insertAbove_star_lt_old {b : κ} :
    (.star : InsertAbove κ v) < .old b ↔ v < b := by
  change toLex (v, (1 : Fin 2)) < toLex (b, (0 : Fin 2)) ↔ v < b
  rw [Prod.Lex.toLex_lt_toLex]
  simp

/-- Underlying reducible projection collapsing `.star` onto `v` in `InsertAbove κ v`. -/
@[reducible]
def projAboveVal {κ : Type u} (v : κ) : InsertAbove κ v → κ
  | .old a => a
  | .star => v

/-- Monotone projection `InsertAbove κ v →o κ` collapsing `.star` onto `v`. -/
def projAbove : InsertAbove κ v →o κ where
  toFun := projAboveVal v
  monotone' x y hxy := by
    cases x with
    | old a => cases y with
      | old b => exact insertAbove_old_le_old.mp hxy
      | star => exact insertAbove_old_le_star.mp hxy
    | star => cases y with
      | old b => exact (insertAbove_star_le_old.mp hxy).le
      | star => exact le_rfl

@[simp] theorem projAbove_old (a : κ) : (projAbove (v := v)) (.old a) = a := rfl
@[simp] theorem projAbove_star : (projAbove (v := v)) .star = v := rfl

theorem projAboveVal_monotone {x y : InsertAbove κ v} (h : x ≤ y) :
    projAboveVal v x ≤ projAboveVal v y :=
  projAbove.monotone h

/-- Canonical order-embedding `κ ↪o InsertAbove κ v`. -/
def insertAboveEmbed : κ ↪o InsertAbove κ v where
  toFun := .old
  inj' _ _ h := InsertAbove.old.inj h
  map_rel_iff' := insertAbove_old_le_old

/-- In `InsertAbove κ v`, `.star` covers `.old v`. -/
theorem insertAbove_old_v_covBy_star : (InsertAbove.old v : InsertAbove κ v) ⋖ .star := by
  refine ⟨insertAbove_old_lt_star.mpr le_rfl, fun {z} hz1 hz2 ↦ ?_⟩
  cases z with
  | old w => exact not_lt_of_ge (insertAbove_old_lt_star.mp hz2) (insertAbove_old_lt_old.mp hz1)
  | star => exact lt_irrefl _ hz2

end InsertAboveAPI

section InsertBelowAPI

/-- Lexicographic embedding of `InsertBelow κ v` into `κ ×ₗ Fin 2`. -/
def toLexBelow {κ : Type u} (v : κ) : InsertBelow κ v → κ ×ₗ Fin 2
  | .old a => toLex (a, 1)
  | .star => toLex (v, 0)

theorem toLexBelow_injective {κ : Type u} (v : κ) : Function.Injective (toLexBelow v) := by
  rintro (a | _) (b | _) h
  · exact congrArg InsertBelow.old (congrArg Prod.fst (Equiv.injective toLex h))
  · exact False.elim (Fin.zero_ne_one (congrArg Prod.snd (Equiv.injective toLex h)).symm)
  · exact False.elim (Fin.zero_ne_one (congrArg Prod.snd (Equiv.injective toLex h)))
  · rfl

instance instLinearOrderInsertBelow {κ : Type u} [LinearOrder κ] {v : κ} :
    LinearOrder (InsertBelow κ v) :=
  LinearOrder.lift' (toLexBelow v) (toLexBelow_injective v)

/-- `OrderBot (InsertBelow κ v)` when `⊥ < v`. Declared `@[instance_reducible]` rather than a
global instance because it depends on `hv : ⊥ < v`. -/
@[instance_reducible]
def orderBotInsertBelow {κ : Type u} [LinearOrder κ] [OrderBot κ] {v : κ}
    (hv : (⊥ : κ) < v) : OrderBot (InsertBelow κ v) where
  bot := .old ⊥
  bot_le x := by
    change toLexBelow v (.old ⊥) ≤ toLexBelow v x
    cases x with
    | old a => exact Prod.Lex.toLex_le_toLex'.mpr ⟨bot_le, fun _ ↦ le_rfl⟩
    | star => exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hv)

variable {κ : Type u} [LinearOrder κ] {v : κ}

@[simp] theorem insertBelow_old_le_old {a b : κ} :
    (InsertBelow.old a : InsertBelow κ v) ≤ .old b ↔ a ≤ b := by
  change toLex (a, (1 : Fin 2)) ≤ toLex (b, (1 : Fin 2)) ↔ a ≤ b
  rw [Prod.Lex.toLex_le_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, le_rfl⟩⟩

@[simp] theorem insertBelow_old_lt_old {a b : κ} :
    (InsertBelow.old a : InsertBelow κ v) < .old b ↔ a < b := by
  simp only [lt_iff_le_not_ge, insertBelow_old_le_old]

@[simp] theorem insertBelow_old_le_star {a : κ} :
    (InsertBelow.old a : InsertBelow κ v) ≤ .star ↔ a < v := by
  change toLex (a, (1 : Fin 2)) ≤ toLex (v, (0 : Fin 2)) ↔ a < v
  rw [Prod.Lex.toLex_le_toLex]
  simp

@[simp] theorem insertBelow_old_lt_star {a : κ} :
    (InsertBelow.old a : InsertBelow κ v) < .star ↔ a < v := by
  change toLex (a, (1 : Fin 2)) < toLex (v, (0 : Fin 2)) ↔ a < v
  rw [Prod.Lex.toLex_lt_toLex]
  simp

@[simp] theorem insertBelow_star_le_old {b : κ} :
    (.star : InsertBelow κ v) ≤ .old b ↔ v ≤ b := by
  change toLex (v, (0 : Fin 2)) ≤ toLex (b, (1 : Fin 2)) ↔ v ≤ b
  rw [Prod.Lex.toLex_le_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, Fin.zero_le _⟩⟩

@[simp] theorem insertBelow_star_lt_old {b : κ} :
    (.star : InsertBelow κ v) < .old b ↔ v ≤ b := by
  change toLex (v, (0 : Fin 2)) < toLex (b, (1 : Fin 2)) ↔ v ≤ b
  rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨h1, _⟩ ↦ h1.le),
    fun h ↦ h.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, Fin.zero_lt_one⟩⟩

/-- Underlying reducible projection collapsing `.star` onto `v` in `InsertBelow κ v`. -/
@[reducible]
def projBelowVal {κ : Type u} (v : κ) : InsertBelow κ v → κ
  | .old a => a
  | .star => v

/-- Monotone projection `InsertBelow κ v →o κ` collapsing `.star` onto `v`. -/
def projBelow : InsertBelow κ v →o κ where
  toFun := projBelowVal v
  monotone' x y hxy := by
    cases x with
    | old a => cases y with
      | old b => exact insertBelow_old_le_old.mp hxy
      | star => exact (insertBelow_old_le_star.mp hxy).le
    | star => cases y with
      | old b => exact insertBelow_star_le_old.mp hxy
      | star => exact le_rfl

@[simp] theorem projBelow_old (a : κ) : (projBelow (v := v)) (.old a) = a := rfl
@[simp] theorem projBelow_star : (projBelow (v := v)) .star = v := rfl

theorem projBelowVal_monotone {x y : InsertBelow κ v} (h : x ≤ y) :
    projBelowVal v x ≤ projBelowVal v y :=
  projBelow.monotone h

/-- Canonical order-embedding `κ ↪o InsertBelow κ v`. -/
def insertBelowEmbed : κ ↪o InsertBelow κ v where
  toFun := .old
  inj' _ _ h := InsertBelow.old.inj h
  map_rel_iff' := insertBelow_old_le_old

/-- In `InsertBelow κ v`, `.old v` covers `.star`. -/
theorem insertBelow_star_covBy_old_v : (.star : InsertBelow κ v) ⋖ .old v := by
  refine ⟨insertBelow_star_lt_old.mpr le_rfl, fun {z} hz1 hz2 ↦ ?_⟩
  cases z with
  | old w => exact not_lt_of_ge (insertBelow_star_lt_old.mp hz1) (insertBelow_old_lt_old.mp hz2)
  | star => exact lt_irrefl _ hz1

end InsertBelowAPI

end SkeletonInsertions

section InsertAboveConstruction

/-- The one-step extension $\mathcal{X}_{v^\star}$ (`IULfp_SSC.tex`, lines 1399–1426) for
$v \in \kappa \setminus \kappa_J$. -/
def insertAboveBunch (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) (hv : ℬ.part v ≠ .J) :
    BunchOfLayerGroups.{u, v} where
  κ := InsertAbove ℬ.κ v
  skOrder := inferInstance
  skBot := inferInstance
  part
    | .old u => ℬ.part u
    | .star => .I
  G x := ℬ.G (projAboveVal v x)
  grp _ := inferInstance
  ord _ := inferInstance
  mono _ := inferInstance
  H x hx := match x with
    | .old u => ℬ.H u hx
    | .star => ⊤
  tr {x y} hxy := ℬ.tr (projAbove.monotone hxy)
  tr_self _ := ℬ.tr_self _
  tr_comp hxy hyz := ℬ.tr_comp (projAbove.monotone hxy) (projAbove.monotone hyz)
  kappaO_sub_bot {x} hx := by
    cases x with
    | old u =>
      change InsertAbove.old u = InsertAbove.old ⊥
      exact congrArg InsertAbove.old (ℬ.kappaO_sub_bot hx)
    | star => exact False.elim (by cases hx)
  tr_mem_H {x y} hxy hy g := by
    cases y with
    | star => exact trivial
    | old b =>
      cases x with
      | old a => exact ℬ.tr_mem_H (insertAbove_old_lt_old.mp hxy) hy g
      | star => exact ℬ.tr_mem_H (insertAbove_star_lt_old.mp hxy) hy g
  discrete_of_kappaJ {x} hx := by
    cases x with
    | old u => exact ℬ.discrete_of_kappaJ hx
    | star => exact False.elim (by cases hx)
  tr_lowerNeighbor_one {x y} hx hxy := by
    cases x with
    | star => exact False.elim (by cases hx)
    | old a =>
      cases y with
      | old b => exact ℬ.tr_lowerNeighbor_one hx (insertAbove_old_lt_old.mp hxy)
      | star =>
        have hav : a < v := lt_of_le_of_ne (insertAbove_old_lt_star.mp hxy)
          fun heq ↦ hv (heq ▸ hx)
        exact ℬ.tr_lowerNeighbor_one hx hav

@[simp] theorem insertAboveBunch_part_old (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : ℬ.part v ≠ .J) (u : ℬ.κ) :
    (insertAboveBunch ℬ v hv).part (.old u) = ℬ.part u := rfl

@[simp] theorem insertAboveBunch_part_star (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : ℬ.part v ≠ .J) :
    (insertAboveBunch ℬ v hv).part .star = .I := rfl

/-- Group projection of a `LayerElem (insertAboveBunch ℬ v hv) w` valued in `ℬ.G (projAboveVal v w)`
so fiber types unify at reducible transparency. -/
def aboveGamma {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} {hv : ℬ.part v ≠ .J}
    {w : InsertAbove ℬ.κ v} (e : LayerElem (insertAboveBunch ℬ v hv) w) :
    ℬ.G (projAboveVal v w) := e.gamma

@[simp] theorem aboveGamma_grp {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} (hv : ℬ.part v ≠ .J)
    {w : InsertAbove ℬ.κ v} (g : ℬ.G (projAboveVal v w)) :
    aboveGamma (hv := hv) (w := w) (.grp g) = g := rfl

@[simp] theorem insertAbove_isGrp_grp {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {w : InsertAbove ℬ.κ v} (g : ℬ.G (projAboveVal v w)) :
    (@LayerElem.grp (insertAboveBunch ℬ v hv) w g).IsGrp := trivial

@[simp] theorem insertAbove_not_isDot_grp {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {w : InsertAbove ℬ.κ v} (g : ℬ.G (projAboveVal v w)) :
    ¬ (@LayerElem.grp (insertAboveBunch ℬ v hv) w g).IsDot := id

theorem insertAboveBunch_lt_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} (hv : ℬ.part v ≠ .J)
    {x y : InsertAbove ℬ.κ v}
    (a : LayerElem (insertAboveBunch ℬ v hv) x)
    (b : LayerElem (insertAboveBunch ℬ v hv) y) :
    (⟨x, a⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) < ⟨y, b⟩ ↔
      ℬ.tr (projAboveVal_monotone (le_max_left x y)) (aboveGamma a) <
          ℬ.tr (projAboveVal_monotone (le_max_right x y)) (aboveGamma b) ∨
        (ℬ.tr (projAboveVal_monotone (le_max_left x y)) (aboveGamma a) =
            ℬ.tr (projAboveVal_monotone (le_max_right x y)) (aboveGamma b) ∧
          ((x < y ∧ b.IsGrp) ∨ (x = y ∧ a.IsDot ∧ b.IsGrp) ∨ (y < x ∧ a.IsDot))) :=
  Iff.rfl

theorem insertAboveBunch_lt_iff_of_max {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {x y m : InsertAbove ℬ.κ v} {mu : ℬ.κ}
    (hm : max x y = m) (hmu : projAboveVal v m = mu)
    (hxu : projAboveVal v x ≤ mu) (hyu : projAboveVal v y ≤ mu)
    (a : LayerElem (insertAboveBunch ℬ v hv) x)
    (b : LayerElem (insertAboveBunch ℬ v hv) y) :
    (⟨x, a⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) < ⟨y, b⟩ ↔
      ℬ.tr hxu (aboveGamma a) < ℬ.tr hyu (aboveGamma b) ∨
        (ℬ.tr hxu (aboveGamma a) = ℬ.tr hyu (aboveGamma b) ∧
          ((x < y ∧ b.IsGrp) ∨ (x = y ∧ a.IsDot ∧ b.IsGrp) ∨ (y < x ∧ a.IsDot))) := by
  subst hm; subst hmu; exact insertAboveBunch_lt_iff hv a b

theorem insertAboveBunch_lt_same_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {w : InsertAbove ℬ.κ v}
    (a b : LayerElem (insertAboveBunch ℬ v hv) w) :
    (⟨w, a⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) < ⟨w, b⟩ ↔
      aboveGamma a < aboveGamma b ∨
        (aboveGamma a = aboveGamma b ∧ a.IsDot ∧ b.IsGrp) := by
  let _ := (insertAboveBunch ℬ v hv).ord w
  exact @ChainCarrier.lt_same_layer_iff (insertAboveBunch ℬ v hv) w a b

theorem insertAboveBunch_zeta_le {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} (hv : ℬ.part v ≠ .J)
    {x y m : InsertAbove ℬ.κ v}
    {a : LayerElem (insertAboveBunch ℬ v hv) x}
    {b : LayerElem (insertAboveBunch ℬ v hv) y}
    (h : (⟨x, a⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) ≤ ⟨y, b⟩)
    (hx : x ≤ m) (hy : y ≤ m) :
    ℬ.tr (projAboveVal_monotone hx) (aboveGamma a) ≤
      ℬ.tr (projAboveVal_monotone hy) (aboveGamma b) := by
  let _ := (insertAboveBunch ℬ v hv).ord m
  exact ChainCarrier.zeta_le_of_le (ℬ := insertAboveBunch ℬ v hv)
    (x := ⟨x, a⟩) (y := ⟨y, b⟩) h hx hy

/-- `insertAboveBunch ℬ v hv` is an extension of `ℬ` (`lines 1487–1488`). -/
def insertAboveExtension (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) (hv : ℬ.part v ≠ .J) :
    BunchExtension ℬ (insertAboveBunch ℬ v hv) where
  skEmbed := insertAboveEmbed
  map_bot := rfl
  map_part _ := rfl
  layerIso u := OrderMonoidIso.refl (ℬ.G u)
  comm _ _ := rfl
  mem_H_iff _ _ := Iff.rfl

/-- Type preservation in Lemma 4.2: `ChainCarrier (insertAboveBunch ℬ v hv)` is odd iff
`ChainCarrier ℬ` is odd. -/
theorem isOddFLe_insertAbove_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : ℬ.part v ≠ .J) :
    IsOddFLe (ChainCarrier (insertAboveBunch ℬ v hv)) ↔ IsOddFLe (ChainCarrier ℬ) := by
  rw [isOddFLe_chainCarrier_iff, isOddFLe_chainCarrier_iff]
  change (insertAboveBunch ℬ v hv).part (.old ⊥) = .o ↔ ℬ.part ⊥ = .o
  rfl

/-- Type preservation in Lemma 4.2: `ChainCarrier (insertAboveBunch ℬ v hv)` is even iff
`ChainCarrier ℬ` is even. -/
theorem isEvenFLe_insertAbove_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : ℬ.part v ≠ .J) :
    IsEvenFLe (ChainCarrier (insertAboveBunch ℬ v hv)) ↔ IsEvenFLe (ChainCarrier ℬ) := by
  rw [isEvenFLe_chainCarrier_iff, isEvenFLe_chainCarrier_iff]
  change ((insertAboveBunch ℬ v hv).part (.old ⊥) = .J ∨
    (insertAboveBunch ℬ v hv).part (.old ⊥) = .I) ↔ (ℬ.part ⊥ = .J ∨ ℬ.part ⊥ = .I)
  rfl

/-- Lemma 4.2 (`kjh986`), upper-cover half: for every $y \in G_v$, $y^\star$ covers $y$ in
`ChainCarrier (insertAboveBunch ℬ v hv)`. -/
theorem lem4_2_insertAbove_covBy (ℬ : BunchOfLayerGroups.{u, v}) {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) (y : ℬ.G v) :
    (⟨InsertAbove.old v, .grp y⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) ⋖
      ⟨InsertAbove.star, .grp y⟩ := by
  have hlt_xy : (⟨InsertAbove.old v, .grp y⟩ : ChainCarrier (insertAboveBunch ℬ v hv)) <
      ⟨InsertAbove.star, .grp y⟩ := by
    rw [insertAboveBunch_lt_iff]
    exact Or.inr ⟨rfl, Or.inl ⟨insertAbove_old_lt_star.mpr le_rfl,
      insertAbove_isGrp_grp hv (w := .star) y⟩⟩
  refine ⟨hlt_xy, fun {z} hxz hzy ↦ ?_⟩
  rcases z with ⟨w, ez⟩
  cases w with
  | star =>
    have hm : max (InsertAbove.old v) (.star : InsertAbove ℬ.κ v) = .star :=
      max_eq_right (insertAbove_old_le_star.mpr le_rfl)
    have h1 := (insertAboveBunch_lt_iff_of_max hv hm rfl le_rfl le_rfl (.grp y) ez).mp hxz
    have h2 := (insertAboveBunch_lt_same_iff hv (w := .star) ez (.grp y)).mp hzy
    simp only [aboveGamma_grp, insertAbove_not_isDot_grp, bunch_tr_refl, insertAbove_old_lt_star,
      le_refl, true_and, false_and, and_false, or_false] at h1
    simp only [aboveGamma_grp, insertAbove_isGrp_grp, and_true] at h2
    rcases h1 with hlt1 | ⟨heq1, hgrp⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · exact lt_asymm hlt1 hlt2
      · exact hlt1.ne heq2.symm
    · rcases h2 with hlt2 | ⟨_, hdot⟩
      · exact hlt2.ne heq1.symm
      · exact (LayerElem.not_isDot_iff_isGrp.mpr hgrp) hdot
  | old u =>
    rcases le_or_gt u v with huv | hvu
    · have hz_le_y : ℬ.tr huv (aboveGamma ez) ≤ y :=
        (insertAboveBunch_zeta_le hv hzy.le
          (insertAbove_old_le_star.mpr huv) le_rfl).trans_eq (ℬ.tr_self_apply y)
      have hm : max (InsertAbove.old v) (.old u : InsertAbove ℬ.κ v) = .old v :=
        max_eq_left (insertAbove_old_le_old.mpr huv)
      have hxz' := (insertAboveBunch_lt_iff_of_max hv hm rfl le_rfl huv (.grp y) ez).mp hxz
      simp only [aboveGamma_grp, insertAbove_not_isDot_grp, bunch_tr_refl,
        false_and, and_false, or_false] at hxz'
      rcases hxz' with hlt | ⟨_, h1, _⟩
      · exact not_lt_of_ge hz_le_y hlt
      · exact not_le_of_gt (insertAbove_old_lt_old.mp h1) huv
    · have hu_le : ℬ.tr hvu.le y ≤ aboveGamma ez :=
        (insertAboveBunch_zeta_le hv hxz.le
          (insertAbove_old_le_old.mpr hvu.le) le_rfl).trans_eq (ℬ.tr_self_apply (aboveGamma ez))
      have hu_ge : aboveGamma ez ≤ ℬ.tr hvu.le y :=
        (ℬ.tr_self_apply (aboveGamma ez)).symm.trans_le
          (insertAboveBunch_zeta_le hv hzy.le le_rfl (insertAbove_star_le_old.mpr hvu))
      have heq : aboveGamma ez = ℬ.tr hvu.le y := le_antisymm hu_ge hu_le
      have hmx : max (InsertAbove.old v) (.old u : InsertAbove ℬ.κ v) = .old u :=
        max_eq_right (insertAbove_old_le_old.mpr hvu.le)
      have hmy : max (.old u : InsertAbove ℬ.κ v) .star = .old u :=
        max_eq_left (insertAbove_star_le_old.mpr hvu)
      have hxz' := (insertAboveBunch_lt_iff_of_max hv hmx rfl hvu.le le_rfl (.grp y) ez).mp hxz
      have hzy' := (insertAboveBunch_lt_iff_of_max hv hmy rfl le_rfl hvu.le ez (.grp y)).mp hzy
      simp only [aboveGamma_grp, insertAbove_not_isDot_grp, bunch_tr_refl,
        false_and, and_false, or_false] at hxz'
      simp only [aboveGamma_grp, bunch_tr_refl] at hzy'
      have hz_grp : ez.IsGrp := by
        rcases hxz' with hlt | ⟨_, _, hg⟩
        · exact absurd heq hlt.ne'
        · exact hg
      have hz_dot : ez.IsDot := by
        rcases hzy' with hlt | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hd⟩⟩
        · exact absurd heq hlt.ne
        · exact absurd (insertAbove_star_lt_old.mpr hvu) (lt_asymm h1)
        · cases h1
        · exact hd
      exact (LayerElem.not_isDot_iff_isGrp.mpr hz_grp) hz_dot

end InsertAboveConstruction

section InsertBelowAndLemma42Erratum

/-- Target subgroup of `ℬ.G v` used for the inserted layer `v_\star`: `ℬ.H v hv` when
`v ∈ κ_I`, and `⊤` otherwise. -/
def belowStarSubgroup (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) : Subgroup (ℬ.G v) where
  carrier := {g : ℬ.G v | ∀ hvI : ℬ.part v = .I, g ∈ ℬ.H v hvI}
  mul_mem' ha hb hvI := Subgroup.mul_mem _ (ha hvI) (hb hvI)
  one_mem' _ := Subgroup.one_mem _
  inv_mem' ha hvI := Subgroup.inv_mem _ (ha hvI)

@[simp] theorem mem_belowStarSubgroup_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    {g : ℬ.G v} :
    g ∈ belowStarSubgroup ℬ v ↔ ∀ hvI : ℬ.part v = .I, g ∈ ℬ.H v hvI := Iff.rfl

theorem mem_belowStarSubgroup_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {a v : ℬ.κ}
    (hav : a < v) (x : ℬ.G a) : ℬ.tr hav.le x ∈ belowStarSubgroup ℬ v :=
  fun hvI ↦ ℬ.tr_mem_H hav hvI x

/-- Fiber group type for `insertBelowBunch`. Marked `@[reducible]` so concrete `.old`/`.star`
branches unify cleanly with `ℬ.G a` and `↥(belowStarSubgroup ℬ v)`. -/
@[reducible]
def belowStarFiber (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) : InsertBelow ℬ.κ v → Type v
  | .old a => ℬ.G a
  | .star => ↥(belowStarSubgroup ℬ v)

/-- Fiber `CommGroup` instance on `belowStarFiber ℬ v`. -/
@[reducible]
def belowStarCommGroup (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) :
    ∀ x : InsertBelow ℬ.κ v, CommGroup (belowStarFiber ℬ v x)
  | .old a => ℬ.grp a
  | .star => inferInstance

/-- Fiber `LinearOrder` instance on `belowStarFiber ℬ v`. -/
@[reducible]
def belowStarLinearOrder (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) :
    ∀ x : InsertBelow ℬ.κ v, LinearOrder (belowStarFiber ℬ v x)
  | .old a => ℬ.ord a
  | .star => inferInstance

theorem belowStarIsOrderedMonoid (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) :
    ∀ x : InsertBelow ℬ.κ v,
      @IsOrderedMonoid (belowStarFiber ℬ v x)
        (belowStarCommGroup ℬ v x).toCommMonoid
        (belowStarLinearOrder ℬ v x).toPartialOrder.toPreorder
  | .old a => ℬ.mono a
  | .star =>
    let _ := ℬ.grp v; let _ := ℬ.ord v; let _ := ℬ.mono v
    ⟨fun _ _ h c ↦ mul_le_mul_left (α := ℬ.G v) h c.1,
     fun _ _ h c ↦ mul_le_mul_right (α := ℬ.G v) h c.1⟩

/-- Transition order-monoid homomorphisms for `insertBelowBunch`. -/
noncomputable def belowStarTr {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    {x y : InsertBelow ℬ.κ v} (hxy : x ≤ y) :
    @OrderMonoidHom (belowStarFiber ℬ v x) (belowStarFiber ℬ v y)
      (belowStarLinearOrder ℬ v x).toPartialOrder.toPreorder
      (belowStarLinearOrder ℬ v y).toPartialOrder.toPreorder
      (belowStarCommGroup ℬ v x).toMonoid.toMulOneClass
      (belowStarCommGroup ℬ v y).toMonoid.toMulOneClass := by
  let _ := belowStarCommGroup ℬ v x
  let _ := belowStarCommGroup ℬ v y
  let _ := belowStarLinearOrder ℬ v x
  let _ := belowStarLinearOrder ℬ v y
  cases x with
  | old a => cases y with
    | old b => exact ℬ.tr (insertBelow_old_le_old.mp hxy)
    | star =>
      have hav : a < v := insertBelow_old_le_star.mp hxy
      exact
        { toFun g := ⟨ℬ.tr hav.le g, mem_belowStarSubgroup_of_lt hav g⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' g₁ g₂ := Subtype.ext (map_mul _ _ _)
          monotone' g₁ g₂ hg := OrderHomClass.mono (ℬ.tr hav.le) hg }
  | star => cases y with
    | old b =>
      have hvb : v ≤ b := insertBelow_star_le_old.mp hxy
      exact
        { toFun g := ℬ.tr hvb g.1
          map_one' := map_one _
          map_mul' g₁ g₂ := map_mul _ _ _
          monotone' g₁ g₂ hg := OrderHomClass.mono (ℬ.tr hvb) hg }
    | star => exact OrderMonoidHom.id _

/-- Underlying reducible projection from `belowStarFiber ℬ v x` into `ℬ.G (projBelowVal v x)`. -/
@[reducible]
def belowStarProjVal {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} :
    ∀ x : InsertBelow ℬ.κ v, belowStarFiber ℬ v x → ℬ.G (projBelowVal v x)
  | .old _, g => g
  | .star, g => g.1

private lemma belowStarProjVal_tr_comm {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    {x y : InsertBelow ℬ.κ v} (hxy : x ≤ y) (g : belowStarFiber ℬ v x) :
    belowStarProjVal y (belowStarTr hxy g) =
      ℬ.tr (projBelowVal_monotone hxy) (belowStarProjVal x g) := by
  cases x with
  | old _ => cases y with
    | old _ => rfl
    | star => rfl
  | star => cases y with
    | old _ => rfl
    | star => exact (ℬ.tr_self_apply g.1).symm

private lemma belowStarProjVal_injective {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (y : InsertBelow ℬ.κ v) : Function.Injective (belowStarProjVal (ℬ := ℬ) (v := v) y) := by
  cases y
  · exact fun _ _ h ↦ h
  · exact Subtype.coe_injective

theorem belowStarProjVal_old {ℬ : BunchOfLayerGroups.{u, v}} {v a : ℬ.κ}
    (g : ℬ.G a) : belowStarProjVal (ℬ := ℬ) (v := v) (.old a) g = g := rfl

theorem belowStarProjVal_star {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (g : ↥(belowStarSubgroup ℬ v)) :
    belowStarProjVal (ℬ := ℬ) (v := v) .star g = g.1 := rfl

theorem belowStarProjVal_lt_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (y : InsertBelow ℬ.κ v) (a b : belowStarFiber ℬ v y) :
    @LT.lt (ℬ.G (projBelowVal v y)) inferInstance
        (belowStarProjVal (ℬ := ℬ) (v := v) y a) (belowStarProjVal (ℬ := ℬ) (v := v) y b) ↔
      @LT.lt (belowStarFiber ℬ v y) (belowStarLinearOrder ℬ v y).toLT a b := by
  cases y <;> rfl

theorem belowStarProjVal_le_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (y : InsertBelow ℬ.κ v) (a b : belowStarFiber ℬ v y) :
    @LE.le (ℬ.G (projBelowVal v y)) inferInstance
        (belowStarProjVal (ℬ := ℬ) (v := v) y a) (belowStarProjVal (ℬ := ℬ) (v := v) y b) ↔
      @LE.le (belowStarFiber ℬ v y) (belowStarLinearOrder ℬ v y).toLE a b := by
  cases y <;> rfl

/-- Repaired one-step extension $\mathcal{X}_{v_\star}$ for any $v > \bot$, taking
$G_{v_\star} = H_v$ when $v \in \kappa_I$ and $G_{v_\star} = G_v$ otherwise. -/
noncomputable def insertBelowBunch (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) (hv : (⊥ : ℬ.κ) < v) :
    BunchOfLayerGroups.{u, v} where
  κ := InsertBelow ℬ.κ v
  skOrder := inferInstance
  skBot := orderBotInsertBelow hv
  part
    | .old u => ℬ.part u
    | .star => .I
  G := belowStarFiber ℬ v
  grp := belowStarCommGroup ℬ v
  ord := belowStarLinearOrder ℬ v
  mono := belowStarIsOrderedMonoid ℬ v
  H x hx := match x with
    | .old u => ℬ.H u hx
    | .star => ⊤
  tr hxy := belowStarTr hxy
  tr_self x := by
    let _ := belowStarCommGroup ℬ v x
    let _ := belowStarLinearOrder ℬ v x
    refine OrderMonoidHom.ext fun g ↦ belowStarProjVal_injective x ?_
    rw [belowStarProjVal_tr_comm]
    change ℬ.tr (le_refl (projBelowVal v x)) _ = _
    simp
  tr_comp {x y z} hxy hyz := by
    let _ := belowStarCommGroup ℬ v x
    let _ := belowStarCommGroup ℬ v y
    let _ := belowStarCommGroup ℬ v z
    let _ := belowStarLinearOrder ℬ v x
    let _ := belowStarLinearOrder ℬ v y
    let _ := belowStarLinearOrder ℬ v z
    refine OrderMonoidHom.ext fun g ↦ belowStarProjVal_injective z ?_
    change belowStarProjVal z (belowStarTr (hxy.trans hyz) g) =
      belowStarProjVal z (belowStarTr hyz (belowStarTr hxy g))
    rw [belowStarProjVal_tr_comm (hxy.trans hyz), belowStarProjVal_tr_comm hyz,
      belowStarProjVal_tr_comm hxy,
      ← ℬ.tr_comp_apply (projBelowVal_monotone hxy) (projBelowVal_monotone hyz)]
  kappaO_sub_bot {x} hx := by
    cases x with
    | old u =>
      change InsertBelow.old u = InsertBelow.old ⊥
      exact congrArg InsertBelow.old (ℬ.kappaO_sub_bot hx)
    | star => exact False.elim (by cases hx)
  tr_mem_H {x y} hxy hy g := by
    cases y with
    | star => exact trivial
    | old b =>
      cases x with
      | old a => exact ℬ.tr_mem_H (insertBelow_old_lt_old.mp hxy) hy g
      | star =>
        have hvb := insertBelow_star_lt_old.mp hxy
        rcases eq_or_lt_of_le hvb with rfl | hlt
        · exact ℬ.tr_self_apply g.1 ▸ g.2 hy
        · exact ℬ.tr_mem_H hlt hy g.1
  discrete_of_kappaJ {x} hx := by
    cases x with
    | old u => exact ℬ.discrete_of_kappaJ hx
    | star => exact False.elim (by cases hx)
  tr_lowerNeighbor_one {x y} hx hxy := by
    cases x with
    | star => exact False.elim (by cases hx)
    | old a =>
      cases y with
      | old b => exact ℬ.tr_lowerNeighbor_one hx (insertBelow_old_lt_old.mp hxy)
      | star => exact Subtype.ext (ℬ.tr_lowerNeighbor_one hx (insertBelow_old_lt_star.mp hxy))

@[simp] theorem insertBelowBunch_part_old (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) (u : ℬ.κ) :
    (insertBelowBunch ℬ v hv).part (.old u) = ℬ.part u := rfl

@[simp] theorem insertBelowBunch_part_star (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) :
    (insertBelowBunch ℬ v hv).part .star = .I := rfl

/-- Group projection of a `LayerElem (insertBelowBunch ℬ v hv) w` valued in `ℬ.G (projBelowVal v w)`
so fiber types unify at reducible transparency. -/
noncomputable def belowGamma {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} {hv : (⊥ : ℬ.κ) < v}
    {w : InsertBelow ℬ.κ v} (e : LayerElem (insertBelowBunch ℬ v hv) w) :
    ℬ.G (projBelowVal v w) :=
  belowStarProjVal w e.gamma

@[simp] theorem belowGamma_grp_old {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) (a : ℬ.κ) (g : ℬ.G a) :
    belowGamma (hv := hv) (w := .old a) (.grp g) = g := rfl

@[simp] theorem belowGamma_grp_star {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) (g : ↥(belowStarSubgroup ℬ v)) :
    belowGamma (hv := hv) (w := .star) (.grp g) = g.1 := rfl

@[simp] theorem insertBelow_isGrp_grp_old {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {a : ℬ.κ} (g : ℬ.G a) :
    (@LayerElem.grp (insertBelowBunch ℬ v hv) (.old a) g).IsGrp := trivial

@[simp] theorem insertBelow_not_isDot_grp_old {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {a : ℬ.κ} (g : ℬ.G a) :
    ¬ (@LayerElem.grp (insertBelowBunch ℬ v hv) (.old a) g).IsDot := id

@[simp] theorem insertBelow_isGrp_grp_star {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) (g : ↥(belowStarSubgroup ℬ v)) :
    (@LayerElem.grp (insertBelowBunch ℬ v hv) .star g).IsGrp := trivial

@[simp] theorem insertBelow_not_isDot_grp_star {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) (g : ↥(belowStarSubgroup ℬ v)) :
    ¬ (@LayerElem.grp (insertBelowBunch ℬ v hv) .star g).IsDot := id

theorem insertBelowBunch_proj_zeta {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {x y : InsertBelow ℬ.κ v}
    (hxy : x ≤ y) (e : LayerElem (insertBelowBunch ℬ v hv) x) :
    belowStarProjVal y (@zeta (insertBelowBunch ℬ v hv) x y hxy e) =
      ℬ.tr (projBelowVal_monotone hxy) (belowGamma e) :=
  belowStarProjVal_tr_comm hxy e.gamma

theorem insertBelowBunch_lt_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {x y : InsertBelow ℬ.κ v}
    (a : LayerElem (insertBelowBunch ℬ v hv) x)
    (b : LayerElem (insertBelowBunch ℬ v hv) y) :
    (⟨x, a⟩ : ChainCarrier (insertBelowBunch ℬ v hv)) < ⟨y, b⟩ ↔
      ℬ.tr (projBelowVal_monotone (le_max_left x y)) (belowGamma a) <
          ℬ.tr (projBelowVal_monotone (le_max_right x y)) (belowGamma b) ∨
        (ℬ.tr (projBelowVal_monotone (le_max_left x y)) (belowGamma a) =
            ℬ.tr (projBelowVal_monotone (le_max_right x y)) (belowGamma b) ∧
          ((x < y ∧ b.IsGrp) ∨ (x = y ∧ a.IsDot ∧ b.IsGrp) ∨ (y < x ∧ a.IsDot))) := by
  have h1 := insertBelowBunch_proj_zeta hv (le_max_left x y) a
  have h2 := insertBelowBunch_proj_zeta hv (le_max_right x y) b
  have hlt : @zeta (insertBelowBunch ℬ v hv) x (max x y) (le_max_left x y) a <
      @zeta (insertBelowBunch ℬ v hv) y (max x y) (le_max_right x y) b ↔
      ℬ.tr (projBelowVal_monotone (le_max_left x y)) (belowGamma a) <
        ℬ.tr (projBelowVal_monotone (le_max_right x y)) (belowGamma b) := by
    rw [← h1, ← h2]
    exact (belowStarProjVal_lt_iff (ℬ := ℬ) (v := v) (max x y) _ _).symm
  have heq : @zeta (insertBelowBunch ℬ v hv) x (max x y) (le_max_left x y) a =
      @zeta (insertBelowBunch ℬ v hv) y (max x y) (le_max_right x y) b ↔
      ℬ.tr (projBelowVal_monotone (le_max_left x y)) (belowGamma a) =
        ℬ.tr (projBelowVal_monotone (le_max_right x y)) (belowGamma b) := by
    rw [← h1, ← h2]
    exact ((belowStarProjVal_injective (ℬ := ℬ) (v := v) (max x y)).eq_iff).symm
  exact (@ChainCarrier.lt_iff_chainLt (insertBelowBunch ℬ v hv) ⟨x, a⟩ ⟨y, b⟩).trans
    (or_congr hlt (and_congr_left' heq))

theorem insertBelowBunch_lt_iff_of_max {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {x y m : InsertBelow ℬ.κ v} {mu : ℬ.κ}
    (hm : max x y = m) (hmu : projBelowVal v m = mu)
    (hxu : projBelowVal v x ≤ mu) (hyu : projBelowVal v y ≤ mu)
    (a : LayerElem (insertBelowBunch ℬ v hv) x)
    (b : LayerElem (insertBelowBunch ℬ v hv) y) :
    (⟨x, a⟩ : ChainCarrier (insertBelowBunch ℬ v hv)) < ⟨y, b⟩ ↔
      ℬ.tr hxu (belowGamma a) < ℬ.tr hyu (belowGamma b) ∨
        (ℬ.tr hxu (belowGamma a) = ℬ.tr hyu (belowGamma b) ∧
          ((x < y ∧ b.IsGrp) ∨ (x = y ∧ a.IsDot ∧ b.IsGrp) ∨ (y < x ∧ a.IsDot))) := by
  subst hm; subst hmu; exact insertBelowBunch_lt_iff hv a b

theorem insertBelowBunch_lt_same_iff {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {w : InsertBelow ℬ.κ v}
    (a b : LayerElem (insertBelowBunch ℬ v hv) w) :
    (⟨w, a⟩ : ChainCarrier (insertBelowBunch ℬ v hv)) < ⟨w, b⟩ ↔
      belowGamma a < belowGamma b ∨
        (belowGamma a = belowGamma b ∧ a.IsDot ∧ b.IsGrp) := by
  let _ := (insertBelowBunch ℬ v hv).ord w
  refine (@ChainCarrier.lt_same_layer_iff (insertBelowBunch ℬ v hv) w a b).trans ?_
  exact or_congr (belowStarProjVal_lt_iff (ℬ := ℬ) (v := v) w a.gamma b.gamma).symm
    (and_congr_left' (((belowStarProjVal_injective (ℬ := ℬ) (v := v) w).eq_iff).symm))

theorem insertBelowBunch_zeta_le {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {x y m : InsertBelow ℬ.κ v}
    {a : LayerElem (insertBelowBunch ℬ v hv) x}
    {b : LayerElem (insertBelowBunch ℬ v hv) y}
    (h : (⟨x, a⟩ : ChainCarrier (insertBelowBunch ℬ v hv)) ≤ ⟨y, b⟩)
    (hx : x ≤ m) (hy : y ≤ m) :
    ℬ.tr (projBelowVal_monotone hx) (belowGamma a) ≤
      ℬ.tr (projBelowVal_monotone hy) (belowGamma b) := by
  let _ := (insertBelowBunch ℬ v hv).ord m
  have h1 : @zeta (insertBelowBunch ℬ v hv) x m hx a ≤
      @zeta (insertBelowBunch ℬ v hv) y m hy b :=
    ChainCarrier.zeta_le_of_le (ℬ := insertBelowBunch ℬ v hv)
      (x := ⟨x, a⟩) (y := ⟨y, b⟩) h hx hy
  rw [← insertBelowBunch_proj_zeta hv hx a, ← insertBelowBunch_proj_zeta hv hy b]
  exact (belowStarProjVal_le_iff (ℬ := ℬ) (v := v) m _ _).mpr h1

/-- `insertBelowBunch ℬ v hv` is an extension of `ℬ`. -/
noncomputable def insertBelowExtension (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) :
    BunchExtension ℬ (insertBelowBunch ℬ v hv) where
  skEmbed := insertBelowEmbed
  map_bot := rfl
  map_part _ := rfl
  layerIso u := OrderMonoidIso.refl (ℬ.G u)
  comm h g := by
    change ℬ.tr h g = belowStarTr (insertBelow_old_le_old.mpr h) g
    rfl
  mem_H_iff _ _ := Iff.rfl

/-- Type preservation for `insertBelowBunch`. -/
theorem isOddFLe_insertBelow_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) :
    IsOddFLe (ChainCarrier (insertBelowBunch ℬ v hv)) ↔ IsOddFLe (ChainCarrier ℬ) := by
  rw [isOddFLe_chainCarrier_iff, isOddFLe_chainCarrier_iff]
  change (insertBelowBunch ℬ v hv).part (.old ⊥) = .o ↔ ℬ.part ⊥ = .o
  rfl

/-- Even-type preservation for `insertBelowBunch`. -/
theorem isEvenFLe_insertBelow_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) :
    IsEvenFLe (ChainCarrier (insertBelowBunch ℬ v hv)) ↔ IsEvenFLe (ChainCarrier ℬ) := by
  rw [isEvenFLe_chainCarrier_iff, isEvenFLe_chainCarrier_iff]
  change ((insertBelowBunch ℬ v hv).part (.old ⊥) = .J ∨
    (insertBelowBunch ℬ v hv).part (.old ⊥) = .I) ↔ (ℬ.part ⊥ = .J ∨ ℬ.part ⊥ = .I)
  rfl

/-- Repaired Lemma 4.2, lower-cover half: for every
$y \in \mathrm{belowStarSubgroup}\,\mathcal{B}\,v$ (i.e. $y \in H_v$ when $v \in \kappa_I$ and
$y \in G_v$ otherwise), $y_\star$ covers below $y$ in
`ChainCarrier (insertBelowBunch ℬ v hv)`. -/
theorem lem4_2_insertBelow_covBy (ℬ : BunchOfLayerGroups.{u, v}) {v : ℬ.κ} (hv : (⊥ : ℬ.κ) < v)
    (y : ℬ.G v) (hy : y ∈ belowStarSubgroup ℬ v) :
    (⟨InsertBelow.star, .grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ v))⟩ :
        ChainCarrier (insertBelowBunch ℬ v hv)) ⋖
      ⟨InsertBelow.old v, .grp y⟩ := by
  have hlt_yx :
      (⟨InsertBelow.star, .grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ v))⟩ :
          ChainCarrier (insertBelowBunch ℬ v hv)) <
        ⟨InsertBelow.old v, .grp y⟩ := by
    rw [insertBelowBunch_lt_iff]
    exact Or.inr ⟨rfl, Or.inl ⟨insertBelow_star_lt_old.mpr le_rfl,
      insertBelow_isGrp_grp_old hv y⟩⟩
  refine ⟨hlt_yx, fun {z} hyz hzx ↦ ?_⟩
  rcases z with ⟨w, ez⟩
  cases w with
  | star =>
    have h1 := (insertBelowBunch_lt_same_iff (w := .star) hv
      (.grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ v))) ez).mp hyz
    have hzx' : belowGamma ez ≤ y :=
      (ℬ.tr_self_apply _).symm.trans_le
        ((insertBelowBunch_zeta_le hv hzx.le
          (insertBelow_star_le_old.mpr le_rfl) le_rfl).trans_eq (ℬ.tr_self_apply y))
    simp only [belowGamma_grp_star, insertBelow_not_isDot_grp_star, false_and, and_false,
      or_false] at h1
    exact not_lt_of_ge hzx' h1
  | old u =>
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have huz := insertBelow_old_lt_star.mpr huv
      have h1 : y ≤ ℬ.tr huv.le (belowGamma ez) :=
        (ℬ.tr_self_apply y).symm.trans_le (insertBelowBunch_zeta_le hv hyz.le le_rfl huz.le)
      have h2 : ℬ.tr huv.le (belowGamma ez) ≤ y :=
        (insertBelowBunch_zeta_le hv hzx.le
          (insertBelow_old_le_old.mpr huv.le) le_rfl).trans_eq (ℬ.tr_self_apply y)
      have heq_y : y = ℬ.tr huv.le (belowGamma ez) := le_antisymm h1 h2
      have hm : max (InsertBelow.star : InsertBelow ℬ.κ v) (.old u) = .star :=
        max_eq_left huz.le
      have hyz' := (insertBelowBunch_lt_iff_of_max hv hm rfl le_rfl huv.le
        (.grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ v))) ez).mp hyz
      simp only [belowGamma_grp_star, insertBelow_not_isDot_grp_star, bunch_tr_refl,
        false_and, and_false, or_false] at hyz'
      rcases hyz' with hlt | ⟨_, h1'', _⟩
      · exact absurd heq_y hlt.ne
      · exact absurd h1'' (lt_asymm huz)
    · have hm : max (InsertBelow.star : InsertBelow ℬ.κ u) (.old u) = .old u :=
        max_eq_right (insertBelow_star_le_old.mpr le_rfl)
      have h1 := (insertBelowBunch_lt_iff_of_max hv hm rfl le_rfl le_rfl
        (.grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ u))) ez).mp hyz
      have h2 := (insertBelowBunch_lt_same_iff (w := .old u) hv ez (.grp y)).mp hzx
      simp only [belowGamma_grp_star, insertBelow_not_isDot_grp_star, bunch_tr_refl,
        insertBelow_star_lt_old, le_refl, true_and, false_and, and_false, or_false] at h1
      simp only [belowGamma_grp_old, insertBelow_isGrp_grp_old, and_true] at h2
      rcases h1 with hlt1 | ⟨heq1, hgrp⟩
      · rcases h2 with hlt2 | ⟨heq2, _⟩
        · exact lt_asymm hlt1 hlt2
        · exact hlt1.ne heq2.symm
      · rcases h2 with hlt2 | ⟨_, hdot⟩
        · exact hlt2.ne heq1.symm
        · exact (LayerElem.not_isDot_iff_isGrp.mpr hgrp) hdot
    · have h1 : ℬ.tr hvu.le y ≤ belowGamma ez :=
        (insertBelowBunch_zeta_le hv hyz.le
          (insertBelow_star_le_old.mpr hvu.le) le_rfl).trans_eq
            (ℬ.tr_self_apply (belowGamma ez))
      have h2 : belowGamma ez ≤ ℬ.tr hvu.le y :=
        (ℬ.tr_self_apply (belowGamma ez)).symm.trans_le
          (insertBelowBunch_zeta_le hv hzx.le le_rfl (insertBelow_old_le_old.mpr hvu.le))
      have heq : belowGamma ez = ℬ.tr hvu.le y := le_antisymm h2 h1
      have hmu : max (InsertBelow.star : InsertBelow ℬ.κ v) (.old u) = .old u :=
        max_eq_right (insertBelow_star_le_old.mpr hvu.le)
      have hmx : max (InsertBelow.old u : InsertBelow ℬ.κ v) (.old v) = .old u :=
        max_eq_left (insertBelow_old_le_old.mpr hvu.le)
      have hyz' := (insertBelowBunch_lt_iff_of_max hv hmu rfl hvu.le le_rfl
        (.grp (⟨y, hy⟩ : ↥(belowStarSubgroup ℬ v))) ez).mp hyz
      have hzx' := (insertBelowBunch_lt_iff_of_max hv hmx rfl le_rfl hvu.le ez (.grp y)).mp hzx
      simp only [belowGamma_grp_star, insertBelow_not_isDot_grp_star, bunch_tr_refl,
        false_and, and_false, or_false] at hyz'
      simp only [belowGamma_grp_old, bunch_tr_refl] at hzx'
      have hz_grp : ez.IsGrp := by
        rcases hyz' with hlt | ⟨_, _, hg⟩
        · exact absurd heq hlt.ne'
        · exact hg
      have hz_dot : ez.IsDot := by
        rcases hzx' with hlt | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, hd⟩⟩
        · exact absurd heq hlt.ne
        · exact absurd (insertBelow_old_lt_old.mpr hvu) (lt_asymm h1')
        · cases h1'; exact absurd hvu (lt_irrefl _)
        · exact hd
      exact (LayerElem.not_isDot_iff_isGrp.mpr hz_grp) hz_dot

/-- Literal direct system `(v1)–(v3)` (`IULfp_SSC.tex`, lines 1433–1445) setting
`G_{v_\star} = G_v` for any `v > ⊥`. -/
def literalInsertBelowDirectSystem (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) :
    DirectSystem.{u, v} (InsertBelow ℬ.κ v) where
  G x := ℬ.G (projBelow x)
  grp _ := inferInstance
  ord _ := inferInstance
  mono _ := inferInstance
  tr hxy := ℬ.tr (projBelow.monotone hxy)
  tr_self _ := ℬ.tr_self _
  tr_comp hxy hyz := ℬ.tr_comp (projBelow.monotone hxy) (projBelow.monotone hyz)

/-- Exact validity condition (`(G3)` at `.star < .old v`) for the literal `(v1)–(v5)`
construction with $G_{v_\star} \cong G_v$. -/
theorem literalInsertBelow_isBunch_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) :
    (∀ hvI : ℬ.part v = .I, ∀ g : ℬ.G v,
        (literalInsertBelowDirectSystem ℬ v).tr (insertBelow_star_le_old.mpr le_rfl) g ∈
          ℬ.H v hvI) ↔
      (∀ hvI : ℬ.part v = .I, ℬ.H v hvI = ⊤) := by
  refine ⟨fun h hvI ↦ eq_top_iff.mpr fun g _ ↦ ?_, fun h hvI g ↦ ?_⟩
  · have hg := h hvI g
    change ℬ.tr (le_refl v) g ∈ ℬ.H v hvI at hg
    simpa [ℬ.tr_self_apply] using hg
  · rw [h hvI]; exact Subgroup.mem_top _

/-- Literal $\mathcal{X}_{v_\star}$ (`(v1)–(v5)`) packaged as a `BunchOfLayerGroups` under the
exact sharp hypothesis `hvH : ∀ hvI : ℬ.part v = .I, ℬ.H v hvI = ⊤`. -/
def literalInsertBelowBunch (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) (hv : (⊥ : ℬ.κ) < v)
    (hvH : ∀ hvI : ℬ.part v = .I, ℬ.H v hvI = ⊤) : BunchOfLayerGroups.{u, v} where
  κ := InsertBelow ℬ.κ v
  skOrder := inferInstance
  skBot := orderBotInsertBelow hv
  part
    | .old u => ℬ.part u
    | .star => .I
  G x := ℬ.G (projBelow x)
  grp _ := inferInstance
  ord _ := inferInstance
  mono _ := inferInstance
  H x hx := match x with
    | .old u => ℬ.H u hx
    | .star => ⊤
  tr hxy := ℬ.tr (projBelow.monotone hxy)
  tr_self _ := ℬ.tr_self _
  tr_comp hxy hyz := ℬ.tr_comp (projBelow.monotone hxy) (projBelow.monotone hyz)
  kappaO_sub_bot {x} hx := by
    cases x with
    | old u =>
      change InsertBelow.old u = InsertBelow.old ⊥
      exact congrArg InsertBelow.old (ℬ.kappaO_sub_bot hx)
    | star => exact False.elim (by cases hx)
  tr_mem_H {x y} hxy hy g := by
    cases y with
    | star => exact trivial
    | old b =>
      cases x with
      | old a => exact ℬ.tr_mem_H (insertBelow_old_lt_old.mp hxy) hy g
      | star =>
        have hvb := insertBelow_star_lt_old.mp hxy
        rcases eq_or_lt_of_le hvb with rfl | hlt
        · change ℬ.tr (le_refl v) g ∈ ℬ.H v hy
          rw [hvH hy]; exact trivial
        · exact ℬ.tr_mem_H hlt hy g
  discrete_of_kappaJ {x} hx := by
    cases x with
    | old u => exact ℬ.discrete_of_kappaJ hx
    | star => exact False.elim (by cases hx)
  tr_lowerNeighbor_one {x y} hx hxy := by
    cases x with
    | star => exact False.elim (by cases hx)
    | old a =>
      cases y with
      | old b => exact ℬ.tr_lowerNeighbor_one hx (insertBelow_old_lt_old.mp hxy)
      | star => exact ℬ.tr_lowerNeighbor_one hx (insertBelow_old_lt_star.mp hxy)

/-- Extension witness for `literalInsertBelowBunch`. -/
def literalInsertBelowExtension (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ) (hv : (⊥ : ℬ.κ) < v)
    (hvH : ∀ hvI : ℬ.part v = .I, ℬ.H v hvI = ⊤) :
    BunchExtension ℬ (literalInsertBelowBunch ℬ v hv hvH) where
  skEmbed := insertBelowEmbed
  map_bot := rfl
  map_part _ := rfl
  layerIso u := OrderMonoidIso.refl (ℬ.G u)
  comm _ _ := rfl
  mem_H_iff _ _ := Iff.rfl

/-- Layer groups of the Lemma 4.2 counterexample bunch: `Unit` at `false` and
`Multiplicative ℤ` at `true`. -/
@[reducible]
def lem4_2_counterG : Bool → Type
  | false => Unit
  | true => Multiplicative ℤ

/-- Group structures on `lem4_2_counterG`. -/
@[reducible]
def lem4_2_counterGrp : ∀ b : Bool, CommGroup (lem4_2_counterG b)
  | false => inferInstance
  | true => inferInstance

/-- Linear order structures on `lem4_2_counterG`. -/
@[reducible]
def lem4_2_counterOrd : ∀ b : Bool, LinearOrder (lem4_2_counterG b)
  | false => inferInstance
  | true => inferInstance

theorem lem4_2_counterMono :
    ∀ b : Bool,
      @IsOrderedMonoid (lem4_2_counterG b)
        (lem4_2_counterGrp b).toCommMonoid
        (lem4_2_counterOrd b).toPartialOrder.toPreorder
  | false => ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  | true => inferInstance

/-- Transition maps for `lem4_2_counterBunch`. -/
def lem4_2_counterTr : ∀ {u v : Bool}, u ≤ v →
    @OrderMonoidHom (lem4_2_counterG u) (lem4_2_counterG v)
      (lem4_2_counterOrd u).toPartialOrder.toPreorder
      (lem4_2_counterOrd v).toPartialOrder.toPreorder
      (lem4_2_counterGrp u).toMonoid.toMulOneClass
      (lem4_2_counterGrp v).toMonoid.toMulOneClass
  | false, false, _ => @OrderMonoidHom.id Unit _ _
  | false, true, _ =>
    { toFun _ := (1 : Multiplicative ℤ)
      map_one' := rfl
      map_mul' _ _ := (one_mul (1 : Multiplicative ℤ)).symm
      monotone' _ _ _ := le_rfl }
  | true, false, huv => False.elim (by revert huv; decide)
  | true, true, _ => @OrderMonoidHom.id (Multiplicative ℤ) _ _

/-- Concrete counterexample bunch (`κ = Bool`, `false ∈ κ_o`, `true ∈ κ_I`, `G_false = Unit`,
`G_true = Multiplicative ℤ`, `H_true = ⊥`) refuting the unamended Lemma 4.2. -/
def lem4_2_counterBunch : BunchOfLayerGroups.{0, 0} where
  κ := Bool
  skOrder := inferInstance
  skBot := { bot := false, bot_le := Bool.false_le }
  part
    | false => .o
    | true => .I
  G := lem4_2_counterG
  grp := lem4_2_counterGrp
  ord := lem4_2_counterOrd
  mono := lem4_2_counterMono
  H b hb := match b with
    | false => False.elim (by cases hb)
    | true => ⊥
  tr {u v} huv := lem4_2_counterTr huv
  tr_self u := by
    let _ := lem4_2_counterGrp u
    let _ := lem4_2_counterOrd u
    cases u <;> exact OrderMonoidHom.ext fun _ ↦ rfl
  tr_comp {u v w} huv hvw := by
    let _ := lem4_2_counterGrp u
    let _ := lem4_2_counterGrp w
    let _ := lem4_2_counterOrd u
    let _ := lem4_2_counterOrd w
    cases u <;> cases v <;> cases w <;>
      first | exact False.elim (by revert huv; decide)
            | exact False.elim (by revert hvw; decide)
            | exact OrderMonoidHom.ext fun _ ↦ rfl
  kappaO_sub_bot {u} hu := by cases u with | false => rfl | true => cases hu
  tr_mem_H {u v} huv hv x := by
    cases u with
    | false => cases v with
      | false => exact False.elim (lt_irrefl _ huv)
      | true => exact Subgroup.one_mem (⊥ : Subgroup (Multiplicative ℤ))
    | true => cases v with
      | false => exact False.elim (by cases hv)
      | true => exact False.elim (lt_irrefl _ huv)
  discrete_of_kappaJ {u} hu := by cases u <;> cases hu
  tr_lowerNeighbor_one {u _} hu _ := by cases u <;> cases hu

/-- Pre-chain elements for testing Jenei's literal `(szorzatJOL)` multiplication on
`literalInsertBelowDirectSystem lem4_2_counterBunch true`. -/
inductive LiteralCounterElem : Type
  | botGrp : LiteralCounterElem
  | starGrp : Multiplicative ℤ → LiteralCounterElem
  | trueGrp : Multiplicative ℤ → LiteralCounterElem
  | trueDot : LiteralCounterElem
  deriving DecidableEq

/-- Literal `(szorzatJOL)` multiplication (`IULfp_SSC.tex`, lines 783–795) on the concrete
literal pre-chain `LiteralCounterElem` of `literalInsertBelowDirectSystem lem4_2_counterBunch
true`. -/
def literalSzorzatJOL : LiteralCounterElem → LiteralCounterElem → LiteralCounterElem
  | .starGrp g₁, .trueGrp g₂ => .trueGrp (g₁ * g₂)
  | .trueGrp g₁, .starGrp g₂ => .trueGrp (g₁ * g₂)
  | .starGrp _, .trueDot => .trueDot
  | .trueDot, .starGrp _ => .trueDot
  | .trueGrp g₁, .trueGrp g₂ =>
    if g₁ * g₂ = 1 ∧ ¬ (g₁ = 1 ∧ g₂ = 1) then .trueDot else .trueGrp (g₁ * g₂)
  | .trueGrp g₁, .trueDot => if g₁ = 1 then .trueDot else .trueGrp g₁
  | .trueDot, .trueGrp g₂ => if g₂ = 1 then .trueDot else .trueGrp g₂
  | .trueDot, .trueDot => .trueDot
  | x, .botGrp => x
  | .botGrp, y => y
  | .starGrp g₁, .starGrp g₂ => .starGrp (g₁ * g₂)

/-- Literal direct system `(v1)–(v3)` specialized to `lem4_2_counterBunch` at `true`. -/
def lem4_2_counterDirectSystem : DirectSystem.{0, 0} (InsertBelow Bool true) :=
  literalInsertBelowDirectSystem lem4_2_counterBunch (true : Bool)

/-- **Lemma 4.2 Counterexample (`IULfp_SSC.tex`, lines 1431–1468)**: `ChainCarrier
lem4_2_counterBunch` is a genuine nontrivial odd involutive $\mathrm{FL}_e$-chain with
$v = \mathrm{true} > \bot$, yet literal `(v1)–(v5)` violates `(G3)` because `H_true = ⊥ ≠ ⊤`,
so `(v3)` fails to map `Multiplicative.ofAdd 1` into `⊥` at `.star < .old true`, and even on
well-defined products `(szorzatJOL)` violates associativity:
`(y_\star · y⁻¹) · dot(1) ≠ y_\star · (y⁻¹ · dot(1))`. -/
theorem lem4_2_counterexample :
    Nontrivial (ChainCarrier lem4_2_counterBunch) ∧
      IsOddFLe (ChainCarrier lem4_2_counterBunch) ∧
      IsInvolutiveFLe (ChainCarrier lem4_2_counterBunch) ∧
      IsLinearFLe (ChainCarrier lem4_2_counterBunch) ∧
      ((false : Bool) < true) ∧
      (∃ g : lem4_2_counterBunch.G (true : Bool),
        lem4_2_counterDirectSystem.tr
          (insertBelow_star_le_old.mpr (le_refl (true : Bool))) g ∉
          lem4_2_counterBunch.H (true : Bool) rfl) ∧
      (∃ a b c : LiteralCounterElem,
        literalSzorzatJOL (literalSzorzatJOL a b) c ≠
          literalSzorzatJOL a (literalSzorzatJOL b c)) := by
  refine ⟨⟨⟨⟨(false : Bool), .grp (() : Unit)⟩, ⟨(true : Bool), .grp (1 : Multiplicative ℤ)⟩,
      fun h ↦ Bool.noConfusion (congrArg Sigma.fst h)⟩⟩,
    isOddFLe_chainCarrier_iff.mpr rfl, inferInstance, inferInstance, Bool.false_lt_true,
    ⟨Multiplicative.ofAdd (1 : ℤ), fun hm ↦ ?_⟩, ?_⟩
  · change Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) at hm
    rw [Subgroup.mem_bot] at hm
    exact Int.one_ne_zero (congrArg Multiplicative.toAdd hm)
  · let y : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    refine ⟨.starGrp y, .trueGrp y⁻¹, .trueDot, ?_⟩
    have hy : y * y⁻¹ = 1 := mul_inv_cancel y
    have hyinv : y⁻¹ ≠ 1 := fun h1 ↦ by
      have h0 : (-1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
      omega
    simp [literalSzorzatJOL, hy, hyinv]

end InsertBelowAndLemma42Erratum

end Papers.arxiv_2312_05845
