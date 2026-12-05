module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Decision-List Collapse and Patching

This internal helper module develops the finite-probability random-restriction machinery used to
prove Hahn's restriction lemma for unique-hard-attention transformers (`HahnRestriction.lean`):

- `Extends`, `Refines`, `fixedDom`, `freeDom`, `DependsOn`: partial Boolean assignments and
  variable-dependence predicates on finite index types.
- `pweight`: finite product distribution of i.i.d. `ε`-restrictions (no measure theory needed).
- `dl_collapse`: width-`k` decision list collapse under random `ε`-restrictions.
- `patch_bad_pairs`: deterministic patching of residual bad decision lists.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

variable {U : Type*}

/-- Real indicator taking `1` when `P` holds and `0` otherwise, avoiding `Decidable` instance
pollution in statements. -/
noncomputable def indOneZero (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- Complementary real indicator taking `0` when `P` holds and `1` otherwise. -/
noncomputable def indZeroOne (P : Prop) : ℝ := by
  classical
  exact if P then 0 else 1

theorem indOneZero_of_true {P : Prop} (h : P) : indOneZero P = 1 := by
  classical simp [indOneZero, h]

theorem indOneZero_of_false {P : Prop} (h : ¬ P) : indOneZero P = 0 := by
  classical simp [indOneZero, h]

theorem indZeroOne_of_true {P : Prop} (h : P) : indZeroOne P = 0 := by
  classical simp [indZeroOne, h]

theorem indZeroOne_of_false {P : Prop} (h : ¬ P) : indZeroOne P = 1 := by
  classical simp [indZeroOne, h]

theorem indOneZero_not (P : Prop) : indOneZero (¬ P) = indZeroOne P := by
  classical by_cases h : P <;> simp [indOneZero, indZeroOne, h]

theorem indOneZero_nonneg (P : Prop) : 0 ≤ indOneZero P := by
  classical by_cases h : P <;> simp [indOneZero, h]

theorem indOneZero_add_indZeroOne (P : Prop) : indOneZero P + indZeroOne P = 1 := by
  classical by_cases h : P <;> simp [indOneZero, indZeroOne, h]

theorem indOneZero_congr {P Q : Prop} (h : P ↔ Q) : indOneZero P = indOneZero Q := by
  by_cases hp : P
  · rw [indOneZero_of_true hp, indOneZero_of_true (h.mp hp)]
  · rw [indOneZero_of_false hp, indOneZero_of_false (mt h.mpr hp)]

/-- A partial Boolean assignment `ρ : U → Option Bool` is extended by `x : U → Bool` iff `x`
agrees with `ρ` on every fixed coordinate. -/
@[expose] def Extends (x : U → Bool) (ρ : U → Option Bool) : Prop :=
  ∀ u b, ρ u = some b → x u = b

/-- A partial assignment `ρ'` refines `ρ` if it preserves all assignments made by `ρ`. -/
@[expose] def Refines (ρ' ρ : U → Option Bool) : Prop :=
  ∀ u b, ρ u = some b → ρ' u = some b

theorem Refines.refl (ρ : U → Option Bool) : Refines ρ ρ := fun _ _ h ↦ h

theorem Refines.trans {ρ₁ ρ₂ ρ₃ : U → Option Bool}
    (h₁ : Refines ρ₁ ρ₂) (h₂ : Refines ρ₂ ρ₃) : Refines ρ₁ ρ₃ :=
  fun u b h ↦ h₁ u b (h₂ u b h)

theorem Extends.of_refines {x : U → Bool} {ρ' ρ : U → Option Bool}
    (hx : Extends x ρ') (h : Refines ρ' ρ) : Extends x ρ :=
  fun u b hu ↦ hx u b (h u b hu)

/-- The set of coordinates fixed by `ρ`. -/
@[expose] def fixedDom [Fintype U] (ρ : U → Option Bool) : Finset U :=
  Finset.univ.filter fun u ↦ (ρ u).isSome

/-- The set of coordinates left free by `ρ`. -/
@[expose] def freeDom [Fintype U] (ρ : U → Option Bool) : Finset U :=
  Finset.univ.filter fun u ↦ (ρ u).isNone

theorem mem_fixedDom [Fintype U] {ρ : U → Option Bool} {u : U} :
    u ∈ fixedDom ρ ↔ (ρ u).isSome := by
  simp [fixedDom]

theorem mem_freeDom [Fintype U] {ρ : U → Option Bool} {u : U} :
    u ∈ freeDom ρ ↔ ρ u = none := by
  simp [freeDom]

/-- Under restriction `ρ`, `f : (U → Bool) → β` depends only on `S ⊆ freeDom ρ`. -/
@[expose] def DependsOn [Fintype U] {β : Type*} (ρ : U → Option Bool) (f : (U → Bool) → β)
    (S : Finset U) : Prop :=
  S ⊆ freeDom ρ ∧
    ∀ x y : U → Bool, Extends x ρ → Extends y ρ → (∀ u ∈ S, x u = y u) → f x = f y

/-- Characterization of `DependsOn`. -/
theorem dependsOn_iff [Fintype U] {β : Type*} {ρ : U → Option Bool} {f : (U → Bool) → β}
    {S : Finset U} :
    DependsOn ρ f S ↔
      S ⊆ freeDom ρ ∧
        ∀ x y : U → Bool, Extends x ρ → Extends y ρ → (∀ u ∈ S, x u = y u) → f x = f y :=
  Iff.rfl

/-- Product weight of a random `ε`-restriction on `U`: each coordinate is independently `none`
with weight `1 - ε`, `some false` with weight `ε / 2`, and `some true` with weight `ε / 2`. -/
noncomputable def coordWeight (ε : ℝ) : Option Bool → ℝ
  | none => 1 - ε
  | some _ => ε / 2

theorem coordWeight_none (ε : ℝ) : coordWeight ε none = 1 - ε := by rfl

theorem coordWeight_some (ε : ℝ) (b : Bool) : coordWeight ε (some b) = ε / 2 := by rfl

/-- The all-free restriction fixes no coordinates. -/
theorem fixedDom_const_none [Fintype U] :
    fixedDom (fun _ : U ↦ (none : Option Bool)) = ∅ := by
  ext u
  simp [fixedDom]

/-- Product weight of an `ε`-restriction `ρ` across all coordinates of `U`. -/
noncomputable def pweight [Fintype U] (ε : ℝ) (ρ : U → Option Bool) : ℝ :=
  ∏ u : U, coordWeight ε (ρ u)

theorem pweight_eq [Fintype U] (ε : ℝ) (ρ : U → Option Bool) :
    pweight ε ρ = ∏ u : U, coordWeight ε (ρ u) := by rfl

theorem coordWeight_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (o : Option Bool) :
    0 ≤ coordWeight ε o := by
  cases o <;> simp [coordWeight] <;> linarith

private theorem sum_coordWeight {ε : ℝ} :
    ∑ o : Option Bool, coordWeight ε o = 1 := by
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_singleton,
    coordWeight]
  ring

theorem pweight_nonneg [Fintype U] {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (ρ : U → Option Bool) : 0 ≤ pweight ε ρ :=
  Finset.prod_nonneg fun u _ ↦ coordWeight_nonneg h0 h1 (ρ u)

theorem sum_pweight_eq_one [Fintype U] [DecidableEq U] {ε : ℝ} :
    ∑ ρ : U → Option Bool, pweight ε ρ = 1 := by
  simp only [pweight, ← Fintype.prod_sum, sum_coordWeight, Finset.prod_const_one]

/-- Expected number of fixed coordinates under `pweight ε` equals `ε * |U|`. -/
theorem sum_pweight_fixedCard [Fintype U] [DecidableEq U] {ε : ℝ} :
    ∑ ρ : U → Option Bool, pweight ε ρ * ((fixedDom ρ).card : ℝ) =
      ε * (Fintype.card U : ℝ) := by
  have hcard : ∀ ρ : U → Option Bool,
      ((fixedDom ρ).card : ℝ) = ∑ u : U, if (ρ u).isSome then (1 : ℝ) else 0 := by
    intro ρ
    simp [fixedDom]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle : ∀ u : U,
      (∑ ρ : U → Option Bool, pweight ε ρ * if (ρ u).isSome then (1 : ℝ) else 0) = ε := by
    intro u
    let g : U → Option Bool → ℝ := fun v o ↦
      if v = u then coordWeight ε o * (if o.isSome then 1 else 0) else coordWeight ε o
    have hrewrite : ∀ ρ : U → Option Bool,
        pweight ε ρ * (if (ρ u).isSome then (1 : ℝ) else 0) = ∏ v : U, g v (ρ v) := by
      intro ρ
      rw [pweight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      have hgu : g u (ρ u) = coordWeight ε (ρ u) * (if (ρ u).isSome then 1 else 0) := by
        simp [g]
      have hrest : (∏ x ∈ Finset.univ.erase u, g x (ρ x)) =
          ∏ x ∈ Finset.univ.erase u, coordWeight ε (ρ x) :=
        Finset.prod_congr rfl fun x hx ↦ by simp [g, (Finset.mem_erase.mp hx).1]
      rw [hgu, hrest]
      ring
    simp_rw [hrewrite]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    have hother : (∏ x ∈ Finset.univ.erase u, ∑ o : Option Bool, g x o) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      have hgx : (fun o ↦ g x o) = coordWeight ε := funext fun o ↦ by simp [g, hne]
      rw [hgx, sum_coordWeight]
    rw [hother, mul_one]
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_singleton,
      g, ↓reduceIte, coordWeight, Option.isSome_none, Option.isSome_some,
      mul_zero, mul_one, zero_add]
    ring
  simp_rw [hsingle]
  simp [mul_comm]

/-- Splitting `U → Option Bool` into `V → Option Bool` and `Vᶜ → Option Bool` preserves
`pweight`. -/
private theorem sum_pweight_split [Fintype U] [DecidableEq U] {ε : ℝ} (V : Finset U)
    (F : (U → Option Bool) → ℝ) :
    ∑ ρ : U → Option Bool, pweight ε ρ * F ρ =
      ∑ ρ₁ : {u // u ∈ V} → Option Bool,
        pweight ε ρ₁ *
          ∑ ρ₂ : {u // u ∉ V} → Option Bool,
            pweight ε ρ₂ * F (fun u ↦ if h : u ∈ V then ρ₁ ⟨u, h⟩ else ρ₂ ⟨u, h⟩) := by
  let e : (U → Option Bool) ≃ ({u // u ∈ V} → Option Bool) × ({u // u ∉ V} → Option Bool) :=
    { toFun := fun ρ ↦ (fun u ↦ ρ u.1, fun u ↦ ρ u.1)
      invFun := fun p u ↦ if h : u ∈ V then p.1 ⟨u, h⟩ else p.2 ⟨u, h⟩
      left_inv := fun ρ ↦ funext fun u ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨ρ₁, ρ₂⟩ ↦ Prod.ext (funext fun ⟨u, hu⟩ ↦ by simp [hu])
        (funext fun ⟨u, hu⟩ ↦ by simp [hu]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
  have hw : pweight ε (e.symm (ρ₁, ρ₂)) = pweight ε ρ₁ * pweight ε ρ₂ := by
    simp only [pweight, e, Equiv.coe_fn_symm_mk]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ V)]
    congr 1
    · refine Finset.prod_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨u, hu⟩ _ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
        (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2])
    · refine Finset.prod_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨u, hu⟩ _ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
        (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2])
  rw [hw, mul_assoc]
  rfl

/-- Marginalization over `Vᶜ` for a function depending only on coordinates outside `V`. -/
private theorem sum_pweight_marginal [Fintype U] [DecidableEq U] {ε : ℝ} (V : Finset U)
    (G : ({u // u ∉ V} → Option Bool) → ℝ) :
    ∑ ρ : U → Option Bool, pweight ε ρ * G (fun u ↦ ρ u.1) =
      ∑ ρ₂ : {u // u ∉ V} → Option Bool, pweight ε ρ₂ * G ρ₂ := by
  rw [sum_pweight_split V (fun ρ ↦ G (fun u ↦ ρ u.1))]
  have hinner : ∀ ρ₁ : {u // u ∈ V} → Option Bool,
      (∑ ρ₂ : {u // u ∉ V} → Option Bool,
        pweight ε ρ₂ * G (fun u ↦ if h : u.1 ∈ V then ρ₁ ⟨u.1, h⟩ else ρ₂ ⟨u.1, h⟩)) =
      ∑ ρ₂ : {u // u ∉ V} → Option Bool, pweight ε ρ₂ * G ρ₂ := by
    intro ρ₁
    refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
    congr 2
    funext ⟨u, hu⟩
    simp [hu]
  simp_rw [hinner, ← Finset.sum_mul, sum_pweight_eq_one, one_mul]

/-- Probability under `pweight ε` that a partial assignment `t` is NOT refined by `ρ` is
`1 - (ε / 2) ^ (fixedDom t).card`. -/
private theorem sum_pweight_not_refines [Fintype U] [DecidableEq U] {ε : ℝ}
    (t : U → Option Bool) :
    ∑ ρ : U → Option Bool, pweight ε ρ * indZeroOne (Refines ρ t) =
      1 - (ε / 2) ^ (fixedDom t).card := by
  have hsat : ∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (Refines ρ t) =
      (ε / 2) ^ (fixedDom t).card := by
    let g : U → Option Bool → ℝ := fun u o ↦
      match t u with
      | none => coordWeight ε o
      | some b => if o = some b then coordWeight ε o else 0
    have hrewrite : ∀ ρ : U → Option Bool,
        pweight ε ρ * indOneZero (Refines ρ t) = ∏ u : U, g u (ρ u) := by
      intro ρ
      by_cases href : Refines ρ t
      · rw [indOneZero_of_true href, mul_one, pweight]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        dsimp only [g]
        cases ht : t u with
        | none => rfl
        | some b => simp [href u b ht]
      · rw [indOneZero_of_false href, mul_zero]
        have ⟨u, b, htu, hne⟩ : ∃ u b, t u = some b ∧ ρ u ≠ some b := by
          unfold Refines at href
          push Not at href
          exact href
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        simp [g, htu, hne]
    simp_rw [hrewrite]
    rw [← Fintype.prod_sum g]
    have hfactor : ∀ u : U, (∑ o : Option Bool, g u o) = if (t u).isSome then ε / 2 else 1 := by
      intro u
      cases ht : t u with
      | none =>
        have hgu : (fun o ↦ g u o) = coordWeight ε := funext fun o ↦ by simp [g, ht]
        rw [hgu, sum_coordWeight]
        simp
      | some b => simp [g, ht, coordWeight]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  have hsum_add :
      (∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (Refines ρ t)) +
      (∑ ρ : U → Option Bool, pweight ε ρ * indZeroOne (Refines ρ t)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ ρ : U → Option Bool,
        pweight ε ρ * indOneZero (Refines ρ t) + pweight ε ρ * indZeroOne (Refines ρ t) =
        pweight ε ρ := by
      intro ρ
      rw [← mul_add, indOneZero_add_indZeroOne, mul_one]
    simp_rw [h1, sum_pweight_eq_one]
  linarith

/-- For a list of pairwise-disjoint conjunctions `ts` on `U`, the probability under `pweight ε`
that NONE of `ts` is refined by `ρ` equals `∏ t ∈ ts, (1 - (ε / 2)^|t|)`. -/
private theorem sum_pweight_none_refines_len {ε : ℝ} :
    ∀ (m : ℕ) {U : Type} [Fintype U] [DecidableEq U] (ts : List (U → Option Bool)),
      ts.length = m →
      (ts.Pairwise fun t₁ t₂ ↦ Disjoint (fixedDom t₁) (fixedDom t₂)) →
      ∑ ρ : U → Option Bool,
          pweight ε ρ * indOneZero (∀ t ∈ ts, ¬ Refines ρ t) =
        (ts.map fun t ↦ 1 - (ε / 2) ^ (fixedDom t).card).prod := by
  intro m
  induction m with
  | zero =>
    intro U _ _ ts hlen _
    cases ts with
    | nil =>
      have h1 : ∀ ρ : U → Option Bool, indOneZero (∀ t ∈ ([] : List (U → Option Bool)),
          ¬ Refines ρ t) = 1 := fun _ ↦ indOneZero_of_true (by simp)
      simp_rw [h1, mul_one]
      rw [sum_pweight_eq_one]
      simp
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro U _ _ ts hlen hdisj
    cases ts with
    | nil => simp at hlen
    | cons t₀ rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hdisj
      rcases hdisj with ⟨hdisj0, hdisj_rest⟩
      let V : Finset U := fixedDom t₀
      rw [sum_pweight_split V]
      let t₀' : {u // u ∈ V} → Option Bool := fun u ↦ t₀ u.1
      let rest' : List ({u // u ∉ V} → Option Bool) := rest.map fun t u ↦ t u.1
      have hfixed0 : (fixedDom t₀').card = (fixedDom t₀).card := by
        refine Finset.card_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ⟨⟨u, hu⟩, ?_, rfl⟩)
        exact mem_fixedDom.mpr (by simpa [t₀'] using mem_fixedDom.mp hu)
      have hfixed_rest : ∀ t ∈ rest, (fixedDom (fun u : {x // x ∉ V} ↦ t u.1)).card =
          (fixedDom t).card := by
        intro t ht
        have hd : Disjoint (fixedDom t₀) (fixedDom t) := hdisj0 t ht
        refine Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ mem_fixedDom.mpr (by simpa using mem_fixedDom.mp hu))
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
        have huV : u ∉ V := Finset.disjoint_right.mp hd hu
        exact ⟨⟨u, huV⟩, mem_fixedDom.mpr (by simpa using mem_fixedDom.mp hu), rfl⟩
      have hdisj' : rest'.Pairwise fun t₁ t₂ ↦ Disjoint (fixedDom t₁) (fixedDom t₂) := by
        rw [List.pairwise_map]
        refine hdisj_rest.imp fun {t₁ t₂} hd ↦ ?_
        rw [Finset.disjoint_left] at hd ⊢
        intro ⟨u, hu⟩ h1 h2
        exact hd (mem_fixedDom.mpr (by simpa using mem_fixedDom.mp h1))
          (mem_fixedDom.mpr (by simpa using mem_fixedDom.mp h2))
      have hsplit_cond : ∀ (ρ₁ : {u // u ∈ V} → Option Bool) (ρ₂ : {u // u ∉ V} → Option Bool),
          indOneZero (∀ t ∈ t₀ :: rest,
            ¬ Refines (fun u ↦ if h : u ∈ V then ρ₁ ⟨u, h⟩ else ρ₂ ⟨u, h⟩) t) =
          indZeroOne (Refines ρ₁ t₀') * indOneZero (∀ t' ∈ rest', ¬ Refines ρ₂ t') := by
        intro ρ₁ ρ₂
        let ρ := fun u ↦ if h : u ∈ V then ρ₁ ⟨u, h⟩ else ρ₂ ⟨u, h⟩
        have h0 : Refines ρ t₀ ↔ Refines ρ₁ t₀' := by
          constructor
          · intro h ⟨u, hu⟩ b hb
            have := h u b hb
            simpa [ρ, hu] using this
          · intro h u b hb
            have hu : u ∈ V := mem_fixedDom.mpr (by simp [hb])
            simpa [ρ, hu] using h ⟨u, hu⟩ b hb
        have hr : (∀ t ∈ rest, ¬ Refines ρ t) ↔ (∀ t' ∈ rest', ¬ Refines ρ₂ t') := by
          simp only [rest', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          refine forall₂_congr fun t ht ↦ not_congr ?_
          have hd : Disjoint (fixedDom t₀) (fixedDom t) := hdisj0 t ht
          constructor
          · intro h ⟨u, hu⟩ b hb
            have := h u b hb
            simpa [ρ, hu] using this
          · intro h u b hb
            have hu : u ∉ V := Finset.disjoint_right.mp hd (mem_fixedDom.mpr (by simp [hb]))
            simpa [ρ, hu] using h ⟨u, hu⟩ b hb
        have hall : (∀ t ∈ t₀ :: rest, ¬ Refines ρ t) ↔
            (¬ Refines ρ₁ t₀' ∧ ∀ t' ∈ rest', ¬ Refines ρ₂ t') := by
          rw [List.forall_mem_cons, h0, hr]
        rw [indOneZero_congr hall]
        by_cases h1 : Refines ρ₁ t₀' <;> by_cases h2 : ∀ t' ∈ rest', ¬ Refines ρ₂ t'
        · rw [indOneZero_of_false (by tauto), indZeroOne_of_true h1, zero_mul]
        · rw [indOneZero_of_false (by tauto), indZeroOne_of_true h1, zero_mul]
        · rw [indOneZero_of_true ⟨h1, h2⟩, indZeroOne_of_false h1, indOneZero_of_true h2, mul_one]
        · rw [indOneZero_of_false (by tauto), indZeroOne_of_false h1, indOneZero_of_false h2,
            mul_zero]
      simp_rw [hsplit_cond, ← mul_assoc]
      have hfactor : ∀ ρ₁ : {u // u ∈ V} → Option Bool,
          (∑ ρ₂ : {u // u ∉ V} → Option Bool,
            pweight ε ρ₂ * indZeroOne (Refines ρ₁ t₀') *
              indOneZero (∀ t' ∈ rest', ¬ Refines ρ₂ t')) =
          indZeroOne (Refines ρ₁ t₀') *
            (∑ ρ₂ : {u // u ∉ V} → Option Bool,
              pweight ε ρ₂ * indOneZero (∀ t' ∈ rest', ¬ Refines ρ₂ t')) := by
        intro ρ₁
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ₂ _ ↦ by ring
      simp_rw [hfactor, ← mul_assoc]
      have hlen' : rest'.length = m := by simp [rest', hlen]
      rw [← Finset.sum_mul, sum_pweight_not_refines, hfixed0, ih rest' hlen' hdisj']
      simp only [List.map_cons, List.prod_cons, rest', List.map_map]
      congr 1
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      simp [hfixed_rest t ht]

private theorem sum_pweight_none_refines {U : Type} [Fintype U] [DecidableEq U] {ε : ℝ}
    (ts : List (U → Option Bool))
    (hdisj : ts.Pairwise fun t₁ t₂ ↦ Disjoint (fixedDom t₁) (fixedDom t₂)) :
    ∑ ρ : U → Option Bool,
        pweight ε ρ * indOneZero (∀ t ∈ ts, ¬ Refines ρ t) =
      (ts.map fun t ↦ 1 - (ε / 2) ^ (fixedDom t).card).prod :=
  sum_pweight_none_refines_len ts.length ts rfl hdisj

/-- Evaluate a decision list `L : List (U → Option Bool)` on `x : U → Bool`: returns the index of
the first conjunction satisfied by `x`, or `none` if none holds. -/
noncomputable def dlEval (L : List (U → Option Bool)) (x : U → Bool) : Option ℕ := by
  classical
  exact L.findIdx? fun t ↦ decide (Extends x t)

theorem dlEval_nil (x : U → Bool) : dlEval ([] : List (U → Option Bool)) x = none := by rfl

theorem dlEval_cons_of_extends {t : U → Option Bool} {ts : List (U → Option Bool)}
    {x : U → Bool} (h : Extends x t) : dlEval (t :: ts) x = some 0 := by
  classical
  simp [dlEval, List.findIdx?_cons, h]

theorem dlEval_cons_of_not_extends {t : U → Option Bool} {ts : List (U → Option Bool)}
    {x : U → Bool} (h : ¬ Extends x t) :
    dlEval (t :: ts) x = (dlEval ts x).map Nat.succ := by
  classical
  simp [dlEval, List.findIdx?_cons, h]

theorem dlEval_eq_some_iff (L : List (U → Option Bool)) (x : U → Bool) (idx : ℕ) :
    dlEval L x = some idx ↔
      ∃ h : idx < L.length, Extends x L[idx] ∧ ∀ j (hj : j < idx), ¬ Extends x L[j] := by
  induction L generalizing idx with
  | nil => simp [dlEval_nil]
  | cons t ts ih =>
    cases idx with
    | zero =>
      by_cases h : Extends x t
      · rw [dlEval_cons_of_extends h]
        simp only [true_iff]
        exact ⟨Nat.zero_lt_succ _, h, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      · rw [dlEval_cons_of_not_extends h]
        simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false,
          false_iff, not_exists]
        intro _ ⟨ht, _⟩
        exact h ht
    | succ k =>
      by_cases h : Extends x t
      · rw [dlEval_cons_of_extends h]
        simp only [Option.some.injEq, Nat.zero_ne_add_one, false_iff, not_exists]
        intro _ ⟨_, hbef⟩
        exact hbef 0 (Nat.zero_lt_succ k) h
      · rw [dlEval_cons_of_not_extends h]
        simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right, ih]
        constructor
        · rintro ⟨hlt, hget, hbef⟩
          refine ⟨Nat.succ_lt_succ hlt, hget, fun j hj ↦ ?_⟩
          cases j with
          | zero => exact h
          | succ j' => exact hbef j' (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hlt, hget, hbef⟩
          exact ⟨Nat.lt_of_succ_lt_succ hlt, hget,
            fun j' hj' ↦ hbef (j' + 1) (Nat.succ_lt_succ hj')⟩

theorem dlEval_eq_none_iff (L : List (U → Option Bool)) (x : U → Bool) :
    dlEval L x = none ↔ ∀ t ∈ L, ¬ Extends x t := by
  induction L with
  | nil => simp [dlEval_nil]
  | cons t ts ih =>
    by_cases h : Extends x t
    · rw [dlEval_cons_of_extends h]
      simp only [reduceCtorEq, false_iff]
      intro hall
      exact hall t List.mem_cons_self h
    · rw [dlEval_cons_of_not_extends h]
      simp only [Option.map_eq_none_iff, ih, List.forall_mem_cons, h, not_false_eq_true, true_and]

/-- Greedy extraction of up to `m` pairwise-disjoint nonempty conjunctions from `L`, returning
`(prefixBeforeLast, disjointSelected)`. -/
private def greedyDisjoint [Fintype U] [DecidableEq U] (used : Finset U) :
    ℕ → List (U → Option Bool) → List (U → Option Bool) × List (U → Option Bool)
  | 0, _ => ([], [])
  | _, [] => ([], [])
  | m + 1, t :: ts =>
    if Disjoint used (fixedDom t) then
      let (pref, sel) := greedyDisjoint (used ∪ fixedDom t) m ts
      (t :: pref, t :: sel)
    else
      let (pref, sel) := greedyDisjoint used (m + 1) ts
      (t :: pref, sel)

private theorem greedyDisjoint_spec [Fintype U] [DecidableEq U] :
    ∀ (m : ℕ) (used : Finset U) (L : List (U → Option Bool)),
      let res := greedyDisjoint used m L
      res.1 <+: L ∧
      res.2.Pairwise (fun t₁ t₂ ↦ Disjoint (fixedDom t₁) (fixedDom t₂)) ∧
      (∀ t ∈ res.2, Disjoint used (fixedDom t) ∧ t ∈ res.1) ∧
      (∀ t ∈ res.1, (fixedDom t).Nonempty →
        ∃ u ∈ used ∪ res.2.foldr (fun s acc ↦ fixedDom s ∪ acc) ∅, u ∈ fixedDom t) ∧
      (res.2.length = m ∨ res.1 = L) := by
  intro m
  induction m with
  | zero =>
    intro used L
    simp only [greedyDisjoint]
    exact ⟨List.nil_prefix, List.Pairwise.nil, by simp, by simp, Or.inl (by simp)⟩
  | succ m ih =>
    intro used L
    induction L with
    | nil =>
      simp only [greedyDisjoint]
      exact ⟨List.nil_prefix, List.Pairwise.nil, by simp, by simp, Or.inr trivial⟩
    | cons t ts ihL =>
      simp only [greedyDisjoint]
      split_ifs with hd
      · have hspec := ih (used ∪ fixedDom t) ts
        rcases hspec with ⟨hpref, hpw, hsel, hhit, hlen⟩
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun s hs ↦ ?_, hpw⟩
          have hdu := (hsel s hs).1
          exact Disjoint.mono_left Finset.subset_union_right hdu
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ⟨hd, List.mem_cons_self⟩
          · exact ⟨Disjoint.mono_left Finset.subset_union_left (hsel s hs).1,
              List.mem_cons_of_mem t (hsel s hs).2⟩
        · intro s hs hne
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · obtain ⟨u, hu⟩ := hne
            exact ⟨u, Finset.mem_union_right _ (Finset.mem_union_left _ hu), hu⟩
          · obtain ⟨u, hu1, hu2⟩ := hhit s hs hne
            refine ⟨u, ?_, hu2⟩
            simp only [List.foldr_cons, Finset.mem_union] at hu1 ⊢
            tauto
        · rcases hlen with hlen | heq
          · exact Or.inl (by simp [hlen])
          · exact Or.inr (by simp [heq])
      · rcases ihL with ⟨hpref, hpw, hsel, hhit, hlen⟩
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, hpw, ?_, ?_, ?_⟩
        · intro s hs
          exact ⟨(hsel s hs).1, List.mem_cons_of_mem t (hsel s hs).2⟩
        · intro s hs hne
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · rw [Finset.not_disjoint_iff] at hd
            obtain ⟨u, hu1, hu2⟩ := hd
            exact ⟨u, Finset.mem_union_left _ hu1, hu2⟩
          · exact hhit s hs hne
        · rcases hlen with hlen | heq
          · exact Or.inl hlen
          · exact Or.inr (by simp [heq])

/-- Truncate a decision list right before the first empty conjunction (width 0). -/
private noncomputable def dropFromEmpty [Fintype U] :
    List (U → Option Bool) → List (U → Option Bool)
  | [] => []
  | t :: ts => by
      classical
      exact if fixedDom t = ∅ then [] else t :: dropFromEmpty ts

private theorem dropFromEmpty_spec [Fintype U] (L : List (U → Option Bool)) :
    (∀ t ∈ dropFromEmpty L, (fixedDom t).Nonempty) ∧
    (dropFromEmpty L <+: L) ∧
    (∀ x y : U → Bool, dlEval (dropFromEmpty L) x = dlEval (dropFromEmpty L) y →
      dlEval L x = dlEval L y) := by
  classical
  induction L with
  | nil => exact ⟨by simp [dropFromEmpty], List.nil_prefix, fun _ _ h ↦ h⟩
  | cons t ts ih =>
    rcases ih with ⟨hne, hpref, heval⟩
    simp only [dropFromEmpty]
    split_ifs with he
    · refine ⟨by simp, List.nil_prefix, fun x y _ ↦ ?_⟩
      have hx : Extends x t := fun u b hb ↦ by
        have : u ∈ fixedDom t := mem_fixedDom.mpr (by simp [hb])
        rw [he] at this
        exact absurd this (Finset.notMem_empty u)
      have hy : Extends y t := fun u b hb ↦ by
        have : u ∈ fixedDom t := mem_fixedDom.mpr (by simp [hb])
        rw [he] at this
        exact absurd this (Finset.notMem_empty u)
      rw [dlEval_cons_of_extends hx, dlEval_cons_of_extends hy]
    · refine ⟨?_, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, fun x y hxy ↦ ?_⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Finset.nonempty_iff_ne_empty.mpr he
        · exact hne s hs
      · by_cases hxt : Extends x t <;> by_cases hyt : Extends y t
        · rw [dlEval_cons_of_extends hxt, dlEval_cons_of_extends hyt]
        · rw [dlEval_cons_of_extends hxt, dlEval_cons_of_not_extends hyt] at hxy
          cases h : dlEval (dropFromEmpty ts) y <;> simp [h] at hxy
        · rw [dlEval_cons_of_not_extends hxt, dlEval_cons_of_extends hyt] at hxy
          cases h : dlEval (dropFromEmpty ts) x <;> simp [h] at hxy
        · rw [dlEval_cons_of_not_extends hxt, dlEval_cons_of_not_extends hyt] at hxy ⊢
          have hsub : dlEval (dropFromEmpty ts) x = dlEval (dropFromEmpty ts) y := by
            cases h1 : dlEval (dropFromEmpty ts) x <;> cases h2 : dlEval (dropFromEmpty ts) y <;>
              simp_all
          exact congrArg (Option.map Nat.succ) (heval x y hsub)

/-- Prefix truncation lemma for `dlEval`: if `P <+: L` and some `t ∈ P` holds on `x`, then
`dlEval L x = dlEval P x`. -/
private theorem dlEval_prefix_eq {P L : List (U → Option Bool)} (hP : P <+: L)
    {x : U → Bool} (hsat : ∃ t ∈ P, Extends x t) :
    dlEval L x = dlEval P x := by
  obtain ⟨Q, rfl⟩ := hP
  induction P with
  | nil => simp at hsat
  | cons t ts ih =>
    rw [List.cons_append]
    by_cases hxt : Extends x t
    · rw [dlEval_cons_of_extends hxt, dlEval_cons_of_extends hxt]
    · rw [dlEval_cons_of_not_extends hxt, dlEval_cons_of_not_extends hxt]
      have hsat' : ∃ s ∈ ts, Extends x s := by
        obtain ⟨s, hs, hxs⟩ := hsat
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd hxs hxt
        · exact ⟨s, hs', hxs⟩
      exact congrArg (Option.map Nat.succ) (ih hsat')

/-- Restricting a decision list `L` by a fixed assignment `τ : V → Bool` on `V`: keep terms
consistent with `τ`, restricted to `U \ V`. -/
private noncomputable def restrictList (V : Finset U)
    (τ : {u // u ∈ V} → Bool) (L : List (U → Option Bool)) :
    List ({u // u ∉ V} → Option Bool) := by
  classical
  exact (L.filter fun t ↦ decide (∀ u : {u // u ∈ V}, ∀ b, t u.1 = some b → τ u = b)).map
    fun t u ↦ t u.1

private theorem dlEval_eq_of_restrictList (V : Finset U)
    (τ : {u // u ∈ V} → Bool) (L : List (U → Option Bool))
    {x y : U → Bool} (hxV : ∀ u : {u // u ∈ V}, x u.1 = τ u)
    (hyV : ∀ u : {u // u ∈ V}, y u.1 = τ u)
    (heq : dlEval (restrictList V τ L) (fun u ↦ x u.1) =
           dlEval (restrictList V τ L) (fun u ↦ y u.1)) :
    dlEval L x = dlEval L y := by
  classical
  induction L with
  | nil => rfl
  | cons t ts ih =>
    have hcons : ∀ z : U → Bool, (∀ u : {u // u ∈ V}, z u.1 = τ u) →
        (Extends z t ↔
          (∀ u : {u // u ∈ V}, ∀ b, t u.1 = some b → τ u = b) ∧
          Extends (fun u : {u // u ∉ V} ↦ z u.1) (fun u ↦ t u.1)) := by
      intro z hz
      constructor
      · intro hzt
        exact ⟨fun u b hb ↦ (hz u).symm.trans (hzt u.1 b hb), fun u b hb ↦ hzt u.1 b hb⟩
      · rintro ⟨h1, h2⟩ u b hb
        by_cases hu : u ∈ V
        · exact (hz ⟨u, hu⟩).trans (h1 ⟨u, hu⟩ b hb)
        · exact h2 ⟨u, hu⟩ b hb
    by_cases hc : ∀ u : {u // u ∈ V}, ∀ b, t u.1 = some b → τ u = b
    · have hr : restrictList V τ (t :: ts) = (fun u ↦ t u.1) :: restrictList V τ ts := by
        simp only [restrictList, List.filter_cons, decide_eq_true hc, ↓reduceIte, List.map_cons]
      rw [hr] at heq
      have hxe : Extends x t ↔ Extends (fun u : {u // u ∉ V} ↦ x u.1) (fun u ↦ t u.1) :=
        ⟨fun h ↦ ((hcons x hxV).mp h).2, fun h ↦ (hcons x hxV).mpr ⟨hc, h⟩⟩
      have hye : Extends y t ↔ Extends (fun u : {u // u ∉ V} ↦ y u.1) (fun u ↦ t u.1) :=
        ⟨fun h ↦ ((hcons y hyV).mp h).2, fun h ↦ (hcons y hyV).mpr ⟨hc, h⟩⟩
      by_cases hx1 : Extends (fun u : {u // u ∉ V} ↦ x u.1) (fun u ↦ t u.1) <;>
        by_cases hy1 : Extends (fun u : {u // u ∉ V} ↦ y u.1) (fun u ↦ t u.1)
      · rw [dlEval_cons_of_extends (hxe.mpr hx1), dlEval_cons_of_extends (hye.mpr hy1)]
      · rw [dlEval_cons_of_extends hx1, dlEval_cons_of_not_extends hy1] at heq
        cases h : dlEval (restrictList V τ ts) (fun u ↦ y u.1) <;> simp [h] at heq
      · rw [dlEval_cons_of_not_extends hx1, dlEval_cons_of_extends hy1] at heq
        cases h : dlEval (restrictList V τ ts) (fun u ↦ x u.1) <;> simp [h] at heq
      · rw [dlEval_cons_of_not_extends hx1, dlEval_cons_of_not_extends hy1] at heq
        rw [dlEval_cons_of_not_extends (hxe.not.mpr hx1),
          dlEval_cons_of_not_extends (hye.not.mpr hy1)]
        have hsub : dlEval (restrictList V τ ts) (fun u ↦ x u.1) =
            dlEval (restrictList V τ ts) (fun u ↦ y u.1) := by
          cases h1 : dlEval (restrictList V τ ts) (fun u ↦ x u.1) <;>
            cases h2 : dlEval (restrictList V τ ts) (fun u ↦ y u.1) <;>
            simp_all
        exact congrArg (Option.map Nat.succ) (ih hsub)
    · have hr : restrictList V τ (t :: ts) = restrictList V τ ts := by
        simp only [restrictList, List.filter_cons, decide_eq_false hc, Bool.false_eq_true,
          ↓reduceIte]
      rw [hr] at heq
      have hxn : ¬ Extends x t := fun h ↦ hc ((hcons x hxV).mp h).1
      have hyn : ¬ Extends y t := fun h ↦ hc ((hcons y hyV).mp h).1
      rw [dlEval_cons_of_not_extends hxn, dlEval_cons_of_not_extends hyn]
      exact congrArg (Option.map Nat.succ) (ih heq)

/-- **Width-`k` Decision List Collapse**: under an i.i.d. `ε`-restriction on `U`, any width-`≤ k`
decision list depends on at most `K(k, ε, δ)` unfixed variables with probability at least
`1 - δ`. -/
theorem dl_collapse (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ {δ : ℝ}, 0 < δ → ∃ K : ℕ,
      ∀ {U : Type} [Fintype U] [DecidableEq U] (L : List (U → Option Bool)),
        (∀ t ∈ L, (fixedDom t).card ≤ k) →
        ∑ ρ : U → Option Bool,
          pweight ε ρ *
            indZeroOne (∃ S : Finset U, S.card ≤ K ∧ DependsOn ρ (dlEval L) S) ≤ δ := by
  induction k with
  | zero =>
    intro δ hδ
    refine ⟨0, fun {U} _ _ L hL ↦ ?_⟩
    have hconst : ∀ x y : U → Bool, dlEval L x = dlEval L y := by
      intro x y
      induction L with
      | nil => rfl
      | cons t ts _ =>
        have hc : fixedDom t = ∅ :=
          Finset.card_eq_zero.mp (Nat.le_zero.mp (hL t List.mem_cons_self))
        have hxt : Extends x t := fun u b hb ↦
          absurd (hc ▸ mem_fixedDom.mpr (by simp [hb])) (Finset.notMem_empty u)
        have hyt : Extends y t := fun u b hb ↦
          absurd (hc ▸ mem_fixedDom.mpr (by simp [hb])) (Finset.notMem_empty u)
        rw [dlEval_cons_of_extends hxt, dlEval_cons_of_extends hyt]
    have hall : ∀ ρ : U → Option Bool,
        indZeroOne (∃ S : Finset U, S.card ≤ 0 ∧ DependsOn ρ (dlEval L) S) = 0 := fun ρ ↦
      indZeroOne_of_true ⟨∅, le_rfl, Finset.empty_subset _, fun x y _ _ _ ↦ hconst x y⟩
    simp_rw [hall, mul_zero, Finset.sum_const_zero]
    exact le_of_lt hδ
  | succ k ih =>
    intro δ hδ
    have hbase_lt : (ε / 2) ^ (k + 1) < 1 :=
      pow_lt_one₀ (by positivity) (by linarith) (Nat.succ_ne_zero k)
    have hq_nonneg : 0 ≤ 1 - (ε / 2) ^ (k + 1) := by linarith
    have hq_lt : 1 - (ε / 2) ^ (k + 1) < 1 := by
      have hpos : 0 < (ε / 2) ^ (k + 1) := by positivity
      linarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity) hq_lt
    let M : ℕ := m * (k + 1)
    let δ' : ℝ := (δ / 2) / ((2 : ℝ) ^ M)
    have hδ' : 0 < δ' := by positivity
    obtain ⟨K₀, hK₀⟩ := ih hδ'
    refine ⟨M + 2 ^ M * K₀, fun {U} _ _ L hL ↦ ?_⟩
    let L' := dropFromEmpty L
    obtain ⟨hL'_ne, hL'_pref, hL'_eval⟩ := dropFromEmpty_spec L
    have hL'_width : ∀ t ∈ L', (fixedDom t).card ≤ k + 1 :=
      fun t ht ↦ hL t (hL'_pref.subset ht)
    let res := greedyDisjoint (∅ : Finset U) m L'
    let P := res.1
    let sel := res.2
    obtain ⟨hP_pref, hsel_pw, hsel_mem, hP_hit, hsel_len⟩ :=
      greedyDisjoint_spec m (∅ : Finset U) L'
    let V : Finset U := sel.foldr (fun s acc ↦ fixedDom s ∪ acc) ∅
    have hsel_le : sel.length ≤ m := by
      have hcard_sel : ∀ (m' : ℕ) (used : Finset U) (ls : List (U → Option Bool)),
          (greedyDisjoint used m' ls).2.length ≤ m' := by
        intro m'
        induction m' with
        | zero => intro _ _; simp [greedyDisjoint]
        | succ m' ihm' =>
          intro used ls
          induction ls with
          | nil => simp [greedyDisjoint]
          | cons t ts ihts =>
            simp only [greedyDisjoint]
            split_ifs
            · exact Nat.succ_le_succ (ihm' _ _)
            · exact ihts
      exact hcard_sel m ∅ L'
    have hV_card : V.card ≤ M := by
      have hfold : ∀ (ls : List (U → Option Bool)),
          (∀ t ∈ ls, (fixedDom t).card ≤ k + 1) →
          (ls.foldr (fun s acc ↦ fixedDom s ∪ acc) ∅).card ≤ ls.length * (k + 1) := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons t ts ihts =>
          simp only [List.foldr_cons, List.length_cons]
          have h1 := Finset.card_union_le (fixedDom t)
            (ts.foldr (fun s acc ↦ fixedDom s ∪ acc) ∅)
          have h2 := hls t List.mem_cons_self
          have h3 := ihts fun s hs ↦ hls s (List.mem_cons_of_mem t hs)
          linarith [Nat.succ_mul ts.length (k + 1)]
      have hsel_w : ∀ t ∈ sel, (fixedDom t).card ≤ k + 1 :=
        fun t ht ↦ hL'_width t (hP_pref.subset (hsel_mem t ht).2)
      exact (hfold sel hsel_w).trans (Nat.mul_le_mul_right (k + 1) hsel_le)
    have hrest_width : ∀ (τ : {u // u ∈ V} → Bool), ∀ t' ∈ restrictList V τ P,
        (fixedDom t').card ≤ k := by
      intro τ t' ht'
      simp only [restrictList, List.mem_map, List.mem_filter] at ht'
      obtain ⟨t, ⟨htP, _⟩, rfl⟩ := ht'
      have hne := hL'_ne t (hP_pref.subset htP)
      obtain ⟨u₀, hu₀V, hu₀t⟩ := hP_hit t htP hne
      simp only [Finset.empty_union] at hu₀V
      have hcard_lt : (fixedDom (fun u : {x // x ∉ V} ↦ t u.1)).card < (fixedDom t).card := by
        have hsub : (fixedDom (fun u : {x // x ∉ V} ↦ t u.1)).map
            ⟨Subtype.val, Subtype.val_injective⟩ ⊂ fixedDom t := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u₀, hu₀t, fun hm ↦ by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hm
              obtain ⟨⟨v, hv⟩, _, hvu⟩ := hm
              rw [show v = u₀ from hvu] at hv
              exact hv hu₀V⟩
          · intro u hu
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu
            obtain ⟨⟨v, _⟩, hv, rfl⟩ := hu
            exact mem_fixedDom.mpr (by simpa using mem_fixedDom.mp hv)
        simpa [Finset.card_map] using Finset.card_lt_card hsub
      have hw := hL'_width t (hP_pref.subset htP)
      omega
    let badE (ρ : U → Option Bool) : Prop :=
      P ≠ L' ∧ ∀ t ∈ sel, ¬ Refines ρ t
    let badTau (τ : {u // u ∈ V} → Bool) (ρ : U → Option Bool) : Prop :=
      ¬ ∃ S : Finset {u // u ∉ V}, S.card ≤ K₀ ∧
        DependsOn (fun u ↦ ρ u.1) (dlEval (restrictList V τ P)) S
    have hgood_imp : ∀ ρ : U → Option Bool, ¬ badE ρ → (∀ τ, ¬ badTau τ ρ) →
        ∃ S : Finset U, S.card ≤ M + 2 ^ M * K₀ ∧ DependsOn ρ (dlEval L) S := by
      intro ρ hE hT
      have hchoose : ∀ τ : {u // u ∈ V} → Bool,
          ∃ S : Finset {u // u ∉ V}, S.card ≤ K₀ ∧
            DependsOn (fun u ↦ ρ u.1) (dlEval (restrictList V τ P)) S := fun τ ↦ by
        have := hT τ
        dsimp only [badTau] at this
        push Not at this
        exact this
      choose Sτ hSτ_card hSτ_dep using hchoose
      let liftS (τ : {u // u ∈ V} → Bool) : Finset U :=
        (Sτ τ).map ⟨Subtype.val, Subtype.val_injective⟩
      let S : Finset U := (V ∩ freeDom ρ) ∪ Finset.univ.biUnion liftS
      refine ⟨S, ?_, ?_, ?_⟩
      · have h1 : (V ∩ freeDom ρ).card ≤ M :=
          (Finset.card_le_card Finset.inter_subset_left).trans hV_card
        have h2 : (Finset.univ.biUnion liftS).card ≤ 2 ^ M * K₀ := by
          calc (Finset.univ.biUnion liftS).card
            _ ≤ ∑ τ : {u // u ∈ V} → Bool, (liftS τ).card := Finset.card_biUnion_le
            _ ≤ ∑ _τ : {u // u ∈ V} → Bool, K₀ :=
                Finset.sum_le_sum fun τ _ ↦ by simpa [liftS] using hSτ_card τ
            _ = 2 ^ V.card * K₀ := by simp
            _ ≤ 2 ^ M * K₀ :=
                Nat.mul_le_mul_right K₀ (Nat.pow_le_pow_right (by norm_num) hV_card)
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      · refine Finset.union_subset Finset.inter_subset_right ?_
        refine Finset.biUnion_subset.mpr fun τ _ u hu ↦ ?_
        simp only [liftS, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
        obtain ⟨⟨v, hv⟩, hvS, rfl⟩ := hu
        exact mem_freeDom.mpr (by simpa using mem_freeDom.mp ((hSτ_dep τ).1 hvS))
      · intro x y hx hy hxy
        apply hL'_eval
        have hxV_eq_yV : ∀ u : {u // u ∈ V}, x u.1 = y u.1 := by
          intro ⟨u, hu⟩
          cases hρu : ρ u with
          | none =>
            exact hxy u (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hu, mem_freeDom.mpr hρu⟩))
          | some b => rw [hx u b hρu, hy u b hρu]
        let τ : {u // u ∈ V} → Bool := fun u ↦ x u.1
        have hPeq : dlEval P x = dlEval P y := by
          apply dlEval_eq_of_restrictList V τ P (fun _ ↦ rfl) (fun u ↦ (hxV_eq_yV u).symm)
          apply (hSτ_dep τ).2 (fun u ↦ x u.1) (fun u ↦ y u.1)
          · exact fun u b hb ↦ hx u.1 b hb
          · exact fun u b hb ↦ hy u.1 b hb
          · intro u hu
            exact hxy u.1 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ,
                Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩))
        by_cases hPL : P = L'
        · dsimp only [L'] at hPL
          rw [← hPL]
          exact hPeq
        · have hsat_sel : ∃ t ∈ sel, Refines ρ t := by
            by_contra hall
            push Not at hall
            exact hE ⟨hPL, hall⟩
          obtain ⟨t, ht_sel, hρt⟩ := hsat_sel
          have htP : t ∈ P := (hsel_mem t ht_sel).2
          rw [dlEval_prefix_eq hP_pref ⟨t, htP, hx.of_refines hρt⟩,
              dlEval_prefix_eq hP_pref ⟨t, htP, hy.of_refines hρt⟩]
          exact hPeq
    have hprobE :
        ∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (badE ρ) ≤ δ / 2 := by
      by_cases hPL : P = L'
      · have h0 : ∀ ρ, indOneZero (badE ρ) = 0 := fun _ ↦
          indOneZero_of_false fun h ↦ h.1 hPL
        simp [h0, le_of_lt (show 0 < δ / 2 by positivity)]
      · have hlen_m : sel.length = m := by
          rcases hsel_len with h | h
          · exact h
          · exact absurd h hPL
        have heq_if : ∀ ρ : U → Option Bool,
            indOneZero (badE ρ) = indOneZero (∀ t ∈ sel, ¬ Refines ρ t) := fun ρ ↦
          indOneZero_congr (by simp [badE, hPL])
        simp_rw [heq_if]
        rw [sum_pweight_none_refines sel hsel_pw]
        have hprod_le : (sel.map fun t ↦ 1 - (ε / 2) ^ (fixedDom t).card).prod ≤
            (1 - (ε / 2) ^ (k + 1)) ^ sel.length := by
          have hgen : ∀ ls : List (U → Option Bool),
              (∀ t ∈ ls, (fixedDom t).card ≤ k + 1) →
              (ls.map fun t ↦ 1 - (ε / 2) ^ (fixedDom t).card).prod ≤
                (1 - (ε / 2) ^ (k + 1)) ^ ls.length := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons t ts ihts =>
              simp only [List.map_cons, List.prod_cons, List.length_cons]
              rw [pow_succ']
              have ht1 : 1 - (ε / 2) ^ (fixedDom t).card ≤ 1 - (ε / 2) ^ (k + 1) := by
                have hp : (ε / 2) ^ (k + 1) ≤ (ε / 2) ^ (fixedDom t).card :=
                  pow_le_pow_of_le_one (by positivity) (by linarith) (hls t List.mem_cons_self)
                linarith
              have hts0 : 0 ≤ (ts.map fun t ↦ 1 - (ε / 2) ^ (fixedDom t).card).prod :=
                List.prod_nonneg fun r hr ↦ by
                  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
                  have hp := pow_le_one₀ (by positivity) (show ε / 2 ≤ 1 by linarith)
                    (n := (fixedDom s).card)
                  linarith
              exact mul_le_mul ht1 (ihts fun s hs ↦ hls s (List.mem_cons_of_mem t hs))
                hts0 hq_nonneg
          exact hgen sel fun t ht ↦ hL'_width t (hP_pref.subset (hsel_mem t ht).2)
        rw [hlen_m] at hprod_le
        exact hprod_le.trans (le_of_lt hm)
    have hprobT : ∀ τ : {u // u ∈ V} → Bool,
        ∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (badTau τ ρ) ≤ δ' := by
      intro τ
      let G : ({u // u ∉ V} → Option Bool) → ℝ := fun ρ₂ ↦
        indZeroOne (∃ S : Finset {u // u ∉ V}, S.card ≤ K₀ ∧
          DependsOn ρ₂ (dlEval (restrictList V τ P)) S)
      have hGeq : ∀ ρ : U → Option Bool, indOneZero (badTau τ ρ) = G (fun u ↦ ρ u.1) := fun ρ ↦
        indOneZero_not _
      simp_rw [hGeq]
      rw [sum_pweight_marginal V G]
      exact hK₀ (restrictList V τ P) (hrest_width τ)
    have hpoint : ∀ ρ : U → Option Bool,
        indZeroOne (∃ S : Finset U, S.card ≤ M + 2 ^ M * K₀ ∧ DependsOn ρ (dlEval L) S) ≤
        indOneZero (badE ρ) + ∑ τ : {u // u ∈ V} → Bool, indOneZero (badTau τ ρ) := by
      intro ρ
      by_cases hgood : ∃ S : Finset U, S.card ≤ M + 2 ^ M * K₀ ∧ DependsOn ρ (dlEval L) S
      · rw [indZeroOne_of_true hgood]
        have h1 : 0 ≤ indOneZero (badE ρ) := indOneZero_nonneg _
        have h2 : 0 ≤ ∑ τ : {u // u ∈ V} → Bool, indOneZero (badTau τ ρ) :=
          Finset.sum_nonneg fun τ _ ↦ indOneZero_nonneg _
        linarith
      · rw [indZeroOne_of_false hgood]
        by_cases hE : badE ρ
        · rw [indOneZero_of_true hE]
          have h2 : 0 ≤ ∑ τ : {u // u ∈ V} → Bool, indOneZero (badTau τ ρ) :=
            Finset.sum_nonneg fun τ _ ↦ indOneZero_nonneg _
          linarith
        · have hex : ∃ τ : {u // u ∈ V} → Bool, badTau τ ρ := by
            by_contra hall
            push Not at hall
            exact hgood (hgood_imp ρ hE hall)
          obtain ⟨τ₀, hτ₀⟩ := hex
          have h1 : 0 ≤ indOneZero (badE ρ) := indOneZero_nonneg _
          have h2 : 1 ≤ ∑ τ : {u // u ∈ V} → Bool, indOneZero (badTau τ ρ) := by
            have hle := Finset.single_le_sum
              (f := fun τ : {u // u ∈ V} → Bool ↦ indOneZero (badTau τ ρ))
              (fun τ _ ↦ indOneZero_nonneg _) (Finset.mem_univ τ₀)
            rw [indOneZero_of_true hτ₀] at hle
            exact hle
          linarith
    calc ∑ ρ : U → Option Bool,
          pweight ε ρ *
            indZeroOne (∃ S : Finset U, S.card ≤ M + 2 ^ M * K₀ ∧ DependsOn ρ (dlEval L) S)
      _ ≤ ∑ ρ : U → Option Bool,
            (pweight ε ρ * indOneZero (badE ρ) +
             ∑ τ : {u // u ∈ V} → Bool, pweight ε ρ * indOneZero (badTau τ ρ)) := by
          refine Finset.sum_le_sum fun ρ _ ↦ ?_
          rw [← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hpoint ρ) (pweight_nonneg hε0 hε1 ρ)
      _ = (∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (badE ρ)) +
          ∑ τ : {u // u ∈ V} → Bool,
            ∑ ρ : U → Option Bool, pweight ε ρ * indOneZero (badTau τ ρ) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ δ / 2 + ∑ _τ : {u // u ∈ V} → Bool, δ' :=
          add_le_add hprobE (Finset.sum_le_sum fun τ _ ↦ hprobT τ)
      _ ≤ δ / 2 + (2 : ℝ) ^ M * δ' := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcardV : ((Fintype.card ({u // u ∈ V} → Bool) : ℕ) : ℝ) ≤ (2 : ℝ) ^ M := by
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
            have : 2 ^ V.card ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hV_card
            exact_mod_cast this
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcardV (le_of_lt hδ'))
      _ = δ := by
          dsimp only [δ']
          field_simp
          ring

/-- Patching lemma: given a finite family of bad pairs each equipped with a list of terms of
width `≤ c` that covers every input extending `ρ₀` with `x|_{D p} = α p`, we can extend `ρ₀` by
fixing at most `c` coordinates per bad pair so that every bad pair becomes constant on its
branch `x|_{D p} = α p`. -/
theorem patch_bad_pairs {n c : ℕ} {ι : Type*}
    (ρ₀ : Fin n → Option Bool)
    (D : ι → Finset (Fin n)) (α : ι → (Fin n → Bool))
    (L : ι → List (Fin n → Option Bool))
    (hL_width : ∀ p : ι, ∀ t ∈ L p, (fixedDom t).card ≤ c)
    (hL_cover : ∀ p : ι, ∀ x : Fin n → Bool, Extends x ρ₀ → (∀ u ∈ D p, x u = α p u) →
      ∃ t ∈ L p, Extends x t)
    (bad : Finset ι) :
    ∃ ρ : Fin n → Option Bool, Refines ρ ρ₀ ∧
      (fixedDom ρ).card ≤ (fixedDom ρ₀).card + bad.card * c ∧
      ∀ p ∈ bad, ∀ x y : Fin n → Bool, Extends x ρ → Extends y ρ →
        (∀ u ∈ D p, x u = α p u) → (∀ u ∈ D p, y u = α p u) →
        dlEval (L p) x = dlEval (L p) y := by
  classical
  induction bad using Finset.induction_on generalizing ρ₀ with
  | empty =>
    exact ⟨ρ₀, Refines.refl ρ₀, by simp, fun p hp ↦ absurd hp (Finset.notMem_empty p)⟩
  | @insert p₀ s hp₀ ih =>
    by_cases hex : ∃ x : Fin n → Bool, Extends x ρ₀ ∧ ∀ u ∈ D p₀, x u = α p₀ u
    · let ach : Finset ℕ := (Finset.range (L p₀).length).filter fun idx ↦
        ∃ x : Fin n → Bool, Extends x ρ₀ ∧ (∀ u ∈ D p₀, x u = α p₀ u) ∧
          dlEval (L p₀) x = some idx
      have hach_ne : ach.Nonempty := by
        obtain ⟨x, hx1, hx2⟩ := hex
        obtain ⟨t, ht, hxt⟩ := hL_cover p₀ x hx1 hx2
        cases hdl : dlEval (L p₀) x with
        | none =>
          exact absurd hxt ((dlEval_eq_none_iff (L p₀) x).mp hdl t ht)
        | some idx =>
          have hlt : idx < (L p₀).length := ((dlEval_eq_some_iff (L p₀) x idx).mp hdl).1
          exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, x, hx1, hx2, hdl⟩⟩
      let idxMin := ach.min' hach_ne
      have hmemMin := Finset.mem_filter.mp (Finset.min'_mem ach hach_ne)
      have hlt : idxMin < (L p₀).length := Finset.mem_range.mp hmemMin.1
      obtain ⟨x₀, hx₀ρ, hx₀D, hx₀dl⟩ := hmemMin.2
      let t₀ : Fin n → Option Bool := (L p₀)[idxMin]
      have ht₀_ext : Extends x₀ t₀ := ((dlEval_eq_some_iff (L p₀) x₀ idxMin).mp hx₀dl).2.1
      let ρ₁ : Fin n → Option Bool := fun u ↦
        match ρ₀ u with
        | some b => some b
        | none => if u ∈ D p₀ then none else t₀ u
      have href₁ : Refines ρ₁ ρ₀ := fun u b hb ↦ by simp [ρ₁, hb]
      have hcard₁ : (fixedDom ρ₁).card ≤ (fixedDom ρ₀).card + c := by
        have hsub : fixedDom ρ₁ ⊆ fixedDom ρ₀ ∪ fixedDom t₀ := by
          intro u hu
          simp only [mem_fixedDom, ρ₁] at hu
          cases hρ : ρ₀ u with
          | some b => exact Finset.mem_union_left _ (mem_fixedDom.mpr (by simp [hρ]))
          | none =>
            simp only [hρ] at hu
            split_ifs at hu
            · simp at hu
            · exact Finset.mem_union_right _ (mem_fixedDom.mpr hu)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (hL_width p₀ t₀ (List.getElem_mem hlt)) _))
      have hcov₁ : ∀ p : ι, ∀ x : Fin n → Bool, Extends x ρ₁ → (∀ u ∈ D p, x u = α p u) →
          ∃ t ∈ L p, Extends x t :=
        fun p x hx hD ↦ hL_cover p x (hx.of_refines href₁) hD
      obtain ⟨ρ, href₂, hcard₂, hbad₂⟩ := ih ρ₁ hcov₁
      refine ⟨ρ, href₂.trans href₁, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hp₀, Nat.succ_mul]
        omega
      · intro p hp x y hx hy hxD hyD
        rcases Finset.mem_insert.mp hp with hp_eq | hp'
        · rw [hp_eq] at hxD hyD ⊢
          have hval : ∀ z : Fin n → Bool, Extends z ρ → (∀ u ∈ D p₀, z u = α p₀ u) →
              dlEval (L p₀) z = some idxMin := by
            intro z hz hzD
            have hzρ₁ : Extends z ρ₁ := hz.of_refines href₂
            have hzρ₀ : Extends z ρ₀ := hzρ₁.of_refines href₁
            have hzt₀ : Extends z t₀ := by
              intro u b hb
              by_cases huD : u ∈ D p₀
              · rw [hzD u huD, ← hx₀D u huD, ht₀_ext u b hb]
              · cases hρu : ρ₀ u with
                | some b' =>
                  have hbb : b' = b := (hx₀ρ u b' hρu).symm.trans (ht₀_ext u b hb)
                  rw [← hbb]
                  exact hzρ₀ u b' hρu
                | none =>
                  have hρ₁u : ρ₁ u = some b := by simp [ρ₁, hρu, huD, hb]
                  exact hzρ₁ u b hρ₁u
            rw [dlEval_eq_some_iff]
            refine ⟨hlt, hzt₀, fun j hj hzj ↦ ?_⟩
            cases hdz : dlEval (L p₀) z with
            | none =>
              exact (dlEval_eq_none_iff (L p₀) z).mp hdz t₀ (List.getElem_mem hlt) hzt₀
            | some idx' =>
              obtain ⟨hlt', _, hbef'⟩ := (dlEval_eq_some_iff (L p₀) z idx').mp hdz
              have hidx'_le : idx' ≤ j := by
                by_contra hgt
                exact hbef' j (by omega) hzj
              have hmem' : idx' ∈ ach :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', z, hzρ₀, hzD, hdz⟩
              have hmin_le : idxMin ≤ idx' := Finset.min'_le ach idx' hmem'
              omega
          rw [hval x hx hxD, hval y hy hyD]
        · exact hbad₂ p hp' x y hx hy hxD hyD
    · obtain ⟨ρ, href, hcard, hbad⟩ := ih ρ₀ hL_cover
      refine ⟨ρ, href, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hp₀, Nat.succ_mul]
        omega
      · intro p hp x y hx hy hxD hyD
        rcases Finset.mem_insert.mp hp with hp_eq | hp'
        · rw [hp_eq] at hxD
          exact absurd ⟨x, hx.of_refines href, hxD⟩ hex
        · exact hbad p hp' x y hx hy hxD hyD

end Papers.arxiv_2310_03817
