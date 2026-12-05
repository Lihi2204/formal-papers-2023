module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.KernelGER
import Mathlib.Tactic.Linarith

/-!
# Partial Simulation of `RAT⁻` by `BC⁻`

Formalization of Section 4 (Definition 38, minimally satisfying assignments `μ(Γ)`, `s(Γ)`,
Example 39, Theorem 40, and full `RAT⁻` to `BC⁻` proof translation) of Yolcu and Heule,
*Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023.

## Main definitions

* `nonBlockingCNF`: the nonblocking CNF `NB_p^Γ(C)` (Definition 38).
* `PartialAssign.StrictExtends`, `PartialAssign.ModelsMin`, `minSatClauses`: minimally satisfying
  assignments `α ⊨_min Γ` and `μ(Γ) = { E | Ē ⊨_min Γ }`.
* `simCost`: the simulation cost `s(Γ) = |μ(Γ)| + size_Res(Γ ∪ μ(Γ))`.

## Main results

* `disjoint_vars_nonBlockingCNF`: `var(NB_p^Γ(C)) ∩ var(C) = ∅`.
* `minSatClauses_antichain`, `not_satisfiable_union_minSatClauses`, `example39_minSatClauses`:
  antichain property, unsatisfiability of `Γ ∪ μ(Γ)`, and Example 39.
* `theorem40_rat_to_bcMinus_deriv`: Theorem 40 converting a single `RAT⁻` inference into a `BC⁻`
  derivation of length at most `|NB_p^Γ(C)| (|var(Γ)| + 1) + s(NB_p^Γ(C))`.
* `exists_bcMinus_of_ratMinus`: full `RAT⁻` to `BC⁻` proof translation (Section 4).
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Nonblocking CNF (Definition 38) -/

/-- The nonblocking CNF `NB_p^Γ(C)` of a clause `C` for `p ∈ C` with respect to `Γ`
(Definition 38). -/
def nonBlockingCNF {V : Type*} [DecidableEq V] (Γ : CNF V) (p : Literal V) (C : Clause V) :
    CNF V :=
  ((CNF.proj (litNeg p) Γ).filter fun D => ¬ IsTautological (C.lits.erase p ∪ D.lits)).image
    fun D => D.subclause (D.lits \ C.lits) Finset.sdiff_subset

theorem mem_nonBlockingCNF {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C E : Clause V} :
    E ∈ nonBlockingCNF Γ p C ↔
      ∃ D ∈ CNF.proj (litNeg p) Γ,
        ¬ IsTautological (C.lits.erase p ∪ D.lits) ∧
        D.subclause (D.lits \ C.lits) Finset.sdiff_subset = E := by
  simp only [nonBlockingCNF, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem vars_nonBlockingCNF_subset {V : Type*} [DecidableEq V] (Γ : CNF V) (p : Literal V)
    (C : Clause V) : (nonBlockingCNF Γ p C).vars ⊆ Γ.vars := by
  intro v hv
  obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hv
  obtain ⟨D, hD, -, rfl⟩ := mem_nonBlockingCNF.1 hE
  have hvD : v ∈ D.vars := Clause.vars_mono (by simp) hvE
  exact CNF.vars_proj_subset (litNeg p) Γ (CNF.mem_vars.2 ⟨D, hD, hvD⟩)

theorem disjoint_vars_nonBlockingCNF {V : Type*} [DecidableEq V] (Γ : CNF V) (p : Literal V)
    (C : Clause V) : Disjoint (nonBlockingCNF Γ p C).vars C.vars := by
  refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
  obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hv1
  obtain ⟨D, hD, hnt, rfl⟩ := mem_nonBlockingCNF.1 hE
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hvE
  rw [Clause.lits_subclause, Finset.mem_sdiff] at hb
  obtain ⟨c, hc⟩ := Clause.mem_vars.1 hv2
  have hbc : b ≠ c := fun he => hb.2 (he ▸ hc)
  have hcb : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
  subst hcb
  by_cases hpc : (v, !b) = p
  · obtain ⟨F, -, -, rfl⟩ := CNF.mem_proj.1 hD
    have hEq : (v, b) = litNeg p := by rw [← hpc]; simp
    have hmem : litNeg p ∈ (F.erase (litNeg p)).lits := hEq ▸ hb.1
    rw [Clause.lits_erase] at hmem
    exact (Finset.mem_erase.1 hmem).1 rfl
  · exact hnt ⟨(v, b), Finset.mem_union_right _ hb.1,
      Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpc, hc⟩)⟩

theorem nonBlockingCNF_eq_of_proj_eq {V : Type*} [DecidableEq V] {Γ Ψ : CNF V} {p : Literal V}
    {C : Clause V} (h : CNF.proj (litNeg p) Ψ = CNF.proj (litNeg p) Γ) :
    nonBlockingCNF Ψ p C = nonBlockingCNF Γ p C := by
  simp [nonBlockingCNF, h]

/-! ### Minimally Satisfying Assignments `μ(Γ)` and Simulation Cost `s(Γ)` -/

/-- `α` strictly extends `β` as a partial assignment (`β ⊊ α`). -/
def PartialAssign.StrictExtends {V : Type*} (α β : PartialAssign V) : Prop :=
  α.Extends β ∧ α ≠ β

theorem PartialAssign.strictExtends_iff {V : Type*} {α β : PartialAssign V} :
    α.StrictExtends β ↔ α.Extends β ∧ α ≠ β := Iff.rfl

/-- `α` minimally satisfies `Γ` (`α ⊨_min Γ`, Section 4). -/
def PartialAssign.ModelsMin {V : Type*} (α : PartialAssign V) (Γ : CNF V) : Prop :=
  α.SatisfiesCNF Γ ∧ ∀ β : PartialAssign V, α.StrictExtends β → ¬ β.SatisfiesCNF Γ

theorem PartialAssign.modelsMin_iff {V : Type*} {α : PartialAssign V} {Γ : CNF V} :
    α.ModelsMin Γ ↔
      α.SatisfiesCNF Γ ∧ ∀ β : PartialAssign V, α.StrictExtends β → ¬ β.SatisfiesCNF Γ :=
  Iff.rfl

/-- If `E.negAssign` minimally satisfies `Γ`, then `E.vars ⊆ Γ.vars`. -/
theorem vars_subset_of_negAssign_modelsMin {V : Type*} [DecidableEq V] {Γ : CNF V} {E : Clause V}
    (h : E.negAssign.ModelsMin Γ) : E.vars ⊆ Γ.vars := by
  intro v hv
  by_contra hvnot
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
  let β : PartialAssign V := Function.update E.negAssign v none
  have hval : E.negAssign v = some (!b) :=
    (E.negAssign_apply_eq_some_iff v (!b)).2 (by simpa using hb)
  have hne : E.negAssign ≠ β := fun he => by
    have := congrFun he v
    simp [β, hval] at this
  have hext : E.negAssign.Extends β := PartialAssign.extends_iff.2 fun u c hu => by
    by_cases huv : u = v
    · subst huv; simp [β] at hu
    · simpa [β, Function.update_of_ne huv] using hu
  have hβsat : β.SatisfiesCNF Γ := PartialAssign.satisfiesCNF_iff.2 fun D hD => by
    obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1
      (PartialAssign.satisfiesCNF_iff.1 h.1 D hD)
    have hlv : l.1 ≠ v := fun he => hvnot (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, he ▸ hl⟩⟩)
    refine PartialAssign.satisfiesClause_iff.2 ⟨l, hl, PartialAssign.satisfiesLit_iff.2 ?_⟩
    simpa [β, Function.update_of_ne hlv] using PartialAssign.satisfiesLit_iff.1 hsatl
  exact h.2 β ⟨hext, hne⟩ hβsat

/-- `μ(Γ) = { E ∈ C | Ē ⊨_min Γ }` (Section 4). -/
noncomputable def minSatClauses {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V := by
  classical exact (clausesOver Γ.vars).filter fun E => E.negAssign.ModelsMin Γ

theorem mem_minSatClauses {V : Type*} [DecidableEq V] {Γ : CNF V} {E : Clause V} :
    E ∈ minSatClauses Γ ↔ E.negAssign.ModelsMin Γ := by
  classical
  simp only [minSatClauses, Finset.mem_filter, mem_clausesOver, and_iff_right_iff_imp]
  exact vars_subset_of_negAssign_modelsMin

theorem vars_minSatClauses_subset {V : Type*} [DecidableEq V] (Γ : CNF V) :
    (minSatClauses Γ).vars ⊆ Γ.vars := by
  intro v hv
  obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hv
  exact vars_subset_of_negAssign_modelsMin (mem_minSatClauses.1 hE) hvE

/-- No clause in `μ(Γ)` is a subset of a distinct clause in `μ(Γ)` (Section 4). -/
theorem minSatClauses_antichain {V : Type*} [DecidableEq V] {Γ : CNF V} {E₁ E₂ : Clause V}
    (h1 : E₁ ∈ minSatClauses Γ) (h2 : E₂ ∈ minSatClauses Γ) (hne : E₁ ≠ E₂) :
    ¬ (E₁.lits ⊆ E₂.lits) := by
  intro hsub
  have hext : E₂.negAssign.Extends E₁.negAssign := PartialAssign.extends_iff.2 fun v b hv =>
    (E₂.negAssign_apply_eq_some_iff v b).2 (hsub ((E₁.negAssign_apply_eq_some_iff v b).1 hv))
  have hneq : E₂.negAssign ≠ E₁.negAssign := fun he => hne (by
    ext ⟨v, b⟩
    have h := congrFun he v
    have h1' := E₁.negAssign_apply_eq_some_iff v (!b)
    have h2' := E₂.negAssign_apply_eq_some_iff v (!b)
    simp only [Bool.not_not] at h1' h2'
    rw [← h1', ← h2', h])
  exact (mem_minSatClauses.1 h2).2 E₁.negAssign ⟨hext, hneq⟩ (mem_minSatClauses.1 h1).1

/-- For every CNF `Γ`, `Γ ∪ μ(Γ)` is unsatisfiable (Section 4). -/
theorem not_satisfiable_union_minSatClauses {V : Type*} [DecidableEq V] (Γ : CNF V) :
    ¬ CNF.Satisfiable (Γ ∪ minSatClauses Γ) := by
  classical
  intro hsat
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  -- Restrict `σ` to `Γ.vars` and shrink to a minimally satisfying partial assignment.
  let α₀ : PartialAssign V := fun v => if v ∈ Γ.vars then some (σ v) else none
  have hα₀_sat : α₀.SatisfiesCNF Γ := PartialAssign.satisfiesCNF_iff.2 fun D hD => by
    obtain ⟨l, hl, hsatl⟩ := totalSatisfiesClause_iff.1
      (totalSatisfiesCNF_iff.1 hσ D (Finset.mem_union_left _ hD))
    have hlv : l.1 ∈ Γ.vars := CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩
    exact PartialAssign.satisfiesClause_iff.2
      ⟨l, hl, PartialAssign.satisfiesLit_iff.2 (by dsimp only [α₀]; rw [ite_eq_left hlv, hsatl])⟩
  have hα₀_dom : ∀ v, α₀ v ≠ none → v ∈ Γ.vars := by
    intro v hv
    dsimp only [α₀] at hv
    by_contra hnot
    rw [ite_eq_right hnot] at hv
    exact hv rfl
  have hα₀_agree : ∀ v b, α₀ v = some b → σ v = b := by
    intro v b hv
    dsimp only [α₀] at hv
    by_cases hmem : v ∈ Γ.vars
    · rw [ite_eq_left hmem] at hv; exact Option.some.inj hv
    · rw [ite_eq_right hmem] at hv; simp at hv
  have hex_min : ∀ n (α : PartialAssign V),
      (Γ.vars.filter fun v => α v ≠ none).card ≤ n →
      (∀ v, α v ≠ none → v ∈ Γ.vars) →
      (∀ v b, α v = some b → σ v = b) →
      α.SatisfiesCNF Γ →
      ∃ β : PartialAssign V, β.ModelsMin Γ ∧ (∀ v, β v ≠ none → v ∈ Γ.vars) ∧
        (∀ v b, β v = some b → σ v = b) := by
    intro n
    induction n with
    | zero =>
      intro α hcard hdom hagr hsatα
      have hnone : ∀ v, α v = none := by
        intro v
        by_contra hne
        have hv : v ∈ Γ.vars.filter fun u => α u ≠ none :=
          Finset.mem_filter.2 ⟨hdom v hne, hne⟩
        have hpos := Finset.card_pos.2 ⟨v, hv⟩
        omega
      refine ⟨α, ⟨hsatα, fun β ⟨hext, hne⟩ _ => hne (funext fun v => ?_)⟩, hdom, hagr⟩
      cases hβv : β v with
      | none => exact hnone v
      | some b =>
        have := PartialAssign.extends_iff.1 hext v b hβv
        rw [hnone v] at this
        simp at this
    | succ k ih =>
      intro α hcard hdom hagr hsatα
      by_cases hmin : α.ModelsMin Γ
      · exact ⟨α, hmin, hdom, hagr⟩
      · have hnot : ¬ ∀ β : PartialAssign V, α.StrictExtends β → ¬ β.SatisfiesCNF Γ :=
          fun hall => hmin ⟨hsatα, hall⟩
        push Not at hnot
        obtain ⟨β, ⟨hext, hne⟩, hsatβ⟩ := hnot
        have hβdom : ∀ v, β v ≠ none → v ∈ Γ.vars := fun v hv => by
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hv
          have := PartialAssign.extends_iff.1 hext v b hb
          exact hdom v (by simp [this])
        have hβagr : ∀ v b, β v = some b → σ v = b := fun v b hb =>
          hagr v b (PartialAssign.extends_iff.1 hext v b hb)
        have hsub : (Γ.vars.filter fun v => β v ≠ none) ⊂
            (Γ.vars.filter fun v => α v ≠ none) := by
          refine Finset.ssubset_iff_subset_ne.2
            ⟨fun v hv => ?_, fun heq => hne (funext fun v => ?_)⟩
          · obtain ⟨hvΓ, hvβ⟩ := Finset.mem_filter.1 hv
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hvβ
            exact Finset.mem_filter.2 ⟨hvΓ, by simp [PartialAssign.extends_iff.1 hext v b hb]⟩
          · cases hβv : β v with
            | some b => exact PartialAssign.extends_iff.1 hext v b hβv
            | none =>
              by_contra hαne
              have hv : v ∈ Γ.vars.filter fun u => α u ≠ none :=
                Finset.mem_filter.2 ⟨hdom v hαne, hαne⟩
              rw [← heq, Finset.mem_filter] at hv
              exact hv.2 hβv
        have hlt := Finset.card_lt_card hsub
        exact ih β (by omega) hβdom hβagr hsatβ
  obtain ⟨β, hβmin, hβdom, hβagr⟩ := hex_min Γ.vars.card α₀ (Finset.card_filter_le _ _)
    hα₀_dom hα₀_agree hα₀_sat
  let supp : Finset V := Γ.vars.filter fun v => β v ≠ none
  let L : LitSet V := supp.image fun v => (v, !(β v).getD false)
  have hntL : ¬ IsTautological L := by
    rintro ⟨⟨v, b⟩, h1, h2⟩
    simp only [L, Finset.mem_image, litNeg_mk, Prod.mk.injEq] at h1 h2
    obtain ⟨u₁, _, rfl, hb1⟩ := h1
    obtain ⟨u₂, _, rfl, hb2⟩ := h2
    rw [← hb1] at hb2
    cases h : !(β u₂).getD false <;> simp [h] at hb2
  let E : Clause V := ⟨L, hntL⟩
  have hEneg : E.negAssign = β := by
    funext v
    cases hβv : β v with
    | none =>
      by_contra hne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
      have hmem := (E.negAssign_apply_eq_some_iff v b).1 hb
      simp only [E, L, Finset.mem_image, supp, Finset.mem_filter, Prod.mk.injEq] at hmem
      obtain ⟨u, ⟨_, hu⟩, rfl, _⟩ := hmem
      exact hu hβv
    | some b =>
      refine (E.negAssign_apply_eq_some_iff v b).2 ?_
      simp only [E, L, Finset.mem_image, supp, Finset.mem_filter, Prod.mk.injEq]
      exact ⟨v, ⟨hβdom v (by simp [hβv]), by simp [hβv]⟩, rfl, by simp [hβv]⟩
  have hEmem : E ∈ minSatClauses Γ := mem_minSatClauses.2 (hEneg ▸ hβmin)
  obtain ⟨l, hl, hsatl⟩ := totalSatisfiesClause_iff.1
    (totalSatisfiesCNF_iff.1 hσ E (Finset.mem_union_right _ hEmem))
  simp only [E, L, Finset.mem_image, supp, Finset.mem_filter] at hl
  obtain ⟨v, ⟨_, hvne⟩, rfl⟩ := hl
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hvne
  have hσv : σ v = b := hβagr v b hb
  simp [hb, hσv] at hsatl

theorem minSatClauses_eq_empty_of_not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : ¬ CNF.Satisfiable Γ) : minSatClauses Γ = ∅ := by
  ext E
  simp only [mem_minSatClauses, Finset.notMem_empty, iff_false]
  intro hmin
  exact h (CNF.satisfiable_of_partialAssign hmin.1)

/-- Simulation cost `s(Γ) := |μ(Γ)| + size_Res(Γ ∪ μ(Γ))` (Section 4). -/
noncomputable def simCost {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  ((minSatClauses Γ).card : ENat) + sizeRes (Γ ∪ minSatClauses Γ)

theorem simCost_eq_sizeRes_of_not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : ¬ CNF.Satisfiable Γ) : simCost Γ = sizeRes Γ := by
  simp [simCost, minSatClauses_eq_empty_of_not_satisfiable h]

theorem simCost_lt_top {V : Type*} [DecidableEq V] (Γ : CNF V) : simCost Γ < ⊤ := by
  unfold simCost
  refine ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ?_⟩
  exact sizeRes_lt_top_iff_not_satisfiable.2 (not_satisfiable_union_minSatClauses Γ)

/-- **Example 39** (Section 4): For `Γ = {x, y ∨ z̄}`, `μ(Γ) = {x̄ ∨ ȳ, x̄ ∨ z}`. -/
theorem example39_minSatClauses :
    let x : ℕ := 0
    let y : ℕ := 1
    let z : ℕ := 2
    let cX : Clause ℕ := Clause.unit (x, true)
    let cYnZ : Clause ℕ := Clause.pair (y, true) (z, false) (by decide)
    let Γ : CNF ℕ := {cX, cYnZ}
    let e1 : Clause ℕ := Clause.pair (x, false) (y, false) (by decide)
    let e2 : Clause ℕ := Clause.pair (x, false) (z, true) (by decide)
    minSatClauses Γ = {e1, e2} := by
  intro x y z cX cYnZ Γ e1 e2
  have he1_sat : e1.negAssign.SatisfiesCNF Γ := PartialAssign.satisfiesCNF_iff.2 fun D hD => by
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact PartialAssign.satisfiesClause_iff.2
        ⟨(x, true), by simp [cX], (e1.negAssign_satisfiesLit_iff _).2 (by simp [e1])⟩
    · exact PartialAssign.satisfiesClause_iff.2
        ⟨(y, true), by simp [cYnZ], (e1.negAssign_satisfiesLit_iff _).2 (by simp [e1])⟩
  have he2_sat : e2.negAssign.SatisfiesCNF Γ := PartialAssign.satisfiesCNF_iff.2 fun D hD => by
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact PartialAssign.satisfiesClause_iff.2
        ⟨(x, true), by simp [cX], (e2.negAssign_satisfiesLit_iff _).2 (by simp [e2])⟩
    · exact PartialAssign.satisfiesClause_iff.2
        ⟨(z, false), by simp [cYnZ], (e2.negAssign_satisfiesLit_iff _).2 (by simp [e2])⟩
  have hsat_ne : ∀ (α : PartialAssign ℕ), α.SatisfiesCNF Γ →
      α x = some true ∧ (α y = some true ∨ α z = some false) := by
    intro α hα
    obtain ⟨l1, hl1, hs1⟩ := PartialAssign.satisfiesClause_iff.1
      (PartialAssign.satisfiesCNF_iff.1 hα cX (by simp [Γ]))
    obtain ⟨l2, hl2, hs2⟩ := PartialAssign.satisfiesClause_iff.1
      (PartialAssign.satisfiesCNF_iff.1 hα cYnZ (by simp [Γ]))
    simp only [cX, Clause.lits_unit, Finset.mem_singleton] at hl1
    simp only [cYnZ, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl2
    rw [PartialAssign.satisfiesLit_iff] at hs1 hs2
    subst hl1
    refine ⟨hs1, ?_⟩
    rcases hl2 with rfl | rfl
    · exact Or.inl hs2
    · exact Or.inr hs2
  have he1_min : e1.negAssign.ModelsMin Γ := by
    refine ⟨he1_sat, fun β ⟨hext, hne⟩ hβ => ?_⟩
    obtain ⟨hβx, hβy | hβz⟩ := hsat_ne β hβ
    · apply hne; funext v
      cases hβv : β v with
      | some b => exact PartialAssign.extends_iff.1 hext v b hβv
      | none =>
        by_contra hne'
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne'
        have hmem := (e1.negAssign_apply_eq_some_iff v b).1 hb
        simp only [e1, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp [hβx] at hβv
        · simp [hβy] at hβv
    · have := PartialAssign.extends_iff.1 hext z false hβz
      have hmem := (e1.negAssign_apply_eq_some_iff z false).1 this
      simp [e1, x, y, z] at hmem
  have he2_min : e2.negAssign.ModelsMin Γ := by
    refine ⟨he2_sat, fun β ⟨hext, hne⟩ hβ => ?_⟩
    obtain ⟨hβx, hβy | hβz⟩ := hsat_ne β hβ
    · have := PartialAssign.extends_iff.1 hext y true hβy
      have hmem := (e2.negAssign_apply_eq_some_iff y true).1 this
      simp [e2, x, y, z] at hmem
    · apply hne; funext v
      cases hβv : β v with
      | some b => exact PartialAssign.extends_iff.1 hext v b hβv
      | none =>
        by_contra hne'
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne'
        have hmem := (e2.negAssign_apply_eq_some_iff v b).1 hb
        simp only [e2, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp [hβx] at hβv
        · simp [hβz] at hβv
  ext E
  simp only [mem_minSatClauses, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hmin
    obtain ⟨hEx, hEy | hEz⟩ := hsat_ne E.negAssign hmin.1
    · left
      have hsub : e1.lits ⊆ E.lits := by
        intro l hl
        simp only [e1, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact (E.negAssign_apply_eq_some_iff x true).1 hEx
        · exact (E.negAssign_apply_eq_some_iff y true).1 hEy
      by_contra hne
      exact minSatClauses_antichain (mem_minSatClauses.2 he1_min) (mem_minSatClauses.2 hmin)
        (Ne.symm hne) hsub
    · right
      have hsub : e2.lits ⊆ E.lits := by
        intro l hl
        simp only [e2, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact (E.negAssign_apply_eq_some_iff x true).1 hEx
        · exact (E.negAssign_apply_eq_some_iff z false).1 hEz
      by_contra hne
      exact minSatClauses_antichain (mem_minSatClauses.2 he2_min) (mem_minSatClauses.2 hmin)
        (Ne.symm hne) hsub
  · rintro (rfl | rfl)
    exacts [he1_min, he2_min]

/-! ### Lifting Resolution Derivations by a Disjoint Clause and Theorem 40 -/

/-- Disjoining a clause `C` with a variable-disjoint clause `D` produces a valid clause. -/
theorem not_isTautological_clause_union_of_disjoint_vars {V : Type*} [DecidableEq V]
    {C D : Clause V} (hdisj : Disjoint D.vars C.vars) : ¬ IsTautological (C.lits ∪ D.lits) := by
  rintro ⟨⟨v, b⟩, h1, h2⟩
  rw [Finset.mem_union] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact C.nontaut ⟨(v, b), h1, h2⟩
  · exact Finset.disjoint_left.1 hdisj (Clause.mem_vars.2 ⟨!b, h2⟩) (Clause.mem_vars.2 ⟨b, h1⟩)
  · exact Finset.disjoint_left.1 hdisj (Clause.mem_vars.2 ⟨b, h1⟩) (Clause.mem_vars.2 ⟨!b, h2⟩)
  · exact D.nontaut ⟨(v, b), h1, h2⟩

/-- Lifting a weakening-free resolution derivation by disjunction with a variable-disjoint clause
`C` (Section 4, Proof of Theorem 40). -/
theorem ResDerivNoWeak.disjClause {V : Type*} [DecidableEq V] {C : Clause V} {Δ Θ : CNF V}
    {m : ℕ} (h : ResDerivNoWeak Δ Θ m) (hdisj : Disjoint Δ.vars C.vars) :
    ResDerivNoWeak (CNF.disjClause C Δ) (CNF.disjClause C Θ) m := by
  induction h with
  | refl => exact .refl
  | @step Ψ k E hprev hstep ih =>
    have hΨvars : Ψ.vars = Δ.vars := hprev.vars_eq
    have hEvars : E.vars ⊆ Δ.vars := by
      have h1 := (hprev.step hstep).vars_eq
      rw [CNF.vars_insert] at h1
      exact h1 ▸ Finset.subset_union_left
    have hntE : ¬ IsTautological (C.lits ∪ E.lits) :=
      not_isTautological_clause_union_of_disjoint_vars
        (Finset.disjoint_of_subset_left hEvars hdisj)
    let CE : Clause V := C.disj E hntE
    have hInsEq : CNF.disjClause C (insert E Ψ) = insert CE (CNF.disjClause C Ψ) := by
      ext G
      simp only [CNF.mem_disjClause, Finset.mem_insert]
      constructor
      · rintro ⟨D, rfl | hD, hG⟩
        · exact Or.inl (Clause.ext (by simpa [CE] using hG))
        · exact Or.inr ⟨D, hD, hG⟩
      · rintro (rfl | ⟨D, hD, hG⟩)
        · exact ⟨E, Or.inl rfl, by simp [CE]⟩
        · exact ⟨D, Or.inr hD, hG⟩
    rw [hInsEq]
    refine ih.step (resStepNoWeak_iff.2 ?_)
    obtain ⟨F, hF, G, hG, v, hres⟩ := resStepNoWeak_iff.1 hstep
    obtain ⟨hpF, hnpG, hE⟩ := isResolvent_iff.1 hres
    have hvΔ : v ∈ Δ.vars := hΨvars ▸ CNF.mem_vars.2 ⟨F, hF, Clause.mem_vars.2 ⟨true, hpF⟩⟩
    have hvnotC : v ∉ C.vars := Finset.disjoint_left.1 hdisj hvΔ
    have hFvars : F.vars ⊆ Δ.vars := fun u hu => hΨvars ▸ CNF.mem_vars.2 ⟨F, hF, hu⟩
    have hGvars : G.vars ⊆ Δ.vars := fun u hu => hΨvars ▸ CNF.mem_vars.2 ⟨G, hG, hu⟩
    let CF : Clause V := C.disj F (not_isTautological_clause_union_of_disjoint_vars
      (Finset.disjoint_of_subset_left hFvars hdisj))
    let CG : Clause V := C.disj G (not_isTautological_clause_union_of_disjoint_vars
      (Finset.disjoint_of_subset_left hGvars hdisj))
    have hCFmem : CF ∈ CNF.disjClause C Ψ := CNF.mem_disjClause.2 ⟨F, hF, by simp [CF]⟩
    have hCGmem : CG ∈ CNF.disjClause C Ψ := CNF.mem_disjClause.2 ⟨G, hG, by simp [CG]⟩
    refine ⟨CF, hCFmem, CG, hCGmem, v, isResolvent_iff.2 ⟨?_, ?_, ?_⟩⟩
    · simp [CF, hpF]
    · simp [CG, hnpG]
    · ext l
      simp only [CE, CF, CG, Clause.lits_disj, hE, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (hlC | (⟨hne, hlF⟩ | ⟨hne, hlG⟩))
        · have hne : l ≠ (v, true) := fun h => hvnotC (Clause.mem_vars.2 ⟨true, h ▸ hlC⟩)
          exact Or.inl ⟨hne, Or.inl hlC⟩
        · exact Or.inl ⟨hne, Or.inr hlF⟩
        · exact Or.inr ⟨hne, Or.inr hlG⟩
      · rintro (⟨hne, hlC | hlF⟩ | ⟨hne, hlC | hlG⟩)
        · exact Or.inl hlC
        · exact Or.inr (Or.inl ⟨hne, hlF⟩)
        · exact Or.inl hlC
        · exact Or.inr (Or.inr ⟨hne, hlG⟩)

/-- Every resolution derivation is a `BC`/`RAT`/`SBC` derivation. -/
theorem ResDeriv.toRedDeriv {V : Type*} [DecidableEq V] (k : RedKind) {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) : RedDeriv k Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hs ih => exact ih.step (redStep_iff.2 (Or.inl hs))

private theorem clause_restrict_eq_self_of_eq_none {V : Type*} [DecidableEq V]
    {α : PartialAssign V} {C : Clause V} (h : ∀ v ∈ C.vars, α v = none) :
    C.restrict α = C := by
  ext l
  simp only [Clause.lits_restrict, LitSet.mem_restrict, and_iff_left_iff_imp]
  intro hl
  rw [PartialAssign.falsifiesLit_iff, h l.1 (Clause.mem_vars.2 ⟨l.2, hl⟩)]
  simp

/-- Helper: append a resolution derivation starting from a subset `Γ ⊆ Ψ` onto `Ψ` inside `BC⁻`. -/
private theorem RedDerivNoNewVars.mono_union_res {V : Type*} [DecidableEq V] {Γ Δ Ψ : CNF V}
    {N : ℕ} (h : ResDeriv Γ Δ N) (hsub : Γ ⊆ Ψ) (hΔvars : Δ.vars ⊆ Ψ.vars) :
    RedDerivNoNewVars .bc Ψ (Δ ∪ Ψ) N := by
  have h1 := h.mono_union Ψ
  rw [Finset.union_eq_right.2 hsub] at h1
  refine (h1.toRedDeriv .bc).toNoNewVars ?_
  rw [CNF.vars_union]
  exact Finset.union_subset hΔvars Finset.Subset.rfl

/-- **Theorem 40** (Section 4): Let `C` be a RAT for `p` with respect to `Γ` without new variables
(`C.vars ⊆ Γ.vars`). Letting `NB = NB_p^Γ(C)` and `n = |var(Γ)|`, there exists a `BC⁻` derivation
from `Γ` to some `Δ` of length `N ≤ |NB| * (n + 1) + s(NB)` such that `C ∈ Δ` and `Γ ∪ {C} ⊒ Δ`. -/
theorem theorem40_rat_to_bcMinus_deriv {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} (hrat : IsRATFor Γ p C) (hCvars : C.vars ⊆ Γ.vars) :
    ∃ Δ N, RedDerivNoNewVars .bc Γ Δ N ∧ C ∈ Δ ∧ SubsumesCNF (insert C Γ) Δ ∧
      (N : ENat) ≤ ((nonBlockingCNF Γ p C).card * (Γ.vars.card + 1) : ℕ) +
        simCost (nonBlockingCNF Γ p C) := by
  let NB := nonBlockingCNF Γ p C
  let n := Γ.vars.card
  have hpC : p ∈ C.lits := (isRATFor_iff.1 hrat).1
  have hdisjNB : Disjoint NB.vars C.vars := disjoint_vars_nonBlockingCNF Γ p C
  have hNBvars : NB.vars ⊆ Γ.vars := vars_nonBlockingCNF_subset Γ p C
  -- Stage 1: For every `D ∈ NB`, derive `C ∨ D` in `≤ n` steps of resolution (without new vars),
  -- keeping every intermediate clause subsumed by `C`.
  have hStage1 : ∀ S : CNF V, S ⊆ NB →
      ∃ Ψ k, RedDerivNoNewVars .bc Γ Ψ k ∧
        k ≤ S.card * n + 1 ∧
        CNF.disjClause C S ⊆ Ψ ∧
        (∀ E ∈ Ψ, E ∈ Γ ∨ SubsumesClause C E) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Γ, 1, .refl, by simp, ?_, fun E hE => Or.inl hE⟩
      intro E hE
      obtain ⟨D, hD, -⟩ := CNF.mem_disjClause.1 hE
      exact absurd hD (Finset.notMem_empty D)
    | @insert D S hDS ih =>
      intro hsub
      obtain ⟨Ψ, k, hΨ, hkle, hdisjS, hΨsub⟩ :=
        ih ((Finset.subset_insert D S).trans hsub)
      have hDNB : D ∈ NB := hsub (Finset.mem_insert_self D S)
      obtain ⟨D₀, hD₀proj, -, hDeq⟩ := mem_nonBlockingCNF.1 hDNB
      obtain ⟨F, hFΓ, hnpF, rfl⟩ := CNF.mem_proj.1 hD₀proj
      have hDvars_disj : Disjoint D.vars C.vars :=
        Finset.disjoint_of_subset_left (fun v hv => CNF.mem_vars.2 ⟨D, hDNB, hv⟩) hdisjNB
      have hntCD : ¬ IsTautological (C.lits ∪ D.lits) :=
        not_isTautological_clause_union_of_disjoint_vars hDvars_disj
      let CD : Clause V := C.disj D hntCD
      have hCDvars : CD.vars ⊆ Γ.vars := by
        intro v hv
        obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
        rw [Clause.lits_disj, Finset.mem_union] at hb
        rcases hb with h1 | h2
        · exact hCvars (Clause.mem_vars.2 ⟨b, h1⟩)
        · exact hNBvars (CNF.mem_vars.2 ⟨D, hDNB, Clause.mem_vars.2 ⟨b, h2⟩⟩)
      have hup : UPDerivesLitSet Γ CD.lits := by
        have h1 := (isRATFor_iff.1 hrat).2 F hFΓ hnpF
        refine upDerivesLitSet_mono Finset.Subset.rfl ?_ h1
        intro l hl
        rw [Clause.lits_disj, Finset.mem_union]
        rcases Finset.mem_union.1 hl with hlC | hlF
        · exact Or.inl (Finset.mem_erase.1 hlC).2
        · by_cases hlC : l ∈ C.lits
          · exact Or.inl hlC
          · right
            rw [← hDeq, Clause.lits_subclause, Finset.mem_sdiff]
            exact ⟨by simpa [Clause.lits_erase] using hlF, hlC⟩
      obtain ⟨ΔD, ND, hderD, hNDle, hCDmem, hΔDsub, -⟩ :=
        exists_resDeriv_of_upDerivesClause hCDvars hup
      let α : PartialAssign V := fun v => if v ∈ Γ.vars then none else some false
      have hΓnone : ∀ v ∈ Γ.vars, α v = none := fun v hv => by dsimp only [α]; exact ite_eq_left hv
      obtain ⟨ND2, hND2le, hres2⟩ := hderD.restrict α
      rw [CNF.restrict_eq_self_of_eq_none hΓnone] at hres2
      have hΔ2vars : (CNF.restrict α ΔD).vars ⊆ Ψ.vars := by
        rw [hΨ.vars_eq]
        intro v hv
        obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hv
        obtain ⟨b, hb⟩ := Clause.mem_vars.1 hvE
        obtain ⟨G, -, hns, rfl⟩ := CNF.mem_restrict.1 hE
        have hnone := Clause.mem_restrict_eq_none hns hb
        dsimp only [α] at hnone
        by_contra hvnot
        rw [ite_eq_right hvnot] at hnone
        simp at hnone
      have hstepΨ : RedDerivNoNewVars .bc Ψ (CNF.restrict α ΔD ∪ Ψ) ND2 :=
        RedDerivNoNewVars.mono_union_res hres2 hΨ.subset hΔ2vars
      have hcomb := hΨ.trans hstepΨ
      have hCDns : ¬ α.SatisfiesClause CD := by
        rw [PartialAssign.satisfiesClause_iff]
        rintro ⟨l, hl, hsatl⟩
        rw [PartialAssign.satisfiesLit_iff] at hsatl
        rw [hΓnone l.1 (hCDvars (Clause.mem_vars.2 ⟨l.2, hl⟩))] at hsatl
        simp at hsatl
      have hCDeq : CD.restrict α = CD :=
        clause_restrict_eq_self_of_eq_none fun v hv => hΓnone v (hCDvars hv)
      have hCDin : CD ∈ CNF.restrict α ΔD :=
        CNF.mem_restrict.2 ⟨CD, hCDmem, hCDns, hCDeq⟩
      refine ⟨CNF.restrict α ΔD ∪ Ψ, k + ND2 - 1, hcomb, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hDS, Nat.add_mul, one_mul]
        have hpos := hΨ.pos
        have hpos2 := hres2.pos
        have hn : Γ.vars.card = n := rfl
        omega
      · intro E hE
        obtain ⟨D', hD', hEeq⟩ := CNF.mem_disjClause.1 hE
        rcases Finset.mem_insert.1 hD' with rfl | hD'S
        · have : E = CD := Clause.ext (by simpa [CD] using hEeq)
          exact this ▸ Finset.mem_union_left _ hCDin
        · exact Finset.mem_union_right _ (hdisjS (CNF.mem_disjClause.2 ⟨D', hD'S, hEeq⟩))
      · intro E hE
        rcases Finset.mem_union.1 hE with hE1 | hE2
        · obtain ⟨G, hG, -, rfl⟩ := CNF.mem_restrict.1 hE1
          rcases hΔDsub G hG with hGΓ | hCG
          · left
            have hGeq : G.restrict α = G :=
              clause_restrict_eq_self_of_eq_none fun v hv => hΓnone v (CNF.mem_vars.2 ⟨G, hGΓ, hv⟩)
            rwa [hGeq]
          · right
            refine subsumesClause_iff.2 fun l hl => Clause.mem_restrict.2
              ⟨subsumesClause_iff.1 hCG (by simp [CD, hl]), ?_⟩
            rw [PartialAssign.falsifiesLit_iff, hΓnone l.1 (hCvars (Clause.mem_vars.2 ⟨l.2, hl⟩))]
            simp
        · exact hΨsub E hE2
  obtain ⟨Ψ, k, hΨ, hkle, hdisjNB_in, hΨsub⟩ := hStage1 NB Finset.Subset.rfl
  -- Note `proj_{p̄}(Ψ) = proj_{p̄}(Γ)` because every `E ∈ Ψ \ Γ` satisfies `C ⊆ E`, hence `p ∈ E`,
  -- hence `p̄ ∉ E`!
  have hproj_eq : ∀ Ω : CNF V, Γ ⊆ Ω → (∀ E ∈ Ω, E ∈ Γ ∨ SubsumesClause C E) →
      CNF.proj (litNeg p) Ω = CNF.proj (litNeg p) Γ := by
    intro Ω hΓΩ hΩsub
    ext D
    simp only [CNF.mem_proj]
    constructor
    · rintro ⟨F, hFΩ, hnpF, rfl⟩
      rcases hΩsub F hFΩ with hFΓ | hCF
      · exact ⟨F, hFΓ, hnpF, rfl⟩
      · exact absurd ⟨p, subsumesClause_iff.1 hCF hpC, hnpF⟩ F.nontaut
    · rintro ⟨F, hFΓ, hnpF, rfl⟩
      exact ⟨F, hΓΩ hFΓ, hnpF, rfl⟩
  -- Stage 2: Add all clauses of `C ∨ μ(NB)` as blocked clauses for `p`!
  let μ := minSatClauses NB
  have hμvars : μ.vars ⊆ NB.vars := vars_minSatClauses_subset NB
  have hdisjμ : Disjoint μ.vars C.vars := Finset.disjoint_of_subset_left hμvars hdisjNB
  have hStage2 : ∀ M : CNF V, M ⊆ μ →
      ∃ Ω, RedDerivNoNewVars .bc Ψ Ω (M.card + 1) ∧
        Ψ ∪ CNF.disjClause C M ⊆ Ω ∧
        (∀ E ∈ Ω, E ∈ Γ ∨ SubsumesClause C E) := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Ψ, .refl, ?_, hΨsub⟩
      refine Finset.union_subset Finset.Subset.rfl fun E hE => ?_
      obtain ⟨D, hD, -⟩ := CNF.mem_disjClause.1 hE
      exact absurd hD (Finset.notMem_empty D)
    | @insert E M hEM ih =>
      intro hsub
      obtain ⟨Ω, hΩ, hΩsub_union, hΩinv⟩ := ih ((Finset.subset_insert E M).trans hsub)
      have hEμ : E ∈ μ := hsub (Finset.mem_insert_self E M)
      have hEvars_disj : Disjoint E.vars C.vars :=
        Finset.disjoint_of_subset_left (fun v hv => CNF.mem_vars.2 ⟨E, hEμ, hv⟩) hdisjμ
      have hntCE : ¬ IsTautological (C.lits ∪ E.lits) :=
        not_isTautological_clause_union_of_disjoint_vars hEvars_disj
      let CE : Clause V := C.disj E hntCE
      have hCE_blk : IsBlocked Ω CE := by
        refine isBlocked_iff.2 ⟨p, lemma35_isBlockedFor_iff.2 ⟨by simp [CE, hpC], ?_⟩⟩
        rw [hproj_eq Ω (hΨ.subset.trans hΩ.subset) hΩinv]
        refine PartialAssign.satisfiesCNF_iff.2 fun D hD => ?_
        by_cases htaut : IsTautological (C.lits.erase p ∪ D.lits)
        · obtain ⟨m, hm1, hm2⟩ := htaut
          rw [Finset.mem_union] at hm1 hm2
          have hcross : ∃ l ∈ D.lits, litNeg l ∈ C.lits.erase p := by
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ C.nontaut
            · exact ⟨litNeg m, h2, by simpa [litNeg_litNeg] using h1⟩
            · exact ⟨m, h1, h2⟩
            · exact absurd ⟨m, h1, h2⟩ D.nontaut
          obtain ⟨l, hlD, hnlC⟩ := hcross
          refine PartialAssign.satisfiesClause_iff.2 ⟨l, hlD,
            ((CE.erase p).negAssign_satisfiesLit_iff l).2 ?_⟩
          obtain ⟨hne, hnlC'⟩ := Finset.mem_erase.1 hnlC
          rw [Clause.lits_erase]
          exact Finset.mem_erase.2 ⟨hne, by simp [CE, hnlC']⟩
        · have hD'mem : D.subclause (D.lits \ C.lits) Finset.sdiff_subset ∈ NB :=
            mem_nonBlockingCNF.2 ⟨D, hD, htaut, rfl⟩
          have hEsat := PartialAssign.satisfiesCNF_iff.1 (mem_minSatClauses.1 hEμ).1 _ hD'mem
          obtain ⟨l, hlD', hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hEsat
          rw [Clause.lits_subclause, Finset.mem_sdiff] at hlD'
          have hnlE : litNeg l ∈ E.lits := (E.negAssign_satisfiesLit_iff l).1 hsatl
          have hne_p : litNeg l ≠ p := fun he => by
            have hv1 : l.1 ∈ E.vars := Clause.mem_vars.2 ⟨!l.2, hnlE⟩
            have hv2 : l.1 ∈ C.vars := Clause.mem_vars.2 ⟨p.2, by
              have : (l.1, p.2) = p := by
                have hfst := congrArg Prod.fst he
                simp only [litNeg_fst] at hfst
                exact Prod.ext hfst rfl
              rwa [this]⟩
            exact Finset.disjoint_left.1 hEvars_disj hv1 hv2
          refine PartialAssign.satisfiesClause_iff.2 ⟨l, hlD'.1,
            ((CE.erase p).negAssign_satisfiesLit_iff l).2 ?_⟩
          rw [Clause.lits_erase]
          exact Finset.mem_erase.2 ⟨hne_p, by simp [CE, hnlE]⟩
      have hCE_vars : CE.vars ⊆ Ψ.vars := by
        rw [hΨ.vars_eq]
        intro v hv
        obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
        rw [Clause.lits_disj, Finset.mem_union] at hb
        rcases hb with h1 | h2
        · exact hCvars (Clause.mem_vars.2 ⟨b, h1⟩)
        · exact hNBvars (hμvars (CNF.mem_vars.2 ⟨E, hEμ, Clause.mem_vars.2 ⟨b, h2⟩⟩))
      refine ⟨insert CE Ω, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hEM]
        exact hΩ.step (redStep_iff.2 (Or.inr (isRed_bc_iff.2 hCE_blk))) hCE_vars
      · refine Finset.union_subset
          (Finset.Subset.trans Finset.subset_union_left
            (hΩsub_union.trans (Finset.subset_insert _ _)))
          fun G hG => ?_
        obtain ⟨D', hD', hGeq⟩ := CNF.mem_disjClause.1 hG
        rcases Finset.mem_insert.1 hD' with rfl | hD'M
        · have : G = CE := Clause.ext (by simpa [CE] using hGeq)
          exact this ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hΩsub_union (Finset.mem_union_right _ (CNF.mem_disjClause.2 ⟨D', hD'M, hGeq⟩)))
      · intro G hG
        rcases Finset.mem_insert.1 hG with rfl | hGΩ
        · exact Or.inr (subsumesClause_iff.2 (by simp [CE]))
        · exact hΩinv G hGΩ
  obtain ⟨Ω, hΩ, hΩsub_union, hΩinv⟩ := hStage2 μ Finset.Subset.rfl
  -- Stage 3: Lift a minimum-size weakening-free resolution proof of `NB ∪ μ` by attaching `C`!
  have hResLtTop : sizeRes (NB ∪ μ) < ⊤ :=
    sizeRes_lt_top_iff_not_satisfiable.2 (not_satisfiable_union_minSatClauses NB)
  obtain ⟨m, hmeq, hmproof⟩ := exists_resProof_of_sizeRes_lt_top hResLtTop
  obtain ⟨Θ, m', hm'le, hΘ, hemptyΘ⟩ := exists_weakeningFree_resProof hmproof
  have hdisjNBμ : Disjoint (NB ∪ μ).vars C.vars := by
    rw [CNF.vars_union]; exact Finset.disjoint_union_left.2 ⟨hdisjNB, hdisjμ⟩
  have hLift : ResDerivNoWeak (CNF.disjClause C (NB ∪ μ)) (CNF.disjClause C Θ) m' :=
    hΘ.disjClause hdisjNBμ
  have hBaseSub : CNF.disjClause C (NB ∪ μ) ⊆ Ω := by
    intro G hG
    obtain ⟨D, hD, hGeq⟩ := CNF.mem_disjClause.1 hG
    rcases Finset.mem_union.1 hD with hDNB | hDμ
    · exact hΩsub_union (Finset.mem_union_left _
        (hdisjNB_in (CNF.mem_disjClause.2 ⟨D, hDNB, hGeq⟩)))
    · exact hΩsub_union (Finset.mem_union_right _ (CNF.mem_disjClause.2 ⟨D, hDμ, hGeq⟩))
  have hLiftΩ : ResDerivNoWeak Ω (CNF.disjClause C Θ ∪ Ω) m' := by
    have h1 := hLift.mono_union Ω
    rwa [Finset.union_eq_right.2 hBaseSub] at h1
  have hStage3 : RedDerivNoNewVars .bc Ω (CNF.disjClause C Θ ∪ Ω) m' :=
    hLiftΩ.toRedDerivNoNewVars .bc
  have hTotal := (hΨ.trans hΩ).trans hStage3
  have hCin : C ∈ CNF.disjClause C Θ ∪ Ω :=
    Finset.mem_union_left _ (CNF.mem_disjClause.2 ⟨Clause.empty, hemptyΘ, by simp⟩)
  have hSubsumes : SubsumesCNF (insert C Γ) (CNF.disjClause C Θ ∪ Ω) := by
    refine subsumesCNF_iff.2 fun G hG => ?_
    rcases Finset.mem_union.1 hG with hG1 | hG2
    · obtain ⟨D, -, hGeq⟩ := CNF.mem_disjClause.1 hG1
      exact ⟨C, Finset.mem_insert_self _ _,
        subsumesClause_iff.2 (by rw [hGeq]; exact Finset.subset_union_left)⟩
    · rcases hΩinv G hG2 with hGΓ | hCG
      · exact ⟨G, Finset.mem_insert_of_mem hGΓ, subsumesClause_iff.2 Finset.Subset.rfl⟩
      · exact ⟨C, Finset.mem_insert_self _ _, hCG⟩
  refine ⟨CNF.disjClause C Θ ∪ Ω, k + (μ.card + 1) - 1 + m' - 1, hTotal, hCin, hSubsumes, ?_⟩
  have hSimEq : simCost NB = (μ.card : ENat) + (m : ENat) := by rw [simCost, hmeq]
  rw [hSimEq, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  change k + (μ.card + 1) - 1 + m' - 1 ≤ NB.card * (n + 1) + (μ.card + m)
  have hkpos := hΨ.pos
  have hm'pos := hΘ.pos
  have hmul : NB.card * n ≤ NB.card * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
  omega

/-- Full translation from `RAT⁻` derivations to `BC⁻` derivations (Section 4, line 355):
every `RAT⁻` proof can be translated into a `BC⁻` proof using Theorem 40 and Lemma 37. -/
theorem exists_bcMinus_deriv_of_ratMinus_deriv {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars .rat Γ Δ N) :
    ∃ Θ M, RedDerivNoNewVars .bc Γ Θ M ∧ Δ ⊆ Θ ∧ SubsumesCNF Δ Θ := by
  induction h with
  | refl => exact ⟨Γ, 1, .refl, Finset.Subset.rfl, subsumesCNF_refl Γ⟩
  | @step Ψ k C hprev hstep hCvars ih =>
    obtain ⟨Θ, M, hΘ, hΨΘ, hsumΨΘ⟩ := ih
    have hΘvars : Θ.vars = Γ.vars := hΘ.vars_eq
    have hCvarsΘ : C.vars ⊆ Θ.vars := hΘvars.symm ▸ hCvars
    rcases redStep_iff.1 hstep with hres | hrat
    · refine ⟨insert C Θ, M + 1, hΘ.step (redStep_iff.2 (Or.inl (hres.mono hΨΘ))) hCvars,
        Finset.insert_subset_insert C hΨΘ, subsumesCNF_iff.2 fun E hE => ?_⟩
      rcases Finset.mem_insert.1 hE with rfl | hEΘ
      · exact ⟨E, Finset.mem_insert_self _ _, subsumesClause_iff.2 Finset.Subset.rfl⟩
      · obtain ⟨D, hD, hDE⟩ := subsumesCNF_iff.1 hsumΨΘ E hEΘ
        exact ⟨D, Finset.mem_insert_of_mem hD, hDE⟩
    · have hratΘ : IsRAT Θ C := lemma37_isRAT_of_subsumes hΨΘ hsumΨΘ (isRed_rat_iff.1 hrat)
      obtain ⟨p, hp⟩ := isRAT_iff.1 hratΘ
      obtain ⟨Θ', M', hΘ', hCmem', hsumΘ', -⟩ := theorem40_rat_to_bcMinus_deriv hp hCvarsΘ
      refine ⟨Θ', M + M' - 1, hΘ.trans hΘ',
        Finset.insert_subset hCmem' (hΨΘ.trans hΘ'.subset), ?_⟩
      refine subsumesCNF_trans (subsumesCNF_iff.2 fun E hE => ?_) hsumΘ'
      rcases Finset.mem_insert.1 hE with rfl | hEΘ
      · exact ⟨E, Finset.mem_insert_self _ _, subsumesClause_iff.2 Finset.Subset.rfl⟩
      · obtain ⟨D, hD, hDE⟩ := subsumesCNF_iff.1 hsumΨΘ E hEΘ
        exact ⟨D, Finset.mem_insert_of_mem hD, hDE⟩

/-- Every `RAT⁻` proof translates to a `BC⁻` proof (Section 4). -/
theorem exists_bcMinus_of_ratMinus {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : RedProofNoNewVars .rat Γ N) : ∃ M, RedProofNoNewVars .bc Γ M := by
  obtain ⟨Δ, hΔ, hempty⟩ := redProofNoNewVars_iff.1 h
  obtain ⟨Θ, M, hΘ, hΔΘ, -⟩ := exists_bcMinus_deriv_of_ratMinus_deriv hΔ
  exact ⟨M, redProofNoNewVars_iff.2 ⟨Θ, hΘ, hΔΘ hempty⟩⟩

end Papers.lipics_itcs_2023_101
