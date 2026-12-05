module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.Trees
public import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Weighted Tree Automata with Hom-Constraints (`WTAh`) and `TA_hom`

This file formalizes the core automaton models and semantics of Section 2 of
Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*
(`arXiv:2309.02761`):

* Rules `(ℓ, q, E)` with `ℓ ∈ T_Σ(Q) \ Q`, target state `q ∈ Q`, and equivalence relation
  `E` on `pos_Q(ℓ)`.
* Weighted tree automata with hom-constraints (`WTAh`), weighted tree grammars (`IsWTG`),
  classical weighted tree automata (`IsWTA`), eq-restricted `WTAh` (`IsEqRestricted`), and
  unweighted tree automata with HOM equality constraints (`TAHom`).
* Runs (`PreRun`, `IsValidRun`, computable finite enumeration `runsFor`), run weights,
  unambiguity, tree-series semantics `WTAh.series`, and tree-language semantics `TAHom.language`.
* Sink-run uniqueness for eq-restricted `WTAh` and state-relabeling invariance.

## Main definitions

* `Papers.arxiv_2309_02761.Rule`
* `Papers.arxiv_2309_02761.WTAh`
* `Papers.arxiv_2309_02761.TAHom`
* `Papers.arxiv_2309_02761.PreRun`
* `Papers.arxiv_2309_02761.IsRegularSeries`
* `Papers.arxiv_2309_02761.IsRegular`

## Main results

* `Papers.arxiv_2309_02761.WTAh.wtState_bot`: The sink state of an eq-restricted `WTAh`
  processes every ground tree with weight `1`.
* `Papers.arxiv_2309_02761.WTAh.isRegularSeries_of_isWTA`: Any classical `WTA` over a
  finite state set recognizes a regular tree series.
* `Papers.arxiv_2309_02761.TAHom.isRegular_of_isTA`: Any classical `TA` over a finite
  state set recognizes a regular tree language.
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w

/-- A rule `(ℓ, q, E)` of a `WTAh` or `TA_hom` (Definition 1, `main.tex:290-292`):
`lhs ∈ T_Γ(Q) \ Q`, `target ∈ Q`, and `equiv` is an equivalence relation on `pos_Q(lhs)`
represented as a finite set of pairs. -/
@[ext]
structure Rule {Γ : Type u} (rk : Γ → ℕ) (Q : Type v) where
  /-- Left-hand side tree `ℓ ∈ T_Γ(Q)`. -/
  lhs : RankedTree rk Q
  /-- Condition `ℓ ∉ Q`. -/
  lhs_not_var : lhs.isVar = false
  /-- Target state `q ∈ Q`. -/
  target : Q
  /-- Equivalence relation `E ⊆ pos_Q(ℓ) × pos_Q(ℓ)` of hom-constraints. -/
  equiv : Finset (Pos × Pos)
  /-- Pairs in `E` lie in `pos_Q(ℓ)`. -/
  equiv_mem : ∀ pair ∈ equiv, pair.1 ∈ lhs.posVar ∧ pair.2 ∈ lhs.posVar
  /-- Reflexivity of `E` on `pos_Q(ℓ)`. -/
  equiv_refl : ∀ p ∈ lhs.posVar, (p, p) ∈ equiv
  /-- Symmetry of `E`. -/
  equiv_symm : ∀ p₁ p₂, (p₁, p₂) ∈ equiv → (p₂, p₁) ∈ equiv
  /-- Transitivity of `E`. -/
  equiv_trans : ∀ p₁ p₂ p₃, (p₁, p₂) ∈ equiv → (p₂, p₃) ∈ equiv → (p₁, p₃) ∈ equiv

namespace Rule

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v} {Q' : Type w}

instance instDecidableEq [DecidableEq Γ] [DecidableEq Q] : DecidableEq (Rule rk Q) := fun r₁ r₂ ↦
  decidable_of_iff (r₁.lhs = r₂.lhs ∧ r₁.target = r₂.target ∧ r₁.equiv = r₂.equiv)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ Rule.ext h₁ h₂ h₃, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Identity equivalence relation on `pos_Q(lhs)`. -/
@[expose]
def diagEquiv (lhs : RankedTree rk Q) : Finset (Pos × Pos) :=
  lhs.posVar.image fun p ↦ (p, p)

theorem mem_diagEquiv_iff (lhs : RankedTree rk Q) (p₁ p₂ : Pos) :
    (p₁, p₂) ∈ diagEquiv lhs ↔ p₁ ∈ lhs.posVar ∧ p₁ = p₂ := by
  simp only [diagEquiv, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p₁, hp, rfl, rfl⟩

/-- Construct an unconstrained (linear) rule `(lhs, q, id)`. -/
@[expose]
def mkLinear (lhs : RankedTree rk Q) (hnot : lhs.isVar = false) (target : Q) : Rule rk Q where
  lhs := lhs
  lhs_not_var := hnot
  target := target
  equiv := diagEquiv lhs
  equiv_mem := by
    intro pair hp
    obtain ⟨h1, h2⟩ := (mem_diagEquiv_iff lhs pair.1 pair.2).mp hp
    exact ⟨h1, h2 ▸ h1⟩
  equiv_refl := fun p hp ↦ (mem_diagEquiv_iff lhs p p).mpr ⟨hp, rfl⟩
  equiv_symm := fun p₁ p₂ hp ↦ by
    obtain ⟨h1, h2⟩ := (mem_diagEquiv_iff lhs p₁ p₂).mp hp
    subst h2
    exact (mem_diagEquiv_iff lhs p₁ p₁).mpr ⟨h1, rfl⟩
  equiv_trans := fun p₁ p₂ p₃ h12 h23 ↦ by
    obtain ⟨hp1, rfl⟩ := (mem_diagEquiv_iff lhs p₁ p₂).mp h12
    obtain ⟨_, rfl⟩ := (mem_diagEquiv_iff lhs p₁ p₃).mp h23
    exact (mem_diagEquiv_iff lhs p₁ p₁).mpr ⟨hp1, rfl⟩

/-- Construct a classical depth-1 WTA rule `σ(q_1, ..., q_k) → q`. -/
@[expose]
def mkWTA (σ : Γ) (ch : Fin (rk σ) → Q) (target : Q) : Rule rk Q :=
  mkLinear (.node σ fun i ↦ .var (ch i)) rfl target

theorem mkLinear_lhs (lhs : RankedTree rk Q) (hnot : lhs.isVar = false) (target : Q) :
    (mkLinear lhs hnot target).lhs = lhs := rfl

theorem mkLinear_target (lhs : RankedTree rk Q) (hnot : lhs.isVar = false) (target : Q) :
    (mkLinear lhs hnot target).target = target := rfl

theorem mkLinear_equiv (lhs : RankedTree rk Q) (hnot : lhs.isVar = false) (target : Q) :
    (mkLinear lhs hnot target).equiv = diagEquiv lhs := rfl

theorem mkWTA_lhs (σ : Γ) (ch : Fin (rk σ) → Q) (target : Q) :
    (mkWTA σ ch target).lhs = .node σ fun i ↦ .var (ch i) := rfl

theorem mkWTA_target (σ : Γ) (ch : Fin (rk σ) → Q) (target : Q) :
    (mkWTA σ ch target).target = target := rfl

theorem mkWTA_equiv (σ : Γ) (ch : Fin (rk σ) → Q) (target : Q) :
    (mkWTA σ ch target).equiv = diagEquiv (.node σ fun i ↦ .var (ch i)) := rfl

theorem diagEquiv_congr {lhs₁ : RankedTree rk Q} {lhs₂ : RankedTree rk Q'}
    (h : lhs₁.posVar = lhs₂.posVar) : diagEquiv lhs₁ = diagEquiv lhs₂ := by
  simp only [diagEquiv, h]

theorem nil_notMem_posVar (r : Rule rk Q) : [] ∉ r.lhs.posVar := by
  cases h : r.lhs with
  | var z =>
    have hv := r.lhs_not_var
    rw [h, RankedTree.isVar_var] at hv
    cases hv
  | node σ ch =>
    exact RankedTree.nil_notMem_posVar_node σ ch

/-- A rule is *linear* (unconstrained) if its constraint relation `E` is the identity. -/
def IsLinear (r : Rule rk Q) : Prop :=
  ∀ pair ∈ r.equiv, pair.1 = pair.2

theorem isLinear_iff (r : Rule rk Q) :
    r.IsLinear ↔ ∀ pair ∈ r.equiv, pair.1 = pair.2 := Iff.rfl

instance instDecidableIsLinear (r : Rule rk Q) : Decidable r.IsLinear :=
  inferInstanceAs (Decidable (∀ pair ∈ r.equiv, pair.1 = pair.2))

theorem isLinear_mkLinear (lhs : RankedTree rk Q) (hnot : lhs.isVar = false) (target : Q) :
    (mkLinear lhs hnot target).IsLinear := by
  intro pair hp
  exact ((mem_diagEquiv_iff lhs pair.1 pair.2).mp hp).2

/-- A rule is *depth-one* (`pos_Γ(ℓ) = {ε}`) if its LHS has the form `σ(q_1, ..., q_k)`. -/
def IsDepthOne (r : Rule rk Q) : Prop :=
  match r.lhs with
  | .var _ => False
  | .node _ ch => ∀ i, (ch i).isVar = true

instance instDecidableIsDepthOne (r : Rule rk Q) : Decidable r.IsDepthOne := by
  cases r with
  | mk lhs _ _ _ _ _ _ _ =>
    cases lhs with
    | var _ => exact isFalse (by simp [IsDepthOne])
    | node σ ch => exact inferInstanceAs (Decidable (∀ i, (ch i).isVar = true))

theorem isDepthOne_iff (r : Rule rk Q) :
    r.IsDepthOne ↔ ∃ (σ : Γ) (ch : Fin (rk σ) → Q), r.lhs = .node σ fun i ↦ .var (ch i) := by
  unfold IsDepthOne
  cases h : r.lhs with
  | var z =>
    simp only [false_iff, not_exists]
    intro σ ch heq
    cases heq
  | node σ ch =>
    constructor
    · intro hall
      have hvar : ∀ i, ∃ q, ch i = .var q := fun i ↦ by
        cases hci : ch i with
        | var q => exact ⟨q, rfl⟩
        | node τ ch' =>
          have hi := hall i
          rw [hci, RankedTree.isVar_node] at hi
          cases hi
      choose f hf using hvar
      exact ⟨σ, f, by congr 1; funext i; exact hf i⟩
    · rintro ⟨τ, f, heq⟩
      have hστ : σ = τ := by injection heq
      subst hστ
      have hch : ch = fun i ↦ .var (f i) := by injection heq
      intro i
      rw [hch]
      rfl

theorem isDepthOne_mkWTA (σ : Γ) (ch : Fin (rk σ) → Q) (target : Q) :
    (mkWTA σ ch target).IsDepthOne := by
  intro i
  rfl

/-- The `E`-equivalence class `[p]_E` of a position `p` in `r.lhs`. -/
@[expose]
def equivClass (r : Rule rk Q) (p : Pos) : Finset Pos :=
  r.lhs.posVar.filter fun p' ↦ (p, p') ∈ r.equiv

theorem mem_equivClass_iff (r : Rule rk Q) (p p' : Pos) :
    p' ∈ r.equivClass p ↔ p' ∈ r.lhs.posVar ∧ (p, p') ∈ r.equiv :=
  Finset.mem_filter

theorem self_mem_equivClass (r : Rule rk Q) {p : Pos} (hp : p ∈ r.lhs.posVar) :
    p ∈ r.equivClass p :=
  (mem_equivClass_iff r p p).mpr ⟨hp, r.equiv_refl p hp⟩

theorem equivClass_eq_of_mem (r : Rule rk Q) {p₁ p₂ : Pos} (h : (p₁, p₂) ∈ r.equiv) :
    r.equivClass p₁ = r.equivClass p₂ := by
  ext p
  simp only [mem_equivClass_iff, and_congr_right_iff]
  intro _
  exact ⟨fun h1 ↦ r.equiv_trans p₂ p₁ p (r.equiv_symm p₁ p₂ h) h1,
    fun h2 ↦ r.equiv_trans p₁ p₂ p h h2⟩

/-- The finite set of constrained positions of `r`: positions `p ∈ pos_Q(ℓ)` related by `E`
to at least one distinct position `p' ≠ p`. -/
@[expose]
def constrainedPos (r : Rule rk Q) : Finset Pos :=
  r.lhs.posVar.filter fun p ↦ ∃ p' ∈ r.lhs.posVar, p' ≠ p ∧ (p, p') ∈ r.equiv

theorem mem_constrainedPos_iff (r : Rule rk Q) (p : Pos) :
    p ∈ r.constrainedPos ↔
      p ∈ r.lhs.posVar ∧ ∃ p' ∈ r.lhs.posVar, p' ≠ p ∧ (p, p') ∈ r.equiv :=
  Finset.mem_filter

theorem constrainedPos_subset_posVar (r : Rule rk Q) : r.constrainedPos ⊆ r.lhs.posVar :=
  Finset.filter_subset _ _

theorem constrainedPos_eq_empty_iff_isLinear (r : Rule rk Q) :
    r.constrainedPos = ∅ ↔ r.IsLinear := by
  constructor
  · intro hemp pair hp
    by_contra hne
    have hmem := r.equiv_mem pair hp
    have hc : pair.1 ∈ r.constrainedPos :=
      (mem_constrainedPos_iff r pair.1).mpr ⟨hmem.1, pair.2, hmem.2, Ne.symm hne, hp⟩
    rw [hemp] at hc
    exact Finset.notMem_empty _ hc
  · intro hlin
    ext p
    simp only [mem_constrainedPos_iff, Finset.notMem_empty, iff_false, not_and, not_exists]
    intro _ p' _ hne hp
    exact hne (hlin (p, p') hp).symm

/-- Map all states in a rule along `f : Q → Q'`. -/
@[expose]
def mapState (f : Q → Q') (r : Rule rk Q) : Rule rk Q' where
  lhs := r.lhs.mapVar f
  lhs_not_var := by rw [RankedTree.isVar_mapVar]; exact r.lhs_not_var
  target := f r.target
  equiv := r.equiv
  equiv_mem := by
    intro pair hp
    rw [RankedTree.posVar_mapVar]
    exact r.equiv_mem pair hp
  equiv_refl := by
    intro p hp
    rw [RankedTree.posVar_mapVar] at hp
    exact r.equiv_refl p hp
  equiv_symm := r.equiv_symm
  equiv_trans := r.equiv_trans

@[simp]
theorem mapState_lhs (f : Q → Q') (r : Rule rk Q) :
    (r.mapState f).lhs = r.lhs.mapVar f := rfl

@[simp]
theorem mapState_target (f : Q → Q') (r : Rule rk Q) :
    (r.mapState f).target = f r.target := rfl

@[simp]
theorem mapState_equiv (f : Q → Q') (r : Rule rk Q) :
    (r.mapState f).equiv = r.equiv := rfl

theorem mapState_id (r : Rule rk Q) : r.mapState id = r := by
  ext <;> simp

theorem mapState_comp {Q'' : Type*} (f : Q → Q') (g : Q' → Q'') (r : Rule rk Q) :
    (r.mapState f).mapState g = r.mapState (g ∘ f) := by
  ext <;> simp [RankedTree.mapVar_comp]

theorem mapState_isLinear (f : Q → Q') (r : Rule rk Q) :
    (r.mapState f).IsLinear ↔ r.IsLinear :=
  Iff.rfl

theorem mapState_isDepthOne (f : Q → Q') (r : Rule rk Q) :
    (r.mapState f).IsDepthOne ↔ r.IsDepthOne := by
  cases r with
  | mk lhs _ _ _ _ _ _ _ =>
    cases lhs with
    | var _ => rfl
    | node σ ch =>
      simp only [IsDepthOne, mapState_lhs, RankedTree.mapVar_node, RankedTree.isVar_mapVar]

end Rule

/-- A *weighted tree automaton over `S` with hom-constraints* (`WTAh`, Definition 1,
`main.tex:286-293`), given by a finite set of final states, a finite set of rules, and a
weight function `wt : Rule rk Q → S`. -/
structure WTAh (S : Type w) [CommSemiring S] {Γ : Type u} (rk : Γ → ℕ) (Q : Type v) where
  /-- Final states `F ⊆ Q`. -/
  final : Finset Q
  /-- Finite set of rules `R`. -/
  rules : Finset (Rule rk Q)
  /-- Weight assignment `wt : R → S`. -/
  wt : Rule rk Q → S

/-- An unweighted *tree automaton with HOM equality constraints* (`TA_hom`, Godoy et al. 2013,
used in `main.tex:645-665`): every rule has `E`-related positions labeled by the same state. -/
@[ext]
structure TAHom {Γ : Type u} (rk : Γ → ℕ) (Q : Type v) where
  /-- Final states `F ⊆ Q`. -/
  final : Finset Q
  /-- Finite set of rules `R`. -/
  rules : Finset (Rule rk Q)
  /-- HOM condition: `E`-related positions carry identical states. -/
  hom_cond : ∀ r ∈ rules, ∀ p₁ p₂, (p₁, p₂) ∈ r.equiv → r.lhs.varAt p₁ = r.lhs.varAt p₂

/-- Inductive pre-run tree of a `WTAh` or `TAHom` (Definition 3, `main.tex:365-386`):
a root rule `r` together with a child pre-run for each variable position `p ∈ pos_Q(r.lhs)`. -/
inductive PreRun {Γ : Type u} (rk : Γ → ℕ) (Q : Type v) : Type (max u v)
  | mk (rule : Rule rk Q) (sub : (p : Pos) → p ∈ rule.lhs.posVar → PreRun rk Q) : PreRun rk Q

namespace PreRun

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v} {Q' : Type w}

/-- Extensionality helper for `PreRun.mk` when the root rules are propositionally equal. -/
theorem mk_eq_of_eq {r₁ r₂ : Rule rk Q}
    {sub₁ : (p : Pos) → p ∈ r₁.lhs.posVar → PreRun rk Q}
    {sub₂ : (p : Pos) → p ∈ r₂.lhs.posVar → PreRun rk Q}
    (hr : r₁ = r₂)
    (hsub : ∀ p (hp₁ : p ∈ r₁.lhs.posVar) (hp₂ : p ∈ r₂.lhs.posVar),
      sub₁ p hp₁ = sub₂ p hp₂) :
    PreRun.mk r₁ sub₁ = PreRun.mk r₂ sub₂ := by
  subst hr
  congr 1
  funext p hp
  exact hsub p hp hp

/-- Computable decidable equality on `PreRun rk Q`. -/
@[expose]
def decEq [DecidableEq Γ] [DecidableEq Q] : (ρ₁ ρ₂ : PreRun rk Q) → Decidable (ρ₁ = ρ₂)
  | .mk r₁ sub₁, .mk r₂ sub₂ =>
    if hr : r₁ = r₂ then by
      subst hr
      have : ∀ p : Pos, ∀ hp : p ∈ r₁.lhs.posVar, Decidable (sub₁ p hp = sub₂ p hp) :=
        fun p hp ↦ decEq (sub₁ p hp) (sub₂ p hp)
      exact decidable_of_iff (∀ p, ∀ hp : p ∈ r₁.lhs.posVar, sub₁ p hp = sub₂ p hp)
        ⟨fun h ↦ by congr 1; funext p hp; exact h p hp,
         fun h p hp ↦ by cases h; rfl⟩
    else isFalse fun heq ↦ hr (by cases heq; rfl)

instance instDecidableEq [DecidableEq Γ] [DecidableEq Q] : DecidableEq (PreRun rk Q) :=
  decEq

/-- The root rule applied by a pre-run. -/
@[expose]
def rootRule : PreRun rk Q → Rule rk Q
  | .mk r _ => r

theorem rootRule_mk (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).rootRule = r := rfl

/-- The target state of a pre-run. -/
@[expose]
def target : PreRun rk Q → Q
  | .mk r _ => r.target

@[simp]
theorem target_mk (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).target = r.target := rfl

/-- The ground tree `t ∈ T_Γ` processed by a pre-run. -/
@[expose]
def yield : PreRun rk Q → GroundTree rk
  | .mk r sub => r.lhs.substAtVarsDep fun p hp ↦ (sub p hp).yield

@[simp]
theorem yield_mk (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).yield = r.lhs.substAtVarsDep fun p hp ↦ (sub p hp).yield := rfl

theorem subtree_yield_of_mem_posVar (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) {p : Pos} (hp : p ∈ r.lhs.posVar) :
    (PreRun.mk r sub).yield.subtree p = some (sub p hp).yield :=
  RankedTree.subtree_substAtVarsDep_of_mem_posVar hp

theorem size_sub_lt_yield (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) {p : Pos} (hp : p ∈ r.lhs.posVar) :
    (sub p hp).yield.size < (PreRun.mk r sub).yield.size := by
  have hne : p ≠ [] := fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp)
  exact RankedTree.size_lt_of_subtree_eq_some_of_ne_nil hne
    (subtree_yield_of_mem_posVar r sub hp)

/-- Structural validity of a pre-run with respect to a rule set `rules`:
every applied rule belongs to `rules`, every child subrun matches the expected state in
`r.lhs`, and every hom-constraint `(p₁, p₂) ∈ r.equiv` forces equal yields. -/
def IsValidRun (rules : Finset (Rule rk Q)) : PreRun rk Q → Prop
  | .mk r sub =>
    r ∈ rules ∧
    (∀ p (hp : p ∈ r.lhs.posVar), r.lhs.varAt p = some (sub p hp).target) ∧
    (∀ p₁ (hp₁ : p₁ ∈ r.lhs.posVar) p₂ (hp₂ : p₂ ∈ r.lhs.posVar),
      (p₁, p₂) ∈ r.equiv → (sub p₁ hp₁).yield = (sub p₂ hp₂).yield) ∧
    (∀ p (hp : p ∈ r.lhs.posVar), IsValidRun rules (sub p hp))

theorem isValidRun_mk (rules : Finset (Rule rk Q)) (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    IsValidRun rules (.mk r sub) ↔
      r ∈ rules ∧
      (∀ p (hp : p ∈ r.lhs.posVar), r.lhs.varAt p = some (sub p hp).target) ∧
      (∀ p₁ (hp₁ : p₁ ∈ r.lhs.posVar) p₂ (hp₂ : p₂ ∈ r.lhs.posVar),
        (p₁, p₂) ∈ r.equiv → (sub p₁ hp₁).yield = (sub p₂ hp₂).yield) ∧
      (∀ p (hp : p ∈ r.lhs.posVar), IsValidRun rules (sub p hp)) :=
  Iff.rfl

/-- Number of nested rule applications (rule depth) in a pre-run. -/
@[expose]
def ruleDepth : PreRun rk Q → ℕ
  | .mk r sub => 1 + r.lhs.posVar.attach.sup fun p ↦ (sub p.1 p.2).ruleDepth

theorem ruleDepth_mk (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).ruleDepth = 1 + r.lhs.posVar.attach.sup fun p ↦ (sub p.1 p.2).ruleDepth :=
  rfl

/-- Map all states occurring in a pre-run along `f : Q → Q'`. -/
@[expose]
def mapState (f : Q → Q') : PreRun rk Q → PreRun rk Q'
  | .mk r sub =>
    .mk (r.mapState f) fun p hp ↦
      (sub p (by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp)).mapState f

theorem mapState_mk (f : Q → Q') (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).mapState f =
      .mk (r.mapState f) fun p hp ↦
        (sub p (by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp)).mapState f := rfl

@[simp]
theorem target_mapState (f : Q → Q') (ρ : PreRun rk Q) :
    (ρ.mapState f).target = f ρ.target := by
  cases ρ
  rfl

@[simp]
theorem yield_mapState (f : Q → Q') : ∀ ρ : PreRun rk Q, (ρ.mapState f).yield = ρ.yield
  | .mk r sub => by
    simp only [mapState, yield_mk, Rule.mapState_lhs]
    have haux : ∀ (t : RankedTree rk Q)
        (g₁ : (p : Pos) → p ∈ (t.mapVar f).posVar → GroundTree rk)
        (g₂ : (p : Pos) → p ∈ t.posVar → GroundTree rk),
        (∀ p (hp : p ∈ t.posVar), g₁ p (by rwa [RankedTree.posVar_mapVar]) = g₂ p hp) →
        (t.mapVar f).substAtVarsDep g₁ = t.substAtVarsDep g₂ := by
      intro t
      induction t with
      | var z =>
        intro g₁ g₂ h
        exact h [] (Finset.mem_singleton_self [])
      | node σ ch ih =>
        intro g₁ g₂ h
        have hlhs : (RankedTree.mapVar f (RankedTree.node σ ch)).substAtVarsDep g₁ =
            (RankedTree.node σ fun i ↦ (ch i).mapVar f).substAtVarsDep fun p hp ↦
              g₁ p hp := rfl
        rw [hlhs, RankedTree.substAtVarsDep_node, RankedTree.substAtVarsDep_node]
        congr 1
        funext i
        refine ih i _ _ fun p hp ↦ ?_
        exact h (i.val :: p)
          ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)
    exact haux r.lhs _ _ fun p hp ↦ yield_mapState f (sub p hp)

theorem mapState_id : ∀ ρ : PreRun rk Q, ρ.mapState id = ρ
  | .mk r sub =>
    mk_eq_of_eq (Rule.mapState_id r) fun p _ _ ↦ mapState_id (sub p _)

theorem mapState_comp {Q'' : Type*} (f : Q → Q') (g : Q' → Q'') :
    ∀ ρ : PreRun rk Q, (ρ.mapState f).mapState g = ρ.mapState (g ∘ f)
  | .mk r sub =>
    mk_eq_of_eq (Rule.mapState_comp f g r) fun p _ _ ↦ mapState_comp f g (sub p _)

theorem isValidRun_mapState [DecidableEq Γ] [DecidableEq Q']
    {rules : Finset (Rule rk Q)} {f : Q → Q'} {ρ : PreRun rk Q}
    (h : IsValidRun rules ρ) :
    IsValidRun (rules.image (Rule.mapState f)) (ρ.mapState f) := by
  induction ρ with
  | mk r sub ih =>
    obtain ⟨hr, hvar, heq, hsub⟩ := (isValidRun_mk rules r sub).mp h
    refine (isValidRun_mk _ _ _).mpr ⟨Finset.mem_image_of_mem _ hr, ?_, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ r.lhs.posVar := by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp
      rw [Rule.mapState_lhs, RankedTree.varAt_mapVar, hvar p hp', target_mapState]
      rfl
    · intro p₁ hp₁ p₂ hp₂ hrel
      have hp₁' : p₁ ∈ r.lhs.posVar := by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp₁
      have hp₂' : p₂ ∈ r.lhs.posVar := by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp₂
      rw [yield_mapState, yield_mapState]
      exact heq p₁ hp₁' p₂ hp₂' hrel
    · intro p hp
      have hp' : p ∈ r.lhs.posVar := by rwa [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hp
      exact ih p hp' (hsub p hp')

/-- Computable finite set of all valid runs of `rules` on ground tree `t` targeting state `q`. -/
def runsFor [DecidableEq Γ] [DecidableEq Q]
    (rules : Finset (Rule rk Q)) (t : GroundTree rk) (q : Q) : Finset (PreRun rk Q) :=
  (rules.filter fun r ↦
      r.target = q ∧ r.lhs.Matches t ∧
      ∀ pair ∈ r.equiv, t.subtree pair.1 = t.subtree pair.2).attach.biUnion fun ⟨r, _⟩ ↦
    (r.lhs.posVar.pi fun p ↦
      if hp : p ∈ r.lhs.posVar then
        match hsub : t.subtree p, hvar : r.lhs.varAt p with
        | some t_p, some q_p =>
          have hsz : t_p.size < t.size := by
            have hne : p ≠ [] := fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp)
            exact RankedTree.size_lt_of_subtree_eq_some_of_ne_nil hne hsub
          runsFor rules t_p q_p
        | _, _ => ∅
      else ∅).image (PreRun.mk r)
termination_by t.size

theorem mem_runsFor [DecidableEq Γ] [DecidableEq Q]
    (rules : Finset (Rule rk Q)) (t : GroundTree rk) (q : Q) (ρ : PreRun rk Q) :
    ρ ∈ runsFor rules t q ↔ IsValidRun rules ρ ∧ ρ.yield = t ∧ ρ.target = q := by
  induction ht : t.size using Nat.strong_induction_on generalizing t q ρ with
  | ind n ih =>
    rw [runsFor]
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_image, Finset.mem_pi]
    constructor
    · rintro ⟨r, ⟨hr_mem, rfl, hmatch, hequiv⟩, sub, hsub_mem, rfl⟩
      have hsub_props : ∀ p (hp : p ∈ r.lhs.posVar),
          IsValidRun rules (sub p hp) ∧
          t.subtree p = some (sub p hp).yield ∧
          r.lhs.varAt p = some (sub p hp).target := by
        intro p hp
        have hmem := hsub_mem p hp
        simp only [hp, ↓reduceDIte] at hmem
        split at hmem
        · rename_i t_p q_p hts hvs
          have hlt : t_p.size < n := by
            rw [← ht]
            exact RankedTree.size_lt_of_subtree_eq_some_of_ne_nil
              (fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp)) hts
          obtain ⟨hv, hy, htg⟩ := (ih t_p.size hlt t_p q_p (sub p hp) rfl).mp hmem
          exact ⟨hv, by rw [hts, hy], by rw [hvs, htg]⟩
        · exact (Finset.notMem_empty _ hmem).elim
      have hyield : (PreRun.mk r sub).yield = t := by
        rw [yield_mk, RankedTree.substAtVarsDep_eq_iff_matches]
        exact ⟨hmatch, fun p hp ↦ (hsub_props p hp).2.1⟩
      refine ⟨(isValidRun_mk rules r sub).mpr ⟨hr_mem, fun p hp ↦ (hsub_props p hp).2.2, ?_,
        fun p hp ↦ (hsub_props p hp).1⟩, hyield, rfl⟩
      intro p₁ hp₁ p₂ hp₂ hrel
      have h1 := (hsub_props p₁ hp₁).2.1
      have h2 := (hsub_props p₂ hp₂).2.1
      have heq := hequiv (p₁, p₂) hrel
      rw [h1, h2] at heq
      exact Option.some.inj heq
    · rintro ⟨hval, hyield, htarget⟩
      cases ρ with
      | mk r sub =>
        simp only [target_mk] at htarget
        subst htarget
        obtain ⟨hr_mem, hvar, heq, hsub_val⟩ := (isValidRun_mk rules r sub).mp hval
        rw [yield_mk, RankedTree.substAtVarsDep_eq_iff_matches] at hyield
        obtain ⟨hmatch, hsub_tree⟩ := hyield
        refine ⟨r, ⟨hr_mem, rfl, hmatch, ?_⟩, sub, ?_, rfl⟩
        · intro pair hp
          obtain ⟨hp1, hp2⟩ := r.equiv_mem pair hp
          rw [hsub_tree pair.1 hp1, hsub_tree pair.2 hp2, heq pair.1 hp1 pair.2 hp2 hp]
        · intro p hp
          simp only [hp, ↓reduceDIte]
          split
          · rename_i t_p q_p hts hvs
            have ht_eq : t_p = (sub p hp).yield :=
              Option.some.inj (hts.symm.trans (hsub_tree p hp))
            have hq_eq : q_p = (sub p hp).target :=
              Option.some.inj (hvs.symm.trans (hvar p hp))
            subst ht_eq hq_eq
            have hlt : (sub p hp).yield.size < n := by
              rw [← ht]
              exact RankedTree.size_lt_of_subtree_eq_some_of_ne_nil
                (fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp)) (hsub_tree p hp)
            exact (ih (sub p hp).yield.size hlt (sub p hp).yield (sub p hp).target
              (sub p hp) rfl).mpr ⟨hsub_val p hp, rfl, rfl⟩
          · rename_i hnone
            exact (hnone (sub p hp).yield (sub p hp).target (hsub_tree p hp) (hvar p hp)).elim

end PreRun

namespace WTAh

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v} {Q' : Type*}

/-- `A` is a *weighted tree grammar* (`WTG`) if every rule has identity constraint `E`. -/
def IsWTG (A : WTAh S rk Q) : Prop :=
  ∀ r ∈ A.rules, r.IsLinear

theorem isWTG_iff (A : WTAh S rk Q) : A.IsWTG ↔ ∀ r ∈ A.rules, r.IsLinear := Iff.rfl

/-- `A` is a classical *weighted tree automaton* (`WTA`) if every rule is linear and
depth-one (`pos_Γ(ℓ) = {ε}`). -/
def IsWTA (A : WTAh S rk Q) : Prop :=
  ∀ r ∈ A.rules, r.IsLinear ∧ r.IsDepthOne

theorem isWTA_iff (A : WTAh S rk Q) :
    A.IsWTA ↔ ∀ r ∈ A.rules, r.IsLinear ∧ r.IsDepthOne := Iff.rfl

theorem isWTG_of_isWTA {A : WTAh S rk Q} (h : A.IsWTA) : A.IsWTG :=
  fun r hr ↦ (h r hr).1

/-- Definition 2 (`main.tex:326-341`): `A` is *eq-restricted* with sink state `bot` if
`bot ∉ F`, the rules targeting `bot` are precisely `σ(⊥, ..., ⊥) →_1 ⊥` for all `σ ∈ Γ`,
and in every rule targeting `q ≠ bot`, each `E`-equivalence class contains a unique position
whose label is different from `bot`. -/
structure IsEqRestricted (A : WTAh S rk Q) (bot : Q) : Prop where
  /-- The sink state is not final (`⊥ ∈ Q \ F`). -/
  bot_not_final : bot ∉ A.final
  /-- Every symbol has the weight-`1` sink rule `σ(⊥, ..., ⊥) →_1 ⊥`. -/
  sink_rule_mem : ∀ σ : Γ, Rule.mkWTA σ (fun _ ↦ bot) bot ∈ A.rules
  /-- Every sink rule has weight `1`. -/
  sink_rule_wt : ∀ σ : Γ, A.wt (Rule.mkWTA σ (fun _ ↦ bot) bot) = 1
  /-- No other rule targets `bot`. -/
  target_bot_only_sink :
    ∀ r ∈ A.rules, r.target = bot → ∃ σ : Γ, r = Rule.mkWTA σ (fun _ ↦ bot) bot
  /-- In every non-sink rule, each `E`-class has a unique non-sink position. -/
  unique_non_sink :
    ∀ r ∈ A.rules, r.target ≠ bot → ∀ p ∈ r.lhs.posVar,
      ∃! p', p' ∈ r.equivClass p ∧ r.lhs.varAt p' ≠ some bot

/-- Weight `wt(ρ)` of a pre-run `ρ` in `A` (Definition 3, `main.tex:377-378`). -/
@[expose]
def runWeight (A : WTAh S rk Q) : PreRun rk Q → S
  | .mk r sub => A.wt r * ∏ p ∈ r.lhs.posVar.attach, A.runWeight (sub p.1 p.2)

@[simp]
theorem runWeight_mk (A : WTAh S rk Q) (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    A.runWeight (.mk r sub) =
      A.wt r * ∏ p ∈ r.lhs.posVar.attach, A.runWeight (sub p.1 p.2) := rfl

/-- A run `ρ` of `A` is *valid* if it is structurally valid and has nonzero weight. -/
def IsValidWeightRun (A : WTAh S rk Q) (ρ : PreRun rk Q) : Prop :=
  PreRun.IsValidRun A.rules ρ ∧ A.runWeight ρ ≠ 0

theorem isValidWeightRun_iff (A : WTAh S rk Q) (ρ : PreRun rk Q) :
    A.IsValidWeightRun ρ ↔ PreRun.IsValidRun A.rules ρ ∧ A.runWeight ρ ≠ 0 := Iff.rfl

/-- A run `ρ` of `A` is *accepting* if it is valid (`wt(ρ) ≠ 0`) and targets a final state. -/
def IsAcceptingRun (A : WTAh S rk Q) (ρ : PreRun rk Q) : Prop :=
  A.IsValidWeightRun ρ ∧ ρ.target ∈ A.final

theorem isAcceptingRun_iff (A : WTAh S rk Q) (ρ : PreRun rk Q) :
    A.IsAcceptingRun ρ ↔ PreRun.IsValidRun A.rules ρ ∧ A.runWeight ρ ≠ 0 ∧ ρ.target ∈ A.final :=
  ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Standing assumption (`main.tex:633`): `A` *avoids zero-divisors* if every structurally
valid run has nonzero weight. -/
def AvoidsZeroDivisors (A : WTAh S rk Q) : Prop :=
  ∀ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ → A.runWeight ρ ≠ 0

theorem avoidsZeroDivisors_iff (A : WTAh S rk Q) :
    A.AvoidsZeroDivisors ↔ ∀ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ → A.runWeight ρ ≠ 0 :=
  Iff.rfl

theorem avoidsZeroDivisors_of_noZeroDivisors [NoZeroDivisors S] [Nontrivial S]
    {A : WTAh S rk Q} (hwt : ∀ r ∈ A.rules, A.wt r ≠ 0) :
    A.AvoidsZeroDivisors := by
  intro ρ hval
  induction ρ with
  | mk r sub ih =>
    obtain ⟨hr, _, _, hsub⟩ := (PreRun.isValidRun_mk A.rules r sub).mp hval
    rw [runWeight_mk]
    refine mul_ne_zero (hwt r hr) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ ih p.1 p.2 (hsub p.1 p.2)

/-- Computable finset of all accepting runs of `A` on ground tree `t`. -/
def acceptingRuns [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (t : GroundTree rk) : Finset (PreRun rk Q) :=
  (A.final.biUnion fun q ↦ PreRun.runsFor A.rules t q).filter fun ρ ↦ A.runWeight ρ ≠ 0

theorem mem_acceptingRuns [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (t : GroundTree rk) (ρ : PreRun rk Q) :
    ρ ∈ A.acceptingRuns t ↔ A.IsAcceptingRun ρ ∧ ρ.yield = t := by
  simp only [acceptingRuns, Finset.mem_filter, Finset.mem_biUnion, PreRun.mem_runsFor,
    IsAcceptingRun, IsValidWeightRun]
  constructor
  · rintro ⟨⟨q, hq, hval, hy, htg⟩, hne⟩
    exact ⟨⟨⟨hval, hne⟩, htg ▸ hq⟩, hy⟩
  · rintro ⟨⟨⟨hval, hne⟩, hfin⟩, hy⟩
    exact ⟨⟨ρ.target, hfin, hval, hy, rfl⟩, hne⟩

/-- `A` is *unambiguous* if for every `t ∈ T_Γ` there is at most one accepting run
(Definition 3, `main.tex:381-382`). -/
def IsUnambiguous (A : WTAh S rk Q) : Prop :=
  ∀ t : GroundTree rk, ∀ ρ₁ ρ₂ : PreRun rk Q,
    A.IsAcceptingRun ρ₁ → A.IsAcceptingRun ρ₂ → ρ₁.yield = t → ρ₂.yield = t → ρ₁ = ρ₂

theorem isUnambiguous_iff (A : WTAh S rk Q) :
    A.IsUnambiguous ↔
      ∀ t : GroundTree rk, ∀ ρ₁ ρ₂ : PreRun rk Q,
        A.IsAcceptingRun ρ₁ → A.IsAcceptingRun ρ₂ → ρ₁.yield = t → ρ₂.yield = t → ρ₁ = ρ₂ :=
  Iff.rfl

theorem isUnambiguous_iff_card_acceptingRuns_le_one [DecidableEq Γ] [DecidableEq Q]
    [DecidableEq S] (A : WTAh S rk Q) :
    A.IsUnambiguous ↔ ∀ t : GroundTree rk, (A.acceptingRuns t).card ≤ 1 := by
  constructor
  · intro hunamb t
    rw [Finset.card_le_one]
    intro ρ₁ h₁ ρ₂ h₂
    obtain ⟨ha₁, hy₁⟩ := (mem_acceptingRuns A t ρ₁).mp h₁
    obtain ⟨ha₂, hy₂⟩ := (mem_acceptingRuns A t ρ₂).mp h₂
    exact hunamb t ρ₁ ρ₂ ha₁ ha₂ hy₁ hy₂
  · intro hcard t ρ₁ ρ₂ ha₁ ha₂ hy₁ hy₂
    have hle := hcard t
    rw [Finset.card_le_one] at hle
    exact hle ρ₁ ((mem_acceptingRuns A t ρ₁).mpr ⟨ha₁, hy₁⟩)
      ρ₂ ((mem_acceptingRuns A t ρ₂).mpr ⟨ha₂, hy₂⟩)

/-- Sum of weights `wt^q(t)` of all runs of `A` on `t` targeting `q`. -/
def wtState [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (q : Q) (t : GroundTree rk) : S :=
  ∑ ρ ∈ PreRun.runsFor A.rules t q, A.runWeight ρ

theorem wtState_eq_sum [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (q : Q) (t : GroundTree rk) :
    A.wtState q t = ∑ ρ ∈ PreRun.runsFor A.rules t q, A.runWeight ρ := by
  unfold wtState
  rfl

/-- Tree series `⟦A⟧(t) = ∑_{q ∈ F} wt^q(t)` recognized by `A` (Definition 3,
`main.tex:384-385`). -/
def series [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) (t : GroundTree rk) : S :=
  ∑ q ∈ A.final, A.wtState q t

theorem series_eq_sum [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (t : GroundTree rk) :
    A.series t = ∑ q ∈ A.final, A.wtState q t := by
  unfold series
  rfl

/-- One-step algebraic expansion of `A.wtState q t` over matching rules. -/
theorem wtState_eq_sum_rules [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (q : Q) (t : GroundTree rk) :
    A.wtState q t =
      ∑ r ∈ A.rules.filter (fun r ↦ r.target = q ∧ r.lhs.Matches t ∧
          ∀ pair ∈ r.equiv, t.subtree pair.1 = t.subtree pair.2),
        A.wt r * ∏ p ∈ r.lhs.posVar.attach,
          match t.subtree p.1, r.lhs.varAt p.1 with
          | some t_p, some q_p => A.wtState q_p t_p
          | _, _ => 0 := by
  rw [wtState_eq_sum, PreRun.runsFor, Finset.sum_biUnion]
  · rw [← Finset.sum_attach (s := A.rules.filter _)]
    refine Finset.sum_congr rfl fun ⟨r, _⟩ _ ↦ ?_
    rw [Finset.sum_image (fun f _ g _ h ↦ by injection h)]
    simp only [runWeight_mk, ← Finset.mul_sum]
    congr 1
    let g : (p : Pos) → Finset (PreRun rk Q) := fun p ↦
      if hp : p ∈ r.lhs.posVar then
        match t.subtree p, r.lhs.varAt p with
        | some t_p, some q_p => PreRun.runsFor A.rules t_p q_p
        | _, _ => ∅
      else ∅
    have hprod := (Finset.prod_univ_sum (t := fun p : {p // p ∈ r.lhs.posVar} ↦ g p.1)
      (f := fun _ ρ ↦ A.runWeight ρ)).symm
    have hpi_eq : ∑ sub ∈ r.lhs.posVar.pi g,
        ∏ p ∈ r.lhs.posVar.attach, A.runWeight (sub p.1 p.2) =
        ∑ f ∈ Fintype.piFinset (fun p : {p // p ∈ r.lhs.posVar} ↦ g p.1),
          ∏ p : {p // p ∈ r.lhs.posVar}, A.runWeight (f p) := by
      refine Finset.sum_bij (fun sub _ p ↦ sub p.1 p.2) ?_ ?_ ?_ ?_
      · intro sub hsub
        rw [Fintype.mem_piFinset]
        intro p
        exact Finset.mem_pi.mp hsub p.1 p.2
      · intro sub₁ _ sub₂ _ heq
        funext p hp
        exact congrFun heq ⟨p, hp⟩
      · intro f hf
        refine ⟨fun p hp ↦ f ⟨p, hp⟩, ?_, rfl⟩
        rw [Finset.mem_pi]
        intro p hp
        exact Fintype.mem_piFinset.mp hf ⟨p, hp⟩
      · intro sub _
        rfl
    have hrhs_eq : ∑ sub ∈ r.lhs.posVar.pi g,
        ∏ p ∈ r.lhs.posVar.attach, A.runWeight (sub p.1 p.2) =
        ∏ p ∈ r.lhs.posVar.attach, ∑ ρ ∈ g p.1, A.runWeight ρ := by
      rw [hpi_eq, hprod]
      rfl
    have hpi_def : (r.lhs.posVar.pi fun p ↦
        if hp : p ∈ r.lhs.posVar then
          match hsub : t.subtree p, hvar : r.lhs.varAt p with
          | some t_p, some q_p => PreRun.runsFor A.rules t_p q_p
          | _, _ => ∅
        else ∅) = r.lhs.posVar.pi g := by
      congr 1
      funext p
      dsimp only [g]
      split_ifs with hp
      · cases t.subtree p <;> cases r.lhs.varAt p <;> rfl
      · rfl
    rw [hpi_def, hrhs_eq]
    refine Finset.prod_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
    simp only [g, hp, ↓reduceDIte]
    cases t.subtree p with
    | none => simp
    | some t_p =>
      cases r.lhs.varAt p with
      | none => simp
      | some q_p => rfl
  · intro ⟨r₁, _⟩ _ ⟨r₂, _⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    obtain ⟨_, _, rfl⟩ := h₁
    obtain ⟨_, _, heq⟩ := h₂
    injection heq with hr _
    exact hne (Subtype.ext hr.symm)

/-- Product over `posVar` of a `node` equals the product over children `i` of the product
over `(ch i).posVar`. -/
theorem prod_posVar_node
    (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Q)
    (f : (p : Pos) → p ∈ (RankedTree.node σ ch).posVar → S) :
    ∏ p ∈ (RankedTree.node σ ch).posVar.attach, f p.1 p.2 =
      ∏ i : Fin (rk σ), ∏ p ∈ (ch i).posVar.attach,
        f (i.val :: p.1) ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p.1).mpr
          ⟨i.isLt, p.2⟩) := by
  classical
  have hsigma :
      (∏ i : Fin (rk σ), ∏ p ∈ (ch i).posVar.attach,
        f (i.val :: p.1) ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p.1).mpr
          ⟨i.isLt, p.2⟩)) =
      ∏ x ∈ (Finset.univ : Finset (Fin (rk σ))).sigma (fun i ↦ (ch i).posVar.attach),
        f (x.1.val :: x.2.1) ((RankedTree.cons_mem_posVar_node_iff σ ch x.1.val x.2.1).mpr
          ⟨x.1.isLt, x.2.2⟩) := by
    rw [Finset.prod_sigma']
  rw [hsigma]
  refine Finset.prod_bij (fun p _ ↦ ?_) ?_ ?_ ?_ ?_
  · rcases p with ⟨q, hq⟩
    cases q with
    | nil => exact (RankedTree.nil_notMem_posVar_node σ ch hq).elim
    | cons a ps =>
      have hc := (RankedTree.cons_mem_posVar_node_iff σ ch a ps).mp hq
      exact ⟨⟨a, hc.1⟩, ⟨ps, hc.2⟩⟩
  · intro _ _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩
  · intro ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq
    cases q₁ with
    | nil => exact (RankedTree.nil_notMem_posVar_node σ ch hq₁).elim
    | cons a₁ ps₁ =>
      cases q₂ with
      | nil => exact (RankedTree.nil_notMem_posVar_node σ ch hq₂).elim
      | cons a₂ ps₂ =>
        simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨ha, hps⟩ := heq
        have ha' : a₁ = a₂ := congrArg Fin.val ha
        subst ha'
        have hps' : ps₁ = ps₂ := congrArg Subtype.val (eq_of_heq hps)
        subst hps'
        rfl
  · intro ⟨i, ⟨ps, hps⟩⟩ _
    exact ⟨⟨i.val :: ps, (RankedTree.cons_mem_posVar_node_iff σ ch i.val ps).mpr ⟨i.isLt, hps⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  · intro ⟨q, hq⟩ _
    cases q with
    | nil => exact (RankedTree.nil_notMem_posVar_node σ ch hq).elim
    | cons a ps => rfl

/-- Product over `posVar` of a depth-one `Rule.mkWTA` left-hand side. -/
theorem prod_posVar_mkWTA
    (σ : Γ) (qs : Fin (rk σ) → Q) (q : Q)
    (f : (p : Pos) → p ∈ (Rule.mkWTA σ qs q).lhs.posVar → S) :
    ∏ p ∈ (Rule.mkWTA σ qs q).lhs.posVar.attach, f p.1 p.2 =
      ∏ i : Fin (rk σ),
        f [i.val] ((RankedTree.cons_mem_posVar_node_iff σ (fun j ↦ RankedTree.var (qs j))
          i.val []).mpr ⟨i.isLt, by simp⟩) := by
  refine (prod_posVar_node σ (fun i ↦ RankedTree.var (qs i)) f).trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsing : (RankedTree.var (rk := rk) (qs i)).posVar.attach =
      {⟨[], by simp⟩} := by
    ext ⟨p, hp⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp hp)
  rw [hsing, Finset.prod_singleton]

theorem series_eq_sum_acceptingRuns [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (t : GroundTree rk) :
    A.series t = ∑ ρ ∈ A.acceptingRuns t, A.runWeight ρ := by
  unfold series wtState acceptingRuns
  rw [← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ρ hmem hnot
    simp only [Finset.mem_filter, not_and, Classical.not_not] at hnot
    exact hnot hmem
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h₁ h₂
    have ht₁ := ((PreRun.mem_runsFor A.rules t q₁ ρ).mp h₁).2.2
    have ht₂ := ((PreRun.mem_runsFor A.rules t q₂ ρ).mp h₂).2.2
    exact hne (ht₁.symm.trans ht₂)

theorem series_eq_runWeight_of_isUnambiguous [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} (hunamb : A.IsUnambiguous) {t : GroundTree rk} {ρ : PreRun rk Q}
    (hacc : A.IsAcceptingRun ρ) (hy : ρ.yield = t) :
    A.series t = A.runWeight ρ := by
  classical
  rw [series_eq_sum_acceptingRuns]
  have hsingle : A.acceptingRuns t = {ρ} := by
    ext ρ'
    simp only [mem_acceptingRuns, Finset.mem_singleton]
    exact ⟨fun ⟨hacc', hy'⟩ ↦ hunamb t ρ' ρ hacc' hacc hy' hy, fun h ↦ h ▸ ⟨hacc, hy⟩⟩
  rw [hsingle, Finset.sum_singleton]

theorem exists_acceptingRun_of_series_ne_zero [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} {t : GroundTree rk} (hne : A.series t ≠ 0) :
    ∃ ρ : PreRun rk Q, A.IsAcceptingRun ρ ∧ ρ.yield = t := by
  classical
  rw [series_eq_sum_acceptingRuns] at hne
  obtain ⟨ρ, hmem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨ρ, (mem_acceptingRuns A t ρ).mp hmem⟩

theorem series_ne_zero_of_isAcceptingRun_of_isUnambiguous [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} (hunamb : A.IsUnambiguous) {t : GroundTree rk} {ρ : PreRun rk Q}
    (hacc : A.IsAcceptingRun ρ) (hy : ρ.yield = t) :
    A.series t ≠ 0 := by
  rw [series_eq_runWeight_of_isUnambiguous hunamb hacc hy]
  exact hacc.1.2

theorem series_ne_zero_of_isAcceptingRun_of_zeroSumFree [DecidableEq Γ] [DecidableEq Q]
    [Subsingleton (AddUnits S)]
    {A : WTAh S rk Q} {t : GroundTree rk} {ρ : PreRun rk Q}
    (hacc : A.IsAcceptingRun ρ) (hy : ρ.yield = t) :
    A.series t ≠ 0 := by
  classical
  rw [series_eq_sum_acceptingRuns]
  intro hsum
  have hmem : ρ ∈ A.acceptingRuns t := (mem_acceptingRuns A t ρ).mpr ⟨hacc, hy⟩
  rw [← Finset.add_sum_erase _ _ hmem, add_eq_zero] at hsum
  exact hacc.1.2 hsum.1

/-- Canonical sink run `ρ_⊥(t)` of an eq-restricted `WTAh` on ground tree `t`. -/
@[expose]
def sinkRun (bot : Q) : GroundTree rk → PreRun rk Q
  | .var e => Empty.elim e
  | .node σ ch =>
    .mk (Rule.mkWTA σ (fun _ ↦ bot) bot) fun p hp ↦
      match p with
      | [] => (Rule.nil_notMem_posVar _ hp).elim
      | a :: _ =>
        if ha : a < rk σ then sinkRun bot (ch ⟨a, ha⟩)
        else
          (by
            exfalso
            have hcons := (RankedTree.cons_mem_posVar_node_iff σ _ a _).mp hp
            exact ha hcons.1)

theorem sinkRun_node (bot : Q) (σ : Γ) (ch : Fin (rk σ) → GroundTree rk) :
    sinkRun bot (.node σ ch) =
      .mk (Rule.mkWTA σ (fun _ ↦ bot) bot) fun p hp ↦
        match p with
        | [] => (Rule.nil_notMem_posVar _ hp).elim
        | a :: _ =>
          if ha : a < rk σ then sinkRun bot (ch ⟨a, ha⟩)
          else (False.elim (ha ((RankedTree.cons_mem_posVar_node_iff σ _ a _).mp hp).1)) := by
  conv_lhs => unfold sinkRun

@[simp]
theorem target_sinkRun (bot : Q) : ∀ t : GroundTree rk, (sinkRun bot t).target = bot
  | .var e => Empty.elim e
  | .node _ _ => by unfold sinkRun; rfl

theorem yield_sinkRun (bot : Q) : ∀ t : GroundTree rk, (sinkRun bot t).yield = t
  | .var e => Empty.elim e
  | .node σ ch => by
    simp only [sinkRun, PreRun.yield_mk, Rule.mkWTA, Rule.mkLinear, RankedTree.substAtVarsDep_node,
      RankedTree.substAtVarsDep_var]
    congr 1
    funext i
    simp [i.isLt, yield_sinkRun bot (ch i)]

theorem isValidRun_sinkRun {A : WTAh S rk Q} {bot : Q} (heq : A.IsEqRestricted bot) :
    ∀ t : GroundTree rk, PreRun.IsValidRun A.rules (sinkRun bot t)
  | .var e => Empty.elim e
  | .node σ ch => by
    simp only [sinkRun]
    refine (PreRun.isValidRun_mk _ _ _).mpr ⟨heq.sink_rule_mem σ, ?_, ?_, ?_⟩
    · intro p hp
      cases p with
      | nil => exact (Rule.nil_notMem_posVar _ hp).elim
      | cons a q =>
        obtain ⟨ha, hq⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q).mp hp
        simp only [RankedTree.posVar_var, Finset.mem_singleton] at hq
        subst hq
        simp [Rule.mkWTA, Rule.mkLinear, ha]
    · intro p₁ hp₁ p₂ hp₂ hrel
      have h12 : p₁ = p₂ := Rule.isLinear_mkLinear _ _ _ (p₁, p₂) hrel
      subst h12
      rfl
    · intro p hp
      cases p with
      | nil => exact (Rule.nil_notMem_posVar _ hp).elim
      | cons a q =>
        obtain ⟨ha, _⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q).mp hp
        simp only [ha, ↓reduceDIte]
        exact isValidRun_sinkRun heq (ch ⟨a, ha⟩)

theorem runWeight_sinkRun {A : WTAh S rk Q} {bot : Q} (heq : A.IsEqRestricted bot) :
    ∀ t : GroundTree rk, A.runWeight (sinkRun bot t) = 1
  | .var e => Empty.elim e
  | .node σ ch => by
    simp only [sinkRun, runWeight_mk, heq.sink_rule_wt σ, one_mul]
    refine Finset.prod_eq_one fun ⟨p, hp⟩ _ ↦ ?_
    cases p with
    | nil => exact (Rule.nil_notMem_posVar _ hp).elim
    | cons a q =>
      obtain ⟨ha, _⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q).mp hp
      simp only [ha, ↓reduceDIte]
      exact runWeight_sinkRun heq (ch ⟨a, ha⟩)

theorem eq_sinkRun_of_target_eq_bot {A : WTAh S rk Q} {bot : Q} (heq : A.IsEqRestricted bot)
    {ρ : PreRun rk Q} (hval : PreRun.IsValidRun A.rules ρ) (htg : ρ.target = bot) :
    ρ = sinkRun bot ρ.yield := by
  induction ρ with
  | mk r sub ih =>
    obtain ⟨hr, hvar, _, hsub⟩ := (PreRun.isValidRun_mk _ _ _).mp hval
    obtain ⟨σ, rfl⟩ := heq.target_bot_only_sink r hr htg
    have hy : (PreRun.mk (Rule.mkWTA σ (fun _ ↦ bot) bot) sub).yield =
        .node σ fun i ↦ (sub [i.val] ((RankedTree.cons_mem_posVar_node_iff σ _ i.val []).mpr
          ⟨i.isLt, Finset.mem_singleton_self []⟩)).yield := rfl
    rw [hy, sinkRun]
    refine PreRun.mk_eq_of_eq rfl fun p hp _ ↦ ?_
    cases p with
    | nil => exact (Rule.nil_notMem_posVar _ hp).elim
    | cons a q =>
      obtain ⟨ha, hq⟩ := (RankedTree.cons_mem_posVar_node_iff σ _ a q).mp hp
      simp only [RankedTree.posVar_var, Finset.mem_singleton] at hq
      subst hq
      simp only [ha, ↓reduceDIte]
      have htg_sub : (sub [a] hp).target = bot := by
        have hv := hvar [a] hp
        simp only [Rule.mkWTA, Rule.mkLinear, RankedTree.varAt_node_cons, ha, ↓reduceDIte,
          RankedTree.varAt_var_nil, Option.some.injEq] at hv
        exact hv.symm
      exact ih [a] hp (hsub [a] hp) htg_sub

theorem runsFor_bot [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q} {bot : Q}
    (heq : A.IsEqRestricted bot) (t : GroundTree rk) :
    PreRun.runsFor A.rules t bot = {sinkRun bot t} := by
  ext ρ
  rw [PreRun.mem_runsFor, Finset.mem_singleton]
  constructor
  · rintro ⟨hval, rfl, htg⟩
    exact eq_sinkRun_of_target_eq_bot heq hval htg
  · rintro rfl
    exact ⟨isValidRun_sinkRun heq t, yield_sinkRun bot t, target_sinkRun bot t⟩

/-- The sink state of an eq-restricted `WTAh` processes every ground tree with weight `1`. -/
theorem wtState_bot [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q} {bot : Q}
    (heq : A.IsEqRestricted bot) (t : GroundTree rk) :
    A.wtState bot t = 1 := by
  rw [wtState, runsFor_bot heq t, Finset.sum_singleton, runWeight_sinkRun heq t]

/-- Relabel the states of a `WTAh` along a bijection `e : Q ≃ Q'`. -/
def relabel [DecidableEq Γ] [DecidableEq Q']
    (A : WTAh S rk Q) (e : Q ≃ Q') : WTAh S rk Q' where
  final := A.final.image e
  rules := A.rules.image (Rule.mapState e)
  wt := fun r' ↦ A.wt (r'.mapState e.symm)

theorem runWeight_relabel [DecidableEq Γ] [DecidableEq Q']
    (A : WTAh S rk Q) (e : Q ≃ Q') :
    ∀ ρ : PreRun rk Q, (A.relabel e).runWeight (ρ.mapState e) = A.runWeight ρ
  | .mk r sub => by
    simp only [PreRun.mapState, runWeight_mk, relabel]
    have hback : (r.mapState e).mapState e.symm = r := by
      rw [Rule.mapState_comp]
      simpa using Rule.mapState_id r
    rw [hback]
    congr 1
    refine Finset.prod_bij (fun p _ ↦
      ⟨p.1, by
        rcases p with ⟨q, hq⟩
        rw [Rule.mapState_lhs, RankedTree.posVar_mapVar] at hq
        exact hq⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ h ↦ Subtype.ext (by injection h))
      (fun b _ ↦ ⟨⟨b.1, by rw [Rule.mapState_lhs, RankedTree.posVar_mapVar]; exact b.2⟩,
        Finset.mem_attach _ _, rfl⟩)
      (fun a _ ↦ runWeight_relabel A e (sub a.1 _))

theorem series_relabel [DecidableEq Γ] [DecidableEq Q] [DecidableEq Q']
    (A : WTAh S rk Q) (e : Q ≃ Q') (t : GroundTree rk) :
    (A.relabel e).series t = A.series t := by
  unfold series wtState
  rw [relabel, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine Finset.sum_bij (fun ρ' _ ↦ ρ'.mapState e.symm) ?_ ?_ ?_ ?_
  · intro ρ' hρ'
    obtain ⟨hval', hy', htg'⟩ := (PreRun.mem_runsFor _ t (e q) ρ').mp hρ'
    rw [PreRun.mem_runsFor]
    have himg : (A.rules.image (Rule.mapState e)).image (Rule.mapState e.symm) = A.rules := by
      ext r
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
        rw [Rule.mapState_comp]
        simpa [Rule.mapState_id] using hr₀
      · intro hr
        refine ⟨r.mapState e, ⟨r, hr, rfl⟩, ?_⟩
        rw [Rule.mapState_comp]
        simpa using Rule.mapState_id r
    refine ⟨?_, by rw [PreRun.yield_mapState]; exact hy',
      by rw [PreRun.target_mapState, htg', e.symm_apply_apply]⟩
    simpa [himg] using PreRun.isValidRun_mapState (f := e.symm) hval'
  · intro ρ₁ _ ρ₂ _ heq
    have h1 : (ρ₁.mapState e.symm).mapState e = ρ₁ := by
      rw [PreRun.mapState_comp]
      simpa using PreRun.mapState_id ρ₁
    have h2 : (ρ₂.mapState e.symm).mapState e = ρ₂ := by
      rw [PreRun.mapState_comp]
      simpa using PreRun.mapState_id ρ₂
    rw [← h1, ← h2, heq]
  · intro ρ hρ
    obtain ⟨hval, hy, htg⟩ := (PreRun.mem_runsFor _ t q ρ).mp hρ
    refine ⟨ρ.mapState e, ?_, ?_⟩
    · rw [PreRun.mem_runsFor]
      exact ⟨PreRun.isValidRun_mapState (f := e) hval, by rw [PreRun.yield_mapState]; exact hy,
        by rw [PreRun.target_mapState, htg]⟩
    · rw [PreRun.mapState_comp]
      simpa using PreRun.mapState_id ρ
  · intro ρ' _
    have h1 : (ρ'.mapState e.symm).mapState e = ρ' := by
      rw [PreRun.mapState_comp]
      simpa using PreRun.mapState_id ρ'
    conv_lhs => rw [← h1]
    exact runWeight_relabel A e (ρ'.mapState e.symm)

theorem isWTA_relabel [DecidableEq Γ] [DecidableEq Q']
    {A : WTAh S rk Q} (hWTA : A.IsWTA) (e : Q ≃ Q') :
    (A.relabel e).IsWTA := by
  intro r' hr'
  simp only [relabel, Finset.mem_image] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  exact ⟨(Rule.mapState_isLinear e r).mpr (hWTA r hr).1,
    (Rule.mapState_isDepthOne e r).mpr (hWTA r hr).2⟩

end WTAh

/-- A tree series `φ : T_Γ → S` is *regular* if it is recognized by a classical `WTA` over
a finite state set (Section 2, `main.tex:441`). -/
def IsRegularSeries {S : Type w} [CommSemiring S]
    {Γ : Type u} {rk : Γ → ℕ} [DecidableEq Γ] (φ : GroundTree rk → S) : Prop :=
  ∃ (n : ℕ) (A : WTAh S rk (Fin n)), A.IsWTA ∧ A.series = φ

theorem isRegularSeries_iff {S : Type w} [CommSemiring S]
    {Γ : Type u} {rk : Γ → ℕ} [DecidableEq Γ] (φ : GroundTree rk → S) :
    IsRegularSeries φ ↔ ∃ (n : ℕ) (A : WTAh S rk (Fin n)), A.IsWTA ∧ A.series = φ := Iff.rfl

theorem WTAh.isRegularSeries_of_isWTA {S : Type w} [CommSemiring S]
    {Γ : Type u} {rk : Γ → ℕ} {Q : Type v} [DecidableEq Γ] [Finite Q] [DecidableEq Q]
    {A : WTAh S rk Q} (hWTA : A.IsWTA) :
    IsRegularSeries A.series := by
  have : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, A.relabel e, WTAh.isWTA_relabel hWTA e, ?_⟩
  funext t
  exact WTAh.series_relabel A e t

namespace TAHom

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v} {Q' : Type w}

/-- `U` is a classical unweighted tree automaton (`TA`, without constraints and depth-one). -/
def IsTA (U : TAHom rk Q) : Prop :=
  ∀ r ∈ U.rules, r.IsLinear ∧ r.IsDepthOne

theorem isTA_iff (U : TAHom rk Q) :
    U.IsTA ↔ ∀ r ∈ U.rules, r.IsLinear ∧ r.IsDepthOne := Iff.rfl

/-- `U` is an unconstrained unweighted tree grammar (`WTG` over booleans). -/
def IsWTG (U : TAHom rk Q) : Prop :=
  ∀ r ∈ U.rules, r.IsLinear

theorem isWTG_iff (U : TAHom rk Q) : U.IsWTG ↔ ∀ r ∈ U.rules, r.IsLinear := Iff.rfl

theorem isWTG_of_isTA {U : TAHom rk Q} (h : U.IsTA) : U.IsWTG :=
  fun r hr ↦ (h r hr).1

/-- State language `L_U(q)` of all ground trees admitted by a valid run targeting `q`. -/
def stateLanguage (U : TAHom rk Q) (q : Q) : Set (GroundTree rk) :=
  { t | ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.yield = t ∧ ρ.target = q }

theorem mem_stateLanguage_iff (U : TAHom rk Q) (q : Q) (t : GroundTree rk) :
    t ∈ U.stateLanguage q ↔
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.yield = t ∧ ρ.target = q := Iff.rfl

/-- Tree language `L(U) = ⋃_{q ∈ F} L_U(q)` recognized by `U`. -/
def language (U : TAHom rk Q) : Set (GroundTree rk) :=
  { t | ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.yield = t ∧ ρ.target ∈ U.final }

theorem mem_language_iff_exists_run (U : TAHom rk Q) (t : GroundTree rk) :
    t ∈ U.language ↔
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.yield = t ∧ ρ.target ∈ U.final := Iff.rfl

theorem mem_language_iff (U : TAHom rk Q) (t : GroundTree rk) :
    t ∈ U.language ↔ ∃ q ∈ U.final, t ∈ U.stateLanguage q := by
  constructor
  · rintro ⟨ρ, hval, hy, hfin⟩
    exact ⟨ρ.target, hfin, ρ, hval, hy, rfl⟩
  · rintro ⟨q, hfin, ρ, hval, hy, htg⟩
    exact ⟨ρ, hval, hy, htg ▸ hfin⟩

/-- `U` is *unambiguous* if every ground tree has at most one accepting run in `U`. -/
def IsUnambiguous (U : TAHom rk Q) : Prop :=
  ∀ t : GroundTree rk, ∀ ρ₁ ρ₂ : PreRun rk Q,
    PreRun.IsValidRun U.rules ρ₁ → PreRun.IsValidRun U.rules ρ₂ →
    ρ₁.target ∈ U.final → ρ₂.target ∈ U.final →
    ρ₁.yield = t → ρ₂.yield = t → ρ₁ = ρ₂

theorem isUnambiguous_iff (U : TAHom rk Q) :
    U.IsUnambiguous ↔
      ∀ t : GroundTree rk, ∀ ρ₁ ρ₂ : PreRun rk Q,
        PreRun.IsValidRun U.rules ρ₁ → PreRun.IsValidRun U.rules ρ₂ →
        ρ₁.target ∈ U.final → ρ₂.target ∈ U.final →
        ρ₁.yield = t → ρ₂.yield = t → ρ₁ = ρ₂ := Iff.rfl

/-- Relabel the states of a `TAHom` along a bijection `e : Q ≃ Q'`. -/
def relabel [DecidableEq Γ] [DecidableEq Q']
    (U : TAHom rk Q) (e : Q ≃ Q') : TAHom rk Q' where
  final := U.final.image e
  rules := U.rules.image (Rule.mapState e)
  hom_cond := by
    intro r' hr' p₁ p₂ hrel
    simp only [Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    simp only [Rule.mapState_lhs, RankedTree.varAt_mapVar]
    rw [U.hom_cond r hr p₁ p₂ hrel]

theorem language_relabel [DecidableEq Γ] [DecidableEq Q']
    (U : TAHom rk Q) (e : Q ≃ Q') :
    (U.relabel e).language = U.language := by
  classical
  ext t
  constructor
  · rintro ⟨ρ', hval', hy', hfin'⟩
    have himg : (U.relabel e).rules.image (Rule.mapState e.symm) = U.rules := by
      ext r
      simp only [relabel, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
        rw [Rule.mapState_comp]
        simpa [Rule.mapState_id] using hr₀
      · intro hr
        exact ⟨r.mapState e, ⟨r, hr, rfl⟩,
          by rw [Rule.mapState_comp]; simpa using Rule.mapState_id r⟩
    refine ⟨ρ'.mapState e.symm, ?_, by rw [PreRun.yield_mapState]; exact hy', ?_⟩
    · have hv := PreRun.isValidRun_mapState (f := e.symm) hval'
      rwa [himg] at hv
    · simp only [relabel, Finset.mem_image] at hfin'
      obtain ⟨q, hq, heq⟩ := hfin'
      rw [PreRun.target_mapState, ← heq, e.symm_apply_apply]
      exact hq
  · rintro ⟨ρ, hval, hy, hfin⟩
    refine ⟨ρ.mapState e, PreRun.isValidRun_mapState (f := e) hval,
      by rw [PreRun.yield_mapState]; exact hy, ?_⟩
    rw [PreRun.target_mapState]
    exact Finset.mem_image_of_mem e hfin

theorem isTA_relabel [DecidableEq Γ] [DecidableEq Q']
    {U : TAHom rk Q} (hTA : U.IsTA) (e : Q ≃ Q') :
    (U.relabel e).IsTA := by
  intro r' hr'
  simp only [relabel, Finset.mem_image] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  exact ⟨(Rule.mapState_isLinear e r).mpr (hTA r hr).1,
    (Rule.mapState_isDepthOne e r).mpr (hTA r hr).2⟩

end TAHom

/-- A tree language `L ⊆ T_Γ` is *regular* if it is recognized by a classical unweighted tree
automaton (`TA`) over a finite state set (Section 2, `main.tex:119`). -/
def IsRegular {Γ : Type u} {rk : Γ → ℕ} (L : Set (GroundTree rk)) : Prop :=
  ∃ (n : ℕ) (U : TAHom rk (Fin n)), U.IsTA ∧ U.language = L

theorem isRegular_iff {Γ : Type u} {rk : Γ → ℕ} (L : Set (GroundTree rk)) :
    IsRegular L ↔ ∃ (n : ℕ) (U : TAHom rk (Fin n)), U.IsTA ∧ U.language = L := Iff.rfl

theorem TAHom.isRegular_of_isTA {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}
    [Finite Q] {U : TAHom rk Q} (hTA : U.IsTA) :
    IsRegular U.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, U.relabel e, TAHom.isTA_relabel hTA e, TAHom.language_relabel U e⟩

end Papers.arxiv_2309_02761
