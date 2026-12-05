module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukáš Holík, Jiří Šimáček, "Optimizing an
   LTS-Simulation Algorithm (Technical Report)", arXiv:2307.04235,
   https://arxiv.org/abs/2307.04235. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04235.Complexity
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Tree Automata Simulations and LTS Translations

This module formalizes the definitions, LTS translations, correctness theorem, `Out`-preorder
characterizations, and simulation extensions of Section 6 (`main.tex:800-926`) of Holík and
Šimáček (`arXiv:2307.04235`):

- **Finite bottom-up tree automata (`TARule`, `TreeAutomaton`, `maxRank`, `TAEnv`, `lhsSet`,
  `envSet`, `main.tex:807-815, 843-850`)**: quadruples `A = (Q, Σ, Δ, F)` with ranking function
  `rank : Γ → ℕ`, maximum active rank `maxRank A`, left-hand sides `Lhs(A)`, and environments
  `Env(A)`.
- **Downward and upward simulations (`IsDownwardSimulation`, `maxDownwardSim`,
  `IsUpwardSimulation`, `maxUpwardSim`, `main.tex:818-830`)**: maximal downward simulation `D`
  and maximal upward simulation `U` induced by a preorder downward simulation.
- **LTS translations (`downwardLTS`, `downwardInit`, `upwardLTS`, `upwardInit`,
  `main.tex:861-883`)**: translations `A^•` and `A^⊙` (using the repaired transition label `δ_f^⊙`
  and repaired initial-relation condition `q ∈ F → r ∈ F`; see Formalization Note 3).
- **Theorem 2 (`tree_sim_theorem`, `main.tex:885-888`)**:
  `(q^•, r^•) ∈ ∼^• ↔ (q, r) ∈ D` and `(q^⊙, r^⊙) ∈ ∼^⊙ ↔ (q, r) ∈ U`.
- **Formalization Note 3 counterexample (`upward_literal_init_counterexample`)**: 2-state tree
  automaton refuting `tree:sim:theorem` under the reversed `r ∈ F → q ∈ F` condition written on
  `main.tex:878`.
- **Output-preorder characterizations (`downward_outputPreorder_lhs_iff`,
  `upward_outputPreorder_env_iff`, `main.tex:903-906`)** and **extensions of `D` to `Lhs` and `U`
  to `Env` (`downwardSimLhs`, `upwardSimEnv`, `main.tex:915-926`)**.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section TreeAutomatonDefs

/-- A transition rule `(q_1 ... q_n, f, q)` of a bottom-up tree automaton whose left-hand side
has length `rank f` (`main.tex:811-812`). -/
@[ext]
structure TARule (Q Γ : Type*) (rank : Γ → ℕ) where
  /-- Ranked alphabet symbol `f ∈ Σ`. -/
  sym : Γ
  /-- Child state tuple `q_1 ... q_n` with `n = rank f`. -/
  lhs : Fin (rank sym) → Q
  /-- Target state `q ∈ Q`. -/
  rhs : Q

/-- Decidable equality on `TARule` when `Q` and `Σ` have decidable equality. -/
instance instDecidableEqTARule {Q Γ : Type*} {rank : Γ → ℕ}
    [DecidableEq Q] [DecidableEq Γ] : DecidableEq (TARule Q Γ rank) := fun t₁ t₂ ↦ by
  cases t₁ with
  | mk f₁ l₁ r₁ =>
    cases t₂ with
    | mk f₂ l₂ r₂ =>
      by_cases hf : f₁ = f₂
      · subst hf
        by_cases hl : l₁ = l₂
        · by_cases hr : r₁ = r₂
          · exact isTrue (by rw [hl, hr])
          · exact isFalse fun h ↦ hr (by cases h; rfl)
        · exact isFalse fun h ↦ hl (by cases h; rfl)
      · exact isFalse fun h ↦ hf (by cases h; rfl)

/-- The left-hand side `q_1 ... q_n ∈ Q*` of a transition rule as a list. -/
def TARule.lhsList {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank) : List Q :=
  List.ofFn t.lhs

/-- Length of `t.lhsList` equals `rank t.sym`. -/
@[simp]
theorem TARule.lhsList_length {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank) :
    t.lhsList.length = rank t.sym := by
  simp [TARule.lhsList]

/-- Entry access on `t.lhsList`. -/
@[simp]
theorem TARule.lhsList_getElem {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (k : ℕ) (hk : k < t.lhsList.length) :
    t.lhsList[k]'hk = t.lhs ⟨k, by simpa [TARule.lhsList] using hk⟩ := by
  simp [TARule.lhsList]

/-- An environment `(q_1 ... q_{i-1} □ q_{i+1} ... q_n, f, q) ∈ (Q ∪ {□})* × Σ × Q`, where
`none` represents the hole `□ ∉ Q` (`main.tex:845-849`). -/
@[ext]
structure TAEnv (Q Γ : Type*) where
  /-- Left-hand side context with `none` for the hole `□` and `some q` for states `q ∈ Q`. -/
  ctx : List (Option Q)
  /-- Inner symbol `f ∈ Σ`. -/
  sym : Γ
  /-- Target state `q ∈ Q`. -/
  rhs : Q
  deriving DecidableEq

/-- The environment `t(i)` obtained from rule `t` by replacing `t.lhs i` with the hole `□`
(`main.tex:845-849`). -/
def TARule.toEnv {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (i : Fin (rank t.sym)) : TAEnv Q Γ :=
  { ctx := List.ofFn (fun j : Fin (rank t.sym) ↦ if j = i then none else some (t.lhs j))
    sym := t.sym
    rhs := t.rhs }

/-- Symbol of `t.toEnv i`. -/
@[simp]
theorem TARule.toEnv_sym {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (i : Fin (rank t.sym)) : (t.toEnv i).sym = t.sym := by
  rfl

/-- Target state of `t.toEnv i`. -/
@[simp]
theorem TARule.toEnv_rhs {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (i : Fin (rank t.sym)) : (t.toEnv i).rhs = t.rhs := by
  rfl

/-- Context length of `t.toEnv i`. -/
@[simp]
theorem TARule.toEnv_ctx_length {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (i : Fin (rank t.sym)) : (t.toEnv i).ctx.length = rank t.sym := by
  simp [TARule.toEnv]

/-- Context entry access on `t.toEnv i`. -/
@[simp]
theorem TARule.toEnv_ctx_getElem {Q Γ : Type*} {rank : Γ → ℕ} (t : TARule Q Γ rank)
    (i : Fin (rank t.sym)) (k : ℕ) (hk : k < (t.toEnv i).ctx.length) :
    (t.toEnv i).ctx[k]'hk =
      if (⟨k, by simpa [TARule.toEnv] using hk⟩ : Fin (rank t.sym)) = i then none
      else some (t.lhs ⟨k, by simpa [TARule.toEnv] using hk⟩) := by
  simp [TARule.toEnv]

/-- A finite bottom-up tree automaton `A = (Q, Σ, Δ, F)` (`main.tex:807-815`). -/
structure TreeAutomaton (Q Γ : Type*) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] where
  /-- Ranking function `#: Σ → ℕ`. -/
  rank : Γ → ℕ
  /-- Finite set of transition rules `Δ`. -/
  rules : Finset (TARule Q Γ rank)
  /-- Set of final states `F ⊆ Q`. -/
  final : Finset Q

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- The maximum rank `r_m` of rules appearing in `A.rules` (`main.tex:812-814`): the least `n ∈ ℕ`
with `A.rank t.sym ≤ n` for every `t ∈ A.rules`. -/
def TreeAutomaton.maxRank (A : TreeAutomaton Q Γ) : ℕ :=
  A.rules.sup (fun t ↦ A.rank t.sym)

/-- Characterization of `A.maxRank ≤ n` (`main.tex:812-814`). -/
theorem TreeAutomaton.maxRank_le_iff (A : TreeAutomaton Q Γ) (n : ℕ) :
    A.maxRank ≤ n ↔ ∀ t ∈ A.rules, A.rank t.sym ≤ n := by
  simp [TreeAutomaton.maxRank]

/-- Every rule in `A.rules` has rank at most `A.maxRank`. -/
theorem TreeAutomaton.rank_le_maxRank (A : TreeAutomaton Q Γ) {t : TARule Q Γ A.rank}
    (ht : t ∈ A.rules) : A.rank t.sym ≤ A.maxRank :=
  (A.maxRank_le_iff A.maxRank).mp le_rfl t ht

/-- When `A.rules = ∅`, `A.maxRank = 0`. -/
theorem TreeAutomaton.maxRank_eq_zero_of_rules_empty (A : TreeAutomaton Q Γ) (h : A.rules = ∅) :
    A.maxRank = 0 := by
  simp [TreeAutomaton.maxRank, h]

/-- Set `Lhs(A)` of all left-hand sides of transition rules of `A` (`main.tex:849`). -/
def TreeAutomaton.lhsSet (A : TreeAutomaton Q Γ) : Finset (List Q) :=
  A.rules.image TARule.lhsList

/-- Membership in `A.lhsSet`. -/
@[simp]
theorem TreeAutomaton.mem_lhsSet (A : TreeAutomaton Q Γ) (l : List Q) :
    l ∈ A.lhsSet ↔ ∃ t ∈ A.rules, t.lhsList = l := by
  simp [TreeAutomaton.lhsSet]

/-- When `A.rules = ∅`, `A.lhsSet = ∅`. -/
theorem TreeAutomaton.lhsSet_eq_empty_of_rules_empty (A : TreeAutomaton Q Γ) (h : A.rules = ∅) :
    A.lhsSet = ∅ := by
  simp [TreeAutomaton.lhsSet, h]

/-- Every left-hand side in `A.lhsSet` has length at most `A.maxRank`. -/
theorem TreeAutomaton.length_le_maxRank_of_mem_lhsSet (A : TreeAutomaton Q Γ) {l : List Q}
    (hl : l ∈ A.lhsSet) : l.length ≤ A.maxRank := by
  obtain ⟨t, ht, rfl⟩ := (A.mem_lhsSet l).mp hl
  simpa using A.rank_le_maxRank ht

/-- Set `Env(A)` of all environments `t(i)` of transition rules of `A` (`main.tex:850`). -/
def TreeAutomaton.envSet (A : TreeAutomaton Q Γ) : Finset (TAEnv Q Γ) :=
  A.rules.biUnion (fun t ↦ Finset.univ.image (fun i : Fin (A.rank t.sym) ↦ t.toEnv i))

/-- Definitional expansion of `A.envSet`. -/
theorem TreeAutomaton.envSet_eq_biUnion (A : TreeAutomaton Q Γ) :
    A.envSet = A.rules.biUnion
      (fun t ↦ Finset.univ.image (fun i : Fin (A.rank t.sym) ↦ t.toEnv i)) := by
  rfl

/-- Membership in `A.envSet`. -/
@[simp]
theorem TreeAutomaton.mem_envSet (A : TreeAutomaton Q Γ) (e : TAEnv Q Γ) :
    e ∈ A.envSet ↔ ∃ t ∈ A.rules, ∃ i : Fin (A.rank t.sym), t.toEnv i = e := by
  simp [TreeAutomaton.envSet]

/-- Carrier type for left-hand sides `Lhs(A)`. -/
abbrev LhsNode (A : TreeAutomaton Q Γ) := { l : List Q // l ∈ A.lhsSet }

/-- Carrier type for environments `Env(A)`. -/
abbrev EnvNode (A : TreeAutomaton Q Γ) := { e : TAEnv Q Γ // e ∈ A.envSet }

end TreeAutomatonDefs

section TreeSimulations

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- A binary relation `D` on `Q` is a **downward simulation** on `A` iff whenever `D q r` and
`(q_1 ... q_n, f, q) ∈ Δ`, there exists `(r_1 ... r_n, f, r) ∈ Δ` with `D q_i r_i` for all `i`
(`main.tex:818-821`). -/
def IsDownwardSimulation (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) : Prop :=
  ∀ q r, D q r → ∀ t ∈ A.rules, t.rhs = q →
    ∃ lhs' : Fin (A.rank t.sym) → Q,
      (⟨t.sym, lhs', r⟩ : TARule Q Γ A.rank) ∈ A.rules ∧
      ∀ i : Fin (A.rank t.sym), D (t.lhs i) (lhs' i)

/-- Characterization of `IsDownwardSimulation A D`. -/
theorem isDownwardSimulation_iff (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) :
    IsDownwardSimulation A D ↔
      ∀ q r, D q r → ∀ t ∈ A.rules, t.rhs = q →
        ∃ lhs' : Fin (A.rank t.sym) → Q,
          (⟨t.sym, lhs', r⟩ : TARule Q Γ A.rank) ∈ A.rules ∧
          ∀ i : Fin (A.rank t.sym), D (t.lhs i) (lhs' i) :=
  Iff.rfl

/-- The maximal downward simulation `D` on `A` (`main.tex:828`). -/
def maxDownwardSim (A : TreeAutomaton Q Γ) (q r : Q) : Prop :=
  ∃ D : Q → Q → Prop, IsDownwardSimulation A D ∧ D q r

/-- Any downward simulation is contained in `maxDownwardSim A`. -/
theorem le_maxDownwardSim {A : TreeAutomaton Q Γ} {D : Q → Q → Prop}
    (hD : IsDownwardSimulation A D) {q r : Q} (hqr : D q r) : maxDownwardSim A q r :=
  ⟨D, hD, hqr⟩

/-- `maxDownwardSim A` is itself a downward simulation on `A`. -/
theorem maxDownwardSim_isDownwardSimulation (A : TreeAutomaton Q Γ) :
    IsDownwardSimulation A (maxDownwardSim A) := by
  rintro q r ⟨D, hD, hqr⟩ t ht htrhs
  obtain ⟨lhs', ht', hmatch⟩ := hD q r hqr t ht htrhs
  exact ⟨lhs', ht', fun i ↦ ⟨D, hD, hmatch i⟩⟩

/-- `maxDownwardSim A` is a preorder on `Q`. -/
instance maxDownwardSim_isPreorder (A : TreeAutomaton Q Γ) :
    IsPreorder Q (maxDownwardSim A) where
  refl := fun q ↦ ⟨Eq, fun _ _ h t ht hrhs ↦ ⟨t.lhs, by subst h; subst hrhs; cases t; exact ht,
    fun _ ↦ rfl⟩, rfl⟩
  trans := fun q₁ q₂ q₃ h12 h23 ↦ by
    refine ⟨Relation.Comp (maxDownwardSim A) (maxDownwardSim A), ?_, q₂, h12, h23⟩
    rintro x z ⟨y, hxy, hyz⟩ t ht hrhs
    obtain ⟨lhs_y, ht_y, hmatch₁⟩ := maxDownwardSim_isDownwardSimulation A x y hxy t ht hrhs
    obtain ⟨lhs_z, ht_z, hmatch₂⟩ :=
      maxDownwardSim_isDownwardSimulation A y z hyz ⟨t.sym, lhs_y, y⟩ ht_y rfl
    exact ⟨lhs_z, ht_z, fun i ↦ ⟨lhs_y i, hmatch₁ i, hmatch₂ i⟩⟩

/-- Given a downward simulation `D`, a binary relation `U` on `Q` is an **upward simulation induced
by `D`** iff whenever `U q r`:
(i) for all `(q_1 ... q_n, f, q') ∈ Δ` with `q_i = q`, there exists `(r_1 ... r_n, f, r') ∈ Δ`
    with `r_i = r`, `U q' r'`, and `D q_j r_j` for all `j ≠ i`;
(ii) `q ∈ F → r ∈ F` (`main.tex:821-827`). -/
def IsUpwardSimulation (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (U : Q → Q → Prop) : Prop :=
  ∀ q r, U q r →
    (∀ t ∈ A.rules, ∀ i : Fin (A.rank t.sym), t.lhs i = q →
      ∃ (lhs' : Fin (A.rank t.sym) → Q) (r' : Q),
        (⟨t.sym, lhs', r'⟩ : TARule Q Γ A.rank) ∈ A.rules ∧
        lhs' i = r ∧ U t.rhs r' ∧
        ∀ j : Fin (A.rank t.sym), j ≠ i → D (t.lhs j) (lhs' j)) ∧
    (q ∈ A.final → r ∈ A.final)

/-- Characterization of `IsUpwardSimulation A D U`. -/
theorem isUpwardSimulation_iff (A : TreeAutomaton Q Γ) (D U : Q → Q → Prop) :
    IsUpwardSimulation A D U ↔
      ∀ q r, U q r →
        (∀ t ∈ A.rules, ∀ i : Fin (A.rank t.sym), t.lhs i = q →
          ∃ (lhs' : Fin (A.rank t.sym) → Q) (r' : Q),
            (⟨t.sym, lhs', r'⟩ : TARule Q Γ A.rank) ∈ A.rules ∧
            lhs' i = r ∧ U t.rhs r' ∧
            ∀ j : Fin (A.rank t.sym), j ≠ i → D (t.lhs j) (lhs' j)) ∧
        (q ∈ A.final → r ∈ A.final) :=
  Iff.rfl

/-- The maximal upward simulation `U` on `A` induced by `D` (`main.tex:828-829`). -/
def maxUpwardSim (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (q r : Q) : Prop :=
  ∃ U : Q → Q → Prop, IsUpwardSimulation A D U ∧ U q r

/-- Any upward simulation induced by `D` is contained in `maxUpwardSim A D`. -/
theorem le_maxUpwardSim {A : TreeAutomaton Q Γ} {D U : Q → Q → Prop}
    (hU : IsUpwardSimulation A D U) {q r : Q} (hqr : U q r) : maxUpwardSim A D q r :=
  ⟨U, hU, hqr⟩

/-- `maxUpwardSim A D` is itself an upward simulation induced by `D`. -/
theorem maxUpwardSim_isUpwardSimulation (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) :
    IsUpwardSimulation A D (maxUpwardSim A D) := by
  rintro q r ⟨U, hU, hqr⟩
  refine ⟨fun t ht i hi ↦ ?_, (hU q r hqr).2⟩
  obtain ⟨lhs', r', ht', hlhs_i, hUr', hDj⟩ := (hU q r hqr).1 t ht i hi
  exact ⟨lhs', r', ht', hlhs_i, ⟨U, hU, hUr'⟩, hDj⟩

/-- Whenever `D` is a preorder on `Q`, `maxUpwardSim A D` is a preorder on `Q`. -/
instance maxUpwardSim_isPreorder (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) [IsPreorder Q D] :
    IsPreorder Q (maxUpwardSim A D) where
  refl := fun q ↦ ⟨Eq, fun x y h ↦ by
    subst h
    exact ⟨fun t ht i hi ↦ ⟨t.lhs, t.rhs, by cases t; exact ht, hi, rfl,
      fun j _ ↦ refl_of D (t.lhs j)⟩, id⟩, rfl⟩
  trans := fun q₁ q₂ q₃ h12 h23 ↦ by
    refine ⟨Relation.Comp (maxUpwardSim A D) (maxUpwardSim A D), ?_, q₂, h12, h23⟩
    rintro x z ⟨y, hxy, hyz⟩
    refine ⟨fun t ht i hi ↦ ?_, fun hxF ↦
      (maxUpwardSim_isUpwardSimulation A D y z hyz).2
        ((maxUpwardSim_isUpwardSimulation A D x y hxy).2 hxF)⟩
    obtain ⟨lhs_y, r_y, ht_y, hly_i, hUy, hDy⟩ :=
      (maxUpwardSim_isUpwardSimulation A D x y hxy).1 t ht i hi
    obtain ⟨lhs_z, r_z, ht_z, hlz_i, hUz, hDz⟩ :=
      (maxUpwardSim_isUpwardSimulation A D y z hyz).1 ⟨t.sym, lhs_y, r_y⟩ ht_y i hly_i
    exact ⟨lhs_z, r_z, ht_z, hlz_i, ⟨r_y, hUy, hUz⟩,
      fun j hj ↦ trans_of D (hDy j hj) (hDz j hj)⟩

end TreeSimulations

section LTSTranslations

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Alphabet `Σ^• = Σ^⊙ = Σ ∪ {1, ..., r_m}` of the translated LTSs (`main.tex:863-864, 874`). -/
abbrev TreeLabel (A : TreeAutomaton Q Γ) := Γ ⊕ Fin A.maxRank

/-- Cardinality of `TreeLabel A`. -/
theorem card_treeLabel (A : TreeAutomaton Q Γ) :
    Fintype.card (TreeLabel A) = Fintype.card Γ + A.maxRank := by
  simp [TreeLabel]

/-- State space `Q^• = Q ∪ Lhs(A)` of the downward translation LTS `A^•` (`main.tex:863`). -/
abbrev DownwardState (A : TreeAutomaton Q Γ) := Q ⊕ LhsNode A

/-- Cardinality of `DownwardState A`. -/
theorem card_downwardState (A : TreeAutomaton Q Γ) :
    Fintype.card (DownwardState A) = Fintype.card Q + A.lhsSet.card := by
  simp [DownwardState]

/-- State space `Q^⊙ = Q ∪ Env(A)` of the upward translation LTS `A^⊙` (`main.tex:873`). -/
abbrev UpwardState (A : TreeAutomaton Q Γ) := Q ⊕ EnvNode A

/-- Cardinality of `UpwardState A`. -/
theorem card_upwardState (A : TreeAutomaton Q Γ) :
    Fintype.card (UpwardState A) = Fintype.card Q + A.envSet.card := by
  simp [UpwardState]

/-- Downward LTS translation `A^• = (Q^•, Σ^•, δ^•)` (`main.tex:861-867`). -/
def downwardLTS (A : TreeAutomaton Q Γ) : LTS (DownwardState A) (TreeLabel A) where
  Tr := fun u a v ↦
    match u, a, v with
    | Sum.inl q, Sum.inl f, Sum.inr l => ∃ t ∈ A.rules, t.sym = f ∧ t.rhs = q ∧ t.lhsList = l.1
    | Sum.inr l, Sum.inr i, Sum.inl q => ∃ h : i.1 < l.1.length, l.1[i.1]'h = q
    | _, _, _ => False

/-- Transition characterization for `downwardLTS A`. -/
theorem downwardLTS_tr_iff (A : TreeAutomaton Q Γ) (u : DownwardState A) (a : TreeLabel A)
    (v : DownwardState A) :
    (downwardLTS A).Tr u a v ↔
      match u, a, v with
      | Sum.inl q, Sum.inl f, Sum.inr l => ∃ t ∈ A.rules, t.sym = f ∧ t.rhs = q ∧ t.lhsList = l.1
      | Sum.inr l, Sum.inr i, Sum.inl q => ∃ h : i.1 < l.1.length, l.1[i.1]'h = q
      | _, _, _ => False :=
  Iff.rfl

/-- Initial preorder `I^• = Q^• × Q^•` for downward simulation (`main.tex:868-869`). -/
def downwardInit (A : TreeAutomaton Q Γ) : DownwardState A → DownwardState A → Prop :=
  fun _ _ ↦ True

/-- Semantic characterization of `downwardInit A`. -/
theorem downwardInit_iff (A : TreeAutomaton Q Γ) (u v : DownwardState A) :
    downwardInit A u v ↔ True :=
  Iff.rfl

/-- `downwardInit A` is a preorder on `DownwardState A`. -/
instance downwardInit_isPreorder (A : TreeAutomaton Q Γ) :
    IsPreorder (DownwardState A) (downwardInit A) where
  refl := fun _ ↦ trivial
  trans := fun _ _ _ _ _ ↦ trivial

/-- Upward LTS translation `A^⊙ = (Q^⊙, Σ^⊙, δ^⊙)` (`main.tex:871-875`, using `δ_f^⊙` for the
transition from `t(i)^⊙` to `q^⊙`; see Formalization Note 3). -/
def upwardLTS (A : TreeAutomaton Q Γ) : LTS (UpwardState A) (TreeLabel A) where
  Tr := fun u a v ↦
    match u, a, v with
    | Sum.inl q, Sum.inr i, Sum.inr e =>
      ∃ t ∈ A.rules, ∃ hi : i.1 < A.rank t.sym,
        t.lhs ⟨i.1, hi⟩ = q ∧ t.toEnv ⟨i.1, hi⟩ = e.1
    | Sum.inr e, Sum.inl f, Sum.inl q => e.1.sym = f ∧ e.1.rhs = q
    | _, _, _ => False

/-- Transition characterization for `upwardLTS A`. -/
theorem upwardLTS_tr_iff (A : TreeAutomaton Q Γ) (u : UpwardState A) (a : TreeLabel A)
    (v : UpwardState A) :
    (upwardLTS A).Tr u a v ↔
      match u, a, v with
      | Sum.inl q, Sum.inr i, Sum.inr e =>
        ∃ t ∈ A.rules, ∃ hi : i.1 < A.rank t.sym,
          t.lhs ⟨i.1, hi⟩ = q ∧ t.toEnv ⟨i.1, hi⟩ = e.1
      | Sum.inr e, Sum.inl f, Sum.inl q => e.1.sym = f ∧ e.1.rhs = q
      | _, _, _ => False :=
  Iff.rfl

/-- Initial relation `I^⊙` for upward simulation induced by `D` (`main.tex:876-880`, with the
repaired condition `q ∈ F → r ∈ F`; see Formalization Note 3). -/
def upwardInit (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) :
    UpwardState A → UpwardState A → Prop
  | Sum.inl q, Sum.inl r => q ∈ A.final → r ∈ A.final
  | Sum.inr e₁, Sum.inr e₂ =>
    e₁.1.sym = e₂.1.sym ∧
    e₁.1.ctx.length = e₂.1.ctx.length ∧
    ∀ k (h1 : k < e₁.1.ctx.length) (h2 : k < e₂.1.ctx.length),
      match e₁.1.ctx[k]'h1, e₂.1.ctx[k]'h2 with
      | none, none => True
      | some q, some r => D q r
      | _, _ => False
  | _, _ => False

/-- `upwardInit A D` is a preorder whenever `D` is a preorder on `Q`. -/
instance upwardInit_isPreorder (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) [IsPreorder Q D] :
    IsPreorder (UpwardState A) (upwardInit A D) where
  refl := fun u ↦ by
    cases u with
    | inl q => exact id
    | inr e =>
      refine ⟨rfl, rfl, fun k h1 _ ↦ ?_⟩
      cases h : e.1.ctx[k]'h1 with
      | none => trivial
      | some q => exact refl_of D q
  trans := fun u v w huv hvw ↦ by
    match u, v, w with
    | Sum.inl _, Sum.inl _, Sum.inl _ => exact fun h ↦ hvw (huv h)
    | Sum.inl _, Sum.inl _, Sum.inr _ => exact hvw.elim
    | Sum.inl _, Sum.inr _, _ => exact huv.elim
    | Sum.inr _, Sum.inl _, _ => exact huv.elim
    | Sum.inr _, Sum.inr _, Sum.inl _ => exact hvw.elim
    | Sum.inr e₁, Sum.inr e₂, Sum.inr e₃ =>
      refine ⟨huv.1.trans hvw.1, huv.2.1.trans hvw.2.1, fun k h1 h3 ↦ ?_⟩
      have h2 : k < e₂.1.ctx.length := huv.2.1 ▸ h1
      have h12 := huv.2.2 k h1 h2
      have h23 := hvw.2.2 k h2 h3
      cases h1k : e₁.1.ctx[k]'h1 <;> cases h2k : e₂.1.ctx[k]'h2 <;> cases h3k : e₃.1.ctx[k]'h3 <;>
        simp only [h1k, h2k, h3k] at h12 h23 ⊢
      exact trans_of D h12 h23

/-- Characterization of `upwardInit A D` on state pairs `(q^⊙, r^⊙)`. -/
theorem upwardInit_inl_iff (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (q r : Q) :
    upwardInit A D (Sum.inl q) (Sum.inl r) ↔ (q ∈ A.final → r ∈ A.final) :=
  Iff.rfl

/-- Characterization of `upwardInit A D` on environment pairs `(e₁^⊙, e₂^⊙)`. -/
theorem upwardInit_inr_iff (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (e₁ e₂ : EnvNode A) :
    upwardInit A D (Sum.inr e₁) (Sum.inr e₂) ↔
      e₁.1.sym = e₂.1.sym ∧
      e₁.1.ctx.length = e₂.1.ctx.length ∧
      ∀ k (h1 : k < e₁.1.ctx.length) (h2 : k < e₂.1.ctx.length),
        match e₁.1.ctx[k]'h1, e₂.1.ctx[k]'h2 with
        | none, none => True
        | some q, some r => D q r
        | _, _ => False :=
  Iff.rfl

/-- `upwardInit A D` never relates a state `q^⊙` to an environment `e^⊙`. -/
theorem not_upwardInit_inl_inr (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (q : Q) (e : EnvNode A) :
    ¬upwardInit A D (Sum.inl q) (Sum.inr e) :=
  id

/-- `upwardInit A D` never relates an environment `e^⊙` to a state `q^⊙`. -/
theorem not_upwardInit_inr_inl (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (e : EnvNode A) (q : Q) :
    ¬upwardInit A D (Sum.inr e) (Sum.inl q) :=
  id

/-- Downward part of **Theorem 2** (`main.tex:885-888`): `(q^•, r^•) ∈ ∼^• ↔ (q, r) ∈ D`. -/
theorem downward_sim_iff (A : TreeAutomaton Q Γ) (q r : Q) :
    maxSim (downwardLTS A) (downwardInit A) (Sum.inl q) (Sum.inl r) ↔ maxDownwardSim A q r := by
  constructor
  · intro hsim
    let D : Q → Q → Prop := fun q₁ r₁ ↦
      maxSim (downwardLTS A) (downwardInit A) (Sum.inl q₁) (Sum.inl r₁)
    refine le_maxDownwardSim (D := D) ?_ hsim
    intro q₁ r₁ hqr t ht hrhs
    let l₁ : LhsNode A := ⟨t.lhsList, (A.mem_lhsSet _).mpr ⟨t, ht, rfl⟩⟩
    have htr₁ : (downwardLTS A).Tr (Sum.inl q₁) (Sum.inl t.sym) (Sum.inr l₁) :=
      ⟨t, ht, rfl, hrhs, rfl⟩
    obtain ⟨v, htr₂, hsim_l⟩ :=
      maxSim_isHomSimulation (downwardLTS A) (downwardInit A) hqr (Sum.inl t.sym) (Sum.inr l₁) htr₁
    cases v with
    | inl _ => exact htr₂.elim
    | inr l₂ =>
      obtain ⟨t', ht', hsym', hrhs', hlhs'⟩ := htr₂
      cases t' with
      | mk f' lhs' q' =>
        dsimp only at hsym' hrhs' hlhs'
        subst hsym'; subst hrhs'
        refine ⟨lhs', ht', fun i ↦ ?_⟩
        let i' : Fin A.maxRank := ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.rank_le_maxRank ht)⟩
        have hi1 : i'.1 < l₁.1.length := by simp [l₁, i']
        have htr_i1 : (downwardLTS A).Tr (Sum.inr l₁) (Sum.inr i') (Sum.inl (t.lhs i)) :=
          ⟨hi1, by simp [l₁, i']⟩
        obtain ⟨w, htr_i2, hsim_w⟩ :=
          maxSim_isHomSimulation (downwardLTS A) (downwardInit A) hsim_l (Sum.inr i')
            (Sum.inl (t.lhs i)) htr_i1
        cases w with
        | inr _ => exact htr_i2.elim
        | inl r_i =>
          obtain ⟨hi2, hget2⟩ := htr_i2
          have hri : r_i = lhs' i := by
            rw [← hget2]
            simp [← hlhs', i']
          exact hri ▸ hsim_w
  · rintro ⟨D, hD, hqr⟩
    let ρ : DownwardState A → DownwardState A → Prop
      | Sum.inl q₁, Sum.inl r₁ => D q₁ r₁
      | Sum.inr l₁, Sum.inr l₂ =>
        l₁.1.length = l₂.1.length ∧
        ∀ k (h1 : k < l₁.1.length) (h2 : k < l₂.1.length), D (l₁.1[k]'h1) (l₂.1[k]'h2)
      | _, _ => False
    refine le_maxSim (ρ := ρ) (fun _ _ _ ↦ trivial) ?_ hqr
    intro u v huv a u' htr
    cases u <;> cases v <;> try exact huv.elim
    · rename_i q₁ r₁
      cases a <;> cases u' <;> try exact htr.elim
      rename_i f l₁
      obtain ⟨t, ht, hsym, hrhs, hlhs⟩ := htr
      subst hsym
      obtain ⟨lhs', ht', hmatch⟩ := hD q₁ r₁ huv t ht hrhs
      let t' : TARule Q Γ A.rank := ⟨t.sym, lhs', r₁⟩
      let l₂ : LhsNode A := ⟨t'.lhsList, (A.mem_lhsSet _).mpr ⟨t', ht', rfl⟩⟩
      refine ⟨Sum.inr l₂, ⟨t', ht', rfl, rfl, rfl⟩, ?_, ?_⟩
      · rw [← hlhs]; simp [l₂, t']
      · intro k h1 h2
        have hk : k < A.rank t.sym := by simpa [l₂, t'] using h2
        have h1' : l₁.1[k]'h1 = t.lhs ⟨k, hk⟩ := by
          have : l₁.1[k]'h1 = t.lhsList[k]'(by simpa [hlhs] using h1) := by simp [hlhs]
          simpa using this
        have h2' : l₂.1[k]'h2 = lhs' ⟨k, hk⟩ := by simp [l₂, t']
        rw [h1', h2']
        exact hmatch ⟨k, hk⟩
    · rename_i l₁ l₂
      cases a <;> cases u' <;> try exact htr.elim
      rename_i i q₁
      obtain ⟨h1, hget1⟩ := htr
      have h2 : i.1 < l₂.1.length := huv.1 ▸ h1
      refine ⟨Sum.inl (l₂.1[i.1]'h2), ⟨h2, rfl⟩, ?_⟩
      rw [← hget1]
      exact huv.2 i.1 h1 h2

/-- General upward translation theorem for any inducing relation `D`:
`(q^⊙, r^⊙) ∈ ∼^⊙ ↔ (q, r) ∈ U_D`. -/
theorem upward_sim_iff (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) (q r : Q) :
    maxSim (upwardLTS A) (upwardInit A D) (Sum.inl q) (Sum.inl r) ↔ maxUpwardSim A D q r := by
  constructor
  · intro hsim
    let U : Q → Q → Prop := fun q₁ r₁ ↦
      maxSim (upwardLTS A) (upwardInit A D) (Sum.inl q₁) (Sum.inl r₁)
    refine le_maxUpwardSim (U := U) ?_ hsim
    intro q₁ r₁ hqr
    refine ⟨fun t ht i hi ↦ ?_, maxSim_subset hqr⟩
    let i' : Fin A.maxRank := ⟨i.1, Nat.lt_of_lt_of_le i.2 (A.rank_le_maxRank ht)⟩
    let e₁ : EnvNode A := ⟨t.toEnv i, (A.mem_envSet _).mpr ⟨t, ht, i, rfl⟩⟩
    have htr₁ : (upwardLTS A).Tr (Sum.inl q₁) (Sum.inr i') (Sum.inr e₁) :=
      ⟨t, ht, i.2, hi, rfl⟩
    obtain ⟨v, htr₂, hsim_e⟩ :=
      maxSim_isHomSimulation (upwardLTS A) (upwardInit A D) hqr (Sum.inr i') (Sum.inr e₁) htr₁
    cases v with
    | inl _ => exact htr₂.elim
    | inr e₂ =>
      obtain ⟨t', ht', hi', hlhs_i', he₂⟩ := htr₂
      have hinit_e := maxSim_subset hsim_e
      have hsym_eq : t'.sym = t.sym := by
        have h := hinit_e.1
        rw [← he₂] at h
        exact h.symm
      cases t' with
      | mk f' lhs' r' =>
        dsimp only at hsym_eq hi' hlhs_i' he₂
        subst hsym_eq
        -- Match the `Sum.inl t.sym` outgoing transition from `e₁` to obtain `U t.rhs r'`.
        have htr_f1 : (upwardLTS A).Tr (Sum.inr e₁) (Sum.inl t.sym) (Sum.inl t.rhs) :=
          ⟨rfl, rfl⟩
        obtain ⟨w, htr_f2, hsim_w⟩ :=
          maxSim_isHomSimulation (upwardLTS A) (upwardInit A D) hsim_e (Sum.inl t.sym)
            (Sum.inl t.rhs) htr_f1
        cases w with
        | inr _ => exact htr_f2.elim
        | inl wq =>
          have hwq : wq = r' := by
            have h := htr_f2.2
            rw [← he₂] at h
            exact h.symm
          refine ⟨lhs', r', ht', hlhs_i', hwq ▸ hsim_w, fun j hj ↦ ?_⟩
          have hj1 : j.1 < e₁.1.ctx.length := by simp [e₁]
          have hj2 : j.1 < e₂.1.ctx.length := by simp [← he₂]
          have hmatch := hinit_e.2.2 j.1 hj1 hj2
          have hget1 : e₁.1.ctx[j.1]'hj1 = some (t.lhs j) := by
            simp [e₁, hj]
          have hget2 : e₂.1.ctx[j.1]'hj2 = some (lhs' j) := by
            have hi_eq : (⟨i'.1, hi'⟩ : Fin (A.rank t.sym)) = i := Fin.ext rfl
            simp [← he₂, hi_eq, hj]
          simpa [hget1, hget2] using hmatch
  · rintro ⟨U, hU, hqr⟩
    let ρ : UpwardState A → UpwardState A → Prop
      | Sum.inl q₁, Sum.inl r₁ => U q₁ r₁
      | Sum.inr e₁, Sum.inr e₂ => upwardInit A D (Sum.inr e₁) (Sum.inr e₂) ∧ U e₁.1.rhs e₂.1.rhs
      | _, _ => False
    have hρ_sub : ∀ u v, ρ u v → upwardInit A D u v := by
      intro u v huv
      cases u <;> cases v <;> try exact huv.elim
      · exact (hU _ _ huv).2
      · exact huv.1
    refine le_maxSim hρ_sub ?_ hqr
    intro u v huv a u' htr
    cases u <;> cases v <;> try exact huv.elim
    · rename_i q₁ r₁
      cases a <;> cases u' <;> try exact htr.elim
      rename_i i e₁
      obtain ⟨t, ht, hi, hlhs_i, he₁⟩ := htr
      obtain ⟨lhs', r', ht', hlhs'_i, hUr', hDj⟩ := (hU q₁ r₁ huv).1 t ht ⟨i.1, hi⟩ hlhs_i
      let t' : TARule Q Γ A.rank := ⟨t.sym, lhs', r'⟩
      let e₂ : EnvNode A := ⟨t'.toEnv ⟨i.1, hi⟩, (A.mem_envSet _).mpr ⟨t', ht', ⟨i.1, hi⟩, rfl⟩⟩
      refine ⟨Sum.inr e₂, ⟨t', ht', hi, hlhs'_i, rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← he₁]; rfl
      · rw [← he₁]; simp [e₂, t']
      · intro k h1 h2
        have hk : k < A.rank t.sym := by simpa [e₂, t'] using h2
        have hget1 : e₁.1.ctx[k]'h1 =
            if (⟨k, hk⟩ : Fin (A.rank t.sym)) = ⟨i.1, hi⟩ then none else some (t.lhs ⟨k, hk⟩) := by
          have : e₁.1.ctx[k]'h1 = (t.toEnv ⟨i.1, hi⟩).ctx[k]'(by simpa [he₁] using h1) := by
            simp [he₁]
          simpa using this
        have hget2 : e₂.1.ctx[k]'h2 =
            if (⟨k, hk⟩ : Fin (A.rank t.sym)) = ⟨i.1, hi⟩ then none else some (lhs' ⟨k, hk⟩) := by
          simp [e₂, t']
        rw [hget1, hget2]
        by_cases hki : (⟨k, hk⟩ : Fin (A.rank t.sym)) = ⟨i.1, hi⟩
        · simp [hki]
        · simp only [hki, ↓reduceIte]
          exact hDj ⟨k, hk⟩ hki
      · rw [← he₁]; exact hUr'
    · rename_i e₁ e₂
      cases a <;> cases u' <;> try exact htr.elim
      rename_i f q₁
      obtain ⟨hf, hrhs⟩ := htr
      subst hrhs
      refine ⟨Sum.inl e₂.1.rhs, ⟨huv.1.1.symm.trans hf, rfl⟩, huv.2⟩

/-- **Theorem 2** (`\label{tree:sim:theorem}`, `main.tex:885-888`):
for every finite bottom-up tree automaton `A` and all states `q, r ∈ Q`:
`(q^•, r^•) ∈ ∼^• ↔ (q, r) ∈ D` and `(q^⊙, r^⊙) ∈ ∼^⊙ ↔ (q, r) ∈ U`. -/
theorem tree_sim_theorem (A : TreeAutomaton Q Γ) (q r : Q) :
    (maxSim (downwardLTS A) (downwardInit A) (Sum.inl q) (Sum.inl r) ↔ maxDownwardSim A q r) ∧
    (maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) (Sum.inl q) (Sum.inl r) ↔
      maxUpwardSim A (maxDownwardSim A) q r) :=
  ⟨downward_sim_iff A q r, upward_sim_iff A (maxDownwardSim A) q r⟩

/-- **Output-preorder characterization on left-hand sides** (`main.tex:905-906`):
`(q_1 ... q_n^•, r_1 ... r_m^•) ∈ Out ↔ n ≤ m`. -/
theorem downward_outputPreorder_lhs_iff (A : TreeAutomaton Q Γ) (l₁ l₂ : LhsNode A) :
    outputPreorder (downwardLTS A) (Sum.inr l₁) (Sum.inr l₂) ↔ l₁.1.length ≤ l₂.1.length := by
  rw [outputPreorder_iff]
  constructor
  · intro hout
    by_contra hlt
    have hgt : l₂.1.length < l₁.1.length := Nat.lt_of_not_ge hlt
    have hle_max : l₁.1.length ≤ A.maxRank := A.length_le_maxRank_of_mem_lhsSet l₁.2
    let i : Fin A.maxRank := ⟨l₂.1.length, Nat.lt_of_lt_of_le hgt hle_max⟩
    have h1 : (downwardLTS A).HasOutLabel (Sum.inr l₁) (Sum.inr i) :=
      ⟨Sum.inl (l₁.1[i.1]'hgt), hgt, rfl⟩
    obtain ⟨v, hv⟩ := hout (Sum.inr i) h1
    cases v with
    | inr _ => exact hv.elim
    | inl _ => exact lt_irrefl l₂.1.length hv.1
  · intro hle a ha
    cases a with
    | inl f =>
      obtain ⟨v, hv⟩ := ha
      cases v <;> exact hv.elim
    | inr i =>
      obtain ⟨v, hv⟩ := ha
      cases v with
      | inr _ => exact hv.elim
      | inl _ =>
        have hi2 : i.1 < l₂.1.length := Nat.lt_of_lt_of_le hv.1 hle
        exact ⟨Sum.inl (l₂.1[i.1]'hi2), hi2, rfl⟩

/-- **Output-preorder characterization on environments** (`main.tex:904-905`):
`(e₁^⊙, e₂^⊙) ∈ Out ↔ e₁.sym = e₂.sym`. -/
theorem upward_outputPreorder_env_iff (A : TreeAutomaton Q Γ) (e₁ e₂ : EnvNode A) :
    outputPreorder (upwardLTS A) (Sum.inr e₁) (Sum.inr e₂) ↔ e₁.1.sym = e₂.1.sym := by
  rw [outputPreorder_iff]
  constructor
  · intro hout
    have h1 : (upwardLTS A).HasOutLabel (Sum.inr e₁) (Sum.inl e₁.1.sym) :=
      ⟨Sum.inl e₁.1.rhs, rfl, rfl⟩
    obtain ⟨v, hv⟩ := hout (Sum.inl e₁.1.sym) h1
    cases v with
    | inr _ => exact hv.elim
    | inl _ => exact hv.1.symm
  · intro hsym a ha
    cases a with
    | inr i =>
      obtain ⟨v, hv⟩ := ha
      cases v <;> exact hv.elim
    | inl f =>
      obtain ⟨v, hv⟩ := ha
      cases v with
      | inr _ => exact hv.elim
      | inl _ =>
        exact ⟨Sum.inl e₂.1.rhs, hsym.symm.trans hv.1, rfl⟩

end LTSTranslations

section SimulationExtensions

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Extension of `maxDownwardSim A` to `LhsNode A` (`main.tex:915-918`):
`(q_1 ... q_n, r_1 ... r_m) ∈ D` iff `n = m` and `(q_i, r_i) ∈ D` for each `i`. -/
def downwardSimLhs (A : TreeAutomaton Q Γ) (l₁ l₂ : LhsNode A) : Prop :=
  l₁.1.length = l₂.1.length ∧
    ∀ k (h1 : k < l₁.1.length) (h2 : k < l₂.1.length),
      maxDownwardSim A (l₁.1[k]'h1) (l₂.1[k]'h2)

/-- `downwardSimLhs A` is a preorder on `LhsNode A`. -/
instance downwardSimLhs_isPreorder (A : TreeAutomaton Q Γ) :
    IsPreorder (LhsNode A) (downwardSimLhs A) where
  refl := fun _ ↦ ⟨rfl, fun _ _ _ ↦ refl_of (maxDownwardSim A) _⟩
  trans := fun _ _ _ h12 h23 ↦
    ⟨h12.1.trans h23.1, fun k h1 h3 ↦
      trans_of (maxDownwardSim A) (h12.2 k h1 (h12.1 ▸ h1)) (h23.2 k (h12.1 ▸ h1) h3)⟩

/-- Exact characterization of `∼^•` on left-hand sides: `(l₁^•, l₂^•) ∈ ∼^•` iff `l₁.length ≤
l₂.length` and `D (l₁[k]) (l₂[k])` for all `k < l₁.length`. -/
theorem downward_sim_lhs_iff (A : TreeAutomaton Q Γ) (l₁ l₂ : LhsNode A) :
    maxSim (downwardLTS A) (downwardInit A) (Sum.inr l₁) (Sum.inr l₂) ↔
      l₁.1.length ≤ l₂.1.length ∧
      ∀ k (h1 : k < l₁.1.length) (h2 : k < l₂.1.length),
        maxDownwardSim A (l₁.1[k]'h1) (l₂.1[k]'h2) := by
  constructor
  · intro hsim
    have hlen : l₁.1.length ≤ l₂.1.length :=
      (downward_outputPreorder_lhs_iff A l₁ l₂).mp
        (isHomSimulation_subset_outputPreorder
          (maxSim_isHomSimulation (downwardLTS A) (downwardInit A)) hsim)
    refine ⟨hlen, fun k h1 h2 ↦ ?_⟩
    have hk_max : k < A.maxRank := Nat.lt_of_lt_of_le h1 (A.length_le_maxRank_of_mem_lhsSet l₁.2)
    let i : Fin A.maxRank := ⟨k, hk_max⟩
    have htr1 : (downwardLTS A).Tr (Sum.inr l₁) (Sum.inr i) (Sum.inl (l₁.1[k]'h1)) := ⟨h1, rfl⟩
    obtain ⟨w, htr2, hsim_w⟩ :=
      maxSim_isHomSimulation (downwardLTS A) (downwardInit A) hsim (Sum.inr i)
        (Sum.inl (l₁.1[k]'h1)) htr1
    cases w with
    | inr _ => exact htr2.elim
    | inl q₂ =>
      obtain ⟨_, hq₂⟩ := htr2
      exact (downward_sim_iff A _ _).mp (hq₂ ▸ hsim_w)
  · rintro ⟨hlen, hmatch⟩
    let ρ : DownwardState A → DownwardState A → Prop := fun u v ↦
      maxSim (downwardLTS A) (downwardInit A) u v ∨ (u = Sum.inr l₁ ∧ v = Sum.inr l₂)
    refine le_maxSim (ρ := ρ) (fun _ _ _ ↦ trivial) ?_ (Or.inr ⟨rfl, rfl⟩)
    intro u v huv a u' htr
    rcases huv with hsim | ⟨rfl, rfl⟩
    · obtain ⟨v', htr', hsim'⟩ :=
        maxSim_isHomSimulation (downwardLTS A) (downwardInit A) hsim a u' htr
      exact ⟨v', htr', Or.inl hsim'⟩
    · cases a <;> cases u' <;> try exact htr.elim
      rename_i i q₁
      obtain ⟨h1, hq1⟩ := htr
      have h2 : i.1 < l₂.1.length := Nat.lt_of_lt_of_le h1 hlen
      refine ⟨Sum.inl (l₂.1[i.1]'h2), ⟨h2, rfl⟩, Or.inl ?_⟩
      rw [← hq1]
      exact (downward_sim_iff A _ _).mpr (hmatch i.1 h1 h2)

/-- Mutual simulation `∼^• ∩ (∼^•)⁻¹` on `LhsNode A` coincides with mutual `downwardSimLhs A`
(`main.tex:915-918`). -/
theorem downward_sim_equiv_lhs_iff (A : TreeAutomaton Q Γ) (l₁ l₂ : LhsNode A) :
    (maxSim (downwardLTS A) (downwardInit A) (Sum.inr l₁) (Sum.inr l₂) ∧
      maxSim (downwardLTS A) (downwardInit A) (Sum.inr l₂) (Sum.inr l₁)) ↔
    (downwardSimLhs A l₁ l₂ ∧ downwardSimLhs A l₂ l₁) := by
  rw [downward_sim_lhs_iff, downward_sim_lhs_iff]
  unfold downwardSimLhs
  constructor
  · rintro ⟨⟨h12, hm12⟩, ⟨h21, hm21⟩⟩
    exact ⟨⟨le_antisymm h12 h21, hm12⟩, ⟨le_antisymm h21 h12, hm21⟩⟩
  · rintro ⟨⟨h12, hm12⟩, ⟨h21, hm21⟩⟩
    exact ⟨⟨le_of_eq h12, hm12⟩, ⟨le_of_eq h21, hm21⟩⟩

/-- Extension of `maxUpwardSim A (maxDownwardSim A)` to `EnvNode A` (`main.tex:918-924`):
`(e₁, e₂) ∈ U` iff `(e₁^⊙, e₂^⊙) ∈ I^⊙` and `(e₁.rhs, e₂.rhs) ∈ U`. -/
def upwardSimEnv (A : TreeAutomaton Q Γ) (e₁ e₂ : EnvNode A) : Prop :=
  upwardInit A (maxDownwardSim A) (Sum.inr e₁) (Sum.inr e₂) ∧
    maxUpwardSim A (maxDownwardSim A) e₁.1.rhs e₂.1.rhs

/-- `upwardSimEnv A` is a preorder on `EnvNode A`. -/
instance upwardSimEnv_isPreorder (A : TreeAutomaton Q Γ) :
    IsPreorder (EnvNode A) (upwardSimEnv A) where
  refl := fun e ↦ ⟨refl_of (upwardInit A (maxDownwardSim A)) (Sum.inr e),
    refl_of (maxUpwardSim A (maxDownwardSim A)) e.1.rhs⟩
  trans := fun _ _ _ h12 h23 ↦
    ⟨trans_of (upwardInit A (maxDownwardSim A)) h12.1 h23.1,
     trans_of (maxUpwardSim A (maxDownwardSim A)) h12.2 h23.2⟩

/-- Exact characterization of `∼^⊙` on environments: `(e₁^⊙, e₂^⊙) ∈ ∼^⊙ ↔ upwardSimEnv A e₁ e₂`
(`main.tex:918-924`). -/
theorem upward_sim_env_iff (A : TreeAutomaton Q Γ) (e₁ e₂ : EnvNode A) :
    maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) (Sum.inr e₁) (Sum.inr e₂) ↔
      upwardSimEnv A e₁ e₂ := by
  constructor
  · intro hsim
    refine ⟨maxSim_subset hsim, ?_⟩
    have htr1 : (upwardLTS A).Tr (Sum.inr e₁) (Sum.inl e₁.1.sym) (Sum.inl e₁.1.rhs) := ⟨rfl, rfl⟩
    obtain ⟨w, htr2, hsim_w⟩ :=
      maxSim_isHomSimulation (upwardLTS A) (upwardInit A (maxDownwardSim A)) hsim
        (Sum.inl e₁.1.sym) (Sum.inl e₁.1.rhs) htr1
    cases w with
    | inr _ => exact htr2.elim
    | inl q₂ => exact (upward_sim_iff A (maxDownwardSim A) _ _).mp (htr2.2 ▸ hsim_w)
  · rintro ⟨hinit, hU⟩
    let ρ : UpwardState A → UpwardState A → Prop := fun u v ↦
      maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) u v ∨
        (u = Sum.inr e₁ ∧ v = Sum.inr e₂)
    have hρ_sub : ∀ u v, ρ u v → upwardInit A (maxDownwardSim A) u v := by
      rintro u v (hsim | ⟨rfl, rfl⟩)
      · exact maxSim_subset hsim
      · exact hinit
    refine le_maxSim hρ_sub ?_ (Or.inr ⟨rfl, rfl⟩)
    intro u v huv a u' htr
    rcases huv with hsim | ⟨rfl, rfl⟩
    · obtain ⟨v', htr', hsim'⟩ :=
        maxSim_isHomSimulation (upwardLTS A) (upwardInit A (maxDownwardSim A)) hsim a u' htr
      exact ⟨v', htr', Or.inl hsim'⟩
    · cases a <;> cases u' <;> try exact htr.elim
      rename_i f q₁
      obtain ⟨hf, hrhs⟩ := htr
      subst hrhs
      refine ⟨Sum.inl e₂.1.rhs, ⟨hinit.1.symm.trans hf, rfl⟩,
        Or.inl ((upward_sim_iff A (maxDownwardSim A) _ _).mpr hU)⟩

end SimulationExtensions

section FormalizationNote3

/-- The literal initial relation `I^⊙_lit` written on `main.tex:878`, which reverses condition (ii)
of upward simulation to `r ∈ F → q ∈ F`. -/
def upwardLiteralInit {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (A : TreeAutomaton Q Γ) (D : Q → Q → Prop) : UpwardState A → UpwardState A → Prop
  | Sum.inl q, Sum.inl r => r ∈ A.final → q ∈ A.final
  | Sum.inr e₁, Sum.inr e₂ => upwardInit A D (Sum.inr e₁) (Sum.inr e₂)
  | _, _ => False

/-- **Formalization Note 3 (`main.tex:878` vs `main.tex:827, 885-888`)**:
under the literal condition `r ∈ F → q ∈ F` from `main.tex:878`, Theorem 2 (`tree:sim:theorem`)
fails on a 2-state tree automaton with `Δ = ∅` and `F = {1}`: `(0, 1) ∈ U`, whereas
`(0^⊙, 1^⊙) ∉ ∼^⊙_lit`. -/
theorem upward_literal_init_counterexample :
    ∃ (A : TreeAutomaton (Fin 2) Empty) (q r : Fin 2),
      maxUpwardSim A (maxDownwardSim A) q r ∧
      ¬maxSim (upwardLTS A) (upwardLiteralInit A (maxDownwardSim A)) (Sum.inl q) (Sum.inl r) := by
  let A : TreeAutomaton (Fin 2) Empty :=
    { rank := Empty.elim
      rules := ∅
      final := {1} }
  refine ⟨A, 0, 1, ?_, ?_⟩
  · refine le_maxUpwardSim (U := fun q r ↦ q = 0 ∧ r = 1) ?_ ⟨rfl, rfl⟩
    rintro q r ⟨rfl, rfl⟩
    refine ⟨fun t ht ↦ (Finset.notMem_empty t ht).elim, fun h0F ↦ ?_⟩
    exact ((by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h0F).elim
  · intro hsim
    have hinit : upwardLiteralInit A (maxDownwardSim A) (Sum.inl 0) (Sum.inl 1) :=
      maxSim_subset hsim
    have h0F : (0 : Fin 2) ∈ A.final := hinit (by decide)
    exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h0F

end FormalizationNote3

end Papers.arxiv_2307_04235
