module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Papers.arxiv_2302_00635.SatMemory

/-!
# Propositional Primitives, Tseitin 3-CNF Conversion, and Compositional `SatCnf` Gate Builder

Formalization of the Boolean expression primitives, auxiliary connectives (`Xor`, `Majority`,
`Equivalence`), De Morgan / Tseitin 3-CNF conversion patterns, multi-ary conjunction binarization,
and literal-word gate emission into `SatCnf` from Section 5.3 of Sergejs Kozlovičs, *Shared SAT
Solvers and SAT Memory in Distributed Business Applications* (`arXiv:2302.00635`,
`main.tex:251-285, 318`).

## Main definitions

* `Papers.arxiv_2302_00635.propXor`, `propMaj`, `propEquiv`: auxiliary Boolean operators built
  from `And`, `Or`, and `Not` over `Cslib.Logic.PL.Proposition` (`main.tex:260, 279`).
* `Papers.arxiv_2302_00635.equivAndClauses`, `equivOrClauses`, `equivNotClauses`: truth-table
  3-CNF clauses for 3-literal equivalences (`main.tex:281-285`).
* `Papers.arxiv_2302_00635.ValidStep`: compositional `SatCnf` builder invariant ensuring variable
  monotonicity, well-formedness, 3-CNF clause width, deterministic extension, and uniqueness of
  all newly allocated auxiliary variables.
* `Papers.arxiv_2302_00635.emitConst`, `emitAnd`, `emitOr`, `emitXor`, `emitMaj`, `emitMux`,
  `emitHalfAdder`, `emitFullAdder`, `binarizeConj`: compositional gate emitters on `SatCnf`.
* `Papers.arxiv_2302_00635.LitWord`: `m`-bit integer represented as `Fin m → Literal ℕ`
  (`main.tex:251`), with zero-variable `LitWord.negate` and `LitWord.signExtend`.

## Main results

* `eval_propXor`, `eval_propMaj`, `eval_propEquiv`, `eval_deMorgan_and`, `eval_deMorgan_or`,
  `eval_fullAdder_arith`: semantics of auxiliary connectives and full-adder arithmetic via
  `Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`.
* `prop_tseitin_equisatisfiable`, `prop_tseitin_unique_extension`, `prop_tseitin_three_cnf`:
  direct recall of `Cslib.Logic.PL.Proposition.tseitinCNF` theorems (`main.tex:277-285, 318`).
* `ValidStep.refl`, `ValidStep.trans`, `ValidStep.unique_extension`, `ValidStep.of_newVar_spec`:
  compositional soundness and unique-extension laws for the `SatCnf` formula builder.
* `emitAnd_valid`, `emitOr_valid`, `emitXor_valid`, `emitMaj_valid`, `emitMux_valid`,
  `emitHalfAdder_valid`, `emitFullAdder_valid`, `binarizeConj_valid`: gate-level soundness,
  uniqueness, and exact variable/clause counts.
-/

public section

namespace Papers.arxiv_2302_00635

open Cslib.Logic.PL

/-! ### Auxiliary Boolean Operators on `Proposition` (`main.tex:260, 279-280`) -/

section PropConnectives

variable {Atom : Type*}

/-- Exclusive disjunction expressed via `And`, `Or`, and `Not` (`main.tex:260, 279`). -/
def propXor (A B : Proposition Atom) : Proposition Atom :=
  .and (.or A B) (.neg (.and A B))

/-- Majority of 3 Boolean expressions expressed via `And` and `Or` (`main.tex:260, 279`). -/
def propMaj (A B C : Proposition Atom) : Proposition Atom :=
  .or (.or (.and A B) (.and B C)) (.and A C)

/-- Logical equivalence expressed via `And`, `Or`, and `Not` (`main.tex:260, 279`). -/
def propEquiv (A B : Proposition Atom) : Proposition Atom :=
  .or (.and A B) (.and (.neg A) (.neg B))

/-- Boolean semantics of `Proposition.neg`. -/
theorem eval_prop_neg (v : Atom → Bool) (A : Proposition Atom) :
    (Proposition.neg A).eval v = !A.eval v := by
  have hnot : Proposition.neg A = Proposition.imp A .falsum := rfl
  rw [hnot, Proposition.eval_imp_bool, Proposition.eval_falsum_bool]
  simp

/-- Boolean semantics of `propXor`. -/
@[simp]
theorem eval_propXor (v : Atom → Bool) (A B : Proposition Atom) :
    (propXor A B).eval v = (A.eval v ^^ B.eval v) := by
  simp only [propXor, Proposition.eval_and_bool, Proposition.eval_or_bool, eval_prop_neg]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- Boolean semantics of `propMaj` agrees with `Cslib.Circuits.Boolean.maj3`. -/
@[simp]
theorem eval_propMaj (v : Atom → Bool) (A B C : Proposition Atom) :
    (propMaj A B C).eval v =
      Cslib.Circuits.Boolean.maj3 (A.eval v) (B.eval v) (C.eval v) := by
  simp only [propMaj, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Cslib.Circuits.Boolean.maj3]
  cases A.eval v <;> cases B.eval v <;> cases C.eval v <;> rfl

/-- Boolean semantics of `propEquiv`. -/
@[simp]
theorem eval_propEquiv (v : Atom → Bool) (A B : Proposition Atom) :
    (propEquiv A B).eval v = (A.eval v == B.eval v) := by
  simp only [propEquiv, Proposition.eval_or_bool, Proposition.eval_and_bool, eval_prop_neg]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- De Morgan's law for negated conjunction (`main.tex:280`). -/
theorem eval_deMorgan_and (v : Atom → Bool) (A B : Proposition Atom) :
    (Proposition.neg (.and A B)).eval v =
      (Proposition.or (.neg A) (.neg B)).eval v := by
  simp only [eval_prop_neg, Proposition.eval_and_bool, Proposition.eval_or_bool]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- De Morgan's law for negated disjunction (`main.tex:280`). -/
theorem eval_deMorgan_or (v : Atom → Bool) (A B : Proposition Atom) :
    (Proposition.neg (.or A B)).eval v =
      (Proposition.and (.neg A) (.neg B)).eval v := by
  simp only [eval_prop_neg, Proposition.eval_and_bool, Proposition.eval_or_bool]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- Full-adder arithmetic identity connecting `propXor` and `propMaj` (`main.tex:260, 265`) via
`Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`. -/
theorem eval_fullAdder_arith (v : Atom → Bool) (A B C : Proposition Atom) :
    ((propXor (propXor A B) C).eval v).toNat + 2 * ((propMaj A B C).eval v).toNat =
      (A.eval v).toNat + (B.eval v).toNat + (C.eval v).toNat := by
  simp only [eval_propXor, eval_propMaj]
  exact Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3
    (A.eval v) (B.eval v) (C.eval v)

/-- Recall of equisatisfiability of the Tseitin 3-CNF transformation (`main.tex:277-285, 318`)
from `CslibFrontier.Logics.Propositional.TseitinCNF`. -/
theorem prop_tseitin_equisatisfiable (A : Proposition Atom) :
    A.tseitinCNF.Satisfiable ↔ ∃ v : Atom → Bool, A.eval v = true :=
  Proposition.satisfiable_tseitinCNF_iff A

/-- Recall of uniqueness of Tseitin auxiliary-variable extensions (`main.tex:227, 281-285`)
from `CslibFrontier.Logics.Propositional.TseitinCNF`. -/
theorem prop_tseitin_unique_extension {σ τ : Atom ⊕ Proposition Atom → Bool}
    {A : Proposition Atom} (hσ : A.tseitinCNF.eval σ = true)
    (hτ : A.tseitinCNF.eval τ = true) (hatoms : σ ∘ Sum.inl = τ ∘ Sum.inl)
    {y : Atom ⊕ Proposition Atom} (hy : y ∈ A.tseitinCNF.vars) : σ y = τ y :=
  Proposition.eq_of_eval_tseitinCNF hσ hτ hatoms hy

/-- Recall that every clause emitted by `Proposition.tseitinCNF` has at most 3 literals
(`main.tex:283-285, 318`). -/
theorem prop_tseitin_three_cnf {A : Proposition Atom}
    {c : Clause (Atom ⊕ Proposition Atom)} (hc : c ∈ A.tseitinCNF) : c.length ≤ 3 :=
  Proposition.length_le_three_of_mem_tseitinCNF hc

end PropConnectives

/-! ### 3-CNF Truth-Table Clauses for 3-Literal Equivalences (`main.tex:281-285`) -/

/-- Truth-table 3-CNF clauses encoding `x_z ↔ (a ∧ b)` (`main.tex:283-284`). -/
def equivAndClauses (z : ℕ) (a b : Literal ℕ) : CNF ℕ :=
  [[(z, false), a], [(z, false), b], [(z, true), a.negate, b.negate]]

/-- Truth-table 3-CNF clauses encoding `x_z ↔ (a ∨ b)` (`main.tex:283-284`). -/
def equivOrClauses (z : ℕ) (a b : Literal ℕ) : CNF ℕ :=
  [[(z, true), a.negate], [(z, true), b.negate], [(z, false), a, b]]

/-- Truth-table 2-CNF clauses encoding `x_z ↔ ¬a` (`main.tex:283-284`). -/
def equivNotClauses (z : ℕ) (a : Literal ℕ) : CNF ℕ :=
  [[(z, false), a.negate], [(z, true), a]]

/-- Exact semantics of `equivAndClauses`: holds iff `σ z = (a.eval σ && b.eval σ)`. -/
theorem eval_equivAndClauses_iff (z : ℕ) (a b : Literal ℕ) (σ : ℕ → Bool) :
    (equivAndClauses z a b).eval σ = true ↔ σ z = (a.eval σ && b.eval σ) := by
  simp only [equivAndClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, Literal.eval_negate, Bool.and_eq_true]
  cases σ z <;> cases a.eval σ <;> cases b.eval σ <;> decide

/-- Exact semantics of `equivOrClauses`: holds iff `σ z = (a.eval σ || b.eval σ)`. -/
theorem eval_equivOrClauses_iff (z : ℕ) (a b : Literal ℕ) (σ : ℕ → Bool) :
    (equivOrClauses z a b).eval σ = true ↔ σ z = (a.eval σ || b.eval σ) := by
  simp only [equivOrClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, Literal.eval_negate, Bool.and_eq_true]
  cases σ z <;> cases a.eval σ <;> cases b.eval σ <;> decide

/-- Exact semantics of `equivNotClauses`: holds iff `σ z = !a.eval σ`. -/
theorem eval_equivNotClauses_iff (z : ℕ) (a : Literal ℕ) (σ : ℕ → Bool) :
    (equivNotClauses z a).eval σ = true ↔ σ z = !a.eval σ := by
  simp only [equivNotClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, Literal.eval_negate, Bool.and_eq_true]
  cases σ z <;> cases a.eval σ <;> decide

/-- Every clause of `equivAndClauses` has width at most 3. -/
theorem length_le_three_of_mem_equivAndClauses {z : ℕ} {a b : Literal ℕ}
    {c : Clause ℕ} (hc : c ∈ equivAndClauses z a b) : c.length ≤ 3 := by
  simp only [equivAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- Every clause of `equivOrClauses` has width at most 3. -/
theorem length_le_three_of_mem_equivOrClauses {z : ℕ} {a b : Literal ℕ}
    {c : Clause ℕ} (hc : c ∈ equivOrClauses z a b) : c.length ≤ 3 := by
  simp only [equivOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- Every clause of `equivNotClauses` has width at most 3. -/
theorem length_le_three_of_mem_equivNotClauses {z : ℕ} {a : Literal ℕ}
    {c : Clause ℕ} (hc : c ∈ equivNotClauses z a) : c.length ≤ 3 := by
  simp only [equivNotClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp

/-! ### Compositional `SatCnf` Formula-Builder Invariant (`ValidStep`) -/

/-- **Compositional invariant for stateful `SatCnf` gate construction**:
records that transforming `st₀` to `st₁` allocates fresh variables monotonically, preserves
well-formedness, adds only 3-CNF clauses, and has a deterministic extension map `ext` depending
solely on `< st₀.numVars` that extends every model of `st₀` to a model of `st₁` and uniquely
determines every model of `st₁` on all variables `< st₁.numVars`. -/
structure ValidStep (st₀ st₁ : SatCnf) (ext : (ℕ → Bool) → (ℕ → Bool)) : Prop where
  /-- Variable count is non-decreasing. -/
  numVars_le : st₀.numVars ≤ st₁.numVars
  /-- Well-formedness is preserved. -/
  wellFormed : st₀.WellFormed → st₁.WellFormed
  /-- Every newly added clause has width at most 3. -/
  clauses_width_le : ∀ c ∈ st₁.clauses, c ∈ st₀.clauses ∨ c.length ≤ 3
  /-- `ext σ` agrees with `σ` on all previously allocated variables `< st₀.numVars`. -/
  ext_agree : ∀ σ v, v < st₀.numVars → ext σ v = σ v
  /-- On `< st₁.numVars`, `ext σ` depends only on the values of `σ` on `< st₀.numVars`. -/
  ext_congr : ∀ σ τ, (∀ v < st₀.numVars, σ v = τ v) →
    ∀ v < st₁.numVars, ext σ v = ext τ v
  /-- Every satisfying assignment of `st₀` extends via `ext` to a satisfying assignment of `st₁`. -/
  forward : ∀ σ, st₀.clauses.eval σ = true → st₁.clauses.eval (ext σ) = true
  /-- Every satisfying assignment `τ` of `st₁` satisfies `st₀` and matches `ext τ` on
  `< st₁.numVars`. -/
  backward : ∀ τ, st₁.clauses.eval τ = true →
    st₀.clauses.eval τ = true ∧ ∀ v < st₁.numVars, τ v = ext τ v

/-- Reflexive `ValidStep` (no variables or clauses added). -/
theorem ValidStep.refl (st : SatCnf) : ValidStep st st id where
  numVars_le := le_rfl
  wellFormed := id
  clauses_width_le := fun _ hc => Or.inl hc
  ext_agree := fun _ _ _ => rfl
  ext_congr := fun _ _ h v hv => h v hv
  forward := fun _ h => h
  backward := fun _ h => ⟨h, fun _ _ => rfl⟩

/-- Transitive composition of two `ValidStep`s. -/
theorem ValidStep.trans {st₀ st₁ st₂ : SatCnf} {f₁ f₂ : (ℕ → Bool) → (ℕ → Bool)}
    (h₁ : ValidStep st₀ st₁ f₁) (h₂ : ValidStep st₁ st₂ f₂) :
    ValidStep st₀ st₂ (fun σ => f₂ (f₁ σ)) where
  numVars_le := le_trans h₁.numVars_le h₂.numVars_le
  wellFormed := fun hwf => h₂.wellFormed (h₁.wellFormed hwf)
  clauses_width_le := fun c hc => by
    rcases h₂.clauses_width_le c hc with h1 | hlen
    · exact h₁.clauses_width_le c h1
    · exact Or.inr hlen
  ext_agree := fun σ v hv => by
    rw [h₂.ext_agree (f₁ σ) v (lt_of_lt_of_le hv h₁.numVars_le), h₁.ext_agree σ v hv]
  ext_congr := fun σ τ hagree v hv =>
    h₂.ext_congr (f₁ σ) (f₁ τ) (h₁.ext_congr σ τ hagree) v hv
  forward := fun σ hσ => h₂.forward (f₁ σ) (h₁.forward σ hσ)
  backward := fun τ hτ => by
    obtain ⟨hτ1, heq2⟩ := h₂.backward τ hτ
    obtain ⟨hτ0, heq1⟩ := h₁.backward τ hτ1
    refine ⟨hτ0, fun v hv => ?_⟩
    rw [heq2 v hv]
    exact h₂.ext_congr τ (f₁ τ) heq1 v hv

/-- **Uniqueness of auxiliary-variable extensions**: any two satisfying assignments of `st₁` that
agree on `< st₀.numVars` agree on all allocated variables `< st₁.numVars`. -/
theorem ValidStep.unique_extension {st₀ st₁ : SatCnf} {ext : (ℕ → Bool) → (ℕ → Bool)}
    (h : ValidStep st₀ st₁ ext) {τ₁ τ₂ : ℕ → Bool}
    (hτ₁ : st₁.clauses.eval τ₁ = true) (hτ₂ : st₁.clauses.eval τ₂ = true)
    (hagree : ∀ v < st₀.numVars, τ₁ v = τ₂ v) :
    ∀ v < st₁.numVars, τ₁ v = τ₂ v := by
  intro v hv
  rw [(h.backward τ₁ hτ₁).2 v hv, (h.backward τ₂ hτ₂).2 v hv]
  exact h.ext_congr τ₁ τ₂ hagree v hv

/-- Evaluating a well-formed literal `< st₁.numVars` under a model `τ` of `st₁` agrees with
evaluating it under `ext τ`. -/
theorem ValidStep.eval_lit_eq_ext {st₀ st₁ : SatCnf} {ext : (ℕ → Bool) → (ℕ → Bool)}
    (h : ValidStep st₀ st₁ ext) {l : Literal ℕ} (hl : l.1 < st₁.numVars)
    {τ : ℕ → Bool} (hτ : st₁.clauses.eval τ = true) :
    l.eval τ = l.eval (ext τ) := by
  simp only [Literal.eval, (h.backward τ hτ).2 l.1 hl]

private theorem cnf_eval_congr_lt {m : SatCnf} (hwf : m.WellFormed) {σ τ : ℕ → Bool}
    (h : ∀ v < m.numVars, σ v = τ v) :
    m.clauses.eval σ = m.clauses.eval τ := by
  apply CNF.eval_congr
  intro v hv
  rcases (CNF.mem_vars).mp hv with ⟨c, hc, b, hmem⟩
  exact h v (hwf.lit_lt hc hmem)

/-- Master constructor for single-variable 3-CNF gate emission: allocating fresh variable
`z = st.numVars` and adding 3-CNF clauses `cs` whose semantics force `σ z = val σ` (where `val`
depends only on `< st.numVars`) yields a `ValidStep`. -/
theorem ValidStep.of_newVar_spec {st : SatCnf} (hwf : st.WellFormed)
    (cs : CNF ℕ) (val : (ℕ → Bool) → Bool)
    (hcs_wf : ∀ c ∈ cs, ∀ l ∈ c, l.1 < st.numVars + 1)
    (hcs_len : ∀ c ∈ cs, c.length ≤ 3)
    (hval_congr : ∀ σ τ, (∀ v < st.numVars, σ v = τ v) → val σ = val τ)
    (hcs_spec : ∀ σ, cs.eval σ = true ↔ σ st.numVars = val σ) :
    ValidStep st ((st.addVariable).2.addClauses cs)
      (fun σ => Function.update σ st.numVars (val σ)) where
  numVars_le := by simp
  wellFormed := fun h => by
    apply SatCnf.wellFormed_addClauses (SatCnf.wellFormed_addVariable h)
    simpa using hcs_wf
  clauses_width_le := fun c hc => by
    rcases (SatCnf.mem_clauses_addClauses_iff _ _ _).mp hc with ⟨c₀, hc₀, rfl⟩ | hmem
    · exact Or.inr (by rw [length_sortClause]; exact hcs_len c₀ hc₀)
    · rw [SatCnf.clauses_addVariable] at hmem
      exact Or.inl hmem
  ext_agree := fun σ v hv => Function.update_of_ne (by omega) _ _
  ext_congr := fun σ τ hagree v hv => by
    simp only [SatCnf.numVars_addClauses, SatCnf.numVars_addVariable] at hv
    by_cases hveq : v = st.numVars
    · subst hveq
      simp only [Function.update_self]
      exact hval_congr σ τ hagree
    · rw [Function.update_of_ne hveq, Function.update_of_ne hveq]
      exact hagree v (by omega)
  forward := fun σ hσ => by
    rw [SatCnf.eval_addClauses, SatCnf.clauses_addVariable, Bool.and_eq_true]
    have hagree : ∀ v < st.numVars, Function.update σ st.numVars (val σ) v = σ v :=
      fun v hv => Function.update_of_ne (by omega) _ _
    constructor
    · rw [hcs_spec, Function.update_self]
      exact (hval_congr _ σ hagree).symm
    · rw [cnf_eval_congr_lt hwf hagree]
      exact hσ
  backward := fun τ hτ => by
    rw [SatCnf.eval_addClauses, SatCnf.clauses_addVariable, Bool.and_eq_true] at hτ
    refine ⟨hτ.2, fun v hv => ?_⟩
    simp only [SatCnf.numVars_addClauses, SatCnf.numVars_addVariable] at hv
    by_cases hveq : v = st.numVars
    · subst hveq
      rw [Function.update_self]
      exact (hcs_spec τ).mp hτ.1
    · rw [Function.update_of_ne hveq]

/-! ### Primitive Gate Emitters on `SatCnf` (`main.tex:260, 264-265, 279-285`) -/

/-- Emit a constant Boolean literal `b` into `st` using 1 fresh variable and 1 unit clause. -/
def emitConst (st : SatCnf) (b : Bool) : Literal ℕ × SatCnf :=
  let (z, st1) := st.addVariable
  ((z, true), st1.addClauses [[(z, b)]])

/-- `emitConst` specification: `ValidStep`, literal evaluates to `b`, `+1` variable, `≤ +1`
clause. -/
theorem emitConst_spec {st : SatCnf} (hwf : st.WellFormed) (b : Bool) :
    let res := emitConst st b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = b) ∧
      res.2.numVars = st.numVars + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 1 := by
  refine ⟨fun σ => Function.update σ st.numVars b, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitConst]
    rw [SatCnf.addVariable_fst]
    apply ValidStep.of_newVar_spec hwf [[(st.numVars, b)]] (fun _ => b)
    · intro c hc l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      omega
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp
    · intro _ _ _; rfl
    · intro σ
      simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  · simp [emitConst]
  · intro σ
    simp [emitConst, Literal.eval]
  · simp [emitConst]
  · simpa [emitConst] using
      SatCnf.length_clauses_addClauses_le (st.addVariable).2 [[(st.numVars, b)]]

/-- Emit a conjunction gate `a ∧ b` into `st` using 1 fresh variable and 3 3-CNF clauses. -/
def emitAnd (st : SatCnf) (a b : Literal ℕ) : Literal ℕ × SatCnf :=
  let (z, st1) := st.addVariable
  ((z, true), st1.addClauses (equivAndClauses z a b))

/-- `emitAnd` specification: `ValidStep`, output equals `a && b`, `+1` variable, `≤ +3` clauses. -/
theorem emitAnd_spec {st : SatCnf} (hwf : st.WellFormed) {a b : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) :
    let res := emitAnd st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = (a.eval σ && b.eval σ)) ∧
      res.2.numVars = st.numVars + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 3 := by
  refine ⟨fun σ => Function.update σ st.numVars (a.eval σ && b.eval σ), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitAnd]
    rw [SatCnf.addVariable_fst]
    apply ValidStep.of_newVar_spec hwf (equivAndClauses st.numVars a b)
      (fun σ => a.eval σ && b.eval σ)
    · intro c hc l hl
      simp only [equivAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      · rcases hl with rfl | rfl <;> omega
      · rcases hl with rfl | rfl <;> omega
      · rcases hl with rfl | rfl | rfl
        · omega
        · simp only [Std.Sat.Literal.negate]; omega
        · simp only [Std.Sat.Literal.negate]; omega
    · intro c hc
      exact length_le_three_of_mem_equivAndClauses hc
    · intro σ τ hagree
      simp only [Literal.eval, hagree a.1 ha, hagree b.1 hb]
    · intro σ
      exact eval_equivAndClauses_iff st.numVars a b σ
  · simp [emitAnd]
  · intro σ
    simp [emitAnd, Literal.eval]
  · simp [emitAnd]
  · simpa [emitAnd, equivAndClauses] using
      SatCnf.length_clauses_addClauses_le (st.addVariable).2 (equivAndClauses st.numVars a b)

/-- Emit a disjunction gate `a ∨ b` into `st` using 1 fresh variable and 3 3-CNF clauses. -/
def emitOr (st : SatCnf) (a b : Literal ℕ) : Literal ℕ × SatCnf :=
  let (z, st1) := st.addVariable
  ((z, true), st1.addClauses (equivOrClauses z a b))

/-- `emitOr` specification: `ValidStep`, output equals `a || b`, `+1` variable, `≤ +3` clauses. -/
theorem emitOr_spec {st : SatCnf} (hwf : st.WellFormed) {a b : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) :
    let res := emitOr st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = (a.eval σ || b.eval σ)) ∧
      res.2.numVars = st.numVars + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 3 := by
  refine ⟨fun σ => Function.update σ st.numVars (a.eval σ || b.eval σ), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitOr]
    rw [SatCnf.addVariable_fst]
    apply ValidStep.of_newVar_spec hwf (equivOrClauses st.numVars a b)
      (fun σ => a.eval σ || b.eval σ)
    · intro c hc l hl
      simp only [equivOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      · rcases hl with rfl | rfl
        · omega
        · simp only [Std.Sat.Literal.negate]; omega
      · rcases hl with rfl | rfl
        · omega
        · simp only [Std.Sat.Literal.negate]; omega
      · rcases hl with rfl | rfl | rfl <;> omega
    · intro c hc
      exact length_le_three_of_mem_equivOrClauses hc
    · intro σ τ hagree
      simp only [Literal.eval, hagree a.1 ha, hagree b.1 hb]
    · intro σ
      exact eval_equivOrClauses_iff st.numVars a b σ
  · simp [emitOr]
  · intro σ
    simp [emitOr, Literal.eval]
  · simp [emitOr]
  · simpa [emitOr, equivOrClauses] using
      SatCnf.length_clauses_addClauses_le (st.addVariable).2 (equivOrClauses st.numVars a b)

/-- Emit `Xor(a, b) = (a ∨ b) ∧ ¬(a ∧ b)` from `And`, `Or`, and literal negation
(`main.tex:260, 279`). -/
def emitXor (st : SatCnf) (a b : Literal ℕ) : Literal ℕ × SatCnf :=
  let (o, st1) := emitOr st a b
  let (d, st2) := emitAnd st1 a b
  emitAnd st2 o d.negate

/-- `emitXor` specification: `ValidStep`, output equals `a ^^ b`, `+3` vars, `≤ +9` clauses. -/
theorem emitXor_spec {st : SatCnf} (hwf : st.WellFormed) {a b : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) :
    let res := emitXor st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = (a.eval σ ^^ b.eval σ)) ∧
      res.2.numVars = st.numVars + 3 ∧
      res.2.clauses.length ≤ st.clauses.length + 9 := by
  obtain ⟨e1, h1, ho_wf, ho_ev, h1v, h1c⟩ := emitOr_spec hwf ha hb
  let r1 := emitOr st a b
  have hwf1 : r1.2.WellFormed := h1.wellFormed hwf
  have ha1 : a.1 < r1.2.numVars := lt_of_lt_of_le ha h1.numVars_le
  have hb1 : b.1 < r1.2.numVars := lt_of_lt_of_le hb h1.numVars_le
  obtain ⟨e2, h2, hd_wf, hd_ev, h2v, h2c⟩ := emitAnd_spec hwf1 ha1 hb1
  let r2 := emitAnd r1.2 a b
  have hwf2 : r2.2.WellFormed := h2.wellFormed hwf1
  have ho2 : r1.1.1 < r2.2.numVars := lt_of_lt_of_le ho_wf h2.numVars_le
  have hd2 : r2.1.negate.1 < r2.2.numVars := by simpa [Std.Sat.Literal.negate] using hd_wf
  obtain ⟨e3, h3, hz_wf, hz_ev, h3v, h3c⟩ := emitAnd_spec hwf2 ho2 hd2
  refine ⟨fun σ => e3 (e2 (e1 σ)), (h1.trans h2).trans h3, hz_wf, ?_, ?_, ?_⟩
  · intro σ
    have hstep := hz_ev (e2 (e1 σ))
    have ho_eq : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
      simp only [Literal.eval, h2.ext_agree (e1 σ) r1.1.1 ho_wf]
    have ha_eq : a.eval (e1 σ) = a.eval σ := by
      simp only [Literal.eval, h1.ext_agree σ a.1 ha]
    have hb_eq : b.eval (e1 σ) = b.eval σ := by
      simp only [Literal.eval, h1.ext_agree σ b.1 hb]
    have hfin : (emitAnd r2.2 r1.1 r2.1.negate).1.eval (e3 (e2 (e1 σ))) =
        (a.eval σ ^^ b.eval σ) := by
      rw [hstep, Literal.eval_negate, ho_eq, ho_ev σ, hd_ev (e1 σ), ha_eq, hb_eq]
      cases a.eval σ <;> cases b.eval σ <;> rfl
    exact hfin
  · change (emitAnd r2.2 r1.1 r2.1.negate).2.numVars = st.numVars + 3
    rw [h3v, h2v, h1v]
  · change (emitAnd r2.2 r1.1 r2.1.negate).2.clauses.length ≤ st.clauses.length + 9
    exact h3c.trans (Nat.add_le_add_right (h2c.trans (Nat.add_le_add_right h1c 3)) 3)

/-- Emit `Maj(a, b, c) = ((a ∧ b) ∨ (b ∧ c)) ∨ (a ∧ c)` from `And` and `Or`
(`main.tex:260, 279`). -/
def emitMaj (st : SatCnf) (a b c : Literal ℕ) : Literal ℕ × SatCnf :=
  let (ab, st1) := emitAnd st a b
  let (bc, st2) := emitAnd st1 b c
  let (ac, st3) := emitAnd st2 a c
  let (u, st4) := emitOr st3 ab bc
  emitOr st4 u ac

/-- `emitMaj` specification: `ValidStep`, output equals `maj3 a b c`, `+5` vars, `≤ +15` clauses. -/
theorem emitMaj_spec {st : SatCnf} (hwf : st.WellFormed) {a b c : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) (hc : c.1 < st.numVars) :
    let res := emitMaj st a b c
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) =
        Cslib.Circuits.Boolean.maj3 (a.eval σ) (b.eval σ) (c.eval σ)) ∧
      res.2.numVars = st.numVars + 5 ∧
      res.2.clauses.length ≤ st.clauses.length + 15 := by
  obtain ⟨e1, h1, h1w, h1e, h1v, h1c⟩ := emitAnd_spec hwf ha hb
  let r1 := emitAnd st a b
  have hwf1 := h1.wellFormed hwf
  obtain ⟨e2, h2, h2w, h2e, h2v, h2c⟩ := emitAnd_spec hwf1
    (lt_of_lt_of_le hb h1.numVars_le) (lt_of_lt_of_le hc h1.numVars_le)
  let r2 := emitAnd r1.2 b c
  have hwf2 := h2.wellFormed hwf1
  have h12 := h1.trans h2
  obtain ⟨e3, h3, h3w, h3e, h3v, h3c⟩ := emitAnd_spec hwf2
    (lt_of_lt_of_le ha h12.numVars_le) (lt_of_lt_of_le hc h12.numVars_le)
  let r3 := emitAnd r2.2 a c
  have hwf3 := h3.wellFormed hwf2
  have h23 := h2.trans h3
  obtain ⟨e4, h4, h4w, h4e, h4v, h4c⟩ := emitOr_spec hwf3
    (lt_of_lt_of_le h1w h23.numVars_le) (lt_of_lt_of_le h2w h3.numVars_le)
  let r4 := emitOr r3.2 r1.1 r2.1
  have hwf4 := h4.wellFormed hwf3
  obtain ⟨e5, h5, h5w, h5e, h5v, h5c⟩ := emitOr_spec hwf4
    h4w (lt_of_lt_of_le h3w h4.numVars_le)
  refine ⟨fun σ => e5 (e4 (e3 (e2 (e1 σ)))), (((h1.trans h2).trans h3).trans h4).trans h5,
    h5w, ?_, ?_, ?_⟩
  · intro σ
    have hstep := h5e (e4 (e3 (e2 (e1 σ))))
    have hr3_eq : r3.1.eval (e4 (e3 (e2 (e1 σ)))) = r3.1.eval (e3 (e2 (e1 σ))) := by
      simp only [Literal.eval, h4.ext_agree _ r3.1.1 h3w]
    have hr1_eq : r1.1.eval (e3 (e2 (e1 σ))) = r1.1.eval (e1 σ) := by
      simp only [Literal.eval, h23.ext_agree _ r1.1.1 h1w]
    have hr2_eq : r2.1.eval (e3 (e2 (e1 σ))) = r2.1.eval (e2 (e1 σ)) := by
      simp only [Literal.eval, h3.ext_agree _ r2.1.1 h2w]
    have ha1 : a.eval (e2 (e1 σ)) = a.eval σ := by
      simp only [Literal.eval, h12.ext_agree _ a.1 ha]
    have hb1 : b.eval (e1 σ) = b.eval σ := by
      simp only [Literal.eval, h1.ext_agree _ b.1 hb]
    have hc1 : c.eval (e1 σ) = c.eval σ := by
      simp only [Literal.eval, h1.ext_agree _ c.1 hc]
    have hc2 : c.eval (e2 (e1 σ)) = c.eval σ := by
      simp only [Literal.eval, h12.ext_agree _ c.1 hc]
    change (emitOr r4.2 r4.1 r3.1).1.eval (e5 (e4 (e3 (e2 (e1 σ))))) = _
    rw [hstep, hr3_eq, h4e, hr1_eq, hr2_eq, h1e, h2e, h3e, ha1, hb1, hc1, hc2]
    simp only [Cslib.Circuits.Boolean.maj3]
    cases a.eval σ <;> cases b.eval σ <;> cases c.eval σ <;> rfl
  · dsimp only [emitMaj]; omega
  · dsimp only [emitMaj]; omega

/-- Emit a multiplexer `if sel then t else f`, implemented as `(sel ∧ t) ∨ (¬sel ∧ f)`. -/
def emitMux (st : SatCnf) (sel t f : Literal ℕ) : Literal ℕ × SatCnf :=
  let (p, st1) := emitAnd st sel t
  let (q, st2) := emitAnd st1 sel.negate f
  emitOr st2 p q

/-- `emitMux` specification: `ValidStep`, output equals `if sel then t else f`, `+3` vars,
`≤ +9` clauses. -/
theorem emitMux_spec {st : SatCnf} (hwf : st.WellFormed) {sel t f : Literal ℕ}
    (hs : sel.1 < st.numVars) (ht : t.1 < st.numVars) (hf : f.1 < st.numVars) :
    let res := emitMux st sel t f
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = if sel.eval σ then t.eval σ else f.eval σ) ∧
      res.2.numVars = st.numVars + 3 ∧
      res.2.clauses.length ≤ st.clauses.length + 9 := by
  obtain ⟨e1, h1, h1w, h1e, h1v, h1c⟩ := emitAnd_spec hwf hs ht
  let r1 := emitAnd st sel t
  have hwf1 := h1.wellFormed hwf
  have hs1 : sel.negate.1 < r1.2.numVars := by
    simpa [Std.Sat.Literal.negate] using lt_of_lt_of_le hs h1.numVars_le
  obtain ⟨e2, h2, h2w, h2e, h2v, h2c⟩ := emitAnd_spec hwf1 hs1 (lt_of_lt_of_le hf h1.numVars_le)
  let r2 := emitAnd r1.2 sel.negate f
  have hwf2 := h2.wellFormed hwf1
  obtain ⟨e3, h3, h3w, h3e, h3v, h3c⟩ := emitOr_spec hwf2 (lt_of_lt_of_le h1w h2.numVars_le) h2w
  refine ⟨fun σ => e3 (e2 (e1 σ)), (h1.trans h2).trans h3, h3w, ?_, ?_, ?_⟩
  · intro σ
    have hr1_eq : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
      simp only [Literal.eval, h2.ext_agree _ r1.1.1 h1w]
    have hs_eq : sel.eval (e1 σ) = sel.eval σ := by
      simp only [Literal.eval, h1.ext_agree _ sel.1 hs]
    have hf_eq : f.eval (e1 σ) = f.eval σ := by
      simp only [Literal.eval, h1.ext_agree _ f.1 hf]
    change (emitOr r2.2 r1.1 r2.1).1.eval (e3 (e2 (e1 σ))) = _
    rw [h3e, hr1_eq, h1e, h2e, Literal.eval_negate, hs_eq, hf_eq]
    cases sel.eval σ <;> cases t.eval σ <;> cases f.eval σ <;> rfl
  · dsimp only [emitMux]; omega
  · dsimp only [emitMux]; omega

/-- Emit a half adder (`sum = a ⊕ b`, `carry = a ∧ b`, `main.tex:264-265`). -/
def emitHalfAdder (st : SatCnf) (a b : Literal ℕ) : (Literal ℕ × Literal ℕ) × SatCnf :=
  let (s, st1) := emitXor st a b
  let (c, st2) := emitAnd st1 a b
  ((s, c), st2)

/-- `emitHalfAdder` specification: `ValidStep`, `s = a ^^ b`, `c = a && b`, `+4` vars,
`≤ +12` clauses. -/
theorem emitHalfAdder_spec {st : SatCnf} (hwf : st.WellFormed) {a b : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) :
    let res := emitHalfAdder st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1.1 < res.2.numVars ∧ res.1.2.1 < res.2.numVars ∧
      (∀ σ, res.1.1.eval (ext σ) = (a.eval σ ^^ b.eval σ) ∧
        res.1.2.eval (ext σ) = (a.eval σ && b.eval σ)) ∧
      res.2.numVars = st.numVars + 4 ∧
      res.2.clauses.length ≤ st.clauses.length + 12 := by
  obtain ⟨e1, h1, h1w, h1e, h1v, h1c⟩ := emitXor_spec hwf ha hb
  let r1 := emitXor st a b
  have hwf1 := h1.wellFormed hwf
  obtain ⟨e2, h2, h2w, h2e, h2v, h2c⟩ := emitAnd_spec hwf1
    (lt_of_lt_of_le ha h1.numVars_le) (lt_of_lt_of_le hb h1.numVars_le)
  refine ⟨fun σ => e2 (e1 σ), h1.trans h2, lt_of_lt_of_le h1w h2.numVars_le, h2w, ?_, ?_, ?_⟩
  · intro σ
    have hs_eq : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
      simp only [Literal.eval, h2.ext_agree _ r1.1.1 h1w]
    have ha_eq : a.eval (e1 σ) = a.eval σ := by simp only [Literal.eval, h1.ext_agree _ a.1 ha]
    have hb_eq : b.eval (e1 σ) = b.eval σ := by simp only [Literal.eval, h1.ext_agree _ b.1 hb]
    exact ⟨by dsimp only [emitHalfAdder]; rw [hs_eq, h1e],
      by dsimp only [emitHalfAdder]; rw [h2e, ha_eq, hb_eq]⟩
  · dsimp only [emitHalfAdder]; omega
  · dsimp only [emitHalfAdder]; omega

/-- Emit a full adder (`sum = a ⊕ b ⊕ cin`, `carry = Maj(a, b, cin)`, `main.tex:260, 265`). -/
def emitFullAdder (st : SatCnf) (a b cin : Literal ℕ) : (Literal ℕ × Literal ℕ) × SatCnf :=
  let (ab, st1) := emitXor st a b
  let (s, st2) := emitXor st1 ab cin
  let (c, st3) := emitMaj st2 a b cin
  ((s, c), st3)

/-- `emitFullAdder` specification: `ValidStep`, `s = (a ^^ b) ^^ cin`, `c = maj3 a b cin`,
`+11` vars, `≤ +33` clauses. -/
theorem emitFullAdder_spec {st : SatCnf} (hwf : st.WellFormed) {a b cin : Literal ℕ}
    (ha : a.1 < st.numVars) (hb : b.1 < st.numVars) (hcin : cin.1 < st.numVars) :
    let res := emitFullAdder st a b cin
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1.1 < res.2.numVars ∧ res.1.2.1 < res.2.numVars ∧
      (∀ σ, res.1.1.eval (ext σ) = ((a.eval σ ^^ b.eval σ) ^^ cin.eval σ) ∧
        res.1.2.eval (ext σ) =
          Cslib.Circuits.Boolean.maj3 (a.eval σ) (b.eval σ) (cin.eval σ)) ∧
      res.2.numVars = st.numVars + 11 ∧
      res.2.clauses.length ≤ st.clauses.length + 33 := by
  obtain ⟨e1, h1, h1w, h1e, h1v, h1c⟩ := emitXor_spec hwf ha hb
  let r1 := emitXor st a b
  have hwf1 := h1.wellFormed hwf
  obtain ⟨e2, h2, h2w, h2e, h2v, h2c⟩ := emitXor_spec hwf1 h1w
    (lt_of_lt_of_le hcin h1.numVars_le)
  let r2 := emitXor r1.2 r1.1 cin
  have hwf2 := h2.wellFormed hwf1
  have h12 := h1.trans h2
  obtain ⟨e3, h3, h3w, h3e, h3v, h3c⟩ := emitMaj_spec hwf2
    (lt_of_lt_of_le ha h12.numVars_le) (lt_of_lt_of_le hb h12.numVars_le)
    (lt_of_lt_of_le hcin h12.numVars_le)
  refine ⟨fun σ => e3 (e2 (e1 σ)), h12.trans h3, lt_of_lt_of_le h2w h3.numVars_le, h3w,
    ?_, ?_, ?_⟩
  · intro σ
    have hs_eq : r2.1.eval (e3 (e2 (e1 σ))) = r2.1.eval (e2 (e1 σ)) := by
      simp only [Literal.eval, h3.ext_agree _ r2.1.1 h2w]
    have hcin1 : cin.eval (e1 σ) = cin.eval σ := by
      simp only [Literal.eval, h1.ext_agree _ cin.1 hcin]
    have ha2 : a.eval (e2 (e1 σ)) = a.eval σ := by
      simp only [Literal.eval, h12.ext_agree _ a.1 ha]
    have hb2 : b.eval (e2 (e1 σ)) = b.eval σ := by
      simp only [Literal.eval, h12.ext_agree _ b.1 hb]
    have hcin2 : cin.eval (e2 (e1 σ)) = cin.eval σ := by
      simp only [Literal.eval, h12.ext_agree _ cin.1 hcin]
    exact ⟨by dsimp only [emitFullAdder]; rw [hs_eq, h2e, h1e, hcin1],
      by dsimp only [emitFullAdder]; rw [h3e, ha2, hb2, hcin2]⟩
  · dsimp only [emitFullAdder]; omega
  · dsimp only [emitFullAdder]; omega

/-! ### Multi-ary Conjunction Binarization (`main.tex:281-284`) -/

/-- Binarize a list of literals `ls` into a single literal equivalent to their conjunction by
introducing fresh auxiliary variables for right-nested pairs (`main.tex:281-284`:
e.g. `x₅ ↔ x₂ ∧ x₆`, `x₆ ↔ x₃ ∧ x₄` for `x₂ ∧ x₃ ∧ x₄`). -/
def binarizeConj (st : SatCnf) : List (Literal ℕ) → Literal ℕ × SatCnf
  | [] => emitConst st true
  | [l] => (l, st)
  | l :: rest =>
    let (r, st1) := binarizeConj st rest
    emitAnd st1 l r

/-- `binarizeConj` specification: produces a `ValidStep` whose output literal equals the
conjunction of `ls`, adding only 3-CNF clauses. -/
theorem binarizeConj_spec {st : SatCnf} (hwf : st.WellFormed) (ls : List (Literal ℕ))
    (hls : ∀ l ∈ ls, l.1 < st.numVars) :
    let res := binarizeConj st ls
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1 < res.2.numVars ∧
      (∀ σ, res.1.eval (ext σ) = ls.all (Literal.eval σ)) := by
  induction ls with
  | nil =>
    obtain ⟨ext, hval, hw, hev, _, _⟩ := emitConst_spec hwf true
    exact ⟨ext, hval, hw, fun σ => by simpa [binarizeConj] using hev σ⟩
  | cons l rest ih =>
    cases rest with
    | nil =>
      refine ⟨id, ValidStep.refl st, hls l List.mem_cons_self, fun σ => ?_⟩
      simp [binarizeConj]
    | cons l' rest' =>
      have hrest : ∀ x ∈ l' :: rest', x.1 < st.numVars :=
        fun x hx => hls x (List.mem_cons_of_mem l hx)
      obtain ⟨e1, h1, h1w, h1e⟩ := ih hrest
      let r1 := binarizeConj st (l' :: rest')
      have hwf1 := h1.wellFormed hwf
      have hl1 : l.1 < r1.2.numVars :=
        lt_of_lt_of_le (hls l List.mem_cons_self) h1.numVars_le
      obtain ⟨e2, h2, h2w, h2e, _, _⟩ := emitAnd_spec hwf1 hl1 h1w
      refine ⟨fun σ => e2 (e1 σ), h1.trans h2, h2w, fun σ => ?_⟩
      have hl_eq : l.eval (e1 σ) = l.eval σ := by
        simp only [Literal.eval, h1.ext_agree _ l.1 (hls l List.mem_cons_self)]
      change (emitAnd r1.2 l r1.1).1.eval (e2 (e1 σ)) = _
      rw [h2e, hl_eq, h1e σ]
      simp

/-! ### `LitWord`: Literal-List Representation of `m`-Bit Integers (`main.tex:251`) -/

/-- An `m`-bit integer represented in SAT memory as an ordered family of `m` literals
(index `0` is the least-significant bit and index `m - 1` is the most-significant bit,
`main.tex:251`). -/
abbrev LitWord (m : ℕ) : Type := Fin m → Literal ℕ

/-- A literal word `w` is well-formed in a SAT memory of size `n` when every bit literal refers
to an allocated variable `< n`. -/
def LitWord.WellFormed {m : ℕ} (n : ℕ) (w : LitWord m) : Prop :=
  ∀ i : Fin m, (w i).1 < n

/-- Characterization of `LitWord.WellFormed`. -/
theorem LitWord.wellFormed_iff {m n : ℕ} {w : LitWord m} :
    w.WellFormed n ↔ ∀ i : Fin m, (w i).1 < n :=
  Iff.rfl

/-- Construct `LitWord.WellFormed` from pointwise variable bounds. -/
theorem LitWord.WellFormed.mk {m n : ℕ} {w : LitWord m}
    (h : ∀ i : Fin m, (w i).1 < n) : w.WellFormed n :=
  h

/-- Accessor for `LitWord.WellFormed`: bit `i` refers to a variable `< n`. -/
theorem LitWord.WellFormed.lit_lt {m n : ℕ} {w : LitWord m}
    (hw : w.WellFormed n) (i : Fin m) : (w i).1 < n :=
  hw i

/-- Well-formedness of a `LitWord` is monotone in `n`. -/
theorem LitWord.WellFormed.mono {m n₁ n₂ : ℕ} {w : LitWord m}
    (h : w.WellFormed n₁) (hle : n₁ ≤ n₂) : w.WellFormed n₂ :=
  fun i => lt_of_lt_of_le (h i) hle

/-- The empty `0`-bit literal word is well-formed for any `n`. -/
theorem LitWord.WellFormed.elim0 (n : ℕ) : LitWord.WellFormed n (Fin.elim0 : LitWord 0) :=
  fun i => Fin.elim0 i

/-- Drop the least-significant bit of an `(m + 1)`-bit literal word. -/
def LitWord.tail {m : ℕ} (w : LitWord (m + 1)) : LitWord m :=
  fun i => w i.succ

/-- Prepend a least-significant bit to an `m`-bit literal word. -/
def LitWord.cons {m : ℕ} (l : Literal ℕ) (w : LitWord m) : LitWord (m + 1) :=
  Fin.cons l w

/-- Bit `i` of `w.tail` is `w i.succ`. -/
@[simp]
theorem LitWord.tail_apply {m : ℕ} (w : LitWord (m + 1)) (i : Fin m) :
    w.tail i = w i.succ := by
  rfl

/-- Bit `0` of `LitWord.cons l w` is `l`. -/
@[simp]
theorem LitWord.cons_zero {m : ℕ} (l : Literal ℕ) (w : LitWord m) :
    LitWord.cons l w 0 = l := by
  rfl

/-- Bit `i.succ` of `LitWord.cons l w` is `w i`. -/
@[simp]
theorem LitWord.cons_succ {m : ℕ} (l : Literal ℕ) (w : LitWord m) (i : Fin m) :
    LitWord.cons l w i.succ = w i := by
  rfl

/-- `LitWord.tail` preserves well-formedness. -/
theorem LitWord.WellFormed.tail {m n : ℕ} {w : LitWord (m + 1)}
    (hw : w.WellFormed n) : w.tail.WellFormed n :=
  fun i => hw i.succ

/-- `LitWord.cons` preserves well-formedness. -/
theorem LitWord.WellFormed.cons {m n : ℕ} {l : Literal ℕ} {w : LitWord m}
    (hl : l.1 < n) (hw : w.WellFormed n) : (LitWord.cons l w).WellFormed n := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact hl
  · intro j; exact hw j

/-- Evaluate a `LitWord m` under variable assignment `σ` as a `BitVec m`. -/
def LitWord.evalBitVec {m : ℕ} (σ : ℕ → Bool) (w : LitWord m) : BitVec m :=
  Cslib.BitString.equivBitVec fun i => (w i).eval σ

/-- Reading bit `i` of `w.evalBitVec σ` yields `(w i).eval σ`. -/
theorem LitWord.getLsbD_evalBitVec {m : ℕ} (σ : ℕ → Bool) (w : LitWord m) (i : Fin m) :
    (w.evalBitVec σ).getLsbD i.val = (w i).eval σ := by
  exact Cslib.BitString.getLsbD_equivBitVec (fun j => (w j).eval σ) i

/-- Reading the MSB of `w.evalBitVec σ` for `m = k + 1` yields `(w (Fin.last k)).eval σ`. -/
theorem LitWord.msb_evalBitVec {m : ℕ} (hm : 1 ≤ m) (σ : ℕ → Bool) (w : LitWord m) :
    (w.evalBitVec σ).msb = (w ⟨m - 1, by omega⟩).eval σ := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact LitWord.getLsbD_evalBitVec σ w ⟨m - 1, by omega⟩

/-- Evaluating a well-formed `LitWord` depends only on variables `< n`. -/
theorem LitWord.evalBitVec_congr {m n : ℕ} {w : LitWord m} (hw : w.WellFormed n)
    {σ τ : ℕ → Bool} (h : ∀ v < n, σ v = τ v) :
    w.evalBitVec σ = w.evalBitVec τ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [LitWord.getLsbD_evalBitVec σ w ⟨i, hi⟩, LitWord.getLsbD_evalBitVec τ w ⟨i, hi⟩,
    Literal.eval, h (w ⟨i, hi⟩).1 (hw ⟨i, hi⟩)]

/-- Bitwise inversion of a `LitWord`: negates every literal in place with zero new variables
(`main.tex:251, 264`). -/
def LitWord.bitNot {m : ℕ} (w : LitWord m) : LitWord m :=
  fun i => (w i).negate

/-- `LitWord.bitNot` preserves well-formedness. -/
theorem LitWord.wellFormed_bitNot {m n : ℕ} {w : LitWord m} (hw : w.WellFormed n) :
    w.bitNot.WellFormed n := by
  intro i
  simpa [LitWord.bitNot, Std.Sat.Literal.negate] using hw i

/-- `LitWord.bitNot` evaluates to bitwise complement `~~~`. -/
@[simp]
theorem LitWord.evalBitVec_bitNot {m : ℕ} (σ : ℕ → Bool) (w : LitWord m) :
    w.bitNot.evalBitVec σ = ~~~ w.evalBitVec σ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [LitWord.getLsbD_evalBitVec σ w.bitNot ⟨i, hi⟩, BitVec.getLsbD_not,
    LitWord.getLsbD_evalBitVec σ w ⟨i, hi⟩]
  simp [LitWord.bitNot, hi]

/-- Propagate the sign bit of a `LitWord m` to width `m'` (`1 ≤ m ≤ m'`, `main.tex:271`),
introducing zero new variables. -/
def LitWord.signExtend {m : ℕ} (hm : 1 ≤ m) (m' : ℕ) (w : LitWord m) : LitWord m' :=
  fun i => if h : i.val < m then w ⟨i.val, h⟩ else w ⟨m - 1, by omega⟩

/-- `LitWord.signExtend` preserves well-formedness. -/
theorem LitWord.wellFormed_signExtend {m n : ℕ} (hm : 1 ≤ m) (m' : ℕ)
    {w : LitWord m} (hw : w.WellFormed n) :
    (w.signExtend hm m').WellFormed n := by
  intro i
  dsimp only [LitWord.signExtend]
  split
  · exact hw _
  · exact hw _

/-- `LitWord.signExtend` evaluates to `BitVec.signExtend` (`main.tex:271`). -/
theorem LitWord.evalBitVec_signExtend {m : ℕ} (hm : 1 ≤ m) (m' : ℕ)
    (σ : ℕ → Bool) (w : LitWord m) :
    (w.signExtend hm m').evalBitVec σ = (w.evalBitVec σ).signExtend m' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [LitWord.getLsbD_evalBitVec σ (w.signExtend hm m') ⟨i, hi⟩]
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  dsimp only [LitWord.signExtend]
  split
  · rename_i hlt
    exact (LitWord.getLsbD_evalBitVec σ w ⟨i, hlt⟩).symm
  · exact (LitWord.msb_evalBitVec hm σ w).symm

end Papers.arxiv_2302_00635

end
