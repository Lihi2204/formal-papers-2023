module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Damljanović, Miroslav Ćirić, Jelena
   Ignjatović, "Weighted Automata over Vector Spaces", arXiv:2309.02751,
   https://arxiv.org/abs/2309.02751, DOI: https://doi.org/10.4204/EPTCS.386.7. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2309_02751.LinearityTest
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The Derivative Automaton and Minimality (Theorem 4.5)

This module formalizes the derivative automaton `𝒜_f`, prefix closure `f̄`, and Theorem 4.5
(`\label{th:der.aut}`, `main.tex:520-574`) of *Weighted Automata over Vector Spaces*
(`arXiv:2309.02751`), together with:

1. The unconditional extended-supremum-norm formulation (`ℝ≥0∞`) over the full function space
   `ℝ^{X*} = List X → ℝ`, which holds for every word function `f : List X → ℝ` without boundedness
   assumptions (`theorem_derivativeAutomaton`).
2. The real-valued normed-space formulation over Mathlib's `ℓ^∞(X*, ℝ) = lp (fun _ : List X ↦ ℝ) ⊤`
   for bounded word functions, where the generated function uses the genuine real supremum norm
   `‖·‖` (`theorem_derivativeAutomatonLp`).
3. A compiling witness `not_bddAbove_derivative_abs_length` showing that for an unbounded word
   function such as `f(u) = |u|` on `List Unit`, `{|f(uv)| | v ∈ X*}` has no upper bound in `ℝ`
   (documenting why real-valued `f̄ : X* → ℝ` requires boundedness while the extended codomain
   `[0, ∞]` is unconditional).
4. Concrete non-degenerate joint non-vacuity witnesses for Theorems 4.1, 4.2, 4.3, and 4.5.

## Main definitions

* `Papers.arxiv_2309_02751.wordDerivative`: the left derivative `f_u(v) = f(u ++ v)`
  (`eq:derivative`).
* `Papers.arxiv_2309_02751.derivativeAutomaton`: the derivative automaton `𝒜_f` over
  `List X → ℝ` (`eq:der.aut`).
* `Papers.arxiv_2309_02751.prefixClosureENorm` and `Papers.arxiv_2309_02751.prefixClosure`:
  the prefix closure `f̄(u) = sup_{v ∈ X*} |f(uv)|` in `[0, ∞]` and in `ℝ` (`eq:pref.clos`).
* `Papers.arxiv_2309_02751.derivativeAutomatonLp`: the derivative automaton over the genuine
  real normed space `lp (fun _ : List X ↦ ℝ) ⊤`.

## Main results

* `Papers.arxiv_2309_02751.theorem_derivativeAutomaton`: **Theorem 4.5**
  over `List X → ℝ` (linearity, computation of `f`, generation of `f̄`, and minimality).
* `Papers.arxiv_2309_02751.theorem_derivativeAutomatonLp`: **Theorem 4.5** for bounded word
  functions over the genuine normed space `ℓ^∞(X*, ℝ)`.
* `Papers.arxiv_2309_02751.not_bddAbove_derivative_abs_length`: witness that unbounded word
  functions have infinite supremum norm.
-/

public section

namespace Papers.arxiv_2309_02751

open scoped ENNReal

/-! ### Word derivatives and the derivative automaton (`main.tex:520-538`) -/

/-- The derivative `f_u : X* → ℝ` of a word function `f : X* → ℝ` with respect to `u ∈ X*`,
defined by `f_u(v) = f(u ++ v)` (`eq:derivative`, `main.tex:520-524`). -/
def wordDerivative {X : Type*} (f : WordFunction X) (u : List X) : WordFunction X :=
  fun v ↦ f (u ++ v)

theorem wordDerivative_apply {X : Type*} (f : WordFunction X) (u v : List X) :
    wordDerivative f u v = f (u ++ v) := by
  rfl

@[simp]
theorem wordDerivative_nil {X : Type*} (f : WordFunction X) :
    wordDerivative f [] = f := by
  funext v
  rfl

@[simp]
theorem wordDerivative_append {X : Type*} (f : WordFunction X) (u v : List X) :
    wordDerivative (wordDerivative f u) v = wordDerivative f (u ++ v) := by
  funext w
  simp [wordDerivative, List.append_assoc]

theorem wordDerivative_add {X : Type*} (f g : WordFunction X) (u : List X) :
    wordDerivative (f + g) u = wordDerivative f u + wordDerivative g u := by
  funext v
  rfl

theorem wordDerivative_smul {X : Type*} (r : ℝ) (f : WordFunction X) (u : List X) :
    wordDerivative (r • f) u = r • wordDerivative f u := by
  funext v
  rfl

/-- The **derivative automaton** `𝒜_f = (S_f, σ^f, δ^f, Θ^f)` of a word function `f ∈ ℝ^{X*}`
over the vector space `List X → ℝ` (`eq:der.aut`, `main.tex:526-532`):
* `S_f = {f_u | u ∈ X*}`,
* `σ^f = f`,
* `δ^f(g, x) = g_x`,
* `Θ^f(g) = g(ε)`. -/
def derivativeAutomaton {X : Type*} (f : WordFunction X) :
    VectorSpaceAutomaton X (WordFunction X) where
  states := Set.range (wordDerivative f)
  toDFAO :=
    { start := ⟨f, [], wordDerivative_nil f⟩
      step := fun g x ↦ ⟨wordDerivative g.1 [x], by
        rcases g.2 with ⟨u, hu⟩
        exact ⟨u ++ [x], by rw [← wordDerivative_append, hu]⟩⟩
      output := fun g ↦ g.1 [] }

@[simp]
theorem derivativeAutomaton_states {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).states = Set.range (wordDerivative f) := by
  rfl

/-- Running the derivative automaton `𝒜_f` on `u` reaches `f_u` (`main.tex:561`). -/
theorem derivativeAutomaton_eval {X : Type*} (f : WordFunction X) (u : List X) :
    ((derivativeAutomaton f).eval u : WordFunction X) = wordDerivative f u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [VectorSpaceAutomaton.eval_nil, VectorSpaceAutomaton.init_eq, wordDerivative_nil]
    rfl
  | append_singleton u x ih =>
    rw [VectorSpaceAutomaton.eval_append_singleton, VectorSpaceAutomaton.step_eq]
    change wordDerivative ((derivativeAutomaton f).eval u : WordFunction X) [x] =
      wordDerivative f (u ++ [x])
    rw [ih, wordDerivative_append]

/-- The extended-codomain prefix closure `f̄(u) = sup_{v ∈ X*} |f(uv)| ∈ [0, ∞]`, exact for every
word function `f : X* → ℝ` (`eq:pref.clos`, `main.tex:534-538`). -/
noncomputable def prefixClosureENorm {X : Type*} (f : WordFunction X) (u : List X) : ℝ≥0∞ :=
  ⨆ v : List X, ENNReal.ofReal |f (u ++ v)|

/-- The real-valued prefix closure `f̄(u) = sup_{v ∈ X*} |f(uv)| ∈ ℝ` (`eq:pref.clos`,
`main.tex:534-538`), guaranteed to be a genuine least upper bound whenever `f` is bounded. -/
noncomputable def prefixClosure {X : Type*} (f : WordFunction X) (u : List X) : ℝ :=
  ⨆ v : List X, |f (u ++ v)|

theorem bddAbove_abs_wordDerivative_of_bddAbove {X : Type*} {f : WordFunction X}
    (hbdd : BddAbove (Set.range fun w : List X ↦ |f w|)) (u : List X) :
    BddAbove (Set.range fun v : List X ↦ |f (u ++ v)|) := by
  rcases hbdd with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact hC ⟨u ++ v, rfl⟩

theorem isLUB_prefixClosure_of_bddAbove {X : Type*} {f : WordFunction X}
    (hbdd : BddAbove (Set.range fun w : List X ↦ |f w|)) (u : List X) :
    IsLUB (Set.range fun v : List X ↦ |f (u ++ v)|) (prefixClosure f u) :=
  isLUB_ciSup (bddAbove_abs_wordDerivative_of_bddAbove hbdd u)

theorem prefixClosureENorm_eq_ofReal_prefixClosure {X : Type*} {f : WordFunction X}
    (hbdd : BddAbove (Set.range fun w : List X ↦ |f w|)) (u : List X) :
    prefixClosureENorm f u = ENNReal.ofReal (prefixClosure f u) := by
  have hbdd' := bddAbove_abs_wordDerivative_of_bddAbove hbdd u
  unfold prefixClosureENorm prefixClosure
  apply le_antisymm
  · refine iSup_le fun v ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_ciSup hbdd' v
  · rw [ENNReal.ofReal_le_iff_le_toReal]
    · refine ciSup_le fun v ↦ ?_
      have hle : ENNReal.ofReal |f (u ++ v)| ≤ ⨆ w : List X, ENNReal.ofReal |f (u ++ w)| :=
        le_iSup (fun w : List X ↦ ENNReal.ofReal |f (u ++ w)|) v
      have hne : (⨆ w : List X, ENNReal.ofReal |f (u ++ w)|) ≠ ⊤ := by
        rcases hbdd' with ⟨C, hC⟩
        have htop : (⨆ w : List X, ENNReal.ofReal |f (u ++ w)|) ≤ ENNReal.ofReal C :=
          iSup_le fun w ↦ ENNReal.ofReal_le_ofReal (hC ⟨w, rfl⟩)
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop
      have htr := ENNReal.toReal_mono hne hle
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
    · rcases hbdd' with ⟨C, hC⟩
      have htop : (⨆ w : List X, ENNReal.ofReal |f (u ++ w)|) ≤ ENNReal.ofReal C :=
        iSup_le fun w ↦ ENNReal.ofReal_le_ofReal (hC ⟨w, rfl⟩)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop

/-! ### Theorem 4.5 (`\label{th:der.aut}`, `main.tex:540-574`) -/

/-- **Theorem 4.5 (linearity)**: `𝒜_f` is a linear weighted automaton over `ℝ^{X*}`
(`main.tex:548-558`). -/
theorem derivativeAutomaton_isLinear {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).IsLinear := by
  rw [VectorSpaceAutomaton.isLinear_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · let Lx : WordFunction X →ₗ[ℝ] WordFunction X :=
      { toFun := fun g ↦ wordDerivative g [x]
        map_add' := fun g h ↦ wordDerivative_add g h [x]
        map_smul' := fun r g ↦ wordDerivative_smul r g [x] }
    have hinv : ∀ g ∈ Submodule.span ℝ (derivativeAutomaton f).states,
        Lx g ∈ Submodule.span ℝ (derivativeAutomaton f).states := by
      intro g hg
      refine Submodule.span_induction
        (p := fun h _ ↦ Lx h ∈ Submodule.span ℝ (derivativeAutomaton f).states)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨u, rfl⟩
        exact Submodule.subset_span ⟨u ++ [x], by simp [Lx]⟩
      · simp [map_zero]
      · intro u v _ _ hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      · intro r u _ hu
        rw [map_smul]
        exact Submodule.smul_mem _ r hu
    refine ⟨Lx.restrict hinv, fun g ↦ ?_⟩
    rw [VectorSpaceAutomaton.step_eq]
    rfl
  · let Θ' : WordFunction X →ₗ[ℝ] ℝ :=
      { toFun := fun g ↦ g []
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨Θ'.comp (Submodule.span ℝ (derivativeAutomaton f).states).subtype, fun g ↦ ?_⟩
    rw [VectorSpaceAutomaton.output_eq]
    rfl

/-- **Theorem 4.5 (behavior)**: `𝒜_f` computes `f` (`main.tex:559-561`). -/
theorem derivativeAutomaton_behavior {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).behavior = f := by
  funext u
  rw [VectorSpaceAutomaton.behavior_apply, VectorSpaceAutomaton.output_eq]
  change ((derivativeAutomaton f).eval u : WordFunction X) [] = f u
  rw [derivativeAutomaton_eval, wordDerivative_apply, List.append_nil]

/-- **Theorem 4.5 (generated prefix closure, unconditional `[0, ∞]` norm)**: `𝒜_f` generates `f̄`
for every word function `f : X* → ℝ` (`main.tex:562-565`). -/
theorem derivativeAutomaton_generatedENorm {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).generatedENorm = prefixClosureENorm f := by
  funext u
  rw [VectorSpaceAutomaton.generatedENorm_apply, VectorSpaceAutomaton.supENorm_apply,
    derivativeAutomaton_eval]
  rfl

/-- **Theorem 4.5 (minimality across universes)**: the state set of `𝒜_f` has cardinality at most
that of any weighted automaton over any vector space computing `f` (`main.tex:567-573`). -/
theorem derivativeAutomaton_minimal_lift.{u, v} {X : Type u} {W : Type v}
    (f : WordFunction X) (𝒜 : VectorSpaceAutomaton X W) (hbeh : 𝒜.behavior = f) :
    Cardinal.lift.{v} (Cardinal.mk (derivativeAutomaton f).states) ≤
      Cardinal.lift.{u} (Cardinal.mk 𝒜.states) := by
  classical
  have hwd : ∀ u v : List X, (𝒜.eval u : W) = (𝒜.eval v : W) →
      wordDerivative f u = wordDerivative f v := by
    intro u v huv
    have heq : 𝒜.eval u = 𝒜.eval v := Subtype.ext huv
    funext w
    rw [wordDerivative_apply, wordDerivative_apply, ← hbeh,
      VectorSpaceAutomaton.behavior_apply, VectorSpaceAutomaton.behavior_apply,
      VectorSpaceAutomaton.eval_append, VectorSpaceAutomaton.eval_append, heq]
  let S' : Set W := Set.range fun u ↦ (𝒜.eval u : W)
  have hS'_sub : S' ⊆ 𝒜.states := by
    rintro _ ⟨u, rfl⟩
    exact (𝒜.eval u).2
  let φ : S' → (derivativeAutomaton f).states := fun α ↦
    ⟨wordDerivative f (Classical.choose α.2), Classical.choose α.2, rfl⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, u, rfl⟩
    let α : S' := ⟨(𝒜.eval u : W), u, rfl⟩
    refine ⟨α, ?_⟩
    apply Subtype.ext
    exact hwd (Classical.choose α.2) u (Classical.choose_spec α.2)
  have hle1 : Cardinal.lift.{v} (Cardinal.mk (derivativeAutomaton f).states) ≤
      Cardinal.lift.{u} (Cardinal.mk S') := by
    obtain ⟨ψ, hψ⟩ := hsurj.hasRightInverse
    exact Cardinal.lift_mk_le'.mpr ⟨⟨ψ, hψ.injective⟩⟩
  have hle2 : Cardinal.lift.{u} (Cardinal.mk S') ≤
      Cardinal.lift.{u} (Cardinal.mk 𝒜.states) :=
    Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hS'_sub)
  exact le_trans hle1 hle2

/-- **Theorem 4.5 (minimality)**: `𝒜_f` is a minimal weighted automaton over a vector space
computing `f` (`main.tex:543, 567-573`). -/
theorem derivativeAutomaton_isMinimal {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).IsMinimal f := by
  rw [VectorSpaceAutomaton.isMinimal_iff]
  refine ⟨derivativeAutomaton_behavior f, fun W _ _ ℬ hbeh ↦ ?_⟩
  simpa using derivativeAutomaton_minimal_lift f ℬ hbeh

/-- **Theorem 4.5** (`\label{th:der.aut}`, `main.tex:540-544`): The derivative automaton `𝒜_f` of
a word function `f ∈ ℝ^{X*}` is a linear weighted automaton over `ℝ^{X*}` that computes `f`,
generates the prefix closure `f̄` (in `[0, ∞]`), and is minimal among all weighted automata over a
vector space computing `f`. -/
theorem theorem_derivativeAutomaton {X : Type*} (f : WordFunction X) :
    (derivativeAutomaton f).IsLinear ∧
    (derivativeAutomaton f).behavior = f ∧
    (derivativeAutomaton f).generatedENorm = prefixClosureENorm f ∧
    (derivativeAutomaton f).IsMinimal f :=
  ⟨derivativeAutomaton_isLinear f, derivativeAutomaton_behavior f,
    derivativeAutomaton_generatedENorm f, derivativeAutomaton_isMinimal f⟩

/-! ### Bounded real-valued normed-space formulation over `ℓ^∞(X*, ℝ)` -/

/-- The derivative `f_u ∈ ℓ^∞(X*, ℝ)` of a bounded word function `f ∈ ℓ^∞(X*, ℝ)`. -/
noncomputable def wordDerivativeLp {X : Type*} (f : lp (fun _ : List X ↦ ℝ) ⊤) (u : List X) :
    lp (fun _ : List X ↦ ℝ) ⊤ :=
  ⟨wordDerivative (f : List X → ℝ) u, by
    change Memℓp (wordDerivative (f : List X → ℝ) u) ⊤
    rw [memℓp_infty_iff]
    have hbdd : BddAbove (Set.range fun w : List X ↦ |(f : List X → ℝ) w|) := by
      simpa [Real.norm_eq_abs] using (lp.memℓp f).bddAbove
    simpa [Real.norm_eq_abs, wordDerivative] using bddAbove_abs_wordDerivative_of_bddAbove hbdd u⟩

theorem wordDerivativeLp_coeFn {X : Type*} (f : lp (fun _ : List X ↦ ℝ) ⊤) (u : List X) :
    ((wordDerivativeLp f u : lp (fun _ : List X ↦ ℝ) ⊤) : List X → ℝ) =
      wordDerivative (f : List X → ℝ) u := by
  rfl

/-- The derivative automaton `𝒜_f` of a bounded word function `f ∈ ℓ^∞(X*, ℝ)` viewed over the
genuine real normed space `lp (fun _ : List X ↦ ℝ) ⊤`, so its generated function uses the genuine
real supremum norm `‖·‖` (`eq:genAvs`, `eq:pref.clos`). -/
noncomputable def derivativeAutomatonLp {X : Type*} (f : lp (fun _ : List X ↦ ℝ) ⊤) :
    VectorSpaceAutomaton X (lp (fun _ : List X ↦ ℝ) ⊤) where
  states := Set.range (wordDerivativeLp f)
  toDFAO :=
    { start := ⟨f, [], lp.ext (wordDerivative_nil _)⟩
      step := fun g x ↦ ⟨wordDerivativeLp g.1 [x], by
        rcases g.2 with ⟨u, hu⟩
        refine ⟨u ++ [x], lp.ext ?_⟩
        rw [wordDerivativeLp_coeFn, wordDerivativeLp_coeFn, ← hu, wordDerivativeLp_coeFn,
          wordDerivative_append]⟩
      output := fun g ↦ (g.1 : List X → ℝ) [] }

theorem derivativeAutomatonLp_eval {X : Type*} (f : lp (fun _ : List X ↦ ℝ) ⊤) (u : List X) :
    ((derivativeAutomatonLp f).eval u : lp (fun _ : List X ↦ ℝ) ⊤) = wordDerivativeLp f u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [VectorSpaceAutomaton.eval_nil, VectorSpaceAutomaton.init_eq]
    exact lp.ext (wordDerivative_nil _).symm
  | append_singleton u x ih =>
    rw [VectorSpaceAutomaton.eval_append_singleton, VectorSpaceAutomaton.step_eq]
    apply lp.ext
    change wordDerivative (((derivativeAutomatonLp f).eval u : lp (fun _ : List X ↦ ℝ) ⊤) :
      List X → ℝ) [x] = wordDerivative (f : List X → ℝ) (u ++ [x])
    rw [ih, wordDerivativeLp_coeFn, wordDerivative_append]

/-- **Theorem 4.5 (bounded real-normed-space version)**: for any bounded
word function `f ∈ ℓ^∞(X*, ℝ)`, `derivativeAutomatonLp f` is linear, computes `f`, generates the
genuine real-valued prefix closure `prefixClosure f` under the `ℓ^∞` norm `‖·‖`, and is minimal. -/
theorem theorem_derivativeAutomatonLp {X : Type*} (f : lp (fun _ : List X ↦ ℝ) ⊤) :
    (derivativeAutomatonLp f).IsLinear ∧
    (derivativeAutomatonLp f).behavior = (f : List X → ℝ) ∧
    (derivativeAutomatonLp f).generated = prefixClosure (f : List X → ℝ) ∧
    (derivativeAutomatonLp f).IsMinimal (f : List X → ℝ) := by
  have hlin : (derivativeAutomatonLp f).IsLinear := by
    rw [VectorSpaceAutomaton.isLinear_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · let Lx : lp (fun _ : List X ↦ ℝ) ⊤ →ₗ[ℝ] lp (fun _ : List X ↦ ℝ) ⊤ :=
        { toFun := fun g ↦ wordDerivativeLp g [x]
          map_add' := fun g h ↦ lp.ext (by
            rw [lp.coeFn_add, wordDerivativeLp_coeFn, wordDerivativeLp_coeFn,
              wordDerivativeLp_coeFn, lp.coeFn_add, wordDerivative_add])
          map_smul' := fun r g ↦ lp.ext (by
            simp only [RingHom.id_apply, lp.coeFn_smul, wordDerivativeLp_coeFn,
              wordDerivative_smul]) }
      have hinv : ∀ g ∈ Submodule.span ℝ (derivativeAutomatonLp f).states,
          Lx g ∈ Submodule.span ℝ (derivativeAutomatonLp f).states := by
        intro g hg
        refine Submodule.span_induction
          (p := fun h _ ↦ Lx h ∈ Submodule.span ℝ (derivativeAutomatonLp f).states)
          ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨u, rfl⟩
          refine Submodule.subset_span ⟨u ++ [x], lp.ext ?_⟩
          simp [Lx, wordDerivativeLp_coeFn]
        · simp [map_zero]
        · intro u v _ _ hu hv
          rw [map_add]
          exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          rw [map_smul]
          exact Submodule.smul_mem _ r hu
      refine ⟨Lx.restrict hinv, fun g ↦ ?_⟩
      rw [VectorSpaceAutomaton.step_eq]
      rfl
    · let Θ' : lp (fun _ : List X ↦ ℝ) ⊤ →ₗ[ℝ] ℝ :=
        { toFun := fun g ↦ (g : List X → ℝ) []
          map_add' := fun g h ↦ by simp
          map_smul' := fun r g ↦ by simp [lp.coeFn_smul] }
      refine ⟨Θ'.comp (Submodule.span ℝ (derivativeAutomatonLp f).states).subtype, fun g ↦ ?_⟩
      rw [VectorSpaceAutomaton.output_eq]
      rfl
  have hbeh : (derivativeAutomatonLp f).behavior = (f : List X → ℝ) := by
    funext u
    rw [VectorSpaceAutomaton.behavior_apply, VectorSpaceAutomaton.output_eq]
    change (((derivativeAutomatonLp f).eval u : lp (fun _ : List X ↦ ℝ) ⊤) : List X → ℝ) [] =
      (f : List X → ℝ) u
    rw [derivativeAutomatonLp_eval, wordDerivativeLp_coeFn, wordDerivative_apply, List.append_nil]
  have hgen : (derivativeAutomatonLp f).generated = prefixClosure (f : List X → ℝ) := by
    funext u
    rw [VectorSpaceAutomaton.generated_apply, derivativeAutomatonLp_eval, lp.norm_eq_ciSup]
    simp only [wordDerivativeLp_coeFn, wordDerivative_apply, Real.norm_eq_abs, prefixClosure]
  have hmin : (derivativeAutomatonLp f).IsMinimal (f : List X → ℝ) := by
    rw [VectorSpaceAutomaton.isMinimal_iff]
    refine ⟨hbeh, fun W _ _ ℬ hℬ ↦ ?_⟩
    have hcard_eq : Cardinal.mk (derivativeAutomatonLp f).states =
        Cardinal.mk (derivativeAutomaton (f : List X → ℝ)).states := by
      refine Cardinal.eq.mpr ⟨{
        toFun := fun g ↦ ⟨(g.1 : List X → ℝ), by
          rcases g.2 with ⟨u, hu⟩
          exact ⟨u, by rw [← hu, wordDerivativeLp_coeFn]⟩⟩
        invFun := fun g ↦ ⟨⟨g.1, by
          rcases g.2 with ⟨u, hu⟩
          rw [← hu]
          exact (wordDerivativeLp f u).2⟩, by
          rcases g.2 with ⟨u, hu⟩
          exact ⟨u, lp.ext (by simpa [wordDerivativeLp_coeFn] using hu)⟩⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (lp.ext rfl)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext rfl }⟩
    rw [hcard_eq]
    exact ((VectorSpaceAutomaton.isMinimal_iff _ _).mp
      (derivativeAutomaton_isMinimal (f : List X → ℝ))).2 W ℬ hℬ
  exact ⟨hlin, hbeh, hgen, hmin⟩

/-! ### Unboundedness witness for `## Formalization Notes` (`main.tex:263, 536`) -/

/-- Witness that for the unbounded word function `f(u) = |u|` on `List Unit`, the set
`{|f(u ++ v)| | v ∈ Unit*}` is unbounded above in `ℝ` for every `u` (and
`prefixClosureENorm f u = ⊤`). Thus the real-valued supremum norm and prefix closure
`f̄ : X* → ℝ` (`main.tex:263, 536`) are finite precisely on bounded word functions `ℓ^∞(X*, ℝ)`,
whereas the extended `[0, ∞]` norm holds for all `f : X* → ℝ`. -/
theorem not_bddAbove_derivative_abs_length (u : List Unit) :
    ¬ BddAbove (Set.range fun v : List Unit ↦ |((u ++ v).length : ℝ)|) ∧
    prefixClosureENorm (fun w : List Unit ↦ (w.length : ℝ)) u = ⊤ := by
  have hunb : ¬ BddAbove (Set.range fun v : List Unit ↦ |((u ++ v).length : ℝ)|) := by
    rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hmem : |((u ++ List.replicate k ()).length : ℝ)| ≤ C := hC ⟨List.replicate k (), rfl⟩
    have hlen : ((u ++ List.replicate k ()).length : ℝ) = (u.length : ℝ) + (k : ℝ) := by
      simp [List.length_append, List.length_replicate]
    rw [hlen, abs_of_nonneg (by positivity)] at hmem
    have hu : (0 : ℝ) ≤ (u.length : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hunb, ?_⟩
  unfold prefixClosureENorm
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
  have hlen : ((u ++ List.replicate k ()).length : ℝ) = (u.length : ℝ) + (k : ℝ) := by
    simp [List.length_append, List.length_replicate]
  have hpos : 0 < |((u ++ List.replicate k ()).length : ℝ)| := by
    rw [hlen, abs_of_nonneg (by positivity)]
    have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have hu : (0 : ℝ) ≤ (u.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hlt : c < ENNReal.ofReal |((u ++ List.replicate k ()).length : ℝ)| := by
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    rw [← ENNReal.ofReal_toReal hc_ne]
    refine (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ?_
    rw [hlen, abs_of_nonneg (by positivity)]
    have hu : (0 : ℝ) ≤ (u.length : ℝ) := Nat.cast_nonneg _
    linarith
  exact lt_of_lt_of_le hlt (le_iSup (fun v : List Unit ↦
    ENNReal.ofReal |((u ++ v).length : ℝ)|) (List.replicate k ()))

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for **Theorem 4.1**, **Theorem 4.2**, and **Theorem 4.3**:
a 2-state linear weighted automaton over `ℝ^2` and `{x, y}` with two linearly independent states
`[1, 0]` and `[0, 1]`, nontrivial behavior `0` on `[]` and `3` on `[.x, .y]`, and equal ranks
`rank(N) = rank(N*) = 2`, together with a matching 2-state CDWA for Theorem 4.1. -/
theorem nonvacuity_theorems_4_1_to_4_3 :
    ∃ (𝒟 : CrispDetWeightedAutomaton ExampleAlphabet (Fin 2))
      (S : Set (Fin 2 → ℝ))
      (𝒜 : VectorSpaceAutomaton ExampleAlphabet (Fin 2 → ℝ))
      (ℬ : WeightedFiniteAutomaton ExampleAlphabet (Fin 2))
      (eS : Fin 2 ≃ 𝒜.states),
      Cardinal.mk S = Cardinal.mk (Fin 2) ∧
      𝒜.states = S ∧
      𝒜.IsLinear ∧
      (𝒜.finStateMatrix eS).rank = 2 ∧
      (𝒜.finAugmentedMatrix eS exampleAlphabetEquiv).rank = 2 ∧
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated ∧
      IsLanguageEquivalent 𝒜.behavior 𝒟.behavior ∧
      𝒜.behavior [] = 0 ∧ 𝒜.behavior [.x, .y] = 3 := by
  let vec : Fin 2 → (Fin 2 → ℝ)
    | ⟨0, _⟩ => ![1, 0]
    | ⟨1, _⟩ => ![0, 1]
  have hvec_inj : Function.Injective vec := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have h := congrFun hij 0; norm_num [vec] at h
    · exfalso; have h := congrFun hij 0; norm_num [vec] at h
    · rfl
  let S : Set (Fin 2 → ℝ) := Set.range vec
  let eS : Fin 2 ≃ S := Equiv.ofInjective vec hvec_inj
  let 𝒟 : CrispDetWeightedAutomaton ExampleAlphabet (Fin 2) :=
    { start := 0
      step := fun q a ↦ match q.1, a with
        | 0, .x => 1
        | 1, .x => 0
        | _, .x => 0
        | _, .y => q
      output := fun q ↦ match q.1 with
        | 0 => 0
        | _ => 3 }
  let 𝒜 : VectorSpaceAutomaton ExampleAlphabet (Fin 2 → ℝ) :=
    { states := S
      toDFAO := TauCeti.DFAO.reindex eS 𝒟 }
  have hcard : Cardinal.mk S = Cardinal.mk (Fin 2) := Cardinal.eq.mpr ⟨eS.symm⟩
  have hrankN : (𝒜.finStateMatrix eS).rank = 2 := by
    have heS : ∀ i : Fin 2, (eS i : Fin 2 → ℝ) = vec i := fun _ ↦ rfl
    have hI : 𝒜.finStateMatrix eS = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      rw [VectorSpaceAutomaton.finStateMatrix_apply, heS i]
      fin_cases i <;> fin_cases j <;> simp [vec]
    rw [hI, Matrix.rank_one, Fintype.card_fin]
  have hlin : 𝒜.IsLinear := by
    let _ : Fintype 𝒜.states := Fintype.ofEquiv (Fin 2) eS
    apply VectorSpaceAutomaton.isLinear_of_rank_stateMatrix_eq_card 𝒜
    rw [← VectorSpaceAutomaton.rank_finStateMatrix 𝒜 eS, hrankN,
      Fintype.card_congr eS.symm, Fintype.card_fin]
  have hrankAug : (𝒜.finAugmentedMatrix eS exampleAlphabetEquiv).rank = 2 := by
    rw [← (VectorSpaceAutomaton.isLinear_iff_rank_finAugmentedMatrix_eq 𝒜 eS
      exampleAlphabetEquiv).mp hlin, hrankN]
  obtain ⟨ℬ, hcomp⟩ := exists_wfa_of_linear_fin 𝒜 hlin
  have hbeh_eq : 𝒜.behavior = 𝒟.behavior := by
    funext u
    rw [VectorSpaceAutomaton.behavior_apply, VectorSpaceAutomaton.output_eq,
      VectorSpaceAutomaton.eval_eq, CrispDetWeightedAutomaton.behavior_apply]
    exact 𝒟.output_eval_reindex eS u
  have hbehD : IsLanguageEquivalent 𝒜.behavior 𝒟.behavior := by
    rw [isLanguageEquivalent_iff]
    exact hbeh_eq
  have hbeh_nil : 𝒜.behavior [] = 0 := by
    rw [hbeh_eq]
    simp [𝒟]
  have hbeh_xy : 𝒜.behavior [.x, .y] = 3 := by
    rw [hbeh_eq, CrispDetWeightedAutomaton.behavior_apply]
    simp [𝒟, TauCeti.DFAO.eval_eq_evalFrom]
  exact ⟨𝒟, S, 𝒜, ℬ, eS, hcard, rfl, hlin, hrankN, hrankAug, hcomp, hbehD, hbeh_nil, hbeh_xy⟩

/-- Joint non-vacuity witness for **Theorem 4.5** (both the general `List X → ℝ` form and the
bounded `ℓ^∞(X*, ℝ)` form): the non-constant indicator function `f(w) = 1` if `w = [.x]` else `0`
on `ExampleAlphabet` belongs to `ℓ^∞`, has `prefixClosure f [] = 1` and `prefixClosure f [.y] = 0`,
and its derivative automaton is linear, computes `f`, generates `f̄`, is minimal, and has at least
two distinct vector states (`f ≠ f_[.x]`). -/
theorem nonvacuity_theorem_4_5 :
    ∃ f : lp (fun _ : List ExampleAlphabet ↦ ℝ) ⊤,
      (derivativeAutomatonLp f).IsLinear ∧
      (derivativeAutomatonLp f).behavior = (f : List ExampleAlphabet → ℝ) ∧
      (derivativeAutomatonLp f).generated = prefixClosure (f : List ExampleAlphabet → ℝ) ∧
      (derivativeAutomatonLp f).IsMinimal (f : List ExampleAlphabet → ℝ) ∧
      prefixClosure (f : List ExampleAlphabet → ℝ) [] = 1 ∧
      prefixClosure (f : List ExampleAlphabet → ℝ) [.y] = 0 ∧
      wordDerivative (f : List ExampleAlphabet → ℝ) [] ≠
        wordDerivative (f : List ExampleAlphabet → ℝ) [.x] := by
  let raw : WordFunction ExampleAlphabet := fun w ↦ if w = [.x] then 1 else 0
  have hmem : Memℓp raw ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    dsimp only [raw]
    split_ifs <;> norm_num
  let f : lp (fun _ : List ExampleAlphabet ↦ ℝ) ⊤ := ⟨raw, hmem⟩
  obtain ⟨hlin, hbeh, hgen, hmin⟩ := theorem_derivativeAutomatonLp f
  have hpc_nil : prefixClosure (f : List ExampleAlphabet → ℝ) [] = 1 := by
    unfold prefixClosure
    apply le_antisymm
    · refine ciSup_le fun v ↦ ?_
      change |raw ([] ++ v)| ≤ 1
      dsimp only [raw]
      split_ifs <;> norm_num
    · have hbdd : BddAbove (Set.range fun v : List ExampleAlphabet ↦
          |(f : List ExampleAlphabet → ℝ) ([] ++ v)|) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨v, rfl⟩
        change |raw ([] ++ v)| ≤ 1
        dsimp only [raw]
        split_ifs <;> norm_num
      have hle := le_ciSup hbdd [.x]
      simpa [f, raw] using hle
  have hpc_y : prefixClosure (f : List ExampleAlphabet → ℝ) [.y] = 0 := by
    unfold prefixClosure
    have hzero : (fun v : List ExampleAlphabet ↦ |(f : List ExampleAlphabet → ℝ) ([.y] ++ v)|) =
        fun _ ↦ (0 : ℝ) := by
      funext v
      change |raw (.y :: v)| = 0
      simp [raw]
    rw [hzero]
    simp
  have hne : wordDerivative (f : List ExampleAlphabet → ℝ) [] ≠
      wordDerivative (f : List ExampleAlphabet → ℝ) [.x] := by
    intro h
    have h0 := congrFun h []
    simp [wordDerivative, f, raw] at h0
  exact ⟨f, hlin, hbeh, hgen, hmin, hpc_nil, hpc_y, hne⟩

end Papers.arxiv_2309_02751
