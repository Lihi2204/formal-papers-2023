module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Nucleus
public import Papers.arxiv_2304_00060.ProofSystem

/-!
# Kripke and Frame-Nucleus Algebraic Semantics for Cyberlogic

This module formalizes two sound model-theoretic semantics for multi-sorted first-order Cyberlogic
with attestation (`k ▷ φ`) and multi-principal knowledge (`KB_Q(φ)`), supporting Chapter 2 of
Harald Ruess and Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`,
`main.tex:409-549`):

1. **Kripke semantics** (`KripkeModel`) with monotonic domains, lax principal attestation world
   sets, and antitone epistemic accessibility preorders (`KripkeModel.soundness`,
   `KripkeModel.constDom_all_attest_imp_valid`).
2. **Algebraic Frame-Nucleus semantics** (`FrameModel`) on any Mathlib `Order.Frame` equipped with
   Mathlib `Nucleus` operators for attestation and graded interior operators for joint knowledge
   (`FrameModel.soundness`).

## Main definitions

- `Papers.arxiv_2304_00060.KripkeModel`: Kripke model for multi-sorted Cyberlogic.
- `Papers.arxiv_2304_00060.KripkeModel.Sat`: Kripke forcing relation `w, ρ ⊩ φ`.
- `Papers.arxiv_2304_00060.FrameModel`: algebraic semantics on an `Order.Frame` with `Nucleus`.

## Main results

- `KripkeModel.soundness`, `KripkeModel.soundness_withCut`: soundness of Cyberlogic wrt Kripke
  models.
- `KripkeModel.constDom_all_attest_imp_valid`: constant-domain validity of
  `(∀ x : s, k ▷ φ) ⇒ k ▷ (∀ x : s, φ)`.
- `FrameModel.soundness`: soundness of Cyberlogic wrt algebraic `Order.Frame` + `Nucleus` models.
-/

public section

namespace Papers.arxiv_2304_00060

universe u v

/-! ### 1. Kripke Semantics for Cyberlogic -/

/-- A multi-sorted Kripke model for Cyberlogic over signature `sig`. Attestation `k ▷ φ` is
interpreted by lax world sets `attestWorlds k`, and joint knowledge `KB_Q(φ)` is interpreted by
an antitone family of preorders `knowRel Q` extending `le`. -/
structure KripkeModel (sig : Signature.{u}) where
  /-- The type of Kripke worlds. -/
  World : Type v
  /-- Intuitionistic accessibility preorder on worlds. -/
  le : World → World → Prop
  /-- Reflexivity of `le`. -/
  le_refl : ∀ w, le w w
  /-- Transitivity of `le`. -/
  le_trans : ∀ {w u v}, le w u → le u v → le w v
  /-- Domain of interpretation `Dom(S)` for each sort `S` (`main.tex:411`). -/
  Dom : sig.SortId → Type v
  /-- Existence predicate for elements of `Dom s` at world `w` (constant when always `True`). -/
  ExistsAt : World → ∀ s : sig.SortId, Dom s → Prop
  /-- Monotonicity of domains along `le`. -/
  existsAt_mono : ∀ {w v s d}, le w v → ExistsAt w s d → ExistsAt v s d
  /-- Interpretation of sorted constant symbols. -/
  constInterp : ∀ {s : sig.SortId}, sig.Const s → Dom s
  /-- Constants exist at every world. -/
  const_existsAt : ∀ (w : World) {s : sig.SortId} (c : sig.Const s),
    ExistsAt w s (constInterp c)
  /-- Interpretation of sorted function symbols. -/
  funcInterp : ∀ {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId},
    sig.Func n args ret → (∀ i : Fin n, Dom (args i)) → Dom ret
  /-- Function interpretations preserve world-existence. -/
  func_existsAt : ∀ (w : World) {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
    (f : sig.Func n args ret) (ds : ∀ i : Fin n, Dom (args i)),
    (∀ i, ExistsAt w (args i) (ds i)) → ExistsAt w ret (funcInterp f ds)
  /-- Interpretation of sorted relation symbols at each world. -/
  relInterp : World → ∀ {n : ℕ} {args : Fin n → sig.SortId},
    sig.Rel n args → (∀ i : Fin n, Dom (args i)) → Prop
  /-- Persistence (hereditary monotonicity) of atomic relations along `le`. -/
  rel_mono : ∀ {w v : World} {n : ℕ} {args : Fin n → sig.SortId}
    (r : sig.Rel n args) (ds : ∀ i : Fin n, Dom (args i)),
    le w v → relInterp w r ds → relInterp v r ds
  /-- Lax attestation world set `V_k` for each principal `k`: `w ⊩ k ▷ φ` iff every `v ≥ w` in
  `attestWorlds k` satisfies `φ`. -/
  attestWorlds : Dom sig.principalSort → Set World
  /-- Graded epistemic accessibility relation `E_Q` for each set of principals `Q`. -/
  knowRel : Set (Dom sig.principalSort) → World → World → Prop
  /-- Intuitionistic accessibility refines every epistemic relation (`le ⊆ E_Q`). -/
  knowRel_of_le : ∀ {Q w v}, le w v → knowRel Q w v
  /-- Transitivity of each epistemic relation `E_Q`. -/
  knowRel_trans : ∀ {Q w u v}, knowRel Q w u → knowRel Q u v → knowRel Q w v
  /-- Antitonicity in the principal set: larger coalitions have finer epistemic relations. -/
  knowRel_anti : ∀ {Q₁ Q₂ w v}, Q₁ ⊆ Q₂ → knowRel Q₂ w v → knowRel Q₁ w v
  /-- World-existence is preserved along epistemic accessibility. -/
  existsAt_of_knowRel : ∀ {Q w v s d}, knowRel Q w v → ExistsAt w s d → ExistsAt v s d

namespace KripkeModel

variable {sig : Signature.{u}} (M : KripkeModel.{u, v} sig)

/-- A well-sorted variable assignment into the domains of `M`. -/
@[ext]
structure Env (ctx : List sig.SortId) : Type (max u v) where
  /-- Assignment of each de Bruijn variable to an element of its sort domain. -/
  toFun : ∀ {s : sig.SortId}, Var ctx s → M.Dom s

/-- The empty variable environment for closed contexts. -/
@[expose]
def envNil : M.Env [] :=
  ⟨fun v ↦ nomatch v⟩

/-- Extend an environment by binding `d : M.Dom s` to `Var.zero`. -/
@[expose]
def envCons {ctx : List sig.SortId} {s : sig.SortId} (d : M.Dom s) (ρ : M.Env ctx) :
    M.Env (s :: ctx) :=
  ⟨fun {_} v ↦ match v with
    | .zero => d
    | .succ v => ρ.toFun v⟩

@[simp]
theorem envCons_toFun_zero {ctx : List sig.SortId} {s : sig.SortId}
    (d : M.Dom s) (ρ : M.Env ctx) :
    (M.envCons d ρ).toFun (.zero : Var (s :: ctx) s) = d := rfl

@[simp]
theorem envCons_toFun_succ {ctx : List sig.SortId} {s s' : sig.SortId}
    (d : M.Dom s) (ρ : M.Env ctx) (v : Var ctx s') :
    (M.envCons d ρ).toFun (.succ v) = ρ.toFun v := rfl

/-- Predicate stating that every variable in `ρ` exists at world `w`. -/
@[expose]
def EnvAt {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx) : Prop :=
  ∀ {s : sig.SortId} (v : Var ctx s), M.ExistsAt w s (ρ.toFun v)

/-- Evaluate a term in `M` under variable assignment `ρ`. -/
@[expose]
def evalTerm {ctx : List sig.SortId} (ρ : M.Env ctx) :
    ∀ {s : sig.SortId}, Term sig ctx s → M.Dom s
  | _, .var v => ρ.toFun v
  | _, .const c => M.constInterp c
  | _, .func f ts => M.funcInterp f (fun i ↦ evalTerm ρ (ts i))

/-- Every term evaluated under an environment existing at `w` exists at `w`. -/
theorem evalTerm_existsAt {ctx : List sig.SortId} {w : M.World} {ρ : M.Env ctx}
    (hρ : M.EnvAt w ρ) {s : sig.SortId} (t : Term sig ctx s) :
    M.ExistsAt w s (M.evalTerm ρ t) := by
  induction t with
  | var v => exact hρ v
  | const c => exact M.const_existsAt w c
  | func f ts ih => exact M.func_existsAt w f _ ih

/-- Pull back an environment along a renaming. -/
@[expose]
def envCompRenaming {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (r : Renaming ctx ctx') :
    M.Env ctx :=
  ⟨fun v ↦ ρ.toFun (r.toFun v)⟩

/-- Pull back an environment along a simultaneous substitution. -/
@[expose]
def envCompSubst {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (σ : Subst sig ctx ctx') :
    M.Env ctx :=
  ⟨fun v ↦ M.evalTerm ρ (σ.toFun v)⟩

/-- Term evaluation commutes with variable renaming. -/
theorem evalTerm_rename {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (r : Renaming ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    M.evalTerm ρ (Term.rename r t) = M.evalTerm (M.envCompRenaming ρ r) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih =>
    simp only [Term.rename_func, evalTerm]
    congr 1
    funext i
    exact ih i

/-- Term evaluation commutes with simultaneous substitution. -/
theorem evalTerm_subst {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (σ : Subst sig ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    M.evalTerm ρ (Term.subst σ t) = M.evalTerm (M.envCompSubst ρ σ) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih =>
    simp only [Term.subst_func, evalTerm]
    congr 1
    funext i
    exact ih i

/-- Shifting a term and evaluating under `envCons d ρ` agrees with evaluating under `ρ`. -/
@[simp]
theorem evalTerm_shift {ctx : List sig.SortId} {s s' : sig.SortId}
    (d : M.Dom s) (ρ : M.Env ctx) (t : Term sig ctx s') :
    M.evalTerm (M.envCons d ρ) (Term.shift s t) = M.evalTerm ρ t :=
  M.evalTerm_rename (M.envCons d ρ) (Renaming.shift s) t

/-- Evaluating a single-variable substitution `subst0` agrees with extending the environment. -/
theorem evalTerm_subst0 {ctx : List sig.SortId} {s s' : sig.SortId}
    (ρ : M.Env ctx) (t : Term sig (s :: ctx) s') (u : Term sig ctx s) :
    M.evalTerm ρ (Term.subst0 t u) = M.evalTerm (M.envCons (M.evalTerm ρ u) ρ) t := by
  change M.evalTerm ρ (Term.subst (Subst.single u) t) = _
  rw [evalTerm_subst]
  congr 1
  ext s'' v
  cases v <;> rfl

/-- Evaluating a variable term reads from the environment. -/
@[simp]
theorem evalTerm_var {ctx : List sig.SortId} (ρ : M.Env ctx) {s : sig.SortId} (v : Var ctx s) :
    M.evalTerm ρ (.var v) = ρ.toFun v := rfl

/-- Evaluating a constant term uses `constInterp`. -/
@[simp]
theorem evalTerm_const {ctx : List sig.SortId} (ρ : M.Env ctx) {s : sig.SortId} (c : sig.Const s) :
    M.evalTerm ρ (.const c) = M.constInterp c := rfl

/-- Evaluating a function application evaluates its arguments recursively. -/
@[simp]
theorem evalTerm_func {ctx : List sig.SortId} (ρ : M.Env ctx)
    {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
    (f : sig.Func n args ret) (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    M.evalTerm ρ (.func f ts) = M.funcInterp f (fun i ↦ M.evalTerm ρ (ts i)) := rfl

/-- Kripke forcing relation `w, ρ ⊩ φ` for Cyberlogic formulas. -/
@[expose]
def Sat : ∀ {ctx : List sig.SortId}, M.World → M.Env ctx → Formula sig ctx → Prop
  | _, _, _, .top => True
  | _, _, _, .bot => False
  | _, w, ρ, .rel r ts => M.relInterp w r (fun i ↦ M.evalTerm ρ (ts i))
  | _, w, ρ, .attest k φ =>
      ∀ v, M.le w v → v ∈ M.attestWorlds (M.evalTerm ρ k) → Sat v ρ φ
  | _, w, ρ, .know Q φ =>
      ∀ v, M.knowRel (M.evalTerm ρ '' Q) w v → Sat v ρ φ
  | _, w, ρ, .and φ ψ => Sat w ρ φ ∧ Sat w ρ ψ
  | _, w, ρ, .or φ ψ => Sat w ρ φ ∨ Sat w ρ ψ
  | _, w, ρ, .imp φ ψ => ∀ v, M.le w v → Sat v ρ φ → Sat v ρ ψ
  | _, w, ρ, .all s φ => ∀ v, M.le w v → ∀ d, M.ExistsAt v s d → Sat v (M.envCons d ρ) φ
  | _, w, ρ, .ex s φ => ∃ d, M.ExistsAt w s d ∧ Sat w (M.envCons d ρ) φ

/-- Forcing equation for atomic relations. -/
theorem sat_rel {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx)
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    M.Sat w ρ (.rel r ts) = M.relInterp w r (fun i ↦ M.evalTerm ρ (ts i)) := rfl

/-- Forcing equation for attestation formulas. -/
theorem sat_attest {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx)
    (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    M.Sat w ρ (.attest k φ) =
      (∀ v, M.le w v → v ∈ M.attestWorlds (M.evalTerm ρ k) → M.Sat v ρ φ) := rfl

/-- Forcing equation for conjunction formulas. -/
theorem sat_and {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx) (φ ψ : Formula sig ctx) :
    M.Sat w ρ (.and φ ψ) = (M.Sat w ρ φ ∧ M.Sat w ρ ψ) := rfl

/-- Forcing equation for disjunction formulas. -/
theorem sat_or {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx) (φ ψ : Formula sig ctx) :
    M.Sat w ρ (.or φ ψ) = (M.Sat w ρ φ ∨ M.Sat w ρ ψ) := rfl

/-- Forcing equation for implication formulas. -/
theorem sat_imp {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx) (φ ψ : Formula sig ctx) :
    M.Sat w ρ (.imp φ ψ) = (∀ v, M.le w v → M.Sat v ρ φ → M.Sat v ρ ψ) := rfl

/-- Forcing equation for universal formulas. -/
theorem sat_all {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx)
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    M.Sat w ρ (.all s φ) =
      (∀ v, M.le w v → ∀ d, M.ExistsAt v s d → M.Sat v (M.envCons d ρ) φ) := rfl

/-- Forcing equation for existential formulas. -/
theorem sat_ex {ctx : List sig.SortId} (w : M.World) (ρ : M.Env ctx)
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    M.Sat w ρ (.ex s φ) = (∃ d, M.ExistsAt w s d ∧ M.Sat w (M.envCons d ρ) φ) := rfl

/-- Hereditary persistence of Kripke forcing along `le`. -/
theorem sat_mono {ctx : List sig.SortId} {w v : M.World} {ρ : M.Env ctx} {φ : Formula sig ctx}
    (hwv : M.le w v) (h : M.Sat w ρ φ) : M.Sat v ρ φ := by
  induction φ generalizing w v with
  | top => trivial
  | bot => exact h
  | rel r ts => exact M.rel_mono r _ hwv h
  | attest _ _ _ => exact fun u hvu hu ↦ h u (M.le_trans hwv hvu) hu
  | know _ _ _ => exact fun u hvu ↦ h u (M.knowRel_trans (M.knowRel_of_le hwv) hvu)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ hwv h₁)) (fun h₂ ↦ Or.inr (ih₂ hwv h₂))
  | imp _ _ _ _ => exact fun u hvu hφ ↦ h u (M.le_trans hwv hvu) hφ
  | all _ _ _ => exact fun u hvu d hd ↦ h u (M.le_trans hwv hvu) d hd
  | ex _ _ ih =>
    rcases h with ⟨d, hd, hφ⟩
    exact ⟨d, M.existsAt_mono hwv hd, ih hwv hφ⟩

/-- Formula satisfaction commutes with variable renaming. -/
theorem sat_rename {ctx ctx' : List sig.SortId} (w : M.World) (ρ : M.Env ctx')
    (r : Renaming ctx ctx') (φ : Formula sig ctx) :
    M.Sat w ρ (Formula.rename r φ) ↔ M.Sat w (M.envCompRenaming ρ r) φ := by
  induction φ generalizing ctx' w with
  | top | bot => rfl
  | rel relSym ts =>
    simp only [Formula.rename_rel, Sat]
    have hts : (fun i ↦ M.evalTerm ρ (Term.rename r (ts i))) =
        (fun i ↦ M.evalTerm (M.envCompRenaming ρ r) (ts i)) := by
      funext i
      exact M.evalTerm_rename ρ r (ts i)
    rw [hts]
  | attest k φ ih =>
    simp only [Formula.rename_attest, Sat, M.evalTerm_rename]
    constructor <;> intro h v hwv hv
    · exact (ih v ρ r).mp (h v hwv hv)
    · exact (ih v ρ r).mpr (h v hwv hv)
  | know Q φ ih =>
    simp only [Formula.rename_know, Sat, Set.image_image]
    have hQ : (fun x ↦ M.evalTerm ρ (Term.rename r x)) '' Q =
        M.evalTerm (M.envCompRenaming ρ r) '' Q := by
      ext y
      simp only [Set.mem_image, M.evalTerm_rename]
    rw [hQ]
    constructor <;> intro h v hrel
    · exact (ih v ρ r).mp (h v hrel)
    · exact (ih v ρ r).mpr (h v hrel)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w ρ r) (ih₂ w ρ r)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ w ρ r) (ih₂ w ρ r)
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.rename_imp, Sat]
    constructor <;> intro h v hwv hφ
    · exact (ih₂ v ρ r).mp (h v hwv ((ih₁ v ρ r).mpr hφ))
    · exact (ih₂ v ρ r).mpr (h v hwv ((ih₁ v ρ r).mp hφ))
  | all s φ ih =>
    simp only [Formula.rename_all, Sat]
    have hlift : ∀ d, M.envCompRenaming (M.envCons d ρ) (Renaming.lift s r) =
        M.envCons d (M.envCompRenaming ρ r) := fun d ↦ by
      ext s' v; cases v <;> rfl
    constructor <;> intro h v hwv d hd
    · rw [← hlift d]
      exact (ih v (M.envCons d ρ) (Renaming.lift s r)).mp (h v hwv d hd)
    · exact (ih v (M.envCons d ρ) (Renaming.lift s r)).mpr (by rw [hlift d]; exact h v hwv d hd)
  | ex s φ ih =>
    simp only [Formula.rename_ex, Sat]
    have hlift : ∀ d, M.envCompRenaming (M.envCons d ρ) (Renaming.lift s r) =
        M.envCons d (M.envCompRenaming ρ r) := fun d ↦ by
      ext s' v; cases v <;> rfl
    constructor <;> rintro ⟨d, hd, hφ⟩
    · refine ⟨d, hd, ?_⟩
      rw [← hlift d]
      exact (ih w (M.envCons d ρ) (Renaming.lift s r)).mp hφ
    · refine ⟨d, hd, (ih w (M.envCons d ρ) (Renaming.lift s r)).mpr ?_⟩
      rw [hlift d]
      exact hφ

/-- Shifting a formula and evaluating under `cons d ρ` agrees with evaluating under `ρ`. -/
theorem sat_shift {ctx : List sig.SortId} {s : sig.SortId}
    (w : M.World) (d : M.Dom s) (ρ : M.Env ctx) (φ : Formula sig ctx) :
    M.Sat w (M.envCons d ρ) (Formula.shift s φ) ↔ M.Sat w ρ φ :=
  M.sat_rename w (M.envCons d ρ) (Renaming.shift s) φ

/-- Formula satisfaction commutes with simultaneous term substitution. -/
theorem sat_subst {ctx ctx' : List sig.SortId} (w : M.World) (ρ : M.Env ctx')
    (σ : Subst sig ctx ctx') (φ : Formula sig ctx) :
    M.Sat w ρ (Formula.subst σ φ) ↔ M.Sat w (M.envCompSubst ρ σ) φ := by
  induction φ generalizing ctx' w with
  | top | bot => rfl
  | rel relSym ts =>
    simp only [Formula.subst_rel, Sat]
    have hts : (fun i ↦ M.evalTerm ρ (Term.subst σ (ts i))) =
        (fun i ↦ M.evalTerm (M.envCompSubst ρ σ) (ts i)) := by
      funext i
      exact M.evalTerm_subst ρ σ (ts i)
    rw [hts]
  | attest k φ ih =>
    simp only [Formula.subst_attest, Sat, M.evalTerm_subst]
    constructor <;> intro h v hwv hv
    · exact (ih v ρ σ).mp (h v hwv hv)
    · exact (ih v ρ σ).mpr (h v hwv hv)
  | know Q φ ih =>
    simp only [Formula.subst_know, Sat, Set.image_image]
    have hQ : (fun x ↦ M.evalTerm ρ (Term.subst σ x)) '' Q =
        M.evalTerm (M.envCompSubst ρ σ) '' Q := by
      ext y
      simp only [Set.mem_image, M.evalTerm_subst]
    rw [hQ]
    constructor <;> intro h v hrel
    · exact (ih v ρ σ).mp (h v hrel)
    · exact (ih v ρ σ).mpr (h v hrel)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w ρ σ) (ih₂ w ρ σ)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ w ρ σ) (ih₂ w ρ σ)
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subst_imp, Sat]
    constructor <;> intro h v hwv hφ
    · exact (ih₂ v ρ σ).mp (h v hwv ((ih₁ v ρ σ).mpr hφ))
    · exact (ih₂ v ρ σ).mpr (h v hwv ((ih₁ v ρ σ).mp hφ))
  | all s φ ih =>
    simp only [Formula.subst_all, Sat]
    have hlift : ∀ d, M.envCompSubst (M.envCons d ρ) (Subst.lift s σ) =
        M.envCons d (M.envCompSubst ρ σ) := fun d ↦ by
      ext s' v
      cases v with
      | zero => rfl
      | succ v => exact M.evalTerm_shift d ρ (σ.toFun v)
    constructor <;> intro h v hwv d hd
    · rw [← hlift d]
      exact (ih v (M.envCons d ρ) (Subst.lift s σ)).mp (h v hwv d hd)
    · exact (ih v (M.envCons d ρ) (Subst.lift s σ)).mpr (by rw [hlift d]; exact h v hwv d hd)
  | ex s φ ih =>
    simp only [Formula.subst_ex, Sat]
    have hlift : ∀ d, M.envCompSubst (M.envCons d ρ) (Subst.lift s σ) =
        M.envCons d (M.envCompSubst ρ σ) := fun d ↦ by
      ext s' v
      cases v with
      | zero => rfl
      | succ v => exact M.evalTerm_shift d ρ (σ.toFun v)
    constructor <;> rintro ⟨d, hd, hφ⟩
    · refine ⟨d, hd, ?_⟩
      rw [← hlift d]
      exact (ih w (M.envCons d ρ) (Subst.lift s σ)).mp hφ
    · refine ⟨d, hd, (ih w (M.envCons d ρ) (Subst.lift s σ)).mpr ?_⟩
      rw [hlift d]
      exact hφ

/-- Single-variable instantiation corresponds semantically to extending the environment. -/
theorem sat_subst0 {ctx : List sig.SortId} {s : sig.SortId}
    (w : M.World) (ρ : M.Env ctx) (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    M.Sat w ρ (Formula.subst0 φ t) ↔ M.Sat w (M.envCons (M.evalTerm ρ t) ρ) φ := by
  change M.Sat w ρ (Formula.subst (Subst.single t) φ) ↔ _
  rw [sat_subst]
  have h : M.envCompSubst ρ (Subst.single t) = M.envCons (M.evalTerm ρ t) ρ := by
    ext s' v
    cases v <;> rfl
  rw [h]

/-- Semantic validity of a sequent `Γ ⊢ φ` in Kripke model `M`. -/
@[expose]
def ValidSeq {ctx : List sig.SortId} (Γ : List (Formula sig ctx)) (φ : Formula sig ctx) : Prop :=
  ∀ (w : M.World) (ρ : M.Env ctx), M.EnvAt w ρ → (∀ ψ ∈ Γ, M.Sat w ρ ψ) → M.Sat w ρ φ

/-- Soundness of the Cyberlogic Gentzen sequent calculus with respect to Kripke semantics. -/
theorem soundness {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : Deriv sig Γ φ) : M.ValidSeq Γ φ := by
  rcases d.toDerivN with ⟨_, hn⟩
  clear d
  induction hn with
  | ax _ _ h => intro w ρ _ hΓ; exact hΓ _ h
  | topR => intro _ _ _ _; trivial
  | botL h => intro w ρ _ hΓ; exact False.elim (hΓ _ h)
  | andR _ _ ih₁ ih₂ => intro w ρ hρ hΓ; exact ⟨ih₁ w ρ hρ hΓ, ih₂ w ρ hρ hΓ⟩
  | andL h _ ih =>
    intro w ρ hρ hΓ
    have ⟨hφ, hψ⟩ := hΓ _ h
    refine ih w ρ hρ (fun _ hχ ↦ ?_)
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact hφ
    · rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hψ
      · exact hΓ _ hχ
  | orR1 _ ih => intro w ρ hρ hΓ; exact Or.inl (ih w ρ hρ hΓ)
  | orR2 _ ih => intro w ρ hρ hΓ; exact Or.inr (ih w ρ hρ hΓ)
  | orL h _ _ ih₁ ih₂ =>
    intro w ρ hρ hΓ
    rcases hΓ _ h with hφ | hψ
    · exact ih₁ w ρ hρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hφ) (hΓ _))
    · exact ih₂ w ρ hρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hψ) (hΓ _))
  | impR _ ih =>
    intro w ρ hρ hΓ v hwv hφ
    refine ih v ρ (fun u ↦ M.existsAt_mono hwv (hρ u)) (fun _ hχ ↦ ?_)
    exact (List.mem_cons.mp hχ).elim (· ▸ hφ) (fun hmem ↦ M.sat_mono hwv (hΓ _ hmem))
  | impL h _ _ ih₁ ih₂ =>
    intro w ρ hρ hΓ
    have hφ := ih₁ w ρ hρ hΓ
    have hψ := hΓ _ h w (M.le_refl w) hφ
    exact ih₂ w ρ hρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hψ) (hΓ _))
  | allR _ ih =>
    intro w ρ hρ hΓ v hwv d hd
    refine ih v (M.envCons d ρ) (fun u ↦ ?_) (fun _ hχ ↦ ?_)
    · cases u with
      | zero => exact hd
      | succ u => exact M.existsAt_mono hwv (hρ u)
    · rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
      exact (M.sat_shift v d ρ ψ).mpr (M.sat_mono hwv (hΓ ψ hψ))
  | allL t h _ ih =>
    intro w ρ hρ hΓ
    have ht := M.evalTerm_existsAt hρ t
    have hinst := (M.sat_subst0 w ρ _ t).mpr (hΓ _ h w (M.le_refl w) (M.evalTerm ρ t) ht)
    exact ih w ρ hρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hinst) (hΓ _))
  | exR t _ ih =>
    intro w ρ hρ hΓ
    exact ⟨M.evalTerm ρ t, M.evalTerm_existsAt hρ t, (M.sat_subst0 w ρ _ t).mp (ih w ρ hρ hΓ)⟩
  | exL h _ ih =>
    intro w ρ hρ hΓ
    rcases hΓ _ h with ⟨d, hd, hφ⟩
    have hres := ih w (M.envCons d ρ)
      (fun u ↦ by cases u with | zero => exact hd | succ u => exact hρ u)
      (fun _ hχ ↦ by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          exact (M.sat_shift w d ρ ψ).mpr (hΓ ψ hψ))
    exact (M.sat_shift w d ρ _).mp hres
  | attestR _ ih =>
    intro w ρ hρ hΓ v hwv _
    exact ih v ρ (fun u ↦ M.existsAt_mono hwv (hρ u)) (fun ψ hψ ↦ M.sat_mono hwv (hΓ ψ hψ))
  | attestL h _ ih =>
    intro w ρ hρ hΓ v hwv hv
    have hφ := hΓ _ h v hwv hv
    have hsub := ih v ρ (fun u ↦ M.existsAt_mono hwv (hρ u))
      (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hφ) (fun hm ↦ M.sat_mono hwv (hΓ _ hm)))
    exact hsub v (M.le_refl v) hv
  | knowR hΔ _ ih =>
    intro w ρ hρ hΓ v hrel
    refine ih v ρ (fun u ↦ M.existsAt_of_knowRel hrel (hρ u)) (fun ψ hψ ↦ ?_)
    rcases hΔ ψ hψ with ⟨hΓψ, Q', χ, rfl, hsub⟩
    intro u hrel'
    have hsub' : M.evalTerm ρ '' Q' ⊆ M.evalTerm ρ '' _ := Set.image_mono hsub
    exact hΓ _ hΓψ u (M.knowRel_trans (M.knowRel_anti hsub' hrel) hrel')
  | knowL h _ ih =>
    intro w ρ hρ hΓ
    have hφ := hΓ _ h w (M.knowRel_of_le (M.le_refl w))
    exact ih w ρ hρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hφ) (hΓ _))

/-- Soundness of the sequent calculus with cut wrt Kripke models (via cut elimination). -/
theorem soundness_withCut {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {φ : Formula sig ctx} (d : DerivWithCut sig Γ φ) : M.ValidSeq Γ φ :=
  M.soundness (Deriv.cut_elimination d)

/-- In every constant-domain Kripke model (`∀ w s d, M.ExistsAt w s d`), the Barcan converse
`(∀ x : s, k ▷ φ) ⇒ (k ▷ (∀ x : s, φ))` (`main.tex:492-493`) is semantically valid. -/
theorem constDom_all_attest_imp_valid (hconst : ∀ w s d, M.ExistsAt w s d)
    {ctx : List sig.SortId} (k : PrincipalTerm sig ctx) (s : sig.SortId)
    (φ : Formula sig (s :: ctx)) :
    M.ValidSeq [] (.imp (.all s (.attest (Term.shift s k) φ)) (.attest k (.all s φ))) := by
  intro w ρ _ _ v hwv hall u hvu hu u' huu' d _
  have h1 := hall v (M.le_refl v) d (hconst v s d)
  have h2 := h1 u hvu (by simpa only [M.evalTerm_shift] using hu)
  exact M.sat_mono huu' h2

end KripkeModel

/-! ### 2. Frame-Nucleus Algebraic Semantics (Mathlib `Order.Frame` + `Nucleus`) -/

/-- An algebraic Cyberlogic model over a Mathlib `Order.Frame H` (complete Heyting algebra),
interpreting each principal's attestation modality `k ▷ _` as a Mathlib `Nucleus H` and each
coalition's knowledge modality `KB_Q(_)` as a graded interior operator on `H`. -/
structure FrameModel (sig : Signature.{u}) (H : Type v) [Order.Frame H] where
  /-- Domain of interpretation `Dom(S)` for each sort `S`. -/
  Dom : sig.SortId → Type v
  /-- Interpretation of sorted constants. -/
  constInterp : ∀ {s : sig.SortId}, sig.Const s → Dom s
  /-- Interpretation of sorted functions. -/
  funcInterp : ∀ {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId},
    sig.Func n args ret → (∀ i : Fin n, Dom (args i)) → Dom ret
  /-- Frame-valued interpretation of sorted relations. -/
  relInterp : ∀ {n : ℕ} {args : Fin n → sig.SortId},
    sig.Rel n args → (∀ i : Fin n, Dom (args i)) → H
  /-- Each principal `k` acts as a Mathlib `Nucleus H` (modeling the lax attestation monad). -/
  attestNucleus : Dom sig.principalSort → Nucleus H
  /-- Each coalition `Q` acts as a graded interior operator on `H` (modeling `KB_Q`). -/
  knowInterior : Set (Dom sig.principalSort) → H → H
  /-- Counit (T-axiom): `I_Q(x) ≤ x`. -/
  know_le : ∀ Q x, knowInterior Q x ≤ x
  /-- Monotonicity in value. -/
  know_mono_val : ∀ Q {x y}, x ≤ y → knowInterior Q x ≤ knowInterior Q y
  /-- Monotonicity in principal coalition: `Q₁ ⊆ Q₂ → I_{Q₁}(x) ≤ I_{Q₂}(x)`. -/
  know_mono_set : ∀ {Q₁ Q₂} x, Q₁ ⊆ Q₂ → knowInterior Q₁ x ≤ knowInterior Q₂ x
  /-- Positive introspection (4-axiom): `I_Q(x) ≤ I_Q(I_Q(x))`. -/
  know_idem : ∀ Q x, knowInterior Q x ≤ knowInterior Q (knowInterior Q x)
  /-- Preservation of finite meets. -/
  know_inf : ∀ Q x y, knowInterior Q (x ⊓ y) = knowInterior Q x ⊓ knowInterior Q y
  /-- Preservation of top. -/
  know_top : ∀ Q, knowInterior Q ⊤ = ⊤

namespace FrameModel

variable {sig : Signature.{u}} {H : Type v} [Order.Frame H]
  (M : FrameModel.{u, v} sig H)

/-- A well-sorted variable assignment into the domains of a `FrameModel`. -/
@[ext]
structure Env (ctx : List sig.SortId) : Type (max u v) where
  /-- Assignment of each de Bruijn variable to an element of its sort domain. -/
  toFun : ∀ {s : sig.SortId}, Var ctx s → M.Dom s

/-- The empty variable environment for a `FrameModel`. -/
@[expose]
def envNil : M.Env [] := ⟨fun v ↦ nomatch v⟩

/-- Extend an algebraic variable assignment with one newly bound value. -/
@[expose]
def envCons {ctx : List sig.SortId} {s : sig.SortId} (d : M.Dom s) (ρ : M.Env ctx) :
    M.Env (s :: ctx) :=
  ⟨fun {_} v ↦ match v with
    | .zero => d
    | .succ v => ρ.toFun v⟩

/-- Evaluate a term in `FrameModel`. -/
@[expose]
def evalTerm {ctx : List sig.SortId} (ρ : M.Env ctx) :
    ∀ {s : sig.SortId}, Term sig ctx s → M.Dom s
  | _, .var v => ρ.toFun v
  | _, .const c => M.constInterp c
  | _, .func f ts => M.funcInterp f (fun i ↦ evalTerm ρ (ts i))

/-- Pull back an environment along a renaming. -/
@[expose]
def envCompRenaming {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (r : Renaming ctx ctx') :
    M.Env ctx :=
  ⟨fun v ↦ ρ.toFun (r.toFun v)⟩

/-- Pull back an environment along a simultaneous substitution. -/
@[expose]
def envCompSubst {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (σ : Subst sig ctx ctx') :
    M.Env ctx :=
  ⟨fun v ↦ M.evalTerm ρ (σ.toFun v)⟩

theorem evalTerm_rename {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (r : Renaming ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    M.evalTerm ρ (Term.rename r t) = M.evalTerm (M.envCompRenaming ρ r) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih => simp only [Term.rename_func, evalTerm]; congr 1; funext i; exact ih i

theorem evalTerm_subst {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (σ : Subst sig ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    M.evalTerm ρ (Term.subst σ t) = M.evalTerm (M.envCompSubst ρ σ) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih => simp only [Term.subst_func, evalTerm]; congr 1; funext i; exact ih i

/-- Evaluate a Cyberlogic formula in the frame `H`. -/
@[expose]
noncomputable def evalFormula : ∀ {ctx : List sig.SortId}, M.Env ctx → Formula sig ctx → H
  | _, _, .top => ⊤
  | _, _, .bot => ⊥
  | _, ρ, .rel r ts => M.relInterp r (fun i ↦ M.evalTerm ρ (ts i))
  | _, ρ, .attest k φ => M.attestNucleus (M.evalTerm ρ k) (evalFormula ρ φ)
  | _, ρ, .know Q φ => M.knowInterior (M.evalTerm ρ '' Q) (evalFormula ρ φ)
  | _, ρ, .and φ ψ => evalFormula ρ φ ⊓ evalFormula ρ ψ
  | _, ρ, .or φ ψ => evalFormula ρ φ ⊔ evalFormula ρ ψ
  | _, ρ, .imp φ ψ => evalFormula ρ φ ⇨ evalFormula ρ ψ
  | _, ρ, .all s φ => ⨅ d : M.Dom s, evalFormula (M.envCons d ρ) φ
  | _, ρ, .ex s φ => ⨆ d : M.Dom s, evalFormula (M.envCons d ρ) φ

/-- Conjunction (meet) of all formulas in a context `Γ`. -/
@[expose]
noncomputable def evalCtx {ctx : List sig.SortId} (ρ : M.Env ctx)
    (Γ : List (Formula sig ctx)) : H :=
  Γ.foldr (fun ψ acc ↦ M.evalFormula ρ ψ ⊓ acc) ⊤

theorem evalCtx_le_of_mem {ctx : List sig.SortId} (ρ : M.Env ctx)
    {Γ : List (Formula sig ctx)} {φ : Formula sig ctx} (h : φ ∈ Γ) :
    M.evalCtx ρ Γ ≤ M.evalFormula ρ φ := by
  induction Γ with
  | nil => exact absurd h List.not_mem_nil
  | cons _ _ ih =>
    simp only [evalCtx, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact inf_le_left
    · exact inf_le_right.trans (ih hmem)

theorem evalFormula_rename {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (r : Renaming ctx ctx')
    (φ : Formula sig ctx) :
    M.evalFormula ρ (Formula.rename r φ) = M.evalFormula (M.envCompRenaming ρ r) φ := by
  induction φ generalizing ctx' with
  | top | bot => rfl
  | rel _ ts =>
    simp only [Formula.rename_rel, evalFormula]
    congr 1; funext i; exact M.evalTerm_rename ρ r (ts i)
  | attest _ _ ih => simp only [Formula.rename_attest, evalFormula, M.evalTerm_rename, ih]
  | know _ _ ih =>
    simp only [Formula.rename_know, evalFormula, Set.image_image, ih]
    congr 1; ext _; simp only [Set.mem_image, M.evalTerm_rename]
  | and _ _ ih₁ ih₂ => simp only [Formula.rename_and, evalFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [Formula.rename_or, evalFormula, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [Formula.rename_imp, evalFormula, ih₁, ih₂]
  | all s _ ih =>
    simp only [Formula.rename_all, evalFormula]
    refine iInf_congr fun d ↦ ?_
    rw [ih (M.envCons d ρ) (Renaming.lift s r)]
    congr 1; ext _ v; cases v <;> rfl
  | ex s _ ih =>
    simp only [Formula.rename_ex, evalFormula]
    refine iSup_congr fun d ↦ ?_
    rw [ih (M.envCons d ρ) (Renaming.lift s r)]
    congr 1; ext _ v; cases v <;> rfl

theorem evalFormula_shift {ctx : List sig.SortId} {s : sig.SortId}
    (d : M.Dom s) (ρ : M.Env ctx) (φ : Formula sig ctx) :
    M.evalFormula (M.envCons d ρ) (Formula.shift s φ) = M.evalFormula ρ φ :=
  M.evalFormula_rename (M.envCons d ρ) (Renaming.shift s) φ

theorem evalFormula_subst {ctx ctx' : List sig.SortId} (ρ : M.Env ctx') (σ : Subst sig ctx ctx')
    (φ : Formula sig ctx) :
    M.evalFormula ρ (Formula.subst σ φ) = M.evalFormula (M.envCompSubst ρ σ) φ := by
  induction φ generalizing ctx' with
  | top | bot => rfl
  | rel _ ts =>
    simp only [Formula.subst_rel, evalFormula]
    congr 1; funext i; exact M.evalTerm_subst ρ σ (ts i)
  | attest _ _ ih => simp only [Formula.subst_attest, evalFormula, M.evalTerm_subst, ih]
  | know _ _ ih =>
    simp only [Formula.subst_know, evalFormula, Set.image_image, ih]
    congr 1; ext _; simp only [Set.mem_image, M.evalTerm_subst]
  | and _ _ ih₁ ih₂ => simp only [Formula.subst_and, evalFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [Formula.subst_or, evalFormula, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [Formula.subst_imp, evalFormula, ih₁, ih₂]
  | all s _ ih =>
    simp only [Formula.subst_all, evalFormula]
    refine iInf_congr fun d ↦ ?_
    rw [ih (M.envCons d ρ) (Subst.lift s σ)]
    congr 1; ext _ v
    cases v with
    | zero => rfl
    | succ v =>
      change M.evalTerm (M.envCons d ρ) (Term.rename (Renaming.shift s) (σ.toFun v)) = _
      exact M.evalTerm_rename (M.envCons d ρ) (Renaming.shift s) (σ.toFun v)
  | ex s _ ih =>
    simp only [Formula.subst_ex, evalFormula]
    refine iSup_congr fun d ↦ ?_
    rw [ih (M.envCons d ρ) (Subst.lift s σ)]
    congr 1; ext _ v
    cases v with
    | zero => rfl
    | succ v =>
      change M.evalTerm (M.envCons d ρ) (Term.rename (Renaming.shift s) (σ.toFun v)) = _
      exact M.evalTerm_rename (M.envCons d ρ) (Renaming.shift s) (σ.toFun v)

theorem evalFormula_subst0 {ctx : List sig.SortId} {s : sig.SortId}
    (ρ : M.Env ctx) (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    M.evalFormula ρ (Formula.subst0 φ t) = M.evalFormula (M.envCons (M.evalTerm ρ t) ρ) φ := by
  change M.evalFormula ρ (Formula.subst (Subst.single t) φ) = _
  rw [evalFormula_subst]
  congr 1; ext _ v; cases v <;> rfl

theorem evalCtx_map_shift {ctx : List sig.SortId} {s : sig.SortId}
    (d : M.Dom s) (ρ : M.Env ctx) (Γ : List (Formula sig ctx)) :
    M.evalCtx (M.envCons d ρ) (Γ.map (Formula.shift s)) = M.evalCtx ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons ψ Γ ih =>
    change M.evalFormula (M.envCons d ρ) (Formula.shift s ψ) ⊓
      M.evalCtx (M.envCons d ρ) (Γ.map (Formula.shift s)) = M.evalFormula ρ ψ ⊓ M.evalCtx ρ Γ
    rw [M.evalFormula_shift, ih]

/-- Soundness of Cyberlogic with respect to algebraic `Order.Frame` + `Nucleus` models. -/
theorem soundness {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : Deriv sig Γ φ) (ρ : M.Env ctx) :
    M.evalCtx ρ Γ ≤ M.evalFormula ρ φ := by
  rcases d.toDerivN with ⟨_, hn⟩
  clear d
  induction hn with
  | ax _ _ h => exact M.evalCtx_le_of_mem ρ h
  | topR => exact le_top
  | botL h => exact (M.evalCtx_le_of_mem ρ h).trans bot_le
  | andR _ _ ih₁ ih₂ => exact le_inf (ih₁ ρ) (ih₂ ρ)
  | andL h _ ih =>
    have hmem := M.evalCtx_le_of_mem ρ h
    have hle : M.evalCtx ρ _ ≤ M.evalCtx ρ (_ :: _ :: _) :=
      le_inf (hmem.trans inf_le_left) (le_inf (hmem.trans inf_le_right) le_rfl)
    exact hle.trans (ih ρ)
  | orR1 _ ih => exact (ih ρ).trans le_sup_left
  | orR2 _ ih => exact (ih ρ).trans le_sup_right
  | orL h _ _ ih₁ ih₂ =>
    have hmem := M.evalCtx_le_of_mem ρ h
    have h1 : M.evalCtx ρ _ ≤ (M.evalFormula ρ _ ⊔ M.evalFormula ρ _) ⊓ M.evalCtx ρ _ :=
      le_inf hmem le_rfl
    rw [inf_sup_right] at h1
    exact h1.trans (sup_le (ih₁ ρ) (ih₂ ρ))
  | impR _ ih => exact le_himp_iff.mpr ((inf_comm _ _).le.trans (ih ρ))
  | impL h _ _ ih₁ ih₂ =>
    have himp := M.evalCtx_le_of_mem ρ h
    have hφ := ih₁ ρ
    have hψ : M.evalCtx ρ _ ≤ M.evalFormula ρ _ :=
      (le_inf le_rfl hφ).trans (le_himp_iff.mp himp)
    exact (le_inf hψ le_rfl).trans (ih₂ ρ)
  | @allR _ _ Γ₀ s _ _ ih =>
    refine le_iInf fun d ↦ ?_
    exact (M.evalCtx_map_shift d ρ Γ₀) ▸ ih (M.envCons d ρ)
  | @allL _ _ Γ₀ _ φ _ t h _ ih =>
    have hall := M.evalCtx_le_of_mem ρ h
    have hinst : M.evalCtx ρ Γ₀ ≤ M.evalFormula ρ (Formula.subst0 φ t) := by
      rw [M.evalFormula_subst0]
      exact hall.trans (iInf_le _ (M.evalTerm ρ t))
    exact (le_inf hinst le_rfl).trans (ih ρ)
  | exR t _ ih =>
    have h1 := ih ρ
    rw [M.evalFormula_subst0] at h1
    exact h1.trans (le_iSup (fun d ↦ M.evalFormula (M.envCons d ρ) _) (M.evalTerm ρ t))
  | @exL _ _ Γ₀ s φ χ h _ ih =>
    have hex := M.evalCtx_le_of_mem ρ h
    have h1 : M.evalCtx ρ Γ₀ ≤ (⨆ d, M.evalFormula (M.envCons d ρ) φ) ⊓ M.evalCtx ρ Γ₀ :=
      le_inf hex le_rfl
    rw [iSup_inf_eq] at h1
    refine h1.trans (iSup_le fun d ↦ ?_)
    have hd : M.evalFormula (M.envCons d ρ) φ ⊓ M.evalCtx (M.envCons d ρ) (Γ₀.map (Formula.shift s))
        ≤ M.evalFormula (M.envCons d ρ) (Formula.shift s χ) := ih (M.envCons d ρ)
    rw [M.evalCtx_map_shift, M.evalFormula_shift] at hd
    exact hd
  | attestR _ ih => exact (ih ρ).trans Nucleus.le_apply
  | @attestL _ _ Γ₀ k φ ψ h _ ih =>
    have hmem := M.evalCtx_le_of_mem ρ h
    have h2 : M.evalFormula ρ φ ⊓ M.evalCtx ρ Γ₀ ≤
        M.attestNucleus (M.evalTerm ρ k) (M.evalFormula ρ ψ) := ih ρ
    have h3 : M.attestNucleus (M.evalTerm ρ k) (M.evalFormula ρ φ ⊓ M.evalCtx ρ Γ₀) ≤
        M.attestNucleus (M.evalTerm ρ k) (M.attestNucleus (M.evalTerm ρ k) (M.evalFormula ρ ψ)) :=
      (M.attestNucleus (M.evalTerm ρ k)).monotone h2
    rw [Nucleus.map_inf, Nucleus.idempotent] at h3
    exact (le_inf hmem Nucleus.le_apply).trans h3
  | @knowR _ _ Γ₀ Δ₀ Q _ hΔ d₀ ih =>
    have hle : M.evalCtx ρ Γ₀ ≤ M.knowInterior (M.evalTerm ρ '' Q) (M.evalCtx ρ Δ₀) := by
      clear d₀ ih
      induction Δ₀ with
      | nil =>
        change M.evalCtx ρ Γ₀ ≤ M.knowInterior (M.evalTerm ρ '' Q) ⊤
        rw [M.know_top]
        exact le_top
      | cons ψ Δ ihΔ =>
        rcases hΔ ψ List.mem_cons_self with ⟨hΓψ, Q', χ, rfl, hsub⟩
        have h1 : M.evalCtx ρ Γ₀ ≤ M.knowInterior (M.evalTerm ρ '' Q') (M.evalFormula ρ χ) :=
          M.evalCtx_le_of_mem ρ hΓψ
        have h2 : M.knowInterior (M.evalTerm ρ '' Q') (M.evalFormula ρ χ) ≤
            M.knowInterior (M.evalTerm ρ '' Q)
              (M.knowInterior (M.evalTerm ρ '' Q') (M.evalFormula ρ χ)) :=
          (M.know_idem _ _).trans (M.know_mono_set _ (Set.image_mono hsub))
        have h3 := ihΔ (fun ψ' hψ' ↦ hΔ ψ' (List.mem_cons_of_mem _ hψ'))
        change M.evalCtx ρ Γ₀ ≤
          M.knowInterior (M.evalTerm ρ '' Q) (M.evalFormula ρ (.know Q' χ) ⊓ M.evalCtx ρ Δ)
        rw [M.know_inf]
        exact le_inf (h1.trans h2) h3
    exact hle.trans (M.know_mono_val _ (ih ρ))
  | knowL h _ ih =>
    have hmem := (M.evalCtx_le_of_mem ρ h).trans (M.know_le _ _)
    exact (le_inf hmem le_rfl).trans (ih ρ)

end FrameModel

end Papers.arxiv_2304_00060
